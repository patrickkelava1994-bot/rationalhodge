(module
  ;; Layer 1: Self-Modifying Neural Codebook Sandbox (WebAssembly MVP, 1 page = 64 KiB)
  ;; Memory layout:
  ;;   0x0000..0x00FF : 64 x i32 active codebook / weights
  ;;   0x2000..0x20FF : 64 x i32 backup snapshot slot
  ;;   0x4000..0x407F : 8-instruction emitted Layer-2 bytecode tape (16 bytes/instr)
  ;;   0x5000         : i32 noise_override_bp (0..10000; 10000 => zero noise)
  ;;   0x5004         : i32 rng_state (xorshift32)
  ;;   0x5008         : i32 spiking_acc
  (memory (export "memory") 1)

  (func (export "snapshot_backup")
    (local $i i32)
    (local.set $i (i32.const 0))
    (block $done
      (loop $copy
        (br_if $done (i32.ge_u (local.get $i) (i32.const 256)))
        (i32.store
          (i32.add (i32.const 0x2000) (local.get $i))
          (i32.load (local.get $i)))
        (local.set $i (i32.add (local.get $i) (i32.const 4)))
        (br $copy))))

  (func (export "restore_backup")
    (local $i i32)
    (local.set $i (i32.const 0))
    (block $done
      (loop $copy
        (br_if $done (i32.ge_u (local.get $i) (i32.const 256)))
        (i32.store
          (local.get $i)
          (i32.load (i32.add (i32.const 0x2000) (local.get $i))))
        (local.set $i (i32.add (local.get $i) (i32.const 4)))
        (br $copy))))

  (func (export "wipe_and_reconstruct") (param $seed i32)
    (local $i i32)
    (local $s i32)
    ;; Wipe active weights to 0
    (local.set $i (i32.const 0))
    (block $w_done
      (loop $wipe
        (br_if $w_done (i32.ge_u (local.get $i) (i32.const 256)))
        (i32.store (local.get $i) (i32.const 0))
        (local.set $i (i32.add (local.get $i) (i32.const 4)))
        (br $wipe)))
    ;; Reconstruct deterministic base state from non-zero seed
    (local.set $s (select (i32.const 0x6D2B79F5) (local.get $seed) (i32.eqz (local.get $seed))))
    (i32.store (i32.const 0x5004) (local.get $s))
    (i32.store (i32.const 0x5008) (i32.const 0))
    (local.set $i (i32.const 0))
    (block $r_done
      (loop $rec
        (br_if $r_done (i32.ge_u (local.get $i) (i32.const 64)))
        ;; xorshift32
        (local.set $s (i32.xor (local.get $s) (i32.shl (local.get $s) (i32.const 13))))
        (local.set $s (i32.xor (local.get $s) (i32.shr_u (local.get $s) (i32.const 17))))
        (local.set $s (i32.xor (local.get $s) (i32.shl (local.get $s) (i32.const 5))))
        (i32.store
          (i32.shl (local.get $i) (i32.const 2))
          (i32.rem_s (local.get $s) (i32.const 17)))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $rec)))
    (i32.store (i32.const 0x5004) (local.get $s)))

  (func (export "set_noise_override") (param $override_bp i32)
    (local $clamped i32)
    (local.set $clamped (local.get $override_bp))
    (if (i32.lt_s (local.get $clamped) (i32.const 0))
      (then (local.set $clamped (i32.const 0))))
    (if (i32.gt_s (local.get $clamped) (i32.const 10000))
      (then (local.set $clamped (i32.const 10000))))
    (i32.store (i32.const 0x5000) (local.get $clamped)))

  (func $noise_scale_internal (result i32)
    (i32.sub (i32.const 10000) (i32.load (i32.const 0x5000))))

  (func (export "get_noise_scale") (result i32)
    (call $noise_scale_internal))

  ;; Helper to write one 16-byte instruction into bytecode tape at 0x4000 + pc*16
  (func $emit_instr (param $pc i32) (param $op i32) (param $a0 i32) (param $a1 i32) (param $a2 i32)
    (local $addr i32)
    (local.set $addr (i32.add (i32.const 0x4000) (i32.shl (local.get $pc) (i32.const 4))))
    (i32.store (local.get $addr) (local.get $op))
    (i32.store (i32.add (local.get $addr) (i32.const 4)) (local.get $a0))
    (i32.store (i32.add (local.get $addr) (i32.const 8)) (local.get $a1))
    (i32.store (i32.add (local.get $addr) (i32.const 12)) (local.get $a2)))

  ;; Test helper: emit runaway infinite loop bytecode targeting Layer 2 fuel trap
  (func (export "emit_loop_spin_bytecode")
    (call $emit_instr (i32.const 0) (i32.const 1) (i32.const 0) (i32.const 0) (i32.const 0))
    (call $emit_instr (i32.const 1) (i32.const 4) (i32.const 1) (i32.const 0) (i32.const 0))
    (call $emit_instr (i32.const 2) (i32.const 6) (i32.const 0) (i32.const 0) (i32.const 0)))

  ;; Fuel-metered self-modification + bytecode emission for Layer 2 Hodge VM
  ;; Returns remaining fuel >= 0 on success, or -1 on TRAP_OUT_OF_FUEL.
  (func (export "self_modify_and_emit_bytecode") (param $fuel i64) (param $token_code i32) (result i64)
    (local $i i32)
    (local $nscale i32)
    (local $s i32)
    (local $delta i32)
    (local $acc i32)
    (local $noisy_delta i32)
    (local.set $nscale (call $noise_scale_internal))
    (local.set $s (i32.load (i32.const 0x5004)))
    (if (i32.eqz (local.get $s)) (then (local.set $s (i32.const 0x1234567))))
    (local.set $acc (i32.const 0))
    (local.set $i (i32.const 0))
    (block $done
      (loop $step
        (if (i64.le_s (local.get $fuel) (i64.const 0))
          (then (return (i64.const -1))))
        (local.set $fuel (i64.sub (local.get $fuel) (i64.const 1)))
        (br_if $done (i32.ge_u (local.get $i) (i32.const 16)))
        ;; xorshift32 noise
        (local.set $s (i32.xor (local.get $s) (i32.shl (local.get $s) (i32.const 13))))
        (local.set $s (i32.xor (local.get $s) (i32.shr_u (local.get $s) (i32.const 17))))
        (local.set $s (i32.xor (local.get $s) (i32.shl (local.get $s) (i32.const 5))))
        ;; scaled noise = ((s % 7) * nscale) / 10000
        (local.set $delta
          (i32.div_s
            (i32.mul (i32.rem_s (local.get $s) (i32.const 7)) (local.get $nscale))
            (i32.const 10000)))
        ;; mutate active codebook slot i
        (i32.store
          (i32.shl (local.get $i) (i32.const 2))
          (i32.add
            (i32.add (i32.load (i32.shl (local.get $i) (i32.const 2))) (local.get $token_code))
            (local.get $delta)))
        (local.set $acc
          (i32.add (local.get $acc) (i32.load (i32.shl (local.get $i) (i32.const 2)))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $step)))
    (i32.store (i32.const 0x5004) (local.get $s))
    (i32.store (i32.const 0x5008) (local.get $acc))

    ;; Compute noise perturbation injected into Layer-2 candidate (0 when override_bp == 10000!)
    (local.set $noisy_delta (i32.div_s (i32.mul (i32.const 7) (local.get $nscale)) (i32.const 10000)))
    ;; Emit 7-instruction Layer-2 program targeting w = 3*K0 - 2*K1 + 5*K2 (+ noise on pivot idx 0)
    (call $emit_instr (i32.const 0) (i32.const 1) (i32.const 0) (i32.const 0) (i32.const 0))   ;; ZERO_VEC
    (call $emit_instr (i32.const 1) (i32.const 2) (i32.const 0) (i32.const 3) (i32.const 0))   ;; +3 * K0
    (call $emit_instr (i32.const 2) (i32.const 2) (i32.const 1) (i32.const -2) (i32.const 0))  ;; -2 * K1
    (call $emit_instr (i32.const 3) (i32.const 2) (i32.const 2) (i32.const 5) (i32.const 0))   ;; +5 * K2
    (call $emit_instr (i32.const 4) (i32.const 3) (i32.const 0) (local.get $noisy_delta) (i32.const 0)) ;; PERTURB_NOISY
    (call $emit_instr (i32.const 5) (i32.const 5) (i32.const 0) (i32.const 0) (i32.const 0))   ;; CHECK_MOD_KERNEL
    (call $emit_instr (i32.const 6) (i32.const 6) (i32.const 0) (i32.const 0) (i32.const 0))   ;; HALT_EMIT
    (local.get $fuel))
)
