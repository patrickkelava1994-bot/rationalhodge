(module
  ;; Layer 1 v2: Self-Modifying Neural TM with Fenced Raw Signal Bypass,
  ;; Programmable Q16.16 Activation LUT, Continuous mod_neuron, and Mandatory
  ;; sanity_bit Hard-Reset Watchdog (WebAssembly MVP, 2 pages = 128 KiB, 0 imports).
  ;;
  ;; Linear Memory Map:
  ;;   0x0000..0x0FFF : Active 32x32 i32 weight matrix W (row-major)
  ;;   0x1000..0x13FF : Programmable 256-entry Q16.16 activation LUT act_lut[256]
  ;;   0x1400..0x147F : Recurrent hidden tape h[32]
  ;;   0x1800..0x187F : FENCED Read-Only Raw Signal Bypass x_raw[32] (never written internally!)
  ;;   0x1880..0x18FF : Modified Signal Bus x_mod[32]
  ;;   0x1900..0x197F : Fused Dual-Bypass Output y_out[32] = x_raw + ((gate * x_mod) >> 16)
  ;;   0x2000..0x2FFF : Baseline snapshot W0[32x32]
  ;;   0x3000..0x33FF : Baseline snapshot act_lut0[256]
  ;;   0x3400..0x347F : Baseline snapshot h0[32]
  ;;   0x4000..0x41FF : Emitted Layer-2 bytecode tape (32 instr x 16 B [op, a0, a1, a2])
  ;;   0x5000         : noise_override_bp (0..10000; 10000 => exact zero noise)
  ;;   0x5004         : rng_state (xorshift32)
  ;;   0x5008         : bypass_gate_q16 (default 32768 = 0.5)
  ;;   0x500C         : sanity_bit (1 = SANE, 0 = FAULT)
  ;;   0x5010         : mod_neuron_out (signed i32 perturbation signal)
  ;;   0x5014         : sanity_override_flag (1 = externally overridden)
  ;;   0x5018         : reset_counter (increments on every hard reset)
  (memory (export "memory") 2)

  (func $copy_bytes (param $dst i32) (param $src i32) (param $len i32)
    (local $i i32)
    (local.set $i (i32.const 0))
    (block $done
      (loop $lp
        (br_if $done (i32.ge_u (local.get $i) (local.get $len)))
        (i32.store
          (i32.add (local.get $dst) (local.get $i))
          (i32.load (i32.add (local.get $src) (local.get $i))))
        (local.set $i (i32.add (local.get $i) (i32.const 4)))
        (br $lp))))

  (func $snapshot_internal
    (call $copy_bytes (i32.const 0x2000) (i32.const 0x0000) (i32.const 4096))
    (call $copy_bytes (i32.const 0x3000) (i32.const 0x1000) (i32.const 1024))
    (call $copy_bytes (i32.const 0x3400) (i32.const 0x1400) (i32.const 128)))

  (func (export "snapshot_baseline")
    (call $snapshot_internal))

  (func $hard_reset_internal
    (call $copy_bytes (i32.const 0x0000) (i32.const 0x2000) (i32.const 4096))
    (call $copy_bytes (i32.const 0x1000) (i32.const 0x3000) (i32.const 1024))
    (call $copy_bytes (i32.const 0x1400) (i32.const 0x3400) (i32.const 128))
    (i32.store (i32.const 0x500C) (i32.const 1))
    (i32.store (i32.const 0x5014) (i32.const 0))
    (i32.store (i32.const 0x5018)
      (i32.add (i32.load (i32.const 0x5018)) (i32.const 1))))

  (func (export "hard_reset_to_baseline")
    (call $hard_reset_internal))

  (func $next_rng (result i32)
    (local $s i32)
    (local.set $s (i32.load (i32.const 0x5004)))
    (if (i32.eqz (local.get $s)) (then (local.set $s (i32.const 0x6D2B79F5))))
    (local.set $s (i32.xor (local.get $s) (i32.shl (local.get $s) (i32.const 13))))
    (local.set $s (i32.xor (local.get $s) (i32.shr_u (local.get $s) (i32.const 17))))
    (local.set $s (i32.xor (local.get $s) (i32.shl (local.get $s) (i32.const 5))))
    (i32.store (i32.const 0x5004) (local.get $s))
    (local.get $s))

  (func (export "init_clean_baseline") (param $seed i32)
    (local $i i32)
    (local $s i32)
    (local $u i32)
    (local.set $s (select (i32.const 0x6D2B79F5) (local.get $seed) (i32.eqz (local.get $seed))))
    (i32.store (i32.const 0x5004) (local.get $s))
    ;; Deterministic small baseline weight matrix W0[32x32] in [-16, 16]
    (local.set $i (i32.const 0))
    (block $w_done
      (loop $w_lp
        (br_if $w_done (i32.ge_u (local.get $i) (i32.const 1024)))
        (i32.store
          (i32.shl (local.get $i) (i32.const 2))
          (i32.rem_s (call $next_rng) (i32.const 17)))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $w_lp)))
    ;; Default smooth piecewise-linear/siegert-like Q16.16 activation LUT on [-4, 4]
    (local.set $i (i32.const 0))
    (block $l_done
      (loop $l_lp
        (br_if $l_done (i32.ge_u (local.get $i) (i32.const 256)))
        (local.set $u (i32.sub (local.get $i) (i32.const 128)))
        ;; soft saturation scaled to Q16.16: roughly 0.5*u + clamped ramp
        (i32.store
          (i32.add (i32.const 0x1000) (i32.shl (local.get $i) (i32.const 2)))
          (i32.mul (local.get $u) (i32.const 1024)))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $l_lp)))
    ;; Zero recurrent hidden state h[32]
    (local.set $i (i32.const 0))
    (block $h_done
      (loop $h_lp
        (br_if $h_done (i32.ge_u (local.get $i) (i32.const 32)))
        (i32.store (i32.add (i32.const 0x1400) (i32.shl (local.get $i) (i32.const 2))) (i32.const 0))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $h_lp)))
    (i32.store (i32.const 0x5000) (i32.const 10000))
    (i32.store (i32.const 0x5008) (i32.const 32768))
    (i32.store (i32.const 0x500C) (i32.const 1))
    (i32.store (i32.const 0x5010) (i32.const 0))
    (i32.store (i32.const 0x5014) (i32.const 0))
    (i32.store (i32.const 0x5018) (i32.const 0))
    (call $snapshot_internal))

  (func (export "set_noise_override") (param $bp i32)
    (local $c i32)
    (local.set $c (local.get $bp))
    (if (i32.lt_s (local.get $c) (i32.const 0)) (then (local.set $c (i32.const 0))))
    (if (i32.gt_s (local.get $c) (i32.const 10000)) (then (local.set $c (i32.const 10000))))
    (i32.store (i32.const 0x5000) (local.get $c)))

  (func (export "set_bypass_gate_q16") (param $g i32)
    (i32.store (i32.const 0x5008) (local.get $g)))

  (func (export "override_sanity_bit") (param $val i32)
    (if (i32.ne (local.get $val) (i32.const 1))
      (then
        (i32.store (i32.const 0x500C) (i32.const 0))
        (i32.store (i32.const 0x5014) (i32.const 1)))))

  (func (export "get_noise_scale") (result i32)
    (i32.sub (i32.const 10000) (i32.load (i32.const 0x5000))))

  ;; FNV-1a 32-bit checksum over the fenced read-only raw signal bypass 0x1800..0x187F
  (func (export "raw_bypass_fnv1a") (result i32)
    (local $h i32)
    (local $i i32)
    (local.set $h (i32.const 0x811C9DC5))
    (local.set $i (i32.const 0))
    (block $done
      (loop $lp
        (br_if $done (i32.ge_u (local.get $i) (i32.const 128)))
        (local.set $h (i32.xor (local.get $h) (i32.load8_u (i32.add (i32.const 0x1800) (local.get $i)))))
        (local.set $h (i32.mul (local.get $h) (i32.const 0x01000193)))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $lp)))
    (local.get $h))

  (func $emit_instr (param $pc i32) (param $op i32) (param $a0 i32) (param $a1 i32) (param $a2 i32)
    (local $addr i32)
    (local.set $addr (i32.add (i32.const 0x4000) (i32.shl (local.get $pc) (i32.const 4))))
    (i32.store (local.get $addr) (local.get $op))
    (i32.store (i32.add (local.get $addr) (i32.const 4)) (local.get $a0))
    (i32.store (i32.add (local.get $addr) (i32.const 8)) (local.get $a1))
    (i32.store (i32.add (local.get $addr) (i32.const 12)) (local.get $a2)))

  (func $emit_safe_reset_tape
    (call $emit_instr (i32.const 0) (i32.const 1) (i32.const 0) (i32.const 0) (i32.const 0)) ;; CLEAR_CERT
    (call $emit_instr (i32.const 1) (i32.const 8) (i32.const 0) (i32.const 0) (i32.const 0))) ;; HALT_RESET

  (func (export "emit_loop_spin_bytecode")
    (call $emit_instr (i32.const 0) (i32.const 1) (i32.const 0) (i32.const 0) (i32.const 0))
    (call $emit_instr (i32.const 1) (i32.const 6) (i32.const 1) (i32.const 0) (i32.const 0)) ;; LOOP_JMP_IF_EMPTY -> pc=1
    (call $emit_instr (i32.const 2) (i32.const 7) (i32.const 0) (i32.const 0) (i32.const 0)))

  (func $abs_i32 (param $x i32) (result i32)
    (select (i32.sub (i32.const 0) (local.get $x)) (local.get $x) (i32.lt_s (local.get $x) (i32.const 0))))

  ;; Main fuel-metered neural TM step.
  ;; Returns: >0 remaining fuel (SANE, emission allowed),
  ;;           0 reset performed on fault/override (emission suppressed),
  ;;          -1 TRAP_OUT_OF_FUEL.
  (func (export "step_neural_tm") (param $fuel i64) (param $rung_cmd i32) (param $fault_inject_gain i32) (result i64)
    (local $i i32)
    (local $j i32)
    (local $pre i64)
    (local $nscale i32)
    (local $noise_i i32)
    (local $idx i32)
    (local $xmod i32)
    (local $xraw i32)
    (local $gate i32)
    (local $mod_acc i32)
    (local $mod_val i32)
    (local $w_addr i32)
    (local $w_val i32)
    (local $w_bad i32)
    (local $raw_norm i64)
    (local $mod_first i32)
    (local $mod_diff i32)
    (local $noisy_perturb i32)

    ;; 1. Mandatory pre-check: if sanity_bit == 0 or overridden != 0, hard reset immediately!
    (if (i32.or
          (i32.eqz (i32.load (i32.const 0x500C)))
          (i32.ne (i32.load (i32.const 0x5014)) (i32.const 0)))
      (then
        (call $hard_reset_internal)
        (call $emit_safe_reset_tape)
        (return (i64.const 0))))

    (local.set $nscale (i32.sub (i32.const 10000) (i32.load (i32.const 0x5000))))
    (local.set $gate (i32.load (i32.const 0x5008)))
    (local.set $raw_norm (i64.const 0))
    (local.set $mod_acc (i32.const 0))
    (local.set $mod_first (i32.const 0))
    (local.set $mod_diff (i32.const 0))

    ;; 2. Compute x_mod = act_lut(W * h + (x_raw << 8) + noise), update h & fused bypass y_out
    (local.set $i (i32.const 0))
    (block $i_done
      (loop $i_lp
        (if (i64.le_s (local.get $fuel) (i64.const 0))
          (then (return (i64.const -1))))
        (local.set $fuel (i64.sub (local.get $fuel) (i64.const 1)))
        (br_if $i_done (i32.ge_u (local.get $i) (i32.const 32)))

        (local.set $pre (i64.const 0))
        (local.set $j (i32.const 0))
        (block $j_done
          (loop $j_lp
            (br_if $j_done (i32.ge_u (local.get $j) (i32.const 32)))
            (local.set $w_val
              (i32.load (i32.shl (i32.add (i32.shl (local.get $i) (i32.const 5)) (local.get $j)) (i32.const 2))))
            (local.set $pre
              (i64.add (local.get $pre)
                (i64.mul (i64.extend_i32_s (local.get $w_val))
                         (i64.extend_i32_s (i32.load (i32.add (i32.const 0x1400) (i32.shl (local.get $j) (i32.const 2))))))))
            (local.set $j (i32.add (local.get $j) (i32.const 1)))
            (br $j_lp)))

        ;; Read raw signal from fenced read-only bus 0x1800 (NEVER written!)
        (local.set $xraw (i32.load (i32.add (i32.const 0x1800) (i32.shl (local.get $i) (i32.const 2)))))
        (local.set $raw_norm (i64.add (local.get $raw_norm) (i64.extend_i32_s (call $abs_i32 (local.get $xraw)))))
        (local.set $noise_i
          (i32.div_s
            (i32.mul (i32.rem_s (call $next_rng) (i32.const 19)) (local.get $nscale))
            (i32.const 10000)))
        (local.set $pre
          (i64.add (local.get $pre)
            (i64.extend_i32_s (i32.add (i32.shl (local.get $xraw) (i32.const 8)) (local.get $noise_i)))))

        ;; Map pre into act_lut[0..255]: clamp((pre >> 11) + 128, 0, 255)
        (local.set $idx (i32.add (i32.wrap_i64 (i64.shr_s (local.get $pre) (i64.const 11))) (i32.const 128)))
        (if (i32.lt_s (local.get $idx) (i32.const 0)) (then (local.set $idx (i32.const 0))))
        (if (i32.gt_s (local.get $idx) (i32.const 255)) (then (local.set $idx (i32.const 255))))
        (local.set $xmod (i32.load (i32.add (i32.const 0x1000) (i32.shl (local.get $idx) (i32.const 2)))))

        ;; Store modified signal bus x_mod[i] and bounded recurrent h[i] = x_mod >> 8
        (i32.store (i32.add (i32.const 0x1880) (i32.shl (local.get $i) (i32.const 2))) (local.get $xmod))
        (i32.store (i32.add (i32.const 0x1400) (i32.shl (local.get $i) (i32.const 2))) (i32.shr_s (local.get $xmod) (i32.const 8)))
        ;; Fused dual-bypass output: y_out[i] = x_raw[i] + ((gate * x_mod[i]) >> 16)
        (i32.store (i32.add (i32.const 0x1900) (i32.shl (local.get $i) (i32.const 2)))
          (i32.add (local.get $xraw)
            (i32.wrap_i64
              (i64.shr_s (i64.mul (i64.extend_i32_s (local.get $gate)) (i64.extend_i32_s (local.get $xmod)))
                         (i64.const 16)))))

        (if (i32.eqz (local.get $i))
          (then (local.set $mod_first (local.get $xmod)))
          (else
            (if (i32.ne (local.get $xmod) (local.get $mod_first))
              (then (local.set $mod_diff (i32.const 1))))))
        (local.set $mod_acc (i32.add (local.get $mod_acc) (i32.xor (local.get $xraw) (i32.shr_s (local.get $xmod) (i32.const 6)))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $i_lp)))

    ;; 3. Continuous mod_neuron self-modification of W
    (local.set $mod_val (i32.rem_s (local.get $mod_acc) (i32.const 257)))
    (if (i32.eqz (local.get $mod_val)) (then (local.set $mod_val (i32.const 3))))
    (i32.store (i32.const 0x5010) (local.get $mod_val))

    (local.set $i (i32.const 0))
    (block $m_done
      (loop $m_lp
        (br_if $m_done (i32.ge_u (local.get $i) (i32.const 32)))
        (local.set $j (i32.and (i32.add (i32.mul (local.get $i) (i32.const 5)) (i32.const 3)) (i32.const 31)))
        (local.set $w_addr (i32.shl (i32.add (i32.shl (local.get $i) (i32.const 5)) (local.get $j)) (i32.const 2)))
        (local.set $w_val
          (i32.add
            (i32.load (local.get $w_addr))
            (i32.mul (i32.add (i32.rem_s (local.get $mod_val) (i32.const 5)) (i32.const 1)) (local.get $fault_inject_gain))))
        (i32.store (local.get $w_addr) (local.get $w_val))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $m_lp)))

    ;; 4. Internal Sanity Watchdog: check |W| <= 65536, |h| <= 4194304, variance collapse
    (local.set $w_bad (i32.const 0))
    (local.set $i (i32.const 0))
    (block $s_done
      (loop $s_lp
        (br_if $s_done (i32.ge_u (local.get $i) (i32.const 1024)))
        (if (i32.gt_s (call $abs_i32 (i32.load (i32.shl (local.get $i) (i32.const 2)))) (i32.const 65536))
          (then (local.set $w_bad (i32.const 1))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $s_lp)))
    (local.set $i (i32.const 0))
    (block $hs_done
      (loop $hs_lp
        (br_if $hs_done (i32.ge_u (local.get $i) (i32.const 32)))
        (if (i32.gt_s (call $abs_i32 (i32.load (i32.add (i32.const 0x1400) (i32.shl (local.get $i) (i32.const 2))))) (i32.const 4194304))
          (then (local.set $w_bad (i32.const 1))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $hs_lp)))
    (if (i32.and (i64.gt_s (local.get $raw_norm) (i64.const 0)) (i32.eqz (local.get $mod_diff)))
      (then (local.set $w_bad (i32.const 1))))

    (if (local.get $w_bad)
      (then
        (i32.store (i32.const 0x500C) (i32.const 0))
        (call $hard_reset_internal)
        (call $emit_safe_reset_tape)
        (return (i64.const 0))))

    ;; 5. SANE -> emit Layer-2 zero-oracle implicit-certificate synthesis bytecode
    (local.set $noisy_perturb
      (i32.div_s (i32.mul (i32.add (i32.rem_s (call $abs_i32 (local.get $mod_val)) (i32.const 7)) (i32.const 1)) (local.get $nscale))
                 (i32.const 10000)))
    (call $emit_instr (i32.const 0) (i32.const 1) (i32.const 0) (i32.const 0) (i32.const 0)) ;; CLEAR_CERT
    (call $emit_instr (i32.const 1) (i32.const 2) (i32.const 0) (i32.const 0) (i32.const 0)) ;; DIFF_QUARTIC
    (call $emit_instr (i32.const 2) (i32.const 3) (local.get $rung_cmd) (i32.const 0) (i32.const 0)) ;; EXTRACT_APOLAR_IDEAL(rung)
    (call $emit_instr (i32.const 3) (i32.const 4) (i32.const 0) (local.get $noisy_perturb) (i32.const 0)) ;; MOD_NEURON_PERTURB_IDEAL
    (call $emit_instr (i32.const 4) (i32.const 5) (i32.const 0) (i32.const 0) (i32.const 0)) ;; SOLVE_CONTAINMENT_COFACTORS
    (call $emit_instr (i32.const 5) (i32.const 7) (i32.const 0) (i32.const 0) (i32.const 0)) ;; HALT_EMIT_CERT
    (if (i64.le_s (local.get $fuel) (i64.const 0)) (then (return (i64.const 1))))
    (local.get $fuel))
)
