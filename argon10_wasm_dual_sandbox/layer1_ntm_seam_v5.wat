(module
  ;; Layer 1 v5: Dual-Bypass NTM + OP 13 (Multihop+WallGuard) & OP 14 (>4GiB Stream)
  ;;   with 16x16 Content-Addressable External Memory Bank (`0x6000..0x63FF`),
  ;;   Fenced Read-Only Raw Signal Bypass (`0x1800..0x187F`), Programmable Q16.16
  ;;   Argon-10 Siegert-Pade-Gabor Activation LUT (`0x1000..0x13FF`), mod_neuron,
  ;;   Mandatory sanity_bit Hard-Reset Watchdog, and v3 1D Curve-Seam Bytecode Emitter.
  ;; WebAssembly MVP, 2 pages = 128 KiB, ZERO imports {}.
  ;;
  ;; Additional v3 memory map:
  ;;   0x6000..0x63FF : NTM External Memory Bank (16 slots x 16 i32 words = 1024 B)
  ;;   0x6400..0x643F : NTM Read Head Output Buffer (16 i32 words = 64 B)
  ;;   0x6440         : NTM last attended slot index
  ;;   0x6444         : NTM write count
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

  (func $zero_bytes (param $dst i32) (param $len i32)
    (local $i i32)
    (local.set $i (i32.const 0))
    (block $done
      (loop $lp
        (br_if $done (i32.ge_u (local.get $i) (local.get $len)))
        (i32.store (i32.add (local.get $dst) (local.get $i)) (i32.const 0))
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
    (call $zero_bytes (i32.const 0x6000) (i32.const 1088))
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
    (local.set $i (i32.const 0))
    (block $w_done
      (loop $w_lp
        (br_if $w_done (i32.ge_u (local.get $i) (i32.const 1024)))
        (i32.store (i32.shl (local.get $i) (i32.const 2)) (i32.rem_s (call $next_rng) (i32.const 17)))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $w_lp)))
    (local.set $i (i32.const 0))
    (block $l_done
      (loop $l_lp
        (br_if $l_done (i32.ge_u (local.get $i) (i32.const 256)))
        (local.set $u (i32.sub (local.get $i) (i32.const 128)))
        (i32.store (i32.add (i32.const 0x1000) (i32.shl (local.get $i) (i32.const 2))) (i32.mul (local.get $u) (i32.const 1024)))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $l_lp)))
    (call $zero_bytes (i32.const 0x1400) (i32.const 128))
    (call $zero_bytes (i32.const 0x6000) (i32.const 1096))
    (i32.store (i32.const 0x5000) (i32.const 10000))
    (i32.store (i32.const 0x5008) (i32.const 32768))
    (i32.store (i32.const 0x500C) (i32.const 1))
    (i32.store (i32.const 0x5010) (i32.const 0))
    (i32.store (i32.const 0x5014) (i32.const 0))
    (i32.store (i32.const 0x5018) (i32.const 0))
    (call $snapshot_internal))

  ;; Gated NTM write head: slot[j] = ((65536 - erase_q16) * slot[j]) / 65536 + write_vec[j]
  ;; Note: at erase_q16 = 65536, recovers write_vec EXACTLY (Theorem 3)!
  (func (export "ntm_write_slot") (param $slot i32) (param $erase_q16 i32) (param $vec_ptr i32)
    (local $j i32)
    (local $addr i32)
    (local $keep i64)
    (local $old i64)
    (local $wv i64)
    (if (i32.ge_u (local.get $slot) (i32.const 16)) (then (return)))
    (local.set $keep (i64.extend_i32_s (i32.sub (i32.const 65536) (local.get $erase_q16))))
    (local.set $j (i32.const 0))
    (block $done
      (loop $lp
        (br_if $done (i32.ge_u (local.get $j) (i32.const 16)))
        (local.set $addr (i32.add (i32.const 0x6000) (i32.shl (i32.add (i32.shl (local.get $slot) (i32.const 4)) (local.get $j)) (i32.const 2))))
        (local.set $old (i64.extend_i32_s (i32.load (local.get $addr))))
        (local.set $wv (i64.extend_i32_s (i32.load (i32.add (local.get $vec_ptr) (i32.shl (local.get $j) (i32.const 2))))))
        (i32.store (local.get $addr)
          (i32.wrap_i64 (i64.add (i64.div_s (i64.mul (local.get $keep) (local.get $old)) (i64.const 65536)) (local.get $wv))))
        (local.set $j (i32.add (local.get $j) (i32.const 1)))
        (br $lp)))
    (i32.store (i32.const 0x6444) (i32.add (i32.load (i32.const 0x6444)) (i32.const 1))))

  ;; Content-addressable dot-product attention over the 16 NTM slots using key at $key_ptr
  (func (export "ntm_attention_slot") (param $key_ptr i32) (result i32)
    (local $best_slot i32)
    (local $best_dot i64)
    (local $s i32)
    (local $j i32)
    (local $dot i64)
    (local $addr i32)
    (local.set $best_slot (i32.const 0))
    (local.set $best_dot (i64.const -9223372036854775808))
    (local.set $s (i32.const 0))
    (block $sdone
      (loop $slp
        (br_if $sdone (i32.ge_u (local.get $s) (i32.const 16)))
        (local.set $dot (i64.const 0))
        (local.set $j (i32.const 0))
        (block $jdone
          (loop $jlp
            (br_if $jdone (i32.ge_u (local.get $j) (i32.const 16)))
            (local.set $addr (i32.add (i32.const 0x6000) (i32.shl (i32.add (i32.shl (local.get $s) (i32.const 4)) (local.get $j)) (i32.const 2))))
            (local.set $dot
              (i64.add (local.get $dot)
                (i64.mul (i64.extend_i32_s (i32.load (local.get $addr)))
                         (i64.extend_i32_s (i32.load (i32.add (local.get $key_ptr) (i32.shl (local.get $j) (i32.const 2))))))))
            (local.set $j (i32.add (local.get $j) (i32.const 1)))
            (br $jlp)))
        (if (i64.gt_s (local.get $dot) (local.get $best_dot))
          (then
            (local.set $best_dot (local.get $dot))
            (local.set $best_slot (local.get $s))))
        (local.set $s (i32.add (local.get $s) (i32.const 1)))
        (br $slp)))
    (i32.store (i32.const 0x6440) (local.get $best_slot))
    (local.get $best_slot))

  (func (export "ntm_read_head") (param $slot i32)
    (if (i32.ge_u (local.get $slot) (i32.const 16)) (then (return)))
    (call $copy_bytes
      (i32.const 0x6400)
      (i32.add (i32.const 0x6000) (i32.shl (local.get $slot) (i32.const 6)))
      (i32.const 64)))

  (func (export "set_noise_override") (param $bp i32)
    (local $c i32)
    (local.set $c (local.get $bp))
    (if (i32.lt_s (local.get $c) (i32.const 0)) (then (local.set $c (i32.const 0))))
    (if (i32.gt_s (local.get $c) (i32.const 10000)) (then (local.set $c (i32.const 10000))))
    (i32.store (i32.const 0x5000) (local.get $c)))

  (func (export "override_sanity_bit") (param $val i32)
    (if (i32.ne (local.get $val) (i32.const 1))
      (then
        (i32.store (i32.const 0x500C) (i32.const 0))
        (i32.store (i32.const 0x5014) (i32.const 1)))))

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
    (call $emit_instr (i32.const 0) (i32.const 1) (i32.const 0) (i32.const 0) (i32.const 0))
    (call $emit_instr (i32.const 1) (i32.const 8) (i32.const 0) (i32.const 0) (i32.const 0)))

  (func (export "emit_loop_spin_bytecode")
    (call $emit_instr (i32.const 0) (i32.const 1) (i32.const 0) (i32.const 0) (i32.const 0))
    (call $emit_instr (i32.const 1) (i32.const 6) (i32.const 1) (i32.const 0) (i32.const 0))
    (call $emit_instr (i32.const 2) (i32.const 7) (i32.const 0) (i32.const 0) (i32.const 0)))

  (func $abs_i32 (param $x i32) (result i32)
    (select (i32.sub (i32.const 0) (local.get $x)) (local.get $x) (i32.lt_s (local.get $x) (i32.const 0))))

  ;; mode_cmd:
  ;;   0 = classic apolar ideal (rung 1 or 2 via $rung_cmd)
  ;;   1 = v3 1D Curve-Seam 3/4-Generator Quotient Extractor (OP 9)
  ;;   2 = v3 Universal Floor Closure & Antithesis Accretion Tape i32 (OP 10)
  ;;   3 = v4 Elastic 64-bit i64 Multi-Hop Trans-Horizon Tape (OP 11, 24 static pages)
  ;;   4 = v4 Period-Alone First-Order Bloch 1D Curve-Seam Smoothing (OP 12, memory.grow 24->200)
  (func (export "step_ntm_tm") (param $fuel i64) (param $mode_cmd i32) (param $rung_cmd i32) (param $fault_inject_gain i32) (result i64)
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

    ;; Mandatory sanity check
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

    (local.set $i (i32.const 0))
    (block $i_done
      (loop $i_lp
        (if (i64.le_s (local.get $fuel) (i64.const 0)) (then (return (i64.const -1))))
        (local.set $fuel (i64.sub (local.get $fuel) (i64.const 1)))
        (br_if $i_done (i32.ge_u (local.get $i) (i32.const 32)))
        (local.set $pre (i64.const 0))
        (local.set $j (i32.const 0))
        (block $j_done
          (loop $j_lp
            (br_if $j_done (i32.ge_u (local.get $j) (i32.const 32)))
            (local.set $w_val (i32.load (i32.shl (i32.add (i32.shl (local.get $i) (i32.const 5)) (local.get $j)) (i32.const 2))))
            (local.set $pre
              (i64.add (local.get $pre)
                (i64.mul (i64.extend_i32_s (local.get $w_val))
                         (i64.extend_i32_s (i32.load (i32.add (i32.const 0x1400) (i32.shl (local.get $j) (i32.const 2))))))))
            (local.set $j (i32.add (local.get $j) (i32.const 1)))
            (br $j_lp)))
        (local.set $xraw (i32.load (i32.add (i32.const 0x1800) (i32.shl (local.get $i) (i32.const 2)))))
        (local.set $raw_norm (i64.add (local.get $raw_norm) (i64.extend_i32_s (call $abs_i32 (local.get $xraw)))))
        (local.set $noise_i (i32.div_s (i32.mul (i32.rem_s (call $next_rng) (i32.const 19)) (local.get $nscale)) (i32.const 10000)))
        (local.set $pre (i64.add (local.get $pre) (i64.extend_i32_s (i32.add (i32.shl (local.get $xraw) (i32.const 8)) (local.get $noise_i)))))
        (local.set $idx (i32.add (i32.wrap_i64 (i64.shr_s (local.get $pre) (i64.const 11))) (i32.const 128)))
        (if (i32.lt_s (local.get $idx) (i32.const 0)) (then (local.set $idx (i32.const 0))))
        (if (i32.gt_s (local.get $idx) (i32.const 255)) (then (local.set $idx (i32.const 255))))
        (local.set $xmod (i32.load (i32.add (i32.const 0x1000) (i32.shl (local.get $idx) (i32.const 2)))))
        (i32.store (i32.add (i32.const 0x1880) (i32.shl (local.get $i) (i32.const 2))) (local.get $xmod))
        (i32.store (i32.add (i32.const 0x1400) (i32.shl (local.get $i) (i32.const 2))) (i32.shr_s (local.get $xmod) (i32.const 8)))
        (i32.store (i32.add (i32.const 0x1900) (i32.shl (local.get $i) (i32.const 2)))
          (i32.add (local.get $xraw)
            (i32.wrap_i64 (i64.shr_s (i64.mul (i64.extend_i32_s (local.get $gate)) (i64.extend_i32_s (local.get $xmod))) (i64.const 16)))))
        ;; Record top-16 summary vector into NTM slot 0 with full erase
        (if (i32.lt_u (local.get $i) (i32.const 16))
          (then
            (i32.store (i32.add (i32.const 0x6000) (i32.shl (local.get $i) (i32.const 2))) (i32.shr_s (local.get $xmod) (i32.const 8)))))
        (if (i32.eqz (local.get $i))
          (then (local.set $mod_first (local.get $xmod)))
          (else (if (i32.ne (local.get $xmod) (local.get $mod_first)) (then (local.set $mod_diff (i32.const 1))))))
        (local.set $mod_acc (i32.add (local.get $mod_acc) (i32.xor (local.get $xraw) (i32.shr_s (local.get $xmod) (i32.const 6)))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $i_lp)))

    (local.set $mod_val (i32.rem_s (local.get $mod_acc) (i32.const 257)))
    (if (i32.eqz (local.get $mod_val)) (then (local.set $mod_val (i32.const 3))))
    (i32.store (i32.const 0x5010) (local.get $mod_val))

    ;; Continuous mod_neuron self-modification of W
    (local.set $i (i32.const 0))
    (block $m_done
      (loop $m_lp
        (br_if $m_done (i32.ge_u (local.get $i) (i32.const 32)))
        (local.set $j (i32.and (i32.add (i32.mul (local.get $i) (i32.const 5)) (i32.const 3)) (i32.const 31)))
        (local.set $w_addr (i32.shl (i32.add (i32.shl (local.get $i) (i32.const 5)) (local.get $j)) (i32.const 2)))
        (local.set $w_val
          (i32.add (i32.load (local.get $w_addr))
            (i32.mul (i32.add (i32.rem_s (local.get $mod_val) (i32.const 5)) (i32.const 1)) (local.get $fault_inject_gain))))
        (i32.store (local.get $w_addr) (local.get $w_val))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $m_lp)))

    ;; Sanity watchdog
    (local.set $w_bad (i32.const 0))
    (local.set $i (i32.const 0))
    (block $s_done
      (loop $s_lp
        (br_if $s_done (i32.ge_u (local.get $i) (i32.const 1024)))
        (if (i32.gt_s (call $abs_i32 (i32.load (i32.shl (local.get $i) (i32.const 2)))) (i32.const 65536))
          (then (local.set $w_bad (i32.const 1))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $s_lp)))
    (if (i32.and (i64.gt_s (local.get $raw_norm) (i64.const 0)) (i32.eqz (local.get $mod_diff)))
      (then (local.set $w_bad (i32.const 1))))
    (if (local.get $w_bad)
      (then
        (i32.store (i32.const 0x500C) (i32.const 0))
        (call $hard_reset_internal)
        (call $emit_safe_reset_tape)
        (return (i64.const 0))))

    ;; Emit Layer-2 v3 bytecode tape
    (call $emit_instr (i32.const 0) (i32.const 1) (i32.const 0) (i32.const 0) (i32.const 0)) ;; CLEAR_CERT
    (if (i32.eq (local.get $mode_cmd) (i32.const 1))
      (then
        (call $emit_instr (i32.const 1) (i32.const 2) (i32.const 0) (i32.const 0) (i32.const 0)) ;; DIFF_QUARTIC
        (call $emit_instr (i32.const 2) (i32.const 9) (i32.const 0) (i32.const 0) (i32.const 0)) ;; EXTRACT_SEAM_QUOTIENT_3GEN
        (call $emit_instr (i32.const 3) (i32.const 7) (i32.const 0) (i32.const 0) (i32.const 0))) ;; HALT_EMIT_CERT
      (else
        (if (i32.eq (local.get $mode_cmd) (i32.const 2))
          (then
            (call $emit_instr (i32.const 1) (i32.const 10) (i32.const 0) (i32.const 0) (i32.const 0)) ;; UNIVERSAL_ANTITHESIS_TAPE
            (call $emit_instr (i32.const 2) (i32.const 7) (i32.const 0) (i32.const 0) (i32.const 0))) ;; HALT_EMIT_CERT
          (else
            (if (i32.eq (local.get $mode_cmd) (i32.const 3))
              (then
                (call $emit_instr (i32.const 1) (i32.const 11) (i32.const 0) (i32.const 0) (i32.const 0)) ;; ELASTIC_I64_ANTITHESIS_TAPE
                (call $emit_instr (i32.const 2) (i32.const 7) (i32.const 0) (i32.const 0) (i32.const 0))) ;; HALT_EMIT_CERT
              (else
                (if (i32.eq (local.get $mode_cmd) (i32.const 4))
                  (then
                    (call $emit_instr (i32.const 1) (i32.const 2) (i32.const 0) (i32.const 0) (i32.const 0))
                    (call $emit_instr (i32.const 2) (i32.const 12) (i32.const 0) (i32.const 0) (i32.const 0))
                    (call $emit_instr (i32.const 3) (i32.const 7) (i32.const 0) (i32.const 0) (i32.const 0)))
                  (else
                    (if (i32.eq (local.get $mode_cmd) (i32.const 5))
                      (then
                        (call $emit_instr (i32.const 1) (i32.const 2) (i32.const 0) (i32.const 0) (i32.const 0)) ;; DIFF_QUARTIC
                        (call $emit_instr (i32.const 2) (i32.const 13) (i32.const 0) (i32.const 0) (i32.const 0)) ;; OP 13 MULTIHOP+WALLGUARD
                        (call $emit_instr (i32.const 3) (i32.const 7) (i32.const 0) (i32.const 0) (i32.const 0)))
                      (else
                        (if (i32.eq (local.get $mode_cmd) (i32.const 6))
                          (then
                            (call $emit_instr (i32.const 1) (i32.const 14) (i32.const 0) (i32.const 0) (i32.const 0)) ;; OP 14 >4GiB STREAM
                            (call $emit_instr (i32.const 2) (i32.const 7) (i32.const 0) (i32.const 0) (i32.const 0)))
                          (else
                    (call $emit_instr (i32.const 1) (i32.const 2) (i32.const 0) (i32.const 0) (i32.const 0))
                    (call $emit_instr (i32.const 2) (i32.const 3) (local.get $rung_cmd) (i32.const 0) (i32.const 0))
                    (call $emit_instr (i32.const 3) (i32.const 5) (i32.const 0) (i32.const 0) (i32.const 0))
                    (call $emit_instr (i32.const 4) (i32.const 7) (i32.const 0) (i32.const 0) (i32.const 0))))))))))))))
    (if (i64.le_s (local.get $fuel) (i64.const 0)) (then (return (i64.const 1))))
    (local.get $fuel))
)