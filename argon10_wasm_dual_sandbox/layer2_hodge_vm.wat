(module
  ;; Layer 2: Fuel-Metered Hodge Register/Turing VM (WebAssembly MVP, 4 pages = 256 KiB)
  ;; Memory layout:
  ;;   0x0000..0x00FF : 16 x 16-byte bytecode instructions [op, a0, a1, a2]
  ;;   0x0100..0x010B : status [fuel_used:i32, mod_residual_nonzero:i32, halted_clean:i32]
  ;;   0x1000..0x3E73 : 21 x 141 i32 M_Delta mod 1000000007
  ;;   0x4000..0x469B : 3 x 141 i32 kernel generators K0, K1, K2 mod 1000000007
  ;;   0x8000..0x8233 : 141 i32 emitted candidate vector w (mod 1000000007 / signed small ints)
  (memory (export "memory") 4)

  (func $add_mod (param $a i64) (param $b i64) (result i64)
    (local $p i64)
    (local $s i64)
    (local.set $p (i64.const 1000000007))
    (local.set $s (i64.rem_s (i64.add (local.get $a) (local.get $b)) (local.get $p)))
    (if (i64.lt_s (local.get $s) (i64.const 0))
      (then (local.set $s (i64.add (local.get $s) (local.get $p)))))
    (local.get $s))

  (func $check_mod_kernel (result i32)
    (local $row i32)
    (local $col i32)
    (local $bad i32)
    (local $acc i64)
    (local $mval i64)
    (local $wval i64)
    (local $p i64)
    (local.set $p (i64.const 1000000007))
    (local.set $bad (i32.const 0))
    (local.set $row (i32.const 0))
    (block $r_done
      (loop $r_loop
        (br_if $r_done (i32.ge_u (local.get $row) (i32.const 21)))
        (local.set $acc (i64.const 0))
        (local.set $col (i32.const 0))
        (block $c_done
          (loop $c_loop
            (br_if $c_done (i32.ge_u (local.get $col) (i32.const 141)))
            (local.set $mval
              (i64.extend_i32_s
                (i32.load
                  (i32.add
                    (i32.const 0x1000)
                    (i32.shl
                      (i32.add (i32.mul (local.get $row) (i32.const 141)) (local.get $col))
                      (i32.const 2))))))
            (local.set $wval
              (i64.rem_s
                (i64.extend_i32_s
                  (i32.load (i32.add (i32.const 0x8000) (i32.shl (local.get $col) (i32.const 2)))))
                (local.get $p)))
            (if (i64.lt_s (local.get $wval) (i64.const 0))
              (then (local.set $wval (i64.add (local.get $wval) (local.get $p)))))
            (local.set $acc
              (i64.rem_s
                (i64.add (local.get $acc) (i64.mul (local.get $mval) (local.get $wval)))
                (local.get $p)))
            (local.set $col (i32.add (local.get $col) (i32.const 1)))
            (br $c_loop)))
        (if (i64.ne (local.get $acc) (i64.const 0))
          (then (local.set $bad (i32.add (local.get $bad) (i32.const 1)))))
        (local.set $row (i32.add (local.get $row) (i32.const 1)))
        (br $r_loop)))
    (local.get $bad))

  ;; Returns remaining fuel >= 0 on clean halt, or -1 on TRAP_OUT_OF_FUEL.
  (func (export "run_vm") (param $fuel i64) (result i64)
    (local $pc i32)
    (local $used i32)
    (local $addr i32)
    (local $op i32)
    (local $a0 i32)
    (local $a1 i32)
    (local $j i32)
    (local $base_k i32)
    (local $cur i64)
    (local $kv i64)
    (local $coeff i64)
    (local $nz i32)

    (i32.store (i32.const 0x0100) (i32.const 0))
    (i32.store (i32.const 0x0104) (i32.const -1))
    (i32.store (i32.const 0x0108) (i32.const 0))

    (local.set $pc (i32.const 0))
    (local.set $used (i32.const 0))

    (block $halt
      (loop $exec
        ;; Strict per-instruction fuel check: guarantees termination in <= fuel steps!
        (if (i64.le_s (local.get $fuel) (i64.const 0))
          (then
            (i32.store (i32.const 0x0100) (local.get $used))
            (i32.store (i32.const 0x0108) (i32.const 0))
            (return (i64.const -1))))
        (local.set $fuel (i64.sub (local.get $fuel) (i64.const 1)))
        (local.set $used (i32.add (local.get $used) (i32.const 1)))

        (if (i32.ge_u (local.get $pc) (i32.const 16))
          (then (br $halt)))

        (local.set $addr (i32.shl (local.get $pc) (i32.const 4)))
        (local.set $op (i32.load (local.get $addr)))
        (local.set $a0 (i32.load (i32.add (local.get $addr) (i32.const 4))))
        (local.set $a1 (i32.load (i32.add (local.get $addr) (i32.const 8))))

        ;; OP_NOP = 0
        (if (i32.eq (local.get $op) (i32.const 0))
          (then
            (local.set $pc (i32.add (local.get $pc) (i32.const 1)))
            (br $exec)))

        ;; OP_ZERO_VEC = 1
        (if (i32.eq (local.get $op) (i32.const 1))
          (then
            (local.set $j (i32.const 0))
            (block $z_done
              (loop $z_loop
                (br_if $z_done (i32.ge_u (local.get $j) (i32.const 141)))
                (i32.store (i32.add (i32.const 0x8000) (i32.shl (local.get $j) (i32.const 2))) (i32.const 0))
                (local.set $j (i32.add (local.get $j) (i32.const 1)))
                (br $z_loop)))
            (local.set $pc (i32.add (local.get $pc) (i32.const 1)))
            (br $exec)))

        ;; OP_ADD_KERNEL_GEN = 2 (a0 = gen_idx in 0..2, a1 = signed coeff)
        (if (i32.eq (local.get $op) (i32.const 2))
          (then
            (if (i32.lt_u (local.get $a0) (i32.const 3))
              (then
                (local.set $base_k (i32.add (i32.const 0x4000) (i32.mul (local.get $a0) (i32.const 564))))
                (local.set $coeff (i64.extend_i32_s (local.get $a1)))
                (local.set $j (i32.const 0))
                (block $k_done
                  (loop $k_loop
                    (br_if $k_done (i32.ge_u (local.get $j) (i32.const 141)))
                    (local.set $cur (i64.extend_i32_s (i32.load (i32.add (i32.const 0x8000) (i32.shl (local.get $j) (i32.const 2))))))
                    (local.set $kv (i64.extend_i32_s (i32.load (i32.add (local.get $base_k) (i32.shl (local.get $j) (i32.const 2))))))
                    (i32.store
                      (i32.add (i32.const 0x8000) (i32.shl (local.get $j) (i32.const 2)))
                      (i32.wrap_i64 (call $add_mod (local.get $cur) (i64.mul (local.get $coeff) (local.get $kv)))))
                    (local.set $j (i32.add (local.get $j) (i32.const 1)))
                    (br $k_loop)))))
            (local.set $pc (i32.add (local.get $pc) (i32.const 1)))
            (br $exec)))

        ;; OP_PERTURB_NOISY = 3 (a0 = idx 0..140, a1 = signed delta)
        (if (i32.eq (local.get $op) (i32.const 3))
          (then
            (if (i32.lt_u (local.get $a0) (i32.const 141))
              (then
                (local.set $cur (i64.extend_i32_s (i32.load (i32.add (i32.const 0x8000) (i32.shl (local.get $a0) (i32.const 2))))))
                (i32.store
                  (i32.add (i32.const 0x8000) (i32.shl (local.get $a0) (i32.const 2)))
                  (i32.wrap_i64 (call $add_mod (local.get $cur) (i64.extend_i32_s (local.get $a1)))))))
            (local.set $pc (i32.add (local.get $pc) (i32.const 1)))
            (br $exec)))

        ;; OP_LOOP_SPIN = 4 (unconditional jump to a0 — runaway loop test!)
        (if (i32.eq (local.get $op) (i32.const 4))
          (then
            (local.set $pc (local.get $a0))
            (br $exec)))

        ;; OP_CHECK_MOD_KERNEL = 5
        (if (i32.eq (local.get $op) (i32.const 5))
          (then
            (local.set $nz (call $check_mod_kernel))
            (i32.store (i32.const 0x0104) (local.get $nz))
            (local.set $pc (i32.add (local.get $pc) (i32.const 1)))
            (br $exec)))

        ;; OP_HALT_EMIT = 6
        (if (i32.eq (local.get $op) (i32.const 6))
          (then
            (i32.store (i32.const 0x0100) (local.get $used))
            (i32.store (i32.const 0x0108) (i32.const 1))
            (return (local.get $fuel))))

        ;; Unknown opcode -> advance safely
        (local.set $pc (i32.add (local.get $pc) (i32.const 1)))
        (br $exec)))

    (i32.store (i32.const 0x0100) (local.get $used))
    (i32.store (i32.const 0x0108) (i32.const 1))
    (local.get $fuel))
)
