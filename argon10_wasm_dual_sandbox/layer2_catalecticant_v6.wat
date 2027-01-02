(module
  ;; Layer 2 v6: Zero-Import {} Degree-12 Macaulay Gorenstein Catalecticant Verifier
  ;; Memory (10 pages = 640 KiB):
  ;;   0x001000..0x03E95B : T_{2,10} table (21 x 3003 i32 = 252,252 B)
  ;;   0x040000..0x07D95B : Assembled Catalecticant C_{2,10} (21 x 3003 i32)
  ;;   0x080000..0x0860AF : Socle vector lambda_12 (6188 i32 = 24,752 B)
  (memory (export "memory") 10)

  (func $norm_mod (param $x i64) (param $p i64) (result i64)
    (local $r i64)
    (local.set $r (i64.rem_s (local.get $x) (local.get $p)))
    (if (i64.lt_s (local.get $r) (i64.const 0))
      (then (local.set $r (i64.add (local.get $r) (local.get $p)))))
    (local.get $r))

  (func $mod_inv (param $a i64) (param $p i64) (result i64)
    (local $b i64) (local $e i64) (local $res i64)
    (local.set $b (call $norm_mod (local.get $a) (local.get $p)))
    (local.set $e (i64.sub (local.get $p) (i64.const 2)))
    (local.set $res (i64.const 1))
    (block $d
      (loop $l
        (br_if $d (i64.le_s (local.get $e) (i64.const 0)))
        (if (i64.ne (i64.and (local.get $e) (i64.const 1)) (i64.const 0))
          (then (local.set $res (i64.rem_s (i64.mul (local.get $res) (local.get $b)) (local.get $p)))))
        (local.set $b (i64.rem_s (i64.mul (local.get $b) (local.get $b)) (local.get $p)))
        (local.set $e (i64.shr_u (local.get $e) (i64.const 1)))
        (br $l)))
    (local.get $res))

  (func (export "assemble_and_rank_catalecticant")
    (param $rows i32) (param $cols i32) (param $p i64) (result i32)
    (local $tot i32) (local $k i32) (local $idx i32)
    (local $rk i32) (local $c i32) (local $r i32) (local $piv i32) (local $j i32)
    (local $tmp i32) (local $ro i32) (local $po i32) (local $inv i64) (local $f i64)
    (local $cur i64) (local $pv i64) (local $rj i32) (local $pj i32)

    ;; Assemble C[k] = lambda_12[T_{2,10}[k]] mod p directly in WASM memory
    (local.set $tot (i32.mul (local.get $rows) (local.get $cols)))
    (local.set $k (i32.const 0))
    (block $ad
      (loop $al
        (br_if $ad (i32.ge_u (local.get $k) (local.get $tot)))
        (local.set $idx (i32.load (i32.add (i32.const 0x001000) (i32.shl (local.get $k) (i32.const 2)))))
        (i32.store
          (i32.add (i32.const 0x040000) (i32.shl (local.get $k) (i32.const 2)))
          (i32.wrap_i64 (call $norm_mod
            (i64.extend_i32_s (i32.load (i32.add (i32.const 0x080000) (i32.shl (local.get $idx) (i32.const 2)))))
            (local.get $p))))
        (local.set $k (i32.add (local.get $k) (i32.const 1)))
        (br $al)))

    ;; Exact Gaussian elimination rank over F_p
    (local.set $rk (i32.const 0))
    (local.set $c (i32.const 0))
    (block $cd
      (loop $cl
        (br_if $cd (i32.ge_u (local.get $c) (local.get $cols)))
        (br_if $cd (i32.ge_u (local.get $rk) (local.get $rows)))
        (local.set $piv (i32.const -1))
        (local.set $r (local.get $rk))
        (block $fd
          (loop $fl
            (br_if $fd (i32.ge_u (local.get $r) (local.get $rows)))
            (if (i32.ne (i32.load (i32.add (i32.const 0x040000) (i32.shl (i32.add (i32.mul (local.get $r) (local.get $cols)) (local.get $c)) (i32.const 2)))) (i32.const 0))
              (then (local.set $piv (local.get $r)) (br $fd)))
            (local.set $r (i32.add (local.get $r) (i32.const 1)))
            (br $fl)))
        (if (i32.lt_s (local.get $piv) (i32.const 0))
          (then (local.set $c (i32.add (local.get $c) (i32.const 1))) (br $cl)))

        (local.set $ro (i32.mul (local.get $rk) (local.get $cols)))
        (if (i32.ne (local.get $piv) (local.get $rk))
          (then
            (local.set $po (i32.mul (local.get $piv) (local.get $cols)))
            (local.set $j (local.get $c))
            (block $sd
              (loop $sl
                (br_if $sd (i32.ge_u (local.get $j) (local.get $cols)))
                (local.set $tmp (i32.load (i32.add (i32.const 0x040000) (i32.shl (i32.add (local.get $ro) (local.get $j)) (i32.const 2)))))
                (i32.store (i32.add (i32.const 0x040000) (i32.shl (i32.add (local.get $ro) (local.get $j)) (i32.const 2)))
                  (i32.load (i32.add (i32.const 0x040000) (i32.shl (i32.add (local.get $po) (local.get $j)) (i32.const 2)))))
                (i32.store (i32.add (i32.const 0x040000) (i32.shl (i32.add (local.get $po) (local.get $j)) (i32.const 2))) (local.get $tmp))
                (local.set $j (i32.add (local.get $j) (i32.const 1)))
                (br $sl)))))

        (local.set $inv (call $mod_inv
          (i64.extend_i32_s (i32.load (i32.add (i32.const 0x040000) (i32.shl (i32.add (local.get $ro) (local.get $c)) (i32.const 2)))))
          (local.get $p)))
        (local.set $r (i32.add (local.get $rk) (i32.const 1)))
        (block $ed
          (loop $el
            (br_if $ed (i32.ge_u (local.get $r) (local.get $rows)))
            (local.set $po (i32.mul (local.get $r) (local.get $cols)))
            (local.set $f (i64.extend_i32_s (i32.load (i32.add (i32.const 0x040000) (i32.shl (i32.add (local.get $po) (local.get $c)) (i32.const 2))))))
            (if (i64.ne (local.get $f) (i64.const 0))
              (then
                (local.set $f (i64.rem_s (i64.mul (local.get $f) (local.get $inv)) (local.get $p)))
                (local.set $j (local.get $c))
                (block $jd
                  (loop $jl
                    (br_if $jd (i32.ge_u (local.get $j) (local.get $cols)))
                    (local.set $pj (i32.add (i32.const 0x040000) (i32.shl (i32.add (local.get $po) (local.get $j)) (i32.const 2))))
                    (local.set $rj (i32.add (i32.const 0x040000) (i32.shl (i32.add (local.get $ro) (local.get $j)) (i32.const 2))))
                    (local.set $pv (i64.extend_i32_s (i32.load (local.get $rj))))
                    (local.set $cur (call $norm_mod (i64.sub (i64.extend_i32_s (i32.load (local.get $pj))) (i64.rem_s (i64.mul (local.get $f) (local.get $pv)) (local.get $p))) (local.get $p)))
                    (i32.store (local.get $pj) (i32.wrap_i64 (local.get $cur)))
                    (local.set $j (i32.add (local.get $j) (i32.const 1)))
                    (br $jl)))))
            (local.set $r (i32.add (local.get $r) (i32.const 1)))
            (br $el)))
        (local.set $rk (i32.add (local.get $rk) (i32.const 1)))
        (local.set $c (i32.add (local.get $c) (i32.const 1)))
        (br $cl)))
    (local.get $rk))
)
