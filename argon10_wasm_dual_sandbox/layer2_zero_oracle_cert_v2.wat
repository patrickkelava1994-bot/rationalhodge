(module
  ;; Layer 2 v2: Zero-Oracle Implicit Algebraicity Certificate VM (WebAssembly MVP)
  ;; 200 pages = 12.8 MiB, ZERO imports {}, ZERO preloaded kernel/cycle/ideal tables!
  ;;
  ;; Reconstructs from PUBLIC (G' mod p, Sigma' mod p) alone:
  ;;   1. Exact partial derivatives dG'/dz_v (OP_DIFF_QUARTIC)
  ;;   2. Exact modular Macaulay apolarity nullspace ker(. * Sigma' : R_G(p) -> R_G(6+p))
  ;;      via full sparse-pivot Gaussian elimination on [J_G(6+p) | M_Sigma] (Rung 1 or 2)
  ;;   3. Canonical RREF ideal generators f_1..f_r mod p
  ;;   4. Exact minimum-pivot RREF containment cofactors q_1..q_r with sum q_k f_k == G' mod p
  ;;
  ;; Memory layout:
  ;;   0x000000..0x0001FF : 32 x 16 B bytecode [op, a0, a1, a2]
  ;;   0x000200..0x00022F : status [fuel_used, halted_clean, active_rung, ideal_rank,
  ;;                        cofactor_bad_rows, cert_emitted_valid, jac_rank, ideal_piv_mask,
  ;;                        cof_num_cols, cof_rank, reset_halted, mod_p_lo]
  ;;   0x001000 : DERIV4_TAB (126 x 6 x 2 i32 = 6048 B) -> (deg3_idx, exp_mult)
  ;;   0x003000 : T_4_3 (126 x 56 i32 = 28224 B)
  ;;   0x010000 : T_5_3 (252 x 56 i32 = 56448 B)
  ;;   0x026000 : T_1_6 (6 x 462 i32 = 11088 B)
  ;;   0x029000 : T_2_6 (21 x 462 i32 = 38808 B)
  ;;   0x033000 : T_1_3 (6 x 56 i32 = 1344 B)
  ;;   0x034000 : T_2_2 (21 x 21 i32 = 1764 B)
  ;;   0x040000 : G_prime[126] i32
  ;;   0x040400 : Sigma_prime[462] i32
  ;;   0x041000 : dG_prime[6 x 56] i32
  ;;   0x050000 : cert_ideal_rref (max 21 x 21 i32, row-major r x CS)
  ;;   0x051000 : cert_cofactors  (max 21 x 56 i32, row-major r x dim_q)
  ;;   0x054000 : cof_piv_cols[256] i32
  ;;   0x054400 : ap_piv_cols[32] i32
  ;;   0x054500 : ap_free_cols[32] i32
  ;;   0x054600 : jac_piv_of_row? compact apolarity buffer at 0x058000 (max 256 x 21 i32 = 21504 B)
  ;;   0x060000 : cofactor matrix buffer (max 126 x 257 i32 = 129,528 B < 0x090000)
  ;;   0x090000 : nz_col[2048] i32
  ;;   0x094000 : nz_val[2048] i32
  ;;   0x0A0000 : main elimination arena (1287 x 1533 i32 = 7,891,884 B < 0xC80000)
  (memory (export "memory") 200)

  (global $fuel_g (mut i64) (i64.const 0))
  (global $mod_p (mut i64) (i64.const 1000000007))

  (func $norm_mod (param $x i64) (result i64)
    (local $r i64)
    (local.set $r (i64.rem_s (local.get $x) (global.get $mod_p)))
    (if (i64.lt_s (local.get $r) (i64.const 0))
      (then (local.set $r (i64.add (local.get $r) (global.get $mod_p)))))
    (local.get $r))

  ;; Fermat modular inverse a^(p-2) mod p (works for any odd prime p < 2^31)
  (func $mod_inv (param $a i64) (result i64)
    (local $base i64)
    (local $exp i64)
    (local $res i64)
    (local.set $base (call $norm_mod (local.get $a)))
    (local.set $exp (i64.sub (global.get $mod_p) (i64.const 2)))
    (local.set $res (i64.const 1))
    (block $done
      (loop $lp
        (br_if $done (i64.le_s (local.get $exp) (i64.const 0)))
        (if (i64.ne (i64.and (local.get $exp) (i64.const 1)) (i64.const 0))
          (then
            (local.set $res (i64.rem_s (i64.mul (local.get $res) (local.get $base)) (global.get $mod_p)))))
        (local.set $base (i64.rem_s (i64.mul (local.get $base) (local.get $base)) (global.get $mod_p)))
        (local.set $exp (i64.shr_u (local.get $exp) (i64.const 1)))
        (br $lp)))
    (local.get $res))

  (func $zero_i32_region (param $base i32) (param $count i32)
    (local $i i32)
    (local.set $i (i32.const 0))
    (block $done
      (loop $lp
        (br_if $done (i32.ge_u (local.get $i) (local.get $count)))
        (i32.store (i32.add (local.get $base) (i32.shl (local.get $i) (i32.const 2))) (i32.const 0))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $lp))))

  (func $clear_cert
    (call $zero_i32_region (i32.const 0x050000) (i32.const 2048))
    (call $zero_i32_region (i32.const 0x054000) (i32.const 320))
    (i32.store (i32.const 0x0208) (i32.const 0))
    (i32.store (i32.const 0x020C) (i32.const 0))
    (i32.store (i32.const 0x0210) (i32.const -1))
    (i32.store (i32.const 0x0214) (i32.const 0))
    (i32.store (i32.const 0x0218) (i32.const 0))
    (i32.store (i32.const 0x021C) (i32.const 0))
    (i32.store (i32.const 0x0220) (i32.const 0))
    (i32.store (i32.const 0x0224) (i32.const 0))
    (i32.store (i32.const 0x0228) (i32.const 0)))

  ;; OP_DIFF_QUARTIC: compute dG_prime[v, deg3_idx] mod p from G_prime[0..125] and DERIV4_TAB
  (func $diff_quartic
    (local $m i32)
    (local $v i32)
    (local $gval i64)
    (local $tab i32)
    (local $d3 i32)
    (local $mult i32)
    (local $dst i32)
    (call $zero_i32_region (i32.const 0x041000) (i32.const 336))
    (local.set $m (i32.const 0))
    (block $mdone
      (loop $mlp
        (br_if $mdone (i32.ge_u (local.get $m) (i32.const 126)))
        (local.set $gval (call $norm_mod (i64.extend_i32_s (i32.load (i32.add (i32.const 0x040000) (i32.shl (local.get $m) (i32.const 2)))))))
        (if (i64.ne (local.get $gval) (i64.const 0))
          (then
            (local.set $v (i32.const 0))
            (block $vdone
              (loop $vlp
                (br_if $vdone (i32.ge_u (local.get $v) (i32.const 6)))
                ;; DERIV4_TAB entry: ((m*6 + v) * 2) * 4 = (m*6 + v) * 8
                (local.set $tab (i32.add (i32.const 0x001000) (i32.shl (i32.add (i32.mul (local.get $m) (i32.const 6)) (local.get $v)) (i32.const 3))))
                (local.set $d3 (i32.load (local.get $tab)))
                (local.set $mult (i32.load (i32.add (local.get $tab) (i32.const 4))))
                (if (i32.ne (local.get $mult) (i32.const 0))
                  (then
                    (local.set $dst (i32.add (i32.const 0x041000) (i32.shl (i32.add (i32.mul (local.get $v) (i32.const 56)) (local.get $d3)) (i32.const 2))))
                    (i32.store (local.get $dst)
                      (i32.wrap_i64 (call $norm_mod (i64.add (i64.extend_i32_s (i32.load (local.get $dst))) (i64.mul (local.get $gval) (i64.extend_i32_s (local.get $mult)))))))))
                (local.set $v (i32.add (local.get $v) (i32.const 1)))
                (br $vlp)))))
        (local.set $m (i32.add (local.get $m) (i32.const 1)))
        (br $mlp))))

  ;; Fuel-metered sparse-pivot modular Gaussian elimination (forward or full RREF).
  ;; Returns rank >= 0, or -1 if out of fuel.
  (func $elim_mod
    (param $base i32) (param $rows i32) (param $total_cols i32) (param $elim_cols i32) (param $full_rref i32)
    (result i32)
    (local $rank i32)
    (local $c i32)
    (local $r i32)
    (local $piv i32)
    (local $j i32)
    (local $tmp i32)
    (local $r_off i32)
    (local $p_off i32)
    (local $inv i64)
    (local $v i64)
    (local $f i64)
    (local $nnz i32)
    (local $k i32)
    (local $col_j i32)
    (local $val_j i64)
    (local $idx_addr i32)
    (local $cur i64)
    (local $p i64)
    (local $r_start i32)

    (local.set $p (global.get $mod_p))
    (local.set $rank (i32.const 0))
    (local.set $c (i32.const 0))
    (block $cdone
      (loop $clp
        (br_if $cdone (i32.ge_u (local.get $c) (local.get $elim_cols)))
        (br_if $cdone (i32.ge_u (local.get $rank) (local.get $rows)))

        ;; Charge fuel per pivot column
        (if (i64.le_s (global.get $fuel_g) (i64.const 0))
          (then (return (i32.const -1))))
        (global.set $fuel_g (i64.sub (global.get $fuel_g) (i64.const 1)))

        ;; Find pivot row >= rank with nonzero entry in col c
        (local.set $piv (i32.const -1))
        (local.set $r (local.get $rank))
        (block $fnd
          (loop $flp
            (br_if $fnd (i32.ge_u (local.get $r) (local.get $rows)))
            (if (i32.ne
                  (i32.load (i32.add (local.get $base)
                    (i32.shl (i32.add (i32.mul (local.get $r) (local.get $total_cols)) (local.get $c)) (i32.const 2))))
                  (i32.const 0))
              (then (local.set $piv (local.get $r)) (br $fnd)))
            (local.set $r (i32.add (local.get $r) (i32.const 1)))
            (br $flp)))

        (if (i32.lt_s (local.get $piv) (i32.const 0))
          (then (local.set $c (i32.add (local.get $c) (i32.const 1))) (br $clp)))

        ;; Swap rows rank <-> piv if needed
        (local.set $r_off (i32.mul (local.get $rank) (local.get $total_cols)))
        (if (i32.ne (local.get $piv) (local.get $rank))
          (then
            (local.set $p_off (i32.mul (local.get $piv) (local.get $total_cols)))
            (local.set $j (local.get $c))
            (block $sdone
              (loop $slp
                (br_if $sdone (i32.ge_u (local.get $j) (local.get $total_cols)))
                (local.set $tmp (i32.load (i32.add (local.get $base) (i32.shl (i32.add (local.get $r_off) (local.get $j)) (i32.const 2)))))
                (i32.store (i32.add (local.get $base) (i32.shl (i32.add (local.get $r_off) (local.get $j)) (i32.const 2)))
                  (i32.load (i32.add (local.get $base) (i32.shl (i32.add (local.get $p_off) (local.get $j)) (i32.const 2)))))
                (i32.store (i32.add (local.get $base) (i32.shl (i32.add (local.get $p_off) (local.get $j)) (i32.const 2))) (local.get $tmp))
                (local.set $j (i32.add (local.get $j) (i32.const 1)))
                (br $slp)))))

        ;; Normalize pivot row and collect sparse nonzero columns j >= c+1
        (local.set $inv
          (call $mod_inv
            (i64.extend_i32_s (i32.load (i32.add (local.get $base) (i32.shl (i32.add (local.get $r_off) (local.get $c)) (i32.const 2)))))))
        (i32.store (i32.add (local.get $base) (i32.shl (i32.add (local.get $r_off) (local.get $c)) (i32.const 2))) (i32.const 1))

        (local.set $nnz (i32.const 0))
        (local.set $j (i32.add (local.get $c) (i32.const 1)))
        (block $ndone
          (loop $nlp
            (br_if $ndone (i32.ge_u (local.get $j) (local.get $total_cols)))
            (local.set $idx_addr (i32.add (local.get $base) (i32.shl (i32.add (local.get $r_off) (local.get $j)) (i32.const 2))))
            (local.set $v (i64.extend_i32_s (i32.load (local.get $idx_addr))))
            (if (i64.ne (local.get $v) (i64.const 0))
              (then
                (local.set $v (call $norm_mod (i64.mul (local.get $v) (local.get $inv))))
                (i32.store (local.get $idx_addr) (i32.wrap_i64 (local.get $v)))
                (i32.store (i32.add (i32.const 0x090000) (i32.shl (local.get $nnz) (i32.const 2))) (local.get $j))
                (i32.store (i32.add (i32.const 0x094000) (i32.shl (local.get $nnz) (i32.const 2))) (i32.wrap_i64 (local.get $v)))
                (local.set $nnz (i32.add (local.get $nnz) (i32.const 1)))))
            (local.set $j (i32.add (local.get $j) (i32.const 1)))
            (br $nlp)))

        ;; Eliminate rows (0..rows-1 if full_rref, else rank+1..rows-1)
        (local.set $r_start (select (i32.const 0) (i32.add (local.get $rank) (i32.const 1)) (i32.ne (local.get $full_rref) (i32.const 0))))
        (local.set $r (local.get $r_start))
        (block $edone
          (loop $elp
            (br_if $edone (i32.ge_u (local.get $r) (local.get $rows)))
            (if (i32.ne (local.get $r) (local.get $rank))
              (then
                (local.set $p_off (i32.mul (local.get $r) (local.get $total_cols)))
                (local.set $f (i64.extend_i32_s (i32.load (i32.add (local.get $base) (i32.shl (i32.add (local.get $p_off) (local.get $c)) (i32.const 2))))))
                (if (i64.ne (local.get $f) (i64.const 0))
                  (then
                    (if (i64.le_s (global.get $fuel_g) (i64.const 0))
                      (then (return (i32.const -1))))
                    (global.set $fuel_g (i64.sub (global.get $fuel_g) (i64.const 1)))
                    (i32.store (i32.add (local.get $base) (i32.shl (i32.add (local.get $p_off) (local.get $c)) (i32.const 2))) (i32.const 0))
                    (local.set $k (i32.const 0))
                    (block $kdone
                      (loop $klp
                        (br_if $kdone (i32.ge_u (local.get $k) (local.get $nnz)))
                        (local.set $col_j (i32.load (i32.add (i32.const 0x090000) (i32.shl (local.get $k) (i32.const 2)))))
                        (local.set $val_j (i64.extend_i32_s (i32.load (i32.add (i32.const 0x094000) (i32.shl (local.get $k) (i32.const 2))))))
                        (local.set $idx_addr (i32.add (local.get $base) (i32.shl (i32.add (local.get $p_off) (local.get $col_j)) (i32.const 2))))
                        (local.set $cur (i64.sub (i64.extend_i32_s (i32.load (local.get $idx_addr))) (i64.rem_s (i64.mul (local.get $f) (local.get $val_j)) (local.get $p))))
                        (if (i64.lt_s (local.get $cur) (i64.const 0)) (then (local.set $cur (i64.add (local.get $cur) (local.get $p)))))
                        (i32.store (local.get $idx_addr) (i32.wrap_i64 (local.get $cur)))
                        (local.set $k (i32.add (local.get $k) (i32.const 1)))
                        (br $klp)))))))
            (local.set $r (i32.add (local.get $r) (i32.const 1)))
            (br $elp)))

        (local.set $rank (i32.add (local.get $rank) (i32.const 1)))
        (local.set $c (i32.add (local.get $c) (i32.const 1)))
        (br $clp)))
    (local.get $rank))

  ;; OP_EXTRACT_APOLAR_IDEAL(rung in {1, 2}):
  ;;   Builds [J_G(6+rung) | M_Sigma(6+rung)], eliminates J_G, reduces residual quotient matrix,
  ;;   extracts nullspace basis f_1..f_r, and row-reduces f_1..f_r into canonical RREF at 0x050000!
  (func $extract_apolar_ideal (param $rung i32) (result i32)
    (local $rows i32)
    (local $m_sh i32)
    (local $cj i32)
    (local $cs i32)
    (local $w i32)
    (local $t_sh_base i32)
    (local $t_sig_base i32)
    (local $v i32)
    (local $a i32)
    (local $b i32)
    (local $col i32)
    (local $row i32)
    (local $val i64)
    (local $addr i32)
    (local $rk_j i32)
    (local $rem_rows i32)
    (local $r i32)
    (local $c i32)
    (local $rk_ap i32)
    (local $n_free i32)
    (local $n_piv i32)
    (local $fc i32)
    (local $piv_mask i32)
    (local $k i32)
    (local $pr i32)
    (local $pc_idx i32)
    (local $negv i64)
    (local $rk_id i32)

    (if (i32.eq (local.get $rung) (i32.const 1))
      (then
        (local.set $rows (i32.const 792))
        (local.set $m_sh (i32.const 126))
        (local.set $cj (i32.const 756))
        (local.set $cs (i32.const 6))
        (local.set $t_sh_base (i32.const 0x003000))
        (local.set $t_sig_base (i32.const 0x026000)))
      (else
        (if (i32.eq (local.get $rung) (i32.const 2))
          (then
            (local.set $rows (i32.const 1287))
            (local.set $m_sh (i32.const 252))
            (local.set $cj (i32.const 1512))
            (local.set $cs (i32.const 21))
            (local.set $t_sh_base (i32.const 0x010000))
            (local.set $t_sig_base (i32.const 0x029000)))
          (else
            (return (i32.const 0))))))

    (i32.store (i32.const 0x0208) (local.get $rung))
    (i32.store (i32.const 0x020C) (i32.const 0))
    (i32.store (i32.const 0x0214) (i32.const 0))
    (local.set $w (i32.add (local.get $cj) (local.get $cs)))
    (call $zero_i32_region (i32.const 0x0A0000) (i32.mul (local.get $rows) (local.get $w)))

    ;; Fill J_G columns 0..CJ-1
    (local.set $v (i32.const 0))
    (block $vdone
      (loop $vlp
        (br_if $vdone (i32.ge_u (local.get $v) (i32.const 6)))
        (local.set $a (i32.const 0))
        (block $adone
          (loop $alp
            (br_if $adone (i32.ge_u (local.get $a) (local.get $m_sh)))
            (local.set $col (i32.add (i32.mul (local.get $v) (local.get $m_sh)) (local.get $a)))
            (local.set $b (i32.const 0))
            (block $bdone
              (loop $blp
                (br_if $bdone (i32.ge_u (local.get $b) (i32.const 56)))
                (local.set $val (i64.extend_i32_s (i32.load (i32.add (i32.const 0x041000) (i32.shl (i32.add (i32.mul (local.get $v) (i32.const 56)) (local.get $b)) (i32.const 2))))))
                (if (i64.ne (local.get $val) (i64.const 0))
                  (then
                    (local.set $row (i32.load (i32.add (local.get $t_sh_base) (i32.shl (i32.add (i32.mul (local.get $a) (i32.const 56)) (local.get $b)) (i32.const 2)))))
                    (local.set $addr (i32.add (i32.const 0x0A0000) (i32.shl (i32.add (i32.mul (local.get $row) (local.get $w)) (local.get $col)) (i32.const 2))))
                    (i32.store (local.get $addr) (i32.wrap_i64 (call $norm_mod (i64.add (i64.extend_i32_s (i32.load (local.get $addr))) (local.get $val)))))))
                (local.set $b (i32.add (local.get $b) (i32.const 1)))
                (br $blp)))
            (local.set $a (i32.add (local.get $a) (i32.const 1)))
            (br $alp)))
        (local.set $v (i32.add (local.get $v) (i32.const 1)))
        (br $vlp)))

    ;; Fill M_Sigma columns CJ..CJ+CS-1
    (local.set $a (i32.const 0))
    (block $sdone
      (loop $slp
        (br_if $sdone (i32.ge_u (local.get $a) (local.get $cs)))
        (local.set $col (i32.add (local.get $cj) (local.get $a)))
        (local.set $b (i32.const 0))
        (block $sbdone
          (loop $sblp
            (br_if $sbdone (i32.ge_u (local.get $b) (i32.const 462)))
            (local.set $val (call $norm_mod (i64.extend_i32_s (i32.load (i32.add (i32.const 0x040400) (i32.shl (local.get $b) (i32.const 2)))))))
            (if (i64.ne (local.get $val) (i64.const 0))
              (then
                (local.set $row (i32.load (i32.add (local.get $t_sig_base) (i32.shl (i32.add (i32.mul (local.get $a) (i32.const 462)) (local.get $b)) (i32.const 2)))))
                (local.set $addr (i32.add (i32.const 0x0A0000) (i32.shl (i32.add (i32.mul (local.get $row) (local.get $w)) (local.get $col)) (i32.const 2))))
                (i32.store (local.get $addr) (i32.wrap_i64 (call $norm_mod (i64.add (i64.extend_i32_s (i32.load (local.get $addr))) (local.get $val)))))))
            (local.set $b (i32.add (local.get $b) (i32.const 1)))
            (br $sblp)))
        (local.set $a (i32.add (local.get $a) (i32.const 1)))
        (br $slp)))

    ;; Forward eliminate Jacobian columns 0..CJ-1
    (local.set $rk_j (call $elim_mod (i32.const 0x0A0000) (local.get $rows) (local.get $w) (local.get $cj) (i32.const 0)))
    (if (i32.lt_s (local.get $rk_j) (i32.const 0)) (then (return (i32.const -1))))
    (i32.store (i32.const 0x0218) (local.get $rk_j))

    ;; Copy bottom (rows - rk_j) rows of Sigma columns into 0x058000
    (local.set $rem_rows (i32.sub (local.get $rows) (local.get $rk_j)))
    (if (i32.le_s (local.get $rem_rows) (i32.const 0))
      (then (return (i32.const 0))))
    (local.set $r (i32.const 0))
    (block $cdone2
      (loop $clp2
        (br_if $cdone2 (i32.ge_u (local.get $r) (local.get $rem_rows)))
        (local.set $c (i32.const 0))
        (block $ccdone
          (loop $cclp
            (br_if $ccdone (i32.ge_u (local.get $c) (local.get $cs)))
            (i32.store
              (i32.add (i32.const 0x058000) (i32.shl (i32.add (i32.mul (local.get $r) (local.get $cs)) (local.get $c)) (i32.const 2)))
              (i32.load (i32.add (i32.const 0x0A0000) (i32.shl (i32.add (i32.mul (i32.add (local.get $rk_j) (local.get $r)) (local.get $w)) (i32.add (local.get $cj) (local.get $c))) (i32.const 2)))))
            (local.set $c (i32.add (local.get $c) (i32.const 1)))
            (br $cclp)))
        (local.set $r (i32.add (local.get $r) (i32.const 1)))
        (br $clp2)))

    ;; Full RREF on quotient apolarity matrix (rem_rows x CS)
    (local.set $rk_ap (call $elim_mod (i32.const 0x058000) (local.get $rem_rows) (local.get $cs) (local.get $cs) (i32.const 1)))
    (if (i32.lt_s (local.get $rk_ap) (i32.const 0)) (then (return (i32.const -1))))
    (local.set $n_free (i32.sub (local.get $cs) (local.get $rk_ap)))
    (if (i32.le_s (local.get $n_free) (i32.const 0))
      (then
        (i32.store (i32.const 0x020C) (i32.const 0))
        (return (i32.const 0))))

    ;; Identify pivot and free columns of the quotient RREF
    (local.set $n_piv (i32.const 0))
    (local.set $n_free (i32.const 0))
    (local.set $c (i32.const 0))
    (block $pdone
      (loop $plp
        (br_if $pdone (i32.ge_u (local.get $c) (local.get $cs)))
        (if (i32.and
              (i32.lt_u (local.get $n_piv) (local.get $rk_ap))
              (i32.eq (i32.load (i32.add (i32.const 0x058000) (i32.shl (i32.add (i32.mul (local.get $n_piv) (local.get $cs)) (local.get $c)) (i32.const 2)))) (i32.const 1)))
          (then
            (i32.store (i32.add (i32.const 0x054400) (i32.shl (local.get $n_piv) (i32.const 2))) (local.get $c))
            (local.set $n_piv (i32.add (local.get $n_piv) (i32.const 1))))
          (else
            (i32.store (i32.add (i32.const 0x054500) (i32.shl (local.get $n_free) (i32.const 2))) (local.get $c))
            (local.set $n_free (i32.add (local.get $n_free) (i32.const 1)))))
        (local.set $c (i32.add (local.get $c) (i32.const 1)))
        (br $plp)))

    ;; Build canonical nullspace basis rows f_0..f_{n_free-1} at 0x050000
    (call $zero_i32_region (i32.const 0x050000) (i32.mul (local.get $n_free) (local.get $cs)))
    (local.set $k (i32.const 0))
    (block $kdone
      (loop $klp
        (br_if $kdone (i32.ge_u (local.get $k) (local.get $n_free)))
        (local.set $fc (i32.load (i32.add (i32.const 0x054500) (i32.shl (local.get $k) (i32.const 2)))))
        (i32.store (i32.add (i32.const 0x050000) (i32.shl (i32.add (i32.mul (local.get $k) (local.get $cs)) (local.get $fc)) (i32.const 2))) (i32.const 1))
        (local.set $pr (i32.const 0))
        (block $prdone
          (loop $prlp
            (br_if $prdone (i32.ge_u (local.get $pr) (local.get $n_piv)))
            (local.set $pc_idx (i32.load (i32.add (i32.const 0x054400) (i32.shl (local.get $pr) (i32.const 2)))))
            (local.set $val (i64.extend_i32_s (i32.load (i32.add (i32.const 0x058000) (i32.shl (i32.add (i32.mul (local.get $pr) (local.get $cs)) (local.get $fc)) (i32.const 2))))))
            (if (i64.ne (local.get $val) (i64.const 0))
              (then
                (local.set $negv (call $norm_mod (i64.sub (global.get $mod_p) (local.get $val))))
                (i32.store (i32.add (i32.const 0x050000) (i32.shl (i32.add (i32.mul (local.get $k) (local.get $cs)) (local.get $pc_idx)) (i32.const 2))) (i32.wrap_i64 (local.get $negv)))))
            (local.set $pr (i32.add (local.get $pr) (i32.const 1)))
            (br $prlp)))
        (local.set $k (i32.add (local.get $k) (i32.const 1)))
        (br $klp)))

    ;; Canonical RREF of the ideal basis f_0..f_{n_free-1} so ALL primes produce identical pivot mask!
    (local.set $rk_id (call $elim_mod (i32.const 0x050000) (local.get $n_free) (local.get $cs) (local.get $cs) (i32.const 1)))
    (if (i32.lt_s (local.get $rk_id) (i32.const 0)) (then (return (i32.const -1))))

    ;; Compute ideal_piv_mask
    (local.set $piv_mask (i32.const 0))
    (local.set $r (i32.const 0))
    (local.set $c (i32.const 0))
    (block $mdone
      (loop $mlp
        (br_if $mdone (i32.ge_u (local.get $c) (local.get $cs)))
        (br_if $mdone (i32.ge_u (local.get $r) (local.get $rk_id)))
        (if (i32.eq (i32.load (i32.add (i32.const 0x050000) (i32.shl (i32.add (i32.mul (local.get $r) (local.get $cs)) (local.get $c)) (i32.const 2)))) (i32.const 1))
          (then
            (local.set $piv_mask (i32.or (local.get $piv_mask) (i32.shl (i32.const 1) (local.get $c))))
            (local.set $r (i32.add (local.get $r) (i32.const 1)))))
        (local.set $c (i32.add (local.get $c) (i32.const 1)))
        (br $mlp)))

    (i32.store (i32.const 0x020C) (local.get $rk_id))
    (i32.store (i32.const 0x021C) (local.get $piv_mask))
    (i32.const 0))

  ;; OP_SOLVE_CONTAINMENT_COFACTORS:
  ;;   Builds 126 x (r * dim_q + 1) matrix [sum_k q_k f_k | G'] mod p, runs full RREF,
  ;;   extracts canonical minimum-pivot solution q_k, writes to 0x051000, and checks
  ;;   exact residual G' - sum_k q_k f_k == 0 mod p across all 126 quartic monomials!
  (func $solve_cofactors (result i32)
    (local $rung i32)
    (local $r_id i32)
    (local $cs i32)
    (local $dq i32)
    (local $t_base i32)
    (local $ncof i32)
    (local $w i32)
    (local $k i32)
    (local $jq i32)
    (local $if i32)
    (local $col i32)
    (local $row i32)
    (local $fv i64)
    (local $addr i32)
    (local $rk i32)
    (local $r i32)
    (local $c i32)
    (local $bad i32)
    (local $acc i64)
    (local $qv i64)

    (local.set $rung (i32.load (i32.const 0x0208)))
    (local.set $r_id (i32.load (i32.const 0x020C)))
    (if (i32.le_s (local.get $r_id) (i32.const 0))
      (then
        (i32.store (i32.const 0x0210) (i32.const -1))
        (i32.store (i32.const 0x0214) (i32.const 0))
        (return (i32.const 0))))

    (if (i32.eq (local.get $rung) (i32.const 1))
      (then
        (local.set $cs (i32.const 6))
        (local.set $dq (i32.const 56))
        (local.set $t_base (i32.const 0x033000)))
      (else
        (local.set $cs (i32.const 21))
        (local.set $dq (i32.const 21))
        (local.set $t_base (i32.const 0x034000))))

    ;; Cap ncof to keep cofactor buffer safely within 126 x 257 (if r_id*dq > 256, refuse)
    (local.set $ncof (i32.mul (local.get $r_id) (local.get $dq)))
    (if (i32.gt_u (local.get $ncof) (i32.const 256))
      (then
        (i32.store (i32.const 0x0210) (i32.const 126))
        (i32.store (i32.const 0x0214) (i32.const 0))
        (return (i32.const 0))))

    (local.set $w (i32.add (local.get $ncof) (i32.const 1)))
    (call $zero_i32_region (i32.const 0x060000) (i32.mul (i32.const 126) (local.get $w)))
    (i32.store (i32.const 0x0220) (local.get $ncof))

    ;; Fill multiplication columns
    (local.set $k (i32.const 0))
    (block $kdone
      (loop $klp
        (br_if $kdone (i32.ge_u (local.get $k) (local.get $r_id)))
        (local.set $jq (i32.const 0))
        (block $jdone
          (loop $jlp
            (br_if $jdone (i32.ge_u (local.get $jq) (local.get $dq)))
            (local.set $col (i32.add (i32.mul (local.get $k) (local.get $dq)) (local.get $jq)))
            (local.set $if (i32.const 0))
            (block $idone
              (loop $ilp
                (br_if $idone (i32.ge_u (local.get $if) (local.get $cs)))
                (local.set $fv (i64.extend_i32_s (i32.load (i32.add (i32.const 0x050000) (i32.shl (i32.add (i32.mul (local.get $k) (local.get $cs)) (local.get $if)) (i32.const 2))))))
                (if (i64.ne (local.get $fv) (i64.const 0))
                  (then
                    (local.set $row
                      (select
                        (i32.load (i32.add (local.get $t_base) (i32.shl (i32.add (i32.mul (local.get $if) (local.get $dq)) (local.get $jq)) (i32.const 2))))
                        (i32.load (i32.add (local.get $t_base) (i32.shl (i32.add (i32.mul (local.get $jq) (local.get $cs)) (local.get $if)) (i32.const 2))))
                        (i32.eq (local.get $rung) (i32.const 1))))
                    (local.set $addr (i32.add (i32.const 0x060000) (i32.shl (i32.add (i32.mul (local.get $row) (local.get $w)) (local.get $col)) (i32.const 2))))
                    (i32.store (local.get $addr) (i32.wrap_i64 (call $norm_mod (i64.add (i64.extend_i32_s (i32.load (local.get $addr))) (local.get $fv)))))))
                (local.set $if (i32.add (local.get $if) (i32.const 1)))
                (br $ilp)))
            (local.set $jq (i32.add (local.get $jq) (i32.const 1)))
            (br $jlp)))
        (local.set $k (i32.add (local.get $k) (i32.const 1)))
        (br $klp)))

    ;; RHS column = G_prime[0..125] mod p
    (local.set $r (i32.const 0))
    (block $rdone
      (loop $rlp
        (br_if $rdone (i32.ge_u (local.get $r) (i32.const 126)))
        (i32.store
          (i32.add (i32.const 0x060000) (i32.shl (i32.add (i32.mul (local.get $r) (local.get $w)) (local.get $ncof)) (i32.const 2)))
          (i32.wrap_i64 (call $norm_mod (i64.extend_i32_s (i32.load (i32.add (i32.const 0x040000) (i32.shl (local.get $r) (i32.const 2))))))))
        (local.set $r (i32.add (local.get $r) (i32.const 1)))
        (br $rlp)))

    ;; Full RREF on [F_mul | G'] (126 x (ncof + 1))
    (local.set $rk (call $elim_mod (i32.const 0x060000) (i32.const 126) (local.get $w) (local.get $ncof) (i32.const 1)))
    (if (i32.lt_s (local.get $rk) (i32.const 0)) (then (return (i32.const -1))))
    (i32.store (i32.const 0x0224) (local.get $rk))

    ;; Extract canonical minimum-pivot solution into 0x051000
    (call $zero_i32_region (i32.const 0x051000) (local.get $ncof))
    (call $zero_i32_region (i32.const 0x054000) (i32.const 256))
    (local.set $r (i32.const 0))
    (local.set $c (i32.const 0))
    (block $xdone
      (loop $xlp
        (br_if $xdone (i32.ge_u (local.get $c) (local.get $ncof)))
        (br_if $xdone (i32.ge_u (local.get $r) (local.get $rk)))
        (if (i32.eq (i32.load (i32.add (i32.const 0x060000) (i32.shl (i32.add (i32.mul (local.get $r) (local.get $w)) (local.get $c)) (i32.const 2)))) (i32.const 1))
          (then
            (i32.store (i32.add (i32.const 0x054000) (i32.shl (local.get $r) (i32.const 2))) (local.get $c))
            (i32.store (i32.add (i32.const 0x051000) (i32.shl (local.get $c) (i32.const 2)))
              (i32.load (i32.add (i32.const 0x060000) (i32.shl (i32.add (i32.mul (local.get $r) (local.get $w)) (local.get $ncof)) (i32.const 2)))))
            (local.set $r (i32.add (local.get $r) (i32.const 1)))))
        (local.set $c (i32.add (local.get $c) (i32.const 1)))
        (br $xlp)))

    ;; Consistency check: any row >= rk with nonzero RHS means G' NOT in span(f_1..f_r)!
    (local.set $bad (i32.const 0))
    (local.set $r (local.get $rk))
    (block $bdone2
      (loop $blp2
        (br_if $bdone2 (i32.ge_u (local.get $r) (i32.const 126)))
        (if (i32.ne (i32.load (i32.add (i32.const 0x060000) (i32.shl (i32.add (i32.mul (local.get $r) (local.get $w)) (local.get $ncof)) (i32.const 2)))) (i32.const 0))
          (then (local.set $bad (i32.add (local.get $bad) (i32.const 1)))))
        (local.set $r (i32.add (local.get $r) (i32.const 1)))
        (br $blp2)))

    (i32.store (i32.const 0x0210) (local.get $bad))
    (i32.store (i32.const 0x0214) (select (i32.const 1) (i32.const 0) (i32.eqz (local.get $bad))))
    (i32.const 0))

  ;; Main VM loop.
  ;; Bytecode opcodes:
  ;;   0 = OP_NOP
  ;;   1 = OP_CLEAR_CERT
  ;;   2 = OP_DIFF_QUARTIC
  ;;   3 = OP_EXTRACT_APOLAR_IDEAL (a0 = rung 1 or 2)
  ;;   4 = OP_MOD_NEURON_PERTURB_IDEAL (a0 = idx, a1 = signed delta mod p)
  ;;   5 = OP_SOLVE_CONTAINMENT_COFACTORS
  ;;   6 = OP_LOOP_JMP_IF_EMPTY (a0 = target_pc; jumps if ideal_rank == 0)
  ;;   7 = OP_HALT_EMIT_CERT
  ;;   8 = OP_HALT_RESET
  (func (export "run_vm") (param $fuel i64) (param $mod_p_arg i64) (result i64)
    (local $pc i32)
    (local $used i32)
    (local $addr i32)
    (local $op i32)
    (local $a0 i32)
    (local $a1 i32)
    (local $rc i32)
    (local $cur i64)

    (global.set $fuel_g (local.get $fuel))
    (global.set $mod_p (local.get $mod_p_arg))
    (i32.store (i32.const 0x0200) (i32.const 0))
    (i32.store (i32.const 0x0204) (i32.const 0))
    (i32.store (i32.const 0x022C) (i32.wrap_i64 (local.get $mod_p_arg)))

    (local.set $pc (i32.const 0))
    (local.set $used (i32.const 0))

    (block $halt
      (loop $exec
        (if (i64.le_s (global.get $fuel_g) (i64.const 0))
          (then
            (i32.store (i32.const 0x0200) (local.get $used))
            (i32.store (i32.const 0x0204) (i32.const 0))
            (return (i64.const -1))))
        (global.set $fuel_g (i64.sub (global.get $fuel_g) (i64.const 1)))
        (local.set $used (i32.add (local.get $used) (i32.const 1)))

        (if (i32.ge_u (local.get $pc) (i32.const 32)) (then (br $halt)))
        (local.set $addr (i32.shl (local.get $pc) (i32.const 4)))
        (local.set $op (i32.load (local.get $addr)))
        (local.set $a0 (i32.load (i32.add (local.get $addr) (i32.const 4))))
        (local.set $a1 (i32.load (i32.add (local.get $addr) (i32.const 8))))

        ;; 0: NOP
        (if (i32.eq (local.get $op) (i32.const 0))
          (then (local.set $pc (i32.add (local.get $pc) (i32.const 1))) (br $exec)))

        ;; 1: CLEAR_CERT
        (if (i32.eq (local.get $op) (i32.const 1))
          (then (call $clear_cert) (local.set $pc (i32.add (local.get $pc) (i32.const 1))) (br $exec)))

        ;; 2: DIFF_QUARTIC
        (if (i32.eq (local.get $op) (i32.const 2))
          (then (call $diff_quartic) (local.set $pc (i32.add (local.get $pc) (i32.const 1))) (br $exec)))

        ;; 3: EXTRACT_APOLAR_IDEAL
        (if (i32.eq (local.get $op) (i32.const 3))
          (then
            (local.set $rc (call $extract_apolar_ideal (local.get $a0)))
            (if (i32.lt_s (local.get $rc) (i32.const 0))
              (then (i32.store (i32.const 0x0200) (local.get $used)) (return (i64.const -1))))
            (local.set $pc (i32.add (local.get $pc) (i32.const 1)))
            (br $exec)))

        ;; 4: MOD_NEURON_PERTURB_IDEAL (perturbs cert_ideal_rref[a0] by a1 mod p)
        (if (i32.eq (local.get $op) (i32.const 4))
          (then
            (if (i32.and (i32.ne (local.get $a1) (i32.const 0)) (i32.gt_s (i32.load (i32.const 0x020C)) (i32.const 0)))
              (then
                (local.set $cur (i64.extend_i32_s (i32.load (i32.add (i32.const 0x050000) (i32.shl (local.get $a0) (i32.const 2))))))
                (i32.store (i32.add (i32.const 0x050000) (i32.shl (local.get $a0) (i32.const 2)))
                  (i32.wrap_i64 (call $norm_mod (i64.add (local.get $cur) (i64.extend_i32_s (local.get $a1))))))))
            (local.set $pc (i32.add (local.get $pc) (i32.const 1)))
            (br $exec)))

        ;; 5: SOLVE_CONTAINMENT_COFACTORS
        (if (i32.eq (local.get $op) (i32.const 5))
          (then
            (local.set $rc (call $solve_cofactors))
            (if (i32.lt_s (local.get $rc) (i32.const 0))
              (then (i32.store (i32.const 0x0200) (local.get $used)) (return (i64.const -1))))
            (local.set $pc (i32.add (local.get $pc) (i32.const 1)))
            (br $exec)))

        ;; 6: LOOP_JMP_IF_EMPTY
        (if (i32.eq (local.get $op) (i32.const 6))
          (then
            (if (i32.eqz (i32.load (i32.const 0x020C)))
              (then (local.set $pc (local.get $a0)))
              (else (local.set $pc (i32.add (local.get $pc) (i32.const 1)))))
            (br $exec)))

        ;; 7: HALT_EMIT_CERT
        (if (i32.eq (local.get $op) (i32.const 7))
          (then
            (i32.store (i32.const 0x0200) (local.get $used))
            (i32.store (i32.const 0x0204) (i32.const 1))
            (return (global.get $fuel_g))))

        ;; 8: HALT_RESET
        (if (i32.eq (local.get $op) (i32.const 8))
          (then
            (i32.store (i32.const 0x0200) (local.get $used))
            (i32.store (i32.const 0x0204) (i32.const 1))
            (i32.store (i32.const 0x0228) (i32.const 1))
            (return (global.get $fuel_g))))

        (local.set $pc (i32.add (local.get $pc) (i32.const 1)))
        (br $exec)))

    (i32.store (i32.const 0x0200) (local.get $used))
    (i32.store (i32.const 0x0204) (i32.const 1))
    (global.get $fuel_g))
)
