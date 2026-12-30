# Two-Layer WASM Hodge Turing-Machine Sandbox — v1 & v2 Zero-Oracle Specification

This directory contains **both**:
1. **v1 Proof-of-Concept** (`layer1_selfmod_net.wat`, `layer2_hodge_vm.wat`, `orchestrate_dual_wasm_hodge.py`): fixed `K₀..K₂` basis test against the exact `5,105`-digit `21 × 141` Griffiths matrix `M_Δ`.
2. **v2 Zero-Oracle Dual-Bypass & Forced Implicit Certificate Suite** (`layer1_bypass_sanity_v2.wat`, `layer2_zero_oracle_cert_v2.wat`, `wasm_zero_oracle_runner.mjs`, `orchestrate_zero_oracle_wasm_hodge.py`):
   - **Zero preloaded kernel, ideal, or cycle tables** and **zero WebAssembly imports `{}`**.
   - **Clean-Room Tiny-Seed Mode** (`layer1_bypass_sanity_v2.wasm` = `1,810 B`, `layer2_zero_oracle_cert_v2.wasm` = `3,384 B`, seed = `8 B` ⇒ `B_total = 41,616 bits`).
   - **Freeze-Hash-Then-Scramble (`SL₆(ℤ)`):** `SHA-256(l1.wasm ‖ l2.wasm ‖ seed)` is locked *before* generating the `20` scrambled quartic challenges (`6` planes `P²` + `14` non-CI scrolls `S(2,2)`), and the compressed witness bit-count strictly exceeds `B_total`.
   - **Master PyTorch Harness (`Argon-10`):** Flashes programmable `256`-entry Q16.16 `Siegert–Padé–Gabor` activation LUT into `0x1000..0x13FF`, monitors cone-guarded plasticity `<g_mod, g_true> ≥ c_cone · ‖g_true‖²`, and triggers mandatory `sanity_bit` resets.

---

## 1. Layer 1 v2 Linear Memory (`layer1_bypass_sanity_v2.wasm`, 2 pages = `128 KiB`, `{}` imports)

| Address | Size | Contents |
|---|---|---|
| `0x0000..0x0FFF` | `4,096 B` | Active `32 × 32 × i32` weight matrix `W` |
| `0x1000..0x13FF` | `1,024 B` | Programmable `256 × i32` Q16.16 activation LUT (`act_lut[256]`) |
| `0x1400..0x147F` | `128 B` | Recurrent hidden state `h[32]` |
| `0x1800..0x187F` | `128 B` | **Fenced Read-Only Raw Signal Bypass `x_raw[32]`** (never written internally; verified via `raw_bypass_fnv1a()`) |
| `0x1880..0x18FF` | `128 B` | Modified neural bus `x_mod[32]` |
| `0x1900..0x197F` | `128 B` | Fused dual-bypass output `y_out[32] = x_raw + ((gate · x_mod) >> 16)` |
| `0x2000..0x347F` | `5,248 B` | Clean baseline snapshot (`W₀`, `act_lut₀`, `h₀`) |
| `0x4000..0x41FF` | `512 B` | Emitted `32 × 16 B` Layer-2 bytecode tape |
| `0x5000` | `4 B` | `noise_override_bp` (`0..10000`; `10000` ⇒ zero noise) |
| `0x5004` | `4 B` | `rng_state` (xorshift32) |
| `0x5008` | `4 B` | `bypass_gate_q16` (default `32768 = 0.5`) |
| `0x500C` | `4 B` | **`sanity_bit`** (`1 = SANE`, `0 = FAULT`) |
| `0x5010` | `4 B` | **`mod_neuron_out`** (continuous self-modification head) |
| `0x5014` | `4 B` | `sanity_override_flag` (`1` when overridden by host/cone-guard) |
| `0x5018` | `4 B` | `reset_counter` (increments on every mandatory hard reset) |

---

## 2. Layer 2 v2 Linear Memory (`layer2_zero_oracle_cert_v2.wasm`, 200 pages = `12.8 MiB`, `{}` imports)

| Address | Contents |
|---|---|
| `0x000000..0x0001FF` | `32 × 16 B` bytecode `[op, a0, a1, a2]` |
| `0x000200..0x00022F` | Status (`fuel_used`, `halted_clean`, `active_rung`, `ideal_rank`, `cofactor_bad_rows`, `cert_emitted_valid`, `jac_rank`, `ideal_piv_mask`, `cof_num_cols`, `cof_rank`, `reset_halted`, `mod_p`) |
| `0x001000..0x03FFFF` | Universal `ℙ⁵` polynomial multiplication & derivative tables (`DERIV4_TAB`, `T_4_3`, `T_5_3`, `T_1_6`, `T_2_6`, `T_1_3`, `T_2_2`) |
| `0x040000..0x041FFF` | Public problem input per run: `G_prime[126]`, `Sigma_prime[462]`, computed `dG_prime[6×56]` |
| `0x050000..0x054600` | **Forced Implicit Certificate Output Tape `𝒞`:** canonical RREF `f_1..f_r` (`0x050000`), minimum-pivot RREF cofactors `q_1..q_r` (`0x051000`), pivot metadata |
| `0x058000..0x8FFFFF` | Compact quotient buffer, cofactor buffer, sparse pivot lists, dense elimination arena (`1287 × 1533 × 4 B`) |

### Layer 2 v2 Opcodes
- `0`: `OP_NOP`
- `1`: `OP_CLEAR_CERT`
- `2`: `OP_DIFF_QUARTIC`
- `3`: `OP_EXTRACT_APOLAR_IDEAL(rung)` (`rung ∈ {1, 2}`: exact modular `[J_G(6+rung) | M_Sigma]` elimination + canonical RREF nullspace)
- `4`: `OP_MOD_NEURON_PERTURB_IDEAL(idx, delta)` (`delta = 0` when `noise_override_bp = 10000`)
- `5`: `OP_SOLVE_CONTAINMENT_COFACTORS` (`G' - ∑ q_k f_k == 0 mod p` across all `126` monomials)
- `6`: `OP_LOOP_JMP_IF_EMPTY(target_pc)` (runaway fuel-trap test)
- `7`: `OP_HALT_EMIT_CERT`
- `8`: `OP_HALT_RESET`

---

## 3. Lean 4 Correctness & Anti-Oracle Certificates

Verified with `0` warnings and strictly standard axioms `[propext, Classical.choice, Quot.sound]` in `WasmZeroOracleBypassSanityAndImplicitCertBridge.lean`:
1. `pigeonhole_anti_encrypted_oracle_input_dependence`
2. `fenced_dual_signal_bypass_injectivity_and_recovery`
3. `sanity_bit_fault_or_override_mandatory_hard_reset`
4. `cone_guarded_plasticity_strict_descent_vs_sign_flip_cheat`
5. `forced_implicit_certificate_algebraicity_soundness_and_hodge_iff`

*(Honest scope boundary: Tier-A verification proves exact `ℚ[z]` algebraicity of each emitted instance certificate `𝒞`. Universal completeness for all smooth projective `(X, γ)` remains logically equivalent to the open Clay Hodge Conjecture with an effective degree bound.)*
