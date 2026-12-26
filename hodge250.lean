import Mathlib

namespace HumbertH8KummerK3QuarticEndomorphism

/-- Hudson's quartic polynomial `K(X₀, X₁, X₂, X₃; A, B, C, D)` cutting out `Km(Jac(C)) ⊂ ℙ³`. -/
def hudsonK {K : Type*} [CommRing K] (A B C D x0 x1 x2 x3 : K) : K :=
  (x0 ^ 4 + x1 ^ 4 + x2 ^ 4 + x3 ^ 4) + 2 * D * x0 * x1 * x2 * x3
    - A * (x0 ^ 2 * x1 ^ 2 + x2 ^ 2 * x3 ^ 2)
    - B * (x0 ^ 2 * x2 ^ 2 + x1 ^ 2 * x3 ^ 2)
    - C * (x0 ^ 2 * x3 ^ 2 + x1 ^ 2 * x2 ^ 2)

/-- **Theorem 1 (Hudson's Universal Kummer Quartic Identity `A² + B² + C² + ABC - D² = 4`):**
    For ALL theta-nullwerte `(a, b, c, d)` over any `Field K` with non-vanishing Hudson denominators,
    the quartic coefficients `(A, B, C, D)` obey Hudson's exact syzygy identically! -/
theorem hudson_kummer_universal_quartic_relation
    {K : Type*} [Field K] (a b c d : K)
    (hd1 : a ^ 2 * b ^ 2 - c ^ 2 * d ^ 2 ≠ 0)
    (hd2 : a ^ 2 * c ^ 2 - b ^ 2 * d ^ 2 ≠ 0)
    (hd3 : a ^ 2 * d ^ 2 - b ^ 2 * c ^ 2 ≠ 0) :
    let d1 := a ^ 2 * b ^ 2 - c ^ 2 * d ^ 2
    let d2 := a ^ 2 * c ^ 2 - b ^ 2 * d ^ 2
    let d3 := a ^ 2 * d ^ 2 - b ^ 2 * c ^ 2
    let A := (a ^ 4 + b ^ 4 - c ^ 4 - d ^ 4) / d1
    let B := (a ^ 4 - b ^ 4 + c ^ 4 - d ^ 4) / d2
    let C := (a ^ 4 - b ^ 4 - c ^ 4 + d ^ 4) / d3
    let D := a * b * c * d * (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) * (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) *
             (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / (d1 * d2 * d3)
    A ^ 2 + B ^ 2 + C ^ 2 + A * B * C - D ^ 2 - 4 = 0 := by
  intro d1 d2 d3 A B C D
  dsimp only [A, B, C, D, d1, d2, d3]
  field_simp [hd1, hd2, hd3]
  ring

/-- **Theorem 2 (Duplication Collapse of the `hodge247` Göpel Quadric on `H_8`):**
    Under the level-2 duplication map `(v₀, v₁, v₂, v₃) = (a²±b²±c²±d²)`, the Humbert `H_8`
    Göpel quadric `4 v₀ v₁ = (v₂ + v₃)²` collapses directly to `(2 a c - (b² + d²))(2 a c + (b² + d²)) = 0`! -/
theorem humbert_H8_duplication_theta_nullwert_collapse
    {K : Type*} [CommRing K] (a b c d : K) :
    let v0 := a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2
    let v1 := a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2
    let v2 := a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2
    let v3 := a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2
    4 * v0 * v1 - (v2 + v3) ^ 2 =
      4 * (2 * a * c - (b ^ 2 + d ^ 2)) * (2 * a * c + (b ^ 2 + d ^ 2)) := by
  intro v0 v1 v2 v3
  dsimp only [v0, v1, v2, v3]
  ring

/-- **Theorem 3 (Projective Fixed-Origin Node Law for `Φ_{√2}` on `H_8`):**
    On the Humbert `H_8` locus `b² + d² = 2 a c`, the explicit degree-2 Kummer K3 map `Φ_{√2}`
    scales the Kummer origin node `(a, b, c, d)` by the uniform factor `(b² - d²)(a² - c²)`! -/
theorem humbert_H8_phi_sqrt2_fixes_origin_node
    {K : Type*} [CommRing K] (a b c d : K) (hH8 : b ^ 2 + d ^ 2 = 2 * a * c) :
    let mu := b ^ 2 - d ^ 2
    let nu := 2 * (a ^ 2 - c ^ 2)
    let lam := (b ^ 2 - d ^ 2) * (a ^ 2 - c ^ 2)
    (mu * (a * (a ^ 2 + c ^ 2) - c * (b ^ 2 + d ^ 2)) = lam * a) ∧
    (nu * (b * (a * c) - d * (b * d)) = lam * b) ∧
    (mu * (-c * (a ^ 2 + c ^ 2) + a * (b ^ 2 + d ^ 2)) = lam * c) ∧
    (nu * (-d * (a * c) + b * (b * d)) = lam * d) := by
  intro mu nu lam
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [mu, nu, lam]
  · linear_combination -c * (b ^ 2 - d ^ 2) * hH8
  · linear_combination -b * (a ^ 2 - c ^ 2) * hH8
  · linear_combination a * (b ^ 2 - d ^ 2) * hH8
  · linear_combination d * (a ^ 2 - c ^ 2) * hH8

private lemma kummer_master_quartic_assembly
    {K : Type*} [CommRing K]
    (a b c d mu nu A B C D lc x0 x1 x2 x3 : K)
    (h01 : mu ^ 4 * (-B * a ^ 2 * c ^ 2 + a ^ 4 + c ^ 4) = lc)
    (h02 : 2 * a * c * mu ^ 4 * (B - 2) * (a ^ 2 + c ^ 2) = -lc * (A + C))
    (h03 : -mu ^ 4 * (B * a ^ 4 + 4 * B * a ^ 2 * c ^ 2 + B * c ^ 4 - 12 * a ^ 2 * c ^ 2) =
      lc * (A * C + 2))
    (h04 : nu ^ 4 * (-B * b ^ 2 * d ^ 2 + (b ^ 2) ^ 2 + (d ^ 2) ^ 2) = lc * (B + 2) ^ 2)
    (h05 : 2 * (b * d) * nu ^ 4 * (B - 2) * (b ^ 2 + d ^ 2) = -4 * D * lc * (B + 2))
    (h06 : -nu ^ 4 * (B * (b ^ 2) ^ 2 + 4 * B * b ^ 2 * d ^ 2 + B * (d ^ 2) ^ 2 - 12 * b ^ 2 * d ^ 2) =
      -2 * lc * (2 * A ^ 2 - 4 * A * C - B ^ 2 - 4 * B + 2 * C ^ 2 - 2 * D ^ 2 - 4))
    (h07 : -mu ^ 2 * nu ^ 2 * (A * a ^ 2 * b ^ 2 + A * c ^ 2 * d ^ 2 + C * a ^ 2 * d ^ 2 + C * b ^ 2 * c ^ 2 -
      2 * D * a * b * c * d) = -2 * lc * (B + 2))
    (h08 : -mu ^ 2 * nu ^ 2 * (A * a ^ 2 * d ^ 2 + A * b ^ 2 * c ^ 2 + C * a ^ 2 * b ^ 2 + C * c ^ 2 * d ^ 2 -
      2 * D * a * b * c * d) = lc * (A ^ 2 - 2 * A * C - 2 * B + C ^ 2 - 4))
    (h09 : 2 * mu ^ 2 * nu ^ 2 * (A * a ^ 2 * b * d + A * b * c ^ 2 * d + C * a ^ 2 * b * d +
      C * b * c ^ 2 * d - D * a * b ^ 2 * c - D * a * c * d ^ 2) = 4 * D * lc)
    (h10 : -2 * mu ^ 2 * nu ^ 2 * (-A * a * b ^ 2 * c - A * a * c * d ^ 2 - C * a * b ^ 2 * c -
      C * a * c * d ^ 2 + D * a ^ 2 * b * d + D * b * c ^ 2 * d) = lc * (A + C) * (B + 2))
    (h11 : 2 * mu ^ 2 * nu ^ 2 * (-4 * A * a * b * c * d - 4 * C * a * b * c * d +
      D * a ^ 2 * b ^ 2 + D * a ^ 2 * d ^ 2 + D * b ^ 2 * c ^ 2 + D * c ^ 2 * d ^ 2) = -2 * D * lc * (A + C)) :
    4 * hudsonK A B C D
          (mu * (a * (x0 ^ 2 + x2 ^ 2) - c * (x1 ^ 2 + x3 ^ 2)))
          (nu * (b * (x0 * x2) - d * (x1 * x3)))
          (mu * (-c * (x0 ^ 2 + x2 ^ 2) + a * (x1 ^ 2 + x3 ^ 2)))
          (nu * (-d * (x0 * x2) + b * (x1 * x3))) =
      4 * (lc * hudsonK C B A D x0 x1 x2 x3 * hudsonK A B C D x0 x1 x2 x3) := by
  set s1 : K := x0 ^ 2 + x2 ^ 2
  set s2 : K := x1 ^ 2 + x3 ^ 2
  set p1 : K := x0 * x2
  set p2 : K := x1 * x3
  set U2 : K := 2 * (s1 ^ 2 + s2 ^ 2 - (2 + B) * (p1 ^ 2 + p2 ^ 2) + 2 * D * p1 * p2) -
                (A + C) * s1 * s2
  have hprod_K4 : 4 * (hudsonK C B A D x0 x1 x2 x3 * hudsonK A B C D x0 x1 x2 x3) =
      U2 ^ 2 - (A - C) ^ 2 * (s1 ^ 2 - 4 * p1 ^ 2) * (s2 ^ 2 - 4 * p2 ^ 2) := by
    dsimp only [hudsonK, U2, s1, s2, p1, p2]; ring
  have hrhs4 : 4 * (lc * hudsonK C B A D x0 x1 x2 x3 * hudsonK A B C D x0 x1 x2 x3) =
      lc * (4 * (hudsonK C B A D x0 x1 x2 x3 * hudsonK A B C D x0 x1 x2 x3)) := by ring
  rw [hrhs4, hprod_K4]
  dsimp only [hudsonK, U2]
  linear_combination
    4 * (s1 ^ 4 + s2 ^ 4) * h01 +
    4 * (s1 ^ 3 * s2 + s1 * s2 ^ 3) * h02 +
    4 * (s1 ^ 2 * s2 ^ 2) * h03 +
    4 * (p1 ^ 4 + p2 ^ 4) * h04 +
    4 * (p1 ^ 3 * p2 + p1 * p2 ^ 3) * h05 +
    4 * (p1 ^ 2 * p2 ^ 2) * h06 +
    4 * (s1 ^ 2 * p1 ^ 2 + s2 ^ 2 * p2 ^ 2) * h07 +
    4 * (s1 ^ 2 * p2 ^ 2 + s2 ^ 2 * p1 ^ 2) * h08 +
    4 * (s1 ^ 2 * p1 * p2 + s2 ^ 2 * p1 * p2) * h09 +
    4 * (s1 * s2 * p1 ^ 2 + s1 * s2 * p2 ^ 2) * h10 +
    4 * (s1 * s2 * p1 * p2) * h11

set_option maxHeartbeats 800000 in
/-- **Theorem 4 (Master Kummer K3 `√2`-Endomorphism Factorization on All of `H_8`):**
    For EVERY point `(a, b, c, d)` on the 2-dimensional Humbert surface `H_8` (`b² + d² = 2 a c`)
    and EVERY `(X₀, X₁, X₂, X₃) ∈ K⁴`, the explicit quadratic map `Φ_{√2}` satisfies
    `K(Φ_{√2}(X)) = (-4 (b² - d²)² d₁ d₃) · K_{A↔C}(X) · K(X)`,
    and hence maps the Kummer K3 quartic surface `K = 0` strictly into itself! -/
theorem humbert_H8_kummer_k3_self_correspondence_master
    {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (a b c d x0 x1 x2 x3 : K)
    (hH8 : b ^ 2 + d ^ 2 = 2 * a * c)
    (hd1 : a ^ 2 * b ^ 2 - c ^ 2 * d ^ 2 ≠ 0)
    (hd2 : a ^ 2 * c ^ 2 - b ^ 2 * d ^ 2 ≠ 0)
    (hd3 : a ^ 2 * d ^ 2 - b ^ 2 * c ^ 2 ≠ 0) :
    let d1 := a ^ 2 * b ^ 2 - c ^ 2 * d ^ 2
    let d2 := a ^ 2 * c ^ 2 - b ^ 2 * d ^ 2
    let d3 := a ^ 2 * d ^ 2 - b ^ 2 * c ^ 2
    let A := (a ^ 4 + b ^ 4 - c ^ 4 - d ^ 4) / d1
    let B := (a ^ 4 - b ^ 4 + c ^ 4 - d ^ 4) / d2
    let C := (a ^ 4 - b ^ 4 - c ^ 4 + d ^ 4) / d3
    let D := a * b * c * d * (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) * (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) *
             (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / (d1 * d2 * d3)
    let mu := b ^ 2 - d ^ 2
    let nu := 2 * (a ^ 2 - c ^ 2)
    let y0 := mu * (a * (x0 ^ 2 + x2 ^ 2) - c * (x1 ^ 2 + x3 ^ 2))
    let y1 := nu * (b * (x0 * x2) - d * (x1 * x3))
    let y2 := mu * (-c * (x0 ^ 2 + x2 ^ 2) + a * (x1 ^ 2 + x3 ^ 2))
    let y3 := nu * (-d * (x0 * x2) + b * (x1 * x3))
    (hudsonK A B C D y0 y1 y2 y3 =
      (-4 * mu ^ 2 * d1 * d3) * hudsonK C B A D x0 x1 x2 x3 * hudsonK A B C D x0 x1 x2 x3) ∧
    (hudsonK A B C D x0 x1 x2 x3 = 0 → hudsonK A B C D y0 y1 y2 y3 = 0) := by
  intro d1 d2 d3 A B C D mu nu y0 y1 y2 y3
  have h4d2 : 4 * d2 = mu ^ 2 := by
    dsimp only [d2, mu]
    linear_combination -(2 * a * c + b ^ 2 + d ^ 2) * hH8
  have h4ne : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2 h2
  have hmu : mu ≠ 0 := by
    intro h0
    have h40 : (4 : K) * d2 = 0 := by rw [h4d2, h0]; ring
    exact hd2 ((mul_eq_zero.mp h40).resolve_left h4ne)
  have hd2_eq : d2 = mu ^ 2 / 4 := by
    field_simp [h4ne]; linear_combination h4d2
  have hB_eq : B = (nu ^ 2 - 2 * mu ^ 2) / mu ^ 2 := by
    dsimp only [B]
    have hnum : 4 * (a ^ 4 - b ^ 4 + c ^ 4 - d ^ 4) = nu ^ 2 - 2 * mu ^ 2 := by
      dsimp only [mu, nu]
      linear_combination -2 * (2 * a * c + b ^ 2 + d ^ 2) * hH8
    rw [hd2_eq]
    field_simp [hmu, h4ne]
    linear_combination hnum
  have hD_eq : D = b * d * (4 * a * c * (a ^ 2 - c ^ 2) ^ 2 * ((a ^ 2 - c ^ 2) ^ 2 - mu ^ 2) /
      (mu ^ 2 * d1 * d3)) := by
    dsimp only [D]
    have hfac : (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) * (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) *
        (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) =
        (a ^ 2 - c ^ 2) ^ 2 * ((a ^ 2 - c ^ 2) ^ 2 - mu ^ 2) := by
      dsimp only [mu]
      have h1 : (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = (a ^ 2 - c ^ 2) ^ 2 := by
        linear_combination -(2 * a * c + b ^ 2 + d ^ 2) * hH8
      have h2' : (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) * (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) =
          (a ^ 2 - c ^ 2) ^ 2 - (b ^ 2 - d ^ 2) ^ 2 := by ring
      calc (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) * (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) *
            (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)
          = ((a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) *
            ((a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) * (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2)) := by ring
        _ = (a ^ 2 - c ^ 2) ^ 2 * ((a ^ 2 - c ^ 2) ^ 2 - (b ^ 2 - d ^ 2) ^ 2) := by rw [h1, h2']
    have hnumD : a * b * c * d * (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) * (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) *
        (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) =
        a * b * c * d * ((a ^ 2 - c ^ 2) ^ 2 * ((a ^ 2 - c ^ 2) ^ 2 - mu ^ 2)) := by
      linear_combination (a * b * c * d) * hfac
    rw [hnumD, hd2_eq]
    field_simp [hmu, hd1, hd3, h4ne]
  have hHud : A ^ 2 + B ^ 2 + C ^ 2 + A * B * C - D ^ 2 - 4 = 0 :=
    hudson_kummer_universal_quartic_relation a b c d hd1 hd2 hd3
  set lc : K := -4 * mu ^ 2 * d1 * d3
  set v : K := b ^ 2
  set z : K := d ^ 2
  have hz : z = 2 * a * c - v := by dsimp only [v, z]; linear_combination hH8
  have hmu_vz : mu = v - z := rfl
  have hd1_vz : d1 = a ^ 2 * v - c ^ 2 * z := by dsimp only [d1, v, z]
  have hd3_vz : d3 = a ^ 2 * z - c ^ 2 * v := by dsimp only [d3, v, z]; ring
  have hd1_ne : d1 ≠ 0 := by rw [hd1_vz]; exact hd1
  have hd3_ne : d3 ≠ 0 := by
    rw [show d3 = a ^ 2 * z - v * c ^ 2 by dsimp only [d3, v, z]]
    exact hd3
  have hA_vz : A = (a ^ 4 + v ^ 2 - c ^ 4 - z ^ 2) / d1 := by dsimp only [A, v, z]; ring
  have hC_vz : C = (a ^ 4 - v ^ 2 - c ^ 4 + z ^ 2) / d3 := by dsimp only [C, v, z]; ring
  have h01 : mu ^ 4 * (-B * a ^ 2 * c ^ 2 + a ^ 4 + c ^ 4) = lc := by
    rw [hB_eq]; dsimp only [lc]; field_simp [hmu]
    rw [hmu_vz, hd1_vz, hd3_vz, hz]; dsimp only [nu]; ring
  have h02 : 2 * a * c * mu ^ 4 * (B - 2) * (a ^ 2 + c ^ 2) = -lc * (A + C) := by
    rw [hB_eq, hA_vz, hC_vz]; dsimp only [lc]; field_simp [hmu, hd1_ne, hd3_ne]
    rw [hmu_vz, hd1_vz, hd3_vz, hz]; dsimp only [nu]; ring
  have h03 : -mu ^ 4 * (B * a ^ 4 + 4 * B * a ^ 2 * c ^ 2 + B * c ^ 4 - 12 * a ^ 2 * c ^ 2) =
      lc * (A * C + 2) := by
    rw [hB_eq, hA_vz, hC_vz]; dsimp only [lc]; field_simp [hmu, hd1_ne, hd3_ne]
    rw [hmu_vz, hd1_vz, hd3_vz, hz]; dsimp only [nu]; ring
  have h04 : nu ^ 4 * (-B * v * z + v ^ 2 + z ^ 2) = lc * (B + 2) ^ 2 := by
    rw [hB_eq]; dsimp only [lc]; field_simp [hmu]
    rw [hmu_vz, hd1_vz, hd3_vz, hz]; dsimp only [nu]; ring
  have h05 : 2 * (b * d) * nu ^ 4 * (B - 2) * (v + z) = -4 * D * lc * (B + 2) := by
    have hbd_cancel : 2 * (b * d) * nu ^ 4 * (B - 2) * (v + z) + 4 * D * lc * (B + 2) = 0 := by
      rw [hB_eq, hD_eq]; dsimp only [lc]
      field_simp [hmu, hd1_ne, hd3_ne]
      rw [hmu_vz, hz]; dsimp only [nu]; ring
    linear_combination hbd_cancel
  have h06_red : -nu ^ 4 * (B * v ^ 2 + 4 * B * v * z + B * z ^ 2 - 12 * v * z) =
      lc * (6 * B ^ 2 + 8 * B - 8 + 4 * A * B * C + 8 * A * C) := by
    rw [hB_eq, hA_vz, hC_vz]; dsimp only [lc]; field_simp [hmu, hd1_ne, hd3_ne]
    rw [hmu_vz, hd1_vz, hd3_vz, hz]; dsimp only [nu]; ring
  have h06 : -nu ^ 4 * (B * v ^ 2 + 4 * B * v * z + B * z ^ 2 - 12 * v * z) =
      -2 * lc * (2 * A ^ 2 - 4 * A * C - B ^ 2 - 4 * B + 2 * C ^ 2 - 2 * D ^ 2 - 4) := by
    linear_combination h06_red + 4 * lc * hHud
  have h07 : -mu ^ 2 * nu ^ 2 * (A * a ^ 2 * v + A * c ^ 2 * z + C * a ^ 2 * z + C * v * c ^ 2 -
      2 * D * a * b * c * d) = -2 * lc * (B + 2) := by
    rw [hB_eq, hA_vz, hC_vz, hD_eq]; dsimp only [lc]
    have hbd2 : (b * d) * a * b * c * d = a * c * v * z := by dsimp only [v, z]; ring
    have hDsimp : b * d * (4 * a * c * (a ^ 2 - c ^ 2) ^ 2 * ((a ^ 2 - c ^ 2) ^ 2 - mu ^ 2) /
        (mu ^ 2 * d1 * d3)) * a * b * c * d =
        (a * c * v * z) * (4 * a * c * (a ^ 2 - c ^ 2) ^ 2 * ((a ^ 2 - c ^ 2) ^ 2 - mu ^ 2)) /
        (mu ^ 2 * d1 * d3) := by linear_combination (4 * a * c * (a ^ 2 - c ^ 2) ^ 2 *
        ((a ^ 2 - c ^ 2) ^ 2 - mu ^ 2) / (mu ^ 2 * d1 * d3)) * hbd2
    rw [show 2 * (b * d * (4 * a * c * (a ^ 2 - c ^ 2) ^ 2 * ((a ^ 2 - c ^ 2) ^ 2 - mu ^ 2) /
        (mu ^ 2 * d1 * d3))) * a * b * c * d =
        2 * ((b * d * (4 * a * c * (a ^ 2 - c ^ 2) ^ 2 * ((a ^ 2 - c ^ 2) ^ 2 - mu ^ 2) /
        (mu ^ 2 * d1 * d3))) * a * b * c * d) by ring, hDsimp]
    field_simp [hmu, hd1_ne, hd3_ne]
    rw [hmu_vz, hd1_vz, hd3_vz, hz]; dsimp only [nu]; ring
  have h08 : -mu ^ 2 * nu ^ 2 * (A * a ^ 2 * z + A * v * c ^ 2 + C * a ^ 2 * v + C * c ^ 2 * z -
      2 * D * a * b * c * d) = lc * (A ^ 2 - 2 * A * C - 2 * B + C ^ 2 - 4) := by
    rw [hB_eq, hA_vz, hC_vz, hD_eq]; dsimp only [lc]
    have hbd2 : (b * d) * a * b * c * d = a * c * v * z := by dsimp only [v, z]; ring
    have hDsimp : b * d * (4 * a * c * (a ^ 2 - c ^ 2) ^ 2 * ((a ^ 2 - c ^ 2) ^ 2 - mu ^ 2) /
        (mu ^ 2 * d1 * d3)) * a * b * c * d =
        (a * c * v * z) * (4 * a * c * (a ^ 2 - c ^ 2) ^ 2 * ((a ^ 2 - c ^ 2) ^ 2 - mu ^ 2)) /
        (mu ^ 2 * d1 * d3) := by linear_combination (4 * a * c * (a ^ 2 - c ^ 2) ^ 2 *
        ((a ^ 2 - c ^ 2) ^ 2 - mu ^ 2) / (mu ^ 2 * d1 * d3)) * hbd2
    rw [show 2 * (b * d * (4 * a * c * (a ^ 2 - c ^ 2) ^ 2 * ((a ^ 2 - c ^ 2) ^ 2 - mu ^ 2) /
        (mu ^ 2 * d1 * d3))) * a * b * c * d =
        2 * ((b * d * (4 * a * c * (a ^ 2 - c ^ 2) ^ 2 * ((a ^ 2 - c ^ 2) ^ 2 - mu ^ 2) /
        (mu ^ 2 * d1 * d3))) * a * b * c * d) by ring, hDsimp]
    field_simp [hmu, hd1_ne, hd3_ne]
    rw [hmu_vz, hd1_vz, hd3_vz, hz]; dsimp only [nu]; ring
  have h09 : 2 * mu ^ 2 * nu ^ 2 * (A * a ^ 2 * b * d + A * b * c ^ 2 * d + C * a ^ 2 * b * d +
      C * b * c ^ 2 * d - D * a * v * c - D * a * c * z) = 4 * D * lc := by
    rw [hA_vz, hC_vz, hD_eq]; dsimp only [lc]; field_simp [hmu, hd1_ne, hd3_ne]
    rw [hmu_vz, hd1_vz, hd3_vz, hz]; dsimp only [nu]; ring
  have h10 : -2 * mu ^ 2 * nu ^ 2 * (-A * a * v * c - A * a * c * z - C * a * v * c -
      C * a * c * z + D * a ^ 2 * b * d + D * b * c ^ 2 * d) = lc * (A + C) * (B + 2) := by
    rw [hB_eq, hA_vz, hC_vz, hD_eq]; dsimp only [lc]
    have hbd2 : (b * d) * (b * d) = v * z := by dsimp only [v, z]; ring
    have hD1 : b * d * (4 * a * c * (a ^ 2 - c ^ 2) ^ 2 * ((a ^ 2 - c ^ 2) ^ 2 - mu ^ 2) /
        (mu ^ 2 * d1 * d3)) * a ^ 2 * b * d =
        (a ^ 2 * v * z) * (4 * a * c * (a ^ 2 - c ^ 2) ^ 2 * ((a ^ 2 - c ^ 2) ^ 2 - mu ^ 2)) /
        (mu ^ 2 * d1 * d3) := by linear_combination (a ^ 2 * (4 * a * c * (a ^ 2 - c ^ 2) ^ 2 *
        ((a ^ 2 - c ^ 2) ^ 2 - mu ^ 2) / (mu ^ 2 * d1 * d3))) * hbd2
    have hD2 : b * d * (4 * a * c * (a ^ 2 - c ^ 2) ^ 2 * ((a ^ 2 - c ^ 2) ^ 2 - mu ^ 2) /
        (mu ^ 2 * d1 * d3)) * b * c ^ 2 * d =
        (c ^ 2 * v * z) * (4 * a * c * (a ^ 2 - c ^ 2) ^ 2 * ((a ^ 2 - c ^ 2) ^ 2 - mu ^ 2)) /
        (mu ^ 2 * d1 * d3) := by linear_combination (c ^ 2 * (4 * a * c * (a ^ 2 - c ^ 2) ^ 2 *
        ((a ^ 2 - c ^ 2) ^ 2 - mu ^ 2) / (mu ^ 2 * d1 * d3))) * hbd2
    rw [hD1, hD2]; field_simp [hmu, hd1_ne, hd3_ne]
    rw [hmu_vz, hd1_vz, hd3_vz, hz]; dsimp only [nu]; ring
  have h11 : 2 * mu ^ 2 * nu ^ 2 * (-4 * A * a * b * c * d - 4 * C * a * b * c * d +
      D * a ^ 2 * v + D * a ^ 2 * z + D * v * c ^ 2 + D * c ^ 2 * z) = -2 * D * lc * (A + C) := by
    rw [hA_vz, hC_vz, hD_eq]; dsimp only [lc]; field_simp [hmu, hd1_ne, hd3_ne]
    rw [hmu_vz, hd1_vz, hd3_vz, hz]; dsimp only [nu]; ring
  dsimp only [v, z] at h04 h05 h06 h07 h08 h09 h10 h11
  have hmain : hudsonK A B C D y0 y1 y2 y3 =
      lc * hudsonK C B A D x0 x1 x2 x3 * hudsonK A B C D x0 x1 x2 x3 :=
    mul_left_cancel₀ h4ne (kummer_master_quartic_assembly a b c d mu nu A B C D lc x0 x1 x2 x3
      h01 h02 h03 h04 h05 h06 h07 h08 h09 h10 h11)
  exact ⟨hmain, fun hK0 => by rw [hmain, hK0, mul_zero]⟩

end HumbertH8KummerK3QuarticEndomorphism

#print axioms HumbertH8KummerK3QuarticEndomorphism.hudson_kummer_universal_quartic_relation
#print axioms HumbertH8KummerK3QuarticEndomorphism.humbert_H8_duplication_theta_nullwert_collapse
#print axioms HumbertH8KummerK3QuarticEndomorphism.humbert_H8_phi_sqrt2_fixes_origin_node
#print axioms HumbertH8KummerK3QuarticEndomorphism.humbert_H8_kummer_k3_self_correspondence_master

