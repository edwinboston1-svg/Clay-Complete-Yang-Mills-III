/-
  Aperanton/WeierstrassHeightParallelogram.lean — ΟΚΤΑΣΤΥΛΟΝ (`oktastylon`), Manual Module 7:
    1. Exact Coprime Vieta Multiplicative Height Inequality (`coprime_vieta_multHeight_mul_le`),
       with sharpness control at `(2, -1/2)` showing the factor `2` cannot be dropped;
    2. Bidegree-(2,2) Chord Sum/Product Identities and Unconditional Two-Sided Silverman
       Parallelogram Bound (`short_naiveHeight_parallelogram_bound`) on `(short a b).Point`
       (`a, b : ℤ`, `4a³ + 27b² ≠ 0`), discharging `hpar` completely via `(P+Q, P-Q) ↦ (2P, 2Q)`;
    3. Zero-Hypothesis Canonical Height, Symmetric `ℤ`-Bilinear Height Pairing, Northcott Torsion
       Equivalence, and `GL_r(ℤ)`-Invariant Elliptic Regulator on EVERY Nonsingular Integral
       Weierstrass Curve `E : WeierstrassCurve ℤ` (`E.Δ ≠ 0`);
    4. Unconditional Strict Canonical Height Positivity across the Rank-2 Lattice
       `ℤ P1_389 ⊕ ℤ P2_389 \ {0}` in `E389a1(ℚ)` and Zero Canonical Height on Order-5 Torsion
       `P_tors11 ∈ E11a1(ℚ)`.

  Serves: `DOCS/III-OKTASTYLON-...-PREREGISTRATION.md` §4.1 (staked at `28c21e8fa8`).
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
module

public import Mathlib
public import Aperanton.WeierstrassRationalReduction
public import Aperanton.NeronTateBilinearRegulator

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option autoImplicit false

@[expose] public section

namespace Aperanton.WeierstrassHeightParallelogram

open Aperanton.ReductionOfPoints
open Aperanton.BSDHeegnerKolyvaginCanonicalHeight
open Aperanton.WeierstrassRationalReduction
open Aperanton.NeronTateBilinearRegulator

/-! ## Section 1. Coprime Vieta Multiplicative Height Inequality -/

/-- If `gcd(|r₁|, s₁) = 1` and `gcd(|r₂|, s₂) = 1`, then the three homogeneous Vieta symmetric
    combinations `(s₁ s₂, r₁ s₂ + r₂ s₁, r₁ r₂)` have joint gcd `1`. -/
theorem vieta_int_gcd_eq_one {r₁ r₂ : ℤ} {s₁ s₂ : ℕ}
    (hc₁ : Nat.Coprime r₁.natAbs s₁) (hc₂ : Nat.Coprime r₂.natAbs s₂) :
    let A₀ : ℤ := (s₁ : ℤ) * (s₂ : ℤ)
    let A₁ : ℤ := r₁ * (s₂ : ℤ) + r₂ * (s₁ : ℤ)
    let A₂ : ℤ := r₁ * r₂
    Nat.gcd A₀.natAbs (Nat.gcd A₁.natAbs A₂.natAbs) = 1 := by
  intro A₀ A₁ A₂
  set g : ℕ := Nat.gcd A₀.natAbs (Nat.gcd A₁.natAbs A₂.natAbs)
  by_contra hg1
  let p : ℕ := g.minFac
  have hp : p.Prime := Nat.minFac_prime hg1
  have hp_dvd_g : p ∣ g := Nat.minFac_dvd g
  have hp_A0 : p ∣ A₀.natAbs := dvd_trans hp_dvd_g (Nat.gcd_dvd_left _ _)
  have hp_A12 : p ∣ Nat.gcd A₁.natAbs A₂.natAbs := dvd_trans hp_dvd_g (Nat.gcd_dvd_right _ _)
  have hp_A1 : p ∣ A₁.natAbs := dvd_trans hp_A12 (Nat.gcd_dvd_left _ _)
  have hp_A2 : p ∣ A₂.natAbs := dvd_trans hp_A12 (Nat.gcd_dvd_right _ _)
  have hA0_abs : A₀.natAbs = s₁ * s₂ := by
    dsimp [A₀]
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  have hA2_abs : A₂.natAbs = r₁.natAbs * r₂.natAbs := by
    dsimp [A₂]
    exact Int.natAbs_mul r₁ r₂
  rw [hA0_abs] at hp_A0
  rw [hA2_abs] at hp_A2
  have hp_A1_int : (p : ℤ) ∣ A₁ := Int.ofNat_dvd_left.mpr hp_A1
  rcases hp.dvd_mul.mp hp_A0 with hps1 | hps2
  · have h_not_r1 : ¬ (p ∣ r₁.natAbs) := by
      intro hpr1
      have hd1 : p ∣ Nat.gcd r₁.natAbs s₁ := Nat.dvd_gcd hpr1 hps1
      rw [hc₁.gcd_eq_one] at hd1
      exact hp.not_dvd_one hd1
    have hp_r2s1 : (p : ℤ) ∣ r₂ * (s₁ : ℤ) :=
      dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hps1) r₂
    have hp_r1s2_int : (p : ℤ) ∣ r₁ * (s₂ : ℤ) := by
      have hsub : r₁ * (s₂ : ℤ) = A₁ - r₂ * (s₁ : ℤ) := by dsimp [A₁]; ring
      rw [hsub]
      exact dvd_sub hp_A1_int hp_r2s1
    have hp_r1s2 : p ∣ r₁.natAbs * s₂ := by
      have h1 : p ∣ (r₁ * (s₂ : ℤ)).natAbs := Int.ofNat_dvd_left.mp hp_r1s2_int
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at h1
    have hps2 : p ∣ s₂ := (hp.dvd_mul.mp hp_r1s2).resolve_left h_not_r1
    have hpr2 : p ∣ r₂.natAbs := (hp.dvd_mul.mp hp_A2).resolve_left h_not_r1
    have hd2 : p ∣ Nat.gcd r₂.natAbs s₂ := Nat.dvd_gcd hpr2 hps2
    rw [hc₂.gcd_eq_one] at hd2
    exact hp.not_dvd_one hd2
  · have h_not_r2 : ¬ (p ∣ r₂.natAbs) := by
      intro hpr2
      have hd2 : p ∣ Nat.gcd r₂.natAbs s₂ := Nat.dvd_gcd hpr2 hps2
      rw [hc₂.gcd_eq_one] at hd2
      exact hp.not_dvd_one hd2
    have hp_r1s2 : (p : ℤ) ∣ r₁ * (s₂ : ℤ) :=
      dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hps2) r₁
    have hp_r2s1_int : (p : ℤ) ∣ r₂ * (s₁ : ℤ) := by
      have hsub : r₂ * (s₁ : ℤ) = A₁ - r₁ * (s₂ : ℤ) := by dsimp [A₁]; ring
      rw [hsub]
      exact dvd_sub hp_A1_int hp_r1s2
    have hp_r2s1 : p ∣ r₂.natAbs * s₁ := by
      have h1 : p ∣ (r₂ * (s₁ : ℤ)).natAbs := Int.ofNat_dvd_left.mp hp_r2s1_int
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at h1
    have hps1 : p ∣ s₁ := (hp.dvd_mul.mp hp_r2s1).resolve_left h_not_r2
    have hpr1 : p ∣ r₁.natAbs := (hp.dvd_mul.mp hp_A2).resolve_right h_not_r2
    have hd1 : p ∣ Nat.gcd r₁.natAbs s₁ := Nat.dvd_gcd hpr1 hps1
    rw [hc₁.gcd_eq_one] at hd1
    exact hp.not_dvd_one hd1

/-- Three-case elementary integer Vieta bound:
    `max(|r₁|, s₁) * max(|r₂|, s₂) ≤ 2 * max(s₁ s₂, max(|r₁ s₂ + r₂ s₁|, |r₁ r₂|))`. -/
theorem vieta_int_max_prod_le_two_mul (r₁ r₂ : ℤ) (s₁ s₂ : ℕ) :
    let A₀ : ℤ := (s₁ : ℤ) * (s₂ : ℤ)
    let A₁ : ℤ := r₁ * (s₂ : ℤ) + r₂ * (s₁ : ℤ)
    let A₂ : ℤ := r₁ * r₂
    max r₁.natAbs s₁ * max r₂.natAbs s₂ ≤
      2 * max A₀.natAbs (max A₁.natAbs A₂.natAbs) := by
  intro A₀ A₁ A₂
  have hA0 : A₀.natAbs = s₁ * s₂ := by
    dsimp [A₀]; rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  have hA2 : A₂.natAbs = r₁.natAbs * r₂.natAbs := Int.natAbs_mul r₁ r₂
  have hM0 : s₁ * s₂ ≤ max A₀.natAbs (max A₁.natAbs A₂.natAbs) := by
    rw [← hA0]; exact le_max_left _ _
  have hM1 : A₁.natAbs ≤ max A₀.natAbs (max A₁.natAbs A₂.natAbs) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hM2 : r₁.natAbs * r₂.natAbs ≤ max A₀.natAbs (max A₁.natAbs A₂.natAbs) := by
    rw [← hA2]; exact (le_max_right _ _).trans (le_max_right _ _)
  rcases le_total r₁.natAbs s₁ with h1 | h1
  · rw [max_eq_right h1]
    rcases le_total r₂.natAbs s₂ with h2 | h2
    · rw [max_eq_right h2]; omega
    · rw [max_eq_left h2]
      by_cases h2s : r₂.natAbs ≤ 2 * s₂
      · nlinarith
      · have htri : r₂.natAbs * s₁ ≤ A₁.natAbs + r₁.natAbs * s₂ := by
          have hsum : r₂ * (s₁ : ℤ) = A₁ + (-(r₁ * (s₂ : ℤ))) := by dsimp [A₁]; ring
          have habs := Int.natAbs_add_le A₁ (-(r₁ * (s₂ : ℤ)))
          rw [← hsum, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_mul,
            Int.natAbs_natCast, Int.natAbs_natCast] at habs
          exact habs
        nlinarith
  · rw [max_eq_left h1]
    rcases le_total r₂.natAbs s₂ with h2 | h2
    · rw [max_eq_right h2]
      by_cases h2s : r₁.natAbs ≤ 2 * s₁
      · nlinarith
      · have htri : r₁.natAbs * s₂ ≤ A₁.natAbs + r₂.natAbs * s₁ := by
          have hsum : r₁ * (s₂ : ℤ) = A₁ + (-(r₂ * (s₁ : ℤ))) := by dsimp [A₁]; ring
          have habs := Int.natAbs_add_le A₁ (-(r₂ * (s₁ : ℤ)))
          rw [← hsum, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_mul,
            Int.natAbs_natCast, Int.natAbs_natCast] at habs
          exact habs
        nlinarith
    · rw [max_eq_left h2]; omega

/-- **Coprime Vieta Multiplicative Height Inequality (`coprime_vieta_multHeight_mul_le`):**
    If `x₁ + x₂ = W₁ / W₀` and `x₁ * x₂ = W₂ / W₀` (`W₀ ≠ 0`), then
    `H(x₁) * H(x₂) ≤ 2 * max(|W₀|, max(|W₁|, |W₂|))`. -/
theorem coprime_vieta_multHeight_mul_le (x₁ x₂ : ℚ) {W₀ W₁ W₂ : ℤ}
    (hW₀ : W₀ ≠ 0)
    (hsum : x₁ + x₂ = (W₁ : ℚ) / (W₀ : ℚ))
    (hprod : x₁ * x₂ = (W₂ : ℚ) / (W₀ : ℚ)) :
    ratMultHeight x₁ * ratMultHeight x₂ ≤
      2 * max W₀.natAbs (max W₁.natAbs W₂.natAbs) := by
  let r₁ : ℤ := x₁.num
  let s₁ : ℕ := x₁.den
  let r₂ : ℤ := x₂.num
  let s₂ : ℕ := x₂.den
  let A₀ : ℤ := (s₁ : ℤ) * (s₂ : ℤ)
  let A₁ : ℤ := r₁ * (s₂ : ℤ) + r₂ * (s₁ : ℤ)
  let A₂ : ℤ := r₁ * r₂
  have hs1_pos : 0 < s₁ := x₁.pos
  have hs2_pos : 0 < s₂ := x₂.pos
  have hA0_pos_nat : 0 < A₀.natAbs := by
    dsimp [A₀]
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    exact Nat.mul_pos hs1_pos hs2_pos
  have hA0_ne_q : (A₀ : ℚ) ≠ 0 := by
    have hA0_ne_z : A₀ ≠ 0 := Int.natAbs_pos.mp hA0_pos_nat
    exact Int.cast_ne_zero.mpr hA0_ne_z
  have hW0_ne_q : (W₀ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hW₀
  have hs1_ne_q : (s₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x₁.den_nz
  have hs2_ne_q : (s₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x₂.den_nz
  have hx1_eq : x₁ = (r₁ : ℚ) / (s₁ : ℚ) := (Rat.num_div_den x₁).symm
  have hx2_eq : x₂ = (r₂ : ℚ) / (s₂ : ℚ) := (Rat.num_div_den x₂).symm
  have hsum_A : x₁ + x₂ = (A₁ : ℚ) / (A₀ : ℚ) := by
    rw [hx1_eq, hx2_eq]
    dsimp [A₀, A₁]
    push_cast
    field_simp [hs1_ne_q, hs2_ne_q]
  have hprod_A : x₁ * x₂ = (A₂ : ℚ) / (A₀ : ℚ) := by
    rw [hx1_eq, hx2_eq]
    dsimp [A₀, A₂]
    push_cast
    field_simp [hs1_ne_q, hs2_ne_q]
  have hrel1_q : (A₁ : ℚ) * (W₀ : ℚ) = (W₁ : ℚ) * (A₀ : ℚ) :=
    (div_eq_div_iff hA0_ne_q hW0_ne_q).mp (hsum_A.symm.trans hsum)
  have hrel2_q : (A₂ : ℚ) * (W₀ : ℚ) = (W₂ : ℚ) * (A₀ : ℚ) :=
    (div_eq_div_iff hA0_ne_q hW0_ne_q).mp (hprod_A.symm.trans hprod)
  have hrel1 : W₁.natAbs * A₀.natAbs = W₀.natAbs * A₁.natAbs := by
    have hz : W₁ * A₀ = A₁ * W₀ := by exact_mod_cast hrel1_q.symm
    calc W₁.natAbs * A₀.natAbs
        = (W₁ * A₀).natAbs := (Int.natAbs_mul W₁ A₀).symm
      _ = (A₁ * W₀).natAbs := congrArg Int.natAbs hz
      _ = W₀.natAbs * A₁.natAbs := by rw [Int.natAbs_mul, mul_comm]
  have hrel2 : W₂.natAbs * A₀.natAbs = W₀.natAbs * A₂.natAbs := by
    have hz : W₂ * A₀ = A₂ * W₀ := by exact_mod_cast hrel2_q.symm
    calc W₂.natAbs * A₀.natAbs
        = (W₂ * A₀).natAbs := (Int.natAbs_mul W₂ A₀).symm
      _ = (A₂ * W₀).natAbs := congrArg Int.natAbs hz
      _ = W₀.natAbs * A₂.natAbs := by rw [Int.natAbs_mul, mul_comm]
  have hdvd0 : A₀.natAbs ∣ W₀.natAbs * A₀.natAbs := dvd_mul_left _ _
  have hdvd1 : A₀.natAbs ∣ W₀.natAbs * A₁.natAbs := ⟨W₁.natAbs, by linarith⟩
  have hdvd2 : A₀.natAbs ∣ W₀.natAbs * A₂.natAbs := ⟨W₂.natAbs, by linarith⟩
  have hdvd_gcd : A₀.natAbs ∣
      Nat.gcd (W₀.natAbs * A₀.natAbs) (Nat.gcd (W₀.natAbs * A₁.natAbs) (W₀.natAbs * A₂.natAbs)) :=
    Nat.dvd_gcd hdvd0 (Nat.dvd_gcd hdvd1 hdvd2)
  rw [Nat.gcd_mul_left, Nat.gcd_mul_left,
    vieta_int_gcd_eq_one x₁.reduced x₂.reduced, mul_one] at hdvd_gcd
  obtain ⟨k, hk⟩ := hdvd_gcd
  have hk_pos : 0 < k := by
    have hW0_pos : 0 < W₀.natAbs := Int.natAbs_pos.mpr hW₀
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp at hk; omega
    · exact hpos
  have hW1_eq : W₁.natAbs = A₁.natAbs * k := by
    apply Nat.eq_of_mul_eq_mul_right hA0_pos_nat
    calc W₁.natAbs * A₀.natAbs
        = W₀.natAbs * A₁.natAbs := hrel1
      _ = (A₀.natAbs * k) * A₁.natAbs := by rw [hk]
      _ = (A₁.natAbs * k) * A₀.natAbs := by ring
  have hW2_eq : W₂.natAbs = A₂.natAbs * k := by
    apply Nat.eq_of_mul_eq_mul_right hA0_pos_nat
    calc W₂.natAbs * A₀.natAbs
        = W₀.natAbs * A₂.natAbs := hrel2
      _ = (A₀.natAbs * k) * A₂.natAbs := by rw [hk]
      _ = (A₂.natAbs * k) * A₀.natAbs := by ring
  have hle0 : A₀.natAbs ≤ W₀.natAbs := by rw [hk]; exact Nat.le_mul_of_pos_right _ hk_pos
  have hle1 : A₁.natAbs ≤ W₁.natAbs := by rw [hW1_eq]; exact Nat.le_mul_of_pos_right _ hk_pos
  have hle2 : A₂.natAbs ≤ W₂.natAbs := by rw [hW2_eq]; exact Nat.le_mul_of_pos_right _ hk_pos
  have hmax_le : max A₀.natAbs (max A₁.natAbs A₂.natAbs) ≤
      max W₀.natAbs (max W₁.natAbs W₂.natAbs) :=
    max_le_max hle0 (max_le_max hle1 hle2)
  have hvieta := vieta_int_max_prod_le_two_mul r₁ r₂ s₁ s₂
  change ratMultHeight x₁ * ratMultHeight x₂ ≤ _
  unfold ratMultHeight
  exact hvieta.trans (Nat.mul_le_mul_left 2 hmax_le)

/-- **Sighted Sharpness Control on Factor `2` (`vieta_factor_two_needed_witness`):**
    At `x₁ = 2`, `x₂ = -1 / 2`, `W₀ = 2, W₁ = 3, W₂ = -2`:
    `x₁ + x₂ = 3 / 2`, `x₁ * x₂ = -2 / 2`, and `H(x₁) * H(x₂) = 4 > 3 = max(|W₀|, |W₁|, |W₂|)`.
    Thus dropping the factor `2` in `coprime_vieta_multHeight_mul_le` is FALSE! -/
theorem vieta_factor_two_needed_witness :
    let x₁ : ℚ := 2
    let x₂ : ℚ := -1 / 2
    let W₀ : ℤ := 2
    let W₁ : ℤ := 3
    let W₂ : ℤ := -2
    x₁ + x₂ = (W₁ : ℚ) / (W₀ : ℚ) ∧
    x₁ * x₂ = (W₂ : ℚ) / (W₀ : ℚ) ∧
    ¬ (ratMultHeight x₁ * ratMultHeight x₂ ≤
        max W₀.natAbs (max W₁.natAbs W₂.natAbs)) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  unfold ratMultHeight
  norm_num

/-! ## Section 2. Bidegree-(2,2) Chord Identities & Two-Sided Silverman Parallelogram Bound -/

/-- Exact rational bidegree-(2,2) chord sum and product identities on `y² = x³ + a x + b` (`x₁ ≠ x₂`). -/
theorem short_chord_sum_and_prod_identities {a b x₁ y₁ x₂ y₂ : ℚ}
    (he₁ : y₁ ^ 2 = x₁ ^ 3 + a * x₁ + b)
    (he₂ : y₂ ^ 2 = x₂ ^ 3 + a * x₂ + b)
    (hx : x₁ ≠ x₂) :
    let x_plus := ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂
    let x_minus := ((y₁ + y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂
    x_plus + x_minus =
      (2 * (x₁ + x₂) * (x₁ * x₂ + a) + 4 * b) / (x₁ - x₂) ^ 2 ∧
    x_plus * x_minus =
      ((x₁ * x₂ - a) ^ 2 - 4 * b * (x₁ + x₂)) / (x₁ - x₂) ^ 2 := by
  intro x_plus x_minus
  have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  refine ⟨?_, ?_⟩
  · dsimp [x_plus, x_minus]
    field_simp [hsub]
    linear_combination 2 * he₁ + 2 * he₂
  · have hprod_eq : x_plus * x_minus =
        ((y₁ ^ 2 + y₂ ^ 2 - (x₁ + x₂) * (x₁ - x₂) ^ 2) ^ 2 - 4 * y₁ ^ 2 * y₂ ^ 2) /
          (x₁ - x₂) ^ 4 := by
      dsimp [x_plus, x_minus]
      field_simp [hsub]
      ring
    rw [hprod_eq, he₁, he₂]
    field_simp [hsub]
    ring

/-- Homogeneous bidegree-(2,2) integer forms `W₀, W₁, W₂` for `short a b`. -/
def chordW0 (u₁ v₁ u₂ v₂ : ℤ) : ℤ :=
  (u₁ * v₂ - u₂ * v₁) ^ 2

def chordW1 (a b u₁ v₁ u₂ v₂ : ℤ) : ℤ :=
  2 * (u₁ * v₂ + u₂ * v₁) * (u₁ * u₂ + a * v₁ * v₂) + 4 * b * v₁ ^ 2 * v₂ ^ 2

def chordW2 (a b u₁ v₁ u₂ v₂ : ℤ) : ℤ :=
  (u₁ * u₂ - a * v₁ * v₂) ^ 2 - 4 * b * (u₁ * v₂ + u₂ * v₁) * v₁ * v₂

theorem chordW_natAbs_bounds (a b u₁ v₁ u₂ v₂ : ℤ) {M₁ M₂ : ℕ}
    (hu₁ : u₁.natAbs ≤ M₁) (hv₁ : v₁.natAbs ≤ M₁)
    (hu₂ : u₂.natAbs ≤ M₂) (hv₂ : v₂.natAbs ≤ M₂) :
    let K : ℕ := 4 + (1 + a.natAbs) ^ 2 + 4 * (1 + a.natAbs) + 8 * b.natAbs
    (chordW0 u₁ v₁ u₂ v₂).natAbs ≤ K * M₁ ^ 2 * M₂ ^ 2 ∧
    (chordW1 a b u₁ v₁ u₂ v₂).natAbs ≤ K * M₁ ^ 2 * M₂ ^ 2 ∧
    (chordW2 a b u₁ v₁ u₂ v₂).natAbs ≤ K * M₁ ^ 2 * M₂ ^ 2 := by
  intro K
  set M : ℕ := M₁ * M₂
  have hM2_eq : M₁ ^ 2 * M₂ ^ 2 = M * M := by dsimp [M]; ring
  have hp1 : (u₁ * v₂).natAbs ≤ M := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul hu₁ hv₂
  have hp2 : (u₂ * v₁).natAbs ≤ M := by
    rw [Int.natAbs_mul, mul_comm]; exact Nat.mul_le_mul hv₁ hu₂
  have hp3 : (u₁ * u₂).natAbs ≤ M := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul hu₁ hu₂
  have hp4 : (v₁ * v₂).natAbs ≤ M := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul hv₁ hv₂
  have hdiff_uv : (u₁ * v₂ - u₂ * v₁).natAbs ≤ 2 * M := by
    have h := Int.natAbs_sub_le (u₁ * v₂) (u₂ * v₁); omega
  have hsum_uv : (u₁ * v₂ + u₂ * v₁).natAbs ≤ 2 * M := by
    have h := Int.natAbs_add_le (u₁ * v₂) (u₂ * v₁); omega
  have h_uu_add : (u₁ * u₂ + a * v₁ * v₂).natAbs ≤ (1 + a.natAbs) * M := by
    have h := Int.natAbs_add_le (u₁ * u₂) (a * (v₁ * v₂))
    have ha : (a * (v₁ * v₂)).natAbs ≤ a.natAbs * M := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ hp4
    rw [mul_assoc]
    nlinarith
  have h_uu_sub : (u₁ * u₂ - a * v₁ * v₂).natAbs ≤ (1 + a.natAbs) * M := by
    have h := Int.natAbs_sub_le (u₁ * u₂) (a * (v₁ * v₂))
    have ha : (a * (v₁ * v₂)).natAbs ≤ a.natAbs * M := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ hp4
    rw [mul_assoc]
    nlinarith
  have hK_ge4 : 4 ≤ K := by dsimp [K]; omega
  have hK_ge_w1 : 4 * (1 + a.natAbs) + 4 * b.natAbs ≤ K := by dsimp [K]; omega
  have hK_ge_w2 : (1 + a.natAbs) ^ 2 + 8 * b.natAbs ≤ K := by dsimp [K]; omega
  refine ⟨?_, ?_, ?_⟩
  · unfold chordW0
    rw [Int.natAbs_pow, Nat.mul_assoc, hM2_eq]
    have hsq : (u₁ * v₂ - u₂ * v₁).natAbs ^ 2 ≤ 4 * (M * M) := by
      calc (u₁ * v₂ - u₂ * v₁).natAbs ^ 2
          = (u₁ * v₂ - u₂ * v₁).natAbs * (u₁ * v₂ - u₂ * v₁).natAbs := sq _
        _ ≤ (2 * M) * (2 * M) := Nat.mul_le_mul hdiff_uv hdiff_uv
        _ = 4 * (M * M) := by ring
    exact hsq.trans (Nat.mul_le_mul_right (M * M) hK_ge4)
  · unfold chordW1
    rw [Nat.mul_assoc, hM2_eq]
    have h := Int.natAbs_add_le
      (2 * (u₁ * v₂ + u₂ * v₁) * (u₁ * u₂ + a * v₁ * v₂))
      (4 * b * v₁ ^ 2 * v₂ ^ 2)
    have ht1 : (2 * (u₁ * v₂ + u₂ * v₁) * (u₁ * u₂ + a * v₁ * v₂)).natAbs ≤
        4 * (1 + a.natAbs) * (M * M) := by
      rw [Int.natAbs_mul, Int.natAbs_mul]
      have h2 : (2 : ℤ).natAbs = 2 := rfl
      rw [h2, Nat.mul_assoc]
      calc 2 * ((u₁ * v₂ + u₂ * v₁).natAbs * (u₁ * u₂ + a * v₁ * v₂).natAbs)
          ≤ 2 * ((2 * M) * ((1 + a.natAbs) * M)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul hsum_uv h_uu_add)
        _ = 4 * (1 + a.natAbs) * (M * M) := by ring
    have ht2 : (4 * b * v₁ ^ 2 * v₂ ^ 2).natAbs ≤ 4 * b.natAbs * (M * M) := by
      have hassoc : 4 * b * v₁ ^ 2 * v₂ ^ 2 = (4 * b) * ((v₁ * v₂) * (v₁ * v₂)) := by ring
      rw [hassoc, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul]
      have h4 : (4 : ℤ).natAbs = 4 := rfl
      rw [h4]
      exact Nat.mul_le_mul_left (4 * b.natAbs) (Nat.mul_le_mul hp4 hp4)
    calc (2 * (u₁ * v₂ + u₂ * v₁) * (u₁ * u₂ + a * v₁ * v₂) + 4 * b * v₁ ^ 2 * v₂ ^ 2).natAbs
        ≤ 4 * (1 + a.natAbs) * (M * M) + 4 * b.natAbs * (M * M) :=
          h.trans (Nat.add_le_add ht1 ht2)
      _ = (4 * (1 + a.natAbs) + 4 * b.natAbs) * (M * M) := by ring
      _ ≤ K * (M * M) := Nat.mul_le_mul_right (M * M) hK_ge_w1
  · unfold chordW2
    rw [Nat.mul_assoc, hM2_eq]
    have h := Int.natAbs_sub_le
      ((u₁ * u₂ - a * v₁ * v₂) ^ 2)
      (4 * b * (u₁ * v₂ + u₂ * v₁) * v₁ * v₂)
    have ht1 : ((u₁ * u₂ - a * v₁ * v₂) ^ 2).natAbs ≤
        (1 + a.natAbs) ^ 2 * (M * M) := by
      rw [Int.natAbs_pow]
      calc (u₁ * u₂ - a * v₁ * v₂).natAbs ^ 2
          ≤ ((1 + a.natAbs) * M) ^ 2 := Nat.pow_le_pow_left h_uu_sub 2
        _ = (1 + a.natAbs) ^ 2 * (M * M) := by ring
    have ht2 : (4 * b * (u₁ * v₂ + u₂ * v₁) * v₁ * v₂).natAbs ≤
        8 * b.natAbs * (M * M) := by
      have hassoc : 4 * b * (u₁ * v₂ + u₂ * v₁) * v₁ * v₂ =
          (4 * b) * ((u₁ * v₂ + u₂ * v₁) * (v₁ * v₂)) := by ring
      rw [hassoc, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul]
      have h4 : (4 : ℤ).natAbs = 4 := rfl
      rw [h4]
      calc 4 * b.natAbs * ((u₁ * v₂ + u₂ * v₁).natAbs * (v₁ * v₂).natAbs)
          ≤ 4 * b.natAbs * ((2 * M) * M) :=
            Nat.mul_le_mul_left (4 * b.natAbs) (Nat.mul_le_mul hsum_uv hp4)
        _ = 8 * b.natAbs * (M * M) := by ring
    calc ((u₁ * u₂ - a * v₁ * v₂) ^ 2 - 4 * b * (u₁ * v₂ + u₂ * v₁) * v₁ * v₂).natAbs
        ≤ (1 + a.natAbs) ^ 2 * (M * M) + 8 * b.natAbs * (M * M) :=
          h.trans (Nat.add_le_add ht1 ht2)
      _ = ((1 + a.natAbs) ^ 2 + 8 * b.natAbs) * (M * M) := by ring
      _ ≤ K * (M * M) := Nat.mul_le_mul_right (M * M) hK_ge_w2

/-- **One-Sided Upper Parallelogram Law (`short_naiveHeight_parallelogram_upper`):**
    For all `P, Q` on `y² = x³ + a x + b` (`4a³ + 27b² ≠ 0`),
    `h(P + Q) + h(P - Q) ≤ 2 h(P) + 2 h(Q) + C_up`. -/
theorem short_naiveHeight_parallelogram_upper (a b : ℤ) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    ∃ C_up : ℝ, 0 ≤ C_up ∧
      ∀ P Q : (ReductionOfPoints.short (a : ℚ) (b : ℚ)).Point,
        shortNaiveHeight (P + Q) + shortNaiveHeight (P - Q) ≤
          2 * shortNaiveHeight P + 2 * shortNaiveHeight Q + C_up := by
  obtain ⟨C_dbl, hCdbl_nn, hbdd⟩ := short_naiveHeight_doubling_bound a b hΔ
  let K : ℕ := 4 + (1 + a.natAbs) ^ 2 + 4 * (1 + a.natAbs) + 8 * b.natAbs
  have hK_ge1 : 1 ≤ 2 * K := by dsimp [K]; omega
  let C_up : ℝ := max C_dbl (Real.log ((2 * K : ℕ) : ℝ))
  have hlogK_nn : 0 ≤ Real.log ((2 * K : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hK_ge1)
  refine ⟨C_up, le_trans hCdbl_nn (le_max_left _ _), fun P Q ↦ ?_⟩
  by_cases hP0 : P = 0
  · subst hP0
    rw [zero_add, zero_sub, shortNaiveHeight_neg, shortNaiveHeight_zero]
    have hCu : 0 ≤ C_up := le_trans hCdbl_nn (le_max_left _ _)
    linarith
  · cases P with
    | zero => exact absurd rfl hP0
    | some x₁ y₁ h₁ =>
      by_cases hQ0 : Q = 0
      · subst hQ0
        rw [add_zero, sub_zero, shortNaiveHeight_zero]
        have hCu : 0 ≤ C_up := le_trans hCdbl_nn (le_max_left _ _)
        linarith
      · cases Q with
        | zero => exact absurd rfl hQ0
        | some x₂ y₂ h₂ =>
          let P₀ : (ReductionOfPoints.short (a : ℚ) (b : ℚ)).Point := .some x₁ y₁ h₁
          let Q₀ : (ReductionOfPoints.short (a : ℚ) (b : ℚ)).Point := .some x₂ y₂ h₂
          change shortNaiveHeight (P₀ + Q₀) + shortNaiveHeight (P₀ - Q₀) ≤
            2 * shortNaiveHeight P₀ + 2 * shortNaiveHeight Q₀ + C_up
          have e₁ := (equation_short (a : ℚ) (b : ℚ) x₁ y₁).mp h₁.1
          have e₂ := (equation_short (a : ℚ) (b : ℚ) x₂ y₂).mp h₂.1
          by_cases hx : x₁ = x₂
          · subst hx
            have hprod_y : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination e₁ - e₂
            rcases mul_eq_zero.mp hprod_y with hy_eq | hy_neg
            · have hy : y₁ = y₂ := sub_eq_zero.mp hy_eq
              subst hy
              have hPQ : Q₀ = P₀ := rfl
              rw [hPQ, sub_self, shortNaiveHeight_zero, add_zero, ← two_nsmul]
              have hd := (abs_le.mp (hbdd P₀)).2
              have hCu : C_dbl ≤ C_up := le_max_left _ _
              linarith
            · have hy : y₂ = -y₁ := by linarith
              have hQneg : Q₀ = -P₀ := by
                dsimp [P₀, Q₀]
                rw [WeierstrassCurve.Affine.Point.some.injEq]
                exact ⟨rfl, by simp [ReductionOfPoints.short, hy]⟩
              rw [hQneg, add_neg_cancel, sub_neg_eq_add, shortNaiveHeight_zero, zero_add,
                shortNaiveHeight_neg, ← two_nsmul]
              have hd := (abs_le.mp (hbdd P₀)).2
              have hCu : C_dbl ≤ C_up := le_max_left _ _
              linarith
          · have hx_neg : x₁ ≠ x₂ := hx
            have hsum_pt : P₀ + Q₀ = .some
                (((ReductionOfPoints.short (a : ℚ) (b : ℚ)).addX x₁ x₂
                  ((ReductionOfPoints.short (a : ℚ) (b : ℚ)).slope x₁ x₂ y₁ y₂)))
                (((ReductionOfPoints.short (a : ℚ) (b : ℚ)).addY x₁ x₂ y₁
                  ((ReductionOfPoints.short (a : ℚ) (b : ℚ)).slope x₁ x₂ y₁ y₂)))
                (WeierstrassCurve.Affine.nonsingular_add h₁ h₂ (fun h ↦ hx h.1)) :=
              WeierstrassCurve.Affine.Point.add_of_X_ne hx
            have hnegQ : -Q₀ = .some x₂ (-y₂) (by
                have hn := (WeierstrassCurve.Affine.nonsingular_neg x₂ y₂).mpr h₂
                rwa [negY_short] at hn) := by
              dsimp [Q₀]
              rw [WeierstrassCurve.Affine.Point.some.injEq]
              exact ⟨rfl, negY_short (a : ℚ) (b : ℚ) x₂ y₂⟩
            have hdiff_pt : P₀ - Q₀ = .some
                (((ReductionOfPoints.short (a : ℚ) (b : ℚ)).addX x₁ x₂
                  ((ReductionOfPoints.short (a : ℚ) (b : ℚ)).slope x₁ x₂ y₁ (-y₂))))
                (((ReductionOfPoints.short (a : ℚ) (b : ℚ)).addY x₁ x₂ y₁
                  ((ReductionOfPoints.short (a : ℚ) (b : ℚ)).slope x₁ x₂ y₁ (-y₂))))
                (WeierstrassCurve.Affine.nonsingular_add h₁ (by
                  have hn := (WeierstrassCurve.Affine.nonsingular_neg x₂ y₂).mpr h₂
                  rwa [negY_short] at hn) (fun h ↦ hx h.1)) := by
              rw [sub_eq_add_neg, hnegQ]
              exact WeierstrassCurve.Affine.Point.add_of_X_ne hx
            set x_plus : ℚ := ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂
            set x_minus : ℚ := ((y₁ + y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂
            have hxp_eq : (ReductionOfPoints.short (a : ℚ) (b : ℚ)).addX x₁ x₂
                ((ReductionOfPoints.short (a : ℚ) (b : ℚ)).slope x₁ x₂ y₁ y₂) = x_plus := by
              rw [addX_short, WeierstrassCurve.Affine.slope_of_X_ne hx]
            have hxm_eq : (ReductionOfPoints.short (a : ℚ) (b : ℚ)).addX x₁ x₂
                ((ReductionOfPoints.short (a : ℚ) (b : ℚ)).slope x₁ x₂ y₁ (-y₂)) = x_minus := by
              rw [addX_short, WeierstrassCurve.Affine.slope_of_X_ne hx, sub_neg_eq_add]
            have hh_add : shortNaiveHeight (P₀ + Q₀) = ratLogHeight x_plus := by
              rw [hsum_pt, shortNaiveHeight_some, hxp_eq]
            have hh_sub : shortNaiveHeight (P₀ - Q₀) = ratLogHeight x_minus := by
              rw [hdiff_pt, shortNaiveHeight_some, hxm_eq]
            obtain ⟨hvieta_s, hvieta_p⟩ := short_chord_sum_and_prod_identities e₁ e₂ hx
            let u₁ : ℤ := x₁.num
            let v₁ : ℤ := x₁.den
            let u₂ : ℤ := x₂.num
            let v₂ : ℤ := x₂.den
            have hv1_ne : (v₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x₁.den_nz
            have hv2_ne : (v₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x₂.den_nz
            have hx1_f : x₁ = (u₁ : ℚ) / (v₁ : ℚ) := (Rat.num_div_den x₁).symm
            have hx2_f : x₂ = (u₂ : ℚ) / (v₂ : ℚ) := (Rat.num_div_den x₂).symm
            have huv_ne : u₁ * v₂ - u₂ * v₁ ≠ 0 := by
              intro hz
              apply hx
              rw [hx1_f, hx2_f, div_eq_div_iff hv1_ne hv2_ne]
              exact_mod_cast sub_eq_zero.mp hz
            have hW0_ne : chordW0 u₁ v₁ u₂ v₂ ≠ 0 := pow_ne_zero 2 huv_ne
            have hsum_W : x_plus + x_minus =
                (chordW1 a b u₁ v₁ u₂ v₂ : ℚ) / (chordW0 u₁ v₁ u₂ v₂ : ℚ) := by
              rw [hvieta_s, hx1_f, hx2_f]
              unfold chordW1 chordW0
              push_cast
              have hsub_ne : (u₁ : ℚ) / (v₁ : ℚ) - (u₂ : ℚ) / (v₂ : ℚ) ≠ 0 := by
                rw [← hx1_f, ← hx2_f]; exact sub_ne_zero.mpr hx
              have hW0_q : ((u₁ : ℚ) * (v₂ : ℚ) - (u₂ : ℚ) * (v₁ : ℚ)) ^ 2 ≠ 0 := by
                exact_mod_cast hW0_ne
              field_simp [hv1_ne, hv2_ne, hsub_ne, hW0_q]
            have hprod_W : x_plus * x_minus =
                (chordW2 a b u₁ v₁ u₂ v₂ : ℚ) / (chordW0 u₁ v₁ u₂ v₂ : ℚ) := by
              rw [hvieta_p, hx1_f, hx2_f]
              unfold chordW2 chordW0
              push_cast
              have hsub_ne : (u₁ : ℚ) / (v₁ : ℚ) - (u₂ : ℚ) / (v₂ : ℚ) ≠ 0 := by
                rw [← hx1_f, ← hx2_f]; exact sub_ne_zero.mpr hx
              have hW0_q : ((u₁ : ℚ) * (v₂ : ℚ) - (u₂ : ℚ) * (v₁ : ℚ)) ^ 2 ≠ 0 := by
                exact_mod_cast hW0_ne
              field_simp [hv1_ne, hv2_ne, hsub_ne, hW0_q]
            have hmult_le := coprime_vieta_multHeight_mul_le x_plus x_minus hW0_ne hsum_W hprod_W
            let M₁ : ℕ := ratMultHeight x₁
            let M₂ : ℕ := ratMultHeight x₂
            have hu1_le : u₁.natAbs ≤ M₁ := le_max_left _ _
            have hv1_le : v₁.natAbs ≤ M₁ := by
              dsimp [v₁, M₁]; exact le_max_right _ _
            have hu2_le : u₂.natAbs ≤ M₂ := le_max_left _ _
            have hv2_le : v₂.natAbs ≤ M₂ := by
              dsimp [v₂, M₂]; exact le_max_right _ _
            obtain ⟨hb0, hb1, hb2⟩ := chordW_natAbs_bounds a b u₁ v₁ u₂ v₂ hu1_le hv1_le hu2_le hv2_le
            have hmaxW : max (chordW0 u₁ v₁ u₂ v₂).natAbs
                (max (chordW1 a b u₁ v₁ u₂ v₂).natAbs (chordW2 a b u₁ v₁ u₂ v₂).natAbs) ≤
                K * M₁ ^ 2 * M₂ ^ 2 :=
              max_le hb0 (max_le hb1 hb2)
            have htot_nat : ratMultHeight x_plus * ratMultHeight x_minus ≤
                (2 * K) * M₁ ^ 2 * M₂ ^ 2 := by
              have h1 := hmult_le.trans (Nat.mul_le_mul_left 2 hmaxW)
              linarith [show 2 * (K * M₁ ^ 2 * M₂ ^ 2) = (2 * K) * M₁ ^ 2 * M₂ ^ 2 by ring]
            have hHp_pos : (0 : ℝ) < (ratMultHeight x_plus : ℝ) := by
              exact_mod_cast ratMultHeight_pos x_plus
            have hHm_pos : (0 : ℝ) < (ratMultHeight x_minus : ℝ) := by
              exact_mod_cast ratMultHeight_pos x_minus
            have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast ratMultHeight_pos x₁
            have hM2_pos : (0 : ℝ) < (M₂ : ℝ) := by exact_mod_cast ratMultHeight_pos x₂
            have h2K_pos : (0 : ℝ) < ((2 * K : ℕ) : ℝ) := by exact_mod_cast hK_ge1
            have htot_real : (ratMultHeight x_plus : ℝ) * (ratMultHeight x_minus : ℝ) ≤
                ((2 * K : ℕ) : ℝ) * (M₁ : ℝ) ^ 2 * (M₂ : ℝ) ^ 2 := by
              exact_mod_cast htot_nat
            have hlog_le := Real.log_le_log (mul_pos hHp_pos hHm_pos) htot_real
            rw [Real.log_mul hHp_pos.ne' hHm_pos.ne',
              Real.log_mul (mul_pos h2K_pos (sq_pos_of_pos hM1_pos)).ne' (sq_pos_of_pos hM2_pos).ne',
              Real.log_mul h2K_pos.ne' (sq_pos_of_pos hM1_pos).ne',
              Real.log_pow, Real.log_pow] at hlog_le
            rw [hh_add, hh_sub]
            dsimp [P₀, Q₀, shortNaiveHeight, ratLogHeight, M₁, M₂] at hlog_le ⊢
            have hCu : Real.log ((2 * K : ℕ) : ℝ) ≤ C_up := le_max_right _ _
            linarith

/-- **Unconditional Two-Sided Silverman Parallelogram Bound (`short_naiveHeight_parallelogram_bound`):**
    Applies `short_naiveHeight_parallelogram_upper` to `(P + Q, P - Q)` together with
    `short_naiveHeight_doubling_bound` (`(P + Q) + (P - Q) = 2 • P`, `(P + Q) - (P - Q) = 2 • Q`),
    discharging `hpar` unconditionally on `(short a b).Point`! -/
theorem short_naiveHeight_parallelogram_bound (a b : ℤ) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    ∃ C_par : ℝ, 0 ≤ C_par ∧
      ∀ P Q : (ReductionOfPoints.short (a : ℚ) (b : ℚ)).Point,
        |shortNaiveHeight (P + Q) + shortNaiveHeight (P - Q) -
          2 * shortNaiveHeight P - 2 * shortNaiveHeight Q| ≤ C_par := by
  obtain ⟨C_dbl, hCdbl_nn, hbdd⟩ := short_naiveHeight_doubling_bound a b hΔ
  obtain ⟨C_up, hCup_nn, hup⟩ := short_naiveHeight_parallelogram_upper a b hΔ
  refine ⟨C_dbl + C_up, by positivity, fun P Q ↦ abs_le.mpr ⟨?_, ?_⟩⟩
  · have hup_shift := hup (P + Q) (P - Q)
    have h2P : (P + Q) + (P - Q) = (2 : ℕ) • P := by rw [two_nsmul]; abel
    have h2Q : (P + Q) - (P - Q) = (2 : ℕ) • Q := by rw [two_nsmul]; abel
    rw [h2P, h2Q] at hup_shift
    have hdP := (abs_le.mp (hbdd P)).1
    have hdQ := (abs_le.mp (hbdd Q)).1
    linarith
  · have hup_PQ := hup P Q
    linarith

/-! ## Section 3. Zero-Hypothesis General Integral Weierstrass Canonical Height, Pairing, & Regulator -/

/-- Pullback of `shortNaiveHeight` along `toShortPointEquiv E` (`char ℚ = 0 ∤ 6`) onto `(E.baseChange ℚ).toAffine.Point`. -/
noncomputable def weierstrassShortModelHeight (E : WeierstrassCurve ℤ)
    (P : (E.baseChange ℚ).toAffine.Point) : ℝ :=
  shortNaiveHeight (toShortPointEquiv E (by norm_num : (2 : ℚ) ≠ 0) (by norm_num : (3 : ℚ) ≠ 0) P)

/-- Global Néron–Tate canonical height `ĥ_E` on `(E.baseChange ℚ).toAffine.Point` (via `toShortPointEquiv`). -/
noncomputable def weierstrassCanonicalHeight (E : WeierstrassCurve ℤ) :
    (E.baseChange ℚ).toAffine.Point → ℝ :=
  neronTateHeight (weierstrassShortModelHeight E)

/-- Symmetric Néron–Tate height pairing `<P, Q>_E` on `(E.baseChange ℚ).toAffine.Point`. -/
noncomputable def weierstrassHeightPairing (E : WeierstrassCurve ℤ) :
    (E.baseChange ℚ).toAffine.Point → (E.baseChange ℚ).toAffine.Point → ℝ :=
  neronTatePairing (weierstrassShortModelHeight E)

/-- `r × r` Elliptic Regulator Gram matrix on `(E.baseChange ℚ).toAffine.Point`. -/
noncomputable def weierstrassRegulatorGram (E : WeierstrassCurve ℤ) {r : ℕ}
    (B : Fin r → (E.baseChange ℚ).toAffine.Point) : Matrix (Fin r) (Fin r) ℝ :=
  regulatorGramMatrix (weierstrassShortModelHeight E) B

/-- Elliptic Regulator `Reg_E(B) = det <B_i, B_j>_E` on `(E.baseChange ℚ).toAffine.Point`. -/
noncomputable def weierstrassRegulator (E : WeierstrassCurve ℤ) {r : ℕ}
    (B : Fin r → (E.baseChange ℚ).toAffine.Point) : ℝ :=
  ellipticRegulator (weierstrassShortModelHeight E) B

theorem short_disc_ne_zero_of_Δ_ne_zero (E : WeierstrassCurve ℤ) (hΔ : E.Δ ≠ 0) :
    4 * (shortA E) ^ 3 + 27 * (shortB E) ^ 2 ≠ 0 := by
  rw [short_disc_eq E]
  exact mul_ne_zero (by decide) hΔ

/-- Unconditional doubling, parallelogram, nonnegativity, and Northcott finiteness for
    `weierstrassShortModelHeight E` whenever `E.Δ ≠ 0`! -/
theorem weierstrassShortModelHeight_bounds_and_northcott (E : WeierstrassCurve ℤ) (hΔ : E.Δ ≠ 0) :
    (∀ P, 0 ≤ weierstrassShortModelHeight E P) ∧
    (∀ B : ℝ, { P : (E.baseChange ℚ).toAffine.Point | weierstrassShortModelHeight E P ≤ B }.Finite) ∧
    (∃ C_dbl ≥ 0, ∀ P,
      |weierstrassShortModelHeight E ((2 : ℕ) • P) - 4 * weierstrassShortModelHeight E P| ≤ C_dbl) ∧
    (∃ C_par ≥ 0, ∀ P Q,
      |weierstrassShortModelHeight E (P + Q) + weierstrassShortModelHeight E (P - Q) -
        2 * weierstrassShortModelHeight E P - 2 * weierstrassShortModelHeight E Q| ≤ C_par) := by
  let φ := toShortPointEquiv E (by norm_num : (2 : ℚ) ≠ 0) (by norm_num : (3 : ℚ) ≠ 0)
  have hΔ_short := short_disc_ne_zero_of_Δ_ne_zero E hΔ
  obtain ⟨C_dbl, hCd, hbdd_s⟩ := short_naiveHeight_doubling_bound (shortA E) (shortB E) hΔ_short
  obtain ⟨C_par, hCp, hpar_s⟩ := short_naiveHeight_parallelogram_bound (shortA E) (shortB E) hΔ_short
  refine ⟨fun P ↦ shortNaiveHeight_nonneg (φ P), fun B ↦ ?_, ⟨C_dbl, hCd, fun P ↦ ?_⟩,
    ⟨C_par, hCp, fun P Q ↦ ?_⟩⟩
  · have hS : { Q : (ReductionOfPoints.short (shortA E : ℚ) (shortB E : ℚ)).Point |
        shortNaiveHeight Q ≤ B }.Finite :=
      northcott_finite_shortNaiveHeight (shortA E : ℚ) (shortB E : ℚ) B
    exact hS.preimage φ.injective.injOn
  · unfold weierstrassShortModelHeight
    change |shortNaiveHeight (φ ((2 : ℕ) • P)) - 4 * shortNaiveHeight (φ P)| ≤ C_dbl
    rw [map_nsmul]
    exact hbdd_s (φ P)
  · unfold weierstrassShortModelHeight
    change |shortNaiveHeight (φ (P + Q)) + shortNaiveHeight (φ (P - Q)) -
      2 * shortNaiveHeight (φ P) - 2 * shortNaiveHeight (φ Q)| ≤ C_par
    rw [map_add, map_sub]
    exact hpar_s (φ P) (φ Q)

/-- **Zero-Hypothesis Néron–Tate Parallelogram & Quadratic Scaling on `E(ℚ)` (`E.Δ ≠ 0`):** -/
theorem weierstrassCanonicalHeight_parallelogram_and_zsmul
    (E : WeierstrassCurve ℤ) (hΔ : E.Δ ≠ 0) :
    (∀ P Q : (E.baseChange ℚ).toAffine.Point,
      weierstrassCanonicalHeight E (P + Q) + weierstrassCanonicalHeight E (P - Q) =
        2 * weierstrassCanonicalHeight E P + 2 * weierstrassCanonicalHeight E Q) ∧
    (∀ (m : ℤ) (P : (E.baseChange ℚ).toAffine.Point),
      weierstrassCanonicalHeight E (m • P) = (m : ℝ) ^ 2 * weierstrassCanonicalHeight E P) := by
  obtain ⟨_, _, ⟨_, _, hbdd⟩, ⟨_, _, hpar⟩⟩ := weierstrassShortModelHeight_bounds_and_northcott E hΔ
  exact ⟨neronTateHeight_parallelogram (weierstrassShortModelHeight E) hbdd hpar,
    neronTateHeight_zsmul (weierstrassShortModelHeight E) hbdd hpar⟩

/-- **Zero-Hypothesis `ℤ`-Bilinearity of `<P, Q>_E` on `E(ℚ)` (`E.Δ ≠ 0`):** -/
theorem weierstrassHeightPairing_bilinear
    (E : WeierstrassCurve ℤ) (hΔ : E.Δ ≠ 0) :
    (∀ P Q, weierstrassHeightPairing E P Q = weierstrassHeightPairing E Q P) ∧
    (∀ P Q R, weierstrassHeightPairing E (P + Q) R =
      weierstrassHeightPairing E P R + weierstrassHeightPairing E Q R) ∧
    (∀ (m : ℤ) P Q, weierstrassHeightPairing E (m • P) Q =
      (m : ℝ) * weierstrassHeightPairing E P Q) := by
  obtain ⟨_, _, ⟨_, _, hbdd⟩, ⟨_, _, hpar⟩⟩ := weierstrassShortModelHeight_bounds_and_northcott E hΔ
  exact ⟨neronTatePairing_symm (weierstrassShortModelHeight E),
    neronTatePairing_add_left (weierstrassShortModelHeight E) hbdd hpar,
    neronTatePairing_zsmul_left (weierstrassShortModelHeight E) hbdd hpar⟩

/-- **Zero-Hypothesis Northcott Torsion Kernel on `E(ℚ)` (`weierstrassCanonicalHeight_eq_zero_iff_torsion`):**
    For EVERY `E : WeierstrassCurve ℤ` with `E.Δ ≠ 0`, `0 ≤ ĥ_E(P)` and
    `ĥ_E(P) = 0 ↔ ∃ n > 0, n • P = 0`! -/
theorem weierstrassCanonicalHeight_eq_zero_iff_torsion
    (E : WeierstrassCurve ℤ) (hΔ : E.Δ ≠ 0)
    (P : (E.baseChange ℚ).toAffine.Point) :
    0 ≤ weierstrassCanonicalHeight E P ∧
      (weierstrassCanonicalHeight E P = 0 ↔ ∃ n : ℕ, 0 < n ∧ n • P = 0) := by
  obtain ⟨hnn, hnorth, ⟨_, _, hbdd⟩, _⟩ := weierstrassShortModelHeight_bounds_and_northcott E hΔ
  exact neronTateHeight_eq_zero_iff_torsion (weierstrassShortModelHeight E) hbdd hnn hnorth P

/-- **Zero-Hypothesis Elliptic Regulator Sublattice Index-Square Scaling & `GL_r(ℤ)` Invariance:** -/
theorem weierstrassRegulator_sublattice_index_sq
    (E : WeierstrassCurve ℤ) (hΔ : E.Δ ≠ 0) {r : ℕ}
    (B : Fin r → (E.baseChange ℚ).toAffine.Point)
    (A : Matrix (Fin r) (Fin r) ℤ) :
    weierstrassRegulator E (fun i ↦ ∑ j : Fin r, A i j • B j) =
      (A.det : ℝ) ^ 2 * weierstrassRegulator E B := by
  obtain ⟨_, _, ⟨_, _, hbdd⟩, ⟨_, _, hpar⟩⟩ := weierstrassShortModelHeight_bounds_and_northcott E hΔ
  exact ellipticRegulator_sublattice_index_sq (weierstrassShortModelHeight E) hbdd hpar B A

theorem weierstrassRegulator_inv_of_det_pm_one
    (E : WeierstrassCurve ℤ) (hΔ : E.Δ ≠ 0) {r : ℕ}
    (B : Fin r → (E.baseChange ℚ).toAffine.Point)
    (A : Matrix (Fin r) (Fin r) ℤ) (hdet : A.det ^ 2 = 1) :
    weierstrassRegulator E (fun i ↦ ∑ j : Fin r, A i j • B j) = weierstrassRegulator E B := by
  obtain ⟨_, _, ⟨_, _, hbdd⟩, ⟨_, _, hpar⟩⟩ := weierstrassShortModelHeight_bounds_and_northcott E hΔ
  exact ellipticRegulator_inv_of_det_pm_one (weierstrassShortModelHeight E) hbdd hpar B A hdet

/-! ## Section 4. Concrete Rank-2 Lattice Height Positivity on `curve389a1` & Torsion Zero on `curve11a1` -/

/-- **Unconditional Rank-2 Lattice Canonical Height Positivity on `E389a1(ℚ)`
    (`curve389a1_lattice_canonical_height_pos`):**
    For EVERY `(c₁, c₂) ∈ ℤ²` with `c₁ ≠ 0 ∨ c₂ ≠ 0`, the canonical height
    `weierstrassCanonicalHeight curve389a1 (c₁ • P1_389 + c₂ • P2_389)` is **strictly positive**! -/
theorem curve389a1_lattice_canonical_height_pos {c₁ c₂ : ℤ} (hne : c₁ ≠ 0 ∨ c₂ ≠ 0) :
    0 < weierstrassCanonicalHeight curve389a1 (c₁ • P1_389 + c₂ • P2_389) := by
  have hΔ : curve389a1.Δ ≠ 0 := by rw [curve389a1_Δ]; decide
  obtain ⟨hnn, hiff⟩ :=
    weierstrassCanonicalHeight_eq_zero_iff_torsion curve389a1 hΔ (c₁ • P1_389 + c₂ • P2_389)
  refine lt_of_le_of_ne hnn (fun hz ↦ ?_)
  obtain ⟨n, hn_pos, hntors⟩ := hiff.mp hz.symm
  have hpt0 : c₁ • P1_389 + c₂ • P2_389 = 0 :=
    curve389a1_rat_torsion_trivial _ n hn_pos hntors
  obtain ⟨hc1, hc2⟩ := curve389a1_P1_P2_z_linearIndependent c₁ c₂ hpt0
  rcases hne with h1 | h2
  · exact h1 hc1
  · exact h2 hc2

/-- **Unconditional Torsion Vanishing Contrast on `E11a1(ℚ)` (`curve11a1_P_tors11_canonical_height_zero`):**
    On `curve11a1`, `P_tors11 = (5, 5) ≠ 0` yet `weierstrassCanonicalHeight curve11a1 P_tors11 = 0`! -/
theorem curve11a1_P_tors11_canonical_height_zero :
    P_tors11 ≠ 0 ∧ weierstrassCanonicalHeight curve11a1 P_tors11 = 0 := by
  have hΔ : curve11a1.Δ ≠ 0 := by rw [curve11a1_Δ]; decide
  refine ⟨P_tors11_ne_zero, ?_⟩
  exact (weierstrassCanonicalHeight_eq_zero_iff_torsion curve11a1 hΔ P_tors11).2.mpr
    ⟨5, by decide, five_nsmul_P_tors11⟩

end Aperanton.WeierstrassHeightParallelogram

#print axioms Aperanton.WeierstrassHeightParallelogram.vieta_int_gcd_eq_one
#print axioms Aperanton.WeierstrassHeightParallelogram.coprime_vieta_multHeight_mul_le
#print axioms Aperanton.WeierstrassHeightParallelogram.vieta_factor_two_needed_witness
#print axioms Aperanton.WeierstrassHeightParallelogram.short_chord_sum_and_prod_identities
#print axioms Aperanton.WeierstrassHeightParallelogram.short_naiveHeight_parallelogram_upper
#print axioms Aperanton.WeierstrassHeightParallelogram.short_naiveHeight_parallelogram_bound
#print axioms Aperanton.WeierstrassHeightParallelogram.weierstrassShortModelHeight_bounds_and_northcott
#print axioms Aperanton.WeierstrassHeightParallelogram.weierstrassCanonicalHeight_parallelogram_and_zsmul
#print axioms Aperanton.WeierstrassHeightParallelogram.weierstrassHeightPairing_bilinear
#print axioms Aperanton.WeierstrassHeightParallelogram.weierstrassCanonicalHeight_eq_zero_iff_torsion
#print axioms Aperanton.WeierstrassHeightParallelogram.weierstrassRegulator_sublattice_index_sq
#print axioms Aperanton.WeierstrassHeightParallelogram.weierstrassRegulator_inv_of_det_pm_one
#print axioms Aperanton.WeierstrassHeightParallelogram.curve389a1_lattice_canonical_height_pos
#print axioms Aperanton.WeierstrassHeightParallelogram.curve11a1_P_tors11_canonical_height_zero
