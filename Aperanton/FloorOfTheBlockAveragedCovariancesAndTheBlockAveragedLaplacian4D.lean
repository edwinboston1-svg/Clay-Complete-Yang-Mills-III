/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BlockAveragesOfTheLatticeLaplacianConvergeToTheFixedPointForm4D
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The floor of the block-averaged covariances and the block-averaged Laplacian

Namespace `Aperanton.FloorOfTheBlockAveragedCovariancesAndTheBlockAveragedLaplacian4D`.

The covariances `C J = (softStep κ)^[J] latticeCov` of the block averages of the lattice
Gaussian field are bounded below, at every rung, by one function of the momentum,

    lowCov k = (∏ over μ of sinc² (k μ / 2)) / (∑ over μ of (k μ)²),

and on the Brillouin zone `|k μ| ≤ π` that function is at least
`zoneFloor = (2/π)^(2d) / (d π²)`. The quadratic form of the block-averaged field,
`blockLaplacian κ J k = (C J k)⁻¹`, therefore converges to
`fixedPointLaplacian κ k = (fixedPointCov κ k)⁻¹` at the rate `4 ^ (-J)`.

## What it proves
* `sinc_eq_cos_mul_sinc_half`: `sinc x = cos (x/2) * sinc (x/2)`.
* `two_div_pi_le_sinc`: `2/π ≤ sinc x` for `|x| ≤ π/2`.
* `lowCov_le_blockStep_lowCov`: `lowCov k ≤ blockStep lowCov k` at every momentum: the term of
  the alias zero of the block step of `lowCov` is `lowCov`, and the other terms are `≥ 0`.
* `lowCov_le_latticeCov`: `lowCov k ≤ latticeCov k` where the symbol is not zero.
* `lowCov_le_iterate`, `lowCov_le_fixedPointCov`: for `κ ≥ 0`, `lowCov k ≤ C J k` at every
  `J`, and `lowCov k ≤ fixedPointCov κ k`.
* `zoneFloor_le_lowCov`: on the Brillouin zone, `zoneFloor ≤ lowCov k`.
* `abs_inv_sub_inv_le`: `|a⁻¹ - b⁻¹| ≤ |a - b| / m²` for `a, b ≥ m > 0`.
* `abs_blockLaplacian_succ_sub_le`: for `0 < m ≤ lowCov k`,
  `|blockLaplacian κ (J + 1) k - blockLaplacian κ J k| ≤ (3/16 + κ) / m² / 4 ^ J`.
* `abs_blockLaplacian_sub_fixedPointLaplacian_le`: for `0 < m ≤ lowCov k`,
  `|blockLaplacian κ J k - fixedPointLaplacian κ k| ≤ (4/3) (3/16 + κ) / m² / 4 ^ J`.
* `abs_blockLaplacian_sub_le_of_zone`: the same on the Brillouin zone with `m = zoneFloor`.
* `block_laplacian_of_latLaplacian4`: four dimensions, the sharp kernel, on `latLaplacian4 1`:
  `|blockLaplacian 0 J k - fixedPointLaplacian 0 k| ≤ (1/4) / zoneFloor² / 4 ^ J` with
  `zoneFloor = (2/π)^8 / (4 π²)`.
-/

set_option autoImplicit false

namespace Aperanton.FloorOfTheBlockAveragedCovariancesAndTheBlockAveragedLaplacian4D

open Filter Topology
open Aperanton.BlockAveragesOfTheLatticeLaplacianConvergeToTheFixedPointForm4D

noncomputable section

/-! ## Section 1. The function `sin x / x` -/

/-- `sinc x = cos (x/2) * sinc (x/2)`. -/
theorem sinc_eq_cos_mul_sinc_half (x : ℝ) :
    Real.sinc x = Real.cos (x / 2) * Real.sinc (x / 2) := by
  by_cases h : x = 0
  · rw [h]
    simp
  · have h2 : x / 2 ≠ 0 := div_ne_zero h two_ne_zero
    have hs : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
      rw [← Real.sin_two_mul]
      congr 1
      ring
    rw [Real.sinc_of_ne_zero h, Real.sinc_of_ne_zero h2, hs]
    ring

theorem sinc_sq_le_one (x : ℝ) : Real.sinc x ^ 2 ≤ 1 := by
  have h1 := Real.sinc_le_one x
  have h2 := Real.neg_one_le_sinc x
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by linarith : (0 : ℝ) ≤ 1 + Real.sinc x)]

/-- `sin x = x * sinc x`. -/
theorem sin_eq_mul_sinc (x : ℝ) : Real.sin x = x * Real.sinc x := by
  by_cases h : x = 0
  · rw [h]
    simp
  · rw [Real.sinc_of_ne_zero h]
    field_simp

/-- `2/π ≤ sinc x` for `|x| ≤ π/2`. -/
theorem two_div_pi_le_sinc {x : ℝ} (hx : |x| ≤ Real.pi / 2) : 2 / Real.pi ≤ Real.sinc x := by
  have hpos : ∀ y : ℝ, 0 < y → y ≤ Real.pi / 2 → 2 / Real.pi ≤ Real.sinc y := by
    intro y hy hy'
    rw [Real.sinc_of_ne_zero hy.ne', le_div_iff₀ hy]
    exact Real.mul_le_sin hy.le hy'
  rcases lt_trichotomy x 0 with h | h | h
  · have h' := hpos (-x) (by linarith) (by linarith [(abs_le.mp hx).1])
    rwa [Real.sinc_neg] at h'
  · rw [h, Real.sinc_zero, div_le_one Real.pi_pos]
    exact Real.two_le_pi
  · exact hpos x h (le_trans (le_abs_self x) hx)

/-- `|a⁻¹ - b⁻¹| ≤ |a - b| / m²` for `a, b ≥ m > 0`. -/
theorem abs_inv_sub_inv_le {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |a⁻¹ - b⁻¹| ≤ |a - b| / m ^ 2 := by
  have ha0 : 0 < a := lt_of_lt_of_le hm ha
  have hb0 : 0 < b := lt_of_lt_of_le hm hb
  have hab : 0 < a * b := mul_pos ha0 hb0
  have hmm : m ^ 2 ≤ a * b := by
    have h := mul_le_mul ha hb hm.le ha0.le
    nlinarith [h]
  rw [inv_sub_inv ha0.ne' hb0.ne', abs_div, abs_sub_comm b a, abs_of_pos hab,
    div_le_iff₀ hab, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hm 2)]
  exact mul_le_mul_of_nonneg_left hmm (abs_nonneg _)

/-- `x / c ≤ y / c` for `x ≤ y` and `c > 0`. -/
theorem div_le_div_of_le_of_pos {x y c : ℝ} (h : x ≤ y) (hc : 0 < c) : x / c ≤ y / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hc.le)

/-! ## Section 2. The function below every block-averaged covariance -/

section Floor

variable {ι : Type*} [Fintype ι]

/-- The function below the covariances: `∏ μ, sinc² (k μ / 2) / ∑ μ, (k μ)²`. -/
def lowCov (k : ι → ℝ) : ℝ := (∏ μ, Real.sinc (k μ / 2) ^ 2) / ∑ μ, k μ ^ 2

theorem lowCov_nonneg (k : ι → ℝ) : 0 ≤ lowCov k :=
  div_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem lapSymbol_nonneg (k : ι → ℝ) : 0 ≤ lapSymbol k :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

theorem lapSymbol_le_sum_sq (k : ι → ℝ) : lapSymbol k ≤ ∑ μ, k μ ^ 2 := by
  unfold lapSymbol
  refine Finset.sum_le_sum fun μ _ ↦ ?_
  have h := Real.sin_sq_le_sq (x := k μ / 2)
  nlinarith [h]

/-- `lowCov k ≤ latticeCov k` where the symbol is not zero. -/
theorem lowCov_le_latticeCov {k : ι → ℝ} (hk : lapSymbol k ≠ 0) : lowCov k ≤ latticeCov k := by
  have hpos : 0 < lapSymbol k := lt_of_le_of_ne (lapSymbol_nonneg k) (Ne.symm hk)
  have hle : lapSymbol k ≤ ∑ μ, k μ ^ 2 := lapSymbol_le_sum_sq k
  have hQ : 0 < ∑ μ, k μ ^ 2 := lt_of_lt_of_le hpos hle
  have hP1 : ∏ μ, Real.sinc (k μ / 2) ^ 2 ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ sq_nonneg _) (fun _ _ ↦ sinc_sq_le_one _)
  have h1 : 1 ≤ (lapSymbol k)⁻¹ * ∑ μ, k μ ^ 2 := by
    calc (1 : ℝ) = (lapSymbol k)⁻¹ * lapSymbol k := (inv_mul_cancel₀ hk).symm
      _ ≤ (lapSymbol k)⁻¹ * ∑ μ, k μ ^ 2 :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
  unfold lowCov latticeCov
  rw [div_le_iff₀ hQ]
  linarith

/-- The floor of the covariances on the Brillouin zone: `(2/π)^(2d) / (d π²)`. -/
def zoneFloor (ι : Type*) [Fintype ι] : ℝ :=
  (2 / Real.pi) ^ (2 * Fintype.card ι) / (Fintype.card ι * Real.pi ^ 2)

theorem zoneFloor_pos [Nonempty ι] : 0 < zoneFloor ι := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  exact div_pos (pow_pos (div_pos two_pos Real.pi_pos) _)
    (mul_pos hc (pow_pos Real.pi_pos 2))

/-- On the Brillouin zone the function is at least `zoneFloor`. -/
theorem zoneFloor_le_lowCov {k : ι → ℝ} (hz : ∀ μ, |k μ| ≤ Real.pi) (hk : lapSymbol k ≠ 0) :
    zoneFloor ι ≤ lowCov k := by
  have hpos : 0 < lapSymbol k := lt_of_le_of_ne (lapSymbol_nonneg k) (Ne.symm hk)
  have hQ : 0 < ∑ μ, k μ ^ 2 := lt_of_lt_of_le hpos (lapSymbol_le_sum_sq k)
  have hQle : ∑ μ, k μ ^ 2 ≤ Fintype.card ι * Real.pi ^ 2 := by
    calc ∑ μ, k μ ^ 2 ≤ ∑ _μ : ι, Real.pi ^ 2 :=
          Finset.sum_le_sum fun μ _ ↦
            sq_le_sq' (abs_le.mp (hz μ)).1 (abs_le.mp (hz μ)).2
      _ = Fintype.card ι * Real.pi ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hB : 0 < (Fintype.card ι : ℝ) * Real.pi ^ 2 := lt_of_lt_of_le hQ hQle
  have hX0 : 0 ≤ (2 / Real.pi) ^ (2 * Fintype.card ι) := by positivity
  have hPge : (2 / Real.pi) ^ (2 * Fintype.card ι) ≤ ∏ μ, Real.sinc (k μ / 2) ^ 2 := by
    calc (2 / Real.pi) ^ (2 * Fintype.card ι) = ∏ _μ : ι, (2 / Real.pi) ^ 2 := by
          rw [Finset.prod_const, Finset.card_univ, ← pow_mul]
      _ ≤ ∏ μ, Real.sinc (k μ / 2) ^ 2 :=
          Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun μ _ ↦
            pow_le_pow_left₀ (by positivity)
              (two_div_pi_le_sinc (by rw [abs_div, abs_two]; linarith [hz μ])) 2
  unfold zoneFloor lowCov
  rw [div_le_iff₀ hB, div_mul_eq_mul_div, le_div_iff₀ hQ]
  nlinarith [mul_le_mul_of_nonneg_left hQle hX0, mul_le_mul_of_nonneg_right hPge hB.le]

end Floor

/-! ## Section 3. Every rung is above the function -/

section Rungs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The block step does not lower the function.** -/
theorem lowCov_le_blockStep_lowCov (k : ι → ℝ) : lowCov k ≤ blockStep lowCov k := by
  have hh : ∀ μ, halfMom k (fun _ ↦ false) μ = k μ / 2 := fun μ ↦ by
    change (k μ + 0) / 2 = k μ / 2
    rw [add_zero]
  have hprod : aliasWeight k (fun _ ↦ false) *
      ∏ μ, Real.sinc (halfMom k (fun _ ↦ false) μ / 2) ^ 2 =
        ∏ μ, Real.sinc (k μ / 2) ^ 2 := by
    unfold aliasWeight
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun μ _ ↦ ?_
    rw [hh μ, sinc_eq_cos_mul_sinc_half (k μ / 2), mul_pow]
  have hsum : ∑ μ, halfMom k (fun _ ↦ false) μ ^ 2 = 1 / 4 * ∑ μ, k μ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [hh μ]
    ring
  have hterm : aliasWeight k (fun _ ↦ false) * lowCov (halfMom k fun _ ↦ false) =
      4 * lowCov k := by
    unfold lowCov
    rw [← mul_div_assoc, hprod, hsum]
    ring
  have hsingle : aliasWeight k (fun _ ↦ false) * lowCov (halfMom k fun _ ↦ false) ≤
      ∑ l : ι → Bool, aliasWeight k l * lowCov (halfMom k l) :=
    Finset.single_le_sum (f := fun l ↦ aliasWeight k l * lowCov (halfMom k l))
      (fun l _ ↦ mul_nonneg (aliasWeight_nonneg k l) (lowCov_nonneg _)) (Finset.mem_univ _)
  unfold blockStep
  linarith

/-- **Every rung is above the function.** For `κ ≥ 0` and every `J`:
    `lowCov k ≤ (softStep κ)^[J] latticeCov k` where the symbol is not zero. -/
theorem lowCov_le_iterate {κ : ℝ} (hκ : 0 ≤ κ) (J : ℕ) :
    ∀ k : ι → ℝ, lapSymbol k ≠ 0 → lowCov k ≤ (softStep κ)^[J] latticeCov k := by
  induction J with
  | zero =>
    intro k hk
    exact lowCov_le_latticeCov hk
  | succ J ih =>
    intro k hk
    have e : (softStep κ)^[J + 1] latticeCov k =
        blockStep ((softStep κ)^[J] latticeCov) k + κ :=
      congrFun (Function.iterate_succ_apply' (softStep κ) J latticeCov) k
    have h1 : blockStep lowCov k ≤ blockStep ((softStep κ)^[J] latticeCov) k :=
      blockStep_le_blockStep aliasClosed_regularMomenta ih k hk
    have h2 := lowCov_le_blockStep_lowCov k
    rw [e]
    linarith

/-- The fixed-point form is above the function. -/
theorem lowCov_le_fixedPointCov {κ : ℝ} (hκ : 0 ≤ κ) {k : ι → ℝ} (hk : lapSymbol k ≠ 0) :
    lowCov k ≤ fixedPointCov κ k :=
  ge_of_tendsto' (tendsto_iterate_latticeCov κ hk) fun J ↦ lowCov_le_iterate hκ J k hk

/-! ## Section 4. The block-averaged Laplacian -/

/-- The quadratic form of the field after `J` block averages: the inverse covariance. -/
def blockLaplacian (κ : ℝ) (J : ℕ) (k : ι → ℝ) : ℝ := ((softStep κ)^[J] latticeCov k)⁻¹

/-- The fixed-point form of the Laplacian. -/
def fixedPointLaplacian (κ : ℝ) (k : ι → ℝ) : ℝ := (fixedPointCov κ k)⁻¹

/-- **Two consecutive rungs of the block-averaged Laplacian.** -/
theorem abs_blockLaplacian_succ_sub_le {κ : ℝ} (hκ : 0 ≤ κ) (J : ℕ) {k : ι → ℝ}
    (hk : lapSymbol k ≠ 0) {m : ℝ} (hm : 0 < m) (hmk : m ≤ lowCov k) :
    |blockLaplacian κ (J + 1) k - blockLaplacian κ J k| ≤ (3 / 16 + κ) / m ^ 2 / 4 ^ J := by
  have h1 := le_trans hmk (lowCov_le_iterate hκ (J + 1) k hk)
  have h2 := le_trans hmk (lowCov_le_iterate hκ J k hk)
  have h3 := abs_inv_sub_inv_le hm h1 h2
  have h4 := abs_iterate_succ_latticeCov_sub_le κ J hk
  rw [abs_of_nonneg hκ] at h4
  unfold blockLaplacian
  calc |((softStep κ)^[J + 1] latticeCov k)⁻¹ - ((softStep κ)^[J] latticeCov k)⁻¹|
      ≤ |(softStep κ)^[J + 1] latticeCov k - (softStep κ)^[J] latticeCov k| / m ^ 2 := h3
    _ ≤ (3 / 16 + κ) / 4 ^ J / m ^ 2 := div_le_div_of_le_of_pos h4 (pow_pos hm 2)
    _ = (3 / 16 + κ) / m ^ 2 / 4 ^ J := by ring

/-- **The block-averaged Laplacian converges to the fixed-point form at the rate
    `4 ^ (-J)`.** -/
theorem abs_blockLaplacian_sub_fixedPointLaplacian_le {κ : ℝ} (hκ : 0 ≤ κ) (J : ℕ)
    {k : ι → ℝ} (hk : lapSymbol k ≠ 0) {m : ℝ} (hm : 0 < m) (hmk : m ≤ lowCov k) :
    |blockLaplacian κ J k - fixedPointLaplacian κ k| ≤
      4 / 3 * (3 / 16 + κ) / m ^ 2 / 4 ^ J := by
  have h1 := le_trans hmk (lowCov_le_iterate hκ J k hk)
  have h2 := le_trans hmk (lowCov_le_fixedPointCov hκ hk)
  have h3 := abs_inv_sub_inv_le hm h1 h2
  have h4 := abs_iterate_latticeCov_sub_fixedPointCov_le κ J hk
  rw [abs_of_nonneg hκ] at h4
  unfold blockLaplacian fixedPointLaplacian
  calc |((softStep κ)^[J] latticeCov k)⁻¹ - (fixedPointCov κ k)⁻¹|
      ≤ |(softStep κ)^[J] latticeCov k - fixedPointCov κ k| / m ^ 2 := h3
    _ ≤ 4 / 3 * (3 / 16 + κ) / 4 ^ J / m ^ 2 := div_le_div_of_le_of_pos h4 (pow_pos hm 2)
    _ = 4 / 3 * (3 / 16 + κ) / m ^ 2 / 4 ^ J := by ring

/-- **On the Brillouin zone**, with the floor of the zone. -/
theorem abs_blockLaplacian_sub_le_of_zone [Nonempty ι] {κ : ℝ} (hκ : 0 ≤ κ) (J : ℕ)
    {k : ι → ℝ} (hz : ∀ μ, |k μ| ≤ Real.pi) (hk : lapSymbol k ≠ 0) :
    |blockLaplacian κ J k - fixedPointLaplacian κ k| ≤
      4 / 3 * (3 / 16 + κ) / zoneFloor ι ^ 2 / 4 ^ J :=
  abs_blockLaplacian_sub_fixedPointLaplacian_le hκ J hk zoneFloor_pos
    (zoneFloor_le_lowCov hz hk)

end Rungs

/-! ## Section 5. Four dimensions -/

section FourDimensions

open Aperanton.SymanzikImprovedPropagator4D

theorem zoneFloor_fin_four :
    zoneFloor (Fin 4) = (2 / Real.pi) ^ 8 / (4 * Real.pi ^ 2) := by
  unfold zoneFloor
  rw [Fintype.card_fin]
  norm_num

/-- **The block-averaged Laplacian of four dimensions.** On the Brillouin zone, at every
    momentum where `latLaplacian4 1` is not zero, for the sharp kernel:
    `|blockLaplacian 0 J k - fixedPointLaplacian 0 k| ≤ (1/4) / zoneFloor² / 4 ^ J`, and the
    covariance of every rung is at least `zoneFloor = (2/π)^8 / (4 π²)`. -/
theorem block_laplacian_of_latLaplacian4 (J : ℕ) {k : Fin 4 → ℝ}
    (hz : ∀ μ, |k μ| ≤ Real.pi) (hk : latLaplacian4 1 k ≠ 0) :
    zoneFloor (Fin 4) ≤ blockStep^[J] latticeCov k ∧
      |blockLaplacian 0 J k - fixedPointLaplacian 0 k| ≤
        1 / 4 / zoneFloor (Fin 4) ^ 2 / 4 ^ J := by
  have hk' : lapSymbol k ≠ 0 := by
    rw [lapSymbol_eq_latLaplacian4]
    exact hk
  constructor
  · have h := le_trans (zoneFloor_le_lowCov hz hk') (lowCov_le_iterate (le_refl (0 : ℝ)) J k hk')
    rw [softStep_zero] at h
    exact h
  · have h := abs_blockLaplacian_sub_le_of_zone (le_refl (0 : ℝ)) J hz hk'
    have e : 4 / 3 * (3 / 16 + (0 : ℝ)) / zoneFloor (Fin 4) ^ 2 / 4 ^ J =
        1 / 4 / zoneFloor (Fin 4) ^ 2 / 4 ^ J := by
      ring
    rw [e] at h
    exact h

end FourDimensions

end

end Aperanton.FloorOfTheBlockAveragedCovariancesAndTheBlockAveragedLaplacian4D
