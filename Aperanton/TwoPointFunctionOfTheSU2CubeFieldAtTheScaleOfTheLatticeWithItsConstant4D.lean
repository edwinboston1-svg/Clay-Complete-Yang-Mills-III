/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LimitOfThePairKernelOfTwoCubeFieldsAtLargeDistance4D
import Aperanton.LowerBoundForASeparatedWilsonCubePairInEveryPowerAnnulus4D
import Aperanton.UVShortDistanceAFAndAnnulus4D

/-!
# The two-point function of the SU(2) cube field at the scale of the lattice, with its constant

Namespace `Aperanton.TwoPointFunctionOfTheSU2CubeFieldAtTheScaleOfTheLatticeWithItsConstant4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

Wilson's law of SU(2) on the periodic lattice of the side `M` at the coupling `β`
(`ymExpect4D`), the connected covariance `cubeCubeCov` of the cube fields of the character of
the fundamental representation at two sites (the normalised sum of the character over the
twenty-four faces of a cube, `plaqCubeCellField`), the bound `all_pairs` of root 1800 and the
limit `tendsto_pairKernel` of the pair kernel.

## What it proves

* `su2_cube_pair_law`: THE LAW AT THE SCALE OF THE LATTICE. For every `ε > 0` there is `T₀`
  such that for every `t ≥ T₀`, every even side `M = 2 m ≥ 16 t³⁶`, every coupling
  `β ≥ t³⁰⁰`, every site `z` of the lattice and every displacement `x` with
  `t ≤ infNormZ4 x ≤ 8 t - 1`:

      | |x|⁸ β² cubeCubeCov z (z + x) - 1 / (16 π⁴) | ≤ ε.

  The connected two-point function of the cube field of Wilson's SU(2) law, at distances
  between `t` and `8 t` lattice units and couplings above `t³⁰⁰`, is
  `1 / (16 π⁴ β² |x|⁸)` up to a relative error that tends to `0`: the same constant in every
  direction.
* `su2_cube_pair_pos`: under the same conditions with `ε = 1 / (32 π⁴)`, the covariance of
  EVERY pair at those distances is positive: `β² |x|⁸ cubeCubeCov ≥ 1 / (32 π⁴)`.
* `cAFCube_su2_value`, `cAFCube_su2`: the constant of the two-point clause for SU(2) in the
  fundamental representation is `cAFCube 2 4 3 = 9 / 7744`, and
  `cAFCube 2 4 3 · c_1² = (1 / (16 π⁴)) / c_R²` with `c_R = 4` and `c_1 = (11 / (24 π²)) c_R`:
  the constant of the clause is the constant of the law divided by `c_R² c_1²`.

## The constant at the values the hypotheses force

`1 / (16 π⁴) = 6.4 · 10⁻⁴`. In the variables of the two-point clause for SU(2) (the field
`Z (plaqCubeCellField - mean)` with `Z = c_R⁻¹ a⁻⁴`, `c_R = 4`, and the distance `r = a |x|`):
`Z² cubeCubeCov = 1 / (16 π⁴ c_R² β² r⁸)`, and with the one-loop relation
`β = c_1 log (1 / a)`, `c_1 = 11 / (6 π²)`, the coefficient of `1 / (r⁸ log² (1 / a))` is
`1 / (16 π⁴ c_R² c_1²) = 9 / 7744`, the number `cAFCube 2 4 3` of the clause (`cAFCube_su2`
holds the arithmetic; the reading of the field and of the coupling of the clause is at the
desk). The window is `t ≤ |x|_∞ < 8 t` with `β ≥ t³⁰⁰`: distances of at most `β ^ (1/300)`
lattice units. A fixed distance of the clause, along a schedule with `β = c_1 log (1 / a)`, is of
the order `exp (β / c_1)` lattice units; between the two lies the change of the coupling with
the scale.

## The controls

`separated` of root 1800 gives, in each annulus, ONE displacement with
`β² t⁸ cubeCubeCov ≥ pairFloor`; here every displacement of the window carries the law, with
the constant. The hypothesis `t ≤ infNormZ4 x` cannot be dropped: at `x = 0` the covariance is
a variance and `|x|⁸` is `0`.

## The field it works towards

The coarse two-point law of `CoverSpanningCutSetLayer2AHyp` (root 626; the premise `h2A` of the
end theorem of root 1594): its constant `cAFCube`, here from Wilson's law at the scale of the
lattice.
-/

namespace Aperanton.TwoPointFunctionOfTheSU2CubeFieldAtTheScaleOfTheLatticeWithItsConstant4D

open Filter
open Aperanton Aperanton.Peristrophe Aperanton.LatticeGaugeModel4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D (atSite)
open Aperanton.ColdCubeAllAxisCellCovAndTail4D (cubeCubeCov)
open Aperanton.CubeCovarianceAndTheGlobalLatticeProjection4D (pairKernel cubePairCost)
open Aperanton.LowerBoundForASeparatedWilsonCubePairInEveryPowerAnnulus4D (all_pairs)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
  (normSq normSq_le normSq_nonneg sq_infNorm_le_normSq)
open Aperanton.LimitOfThePairKernelOfTwoCubeFieldsAtLargeDistance4D (tendsto_pairKernel)
open Aperanton.UVShortDistanceAFAndAnnulus4D (cAFCube)
open scoped Real Topology

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

theorem cubePairCost_nonneg (β : ℝ) (r K : ℕ) : 0 ≤ cubePairCost β r K := by
  unfold cubePairCost
  positivity

/-- THE LAW AT THE SCALE OF THE LATTICE of the two-point function of the cube field of Wilson's
SU(2) law, with its constant `1 / (16 π⁴)`. -/
theorem su2_cube_pair_law {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ {M m t : ℕ} [NeZero M] {β : ℝ}, M = 2 * m → 2 ≤ m → T₀ ≤ t →
      16 * t ^ 36 ≤ M → (t : ℝ) ^ 300 ≤ β → ∀ (z : Site4D (cube4 M)) {x : SiteZ4},
        t ≤ infNormZ4 x → infNormZ4 x + 1 ≤ 8 * t →
          |normSq x ^ 4 * (β ^ 2 * cubeCubeCov G₂ χ β z (atSite z x)) - 1 / (16 * π ^ 4)| ≤
            ε := by
  have hk := (Metric.tendsto_nhds.mp tendsto_pairKernel) (ε / 2) (half_pos hε)
  rw [Filter.eventually_cofinite] at hk
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ x ∈ hk.toFinset, infNormZ4 x ≤ K :=
    ⟨hk.toFinset.sup infNormZ4, fun x hx => Finset.le_sup hx⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 256 ^ 4 * (cubePairCost 1 6 1 / 4) := ⟨_, rfl⟩
  have hcost := cubePairCost_nonneg 1 6 1
  have hC0 : 0 ≤ C := by
    rw [hC]
    positivity
  obtain ⟨T₁, hT₁⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨max (K + 1) (max 2 T₁), ?_⟩
  intro M m t _ β he hm ht hM hb z x hxt hx8
  have ht2 : 2 ≤ t := (le_max_of_le_right (le_max_left 2 T₁)).trans ht
  have htK : K + 1 ≤ t := (le_max_left _ _).trans ht
  have htT : T₁ ≤ t := (le_max_of_le_right (le_max_right 2 T₁)).trans ht
  have htr : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  have ht0 : (0 : ℝ) < (t : ℝ) := by linarith
  have hxk : dist (normSq x ^ 4 * pairKernel x) (1 / (16 * π ^ 4)) < ε / 2 := by
    by_contra hcon
    have h1 := hK x (hk.mem_toFinset.mpr hcon)
    omega
  rw [Real.dist_eq] at hxk
  have hp := all_pairs he hm ht2 hM hb z (x := x) hx8
  have hN : (infNormZ4 x : ℝ) ≤ 8 * (t : ℝ) := by
    have h1 : infNormZ4 x ≤ 8 * t := by omega
    exact_mod_cast h1
  have h4 := normSq_le x
  have h5 : (infNormZ4 x : ℝ) ^ 2 ≤ (8 * (t : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hN 2
  have hQ : normSq x ≤ 256 * (t : ℝ) ^ 2 := by nlinarith
  have hQ4 : normSq x ^ 4 ≤ 256 ^ 4 * (t : ℝ) ^ 8 := by
    have h7 := pow_le_pow_left₀ (normSq_nonneg x) hQ 4
    calc normSq x ^ 4 ≤ (256 * (t : ℝ) ^ 2) ^ 4 := h7
      _ = 256 ^ 4 * (t : ℝ) ^ 8 := by ring
  have ht18 : (0 : ℝ) < (t : ℝ) ^ 18 := pow_pos ht0 18
  have ht10 : (0 : ℝ) < (t : ℝ) ^ 10 := pow_pos ht0 10
  obtain ⟨D, hD⟩ : ∃ D : ℝ,
      D = |β ^ 2 * cubeCubeCov G₂ χ β z (atSite z x) - pairKernel x| := ⟨_, rfl⟩
  rw [← hD] at hp
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact abs_nonneg _
  have hd : D ≤ cubePairCost 1 6 1 / 4 / (t : ℝ) ^ 18 := by
    rw [le_div_iff₀ ht18, mul_comm]
    exact hp
  have h1 : normSq x ^ 4 * D ≤ C / (t : ℝ) ^ 10 := by
    have h8 : normSq x ^ 4 * D ≤
        256 ^ 4 * (t : ℝ) ^ 8 * (cubePairCost 1 6 1 / 4 / (t : ℝ) ^ 18) :=
      mul_le_mul hQ4 hd hD0 (by positivity)
    have h9 : 256 ^ 4 * (t : ℝ) ^ 8 * (cubePairCost 1 6 1 / 4 / (t : ℝ) ^ 18) =
        C / (t : ℝ) ^ 10 := by
      rw [eq_div_iff ht10.ne', hC]
      calc 256 ^ 4 * (t : ℝ) ^ 8 * (cubePairCost 1 6 1 / 4 / (t : ℝ) ^ 18) * (t : ℝ) ^ 10
          = 256 ^ 4 * (cubePairCost 1 6 1 / 4 / (t : ℝ) ^ 18 * (t : ℝ) ^ 18) := by ring
        _ = 256 ^ 4 * (cubePairCost 1 6 1 / 4) := by rw [div_mul_cancel₀ _ ht18.ne']
    rw [h9] at h8
    exact h8
  have h2 : C / (t : ℝ) ^ 10 ≤ ε / 2 := by
    rw [div_le_iff₀ ht10]
    have h3 : 2 * C / ε < (t : ℝ) := hT₁.trans_le (by exact_mod_cast htT)
    rw [div_lt_iff₀ hε] at h3
    have h6 : (t : ℝ) ≤ (t : ℝ) ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
    have h7 := mul_le_mul_of_nonneg_left h6 hε.le
    linarith
  have e : normSq x ^ 4 * (β ^ 2 * cubeCubeCov G₂ χ β z (atSite z x)) - 1 / (16 * π ^ 4) =
      normSq x ^ 4 * (β ^ 2 * cubeCubeCov G₂ χ β z (atSite z x) - pairKernel x) +
        (normSq x ^ 4 * pairKernel x - 1 / (16 * π ^ 4)) := by ring
  rw [e]
  have h3 := abs_add_le
    (normSq x ^ 4 * (β ^ 2 * cubeCubeCov G₂ χ β z (atSite z x) - pairKernel x))
    (normSq x ^ 4 * pairKernel x - 1 / (16 * π ^ 4))
  have h10 : |normSq x ^ 4 * (β ^ 2 * cubeCubeCov G₂ χ β z (atSite z x) - pairKernel x)| =
      normSq x ^ 4 * D := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (normSq_nonneg x) 4), hD]
  linarith

/-- Every pair of cube fields at the scale of the lattice has a positive covariance, at least
half of the constant of the law. -/
theorem su2_cube_pair_pos :
    ∃ T₀ : ℕ, ∀ {M m t : ℕ} [NeZero M] {β : ℝ}, M = 2 * m → 2 ≤ m → T₀ ≤ t →
      16 * t ^ 36 ≤ M → (t : ℝ) ^ 300 ≤ β → ∀ (z : Site4D (cube4 M)) {x : SiteZ4},
        t ≤ infNormZ4 x → infNormZ4 x + 1 ≤ 8 * t →
          1 / (32 * π ^ 4) ≤ normSq x ^ 4 * (β ^ 2 * cubeCubeCov G₂ χ β z (atSite z x)) := by
  have hpos : (0 : ℝ) < 1 / (32 * π ^ 4) := by positivity
  obtain ⟨T₀, hT₀⟩ := su2_cube_pair_law hpos
  refine ⟨T₀, ?_⟩
  intro M m t _ β he hm ht hM hb z x hxt hx8
  have h := hT₀ he hm ht hM hb z hxt hx8
  have e : 1 / (16 * π ^ 4) = 1 / (32 * π ^ 4) + 1 / (32 * π ^ 4) := by ring
  have h1 := (abs_le.mp h).1
  linarith

/-- The constant of the two-point clause for SU(2) in the fundamental representation. -/
theorem cAFCube_su2_value : cAFCube 2 4 3 = 9 / 7744 := by
  unfold cAFCube
  norm_num

/-- The constant of the two-point clause for SU(2) in the fundamental representation is the
constant `1 / (16 π⁴)` of the law at the scale of the lattice divided by `c_R² c_1²`, with
`c_R = 4` and the one-loop coefficient `c_1 = (11 / (24 π²)) c_R`. -/
theorem cAFCube_su2 :
    cAFCube 2 4 3 * ((11 / (24 * π ^ 2)) * 4) ^ 2 = 1 / (16 * π ^ 4) / 4 ^ 2 := by
  unfold cAFCube
  push_cast
  ring

end

end Aperanton.TwoPointFunctionOfTheSU2CubeFieldAtTheScaleOfTheLatticeWithItsConstant4D
