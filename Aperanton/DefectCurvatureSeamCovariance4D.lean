/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CutSlabHeatBathCrossover4D
import Aperanton.DefectCurvatureSlopeBound4D

/-!
# Boundary-Seam Covariance Decomposition and Cut-Opened Vanishing of the Swap-Defect Curvature
  (`Aperanton.DefectCurvatureSeamCovariance4D`)

Decomposes `defectCurvature s β L = 2 Var_half(S) - Var_full(S)` (`Aperanton.SwapDefectAnalytic4D`,
consumed in `Aperanton.DefectCurvatureSlopeBound4D`) on `ymExpect4D` into translation-reduced site
covariances, paired bulk-shift minus antipodal-slab covariances, half-cylinder sub-box variances,
and proves exact identical vanishing at `τ = 0` when the temporal boundary seam `isCutPlaq4D L` is
opened.

`W = 0`: torus translation invariance (`Peristrophe.ymExpect4D_shiftConfig`), `splitSiteEquiv`
bijection (`DressedDobrushinColdBase4D`), cumulant generating function second derivative
(`ProbabilityTheory.iteratedDeriv_two_cgf`) applied to `CutSlabHeatBathCrossover4D.CSH1`, and
composition with `DefectCurvatureSlopeBound4D` (`CV1`–`CV3`).

## What this file proves

* `CSC1` (`sitePlaqSum`, `siteActionCov`, `siteActionCov_shift`,
  `actionVariance_eq_card_mul_sum_cov`): on every 4D torus `N`, the action variance is
  `|Site4D N| * ∑_{z : Site4D N} Cov_N(A_0, A_z)`.
* `CSC2` (`localCovShift`, `defectCurvature_eq_localCovShift`,
  `defectCurvature_eq_pairedBulk_sub_antipodal`, `defectCurvature_bulkKernel_cancels`,
  `defectCurvature_eq_subboxVar_sub_crossCov`): because `2 * 8 L^4 = 16 L^4`, the volume factors of
  `2 Var_half(S)` and `Var_full(S)` match identically; any common translation-invariant bulk
  covariance kernel `K_bulk` cancels site-by-site, leaving only finite-size covariance shift plus
  antipodal wrap-seam correlation, or equivalently `2 (Var_half(S) - Var_full(S_0)) -
  2 Cov_full(S_0, S_1)`.
* `CSC3` (`cutOpenedPlaqSum`, `cutOpenedActionVariance`, `cutOpenedActionVariance_eq_gibbs`,
  `cutOpened_defectCurvature_eq_zero`): when the temporal boundary seam `isCutPlaq4D L` is opened
  (`τ = 0`), `2 Var_{half, τ=0}(S_open) - Var_{full, τ=0}(S_open) = 0` identically for every
  compact group `G`, bounded continuous `s`, `L > 0`, and `β ∈ ℝ`.
* `CSC4` (`defectCurvature_le_of_localCovShift`, `defectSlope_le_of_localCovShift_window`,
  `defectSlope_le_ratio_of_localCovShift`, `unboundedCold_of_localCovShift_ratio`): quantitative
  local-covariance bounds feeding directly into `DefectCurvatureSlopeBound4D` (`CV1`–`CV3`).
* `CSC5` (`excitedSpectralDefect`, `vacuum_cancels_excitedSpectralDefect`,
  `hasDerivAt_excitedSpectralDefect`, `defectSlope_eq_excited_eigenvalue_deriv`,
  `defectSlope_le_of_log_gap_beta`): exact `16 L^4`-free transfer-matrix Feynman-Hellman slope
  identity (`2 log(λ_0^L) - log(λ_0^{2L}) = 0` cancels the extensive vacuum energy identically)
  and logarithmic gap beta-function bound `defectSlope ≤ 2 γ ∑_i x_i log(1 / x_i)` when
  `∑_i x_i ≤ 1 / 2` and `-m_i' ≤ γ m_i`.

## What this file does not prove

No unconditional bound on `localCovShift` or `defectCurvature` at `τ = 1`, no decay rate of
`siteActionCov` across the closed periodic torus, and no cold box. `(UNB)` is not proved; `hoffB`
is not proved; `hseq` and `hmgf` are not proved. The four-dimensional continuum Yang-Mills mass gap
is not proved.
-/

set_option autoImplicit false

namespace Aperanton.DefectCurvatureSeamCovariance4D

open Filter Set Topology MeasureTheory ProbabilityTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold Aperanton.Klitys
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.DefectSlopeLocalShift4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.DefectCurvatureSlopeBound4D

noncomputable section

/-! ## Section 1 (`CSC1`). Translation-invariant site-action covariance of `actionVariance` -/

/-- **`CSC1` (`sitePlaqSum`).** Sum of the six oriented plaquette terms rooted at site `x`. -/
def sitePlaqSum {G : Type*} [Group G] {N : Fin 4 → ℕ} (s : G → ℝ) (x : Site4D N)
    (U : Link4D N → G) : ℝ :=
  ∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}, s (plaquetteHolonomy4D U (x, pq))

theorem continuous_sitePlaqSum {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {N : Fin 4 → ℕ} {s : G → ℝ} (hs : Continuous s) (x : Site4D N) :
    Continuous (sitePlaqSum s x) :=
  continuous_finsetSum _ fun pq _ ↦ hs.comp (continuous_plaquetteHolonomy4D G (x, pq))

theorem plaqSum_eq_sum_sitePlaqSum {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (s : G → ℝ) (U : Link4D N → G) :
    plaqSum s U = ∑ x : Site4D N, sitePlaqSum s x U := by
  unfold plaqSum sitePlaqSum
  exact Fintype.sum_prod_type _

theorem sitePlaqSum_shiftConfig {G : Type*} [Group G] [MeasurableSpace G] {N : Fin 4 → ℕ}
    (s : G → ℝ) (x v : Site4D N) (U : Link4D N → G) :
    sitePlaqSum s (x + v) (shiftConfig v U) = sitePlaqSum s x U := by
  unfold sitePlaqSum
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  rw [plaquetteHolonomy4D_shiftConfig]

/-- **`CSC1` (`siteActionCov`).** Connected two-site covariance of `sitePlaqSum` under the 4D
    Wilson measure `ymExpect4D G s β N`. -/
def siteActionCov (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (x y : Site4D N) : ℝ :=
  ymExpect4D G s β N (fun U ↦ sitePlaqSum s x U * sitePlaqSum s y U) -
    ymExpect4D G s β N (sitePlaqSum s x) * ymExpect4D G s β N (sitePlaqSum s y)

/-- **`CSC1` (`siteActionCov_shift`).** Torus translation invariance reduces `siteActionCov x y`
    to `siteActionCov 0 (y - x)`. -/
theorem siteActionCov_shift {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (x y : Site4D N) :
    siteActionCov G s β N x y = siteActionCov G s β N 0 (y - x) := by
  unfold siteActionCov
  have h1 := ymExpect4D_shiftConfig (G := G) s β x
    (fun U ↦ sitePlaqSum s (0 + x) U * sitePlaqSum s (y - x + x) U)
  have h2 := ymExpect4D_shiftConfig (G := G) s β x (sitePlaqSum s (0 + x))
  have h3 := ymExpect4D_shiftConfig (G := G) s β x (sitePlaqSum s (y - x + x))
  have e1 : (fun U : Link4D N → G ↦
      sitePlaqSum s (0 + x) (shiftConfig x U) * sitePlaqSum s (y - x + x) (shiftConfig x U)) =
      fun U ↦ sitePlaqSum s 0 U * sitePlaqSum s (y - x) U := by
    funext U
    rw [sitePlaqSum_shiftConfig, sitePlaqSum_shiftConfig]
  have e2 : (fun U : Link4D N → G ↦ sitePlaqSum s (0 + x) (shiftConfig x U)) =
      sitePlaqSum s 0 := by
    funext U
    exact sitePlaqSum_shiftConfig s 0 x U
  have e3 : (fun U : Link4D N → G ↦ sitePlaqSum s (y - x + x) (shiftConfig x U)) =
      sitePlaqSum s (y - x) := by
    funext U
    exact sitePlaqSum_shiftConfig s (y - x) x U
  rw [e1, zero_add, sub_add_cancel] at h1
  rw [e2, zero_add] at h2
  rw [e3, sub_add_cancel] at h3
  rw [← h1, ← h2, ← h3]

/-- **`CSC1` (`actionVariance_eq_card_mul_sum_cov`).** On every 4D torus `N`, the total action
    variance equals the number of sites times the sum of origin-rooted site covariances. -/
theorem actionVariance_eq_card_mul_sum_cov
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    actionVariance (G := G) s β N =
      (Fintype.card (Site4D N) : ℝ) * ∑ z : Site4D N, siteActionCov G s β N 0 z := by
  have hmean : ymExpect4D G s β N (plaqSum s) =
      ∑ x : Site4D N, ymExpect4D G s β N (sitePlaqSum s x) := by
    have hpt : (plaqSum s : (Link4D N → G) → ℝ) = fun U ↦ ∑ x : Site4D N, sitePlaqSum s x U :=
      funext (plaqSum_eq_sum_sitePlaqSum s)
    rw [hpt]
    exact ymExpect4D_sum hs β Finset.univ (fun x U ↦ sitePlaqSum s x U)
      (fun x _ ↦ continuous_sitePlaqSum hs x)
  have hsq : ymExpect4D G s β N (fun U ↦ plaqSum s U ^ 2) =
      ∑ x : Site4D N, ∑ y : Site4D N,
        ymExpect4D G s β N (fun U ↦ sitePlaqSum s x U * sitePlaqSum s y U) := by
    have hpt : (fun U : Link4D N → G ↦ plaqSum s U ^ 2) =
        fun U ↦ ∑ x : Site4D N, ∑ y : Site4D N, sitePlaqSum s x U * sitePlaqSum s y U := by
      funext U
      rw [plaqSum_eq_sum_sitePlaqSum (G := G) s U, sq, Finset.sum_mul_sum]
    rw [hpt]
    rw [ymExpect4D_sum hs β Finset.univ
      (fun (x : Site4D N) U ↦ ∑ y : Site4D N, sitePlaqSum s x U * sitePlaqSum s y U)
      (fun x _ ↦ continuous_finsetSum _ fun y _ ↦
        (continuous_sitePlaqSum hs x).mul (continuous_sitePlaqSum hs y))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact ymExpect4D_sum hs β Finset.univ
      (fun (y : Site4D N) U ↦ sitePlaqSum s x U * sitePlaqSum s y U)
      (fun y _ ↦ (continuous_sitePlaqSum hs x).mul (continuous_sitePlaqSum hs y))
  have hmean_sq : ymExpect4D G s β N (plaqSum s) ^ 2 =
      ∑ x : Site4D N, ∑ y : Site4D N,
        ymExpect4D G s β N (sitePlaqSum s x) * ymExpect4D G s β N (sitePlaqSum s y) := by
    rw [hmean, sq, Finset.sum_mul_sum]
  have hdiff : actionVariance (G := G) s β N =
      ∑ x : Site4D N, ∑ y : Site4D N, siteActionCov G s β N x y := by
    unfold actionVariance siteActionCov
    rw [hsq, hmean_sq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
  have hrow : ∀ x : Site4D N,
      (∑ y : Site4D N, siteActionCov G s β N x y) =
        ∑ z : Site4D N, siteActionCov G s β N 0 z := by
    intro x
    have h1 : (∑ y : Site4D N, siteActionCov G s β N x y) =
        ∑ y : Site4D N, siteActionCov G s β N 0 (y - x) :=
      Finset.sum_congr rfl fun y _ ↦ siteActionCov_shift s β N x y
    rw [h1]
    exact Equiv.sum_comp (Equiv.subRight x) (fun z ↦ siteActionCov G s β N 0 z)
  rw [hdiff, Finset.sum_congr rfl fun x _ ↦ hrow x, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]

/-! ## Section 2 (`CSC2`). Bulk volume cancellation, paired seam split, and sub-box variance -/

/-- **`CSC2` (`localCovShift`).** Difference between the origin-rooted susceptibility sum on
    `boxHalf4D L = (L, 2L, 2L, 2L)` and on `boxFull4D L = (2L)^4` (`0` at `L = 0`). -/
def localCovShift (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (L : ℕ) : ℝ :=
  if hL : 0 < L then
    letI : NeZero L := ⟨hL.ne'⟩
    (∑ z : Site4D (boxHalf4D L), siteActionCov G s β (boxHalf4D L) 0 z) -
      (∑ w : Site4D (boxFull4D L), siteActionCov G s β (boxFull4D L) 0 w)
  else 0

theorem localCovShift_of_pos (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {L : ℕ} (hL : 0 < L) :
    letI : NeZero L := ⟨hL.ne'⟩
    localCovShift G s β L =
      (∑ z : Site4D (boxHalf4D L), siteActionCov G s β (boxHalf4D L) 0 z) -
        (∑ w : Site4D (boxFull4D L), siteActionCov G s β (boxFull4D L) 0 w) := by
  unfold localCovShift
  simp [hL]

/-- **`CSC2` (`defectCurvature_eq_localCovShift`).** Exact volume factor matching (`2 * 8 L^4 =
    16 L^4`): `defectCurvature` is `16 L^4` times `localCovShift` (the exact second-order companion
    of `DefectSlopeLocalShift4D.LS2`). -/
theorem defectCurvature_eq_localCovShift
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (L : ℕ) :
    defectCurvature (G := G) s β L = 16 * (L : ℝ) ^ 4 * localCovShift G s β L := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · unfold defectCurvature actionVarianceHalf actionVarianceFull localCovShift
    simp
  · have : NeZero L := ⟨hL.ne'⟩
    rw [defectCurvature, actionVarianceHalf_of_pos s β hL, actionVarianceFull_of_pos s β hL,
      localCovShift_of_pos G s β hL, actionVariance_eq_card_mul_sum_cov hs β (boxHalf4D L),
      actionVariance_eq_card_mul_sum_cov hs β (boxFull4D L), card_site4D_half L,
      card_site4D_full L]
    push_cast
    ring

/-- **`CSC2` (`defectCurvature_eq_pairedBulk_sub_antipodal`).** Under `splitSiteEquiv L`, every
    site `z` of `boxHalf4D L` pairs with `embedSite0 L z` (`0 ≤ t < L`) while the top temporal half
    `embedSite1 L z` (`L ≤ t < 2L`) forms the across-seam antipodal slab. -/
theorem defectCurvature_eq_pairedBulk_sub_antipodal
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (L : ℕ) [NeZero L] :
    defectCurvature (G := G) s β L =
      16 * (L : ℝ) ^ 4 *
        ((∑ z : Site4D (boxHalf4D L),
            (siteActionCov G s β (boxHalf4D L) 0 z -
              siteActionCov G s β (boxFull4D L) 0 (embedSite0 L z))) -
          ∑ z : Site4D (boxHalf4D L),
            siteActionCov G s β (boxFull4D L) 0 (embedSite1 L z)) := by
  have hL : 0 < L := NeZero.pos L
  rw [defectCurvature_eq_localCovShift hs β L, localCovShift_of_pos G s β hL]
  congr 1
  have hfull :
      (∑ w : Site4D (boxFull4D L), siteActionCov G s β (boxFull4D L) 0 w) =
        (∑ z : Site4D (boxHalf4D L), siteActionCov G s β (boxFull4D L) 0 (embedSite0 L z)) +
          (∑ z : Site4D (boxHalf4D L), siteActionCov G s β (boxFull4D L) 0 (embedSite1 L z)) := by
    rw [← Equiv.sum_comp (splitSiteEquiv L) (fun w ↦ siteActionCov G s β (boxFull4D L) 0 w),
      Fintype.sum_sum_type]
    rfl
  rw [hfull, Finset.sum_sub_distrib]
  ring

/-- **`CSC2` (`defectCurvature_bulkKernel_cancels`).** Any common bulk two-point kernel
    `K_bulk : Site4D (boxHalf4D L) → ℝ` cancels site-by-site out of `defectCurvature`: only
    deviations `Cov_half - K_bulk` and `Cov_full - K_bulk` plus the antipodal slab survive. -/
theorem defectCurvature_bulkKernel_cancels
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (L : ℕ) [NeZero L]
    (K_bulk : Site4D (boxHalf4D L) → ℝ) :
    defectCurvature (G := G) s β L =
      16 * (L : ℝ) ^ 4 *
        ((∑ z : Site4D (boxHalf4D L),
            ((siteActionCov G s β (boxHalf4D L) 0 z - K_bulk z) -
              (siteActionCov G s β (boxFull4D L) 0 (embedSite0 L z) - K_bulk z))) -
          ∑ z : Site4D (boxHalf4D L),
            siteActionCov G s β (boxFull4D L) 0 (embedSite1 L z)) := by
  have hsum :
      (∑ z : Site4D (boxHalf4D L),
        ((siteActionCov G s β (boxHalf4D L) 0 z - K_bulk z) -
          (siteActionCov G s β (boxFull4D L) 0 (embedSite0 L z) - K_bulk z))) =
      ∑ z : Site4D (boxHalf4D L),
        (siteActionCov G s β (boxHalf4D L) 0 z -
          siteActionCov G s β (boxFull4D L) 0 (embedSite0 L z)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, defectCurvature_eq_pairedBulk_sub_antipodal hs β L]

/-- Bottom temporal half-cylinder action sum (`0 ≤ t < L`) inside `boxFull4D L`. -/
def halfBlockSum0 {G : Type*} [Group G] (L : ℕ) [NeZero L] (s : G → ℝ)
    (V : Link4D (boxFull4D L) → G) : ℝ :=
  ∑ z : Site4D (boxHalf4D L), sitePlaqSum s (embedSite0 L z) V

/-- Top temporal half-cylinder action sum (`L ≤ t < 2L`) inside `boxFull4D L`. -/
def halfBlockSum1 {G : Type*} [Group G] (L : ℕ) [NeZero L] (s : G → ℝ)
    (V : Link4D (boxFull4D L) → G) : ℝ :=
  ∑ z : Site4D (boxHalf4D L), sitePlaqSum s (embedSite1 L z) V

/-- Connected Wilson covariance of two observables on `N`. -/
def ymCov4D (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (F H : (Link4D N → G) → ℝ) : ℝ :=
  ymExpect4D G s β N (fun U ↦ F U * H U) -
    ymExpect4D G s β N F * ymExpect4D G s β N H

/-- **`CSC2` (`defectCurvature_eq_subboxVar_sub_crossCov`).** Exact half-cylinder decomposition:
    writing `plaqSum = halfBlockSum0 + halfBlockSum1` on `boxFull4D L`, time translation by `L`
    equates the variances of `halfBlockSum0` and `halfBlockSum1`, giving
    `defectCurvature = 2 (Var_half(S) - Var_full(S_0)) - 2 Cov_full(S_0, S_1)`. -/
theorem defectCurvature_eq_subboxVar_sub_crossCov
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (L : ℕ) [NeZero L] :
    defectCurvature (G := G) s β L =
      2 * (actionVariance (G := G) s β (boxHalf4D L) -
            ymCov4D G s β (boxFull4D L) (halfBlockSum0 L s) (halfBlockSum0 L s)) -
        2 * ymCov4D G s β (boxFull4D L) (halfBlockSum0 L s) (halfBlockSum1 L s) := by
  have hL : 0 < L := NeZero.pos L
  set vL : Site4D (boxFull4D L) := Fin.cases (L : ZMod (boxFull4D L 0)) (fun _ ↦ 0)
  have hembed_shift : ∀ z : Site4D (boxHalf4D L), embedSite0 L z + vL = embedSite1 L z := by
    intro z
    funext μ
    refine Fin.cases ?_ (fun i ↦ ?_) μ
    · change (((z 0).val : ℕ) : ZMod (boxFull4D L 0)) + (L : ZMod (boxFull4D L 0)) =
        (((z 0).val + L : ℕ) : ZMod (boxFull4D L 0))
      rw [Nat.cast_add]
    · change z i.succ + 0 = z i.succ
      exact add_zero (z i.succ)
  have hshift10 : ∀ V : Link4D (boxFull4D L) → G,
      halfBlockSum1 L s (shiftConfig vL V) = halfBlockSum0 L s V := by
    intro V
    unfold halfBlockSum1 halfBlockSum0
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← hembed_shift z, sitePlaqSum_shiftConfig]
  have hmean_eq :
      ymExpect4D G s β (boxFull4D L) (halfBlockSum1 L s) =
        ymExpect4D G s β (boxFull4D L) (halfBlockSum0 L s) := by
    rw [← ymExpect4D_shiftConfig (G := G) s β vL (halfBlockSum1 L s)]
    congr 1
    exact funext hshift10
  have hsq_eq :
      ymExpect4D G s β (boxFull4D L) (fun V ↦ halfBlockSum1 L s V * halfBlockSum1 L s V) =
        ymExpect4D G s β (boxFull4D L) (fun V ↦ halfBlockSum0 L s V * halfBlockSum0 L s V) := by
    rw [← ymExpect4D_shiftConfig (G := G) s β vL
      (fun V ↦ halfBlockSum1 L s V * halfBlockSum1 L s V)]
    congr 1
    funext V
    rw [hshift10 V]
  have hvar10 :
      ymCov4D G s β (boxFull4D L) (halfBlockSum1 L s) (halfBlockSum1 L s) =
        ymCov4D G s β (boxFull4D L) (halfBlockSum0 L s) (halfBlockSum0 L s) := by
    unfold ymCov4D
    rw [hsq_eq, hmean_eq]
  have hsum01 : ∀ V : Link4D (boxFull4D L) → G,
      plaqSum s V = halfBlockSum0 L s V + halfBlockSum1 L s V := by
    intro V
    rw [plaqSum_eq_sum_sitePlaqSum, ← Equiv.sum_comp (splitSiteEquiv L) (fun w ↦ sitePlaqSum s w V),
      Fintype.sum_sum_type]
    rfl
  have hc0 : Continuous (halfBlockSum0 (G := G) L s) :=
    continuous_finsetSum _ fun z _ ↦ continuous_sitePlaqSum hs (embedSite0 L z)
  have hc1 : Continuous (halfBlockSum1 (G := G) L s) :=
    continuous_finsetSum _ fun z _ ↦ continuous_sitePlaqSum hs (embedSite1 L z)
  have hexp_sum :
      ymExpect4D G s β (boxFull4D L) (plaqSum s) =
        ymExpect4D G s β (boxFull4D L) (halfBlockSum0 L s) +
          ymExpect4D G s β (boxFull4D L) (halfBlockSum1 L s) := by
    have hpt : (plaqSum s : (Link4D (boxFull4D L) → G) → ℝ) =
        fun V ↦ ∑ b : Fin 2, if b = 0 then halfBlockSum0 L s V else halfBlockSum1 L s V := by
      funext V
      rw [Fin.sum_univ_two]
      simp [hsum01 V]
    rw [hpt, ymExpect4D_sum hs β Finset.univ
      (fun (b : Fin 2) V ↦ if b = 0 then halfBlockSum0 L s V else halfBlockSum1 L s V)
      (fun b _ ↦ by fin_cases b <;> simpa using ‹_›)]
    rw [Fin.sum_univ_two]
    simp
  have hexp_sq :
      ymExpect4D G s β (boxFull4D L) (fun V ↦ plaqSum s V ^ 2) =
        ymExpect4D G s β (boxFull4D L) (fun V ↦ halfBlockSum0 L s V * halfBlockSum0 L s V) +
          ymExpect4D G s β (boxFull4D L) (fun V ↦ halfBlockSum1 L s V * halfBlockSum1 L s V) +
          2 * ymExpect4D G s β (boxFull4D L)
            (fun V ↦ halfBlockSum0 L s V * halfBlockSum1 L s V) := by
    let term : Fin 4 → (Link4D (boxFull4D L) → G) → ℝ :=
      ![fun V ↦ halfBlockSum0 L s V * halfBlockSum0 L s V,
        fun V ↦ halfBlockSum1 L s V * halfBlockSum1 L s V,
        fun V ↦ halfBlockSum0 L s V * halfBlockSum1 L s V,
        fun V ↦ halfBlockSum0 L s V * halfBlockSum1 L s V]
    have hpt : (fun V : Link4D (boxFull4D L) → G ↦ plaqSum s V ^ 2) =
        fun V ↦ ∑ k : Fin 4, term k V := by
      funext V
      rw [Fin.sum_univ_four, hsum01 V]
      simp [term]
      ring
    have hct : ∀ k ∈ (Finset.univ : Finset (Fin 4)), Continuous (term k) := by
      intro k _
      fin_cases k <;> dsimp [term] <;> exact Continuous.mul ‹_› ‹_›
    rw [hpt, ymExpect4D_sum hs β Finset.univ term hct, Fin.sum_univ_four]
    dsimp [term]
    ring
  have hvar_full :
      actionVariance (G := G) s β (boxFull4D L) =
        2 * ymCov4D G s β (boxFull4D L) (halfBlockSum0 L s) (halfBlockSum0 L s) +
          2 * ymCov4D G s β (boxFull4D L) (halfBlockSum0 L s) (halfBlockSum1 L s) := by
    unfold actionVariance
    rw [hexp_sq, hexp_sum, ← hvar10]
    unfold ymCov4D
    rw [hsq_eq, hmean_eq]
    ring
  rw [defectCurvature, actionVarianceHalf_of_pos s β hL, actionVarianceFull_of_pos s β hL,
    hvar_full]
  ring

/-! ## Section 3 (`CSC3`). Cut-opened boundary seam vanishing (`τ = 0`) -/

/-- **`CSC3` (`cutOpenedPlaqSum`).** Total action with the temporal cut plaquettes `isCutPlaq4D L`
    omitted (`τ = 0`). -/
def cutOpenedPlaqSum {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (L : ℕ) (s : G → ℝ) (U : Link4D N → G) : ℝ :=
  ∑ p : Plaquette4D N, if isCutPlaq4D L p then 0 else s (plaquetteHolonomy4D U p)

theorem continuous_cutOpenedPlaqSum {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (L : ℕ) {s : G → ℝ}
    (hs : Continuous s) :
    Continuous (cutOpenedPlaqSum (N := N) L s) :=
  continuous_finsetSum _ fun p _ ↦ by
    by_cases hc : isCutPlaq4D L p = true
    · simp only [hc, ↓reduceIte]
      exact continuous_const
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact hs.comp (continuous_plaquetteHolonomy4D G p)

theorem cutOpenedBoltzmann4D_zero_eq_exp {G : Type*} [Group G] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (L : ℕ) (s : G → ℝ) (β : ℝ) (U : Link4D N → G) :
    cutOpenedBoltzmann4D (N := N) L s β 0 U = Real.exp (β * cutOpenedPlaqSum L s U) := by
  unfold cutOpenedBoltzmann4D cutMidSlabBoltzmann4D cutOpenedPlaqSum
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  unfold cutMidPlaqCoupling
  split_ifs <;> ring

/-- **`CSC3` (`cutOpenedActionVariance`).** Second coupling derivative of the cut-opened log
    partition function (`cgf` of `cutOpenedPlaqSum` under `linkHaar4D G N`). -/
def cutOpenedActionVariance (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (L : ℕ) (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : ℝ :=
  iteratedDeriv 2 (cgf (cutOpenedPlaqSum L s) (linkHaar4D G N)) β

/-- **`CSC3` (`cutOpenedActionVariance_eq_gibbs`).** `cutOpenedActionVariance` equals the explicit
    cut-opened Gibbs variance `E_{τ=0}[S_open^2] - E_{τ=0}[S_open]^2`. -/
theorem cutOpenedActionVariance_eq_gibbs
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : ℕ) {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    let Z := ∫ U, cutOpenedBoltzmann4D (N := N) L s β 0 U ∂(linkHaar4D G N)
    cutOpenedActionVariance G L s β N =
      (∫ U, cutOpenedBoltzmann4D (N := N) L s β 0 U * cutOpenedPlaqSum L s U ^ 2
          ∂(linkHaar4D G N)) / Z -
        ((∫ U, cutOpenedBoltzmann4D (N := N) L s β 0 U * cutOpenedPlaqSum L s U
            ∂(linkHaar4D G N)) / Z) ^ 2 := by
  intro Z
  have hmem : β ∈ interior (integrableExpSet (cutOpenedPlaqSum L s) (linkHaar4D G N)) := by
    have huniv : integrableExpSet (cutOpenedPlaqSum L s) (linkHaar4D G N) = Set.univ := by
      refine Set.eq_univ_of_forall fun t ↦ ?_
      exact integrable_continuous_linkHaar4D G
        (Real.continuous_exp.comp (continuous_const.mul (continuous_cutOpenedPlaqSum L hs)))
    rw [huniv, interior_univ]
    exact Set.mem_univ β
  unfold cutOpenedActionVariance
  rw [iteratedDeriv_two_cgf hmem, deriv_cgf hmem]
  have hZ : mgf (cutOpenedPlaqSum L s) (linkHaar4D G N) β = Z := by
    unfold Z mgf
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    change Real.exp (β * cutOpenedPlaqSum L s U) = cutOpenedBoltzmann4D L s β 0 U
    rw [cutOpenedBoltzmann4D_zero_eq_exp]
  rw [hZ]
  congr 1
  · congr 1
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    change cutOpenedPlaqSum L s U ^ 2 * Real.exp (β * cutOpenedPlaqSum L s U) =
      cutOpenedBoltzmann4D L s β 0 U * cutOpenedPlaqSum L s U ^ 2
    rw [cutOpenedBoltzmann4D_zero_eq_exp]
    ring
  · congr 2
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    change cutOpenedPlaqSum L s U * Real.exp (β * cutOpenedPlaqSum L s U) =
      cutOpenedBoltzmann4D L s β 0 U * cutOpenedPlaqSum L s U
    rw [cutOpenedBoltzmann4D_zero_eq_exp]
    ring

/-- **`CSC3` (`cutOpened_defectCurvature_eq_zero`).** At `τ = 0` (temporal boundary seam
    `isCutPlaq4D L` opened), both the first derivative (`2 E_{half,0}[S_open] - E_{full,0}[S_open]`)
    and the curvature (`2 Var_{half,0}(S_open) - Var_{full,0}(S_open)`) vanish IDENTICALLY at every
    coupling `β ∈ ℝ` and every `L > 0`. Thus `defectCurvature` is purely a boundary-seam effect. -/
theorem cutOpened_defectCurvature_eq_zero
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : ℕ) [NeZero L] {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g : G, |s g| ≤ b)
    (β : ℝ) :
    2 * cutOpenedActionVariance G L s β (boxHalf4D L) -
      cutOpenedActionVariance G L s β (boxFull4D L) = 0 := by
  have hmem_h : ∀ x : ℝ,
      x ∈ interior (integrableExpSet (cutOpenedPlaqSum L s) (linkHaar4D G (boxHalf4D L))) := by
    intro x
    have huniv : integrableExpSet (cutOpenedPlaqSum L s) (linkHaar4D G (boxHalf4D L)) =
        Set.univ := by
      refine Set.eq_univ_of_forall fun t ↦ ?_
      exact integrable_continuous_linkHaar4D G
        (Real.continuous_exp.comp (continuous_const.mul (continuous_cutOpenedPlaqSum L hs)))
    rw [huniv, interior_univ]
    exact Set.mem_univ x
  have hmem_f : ∀ x : ℝ,
      x ∈ interior (integrableExpSet (cutOpenedPlaqSum L s) (linkHaar4D G (boxFull4D L))) := by
    intro x
    have huniv : integrableExpSet (cutOpenedPlaqSum L s) (linkHaar4D G (boxFull4D L)) =
        Set.univ := by
      refine Set.eq_univ_of_forall fun t ↦ ?_
      exact integrable_continuous_linkHaar4D G
        (Real.continuous_exp.comp (continuous_const.mul (continuous_cutOpenedPlaqSum L hs)))
    rw [huniv, interior_univ]
    exact Set.mem_univ x
  set ch := cgf (cutOpenedPlaqSum L s) (linkHaar4D G (boxHalf4D L))
  set cf := cgf (cutOpenedPlaqSum L s) (linkHaar4D G (boxFull4D L))
  have hzero : ∀ x : ℝ, 2 * ch x - cf x = 0 := by
    intro x
    have h0 := cutOpened_swapDefect_eq_zero G L hs hb x
    have eh : (∫ U, cutOpenedBoltzmann4D (N := boxHalf4D L) L s x 0 U
        ∂(linkHaar4D G (boxHalf4D L))) =
        mgf (cutOpenedPlaqSum L s) (linkHaar4D G (boxHalf4D L)) x :=
      integral_congr_ae (Eventually.of_forall fun U ↦ cutOpenedBoltzmann4D_zero_eq_exp L s x U)
    have ef : (∫ V, cutOpenedBoltzmann4D (N := boxFull4D L) L s x 0 V
        ∂(linkHaar4D G (boxFull4D L))) =
        mgf (cutOpenedPlaqSum L s) (linkHaar4D G (boxFull4D L)) x :=
      integral_congr_ae (Eventually.of_forall fun V ↦ cutOpenedBoltzmann4D_zero_eq_exp L s x V)
    unfold ch cf cgf
    rwa [eh, ef] at h0
  have hd1 : ∀ x : ℝ, 2 * deriv ch x - deriv cf x = 0 := by
    intro x
    have hdh := (analyticAt_cgf (hmem_h x)).differentiableAt.hasDerivAt
    have hdf := (analyticAt_cgf (hmem_f x)).differentiableAt.hasDerivAt
    have hcomb := (hdh.const_mul 2).sub hdf
    have hfun : ((fun y : ℝ ↦ 2 * ch y) - cf) = fun _ ↦ 0 := funext hzero
    rw [hfun] at hcomb
    exact hcomb.unique (hasDerivAt_const x (0 : ℝ))
  have hd2 : 2 * deriv (deriv ch) β - deriv (deriv cf) β = 0 := by
    have hdh2 := (analyticAt_cgf (hmem_h β)).deriv.differentiableAt.hasDerivAt
    have hdf2 := (analyticAt_cgf (hmem_f β)).deriv.differentiableAt.hasDerivAt
    have hcomb := (hdh2.const_mul 2).sub hdf2
    have hfun : ((fun y : ℝ ↦ 2 * deriv ch y) - deriv cf) = fun _ ↦ 0 := funext hd1
    rw [hfun] at hcomb
    exact hcomb.unique (hasDerivAt_const β (0 : ℝ))
  unfold cutOpenedActionVariance
  change 2 * iteratedDeriv 2 ch β - iteratedDeriv 2 cf β = 0
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
  exact hd2

/-! ## Section 4 (`CSC4`). Quantitative local-covariance bounds into `CV1`–`CV3` -/

/-- **`CSC4` (`defectCurvature_le_of_localCovShift`).** Upper bound on `defectCurvature` from an
    upper bound on `localCovShift`. -/
theorem defectCurvature_le_of_localCovShift
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (L : ℕ) {δ : ℝ}
    (hshift : localCovShift G s β L ≤ δ) :
    defectCurvature (G := G) s β L ≤ 16 * (L : ℝ) ^ 4 * δ := by
  rw [defectCurvature_eq_localCovShift hs β L]
  exact mul_le_mul_of_nonneg_left hshift (by positivity)

/-- **`CSC4` (`defectSlope_le_of_localCovShift_window`).** Window slope bound (`CV1`) driven by
    `localCovShift`. -/
theorem defectSlope_le_of_localCovShift_window
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : ℕ} (hN : 0 < N) {β h δ : ℝ}
    (hh : 0 < h) (hhβ : h < β)
    (hshift : ∀ b ∈ Icc (β - h) β, localCovShift G L.carrier.wilsonPlaq b N ≤ δ) :
    defectSlope L.carrier.wilsonPlaq β N ≤
      swapDefect4D G L.carrier.wilsonPlaq β N / h + (16 * (N : ℝ) ^ 4 * δ) * h / 2 :=
  defectSlope_le_of_curvature_window G L hN hh hhβ fun b hb ↦
    defectCurvature_le_of_localCovShift L.carrier.continuous_wilsonPlaq b N (hshift b hb)

/-- **`CSC4` (`defectSlope_le_ratio_of_localCovShift`).** Ratio slope bound (`CV2`) driven by
    `localCovShift ≤ (K^2 / (32 N^4)) * A(β, N)` on `[β - 2/K, β]`. -/
theorem defectSlope_le_ratio_of_localCovShift
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : ℕ} (hN : 0 < N) {β K : ℝ}
    (hK : 0 < K) (hKβ : 2 / K < β)
    (hshift : ∀ b ∈ Icc (β - 2 / K) β,
      localCovShift G L.carrier.wilsonPlaq b N ≤
        K ^ 2 / (32 * (N : ℝ) ^ 4) * swapDefect4D G L.carrier.wilsonPlaq β N) :
    defectSlope L.carrier.wilsonPlaq β N ≤ K * swapDefect4D G L.carrier.wilsonPlaq β N := by
  have hN4 : (0 : ℝ) < (N : ℝ) ^ 4 := pow_pos (Nat.cast_pos.mpr hN) 4
  refine defectSlope_le_ratio_of_curvature G L hN hK hKβ fun b hb ↦ ?_
  have hle := defectCurvature_le_of_localCovShift L.carrier.continuous_wilsonPlaq b N (hshift b hb)
  have heq :
      16 * (N : ℝ) ^ 4 *
          (K ^ 2 / (32 * (N : ℝ) ^ 4) * swapDefect4D G L.carrier.wilsonPlaq β N) =
        K ^ 2 / 2 * swapDefect4D G L.carrier.wilsonPlaq β N := by
    have hne : (N : ℝ) ^ 4 ≠ 0 := hN4.ne'
    field_simp
    ring
  rwa [heq] at hle

/-- **`CSC4` (`unboundedCold_of_localCovShift_ratio`).** `(UNB)` (`CV3`) driven by the local
    site-covariance shift ratio `localCovShift ≤ ((75 c (k+1))^2 / (32 (2^k M)^4)) * A(β)` on short
    windows below the `1 / 75` sublevels. THE HYPOTHESIS `hshift` IS NOT PROVED. -/
theorem unboundedCold_of_localCovShift_ratio
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M) {c : ℝ} (hc : 0 < c)
    (hc₀ : 2 / (75 * c) < lastColdOf G L M)
    (hshift : ∀ (k : ℕ) (β : ℝ), lastColdOf G L (2 ^ k * M) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
      ∀ b ∈ Icc (β - 2 / (75 * c * ((k : ℝ) + 1))) β,
        localCovShift G L.carrier.wilsonPlaq b (2 ^ k * M) ≤
          (75 * c * ((k : ℝ) + 1)) ^ 2 / (32 * ((2 ^ k * M : ℕ) : ℝ) ^ 4) *
            swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  refine unboundedCold_of_curvature_ratio G L hM hc hc₀ fun k β hβ hA b hb ↦ ?_
  have hNk : 0 < 2 ^ k * M := Nat.mul_pos (pow_pos two_pos k) hM
  have hN4 : (0 : ℝ) < ((2 ^ k * M : ℕ) : ℝ) ^ 4 := pow_pos (Nat.cast_pos.mpr hNk) 4
  have hle := defectCurvature_le_of_localCovShift L.carrier.continuous_wilsonPlaq b (2 ^ k * M)
    (hshift k β hβ hA b hb)
  have heq :
      16 * ((2 ^ k * M : ℕ) : ℝ) ^ 4 *
          ((75 * c * ((k : ℝ) + 1)) ^ 2 / (32 * ((2 ^ k * M : ℕ) : ℝ) ^ 4) *
            swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M)) =
        (75 * c * ((k : ℝ) + 1)) ^ 2 / 2 *
          swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) := by
    have hne : ((2 ^ k * M : ℕ) : ℝ) ^ 4 ≠ 0 := hN4.ne'
    field_simp
    ring
  rwa [heq] at hle

/-! ## Section 5 (`CSC5`). `16 L^4`-free spectral Feynman-Hellman slope identity -/

/-- **`CSC5` (`excitedSpectralDefect`).** Excited-mode swap defect
    `2 log(1 + ∑_i e^{-L m_i(b)}) - log(1 + ∑_i e^{-2 L m_i(b)})` after ground-state cancellation
    `2 log(λ_0^L) - log(λ_0^{2L}) = 0`. -/
def excitedSpectralDefect {ι : Type*} [Fintype ι] (L : ℕ) (m : ι → ℝ → ℝ) (b : ℝ) : ℝ :=
  2 * Real.log (1 + ∑ i : ι, Real.exp (-(L : ℝ) * m i b)) -
    Real.log (1 + ∑ i : ι, Real.exp (-2 * (L : ℝ) * m i b))

/-- **`CSC5` (`vacuum_cancels_excitedSpectralDefect`).** For ANY positive ground-state eigenvalue
    `lam₀ > 0`, the extensive vacuum energy `2 log(lam₀^L) - log(lam₀^{2L})` cancels identically,
    leaving `excitedSpectralDefect` with zero `16 L^4` volume prefactor. -/
theorem vacuum_cancels_excitedSpectralDefect {ι : Type*} [Fintype ι] (L : ℕ) (m : ι → ℝ → ℝ)
    (b : ℝ) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    2 * Real.log (lam₀ ^ L * (1 + ∑ i : ι, Real.exp (-(L : ℝ) * m i b))) -
        Real.log (lam₀ ^ (2 * L) * (1 + ∑ i : ι, Real.exp (-2 * (L : ℝ) * m i b))) =
      excitedSpectralDefect L m b := by
  have h1 : 0 < 1 + ∑ i : ι, Real.exp (-(L : ℝ) * m i b) :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  have h2 : 0 < 1 + ∑ i : ι, Real.exp (-2 * (L : ℝ) * m i b) :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  rw [Real.log_mul (pow_pos hlam₀ L).ne' h1.ne',
    Real.log_mul (pow_pos hlam₀ (2 * L)).ne' h2.ne', Real.log_pow, Real.log_pow]
  unfold excitedSpectralDefect
  push_cast
  ring

/-- **`CSC5` (`hasDerivAt_excitedSpectralDefect`).** Exact `β`-derivative of
    `excitedSpectralDefect` in terms of `x_i = e^{-L m_i(β)}` and `-m_i'(β)`. -/
theorem hasDerivAt_excitedSpectralDefect {ι : Type*} [Fintype ι] (L : ℕ)
    {m : ι → ℝ → ℝ} {m' : ι → ℝ} {β : ℝ}
    (hm : ∀ i : ι, HasDerivAt (m i) (m' i) β) :
    let x := fun i : ι ↦ Real.exp (-(L : ℝ) * m i β)
    let S₁ := ∑ j : ι, x j
    let S₂ := ∑ j : ι, x j ^ 2
    HasDerivAt (excitedSpectralDefect L m)
      (∑ i : ι, 2 * (L : ℝ) * (-m' i) * x i * (1 / (1 + S₁) - x i / (1 + S₂))) β := by
  intro x S₁ S₂
  have h1_pos : 0 < 1 + S₁ :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  have h2_pos : 0 < 1 + S₂ :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hterm1 : ∀ i : ι,
      HasDerivAt (fun b ↦ Real.exp (-(L : ℝ) * m i b)) (x i * (-(L : ℝ) * m' i)) β :=
    fun i ↦ ((hm i).const_mul (-(L : ℝ))).exp
  have hsq_eq : ∀ i : ι, Real.exp (-2 * (L : ℝ) * m i β) = x i ^ 2 := fun i ↦ by
    dsimp [x]
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hterm2 : ∀ i : ι,
      HasDerivAt (fun b ↦ Real.exp (-2 * (L : ℝ) * m i b))
        (x i ^ 2 * (-2 * (L : ℝ) * m' i)) β := by
    intro i
    have hd := ((hm i).const_mul (-2 * (L : ℝ))).exp
    rwa [hsq_eq i] at hd
  have hsum1 : HasDerivAt (fun b ↦ 1 + ∑ i : ι, Real.exp (-(L : ℝ) * m i b))
      (∑ i : ι, x i * (-(L : ℝ) * m' i)) β := by
    simpa only [Finset.sum_apply] using (HasDerivAt.sum fun i _ ↦ hterm1 i).const_add 1
  have hsum2 : HasDerivAt (fun b ↦ 1 + ∑ i : ι, Real.exp (-2 * (L : ℝ) * m i b))
      (∑ i : ι, x i ^ 2 * (-2 * (L : ℝ) * m' i)) β := by
    simpa only [Finset.sum_apply] using (HasDerivAt.sum fun i _ ↦ hterm2 i).const_add 1
  have hlog1 : HasDerivAt (fun b ↦ Real.log (1 + ∑ i : ι, Real.exp (-(L : ℝ) * m i b)))
      ((∑ i : ι, x i * (-(L : ℝ) * m' i)) / (1 + S₁)) β :=
    hsum1.log h1_pos.ne'
  have hlog2 : HasDerivAt (fun b ↦ Real.log (1 + ∑ i : ι, Real.exp (-2 * (L : ℝ) * m i b)))
      ((∑ i : ι, x i ^ 2 * (-2 * (L : ℝ) * m' i)) / (1 + S₂)) β := by
    have heq2 : 1 + ∑ i : ι, Real.exp (-2 * (L : ℝ) * m i β) = 1 + S₂ := by
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ hsq_eq i
    have hd := hsum2.log
      (by linarith [heq2] : 1 + ∑ i : ι, Real.exp (-2 * (L : ℝ) * m i β) ≠ 0)
    rwa [heq2] at hd
  have hcomb := (hlog1.const_mul 2).sub hlog2
  have hfn : ((fun b ↦ 2 * Real.log (1 + ∑ i : ι, Real.exp (-(L : ℝ) * m i b))) -
      fun b ↦ Real.log (1 + ∑ i : ι, Real.exp (-2 * (L : ℝ) * m i b))) =
      excitedSpectralDefect L m := rfl
  rw [hfn] at hcomb
  refine hcomb.congr_deriv ?_
  calc 2 * ((∑ i : ι, x i * (-(L : ℝ) * m' i)) / (1 + S₁)) -
        (∑ i : ι, x i ^ 2 * (-2 * (L : ℝ) * m' i)) / (1 + S₂)
      = 2 * ((∑ i : ι, x i * (-(L : ℝ) * m' i)) * (1 + S₁)⁻¹) -
          (∑ i : ι, x i ^ 2 * (-2 * (L : ℝ) * m' i)) * (1 + S₂)⁻¹ := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
    _ = (∑ i : ι, 2 * ((x i * (-(L : ℝ) * m' i)) * (1 + S₁)⁻¹)) -
          (∑ i : ι, (x i ^ 2 * (-2 * (L : ℝ) * m' i)) * (1 + S₂)⁻¹) := by
        rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    _ = ∑ i : ι, (2 * ((x i * (-(L : ℝ) * m' i)) * (1 + S₁)⁻¹) -
          (x i ^ 2 * (-2 * (L : ℝ) * m' i)) * (1 + S₂)⁻¹) := by
        rw [← Finset.sum_sub_distrib]
    _ = ∑ i : ι, 2 * (L : ℝ) * (-m' i) * x i * (1 / (1 + S₁) - x i / (1 + S₂)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [div_eq_mul_inv, div_eq_mul_inv]
        ring

/-- **`CSC5` (`defectSlope_eq_excited_eigenvalue_deriv`).** Transfer-matrix Feynman-Hellman
    identity: whenever `swapDefect4D` agrees locally around `β > 0` with `excitedSpectralDefect L m`
    (no `16 L^4` volume term), `defectSlope` equals the intensive spectral derivative sum. -/
theorem defectSlope_eq_excited_eigenvalue_deriv
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 < β) {L : ℕ} (hL : 0 < L)
    {ι : Type*} [Fintype ι] {m : ι → ℝ → ℝ} {m' : ι → ℝ}
    (hm : ∀ i : ι, HasDerivAt (m i) (m' i) β)
    (hspec : ∀ᶠ b in 𝓝 β, swapDefect4D G s b L = excitedSpectralDefect L m b) :
    let x := fun i : ι ↦ Real.exp (-(L : ℝ) * m i β)
    let S₁ := ∑ j : ι, x j
    let S₂ := ∑ j : ι, x j ^ 2
    defectSlope s β L =
      ∑ i : ι, 2 * (L : ℝ) * (-m' i) * x i * (1 / (1 + S₁) - x i / (1 + S₂)) :=
  (hasDerivAt_swapDefect4D hs hβ hL).unique
    ((hasDerivAt_excitedSpectralDefect L hm).congr_of_eventuallyEq hspec)

/-- **`CSC5` (`defectSlope_le_of_log_gap_beta`).** Logarithmic gap beta-function bound: on a cold
    sublevel where the excited trace `∑_i e^{-L m_i(β)} ≤ 1 / 2` (`7 / 100 ≤ 1 / 2` on cold boxes
    by `SwapDefectTraceRung4D.D33`) and `-m_i'(β) ≤ γ * m_i(β)` (`0 ≤ γ`), we have
    `defectSlope s β L ≤ 2 * γ * ∑_i x_i log(1 / x_i)` with NO `L^4` factor. -/
theorem defectSlope_le_of_log_gap_beta
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 < β) {L : ℕ} (hL : 0 < L)
    {ι : Type*} [Fintype ι] {m : ι → ℝ → ℝ} {m' : ι → ℝ}
    (hm : ∀ i : ι, HasDerivAt (m i) (m' i) β)
    (hspec : ∀ᶠ b in 𝓝 β, swapDefect4D G s b L = excitedSpectralDefect L m b)
    (hm_pos : ∀ i : ι, 0 < m i β)
    (htrace : (∑ j : ι, Real.exp (-(L : ℝ) * m j β)) ≤ 1 / 2)
    {γ : ℝ} (hγ : 0 ≤ γ) (hbeta : ∀ i : ι, -m' i ≤ γ * m i β) :
    let x := fun i : ι ↦ Real.exp (-(L : ℝ) * m i β)
    defectSlope s β L ≤ 2 * γ * ∑ i : ι, x i * Real.log (1 / x i) := by
  intro x
  set S₁ := ∑ j : ι, x j
  set S₂ := ∑ j : ι, x j ^ 2
  rw [defectSlope_eq_excited_eigenvalue_deriv hs hβ hL hm hspec, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hxi_pos : 0 < x i := Real.exp_pos _
  have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1_pos : 0 < 1 + S₁ := add_pos_of_pos_of_nonneg one_pos hS₁_nn
  have h2_pos : 0 < 1 + S₂ := add_pos_of_pos_of_nonneg one_pos hS₂_nn
  have hxi_le : x i ≤ S₁ :=
    Finset.single_le_sum (fun j _ ↦ (show 0 ≤ x j from (Real.exp_pos _).le)) (Finset.mem_univ i)
  have hxi_half : x i ≤ 1 / 2 := hxi_le.trans htrace
  set w : ℝ := 1 / (1 + S₁) - x i / (1 + S₂)
  have hw_nn : 0 ≤ w := by
    dsimp [w]
    rw [sub_nonneg, div_le_div_iff₀ h2_pos h1_pos]
    calc x i * (1 + S₁)
        ≤ (1 / 2) * (1 + 1 / 2) :=
          mul_le_mul hxi_half (by linarith [htrace] : 1 + S₁ ≤ 1 + 1 / 2)
            (add_nonneg zero_le_one hS₁_nn) (by norm_num)
      _ ≤ 1 * (1 + S₂) := by linarith [hS₂_nn]
  have hw_le1 : w ≤ 1 := by
    dsimp [w]
    have hq_nn : 0 ≤ x i / (1 + S₂) := div_nonneg hxi_pos.le h2_pos.le
    have h1_le1 : 1 / (1 + S₁) ≤ 1 := (div_le_one h1_pos).mpr (by linarith [hS₁_nn])
    linarith
  have hstep1 : 2 * (L : ℝ) * (-m' i) * x i * w ≤ 2 * (L : ℝ) * (γ * m i β) * x i * w :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hbeta i) (by positivity)) hxi_pos.le)
      hw_nn
  have hcoef_nn : 0 ≤ 2 * (L : ℝ) * (γ * m i β) * x i :=
    mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hγ (hm_pos i).le)) hxi_pos.le
  have hstep2 : 2 * (L : ℝ) * (γ * m i β) * x i * w ≤ 2 * (L : ℝ) * (γ * m i β) * x i * 1 :=
    mul_le_mul_of_nonneg_left hw_le1 hcoef_nn
  have hlog_x : Real.log (1 / x i) = (L : ℝ) * m i β := by
    dsimp [x]
    rw [one_div, Real.log_inv, Real.log_exp]
    ring
  calc 2 * (L : ℝ) * (-m' i) * x i * w
      ≤ 2 * (L : ℝ) * (γ * m i β) * x i * w := hstep1
    _ ≤ 2 * (L : ℝ) * (γ * m i β) * x i * 1 := hstep2
    _ = 2 * γ * (x i * ((L : ℝ) * m i β)) := by ring
    _ = 2 * γ * (x i * Real.log (1 / x i)) := by rw [hlog_x]

end


end Aperanton.DefectCurvatureSeamCovariance4D
