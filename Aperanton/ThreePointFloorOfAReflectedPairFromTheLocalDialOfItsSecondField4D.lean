/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ThreePointFloorOfAReflectedPairFromTheSlopeOfItsTwoPointFunctionInTheCoupling4D

/-!
# The three-point floor of a reflected pair from the local dial of its second field

Namespace
`Aperanton.ThreePointFloorOfAReflectedPairFromTheLocalDialOfItsSecondField4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The Wilson mean `ymExpect4D G s β N` with its weight tilted by `exp (lam * W)` for a continuous
function `W` of the configuration (`dialMean`, `dialCov`); the covariance `wCov` and the third
cumulant `wCum3` of root 2212; the reflected pairing of root 2209; the smeared rescaled cube
fields `rungSmeared` and the three-point floor `ReflectedThreePointFloorAt` of root 2219.

## What it proves

* `hasDerivAt_expect_mul_exp`, `hasDerivAt_expect_exp`: the Wilson mean of `F exp (lam W)` is
  differentiable in `lam`, with the derivative the mean of `F W exp (lam W)`.
* `dialMean`, `dialCov`, `dialMean_zero`, `hasDerivAt_dialMean_zero`,
  `hasDerivAt_dialCov_zero`: THE DIAL OF A FUNCTION. At `lam = 0` the tilted mean is the Wilson
  mean; its derivative at `0` is the covariance with `W`; the derivative at `0` of the tilted
  covariance of `F` and `H` is the third cumulant `wCum3 F H W`. No other term stands in it.
* `readsUpperHalf_mul_exp`, `expect_reflected_dial_nonneg`, `dialMean_reflected_nonneg`: THE
  MEASURES OF A REFLECTED DIAL ARE REFLECTION POSITIVE. For continuous `F`, `D` of the upper
  half and every `lam`, the mean tilted by `exp (lam (D ∘ θ + D))` of `F ∘ θ` times `F` is
  nonnegative.
* `reflectedThreePointFloorAt_of_thirdCumulant`: AT A RUNG, the three-point floor holds with
  the constant `δ` whenever `⟨A, A⟩ > 0` and `(δ + ⟨A, A⟩ ⟨B, B⟩ + ⟨A, B⟩ ⟨B, A⟩) ⟨A, A⟩` is
  at most the square of `wCum3 (A ∘ θ) A B`, for the smeared rescaled cube fields `A`, `B` of
  the two symbols.
* `reflectedThreePointFloorAt_of_local_dial_slope`: THE FLOOR FROM THE LOCAL DIAL. With `g'`
  the derivative at `0` of the covariance of `A ∘ θ` and `A` under the mean tilted by
  `exp (lam (B ∘ θ + B))`, the floor holds whenever `⟨A, A⟩ > 0` and
  `(δ + ⟨A, A⟩ ⟨B, B⟩ + ⟨A, B⟩ ⟨B, A⟩) ⟨A, A⟩ ≤ (g' / 2) ^ 2`. The third cumulant with the
  action outside the profile of the second symbol, which stands in the statement of root 2227
  for the dial of the whole lattice, does not stand here.

The reading: by `profileAction_symbolProfile_eq_smeared` of root 2227, `c_R (B + constant)` is
the sum of the cube field with the weights of the profile of the second symbol, so the weight
`exp (β S + lam (B ∘ θ + B))` is Wilson's weight with the coupling of the cubes raised in
proportion to that profile and to its mirror image, and unchanged elsewhere. The reading stands
here and not among the statements.

## The domain of the theorems

Every compact group and every continuous plaquette function for the dial; class functions
invariant under the inverse and lattices of even side in the direction `0` for the reflection;
every faithful carrier, every coupling sequence and every `K` for the part at the rungs.

## Its place

THE FIELD IT WORKS TOWARDS: `ReflectedThreePointFloorAt` of root 2219, the hypothesis of
`exists_fourPointClause_of_reflected_three_point_floor`, whose conclusion is the last conjunct of
`CoverSpanningCutSetLayer2AHyp` (root 626).
-/

open MeasureTheory

namespace Aperanton.ThreePointFloorOfAReflectedPairFromTheLocalDialOfItsSecondField4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.RescaledUrsell4LowerBound4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FourthCumulantOfAReflectedPairFromItsThirdCumulantByReflectionPositivity4D
open Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
open Aperanton.ThirdCumulantOfAReflectedPairWithAHalfOfTheActionFromTheSlopeInTheCoupling4D
open Aperanton.FourPointClauseOfTheCubeFieldFromAThreePointFloorOfAReflectedPair4D
open Aperanton.ThreePointFloorOfAReflectedPairFromTheSlopeOfItsTwoPointFunctionInTheCoupling4D

noncomputable section

/-! ## Section 1. The Wilson mean tilted by the exponential of a function -/

/-- The Wilson mean of `F exp (lam W)` is differentiable in `lam`; the derivative is the mean
    of `F W exp (lam W)`. -/
theorem hasDerivAt_expect_mul_exp {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {F W : (Link4D N → G) → ℝ}
    (hF : Continuous F) (hW : Continuous W) (lam₀ : ℝ) :
    HasDerivAt (fun lam : ℝ ↦ ymExpect4D G s β N (fun U ↦ F U * Real.exp (lam * W U)))
      (ymExpect4D G s β N (fun U ↦ F U * W U * Real.exp (lam₀ * W U))) lam₀ := by
  have hwc : Continuous (wilsonBoltzmann4D s β : (Link4D N → G) → ℝ) :=
    continuous_wilsonBoltzmann4D G (N := N) hs β
  obtain ⟨Cw, hCw⟩ : ∃ C : ℝ, ∀ U : Link4D N → G, |wilsonBoltzmann4D s β U| ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_univ (X := Link4D N → G)).exists_bound_of_continuousOn
      hwc.continuousOn
    exact ⟨C, fun U ↦ by simpa using hC U (Set.mem_univ U)⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, ∀ U : Link4D N → G, |F U| ≤ A := by
    obtain ⟨C, hC⟩ := (isCompact_univ (X := Link4D N → G)).exists_bound_of_continuousOn
      hF.continuousOn
    exact ⟨C, fun U ↦ by simpa using hC U (Set.mem_univ U)⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ U : Link4D N → G, |W U| ≤ B := by
    obtain ⟨C, hC⟩ := (isCompact_univ (X := Link4D N → G)).exists_bound_of_continuousOn
      hW.continuousOn
    exact ⟨C, fun U ↦ by simpa using hC U (Set.mem_univ U)⟩
  have hA0 : 0 ≤ A := le_trans (abs_nonneg _) (hA (fun _ ↦ 1))
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB (fun _ ↦ 1))
  have hCw0 : 0 ≤ Cw := le_trans (abs_nonneg _) (hCw (fun _ ↦ 1))
  have h_bound : ∀ᵐ U ∂(linkHaar4D G N), ∀ lam ∈ Metric.ball lam₀ 1,
      ‖wilsonBoltzmann4D s β U * (F U * W U * Real.exp (lam * W U))‖ ≤
        Cw * (A * B * Real.exp ((|lam₀| + 1) * B)) := by
    refine Filter.Eventually.of_forall fun U lam hlam ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at hlam
    have hl1 : |lam| ≤ |lam₀| + 1 := by
      have := abs_sub_abs_le_abs_sub lam lam₀
      linarith
    have hexp : Real.exp (lam * W U) ≤ Real.exp ((|lam₀| + 1) * B) := by
      apply Real.exp_le_exp.mpr
      calc lam * W U ≤ |lam * W U| := le_abs_self _
        _ = |lam| * |W U| := abs_mul _ _
        _ ≤ (|lam₀| + 1) * B := mul_le_mul hl1 (hB U) (abs_nonneg _) (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hCw U)
      (mul_le_mul (mul_le_mul (hA U) (hB U) (abs_nonneg _) hA0) hexp (Real.exp_pos _).le
        (mul_nonneg hA0 hB0))
      (by positivity) hCw0
  have h_diff : ∀ᵐ U ∂(linkHaar4D G N), ∀ lam ∈ Metric.ball lam₀ 1,
      HasDerivAt (fun l : ℝ ↦ wilsonBoltzmann4D s β U * (F U * Real.exp (l * W U)))
        (wilsonBoltzmann4D s β U * (F U * W U * Real.exp (lam * W U))) lam := by
    refine Filter.Eventually.of_forall fun U lam _ ↦ ?_
    have h1 : HasDerivAt (fun l : ℝ ↦ l * W U) (W U) lam := by
      simpa using (hasDerivAt_id lam).mul_const (W U)
    have h2 : HasDerivAt (fun l : ℝ ↦ Real.exp (l * W U)) (Real.exp (lam * W U) * W U) lam :=
      h1.exp
    have h3 := (h2.const_mul (F U)).const_mul (wilsonBoltzmann4D s β U)
    have e : wilsonBoltzmann4D s β U * (F U * (Real.exp (lam * W U) * W U)) =
        wilsonBoltzmann4D s β U * (F U * W U * Real.exp (lam * W U)) := by ring
    rw [e] at h3
    exact h3
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := linkHaar4D G N)
    (F := fun (l : ℝ) (U : Link4D N → G) ↦
      wilsonBoltzmann4D s β U * (F U * Real.exp (l * W U)))
    (F' := fun (l : ℝ) (U : Link4D N → G) ↦
      wilsonBoltzmann4D s β U * (F U * W U * Real.exp (l * W U)))
    (x₀ := lam₀) (bound := fun _ ↦ Cw * (A * B * Real.exp ((|lam₀| + 1) * B)))
    (Metric.ball_mem_nhds lam₀ one_pos)
    (Filter.Eventually.of_forall fun l ↦
      (hwc.mul (hF.mul (Real.continuous_exp.comp
        (continuous_const.mul hW)))).aestronglyMeasurable)
    (integrable_continuous_linkHaar4D G
      (hwc.mul (hF.mul (Real.continuous_exp.comp (continuous_const.mul hW)))))
    (hwc.mul ((hF.mul hW).mul
      (Real.continuous_exp.comp (continuous_const.mul hW)))).aestronglyMeasurable
    h_bound (integrable_const _) h_diff
  have h := key.2.div_const (wilsonPartition4D G s β N)
  unfold ymExpect4D
  exact h

/-- The Wilson mean of `exp (lam W)` is differentiable in `lam`; the derivative is the mean of
    `W exp (lam W)`. -/
theorem hasDerivAt_expect_exp {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {W : (Link4D N → G) → ℝ}
    (hW : Continuous W) (lam₀ : ℝ) :
    HasDerivAt (fun lam : ℝ ↦ ymExpect4D G s β N (fun U ↦ Real.exp (lam * W U)))
      (ymExpect4D G s β N (fun U ↦ W U * Real.exp (lam₀ * W U))) lam₀ := by
  have h := hasDerivAt_expect_mul_exp hs β N
    (continuous_const : Continuous fun _ : Link4D N → G ↦ (1 : ℝ)) hW lam₀
  simp only [one_mul] at h
  exact h

/-! ## Section 2. The dial of a function -/

/-- The mean of the Wilson measure with its weight tilted by `exp (lam W)`. -/
def dialMean {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (W : (Link4D N → G) → ℝ) (lam : ℝ) (F : (Link4D N → G) → ℝ) : ℝ :=
  ymExpect4D G s β N (fun U ↦ F U * Real.exp (lam * W U)) /
    ymExpect4D G s β N (fun U ↦ Real.exp (lam * W U))

/-- The covariance of two functions under the tilted mean. -/
def dialCov {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (W : (Link4D N → G) → ℝ) (lam : ℝ) (F H : (Link4D N → G) → ℝ) : ℝ :=
  dialMean s β N W lam (fun U ↦ F U * H U) -
    dialMean s β N W lam F * dialMean s β N W lam H

/-- At `lam = 0` the tilted mean is the Wilson mean. -/
theorem dialMean_zero {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (W F : (Link4D N → G) → ℝ) :
    dialMean s β N W 0 F = ymExpect4D G s β N F := by
  unfold dialMean
  simp only [zero_mul, Real.exp_zero, mul_one]
  rw [ymExpect4D_one G hs β N, div_one]

/-- **The dial identity of a tilted mean at zero.** The derivative at `lam = 0` of the mean
    tilted by `exp (lam W)` is the covariance with `W`. -/
theorem hasDerivAt_dialMean_zero {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {F W : (Link4D N → G) → ℝ}
    (hF : Continuous F) (hW : Continuous W) :
    HasDerivAt (fun lam : ℝ ↦ dialMean s β N W lam F) (wCov s β N F W) 0 := by
  have hN := hasDerivAt_expect_mul_exp hs β N hF hW 0
  have hD := hasDerivAt_expect_exp hs β N hW 0
  have hD0 : ymExpect4D G s β N (fun U ↦ Real.exp (0 * W U)) = 1 := by
    simp only [zero_mul, Real.exp_zero]
    exact ymExpect4D_one G hs β N
  have h := hN.div hD (by
    change ymExpect4D G s β N (fun U ↦ Real.exp (0 * W U)) ≠ 0
    rw [hD0]
    exact one_ne_zero)
  refine h.congr_deriv ?_
  simp only [zero_mul, Real.exp_zero, mul_one]
  rw [ymExpect4D_one G hs β N]
  unfold wCov
  ring

/-- **The dial identity of a tilted covariance at zero.** The derivative at `lam = 0` of the
    covariance of `F` and `H` under the mean tilted by `exp (lam W)` is their third cumulant
    with `W`. -/
theorem hasDerivAt_dialCov_zero {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {F H W : (Link4D N → G) → ℝ}
    (hF : Continuous F) (hH : Continuous H) (hW : Continuous W) :
    HasDerivAt (fun lam : ℝ ↦ dialCov s β N W lam F H) (wCum3 s β N F H W) 0 := by
  have h12 : HasDerivAt (fun lam : ℝ ↦ dialMean s β N W lam (fun U ↦ F U * H U))
      (wCov s β N (fun U ↦ F U * H U) W) 0 :=
    hasDerivAt_dialMean_zero hs β N (hF.mul hH) hW
  have h1 := hasDerivAt_dialMean_zero hs β N hF hW
  have h2 := hasDerivAt_dialMean_zero hs β N hH hW
  have h : HasDerivAt (fun lam : ℝ ↦ dialMean s β N W lam (fun U ↦ F U * H U) -
        dialMean s β N W lam F * dialMean s β N W lam H)
      (wCov s β N (fun U ↦ F U * H U) W -
        (wCov s β N F W * dialMean s β N W 0 H + dialMean s β N W 0 F * wCov s β N H W)) 0 :=
    h12.sub (h1.mul h2)
  refine h.congr_deriv ?_
  rw [dialMean_zero hs β N W H, dialMean_zero hs β N W F]
  unfold wCov wCum3
  ring

/-! ## Section 3. The measures of a reflected dial are reflection positive -/

/-- A function of the upper half times the exponential of a function of the upper half reads
    the upper half. -/
theorem readsUpperHalf_mul_exp {G : Type*} {N : Fin 4 → ℕ} {n : ℕ}
    {F D : (Link4D N → G) → ℝ} (hF : ReadsUpperHalf n F) (hD : ReadsUpperHalf n D)
    (lam : ℝ) : ReadsUpperHalf n (fun U ↦ F U * Real.exp (lam * D U)) := by
  intro U V h
  change F U * Real.exp (lam * D U) = F V * Real.exp (lam * D V)
  rw [hF U V h, hD U V h]

/-- **Reflection positivity under the weight of a reflected dial.** For continuous `F`, `D` of
    the upper half and every `lam`, the Wilson mean of `F ∘ θ` times `F` times
    `exp (lam (D ∘ θ + D))` is nonnegative. -/
theorem expect_reflected_dial_nonneg {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n)
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {F D : (Link4D N → G) → ℝ} (hF : Continuous F) (hFs : ReadsUpperHalf n F)
    (hD : Continuous D) (hDs : ReadsUpperHalf n D) (lam : ℝ) :
    0 ≤ ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U) * F U *
      Real.exp (lam * (D (reflLinkConfig0 U) + D U))) := by
  have hc : Continuous (fun U : Link4D N → G ↦ F U * Real.exp (lam * D U)) :=
    hF.mul (Real.continuous_exp.comp (continuous_const.mul hD))
  have h := reflPairing_self_nonneg hN0 hn hs hs_conj hs_inv β hc
    (readsUpperHalf_mul_exp hFs hDs lam)
  have e : (fun U : Link4D N → G ↦ F (reflLinkConfig0 U) * F U *
      Real.exp (lam * (D (reflLinkConfig0 U) + D U))) =
      fun U ↦ F (reflLinkConfig0 U) * Real.exp (lam * D (reflLinkConfig0 U)) *
        (F U * Real.exp (lam * D U)) := by
    funext U
    rw [mul_add, Real.exp_add]
    ring
  rw [e]
  exact h

/-- **The measures of a reflected dial are reflection positive.** For continuous `F`, `D` of
    the upper half and every `lam`, the mean tilted by `exp (lam (D ∘ θ + D))` of `F ∘ θ` times
    `F` is nonnegative. -/
theorem dialMean_reflected_nonneg {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n)
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {F D : (Link4D N → G) → ℝ} (hF : Continuous F) (hFs : ReadsUpperHalf n F)
    (hD : Continuous D) (hDs : ReadsUpperHalf n D) (lam : ℝ) :
    0 ≤ dialMean s β N (fun U ↦ D (reflLinkConfig0 U) + D U) lam
      (fun U ↦ F (reflLinkConfig0 U) * F U) := by
  unfold dialMean
  apply div_nonneg
  · exact expect_reflected_dial_nonneg hN0 hn hs hs_conj hs_inv β hF hFs hD hDs lam
  · have h := expect_reflected_dial_nonneg hN0 hn hs hs_conj hs_inv β
      (continuous_const : Continuous fun _ : Link4D N → G ↦ (1 : ℝ))
      (fun _ _ _ ↦ rfl) hD hDs lam
    simp only [one_mul] at h
    exact h

/-! ## Section 4. The three-point floor at a rung from the local dial of the second symbol -/

/-- **The three-point floor from the third cumulant of the pair with its first field.** At a
    rung of the two-loop schedule, for two symbols supported in a ball of radius `R` at times
    at least `t₀`: with `A`, `B` the smeared rescaled cube fields of the two symbols, the floor
    holds with the constant `δ` whenever `⟨A, A⟩ > 0` and
    `(δ + ⟨A, A⟩ ⟨B, B⟩ + ⟨A, B⟩ ⟨B, A⟩) ⟨A, A⟩ ≤ (wCum3 (A ∘ θ) A B)²`. -/
theorem reflectedThreePointFloorAt_of_thirdCumulant {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (m : ℕ)
    (x₀ x₁ : Sym) {R t₀ : ℝ} (hR : 0 < R)
    (hbdd₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hbdd₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → t₀ ≤ v 0)
    (hpos₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → t₀ ≤ v 0)
    (hlow : twoLoopSpacing ℓ_conf M₁ m ≤ t₀)
    (hhigh : R + twoLoopSpacing ℓ_conf M₁ m <
      ((2 ^ K m * dyadicConfBase M₁ m : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m)
    (hApos : 0 < reflPairing F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
      (rungSmeared F ℓ_conf M₁ K β_sc m x₀) (rungSmeared F ℓ_conf M₁ K β_sc m x₀)) {δ : ℝ}
    (h3 : (δ +
          reflPairing F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (rungSmeared F ℓ_conf M₁ K β_sc m x₀) (rungSmeared F ℓ_conf M₁ K β_sc m x₀) *
            reflPairing F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (rungSmeared F ℓ_conf M₁ K β_sc m x₁) (rungSmeared F ℓ_conf M₁ K β_sc m x₁) +
          reflPairing F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (rungSmeared F ℓ_conf M₁ K β_sc m x₀) (rungSmeared F ℓ_conf M₁ K β_sc m x₁) *
            reflPairing F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (rungSmeared F ℓ_conf M₁ K β_sc m x₁) (rungSmeared F ℓ_conf M₁ K β_sc m x₀)) *
        reflPairing F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (rungSmeared F ℓ_conf M₁ K β_sc m x₀) (rungSmeared F ℓ_conf M₁ K β_sc m x₀) ≤
      wCum3 F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x₀ (reflLinkConfig0 U))
        (rungSmeared F ℓ_conf M₁ K β_sc m x₀) (rungSmeared F ℓ_conf M₁ K β_sc m x₁) ^ 2) :
    ReflectedThreePointFloorAt F ℓ_conf M₁ K β_sc x₀ x₁ δ m := by
  have hs_conj : ∀ g u : G, F.wilsonPlaq (g * u * g⁻¹) = F.wilsonPlaq u :=
    fun g u ↦ charPlaq_conj G F.rep g u
  have hs_inv : ∀ u : G, F.wilsonPlaq u⁻¹ = F.wilsonPlaq u := fun u ↦ charPlaq_inv G F.rep u
  obtain ⟨hA, hAs, hA0⟩ :=
    rungSmeared_facts F hℓ M₁ K β_sc m x₀ hR hbdd₀ hpos₀ hlow hhigh
  obtain ⟨-, -, hB0⟩ :=
    rungSmeared_facts F hℓ M₁ K β_sc m x₁ hR hbdd₁ hpos₁ hlow hhigh
  have h3' := h3
  rw [← reflCumulant3_self_eq_wCum3_of_mean_zero hs_conj hs_inv (β_sc m) _
    (rungSmeared F ℓ_conf M₁ K β_sc m x₀) (rungSmeared F ℓ_conf M₁ K β_sc m x₁) hA0 hB0] at h3'
  exact ⟨rungSmeared F ℓ_conf M₁ K β_sc m x₀, hA, hAs, hApos, h3'⟩

/-- **The three-point floor from the local dial of the second symbol.** At a rung of the
    two-loop schedule, with `A`, `B` the smeared rescaled cube fields of the two symbols: if
    `g'` is the derivative at `lam = 0` of the covariance of `A ∘ θ` and `A` under the Wilson
    mean tilted by `exp (lam (B ∘ θ + B))`, the floor holds with the constant `δ` whenever
    `⟨A, A⟩ > 0` and `(δ + ⟨A, A⟩ ⟨B, B⟩ + ⟨A, B⟩ ⟨B, A⟩) ⟨A, A⟩ ≤ (g' / 2)²`. -/
theorem reflectedThreePointFloorAt_of_local_dial_slope {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (m : ℕ)
    (x₀ x₁ : Sym) {R t₀ : ℝ} (hR : 0 < R)
    (hbdd₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hbdd₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → t₀ ≤ v 0)
    (hpos₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → t₀ ≤ v 0)
    (hlow : twoLoopSpacing ℓ_conf M₁ m ≤ t₀)
    (hhigh : R + twoLoopSpacing ℓ_conf M₁ m <
      ((2 ^ K m * dyadicConfBase M₁ m : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m)
    {g' : ℝ}
    (hg : HasDerivAt
      (fun lam : ℝ ↦ dialCov F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x₁ (reflLinkConfig0 U) +
          rungSmeared F ℓ_conf M₁ K β_sc m x₁ U) lam
        (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x₀ (reflLinkConfig0 U))
        (rungSmeared F ℓ_conf M₁ K β_sc m x₀)) g' 0)
    (hApos : 0 < reflPairing F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
      (rungSmeared F ℓ_conf M₁ K β_sc m x₀) (rungSmeared F ℓ_conf M₁ K β_sc m x₀)) {δ : ℝ}
    (h3 : (δ +
          reflPairing F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (rungSmeared F ℓ_conf M₁ K β_sc m x₀) (rungSmeared F ℓ_conf M₁ K β_sc m x₀) *
            reflPairing F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (rungSmeared F ℓ_conf M₁ K β_sc m x₁) (rungSmeared F ℓ_conf M₁ K β_sc m x₁) +
          reflPairing F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (rungSmeared F ℓ_conf M₁ K β_sc m x₀) (rungSmeared F ℓ_conf M₁ K β_sc m x₁) *
            reflPairing F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (rungSmeared F ℓ_conf M₁ K β_sc m x₁) (rungSmeared F ℓ_conf M₁ K β_sc m x₀)) *
        reflPairing F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (rungSmeared F ℓ_conf M₁ K β_sc m x₀) (rungSmeared F ℓ_conf M₁ K β_sc m x₀) ≤
      (g' / 2) ^ 2) :
    ReflectedThreePointFloorAt F ℓ_conf M₁ K β_sc x₀ x₁ δ m := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hs_conj : ∀ g u : G, F.wilsonPlaq (g * u * g⁻¹) = F.wilsonPlaq u :=
    fun g u ↦ charPlaq_conj G F.rep g u
  have hs_inv : ∀ u : G, F.wilsonPlaq u⁻¹ = F.wilsonPlaq u := fun u ↦ charPlaq_inv G F.rep u
  obtain ⟨hA, -, -⟩ :=
    rungSmeared_facts F hℓ M₁ K β_sc m x₀ hR hbdd₀ hpos₀ hlow hhigh
  obtain ⟨hB, -, -⟩ :=
    rungSmeared_facts F hℓ M₁ K β_sc m x₁ hR hbdd₁ hpos₁ hlow hhigh
  have hAθ : Continuous fun U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
      rungSmeared F ℓ_conf M₁ K β_sc m x₀ (reflLinkConfig0 U) :=
    hA.comp (Aperanton.WilsonTimeSymmetries4D.continuous_reflLinkConfig0 G)
  have hBθ : Continuous fun U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
      rungSmeared F ℓ_conf M₁ K β_sc m x₁ (reflLinkConfig0 U) :=
    hB.comp (Aperanton.WilsonTimeSymmetries4D.continuous_reflLinkConfig0 G)
  have hW : Continuous fun U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
      rungSmeared F ℓ_conf M₁ K β_sc m x₁ (reflLinkConfig0 U) +
        rungSmeared F ℓ_conf M₁ K β_sc m x₁ U := hBθ.add hB
  have hval := (hasDerivAt_dialCov_zero hs (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
    hAθ hA hW).unique hg
  have e : (fun U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
      rungSmeared F ℓ_conf M₁ K β_sc m x₁ (reflLinkConfig0 U) +
        rungSmeared F ℓ_conf M₁ K β_sc m x₁ U) =
      fun U ↦ 1 * (rungSmeared F ℓ_conf M₁ K β_sc m x₁ (reflLinkConfig0 U) +
        rungSmeared F ℓ_conf M₁ K β_sc m x₁ U + 0) := by
    funext U
    ring
  have hsplit := wCum3_split_right hs (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) hAθ hA hBθ hB
    (continuous_const : Continuous fun _ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
      (0 : ℝ)) 1
  have hθ := wCum3_reflected_third hs_conj hs_inv (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
    (rungSmeared F ℓ_conf M₁ K β_sc m x₀) (rungSmeared F ℓ_conf M₁ K β_sc m x₁)
  have h0 := wCum3_const_right hs (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
    (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x₀ (reflLinkConfig0 U))
    (rungSmeared F ℓ_conf M₁ K β_sc m x₀) 0
  have hg' : g' / 2 = wCum3 F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
      (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x₀ (reflLinkConfig0 U))
      (rungSmeared F ℓ_conf M₁ K β_sc m x₀) (rungSmeared F ℓ_conf M₁ K β_sc m x₁) := by
    rw [← hval, e, hsplit, hθ, h0]
    ring
  rw [hg'] at h3
  exact reflectedThreePointFloorAt_of_thirdCumulant F hℓ M₁ K β_sc m x₀ x₁ hR hbdd₀ hbdd₁
    hpos₀ hpos₁ hlow hhigh hApos h3

end

end Aperanton.ThreePointFloorOfAReflectedPairFromTheLocalDialOfItsSecondField4D
