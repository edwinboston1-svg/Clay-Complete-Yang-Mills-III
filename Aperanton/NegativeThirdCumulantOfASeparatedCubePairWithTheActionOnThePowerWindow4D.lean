/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LowerBoundForASeparatedWilsonCubePairInEveryPowerAnnulus4D
import Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
import Aperanton.CarrierSmallBallRate4D

/-!
# A negative third cumulant of a separated cube pair with the action on the power window

Namespace
`Aperanton.NegativeThirdCumulantOfASeparatedCubePairWithTheActionOnThePowerWindow4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The Wilson mean `ymExpect4D G s β N` as a function of the coupling `β`; the covariance `wCov`
and the third cumulant `wCum3` of root 2212 with their derivatives in the coupling; the
covariance `cubeCubeCov` of two cube fields of SU(2), its kernel `pairKernel` and the constants
`pairFloor`, `start` of the power window (`all_pairs`, `kernel_lower`).

## What it proves

* `exists_deriv_between_of_two_values`, `exists_second_deriv_ge_of_three_values`: for a
  function `c` of the coupling with `|β² c(β) - k| ≤ ε` at `β` and at `2 β` and `ε ≤ k / 5`,
  there is `b` between `β` and `2 β` with `-(k / β³) ≤ c'(b) ≤ -(k / (2 β³))`; with the same at
  `3 β` and `ε ≤ k / 20`, there is `b` between `β` and `3 β` with `k / (4 β⁴) ≤ c''(b)`.
* `wCum4`, `hasDerivAt_wCum3`: THE DIAL IDENTITY OF A THIRD CUMULANT. The third cumulant of
  three continuous functions under the Wilson mean is differentiable in the coupling; its
  derivative is their fourth joint cumulant with the action.
* `exists_coupling_wCum3_of_two_values`, `exists_coupling_wCum4_of_three_values`: the two
  statements for the covariance of two continuous functions under the Wilson mean of every
  compact group: its third cumulant with the action, and its fourth cumulant with the action
  twice.
* `continuous_su2Plaq`, `su2Plaq_one`, `cubeCubeCov_eq_wCov`, `cubePair_dial_law`: THE DIAL LAW
  OF A CUBE PAIR ON THE POWER WINDOW. For SU(2), `start ≤ t`, an even side `M ≥ 16 t³⁶`, a
  displacement `x` with `|x| + 1 ≤ 8 t` and `2 pairFloor ≤ t⁸ pairKernel x`: at every coupling
  `b ≥ t³⁰⁰`, `|b² Cov_b(f_z, f_{z+x}) - pairKernel x| ≤ pairKernel x / (2 t⁹)`.
* `exists_coupling_thirdCumulant_with_action`,
  `exists_coupling_thirdCumulant_with_action_le_floor`: THE SLOPE INEQUALITY, WITH NO
  HYPOTHESIS ON THE MEASURE. There is a displacement `x` with `t + 1 < |x| ≤ 2 t + 5` such that
  for every site `z` and every `β ≥ t³⁰⁰` there is a coupling `b` between `β` and `2 β` at
  which the third cumulant of the cube fields at `z` and `z + x` with the action lies between
  `-(pairKernel x / β³)` and `-(pairKernel x / (2 β³))`; it is at most
  `-(pairFloor / (t⁸ β³))`.
* `exists_three_cubes_with_negative_thirdCumulant`: at that coupling there is a third site `w`
  with a strictly negative third cumulant of the cube fields at `z`, `z + x`, `w`.
* `exists_coupling_fourthCumulant_with_two_actions`,
  `exists_coupling_fourthCumulant_with_two_actions_ge_floor`: there is a coupling `b` between
  `β` and `3 β` at which the fourth cumulant of the two cube fields with the action twice is at
  least `pairKernel x / (4 β⁴)`, hence at least `pairFloor / (2 t⁸ β⁴)`.

## The domain of the theorems

Every compact group and every continuous plaquette function for the first parts. For the last
part: SU(2) with its trace, every `t ≥ start`, every even torus of side `M = 2 m`, `m ≥ 2`,
`M ≥ 16 t³⁶`, every coupling `β ≥ t³⁰⁰`. No hypothesis is asked of the measure.

## Its place

THE FIELD IT WORKS TOWARDS: the slope of a two-point function of the cube field in the coupling,
which root 2227 asks for the reflected pair of a rung
(`reflectedThreePointFloorAt_of_reflected_slope`, towards `ReflectedThreePointFloorAt`
of root 2219 and the last conjunct of `CoverSpanningCutSetLayer2AHyp`, root 626). Here the
slope is bounded on the power window, at the lattice distances `t` with `t³⁰⁰ ≤ β`, for the
uniform dial and with no hypothesis on the measure; the rungs of the schedule stand at the
distances `2^m`, outside this window.
-/

open MeasureTheory

namespace Aperanton.NegativeThirdCumulantOfASeparatedCubePairWithTheActionOnThePowerWindow4D

open Aperanton Aperanton.Peristrophe Aperanton.Klitys Aperanton.Psychrotes
open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumO4Restoration4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.CubeFieldStaticResponse4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D (atSite)
open Aperanton.ColdCubeAllAxisCellCovAndTail4D (cubeCubeCov)
open Aperanton.CubeCovarianceAndTheGlobalLatticeProjection4D (pairKernel cubePairCost)
open Aperanton.LowerBoundForASeparatedWilsonCubePairInEveryPowerAnnulus4D
  (all_pairs kernel_lower pairFloor pairFloor_pos start start_ge)
open Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D

set_option autoImplicit false

noncomputable section

/-! ## Section 1. A slope and a second derivative from values at multiples of a coupling -/

/-- **A slope from two values an octave apart.** If `β² c(β)` and `(2 β)² c(2 β)` are within
    `ε ≤ k / 5` of `k`, the derivative of `c` at some point between `β` and `2 β` lies between
    `-(k / β³)` and `-(k / (2 β³))`. -/
theorem exists_deriv_between_of_two_values {c c' : ℝ → ℝ} {β k ε : ℝ} (hβ : 0 < β)
    (hε : ε ≤ k / 5) (hd : ∀ b : ℝ, HasDerivAt c (c' b) b)
    (h1 : |β ^ 2 * c β - k| ≤ ε) (h2 : |(2 * β) ^ 2 * c (2 * β) - k| ≤ ε) :
    ∃ b : ℝ, β < b ∧ b < 2 * β ∧ -(k / β ^ 3) ≤ c' b ∧ c' b ≤ -(k / (2 * β ^ 3)) := by
  have hβne : β ≠ 0 := hβ.ne'
  have hβ3 : 0 < β ^ 3 := pow_pos hβ 3
  obtain ⟨h1l, h1u⟩ := abs_le.mp h1
  obtain ⟨h2l, h2u⟩ := abs_le.mp h2
  obtain ⟨b, hb, hbe⟩ := exists_hasDerivAt_eq_slope c c' (by linarith : β < 2 * β)
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) (fun x _ ↦ hd x)
  have e1 : 2 * β - β = β := by ring
  rw [e1] at hbe
  have hkey : c' b * β ^ 3 = (2 * β) ^ 2 * c (2 * β) / 4 - β ^ 2 * c β := by
    rw [hbe, div_mul_eq_mul_div, div_eq_iff hβne]
    ring
  have hlow : -k ≤ c' b * β ^ 3 := by
    rw [hkey]
    linarith
  have hupp : c' b * β ^ 3 ≤ -(k / 2) := by
    rw [hkey]
    linarith
  refine ⟨b, hb.1, hb.2, ?_, ?_⟩
  · rw [← neg_div, div_le_iff₀ hβ3]
    exact hlow
  · have e : -(k / 2) / β ^ 3 = -(k / (2 * β ^ 3)) := by
      rw [neg_div, div_div]
    rw [← e, le_div_iff₀ hβ3]
    exact hupp

/-- **A second derivative from three values.** If `β² c(β)`, `(2 β)² c(2 β)` and
    `(3 β)² c(3 β)` are within `ε ≤ k / 20` of `k`, the second derivative of `c` at some point
    between `β` and `3 β` is at least `k / (4 β⁴)`. -/
theorem exists_second_deriv_ge_of_three_values {c c' c'' : ℝ → ℝ} {β k ε : ℝ} (hβ : 0 < β)
    (hε : ε ≤ k / 20) (hd : ∀ b : ℝ, HasDerivAt c (c' b) b)
    (hd' : ∀ b : ℝ, HasDerivAt c' (c'' b) b)
    (h1 : |β ^ 2 * c β - k| ≤ ε) (h2 : |(2 * β) ^ 2 * c (2 * β) - k| ≤ ε)
    (h3 : |(3 * β) ^ 2 * c (3 * β) - k| ≤ ε) :
    ∃ b : ℝ, β < b ∧ b < 3 * β ∧ k / (4 * β ^ 4) ≤ c'' b := by
  have hβne : β ≠ 0 := hβ.ne'
  have hβ3 : 0 < β ^ 3 := pow_pos hβ 3
  have hβ4 : 0 < 4 * β ^ 4 := mul_pos (by norm_num) (pow_pos hβ 4)
  have hk : 0 ≤ k := by linarith [abs_nonneg (β ^ 2 * c β - k)]
  obtain ⟨h1l, -⟩ := abs_le.mp h1
  obtain ⟨-, h2u⟩ := abs_le.mp h2
  obtain ⟨h3l, -⟩ := abs_le.mp h3
  obtain ⟨b₁, hb₁, hb₁e⟩ := exists_hasDerivAt_eq_slope c c' (by linarith : β < 2 * β)
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) (fun x _ ↦ hd x)
  obtain ⟨b₂, hb₂, hb₂e⟩ := exists_hasDerivAt_eq_slope c c' (by linarith : 2 * β < 3 * β)
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) (fun x _ ↦ hd x)
  have e1 : 2 * β - β = β := by ring
  have e2 : 3 * β - 2 * β = β := by ring
  rw [e1] at hb₁e
  rw [e2] at hb₂e
  have hb12 : b₁ < b₂ := hb₁.2.trans hb₂.1
  obtain ⟨b, hb, hbe⟩ := exists_hasDerivAt_eq_slope c' c'' hb12
    (fun x _ ↦ (hd' x).continuousAt.continuousWithinAt) (fun x _ ↦ hd' x)
  have hkey : (c' b₂ - c' b₁) * β ^ 3 =
      (3 * β) ^ 2 * c (3 * β) / 9 - (2 * β) ^ 2 * c (2 * β) / 2 + β ^ 2 * c β := by
    rw [hb₂e, hb₁e, ← sub_div, div_mul_eq_mul_div, div_eq_iff hβne]
    ring
  have hD : k / 2 ≤ (c' b₂ - c' b₁) * β ^ 3 := by
    rw [hkey]
    linarith
  have hq0 : 0 ≤ k / (4 * β ^ 4) := div_nonneg hk hβ4.le
  have hq : k / (4 * β ^ 4) * β ^ 4 = k / 4 := by
    rw [div_mul_eq_mul_div, div_eq_div_iff hβ4.ne' (by norm_num)]
    ring
  have hlen : b₂ - b₁ ≤ 2 * β := by linarith [hb₁.1, hb₂.2]
  have hstep : k / (4 * β ^ 4) * (b₂ - b₁) * β ^ 3 ≤ (c' b₂ - c' b₁) * β ^ 3 := by
    have h1' : k / (4 * β ^ 4) * (b₂ - b₁) * β ^ 3 ≤ k / (4 * β ^ 4) * (2 * β) * β ^ 3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen hq0) hβ3.le
    have h2' : k / (4 * β ^ 4) * (2 * β) * β ^ 3 = k / 2 := by
      have e : k / (4 * β ^ 4) * (2 * β) * β ^ 3 = 2 * (k / (4 * β ^ 4) * β ^ 4) := by ring
      rw [e, hq]
      ring
    linarith
  refine ⟨b, hb₁.1.trans hb.1, hb.2.trans hb₂.2, ?_⟩
  rw [hbe, le_div_iff₀ (sub_pos.mpr hb12)]
  exact le_of_mul_le_mul_right hstep hβ3

/-! ## Section 2. The fourth cumulant and the dial identity of a third cumulant -/

/-- The fourth joint cumulant of four functions under the Wilson mean. -/
def wCum4 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (F H K L : (Link4D N → G) → ℝ) : ℝ :=
  ymExpect4D G s β N (fun U ↦ F U * H U * K U * L U) -
    ymExpect4D G s β N (fun U ↦ F U * H U * K U) * ymExpect4D G s β N L -
    ymExpect4D G s β N (fun U ↦ F U * H U * L U) * ymExpect4D G s β N K -
    ymExpect4D G s β N (fun U ↦ F U * K U * L U) * ymExpect4D G s β N H -
    ymExpect4D G s β N (fun U ↦ H U * K U * L U) * ymExpect4D G s β N F -
    ymExpect4D G s β N (fun U ↦ F U * H U) * ymExpect4D G s β N (fun U ↦ K U * L U) -
    ymExpect4D G s β N (fun U ↦ F U * K U) * ymExpect4D G s β N (fun U ↦ H U * L U) -
    ymExpect4D G s β N (fun U ↦ F U * L U) * ymExpect4D G s β N (fun U ↦ H U * K U) +
    2 * (ymExpect4D G s β N (fun U ↦ F U * H U) * ymExpect4D G s β N K *
          ymExpect4D G s β N L +
        ymExpect4D G s β N (fun U ↦ F U * K U) * ymExpect4D G s β N H *
          ymExpect4D G s β N L +
        ymExpect4D G s β N (fun U ↦ F U * L U) * ymExpect4D G s β N H *
          ymExpect4D G s β N K +
        ymExpect4D G s β N (fun U ↦ H U * K U) * ymExpect4D G s β N F *
          ymExpect4D G s β N L +
        ymExpect4D G s β N (fun U ↦ H U * L U) * ymExpect4D G s β N F *
          ymExpect4D G s β N K +
        ymExpect4D G s β N (fun U ↦ K U * L U) * ymExpect4D G s β N F *
          ymExpect4D G s β N H) -
    6 * ymExpect4D G s β N F * ymExpect4D G s β N H * ymExpect4D G s β N K *
      ymExpect4D G s β N L

/-- **The dial identity of a third cumulant.** The third cumulant of three continuous functions
    under the Wilson mean is differentiable in the coupling; its derivative is their fourth
    joint cumulant with the action. -/
theorem hasDerivAt_wCum3 {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {F H K : (Link4D N → G) → ℝ}
    (hF : Continuous F) (hH : Continuous H) (hK : Continuous K) :
    HasDerivAt (fun b : ℝ ↦ wCum3 s b N F H K) (wCum4 s β N F H K (plaqSum s)) β := by
  have h123 : HasDerivAt (fun b : ℝ ↦ ymExpect4D G s b N (fun U ↦ F U * H U * K U))
      (wCov s β N (fun U ↦ F U * H U * K U) (plaqSum s)) β :=
    hasDerivAt_ymExpect4D hs β N ((hF.mul hH).mul hK)
  have h12 : HasDerivAt (fun b : ℝ ↦ ymExpect4D G s b N (fun U ↦ F U * H U))
      (wCov s β N (fun U ↦ F U * H U) (plaqSum s)) β :=
    hasDerivAt_ymExpect4D hs β N (hF.mul hH)
  have h13 : HasDerivAt (fun b : ℝ ↦ ymExpect4D G s b N (fun U ↦ F U * K U))
      (wCov s β N (fun U ↦ F U * K U) (plaqSum s)) β :=
    hasDerivAt_ymExpect4D hs β N (hF.mul hK)
  have h23 : HasDerivAt (fun b : ℝ ↦ ymExpect4D G s b N (fun U ↦ H U * K U))
      (wCov s β N (fun U ↦ H U * K U) (plaqSum s)) β :=
    hasDerivAt_ymExpect4D hs β N (hH.mul hK)
  have h1 := hasDerivAt_ymExpect4D hs β N hF
  have h2 := hasDerivAt_ymExpect4D hs β N hH
  have h3 := hasDerivAt_ymExpect4D hs β N hK
  have h : HasDerivAt (fun b : ℝ ↦
        ymExpect4D G s b N (fun U ↦ F U * H U * K U) -
          ymExpect4D G s b N (fun U ↦ F U * H U) * ymExpect4D G s b N K -
          ymExpect4D G s b N (fun U ↦ F U * K U) * ymExpect4D G s b N H -
          ymExpect4D G s b N (fun U ↦ H U * K U) * ymExpect4D G s b N F +
          2 * ymExpect4D G s b N F * ymExpect4D G s b N H * ymExpect4D G s b N K)
      (wCov s β N (fun U ↦ F U * H U * K U) (plaqSum s) -
          (wCov s β N (fun U ↦ F U * H U) (plaqSum s) * ymExpect4D G s β N K +
            ymExpect4D G s β N (fun U ↦ F U * H U) * wCov s β N K (plaqSum s)) -
          (wCov s β N (fun U ↦ F U * K U) (plaqSum s) * ymExpect4D G s β N H +
            ymExpect4D G s β N (fun U ↦ F U * K U) * wCov s β N H (plaqSum s)) -
          (wCov s β N (fun U ↦ H U * K U) (plaqSum s) * ymExpect4D G s β N F +
            ymExpect4D G s β N (fun U ↦ H U * K U) * wCov s β N F (plaqSum s)) +
          ((2 * wCov s β N F (plaqSum s) * ymExpect4D G s β N H +
              2 * ymExpect4D G s β N F * wCov s β N H (plaqSum s)) * ymExpect4D G s β N K +
            2 * ymExpect4D G s β N F * ymExpect4D G s β N H * wCov s β N K (plaqSum s))) β :=
    ((((h123.sub (h12.mul h3)).sub (h13.mul h2)).sub (h23.mul h1)).add
      (((h1.const_mul 2).mul h2).mul h3))
  refine h.congr_deriv ?_
  unfold wCov wCum4
  ring

/-- **The slope of a covariance from its values at two couplings an octave apart.** For two
    continuous functions whose covariance times `b²` is within `ε ≤ k / 5` of `k` at `b = β`
    and at `b = 2 β`, there is a coupling between them at which their third cumulant with the
    action lies between `-(k / β³)` and `-(k / (2 β³))`. -/
theorem exists_coupling_wCum3_of_two_values {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {F H : (Link4D N → G) → ℝ}
    (hF : Continuous F) (hH : Continuous H) {β k ε : ℝ} (hβ : 0 < β) (hε : ε ≤ k / 5)
    (h1 : |β ^ 2 * wCov s β N F H - k| ≤ ε)
    (h2 : |(2 * β) ^ 2 * wCov s (2 * β) N F H - k| ≤ ε) :
    ∃ b : ℝ, β < b ∧ b < 2 * β ∧ -(k / β ^ 3) ≤ wCum3 s b N F H (plaqSum s) ∧
      wCum3 s b N F H (plaqSum s) ≤ -(k / (2 * β ^ 3)) :=
  exists_deriv_between_of_two_values (c := fun b ↦ wCov s b N F H)
    (c' := fun b ↦ wCum3 s b N F H (plaqSum s)) hβ hε
    (fun b ↦ hasDerivAt_wCov hs b N hF hH) h1 h2

/-- **A fourth cumulant with the action twice from three values of a covariance.** For two
    continuous functions whose covariance times `b²` is within `ε ≤ k / 20` of `k` at `b = β`,
    `2 β` and `3 β`, there is a coupling between `β` and `3 β` at which their fourth cumulant
    with the action twice is at least `k / (4 β⁴)`. -/
theorem exists_coupling_wCum4_of_three_values {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {F H : (Link4D N → G) → ℝ}
    (hF : Continuous F) (hH : Continuous H) {β k ε : ℝ} (hβ : 0 < β) (hε : ε ≤ k / 20)
    (h1 : |β ^ 2 * wCov s β N F H - k| ≤ ε)
    (h2 : |(2 * β) ^ 2 * wCov s (2 * β) N F H - k| ≤ ε)
    (h3 : |(3 * β) ^ 2 * wCov s (3 * β) N F H - k| ≤ ε) :
    ∃ b : ℝ, β < b ∧ b < 3 * β ∧
      k / (4 * β ^ 4) ≤ wCum4 s b N F H (plaqSum s) (plaqSum s) :=
  exists_second_deriv_ge_of_three_values (c := fun b ↦ wCov s b N F H)
    (c' := fun b ↦ wCum3 s b N F H (plaqSum s))
    (c'' := fun b ↦ wCum4 s b N F H (plaqSum s) (plaqSum s)) hβ hε
    (fun b ↦ hasDerivAt_wCov hs b N hF hH)
    (fun b ↦ hasDerivAt_wCum3 hs b N hF hH (continuous_plaqSum hs)) h1 h2 h3

/-! ## Section 3. The power window of SU(2) -/

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

variable {M m t : ℕ} [NeZero M] {β : ℝ}

/-- The plaquette function of SU(2) is continuous. -/
theorem continuous_su2Plaq : Continuous (χ : G₂ → ℝ) := continuous_charPlaq G₂ su2FundRep

/-- The plaquette function of SU(2) at the identity is `2`. -/
theorem su2Plaq_one : (χ : G₂ → ℝ) 1 = 2 := by
  rw [Aperanton.CarrierSmallBallRate4D.charPlaq_one_dim su2FundRep]
  norm_num

/-- The covariance of two cube fields is the covariance `wCov` of root 2212. -/
theorem cubeCubeCov_eq_wCov (b : ℝ) (z y : Site4D (cube4 M)) :
    cubeCubeCov G₂ χ b z y =
      wCov χ b (cube4 M) (plaqCubeCellField χ z) (plaqCubeCellField χ y) :=
  rfl

/-- **The dial law of a cube pair on the power window.** At every coupling `b ≥ t³⁰⁰`, the
    covariance of the cube fields at `z` and `z + x` times `b²` is within
    `pairKernel x / (2 t⁹)` of `pairKernel x`, for `start ≤ t`, an even side `M ≥ 16 t³⁶` and
    a displacement with `2 pairFloor ≤ t⁸ pairKernel x`. -/
theorem cubePair_dial_law (he : M = 2 * m) (hm : 2 ≤ m) (ht : start ≤ t)
    (hM : 16 * t ^ 36 ≤ M) {x : SiteZ4} (hx : infNormZ4 x + 1 ≤ 8 * t)
    (hk : 2 * pairFloor ≤ (t : ℝ) ^ 8 * pairKernel x) {b : ℝ} (hb : (t : ℝ) ^ 300 ≤ b)
    (z : Site4D (cube4 M)) :
    |b ^ 2 * wCov χ b (cube4 M) (plaqCubeCellField χ z) (plaqCubeCellField χ (atSite z x)) -
        pairKernel x| ≤ pairKernel x / (2 * (t : ℝ) ^ 9) := by
  have ht2 : 2 ≤ t := start_ge.trans ht
  have hT0 : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have h := all_pairs he hm ht2 hM hb z hx
  rw [cubeCubeCov_eq_wCov] at h
  have hh : (cubePairCost 1 6 1 / 4) / pairFloor ≤ (t : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans ht))
  have hpay : cubePairCost 1 6 1 / 4 ≤ (t : ℝ) * pairFloor :=
    (div_le_iff₀ pairFloor_pos).mp hh
  have h9 : (0 : ℝ) < (t : ℝ) ^ 9 := pow_pos hT0 9
  have h2 : (t : ℝ) * pairFloor ≤ (t : ℝ) * ((t : ℝ) ^ 8 * pairKernel x / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hT0.le
  rw [le_div_iff₀ (mul_pos (by norm_num) h9)]
  refine le_of_mul_le_mul_left ?_ h9
  nlinarith [h, hpay, h2]

/-- **The slope inequality on the power window.** For SU(2), `start ≤ t` and an even side
    `M ≥ 16 t³⁶` there is a displacement `x` with `t + 1 < |x| ≤ 2 t + 5` such that, for every
    site `z` and every coupling `β ≥ t³⁰⁰`, at some coupling `b` between `β` and `2 β` the
    third cumulant of the cube fields at `z` and `z + x` with the action lies between
    `-(pairKernel x / β³)` and `-(pairKernel x / (2 β³))`. No hypothesis is asked of the
    measure. -/
theorem exists_coupling_thirdCumulant_with_action (he : M = 2 * m) (hm : 2 ≤ m)
    (ht : start ≤ t) (hM : 16 * t ^ 36 ≤ M) (hb : (t : ℝ) ^ 300 ≤ β) :
    ∃ x : SiteZ4, t + 1 < infNormZ4 x ∧ infNormZ4 x ≤ 2 * t + 5 ∧
      2 * pairFloor ≤ (t : ℝ) ^ 8 * pairKernel x ∧
      ∀ z : Site4D (cube4 M), ∃ b : ℝ, β < b ∧ b < 2 * β ∧
        -(pairKernel x / β ^ 3) ≤
          wCum3 χ b (cube4 M) (plaqCubeCellField χ z) (plaqCubeCellField χ (atSite z x))
            (plaqSum χ) ∧
        wCum3 χ b (cube4 M) (plaqCubeCellField χ z) (plaqCubeCellField χ (atSite z x))
            (plaqSum χ) ≤ -(pairKernel x / (2 * β ^ 3)) := by
  have ht2 : 2 ≤ t := start_ge.trans ht
  have hT : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  have hT0 : (0 : ℝ) < (t : ℝ) := by linarith
  have hβ : 0 < β := lt_of_lt_of_le (pow_pos hT0 300) hb
  obtain ⟨x, hx, hy, hp⟩ := kernel_lower (t := t) (by omega)
  refine ⟨x, hx, hy, hp, fun z ↦ ?_⟩
  have hk0 : 0 < pairKernel x := by
    by_contra hneg
    nlinarith [pairFloor_pos, pow_pos hT0 8, not_lt.mp hneg]
  have h9 : (5 : ℝ) ≤ 2 * (t : ℝ) ^ 9 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hT 9
    norm_num at h
    linarith
  have hε : pairKernel x / (2 * (t : ℝ) ^ 9) ≤ pairKernel x / 5 :=
    div_le_div_of_nonneg_left hk0.le (by norm_num) h9
  exact exists_coupling_wCum3_of_two_values continuous_su2Plaq (cube4 M)
    (continuous_plaqCubeCellField continuous_su2Plaq z)
    (continuous_plaqCubeCellField continuous_su2Plaq (atSite z x)) hβ hε
    (cubePair_dial_law he hm ht hM (by omega) hp hb z)
    (cubePair_dial_law he hm ht hM (by omega) hp (by linarith) z)

/-- **The slope inequality with its floor.** At the coupling of
    `exists_coupling_thirdCumulant_with_action` the third cumulant with the action is at most
    `-(pairFloor / (t⁸ β³))`. -/
theorem exists_coupling_thirdCumulant_with_action_le_floor (he : M = 2 * m) (hm : 2 ≤ m)
    (ht : start ≤ t) (hM : 16 * t ^ 36 ≤ M) (hb : (t : ℝ) ^ 300 ≤ β) :
    ∃ x : SiteZ4, t + 1 < infNormZ4 x ∧ infNormZ4 x ≤ 2 * t + 5 ∧
      ∀ z : Site4D (cube4 M), ∃ b : ℝ, β < b ∧ b < 2 * β ∧
        wCum3 χ b (cube4 M) (plaqCubeCellField χ z) (plaqCubeCellField χ (atSite z x))
            (plaqSum χ) ≤ -(pairFloor / ((t : ℝ) ^ 8 * β ^ 3)) := by
  have ht2 : 2 ≤ t := start_ge.trans ht
  have hT0 : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hβ : 0 < β := lt_of_lt_of_le (pow_pos hT0 300) hb
  have hβ3 : 0 < β ^ 3 := pow_pos hβ 3
  have hT8 : (0 : ℝ) < (t : ℝ) ^ 8 := pow_pos hT0 8
  obtain ⟨x, hx, hy, hp, h⟩ := exists_coupling_thirdCumulant_with_action he hm ht hM hb
  refine ⟨x, hx, hy, fun z ↦ ?_⟩
  obtain ⟨b, hb1, hb2, -, hu⟩ := h z
  refine ⟨b, hb1, hb2, hu.trans ?_⟩
  rw [neg_le_neg_iff, div_le_div_iff₀ (mul_pos hT8 hβ3) (mul_pos (by norm_num) hβ3)]
  nlinarith [mul_le_mul_of_nonneg_left hp hβ3.le]

/-- **Three cubes with a negative third cumulant.** At the coupling of
    `exists_coupling_thirdCumulant_with_action` there is a third site `w` at which the third
    cumulant of the cube fields at `z`, `z + x` and `w` is strictly negative. -/
theorem exists_three_cubes_with_negative_thirdCumulant (he : M = 2 * m) (hm : 2 ≤ m)
    (ht : start ≤ t) (hM : 16 * t ^ 36 ≤ M) (hb : (t : ℝ) ^ 300 ≤ β) :
    ∃ x : SiteZ4, t + 1 < infNormZ4 x ∧ infNormZ4 x ≤ 2 * t + 5 ∧
      ∀ z : Site4D (cube4 M), ∃ b : ℝ, β < b ∧ b < 2 * β ∧ ∃ w : Site4D (cube4 M),
        wCum3 χ b (cube4 M) (plaqCubeCellField χ z) (plaqCubeCellField χ (atSite z x))
          (plaqCubeCellField χ w) < 0 := by
  have ht2 : 2 ≤ t := start_ge.trans ht
  have hT0 : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hβ : 0 < β := lt_of_lt_of_le (pow_pos hT0 300) hb
  have hβ3 : 0 < β ^ 3 := pow_pos hβ 3
  have hT8 : (0 : ℝ) < (t : ℝ) ^ 8 := pow_pos hT0 8
  obtain ⟨x, hx, hy, h⟩ := exists_coupling_thirdCumulant_with_action_le_floor he hm ht hM hb
  refine ⟨x, hx, hy, fun z ↦ ?_⟩
  obtain ⟨b, hb1, hb2, hu⟩ := h z
  refine ⟨b, hb1, hb2, ?_⟩
  have hneg : wCum3 χ b (cube4 M) (plaqCubeCellField χ z) (plaqCubeCellField χ (atSite z x))
      (plaqSum χ) < 0 :=
    lt_of_le_of_lt hu (neg_neg_of_pos (div_pos pairFloor_pos (mul_pos hT8 hβ3)))
  rw [wCum3_action_eq_cube continuous_su2Plaq (by rw [su2Plaq_one]; norm_num) b (cube4 M)
    (continuous_plaqCubeCellField continuous_su2Plaq z)
    (continuous_plaqCubeCellField continuous_su2Plaq (atSite z x)), su2Plaq_one] at hneg
  have hsum : ∑ w : Site4D (cube4 M),
      wCum3 χ b (cube4 M) (plaqCubeCellField χ z) (plaqCubeCellField χ (atSite z x))
        (plaqCubeCellField χ w) < 0 := by
    by_contra hge
    linarith [not_lt.mp hge]
  obtain ⟨w, -, hw⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
    (g := fun _ : Site4D (cube4 M) ↦ (0 : ℝ)) (by simpa using hsum)
  exact ⟨w, hw⟩

/-- **A positive fourth cumulant on the power window.** For SU(2), `start ≤ t` and an even side
    `M ≥ 16 t³⁶` there is a displacement `x` with `t + 1 < |x| ≤ 2 t + 5` such that, for every
    site `z` and every coupling `β ≥ t³⁰⁰`, at some coupling `b` between `β` and `3 β` the
    fourth cumulant of the cube fields at `z` and `z + x` with the action twice is at least
    `pairKernel x / (4 β⁴)`. No hypothesis is asked of the measure. -/
theorem exists_coupling_fourthCumulant_with_two_actions (he : M = 2 * m) (hm : 2 ≤ m)
    (ht : start ≤ t) (hM : 16 * t ^ 36 ≤ M) (hb : (t : ℝ) ^ 300 ≤ β) :
    ∃ x : SiteZ4, t + 1 < infNormZ4 x ∧ infNormZ4 x ≤ 2 * t + 5 ∧
      2 * pairFloor ≤ (t : ℝ) ^ 8 * pairKernel x ∧
      ∀ z : Site4D (cube4 M), ∃ b : ℝ, β < b ∧ b < 3 * β ∧
        pairKernel x / (4 * β ^ 4) ≤
          wCum4 χ b (cube4 M) (plaqCubeCellField χ z) (plaqCubeCellField χ (atSite z x))
            (plaqSum χ) (plaqSum χ) := by
  have ht2 : 2 ≤ t := start_ge.trans ht
  have hT : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  have hT0 : (0 : ℝ) < (t : ℝ) := by linarith
  have hβ : 0 < β := lt_of_lt_of_le (pow_pos hT0 300) hb
  obtain ⟨x, hx, hy, hp⟩ := kernel_lower (t := t) (by omega)
  refine ⟨x, hx, hy, hp, fun z ↦ ?_⟩
  have hk0 : 0 < pairKernel x := by
    by_contra hneg
    nlinarith [pairFloor_pos, pow_pos hT0 8, not_lt.mp hneg]
  have h9 : (20 : ℝ) ≤ 2 * (t : ℝ) ^ 9 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hT 9
    norm_num at h
    linarith
  have hε : pairKernel x / (2 * (t : ℝ) ^ 9) ≤ pairKernel x / 20 :=
    div_le_div_of_nonneg_left hk0.le (by norm_num) h9
  exact exists_coupling_wCum4_of_three_values continuous_su2Plaq (cube4 M)
    (continuous_plaqCubeCellField continuous_su2Plaq z)
    (continuous_plaqCubeCellField continuous_su2Plaq (atSite z x)) hβ hε
    (cubePair_dial_law he hm ht hM (by omega) hp hb z)
    (cubePair_dial_law he hm ht hM (by omega) hp (by linarith) z)
    (cubePair_dial_law he hm ht hM (by omega) hp (by linarith) z)

/-- **The positive fourth cumulant with its floor.** At the coupling of
    `exists_coupling_fourthCumulant_with_two_actions` the fourth cumulant with the action twice
    is at least `pairFloor / (2 t⁸ β⁴)`. -/
theorem exists_coupling_fourthCumulant_with_two_actions_ge_floor (he : M = 2 * m)
    (hm : 2 ≤ m) (ht : start ≤ t) (hM : 16 * t ^ 36 ≤ M) (hb : (t : ℝ) ^ 300 ≤ β) :
    ∃ x : SiteZ4, t + 1 < infNormZ4 x ∧ infNormZ4 x ≤ 2 * t + 5 ∧
      ∀ z : Site4D (cube4 M), ∃ b : ℝ, β < b ∧ b < 3 * β ∧
        pairFloor / (2 * (t : ℝ) ^ 8 * β ^ 4) ≤
          wCum4 χ b (cube4 M) (plaqCubeCellField χ z) (plaqCubeCellField χ (atSite z x))
            (plaqSum χ) (plaqSum χ) := by
  have ht2 : 2 ≤ t := start_ge.trans ht
  have hT0 : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hβ : 0 < β := lt_of_lt_of_le (pow_pos hT0 300) hb
  have hβ4 : 0 < β ^ 4 := pow_pos hβ 4
  have hT8 : (0 : ℝ) < (t : ℝ) ^ 8 := pow_pos hT0 8
  obtain ⟨x, hx, hy, hp, h⟩ := exists_coupling_fourthCumulant_with_two_actions he hm ht hM hb
  refine ⟨x, hx, hy, fun z ↦ ?_⟩
  obtain ⟨b, hb1, hb2, hl⟩ := h z
  refine ⟨b, hb1, hb2, le_trans ?_ hl⟩
  rw [div_le_div_iff₀ (mul_pos (mul_pos (by norm_num) hT8) hβ4) (mul_pos (by norm_num) hβ4)]
  nlinarith [mul_le_mul_of_nonneg_left hp hβ4.le]

end

end Aperanton.NegativeThirdCumulantOfASeparatedCubePairWithTheActionOnThePowerWindow4D
