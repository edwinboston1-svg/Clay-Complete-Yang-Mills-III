/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FourPointClauseOfTheCubeFieldFromAThreePointFloorOfAReflectedPair4D
import Aperanton.ThirdCumulantOfAReflectedPairWithAHalfOfTheActionFromTheSlopeInTheCoupling4D
import Aperanton.CarrierSmallBallRate4D

/-!
# The three-point floor of a reflected pair from the slope of its two-point function in the coupling

Namespace
`Aperanton.ThreePointFloorOfAReflectedPairFromTheSlopeOfItsTwoPointFunctionInTheCoupling4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The Wilson mean `ymExpect4D G s β N` as a function of the coupling `β`; the pairing, the third
and the fourth cumulant of a reflected pair of root 2209; the covariance `wCov` and the third
cumulant `wCum3` of root 2212; the split of the action `ActionSplit` of root 2222; the cube
field `plaqCubeCellField`, the smeared rescaled cube fields `rungSmeared` of the rungs of the
two-loop schedule and the three-point floor `ReflectedThreePointFloorAt` of root 2219.

## What it proves

* `reflCumulant3_centredProduct_eq_pairing`, `reflPairing_centredProduct_self_eq_cumulant4`,
  `exists_third_function_iff_le_reflCumulant4`: THE FLOOR IS THE FOURTH CUMULANT. For continuous
  `A`, `B` of the upper half and `δ > 0`, there is a continuous `D` of the upper half with
  `⟨D, D⟩ > 0` and `(δ + ⟨A, A⟩ ⟨B, B⟩ + ⟨A, B⟩ ⟨B, A⟩) ⟨D, D⟩ ≤ (third cumulant)²` if and only
  if `δ ≤ reflCumulant4 A B`; the centred product `A B - E[A B]` is such a `D`.
* `wCum3_reflected_third`, `wCum3_split_right`, `hasDerivAt_wCov_reflected_of_actionSplit`: THE
  SLOPE OF A REFLECTED TWO-POINT FUNCTION ACROSS A SPLIT OF THE ACTION. For continuous `A`, `D`,
  `P` and a split of the action, the covariance of `A ∘ θ` and `A` has in the coupling the
  derivative `c (2 wCum3 (A ∘ θ) A D + wCum3 (A ∘ θ) A P)`;
  `exists_coupling_reflected_slope_eq`: between two couplings there is one at which this is the
  difference quotient of the covariance.
* `wCum3_const_right`, `wCum3_affine_right`, `reflCumulant3_self_eq_wCum3_of_mean_zero`: the
  third cumulant with a constant and with `ρ (B + k)` in the third place; for `A`, `B` of mean
  zero the third cumulant of the reflected pair with `A` is `wCum3 (A ∘ θ) A B`.
* `reflCumulant3_self_eq_of_slope`, `reflCumulant4_ge_of_reflected_slope`: for `A`, `B` of mean
  zero and a split of the action by `ρ (B + k)` with a remainder `P`, the third cumulant of the
  reflected pair with `A` is `(slope / c - wCum3 (A ∘ θ) A P) / (2 ρ)`, the slope that of the
  covariance of `A ∘ θ` and `A`; hence `δ ≤ reflCumulant4 A B` whenever
  `(δ + ⟨A, A⟩ ⟨B, B⟩ + ⟨A, B⟩ ⟨B, A⟩) ⟨A, A⟩` is at most the square of it and `⟨A, A⟩ > 0`.
* `profileAction`, `continuous_profileAction`, `profileAction_reflected`, `actionSplit_profile`:
  THE SPLIT OF THE ACTION BY A PROFILE. Where `s 1 ≠ 0`, for every weight `p` on the sites the
  action is `6 s 1` times the sum of the cube field with the weights `p`, of the same sum at the
  reflected configuration and of the sum with the weights `1 - p w - p (reflected w)`.
* `smeared_aff_eq_profileAction`, `expect_smeared_eq_zero`, `symbolProfile`, `restProfile`,
  `profileAction_symbolProfile`, `profileAction_symbolProfile_eq_smeared`: the smeared rescaled
  cube field of a test function is `Z` times the sum of the cube field with the cell integrals
  as weights, less a constant; at the scale `c_R⁻¹ a⁻⁴` the sum with the weights
  `a⁻⁴ (cell integral)` is `c_R` times (the smeared field plus a constant).
* `rungSmeared_facts`, `reflectedThreePointFloorAt_iff_le_reflCumulant4`,
  `reflectedThreePointFloorAt_of_reflected_slope`: AT A RUNG OF THE TWO-LOOP SCHEDULE. For
  `δ > 0` the three-point floor of the reflected pair of two symbols is `δ ≤ reflCumulant4` of
  the two smeared rescaled cube fields; and the floor holds with the constant `δ` whenever
  `⟨A, A⟩ > 0` and `(δ + ⟨A, A⟩ ⟨B, B⟩ + ⟨A, B⟩ ⟨B, A⟩) ⟨A, A⟩` is at most the square of
  `(slope / (6 s 1) - wCum3 (A ∘ θ) A P) / (2 c_R)`: the slope is that of the covariance of
  `A ∘ θ` and `A` in the coupling on the lattice of the rung, `P` the sum of the cube field with
  the weights `restProfile` of the second symbol.

## The domain of the theorems

Every compact group and every continuous class function invariant under the inverse for the
first parts; every faithful carrier, every coupling sequence and every `K` for the part at the
rungs.

## Its place

THE FIELD IT WORKS TOWARDS: `ReflectedThreePointFloorAt` of root 2219, the hypothesis of
`exists_fourPointClause_of_reflected_three_point_floor`, whose conclusion is the last conjunct of
`CoverSpanningCutSetLayer2AHyp` (root 626).
-/

namespace Aperanton.ThreePointFloorOfAReflectedPairFromTheSlopeOfItsTwoPointFunctionInTheCoupling4D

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

noncomputable section

/-! ## Section 1. The floor is the fourth cumulant -/

/-- The third cumulant of the reflected pair with its centred product is the pairing of the
    centred product with itself. -/
theorem reflCumulant3_centredProduct_eq_pairing {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {A B : (Link4D N → G) → ℝ}
    (hA : Continuous A) (hB : Continuous B) :
    reflCumulant3 s β N A B
        (fun U ↦ A U * B U - ymExpect4D G s β N (fun V ↦ A V * B V)) =
      reflPairing s β N (fun U ↦ A U * B U - ymExpect4D G s β N (fun V ↦ A V * B V))
        (fun U ↦ A U * B U - ymExpect4D G s β N (fun V ↦ A V * B V)) := by
  have hX : Continuous fun U : Link4D N → G ↦
      A U * B U - ymExpect4D G s β N (fun V ↦ A V * B V) := (hA.mul hB).sub continuous_const
  unfold reflCumulant3
  exact (reflPairing_centredProduct hs β N hA hB hX
    (ymExpect4D G s β N (fun V ↦ A V * B V))).symm

/-- The pairing of the centred product with itself is the fourth cumulant of the reflected pair
    plus the two products of pairings. -/
theorem reflPairing_centredProduct_self_eq_cumulant4 {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {A B : (Link4D N → G) → ℝ}
    (hA : Continuous A) (hB : Continuous B) :
    reflPairing s β N (fun U ↦ A U * B U - ymExpect4D G s β N (fun V ↦ A V * B V))
        (fun U ↦ A U * B U - ymExpect4D G s β N (fun V ↦ A V * B V)) =
      reflCumulant4 s β N A B + reflPairing s β N A A * reflPairing s β N B B +
        reflPairing s β N A B * reflPairing s β N B A := by
  rw [reflPairing_centredProduct_self hs hs_conj hs_inv β N hA hB]
  unfold reflCumulant4
  ring

/-- **The floor is the fourth cumulant.** For continuous `A`, `B` of the upper half and `δ > 0`:
    there is a continuous `D` of the upper half with `⟨D, D⟩ > 0` and
    `(δ + ⟨A, A⟩ ⟨B, B⟩ + ⟨A, B⟩ ⟨B, A⟩) ⟨D, D⟩` at most the square of the third cumulant of the
    reflected pair with `D`, if and only if `δ ≤ reflCumulant4 A B`. -/
theorem exists_third_function_iff_le_reflCumulant4 {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n)
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {A B : (Link4D N → G) → ℝ} (hA : Continuous A) (hB : Continuous B)
    (hAs : ReadsUpperHalf n A) (hBs : ReadsUpperHalf n B) {δ : ℝ} (hδ : 0 < δ) :
    (∃ D : (Link4D N → G) → ℝ, Continuous D ∧ ReadsUpperHalf n D ∧
        0 < reflPairing s β N D D ∧
        (δ + reflPairing s β N A A * reflPairing s β N B B +
            reflPairing s β N A B * reflPairing s β N B A) * reflPairing s β N D D ≤
          reflCumulant3 s β N A B D ^ 2) ↔
      δ ≤ reflCumulant4 s β N A B := by
  constructor
  · rintro ⟨D, hD, hDs, hDpos, h3⟩
    exact reflCumulant4_ge_of_three hN0 hn hs hs_conj hs_inv β hA hB hD hAs hBs hDs hDpos h3
  · intro h4
    have hX : Continuous fun U : Link4D N → G ↦
        A U * B U - ymExpect4D G s β N (fun V ↦ A V * B V) := (hA.mul hB).sub continuous_const
    have hXs : ReadsUpperHalf n (fun U : Link4D N → G ↦
        A U * B U - ymExpect4D G s β N (fun V ↦ A V * B V)) := (hAs.mul hBs).sub_const _
    have hAA : 0 ≤ reflPairing s β N A A :=
      reflPairing_self_nonneg hN0 hn hs hs_conj hs_inv β hA hAs
    have hBB : 0 ≤ reflPairing s β N B B :=
      reflPairing_self_nonneg hN0 hn hs hs_conj hs_inv β hB hBs
    have hcomm : reflPairing s β N A B = reflPairing s β N B A :=
      reflPairing_comm hs_conj hs_inv β N A B
    have hXX := reflPairing_centredProduct_self_eq_cumulant4 hs hs_conj hs_inv β N hA hB
    have h3X := reflCumulant3_centredProduct_eq_pairing hs β N hA hB
    have hG : 0 ≤ reflPairing s β N A A * reflPairing s β N B B +
        reflPairing s β N A B * reflPairing s β N B A := by
      rw [← hcomm]
      nlinarith [mul_nonneg hAA hBB, mul_self_nonneg (reflPairing s β N A B)]
    refine ⟨_, hX, hXs, ?_, ?_⟩
    · rw [hXX]
      linarith
    · rw [h3X, hXX]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ reflCumulant4 s β N A B +
        (reflPairing s β N A A * reflPairing s β N B B +
          reflPairing s β N A B * reflPairing s β N B A))
        (by linarith : (0 : ℝ) ≤ reflCumulant4 s β N A B - δ)]

/-! ## Section 2. The slope of a reflected two-point function across a split of the action -/

/-- The third cumulant of `A ∘ θ`, `A` and a third function is unchanged when the third function
    is reflected. -/
theorem wCum3_reflected_third {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (A D : (Link4D N → G) → ℝ) :
    wCum3 s β N (fun U ↦ A (reflLinkConfig0 U)) A (fun U ↦ D (reflLinkConfig0 U)) =
      wCum3 s β N (fun U ↦ A (reflLinkConfig0 U)) A D := by
  have R := fun F : (Link4D N → G) → ℝ ↦
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N F
  have e1 : ymExpect4D G s β N
        (fun U ↦ A (reflLinkConfig0 U) * A U * D (reflLinkConfig0 U)) =
      ymExpect4D G s β N (fun U ↦ A (reflLinkConfig0 U) * A U * D U) := by
    refine Eq.trans (congrArg (ymExpect4D G s β N) (funext fun U ↦ ?_))
      (R (fun U ↦ A (reflLinkConfig0 U) * A U * D U))
    simp only [reflLinkConfig0_involutive]
    ring
  have e2 : ymExpect4D G s β N (fun U ↦ D (reflLinkConfig0 U)) = ymExpect4D G s β N D := R D
  have e3 : ymExpect4D G s β N (fun U ↦ A (reflLinkConfig0 U) * D (reflLinkConfig0 U)) =
      ymExpect4D G s β N (fun U ↦ A U * D U) := R (fun U ↦ A U * D U)
  have e4 : ymExpect4D G s β N (fun U ↦ A U * D (reflLinkConfig0 U)) =
      ymExpect4D G s β N (fun U ↦ A (reflLinkConfig0 U) * D U) := by
    refine Eq.trans (congrArg (ymExpect4D G s β N) (funext fun U ↦ ?_))
      (R (fun U ↦ A (reflLinkConfig0 U) * D U))
    simp only [reflLinkConfig0_involutive]
  have e5 : ymExpect4D G s β N (fun U ↦ A (reflLinkConfig0 U)) = ymExpect4D G s β N A := R A
  unfold wCum3
  rw [e1, e2, e3, e4, e5]
  ring

/-- The third cumulant with `c (X + Y + W)` in the third place. -/
theorem wCum3_split_right {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {F H X Y W : (Link4D N → G) → ℝ}
    (hF : Continuous F) (hH : Continuous H) (hX : Continuous X) (hY : Continuous Y)
    (hW : Continuous W) (c : ℝ) :
    wCum3 s β N F H (fun U ↦ c * (X U + Y U + W U)) =
      c * (wCum3 s β N F H X + wCum3 s β N F H Y + wCum3 s β N F H W) := by
  have e : (fun U : Link4D N → G ↦ c * (X U + Y U + W U)) =
      fun U ↦ c * ∑ i : Fin 3, (![X, Y, W] : Fin 3 → (Link4D N → G) → ℝ) i U := by
    funext U
    simp [Fin.sum_univ_three]
  have hK : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      Continuous ((![X, Y, W] : Fin 3 → (Link4D N → G) → ℝ) i) := by
    intro i _
    fin_cases i
    · exact hX
    · exact hY
    · exact hW
  have h := wCum3_const_mul_sum_right hs β N hF hH c Finset.univ ![X, Y, W] hK
  rw [Fin.sum_univ_three] at h
  rw [e]
  exact h

/-- **The slope of a reflected two-point function across a split of the action.** For continuous
    `A`, `D`, `P` and a split of the action, the covariance of `A ∘ θ` and `A` has, in the
    coupling, the derivative `c (2 wCum3 (A ∘ θ) A D + wCum3 (A ∘ θ) A P)`. -/
theorem hasDerivAt_wCov_reflected_of_actionSplit {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {A D P : (Link4D N → G) → ℝ}
    (hA : Continuous A) (hD : Continuous D) (hP : Continuous P)
    {c : ℝ} (hS : ActionSplit s c D P) :
    HasDerivAt (fun b : ℝ ↦ wCov s b N (fun U ↦ A (reflLinkConfig0 U)) A)
      (c * (2 * wCum3 s β N (fun U ↦ A (reflLinkConfig0 U)) A D +
        wCum3 s β N (fun U ↦ A (reflLinkConfig0 U)) A P)) β := by
  have hAθ : Continuous fun U : Link4D N → G ↦ A (reflLinkConfig0 U) :=
    hA.comp (Aperanton.WilsonTimeSymmetries4D.continuous_reflLinkConfig0 G)
  have hDθ : Continuous fun U : Link4D N → G ↦ D (reflLinkConfig0 U) :=
    hD.comp (Aperanton.WilsonTimeSymmetries4D.continuous_reflLinkConfig0 G)
  have h := hasDerivAt_wCov hs β N hAθ hA
  have hSf : (Aperanton.Klitys.plaqSum s : (Link4D N → G) → ℝ) =
      fun U ↦ c * (D U + D (reflLinkConfig0 U) + P U) := funext fun U ↦ hS U
  refine h.congr_deriv ?_
  rw [hSf, wCum3_split_right hs β N hAθ hA hD hDθ hP c,
    wCum3_reflected_third hs_conj hs_inv β N A D]
  ring

/-- **Between two couplings.** For `β₁ < β₂` there is a coupling strictly between them at which
    `c (2 wCum3 (A ∘ θ) A D + wCum3 (A ∘ θ) A P)` is the difference of the covariances of
    `A ∘ θ` and `A` at `β₂` and at `β₁` divided by `β₂ - β₁`. -/
theorem exists_coupling_reflected_slope_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {A D P : (Link4D N → G) → ℝ}
    (hA : Continuous A) (hD : Continuous D) (hP : Continuous P)
    {c : ℝ} (hS : ActionSplit s c D P) {β₁ β₂ : ℝ} (h12 : β₁ < β₂) :
    ∃ β ∈ Set.Ioo β₁ β₂,
      c * (2 * wCum3 s β N (fun U ↦ A (reflLinkConfig0 U)) A D +
          wCum3 s β N (fun U ↦ A (reflLinkConfig0 U)) A P) =
        (wCov s β₂ N (fun U ↦ A (reflLinkConfig0 U)) A -
          wCov s β₁ N (fun U ↦ A (reflLinkConfig0 U)) A) / (β₂ - β₁) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun b : ℝ ↦ wCov s b N (fun U ↦ A (reflLinkConfig0 U)) A)
      (c * (2 * wCum3 s x N (fun U ↦ A (reflLinkConfig0 U)) A D +
        wCum3 s x N (fun U ↦ A (reflLinkConfig0 U)) A P)) x :=
    fun x ↦ hasDerivAt_wCov_reflected_of_actionSplit hs hs_conj hs_inv x N hA hD hP hS
  exact exists_hasDerivAt_eq_slope
    (fun b : ℝ ↦ wCov s b N (fun U ↦ A (reflLinkConfig0 U)) A)
    (fun x : ℝ ↦ c * (2 * wCum3 s x N (fun U ↦ A (reflLinkConfig0 U)) A D +
      wCum3 s x N (fun U ↦ A (reflLinkConfig0 U)) A P)) h12
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) (fun x _ ↦ hd x)

/-! ## Section 3. The third cumulant of the reflected pair with its first function -/

/-- The third cumulant with a constant in the third place is zero. -/
theorem wCum3_const_right {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (F H : (Link4D N → G) → ℝ) (k : ℝ) :
    wCum3 s β N F H (fun _ ↦ k) = 0 := by
  have e1 : ymExpect4D G s β N (fun U ↦ F U * H U * k) =
      k * ymExpect4D G s β N (fun U ↦ F U * H U) := by
    have h : (fun U : Link4D N → G ↦ F U * H U * k) = fun U ↦ k * (F U * H U) := by
      funext U
      ring
    rw [h]
    exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N k _
  have e2 : ymExpect4D G s β N (fun _ : Link4D N → G ↦ k) = k :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N k
  have e3 : ymExpect4D G s β N (fun U ↦ F U * k) = k * ymExpect4D G s β N F := by
    have h : (fun U : Link4D N → G ↦ F U * k) = fun U ↦ k * F U := by
      funext U
      ring
    rw [h]
    exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N k F
  have e4 : ymExpect4D G s β N (fun U ↦ H U * k) = k * ymExpect4D G s β N H := by
    have h : (fun U : Link4D N → G ↦ H U * k) = fun U ↦ k * H U := by
      funext U
      ring
    rw [h]
    exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N k H
  unfold wCum3
  rw [e1, e2, e3, e4]
  ring

/-- The third cumulant with `ρ (B + k)` in the third place is `ρ` times the third cumulant with
    `B`. -/
theorem wCum3_affine_right {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {F H B : (Link4D N → G) → ℝ}
    (hF : Continuous F) (hH : Continuous H) (hB : Continuous B) (ρ k : ℝ) :
    wCum3 s β N F H (fun U ↦ ρ * (B U + k)) = ρ * wCum3 s β N F H B := by
  have e : (fun U : Link4D N → G ↦ ρ * (B U + k)) =
      fun U ↦ ρ * ∑ i : Fin 2,
        (![B, fun _ ↦ k] : Fin 2 → (Link4D N → G) → ℝ) i U := by
    funext U
    simp [Fin.sum_univ_two]
  have hK : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      Continuous ((![B, fun _ ↦ k] : Fin 2 → (Link4D N → G) → ℝ) i) := by
    intro i _
    fin_cases i
    · exact hB
    · exact continuous_const
  have h := wCum3_const_mul_sum_right hs β N hF hH ρ Finset.univ ![B, fun _ ↦ k] hK
  rw [Fin.sum_univ_two] at h
  have h' : wCum3 s β N F H (fun U ↦ ρ * (B U + k)) =
      ρ * (wCum3 s β N F H B + wCum3 s β N F H (fun _ ↦ k)) := by
    rw [e]
    exact h
  rw [h', wCum3_const_right hs β N F H k, add_zero]

/-- For `A`, `B` of mean zero the third cumulant of the reflected pair with `A` is the third
    cumulant of `A ∘ θ`, `A` and `B`. -/
theorem reflCumulant3_self_eq_wCum3_of_mean_zero {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (A B : (Link4D N → G) → ℝ)
    (hA0 : ymExpect4D G s β N A = 0) (hB0 : ymExpect4D G s β N B = 0) :
    reflCumulant3 s β N A B A = wCum3 s β N (fun U ↦ A (reflLinkConfig0 U)) A B := by
  have R := fun F : (Link4D N → G) → ℝ ↦
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N F
  have e5 : ymExpect4D G s β N (fun U ↦ A (reflLinkConfig0 U)) = 0 := (R A).trans hA0
  have e1 : ymExpect4D G s β N
        (fun U ↦ A (reflLinkConfig0 U) * B (reflLinkConfig0 U) * A U) =
      ymExpect4D G s β N (fun U ↦ A (reflLinkConfig0 U) * A U * B U) := by
    refine Eq.trans (congrArg (ymExpect4D G s β N) (funext fun U ↦ ?_))
      (R (fun U ↦ A (reflLinkConfig0 U) * A U * B U))
    simp only [reflLinkConfig0_involutive]
    ring
  unfold reflCumulant3 wCum3
  rw [e1, e5, hA0, hB0]
  ring

/-! ## Section 4. The fourth cumulant of a reflected pair from the slope of its two-point
function -/

/-- For `A`, `B` of mean zero and a split of the action by `ρ (B + k)` with a remainder `P`,
    `c ≠ 0`, `ρ ≠ 0`: the third cumulant of the reflected pair with `A` is
    `(slope / c - wCum3 (A ∘ θ) A P) / (2 ρ)`, the slope that of the covariance of `A ∘ θ` and
    `A` in the coupling. -/
theorem reflCumulant3_self_eq_of_slope {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {A B P : (Link4D N → G) → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hP : Continuous P)
    (hA0 : ymExpect4D G s β N A = 0) (hB0 : ymExpect4D G s β N B = 0)
    {c ρ k : ℝ} (hc : c ≠ 0) (hρ : ρ ≠ 0)
    (hS : ActionSplit s c (fun U ↦ ρ * (B U + k)) P) {g' : ℝ}
    (hg : HasDerivAt (fun b : ℝ ↦ wCov s b N (fun U ↦ A (reflLinkConfig0 U)) A) g' β) :
    reflCumulant3 s β N A B A =
      (g' / c - wCum3 s β N (fun U ↦ A (reflLinkConfig0 U)) A P) / (2 * ρ) := by
  have hAθ : Continuous fun U : Link4D N → G ↦ A (reflLinkConfig0 U) :=
    hA.comp (Aperanton.WilsonTimeSymmetries4D.continuous_reflLinkConfig0 G)
  have hD : Continuous fun U : Link4D N → G ↦ ρ * (B U + k) :=
    continuous_const.mul (hB.add continuous_const)
  have h := (hasDerivAt_wCov_reflected_of_actionSplit hs hs_conj hs_inv β N hA hD hP hS).unique
    hg
  rw [wCum3_affine_right hs β N hAθ hA hB ρ k] at h
  rw [reflCumulant3_self_eq_wCum3_of_mean_zero hs_conj hs_inv β N A B hA0 hB0, ← h,
    mul_div_cancel_left₀ _ hc, add_sub_cancel_right,
    eq_div_iff (mul_ne_zero two_ne_zero hρ)]
  ring

/-- **The fourth cumulant of a reflected pair from the slope of its two-point function.** On a
    lattice of even time side, for continuous `A`, `B` of the upper half of mean zero, a split of
    the action by `ρ (B + k)` with a continuous remainder `P`, and the slope `g'` of the
    covariance of `A ∘ θ` and `A` in the coupling: if `⟨A, A⟩ > 0` and
    `(δ + ⟨A, A⟩ ⟨B, B⟩ + ⟨A, B⟩ ⟨B, A⟩) ⟨A, A⟩` is at most the square of
    `(g' / c - wCum3 (A ∘ θ) A P) / (2 ρ)`, then `δ ≤ reflCumulant4 A B`. -/
theorem reflCumulant4_ge_of_reflected_slope {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n)
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {A B P : (Link4D N → G) → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hP : Continuous P)
    (hAs : ReadsUpperHalf n A) (hBs : ReadsUpperHalf n B)
    (hA0 : ymExpect4D G s β N A = 0) (hB0 : ymExpect4D G s β N B = 0)
    {c ρ k : ℝ} (hc : c ≠ 0) (hρ : ρ ≠ 0)
    (hS : ActionSplit s c (fun U ↦ ρ * (B U + k)) P) {g' : ℝ}
    (hg : HasDerivAt (fun b : ℝ ↦ wCov s b N (fun U ↦ A (reflLinkConfig0 U)) A) g' β)
    (hApos : 0 < reflPairing s β N A A) {δ : ℝ}
    (h3 : (δ + reflPairing s β N A A * reflPairing s β N B B +
        reflPairing s β N A B * reflPairing s β N B A) * reflPairing s β N A A ≤
      ((g' / c - wCum3 s β N (fun U ↦ A (reflLinkConfig0 U)) A P) / (2 * ρ)) ^ 2) :
    δ ≤ reflCumulant4 s β N A B := by
  rw [← reflCumulant3_self_eq_of_slope hs hs_conj hs_inv β N hA hB hP hA0 hB0 hc hρ hS hg]
    at h3
  exact reflCumulant4_ge_of_three hN0 hn hs hs_conj hs_inv β hA hB hA hAs hBs hAs hApos h3

/-! ## Section 5. The split of the action by a profile, and the smeared cube field -/

/-- The sum of the cube field over the sites with the weights `p`. -/
def profileAction {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (s : G → ℝ) (p : Site4D N → ℝ) (U : Link4D N → G) : ℝ :=
  ∑ w : Site4D N, p w * plaqCubeCellField s w U

/-- The sum of the cube field with weights is continuous. -/
theorem continuous_profileAction {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (p : Site4D N → ℝ) :
    Continuous (profileAction (G := G) s p) :=
  continuous_finsetSum _ fun w _ ↦ continuous_const.mul (continuous_plaqCubeCellField hs w)

/-- The sum of the cube field with the weights `p` at the reflected configuration is the sum
    with the reflected weights. -/
theorem profileAction_reflected {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (p : Site4D N → ℝ) (U : Link4D N → G) :
    profileAction s p (reflLinkConfig0 U) = profileAction s (fun w ↦ p (cellRefl0 w)) U := by
  unfold profileAction
  rw [← Equiv.sum_comp cellRefl0Equiv]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  change p (cellRefl0 w) * plaqCubeCellField s (cellRefl0 w) (reflLinkConfig0 U) =
    p (cellRefl0 w) * plaqCubeCellField s w U
  rw [plaqCubeCellField_cellRefl0 s hs_conj hs_inv w (reflLinkConfig0 U),
    reflLinkConfig0_involutive]

/-- **The split of the action by a profile.** Where `s 1 ≠ 0`, for every weight `p` on the sites:
    the action is `6 s 1` times the sum of the cube field with the weights `p`, of the same sum
    at the reflected configuration and of the sum with the weights `1 - p w - p (reflected w)`. -/
theorem actionSplit_profile {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hs1 : s 1 ≠ 0) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (p : Site4D N → ℝ) :
    ActionSplit (N := N) s (6 * s 1) (profileAction s p)
      (profileAction s (fun w ↦ 1 - p w - p (cellRefl0 w))) := by
  intro U
  rw [plaqSum_eq_const_mul_sum_cube s hs1 U, profileAction_reflected hs_conj hs_inv p U]
  unfold profileAction
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  ring

/-- The smeared field of an affine image of the cube field is `Z` times the sum of the cube field
    with the cell integrals as weights, less a constant. -/
theorem smeared_aff_eq_profileAction {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a Z κ : ℝ) (s : G → ℝ)
    (f : SchwartzMap Spacetime4 ℂ) (U : Link4D N → G) :
    smeared N a (aff Z κ (plaqCubeCellField s)) f U =
      Z * profileAction s (cellCoeffR N a f) U -
        Z * κ * ∑ w : Site4D N, cellCoeffR N a f w := by
  unfold smeared aff profileAction
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  ring

/-- The smeared field of a continuous site field with one-point functions zero has mean zero. -/
theorem expect_smeared_eq_zero {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (hcont : ∀ x, Continuous (φ x))
    (hzero : ∀ x, ymExpect4D G s β N (φ x) = 0) (f : SchwartzMap Spacetime4 ℂ) :
    ymExpect4D G s β N (smeared N a φ f) = 0 := by
  have h : (smeared N a φ f) =
      fun U ↦ ∑ σ ∈ (Finset.univ : Finset (Site4D N)), cellCoeffR N a f σ * φ σ U := rfl
  rw [h, Aperanton.Peristrophe.ymExpect4D_sum hs β Finset.univ
    (fun σ U ↦ cellCoeffR N a f σ * φ σ U) (fun σ _ ↦ continuous_const.mul (hcont σ))]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  exact (Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (cellCoeffR N a f σ)
    (φ σ)).trans (by rw [hzero σ, mul_zero])

/-- The profile of a symbol on a lattice of spacing `a`: its cell integrals over `a⁴`. -/
def symbolProfile (N : Fin 4 → ℕ) (a : ℝ) (x : Sym) (w : Site4D N) : ℝ :=
  a⁻¹ ^ 4 * cellCoeffR N a x.1 w

/-- The weights of the rest of the action beside a symbol and its reflection. -/
def restProfile (N : Fin 4 → ℕ) (a : ℝ) (x : Sym) (w : Site4D N) : ℝ :=
  1 - symbolProfile N a x w - symbolProfile N a x (cellRefl0 w)

/-- The sum of the cube field with the profile of a symbol is `a⁻⁴` times the sum with its cell
    integrals. -/
theorem profileAction_symbolProfile {G : Type*} [Group G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (a : ℝ) (x : Sym) (U : Link4D N → G) :
    profileAction s (symbolProfile N a x) U =
      a⁻¹ ^ 4 * profileAction s (cellCoeffR N a x.1) U := by
  unfold profileAction
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  unfold symbolProfile
  ring

/-- At the scale `Z = c_R⁻¹ a⁻⁴`, the sum of the cube field with the profile of a symbol is `c_R`
    times (the smeared field of the affine image of the cube field, plus a constant). -/
theorem profileAction_symbolProfile_eq_smeared {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a κ : ℝ) {c_R : ℝ} (hcR : c_R ≠ 0) (s : G → ℝ)
    (x : Sym) (U : Link4D N → G) :
    profileAction s (symbolProfile N a x) U =
      c_R * (smeared N a (aff (c_R⁻¹ * a⁻¹ ^ 4) κ (plaqCubeCellField s)) x.1 U +
        c_R⁻¹ * a⁻¹ ^ 4 * κ * ∑ w : Site4D N, cellCoeffR N a x.1 w) := by
  rw [profileAction_symbolProfile, smeared_aff_eq_profileAction]
  have h1 : c_R * (c_R⁻¹ * a⁻¹ ^ 4) = a⁻¹ ^ 4 := by
    rw [← mul_assoc, mul_inv_cancel₀ hcR, one_mul]
  linear_combination (-(profileAction s (cellCoeffR N a x.1) U)) * h1

/-! ## Section 6. At a rung of the two-loop schedule -/

/-- The smeared rescaled cube field of a symbol at a rung is continuous, reads the upper half of
    the torus of the rung and has mean zero, when the symbol is supported in `t₀ ≤ v₀`,
    `|v| ≤ R` with `a ≤ t₀` and `R + a < n a` at the rung. -/
theorem rungSmeared_facts {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (m : ℕ)
    (x : Sym) {R t₀ : ℝ} (hR : 0 < R)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hlow : twoLoopSpacing ℓ_conf M₁ m ≤ t₀)
    (hhigh : R + twoLoopSpacing ℓ_conf M₁ m <
      ((2 ^ K m * dyadicConfBase M₁ m : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m) :
    Continuous (rungSmeared F ℓ_conf M₁ K β_sc m x) ∧
      ReadsUpperHalf (2 ^ K m * dyadicConfBase M₁ m) (rungSmeared F ℓ_conf M₁ K β_sc m x) ∧
      ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (rungSmeared F ℓ_conf M₁ K β_sc m x) = 0 := by
  have hM₀ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have ha : 0 < twoLoopSpacing ℓ_conf M₁ m := (twoLoopSpacing_properties hℓ hM₀).1 m
  have hcont : ∀ y, Continuous (faithfulRescaledCubeField F
      (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
      (cube4 (twoLoopTorusSide M₁ K m)) y) :=
    fun y ↦ continuous_faithfulRescaledCubeField F _ _ _ y
  have hN0 : cube4 (twoLoopTorusSide M₁ K m) 0 = 2 * (2 ^ K m * dyadicConfBase M₁ m) := rfl
  have hlow' : ((1 : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ t₀ := by
    rw [Nat.cast_one, one_mul]
    exact hlow
  have hhigh' : R + ((1 : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m <
      ((2 ^ K m * dyadicConfBase M₁ m : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m := by
    rw [Nat.cast_one, one_mul]
    exact hhigh
  refine ⟨continuous_smeared _ _ _ hcont x.1, ?_, ?_⟩
  · exact readsUpperHalf_smeared hN0 ha _ 1
      (fun y U V h ↦ faithfulRescaledCubeField_local F _ _ _ y U V h) hR hbdd hpos hlow' hhigh'
  · exact expect_smeared_eq_zero (continuous_charPlaq G F.rep) (β_sc m) _ _ _ hcont
      (fun y ↦ ymExpect4D_faithfulRescaledCubeField_eq_zero F _ _ _ y) x.1

/-- **At a rung, the three-point floor is the fourth cumulant.** For `δ > 0` and two symbols
    supported at positive time, the three-point floor of the reflected pair at the rung `m` with
    the constant `δ` holds if and only if `δ ≤ reflCumulant4` of the two smeared rescaled cube
    fields of the rung. -/
theorem reflectedThreePointFloorAt_iff_le_reflCumulant4 {G : Type*} [Group G]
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
    {δ : ℝ} (hδ : 0 < δ) :
    ReflectedThreePointFloorAt F ℓ_conf M₁ K β_sc x₀ x₁ δ m ↔
      δ ≤ reflCumulant4 F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (rungSmeared F ℓ_conf M₁ K β_sc m x₀) (rungSmeared F ℓ_conf M₁ K β_sc m x₁) := by
  have hM₀ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  obtain ⟨hA, hAs, -⟩ :=
    rungSmeared_facts F hℓ M₁ K β_sc m x₀ hR hbdd₀ hpos₀ hlow hhigh
  obtain ⟨hB, hBs, -⟩ :=
    rungSmeared_facts F hℓ M₁ K β_sc m x₁ hR hbdd₁ hpos₁ hlow hhigh
  have hN0 : cube4 (twoLoopTorusSide M₁ K m) 0 = 2 * (2 ^ K m * dyadicConfBase M₁ m) := rfl
  have hn : 0 < 2 ^ K m * dyadicConfBase M₁ m :=
    Nat.mul_pos (Nat.two_pow_pos (K m)) (dyadicConfBase_pos hM₀ m)
  unfold ReflectedThreePointFloorAt
  exact exists_third_function_iff_le_reflCumulant4 hN0 hn (continuous_charPlaq G F.rep)
    (fun g u ↦ charPlaq_conj G F.rep g u) (fun u ↦ charPlaq_inv G F.rep u) (β_sc m)
    hA hB hAs hBs hδ

/-- **At a rung, the three-point floor from the slope of the reflected two-point function.**
    For two symbols supported at positive time, with `A`, `B` their smeared rescaled cube fields
    at the rung `m`, `g'` the slope at the coupling of the rung of the covariance of `A ∘ θ` and
    `A` on the lattice of the rung, and `P` the sum of the cube field with the weights
    `restProfile` of the second symbol: if `⟨A, A⟩ > 0` and
    `(δ + ⟨A, A⟩ ⟨B, B⟩ + ⟨A, B⟩ ⟨B, A⟩) ⟨A, A⟩` is at most the square of
    `(g' / (6 s 1) - wCum3 (A ∘ θ) A P) / (2 c_R)`, then the three-point floor of the reflected
    pair holds at the rung with the constant `δ`. -/
theorem reflectedThreePointFloorAt_of_reflected_slope {G : Type*} [Group G]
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
      (fun b : ℝ ↦ wCov F.wilsonPlaq b (cube4 (twoLoopTorusSide M₁ K m))
        (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x₀ (reflLinkConfig0 U))
        (rungSmeared F ℓ_conf M₁ K β_sc m x₀)) g' (β_sc m))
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
      ((g' / (6 * F.wilsonPlaq 1) -
          wCum3 F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x₀ (reflLinkConfig0 U))
            (rungSmeared F ℓ_conf M₁ K β_sc m x₀)
            (profileAction F.wilsonPlaq
              (restProfile (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m) x₁))) / (2 * F.c_R)) ^ 2) :
    ReflectedThreePointFloorAt F ℓ_conf M₁ K β_sc x₀ x₁ δ m := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hs_conj : ∀ g u : G, F.wilsonPlaq (g * u * g⁻¹) = F.wilsonPlaq u :=
    fun g u ↦ charPlaq_conj G F.rep g u
  have hs_inv : ∀ u : G, F.wilsonPlaq u⁻¹ = F.wilsonPlaq u := fun u ↦ charPlaq_inv G F.rep u
  obtain ⟨hA, hAs, hA0⟩ :=
    rungSmeared_facts F hℓ M₁ K β_sc m x₀ hR hbdd₀ hpos₀ hlow hhigh
  obtain ⟨hB, -, hB0⟩ :=
    rungSmeared_facts F hℓ M₁ K β_sc m x₁ hR hbdd₁ hpos₁ hlow hhigh
  have hcR : F.c_R ≠ 0 := F.hc_R_pos.ne'
  have hs1 : F.wilsonPlaq 1 ≠ 0 := by
    have h1 : F.wilsonPlaq 1 = (d : ℝ) :=
      Aperanton.CarrierSmallBallRate4D.charPlaq_one_dim F.rep
    have hd : (0 : ℝ) < (d : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) F.two_le_dim
    rw [h1]
    exact hd.ne'
  have hsplit := actionSplit_profile hs_conj hs_inv hs1
    (symbolProfile (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) x₁)
  have hDeq := fun U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
    profileAction_symbolProfile_eq_smeared (cube4 (twoLoopTorusSide M₁ K m))
      (twoLoopSpacing ℓ_conf M₁ m)
      (fieldMean F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (plaqCubeCellField F.wilsonPlaq)) hcR F.wilsonPlaq x₁ U
  have hS : ActionSplit F.wilsonPlaq (6 * F.wilsonPlaq 1)
      (fun U ↦ F.c_R * (rungSmeared F ℓ_conf M₁ K β_sc m x₁ U +
        F.c_R⁻¹ * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 4 *
          fieldMean F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (plaqCubeCellField F.wilsonPlaq) *
          ∑ w : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
            cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) x₁.1 w))
      (profileAction F.wilsonPlaq
        (restProfile (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) x₁)) := by
    intro U
    have h := hsplit U
    rw [hDeq U, hDeq (reflLinkConfig0 U)] at h
    exact h
  have h3' := h3
  rw [← reflCumulant3_self_eq_of_slope hs hs_conj hs_inv (β_sc m) _ hA hB
    (continuous_profileAction hs _) hA0 hB0 (mul_ne_zero (by norm_num) hs1) hcR hS hg] at h3'
  exact ⟨rungSmeared F ℓ_conf M₁ K β_sc m x₀, hA, hAs, hApos, h3'⟩

end

end Aperanton.ThreePointFloorOfAReflectedPairFromTheSlopeOfItsTwoPointFunctionInTheCoupling4D
