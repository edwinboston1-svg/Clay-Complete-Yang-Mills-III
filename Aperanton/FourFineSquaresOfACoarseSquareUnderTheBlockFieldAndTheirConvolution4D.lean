/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvatureOfTheReadTiltAtTiltZeroAndTwoFineSquaresUnderTheBlockField4D
import Aperanton.BondMoveDecimation4D

/-!
# The four fine squares of a coarse square under a function of the block field

Namespace `Aperanton.FourFineSquaresOfACoarseSquareUnderTheBlockFieldAndTheirConvolution4D`.

One fine square, and two different fine squares, are not correlated with the block field of
the path block map (`integral_hol_mul_comp_pathBlockConf`,
`integral_hol_mul_hol_mul_comp_pathBlockConf`). The four fine squares of one coarse square are:
the coarse square is a product of four conjugates of them (`pathLoop_eq`). This file computes
their joint law under a function of the block field.

* `integral_two_fn`: for a class function `g` and any `f`,
  `∫ f (A (c k) B) g (C (c k)⁻¹) dc = (g ⋆ f)(A C B)`, `⋆` the convolution `hconv` of the
  normalised Haar measure: the integral over one link shared by two squares.
* `integral_four_hol_mul_comp_pathBlockConf`: on a fine box of the doubled sides, for four
  continuous class functions `f₀₀`, `f₁₀`, `f₀₁`, `f₁₁`, a continuous `F` of the coarse
  configurations, a coarse site `X` and a plane `a < b`: with the four fine squares of that
  plane at the doubled site `d` of `X`, at `d + e_a`, at `d + e_b` and at `d + e_a + e_b`,

  `∫ f₀₀ (U_d) f₁₀ (U_{d + e_a}) f₀₁ (U_{d + e_b}) f₁₁ (U_{d + e_a + e_b}) F (B U) dU
      = ∫ ((f₁₀ ⋆ f₀₀) ⋆ (f₁₁ ⋆ f₀₁)) (V_X) F (V) dV`,

  `V_X` the coarse square of the plane `(a, b)` at `X`. Three of the four links at the centre
  of the coarse square are averaged in turn; each lies in exactly two of the four squares and
  is not read by the path block map.
* `integral_exp_four_hol_mul_comp_pathBlockConf`: for a continuous class function `s` and a
  real `τ`, the weight `exp (τ s)` on the four squares gives the fourfold convolution of that
  weight at the coarse square.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.FourFineSquaresOfACoarseSquareUnderTheBlockFieldAndTheirConvolution4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.UnboundedCold Aperanton.SwapDefectEnlargement
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung Aperanton.WilsonTimeSymmetries4D
open Aperanton.GapAlongTheLastColdCouplingsFromTwoBoundsOfTheCoarseWeightsAtAColderCoupling4D
open Aperanton.StepOfTheComparisonFromSliceTermsWithTheFirstOrderPartPaid4D
open Aperanton.WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.StepFromExponentialMeansOnBothBoxesAndTheShiftOfTheMeanAlongTheTilt4D
open Aperanton.RelativeRateOfTheShiftOfTheMeanAlongTheTiltOfTwoEnergies4D
open Aperanton.StepAlongTheTiltFromTheCoarseWeightReadOnTheFineBoxToTheFineWeight4D
open Aperanton.ColdSideOfEveryStageOfTheWalkAlongAScheduleAndTheStepAskedAtOneBoxAtEachStage4D
open Aperanton.FineSquaresUnderTheBlockFieldAndTheSlopeOfTheReadTiltAtTiltZero4D
open Aperanton.CurvatureOfTheReadTiltAskedOnlyAtTheColdTilts4D
open Aperanton.CurvatureOfTheReadTiltAtTiltZeroAndTwoFineSquaresUnderTheBlockField4D
open Aperanton.SquaresOfThePathBlockMapAndTheCutOffPartOfTheBlockedLattice4D
  (dblSite4D_shift_shift val_dblSite4D shiftSite4D_apply_of_ne)
open Aperanton.BondMoveDecimation4D (hconv continuous_hconv hconv_conj)
open Aperanton.Psychrotes (linkMul)
open Aperanton.OneStep4D (NoFeel integral_mul_noFeel)

noncomputable section

/-! ## Part 1. One link shared by two squares -/

section Link

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [SecondCountableTopology G] in
/-- **The integral over one link shared by two squares, for two functions.** For a class
    function `g`, any `f` and group elements `A`, `B`, `C`, `k`:
    `∫ f (A (c k) B) g (C (c k)⁻¹) dc = (g ⋆ f)(A C B)`. -/
theorem integral_two_fn {f g : G → ℝ} (hg : ∀ a u : G, g (a * u * a⁻¹) = g u) (A B C k : G) :
    ∫ c : G, f (A * (c * k) * B) * g (C * (c * k)⁻¹) ∂(probHaar G) =
      hconv G g f (A * C * B) := by
  unfold hconv
  calc ∫ c : G, f (A * (c * k) * B) * g (C * (c * k)⁻¹) ∂(probHaar G)
      = ∫ u : G, f (A * u * B) * g (C * u⁻¹) ∂(probHaar G) :=
        integral_mul_right_eq_self (μ := probHaar G)
          (fun u : G ↦ f (A * u * B) * g (C * u⁻¹)) k
    _ = ∫ u : G, (fun v : G ↦ f (A * v * B) * g (C * v⁻¹)) (A⁻¹ * u) ∂(probHaar G) :=
        (integral_mul_left_eq_self (μ := probHaar G)
          (fun v : G ↦ f (A * v * B) * g (C * v⁻¹)) A⁻¹).symm
    _ = ∫ u : G, (fun v : G ↦ f (A * (A⁻¹ * v) * B) * g (C * (A⁻¹ * v)⁻¹)) (u * B⁻¹)
          ∂(probHaar G) :=
        (integral_mul_right_eq_self (μ := probHaar G)
          (fun v : G ↦ f (A * (A⁻¹ * v) * B) * g (C * (A⁻¹ * v)⁻¹)) B⁻¹).symm
    _ = ∫ y : G, g (A * C * B * y⁻¹) * f y ∂(probHaar G) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        have e1 : A * (A⁻¹ * (y * B⁻¹)) * B = y := by group
        have e2 : C * (A⁻¹ * (y * B⁻¹))⁻¹ = A⁻¹ * (A * C * B * y⁻¹) * A⁻¹⁻¹ := by group
        rw [e1, e2, hg, mul_comm]

end Link

/-! ## Part 2. Four squares on twelve links -/

section Core

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]

/-- The statement for four squares written on twelve links as the four squares of a loop of
    side two, where three of the four inner links are not read by the path block map and each
    differs from the other links. -/
private lemma four_core [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {f₀₀ f₁₀ f₀₁ f₁₁ : G → ℝ} (h₀₀ : Continuous f₀₀) (h₁₀ : Continuous f₁₀)
    (h₀₁ : Continuous f₀₁) (h₁₁ : Continuous f₁₁)
    (c₀₀ : ∀ g u : G, f₀₀ (g * u * g⁻¹) = f₀₀ u) (c₁₀ : ∀ g u : G, f₁₀ (g * u * g⁻¹) = f₁₀ u)
    (c₀₁ : ∀ g u : G, f₀₁ (g * u * g⁻¹) = f₀₁ u) (c₁₁ : ∀ g u : G, f₁₁ (g * u * g⁻¹) = f₁₁ u)
    {F : (Link4D Nc → G) → ℝ} (hF : Continuous F)
    (p₀₀ p₁₀ p₀₁ p₁₁ : Plaquette4D Nf) (P : Plaquette4D Nc)
    (a1 a2 b1 b2 c1 c2 d1 d2 ma1 ma2 mb1 mb2 : Link4D Nf)
    (H00 : ∀ U : Link4D Nf → G,
      plaquetteHolonomy4D U p₀₀ = U a1 * U mb1 * (U ma1)⁻¹ * (U d1)⁻¹)
    (H10 : ∀ U : Link4D Nf → G,
      plaquetteHolonomy4D U p₁₀ = U a2 * U b1 * (U ma2)⁻¹ * (U mb1)⁻¹)
    (H01 : ∀ U : Link4D Nf → G,
      plaquetteHolonomy4D U p₀₁ = U ma1 * U mb2 * (U c1)⁻¹ * (U d2)⁻¹)
    (H11 : ∀ U : Link4D Nf → G,
      plaquetteHolonomy4D U p₁₁ = U ma2 * U b2 * (U c2)⁻¹ * (U mb2)⁻¹)
    (HW : ∀ U : Link4D Nf → G, plaquetteHolonomy4D (pathBlockConf G (Nc := Nc) U) P =
      U a1 * U a2 * (U b1 * U b2) * (U c1 * U c2)⁻¹ * (U d1 * U d2)⁻¹)
    (nA : a1 ≠ mb1 ∧ a2 ≠ mb1 ∧ b1 ≠ mb1 ∧ b2 ≠ mb1 ∧ c1 ≠ mb1 ∧ c2 ≠ mb1 ∧ d1 ≠ mb1 ∧
      d2 ≠ mb1 ∧ ma1 ≠ mb1 ∧ ma2 ≠ mb1 ∧ mb2 ≠ mb1)
    (nB : a1 ≠ mb2 ∧ a2 ≠ mb2 ∧ b1 ≠ mb2 ∧ b2 ≠ mb2 ∧ c1 ≠ mb2 ∧ c2 ≠ mb2 ∧ d1 ≠ mb2 ∧
      d2 ≠ mb2 ∧ ma1 ≠ mb2 ∧ ma2 ≠ mb2)
    (nC : a1 ≠ ma1 ∧ a2 ≠ ma1 ∧ b1 ≠ ma1 ∧ b2 ≠ ma1 ∧ c1 ≠ ma1 ∧ c2 ≠ ma1 ∧ d1 ≠ ma1 ∧
      d2 ≠ ma1 ∧ ma2 ≠ ma1)
    (uA : ∀ (c : G) (U : Link4D Nf → G),
      pathBlockConf G (Nc := Nc) (linkMul mb1 c U) = pathBlockConf G (Nc := Nc) U)
    (uB : ∀ (c : G) (U : Link4D Nf → G),
      pathBlockConf G (Nc := Nc) (linkMul mb2 c U) = pathBlockConf G (Nc := Nc) U)
    (uC : ∀ (c : G) (U : Link4D Nf → G),
      pathBlockConf G (Nc := Nc) (linkMul ma1 c U) = pathBlockConf G (Nc := Nc) U) :
    ∫ U : Link4D Nf → G,
        f₀₀ (plaquetteHolonomy4D U p₀₀) * f₁₀ (plaquetteHolonomy4D U p₁₀) *
          (f₀₁ (plaquetteHolonomy4D U p₀₁) * f₁₁ (plaquetteHolonomy4D U p₁₁) *
            F (pathBlockConf G (Nc := Nc) U)) ∂(linkHaar4D G Nf) =
      ∫ V : Link4D Nc → G,
        hconv G (hconv G f₁₀ f₀₀) (hconv G f₁₁ f₀₁) (plaquetteHolonomy4D V P) * F V
          ∂(linkHaar4D G Nc) := by
  obtain ⟨A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11⟩ := nA
  obtain ⟨B1, B2, B3, B4, B5, B6, B7, B8, B9, B10⟩ := nB
  obtain ⟨C1, C2, C3, C4, C5, C6, C7, C8, C9⟩ := nC
  have hgb : Continuous (hconv G f₁₀ f₀₀) := continuous_hconv G h₁₀ h₀₀
  have hgt : Continuous (hconv G f₁₁ f₀₁) := continuous_hconv G h₁₁ h₀₁
  have hcb : ∀ g u : G, hconv G f₁₀ f₀₀ (g * u * g⁻¹) = hconv G f₁₀ f₀₀ u :=
    hconv_conj G c₁₀ c₀₀
  have hct : ∀ g u : G, hconv G f₁₁ f₀₁ (g * u * g⁻¹) = hconv G f₁₁ f₀₁ u :=
    hconv_conj G c₁₁ c₀₁
  have hΦ : Continuous (hconv G (hconv G f₁₀ f₀₀) (hconv G f₁₁ f₀₁)) :=
    continuous_hconv G hgb hgt
  have hΦc : ∀ g u : G, hconv G (hconv G f₁₀ f₀₀) (hconv G f₁₁ f₀₁) (g * u * g⁻¹) =
      hconv G (hconv G f₁₀ f₀₀) (hconv G f₁₁ f₀₁) u := hconv_conj G hcb hct
  have hB : Continuous (pathBlockConf G (Nf := Nf) (Nc := Nc)) := continuous_pathBlockConf G
  have hev : ∀ ℓ : Link4D Nf, Continuous (fun U : Link4D Nf → G ↦ U ℓ) :=
    fun ℓ ↦ continuous_apply ℓ
  have hRb : Continuous (fun U : Link4D Nf → G ↦
      U a1 * (U a2 * U b1 * (U ma2)⁻¹) * ((U ma1)⁻¹ * (U d1)⁻¹)) :=
    ((hev a1).mul (((hev a2).mul (hev b1)).mul (hev ma2).inv)).mul
      ((hev ma1).inv.mul (hev d1).inv)
  have hRt : Continuous (fun U : Link4D Nf → G ↦
      U ma1 * (U ma2 * U b2 * (U c2)⁻¹) * ((U c1)⁻¹ * (U d2)⁻¹)) :=
    ((hev ma1).mul (((hev ma2).mul (hev b2)).mul (hev c2).inv)).mul
      ((hev c1).inv.mul (hev d2).inv)
  -- the first inner link, shared by the squares `p₀₀` and `p₁₀`
  have hΨA : Continuous (fun U : Link4D Nf → G ↦
      f₀₀ (plaquetteHolonomy4D U p₀₀) * f₁₀ (plaquetteHolonomy4D U p₁₀)) :=
    (h₀₀.comp (continuous_plaquetteHolonomy4D G p₀₀)).mul
      (h₁₀.comp (continuous_plaquetteHolonomy4D G p₁₀))
  have hWA : Continuous (fun U : Link4D Nf → G ↦
      f₀₁ (plaquetteHolonomy4D U p₀₁) * f₁₁ (plaquetteHolonomy4D U p₁₁) *
        F (pathBlockConf G (Nc := Nc) U)) :=
    ((h₀₁.comp (continuous_plaquetteHolonomy4D G p₀₁)).mul
      (h₁₁.comp (continuous_plaquetteHolonomy4D G p₁₁))).mul (hF.comp hB)
  have hWAn : NoFeel mb1 (fun U : Link4D Nf → G ↦
      f₀₁ (plaquetteHolonomy4D U p₀₁) * f₁₁ (plaquetteHolonomy4D U p₁₁) *
        F (pathBlockConf G (Nc := Nc) U)) := fun c U ↦ by
    simp only [H01, H11, uA c U, linkMul, A9, A11, A5, A8, A10, A4, A6, ↓reduceIte]
  have eA : ∀ U : Link4D Nf → G,
      ∫ c : G, f₀₀ (plaquetteHolonomy4D (linkMul mb1 c U) p₀₀) *
          f₁₀ (plaquetteHolonomy4D (linkMul mb1 c U) p₁₀) ∂(probHaar G) =
        hconv G f₁₀ f₀₀ (U a1 * (U a2 * U b1 * (U ma2)⁻¹) * ((U ma1)⁻¹ * (U d1)⁻¹)) :=
    fun U ↦ by
      have e : ∀ c : G, f₀₀ (plaquetteHolonomy4D (linkMul mb1 c U) p₀₀) *
            f₁₀ (plaquetteHolonomy4D (linkMul mb1 c U) p₁₀) =
          f₀₀ (U a1 * (c * U mb1) * ((U ma1)⁻¹ * (U d1)⁻¹)) *
            f₁₀ (U a2 * U b1 * (U ma2)⁻¹ * (c * U mb1)⁻¹) := fun c ↦ by
        simp only [H00, H10, linkMul, A1, A9, A7, A2, A3, A10, ↓reduceIte]
        rw [mul_assoc (U a1 * (c * U mb1))]
      exact (integral_congr_ae (Filter.Eventually.of_forall e)).trans
        (integral_two_fn (f := f₀₀) (g := f₁₀) c₁₀ (U a1) ((U ma1)⁻¹ * (U d1)⁻¹)
          (U a2 * U b1 * (U ma2)⁻¹) (U mb1))
  have sA : ∀ U : Link4D Nf → G,
      (∫ c : G, f₀₀ (plaquetteHolonomy4D (linkMul mb1 c U) p₀₀) *
          f₁₀ (plaquetteHolonomy4D (linkMul mb1 c U) p₁₀) ∂(probHaar G)) *
        (f₀₁ (plaquetteHolonomy4D U p₀₁) * f₁₁ (plaquetteHolonomy4D U p₁₁) *
          F (pathBlockConf G (Nc := Nc) U)) =
      f₀₁ (plaquetteHolonomy4D U p₀₁) * f₁₁ (plaquetteHolonomy4D U p₁₁) *
        (hconv G f₁₀ f₀₀ (U a1 * (U a2 * U b1 * (U ma2)⁻¹) * ((U ma1)⁻¹ * (U d1)⁻¹)) *
          F (pathBlockConf G (Nc := Nc) U)) := fun U ↦ by
    rw [eA U]
    ring
  -- the second inner link, shared by the squares `p₀₁` and `p₁₁`
  have hΨB : Continuous (fun U : Link4D Nf → G ↦
      f₀₁ (plaquetteHolonomy4D U p₀₁) * f₁₁ (plaquetteHolonomy4D U p₁₁)) :=
    (h₀₁.comp (continuous_plaquetteHolonomy4D G p₀₁)).mul
      (h₁₁.comp (continuous_plaquetteHolonomy4D G p₁₁))
  have hWB : Continuous (fun U : Link4D Nf → G ↦
      hconv G f₁₀ f₀₀ (U a1 * (U a2 * U b1 * (U ma2)⁻¹) * ((U ma1)⁻¹ * (U d1)⁻¹)) *
        F (pathBlockConf G (Nc := Nc) U)) := (hgb.comp hRb).mul (hF.comp hB)
  have hWBn : NoFeel mb2 (fun U : Link4D Nf → G ↦
      hconv G f₁₀ f₀₀ (U a1 * (U a2 * U b1 * (U ma2)⁻¹) * ((U ma1)⁻¹ * (U d1)⁻¹)) *
        F (pathBlockConf G (Nc := Nc) U)) := fun c U ↦ by
    simp only [uB c U, linkMul, B1, B2, B3, B10, B9, B7, ↓reduceIte]
  have eB : ∀ U : Link4D Nf → G,
      ∫ c : G, f₀₁ (plaquetteHolonomy4D (linkMul mb2 c U) p₀₁) *
          f₁₁ (plaquetteHolonomy4D (linkMul mb2 c U) p₁₁) ∂(probHaar G) =
        hconv G f₁₁ f₀₁ (U ma1 * (U ma2 * U b2 * (U c2)⁻¹) * ((U c1)⁻¹ * (U d2)⁻¹)) :=
    fun U ↦ by
      have e : ∀ c : G, f₀₁ (plaquetteHolonomy4D (linkMul mb2 c U) p₀₁) *
            f₁₁ (plaquetteHolonomy4D (linkMul mb2 c U) p₁₁) =
          f₀₁ (U ma1 * (c * U mb2) * ((U c1)⁻¹ * (U d2)⁻¹)) *
            f₁₁ (U ma2 * U b2 * (U c2)⁻¹ * (c * U mb2)⁻¹) := fun c ↦ by
        simp only [H01, H11, linkMul, B9, B5, B8, B10, B4, B6, ↓reduceIte]
        rw [mul_assoc (U ma1 * (c * U mb2))]
      exact (integral_congr_ae (Filter.Eventually.of_forall e)).trans
        (integral_two_fn (f := f₀₁) (g := f₁₁) c₁₁ (U ma1) ((U c1)⁻¹ * (U d2)⁻¹)
          (U ma2 * U b2 * (U c2)⁻¹) (U mb2))
  have sB : ∀ U : Link4D Nf → G,
      (∫ c : G, f₀₁ (plaquetteHolonomy4D (linkMul mb2 c U) p₀₁) *
          f₁₁ (plaquetteHolonomy4D (linkMul mb2 c U) p₁₁) ∂(probHaar G)) *
        (hconv G f₁₀ f₀₀ (U a1 * (U a2 * U b1 * (U ma2)⁻¹) * ((U ma1)⁻¹ * (U d1)⁻¹)) *
          F (pathBlockConf G (Nc := Nc) U)) =
      hconv G f₁₁ f₀₁ (U ma1 * (U ma2 * U b2 * (U c2)⁻¹) * ((U c1)⁻¹ * (U d2)⁻¹)) *
          hconv G f₁₀ f₀₀ (U a1 * (U a2 * U b1 * (U ma2)⁻¹) * ((U ma1)⁻¹ * (U d1)⁻¹)) *
        F (pathBlockConf G (Nc := Nc) U) := fun U ↦ by
    rw [eB U]
    ring
  -- the third inner link, shared by the two rectangles
  have hΨC : Continuous (fun U : Link4D Nf → G ↦
      hconv G f₁₁ f₀₁ (U ma1 * (U ma2 * U b2 * (U c2)⁻¹) * ((U c1)⁻¹ * (U d2)⁻¹)) *
        hconv G f₁₀ f₀₀ (U a1 * (U a2 * U b1 * (U ma2)⁻¹) * ((U ma1)⁻¹ * (U d1)⁻¹))) :=
    (hgt.comp hRt).mul (hgb.comp hRb)
  have hWC : Continuous (fun U : Link4D Nf → G ↦ F (pathBlockConf G (Nc := Nc) U)) :=
    hF.comp hB
  have hWCn : NoFeel ma1 (fun U : Link4D Nf → G ↦ F (pathBlockConf G (Nc := Nc) U)) :=
    fun c U ↦ by
      simp only [uC c U]
  have eC : ∀ U : Link4D Nf → G,
      ∫ c : G,
          hconv G f₁₁ f₀₁ (linkMul ma1 c U ma1 *
              (linkMul ma1 c U ma2 * linkMul ma1 c U b2 * (linkMul ma1 c U c2)⁻¹) *
              ((linkMul ma1 c U c1)⁻¹ * (linkMul ma1 c U d2)⁻¹)) *
            hconv G f₁₀ f₀₀ (linkMul ma1 c U a1 *
              (linkMul ma1 c U a2 * linkMul ma1 c U b1 * (linkMul ma1 c U ma2)⁻¹) *
              ((linkMul ma1 c U ma1)⁻¹ * (linkMul ma1 c U d1)⁻¹)) ∂(probHaar G) =
        hconv G (hconv G f₁₀ f₀₀) (hconv G f₁₁ f₀₁)
          (plaquetteHolonomy4D (pathBlockConf G (Nc := Nc) U) P) := fun U ↦ by
    have e : ∀ c : G,
        hconv G f₁₁ f₀₁ (linkMul ma1 c U ma1 *
              (linkMul ma1 c U ma2 * linkMul ma1 c U b2 * (linkMul ma1 c U c2)⁻¹) *
              ((linkMul ma1 c U c1)⁻¹ * (linkMul ma1 c U d2)⁻¹)) *
            hconv G f₁₀ f₀₀ (linkMul ma1 c U a1 *
              (linkMul ma1 c U a2 * linkMul ma1 c U b1 * (linkMul ma1 c U ma2)⁻¹) *
              ((linkMul ma1 c U ma1)⁻¹ * (linkMul ma1 c U d1)⁻¹)) =
          hconv G f₁₁ f₀₁ (1 * (c * U ma1) *
              ((U ma2 * U b2 * (U c2)⁻¹) * ((U c1)⁻¹ * (U d2)⁻¹))) *
            hconv G f₁₀ f₀₀ ((U d1)⁻¹ * (U a1 * (U a2 * U b1 * (U ma2)⁻¹)) *
              (c * U ma1)⁻¹) := fun c ↦ by
      simp only [linkMul, C9, C4, C6, C5, C8, C1, C2, C3, C7, ↓reduceIte]
      have t1 : c * U ma1 * (U ma2 * U b2 * (U c2)⁻¹) * ((U c1)⁻¹ * (U d2)⁻¹) =
          1 * (c * U ma1) * ((U ma2 * U b2 * (U c2)⁻¹) * ((U c1)⁻¹ * (U d2)⁻¹)) := by group
      have t2 : hconv G f₁₀ f₀₀ (U a1 * (U a2 * U b1 * (U ma2)⁻¹) *
            ((c * U ma1)⁻¹ * (U d1)⁻¹)) =
          hconv G f₁₀ f₀₀ ((U d1)⁻¹ * (U a1 * (U a2 * U b1 * (U ma2)⁻¹)) *
            (c * U ma1)⁻¹) := by
        rw [← hcb (U d1)⁻¹ (U a1 * (U a2 * U b1 * (U ma2)⁻¹) * ((c * U ma1)⁻¹ * (U d1)⁻¹))]
        congr 1
        group
      rw [t1, t2]
    have hint := integral_two_fn (f := hconv G f₁₁ f₀₁) (g := hconv G f₁₀ f₀₀) hcb (1 : G)
      ((U ma2 * U b2 * (U c2)⁻¹) * ((U c1)⁻¹ * (U d2)⁻¹))
      ((U d1)⁻¹ * (U a1 * (U a2 * U b1 * (U ma2)⁻¹))) (U ma1)
    have hfin : hconv G (hconv G f₁₀ f₀₀) (hconv G f₁₁ f₀₁)
          (1 * ((U d1)⁻¹ * (U a1 * (U a2 * U b1 * (U ma2)⁻¹))) *
            ((U ma2 * U b2 * (U c2)⁻¹) * ((U c1)⁻¹ * (U d2)⁻¹))) =
        hconv G (hconv G f₁₀ f₀₀) (hconv G f₁₁ f₀₁)
          (plaquetteHolonomy4D (pathBlockConf G (Nc := Nc) U) P) := by
      rw [HW U, ← hΦc (U d1)⁻¹
        (U a1 * U a2 * (U b1 * U b2) * (U c1 * U c2)⁻¹ * (U d1 * U d2)⁻¹)]
      congr 1
      group
    exact ((integral_congr_ae (Filter.Eventually.of_forall e)).trans hint).trans hfin
  have sC : ∀ U : Link4D Nf → G,
      (∫ c : G,
          hconv G f₁₁ f₀₁ (linkMul ma1 c U ma1 *
              (linkMul ma1 c U ma2 * linkMul ma1 c U b2 * (linkMul ma1 c U c2)⁻¹) *
              ((linkMul ma1 c U c1)⁻¹ * (linkMul ma1 c U d2)⁻¹)) *
            hconv G f₁₀ f₀₀ (linkMul ma1 c U a1 *
              (linkMul ma1 c U a2 * linkMul ma1 c U b1 * (linkMul ma1 c U ma2)⁻¹) *
              ((linkMul ma1 c U ma1)⁻¹ * (linkMul ma1 c U d1)⁻¹)) ∂(probHaar G)) *
        F (pathBlockConf G (Nc := Nc) U) =
      hconv G (hconv G f₁₀ f₀₀) (hconv G f₁₁ f₀₁)
          (plaquetteHolonomy4D (pathBlockConf G (Nc := Nc) U) P) *
        F (pathBlockConf G (Nc := Nc) U) := fun U ↦ by
    rw [eC U]
  have hΦF : Continuous (fun V : Link4D Nc → G ↦
      hconv G (hconv G f₁₀ f₀₀) (hconv G f₁₁ f₀₁) (plaquetteHolonomy4D V P) * F V) :=
    (hΦ.comp (continuous_plaquetteHolonomy4D G P)).mul hF
  calc ∫ U : Link4D Nf → G,
        f₀₀ (plaquetteHolonomy4D U p₀₀) * f₁₀ (plaquetteHolonomy4D U p₁₀) *
          (f₀₁ (plaquetteHolonomy4D U p₀₁) * f₁₁ (plaquetteHolonomy4D U p₁₁) *
            F (pathBlockConf G (Nc := Nc) U)) ∂(linkHaar4D G Nf)
      = ∫ U : Link4D Nf → G,
          (∫ c : G, f₀₀ (plaquetteHolonomy4D (linkMul mb1 c U) p₀₀) *
            f₁₀ (plaquetteHolonomy4D (linkMul mb1 c U) p₁₀) ∂(probHaar G)) *
          (f₀₁ (plaquetteHolonomy4D U p₀₁) * f₁₁ (plaquetteHolonomy4D U p₁₁) *
            F (pathBlockConf G (Nc := Nc) U)) ∂(linkHaar4D G Nf) :=
        integral_mul_noFeel mb1 hΨA hWA hWAn
    _ = ∫ U : Link4D Nf → G,
          f₀₁ (plaquetteHolonomy4D U p₀₁) * f₁₁ (plaquetteHolonomy4D U p₁₁) *
            (hconv G f₁₀ f₀₀ (U a1 * (U a2 * U b1 * (U ma2)⁻¹) * ((U ma1)⁻¹ * (U d1)⁻¹)) *
              F (pathBlockConf G (Nc := Nc) U)) ∂(linkHaar4D G Nf) :=
        integral_congr_ae (Filter.Eventually.of_forall sA)
    _ = ∫ U : Link4D Nf → G,
          (∫ c : G, f₀₁ (plaquetteHolonomy4D (linkMul mb2 c U) p₀₁) *
            f₁₁ (plaquetteHolonomy4D (linkMul mb2 c U) p₁₁) ∂(probHaar G)) *
          (hconv G f₁₀ f₀₀ (U a1 * (U a2 * U b1 * (U ma2)⁻¹) * ((U ma1)⁻¹ * (U d1)⁻¹)) *
            F (pathBlockConf G (Nc := Nc) U)) ∂(linkHaar4D G Nf) :=
        integral_mul_noFeel mb2 hΨB hWB hWBn
    _ = ∫ U : Link4D Nf → G,
          hconv G f₁₁ f₀₁ (U ma1 * (U ma2 * U b2 * (U c2)⁻¹) * ((U c1)⁻¹ * (U d2)⁻¹)) *
              hconv G f₁₀ f₀₀
                (U a1 * (U a2 * U b1 * (U ma2)⁻¹) * ((U ma1)⁻¹ * (U d1)⁻¹)) *
            F (pathBlockConf G (Nc := Nc) U) ∂(linkHaar4D G Nf) :=
        integral_congr_ae (Filter.Eventually.of_forall sB)
    _ = ∫ U : Link4D Nf → G,
          (∫ c : G,
            hconv G f₁₁ f₀₁ (linkMul ma1 c U ma1 *
                (linkMul ma1 c U ma2 * linkMul ma1 c U b2 * (linkMul ma1 c U c2)⁻¹) *
                ((linkMul ma1 c U c1)⁻¹ * (linkMul ma1 c U d2)⁻¹)) *
              hconv G f₁₀ f₀₀ (linkMul ma1 c U a1 *
                (linkMul ma1 c U a2 * linkMul ma1 c U b1 * (linkMul ma1 c U ma2)⁻¹) *
                ((linkMul ma1 c U ma1)⁻¹ * (linkMul ma1 c U d1)⁻¹)) ∂(probHaar G)) *
            F (pathBlockConf G (Nc := Nc) U) ∂(linkHaar4D G Nf) :=
        integral_mul_noFeel ma1 hΨC hWC hWCn
    _ = ∫ U : Link4D Nf → G,
          hconv G (hconv G f₁₀ f₀₀) (hconv G f₁₁ f₀₁)
              (plaquetteHolonomy4D (pathBlockConf G (Nc := Nc) U) P) *
            F (pathBlockConf G (Nc := Nc) U) ∂(linkHaar4D G Nf) :=
        integral_congr_ae (Filter.Eventually.of_forall sC)
    _ = ∫ V : Link4D Nc → G,
          hconv G (hconv G f₁₀ f₀₀) (hconv G f₁₁ f₀₁) (plaquetteHolonomy4D V P) * F V
            ∂(linkHaar4D G Nc) :=
        integral_comp_pathBlockConf G hNf hΦF

end Core

/-! ## Part 3. The four squares of a coarse square on the fine box of the doubled sides -/

section Geometry

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]

/-- The coordinate of a shifted site in the direction of the shift. -/
private lemma shift_self (x : Site4D Nf) (μ : Fin 4) : shiftSite4D x μ μ = x μ + 1 := by
  unfold shiftSite4D
  exact Function.update_self _ _ _

/-- One step along a circle of an even length does not return. -/
private lemma succ_ne (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (μ : Fin 4) (t : ZMod (Nf μ)) :
    t + 1 ≠ t := by
  have hpos : 0 < Nc μ := Nat.pos_of_ne_zero (NeZero.ne (Nc μ))
  have h2 := hNf μ
  have : Fact (1 < Nf μ) := ⟨by omega⟩
  intro h
  exact one_ne_zero (add_left_cancel (h.trans (add_zero t).symm))

/-- The coordinate of a shifted site in the direction of the shift, modulo two. -/
private lemma val_shift_self_mod_two (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nf)
    (μ : Fin 4) : ((shiftSite4D x μ) μ).val % 2 = ((x μ).val + 1) % 2 := by
  have hpos : 0 < Nc μ := Nat.pos_of_ne_zero (NeZero.ne (Nc μ))
  have h2 := hNf μ
  have : Fact (1 < Nf μ) := ⟨by omega⟩
  have : NeZero (Nf μ) := ⟨by omega⟩
  rw [shift_self, ZMod.val_add, ZMod.val_one]
  exact Nat.mod_mod_of_dvd _ ⟨Nc μ, h2⟩

/-- Two links of different directions are different. -/
private lemma link_dir_ne {s t : Site4D Nf} {μ ν : Fin 4} (h : μ ≠ ν) :
    ((s, μ) : Link4D Nf) ≠ (t, ν) := fun e ↦ h (Prod.ext_iff.mp e).2

/-- Two links at sites with a different coordinate are different. -/
private lemma link_site_ne {s t : Site4D Nf} (μ ν : Fin 4) {ρ : Fin 4} (h : s ρ ≠ t ρ) :
    ((s, μ) : Link4D Nf) ≠ (t, ν) := fun e ↦ h (congrFun (Prod.ext_iff.mp e).1 ρ)

/-- **The four fine squares of a coarse square under a function of the block field.** On a
    fine box of the doubled sides, for four continuous class functions, a continuous `F` of
    the coarse configurations, a coarse site `X` and a plane `a < b`: the integral over the
    fine box of the product of the four functions at the four fine squares of the plane at the
    doubled site of `X` and at its three neighbours in the plane, times `F` of the block
    field, is the integral over the coarse box of `(f₁₀ ⋆ f₀₀) ⋆ (f₁₁ ⋆ f₀₁)` at the coarse
    square of the plane at `X`, times `F`. -/
theorem integral_four_hol_mul_comp_pathBlockConf [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {f₀₀ f₁₀ f₀₁ f₁₁ : G → ℝ}
    (h₀₀ : Continuous f₀₀) (h₁₀ : Continuous f₁₀) (h₀₁ : Continuous f₀₁)
    (h₁₁ : Continuous f₁₁)
    (c₀₀ : ∀ g u : G, f₀₀ (g * u * g⁻¹) = f₀₀ u) (c₁₀ : ∀ g u : G, f₁₀ (g * u * g⁻¹) = f₁₀ u)
    (c₀₁ : ∀ g u : G, f₀₁ (g * u * g⁻¹) = f₀₁ u) (c₁₁ : ∀ g u : G, f₁₁ (g * u * g⁻¹) = f₁₁ u)
    {F : (Link4D Nc → G) → ℝ} (hF : Continuous F) (X : Site4D Nc) {a b : Fin 4}
    (hab : a < b) :
    ∫ U : Link4D Nf → G,
        f₀₀ (plaquetteHolonomy4D U (dblSite4D X, ⟨(a, b), hab⟩)) *
            f₁₀ (plaquetteHolonomy4D U (shiftSite4D (dblSite4D X) a, ⟨(a, b), hab⟩)) *
          (f₀₁ (plaquetteHolonomy4D U (shiftSite4D (dblSite4D X) b, ⟨(a, b), hab⟩)) *
              f₁₁ (plaquetteHolonomy4D U
                (shiftSite4D (shiftSite4D (dblSite4D X) a) b, ⟨(a, b), hab⟩)) *
            F (pathBlockConf G (Nc := Nc) U)) ∂(linkHaar4D G Nf) =
      ∫ V : Link4D Nc → G,
        hconv G (hconv G f₁₀ f₀₀) (hconv G f₁₁ f₀₁)
            (plaquetteHolonomy4D V (X, ⟨(a, b), hab⟩)) * F V ∂(linkHaar4D G Nc) := by
  have hne : a ≠ b := ne_of_lt hab
  obtain ⟨d, hd⟩ : ∃ d : Site4D Nf, d = dblSite4D X := ⟨_, rfl⟩
  rw [← hd]
  have hda : (d a).val % 2 = 0 := by
    rw [hd, val_dblSite4D hNf X a]
    omega
  have hdb : (d b).val % 2 = 0 := by
    rw [hd, val_dblSite4D hNf X b]
    omega
  have e1 : dblSite4D (Nf := Nf) (shiftSite4D X a) = shiftSite4D (shiftSite4D d a) a := by
    rw [hd]
    exact (dblSite4D_shift_shift hNf X a).symm
  have e2 : dblSite4D (Nf := Nf) (shiftSite4D X b) = shiftSite4D (shiftSite4D d b) b := by
    rw [hd]
    exact (dblSite4D_shift_shift hNf X b).symm
  have E5 : shiftSite4D (shiftSite4D d b) a = shiftSite4D (shiftSite4D d a) b :=
    (shiftSite4D_comm d hne).symm
  have E3 : shiftSite4D (shiftSite4D (shiftSite4D d a) b) a =
      shiftSite4D (shiftSite4D (shiftSite4D d a) a) b :=
    shiftSite4D_comm (shiftSite4D d a) hne.symm
  have E4 : shiftSite4D (shiftSite4D (shiftSite4D d a) b) b =
      shiftSite4D (shiftSite4D (shiftSite4D d b) b) a := by
    rw [shiftSite4D_comm d hne, shiftSite4D_comm (shiftSite4D d b) hne]
  -- the parities of the sites of the three inner links
  have oA : ((shiftSite4D d a) a).val % 2 = 1 := by
    have h := val_shift_self_mod_two hNf d a
    omega
  have oB : ((shiftSite4D (shiftSite4D d a) b) a).val % 2 = 1 := by
    rw [shiftSite4D_apply_of_ne _ hne]
    exact oA
  have oC : ((shiftSite4D d b) b).val % 2 = 1 := by
    have h := val_shift_self_mod_two hNf d b
    omega
  refine four_core hNf h₀₀ h₁₀ h₀₁ h₁₁ c₀₀ c₁₀ c₀₁ c₁₁ hF _ _ _ _ _
    (d, a) (shiftSite4D d a, a)
    (shiftSite4D (shiftSite4D d a) a, b) (shiftSite4D (shiftSite4D (shiftSite4D d a) a) b, b)
    (shiftSite4D (shiftSite4D d b) b, a) (shiftSite4D (shiftSite4D (shiftSite4D d b) b) a, a)
    (d, b) (shiftSite4D d b, b)
    (shiftSite4D d b, a) (shiftSite4D (shiftSite4D d a) b, a)
    (shiftSite4D d a, b) (shiftSite4D (shiftSite4D d a) b, b)
    (fun U ↦ rfl) (fun U ↦ rfl) ?_ ?_ ?_ ?_ ?_ ?_
    (fun c U ↦ pathBlockConf_linkMul_of_odd hNf hne oA c U)
    (fun c U ↦ pathBlockConf_linkMul_of_odd hNf hne oB c U)
    (fun c U ↦ pathBlockConf_linkMul_of_odd hNf hne.symm oC c U)
  · intro U
    simp only [plaquetteHolonomy4D]
    rw [E5]
  · intro U
    simp only [plaquetteHolonomy4D]
    rw [E3, E4]
  · intro U
    simp only [plaquetteHolonomy4D, pathBlockConf]
    rw [e1, e2, ← hd]
  · refine ⟨link_dir_ne hne, link_dir_ne hne, link_site_ne b b (ρ := a) ?_,
      link_site_ne b b (ρ := a) ?_, link_dir_ne hne, link_dir_ne hne,
      link_site_ne b b (ρ := a) ?_, link_site_ne b b (ρ := a) ?_, link_dir_ne hne,
      link_dir_ne hne, link_site_ne b b (ρ := b) ?_⟩
    · simp only [shift_self]
      exact succ_ne hNf a _
    · simp only [shift_self, shiftSite4D_apply_of_ne _ hne]
      exact succ_ne hNf a _
    · simp only [shift_self]
      exact (succ_ne hNf a _).symm
    · simp only [shift_self, shiftSite4D_apply_of_ne _ hne]
      exact (succ_ne hNf a _).symm
    · simp only [shift_self, shiftSite4D_apply_of_ne _ hne.symm]
      exact succ_ne hNf b _
  · refine ⟨link_dir_ne hne, link_dir_ne hne, link_site_ne b b (ρ := a) ?_,
      link_site_ne b b (ρ := a) ?_, link_dir_ne hne, link_dir_ne hne,
      link_site_ne b b (ρ := a) ?_, link_site_ne b b (ρ := a) ?_, link_dir_ne hne,
      link_dir_ne hne⟩
    · simp only [shift_self, shiftSite4D_apply_of_ne _ hne]
      exact succ_ne hNf a _
    · simp only [shift_self, shiftSite4D_apply_of_ne _ hne]
      exact succ_ne hNf a _
    · simp only [shift_self, shiftSite4D_apply_of_ne _ hne]
      exact (succ_ne hNf a _).symm
    · simp only [shift_self, shiftSite4D_apply_of_ne _ hne]
      exact (succ_ne hNf a _).symm
  · refine ⟨link_site_ne a a (ρ := b) ?_, link_site_ne a a (ρ := a) ?_,
      link_dir_ne hne.symm, link_dir_ne hne.symm, link_site_ne a a (ρ := b) ?_,
      link_site_ne a a (ρ := a) ?_, link_dir_ne hne.symm, link_dir_ne hne.symm,
      link_site_ne a a (ρ := a) ?_⟩
    · simp only [shift_self]
      exact (succ_ne hNf b _).symm
    · simp only [shift_self, shiftSite4D_apply_of_ne _ hne]
      exact succ_ne hNf a _
    · simp only [shift_self]
      exact succ_ne hNf b _
    · simp only [shift_self, shiftSite4D_apply_of_ne _ hne]
      exact succ_ne hNf a _
    · simp only [shift_self, shiftSite4D_apply_of_ne _ hne]
      exact succ_ne hNf a _

/-- **The weight `exp (τ s)` on the four fine squares of a coarse square.** For a continuous
    class function `s` and a real `τ`, with `e = exp (τ s)`: the integral over the fine box of
    `exp (τ (s (U_d) + s (U_{d + e_a}) + (s (U_{d + e_b}) + s (U_{d + e_a + e_b}))))` times a
    continuous `F` of the block field is the integral over the coarse box of
    `(e ⋆ e) ⋆ (e ⋆ e)` at the coarse square, times `F`. -/
theorem integral_exp_four_hol_mul_comp_pathBlockConf [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) (τ : ℝ)
    {F : (Link4D Nc → G) → ℝ} (hF : Continuous F) (X : Site4D Nc) {a b : Fin 4}
    (hab : a < b) :
    ∫ U : Link4D Nf → G,
        Real.exp (τ * (s (plaquetteHolonomy4D U (dblSite4D X, ⟨(a, b), hab⟩)) +
            s (plaquetteHolonomy4D U (shiftSite4D (dblSite4D X) a, ⟨(a, b), hab⟩)) +
            (s (plaquetteHolonomy4D U (shiftSite4D (dblSite4D X) b, ⟨(a, b), hab⟩)) +
              s (plaquetteHolonomy4D U
                (shiftSite4D (shiftSite4D (dblSite4D X) a) b, ⟨(a, b), hab⟩))))) *
          F (pathBlockConf G (Nc := Nc) U) ∂(linkHaar4D G Nf) =
      ∫ V : Link4D Nc → G,
        hconv G (hconv G (fun g : G ↦ Real.exp (τ * s g)) (fun g : G ↦ Real.exp (τ * s g)))
            (hconv G (fun g : G ↦ Real.exp (τ * s g)) (fun g : G ↦ Real.exp (τ * s g)))
            (plaquetteHolonomy4D V (X, ⟨(a, b), hab⟩)) * F V ∂(linkHaar4D G Nc) := by
  have he : Continuous (fun g : G ↦ Real.exp (τ * s g)) :=
    Real.continuous_exp.comp (continuous_const.mul hs)
  have hec : ∀ g u : G, (fun x : G ↦ Real.exp (τ * s x)) (g * u * g⁻¹) =
      (fun x : G ↦ Real.exp (τ * s x)) u := fun g u ↦ by
    change Real.exp (τ * s (g * u * g⁻¹)) = Real.exp (τ * s u)
    rw [hsc g u]
  have hpt : ∀ U : Link4D Nf → G,
      Real.exp (τ * (s (plaquetteHolonomy4D U (dblSite4D X, ⟨(a, b), hab⟩)) +
            s (plaquetteHolonomy4D U (shiftSite4D (dblSite4D X) a, ⟨(a, b), hab⟩)) +
            (s (plaquetteHolonomy4D U (shiftSite4D (dblSite4D X) b, ⟨(a, b), hab⟩)) +
              s (plaquetteHolonomy4D U
                (shiftSite4D (shiftSite4D (dblSite4D X) a) b, ⟨(a, b), hab⟩))))) *
          F (pathBlockConf G (Nc := Nc) U) =
        Real.exp (τ * s (plaquetteHolonomy4D U (dblSite4D X, ⟨(a, b), hab⟩))) *
            Real.exp (τ * s (plaquetteHolonomy4D U
              (shiftSite4D (dblSite4D X) a, ⟨(a, b), hab⟩))) *
          (Real.exp (τ * s (plaquetteHolonomy4D U
                (shiftSite4D (dblSite4D X) b, ⟨(a, b), hab⟩))) *
              Real.exp (τ * s (plaquetteHolonomy4D U
                (shiftSite4D (shiftSite4D (dblSite4D X) a) b, ⟨(a, b), hab⟩))) *
            F (pathBlockConf G (Nc := Nc) U)) := fun U ↦ by
    rw [mul_add, mul_add, mul_add, Real.exp_add, Real.exp_add, Real.exp_add]
    ring
  exact (integral_congr_ae (Filter.Eventually.of_forall hpt)).trans
    (integral_four_hol_mul_comp_pathBlockConf hNf he he he he hec hec hec hec hF X hab)

end Geometry

end

end Aperanton.FourFineSquaresOfACoarseSquareUnderTheBlockFieldAndTheirConvolution4D
