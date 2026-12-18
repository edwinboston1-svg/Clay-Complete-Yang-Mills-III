/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.StepAlongTheReadTiltAtTheOneBoxOfEachStageOfASchedule4D
import Aperanton.OneStepLinkAverage4D
import Aperanton.ShiftOfTheMeanOfALayerOfPlaquettesAndTheSlopeOfTheComparison4D

/-!
# Fine squares under the block field, and the slope of the read tilt at tilt zero

The path block map reads a configuration of a fine box on the coarse box of half the sides. A
fine link `(y, μ)` is read by it only where every coordinate of `y` other than the `μ`-th is
even. The two `μ`-links of a fine square in the plane `(μ, ν)` have `ν`-coordinates of opposite
parity, so every fine square holds a link that the block map does not read.

## What is proved

* **Every fine square holds a link that the path block map does not read**
  (`pathBlockConf_linkMul_of_odd`, `exists_unread_link_of_square`): the link `(y, μ)` where
  the `ν`-coordinate of `y` is odd, the link `(y + e_ν, μ)` where it is even. The average of any
  function of the square over the translations of that link is its Haar integral; no
  hypothesis is asked of the function.
* **A fine square is not correlated with the block field**
  (`integral_hol_mul_comp_pathBlockConf`, `integral_plaqSum_mul_comp_pathBlockConf`). For a
  continuous `f` on the group and a continuous `F` of the coarse configurations, the integral
  over the fine box of `f (U_p) · F (pathBlockConf U)` is the Haar integral of `f` times the
  integral of `F` over the coarse box. Under any weight that reads the fine configuration
  through the block field alone, every fine square has the law of one group element drawn
  from the Haar measure.
* **The mean of the energy of the read tilt at tilt zero** (`tiltMean_readEnergy_zero`): `β`
  times the number of the fine squares times the Haar integral of `s`, less `b` times the mean
  of the sum over the squares in the coarse box at `b`.
* **The slope of the read tilt at tilt zero** (`readShift_zero`,
  `readShift_zero_eq_neg_mul_deriv`): `readShift G s b β N 0 = -(b · defectSlope s b N)`, for
  every `β`. The fine squares cancel between the half and the full box, and what stays is minus
  the colder setting times the slope of the comparison of the coarse boxes in their own
  setting.
* **The step from the curvature of the read tilt** (`readCurv`, `hasDerivAt_readShift`,
  `swapDefect4D_le_of_readCurv`, `swapDefect4D_le_of_readCurv_of_half_box`): where twice the
  variance of the energy on the tilted half box less its variance on the tilted full box is at
  most `w` on `[0, 1]`,
  `A(β; 2N) ≤ A(b; N) - b · defectSlope s b N + w / 2`; for Wilson's weight of a representation
  at a coarse side `2N` the first-order term is at most `b · 4N (2d + 1) c · (exp A(b; 2N) - 1)`,
  `c` the number of the links and the squares of the slice, by the bound of the slope from the
  reading of the box.
* **The gap** (`ReadCurvStep`, `swapDefect4D_le_of_readCurvStep`,
  `simple_gap_along_lastCold_and_tendsto_of_readCurvStep_at_the_stage_sides`). For every compact
  connected simple Lie group, along a schedule of couplings: cold boxes at unbounded couplings,
  the mass gap `(13/80) / (M a_UV)` of the time-slice datum along the last cold couplings and
  the divergence of those couplings, where at the one box of each stage a number `w` bounds the
  curvature of the read tilt on `[0, 1]` and
  `deepBar (J k + 1) + b k · 4K (2d + 1) c · (exp (deepBar (J k + 1)) - 1) + w / 2 ≤ 1/45`. The
  hypothesis holds no first-order term: it is one bound of a difference of two variances.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.FineSquaresUnderTheBlockFieldAndTheSlopeOfTheReadTiltAtTiltZero4D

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
open Aperanton.SquaresOfThePathBlockMapAndTheCutOffPartOfTheBlockedLattice4D (val_dblSite4D)
open Aperanton.DressedBlockedTheory4D (boxHalf4D_double_eq boxFull4D_double_eq)
open Aperanton.Psychrotes (linkMul)
open Aperanton.OneStep4D (NoFeel integral_mul_noFeel)
open Aperanton.Klitys (plaqSum continuous_plaqSum defectSlope meanActionHalf_of_pos
  meanActionFull_of_pos hasDerivAt_swapDefect4D)
open Aperanton.ShiftOfTheMeanOfALayerOfPlaquettesAndTheSlopeOfTheComparison4D
  (neg_le_defectSlope_of_half_box)

noncomputable section

/-! ## Part 1. The links that the path block map does not read -/

section Unread

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]

/-- The coordinate of a shifted site in the direction of the shift, modulo two. -/
private lemma val_shift_self_mod_two (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nf)
    (μ : Fin 4) : ((shiftSite4D x μ) μ).val % 2 = ((x μ).val + 1) % 2 := by
  have hpos : 0 < Nc μ := Nat.pos_of_ne_zero (NeZero.ne (Nc μ))
  have h2 := hNf μ
  have : Fact (1 < Nf μ) := ⟨by omega⟩
  have : NeZero (Nf μ) := ⟨by omega⟩
  have hs : (shiftSite4D x μ) μ = x μ + 1 := by
    unfold shiftSite4D
    exact Function.update_self _ _ _
  rw [hs, ZMod.val_add, ZMod.val_one]
  exact Nat.mod_mod_of_dvd _ ⟨Nc μ, h2⟩

/-- A link whose site has an odd coordinate is not the first fine link of a coarse link. -/
lemma pathFirst_ne_of_odd (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {x : Site4D Nf} {μ ρ : Fin 4}
    (hodd : (x ρ).val % 2 = 1) (ℓ : Link4D Nc) : pathFirst (Nf := Nf) ℓ ≠ (x, μ) := by
  intro h
  have h1 : dblSite4D (Nf := Nf) ℓ.1 = x := (Prod.ext_iff.mp h).1
  have h2 := congrArg ZMod.val (congrFun h1 ρ)
  rw [val_dblSite4D hNf] at h2
  omega

/-- A link whose site has an odd coordinate in a direction other than its own is not the
    second fine link of a coarse link. -/
lemma pathSecond_ne_of_odd (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {x : Site4D Nf} {μ ρ : Fin 4}
    (hρ : ρ ≠ μ) (hodd : (x ρ).val % 2 = 1) (ℓ : Link4D Nc) :
    pathSecond (Nf := Nf) ℓ ≠ (x, μ) := by
  intro h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
  have h1' : shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2 = x := h1
  have h2' : ℓ.2 = μ := h2
  have hne : ρ ≠ ℓ.2 := by
    rw [h2']
    exact hρ
  have h3 : shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2 ρ = dblSite4D (Nf := Nf) ℓ.1 ρ := by
    unfold shiftSite4D
    exact Function.update_of_ne hne _ _
  have h4 := congrArg ZMod.val (congrFun h1' ρ)
  rw [h3, val_dblSite4D hNf] at h4
  omega

/-- **A link whose site has an odd coordinate in a direction other than its own is not read by
    the path block map.** A left translation of that link leaves the block field as it is. -/
lemma pathBlockConf_linkMul_of_odd {G : Type*} [Group G] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {x : Site4D Nf} {μ ρ : Fin 4} (hρ : ρ ≠ μ) (hodd : (x ρ).val % 2 = 1) (c : G)
    (U : Link4D Nf → G) :
    pathBlockConf G (Nc := Nc) (linkMul (x, μ) c U) = pathBlockConf G (Nc := Nc) U := by
  funext ℓ
  have h1 := pathFirst_ne_of_odd (μ := μ) hNf hodd ℓ
  have h2 := pathSecond_ne_of_odd hNf hρ hodd ℓ
  rw [pathBlockConf_apply, pathBlockConf_apply]
  simp only [linkMul, h1, h2, ↓reduceIte]

end Unread

/-! ## Part 2. A fine square under a function of the block field -/

section Square

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]

omit [T2Space G] [SecondCountableTopology G] in
/-- **Every square of the fine box holds a link that the path block map does not read, and the
    average of any function of the square over the translations of that link is its Haar
    integral.** For a square at `y` in the plane `(α, β)` the link is `(y, α)` where the
    `β`-coordinate of `y` is odd and `(y + e_β, α)` where it is even. -/
theorem exists_unread_link_of_square (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (p : Plaquette4D Nf) :
    ∃ ℓ : Link4D Nf,
      (∀ (c : G) (U : Link4D Nf → G),
        pathBlockConf G (Nc := Nc) (linkMul ℓ c U) = pathBlockConf G (Nc := Nc) U) ∧
      ∀ (f : G → ℝ) (U : Link4D Nf → G),
        ∫ c : G, f (plaquetteHolonomy4D (linkMul ℓ c U) p) ∂(probHaar G) =
          ∫ g : G, f g ∂(probHaar G) := by
  obtain ⟨y, ⟨⟨α, β⟩, hαβ⟩⟩ := p
  have hne : α ≠ β := ne_of_lt hαβ
  have hNβ : 1 < Nf β := by
    have h1 := hNf β
    have h2 := Nat.pos_of_ne_zero (NeZero.ne (Nc β))
    omega
  have hsβ : shiftSite4D y β ≠ y := Aperanton.Psychrotes.shiftSite4D_ne_self y β hNβ
  rcases Nat.mod_two_eq_zero_or_one (y β).val with hev | hodd
  · have d13 : ((y, α) : Link4D Nf) ≠ (shiftSite4D y β, α) :=
      fun h ↦ hsβ (Prod.ext_iff.mp h).1.symm
    have d23 : ((shiftSite4D y α, β) : Link4D Nf) ≠ (shiftSite4D y β, α) :=
      fun h ↦ hne (Prod.ext_iff.mp h).2.symm
    have d43 : ((y, β) : Link4D Nf) ≠ (shiftSite4D y β, α) :=
      fun h ↦ hne (Prod.ext_iff.mp h).2.symm
    refine ⟨(shiftSite4D y β, α), fun c U ↦ ?_, fun f U ↦ ?_⟩
    · refine pathBlockConf_linkMul_of_odd hNf hne.symm ?_ c U
      rw [val_shift_self_mod_two hNf]
      omega
    · have e : ∀ c : G, f (plaquetteHolonomy4D (linkMul (shiftSite4D y β, α) c U)
            (y, ⟨(α, β), hαβ⟩)) =
          f (U (y, α) * U (shiftSite4D y α, β) * (U (shiftSite4D y β, α))⁻¹ * c⁻¹ *
            (U (y, β))⁻¹) := fun c ↦ by
        congr 1
        simp only [plaquetteHolonomy4D, linkMul, d13, d23, d43, ↓reduceIte]
        group
      calc ∫ c : G, f (plaquetteHolonomy4D (linkMul (shiftSite4D y β, α) c U)
              (y, ⟨(α, β), hαβ⟩)) ∂(probHaar G)
          = ∫ c : G, f (U (y, α) * U (shiftSite4D y α, β) * (U (shiftSite4D y β, α))⁻¹ * c⁻¹ *
              (U (y, β))⁻¹) ∂(probHaar G) :=
            integral_congr_ae (Filter.Eventually.of_forall e)
        _ = ∫ c : G, f (U (y, α) * U (shiftSite4D y α, β) * (U (shiftSite4D y β, α))⁻¹ * c *
              (U (y, β))⁻¹) ∂(probHaar G) :=
            integral_inv_eq_self (fun c : G ↦ f (U (y, α) * U (shiftSite4D y α, β) *
              (U (shiftSite4D y β, α))⁻¹ * c * (U (y, β))⁻¹)) (probHaar G)
        _ = ∫ c : G, f (c * (U (y, β))⁻¹) ∂(probHaar G) :=
            integral_mul_left_eq_self (fun c : G ↦ f (c * (U (y, β))⁻¹))
              (U (y, α) * U (shiftSite4D y α, β) * (U (shiftSite4D y β, α))⁻¹)
        _ = ∫ g : G, f g ∂(probHaar G) := integral_mul_right_eq_self f (U (y, β))⁻¹
  · have d21 : ((shiftSite4D y α, β) : Link4D Nf) ≠ (y, α) :=
      fun h ↦ hne (Prod.ext_iff.mp h).2.symm
    have d31 : ((shiftSite4D y β, α) : Link4D Nf) ≠ (y, α) :=
      fun h ↦ hsβ (Prod.ext_iff.mp h).1
    have d41 : ((y, β) : Link4D Nf) ≠ (y, α) := fun h ↦ hne (Prod.ext_iff.mp h).2.symm
    refine ⟨(y, α), fun c U ↦ pathBlockConf_linkMul_of_odd hNf hne.symm hodd c U,
      fun f U ↦ ?_⟩
    have e : ∀ c : G, f (plaquetteHolonomy4D (linkMul (y, α) c U) (y, ⟨(α, β), hαβ⟩)) =
        f (c * (U (y, α) * U (shiftSite4D y α, β) * (U (shiftSite4D y β, α))⁻¹ *
          (U (y, β))⁻¹)) := fun c ↦ by
      congr 1
      simp only [plaquetteHolonomy4D, linkMul, d21, d31, d41, ↓reduceIte]
      group
    calc ∫ c : G, f (plaquetteHolonomy4D (linkMul (y, α) c U) (y, ⟨(α, β), hαβ⟩))
            ∂(probHaar G)
        = ∫ c : G, f (c * (U (y, α) * U (shiftSite4D y α, β) * (U (shiftSite4D y β, α))⁻¹ *
            (U (y, β))⁻¹)) ∂(probHaar G) :=
          integral_congr_ae (Filter.Eventually.of_forall e)
      _ = ∫ g : G, f g ∂(probHaar G) := integral_mul_right_eq_self f _

/-- **A fine square is not correlated with the block field.** For a continuous `f` on the
    group, a continuous `F` of the coarse configurations and a square `p` of the fine box of the
    doubled sides, the integral over the fine box of `f (U_p) · F (pathBlockConf U)` is the Haar
    integral of `f` times the integral of `F` over the coarse box. -/
theorem integral_hol_mul_comp_pathBlockConf [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {f : G → ℝ} (hf : Continuous f)
    {F : (Link4D Nc → G) → ℝ} (hF : Continuous F) (p : Plaquette4D Nf) :
    ∫ U : Link4D Nf → G, f (plaquetteHolonomy4D U p) * F (pathBlockConf G (Nc := Nc) U)
        ∂(linkHaar4D G Nf) =
      (∫ g : G, f g ∂(probHaar G)) * ∫ V : Link4D Nc → G, F V ∂(linkHaar4D G Nc) := by
  obtain ⟨ℓ, hB, hH⟩ := exists_unread_link_of_square (G := G) (Nc := Nc) hNf p
  have hΨ : Continuous (fun U : Link4D Nf → G ↦ f (plaquetteHolonomy4D U p)) :=
    hf.comp (continuous_plaquetteHolonomy4D G p)
  have hW : Continuous (fun U : Link4D Nf → G ↦ F (pathBlockConf G (Nc := Nc) U)) :=
    hF.comp (continuous_pathBlockConf G)
  have hWn : NoFeel ℓ (fun U : Link4D Nf → G ↦ F (pathBlockConf G (Nc := Nc) U)) :=
    fun c U ↦ by
      change F (pathBlockConf G (Nc := Nc) (linkMul ℓ c U)) = F (pathBlockConf G (Nc := Nc) U)
      rw [hB c U]
  have h1 : ∀ U : Link4D Nf → G,
      (∫ c : G, f (plaquetteHolonomy4D (linkMul ℓ c U) p) ∂(probHaar G)) *
          F (pathBlockConf G (Nc := Nc) U) =
        (∫ g : G, f g ∂(probHaar G)) * F (pathBlockConf G (Nc := Nc) U) := fun U ↦ by
    rw [hH f U]
  calc ∫ U : Link4D Nf → G, f (plaquetteHolonomy4D U p) * F (pathBlockConf G (Nc := Nc) U)
        ∂(linkHaar4D G Nf)
      = ∫ U : Link4D Nf → G,
          (∫ c : G, f (plaquetteHolonomy4D (linkMul ℓ c U) p) ∂(probHaar G)) *
            F (pathBlockConf G (Nc := Nc) U) ∂(linkHaar4D G Nf) :=
        integral_mul_noFeel ℓ hΨ hW hWn
    _ = ∫ U : Link4D Nf → G, (∫ g : G, f g ∂(probHaar G)) * F (pathBlockConf G (Nc := Nc) U)
          ∂(linkHaar4D G Nf) :=
        integral_congr_ae (Filter.Eventually.of_forall h1)
    _ = (∫ g : G, f g ∂(probHaar G)) *
          ∫ U : Link4D Nf → G, F (pathBlockConf G (Nc := Nc) U) ∂(linkHaar4D G Nf) :=
        integral_const_mul _ _
    _ = (∫ g : G, f g ∂(probHaar G)) * ∫ V : Link4D Nc → G, F V ∂(linkHaar4D G Nc) := by
        rw [integral_comp_pathBlockConf G hNf hF]

/-- **The sum over the fine squares under a function of the block field.** The integral over
    the fine box of `plaqSum f U · F (pathBlockConf U)` is the number of the fine squares times
    the Haar integral of `f` times the integral of `F` over the coarse box. -/
theorem integral_plaqSum_mul_comp_pathBlockConf [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {f : G → ℝ} (hf : Continuous f)
    {F : (Link4D Nc → G) → ℝ} (hF : Continuous F) :
    ∫ U : Link4D Nf → G, plaqSum f U * F (pathBlockConf G (Nc := Nc) U) ∂(linkHaar4D G Nf) =
      (Fintype.card (Plaquette4D Nf) : ℝ) * (∫ g : G, f g ∂(probHaar G)) *
        ∫ V : Link4D Nc → G, F V ∂(linkHaar4D G Nc) := by
  have hint : ∀ p : Plaquette4D Nf, Integrable
      (fun U : Link4D Nf → G ↦ f (plaquetteHolonomy4D U p) * F (pathBlockConf G (Nc := Nc) U))
      (linkHaar4D G Nf) := fun p ↦
    integrable_continuous_linkHaar4D G
      ((hf.comp (continuous_plaquetteHolonomy4D G p)).mul (hF.comp (continuous_pathBlockConf G)))
  have hsum : ∀ U : Link4D Nf → G, plaqSum f U * F (pathBlockConf G (Nc := Nc) U) =
      ∑ p : Plaquette4D Nf, f (plaquetteHolonomy4D U p) * F (pathBlockConf G (Nc := Nc) U) :=
    fun U ↦ by
      unfold plaqSum
      rw [Finset.sum_mul]
  calc ∫ U : Link4D Nf → G, plaqSum f U * F (pathBlockConf G (Nc := Nc) U) ∂(linkHaar4D G Nf)
      = ∫ U : Link4D Nf → G, ∑ p : Plaquette4D Nf,
          f (plaquetteHolonomy4D U p) * F (pathBlockConf G (Nc := Nc) U) ∂(linkHaar4D G Nf) :=
        integral_congr_ae (Filter.Eventually.of_forall hsum)
    _ = ∑ p : Plaquette4D Nf, ∫ U : Link4D Nf → G,
          f (plaquetteHolonomy4D U p) * F (pathBlockConf G (Nc := Nc) U) ∂(linkHaar4D G Nf) :=
        integral_finsetSum _ fun p _ ↦ hint p
    _ = ∑ _p : Plaquette4D Nf, (∫ g : G, f g ∂(probHaar G)) *
          ∫ V : Link4D Nc → G, F V ∂(linkHaar4D G Nc) :=
        Finset.sum_congr rfl fun p _ ↦ integral_hol_mul_comp_pathBlockConf hNf hf hF p
    _ = (Fintype.card (Plaquette4D Nf) : ℝ) * (∫ g : G, f g ∂(probHaar G)) *
          ∫ V : Link4D Nc → G, F V ∂(linkHaar4D G Nc) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end Square

/-! ## Part 3. The read tilt at tilt zero -/

section TiltZero

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- A quotient of a difference by a nonzero number. -/
private lemma num_div (β b K I Z : ℝ) (hZ : Z ≠ 0) :
    (β * (K * Z) - b * I) / Z = β * K - b * (I / Z) := by
  rw [sub_div, mul_div_assoc b, ← mul_assoc, mul_div_assoc, div_self hZ, mul_one]

/-- **The mean of the energy of the read tilt at tilt zero.** Under the coarse weight at `b`
    read on the fine box, the mean of Wilson's action of the fine box at `β` less Wilson's
    action of the coarse box at `b` read on the fine box is `β` times the number of the fine
    squares times the Haar integral of `s`, less `b` times the mean of the sum over the squares
    in the coarse box at `b`. -/
theorem tiltMean_readEnergy_zero (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (b β : ℝ) :
    tiltMean G (coarseRead G Nc (Nf := Nf) s b) (readEnergy G Nc (Nf := Nf) s b β) 0 =
      β * ((Fintype.card (Plaquette4D Nf) : ℝ) * ∫ g : G, s g ∂(probHaar G)) -
        b * ymExpect4D G s b Nc (plaqSum s) := by
  have hZne : wilsonPartition4D G s b Nc ≠ 0 := (wilsonPartition4D_pos G hs b Nc).ne'
  have hF1 : Continuous (wilsonBoltzmann4D s b : (Link4D Nc → G) → ℝ) :=
    continuous_wilsonBoltzmann4D G hs b
  have hF2 : Continuous (fun V : Link4D Nc → G ↦ wilsonBoltzmann4D s b V * plaqSum s V) :=
    hF1.mul (continuous_plaqSum hs)
  have hi1 : Integrable (fun U : Link4D Nf → G ↦
      plaqSum s U * wilsonBoltzmann4D s b (pathBlockConf G (Nc := Nc) U)) (linkHaar4D G Nf) :=
    integrable_continuous_linkHaar4D G
      ((continuous_plaqSum hs).mul (hF1.comp (continuous_pathBlockConf G)))
  have hi2 : Integrable (fun U : Link4D Nf → G ↦
      wilsonBoltzmann4D s b (pathBlockConf G (Nc := Nc) U) *
        plaqSum s (pathBlockConf G (Nc := Nc) U)) (linkHaar4D G Nf) :=
    integrable_continuous_linkHaar4D G (hF2.comp (continuous_pathBlockConf G))
  have hpt : ∀ U : Link4D Nf → G,
      coarseRead G Nc s b U * readEnergy G Nc s b β U =
        β * (plaqSum s U * wilsonBoltzmann4D s b (pathBlockConf G (Nc := Nc) U)) -
          b * (wilsonBoltzmann4D s b (pathBlockConf G (Nc := Nc) U) *
            plaqSum s (pathBlockConf G (Nc := Nc) U)) := fun U ↦ by
    unfold coarseRead readEnergy wilsonAction4D plaqSum
    ring
  have e1 : ∫ U : Link4D Nf → G,
        plaqSum s U * wilsonBoltzmann4D s b (pathBlockConf G (Nc := Nc) U) ∂(linkHaar4D G Nf) =
      (Fintype.card (Plaquette4D Nf) : ℝ) * (∫ g : G, s g ∂(probHaar G)) *
        ∫ V : Link4D Nc → G, wilsonBoltzmann4D s b V ∂(linkHaar4D G Nc) :=
    integral_plaqSum_mul_comp_pathBlockConf hNf hs hF1
  have e2 : ∫ U : Link4D Nf → G, wilsonBoltzmann4D s b (pathBlockConf G (Nc := Nc) U) *
        plaqSum s (pathBlockConf G (Nc := Nc) U) ∂(linkHaar4D G Nf) =
      ∫ V : Link4D Nc → G, wilsonBoltzmann4D s b V * plaqSum s V ∂(linkHaar4D G Nc) :=
    integral_comp_pathBlockConf G hNf hF2
  have hnum : ∫ U : Link4D Nf → G, coarseRead G Nc s b U * readEnergy G Nc s b β U
        ∂(linkHaar4D G Nf) =
      β * ((Fintype.card (Plaquette4D Nf) : ℝ) * (∫ g : G, s g ∂(probHaar G)) *
          ∫ V : Link4D Nc → G, wilsonBoltzmann4D s b V ∂(linkHaar4D G Nc)) -
        b * ∫ V : Link4D Nc → G, wilsonBoltzmann4D s b V * plaqSum s V ∂(linkHaar4D G Nc) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_sub (hi1.const_mul β) (hi2.const_mul b), integral_const_mul,
      integral_const_mul, e1, e2]
  rw [tiltMean_zero, hnum, integral_coarseRead G Nc hNf hs b]
  unfold ymExpect4D wilsonPartition4D
  exact num_div β b _ _ _ hZne

/-- **The slope of the read tilt at tilt zero is minus the colder setting times the slope of
    the comparison of the coarse boxes.** The hotter setting `β` does not enter: the fine
    squares cancel between the half and the full box. -/
theorem readShift_zero {s : G → ℝ} (hs : Continuous s) (b β : ℝ) (N : ℕ) [NeZero N] :
    readShift G s b β N 0 = -(b * defectSlope s b N) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  unfold readShift defectSlope
  rw [tiltMean_readEnergy_zero G (boxHalf4D N) (boxHalf4D_double_eq N) hs b β,
    tiltMean_readEnergy_zero G (boxFull4D N) (boxFull4D_double_eq N) hs b β,
    meanActionHalf_of_pos s b hN, meanActionFull_of_pos s b hN,
    card_plaquette4D_half, card_plaquette4D_full]
  push_cast
  ring

/-- At a positive colder setting the slope of the read tilt at tilt zero is minus that setting
    times the derivative of the comparison of the coarse boxes in the setting. -/
theorem readShift_zero_eq_neg_mul_deriv {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : 0 < b)
    (β : ℝ) (N : ℕ) [NeZero N] :
    readShift G s b β N 0 = -(b * deriv (fun y : ℝ ↦ swapDefect4D G s y N) b) := by
  rw [readShift_zero G hs b β N,
    (hasDerivAt_swapDefect4D hs hb (Nat.pos_of_ne_zero (NeZero.ne N))).deriv]

/-! ## Part 4. The step from the curvature of the read tilt -/

/-- The curvature of the read tilt: twice the variance of the energy on the tilted half box
    less its variance on the tilted full box. -/
def readCurv (s : G → ℝ) (b β : ℝ) (N : ℕ) [NeZero N] (t : ℝ) : ℝ :=
  2 * tiltVar G (coarseRead G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s b)
      (readEnergy G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s b β) t -
    tiltVar G (coarseRead G (boxFull4D N) (Nf := boxFull4D (2 * N)) s b)
      (readEnergy G (boxFull4D N) (Nf := boxFull4D (2 * N)) s b β) t

/-- The weights and the energies of the two boxes: they are continuous, the weights are
    nonnegative, and their integrals are positive. -/
private lemma read_pair_facts {s : G → ℝ} (hs : Continuous s) (b β : ℝ) (N : ℕ) [NeZero N] :
    Continuous (coarseRead G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s b) ∧
      Continuous (readEnergy G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s b β) ∧
      (∀ U, 0 ≤ coarseRead G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s b U) ∧
      (0 < ∫ U, coarseRead G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s b U
        ∂(linkHaar4D G (boxHalf4D (2 * N)))) ∧
      Continuous (coarseRead G (boxFull4D N) (Nf := boxFull4D (2 * N)) s b) ∧
      Continuous (readEnergy G (boxFull4D N) (Nf := boxFull4D (2 * N)) s b β) ∧
      (∀ U, 0 ≤ coarseRead G (boxFull4D N) (Nf := boxFull4D (2 * N)) s b U) ∧
      (0 < ∫ U, coarseRead G (boxFull4D N) (Nf := boxFull4D (2 * N)) s b U
        ∂(linkHaar4D G (boxFull4D (2 * N)))) := by
  refine ⟨continuous_coarseRead G (boxHalf4D N) hs b,
    continuous_readEnergy G (boxHalf4D N) hs b β,
    fun U ↦ (coarseRead_pos G (boxHalf4D N) s b U).le, ?_,
    continuous_coarseRead G (boxFull4D N) hs b,
    continuous_readEnergy G (boxFull4D N) hs b β,
    fun U ↦ (coarseRead_pos G (boxFull4D N) s b U).le, ?_⟩
  · rw [integral_coarseRead G (boxHalf4D N) (boxHalf4D_double_eq N) hs b]
    exact wilsonPartition4D_pos G hs b (boxHalf4D N)
  · rw [integral_coarseRead G (boxFull4D N) (boxFull4D_double_eq N) hs b]
    exact wilsonPartition4D_pos G hs b (boxFull4D N)

/-- **The derivative of the shift of the mean along the read tilt is the curvature.** -/
theorem hasDerivAt_readShift {s : G → ℝ} (hs : Continuous s) (b β : ℝ) (N : ℕ) [NeZero N]
    (t : ℝ) : HasDerivAt (readShift G s b β N) (readCurv G s b β N t) t := by
  obtain ⟨hCh, hXh, hCh0, hZh, hCf, hXf, hCf0, hZf⟩ := read_pair_facts G hs b β N
  exact ((tiltMean_hasDerivAt G hCh hXh hCh0 hZh t).const_mul 2).sub
    (tiltMean_hasDerivAt G hCf hXf hCf0 hZf t)

/-- **The step from the curvature of the read tilt.** For settings `b, β ≥ 0`: if the
    curvature of the read tilt is at most `w` on `[0, 1]`, the comparison of the fine boxes of
    the side `2N` at `β` is at most the comparison of the coarse boxes of the side `N` at `b`,
    less `b` times the slope of that comparison, plus `w / 2`. -/
theorem swapDefect4D_le_of_readCurv {s : G → ℝ} (hs : Continuous s) {b β : ℝ} (hb : 0 ≤ b)
    (hβ : 0 ≤ β) (N : ℕ) [NeZero N] {w : ℝ}
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1, readCurv G s b β N t ≤ w) :
    swapDefect4D G s β (2 * N) ≤ swapDefect4D G s b N - b * defectSlope s b N + w / 2 := by
  obtain ⟨hCh, hXh, hCh0, hZh, hCf, hXf, hCf0, hZf⟩ := read_pair_facts G hs b β N
  have h := two_log_tiltMom_sub_le_of_curvature G hCh hXh hCh0 hZh hCf hXf hCf0 hZf
    (fun t ht ↦ hw t ht)
  have h0 := readDefect_zero G hs hb β N
  have h1 := readDefect_one G s b hβ N
  have hs0 := readShift_zero G hs b β N
  unfold readDefect envDefect at h0 h1
  unfold readShift at hs0
  linarith

/-- **The step from the curvature of the read tilt, with the first-order term paid by the
    reading of the coarse box.** For Wilson's weight of a representation of the dimension `d`,
    settings `b, β ≥ 0` and the coarse side `2N`: if the curvature of the read tilt is at most
    `w` on `[0, 1]`, then with `A = A(b; 2N)` and `c` the number of the links and the squares of
    the slice,

    `A(β; 4N) ≤ A + b · 4N (2d + 1) c · (exp A - 1) + w / 2`. -/
theorem swapDefect4D_le_of_readCurv_of_half_box {d : ℕ} (R : ContUnitaryRep G d) {b β : ℝ}
    (hb : 0 ≤ b) (hβ : 0 ≤ β) (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))]
    {w : ℝ} (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1, readCurv G (charPlaq G R) b β (2 * N) t ≤ w) :
    swapDefect4D G (charPlaq G R) β (2 * (2 * N)) ≤
      swapDefect4D G (charPlaq G R) b (2 * N) +
        b * (4 * (N : ℝ) * (2 * (d : ℝ) + 1) *
          (Fintype.card (Link3D (slice4 N) ⊕ Plaquette3D (slice4 N)) : ℝ) *
          (Real.exp (swapDefect4D G (charPlaq G R) b (2 * N)) - 1)) + w / 2 := by
  have h := swapDefect4D_le_of_readCurv G (continuous_charPlaq G R) hb hβ (2 * N) hw
  have hfirst : -(b * defectSlope (charPlaq G R) b (2 * N)) ≤
      b * (4 * (N : ℝ) * (2 * (d : ℝ) + 1) *
        (Fintype.card (Link3D (slice4 N) ⊕ Plaquette3D (slice4 N)) : ℝ) *
        (Real.exp (swapDefect4D G (charPlaq G R) b (2 * N)) - 1)) := by
    rcases hb.eq_or_lt with hb0 | hbpos
    · rw [← hb0]
      simp
    · have hlo := neg_le_defectSlope_of_half_box G R hbpos N
      have h2 := mul_le_mul_of_nonneg_left hlo hb
      linarith
  linarith

/-- The statement asked at one box, at the depth `j`, for Wilson's weight of a representation
    of the dimension `d` and the coarse side `2N`: a number `w` bounds the curvature of the
    read tilt from `b` to `β` on `[0, 1]`, and
    `deepBar (j + 1) + b · 4N (2d + 1) c · (exp (deepBar (j + 1)) - 1) + w / 2 ≤ 1/45`. -/
def ReadCurvStep {d : ℕ} (R : ContUnitaryRep G d) (b β : ℝ) (j N : ℕ) [NeZero N]
    [NeZero (2 * N)] : Prop :=
  ∃ w : ℝ, deepBar (j + 1) + b * (4 * (N : ℝ) * (2 * (d : ℝ) + 1) *
        (Fintype.card (Link3D (slice4 N) ⊕ Plaquette3D (slice4 N)) : ℝ) *
        (Real.exp (deepBar (j + 1)) - 1)) + w / 2 ≤ 1 / 45 ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, readCurv G (charPlaq G R) b β (2 * N) t ≤ w

/-- **The step at a depth from the curvature of the read tilt.** For settings `b, β ≥ 0`: a
    box of the side `2N` at `b` that reads at most `deepBar (j + 1)`, with `ReadCurvStep`, gives
    the box of the side `4N` at `β` at most `1/45`. -/
theorem swapDefect4D_le_of_readCurvStep {d : ℕ} (R : ContUnitaryRep G d) {b β : ℝ}
    (hb : 0 ≤ b) (hβ : 0 ≤ β) (j N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))]
    (hcold : swapDefect4D G (charPlaq G R) b (2 * N) ≤ deepBar (j + 1))
    (h : ReadCurvStep G R b β j N) :
    swapDefect4D G (charPlaq G R) β (2 * (2 * N)) ≤ 1 / 45 := by
  obtain ⟨w, hbud, hw⟩ := h
  have h1 := swapDefect4D_le_of_readCurv_of_half_box G R hb hβ N hw
  have hF : (0 : ℝ) ≤ 4 * (N : ℝ) * (2 * (d : ℝ) + 1) *
      (Fintype.card (Link3D (slice4 N) ⊕ Plaquette3D (slice4 N)) : ℝ) := by positivity
  have hexp : Real.exp (swapDefect4D G (charPlaq G R) b (2 * N)) - 1 ≤
      Real.exp (deepBar (j + 1)) - 1 := by
    have h3 := Real.exp_le_exp.mpr hcold
    linarith
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hF) hb
  linarith

end TiltZero

/-! ## Part 5. The gap -/

section Simple

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The half side of the step of the stage `k` at the base side `13728` is positive. -/
private lemma stage_half_side_pos (J : ℕ → ℕ) (k : ℕ) :
    0 < 2 ^ J k * (32 * stageSide J 13728 k) :=
  Nat.mul_pos (pow_pos (by norm_num) _)
    (Nat.mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) (le_stageSide J 13728 k)))

/-- **The three conclusions from a bound of the curvature of the read tilt, asked at one box at
    each stage.** Let `(G, L)` be a compact connected simple Lie group, `M > 0` a base side,
    `a_UV > 0` a spacing, `b` a schedule of couplings `b k ≥ 0` that starts in
    `[0, dobrushinColdCeiling d]` and is unbounded above, and `J k` any depths. Suppose that at
    every stage `k`, with `K = 2 ^ J k · (32 · stageSide J 13728 k)`, where the boxes of the
    sides `K` and `2K` at `b k` read at most `deepBar (J k)` and `deepBar (J k + 1)`, the
    statement `ReadCurvStep` holds from `b k` to `b (k + 1)` at the coarse side `2K` and the
    depth `J k`. Then cold boxes exist at unbounded couplings, the datum of the time-slice
    fields along the last cold couplings of the base has the mass gap `(13 / 80) / (M a_UV)`,
    and the last cold couplings tend to infinity. -/
theorem simple_gap_along_lastCold_and_tendsto_of_readCurvStep_at_the_stage_sides
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) (J : ℕ → ℕ) (b : ℕ → ℝ) (hbpos : ∀ k : ℕ, 0 ≤ b k)
    (hb0' : b 0 ≤ dobrushinColdCeiling L.repDim) (hb : ∀ B : ℝ, ∃ k : ℕ, B ≤ b k)
    (hstep : ∀ (k : ℕ) [NeZero (2 ^ J k * (32 * stageSide J 13728 k))]
        [NeZero (2 * (2 ^ J k * (32 * stageSide J 13728 k)))],
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 ^ J k * (32 * stageSide J 13728 k)) ≤
        deepBar (J k) →
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 * (2 ^ J k * (32 * stageSide J 13728 k))) ≤
        deepBar (J k + 1) →
      ReadCurvStep G L.carrier.rep (b k) (b (k + 1)) (J k)
        (2 ^ J k * (32 * stageSide J 13728 k))) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  refine simple_gap_along_lastCold_and_tendsto_of_step_at_the_stage_sides L M ha J b
    (hbpos 0) hb0' hb ?_
  intro k hcoldK hcold
  have hK := stage_half_side_pos J k
  have i1 : NeZero (2 ^ J k * (32 * stageSide J 13728 k)) := ⟨hK.ne'⟩
  have i2 : NeZero (2 * (2 ^ J k * (32 * stageSide J 13728 k))) :=
    ⟨Nat.mul_ne_zero two_ne_zero hK.ne'⟩
  have i3 : NeZero (2 * (2 * (2 ^ J k * (32 * stageSide J 13728 k)))) :=
    ⟨Nat.mul_ne_zero two_ne_zero (Nat.mul_ne_zero two_ne_zero hK.ne')⟩
  have hT := hstep k hcoldK hcold
  exact swapDefect4D_le_of_readCurvStep G L.carrier.rep (hbpos k) (hbpos (k + 1)) (J k)
    (2 ^ J k * (32 * stageSide J 13728 k)) hcold hT

end Simple

end

end Aperanton.FineSquaresUnderTheBlockFieldAndTheSlopeOfTheReadTiltAtTiltZero4D
