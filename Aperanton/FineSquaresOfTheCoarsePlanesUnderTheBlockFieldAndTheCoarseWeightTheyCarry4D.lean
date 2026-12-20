/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FourFineSquaresOfACoarseSquareUnderTheBlockFieldAndTheirConvolution4D

/-!
# The fine squares of the coarse planes under a function of the block field

Namespace
`Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D`.

The four fine squares of one coarse square are carried to that square by the fourfold
convolution of their weights (`integral_four_hol_mul_comp_pathBlockConf`). Here the same is
proved of the fine squares of any number of coarse squares at once, and the weight
`exp (τ s)` on every fine square of the coarse planes is read as a weight of the coarse box.

* `fineQuad f P U`: the product of `f` at the four fine squares of the coarse square `P`, the
  squares of the plane of `P` at the doubled site of `P` and at its three neighbours in the
  plane.
* `conv4 f`: the fourfold convolution `(f ⋆ f) ⋆ (f ⋆ f)`.
* `integral_prod_fineQuad_mul_comp_pathBlockConf`: on a fine box of the doubled sides, for a
  continuous class function `f`, a list `L` of different coarse squares and a continuous `F`
  of the coarse configurations,

  `∫ (∏_{P ∈ L} fineQuad f P U) F (B U) dU = ∫ (∏_{P ∈ L} conv4 f (V_P)) F (V) dV`.

* `integral_prod_univ_fineQuad_mul_comp_pathBlockConf`: the same with every coarse square of
  the coarse box.
* `coarsePlaneSum Nc s U`: the sum of `s` over the four fine squares of every coarse square.
* `convLog s τ b`: the class function `log ((e ⋆ e) ⋆ (e ⋆ e)) + b s`, `e = exp (τ s)`; it is
  continuous (`continuous_convLog`) and a class function (`convLog_conj`).
* `integral_exp_coarsePlaneSum_mul_coarseRead`: the integral over the fine box of
  `exp (τ coarsePlaneSum) · coarseRead` at the setting `b` is Wilson's total of the coarse box
  for the class function `convLog s τ b` at the setting one; `integral_exp_coarsePlaneSum` is
  the case `b = 0`.
* `envDefect_coarsePlaneSum_coarseRead`: the comparison of the two fine boxes of the side
  `2N`, with the coarse weights at `b` read on them and tilted by `τ` times the sum over the
  fine squares of the coarse planes, is `swapDefect4D G (convLog s τ b) 1 N` at every `τ`;
  `two_mul_log_integral_exp_coarsePlaneSum_sub_log` is the case `b = 0`.

The proof of the product statement takes the coarse squares of the list one at a time. The
three inner links of a coarse square that are averaged have the centre of that square as an
end; no corner of a fine square of another coarse square is that centre, so the fine squares
of the other coarse squares do not change under the turns of those links.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D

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
open Aperanton.FourFineSquaresOfACoarseSquareUnderTheBlockFieldAndTheirConvolution4D
open Aperanton.SquaresOfThePathBlockMapAndTheCutOffPartOfTheBlockedLattice4D
  (dblSite4D_shift_shift val_dblSite4D shiftSite4D_apply_of_ne shiftSite4D_inj
    dblSite4D_injective)
open Aperanton.BondMoveDecimation4D (hconv continuous_hconv hconv_conj)
open Aperanton.ComparisonStepFromTheLogarithmsOfTheTwoTotals4D (swapDefect4D_eq_logs)
open Aperanton.DressedBlockedTheory4D (boxHalf4D_double_eq boxFull4D_double_eq)
open Aperanton.Psychrotes (linkMul)
open Aperanton.OneStep4D (NoFeel integral_mul_noFeel)

noncomputable section

/-! ## Part 1. Sites, parities and corners -/

section Sites

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]

/-- Two planes agree, or one direction of the first is no direction of the second. -/
private lemma plane_cases {a b α β : Fin 4} (hab : a < b) (hαβ : α < β) :
    (α = a ∧ β = b) ∨ (a ≠ α ∧ a ≠ β) ∨ (b ≠ α ∧ b ≠ β) := by
  by_cases h1 : a = α
  · by_cases h2 : b = β
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr (Or.inr ⟨fun h3 ↦ ne_of_lt hab (h1.trans h3.symm), h2⟩)
  · by_cases h2 : a = β
    · refine Or.inr (Or.inr ⟨fun h3 ↦ ?_, fun h3 ↦ ne_of_lt hab (h2.trans h3.symm)⟩)
      rw [h3, h2] at hab
      exact lt_asymm hab hαβ
    · exact Or.inr (Or.inl ⟨h1, h2⟩)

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
private lemma par_self (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nf) (μ : Fin 4) :
    ((shiftSite4D x μ) μ).val % 2 = ((x μ).val + 1) % 2 := by
  have hpos : 0 < Nc μ := Nat.pos_of_ne_zero (NeZero.ne (Nc μ))
  have h2 := hNf μ
  have : Fact (1 < Nf μ) := ⟨by omega⟩
  have : NeZero (Nf μ) := ⟨by omega⟩
  rw [shift_self, ZMod.val_add, ZMod.val_one]
  exact Nat.mod_mod_of_dvd _ ⟨Nc μ, h2⟩

/-- The same with a number added. -/
private lemma par_self_add (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nf) (μ : Fin 4)
    (k : ℕ) : (((shiftSite4D x μ) μ).val + k) % 2 = ((x μ).val + (k + 1)) % 2 := by
  have h := par_self hNf x μ
  omega

/-- Two sites with a coordinate of different parity are different. -/
private lemma ne_of_even_odd {e c : Site4D Nf} (ρ : Fin 4) (he : (e ρ).val % 2 = 0)
    (hc : (c ρ).val % 2 = 1) : e ≠ c := fun h ↦ by
  rw [h] at he
  omega

/-- Two links of different directions are different. -/
private lemma link_dir_ne {s t : Site4D Nf} {μ ν : Fin 4} (h : μ ≠ ν) :
    ((s, μ) : Link4D Nf) ≠ (t, ν) := fun e ↦ h (Prod.ext_iff.mp e).2

/-- Two links at sites with a different coordinate are different. -/
private lemma link_site_ne {s t : Site4D Nf} (μ ν : Fin 4) {ρ : Fin 4} (h : s ρ ≠ t ρ) :
    ((s, μ) : Link4D Nf) ≠ (t, ν) := fun e ↦ h (congrFun (Prod.ext_iff.mp e).1 ρ)

/-- **A square with no corner at a site does not change under the turns of a link that has
    that site as an end.** -/
private lemma hol_linkMul_of_corners {G : Type*} [Group G] {y c : Site4D Nf} {α β : Fin 4}
    (hαβ : α < β) {ℓ : Link4D Nf} (hℓ : ℓ.1 = c ∨ shiftSite4D ℓ.1 ℓ.2 = c) (h1 : y ≠ c)
    (h2 : shiftSite4D y α ≠ c) (h3 : shiftSite4D y β ≠ c)
    (h4 : shiftSite4D (shiftSite4D y α) β ≠ c) (g : G) (U : Link4D Nf → G) :
    plaquetteHolonomy4D (linkMul ℓ g U) (y, ⟨(α, β), hαβ⟩) =
      plaquetteHolonomy4D U (y, ⟨(α, β), hαβ⟩) := by
  have hne : α ≠ β := ne_of_lt hαβ
  refine plaquetteHolonomy4D_linkMul_of_ne ℓ g U _ ?_ ?_ ?_ ?_
  · intro e
    rcases hℓ with h | h
    · rw [← e] at h
      exact h1 h
    · rw [← e] at h
      exact h2 h
  · intro e
    rcases hℓ with h | h
    · rw [← e] at h
      exact h2 h
    · rw [← e] at h
      exact h4 h
  · intro e
    rcases hℓ with h | h
    · rw [← e] at h
      exact h3 h
    · rw [← e] at h
      refine h4 ?_
      rw [shiftSite4D_comm y hne]
      exact h
  · intro e
    rcases hℓ with h | h
    · rw [← e] at h
      exact h1 h
    · rw [← e] at h
      exact h3 h

/-- The four squares of a loop of side two at a site with an even coordinate `ρ` across its
    plane do not change under the turns of a link that has, as an end, a site with an odd
    coordinate `ρ`. -/
private lemma quad_noFeel_off {G : Type*} [Group G] (c d' : Site4D Nf) {α β ρ : Fin 4}
    (hαβ : α < β) (hρα : ρ ≠ α) (hρβ : ρ ≠ β) (hc : (c ρ).val % 2 = 1)
    (hd' : (d' ρ).val % 2 = 0) (f : G → ℝ) {ℓ : Link4D Nf}
    (hℓ : ℓ.1 = c ∨ shiftSite4D ℓ.1 ℓ.2 = c) (g : G) (U : Link4D Nf → G) :
    f (plaquetteHolonomy4D (linkMul ℓ g U) (d', ⟨(α, β), hαβ⟩)) *
          f (plaquetteHolonomy4D (linkMul ℓ g U) (shiftSite4D d' α, ⟨(α, β), hαβ⟩)) *
        (f (plaquetteHolonomy4D (linkMul ℓ g U) (shiftSite4D d' β, ⟨(α, β), hαβ⟩)) *
          f (plaquetteHolonomy4D (linkMul ℓ g U)
            (shiftSite4D (shiftSite4D d' α) β, ⟨(α, β), hαβ⟩))) =
      f (plaquetteHolonomy4D U (d', ⟨(α, β), hαβ⟩)) *
          f (plaquetteHolonomy4D U (shiftSite4D d' α, ⟨(α, β), hαβ⟩)) *
        (f (plaquetteHolonomy4D U (shiftSite4D d' β, ⟨(α, β), hαβ⟩)) *
          f (plaquetteHolonomy4D U (shiftSite4D (shiftSite4D d' α) β, ⟨(α, β), hαβ⟩))) := by
  have key : ∀ y : Site4D Nf, y ≠ c → shiftSite4D y α ≠ c → shiftSite4D y β ≠ c →
      shiftSite4D (shiftSite4D y α) β ≠ c →
      plaquetteHolonomy4D (linkMul ℓ g U) (y, ⟨(α, β), hαβ⟩) =
        plaquetteHolonomy4D U (y, ⟨(α, β), hαβ⟩) :=
    fun y h1 h2 h3 h4 ↦ hol_linkMul_of_corners hαβ hℓ h1 h2 h3 h4 g U
  have m11 : d' ≠ c := ne_of_even_odd ρ hd' hc
  have m12 : shiftSite4D d' α ≠ c := ne_of_even_odd ρ (by
    simp only [shiftSite4D_apply_of_ne _ hρα]
    exact hd') hc
  have m13 : shiftSite4D d' β ≠ c := ne_of_even_odd ρ (by
    simp only [shiftSite4D_apply_of_ne _ hρβ]
    exact hd') hc
  have m14 : shiftSite4D (shiftSite4D d' α) β ≠ c := ne_of_even_odd ρ (by
    simp only [shiftSite4D_apply_of_ne _ hρα, shiftSite4D_apply_of_ne _ hρβ]
    exact hd') hc
  have m22 : shiftSite4D (shiftSite4D d' α) α ≠ c := ne_of_even_odd ρ (by
    simp only [shiftSite4D_apply_of_ne _ hρα]
    exact hd') hc
  have m24 : shiftSite4D (shiftSite4D (shiftSite4D d' α) α) β ≠ c := ne_of_even_odd ρ (by
    simp only [shiftSite4D_apply_of_ne _ hρα, shiftSite4D_apply_of_ne _ hρβ]
    exact hd') hc
  have m32 : shiftSite4D (shiftSite4D d' β) α ≠ c := ne_of_even_odd ρ (by
    simp only [shiftSite4D_apply_of_ne _ hρα, shiftSite4D_apply_of_ne _ hρβ]
    exact hd') hc
  have m33 : shiftSite4D (shiftSite4D d' β) β ≠ c := ne_of_even_odd ρ (by
    simp only [shiftSite4D_apply_of_ne _ hρβ]
    exact hd') hc
  have m34 : shiftSite4D (shiftSite4D (shiftSite4D d' β) α) β ≠ c := ne_of_even_odd ρ (by
    simp only [shiftSite4D_apply_of_ne _ hρα, shiftSite4D_apply_of_ne _ hρβ]
    exact hd') hc
  have m42 : shiftSite4D (shiftSite4D (shiftSite4D d' α) β) α ≠ c := ne_of_even_odd ρ (by
    simp only [shiftSite4D_apply_of_ne _ hρα, shiftSite4D_apply_of_ne _ hρβ]
    exact hd') hc
  have m43 : shiftSite4D (shiftSite4D (shiftSite4D d' α) β) β ≠ c := ne_of_even_odd ρ (by
    simp only [shiftSite4D_apply_of_ne _ hρα, shiftSite4D_apply_of_ne _ hρβ]
    exact hd') hc
  have m44 : shiftSite4D (shiftSite4D (shiftSite4D (shiftSite4D d' α) β) α) β ≠ c :=
    ne_of_even_odd ρ (by
      simp only [shiftSite4D_apply_of_ne _ hρα, shiftSite4D_apply_of_ne _ hρβ]
      exact hd') hc
  rw [key d' m11 m12 m13 m14, key _ m12 m22 m14 m24, key _ m13 m32 m33 m34,
    key _ m14 m42 m43 m44]

/-- The four squares of a loop of side two at an even site do not change under the turns of a
    link that has, as an end, the centre of another loop of side two of the same plane. -/
private lemma quad_noFeel_same {G : Type*} [Group G] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (d d' : Site4D Nf) {α β : Fin 4} (hαβ : α < β) (hda : (d α).val % 2 = 0)
    (hdb : (d β).val % 2 = 0) (hda' : (d' α).val % 2 = 0) (hdb' : (d' β).val % 2 = 0)
    (hdd : d' ≠ d) (f : G → ℝ) {ℓ : Link4D Nf}
    (hℓ : ℓ.1 = shiftSite4D (shiftSite4D d α) β ∨
      shiftSite4D ℓ.1 ℓ.2 = shiftSite4D (shiftSite4D d α) β) (g : G) (U : Link4D Nf → G) :
    f (plaquetteHolonomy4D (linkMul ℓ g U) (d', ⟨(α, β), hαβ⟩)) *
          f (plaquetteHolonomy4D (linkMul ℓ g U) (shiftSite4D d' α, ⟨(α, β), hαβ⟩)) *
        (f (plaquetteHolonomy4D (linkMul ℓ g U) (shiftSite4D d' β, ⟨(α, β), hαβ⟩)) *
          f (plaquetteHolonomy4D (linkMul ℓ g U)
            (shiftSite4D (shiftSite4D d' α) β, ⟨(α, β), hαβ⟩))) =
      f (plaquetteHolonomy4D U (d', ⟨(α, β), hαβ⟩)) *
          f (plaquetteHolonomy4D U (shiftSite4D d' α, ⟨(α, β), hαβ⟩)) *
        (f (plaquetteHolonomy4D U (shiftSite4D d' β, ⟨(α, β), hαβ⟩)) *
          f (plaquetteHolonomy4D U (shiftSite4D (shiftSite4D d' α) β, ⟨(α, β), hαβ⟩))) := by
  have hne : α ≠ β := ne_of_lt hαβ
  have hca : ((shiftSite4D (shiftSite4D d α) β) α).val % 2 = 1 := by
    rw [shiftSite4D_apply_of_ne _ hne]
    have h := par_self hNf d α
    omega
  have hcb : ((shiftSite4D (shiftSite4D d α) β) β).val % 2 = 1 := by
    have h := par_self hNf (shiftSite4D d α) β
    rw [shiftSite4D_apply_of_ne _ hne.symm] at h
    omega
  have hcen : shiftSite4D (shiftSite4D d' α) β ≠ shiftSite4D (shiftSite4D d α) β :=
    fun h ↦ hdd (shiftSite4D_inj α (shiftSite4D_inj β h))
  have hcen' : shiftSite4D (shiftSite4D d' β) α ≠ shiftSite4D (shiftSite4D d α) β :=
    fun h ↦ hcen (by
      rw [shiftSite4D_comm d' hne]
      exact h)
  obtain ⟨c, hc⟩ : ∃ c : Site4D Nf, c = shiftSite4D (shiftSite4D d α) β := ⟨_, rfl⟩
  rw [← hc] at hℓ hca hcb hcen hcen'
  have key : ∀ y : Site4D Nf, y ≠ c → shiftSite4D y α ≠ c → shiftSite4D y β ≠ c →
      shiftSite4D (shiftSite4D y α) β ≠ c →
      plaquetteHolonomy4D (linkMul ℓ g U) (y, ⟨(α, β), hαβ⟩) =
        plaquetteHolonomy4D U (y, ⟨(α, β), hαβ⟩) :=
    fun y h1 h2 h3 h4 ↦ hol_linkMul_of_corners hαβ hℓ h1 h2 h3 h4 g U
  have n11 : d' ≠ c := ne_of_even_odd α hda' hca
  have n12 : shiftSite4D d' α ≠ c := ne_of_even_odd β (by
    simp only [shiftSite4D_apply_of_ne _ hne.symm]
    exact hdb') hcb
  have n13 : shiftSite4D d' β ≠ c := ne_of_even_odd α (by
    simp only [shiftSite4D_apply_of_ne _ hne]
    exact hda') hca
  have n22 : shiftSite4D (shiftSite4D d' α) α ≠ c := ne_of_even_odd α (by
    simp only [par_self hNf, par_self_add hNf]
    omega) hca
  have n24 : shiftSite4D (shiftSite4D (shiftSite4D d' α) α) β ≠ c := ne_of_even_odd α (by
    simp only [shiftSite4D_apply_of_ne _ hne, par_self hNf, par_self_add hNf]
    omega) hca
  have n33 : shiftSite4D (shiftSite4D d' β) β ≠ c := ne_of_even_odd α (by
    simp only [shiftSite4D_apply_of_ne _ hne]
    exact hda') hca
  have n34 : shiftSite4D (shiftSite4D (shiftSite4D d' β) α) β ≠ c := ne_of_even_odd β (by
    simp only [par_self hNf, par_self_add hNf, shiftSite4D_apply_of_ne _ hne.symm]
    omega) hcb
  have n42 : shiftSite4D (shiftSite4D (shiftSite4D d' α) β) α ≠ c := ne_of_even_odd α (by
    simp only [par_self hNf, par_self_add hNf, shiftSite4D_apply_of_ne _ hne]
    omega) hca
  have n43 : shiftSite4D (shiftSite4D (shiftSite4D d' α) β) β ≠ c := ne_of_even_odd β (by
    simp only [par_self hNf, par_self_add hNf, shiftSite4D_apply_of_ne _ hne.symm]
    omega) hcb
  have n44 : shiftSite4D (shiftSite4D (shiftSite4D (shiftSite4D d' α) β) α) β ≠ c :=
    ne_of_even_odd α (by
      simp only [shiftSite4D_apply_of_ne _ hne, par_self hNf, par_self_add hNf]
      omega) hca
  rw [key d' n11 n12 n13 hcen, key _ n12 n22 hcen n24, key _ n13 hcen' n33 n34,
    key _ hcen n42 n43 n44]

end Sites

/-! ## Part 2. Four squares on twelve links, with a factor that does not feel three of them -/

section Core

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {Nf : Fin 4 → ℕ}

/-- The statement of `integral_four_hol_mul_comp_pathBlockConf` on twelve links, with any
    continuous factor `W` that does not change under the turns of the three inner links that
    are averaged; the coarse square is written as the loop of side two. -/
private lemma four_core_rest [∀ μ, NeZero (Nf μ)]
    {f₀₀ f₁₀ f₀₁ f₁₁ : G → ℝ} (h₀₀ : Continuous f₀₀) (h₁₀ : Continuous f₁₀)
    (h₀₁ : Continuous f₀₁) (h₁₁ : Continuous f₁₁)
    (c₀₀ : ∀ g u : G, f₀₀ (g * u * g⁻¹) = f₀₀ u) (c₁₀ : ∀ g u : G, f₁₀ (g * u * g⁻¹) = f₁₀ u)
    (c₀₁ : ∀ g u : G, f₀₁ (g * u * g⁻¹) = f₀₁ u) (c₁₁ : ∀ g u : G, f₁₁ (g * u * g⁻¹) = f₁₁ u)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W)
    (p₀₀ p₁₀ p₀₁ p₁₁ : Plaquette4D Nf)
    (a1 a2 b1 b2 c1 c2 d1 d2 ma1 ma2 mb1 mb2 : Link4D Nf)
    (H00 : ∀ U : Link4D Nf → G,
      plaquetteHolonomy4D U p₀₀ = U a1 * U mb1 * (U ma1)⁻¹ * (U d1)⁻¹)
    (H10 : ∀ U : Link4D Nf → G,
      plaquetteHolonomy4D U p₁₀ = U a2 * U b1 * (U ma2)⁻¹ * (U mb1)⁻¹)
    (H01 : ∀ U : Link4D Nf → G,
      plaquetteHolonomy4D U p₀₁ = U ma1 * U mb2 * (U c1)⁻¹ * (U d2)⁻¹)
    (H11 : ∀ U : Link4D Nf → G,
      plaquetteHolonomy4D U p₁₁ = U ma2 * U b2 * (U c2)⁻¹ * (U mb2)⁻¹)
    (nA : a1 ≠ mb1 ∧ a2 ≠ mb1 ∧ b1 ≠ mb1 ∧ b2 ≠ mb1 ∧ c1 ≠ mb1 ∧ c2 ≠ mb1 ∧ d1 ≠ mb1 ∧
      d2 ≠ mb1 ∧ ma1 ≠ mb1 ∧ ma2 ≠ mb1 ∧ mb2 ≠ mb1)
    (nB : a1 ≠ mb2 ∧ a2 ≠ mb2 ∧ b1 ≠ mb2 ∧ b2 ≠ mb2 ∧ c1 ≠ mb2 ∧ c2 ≠ mb2 ∧ d1 ≠ mb2 ∧
      d2 ≠ mb2 ∧ ma1 ≠ mb2 ∧ ma2 ≠ mb2)
    (nC : a1 ≠ ma1 ∧ a2 ≠ ma1 ∧ b1 ≠ ma1 ∧ b2 ≠ ma1 ∧ c1 ≠ ma1 ∧ c2 ≠ ma1 ∧ d1 ≠ ma1 ∧
      d2 ≠ ma1 ∧ ma2 ≠ ma1)
    (wA : NoFeel mb1 W) (wB : NoFeel mb2 W) (wC : NoFeel ma1 W) :
    ∫ U : Link4D Nf → G,
        f₀₀ (plaquetteHolonomy4D U p₀₀) * f₁₀ (plaquetteHolonomy4D U p₁₀) *
          (f₀₁ (plaquetteHolonomy4D U p₀₁) * f₁₁ (plaquetteHolonomy4D U p₁₁) * W U)
        ∂(linkHaar4D G Nf) =
      ∫ U : Link4D Nf → G,
        hconv G (hconv G f₁₀ f₀₀) (hconv G f₁₁ f₀₁)
            (U a1 * U a2 * (U b1 * U b2) * (U c1 * U c2)⁻¹ * (U d1 * U d2)⁻¹) * W U
          ∂(linkHaar4D G Nf) := by
  obtain ⟨A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11⟩ := nA
  obtain ⟨B1, B2, B3, B4, B5, B6, B7, B8, B9, B10⟩ := nB
  obtain ⟨C1, C2, C3, C4, C5, C6, C7, C8, C9⟩ := nC
  have hgb : Continuous (hconv G f₁₀ f₀₀) := continuous_hconv G h₁₀ h₀₀
  have hgt : Continuous (hconv G f₁₁ f₀₁) := continuous_hconv G h₁₁ h₀₁
  have hcb : ∀ g u : G, hconv G f₁₀ f₀₀ (g * u * g⁻¹) = hconv G f₁₀ f₀₀ u :=
    hconv_conj G c₁₀ c₀₀
  have hct : ∀ g u : G, hconv G f₁₁ f₀₁ (g * u * g⁻¹) = hconv G f₁₁ f₀₁ u :=
    hconv_conj G c₁₁ c₀₁
  have hΦc : ∀ g u : G, hconv G (hconv G f₁₀ f₀₀) (hconv G f₁₁ f₀₁) (g * u * g⁻¹) =
      hconv G (hconv G f₁₀ f₀₀) (hconv G f₁₁ f₀₁) u := hconv_conj G hcb hct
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
      f₀₁ (plaquetteHolonomy4D U p₀₁) * f₁₁ (plaquetteHolonomy4D U p₁₁) * W U) :=
    ((h₀₁.comp (continuous_plaquetteHolonomy4D G p₀₁)).mul
      (h₁₁.comp (continuous_plaquetteHolonomy4D G p₁₁))).mul hW
  have hWAn : NoFeel mb1 (fun U : Link4D Nf → G ↦
      f₀₁ (plaquetteHolonomy4D U p₀₁) * f₁₁ (plaquetteHolonomy4D U p₁₁) * W U) :=
    fun c U ↦ by
      simp only [H01, H11, wA c U, linkMul, A9, A11, A5, A8, A10, A4, A6, ↓reduceIte]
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
        (f₀₁ (plaquetteHolonomy4D U p₀₁) * f₁₁ (plaquetteHolonomy4D U p₁₁) * W U) =
      f₀₁ (plaquetteHolonomy4D U p₀₁) * f₁₁ (plaquetteHolonomy4D U p₁₁) *
        (hconv G f₁₀ f₀₀ (U a1 * (U a2 * U b1 * (U ma2)⁻¹) * ((U ma1)⁻¹ * (U d1)⁻¹)) *
          W U) := fun U ↦ by
    rw [eA U]
    ring
  -- the second inner link, shared by the squares `p₀₁` and `p₁₁`
  have hΨB : Continuous (fun U : Link4D Nf → G ↦
      f₀₁ (plaquetteHolonomy4D U p₀₁) * f₁₁ (plaquetteHolonomy4D U p₁₁)) :=
    (h₀₁.comp (continuous_plaquetteHolonomy4D G p₀₁)).mul
      (h₁₁.comp (continuous_plaquetteHolonomy4D G p₁₁))
  have hWB : Continuous (fun U : Link4D Nf → G ↦
      hconv G f₁₀ f₀₀ (U a1 * (U a2 * U b1 * (U ma2)⁻¹) * ((U ma1)⁻¹ * (U d1)⁻¹)) *
        W U) := (hgb.comp hRb).mul hW
  have hWBn : NoFeel mb2 (fun U : Link4D Nf → G ↦
      hconv G f₁₀ f₀₀ (U a1 * (U a2 * U b1 * (U ma2)⁻¹) * ((U ma1)⁻¹ * (U d1)⁻¹)) *
        W U) := fun c U ↦ by
    simp only [wB c U, linkMul, B1, B2, B3, B10, B9, B7, ↓reduceIte]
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
          W U) =
      hconv G f₁₁ f₀₁ (U ma1 * (U ma2 * U b2 * (U c2)⁻¹) * ((U c1)⁻¹ * (U d2)⁻¹)) *
          hconv G f₁₀ f₀₀ (U a1 * (U a2 * U b1 * (U ma2)⁻¹) * ((U ma1)⁻¹ * (U d1)⁻¹)) *
        W U := fun U ↦ by
    rw [eB U]
    ring
  -- the third inner link, shared by the two rectangles
  have hΨC : Continuous (fun U : Link4D Nf → G ↦
      hconv G f₁₁ f₀₁ (U ma1 * (U ma2 * U b2 * (U c2)⁻¹) * ((U c1)⁻¹ * (U d2)⁻¹)) *
        hconv G f₁₀ f₀₀ (U a1 * (U a2 * U b1 * (U ma2)⁻¹) * ((U ma1)⁻¹ * (U d1)⁻¹))) :=
    (hgt.comp hRt).mul (hgb.comp hRb)
  have eC : ∀ U : Link4D Nf → G,
      ∫ c : G,
          hconv G f₁₁ f₀₁ (linkMul ma1 c U ma1 *
              (linkMul ma1 c U ma2 * linkMul ma1 c U b2 * (linkMul ma1 c U c2)⁻¹) *
              ((linkMul ma1 c U c1)⁻¹ * (linkMul ma1 c U d2)⁻¹)) *
            hconv G f₁₀ f₀₀ (linkMul ma1 c U a1 *
              (linkMul ma1 c U a2 * linkMul ma1 c U b1 * (linkMul ma1 c U ma2)⁻¹) *
              ((linkMul ma1 c U ma1)⁻¹ * (linkMul ma1 c U d1)⁻¹)) ∂(probHaar G) =
        hconv G (hconv G f₁₀ f₀₀) (hconv G f₁₁ f₀₁)
          (U a1 * U a2 * (U b1 * U b2) * (U c1 * U c2)⁻¹ * (U d1 * U d2)⁻¹) := fun U ↦ by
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
          (U a1 * U a2 * (U b1 * U b2) * (U c1 * U c2)⁻¹ * (U d1 * U d2)⁻¹) := by
      rw [← hΦc (U d1)⁻¹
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
              ((linkMul ma1 c U ma1)⁻¹ * (linkMul ma1 c U d1)⁻¹)) ∂(probHaar G)) * W U =
      hconv G (hconv G f₁₀ f₀₀) (hconv G f₁₁ f₀₁)
          (U a1 * U a2 * (U b1 * U b2) * (U c1 * U c2)⁻¹ * (U d1 * U d2)⁻¹) * W U :=
    fun U ↦ by
      rw [eC U]
  calc ∫ U : Link4D Nf → G,
        f₀₀ (plaquetteHolonomy4D U p₀₀) * f₁₀ (plaquetteHolonomy4D U p₁₀) *
          (f₀₁ (plaquetteHolonomy4D U p₀₁) * f₁₁ (plaquetteHolonomy4D U p₁₁) * W U)
        ∂(linkHaar4D G Nf)
      = ∫ U : Link4D Nf → G,
          (∫ c : G, f₀₀ (plaquetteHolonomy4D (linkMul mb1 c U) p₀₀) *
            f₁₀ (plaquetteHolonomy4D (linkMul mb1 c U) p₁₀) ∂(probHaar G)) *
          (f₀₁ (plaquetteHolonomy4D U p₀₁) * f₁₁ (plaquetteHolonomy4D U p₁₁) * W U)
          ∂(linkHaar4D G Nf) :=
        integral_mul_noFeel mb1 hΨA hWA hWAn
    _ = ∫ U : Link4D Nf → G,
          f₀₁ (plaquetteHolonomy4D U p₀₁) * f₁₁ (plaquetteHolonomy4D U p₁₁) *
            (hconv G f₁₀ f₀₀ (U a1 * (U a2 * U b1 * (U ma2)⁻¹) * ((U ma1)⁻¹ * (U d1)⁻¹)) *
              W U) ∂(linkHaar4D G Nf) :=
        integral_congr_ae (Filter.Eventually.of_forall sA)
    _ = ∫ U : Link4D Nf → G,
          (∫ c : G, f₀₁ (plaquetteHolonomy4D (linkMul mb2 c U) p₀₁) *
            f₁₁ (plaquetteHolonomy4D (linkMul mb2 c U) p₁₁) ∂(probHaar G)) *
          (hconv G f₁₀ f₀₀ (U a1 * (U a2 * U b1 * (U ma2)⁻¹) * ((U ma1)⁻¹ * (U d1)⁻¹)) *
            W U) ∂(linkHaar4D G Nf) :=
        integral_mul_noFeel mb2 hΨB hWB hWBn
    _ = ∫ U : Link4D Nf → G,
          hconv G f₁₁ f₀₁ (U ma1 * (U ma2 * U b2 * (U c2)⁻¹) * ((U c1)⁻¹ * (U d2)⁻¹)) *
              hconv G f₁₀ f₀₀
                (U a1 * (U a2 * U b1 * (U ma2)⁻¹) * ((U ma1)⁻¹ * (U d1)⁻¹)) *
            W U ∂(linkHaar4D G Nf) :=
        integral_congr_ae (Filter.Eventually.of_forall sB)
    _ = ∫ U : Link4D Nf → G,
          (∫ c : G,
            hconv G f₁₁ f₀₁ (linkMul ma1 c U ma1 *
                (linkMul ma1 c U ma2 * linkMul ma1 c U b2 * (linkMul ma1 c U c2)⁻¹) *
                ((linkMul ma1 c U c1)⁻¹ * (linkMul ma1 c U d2)⁻¹)) *
              hconv G f₁₀ f₀₀ (linkMul ma1 c U a1 *
                (linkMul ma1 c U a2 * linkMul ma1 c U b1 * (linkMul ma1 c U ma2)⁻¹) *
                ((linkMul ma1 c U ma1)⁻¹ * (linkMul ma1 c U d1)⁻¹)) ∂(probHaar G)) *
            W U ∂(linkHaar4D G Nf) :=
        integral_mul_noFeel ma1 hΨC hW wC
    _ = ∫ U : Link4D Nf → G,
          hconv G (hconv G f₁₀ f₀₀) (hconv G f₁₁ f₀₁)
              (U a1 * U a2 * (U b1 * U b2) * (U c1 * U c2)⁻¹ * (U d1 * U d2)⁻¹) * W U
            ∂(linkHaar4D G Nf) :=
        integral_congr_ae (Filter.Eventually.of_forall sC)

end Core

/-! ## Part 3. The fine squares of the coarse squares of a list -/

section Planes

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]

/-- The product of a function at the four fine squares of a coarse square: the squares of the
    plane of `P` at the doubled site of `P` and at its three neighbours in the plane. -/
def fineQuad (f : G → ℝ) (P : Plaquette4D Nc) (U : Link4D Nf → G) : ℝ :=
  f (plaquetteHolonomy4D U (dblSite4D P.1, P.2)) *
      f (plaquetteHolonomy4D U (shiftSite4D (dblSite4D P.1) P.2.1.1, P.2)) *
    (f (plaquetteHolonomy4D U (shiftSite4D (dblSite4D P.1) P.2.1.2, P.2)) *
      f (plaquetteHolonomy4D U
        (shiftSite4D (shiftSite4D (dblSite4D P.1) P.2.1.1) P.2.1.2, P.2)))

/-- The fourfold convolution `(f ⋆ f) ⋆ (f ⋆ f)` of the normalised Haar measure. -/
def conv4 (f : G → ℝ) : G → ℝ := hconv G (hconv G f f) (hconv G f f)

omit [T2Space G] in
/-- The fourfold convolution of a continuous function is continuous. -/
private lemma continuous_conv4 {f : G → ℝ} (hf : Continuous f) : Continuous (conv4 f) :=
  continuous_hconv G (continuous_hconv G hf hf) (continuous_hconv G hf hf)

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] [∀ μ, NeZero (Nc μ)] in
/-- The product of a continuous function at the four fine squares of a coarse square is
    continuous. -/
private lemma continuous_fineQuad {f : G → ℝ} (hf : Continuous f) (P : Plaquette4D Nc) :
    Continuous (fineQuad (Nf := Nf) f P) := by
  unfold fineQuad
  exact ((hf.comp (continuous_plaquetteHolonomy4D G _)).mul
    (hf.comp (continuous_plaquetteHolonomy4D G _))).mul
    ((hf.comp (continuous_plaquetteHolonomy4D G _)).mul
      (hf.comp (continuous_plaquetteHolonomy4D G _)))

/-- One loop of side two at any fine site, with a factor that does not feel three of its
    inner links. -/
private lemma quad_rest [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {f : G → ℝ} (hf : Continuous f) (hfc : ∀ g u : G, f (g * u * g⁻¹) = f u)
    (d : Site4D Nf) {a b : Fin 4} (hab : a < b) {W : (Link4D Nf → G) → ℝ}
    (hW : Continuous W) (wA : NoFeel ((shiftSite4D d a, b) : Link4D Nf) W)
    (wB : NoFeel ((shiftSite4D (shiftSite4D d a) b, b) : Link4D Nf) W)
    (wC : NoFeel ((shiftSite4D d b, a) : Link4D Nf) W) :
    ∫ U : Link4D Nf → G,
        f (plaquetteHolonomy4D U (d, ⟨(a, b), hab⟩)) *
            f (plaquetteHolonomy4D U (shiftSite4D d a, ⟨(a, b), hab⟩)) *
          (f (plaquetteHolonomy4D U (shiftSite4D d b, ⟨(a, b), hab⟩)) *
              f (plaquetteHolonomy4D U (shiftSite4D (shiftSite4D d a) b, ⟨(a, b), hab⟩)) *
            W U) ∂(linkHaar4D G Nf) =
      ∫ U : Link4D Nf → G,
        conv4 f (U (d, a) * U (shiftSite4D d a, a) *
            (U (shiftSite4D (shiftSite4D d a) a, b) *
              U (shiftSite4D (shiftSite4D (shiftSite4D d a) a) b, b)) *
            (U (shiftSite4D (shiftSite4D d b) b, a) *
              U (shiftSite4D (shiftSite4D (shiftSite4D d b) b) a, a))⁻¹ *
            (U (d, b) * U (shiftSite4D d b, b))⁻¹) * W U ∂(linkHaar4D G Nf) := by
  have hne : a ≠ b := ne_of_lt hab
  unfold conv4
  have E5 : shiftSite4D (shiftSite4D d b) a = shiftSite4D (shiftSite4D d a) b :=
    (shiftSite4D_comm d hne).symm
  have E3 : shiftSite4D (shiftSite4D (shiftSite4D d a) b) a =
      shiftSite4D (shiftSite4D (shiftSite4D d a) a) b :=
    shiftSite4D_comm (shiftSite4D d a) hne.symm
  have E4 : shiftSite4D (shiftSite4D (shiftSite4D d a) b) b =
      shiftSite4D (shiftSite4D (shiftSite4D d b) b) a := by
    rw [shiftSite4D_comm d hne, shiftSite4D_comm (shiftSite4D d b) hne]
  refine four_core_rest hf hf hf hf hfc hfc hfc hfc hW _ _ _ _
    (d, a) (shiftSite4D d a, a)
    (shiftSite4D (shiftSite4D d a) a, b) (shiftSite4D (shiftSite4D (shiftSite4D d a) a) b, b)
    (shiftSite4D (shiftSite4D d b) b, a) (shiftSite4D (shiftSite4D (shiftSite4D d b) b) a, a)
    (d, b) (shiftSite4D d b, b)
    (shiftSite4D d b, a) (shiftSite4D (shiftSite4D d a) b, a)
    (shiftSite4D d a, b) (shiftSite4D (shiftSite4D d a) b, b)
    (fun U ↦ rfl) (fun U ↦ rfl) ?_ ?_ ?_ ?_ ?_ wA wB wC
  · intro U
    simp only [plaquetteHolonomy4D]
    rw [E5]
  · intro U
    simp only [plaquetteHolonomy4D]
    rw [E3, E4]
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

/-- The parity of a coordinate of a doubled site. -/
private lemma dbl_even (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (X : Site4D Nc) (ρ : Fin 4) :
    ((dblSite4D (Nf := Nf) X) ρ).val % 2 = 0 := by
  rw [val_dblSite4D hNf X ρ]
  omega

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- The four fine squares of a coarse square do not change under the turns of a link that
    has, as an end, the centre of another coarse square. -/
private lemma fineQuad_noFeel (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (f : G → ℝ)
    {X X' : Site4D Nc} {a b α β : Fin 4} (hab : a < b) (hαβ : α < β)
    (hne : ((X', ⟨(α, β), hαβ⟩) : Plaquette4D Nc) ≠ (X, ⟨(a, b), hab⟩)) {ℓ : Link4D Nf}
    (hℓ : ℓ.1 = shiftSite4D (shiftSite4D (dblSite4D X) a) b ∨
      shiftSite4D ℓ.1 ℓ.2 = shiftSite4D (shiftSite4D (dblSite4D X) a) b) :
    NoFeel ℓ (fineQuad (Nf := Nf) f (X', ⟨(α, β), hαβ⟩)) := fun g U ↦ by
  have hab' : a ≠ b := ne_of_lt hab
  rcases plane_cases hab hαβ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1
    subst h2
    have hdd : dblSite4D (Nf := Nf) X' ≠ dblSite4D X := fun h ↦
      hne (by rw [dblSite4D_injective hNf h])
    exact quad_noFeel_same hNf (dblSite4D X) (dblSite4D X') hαβ (dbl_even hNf X α)
      (dbl_even hNf X β) (dbl_even hNf X' α) (dbl_even hNf X' β) hdd f hℓ g U
  · have hca : ((shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) X) a) b) a).val % 2 = 1 := by
      rw [shiftSite4D_apply_of_ne _ hab']
      have h := par_self hNf (dblSite4D (Nf := Nf) X) a
      have h0 := dbl_even (Nf := Nf) hNf X a
      omega
    exact quad_noFeel_off _ (dblSite4D X') hαβ h1 h2 hca (dbl_even hNf X' a) f hℓ g U
  · have hcb : ((shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) X) a) b) b).val % 2 = 1 := by
      have h := par_self hNf (shiftSite4D (dblSite4D (Nf := Nf) X) a) b
      rw [shiftSite4D_apply_of_ne _ hab'.symm] at h
      have h0 := dbl_even (Nf := Nf) hNf X b
      omega
    exact quad_noFeel_off _ (dblSite4D X') hαβ h1 h2 hcb (dbl_even hNf X' b) f hℓ g U

/-- One coarse square with a factor that does not feel three of its inner links. -/
private lemma integral_fineQuad_mul_rest [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {f : G → ℝ} (hf : Continuous f)
    (hfc : ∀ g u : G, f (g * u * g⁻¹) = f u) (X : Site4D Nc) {a b : Fin 4} (hab : a < b)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W)
    (wA : NoFeel ((shiftSite4D (dblSite4D X) a, b) : Link4D Nf) W)
    (wB : NoFeel ((shiftSite4D (shiftSite4D (dblSite4D X) a) b, b) : Link4D Nf) W)
    (wC : NoFeel ((shiftSite4D (dblSite4D X) b, a) : Link4D Nf) W) :
    ∫ U : Link4D Nf → G, fineQuad f (X, ⟨(a, b), hab⟩) U * W U ∂(linkHaar4D G Nf) =
      ∫ U : Link4D Nf → G,
        conv4 f (plaquetteHolonomy4D (pathBlockConf G (Nc := Nc) U) (X, ⟨(a, b), hab⟩)) *
          W U ∂(linkHaar4D G Nf) := by
  have e1 : dblSite4D (Nf := Nf) (shiftSite4D X a) =
      shiftSite4D (shiftSite4D (dblSite4D X) a) a := (dblSite4D_shift_shift hNf X a).symm
  have e2 : dblSite4D (Nf := Nf) (shiftSite4D X b) =
      shiftSite4D (shiftSite4D (dblSite4D X) b) b := (dblSite4D_shift_shift hNf X b).symm
  have HW : ∀ U : Link4D Nf → G,
      plaquetteHolonomy4D (pathBlockConf G (Nc := Nc) U) (X, ⟨(a, b), hab⟩) =
        U (dblSite4D X, a) * U (shiftSite4D (dblSite4D X) a, a) *
          (U (shiftSite4D (shiftSite4D (dblSite4D X) a) a, b) *
            U (shiftSite4D (shiftSite4D (shiftSite4D (dblSite4D X) a) a) b, b)) *
          (U (shiftSite4D (shiftSite4D (dblSite4D X) b) b, a) *
            U (shiftSite4D (shiftSite4D (shiftSite4D (dblSite4D X) b) b) a, a))⁻¹ *
          (U (dblSite4D X, b) * U (shiftSite4D (dblSite4D X) b, b))⁻¹ := fun U ↦ by
    simp only [plaquetteHolonomy4D, pathBlockConf]
    rw [e1, e2]
  have h := quad_rest hNf hf hfc (dblSite4D (Nf := Nf) X) hab hW wA wB wC
  have hL : ∀ U : Link4D Nf → G, fineQuad f (X, ⟨(a, b), hab⟩) U * W U =
      f (plaquetteHolonomy4D U (dblSite4D X, ⟨(a, b), hab⟩)) *
          f (plaquetteHolonomy4D U (shiftSite4D (dblSite4D X) a, ⟨(a, b), hab⟩)) *
        (f (plaquetteHolonomy4D U (shiftSite4D (dblSite4D X) b, ⟨(a, b), hab⟩)) *
            f (plaquetteHolonomy4D U
              (shiftSite4D (shiftSite4D (dblSite4D X) a) b, ⟨(a, b), hab⟩)) *
          W U) := fun U ↦ by
    unfold fineQuad
    exact mul_assoc _ _ _
  have hR : ∀ U : Link4D Nf → G,
      conv4 f (plaquetteHolonomy4D (pathBlockConf G (Nc := Nc) U) (X, ⟨(a, b), hab⟩)) *
          W U =
        conv4 f (U (dblSite4D X, a) * U (shiftSite4D (dblSite4D X) a, a) *
            (U (shiftSite4D (shiftSite4D (dblSite4D X) a) a, b) *
              U (shiftSite4D (shiftSite4D (shiftSite4D (dblSite4D X) a) a) b, b)) *
            (U (shiftSite4D (shiftSite4D (dblSite4D X) b) b, a) *
              U (shiftSite4D (shiftSite4D (shiftSite4D (dblSite4D X) b) b) a, a))⁻¹ *
            (U (dblSite4D X, b) * U (shiftSite4D (dblSite4D X) b, b))⁻¹) * W U := fun U ↦ by
    rw [HW U]
  exact (integral_congr_ae (Filter.Eventually.of_forall hL)).trans
    (h.trans (integral_congr_ae (Filter.Eventually.of_forall hR)).symm)

/-- **The fine squares of the coarse squares of a list under a function of the block
    field.** On a fine box of the doubled sides, for a continuous class function `f`, a list
    of different coarse squares and a continuous `F` of the coarse configurations: the
    integral over the fine box of the product, over the coarse squares `P` of the list, of `f`
    at the four fine squares of `P`, times `F` of the block field, is the integral over the
    coarse box of the product of the fourfold convolution of `f` at the coarse squares of the
    list, times `F`. -/
theorem integral_prod_fineQuad_mul_comp_pathBlockConf [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {f : G → ℝ} (hf : Continuous f)
    (hfc : ∀ g u : G, f (g * u * g⁻¹) = f u) (L : List (Plaquette4D Nc)) (hL : L.Nodup)
    {F : (Link4D Nc → G) → ℝ} (hF : Continuous F) :
    ∫ U : Link4D Nf → G, (L.map fun P ↦ fineQuad (Nf := Nf) f P U).prod *
        F (pathBlockConf G (Nc := Nc) U) ∂(linkHaar4D G Nf) =
      ∫ V : Link4D Nc → G, (L.map fun P ↦ conv4 f (plaquetteHolonomy4D V P)).prod * F V
        ∂(linkHaar4D G Nc) := by
  induction L generalizing F with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_mul]
    exact integral_comp_pathBlockConf G hNf hF
  | cons P L ih =>
    have hPL : P ∉ L := (List.nodup_cons.mp hL).1
    have hLn : L.Nodup := (List.nodup_cons.mp hL).2
    obtain ⟨X, ⟨⟨a, b⟩, hab⟩⟩ := P
    have hab' : a ≠ b := ne_of_lt hab
    -- the three inner links are not read by the path block map
    have oA : ((shiftSite4D (dblSite4D (Nf := Nf) X) a) a).val % 2 = 1 := by
      have h := par_self hNf (dblSite4D (Nf := Nf) X) a
      have h0 := dbl_even (Nf := Nf) hNf X a
      omega
    have oB : ((shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) X) a) b) a).val % 2 = 1 := by
      rw [shiftSite4D_apply_of_ne _ hab']
      exact oA
    have oC : ((shiftSite4D (dblSite4D (Nf := Nf) X) b) b).val % 2 = 1 := by
      have h := par_self hNf (dblSite4D (Nf := Nf) X) b
      have h0 := dbl_even (Nf := Nf) hNf X b
      omega
    -- the rest of the product does not feel them
    have hnf : ∀ ℓ : Link4D Nf,
        (ℓ.1 = shiftSite4D (shiftSite4D (dblSite4D X) a) b ∨
          shiftSite4D ℓ.1 ℓ.2 = shiftSite4D (shiftSite4D (dblSite4D X) a) b) →
        (∀ (c : G) (U : Link4D Nf → G),
          pathBlockConf G (Nc := Nc) (linkMul ℓ c U) = pathBlockConf G (Nc := Nc) U) →
        NoFeel ℓ (fun U : Link4D Nf → G ↦
          (L.map fun P' ↦ fineQuad (Nf := Nf) f P' U).prod *
            F (pathBlockConf G (Nc := Nc) U)) := fun ℓ hℓ hu c U ↦ by
      have hmem : ∀ P' ∈ L, fineQuad (Nf := Nf) f P' (linkMul ℓ c U) =
          fineQuad (Nf := Nf) f P' U := fun P' hP' ↦ by
        obtain ⟨X', ⟨⟨α, β⟩, hαβ⟩⟩ := P'
        exact fineQuad_noFeel hNf f hab hαβ (fun h ↦ hPL (h ▸ hP')) hℓ c U
      change (L.map fun P' ↦ fineQuad (Nf := Nf) f P' (linkMul ℓ c U)).prod *
          F (pathBlockConf G (Nc := Nc) (linkMul ℓ c U)) =
        (L.map fun P' ↦ fineQuad (Nf := Nf) f P' U).prod * F (pathBlockConf G (Nc := Nc) U)
      rw [hu c U, List.map_congr_left hmem]
    have hrest : Continuous (fun U : Link4D Nf → G ↦
        (L.map fun P' ↦ fineQuad (Nf := Nf) f P' U).prod *
          F (pathBlockConf G (Nc := Nc) U)) :=
      (continuous_list_prod L fun P' _ ↦ continuous_fineQuad hf P').mul
        (hF.comp (continuous_pathBlockConf G))
    have key := integral_fineQuad_mul_rest hNf hf hfc X hab hrest
      (hnf (shiftSite4D (dblSite4D X) a, b) (Or.inr rfl)
        fun c U ↦ pathBlockConf_linkMul_of_odd hNf hab' oA c U)
      (hnf (shiftSite4D (shiftSite4D (dblSite4D X) a) b, b) (Or.inl rfl)
        fun c U ↦ pathBlockConf_linkMul_of_odd hNf hab' oB c U)
      (hnf (shiftSite4D (dblSite4D X) b, a)
        (Or.inr (shiftSite4D_comm (dblSite4D X) hab').symm)
        fun c U ↦ pathBlockConf_linkMul_of_odd hNf hab'.symm oC c U)
    have hF' : Continuous (fun V : Link4D Nc → G ↦
        conv4 f (plaquetteHolonomy4D V (X, ⟨(a, b), hab⟩)) * F V) :=
      ((continuous_conv4 hf).comp (continuous_plaquetteHolonomy4D G _)).mul hF
    have s1 : ∀ U : Link4D Nf → G,
        ((((X, ⟨(a, b), hab⟩) : Plaquette4D Nc) :: L).map
            fun P ↦ fineQuad (Nf := Nf) f P U).prod * F (pathBlockConf G (Nc := Nc) U) =
          fineQuad (Nf := Nf) f (X, ⟨(a, b), hab⟩) U *
            ((L.map fun P' ↦ fineQuad (Nf := Nf) f P' U).prod *
              F (pathBlockConf G (Nc := Nc) U)) := fun U ↦ by
      rw [List.map_cons, List.prod_cons, mul_assoc]
    have s2 : ∀ U : Link4D Nf → G,
        conv4 f (plaquetteHolonomy4D (pathBlockConf G (Nc := Nc) U) (X, ⟨(a, b), hab⟩)) *
            ((L.map fun P' ↦ fineQuad (Nf := Nf) f P' U).prod *
              F (pathBlockConf G (Nc := Nc) U)) =
          (L.map fun P' ↦ fineQuad (Nf := Nf) f P' U).prod *
            (conv4 f (plaquetteHolonomy4D (pathBlockConf G (Nc := Nc) U)
              (X, ⟨(a, b), hab⟩)) * F (pathBlockConf G (Nc := Nc) U)) := fun U ↦ by
      ring
    have s3 : ∀ V : Link4D Nc → G,
        (L.map fun P' ↦ conv4 f (plaquetteHolonomy4D V P')).prod *
            (conv4 f (plaquetteHolonomy4D V (X, ⟨(a, b), hab⟩)) * F V) =
          ((((X, ⟨(a, b), hab⟩) : Plaquette4D Nc) :: L).map
            fun P ↦ conv4 f (plaquetteHolonomy4D V P)).prod * F V := fun V ↦ by
      rw [List.map_cons, List.prod_cons]
      ring
    calc ∫ U : Link4D Nf → G,
          ((((X, ⟨(a, b), hab⟩) : Plaquette4D Nc) :: L).map
              fun P ↦ fineQuad (Nf := Nf) f P U).prod *
            F (pathBlockConf G (Nc := Nc) U) ∂(linkHaar4D G Nf)
        = ∫ U : Link4D Nf → G, fineQuad (Nf := Nf) f (X, ⟨(a, b), hab⟩) U *
            ((L.map fun P' ↦ fineQuad (Nf := Nf) f P' U).prod *
              F (pathBlockConf G (Nc := Nc) U)) ∂(linkHaar4D G Nf) :=
          integral_congr_ae (Filter.Eventually.of_forall s1)
      _ = ∫ U : Link4D Nf → G,
            conv4 f (plaquetteHolonomy4D (pathBlockConf G (Nc := Nc) U)
                (X, ⟨(a, b), hab⟩)) *
              ((L.map fun P' ↦ fineQuad (Nf := Nf) f P' U).prod *
                F (pathBlockConf G (Nc := Nc) U)) ∂(linkHaar4D G Nf) := key
      _ = ∫ U : Link4D Nf → G, (L.map fun P' ↦ fineQuad (Nf := Nf) f P' U).prod *
            (conv4 f (plaquetteHolonomy4D (pathBlockConf G (Nc := Nc) U)
              (X, ⟨(a, b), hab⟩)) * F (pathBlockConf G (Nc := Nc) U))
            ∂(linkHaar4D G Nf) :=
          integral_congr_ae (Filter.Eventually.of_forall s2)
      _ = ∫ V : Link4D Nc → G, (L.map fun P' ↦ conv4 f (plaquetteHolonomy4D V P')).prod *
            (conv4 f (plaquetteHolonomy4D V (X, ⟨(a, b), hab⟩)) * F V)
            ∂(linkHaar4D G Nc) := ih hLn hF'
      _ = ∫ V : Link4D Nc → G,
            ((((X, ⟨(a, b), hab⟩) : Plaquette4D Nc) :: L).map
              fun P ↦ conv4 f (plaquetteHolonomy4D V P)).prod * F V ∂(linkHaar4D G Nc) :=
          integral_congr_ae (Filter.Eventually.of_forall s3)

/-- **Every fine square of the coarse planes under a function of the block field.** On a fine
    box of the doubled sides, for a continuous class function `f` and a continuous `F` of the
    coarse configurations: the integral over the fine box of the product of `f` over the four
    fine squares of every coarse square, times `F` of the block field, is the integral over
    the coarse box of the product of the fourfold convolution of `f` over every coarse
    square, times `F`. -/
theorem integral_prod_univ_fineQuad_mul_comp_pathBlockConf [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {f : G → ℝ} (hf : Continuous f)
    (hfc : ∀ g u : G, f (g * u * g⁻¹) = f u) {F : (Link4D Nc → G) → ℝ}
    (hF : Continuous F) :
    ∫ U : Link4D Nf → G, (∏ P : Plaquette4D Nc, fineQuad (Nf := Nf) f P U) *
        F (pathBlockConf G (Nc := Nc) U) ∂(linkHaar4D G Nf) =
      ∫ V : Link4D Nc → G, (∏ P : Plaquette4D Nc, conv4 f (plaquetteHolonomy4D V P)) * F V
        ∂(linkHaar4D G Nc) := by
  have h := integral_prod_fineQuad_mul_comp_pathBlockConf (Nf := Nf) hNf hf hfc
    (Finset.univ : Finset (Plaquette4D Nc)).toList (Finset.nodup_toList _) hF
  simpa only [Finset.prod_map_toList] using h

end Planes

/-! ## Part 4. The weight `exp (τ s)` on the fine squares of the coarse planes -/

section PlaneWeight

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]

omit [T2Space G] [SecondCountableTopology G] in
/-- The convolution of two positive continuous functions is positive. -/
private lemma hconv_pos {f g : G → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ x, 0 < f x) (hg0 : ∀ x, 0 < g x) (x : G) : 0 < hconv G f g x := by
  have : IsProbabilityMeasure (probHaar G) := ⟨probHaar_univ G⟩
  obtain ⟨uf, _, huf⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
  obtain ⟨ug, _, hug⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hg.continuousOn
  have hfm : ∀ y : G, f uf ≤ f y := fun y ↦ huf (Set.mem_univ y)
  have hgm : ∀ y : G, g ug ≤ g y := fun y ↦ hug (Set.mem_univ y)
  have hI : Integrable (fun y : G ↦ f (x * y⁻¹) * g y) (probHaar G) :=
    continuous_integrable_probHaar ((hf.comp (continuous_const.mul continuous_inv)).mul hg)
  have hle : ∫ _ : G, f uf * g ug ∂(probHaar G) ≤
      ∫ y : G, f (x * y⁻¹) * g y ∂(probHaar G) :=
    integral_mono (integrable_const _) hI fun y ↦
      mul_le_mul (hfm _) (hgm _) (hg0 ug).le (hf0 _).le
  simp only [integral_const, probReal_univ, one_smul] at hle
  unfold hconv
  exact lt_of_lt_of_le (mul_pos (hf0 uf) (hg0 ug)) hle

omit [T2Space G] in
/-- The fourfold convolution of the weight `exp (τ s)` is positive. -/
private lemma conv4_exp_pos {s : G → ℝ} (hs : Continuous s) (τ : ℝ) (g : G) :
    0 < conv4 (fun x : G ↦ Real.exp (τ * s x)) g := by
  have he : Continuous (fun x : G ↦ Real.exp (τ * s x)) :=
    Real.continuous_exp.comp (continuous_const.mul hs)
  have h2 : ∀ x : G, 0 < hconv G (fun x : G ↦ Real.exp (τ * s x))
      (fun x : G ↦ Real.exp (τ * s x)) x :=
    fun x ↦ hconv_pos he he (fun _ ↦ Real.exp_pos _) (fun _ ↦ Real.exp_pos _) x
  exact hconv_pos (continuous_hconv G he he) (continuous_hconv G he he) h2 h2 g

/-- The sum of a function over the fine squares of the coarse planes: over the coarse squares
    `P`, the four fine squares of the plane of `P` at the doubled site of `P` and at its three
    neighbours in the plane. -/
def coarsePlaneSum (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {Nf : Fin 4 → ℕ} (s : G → ℝ)
    (U : Link4D Nf → G) : ℝ :=
  ∑ P : Plaquette4D Nc,
    (s (plaquetteHolonomy4D U (dblSite4D P.1, P.2)) +
        s (plaquetteHolonomy4D U (shiftSite4D (dblSite4D P.1) P.2.1.1, P.2)) +
      (s (plaquetteHolonomy4D U (shiftSite4D (dblSite4D P.1) P.2.1.2, P.2)) +
        s (plaquetteHolonomy4D U
          (shiftSite4D (shiftSite4D (dblSite4D P.1) P.2.1.1) P.2.1.2, P.2))))

/-- The class function of the coarse box that the fine squares of the coarse planes carry at
    the tilt `τ` beside the coarse weight at the setting `b`:
    `log ((e ⋆ e) ⋆ (e ⋆ e)) + b s` with `e = exp (τ s)`. -/
def convLog (s : G → ℝ) (τ b : ℝ) (g : G) : ℝ :=
  Real.log (conv4 (fun x : G ↦ Real.exp (τ * s x)) g) + b * s g

omit [T2Space G] in
/-- The class function `convLog s τ b` of a continuous `s` is continuous. -/
theorem continuous_convLog {s : G → ℝ} (hs : Continuous s) (τ b : ℝ) :
    Continuous (convLog s τ b) := by
  have he : Continuous (fun x : G ↦ Real.exp (τ * s x)) :=
    Real.continuous_exp.comp (continuous_const.mul hs)
  change Continuous (fun g : G ↦
    Real.log (conv4 (fun x : G ↦ Real.exp (τ * s x)) g) + b * s g)
  exact ((continuous_conv4 he).log fun g ↦ (conv4_exp_pos hs τ g).ne').add
    (continuous_const.mul hs)

omit [T2Space G] [SecondCountableTopology G] in
/-- For a class function `s`, `convLog s τ b` is a class function. -/
theorem convLog_conj {s : G → ℝ} (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) (τ b : ℝ)
    (a u : G) : convLog s τ b (a * u * a⁻¹) = convLog s τ b u := by
  have hec : ∀ g u : G, (fun x : G ↦ Real.exp (τ * s x)) (g * u * g⁻¹) =
      (fun x : G ↦ Real.exp (τ * s x)) u := fun g u ↦ by
    change Real.exp (τ * s (g * u * g⁻¹)) = Real.exp (τ * s u)
    rw [hsc g u]
  have h2 := hconv_conj G (f := fun x : G ↦ Real.exp (τ * s x))
    (g := fun x : G ↦ Real.exp (τ * s x)) hec hec
  have h4 : conv4 (fun x : G ↦ Real.exp (τ * s x)) (a * u * a⁻¹) =
      conv4 (fun x : G ↦ Real.exp (τ * s x)) u :=
    hconv_conj G
      (f := hconv G (fun x : G ↦ Real.exp (τ * s x)) (fun x : G ↦ Real.exp (τ * s x)))
      (g := hconv G (fun x : G ↦ Real.exp (τ * s x)) (fun x : G ↦ Real.exp (τ * s x)))
      h2 h2 a u
  unfold convLog
  rw [h4, hsc a u]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- The weight `exp (τ s)` on the four fine squares of every coarse square is the exponential
    of `τ` times the sum of `s` over those squares. -/
private lemma prod_fineQuad_exp (s : G → ℝ) (τ : ℝ) (U : Link4D Nf → G) :
    ∏ P : Plaquette4D Nc, fineQuad (fun g : G ↦ Real.exp (τ * s g)) P U =
      Real.exp (τ * coarsePlaneSum Nc s U) := by
  unfold coarsePlaneSum
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun P _ ↦ ?_
  unfold fineQuad
  simp only [← Real.exp_add]
  congr 1
  ring

omit [T2Space G] in
/-- Wilson's weight of the class function `convLog s τ b` at the setting one is the product of
    the fourfold convolution of `exp (τ s)` over the squares times Wilson's weight of `s` at
    the setting `b`. -/
private lemma wilsonBoltzmann4D_convLog {s : G → ℝ} (hs : Continuous s) (τ b : ℝ)
    (V : Link4D Nc → G) :
    wilsonBoltzmann4D (convLog s τ b) 1 V =
      (∏ P : Plaquette4D Nc,
          conv4 (fun g : G ↦ Real.exp (τ * s g)) (plaquetteHolonomy4D V P)) *
        wilsonBoltzmann4D s b V := by
  unfold wilsonBoltzmann4D wilsonAction4D convLog
  rw [one_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Real.exp_add, Real.exp_sum]
  congr 1
  exact Finset.prod_congr rfl fun P _ ↦ Real.exp_log (conv4_exp_pos hs τ _)

/-- **The weight on the fine squares of the coarse planes beside the coarse weight read on the
    fine box is a weight of the coarse box.** On a fine box of the doubled sides, for a
    continuous class function `s` and reals `τ`, `b`: the integral over the fine box of
    `exp (τ coarsePlaneSum)` times the coarse weight at the setting `b` read on the fine box
    is Wilson's total of the coarse box for the class function `convLog s τ b` at the
    setting one. -/
theorem integral_exp_coarsePlaneSum_mul_coarseRead [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) (τ b : ℝ) :
    ∫ U : Link4D Nf → G, Real.exp (τ * coarsePlaneSum Nc s U) * coarseRead G Nc s b U
        ∂(linkHaar4D G Nf) = wilsonPartition4D G (convLog s τ b) 1 Nc := by
  have he : Continuous (fun g : G ↦ Real.exp (τ * s g)) :=
    Real.continuous_exp.comp (continuous_const.mul hs)
  have hec : ∀ g u : G, (fun x : G ↦ Real.exp (τ * s x)) (g * u * g⁻¹) =
      (fun x : G ↦ Real.exp (τ * s x)) u := fun g u ↦ by
    change Real.exp (τ * s (g * u * g⁻¹)) = Real.exp (τ * s u)
    rw [hsc g u]
  have h := integral_prod_univ_fineQuad_mul_comp_pathBlockConf (Nf := Nf) hNf he hec
    (continuous_wilsonBoltzmann4D G hs b)
  have s1 : ∀ U : Link4D Nf → G,
      Real.exp (τ * coarsePlaneSum Nc s U) * coarseRead G Nc s b U =
        (∏ P : Plaquette4D Nc, fineQuad (Nf := Nf) (fun g : G ↦ Real.exp (τ * s g)) P U) *
          wilsonBoltzmann4D s b (pathBlockConf G (Nc := Nc) U) := fun U ↦ by
    unfold coarseRead
    rw [prod_fineQuad_exp]
  have s2 : ∀ V : Link4D Nc → G,
      (∏ P : Plaquette4D Nc,
          conv4 (fun g : G ↦ Real.exp (τ * s g)) (plaquetteHolonomy4D V P)) *
        wilsonBoltzmann4D s b V = wilsonBoltzmann4D (convLog s τ b) 1 V := fun V ↦
    (wilsonBoltzmann4D_convLog hs τ b V).symm
  unfold wilsonPartition4D
  exact ((integral_congr_ae (Filter.Eventually.of_forall s1)).trans h).trans
    (integral_congr_ae (Filter.Eventually.of_forall s2))

/-- **The weight on the fine squares of the coarse planes has the total of a coarse box.** On
    a fine box of the doubled sides, for a continuous class function `s` and a real `τ`: the
    integral over the fine box of `exp (τ coarsePlaneSum)` is Wilson's total of the coarse box
    for the class function `convLog s τ 0`, the logarithm of the fourfold convolution of
    `exp (τ s)`, at the setting one. -/
theorem integral_exp_coarsePlaneSum [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) (τ : ℝ) :
    ∫ U : Link4D Nf → G, Real.exp (τ * coarsePlaneSum Nc s U) ∂(linkHaar4D G Nf) =
      wilsonPartition4D G (convLog s τ 0) 1 Nc := by
  have e : ∀ U : Link4D Nf → G, Real.exp (τ * coarsePlaneSum Nc s U) =
      Real.exp (τ * coarsePlaneSum Nc s U) * coarseRead G Nc s 0 U := fun U ↦ by
    unfold coarseRead wilsonBoltzmann4D wilsonAction4D
    rw [zero_mul, Real.exp_zero, mul_one]
  exact (integral_congr_ae (Filter.Eventually.of_forall e)).trans
    (integral_exp_coarsePlaneSum_mul_coarseRead hNf hs hsc τ 0)

end PlaneWeight

/-! ## Part 5. The comparison of the two boxes along the tilt by the fine squares of the
coarse planes -/

section PlaneTilt

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [SecondCountableTopology G] in
/-- The moment of the order zero at the tilt `t` is the tilted total of the weight. -/
private lemma tiltMom_zero_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (C X : (Link4D N → G) → ℝ) (t : ℝ) :
    tiltMom G C X 0 t =
      ∫ V : Link4D N → G, Real.exp (t * X V) * C V ∂(linkHaar4D G N) := by
  unfold tiltMom
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  simp only [pow_zero, one_mul]

/-- **The comparison of the two fine boxes along the tilt by the fine squares of the coarse
    planes is the comparison of the coarse boxes for one class function.** For a continuous
    class function `s`, reals `τ`, `b` and a side `N`: with the coarse weights at the setting
    `b` read on the two fine boxes of the side `2N` and tilted by `τ` times the sum of `s`
    over the fine squares of the coarse planes, twice the logarithm of the total of the half
    box less the logarithm of the total of the full box is the comparison `swapDefect4D` of
    the two coarse boxes of the side `N` for the class function `convLog s τ b` at the
    setting one. -/
theorem envDefect_coarsePlaneSum_coarseRead {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) (τ b : ℝ) (N : ℕ) [NeZero N] :
    envDefect G (coarseRead G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s b)
        (coarsePlaneSum (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s)
        (coarseRead G (boxFull4D N) (Nf := boxFull4D (2 * N)) s b)
        (coarsePlaneSum (boxFull4D N) (Nf := boxFull4D (2 * N)) s) τ =
      swapDefect4D G (convLog s τ b) 1 N := by
  unfold envDefect
  rw [tiltMom_zero_eq, tiltMom_zero_eq,
    integral_exp_coarsePlaneSum_mul_coarseRead (boxHalf4D_double_eq N) hs hsc τ b,
    integral_exp_coarsePlaneSum_mul_coarseRead (boxFull4D_double_eq N) hs hsc τ b]
  exact (swapDefect4D_eq_logs (G := G) (convLog s τ b) zero_le_one N).symm

/-- **The weight on the fine squares of the coarse planes: the comparison of the two fine
    boxes is the comparison of the two coarse boxes.** For a continuous class function `s`, a
    real `τ` and a side `N`: for the weight `exp (τ coarsePlaneSum)` on the two fine boxes of
    the side `2N`, twice the logarithm of the total of the half box less the logarithm of the
    total of the full box is `swapDefect4D` of the side `N` for the class function
    `convLog s τ 0`, the logarithm of the fourfold convolution of `exp (τ s)`, at the setting
    one. -/
theorem two_mul_log_integral_exp_coarsePlaneSum_sub_log {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) (τ : ℝ) (N : ℕ) [NeZero N] :
    2 * Real.log (∫ U : Link4D (boxHalf4D (2 * N)) → G,
          Real.exp (τ * coarsePlaneSum (boxHalf4D N) s U)
            ∂(linkHaar4D G (boxHalf4D (2 * N)))) -
        Real.log (∫ U : Link4D (boxFull4D (2 * N)) → G,
          Real.exp (τ * coarsePlaneSum (boxFull4D N) s U)
            ∂(linkHaar4D G (boxFull4D (2 * N)))) =
      swapDefect4D G (convLog s τ 0) 1 N := by
  rw [integral_exp_coarsePlaneSum (boxHalf4D_double_eq N) hs hsc τ,
    integral_exp_coarsePlaneSum (boxFull4D_double_eq N) hs hsc τ]
  exact (swapDefect4D_eq_logs (G := G) (convLog s τ 0) zero_le_one N).symm

end PlaneTilt

end

end Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D
