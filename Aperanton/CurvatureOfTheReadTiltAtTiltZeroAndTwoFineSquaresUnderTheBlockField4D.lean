/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvatureOfTheReadTiltAskedOnlyAtTheColdTilts4D

/-!
# The curvature of the read tilt at tilt zero, and two fine squares under the block field

Namespace `Aperanton.CurvatureOfTheReadTiltAtTiltZeroAndTwoFineSquaresUnderTheBlockField4D`.

The slope of the read tilt at tilt zero is `-(b · defectSlope s b N)` for every hotter setting
(`readShift_zero`): a fine square is not correlated with the block field. Here the same is
proved of the curvature: at tilt zero it is `b²` times the curvature of the comparison of the
coarse boxes in their own setting, for every hotter setting. The step is the statement on TWO
fine squares.

* `firstUnread`, `secondUnread`: the two links of a fine square that the path block map does
  not read, one of each direction of the square; `pathBlockConf_linkMul_firstUnread`,
  `pathBlockConf_linkMul_secondUnread`, `integral_hol_linkMul_firstUnread`,
  `integral_hol_linkMul_secondUnread`: a translation of either leaves the block field as it is
  and carries the square through every turn of the group.
* `plaquetteHolonomy4D_linkMul_of_ne`, `exists_unread_link_of_square_off_square`: for two
  different squares, one of the two unread links of the first is no link of the second.
* `integral_hol_mul_hol_mul_comp_pathBlockConf`: for two different fine squares `p`, `q` and
  continuous `f`, `g`, `F`, the integral of `f (U_p) · g (U_q) · F (pathBlockConf U)` over the
  fine box is `(∫ f) (∫ g) (∫ F)`.
* `integral_plaqSum_mul_plaqSum_mul_comp_pathBlockConf`: the integral of
  `plaqSum f · plaqSum g · F (pathBlockConf U)` is `(n ∫ f g + n (n − 1) ∫ f ∫ g) ∫ F`, `n` the
  number of the fine squares.
* `tiltVar_readEnergy_zero`: the variance of the energy of the read tilt at tilt zero is
  `β² n (∫ s² − (∫ s)²) + b² · actionVariance s b Nc`.
* `readCurv_zero`: `readCurv G s b β N 0 = b² · defectCurvature s b N`.
* `sq_mul_defectCurvature_le_of_readCurv_le`, `sq_mul_defectCurvature_le_of_readCurv_where_cold`,
  `sq_mul_defectCurvature_le_of_readCurv_where_cold_and_rising`,
  `sq_mul_defectCurvature_le_of_readCurvStep`,
  `sq_mul_defectCurvature_le_of_readCurvStepWhereCold`: a bound `w` of the curvature of the read
  tilt that is asked at tilt zero has `b² · defectCurvature s b N ≤ w`; the statements
  `ReadCurvStep` and, at a coarse box that reads at most `1 / 44`, `ReadCurvStepWhereCold` give
  `b² · defectCurvature ≤ 2 / 45` at the coarse box.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.CurvatureOfTheReadTiltAtTiltZeroAndTwoFineSquaresUnderTheBlockField4D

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
open Aperanton.DressedBlockedTheory4D (boxHalf4D_double_eq boxFull4D_double_eq)
open Aperanton.Psychrotes (linkMul)
open Aperanton.OneStep4D (NoFeel integral_mul_noFeel)
open Aperanton.Klitys (plaqSum continuous_plaqSum defectSlope defectCurvature actionVariance
  actionVarianceHalf_of_pos actionVarianceFull_of_pos)

noncomputable section

/-! ## Part 1. The two unread links of a fine square -/

section Links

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

/-- A shifted site agrees with the site off the direction of the shift. -/
private lemma shift_apply_of_ne (x : Site4D Nf) {μ ρ : Fin 4} (h : ρ ≠ μ) :
    shiftSite4D x μ ρ = x ρ := by
  unfold shiftSite4D
  exact Function.update_of_ne h _ _

/-- The unread link of the first direction of a fine square: for the square at `y` in the
    plane `(α, β)`, the link `(y, α)` where the `β`-coordinate of `y` is odd and `(y + e_β, α)`
    where it is even. -/
def firstUnread (p : Plaquette4D Nf) : Link4D Nf :=
  if (p.1 p.2.1.2).val % 2 = 1 then (p.1, p.2.1.1) else (shiftSite4D p.1 p.2.1.2, p.2.1.1)

/-- The unread link of the second direction of a fine square: for the square at `y` in the
    plane `(α, β)`, the link `(y, β)` where the `α`-coordinate of `y` is odd and `(y + e_α, β)`
    where it is even. -/
def secondUnread (p : Plaquette4D Nf) : Link4D Nf :=
  if (p.1 p.2.1.1).val % 2 = 1 then (p.1, p.2.1.2) else (shiftSite4D p.1 p.2.1.1, p.2.1.2)

private lemma firstUnread_of_odd (y : Site4D Nf) {α β : Fin 4} (hαβ : α < β)
    (h : (y β).val % 2 = 1) :
    firstUnread ((y, ⟨(α, β), hαβ⟩) : Plaquette4D Nf) = (y, α) :=
  ite_eq_left_of_eq_true _ _ (eq_true h)

private lemma firstUnread_of_even (y : Site4D Nf) {α β : Fin 4} (hαβ : α < β)
    (h : ¬ (y β).val % 2 = 1) :
    firstUnread ((y, ⟨(α, β), hαβ⟩) : Plaquette4D Nf) = (shiftSite4D y β, α) :=
  ite_eq_right_of_eq_false _ _ (eq_false h)

private lemma secondUnread_of_odd (y : Site4D Nf) {α β : Fin 4} (hαβ : α < β)
    (h : (y α).val % 2 = 1) :
    secondUnread ((y, ⟨(α, β), hαβ⟩) : Plaquette4D Nf) = (y, β) :=
  ite_eq_left_of_eq_true _ _ (eq_true h)

private lemma secondUnread_of_even (y : Site4D Nf) {α β : Fin 4} (hαβ : α < β)
    (h : ¬ (y α).val % 2 = 1) :
    secondUnread ((y, ⟨(α, β), hαβ⟩) : Plaquette4D Nf) = (shiftSite4D y α, β) :=
  ite_eq_right_of_eq_false _ _ (eq_false h)

/-- The first unread link of a square has the first direction of the square. -/
lemma firstUnread_snd (p : Plaquette4D Nf) : (firstUnread p).2 = p.2.1.1 := by
  unfold firstUnread
  split_ifs <;> rfl

/-- The second unread link of a square has the second direction of the square. -/
lemma secondUnread_snd (p : Plaquette4D Nf) : (secondUnread p).2 = p.2.1.2 := by
  unfold secondUnread
  split_ifs <;> rfl

/-- The site of the first unread link agrees with the site of the square off the second
    direction. -/
lemma firstUnread_fst_of_ne (p : Plaquette4D Nf) {ρ : Fin 4} (hρ : ρ ≠ p.2.1.2) :
    (firstUnread p).1 ρ = p.1 ρ := by
  unfold firstUnread
  split_ifs
  · rfl
  · exact shift_apply_of_ne p.1 hρ

/-- The site of the second unread link agrees with the site of the square off the first
    direction. -/
lemma secondUnread_fst_of_ne (p : Plaquette4D Nf) {ρ : Fin 4} (hρ : ρ ≠ p.2.1.1) :
    (secondUnread p).1 ρ = p.1 ρ := by
  unfold secondUnread
  split_ifs
  · rfl
  · exact shift_apply_of_ne p.1 hρ

/-- **The path block map does not read the first unread link of a square.** -/
lemma pathBlockConf_linkMul_firstUnread {G : Type*} [Group G]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (p : Plaquette4D Nf) (c : G) (U : Link4D Nf → G) :
    pathBlockConf G (Nc := Nc) (linkMul (firstUnread p) c U) = pathBlockConf G (Nc := Nc) U := by
  have hne : p.2.1.2 ≠ p.2.1.1 := (ne_of_lt p.2.2).symm
  unfold firstUnread
  split_ifs with h
  · exact pathBlockConf_linkMul_of_odd hNf hne h c U
  · refine pathBlockConf_linkMul_of_odd hNf hne ?_ c U
    rw [val_shift_self_mod_two hNf]
    omega

/-- **The path block map does not read the second unread link of a square.** -/
lemma pathBlockConf_linkMul_secondUnread {G : Type*} [Group G]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (p : Plaquette4D Nf) (c : G) (U : Link4D Nf → G) :
    pathBlockConf G (Nc := Nc) (linkMul (secondUnread p) c U) =
      pathBlockConf G (Nc := Nc) U := by
  have hne : p.2.1.1 ≠ p.2.1.2 := ne_of_lt p.2.2
  unfold secondUnread
  split_ifs with h
  · exact pathBlockConf_linkMul_of_odd hNf hne h c U
  · refine pathBlockConf_linkMul_of_odd hNf hne ?_ c U
    rw [val_shift_self_mod_two hNf]
    omega

end Links

/-! ## Part 2. A square that is not touched, and the choice of the link -/

section Off

variable {Nf : Fin 4 → ℕ}

/-- A translation of a link that is none of the four links of a square leaves the square as it
    is. -/
lemma plaquetteHolonomy4D_linkMul_of_ne {G : Type*} [Group G] (ℓ : Link4D Nf) (c : G)
    (U : Link4D Nf → G) (q : Plaquette4D Nf) (h1 : (q.1, q.2.1.1) ≠ ℓ)
    (h2 : (shiftSite4D q.1 q.2.1.1, q.2.1.2) ≠ ℓ)
    (h3 : (shiftSite4D q.1 q.2.1.2, q.2.1.1) ≠ ℓ) (h4 : (q.1, q.2.1.2) ≠ ℓ) :
    plaquetteHolonomy4D (linkMul ℓ c U) q = plaquetteHolonomy4D U q := by
  simp only [plaquetteHolonomy4D, linkMul, h1, h2, h3, h4, ↓reduceIte]

/-- **For two different squares, one of the two unread links of the first is no link of the
    second.** Where the planes differ, the second square has no link of one of the two
    directions of the first. Where the planes agree and both unread links of `p` are links of
    `q`, the site of `q` agrees with the site of `p` off the second direction and off the first,
    so the two squares are one. -/
theorem exists_unread_link_of_square_off_square {p q : Plaquette4D Nf} (hpq : p ≠ q) :
    ∃ ℓ : Link4D Nf, (ℓ = firstUnread p ∨ ℓ = secondUnread p) ∧
      (q.1, q.2.1.1) ≠ ℓ ∧ (shiftSite4D q.1 q.2.1.1, q.2.1.2) ≠ ℓ ∧
      (shiftSite4D q.1 q.2.1.2, q.2.1.1) ≠ ℓ ∧ (q.1, q.2.1.2) ≠ ℓ := by
  have hp := p.2.2
  have hq := q.2.2
  by_cases hα : p.2.1.1 = q.2.1.1 ∨ p.2.1.1 = q.2.1.2
  · by_cases hβ : p.2.1.2 = q.2.1.1 ∨ p.2.1.2 = q.2.1.2
    · -- the two squares lie in one plane
      have hpl : p.2.1.1 = q.2.1.1 ∧ p.2.1.2 = q.2.1.2 := by
        rcases hα with h1 | h1 <;> rcases hβ with h2 | h2
        · rw [h1, h2] at hp
          exact absurd hp (lt_irrefl _)
        · exact ⟨h1, h2⟩
        · rw [h1, h2] at hp
          exact absurd hp (lt_asymm hq)
        · rw [h1, h2] at hp
          exact absurd hp (lt_irrefl _)
      obtain ⟨hα', hβ'⟩ := hpl
      have hsite : p.1 ≠ q.1 := fun h ↦ hpq (Prod.ext h (Subtype.ext (Prod.ext hα' hβ')))
      have h12 : p.2.1.1 ≠ p.2.1.2 := ne_of_lt hp
      by_cases h1 : (firstUnread p).1 = q.1 ∨ (firstUnread p).1 = shiftSite4D q.1 q.2.1.2
      · -- then the site of `q` agrees with the site of `p` off the second direction
        have hoff : ∀ ρ : Fin 4, ρ ≠ p.2.1.2 → q.1 ρ = p.1 ρ := fun ρ hρ ↦ by
          rcases h1 with h | h
          · rw [← h]
            exact firstUnread_fst_of_ne p hρ
          · have hρ' : ρ ≠ q.2.1.2 := by
              rw [← hβ']
              exact hρ
            have h' := congrFun h ρ
            rw [firstUnread_fst_of_ne p hρ, shift_apply_of_ne q.1 hρ'] at h'
            exact h'.symm
        refine ⟨secondUnread p, Or.inr rfl, ?_, ?_, ?_, ?_⟩
        · intro h
          have h2 := congrArg Prod.snd h
          rw [secondUnread_snd] at h2
          exact h12 (hα'.trans h2)
        · intro h
          have hs : (secondUnread p).1 = shiftSite4D q.1 q.2.1.1 := (congrArg Prod.fst h).symm
          apply hsite
          funext ρ
          by_cases hρ : ρ = p.2.1.2
          · have hρ1 : ρ ≠ p.2.1.1 := by
              rw [hρ]
              exact h12.symm
            have hρ1' : ρ ≠ q.2.1.1 := by
              rw [← hα']
              exact hρ1
            have h' := congrFun hs ρ
            rw [secondUnread_fst_of_ne p hρ1, shift_apply_of_ne q.1 hρ1'] at h'
            exact h'
          · exact (hoff ρ hρ).symm
        · intro h
          have h2 := congrArg Prod.snd h
          rw [secondUnread_snd] at h2
          exact h12 (hα'.trans h2)
        · intro h
          have hs : (secondUnread p).1 = q.1 := (congrArg Prod.fst h).symm
          apply hsite
          funext ρ
          by_cases hρ : ρ = p.2.1.2
          · have hρ1 : ρ ≠ p.2.1.1 := by
              rw [hρ]
              exact h12.symm
            have h' := congrFun hs ρ
            rw [secondUnread_fst_of_ne p hρ1] at h'
            exact h'
          · exact (hoff ρ hρ).symm
      · -- the first unread link of `p` is no link of `q`
        have h1 := not_or.mp h1
        refine ⟨firstUnread p, Or.inl rfl, ?_, ?_, ?_, ?_⟩
        · intro h
          exact h1.1 (congrArg Prod.fst h).symm
        · intro h
          have h2 := congrArg Prod.snd h
          rw [firstUnread_snd] at h2
          exact h12.symm (hβ'.trans h2)
        · intro h
          exact h1.2 (congrArg Prod.fst h).symm
        · intro h
          have h2 := congrArg Prod.snd h
          rw [firstUnread_snd] at h2
          exact h12.symm (hβ'.trans h2)
    · -- `q` has no link of the second direction of `p`
      have hβ := not_or.mp hβ
      refine ⟨secondUnread p, Or.inr rfl, ?_, ?_, ?_, ?_⟩
      · intro h
        have h2 := congrArg Prod.snd h
        rw [secondUnread_snd] at h2
        exact hβ.1 h2.symm
      · intro h
        have h2 := congrArg Prod.snd h
        rw [secondUnread_snd] at h2
        exact hβ.2 h2.symm
      · intro h
        have h2 := congrArg Prod.snd h
        rw [secondUnread_snd] at h2
        exact hβ.1 h2.symm
      · intro h
        have h2 := congrArg Prod.snd h
        rw [secondUnread_snd] at h2
        exact hβ.2 h2.symm
  · -- `q` has no link of the first direction of `p`
    have hα := not_or.mp hα
    refine ⟨firstUnread p, Or.inl rfl, ?_, ?_, ?_, ?_⟩
    · intro h
      have h2 := congrArg Prod.snd h
      rw [firstUnread_snd] at h2
      exact hα.1 h2.symm
    · intro h
      have h2 := congrArg Prod.snd h
      rw [firstUnread_snd] at h2
      exact hα.2 h2.symm
    · intro h
      have h2 := congrArg Prod.snd h
      rw [firstUnread_snd] at h2
      exact hα.1 h2.symm
    · intro h
      have h2 := congrArg Prod.snd h
      rw [firstUnread_snd] at h2
      exact hα.2 h2.symm

end Off

/-! ## Part 3. Two fine squares under a function of the block field -/

section Square

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]

omit [T2Space G] [SecondCountableTopology G] in
/-- **The average of a function of a square over the translations of its first unread link is
    its Haar integral.** -/
theorem integral_hol_linkMul_firstUnread (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (p : Plaquette4D Nf) (f : G → ℝ) (U : Link4D Nf → G) :
    ∫ c : G, f (plaquetteHolonomy4D (linkMul (firstUnread p) c U) p) ∂(probHaar G) =
      ∫ g : G, f g ∂(probHaar G) := by
  obtain ⟨y, ⟨⟨α, β⟩, hαβ⟩⟩ := p
  have hne : α ≠ β := ne_of_lt hαβ
  have hNβ : 1 < Nf β := by
    have h1 := hNf β
    have h2 := Nat.pos_of_ne_zero (NeZero.ne (Nc β))
    omega
  have hsβ : shiftSite4D y β ≠ y := Aperanton.Psychrotes.shiftSite4D_ne_self y β hNβ
  by_cases hodd : (y β).val % 2 = 1
  · rw [firstUnread_of_odd y hαβ hodd]
    have d21 : ((shiftSite4D y α, β) : Link4D Nf) ≠ (y, α) :=
      fun h ↦ hne (Prod.ext_iff.mp h).2.symm
    have d31 : ((shiftSite4D y β, α) : Link4D Nf) ≠ (y, α) :=
      fun h ↦ hsβ (Prod.ext_iff.mp h).1
    have d41 : ((y, β) : Link4D Nf) ≠ (y, α) := fun h ↦ hne (Prod.ext_iff.mp h).2.symm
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
  · rw [firstUnread_of_even y hαβ hodd]
    have d13 : ((y, α) : Link4D Nf) ≠ (shiftSite4D y β, α) :=
      fun h ↦ hsβ (Prod.ext_iff.mp h).1.symm
    have d23 : ((shiftSite4D y α, β) : Link4D Nf) ≠ (shiftSite4D y β, α) :=
      fun h ↦ hne (Prod.ext_iff.mp h).2.symm
    have d43 : ((y, β) : Link4D Nf) ≠ (shiftSite4D y β, α) :=
      fun h ↦ hne (Prod.ext_iff.mp h).2.symm
    have e : ∀ c : G, f (plaquetteHolonomy4D (linkMul (shiftSite4D y β, α) c U)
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

omit [T2Space G] [SecondCountableTopology G] in
/-- **The average of a function of a square over the translations of its second unread link is
    its Haar integral.** -/
theorem integral_hol_linkMul_secondUnread (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (p : Plaquette4D Nf) (f : G → ℝ) (U : Link4D Nf → G) :
    ∫ c : G, f (plaquetteHolonomy4D (linkMul (secondUnread p) c U) p) ∂(probHaar G) =
      ∫ g : G, f g ∂(probHaar G) := by
  obtain ⟨y, ⟨⟨α, β⟩, hαβ⟩⟩ := p
  have hne : α ≠ β := ne_of_lt hαβ
  have hNα : 1 < Nf α := by
    have h1 := hNf α
    have h2 := Nat.pos_of_ne_zero (NeZero.ne (Nc α))
    omega
  have hsα : shiftSite4D y α ≠ y := Aperanton.Psychrotes.shiftSite4D_ne_self y α hNα
  by_cases hodd : (y α).val % 2 = 1
  · rw [secondUnread_of_odd y hαβ hodd]
    have d14 : ((y, α) : Link4D Nf) ≠ (y, β) := fun h ↦ hne (Prod.ext_iff.mp h).2
    have d24 : ((shiftSite4D y α, β) : Link4D Nf) ≠ (y, β) :=
      fun h ↦ hsα (Prod.ext_iff.mp h).1
    have d34 : ((shiftSite4D y β, α) : Link4D Nf) ≠ (y, β) :=
      fun h ↦ hne (Prod.ext_iff.mp h).2
    have e : ∀ c : G, f (plaquetteHolonomy4D (linkMul (y, β) c U) (y, ⟨(α, β), hαβ⟩)) =
        f (U (y, α) * U (shiftSite4D y α, β) * (U (shiftSite4D y β, α))⁻¹ * (U (y, β))⁻¹ *
          c⁻¹) := fun c ↦ by
      congr 1
      simp only [plaquetteHolonomy4D, linkMul, d14, d24, d34, ↓reduceIte]
      group
    calc ∫ c : G, f (plaquetteHolonomy4D (linkMul (y, β) c U) (y, ⟨(α, β), hαβ⟩))
            ∂(probHaar G)
        = ∫ c : G, f (U (y, α) * U (shiftSite4D y α, β) * (U (shiftSite4D y β, α))⁻¹ *
            (U (y, β))⁻¹ * c⁻¹) ∂(probHaar G) :=
          integral_congr_ae (Filter.Eventually.of_forall e)
      _ = ∫ c : G, f (U (y, α) * U (shiftSite4D y α, β) * (U (shiftSite4D y β, α))⁻¹ *
            (U (y, β))⁻¹ * c) ∂(probHaar G) :=
          integral_inv_eq_self (fun c : G ↦ f (U (y, α) * U (shiftSite4D y α, β) *
            (U (shiftSite4D y β, α))⁻¹ * (U (y, β))⁻¹ * c)) (probHaar G)
      _ = ∫ g : G, f g ∂(probHaar G) :=
          integral_mul_left_eq_self f (U (y, α) * U (shiftSite4D y α, β) *
            (U (shiftSite4D y β, α))⁻¹ * (U (y, β))⁻¹)
  · rw [secondUnread_of_even y hαβ hodd]
    have d12 : ((y, α) : Link4D Nf) ≠ (shiftSite4D y α, β) :=
      fun h ↦ hne (Prod.ext_iff.mp h).2
    have d32 : ((shiftSite4D y β, α) : Link4D Nf) ≠ (shiftSite4D y α, β) :=
      fun h ↦ hne (Prod.ext_iff.mp h).2
    have d42 : ((y, β) : Link4D Nf) ≠ (shiftSite4D y α, β) :=
      fun h ↦ hsα (Prod.ext_iff.mp h).1.symm
    have e : ∀ c : G, f (plaquetteHolonomy4D (linkMul (shiftSite4D y α, β) c U)
          (y, ⟨(α, β), hαβ⟩)) =
        f (U (y, α) * c * (U (shiftSite4D y α, β) * (U (shiftSite4D y β, α))⁻¹ *
          (U (y, β))⁻¹)) := fun c ↦ by
      congr 1
      simp only [plaquetteHolonomy4D, linkMul, d12, d32, d42, ↓reduceIte]
      group
    calc ∫ c : G, f (plaquetteHolonomy4D (linkMul (shiftSite4D y α, β) c U)
            (y, ⟨(α, β), hαβ⟩)) ∂(probHaar G)
        = ∫ c : G, f (U (y, α) * c * (U (shiftSite4D y α, β) * (U (shiftSite4D y β, α))⁻¹ *
            (U (y, β))⁻¹)) ∂(probHaar G) :=
          integral_congr_ae (Filter.Eventually.of_forall e)
      _ = ∫ c : G, f (c * (U (shiftSite4D y α, β) * (U (shiftSite4D y β, α))⁻¹ *
            (U (y, β))⁻¹)) ∂(probHaar G) :=
          integral_mul_left_eq_self (fun c : G ↦ f (c * (U (shiftSite4D y α, β) *
            (U (shiftSite4D y β, α))⁻¹ * (U (y, β))⁻¹))) (U (y, α))
      _ = ∫ g : G, f g ∂(probHaar G) := integral_mul_right_eq_self f _

/-- **Two different fine squares are not correlated with each other or with the block field.**
    For continuous `f`, `g` on the group, a continuous `F` of the coarse configurations and two
    different squares `p`, `q` of the fine box of the doubled sides, the integral over the fine
    box of `f (U_p) · g (U_q) · F (pathBlockConf U)` is the product of the Haar integrals of `f`
    and of `g` and of the integral of `F` over the coarse box. -/
theorem integral_hol_mul_hol_mul_comp_pathBlockConf [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {f g : G → ℝ} (hf : Continuous f) (hg : Continuous g)
    {F : (Link4D Nc → G) → ℝ} (hF : Continuous F) {p q : Plaquette4D Nf} (hpq : p ≠ q) :
    ∫ U : Link4D Nf → G, f (plaquetteHolonomy4D U p) *
        (g (plaquetteHolonomy4D U q) * F (pathBlockConf G (Nc := Nc) U)) ∂(linkHaar4D G Nf) =
      (∫ x : G, f x ∂(probHaar G)) * ((∫ x : G, g x ∂(probHaar G)) *
        ∫ V : Link4D Nc → G, F V ∂(linkHaar4D G Nc)) := by
  obtain ⟨ℓ, hℓ, h1, h2, h3, h4⟩ := exists_unread_link_of_square_off_square hpq
  have hB : ∀ (c : G) (U : Link4D Nf → G),
      pathBlockConf G (Nc := Nc) (linkMul ℓ c U) = pathBlockConf G (Nc := Nc) U := by
    rcases hℓ with rfl | rfl
    · exact pathBlockConf_linkMul_firstUnread hNf p
    · exact pathBlockConf_linkMul_secondUnread hNf p
  have hH : ∀ U : Link4D Nf → G,
      ∫ c : G, f (plaquetteHolonomy4D (linkMul ℓ c U) p) ∂(probHaar G) =
        ∫ x : G, f x ∂(probHaar G) := by
    rcases hℓ with rfl | rfl
    · exact integral_hol_linkMul_firstUnread hNf p f
    · exact integral_hol_linkMul_secondUnread hNf p f
  have hΨ : Continuous (fun U : Link4D Nf → G ↦ f (plaquetteHolonomy4D U p)) :=
    hf.comp (continuous_plaquetteHolonomy4D G p)
  have hW : Continuous (fun U : Link4D Nf → G ↦
      g (plaquetteHolonomy4D U q) * F (pathBlockConf G (Nc := Nc) U)) :=
    (hg.comp (continuous_plaquetteHolonomy4D G q)).mul (hF.comp (continuous_pathBlockConf G))
  have hWn : NoFeel ℓ (fun U : Link4D Nf → G ↦
      g (plaquetteHolonomy4D U q) * F (pathBlockConf G (Nc := Nc) U)) := fun c U ↦ by
    change g (plaquetteHolonomy4D (linkMul ℓ c U) q) *
        F (pathBlockConf G (Nc := Nc) (linkMul ℓ c U)) =
      g (plaquetteHolonomy4D U q) * F (pathBlockConf G (Nc := Nc) U)
    rw [plaquetteHolonomy4D_linkMul_of_ne ℓ c U q h1 h2 h3 h4, hB c U]
  have hstep : ∀ U : Link4D Nf → G,
      (∫ c : G, f (plaquetteHolonomy4D (linkMul ℓ c U) p) ∂(probHaar G)) *
          (g (plaquetteHolonomy4D U q) * F (pathBlockConf G (Nc := Nc) U)) =
        (∫ x : G, f x ∂(probHaar G)) *
          (g (plaquetteHolonomy4D U q) * F (pathBlockConf G (Nc := Nc) U)) := fun U ↦ by
    rw [hH U]
  calc ∫ U : Link4D Nf → G, f (plaquetteHolonomy4D U p) *
        (g (plaquetteHolonomy4D U q) * F (pathBlockConf G (Nc := Nc) U)) ∂(linkHaar4D G Nf)
      = ∫ U : Link4D Nf → G,
          (∫ c : G, f (plaquetteHolonomy4D (linkMul ℓ c U) p) ∂(probHaar G)) *
            (g (plaquetteHolonomy4D U q) * F (pathBlockConf G (Nc := Nc) U))
          ∂(linkHaar4D G Nf) :=
        integral_mul_noFeel ℓ hΨ hW hWn
    _ = ∫ U : Link4D Nf → G, (∫ x : G, f x ∂(probHaar G)) *
          (g (plaquetteHolonomy4D U q) * F (pathBlockConf G (Nc := Nc) U))
          ∂(linkHaar4D G Nf) :=
        integral_congr_ae (Filter.Eventually.of_forall hstep)
    _ = (∫ x : G, f x ∂(probHaar G)) * ∫ U : Link4D Nf → G,
          g (plaquetteHolonomy4D U q) * F (pathBlockConf G (Nc := Nc) U) ∂(linkHaar4D G Nf) :=
        integral_const_mul _ _
    _ = (∫ x : G, f x ∂(probHaar G)) * ((∫ x : G, g x ∂(probHaar G)) *
          ∫ V : Link4D Nc → G, F V ∂(linkHaar4D G Nc)) := by
        rw [integral_hol_mul_comp_pathBlockConf hNf hg hF q]

/-- **The product of two sums over the fine squares under a function of the block field.** With
    `n` the number of the fine squares, the integral over the fine box of
    `plaqSum f U · plaqSum g U · F (pathBlockConf U)` is
    `(n · ∫ f g + n (n − 1) · ∫ f · ∫ g) · ∫ F`. -/
theorem integral_plaqSum_mul_plaqSum_mul_comp_pathBlockConf [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {f g : G → ℝ} (hf : Continuous f) (hg : Continuous g)
    {F : (Link4D Nc → G) → ℝ} (hF : Continuous F) :
    ∫ U : Link4D Nf → G, plaqSum f U * (plaqSum g U * F (pathBlockConf G (Nc := Nc) U))
        ∂(linkHaar4D G Nf) =
      ((Fintype.card (Plaquette4D Nf) : ℝ) * (∫ x : G, f x * g x ∂(probHaar G)) +
        (Fintype.card (Plaquette4D Nf) : ℝ) * ((Fintype.card (Plaquette4D Nf) : ℝ) - 1) *
          ((∫ x : G, f x ∂(probHaar G)) * ∫ x : G, g x ∂(probHaar G))) *
        ∫ V : Link4D Nc → G, F V ∂(linkHaar4D G Nc) := by
  classical
  have hcont : ∀ p q : Plaquette4D Nf, Continuous (fun U : Link4D Nf → G ↦
      f (plaquetteHolonomy4D U p) *
        (g (plaquetteHolonomy4D U q) * F (pathBlockConf G (Nc := Nc) U))) := fun p q ↦
    (hf.comp (continuous_plaquetteHolonomy4D G p)).mul
      ((hg.comp (continuous_plaquetteHolonomy4D G q)).mul
        (hF.comp (continuous_pathBlockConf G)))
  have hint : ∀ p q : Plaquette4D Nf, Integrable (fun U : Link4D Nf → G ↦
      f (plaquetteHolonomy4D U p) *
        (g (plaquetteHolonomy4D U q) * F (pathBlockConf G (Nc := Nc) U)))
      (linkHaar4D G Nf) := fun p q ↦ integrable_continuous_linkHaar4D G (hcont p q)
  have hint' : ∀ p : Plaquette4D Nf, Integrable (fun U : Link4D Nf → G ↦
      ∑ q : Plaquette4D Nf, f (plaquetteHolonomy4D U p) *
        (g (plaquetteHolonomy4D U q) * F (pathBlockConf G (Nc := Nc) U)))
      (linkHaar4D G Nf) := fun p ↦
    integrable_continuous_linkHaar4D G (continuous_finsetSum _ fun q _ ↦ hcont p q)
  have hterm : ∀ p q : Plaquette4D Nf,
      ∫ U : Link4D Nf → G, f (plaquetteHolonomy4D U p) *
          (g (plaquetteHolonomy4D U q) * F (pathBlockConf G (Nc := Nc) U))
          ∂(linkHaar4D G Nf) =
        (∫ x : G, f x ∂(probHaar G)) * ((∫ x : G, g x ∂(probHaar G)) *
            ∫ V : Link4D Nc → G, F V ∂(linkHaar4D G Nc)) +
          (if p = q then (∫ x : G, f x * g x ∂(probHaar G)) *
              (∫ V : Link4D Nc → G, F V ∂(linkHaar4D G Nc)) -
            (∫ x : G, f x ∂(probHaar G)) * ((∫ x : G, g x ∂(probHaar G)) *
              ∫ V : Link4D Nc → G, F V ∂(linkHaar4D G Nc)) else 0) := fun p q ↦ by
    by_cases h : p = q
    · subst h
      have e : ∀ U : Link4D Nf → G, f (plaquetteHolonomy4D U p) *
            (g (plaquetteHolonomy4D U p) * F (pathBlockConf G (Nc := Nc) U)) =
          f (plaquetteHolonomy4D U p) * g (plaquetteHolonomy4D U p) *
            F (pathBlockConf G (Nc := Nc) U) := fun U ↦ (mul_assoc _ _ _).symm
      have h' : ∫ U : Link4D Nf → G, f (plaquetteHolonomy4D U p) *
            (g (plaquetteHolonomy4D U p) * F (pathBlockConf G (Nc := Nc) U))
            ∂(linkHaar4D G Nf) =
          (∫ x : G, f x * g x ∂(probHaar G)) * ∫ V : Link4D Nc → G, F V ∂(linkHaar4D G Nc) :=
        (integral_congr_ae (Filter.Eventually.of_forall e)).trans
          (integral_hol_mul_comp_pathBlockConf hNf (hf.mul hg) hF p)
      rw [h', ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), add_zero]
      exact integral_hol_mul_hol_mul_comp_pathBlockConf hNf hf hg hF h
  have hsum : ∀ U : Link4D Nf → G,
      plaqSum f U * (plaqSum g U * F (pathBlockConf G (Nc := Nc) U)) =
        ∑ p : Plaquette4D Nf, ∑ q : Plaquette4D Nf, f (plaquetteHolonomy4D U p) *
          (g (plaquetteHolonomy4D U q) * F (pathBlockConf G (Nc := Nc) U)) := fun U ↦ by
    unfold plaqSum
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
  calc ∫ U : Link4D Nf → G, plaqSum f U * (plaqSum g U * F (pathBlockConf G (Nc := Nc) U))
        ∂(linkHaar4D G Nf)
      = ∫ U : Link4D Nf → G, ∑ p : Plaquette4D Nf, ∑ q : Plaquette4D Nf,
          f (plaquetteHolonomy4D U p) *
            (g (plaquetteHolonomy4D U q) * F (pathBlockConf G (Nc := Nc) U))
          ∂(linkHaar4D G Nf) :=
        integral_congr_ae (Filter.Eventually.of_forall hsum)
    _ = ∑ p : Plaquette4D Nf, ∫ U : Link4D Nf → G, ∑ q : Plaquette4D Nf,
          f (plaquetteHolonomy4D U p) *
            (g (plaquetteHolonomy4D U q) * F (pathBlockConf G (Nc := Nc) U))
          ∂(linkHaar4D G Nf) :=
        integral_finsetSum _ fun p _ ↦ hint' p
    _ = ∑ p : Plaquette4D Nf, ∑ q : Plaquette4D Nf, ∫ U : Link4D Nf → G,
          f (plaquetteHolonomy4D U p) *
            (g (plaquetteHolonomy4D U q) * F (pathBlockConf G (Nc := Nc) U))
          ∂(linkHaar4D G Nf) :=
        Finset.sum_congr rfl fun p _ ↦ integral_finsetSum _ fun q _ ↦ hint p q
    _ = ∑ p : Plaquette4D Nf, ((Fintype.card (Plaquette4D Nf) : ℝ) *
            ((∫ x : G, f x ∂(probHaar G)) * ((∫ x : G, g x ∂(probHaar G)) *
              ∫ V : Link4D Nc → G, F V ∂(linkHaar4D G Nc))) +
          ((∫ x : G, f x * g x ∂(probHaar G)) *
              (∫ V : Link4D Nc → G, F V ∂(linkHaar4D G Nc)) -
            (∫ x : G, f x ∂(probHaar G)) * ((∫ x : G, g x ∂(probHaar G)) *
              ∫ V : Link4D Nc → G, F V ∂(linkHaar4D G Nc)))) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_congr rfl fun q _ ↦ hterm p q, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq,
          ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_univ p))]
    _ = ((Fintype.card (Plaquette4D Nf) : ℝ) * (∫ x : G, f x * g x ∂(probHaar G)) +
          (Fintype.card (Plaquette4D Nf) : ℝ) * ((Fintype.card (Plaquette4D Nf) : ℝ) - 1) *
            ((∫ x : G, f x ∂(probHaar G)) * ∫ x : G, g x ∂(probHaar G))) *
          ∫ V : Link4D Nc → G, F V ∂(linkHaar4D G Nc) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end Square

/-! ## Part 4. The curvature of the read tilt at tilt zero -/

section TiltZero

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The variance from the three moments. -/
private lemma var_alg (β b n m q Z A₁ A₂ : ℝ) (hZ : Z ≠ 0) :
    (β ^ 2 * ((n * q + n * (n - 1) * (m * m)) * Z) - 2 * β * b * (n * m * A₁) + b ^ 2 * A₂) / Z -
        (β * (n * m) - b * (A₁ / Z)) ^ 2 =
      β ^ 2 * (n * (q - m ^ 2)) + b ^ 2 * (A₂ / Z - (A₁ / Z) ^ 2) := by
  field_simp
  ring

/-- **The variance of the energy of the read tilt at tilt zero.** Under the coarse weight at `b`
    read on the fine box, the variance of Wilson's action of the fine box at `β` less Wilson's
    action of the coarse box at `b` read on the fine box is `β²` times the number of the fine
    squares times the Haar variance of `s`, plus `b²` times the variance of the sum over the
    squares in the coarse box at `b`: the fine squares are not correlated with each other or
    with the block field. -/
theorem tiltVar_readEnergy_zero (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (b β : ℝ) :
    tiltVar G (coarseRead G Nc (Nf := Nf) s b) (readEnergy G Nc (Nf := Nf) s b β) 0 =
      β ^ 2 * ((Fintype.card (Plaquette4D Nf) : ℝ) *
          ((∫ g : G, s g ^ 2 ∂(probHaar G)) - (∫ g : G, s g ∂(probHaar G)) ^ 2)) +
        b ^ 2 * actionVariance (G := G) s b Nc := by
  have hZne : wilsonPartition4D G s b Nc ≠ 0 := (wilsonPartition4D_pos G hs b Nc).ne'
  have hW : Continuous (wilsonBoltzmann4D s b : (Link4D Nc → G) → ℝ) :=
    continuous_wilsonBoltzmann4D G hs b
  have hWS : Continuous (fun V : Link4D Nc → G ↦ wilsonBoltzmann4D s b V * plaqSum s V) :=
    hW.mul (continuous_plaqSum hs)
  have hWS2 : Continuous (fun V : Link4D Nc → G ↦
      wilsonBoltzmann4D s b V * plaqSum s V ^ 2) := hW.mul ((continuous_plaqSum hs).pow 2)
  have hSf : Continuous (plaqSum s : (Link4D Nf → G) → ℝ) := continuous_plaqSum hs
  have hB : Continuous (pathBlockConf G (Nf := Nf) (Nc := Nc)) := continuous_pathBlockConf G
  have hi1 : Integrable (fun U : Link4D Nf → G ↦
      plaqSum s U * (plaqSum s U * wilsonBoltzmann4D s b (pathBlockConf G (Nc := Nc) U)))
      (linkHaar4D G Nf) :=
    integrable_continuous_linkHaar4D G (hSf.mul (hSf.mul (hW.comp hB)))
  have hi2 : Integrable (fun U : Link4D Nf → G ↦
      plaqSum s U * (wilsonBoltzmann4D s b (pathBlockConf G (Nc := Nc) U) *
        plaqSum s (pathBlockConf G (Nc := Nc) U))) (linkHaar4D G Nf) :=
    integrable_continuous_linkHaar4D G (hSf.mul (hWS.comp hB))
  have hi3 : Integrable (fun U : Link4D Nf → G ↦
      wilsonBoltzmann4D s b (pathBlockConf G (Nc := Nc) U) *
        plaqSum s (pathBlockConf G (Nc := Nc) U) ^ 2) (linkHaar4D G Nf) :=
    integrable_continuous_linkHaar4D G (hWS2.comp hB)
  have hpt : ∀ U : Link4D Nf → G,
      Real.exp (0 * readEnergy G Nc s b β U) *
          (readEnergy G Nc s b β U ^ 2 * coarseRead G Nc s b U) =
        β ^ 2 * (plaqSum s U *
            (plaqSum s U * wilsonBoltzmann4D s b (pathBlockConf G (Nc := Nc) U))) -
          2 * β * b * (plaqSum s U * (wilsonBoltzmann4D s b (pathBlockConf G (Nc := Nc) U) *
            plaqSum s (pathBlockConf G (Nc := Nc) U))) +
          b ^ 2 * (wilsonBoltzmann4D s b (pathBlockConf G (Nc := Nc) U) *
            plaqSum s (pathBlockConf G (Nc := Nc) U) ^ 2) := fun U ↦ by
    rw [zero_mul, Real.exp_zero, one_mul]
    unfold coarseRead readEnergy wilsonAction4D plaqSum
    ring
  have e1 : ∫ U : Link4D Nf → G,
        plaqSum s U * (plaqSum s U * wilsonBoltzmann4D s b (pathBlockConf G (Nc := Nc) U))
        ∂(linkHaar4D G Nf) =
      ((Fintype.card (Plaquette4D Nf) : ℝ) * (∫ x : G, s x * s x ∂(probHaar G)) +
        (Fintype.card (Plaquette4D Nf) : ℝ) * ((Fintype.card (Plaquette4D Nf) : ℝ) - 1) *
          ((∫ x : G, s x ∂(probHaar G)) * ∫ x : G, s x ∂(probHaar G))) *
        ∫ V : Link4D Nc → G, wilsonBoltzmann4D s b V ∂(linkHaar4D G Nc) :=
    integral_plaqSum_mul_plaqSum_mul_comp_pathBlockConf hNf hs hs hW
  have e2 : ∫ U : Link4D Nf → G,
        plaqSum s U * (wilsonBoltzmann4D s b (pathBlockConf G (Nc := Nc) U) *
          plaqSum s (pathBlockConf G (Nc := Nc) U)) ∂(linkHaar4D G Nf) =
      (Fintype.card (Plaquette4D Nf) : ℝ) * (∫ g : G, s g ∂(probHaar G)) *
        ∫ V : Link4D Nc → G, wilsonBoltzmann4D s b V * plaqSum s V ∂(linkHaar4D G Nc) :=
    integral_plaqSum_mul_comp_pathBlockConf hNf hs hWS
  have e3 : ∫ U : Link4D Nf → G, wilsonBoltzmann4D s b (pathBlockConf G (Nc := Nc) U) *
        plaqSum s (pathBlockConf G (Nc := Nc) U) ^ 2 ∂(linkHaar4D G Nf) =
      ∫ V : Link4D Nc → G, wilsonBoltzmann4D s b V * plaqSum s V ^ 2 ∂(linkHaar4D G Nc) :=
    integral_comp_pathBlockConf G hNf hWS2
  have hq : ∫ x : G, s x * s x ∂(probHaar G) = ∫ x : G, s x ^ 2 ∂(probHaar G) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (pow_two (s x)).symm)
  have hM2 : tiltMom G (coarseRead G Nc (Nf := Nf) s b) (readEnergy G Nc (Nf := Nf) s b β) 2 0 =
      β ^ 2 * (((Fintype.card (Plaquette4D Nf) : ℝ) * (∫ x : G, s x ^ 2 ∂(probHaar G)) +
          (Fintype.card (Plaquette4D Nf) : ℝ) * ((Fintype.card (Plaquette4D Nf) : ℝ) - 1) *
            ((∫ x : G, s x ∂(probHaar G)) * ∫ x : G, s x ∂(probHaar G))) *
          ∫ V : Link4D Nc → G, wilsonBoltzmann4D s b V ∂(linkHaar4D G Nc)) -
        2 * β * b * ((Fintype.card (Plaquette4D Nf) : ℝ) * (∫ g : G, s g ∂(probHaar G)) *
          ∫ V : Link4D Nc → G, wilsonBoltzmann4D s b V * plaqSum s V ∂(linkHaar4D G Nc)) +
        b ^ 2 * ∫ V : Link4D Nc → G, wilsonBoltzmann4D s b V * plaqSum s V ^ 2
          ∂(linkHaar4D G Nc) := by
    have hj1 : Integrable (fun U : Link4D Nf → G ↦ β ^ 2 * (plaqSum s U *
        (plaqSum s U * wilsonBoltzmann4D s b (pathBlockConf G (Nc := Nc) U))))
        (linkHaar4D G Nf) := hi1.const_mul _
    have hj2 : Integrable (fun U : Link4D Nf → G ↦ 2 * β * b * (plaqSum s U *
        (wilsonBoltzmann4D s b (pathBlockConf G (Nc := Nc) U) *
          plaqSum s (pathBlockConf G (Nc := Nc) U)))) (linkHaar4D G Nf) := hi2.const_mul _
    have hj3 : Integrable (fun U : Link4D Nf → G ↦ b ^ 2 *
        (wilsonBoltzmann4D s b (pathBlockConf G (Nc := Nc) U) *
          plaqSum s (pathBlockConf G (Nc := Nc) U) ^ 2)) (linkHaar4D G Nf) := hi3.const_mul _
    have hj12 : Integrable (fun U : Link4D Nf → G ↦ β ^ 2 * (plaqSum s U *
          (plaqSum s U * wilsonBoltzmann4D s b (pathBlockConf G (Nc := Nc) U))) -
        2 * β * b * (plaqSum s U * (wilsonBoltzmann4D s b (pathBlockConf G (Nc := Nc) U) *
          plaqSum s (pathBlockConf G (Nc := Nc) U)))) (linkHaar4D G Nf) := hj1.sub hj2
    unfold tiltMom
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add hj12 hj3,
      integral_sub hj1 hj2, integral_const_mul, integral_const_mul, integral_const_mul, e1, e2,
      e3, hq]
  have hM0 : tiltMom G (coarseRead G Nc (Nf := Nf) s b) (readEnergy G Nc (Nf := Nf) s b β) 0 0 =
      wilsonPartition4D G s b Nc := by
    rw [tiltMom_zero_at_zero, integral_coarseRead G Nc hNf hs b]
  have hM1 : tiltMom G (coarseRead G Nc (Nf := Nf) s b) (readEnergy G Nc (Nf := Nf) s b β) 1 0 /
        tiltMom G (coarseRead G Nc (Nf := Nf) s b) (readEnergy G Nc (Nf := Nf) s b β) 0 0 =
      β * ((Fintype.card (Plaquette4D Nf) : ℝ) * ∫ g : G, s g ∂(probHaar G)) -
        b * ymExpect4D G s b Nc (plaqSum s) :=
    tiltMean_readEnergy_zero G Nc hNf hs b β
  unfold tiltVar
  rw [hM1, hM2, hM0]
  unfold actionVariance ymExpect4D
  exact var_alg _ _ _ _ _ _ _ _ hZne

/-- **The curvature of the read tilt at tilt zero is the square of the colder setting times the
    curvature of the comparison of the coarse boxes.** The hotter setting `β` does not enter:
    the variances of the fine squares cancel between the half and the full box, as their means
    do in the slope. -/
theorem readCurv_zero {s : G → ℝ} (hs : Continuous s) (b β : ℝ) (N : ℕ) [NeZero N] :
    readCurv G s b β N 0 = b ^ 2 * defectCurvature s b N := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  unfold readCurv defectCurvature
  rw [tiltVar_readEnergy_zero G (boxHalf4D N) (boxHalf4D_double_eq N) hs b β,
    tiltVar_readEnergy_zero G (boxFull4D N) (boxFull4D_double_eq N) hs b β,
    actionVarianceHalf_of_pos s b hN, actionVarianceFull_of_pos s b hN,
    card_plaquette4D_half, card_plaquette4D_full]
  push_cast
  ring

/-- **A bound of the curvature of the read tilt on `[0, 1]` bounds the curvature of the coarse
    comparison.** -/
theorem sq_mul_defectCurvature_le_of_readCurv_le {s : G → ℝ} (hs : Continuous s) (b β : ℝ)
    (N : ℕ) [NeZero N] {w : ℝ}
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1, readCurv G s b β N t ≤ w) :
    b ^ 2 * defectCurvature s b N ≤ w := by
  rw [← readCurv_zero G hs b β N]
  exact hw 0 ⟨le_refl 0, zero_le_one⟩

/-- **The same where the bound is asked only at the cold tilts.** For `b ≥ 0`: if the coarse
    box reads at most the bar `B`, a bound `w` of the curvature of the read tilt at the tilts
    at which the two tilted boxes read at most `B` has `b² · defectCurvature s b N ≤ w`. -/
theorem sq_mul_defectCurvature_le_of_readCurv_where_cold {s : G → ℝ} (hs : Continuous s)
    {b : ℝ} (hb : 0 ≤ b) (β : ℝ) (N : ℕ) [NeZero N] {w B : ℝ}
    (hB : swapDefect4D G s b N ≤ B)
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1, readDefect G s b β N t ≤ B → readCurv G s b β N t ≤ w) :
    b ^ 2 * defectCurvature s b N ≤ w := by
  rw [← readCurv_zero G hs b β N]
  refine hw 0 ⟨le_refl 0, zero_le_one⟩ ?_
  rw [readDefect_zero G hs hb β N]
  exact hB

/-- **The same where the bound is asked only at the cold tilts at which the comparison
    rises.** For `b ≥ 0`: if the coarse box reads at most `B` and the comparison of the coarse
    boxes falls in its own setting at `b`, `b · defectSlope s b N < 0`, the read tilt rises at
    tilt zero and the bound `w` has `b² · defectCurvature s b N ≤ w`. -/
theorem sq_mul_defectCurvature_le_of_readCurv_where_cold_and_rising {s : G → ℝ}
    (hs : Continuous s) {b : ℝ} (hb : 0 ≤ b) (β : ℝ) (N : ℕ) [NeZero N] {w B : ℝ}
    (hB : swapDefect4D G s b N ≤ B) (hfall : b * defectSlope s b N < 0)
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1, readDefect G s b β N t ≤ B →
      0 < readShift G s b β N t → readCurv G s b β N t ≤ w) :
    b ^ 2 * defectCurvature s b N ≤ w := by
  rw [← readCurv_zero G hs b β N]
  refine hw 0 ⟨le_refl 0, zero_le_one⟩ ?_ ?_
  · rw [readDefect_zero G hs hb β N]
    exact hB
  · rw [readShift_zero G hs b β N]
    linarith

/-- **What `ReadCurvStep` asks of the coarse box.** For `b ≥ 0`, the statement `ReadCurvStep`
    at any depth gives `b² · defectCurvature ≤ 2 / 45` at the coarse box of the side `2N`. -/
theorem sq_mul_defectCurvature_le_of_readCurvStep {d : ℕ} (R : ContUnitaryRep G d) {b : ℝ}
    (hb : 0 ≤ b) (β : ℝ) (j N : ℕ) [NeZero N] [NeZero (2 * N)]
    (h : ReadCurvStep G R b β j N) :
    b ^ 2 * defectCurvature (charPlaq G R) b (2 * N) ≤ 2 / 45 := by
  obtain ⟨w, hbud, hw⟩ := h
  have h1 := sq_mul_defectCurvature_le_of_readCurv_le G (continuous_charPlaq G R) b β (2 * N) hw
  have hδ := deepBar_pos (j + 1)
  have hE : 0 ≤ Real.exp (deepBar (j + 1)) - 1 := by
    have := Real.add_one_le_exp (deepBar (j + 1))
    linarith
  have hmid : 0 ≤ b * (4 * (N : ℝ) * (2 * (d : ℝ) + 1) *
      (Fintype.card (Link3D (slice4 N) ⊕ Plaquette3D (slice4 N)) : ℝ) *
      (Real.exp (deepBar (j + 1)) - 1)) :=
    mul_nonneg hb (mul_nonneg (by positivity) hE)
  linarith

/-- **What `ReadCurvStepWhereCold` asks of the coarse box.** For `b ≥ 0`, where the coarse box
    of the side `2N` at `b` reads at most `1 / 44`, the statement `ReadCurvStepWhereCold` at any
    depth gives `b² · defectCurvature ≤ 2 / 45` at that box. -/
theorem sq_mul_defectCurvature_le_of_readCurvStepWhereCold {d : ℕ} (R : ContUnitaryRep G d)
    {b : ℝ} (hb : 0 ≤ b) (β : ℝ) (j N : ℕ) [NeZero N] [NeZero (2 * N)]
    (hcold : swapDefect4D G (charPlaq G R) b (2 * N) ≤ 1 / 44)
    (h : ReadCurvStepWhereCold G R b β j N) :
    b ^ 2 * defectCurvature (charPlaq G R) b (2 * N) ≤ 2 / 45 := by
  obtain ⟨w, hw0, hbud, hw⟩ := h
  have h1 := sq_mul_defectCurvature_le_of_readCurv_where_cold G (continuous_charPlaq G R) hb β
    (2 * N) hcold hw
  have hδ := deepBar_pos (j + 1)
  have hE : 0 ≤ Real.exp (deepBar (j + 1)) - 1 := by
    have := Real.add_one_le_exp (deepBar (j + 1))
    linarith
  have hmid : 0 ≤ b * (4 * (N : ℝ) * (2 * (d : ℝ) + 1) *
      (Fintype.card (Link3D (slice4 N) ⊕ Plaquette3D (slice4 N)) : ℝ) *
      (Real.exp (deepBar (j + 1)) - 1)) :=
    mul_nonneg hb (mul_nonneg (by positivity) hE)
  linarith

end TiltZero

end

end Aperanton.CurvatureOfTheReadTiltAtTiltZeroAndTwoFineSquaresUnderTheBlockField4D
