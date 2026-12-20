/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D
import Aperanton.CovariantStapledBlockGauge4D

/-!
# The squares off the coarse planes under a weight on the squares of the coarse planes, and
the moved end of the move

Namespace
`Aperanton.OffPlaneSquaresUnderTheWeightOnTheCoarsePlanesAndTheMovedEndOfTheMove4D`.

On a fine box of the doubled sides a fine square is a square of a coarse plane where the two
coordinates of its site across its plane are even, and it is off the coarse planes
(`OffPlane`) where one of them is odd.

* `TwoOddLink ℓ`: two coordinates of the site of the link `ℓ`, other than its direction, are
  odd. `twoOddLink_firstUnread`, `twoOddLink_secondUnread`: the two unread links of a square
  off the coarse planes are such links. `hol_linkMul_of_twoOdd`: a left translation of such a
  link leaves every square that is not off the coarse planes.
  `pathBlockConf_linkMul_of_twoOdd`: it leaves the block field.
  `coarsePlaneSum_linkMul_of_twoOdd`: it leaves the sum over the fine squares of the coarse
  planes.
* `offPlaneSet`, `offPlaneCount`, `offPlaneSum`: the set and the number of the squares off
  the coarse planes, and the sum of a function over them.
  `plaqSum_eq_coarsePlaneSum_add_offPlaneSum`:
  `plaqSum f U = coarsePlaneSum Nc f U + offPlaneSum f U`.
  `card_plaquette4D_eq_add_offPlaneCount`: the number of the fine squares is four times the
  number of the coarse squares plus `offPlaneCount`. `offPlaneCount_full`: the full fine box
  of the side `2N` has twice as many squares off the coarse planes as the half fine box.
* For a continuous `Φ` of the fine configurations that does not change under the left
  translations of the links with two odd coordinates other than their direction:
  `integral_hol_mul_of_offPlane` (for a square `p` off the coarse planes the integral of
  `f (U_p) · Φ U` is `∫ f · ∫ Φ`), `integral_hol_mul_hol_mul_of_offPlane` (two different such
  squares), `integral_offPlaneSum_mul` and `integral_offPlaneSum_mul_offPlaneSum_mul` (with
  `n = offPlaneCount`: `n ∫ f ∫ Φ` and `(n ∫ f g + n (n − 1) ∫ f ∫ g) ∫ Φ`).
* `tiltMean_offPlaneSum_zero`, `tiltVar_offPlaneSum_zero`: under such a weight of nonzero
  integral the mean of `offPlaneSum f` is `n ∫ f` and its variance is `n (∫ f² − (∫ f)²)`.
  `hasDerivAt_envDefect_offPlaneSum_zero`, `two_mul_tiltVar_offPlaneSum_zero_sub`: on the two
  fine boxes of the side `2N`, for two such weights, the comparison of the weights tilted by
  `offPlaneSum f` has the derivative zero at tilt zero, and twice the variance of
  `offPlaneSum f` on the half box less its variance on the full box is zero.
* `planeDefect G s N τ`, `planeShift`, `planeCurv`: the comparison of the two fine boxes of
  the side `2N` for the weight `exp (τ coarsePlaneSum)` alone, the shift of the mean and the
  curvature along `τ`; `hasDerivAt_planeDefect`, `hasDerivAt_planeShift`.
  `planeDefect_eq_swapDefect4D`: for a continuous class function `s`,
  `planeDefect G s N τ = swapDefect4D G (convLog s τ 0) 1 N`.
  `hasDerivAt_swapDefect4D_convLog`: the function `τ ↦ swapDefect4D G (convLog s τ 0) 1 N`
  has the derivative `planeShift G s N τ`.
* `moveShift_one`, `moveCurv_one`: for a continuous `s` and every real `β`, at the moved end
  of the move of the setting onto the squares of the coarse planes,
  `moveShift G s β N 1 = 3β · planeShift G s N (4β)` and
  `moveCurv G s β N 1 = 9β² · planeCurv G s N (4β)`.
* For a continuous class function `s` and `0 ≤ β`:
  `swapDefect4D_le_convLog_sub_planeShift_of_moveCurv_le` (if `moveCurv ≤ w` on `(0, 1)`:
  `swapDefect4D G s β (2N) ≤ swapDefect4D G (convLog s (4β) 0) 1 N − 3β · planeShift G s N (4β)
  + w / 2`), `swapDefect4D_convLog_le_add_planeShift_of_le_moveCurv` (if `−w ≤ moveCurv` on
  `(0, 1)`: `swapDefect4D G (convLog s (4β) 0) 1 N ≤ swapDefect4D G s β (2N)
  + 3β · planeShift G s N (4β) + w / 2`), and the two brackets of the moved end
  `convLog_bracket_of_le_moveCurv`, `convLog_bracket_of_moveCurv_le`: under `−w ≤ moveCurv`
  the comparison at the moved end lies between `swapDefect4D G s β (2N) − w / 2` and
  `swapDefect4D G s β (2N) + 3β · planeShift G s N (4β) + w / 2`; under `moveCurv ≤ w` it lies
  between `swapDefect4D G s β (2N) + 3β · planeShift G s N (4β) − w / 2` and
  `swapDefect4D G s β (2N) + w / 2`.

Every bound of the last item asks a one-sided bound of the curvature along the move.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.OffPlaneSquaresUnderTheWeightOnTheCoarsePlanesAndTheMovedEndOfTheMove4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.UnboundedCold Aperanton.SwapDefectEnlargement
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung Aperanton.WilsonTimeSymmetries4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.StepFromExponentialMeansOnBothBoxesAndTheShiftOfTheMeanAlongTheTilt4D
open Aperanton.RelativeRateOfTheShiftOfTheMeanAlongTheTiltOfTwoEnergies4D
open Aperanton.CurvatureOfTheReadTiltAskedOnlyAtTheColdTilts4D
open Aperanton.FineSquaresUnderTheBlockFieldAndTheSlopeOfTheReadTiltAtTiltZero4D
open Aperanton.CurvatureOfTheReadTiltAtTiltZeroAndTwoFineSquaresUnderTheBlockField4D
open Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D
open Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D
open Aperanton.SquaresOfThePathBlockMapAndTheCutOffPartOfTheBlockedLattice4D
  (val_dblSite4D shiftSite4D_apply_of_ne)
open Aperanton.CovariantStapledBlockGauge4D (blockSiteEquiv blockSite4D fineOffset boolStep)
open Aperanton.ComparisonStepFromTheLogarithmsOfTheTwoTotals4D (swapDefect4D_eq_logs)
open Aperanton.DressedBlockedTheory4D (boxHalf4D_double_eq boxFull4D_double_eq)
open Aperanton.Klitys (plaqSum continuous_plaqSum)
open Aperanton.Psychrotes (linkMul)
open Aperanton.OneStep4D (NoFeel integral_mul_noFeel)

noncomputable section

/-! ## Part 1. The squares off the coarse planes and the links that no coarse plane holds -/

section Geometry

variable {Nc Nf : Fin 4 → ℕ}

/-- A fine square is off the coarse planes when a coordinate of its site across its plane is
    odd. -/
def OffPlane (p : Plaquette4D Nf) : Prop :=
  ∃ ρ : Fin 4, ρ ≠ p.2.1.1 ∧ ρ ≠ p.2.1.2 ∧ (p.1 ρ).val % 2 = 1

instance instDecidableOffPlane (p : Plaquette4D Nf) : Decidable (OffPlane p) := by
  unfold OffPlane
  infer_instance

/-- A fine link whose site has two odd coordinates other than the direction of the link. -/
def TwoOddLink (ℓ : Link4D Nf) : Prop :=
  ∃ κ₁ κ₂ : Fin 4, κ₁ ≠ κ₂ ∧ κ₁ ≠ ℓ.2 ∧ κ₂ ≠ ℓ.2 ∧
    (ℓ.1 κ₁).val % 2 = 1 ∧ (ℓ.1 κ₂).val % 2 = 1

/-- The coordinate of a shifted site in the direction of the shift, modulo two. -/
private lemma val_shift_self_mod_two [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (x : Site4D Nf) (μ : Fin 4) :
    ((shiftSite4D x μ) μ).val % 2 = ((x μ).val + 1) % 2 := by
  have hpos : 0 < Nc μ := Nat.pos_of_ne_zero (NeZero.ne (Nc μ))
  have h2 := hNf μ
  have : Fact (1 < Nf μ) := ⟨by omega⟩
  have : NeZero (Nf μ) := ⟨by omega⟩
  have hs : (shiftSite4D x μ) μ = x μ + 1 := by
    unfold shiftSite4D
    exact Function.update_self _ _ _
  rw [hs, ZMod.val_add, ZMod.val_one]
  exact Nat.mod_mod_of_dvd _ ⟨Nc μ, h2⟩

/-- The site of the first unread link of a square has an odd coordinate in the second
    direction of the square. -/
private lemma firstUnread_odd [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (p : Plaquette4D Nf) : ((firstUnread p).1 p.2.1.2).val % 2 = 1 := by
  unfold firstUnread
  split_ifs with h
  · exact h
  · change ((shiftSite4D p.1 p.2.1.2) p.2.1.2).val % 2 = 1
    have h2 := val_shift_self_mod_two hNf p.1 p.2.1.2
    omega

/-- The site of the second unread link of a square has an odd coordinate in the first
    direction of the square. -/
private lemma secondUnread_odd [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (p : Plaquette4D Nf) : ((secondUnread p).1 p.2.1.1).val % 2 = 1 := by
  unfold secondUnread
  split_ifs with h
  · exact h
  · change ((shiftSite4D p.1 p.2.1.1) p.2.1.1).val % 2 = 1
    have h2 := val_shift_self_mod_two hNf p.1 p.2.1.1
    omega

/-- **The first unread link of a square off the coarse planes has two odd coordinates other
    than its direction.** -/
theorem twoOddLink_firstUnread [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {p : Plaquette4D Nf} (hp : OffPlane p) : TwoOddLink (firstUnread p) := by
  obtain ⟨ρ, h1, h2, ho⟩ := hp
  refine ⟨p.2.1.2, ρ, h2.symm, ?_, ?_, firstUnread_odd hNf p, ?_⟩
  · rw [firstUnread_snd]
    exact (ne_of_lt p.2.2).symm
  · rw [firstUnread_snd]
    exact h1
  · rw [firstUnread_fst_of_ne p h2]
    exact ho

/-- **The second unread link of a square off the coarse planes has two odd coordinates other
    than its direction.** -/
theorem twoOddLink_secondUnread [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {p : Plaquette4D Nf} (hp : OffPlane p) : TwoOddLink (secondUnread p) := by
  obtain ⟨ρ, h1, h2, ho⟩ := hp
  refine ⟨p.2.1.1, ρ, h1.symm, ?_, ?_, secondUnread_odd hNf p, ?_⟩
  · rw [secondUnread_snd]
    exact ne_of_lt p.2.2
  · rw [secondUnread_snd]
    exact h2
  · rw [secondUnread_fst_of_ne p h1]
    exact ho

/-- A link at a site whose coordinates off two directions are even, in one of the two
    directions, does not have two odd coordinates other than its direction. -/
private lemma link_ne_of_twoOdd {z : Site4D Nf} {μ ν : Fin 4}
    (hz : ∀ c : Fin 4, c ≠ μ → c ≠ ν → (z c).val % 2 = 0) {ℓ : Link4D Nf}
    (hℓ : TwoOddLink ℓ) : ((z, μ) : Link4D Nf) ≠ ℓ := by
  obtain ⟨κ₁, κ₂, h12, h1, h2, o1, o2⟩ := hℓ
  intro h
  subst h
  have o1' : (z κ₁).val % 2 = 1 := o1
  have o2' : (z κ₂).val % 2 = 1 := o2
  have h1' : κ₁ ≠ μ := h1
  have h2' : κ₂ ≠ μ := h2
  by_cases hk : κ₁ = ν
  · have h3 : κ₂ ≠ ν := fun h' ↦ h12 (hk.trans h'.symm)
    have h4 := hz κ₂ h2' h3
    omega
  · have h4 := hz κ₁ h1' hk
    omega

/-- **A link with two odd coordinates other than its direction is no link of a square of the
    coarse planes.** A left translation of such a link leaves every square that is not off the
    coarse planes. -/
theorem hol_linkMul_of_twoOdd {G : Type*} [Group G] {q : Plaquette4D Nf} (hq : ¬ OffPlane q)
    {ℓ : Link4D Nf} (hℓ : TwoOddLink ℓ) (c : G) (U : Link4D Nf → G) :
    plaquetteHolonomy4D (linkMul ℓ c U) q = plaquetteHolonomy4D U q := by
  have he : ∀ ρ : Fin 4, ρ ≠ q.2.1.1 → ρ ≠ q.2.1.2 → (q.1 ρ).val % 2 = 0 := fun ρ h1 h2 ↦ by
    by_contra h
    exact hq ⟨ρ, h1, h2, by omega⟩
  have e2 : ∀ ρ : Fin 4, ρ ≠ q.2.1.2 → ρ ≠ q.2.1.1 →
      ((shiftSite4D q.1 q.2.1.1) ρ).val % 2 = 0 := fun ρ h1 h2 ↦ by
    rw [shiftSite4D_apply_of_ne q.1 h2]
    exact he ρ h2 h1
  have e3 : ∀ ρ : Fin 4, ρ ≠ q.2.1.1 → ρ ≠ q.2.1.2 →
      ((shiftSite4D q.1 q.2.1.2) ρ).val % 2 = 0 := fun ρ h1 h2 ↦ by
    rw [shiftSite4D_apply_of_ne q.1 h2]
    exact he ρ h1 h2
  have e4 : ∀ ρ : Fin 4, ρ ≠ q.2.1.2 → ρ ≠ q.2.1.1 → (q.1 ρ).val % 2 = 0 :=
    fun ρ h1 h2 ↦ he ρ h2 h1
  exact plaquetteHolonomy4D_linkMul_of_ne ℓ c U q (link_ne_of_twoOdd he hℓ)
    (link_ne_of_twoOdd e2 hℓ) (link_ne_of_twoOdd e3 hℓ) (link_ne_of_twoOdd e4 hℓ)

/-- **The path block map does not read a link with two odd coordinates other than its
    direction.** -/
theorem pathBlockConf_linkMul_of_twoOdd {G : Type*} [Group G] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {ℓ : Link4D Nf} (hℓ : TwoOddLink ℓ) (c : G)
    (U : Link4D Nf → G) :
    pathBlockConf G (Nc := Nc) (linkMul ℓ c U) = pathBlockConf G (Nc := Nc) U := by
  obtain ⟨x, μ⟩ := ℓ
  obtain ⟨κ₁, κ₂, -, h1, -, o1, -⟩ := hℓ
  exact pathBlockConf_linkMul_of_odd hNf h1 o1 c U

/-- The parity of a coordinate of a doubled site. -/
private lemma dbl_even [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (X : Site4D Nc) (ρ : Fin 4) : ((dblSite4D (Nf := Nf) X) ρ).val % 2 = 0 := by
  rw [val_dblSite4D hNf X ρ]
  omega

/-- A square at a site whose coordinates across the plane are even is not off the coarse
    planes. -/
private lemma not_offPlane_of_even {y : Site4D Nf} {pl : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }}
    (h : ∀ ρ : Fin 4, ρ ≠ pl.1.1 → ρ ≠ pl.1.2 → (y ρ).val % 2 = 0) :
    ¬ OffPlane ((y, pl) : Plaquette4D Nf) := by
  rintro ⟨ρ, h1, h2, ho⟩
  have h3 := h ρ h1 h2
  have ho' : (y ρ).val % 2 = 1 := ho
  omega

/-- The four fine squares of a coarse square are not off the coarse planes. -/
private lemma not_offPlane_four [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (P : Plaquette4D Nc) :
    ¬ OffPlane ((dblSite4D P.1, P.2) : Plaquette4D Nf) ∧
      ¬ OffPlane ((shiftSite4D (dblSite4D P.1) P.2.1.1, P.2) : Plaquette4D Nf) ∧
      ¬ OffPlane ((shiftSite4D (dblSite4D P.1) P.2.1.2, P.2) : Plaquette4D Nf) ∧
      ¬ OffPlane
        ((shiftSite4D (shiftSite4D (dblSite4D P.1) P.2.1.1) P.2.1.2, P.2) : Plaquette4D Nf) := by
  refine ⟨not_offPlane_of_even fun ρ _ _ ↦ dbl_even hNf P.1 ρ,
    not_offPlane_of_even fun ρ h1 _ ↦ ?_, not_offPlane_of_even fun ρ _ h2 ↦ ?_,
    not_offPlane_of_even fun ρ h1 h2 ↦ ?_⟩
  · rw [shiftSite4D_apply_of_ne _ h1]
    exact dbl_even hNf P.1 ρ
  · rw [shiftSite4D_apply_of_ne _ h2]
    exact dbl_even hNf P.1 ρ
  · rw [shiftSite4D_apply_of_ne _ h2, shiftSite4D_apply_of_ne _ h1]
    exact dbl_even hNf P.1 ρ

/-- **The sum over the fine squares of the coarse planes does not feel a link with two odd
    coordinates other than its direction.** -/
theorem coarsePlaneSum_linkMul_of_twoOdd {G : Type*} [Group G] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (s : G → ℝ) {ℓ : Link4D Nf} (hℓ : TwoOddLink ℓ)
    (c : G) (U : Link4D Nf → G) :
    coarsePlaneSum Nc s (linkMul ℓ c U) = coarsePlaneSum Nc s U := by
  unfold coarsePlaneSum
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  obtain ⟨h1, h2, h3, h4⟩ := not_offPlane_four (Nf := Nf) hNf P
  rw [hol_linkMul_of_twoOdd h1 hℓ c U, hol_linkMul_of_twoOdd h2 hℓ c U,
    hol_linkMul_of_twoOdd h3 hℓ c U, hol_linkMul_of_twoOdd h4 hℓ c U]

end Geometry

/-! ## Part 2. Every fine square is a square of a coarse plane or off the coarse planes -/

section Split

variable {Nc Nf : Fin 4 → ℕ}

/-- The offsets of the fine square `(i, j)` of a coarse square of the plane `(a, b)`. -/
private def planeEta (a b : Fin 4) (i j : Bool) : Fin 4 → Bool :=
  fun c ↦ if c = a then i else if c = b then j else false

private lemma planeEta_fst (a b : Fin 4) (i j : Bool) : planeEta a b i j a = i := by
  simp [planeEta]

private lemma planeEta_snd {a b : Fin 4} (hab : a ≠ b) (i j : Bool) :
    planeEta a b i j b = j := by
  simp [planeEta, hab.symm]

private lemma planeEta_off {a b c : Fin 4} (hca : c ≠ a) (hcb : c ≠ b) (i j : Bool) :
    planeEta a b i j c = false := by
  simp [planeEta, hca, hcb]

/-- A coordinate of a block site with the offset zero. -/
private lemma blockSite4D_of_false (x : Site4D Nc) {η : Fin 4 → Bool} {c : Fin 4}
    (h : η c = false) : blockSite4D (Nf := Nf) x η c = dblSite4D (Nf := Nf) x c := by
  simp [blockSite4D, fineOffset, boolStep, h]

/-- A coordinate of a block site with the offset one. -/
private lemma blockSite4D_of_true (x : Site4D Nc) {η : Fin 4 → Bool} {c : Fin 4}
    (h : η c = true) : blockSite4D (Nf := Nf) x η c = dblSite4D (Nf := Nf) x c + 1 := by
  simp [blockSite4D, fineOffset, boolStep, h]

/-- The coordinate of a shifted site in the direction of the shift. -/
private lemma shift_self (y : Site4D Nf) (μ : Fin 4) : shiftSite4D y μ μ = y μ + 1 := by
  unfold shiftSite4D
  exact Function.update_self _ _ _

private lemma blockSite4D_planeEta_ff (x : Site4D Nc) {a b : Fin 4} (hab : a ≠ b) :
    blockSite4D (Nf := Nf) x (planeEta a b false false) = dblSite4D x := by
  funext c
  by_cases hca : c = a
  · subst hca
    exact blockSite4D_of_false x (planeEta_fst c b false false)
  · by_cases hcb : c = b
    · subst hcb
      exact blockSite4D_of_false x (planeEta_snd hab false false)
    · exact blockSite4D_of_false x (planeEta_off hca hcb false false)

private lemma blockSite4D_planeEta_tf (x : Site4D Nc) {a b : Fin 4} (hab : a ≠ b) :
    blockSite4D (Nf := Nf) x (planeEta a b true false) = shiftSite4D (dblSite4D x) a := by
  funext c
  by_cases hca : c = a
  · subst hca
    rw [blockSite4D_of_true x (planeEta_fst c b true false), shift_self]
  · rw [shiftSite4D_apply_of_ne _ hca]
    by_cases hcb : c = b
    · subst hcb
      exact blockSite4D_of_false x (planeEta_snd hab true false)
    · exact blockSite4D_of_false x (planeEta_off hca hcb true false)

private lemma blockSite4D_planeEta_ft (x : Site4D Nc) {a b : Fin 4} (hab : a ≠ b) :
    blockSite4D (Nf := Nf) x (planeEta a b false true) = shiftSite4D (dblSite4D x) b := by
  funext c
  by_cases hcb : c = b
  · subst hcb
    rw [blockSite4D_of_true x (planeEta_snd hab false true), shift_self]
  · rw [shiftSite4D_apply_of_ne _ hcb]
    by_cases hca : c = a
    · subst hca
      exact blockSite4D_of_false x (planeEta_fst c b false true)
    · exact blockSite4D_of_false x (planeEta_off hca hcb false true)

private lemma blockSite4D_planeEta_tt (x : Site4D Nc) {a b : Fin 4} (hab : a ≠ b) :
    blockSite4D (Nf := Nf) x (planeEta a b true true) =
      shiftSite4D (shiftSite4D (dblSite4D x) a) b := by
  funext c
  by_cases hca : c = a
  · subst hca
    rw [blockSite4D_of_true x (planeEta_fst c b true true), shiftSite4D_apply_of_ne _ hab,
      shift_self]
  · by_cases hcb : c = b
    · subst hcb
      rw [blockSite4D_of_true x (planeEta_snd hab true true), shift_self,
        shiftSite4D_apply_of_ne _ hca]
    · rw [shiftSite4D_apply_of_ne _ hcb, shiftSite4D_apply_of_ne _ hca]
      exact blockSite4D_of_false x (planeEta_off hca hcb true true)

/-- A coordinate of a block site is odd exactly where its offset is one. -/
private lemma blockSite4D_odd_iff [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (x : Site4D Nc) (η : Fin 4 → Bool) (c : Fin 4) :
    ((blockSite4D (Nf := Nf) x η) c).val % 2 = 1 ↔ η c = true := by
  have h : decide (((blockSite4D (Nf := Nf) x η) c).val % 2 = 1) = η c :=
    congrFun (congrArg Prod.snd ((blockSiteEquiv hNf).symm_apply_apply (x, η))) c
  rw [← h, decide_eq_true_iff]

/-- The fine square of the coarse square `P` at the offsets `(i, j)` in its plane. -/
private def planeSquare (P : Plaquette4D Nc) (i j : Bool) : Plaquette4D Nf :=
  (blockSite4D P.1 (planeEta P.2.1.1 P.2.1.2 i j), P.2)

/-- The coarse square and the offsets of a fine square. -/
private def planeIndex [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (p : Plaquette4D Nf) : Plaquette4D Nc × (Bool × Bool) :=
  ((((blockSiteEquiv hNf).symm p.1).1, p.2),
    (((blockSiteEquiv hNf).symm p.1).2 p.2.1.1, ((blockSiteEquiv hNf).symm p.1).2 p.2.1.2))

private lemma not_offPlane_planeSquare [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (P : Plaquette4D Nc) (i j : Bool) :
    ¬ OffPlane (planeSquare (Nf := Nf) P i j) := by
  rintro ⟨ρ, h1, h2, h3⟩
  have h1' : ρ ≠ P.2.1.1 := h1
  have h2' : ρ ≠ P.2.1.2 := h2
  have h3' : ((blockSite4D (Nf := Nf) P.1 (planeEta P.2.1.1 P.2.1.2 i j)) ρ).val % 2 = 1 := h3
  have h4 := (blockSite4D_odd_iff hNf P.1 _ ρ).mp h3'
  rw [planeEta_off h1' h2'] at h4
  exact Bool.false_ne_true h4

private lemma planeSquare_planeIndex [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {p : Plaquette4D Nf} (hp : ¬ OffPlane p) :
    planeSquare (planeIndex hNf p).1 (planeIndex hNf p).2.1 (planeIndex hNf p).2.2 = p := by
  have hη : ∀ c : Fin 4, c ≠ p.2.1.1 → c ≠ p.2.1.2 →
      ((blockSiteEquiv hNf).symm p.1).2 c = false := fun c h1 h2 ↦ by
    have e : ((blockSiteEquiv hNf).symm p.1).2 c = decide ((p.1 c).val % 2 = 1) := rfl
    rw [e, decide_eq_false_iff_not]
    exact fun ho ↦ hp ⟨c, h1, h2, ho⟩
  have hpe : planeEta p.2.1.1 p.2.1.2 (((blockSiteEquiv hNf).symm p.1).2 p.2.1.1)
      (((blockSiteEquiv hNf).symm p.1).2 p.2.1.2) = ((blockSiteEquiv hNf).symm p.1).2 := by
    funext c
    by_cases hca : c = p.2.1.1
    · rw [hca]
      exact planeEta_fst _ _ _ _
    · by_cases hcb : c = p.2.1.2
      · rw [hcb]
        exact planeEta_snd (ne_of_lt p.2.2) _ _
      · rw [planeEta_off hca hcb, hη c hca hcb]
  have hsite : blockSite4D (Nf := Nf) ((blockSiteEquiv hNf).symm p.1).1
      ((blockSiteEquiv hNf).symm p.1).2 = p.1 := (blockSiteEquiv hNf).apply_symm_apply p.1
  refine Prod.ext ?_ rfl
  change blockSite4D (Nf := Nf) ((blockSiteEquiv hNf).symm p.1).1
    (planeEta p.2.1.1 p.2.1.2 (((blockSiteEquiv hNf).symm p.1).2 p.2.1.1)
      (((blockSiteEquiv hNf).symm p.1).2 p.2.1.2)) = p.1
  rw [hpe]
  exact hsite

private lemma planeIndex_planeSquare [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (P : Plaquette4D Nc) (i j : Bool) :
    planeIndex hNf (planeSquare (Nf := Nf) P i j) = (P, (i, j)) := by
  have h0 : (blockSiteEquiv hNf).symm
      (blockSite4D (Nf := Nf) P.1 (planeEta P.2.1.1 P.2.1.2 i j)) =
        (P.1, planeEta P.2.1.1 P.2.1.2 i j) :=
    (blockSiteEquiv hNf).symm_apply_apply (P.1, planeEta P.2.1.1 P.2.1.2 i j)
  have hab : P.2.1.1 ≠ P.2.1.2 := ne_of_lt P.2.2
  change ((((blockSiteEquiv hNf).symm
        (blockSite4D (Nf := Nf) P.1 (planeEta P.2.1.1 P.2.1.2 i j))).1, P.2),
      (((blockSiteEquiv hNf).symm
        (blockSite4D (Nf := Nf) P.1 (planeEta P.2.1.1 P.2.1.2 i j))).2 P.2.1.1,
       ((blockSiteEquiv hNf).symm
        (blockSite4D (Nf := Nf) P.1 (planeEta P.2.1.1 P.2.1.2 i j))).2 P.2.1.2)) = (P, (i, j))
  rw [h0]
  exact Prod.ext rfl (Prod.ext (planeEta_fst _ _ _ _) (planeEta_snd hab _ _))

/-- The sum over the fine squares that are not off the coarse planes, coarse square by coarse
    square. -/
private lemma sum_not_offPlane [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (g : Plaquette4D Nf → ℝ) :
    ∑ p ∈ (Finset.univ.filter fun p : Plaquette4D Nf ↦ ¬ OffPlane p), g p =
      ∑ P : Plaquette4D Nc,
        (g (dblSite4D P.1, P.2) + g (shiftSite4D (dblSite4D P.1) P.2.1.1, P.2) +
          (g (shiftSite4D (dblSite4D P.1) P.2.1.2, P.2) +
            g (shiftSite4D (shiftSite4D (dblSite4D P.1) P.2.1.1) P.2.1.2, P.2))) := by
  have h1 : ∑ p ∈ (Finset.univ.filter fun p : Plaquette4D Nf ↦ ¬ OffPlane p), g p =
      ∑ z : Plaquette4D Nc × (Bool × Bool), g (planeSquare z.1 z.2.1 z.2.2) :=
    Finset.sum_nbij' (planeIndex hNf) (fun z ↦ planeSquare z.1 z.2.1 z.2.2)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun z _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, not_offPlane_planeSquare hNf z.1 z.2.1 z.2.2⟩)
      (fun p hp ↦ planeSquare_planeIndex hNf (Finset.mem_filter.mp hp).2)
      (fun z _ ↦ planeIndex_planeSquare hNf z.1 z.2.1 z.2.2)
      (fun p hp ↦ congrArg g (planeSquare_planeIndex hNf (Finset.mem_filter.mp hp).2).symm)
  have e : ∀ k : Bool × Bool → ℝ, ∑ ij : Bool × Bool, k ij =
      k (true, true) + k (true, false) + (k (false, true) + k (false, false)) := fun k ↦ by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  have hab : P.2.1.1 ≠ P.2.1.2 := ne_of_lt P.2.2
  have e11 : planeSquare (Nf := Nf) P true true =
      (shiftSite4D (shiftSite4D (dblSite4D P.1) P.2.1.1) P.2.1.2, P.2) :=
    Prod.ext (blockSite4D_planeEta_tt P.1 hab) rfl
  have e10 : planeSquare (Nf := Nf) P true false =
      (shiftSite4D (dblSite4D P.1) P.2.1.1, P.2) :=
    Prod.ext (blockSite4D_planeEta_tf P.1 hab) rfl
  have e01 : planeSquare (Nf := Nf) P false true =
      (shiftSite4D (dblSite4D P.1) P.2.1.2, P.2) :=
    Prod.ext (blockSite4D_planeEta_ft P.1 hab) rfl
  have e00 : planeSquare (Nf := Nf) P false false = (dblSite4D P.1, P.2) :=
    Prod.ext (blockSite4D_planeEta_ff P.1 hab) rfl
  have e4 := e (fun ij ↦ g (planeSquare P ij.1 ij.2))
  rw [e11, e10, e01, e00] at e4
  rw [show (∑ y : Bool × Bool, g (planeSquare (P, y).1 (P, y).2.1 (P, y).2.2)) =
    ∑ ij : Bool × Bool, (fun ij : Bool × Bool ↦ g (planeSquare P ij.1 ij.2)) ij from rfl, e4]
  ring

/-- The set of the fine squares off the coarse planes. -/
def offPlaneSet (Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] : Finset (Plaquette4D Nf) :=
  Finset.univ.filter fun p : Plaquette4D Nf ↦ OffPlane p

private lemma mem_offPlaneSet [∀ μ, NeZero (Nf μ)] {p : Plaquette4D Nf} :
    p ∈ offPlaneSet Nf ↔ OffPlane p := by
  unfold offPlaneSet
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

/-- The number of the fine squares off the coarse planes. -/
def offPlaneCount (Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] : ℕ := (offPlaneSet Nf).card

/-- The sum of a function over the fine squares off the coarse planes. -/
def offPlaneSum {G : Type*} [Group G] [∀ μ, NeZero (Nf μ)] (f : G → ℝ)
    (U : Link4D Nf → G) : ℝ :=
  ∑ p ∈ offPlaneSet Nf, f (plaquetteHolonomy4D U p)

/-- **The sum over all the fine squares is the sum over the squares of the coarse planes plus
    the sum over the squares off the coarse planes.** -/
theorem plaqSum_eq_coarsePlaneSum_add_offPlaneSum {G : Type*} [Group G] [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (f : G → ℝ)
    (U : Link4D Nf → G) :
    plaqSum f U = coarsePlaneSum Nc f U + offPlaneSum f U := by
  have h1 : plaqSum f U =
      ∑ p ∈ (Finset.univ.filter fun p : Plaquette4D Nf ↦ OffPlane p),
          f (plaquetteHolonomy4D U p) +
        ∑ p ∈ (Finset.univ.filter fun p : Plaquette4D Nf ↦ ¬ OffPlane p),
          f (plaquetteHolonomy4D U p) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Plaquette4D Nf ↦ OffPlane p)
      fun p ↦ f (plaquetteHolonomy4D U p)).symm
  rw [h1, sum_not_offPlane hNf fun p ↦ f (plaquetteHolonomy4D U p)]
  unfold coarsePlaneSum offPlaneSum offPlaneSet
  exact add_comm _ _

/-- **The number of the fine squares is four times the number of the coarse squares plus the
    number of the squares off the coarse planes.** -/
theorem card_plaquette4D_eq_add_offPlaneCount [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    (Fintype.card (Plaquette4D Nf) : ℝ) =
      4 * (Fintype.card (Plaquette4D Nc) : ℝ) + (offPlaneCount Nf : ℝ) := by
  have h0 : ∑ _p ∈ (Finset.univ.filter fun p : Plaquette4D Nf ↦ OffPlane p), (1 : ℝ) +
      ∑ _p ∈ (Finset.univ.filter fun p : Plaquette4D Nf ↦ ¬ OffPlane p), (1 : ℝ) =
        ∑ _p : Plaquette4D Nf, (1 : ℝ) :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Plaquette4D Nf ↦ OffPlane p)
      fun _ ↦ (1 : ℝ)
  have h1 := sum_not_offPlane (Nc := Nc) hNf (fun _ : Plaquette4D Nf ↦ (1 : ℝ))
  rw [h1] at h0
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h0
  unfold offPlaneCount offPlaneSet
  linarith

end Split

/-! ## Part 3. The squares off the coarse planes under a weight that no deep link moves -/

section Integrals

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]

/-- **A square off the coarse planes under a weight that no link with two odd coordinates
    moves.** For a continuous `f` on the group, a continuous `Φ` of the fine configurations
    that does not change under the left translations of the links with two odd coordinates
    other than their direction, and a square `p` off the coarse planes: the integral of
    `f (U_p) · Φ U` is the Haar integral of `f` times the integral of `Φ`. -/
theorem integral_hol_mul_of_offPlane [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {f : G → ℝ} (hf : Continuous f) {Φ : (Link4D Nf → G) → ℝ} (hΦc : Continuous Φ)
    (hΦ : ∀ ℓ : Link4D Nf, TwoOddLink ℓ → NoFeel ℓ Φ) {p : Plaquette4D Nf} (hp : OffPlane p) :
    ∫ U : Link4D Nf → G, f (plaquetteHolonomy4D U p) * Φ U ∂(linkHaar4D G Nf) =
      (∫ x : G, f x ∂(probHaar G)) * ∫ U : Link4D Nf → G, Φ U ∂(linkHaar4D G Nf) := by
  have hΨ : Continuous (fun U : Link4D Nf → G ↦ f (plaquetteHolonomy4D U p)) :=
    hf.comp (continuous_plaquetteHolonomy4D G p)
  have hstep : ∀ U : Link4D Nf → G,
      (∫ c : G, f (plaquetteHolonomy4D (linkMul (firstUnread p) c U) p) ∂(probHaar G)) * Φ U =
        (∫ x : G, f x ∂(probHaar G)) * Φ U := fun U ↦ by
    rw [integral_hol_linkMul_firstUnread hNf p f U]
  calc ∫ U : Link4D Nf → G, f (plaquetteHolonomy4D U p) * Φ U ∂(linkHaar4D G Nf)
      = ∫ U : Link4D Nf → G,
          (∫ c : G, f (plaquetteHolonomy4D (linkMul (firstUnread p) c U) p) ∂(probHaar G)) *
            Φ U ∂(linkHaar4D G Nf) :=
        integral_mul_noFeel (firstUnread p) hΨ hΦc (hΦ _ (twoOddLink_firstUnread hNf hp))
    _ = ∫ U : Link4D Nf → G, (∫ x : G, f x ∂(probHaar G)) * Φ U ∂(linkHaar4D G Nf) :=
        integral_congr_ae (Filter.Eventually.of_forall hstep)
    _ = (∫ x : G, f x ∂(probHaar G)) * ∫ U : Link4D Nf → G, Φ U ∂(linkHaar4D G Nf) :=
        integral_const_mul _ _

/-- **Two different squares off the coarse planes under a weight that no link with two odd
    coordinates moves.** The integral of `f (U_p) · g (U_q) · Φ U` is the product of the Haar
    integrals of `f` and of `g` and of the integral of `Φ`. -/
theorem integral_hol_mul_hol_mul_of_offPlane [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {f g : G → ℝ} (hf : Continuous f)
    (hg : Continuous g) {Φ : (Link4D Nf → G) → ℝ} (hΦc : Continuous Φ)
    (hΦ : ∀ ℓ : Link4D Nf, TwoOddLink ℓ → NoFeel ℓ Φ) {p q : Plaquette4D Nf}
    (hp : OffPlane p) (hq : OffPlane q) (hpq : p ≠ q) :
    ∫ U : Link4D Nf → G, f (plaquetteHolonomy4D U p) * (g (plaquetteHolonomy4D U q) * Φ U)
        ∂(linkHaar4D G Nf) =
      (∫ x : G, f x ∂(probHaar G)) * ((∫ x : G, g x ∂(probHaar G)) *
        ∫ U : Link4D Nf → G, Φ U ∂(linkHaar4D G Nf)) := by
  obtain ⟨ℓ, hℓ, h1, h2, h3, h4⟩ := exists_unread_link_of_square_off_square hpq
  have hℓ2 : TwoOddLink ℓ := by
    rcases hℓ with rfl | rfl
    · exact twoOddLink_firstUnread hNf hp
    · exact twoOddLink_secondUnread hNf hp
  have hH : ∀ U : Link4D Nf → G,
      ∫ c : G, f (plaquetteHolonomy4D (linkMul ℓ c U) p) ∂(probHaar G) =
        ∫ x : G, f x ∂(probHaar G) := by
    rcases hℓ with rfl | rfl
    · exact integral_hol_linkMul_firstUnread hNf p f
    · exact integral_hol_linkMul_secondUnread hNf p f
  have hΨ : Continuous (fun U : Link4D Nf → G ↦ f (plaquetteHolonomy4D U p)) :=
    hf.comp (continuous_plaquetteHolonomy4D G p)
  have hW : Continuous (fun U : Link4D Nf → G ↦ g (plaquetteHolonomy4D U q) * Φ U) :=
    (hg.comp (continuous_plaquetteHolonomy4D G q)).mul hΦc
  have hWn : NoFeel ℓ (fun U : Link4D Nf → G ↦ g (plaquetteHolonomy4D U q) * Φ U) :=
    fun c U ↦ by
      change g (plaquetteHolonomy4D (linkMul ℓ c U) q) * Φ (linkMul ℓ c U) =
        g (plaquetteHolonomy4D U q) * Φ U
      rw [plaquetteHolonomy4D_linkMul_of_ne ℓ c U q h1 h2 h3 h4, hΦ ℓ hℓ2 c U]
  have hstep : ∀ U : Link4D Nf → G,
      (∫ c : G, f (plaquetteHolonomy4D (linkMul ℓ c U) p) ∂(probHaar G)) *
          (g (plaquetteHolonomy4D U q) * Φ U) =
        (∫ x : G, f x ∂(probHaar G)) * (g (plaquetteHolonomy4D U q) * Φ U) := fun U ↦ by
    rw [hH U]
  calc ∫ U : Link4D Nf → G, f (plaquetteHolonomy4D U p) *
        (g (plaquetteHolonomy4D U q) * Φ U) ∂(linkHaar4D G Nf)
      = ∫ U : Link4D Nf → G,
          (∫ c : G, f (plaquetteHolonomy4D (linkMul ℓ c U) p) ∂(probHaar G)) *
            (g (plaquetteHolonomy4D U q) * Φ U) ∂(linkHaar4D G Nf) :=
        integral_mul_noFeel ℓ hΨ hW hWn
    _ = ∫ U : Link4D Nf → G, (∫ x : G, f x ∂(probHaar G)) *
          (g (plaquetteHolonomy4D U q) * Φ U) ∂(linkHaar4D G Nf) :=
        integral_congr_ae (Filter.Eventually.of_forall hstep)
    _ = (∫ x : G, f x ∂(probHaar G)) * ∫ U : Link4D Nf → G,
          g (plaquetteHolonomy4D U q) * Φ U ∂(linkHaar4D G Nf) :=
        integral_const_mul _ _
    _ = (∫ x : G, f x ∂(probHaar G)) * ((∫ x : G, g x ∂(probHaar G)) *
          ∫ U : Link4D Nf → G, Φ U ∂(linkHaar4D G Nf)) := by
        rw [integral_hol_mul_of_offPlane hNf hg hΦc hΦ hq]

/-- **The sum over the squares off the coarse planes under a weight that no link with two odd
    coordinates moves.** With `n` the number of those squares, the integral of
    `offPlaneSum f U · Φ U` is `n · ∫ f · ∫ Φ`. -/
theorem integral_offPlaneSum_mul [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {f : G → ℝ} (hf : Continuous f) {Φ : (Link4D Nf → G) → ℝ} (hΦc : Continuous Φ)
    (hΦ : ∀ ℓ : Link4D Nf, TwoOddLink ℓ → NoFeel ℓ Φ) :
    ∫ U : Link4D Nf → G, offPlaneSum f U * Φ U ∂(linkHaar4D G Nf) =
      (offPlaneCount Nf : ℝ) * ((∫ x : G, f x ∂(probHaar G)) *
        ∫ U : Link4D Nf → G, Φ U ∂(linkHaar4D G Nf)) := by
  have hint : ∀ p : Plaquette4D Nf, Integrable
      (fun U : Link4D Nf → G ↦ f (plaquetteHolonomy4D U p) * Φ U) (linkHaar4D G Nf) :=
    fun p ↦ integrable_continuous_linkHaar4D G
      ((hf.comp (continuous_plaquetteHolonomy4D G p)).mul hΦc)
  have hsum : ∀ U : Link4D Nf → G, offPlaneSum f U * Φ U =
      ∑ p ∈ offPlaneSet Nf, f (plaquetteHolonomy4D U p) * Φ U := fun U ↦ by
    unfold offPlaneSum
    rw [Finset.sum_mul]
  calc ∫ U : Link4D Nf → G, offPlaneSum f U * Φ U ∂(linkHaar4D G Nf)
      = ∫ U : Link4D Nf → G, ∑ p ∈ offPlaneSet Nf, f (plaquetteHolonomy4D U p) * Φ U
          ∂(linkHaar4D G Nf) := integral_congr_ae (Filter.Eventually.of_forall hsum)
    _ = ∑ p ∈ offPlaneSet Nf, ∫ U : Link4D Nf → G, f (plaquetteHolonomy4D U p) * Φ U
          ∂(linkHaar4D G Nf) := integral_finsetSum _ fun p _ ↦ hint p
    _ = ∑ _p ∈ offPlaneSet Nf, (∫ x : G, f x ∂(probHaar G)) *
          ∫ U : Link4D Nf → G, Φ U ∂(linkHaar4D G Nf) :=
        Finset.sum_congr rfl fun p hp ↦
          integral_hol_mul_of_offPlane hNf hf hΦc hΦ (mem_offPlaneSet.mp hp)
    _ = (offPlaneCount Nf : ℝ) * ((∫ x : G, f x ∂(probHaar G)) *
          ∫ U : Link4D Nf → G, Φ U ∂(linkHaar4D G Nf)) := by
        unfold offPlaneCount
        rw [Finset.sum_const, nsmul_eq_mul]

/-- **The product of two sums over the squares off the coarse planes under a weight that no
    link with two odd coordinates moves.** With `n` the number of those squares, the integral
    of `offPlaneSum f U · offPlaneSum g U · Φ U` is
    `(n · ∫ f g + n (n − 1) · ∫ f · ∫ g) · ∫ Φ`. -/
theorem integral_offPlaneSum_mul_offPlaneSum_mul [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {f g : G → ℝ} (hf : Continuous f)
    (hg : Continuous g) {Φ : (Link4D Nf → G) → ℝ} (hΦc : Continuous Φ)
    (hΦ : ∀ ℓ : Link4D Nf, TwoOddLink ℓ → NoFeel ℓ Φ) :
    ∫ U : Link4D Nf → G, offPlaneSum f U * (offPlaneSum g U * Φ U) ∂(linkHaar4D G Nf) =
      ((offPlaneCount Nf : ℝ) * (∫ x : G, f x * g x ∂(probHaar G)) +
        (offPlaneCount Nf : ℝ) * ((offPlaneCount Nf : ℝ) - 1) *
          ((∫ x : G, f x ∂(probHaar G)) * ∫ x : G, g x ∂(probHaar G))) *
        ∫ U : Link4D Nf → G, Φ U ∂(linkHaar4D G Nf) := by
  have hcont : ∀ p q : Plaquette4D Nf, Continuous (fun U : Link4D Nf → G ↦
      f (plaquetteHolonomy4D U p) * (g (plaquetteHolonomy4D U q) * Φ U)) := fun p q ↦
    (hf.comp (continuous_plaquetteHolonomy4D G p)).mul
      ((hg.comp (continuous_plaquetteHolonomy4D G q)).mul hΦc)
  have hint : ∀ p q : Plaquette4D Nf, Integrable (fun U : Link4D Nf → G ↦
      f (plaquetteHolonomy4D U p) * (g (plaquetteHolonomy4D U q) * Φ U))
      (linkHaar4D G Nf) := fun p q ↦ integrable_continuous_linkHaar4D G (hcont p q)
  have hint' : ∀ p : Plaquette4D Nf, Integrable (fun U : Link4D Nf → G ↦
      ∑ q ∈ offPlaneSet Nf, f (plaquetteHolonomy4D U p) *
        (g (plaquetteHolonomy4D U q) * Φ U)) (linkHaar4D G Nf) := fun p ↦
    integrable_continuous_linkHaar4D G (continuous_finsetSum _ fun q _ ↦ hcont p q)
  have hrow : ∀ p ∈ offPlaneSet Nf,
      ∑ q ∈ offPlaneSet Nf, ∫ U : Link4D Nf → G, f (plaquetteHolonomy4D U p) *
          (g (plaquetteHolonomy4D U q) * Φ U) ∂(linkHaar4D G Nf) =
        (∫ x : G, f x * g x ∂(probHaar G)) * (∫ U : Link4D Nf → G, Φ U ∂(linkHaar4D G Nf)) +
          ((offPlaneCount Nf : ℝ) - 1) *
            ((∫ x : G, f x ∂(probHaar G)) * ((∫ x : G, g x ∂(probHaar G)) *
              ∫ U : Link4D Nf → G, Φ U ∂(linkHaar4D G Nf))) := fun p hp ↦ by
    classical
    have hpo : OffPlane p := mem_offPlaneSet.mp hp
    have e : ∀ U : Link4D Nf → G, f (plaquetteHolonomy4D U p) *
          (g (plaquetteHolonomy4D U p) * Φ U) =
        f (plaquetteHolonomy4D U p) * g (plaquetteHolonomy4D U p) * Φ U :=
      fun U ↦ (mul_assoc _ _ _).symm
    have hd : ∫ U : Link4D Nf → G, f (plaquetteHolonomy4D U p) *
          (g (plaquetteHolonomy4D U p) * Φ U) ∂(linkHaar4D G Nf) =
        (∫ x : G, f x * g x ∂(probHaar G)) * ∫ U : Link4D Nf → G, Φ U ∂(linkHaar4D G Nf) :=
      (integral_congr_ae (Filter.Eventually.of_forall e)).trans
        (integral_hol_mul_of_offPlane hNf (hf.mul hg) hΦc hΦ hpo)
    have ho : ∀ q ∈ (offPlaneSet Nf).erase p,
        ∫ U : Link4D Nf → G, f (plaquetteHolonomy4D U p) *
            (g (plaquetteHolonomy4D U q) * Φ U) ∂(linkHaar4D G Nf) =
          (∫ x : G, f x ∂(probHaar G)) * ((∫ x : G, g x ∂(probHaar G)) *
            ∫ U : Link4D Nf → G, Φ U ∂(linkHaar4D G Nf)) := fun q hq ↦
      integral_hol_mul_hol_mul_of_offPlane hNf hf hg hΦc hΦ hpo
        (mem_offPlaneSet.mp (Finset.mem_of_mem_erase hq)) (Finset.ne_of_mem_erase hq).symm
    have hc : 1 ≤ (offPlaneSet Nf).card := Finset.card_pos.mpr ⟨p, hp⟩
    rw [← Finset.add_sum_erase _ _ hp, hd, Finset.sum_congr rfl ho, Finset.sum_const,
      Finset.card_erase_of_mem hp, nsmul_eq_mul, Nat.cast_sub hc, Nat.cast_one]
    rfl
  have hsum : ∀ U : Link4D Nf → G, offPlaneSum f U * (offPlaneSum g U * Φ U) =
      ∑ p ∈ offPlaneSet Nf, ∑ q ∈ offPlaneSet Nf, f (plaquetteHolonomy4D U p) *
        (g (plaquetteHolonomy4D U q) * Φ U) := fun U ↦ by
    unfold offPlaneSum
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
  calc ∫ U : Link4D Nf → G, offPlaneSum f U * (offPlaneSum g U * Φ U) ∂(linkHaar4D G Nf)
      = ∫ U : Link4D Nf → G, ∑ p ∈ offPlaneSet Nf, ∑ q ∈ offPlaneSet Nf,
          f (plaquetteHolonomy4D U p) * (g (plaquetteHolonomy4D U q) * Φ U)
          ∂(linkHaar4D G Nf) := integral_congr_ae (Filter.Eventually.of_forall hsum)
    _ = ∑ p ∈ offPlaneSet Nf, ∫ U : Link4D Nf → G, ∑ q ∈ offPlaneSet Nf,
          f (plaquetteHolonomy4D U p) * (g (plaquetteHolonomy4D U q) * Φ U)
          ∂(linkHaar4D G Nf) := integral_finsetSum _ fun p _ ↦ hint' p
    _ = ∑ p ∈ offPlaneSet Nf, ∑ q ∈ offPlaneSet Nf, ∫ U : Link4D Nf → G,
          f (plaquetteHolonomy4D U p) * (g (plaquetteHolonomy4D U q) * Φ U)
          ∂(linkHaar4D G Nf) :=
        Finset.sum_congr rfl fun p _ ↦ integral_finsetSum _ fun q _ ↦ hint p q
    _ = ∑ _p ∈ offPlaneSet Nf,
          ((∫ x : G, f x * g x ∂(probHaar G)) *
              (∫ U : Link4D Nf → G, Φ U ∂(linkHaar4D G Nf)) +
            ((offPlaneCount Nf : ℝ) - 1) *
              ((∫ x : G, f x ∂(probHaar G)) * ((∫ x : G, g x ∂(probHaar G)) *
                ∫ U : Link4D Nf → G, Φ U ∂(linkHaar4D G Nf)))) :=
        Finset.sum_congr rfl hrow
    _ = ((offPlaneCount Nf : ℝ) * (∫ x : G, f x * g x ∂(probHaar G)) +
          (offPlaneCount Nf : ℝ) * ((offPlaneCount Nf : ℝ) - 1) *
            ((∫ x : G, f x ∂(probHaar G)) * ∫ x : G, g x ∂(probHaar G))) *
          ∫ U : Link4D Nf → G, Φ U ∂(linkHaar4D G Nf) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hn : ((offPlaneSet Nf).card : ℝ) = (offPlaneCount Nf : ℝ) := rfl
        rw [hn]
        ring

end Integrals

section Continuity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {Nf : Fin 4 → ℕ}

/-- The sum of a continuous function over the squares off the coarse planes is continuous. -/
private lemma continuous_offPlaneSum [∀ μ, NeZero (Nf μ)] {f : G → ℝ} (hf : Continuous f) :
    Continuous (offPlaneSum (Nf := Nf) f) := by
  unfold offPlaneSum
  exact continuous_finsetSum _ fun p _ ↦ hf.comp (continuous_plaquetteHolonomy4D G p)

end Continuity

/-! ## Part 4. The tilt by the squares off the coarse planes at its start -/

section TiltZero

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]

/-- **Under a weight that no link with two odd coordinates moves, the mean of the sum over the
    squares off the coarse planes is their number times the Haar integral.** For a continuous
    `f` and a continuous weight `C` of nonzero integral that does not change under the left
    translations of those links: `tiltMean G C (offPlaneSum f) 0 = n · ∫ f`. -/
theorem tiltMean_offPlaneSum_zero [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {f : G → ℝ} (hf : Continuous f) {C : (Link4D Nf → G) → ℝ} (hCc : Continuous C)
    (hCn : ∀ ℓ : Link4D Nf, TwoOddLink ℓ → NoFeel ℓ C)
    (hZ : (∫ U : Link4D Nf → G, C U ∂(linkHaar4D G Nf)) ≠ 0) :
    tiltMean G C (offPlaneSum f) 0 = (offPlaneCount Nf : ℝ) * ∫ x : G, f x ∂(probHaar G) := by
  have h1 : ∫ V : Link4D Nf → G, C V * offPlaneSum f V ∂(linkHaar4D G Nf) =
      (offPlaneCount Nf : ℝ) * ((∫ x : G, f x ∂(probHaar G)) *
        ∫ U : Link4D Nf → G, C U ∂(linkHaar4D G Nf)) :=
    (integral_congr_ae (Filter.Eventually.of_forall fun V ↦
      mul_comm (C V) (offPlaneSum f V))).trans (integral_offPlaneSum_mul hNf hf hCc hCn)
  rw [tiltMean_zero, h1, ← mul_assoc]
  exact mul_div_cancel_right₀ _ hZ

/-- **Under a weight that no link with two odd coordinates moves, the variance of the sum over
    the squares off the coarse planes is their number times the Haar variance.** For a
    continuous `f` and a continuous weight `C` of nonzero integral that does not change under
    the left translations of those links:
    `tiltVar G C (offPlaneSum f) 0 = n · (∫ f² − (∫ f)²)`. -/
theorem tiltVar_offPlaneSum_zero [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {f : G → ℝ} (hf : Continuous f) {C : (Link4D Nf → G) → ℝ} (hCc : Continuous C)
    (hCn : ∀ ℓ : Link4D Nf, TwoOddLink ℓ → NoFeel ℓ C)
    (hZ : (∫ U : Link4D Nf → G, C U ∂(linkHaar4D G Nf)) ≠ 0) :
    tiltVar G C (offPlaneSum f) 0 =
      (offPlaneCount Nf : ℝ) * ((∫ x : G, f x * f x ∂(probHaar G)) -
        (∫ x : G, f x ∂(probHaar G)) ^ 2) := by
  have h0 : tiltMom G C (offPlaneSum f) 0 0 = ∫ U : Link4D Nf → G, C U ∂(linkHaar4D G Nf) :=
    tiltMom_zero_at_zero G C _
  have h1 : tiltMom G C (offPlaneSum f) 1 0 =
      (offPlaneCount Nf : ℝ) * ((∫ x : G, f x ∂(probHaar G)) *
        ∫ U : Link4D Nf → G, C U ∂(linkHaar4D G Nf)) :=
    (integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by
      rw [zero_mul, Real.exp_zero, one_mul, pow_one])).trans
      (integral_offPlaneSum_mul hNf hf hCc hCn)
  have h2 : tiltMom G C (offPlaneSum f) 2 0 =
      ((offPlaneCount Nf : ℝ) * (∫ x : G, f x * f x ∂(probHaar G)) +
        (offPlaneCount Nf : ℝ) * ((offPlaneCount Nf : ℝ) - 1) *
          ((∫ x : G, f x ∂(probHaar G)) * ∫ x : G, f x ∂(probHaar G))) *
        ∫ U : Link4D Nf → G, C U ∂(linkHaar4D G Nf) :=
    (integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by
      rw [zero_mul, Real.exp_zero, one_mul, pow_two, mul_assoc])).trans
      (integral_offPlaneSum_mul_offPlaneSum_mul hNf hf hf hCc hCn)
  unfold tiltVar
  rw [h0, h1, h2]
  generalize (∫ U : Link4D Nf → G, C U ∂(linkHaar4D G Nf)) = Z at hZ ⊢
  generalize (∫ x : G, f x ∂(probHaar G)) = F₁
  generalize (∫ x : G, f x * f x ∂(probHaar G)) = F₂
  generalize (offPlaneCount Nf : ℝ) = n
  have e1 : n * (F₁ * Z) / Z = n * F₁ := by
    rw [← mul_assoc]
    exact mul_div_cancel_right₀ _ hZ
  rw [mul_div_cancel_right₀ _ hZ, e1]
  ring

end TiltZero

/-! ## Part 5. The two fine boxes: the tilt by the squares off the coarse planes, the tilt by
the squares of the coarse planes, and the moved end of the move -/

section MovedEnd

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The full fine box has twice as many squares off the coarse planes as the half fine
    box.** -/
theorem offPlaneCount_full (N : ℕ) [NeZero N] :
    (offPlaneCount (boxFull4D (2 * N)) : ℝ) = 2 * (offPlaneCount (boxHalf4D (2 * N)) : ℝ) := by
  have hh := card_plaquette4D_eq_add_offPlaneCount (boxHalf4D_double_eq N)
  have hf := card_plaquette4D_eq_add_offPlaneCount (boxFull4D_double_eq N)
  rw [card_plaquette4D_half, card_plaquette4D_half] at hh
  rw [card_plaquette4D_full, card_plaquette4D_full] at hf
  push_cast at hh hf
  linear_combination 2 * hh - hf

/-- **The tilt of the two fine boxes by the squares off the coarse planes has slope zero at its
    start.** For a continuous `f` and two continuous nonnegative weights of positive integral
    on the two fine boxes of the side `2N` that do not change under the left translations of
    the links with two odd coordinates other than their direction: the comparison of the
    weights tilted by `offPlaneSum f` has the derivative zero at tilt zero. -/
theorem hasDerivAt_envDefect_offPlaneSum_zero {f : G → ℝ} (hf : Continuous f) (N : ℕ)
    [NeZero N] {Ch : (Link4D (boxHalf4D (2 * N)) → G) → ℝ}
    {Cf : (Link4D (boxFull4D (2 * N)) → G) → ℝ} (hCh : Continuous Ch)
    (hCh0 : ∀ U, 0 ≤ Ch U)
    (hZh : 0 < ∫ U : Link4D (boxHalf4D (2 * N)) → G, Ch U ∂(linkHaar4D G (boxHalf4D (2 * N))))
    (hChn : ∀ ℓ : Link4D (boxHalf4D (2 * N)), TwoOddLink ℓ → NoFeel ℓ Ch)
    (hCf : Continuous Cf) (hCf0 : ∀ U, 0 ≤ Cf U)
    (hZf : 0 < ∫ U : Link4D (boxFull4D (2 * N)) → G, Cf U ∂(linkHaar4D G (boxFull4D (2 * N))))
    (hCfn : ∀ ℓ : Link4D (boxFull4D (2 * N)), TwoOddLink ℓ → NoFeel ℓ Cf) :
    HasDerivAt (envDefect G Ch (offPlaneSum f) Cf (offPlaneSum f)) 0 0 := by
  have h := hasDerivAt_envDefect G hCh (continuous_offPlaneSum hf) hCh0 hZh hCf
    (continuous_offPlaneSum hf) hCf0 hZf 0
  refine h.congr_deriv ?_
  rw [tiltMean_offPlaneSum_zero G (boxHalf4D_double_eq N) hf hCh hChn hZh.ne',
    tiltMean_offPlaneSum_zero G (boxFull4D_double_eq N) hf hCf hCfn hZf.ne',
    offPlaneCount_full N]
  ring

/-- **The tilt of the two fine boxes by the squares off the coarse planes has curvature zero
    at its start.** For a continuous `f` and two continuous weights of nonzero integral on the
    two fine boxes of the side `2N` that do not change under the left translations of the
    links with two odd coordinates other than their direction: twice the variance of
    `offPlaneSum f` on the half box less its variance on the full box is zero. -/
theorem two_mul_tiltVar_offPlaneSum_zero_sub {f : G → ℝ} (hf : Continuous f) (N : ℕ)
    [NeZero N] {Ch : (Link4D (boxHalf4D (2 * N)) → G) → ℝ}
    {Cf : (Link4D (boxFull4D (2 * N)) → G) → ℝ} (hCh : Continuous Ch)
    (hZh : (∫ U : Link4D (boxHalf4D (2 * N)) → G, Ch U ∂(linkHaar4D G (boxHalf4D (2 * N)))) ≠ 0)
    (hChn : ∀ ℓ : Link4D (boxHalf4D (2 * N)), TwoOddLink ℓ → NoFeel ℓ Ch)
    (hCf : Continuous Cf)
    (hZf : (∫ U : Link4D (boxFull4D (2 * N)) → G, Cf U ∂(linkHaar4D G (boxFull4D (2 * N)))) ≠ 0)
    (hCfn : ∀ ℓ : Link4D (boxFull4D (2 * N)), TwoOddLink ℓ → NoFeel ℓ Cf) :
    2 * tiltVar G Ch (offPlaneSum f) 0 - tiltVar G Cf (offPlaneSum f) 0 = 0 := by
  rw [tiltVar_offPlaneSum_zero G (boxHalf4D_double_eq N) hf hCh hChn hZh,
    tiltVar_offPlaneSum_zero G (boxFull4D_double_eq N) hf hCf hCfn hZf, offPlaneCount_full N]
  ring

/-- The comparison of the two fine boxes of the side `2N` for the weight of the setting `τ` on
    the fine squares of the coarse planes and no weight on the other squares. -/
def planeDefect (s : G → ℝ) (N : ℕ) [NeZero N] (τ : ℝ) : ℝ :=
  envDefect G (fun _ : Link4D (boxHalf4D (2 * N)) → G ↦ (1 : ℝ))
    (coarsePlaneSum (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s)
    (fun _ : Link4D (boxFull4D (2 * N)) → G ↦ (1 : ℝ))
    (coarsePlaneSum (boxFull4D N) (Nf := boxFull4D (2 * N)) s) τ

/-- The shift of the mean along the tilt by the squares of the coarse planes: twice the tilted
    mean of `coarsePlaneSum` on the half box less its tilted mean on the full box. -/
def planeShift (s : G → ℝ) (N : ℕ) [NeZero N] (τ : ℝ) : ℝ :=
  2 * tiltMean G (fun _ : Link4D (boxHalf4D (2 * N)) → G ↦ (1 : ℝ))
      (coarsePlaneSum (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s) τ -
    tiltMean G (fun _ : Link4D (boxFull4D (2 * N)) → G ↦ (1 : ℝ))
      (coarsePlaneSum (boxFull4D N) (Nf := boxFull4D (2 * N)) s) τ

/-- The curvature along the tilt by the squares of the coarse planes: twice the tilted
    variance of `coarsePlaneSum` on the half box less its tilted variance on the full box. -/
def planeCurv (s : G → ℝ) (N : ℕ) [NeZero N] (τ : ℝ) : ℝ :=
  2 * tiltVar G (fun _ : Link4D (boxHalf4D (2 * N)) → G ↦ (1 : ℝ))
      (coarsePlaneSum (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s) τ -
    tiltVar G (fun _ : Link4D (boxFull4D (2 * N)) → G ↦ (1 : ℝ))
      (coarsePlaneSum (boxFull4D N) (Nf := boxFull4D (2 * N)) s) τ

omit [T2Space G] [SecondCountableTopology G] in
/-- The weight one on a box is continuous, nonnegative and of integral one. -/
private lemma one_facts {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] :
    Continuous (fun _ : Link4D N → G ↦ (1 : ℝ)) ∧ (∀ _U : Link4D N → G, (0 : ℝ) ≤ 1) ∧
      0 < ∫ _U : Link4D N → G, (1 : ℝ) ∂(linkHaar4D G N) := by
  refine ⟨continuous_const, fun _ ↦ zero_le_one, ?_⟩
  rw [integral_const, probReal_univ, one_smul]
  exact one_pos

/-- **The comparison under the weight on the squares of the coarse planes alone is the
    comparison of the coarse boxes for the fourfold convolution.** For a continuous class
    function `s`: `planeDefect G s N τ = swapDefect4D G (convLog s τ 0) 1 N`. -/
theorem planeDefect_eq_swapDefect4D {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) (τ : ℝ) (N : ℕ) [NeZero N] :
    planeDefect G s N τ = swapDefect4D G (convLog s τ 0) 1 N := by
  have eh : tiltMom G (fun _ : Link4D (boxHalf4D (2 * N)) → G ↦ (1 : ℝ))
        (coarsePlaneSum (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s) 0 τ =
      ∫ U : Link4D (boxHalf4D (2 * N)) → G, Real.exp (τ * coarsePlaneSum (boxHalf4D N) s U)
        ∂(linkHaar4D G (boxHalf4D (2 * N))) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by
      change Real.exp (τ * coarsePlaneSum (boxHalf4D N) s U) *
        (coarsePlaneSum (boxHalf4D N) s U ^ 0 * 1) = _
      rw [pow_zero, mul_one, mul_one])
  have ef : tiltMom G (fun _ : Link4D (boxFull4D (2 * N)) → G ↦ (1 : ℝ))
        (coarsePlaneSum (boxFull4D N) (Nf := boxFull4D (2 * N)) s) 0 τ =
      ∫ U : Link4D (boxFull4D (2 * N)) → G, Real.exp (τ * coarsePlaneSum (boxFull4D N) s U)
        ∂(linkHaar4D G (boxFull4D (2 * N))) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by
      change Real.exp (τ * coarsePlaneSum (boxFull4D N) s U) *
        (coarsePlaneSum (boxFull4D N) s U ^ 0 * 1) = _
      rw [pow_zero, mul_one, mul_one])
  unfold planeDefect envDefect
  rw [eh, ef]
  exact two_mul_log_integral_exp_coarsePlaneSum_sub_log G hs hsc τ N

/-- **The derivative of the comparison along the tilt by the squares of the coarse planes is
    the shift of the mean.** -/
theorem hasDerivAt_planeDefect {s : G → ℝ} (hs : Continuous s) (N : ℕ) [NeZero N] (τ : ℝ) :
    HasDerivAt (planeDefect G s N) (planeShift G s N τ) τ := by
  obtain ⟨c1, n1, z1⟩ := one_facts G (N := boxHalf4D (2 * N))
  obtain ⟨c2, n2, z2⟩ := one_facts G (N := boxFull4D (2 * N))
  exact hasDerivAt_envDefect G c1 (continuous_coarsePlaneSum (Nc := boxHalf4D N) hs) n1 z1 c2
    (continuous_coarsePlaneSum (Nc := boxFull4D N) hs) n2 z2 τ

/-- **The derivative of the shift of the mean along the tilt by the squares of the coarse
    planes is the curvature.** -/
theorem hasDerivAt_planeShift {s : G → ℝ} (hs : Continuous s) (N : ℕ) [NeZero N] (τ : ℝ) :
    HasDerivAt (planeShift G s N) (planeCurv G s N τ) τ := by
  obtain ⟨c1, n1, z1⟩ := one_facts G (N := boxHalf4D (2 * N))
  obtain ⟨c2, n2, z2⟩ := one_facts G (N := boxFull4D (2 * N))
  exact ((tiltMean_hasDerivAt G c1 (continuous_coarsePlaneSum (Nc := boxHalf4D N) hs) n1 z1
    τ).const_mul 2).sub
    (tiltMean_hasDerivAt G c2 (continuous_coarsePlaneSum (Nc := boxFull4D N) hs) n2 z2 τ)

/-- **The comparison of the coarse boxes for the fourfold convolution, as a function of the
    setting of the fine squares, has the shift of the mean as its derivative.** For a
    continuous class function `s`. -/
theorem hasDerivAt_swapDefect4D_convLog {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) (N : ℕ) [NeZero N] (τ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ swapDefect4D G (convLog s x 0) 1 N) (planeShift G s N τ) τ := by
  have e : (fun x : ℝ ↦ swapDefect4D G (convLog s x 0) 1 N) = planeDefect G s N :=
    funext fun x ↦ (planeDefect_eq_swapDefect4D G hs hsc x N).symm
  rw [e]
  exact hasDerivAt_planeDefect G hs N τ

/-- The integrand of the moment of the order `k`, at the tilt `τ`, of the sum over the squares
    of the coarse planes under the weight one. -/
private def planeInt (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {Nf : Fin 4 → ℕ} (s : G → ℝ)
    (k : ℕ) (τ : ℝ) (U : Link4D Nf → G) : ℝ :=
  Real.exp (τ * coarsePlaneSum Nc s U) * (coarsePlaneSum Nc s U ^ k * 1)

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
private lemma continuous_planeInt {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {s : G → ℝ}
    (hs : Continuous s) (k : ℕ) (τ : ℝ) : Continuous (planeInt G Nc (Nf := Nf) s k τ) := by
  have hP : Continuous (coarsePlaneSum Nc (Nf := Nf) s) := continuous_coarsePlaneSum hs
  have h : Continuous fun U : Link4D Nf → G ↦
      Real.exp (τ * coarsePlaneSum Nc s U) * (coarsePlaneSum Nc s U ^ k * 1) :=
    (Real.continuous_exp.comp (continuous_const.mul hP)).mul ((hP.pow k).mul continuous_const)
  exact h

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private lemma planeInt_noFeel {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (s : G → ℝ) (k : ℕ) (τ : ℝ) {ℓ : Link4D Nf}
    (hℓ : TwoOddLink ℓ) : NoFeel ℓ (planeInt G Nc (Nf := Nf) s k τ) := fun c U ↦ by
  unfold planeInt
  rw [coarsePlaneSum_linkMul_of_twoOdd hNf s hℓ c U]

/-- The moments of the energy of the move at tilt one, through the moments of the sum over the
    squares of the coarse planes under the weight one at the tilt `4β`. -/
private lemma tiltMom_move_one {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s) (β : ℝ) :
    tiltMom G (wilsonBoltzmann4D s β) (moveEnergy Nc (Nf := Nf) s β) 0 1 =
        tiltMom G (fun _ : Link4D Nf → G ↦ (1 : ℝ)) (coarsePlaneSum Nc (Nf := Nf) s) 0
          (4 * β) ∧
      tiltMom G (wilsonBoltzmann4D s β) (moveEnergy Nc (Nf := Nf) s β) 1 1 =
        β * (3 * tiltMom G (fun _ : Link4D Nf → G ↦ (1 : ℝ))
            (coarsePlaneSum Nc (Nf := Nf) s) 1 (4 * β) -
          (offPlaneCount Nf : ℝ) * ((∫ x : G, s x ∂(probHaar G)) *
            tiltMom G (fun _ : Link4D Nf → G ↦ (1 : ℝ)) (coarsePlaneSum Nc (Nf := Nf) s) 0
              (4 * β))) ∧
      tiltMom G (wilsonBoltzmann4D s β) (moveEnergy Nc (Nf := Nf) s β) 2 1 =
        β ^ 2 * (9 * tiltMom G (fun _ : Link4D Nf → G ↦ (1 : ℝ))
            (coarsePlaneSum Nc (Nf := Nf) s) 2 (4 * β) -
          6 * ((offPlaneCount Nf : ℝ) * ((∫ x : G, s x ∂(probHaar G)) *
            tiltMom G (fun _ : Link4D Nf → G ↦ (1 : ℝ)) (coarsePlaneSum Nc (Nf := Nf) s) 1
              (4 * β))) +
          ((offPlaneCount Nf : ℝ) * (∫ x : G, s x * s x ∂(probHaar G)) +
            (offPlaneCount Nf : ℝ) * ((offPlaneCount Nf : ℝ) - 1) *
              ((∫ x : G, s x ∂(probHaar G)) * ∫ x : G, s x ∂(probHaar G))) *
            tiltMom G (fun _ : Link4D Nf → G ↦ (1 : ℝ)) (coarsePlaneSum Nc (Nf := Nf) s) 0
              (4 * β)) := by
  have hO : Continuous (offPlaneSum (Nf := Nf) s) := continuous_offPlaneSum hs
  have hI : ∀ k : ℕ, Continuous (planeInt G Nc (Nf := Nf) s k (4 * β)) := fun k ↦
    continuous_planeInt G hs k (4 * β)
  have hIn : ∀ k : ℕ, ∀ ℓ : Link4D Nf, TwoOddLink ℓ →
      NoFeel ℓ (planeInt G Nc (Nf := Nf) s k (4 * β)) := fun k ℓ hℓ ↦
    planeInt_noFeel G hNf s k (4 * β) hℓ
  have hEW : ∀ U : Link4D Nf → G,
      Real.exp (1 * moveEnergy Nc s β U) * wilsonBoltzmann4D s β U =
        Real.exp (4 * β * coarsePlaneSum Nc s U) := fun U ↦ by
    have hw : wilsonBoltzmann4D s β U = Real.exp (β * plaqSum s U) := rfl
    rw [hw, ← Real.exp_add]
    congr 1
    unfold moveEnergy
    ring
  have hM : ∀ U : Link4D Nf → G, moveEnergy Nc s β U =
      β * (3 * coarsePlaneSum Nc s U - offPlaneSum s U) := fun U ↦ by
    unfold moveEnergy
    rw [plaqSum_eq_coarsePlaneSum_add_offPlaneSum hNf s U]
    ring
  have p0 : ∀ U : Link4D Nf → G, Real.exp (1 * moveEnergy Nc s β U) *
        (moveEnergy Nc s β U ^ 0 * wilsonBoltzmann4D s β U) =
      planeInt G Nc s 0 (4 * β) U := fun U ↦ by
    have h1 : Real.exp (1 * moveEnergy Nc s β U) *
          (moveEnergy Nc s β U ^ 0 * wilsonBoltzmann4D s β U) =
        Real.exp (1 * moveEnergy Nc s β U) * wilsonBoltzmann4D s β U := by ring
    rw [h1, hEW U]
    unfold planeInt
    ring
  have p1 : ∀ U : Link4D Nf → G, Real.exp (1 * moveEnergy Nc s β U) *
        (moveEnergy Nc s β U ^ 1 * wilsonBoltzmann4D s β U) =
      β * (3 * planeInt G Nc s 1 (4 * β) U -
        offPlaneSum s U * planeInt G Nc s 0 (4 * β) U) := fun U ↦ by
    have h1 : Real.exp (1 * moveEnergy Nc s β U) *
          (moveEnergy Nc s β U ^ 1 * wilsonBoltzmann4D s β U) =
        moveEnergy Nc s β U ^ 1 *
          (Real.exp (1 * moveEnergy Nc s β U) * wilsonBoltzmann4D s β U) := by ring
    rw [h1, hEW U, hM U]
    unfold planeInt
    ring
  have p2 : ∀ U : Link4D Nf → G, Real.exp (1 * moveEnergy Nc s β U) *
        (moveEnergy Nc s β U ^ 2 * wilsonBoltzmann4D s β U) =
      β ^ 2 * (9 * planeInt G Nc s 2 (4 * β) U -
        6 * (offPlaneSum s U * planeInt G Nc s 1 (4 * β) U) +
        offPlaneSum s U * (offPlaneSum s U * planeInt G Nc s 0 (4 * β) U)) := fun U ↦ by
    have h1 : Real.exp (1 * moveEnergy Nc s β U) *
          (moveEnergy Nc s β U ^ 2 * wilsonBoltzmann4D s β U) =
        moveEnergy Nc s β U ^ 2 *
          (Real.exp (1 * moveEnergy Nc s β U) * wilsonBoltzmann4D s β U) := by ring
    rw [h1, hEW U, hM U]
    unfold planeInt
    ring
  have a1 : ∫ U : Link4D Nf → G, offPlaneSum s U * planeInt G Nc s 0 (4 * β) U
        ∂(linkHaar4D G Nf) =
      (offPlaneCount Nf : ℝ) * ((∫ x : G, s x ∂(probHaar G)) *
        ∫ U : Link4D Nf → G, planeInt G Nc s 0 (4 * β) U ∂(linkHaar4D G Nf)) :=
    integral_offPlaneSum_mul hNf hs (hI 0) (hIn 0)
  have a2 : ∫ U : Link4D Nf → G, offPlaneSum s U * planeInt G Nc s 1 (4 * β) U
        ∂(linkHaar4D G Nf) =
      (offPlaneCount Nf : ℝ) * ((∫ x : G, s x ∂(probHaar G)) *
        ∫ U : Link4D Nf → G, planeInt G Nc s 1 (4 * β) U ∂(linkHaar4D G Nf)) :=
    integral_offPlaneSum_mul hNf hs (hI 1) (hIn 1)
  have a3 : ∫ U : Link4D Nf → G, offPlaneSum s U *
        (offPlaneSum s U * planeInt G Nc s 0 (4 * β) U) ∂(linkHaar4D G Nf) =
      ((offPlaneCount Nf : ℝ) * (∫ x : G, s x * s x ∂(probHaar G)) +
        (offPlaneCount Nf : ℝ) * ((offPlaneCount Nf : ℝ) - 1) *
          ((∫ x : G, s x ∂(probHaar G)) * ∫ x : G, s x ∂(probHaar G))) *
        ∫ U : Link4D Nf → G, planeInt G Nc s 0 (4 * β) U ∂(linkHaar4D G Nf) :=
    integral_offPlaneSum_mul_offPlaneSum_mul hNf hs hs (hI 0) (hIn 0)
  have i1 : Integrable (fun U : Link4D Nf → G ↦ 3 * planeInt G Nc s 1 (4 * β) U)
      (linkHaar4D G Nf) := (integrable_continuous_linkHaar4D G (hI 1)).const_mul 3
  have i2 : Integrable (fun U : Link4D Nf → G ↦ offPlaneSum s U * planeInt G Nc s 0 (4 * β) U)
      (linkHaar4D G Nf) := integrable_continuous_linkHaar4D G (hO.mul (hI 0))
  have i3 : Integrable (fun U : Link4D Nf → G ↦ 9 * planeInt G Nc s 2 (4 * β) U)
      (linkHaar4D G Nf) := (integrable_continuous_linkHaar4D G (hI 2)).const_mul 9
  have i4 : Integrable (fun U : Link4D Nf → G ↦
      6 * (offPlaneSum s U * planeInt G Nc s 1 (4 * β) U)) (linkHaar4D G Nf) :=
    (integrable_continuous_linkHaar4D G (hO.mul (hI 1))).const_mul 6
  have i5 : Integrable (fun U : Link4D Nf → G ↦
      offPlaneSum s U * (offPlaneSum s U * planeInt G Nc s 0 (4 * β) U)) (linkHaar4D G Nf) :=
    integrable_continuous_linkHaar4D G (hO.mul (hO.mul (hI 0)))
  have i34 : Integrable (fun U : Link4D Nf → G ↦ 9 * planeInt G Nc s 2 (4 * β) U -
      6 * (offPlaneSum s U * planeInt G Nc s 1 (4 * β) U)) (linkHaar4D G Nf) := i3.sub i4
  have t0 : tiltMom G (wilsonBoltzmann4D s β) (moveEnergy Nc (Nf := Nf) s β) 0 1 =
      ∫ U : Link4D Nf → G, planeInt G Nc s 0 (4 * β) U ∂(linkHaar4D G Nf) :=
    integral_congr_ae (Filter.Eventually.of_forall p0)
  have t1 : tiltMom G (wilsonBoltzmann4D s β) (moveEnergy Nc (Nf := Nf) s β) 1 1 =
      β * (3 * (∫ U : Link4D Nf → G, planeInt G Nc s 1 (4 * β) U ∂(linkHaar4D G Nf)) -
        (offPlaneCount Nf : ℝ) * ((∫ x : G, s x ∂(probHaar G)) *
          ∫ U : Link4D Nf → G, planeInt G Nc s 0 (4 * β) U ∂(linkHaar4D G Nf))) := by
    have e : tiltMom G (wilsonBoltzmann4D s β) (moveEnergy Nc (Nf := Nf) s β) 1 1 =
        ∫ U : Link4D Nf → G, β * (3 * planeInt G Nc s 1 (4 * β) U -
          offPlaneSum s U * planeInt G Nc s 0 (4 * β) U) ∂(linkHaar4D G Nf) :=
      integral_congr_ae (Filter.Eventually.of_forall p1)
    rw [e, integral_const_mul, integral_sub i1 i2, integral_const_mul, a1]
  have t2 : tiltMom G (wilsonBoltzmann4D s β) (moveEnergy Nc (Nf := Nf) s β) 2 1 =
      β ^ 2 * (9 * (∫ U : Link4D Nf → G, planeInt G Nc s 2 (4 * β) U ∂(linkHaar4D G Nf)) -
        6 * ((offPlaneCount Nf : ℝ) * ((∫ x : G, s x ∂(probHaar G)) *
          ∫ U : Link4D Nf → G, planeInt G Nc s 1 (4 * β) U ∂(linkHaar4D G Nf))) +
        ((offPlaneCount Nf : ℝ) * (∫ x : G, s x * s x ∂(probHaar G)) +
          (offPlaneCount Nf : ℝ) * ((offPlaneCount Nf : ℝ) - 1) *
            ((∫ x : G, s x ∂(probHaar G)) * ∫ x : G, s x ∂(probHaar G))) *
          ∫ U : Link4D Nf → G, planeInt G Nc s 0 (4 * β) U ∂(linkHaar4D G Nf)) := by
    have e : tiltMom G (wilsonBoltzmann4D s β) (moveEnergy Nc (Nf := Nf) s β) 2 1 =
        ∫ U : Link4D Nf → G, β ^ 2 * (9 * planeInt G Nc s 2 (4 * β) U -
          6 * (offPlaneSum s U * planeInt G Nc s 1 (4 * β) U) +
          offPlaneSum s U * (offPlaneSum s U * planeInt G Nc s 0 (4 * β) U))
          ∂(linkHaar4D G Nf) :=
      integral_congr_ae (Filter.Eventually.of_forall p2)
    rw [e, integral_const_mul, integral_add i34 i5, integral_sub i3 i4, integral_const_mul,
      integral_const_mul, a2, a3]
  exact ⟨t0, t1, t2⟩

/-- The mean and the variance of the energy of the move at tilt one. -/
private lemma tiltMean_tiltVar_move_one {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) :
    tiltMean G (wilsonBoltzmann4D s β) (moveEnergy Nc (Nf := Nf) s β) 1 =
        β * (3 * tiltMean G (fun _ : Link4D Nf → G ↦ (1 : ℝ))
            (coarsePlaneSum Nc (Nf := Nf) s) (4 * β) -
          (offPlaneCount Nf : ℝ) * ∫ x : G, s x ∂(probHaar G)) ∧
      tiltVar G (wilsonBoltzmann4D s β) (moveEnergy Nc (Nf := Nf) s β) 1 =
        β ^ 2 * (9 * tiltVar G (fun _ : Link4D Nf → G ↦ (1 : ℝ))
            (coarsePlaneSum Nc (Nf := Nf) s) (4 * β) +
          (offPlaneCount Nf : ℝ) * ((∫ x : G, s x * s x ∂(probHaar G)) -
            (∫ x : G, s x ∂(probHaar G)) ^ 2)) := by
  obtain ⟨t0, t1, t2⟩ := tiltMom_move_one G hNf hs β
  obtain ⟨c1, n1, z1⟩ := one_facts G (N := Nf)
  have hpos : 0 < tiltMom G (fun _ : Link4D Nf → G ↦ (1 : ℝ))
      (coarsePlaneSum Nc (Nf := Nf) s) 0 (4 * β) :=
    tiltMom_zero_pos G c1 (continuous_coarsePlaneSum hs) n1 z1 (4 * β)
  unfold tiltMean tiltVar
  rw [t0, t1, t2]
  generalize tiltMom G (fun _ : Link4D Nf → G ↦ (1 : ℝ))
    (coarsePlaneSum Nc (Nf := Nf) s) 0 (4 * β) = m₀ at hpos ⊢
  generalize tiltMom G (fun _ : Link4D Nf → G ↦ (1 : ℝ))
    (coarsePlaneSum Nc (Nf := Nf) s) 1 (4 * β) = m₁
  generalize tiltMom G (fun _ : Link4D Nf → G ↦ (1 : ℝ))
    (coarsePlaneSum Nc (Nf := Nf) s) 2 (4 * β) = m₂
  generalize (offPlaneCount Nf : ℝ) = n
  generalize (∫ x : G, s x ∂(probHaar G)) = F₁
  generalize (∫ x : G, s x * s x ∂(probHaar G)) = F₂
  have h0 : m₀ ≠ 0 := hpos.ne'
  constructor
  · field_simp
  · field_simp
    ring

/-- **The slope of the move at its moved end.** For a continuous `s`, a real `β` and a side
    `N`: at tilt one the shift of the mean along the move is `3β` times the shift of the mean
    along the tilt by the squares of the coarse planes at the setting `4β`. -/
theorem moveShift_one {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : ℕ) [NeZero N] :
    moveShift G s β N 1 = 3 * β * planeShift G s N (4 * β) := by
  obtain ⟨hh, -⟩ := tiltMean_tiltVar_move_one G (boxHalf4D_double_eq N) hs β
  obtain ⟨hf, -⟩ := tiltMean_tiltVar_move_one G (boxFull4D_double_eq N) hs β
  unfold moveShift planeShift
  rw [hh, hf, offPlaneCount_full N]
  ring

/-- **The curvature of the move at its moved end.** For a continuous `s`, a real `β` and a
    side `N`: at tilt one the curvature along the move is `9β²` times the curvature along the
    tilt by the squares of the coarse planes at the setting `4β`. -/
theorem moveCurv_one {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : ℕ) [NeZero N] :
    moveCurv G s β N 1 = 9 * β ^ 2 * planeCurv G s N (4 * β) := by
  obtain ⟨-, hh⟩ := tiltMean_tiltVar_move_one G (boxHalf4D_double_eq N) hs β
  obtain ⟨-, hf⟩ := tiltMean_tiltVar_move_one G (boxFull4D_double_eq N) hs β
  unfold moveCurv planeCurv
  rw [hh, hf, offPlaneCount_full N]
  ring

/-- **Wilson's end from above, read from the moved end with its slope.** For a continuous
    class function `s` and `0 ≤ β`: if the curvature along the move is at most `w` on
    `(0, 1)`, the comparison of the fine boxes at `β` is at most the comparison of the coarse
    boxes for the fourfold convolution at `4β`, less `3β` times its slope in the setting of
    the fine squares, plus `w / 2`. -/
theorem swapDefect4D_le_convLog_sub_planeShift_of_moveCurv_le {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) [NeZero N] {w : ℝ}
    (hw : ∀ t ∈ Set.Ioo (0 : ℝ) 1, moveCurv G s β N t ≤ w) :
    swapDefect4D G s β (2 * N) ≤
      swapDefect4D G (convLog s (4 * β) 0) 1 N - 3 * β * planeShift G s N (4 * β) + w / 2 := by
  have hr : ∀ u : ℝ, HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) u := fun u ↦
    (hasDerivAt_id' u).const_sub 1
  have hf : ∀ u : ℝ, HasDerivAt (fun y : ℝ ↦ moveDefect G s β N (1 - y))
      (-moveShift G s β N (1 - u)) u := fun u ↦
    ((hasDerivAt_moveDefect G hs β N (1 - u)).comp u (hr u)).congr_deriv (by ring)
  have hg : ∀ u : ℝ, HasDerivAt (fun y : ℝ ↦ -moveShift G s β N (1 - y))
      (moveCurv G s β N (1 - u)) u := fun u ↦
    (((hasDerivAt_moveShift G hs β N (1 - u)).comp u (hr u)).neg).congr_deriv (by ring)
  have h := le_second_order_of_second_deriv_le
    (f := fun y : ℝ ↦ moveDefect G s β N (1 - y))
    (g := fun y : ℝ ↦ -moveShift G s β N (1 - y))
    (h := fun y : ℝ ↦ moveCurv G s β N (1 - y))
    (a := moveDefect G s β N 1) (s₀ := -moveShift G s β N 1) (w := w) zero_le_one hf hg
    (by simp) (by simp)
    (fun t ht ↦ hw (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have h0 := moveDefect_zero G s hβ N
  have h1 := moveDefect_one G hs hsc β N
  have h2 := moveShift_one G hs β N
  simp only [sub_self, mul_one] at h
  linarith

/-- **The moved end from above, read with its slope.** For a continuous class function `s`
    and `0 ≤ β`: if the curvature along the move is at least `-w` on `(0, 1)`, the comparison
    of the coarse boxes for the fourfold convolution at `4β` is at most the comparison of the
    fine boxes at `β`, plus `3β` times the slope of the first in the setting of the fine
    squares, plus `w / 2`. -/
theorem swapDefect4D_convLog_le_add_planeShift_of_le_moveCurv {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) [NeZero N] {w : ℝ}
    (hw : ∀ t ∈ Set.Ioo (0 : ℝ) 1, -w ≤ moveCurv G s β N t) :
    swapDefect4D G (convLog s (4 * β) 0) 1 N ≤
      swapDefect4D G s β (2 * N) + 3 * β * planeShift G s N (4 * β) + w / 2 := by
  have hr : ∀ u : ℝ, HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) u := fun u ↦
    (hasDerivAt_id' u).const_sub 1
  have hf : ∀ u : ℝ, HasDerivAt (fun y : ℝ ↦ -moveDefect G s β N (1 - y))
      (moveShift G s β N (1 - u)) u := fun u ↦
    (((hasDerivAt_moveDefect G hs β N (1 - u)).comp u (hr u)).neg).congr_deriv (by ring)
  have hg : ∀ u : ℝ, HasDerivAt (fun y : ℝ ↦ moveShift G s β N (1 - y))
      (-moveCurv G s β N (1 - u)) u := fun u ↦
    ((hasDerivAt_moveShift G hs β N (1 - u)).comp u (hr u)).congr_deriv (by ring)
  have hc : ∀ t ∈ Set.Ioo (0 : ℝ) 1, -moveCurv G s β N (1 - t) ≤ w := fun t ht ↦ by
    have h3 := hw (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    linarith
  have h := le_second_order_of_second_deriv_le
    (f := fun y : ℝ ↦ -moveDefect G s β N (1 - y))
    (g := fun y : ℝ ↦ moveShift G s β N (1 - y))
    (h := fun y : ℝ ↦ -moveCurv G s β N (1 - y))
    (a := -moveDefect G s β N 1) (s₀ := moveShift G s β N 1) (w := w) zero_le_one hf hg
    (by simp) (by simp) hc
  have h0 := moveDefect_zero G s hβ N
  have h1 := moveDefect_one G hs hsc β N
  have h2 := moveShift_one G hs β N
  simp only [sub_self, mul_one] at h
  linarith

/-- **The moved end between two values of Wilson's end, from a lower bound of the curvature
    along the move.** For a continuous class function `s` and `0 ≤ β`: if the curvature along
    the move is at least `-w` on `(0, 1)`, the comparison of the coarse boxes for the fourfold
    convolution at `4β` lies between `swapDefect4D G s β (2N) - w / 2` and
    `swapDefect4D G s β (2N) + 3β · planeShift G s N (4β) + w / 2`. -/
theorem convLog_bracket_of_le_moveCurv {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) [NeZero N] {w : ℝ}
    (hw : ∀ t ∈ Set.Ioo (0 : ℝ) 1, -w ≤ moveCurv G s β N t) :
    swapDefect4D G s β (2 * N) - w / 2 ≤ swapDefect4D G (convLog s (4 * β) 0) 1 N ∧
      swapDefect4D G (convLog s (4 * β) 0) 1 N ≤
        swapDefect4D G s β (2 * N) + 3 * β * planeShift G s N (4 * β) + w / 2 := by
  have h1 := swapDefect4D_le_convLog_of_le_moveCurv G hs hsc hβ N hw
  exact ⟨by linarith, swapDefect4D_convLog_le_add_planeShift_of_le_moveCurv G hs hsc hβ N hw⟩

/-- **The moved end between two values of Wilson's end, from an upper bound of the curvature
    along the move.** For a continuous class function `s` and `0 ≤ β`: if the curvature along
    the move is at most `w` on `(0, 1)`, the comparison of the coarse boxes for the fourfold
    convolution at `4β` lies between
    `swapDefect4D G s β (2N) + 3β · planeShift G s N (4β) - w / 2` and
    `swapDefect4D G s β (2N) + w / 2`. -/
theorem convLog_bracket_of_moveCurv_le {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) [NeZero N] {w : ℝ}
    (hw : ∀ t ∈ Set.Ioo (0 : ℝ) 1, moveCurv G s β N t ≤ w) :
    swapDefect4D G s β (2 * N) + 3 * β * planeShift G s N (4 * β) - w / 2 ≤
        swapDefect4D G (convLog s (4 * β) 0) 1 N ∧
      swapDefect4D G (convLog s (4 * β) 0) 1 N ≤ swapDefect4D G s β (2 * N) + w / 2 := by
  have h1 := swapDefect4D_le_convLog_sub_planeShift_of_moveCurv_le G hs hsc hβ N hw
  exact ⟨by linarith, swapDefect4D_convLog_le_of_moveCurv_le G hs hsc hβ N hw⟩

end MovedEnd

end

end Aperanton.OffPlaneSquaresUnderTheWeightOnTheCoarsePlanesAndTheMovedEndOfTheMove4D
