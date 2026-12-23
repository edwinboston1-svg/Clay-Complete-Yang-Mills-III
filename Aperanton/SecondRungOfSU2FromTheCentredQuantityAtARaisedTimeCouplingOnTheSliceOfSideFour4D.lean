/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CentredQuantityOfTheLayerOfSU2AtATimeCouplingFromARaisedTimeCoupling4D
import Aperanton.SecondRungOfSU2FromTheDoublyCentredLayerOnAnIntervalOfCouplings4D

/-!
# The second rung of SU(2) from the centred quantity at a raised time coupling on the slice
# of side four

WHAT IT BINDS. `Pendant J` (a choice of spins with a pendant site) and
`centred_lt_of_raised_of_half` of the module of the centred quantity at a raised time coupling;
`mixP x y`, Wilson's weight with the coupling `y` on the time-like planes and `x` on the planes of
the slice; `su2_second_rung_from_tenth_of_centred`, the second rung of SU(2) from the centred
condition on the slice `4³` at every coupling of the window `0.48890 ≤ β ≤ 0.48892`.

WHAT IT PROVES.
* On a slice with every side at least three and even: two different links do not have the same
  two ends (`link_eq_of_touches`), a link has two different ends (`shiftSite3D_ne_self`), and the
  two ends of a link have different parities (`par_ne_of_touches`), so no three links close a
  triangle.
* `four_le_card_of_not_pendant`: THE COUNT. On such a slice every choice of a spin on every link
  that is not zero everywhere and has no pendant site has at least four links of a spin above
  zero.
* `su2_second_rung_from_tenth_of_raised`: THE SECOND RUNG OF SU(2) FROM THE CENTRED QUANTITY AT A
  RAISED TIME COUPLING. For a time coupling `y ≥ 0.48892` with `spinLevel 1 y > 0`, a number
  `q ≤ 1` with `spinLevel 1 β ≤ q spinLevel 1 y` on the window, a number `ν` such that on the
  window the centred quantity of the weight `mixP β y` on the slice `4³` is at most
  `ν (vacLevel Q²)²`, and `(q⁴)² ν < ε ≤ 49/2000`: the second point of the orbit of `1/10` under
  the two-loop step has a cold box.

THE PROOF OF THE COUNT. A link `e₁` of a spin above zero has a second such link at each of its
two ends; the two are different, for two links with the same two ends are one. The second link
`e₂` at the far end has another end `u`, where a further link `e₄` of a spin above zero meets it;
`e₄` is not `e₁` (it would have the ends of `e₂`) and not the link at the near end of `e₁` (the
three would close a triangle, and the parity of a site changes along every link).

THE FIELD IT WORKS TOWARDS. The cold schedule of the first premise of the end theorem, at the
second point of the orbit of `1/10`: the field `h` of `su2_second_rung_from_tenth_of_centred`.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.SecondRungOfSU2FromARaisedTimeCoupling4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.FirstRungsOfTheColdOrbitAreColdCouplingsAndTheFirstRungOfSU2OnTheSideTwo4D
open Aperanton.FirstRungOfSU2FromTheNormalisedTraceOfTheSliceAtTheTimeTwo4D
open Aperanton.ThreeTotalsOfTheWilsonSliceAtTheTimeTwoCarriedToEveryLargeTruncation4D
open Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D
open Aperanton.VacuumOfTheWilsonLayerAndTheFirstRungInTheUnitsOfTheLawOfTheSlice4D
open Aperanton.FirstRungOfSU2FromTheStartOneTenthOnAnIntervalOfCouplings4D
open Aperanton.TrialWaveProjectedOutOfTheWilsonSliceAtTheTimeTwo4D
open Aperanton.SwapDefectEnlargement Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung
open Aperanton.BondMoveDecimation4D (Plane4)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel)
open Aperanton.VanishingInTheSpinExpansionOfTheLayerOfSU2 (Pendant)
open Aperanton.CentredQuantityAtARaisedTimeCoupling4D
open Aperanton.SecondRungOfSU2FromTheDoublyCentredLayerOnAnIntervalOfCouplings4D

noncomputable section

local notation "su2Car" =>
  (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
    su2_carrier_faithful)

/-! ## Section 1. The links and the sites of a slice -/

theorem one_ne_zero_zmod {n : ℕ} (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro h
  have h1 : ((1 : ℕ) : ZMod n) = 0 := by exact_mod_cast h
  have h2 := Nat.le_of_dvd one_pos ((ZMod.natCast_eq_zero_iff 1 n).mp h1)
  omega

theorem two_ne_zero_zmod {n : ℕ} (hn : 3 ≤ n) : (2 : ZMod n) ≠ 0 := by
  intro h
  have h1 : ((2 : ℕ) : ZMod n) = 0 := by exact_mod_cast h
  have h2 := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 n).mp h1)
  omega

theorem zmod2_ne_add_one : ∀ p : ZMod 2, p ≠ p + 1 := by decide

theorem zmod2_triangle : ∀ a b c : ZMod 2, a ≠ b → b ≠ c → c ≠ a → False := by decide

section Graph

variable {M : Fin 3 → ℕ}

/-- A link touches a site: the site is one of its two ends. -/
def Touches (e : Link3D M) (s : Site3D M) : Prop := e.1 = s ∨ shiftSite3D e.1 e.2 = s

/-- A link has two different ends. -/
theorem shiftSite3D_ne_self (hM : ∀ a, 2 ≤ M a) (x : Site3D M) (a : Fin 3) :
    shiftSite3D x a ≠ x := by
  intro h
  have h1 := congrFun h a
  unfold shiftSite3D at h1
  rw [Function.update_self] at h1
  exact one_ne_zero_zmod (hM a) (by linear_combination h1)

/-- Two links from one site to one site are one link. -/
theorem link_eq_of_same_ends (hM : ∀ a, 2 ≤ M a) {e e' : Link3D M} (h1 : e.1 = e'.1)
    (h2 : shiftSite3D e.1 e.2 = shiftSite3D e'.1 e'.2) : e = e' := by
  obtain ⟨x, a⟩ := e
  obtain ⟨y, a'⟩ := e'
  dsimp only at h1 h2
  subst h1
  have ha : a = a' := by
    by_contra hne
    have h3 := congrFun h2 a
    unfold shiftSite3D at h3
    rw [Function.update_self, Function.update_of_ne hne] at h3
    exact one_ne_zero_zmod (hM a) (by linear_combination h3)
  rw [ha]

/-- No link goes back along a link. -/
theorem shift_shift_ne (hM : ∀ a, 3 ≤ M a) (x : Site3D M) (a a' : Fin 3) :
    shiftSite3D (shiftSite3D x a) a' ≠ x := by
  intro h
  by_cases haa : a = a'
  · subst haa
    have h3 := congrFun h a
    unfold shiftSite3D at h3
    rw [Function.update_self, Function.update_self] at h3
    exact two_ne_zero_zmod (hM a) (by linear_combination h3)
  · have h3 := congrFun h a'
    unfold shiftSite3D at h3
    rw [Function.update_self, Function.update_of_ne (Ne.symm haa)] at h3
    have h2 : 2 ≤ M a' := by
      have := hM a'
      omega
    exact one_ne_zero_zmod h2 (by linear_combination h3)

/-- The two ends of a link that touches two different sites. -/
theorem ends_of_touches {e : Link3D M} {s t : Site3D M} (hst : s ≠ t) (h1 : Touches e s)
    (h2 : Touches e t) :
    (e.1 = s ∧ shiftSite3D e.1 e.2 = t) ∨ (e.1 = t ∧ shiftSite3D e.1 e.2 = s) := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (h1.symm.trans h2) hst
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact absurd (h1.symm.trans h2) hst

/-- **Two links with the same two ends are one link**, on a slice with every side at least
three. -/
theorem link_eq_of_touches (hM : ∀ a, 3 ≤ M a) {e e' : Link3D M} {s t : Site3D M}
    (hst : s ≠ t) (h1 : Touches e s) (h2 : Touches e t) (h1' : Touches e' s)
    (h2' : Touches e' t) : e = e' := by
  have hM2 : ∀ a, 2 ≤ M a := fun a ↦ by
    have := hM a
    omega
  rcases ends_of_touches hst h1 h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    rcases ends_of_touches hst h1' h2' with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
  · exact link_eq_of_same_ends hM2 (ha.trans ha'.symm) (hb.trans hb'.symm)
  · exfalso
    apply shift_shift_ne hM e.1 e.2 e'.2
    rw [hb, ← ha', hb', ha]
  · exfalso
    apply shift_shift_ne hM e'.1 e'.2 e.2
    rw [hb', ← ha, hb, ha']
  · exact link_eq_of_same_ends hM2 (ha.trans ha'.symm) (hb.trans hb'.symm)

/-- The parity of a site of a slice with even sides. -/
def par (hM : ∀ a, 2 ∣ M a) (x : Site3D M) : ZMod 2 :=
  ZMod.castHom (hM 0) (ZMod 2) (x 0) + ZMod.castHom (hM 1) (ZMod 2) (x 1) +
    ZMod.castHom (hM 2) (ZMod 2) (x 2)

theorem par_shift_zero (hM : ∀ a, 2 ∣ M a) (x : Site3D M) :
    par hM (shiftSite3D x 0) = par hM x + 1 := by
  unfold par shiftSite3D
  rw [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0), map_add, map_one]
  ring

theorem par_shift_one (hM : ∀ a, 2 ∣ M a) (x : Site3D M) :
    par hM (shiftSite3D x 1) = par hM x + 1 := by
  unfold par shiftSite3D
  rw [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1), map_add, map_one]
  ring

theorem par_shift_two (hM : ∀ a, 2 ∣ M a) (x : Site3D M) :
    par hM (shiftSite3D x 2) = par hM x + 1 := by
  unfold par shiftSite3D
  rw [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), map_add, map_one]
  ring

/-- The parity of a site changes along every link. -/
theorem par_shift (hM : ∀ a, 2 ∣ M a) (x : Site3D M) (a : Fin 3) :
    par hM (shiftSite3D x a) = par hM x + 1 := by
  fin_cases a
  · exact par_shift_zero hM x
  · exact par_shift_one hM x
  · exact par_shift_two hM x

/-- The two ends of a link have different parities. -/
theorem par_ne_of_touches (hM : ∀ a, 2 ∣ M a) {e : Link3D M} {s t : Site3D M} (hst : s ≠ t)
    (h1 : Touches e s) (h2 : Touches e t) : par hM s ≠ par hM t := by
  rcases ends_of_touches hst h1 h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [← ha, ← hb, par_shift]
    exact zmod2_ne_add_one _
  · rw [← ha, ← hb, par_shift]
    exact (zmod2_ne_add_one _).symm

/-! ## Section 2. The count -/

/-- At an end of a link of a spin above zero, a choice of spins with no pendant site has another
link of a spin above zero. -/
theorem exists_other_link (hM : ∀ a, 2 ≤ M a) {J : Link3D M → ℕ} (hJ : ¬ Pendant J)
    {e₀ : Link3D M} (h0 : J e₀ ≠ 0) {s : Site3D M} (hs : Touches e₀ s) :
    ∃ e : Link3D M, e ≠ e₀ ∧ J e ≠ 0 ∧ Touches e s := by
  by_contra hc
  apply hJ
  refine ⟨s, e₀, h0, ?_, ?_⟩
  · rcases hs with h | h
    · exact Or.inl ⟨h, fun h' ↦ shiftSite3D_ne_self hM e₀.1 e₀.2 (h'.trans h.symm)⟩
    · exact Or.inr ⟨fun h' ↦ shiftSite3D_ne_self hM e₀.1 e₀.2 (h.trans h'.symm), h⟩
  · intro e he hJe
    exact ⟨fun h1 ↦ hc ⟨e, he, hJe, Or.inl h1⟩, fun h2 ↦ hc ⟨e, he, hJe, Or.inr h2⟩⟩

/-- **The count.** On a slice with every side at least three and even, every choice of a spin
on every link that is not zero everywhere and has no pendant site has at least four links of a
spin above zero. -/
theorem four_le_card_of_not_pendant [∀ a, NeZero (M a)] (hM3 : ∀ a, 3 ≤ M a)
    (hM2 : ∀ a, 2 ∣ M a) (J : Link3D M → ℕ) (hne : ∃ e, J e ≠ 0) (hJ : ¬ Pendant J) :
    4 ≤ (Finset.univ.filter fun e : Link3D M ↦ J e ≠ 0).card := by
  classical
  have hM : ∀ a, 2 ≤ M a := fun a ↦ by
    have := hM3 a
    omega
  obtain ⟨e₁, h1⟩ := hne
  have hst : e₁.1 ≠ shiftSite3D e₁.1 e₁.2 := fun h ↦
    shiftSite3D_ne_self hM e₁.1 e₁.2 h.symm
  have hs1 : Touches e₁ e₁.1 := Or.inl rfl
  have ht1 : Touches e₁ (shiftSite3D e₁.1 e₁.2) := Or.inr rfl
  -- a second link at the far end, a second link at the near end
  obtain ⟨e₂, h21, h2, ht2⟩ := exists_other_link hM hJ h1 ht1
  obtain ⟨e₃, h31, h3, hs3⟩ := exists_other_link hM hJ h1 hs1
  have h23 : e₂ ≠ e₃ := by
    intro h
    rw [← h] at hs3
    exact h21 (link_eq_of_touches hM3 hst hs3 ht2 hs1 ht1)
  -- the other end of the second link at the far end
  obtain ⟨u, hu2, hut⟩ : ∃ u : Site3D M, Touches e₂ u ∧ u ≠ shiftSite3D e₁.1 e₁.2 := by
    rcases ht2 with h | h
    · exact ⟨shiftSite3D e₂.1 e₂.2, Or.inr rfl,
        fun h' ↦ shiftSite3D_ne_self hM e₂.1 e₂.2 (h'.trans h.symm)⟩
    · exact ⟨e₂.1, Or.inl rfl, fun h' ↦ shiftSite3D_ne_self hM e₂.1 e₂.2 (h.trans h'.symm)⟩
  have hus : u ≠ e₁.1 := by
    intro h
    rw [h] at hu2
    exact h21 (link_eq_of_touches hM3 hst hu2 ht2 hs1 ht1)
  obtain ⟨e₄, h42, h4, hu4⟩ := exists_other_link hM hJ h2 hu2
  have h41 : e₄ ≠ e₁ := by
    intro h
    rw [h] at hu4
    rcases hu4 with h' | h'
    · exact hus h'.symm
    · exact hut h'.symm
  have h43 : e₄ ≠ e₃ := by
    intro h
    rw [h] at hu4
    exact zmod2_triangle _ _ _ (par_ne_of_touches hM2 hst hs1 ht1)
      (par_ne_of_touches hM2 (Ne.symm hut) ht2 hu2) (par_ne_of_touches hM2 hus hu4 hs3)
  -- four different links of a spin above zero
  have hn1 : e₁ ∉ ({e₂, e₃, e₄} : Finset (Link3D M)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h21.symm, h31.symm, h41.symm⟩
  have hn2 : e₂ ∉ ({e₃, e₄} : Finset (Link3D M)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h23, h42.symm⟩
  have hn3 : e₃ ∉ ({e₄} : Finset (Link3D M)) := by
    simp only [Finset.mem_singleton]
    exact h43.symm
  have hcard : ({e₁, e₂, e₃, e₄} : Finset (Link3D M)).card = 4 := by
    rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2,
      Finset.card_insert_of_notMem hn3, Finset.card_singleton]
  have hsub : ({e₁, e₂, e₃, e₄} : Finset (Link3D M)) ⊆
      Finset.univ.filter fun e : Link3D M ↦ J e ≠ 0 := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ e, ?_⟩
    rcases he with rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  calc 4 = ({e₁, e₂, e₃, e₄} : Finset (Link3D M)).card := hcard.symm
    _ ≤ (Finset.univ.filter fun e : Link3D M ↦ J e ≠ 0).card := Finset.card_le_card hsub

end Graph

/-! ## Section 3. The second rung -/

/-- **The second rung of SU(2) from the centred quantity at a raised time coupling.** For a time
coupling `y ≥ 0.48892` with `spinLevel 1 y > 0`, a number `q ≤ 1` with
`spinLevel 1 β ≤ q spinLevel 1 y` at every coupling `β` of the window `0.48890 ≤ β ≤ 0.48892`, and
a number `ν` such that at every `β` of the window the centred quantity of the weight with the
time coupling `y` and the slice coupling `β` on the slice `4³` is at most `ν (vacLevel Q²)²`: if
`(q⁴)² ν < ε ≤ 49/2000`, the second point of the orbit of `1/10` under the two-loop step has a
cold box. -/
theorem su2_second_rung_from_tenth_of_raised {y q ν ε : ℝ} (hε : 0 < ε) (hbar : ε ≤ 49 / 2000)
    (hy : 48892 / 100000 ≤ y) (hq1 : q ≤ 1)
    (hpos : 0 < spinLevel 1 y)
    (hq : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 →
      spinLevel 1 β ≤ q * spinLevel 1 y)
    (hν : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 →
      kernelSq SU2Group (fun _ : Fin 3 ↦ 2 * 2) (mixP β y) *
            halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) (mixP β y) ^ 2 -
          2 * (halfImageSq SU2Group (fun _ : Fin 3 ↦ 2 * 2) (mixP β y) *
            halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) (mixP β y)) +
          kernelForm SU2Group (fun _ : Fin 3 ↦ 2 * 2) (mixP β y)
            (halfOf SU2Group (mixP β y)) ^ 2 ≤
        ν * (vacLevel SU2Group (fun _ : Fin 3 ↦ 2 * 2) (mixP β y) *
          halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) (mixP β y) ^ 2) ^ 2)
    (hnum : (q ^ 4) ^ 2 * ν < ε) :
    ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq)
      (carrierTwoLoopStep su2Car (carrierTwoLoopStep su2Car (1 / 10))) := by
  refine su2_second_rung_from_tenth_of_centred hε hbar fun β h1 h2 w hw ↦ ?_
  have hrep : (su2Car).rep = su2FundRep := rfl
  rw [hrep] at hw
  subst hw
  have hβ : (0 : ℝ) ≤ β := le_trans (by norm_num) h1
  exact centred_lt_of_raised_of_half hβ (h2.trans hy) hq1 hpos (hq β h1 h2)
    (fun J hne hJ ↦ four_le_card_of_not_pendant (fun _ ↦ by norm_num) (fun _ ↦ ⟨2, rfl⟩)
      J hne hJ)
    (hν β h1 h2) hnum

end

end Aperanton.SecondRungOfSU2FromARaisedTimeCoupling4D
