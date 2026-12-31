/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D

/-!
# An event with rough places is rare as soon as the same event without one is

Namespace `Aperanton.CoherentFieldWithOneRoughPlace4D`.

## What it binds

One block step with any sharpness `a`, any coarse field `V` and any positive continuous fine weight
`W`, and the mean over the links of a set `S` with all other links held (root 2604); at the
sharpness zero this is the law of the weight `W` alone. `chanceOn s a W S A V U` is the chance of
the event `A` in it, at the values `U` of the held links.

## What it proves

1. CONDITIONING ON A BALL (`chanceOn_inter_le`). If an event `R` has a chance of at most `q` in the
   links of a set `B ⊆ S` at EVERY value of all other links, and an event `E` does not read the
   links of `B`, the chance of `R ∩ E` in the links of `S` is at most `q` times that of `E`.
2. AN EVENT WITH ROUGH PLACES (`chanceOn_le_of_resampled`). Let `P` be a set of `N` places, each
   rough with a chance of at most `q` in the links of its ball at every value of all other links.
   Let `F` be an event such that, whenever a place `p` is rough in it, an event `E p` occurs that
   does not read the ball of `p`. If the parts of `F` and of the events `E p` WITHOUT A ROUGH PLACE
   have a chance of at most `φ`, then

       chance of F ≤ φ + N q (φ + N q).

3. THE RECURSION (`recursion_closes`): with a noise `ν`, `ν + φ ≤ g`, `q ≤ 2 g` for the deeper level
   and `10 N ^ 2 g ≤ 1`, the sum of `ν`, of this bound and of `N ^ 2 q ^ 2` is at most `2 g`.

## The use for a coherent field with a hole

`F` is the event that a field is clean in a ball except for the plaquettes of one small cube, and
has an energy of at least `ε` off a larger cube round it; `E p` is the event that the energy off a
ball round `p` is at least `ε`. The theorem reduces its chance to that of fields that are clean in
the whole ball and have the energy `ε`. So no field with a hole is ever held fixed. This matters:
if the links of the hole were held, two nearly flat fields, one near the hole and one near the outer
sphere, need not have a common extension of small energy, since a map from a three-sphere to SU(2)
has a degree. After the hole is averaged over, a field is filled from the outside inwards alone.

## The proof

The mean over `S` of the mean over the ball of `p` is the mean over `S`, and an event that does not
read the ball comes out of the inner mean. An event is covered by its part without a rough place and
its parts with one; the parts of `F` with the rough place `p` lie in `E p` and have the factor `q`;
the parts of `E p` with a rough place have a chance of at most `N q`.

## The row

Root 2604 holds the tower rule and the rule for a factor that does not read the set. Here they are
read for chances, with a bound that holds at every value of the held links.

## The constants at the values the hypotheses force

With `N = 0` the bound is `φ`. With `φ = 0` it is `(N q)²`: two rough places are needed. It is below
one only for `N q < 1`, so `N` has to be a number that is free of the level.

## The controls

A place that is rough with the chance one gives `q = 1` and no bound below one. The forged claim
leaves out that `E p` does not read the ball of `p`; with one place, `F = E p` the event that it is
rough, and `φ = 0` it would say `q ≤ q²`.

## The field it works towards

The chance of a rough place at every outside, by a recursion over the levels of a ladder of block
steps, and with it the clean rings that the statement on annulus orders (root 2371) and the second
premise of the end theorem of SU(2) (root 2769) ask.

## The names it supplies

`ind_nonneg`; `abs_ind_le`; `ind_union_le`; `cleanOn`; `subset_clean_union`; `measurable_ind`;
`measurableSet_cleanOn`; `chanceOn`; `chanceOn_nonneg`; `chanceOn_le_one`; `chanceOn_mono`;
`chanceOn_union_le`; `chanceOn_empty`; `chanceOn_biUnion_le`; `chanceOn_inter_le`;
`chanceOn_le_of_held`; `chanceOn_le_of_resampled`; `recursion_closes`.

## The domain of the statements

Every compact group with a second countable Hausdorff topology, every torus with even sides, every
continuous class function, sharpness and coarse field, every positive continuous fine weight.
-/

set_option autoImplicit false

namespace Aperanton.CoherentFieldWithOneRoughPlace4D

open Set MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D (patchLinks)
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
  (stepSetCondExpectW)
open Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D

noncomputable section

/-! ### 1. Indicators, and the points without a rough place -/

section General

variable {X ι : Type*}

theorem ind_nonneg (A : Set X) (x : X) : 0 ≤ A.indicator (fun _ ↦ (1 : ℝ)) x :=
  Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

theorem abs_ind_le (A : Set X) (x : X) : |A.indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
  by_cases h : x ∈ A
  · rw [Set.indicator_of_mem h, abs_one]
  · rw [Set.indicator_of_notMem h, abs_zero]
    exact zero_le_one

theorem ind_union_le (A A' : Set X) (x : X) : (A ∪ A').indicator (fun _ ↦ (1 : ℝ)) x ≤
    A.indicator (fun _ ↦ 1) x + A'.indicator (fun _ ↦ 1) x := by
  have h1 := ind_nonneg A x
  have h2 := ind_nonneg A' x
  by_cases h : x ∈ A ∪ A'
  · rw [Set.indicator_of_mem h]
    rcases h with h3 | h3
    · have h4 : A.indicator (fun _ ↦ (1 : ℝ)) x = 1 := Set.indicator_of_mem h3 _
      linarith
    · have h4 : A'.indicator (fun _ ↦ (1 : ℝ)) x = 1 := Set.indicator_of_mem h3 _
      linarith
  · rw [Set.indicator_of_notMem h]
    exact add_nonneg h1 h2

/-- **(1) `cleanOn`.** No place of `P` is rough, `R p` the set where the place `p` is rough. -/
def cleanOn (P : Finset ι) (R : ι → Set X) : Set X := {x | ∀ p ∈ P, x ∉ R p}

/-- A set is covered by its part without a rough place and its parts with one. -/
theorem subset_clean_union (P : Finset ι) (R : ι → Set X) (E : Set X) :
    E ⊆ (E ∩ cleanOn P R) ∪ ⋃ p ∈ P, E ∩ R p := by
  intro x hx
  by_cases h : ∃ p ∈ P, x ∈ R p
  · obtain ⟨p, hp, h1⟩ := h
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨p, hp, hx, h1⟩)
  · push Not at h
    exact Or.inl ⟨hx, h⟩

variable [MeasurableSpace X]

theorem measurable_ind {A : Set X} (hA : MeasurableSet A) :
    Measurable (A.indicator fun _ ↦ (1 : ℝ)) :=
  measurable_const.indicator hA

theorem measurableSet_cleanOn (P : Finset ι) {R : ι → Set X}
    (hR : ∀ p ∈ P, MeasurableSet (R p)) : MeasurableSet (cleanOn P R) := by
  have h : cleanOn P R = ⋂ p ∈ P, (R p)ᶜ := by
    ext x
    simp only [cleanOn, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
  rw [h]
  exact P.measurableSet_biInter fun p hp ↦ (hR p hp).compl

end General

/-! ### 2. The chance of an event in a set of links, all other links held -/

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
  [∀ μ, NeZero (Nc μ)] {s : G → ℝ} {a : ℝ} {W : (Link4D Nf → G) → ℝ} {S B : Link4D Nf → Prop}
  [DecidablePred S] [DecidablePred B] {A A' E R : Set (Link4D Nf → G)} {V : Link4D Nc → G}
  {U : Link4D Nf → G} {q φ : ℝ}

/-- **(2) `chanceOn`.** The chance of the event `A` under a block step with the coarse field `V` and
the fine weight `W`, the links of `S` free and all other links held at the values of `U`. -/
def chanceOn (s : G → ℝ) (a : ℝ) (W : (Link4D Nf → G) → ℝ) (S : Link4D Nf → Prop)
    [DecidablePred S] (A : Set (Link4D Nf → G)) (V : Link4D Nc → G) (U : Link4D Nf → G) : ℝ :=
  stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S (A.indicator fun _ ↦ 1) V U

variable [T2Space G] [SecondCountableTopology G]

theorem chanceOn_nonneg (hs : Continuous s) (hW : Continuous W) (hW0 : ∀ U, 0 < W U)
    (hA : MeasurableSet A) : 0 ≤ chanceOn s a W S A V U :=
  stepSetCondExpectW_nonneg G hs a hW hW0 S (measurable_ind hA) (abs_ind_le A) (ind_nonneg A) V U

theorem chanceOn_le_one (hs : Continuous s) (hW : Continuous W) (hW0 : ∀ U, 0 < W U)
    (hA : MeasurableSet A) : chanceOn s a W S A V U ≤ 1 :=
  (le_abs_self _).trans
    (abs_stepSetCondExpectW_le G hs a hW hW0 S (measurable_ind hA) (abs_ind_le A) V U)

theorem chanceOn_mono (hs : Continuous s) (hW : Continuous W) (hW0 : ∀ U, 0 < W U)
    (hA : MeasurableSet A) (hA' : MeasurableSet A') (h : A ⊆ A') :
    chanceOn s a W S A V U ≤ chanceOn s a W S A' V U :=
  stepSetCondExpectW_mono G hs a hW hW0 S (measurable_ind hA) (measurable_ind hA') (abs_ind_le A)
    (abs_ind_le A') (Set.indicator_le_indicator_of_subset h fun _ ↦ zero_le_one) V U

theorem chanceOn_union_le (hs : Continuous s) (hW : Continuous W) (hW0 : ∀ U, 0 < W U)
    (hA : MeasurableSet A) (hA' : MeasurableSet A') :
    chanceOn s a W S (A ∪ A') V U ≤ chanceOn s a W S A V U + chanceOn s a W S A' V U := by
  have h1 : ∀ U : Link4D Nf → G,
      |A.indicator (fun _ ↦ (1 : ℝ)) U + A'.indicator (fun _ ↦ 1) U| ≤ 2 := fun U ↦
    (abs_add_le _ _).trans ((add_le_add (abs_ind_le A U) (abs_ind_le A' U)).trans_eq (by norm_num))
  have h2 : Measurable fun U : Link4D Nf → G ↦
      A.indicator (fun _ ↦ (1 : ℝ)) U + A'.indicator (fun _ ↦ 1) U :=
    (measurable_ind hA).add (measurable_ind hA')
  have h3 := stepSetCondExpectW_mono G hs a hW hW0 S (measurable_ind (hA.union hA')) h2
    (abs_ind_le (A ∪ A')) h1 (ind_union_le A A') V U
  rwa [stepSetCondExpectW_add G hs a hW hW0 S (measurable_ind hA) (measurable_ind hA')
    (abs_ind_le A) (abs_ind_le A') V U] at h3

theorem chanceOn_empty (hs : Continuous s) (hW : Continuous W) (hW0 : ∀ U, 0 < W U) :
    chanceOn s a W S (∅ : Set (Link4D Nf → G)) V U = 0 := by
  rw [chanceOn, Set.indicator_empty]
  exact stepSetCondExpectW_const G hs a hW hW0 S 0 V U

theorem chanceOn_biUnion_le {ι : Type*} (hs : Continuous s) (hW : Continuous W)
    (hW0 : ∀ U, 0 < W U) (P : Finset ι) {E : ι → Set (Link4D Nf → G)}
    (hE : ∀ p ∈ P, MeasurableSet (E p)) :
    chanceOn s a W S (⋃ p ∈ P, E p) V U ≤ ∑ p ∈ P, chanceOn s a W S (E p) V U := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    have h1 : (⋃ p ∈ (∅ : Finset ι), E p) = ∅ := by simp
    rw [h1, chanceOn_empty hs hW hW0, Finset.sum_empty]
  | insert p P hp ih =>
    rw [Finset.sum_insert hp, Finset.set_biUnion_insert]
    refine (chanceOn_union_le hs hW hW0 (hE p (Finset.mem_insert_self p P))
      (P.measurableSet_biUnion fun p' hp' ↦ hE p' (Finset.mem_insert_of_mem hp'))).trans ?_
    exact add_le_add le_rfl (ih fun p' hp' ↦ hE p' (Finset.mem_insert_of_mem hp'))

/-- **(2) `chanceOn_inter_le`.** If the chance of `R` in the links of `B` is at most `q` at every
value of the other links, and the event `E` does not read the links of `B`, then the chance that
both occur is at most `q` times the chance of `E`. -/
theorem chanceOn_inter_le (hs : Continuous s) (hW : Continuous W) (hW0 : ∀ U, 0 < W U)
    (hBS : ∀ e, B e → S e) (hR : MeasurableSet R) (hE : MeasurableSet E)
    (hq : ∀ U, chanceOn s a W B R V U ≤ q)
    (hread : ∀ (u : Subtype B → G) (U : Link4D Nf → G), patchLinks B u U ∈ E ↔ U ∈ E) :
    chanceOn s a W S (R ∩ E) V U ≤ q * chanceOn s a W S E V U := by
  have h1 : ((R ∩ E).indicator fun _ ↦ (1 : ℝ)) = fun U : Link4D Nf → G ↦
      R.indicator (fun _ ↦ (1 : ℝ)) U * E.indicator (fun _ ↦ 1) U := by
    funext U'
    by_cases h2 : U' ∈ R
    · by_cases h3 : U' ∈ E
      · rw [Set.indicator_of_mem (Set.mem_inter h2 h3), Set.indicator_of_mem h2,
          Set.indicator_of_mem h3, one_mul]
      · rw [Set.indicator_of_notMem fun h ↦ h3 h.2, Set.indicator_of_notMem h3, mul_zero]
    · rw [Set.indicator_of_notMem fun h ↦ h2 h.1, Set.indicator_of_notMem h2, zero_mul]
  have h4 : ∀ U' : Link4D Nf → G,
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W B ((R ∩ E).indicator fun _ ↦ 1) V U' =
        E.indicator (fun _ ↦ 1) U' * chanceOn s a W B R V U' := by
    intro U'
    rw [h1]
    refine stepSetCondExpectW_pull_out_off_set G s a W B (R.indicator fun _ ↦ (1 : ℝ))
      (E.indicator fun _ ↦ (1 : ℝ)) V U' fun u ↦ ?_
    by_cases h : U' ∈ E
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hread u U').mpr h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' ↦ h ((hread u U').mp h')]
  have h5 : chanceOn s a W S (R ∩ E) V U = stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S
      (fun U' ↦ E.indicator (fun _ ↦ 1) U' * chanceOn s a W B R V U') V U := by
    rw [chanceOn, ← stepSetCondExpectW_tower G hs a hW hW0 B S hBS (measurable_ind (hR.inter hE))
      (abs_ind_le _) V U]
    exact congrArg (fun f ↦ stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S f V U) (funext h4)
  have h6 : Measurable fun U' : Link4D Nf → G ↦
      E.indicator (fun _ ↦ (1 : ℝ)) U' * chanceOn s a W B R V U' :=
    (measurable_ind hE).mul (measurable_stepSetCondExpectW G hs a hW B (measurable_ind hR) V)
  have h7 : ∀ U' : Link4D Nf → G,
      |E.indicator (fun _ ↦ (1 : ℝ)) U' * chanceOn s a W B R V U'| ≤ 1 := fun U' ↦ by
    rw [abs_mul]
    exact (mul_le_mul (abs_ind_le E U')
      (abs_stepSetCondExpectW_le G hs a hW hW0 B (measurable_ind hR) (abs_ind_le R) V U')
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have h8 : ∀ U' : Link4D Nf → G, |q * E.indicator (fun _ ↦ (1 : ℝ)) U'| ≤ |q| := fun U' ↦ by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg q) (abs_ind_le E U')
  rw [h5, chanceOn, ← stepSetCondExpectW_const_mul G s a W S q _ V U]
  refine stepSetCondExpectW_mono G hs a hW hW0 S h6 ((measurable_ind hE).const_mul q) h7 h8
    (fun U' ↦ ?_) V U
  rw [mul_comm q]
  exact mul_le_mul_of_nonneg_left (hq U') (ind_nonneg E U')

/-- A chance that is at most `q` in the links of `B` at every value of the others is at most `q` in
any larger set of links. -/
theorem chanceOn_le_of_held (hs : Continuous s) (hW : Continuous W) (hW0 : ∀ U, 0 < W U)
    (hBS : ∀ e, B e → S e) (hR : MeasurableSet R) (hq0 : 0 ≤ q)
    (hq : ∀ U, chanceOn s a W B R V U ≤ q) : chanceOn s a W S R V U ≤ q := by
  have h1 := chanceOn_inter_le (U := U) hs hW hW0 hBS hR MeasurableSet.univ hq fun _ _ ↦ Iff.rfl
  rw [Set.inter_univ] at h1
  exact h1.trans (mul_le_of_le_one_right hq0 (chanceOn_le_one hs hW hW0 MeasurableSet.univ))

/-! ### 3. An event with rough places, once the same event without one is rare -/

/-- **(3) `chanceOn_le_of_resampled`.** AN EVENT WITH ROUGH PLACES. Let every place `p` of a finite
set `P` be rough with a chance of at most `q` in the links of its ball `B p`, at EVERY value of all
other links. Let `F` be an event such that, whenever a place `p` is rough in it, an event `E p`
occurs that does not read the links of the ball of `p`. If the part of `F` without a rough place
and the parts of the events `E p` without one have a chance of at most `φ`, the chance of `F` is at
most `φ + N q (φ + N q)`, `N` the number of the places. -/
theorem chanceOn_le_of_resampled {ι : Type*} (hs : Continuous s) (hW : Continuous W)
    (hW0 : ∀ U, 0 < W U) (P : Finset ι) {R E : ι → Set (Link4D Nf → G)} {F : Set (Link4D Nf → G)}
    {B : ι → Link4D Nf → Prop} [∀ p, DecidablePred (B p)] (hq0 : 0 ≤ q)
    (hBS : ∀ p ∈ P, ∀ e, B p e → S e) (hR : ∀ p ∈ P, MeasurableSet (R p))
    (hE : ∀ p ∈ P, MeasurableSet (E p)) (hF : MeasurableSet F)
    (hq : ∀ p ∈ P, ∀ U, chanceOn s a W (B p) (R p) V U ≤ q)
    (hread : ∀ p ∈ P, ∀ (u : Subtype (B p) → G) (U : Link4D Nf → G),
      patchLinks (B p) u U ∈ E p ↔ U ∈ E p)
    (hcover : ∀ p ∈ P, F ∩ R p ⊆ E p)
    (hφF : chanceOn s a W S (F ∩ cleanOn P R) V U ≤ φ)
    (hφE : ∀ p ∈ P, chanceOn s a W S (E p ∩ cleanOn P R) V U ≤ φ) :
    chanceOn s a W S F V U ≤ φ + P.card * q * (φ + P.card * q) := by
  have hclean := measurableSet_cleanOn P hR
  -- the chance of one of the events `E p`
  have h1 : ∀ p ∈ P, chanceOn s a W S (E p) V U ≤ φ + P.card * q := by
    intro p hp
    have hm : ∀ p' ∈ P, MeasurableSet (E p ∩ R p') := fun p' hp' ↦ (hE p hp).inter (hR p' hp')
    refine (chanceOn_mono hs hW hW0 (hE p hp) (((hE p hp).inter hclean).union
      (P.measurableSet_biUnion hm)) (subset_clean_union P R (E p))).trans ?_
    refine (chanceOn_union_le hs hW hW0 ((hE p hp).inter hclean)
      (P.measurableSet_biUnion hm)).trans (add_le_add (hφE p hp) ?_)
    refine (chanceOn_biUnion_le hs hW hW0 P hm).trans ?_
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul P _ q fun p' hp' ↦ ?_
    exact (chanceOn_mono hs hW hW0 (hm p' hp') (hR p' hp') Set.inter_subset_right).trans
      (chanceOn_le_of_held hs hW hW0 (hBS p' hp') (hR p' hp') hq0 (hq p' hp'))
  have hm : ∀ p ∈ P, MeasurableSet (F ∩ R p) := fun p hp ↦ hF.inter (hR p hp)
  refine (chanceOn_mono hs hW hW0 hF ((hF.inter hclean).union (P.measurableSet_biUnion hm))
    (subset_clean_union P R F)).trans ?_
  refine (chanceOn_union_le hs hW hW0 (hF.inter hclean) (P.measurableSet_biUnion hm)).trans
    (add_le_add hφF ?_)
  refine (chanceOn_biUnion_le hs hW hW0 P hm).trans ?_
  rw [mul_assoc, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul P _ _ fun p hp ↦ ?_
  refine (chanceOn_mono hs hW hW0 (hm p hp) ((hR p hp).inter (hE p hp)) fun U hU ↦
    ⟨hU.2, hcover p hp hU⟩).trans ?_
  exact (chanceOn_inter_le hs hW hW0 (hBS p hp) (hR p hp) (hE p hp) (hq p hp) (hread p hp)).trans
    (mul_le_mul_of_nonneg_left (h1 p hp) hq0)

/-! ### 4. The recursion that uses it -/

/-- **(4) `recursion_closes`.** A chance that is at most the noise `ν`, plus the bound of
`chanceOn_le_of_resampled`, plus `N ^ 2 q ^ 2` for two rough places far apart, is at most `2 g` when
`ν + φ ≤ g`, the chance `q` of the deeper level is at most `2 g`, and `10 N ^ 2 g ≤ 1`. -/
theorem recursion_closes {N ν φ q g : ℝ} (hN : 1 ≤ N) (hν : 0 ≤ ν) (hφ : 0 ≤ φ) (hq0 : 0 ≤ q)
    (hq : q ≤ 2 * g) (h : ν + φ ≤ g) (hg : 10 * N ^ 2 * g ≤ 1) :
    ν + (φ + N * q * (φ + N * q)) + N ^ 2 * q ^ 2 ≤ 2 * g := by
  have hg0 : 0 ≤ g := (add_nonneg hν hφ).trans h
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have h1 : N * q ≤ N * (2 * g) := mul_le_mul_of_nonneg_left hq hN0
  have h2 : 0 ≤ N * q := mul_nonneg hN0 hq0
  have h3 : g ≤ N * g := le_mul_of_one_le_left hg0 hN
  have h4 : N * q * (φ + N * q) ≤ N * (2 * g) * (N * g + N * (2 * g)) :=
    mul_le_mul h1 (add_le_add ((by linarith : φ ≤ g).trans h3) h1) (add_nonneg hφ h2)
      (by positivity)
  have h5 : N ^ 2 * q ^ 2 ≤ N * (2 * g) * (N * (2 * g)) := by
    rw [← mul_pow, sq]
    exact mul_le_mul h1 h1 h2 (by positivity)
  have h6 : 10 * N ^ 2 * g * g ≤ 1 * g := mul_le_mul_of_nonneg_right hg hg0
  linarith

end

end Aperanton.CoherentFieldWithOneRoughPlace4D
