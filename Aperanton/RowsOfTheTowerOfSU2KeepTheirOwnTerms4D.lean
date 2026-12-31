/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RowsOfWordsAndLoopsTiedToTheirOwnTermsInTheTarget4D
import Aperanton.EndTheoremOfSU2WithEveryStateProvedOnTheTowerOfScalarLoopRows4D

/-! # THE ROWS OF THE TOWER OF SU(2) KEEP THEIR OWN TERMS

The tower of scalar loop rows (root 2768) has, at a word and at a loop monomial, the list that takes
the monomial away, adds its 384 images under the signed permutations of the axes, and adds the
images of the entries of a free list; the entries of the powers of the lattice Laplacian (roots 2767
and 2769) stand at the end of the free lists. Here the clause `RowsKeepOwnTerm` of the target with
tied rows is proved for these lists, for `SU(2)`.

1. THE MOVES. A loop monomial turned by a signed permutation is the loop monomial at the turned
   link field: `monomial_turn`, for every compact group, every representation and every torus with
   four equal sides.
2. THE CRITERION (`loop_row_kept`): the row of a loop monomial keeps the own term if no sum of
   nonnegative multiples of the entries cancels the sum of the images of the monomial up to a
   constant (`OwnSumNotCancelled`; every entry stands there with the sum of its images).
3. WHERE IT HOLDS, for `SU(2)`. For coefficients of at least 0 (`ownSumNotCancelled_of_nonneg`).
   For entries whose sums of images do not span the own one together with the constants
   (`ownSumNotCancelled_of_independent`, every group). At the loop monomial of a word, for entries
   that are loop monomials of words: those with as many plaquettes in two different directions have
   coefficients of at least 0, the signs of all others are free (`ownSumNotCancelled_of_plaqLoops`);
   so at the families of loops of root 2767, with the entries of any power of the Laplacian
   (`famLoop_ownSumNotCancelled`).
4. THE WORDS (`word_row_kept`): the row of a word keeps the own term if the entries with as many
   plaquettes in two different directions as the word have coefficients of at least 0.
5. THE TOWER (`tower_words_kept`, `tower_loops_kept`): under the conditions `KeepsOwnTerms` on the
   free data, the rows of the words and of the loop monomials keep their own terms at all levels,
   for all coefficients 0 or 1 of the entries of the Laplacian. `keepsOwnTerms_of_subtractions`:
   the conditions hold for the subtraction lists of 3 and 4, of either sign, with one bound for all
   levels. THE ROWS OF THE CENTRED WORDS (`centredRows`, `keepsOwnTerms_centredRows`): the lists
   with which the row of a word is the sum over the turns of the products of the deviations of its
   plaquettes from any numbers `mu`, their mean values for instance (`centred_word_row`), meet the
   conditions for all numbers with one bound. The multiplier of a word of `n` plaquettes is `a⁻⁴ⁿ`
   in this tower, so a word of two plaquettes and more asks such subtractions; at empty lists the
   conditions read the factors alone (`keepsOwnTerms_of_empty`).
6. THE CONTROL (`wired_row_refused`): the wired tower of root 2768 has at the loops of the families
   the row that is zero; the clause refuses it.
-/

set_option autoImplicit false

namespace Aperanton.RowsOfTheTowerOfSU2KeepTheirOwnTerms4D

noncomputable section

open Aperanton
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.ClayMillenniumSpec4D Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.ContinuumO4Restoration4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.TunedTowerWithLoopSubtractions4D
open Aperanton.AlignedRows4D
open Aperanton.FamiliesOfRows4D
open Aperanton.ScalarLoopRows4D
open Aperanton.RowsTiedToTheirOwnTerms4D
open Aperanton.MultiChannelOffDiagExtraction4D
  (centeredSublistMix centeredEmptyConst centeredProduct_eq_combo singlePlaqObs
    plaqWordRadius_mono_sublist)
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D
  (centeredSublistMix_abs_sum_le_two_mul_pow)

/-! ## Section 1. The moves of the words and of the loops -/

section Moves

/-- The unit moves no word. -/
theorem actCellPlaqWord_one (w : DisplacedPlaqMonomial4D) : actCellPlaqWord 1 w = w := by
  unfold actCellPlaqWord
  refine (List.map_congr_left fun it _ ↦ ?_).trans (List.map_id w)
  rcases it with ⟨δ, μ, ν⟩
  simp [actCellPlaqItem]

/-- The unit moves no loop monomial. -/
theorem actCellClosedLoopPoly_one (p : ClosedLoopPoly4D) : actCellClosedLoopPoly 1 p = p := by
  unfold actCellClosedLoopPoly
  refine (List.map_congr_left fun it _ ↦ ?_).trans (List.map_id p)
  rcases it with ⟨δ, steps, im⟩
  simp [actCellLoopItem]

/-- A signed permutation keeps the number of the plaquettes in two different directions. -/
theorem properCount_act (g : SignedPerm4) (w : DisplacedPlaqMonomial4D) :
    properCount (actCellPlaqWord g w) = properCount w := by
  unfold properCount actCellPlaqWord
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun it _ ↦ ?_)
  change (if g.perm⁻¹ it.2.1 = g.perm⁻¹ it.2.2 then 0 else 1) = if it.2.1 = it.2.2 then 0 else 1
  by_cases h : it.2.1 = it.2.2
  · rw [ite_eq_left h, ite_eq_left (congrArg (fun a ↦ g.perm⁻¹ a) h)]
  · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (g.perm⁻¹.injective h')]

/-- An entry of an expanded list of words is the image of an entry of the list. -/
theorem mem_expandPlaq {l : List (ℝ × DisplacedPlaqMonomial4D)} {q : ℝ × DisplacedPlaqMonomial4D}
    (hq : q ∈ expandSignedPermPlaqList l) :
    ∃ r ∈ l, ∃ g : SignedPerm4, q = (r.1, actCellPlaqWord g r.2) := by
  induction l with
  | nil => cases hq
  | cons r rest ih =>
      simp only [expandSignedPermPlaqList, List.mem_append, List.mem_map,
        Finset.mem_toList, Finset.mem_univ, true_and] at hq
      rcases hq with ⟨g, hg⟩ | hrest
      · exact ⟨r, List.mem_cons_self, g, hg.symm⟩
      · obtain ⟨r', hr', g, hq'⟩ := ih hrest
        exact ⟨r', List.mem_cons_of_mem r hr', g, hq'⟩

/-- The images of an entry of a list of loop monomials stand in the expanded list. -/
theorem mem_expandLoop_of_mem {l : List (ℝ × ClosedLoopPoly4D)} {r : ℝ × ClosedLoopPoly4D}
    (hr : r ∈ l) (g : SignedPerm4) :
    (r.1, actCellClosedLoopPoly g r.2) ∈ expandSignedPermLoopList l := by
  induction l with
  | nil => cases hr
  | cons r' rest ih =>
      unfold expandSignedPermLoopList
      rcases List.mem_cons.mp hr with h | h
      · rw [h]
        exact List.mem_append_left _
          (List.mem_map.mpr ⟨g, Finset.mem_toList.mpr (Finset.mem_univ g), rfl⟩)
      · exact List.mem_append_right _ (ih h)

/-- The sum over the list of the images. -/
theorem sum_map_images {α : Type*} (φ : SignedPerm4 → α) (F : α → ℝ) :
    (((Finset.univ : Finset SignedPerm4).toList.map φ).map F).sum = ∑ g, F (φ g) := by
  rw [List.map_map]
  exact Finset.sum_map_toList _ _

/-- The sum over an expanded list of words. -/
theorem sum_map_expandPlaq (F : ℝ × DisplacedPlaqMonomial4D → ℝ)
    (l : List (ℝ × DisplacedPlaqMonomial4D)) :
    ((expandSignedPermPlaqList l).map F).sum =
      (l.map fun r ↦ ∑ g : SignedPerm4, F (r.1, actCellPlaqWord g r.2)).sum := by
  induction l with
  | nil => rfl
  | cons r rest ih =>
      rw [expandSignedPermPlaqList, List.map_append, List.sum_append, ih, sum_map_images,
        List.map_cons, List.sum_cons]

/-- The sum over an expanded list of loop monomials. -/
theorem sum_map_expandLoop (F : ℝ × ClosedLoopPoly4D → ℝ) (l : List (ℝ × ClosedLoopPoly4D)) :
    ((expandSignedPermLoopList l).map F).sum =
      (l.map fun r ↦ ∑ g : SignedPerm4, F (r.1, actCellClosedLoopPoly g r.2)).sum := by
  induction l with
  | nil => rfl
  | cons r rest ih =>
      rw [expandSignedPermLoopList, List.map_append, List.sum_append, ih, sum_map_images,
        List.map_cons, List.sum_cons]

/-- The linear part respects the sign. -/
theorem turn_neg (g : SignedPerm4) (δ : Fin 4 → ℤ) : turn g (-δ) = -turn g δ := by
  funext α
  simp only [turn, Pi.neg_apply]
  split_ifs <;> rfl

/-- The linear part has no kernel. -/
theorem turn_eq_zero_iff (g : SignedPerm4) (δ : Fin 4 → ℤ) : turn g δ = 0 ↔ δ = 0 := by
  constructor
  · intro h
    funext β
    have h2 : g.perm (g.perm⁻¹ β) = β := g.perm.apply_symm_apply β
    have h1 : (if g.neg (g.perm⁻¹ β) then -δ (g.perm (g.perm⁻¹ β))
        else δ (g.perm (g.perm⁻¹ β))) = 0 := congrFun h (g.perm⁻¹ β)
    rw [h2] at h1
    change δ β = 0
    cases hn : g.neg (g.perm⁻¹ β)
    · rw [hn] at h1
      exact h1
    · rw [hn] at h1
      exact neg_eq_zero.mp h1
  · rintro rfl
    exact turn_zero g

/-- A step turned by a signed permutation. -/
def turnStep (g : SignedPerm4) (st : Fin 4 × Bool) : Fin 4 × Bool :=
  (g.perm⁻¹ st.1, st.2.xor (g.neg (g.perm⁻¹ st.1)))

/-- The displacement of a turned walk. -/
theorem netLoopDisp_turn (g : SignedPerm4) (A : List (Fin 4 × Bool)) :
    netLoopDisp4D (A.map (turnStep g)) = turn g (netLoopDisp4D A) := by
  induction A with
  | nil => exact (turn_zero g).symm
  | cons st rest ih =>
      rcases st with ⟨μ, b⟩
      have h1 : (if b.xor (g.neg (g.perm⁻¹ μ)) then (Pi.single (g.perm⁻¹ μ) 1 : Fin 4 → ℤ)
          else -(Pi.single (g.perm⁻¹ μ) 1 : Fin 4 → ℤ)) =
          turn g (if b then (Pi.single μ 1 : Fin 4 → ℤ) else -(Pi.single μ 1 : Fin 4 → ℤ)) := by
        cases b <;> cases hn : g.neg (g.perm⁻¹ μ) <;>
          simp only [turn_neg, turn_single, hn, Bool.false_xor, Bool.true_xor, Bool.not_true,
            Bool.not_false, Bool.false_eq_true, ↓reduceIte, neg_neg]
      change (if b.xor (g.neg (g.perm⁻¹ μ)) then (Pi.single (g.perm⁻¹ μ) 1 : Fin 4 → ℤ)
          else -(Pi.single (g.perm⁻¹ μ) 1 : Fin 4 → ℤ)) + netLoopDisp4D (rest.map (turnStep g)) =
        turn g ((if b then (Pi.single μ 1 : Fin 4 → ℤ) else -(Pi.single μ 1 : Fin 4 → ℤ)) +
          netLoopDisp4D rest)
      rw [h1, ih, turn_add]

/-- The inverse of a link element is the element of the step back. -/
theorem stepLinkElem_flip {N : Fin 4 → ℕ} {G : Type*} [Group G] (U : Link4D N → G) (z : Site4D N)
    (st : Fin 4 × Bool) :
    (stepLinkElem4D U (stepSite4D z st) (st.1, !st.2))⁻¹ = stepLinkElem4D U z st := by
  rcases st with ⟨μ, _ | _⟩ <;> simp [stepLinkElem4D, stepSite4D]

variable {n : ℕ} {G : Type*} [Group G]

/-- The site that a signed permutation of the cell at `x` makes from the site `y`. -/
def turnSite (g : SignedPerm4) (x y : Site4D (fun _ ↦ n)) : Site4D (fun _ ↦ n) :=
  fun α ↦ ((x α : ZMod n) +
    (if g.neg α then (1 : ZMod n) - (y (g.perm α) : ZMod n) else (y (g.perm α) : ZMod n)) : ZMod n)

/-- A step of the site is the turned step of the turned site. -/
theorem turnSite_step (g : SignedPerm4) (x y : Site4D (fun _ ↦ n)) (st : Fin 4 × Bool) :
    turnSite g x (stepSite4D y st) = stepSite4D (turnSite g x y) (turnStep g st) := by
  rcases st with ⟨μ, b⟩
  have hc : ∀ α : Fin 4, g.perm α = μ ↔ α = g.perm⁻¹ μ := fun α ↦ by
    rw [Equiv.Perm.eq_inv_iff_eq]
  have hy : ∀ (z : Site4D (fun _ ↦ n)) (ν β : Fin 4) (c : Bool),
      (stepSite4D z (ν, c) β : ZMod n) =
        (z β : ZMod n) + (if c then (1 : ZMod n) else -1) * (if β = ν then 1 else 0) := by
    intro z ν β c
    by_cases h : β = ν
    · subst h
      cases c <;> simp [stepSite4D, sub_eq_add_neg]
    · cases c <;> simp [stepSite4D, h, sub_eq_add_neg]
  funext α
  have h1 : (turnSite g x (stepSite4D y (μ, b)) α : ZMod n) = (x α : ZMod n) +
      (if g.neg α then (1 : ZMod n) - (stepSite4D y (μ, b) (g.perm α) : ZMod n)
        else (stepSite4D y (μ, b) (g.perm α) : ZMod n)) := rfl
  have h2 : (stepSite4D (turnSite g x y) (turnStep g (μ, b)) α : ZMod n) =
      ((x α : ZMod n) + (if g.neg α then (1 : ZMod n) - (y (g.perm α) : ZMod n)
        else (y (g.perm α) : ZMod n))) +
        (if b.xor (g.neg (g.perm⁻¹ μ)) then (1 : ZMod n) else -1) *
          (if α = g.perm⁻¹ μ then 1 else 0) := hy (turnSite g x y) (g.perm⁻¹ μ) α _
  refine h1.trans (Eq.trans ?_ h2.symm)
  rw [hy y μ (g.perm α) b]
  by_cases h : α = g.perm⁻¹ μ
  · rw [ite_eq_left ((hc α).2 h), ite_eq_left h, ← h]
    cases b <;> cases hn : g.neg α <;>
      simp only [Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte, mul_one] <;> ring
  · rw [ite_eq_right fun h' ↦ h ((hc α).1 h'), ite_eq_right h, mul_zero, mul_zero, add_zero,
      add_zero]

/-- The link field turned by a signed permutation of the cell at `x`. -/
def turnLinks (g : SignedPerm4) (x : Site4D (fun _ ↦ n)) (U : Link4D (fun _ ↦ n) → G) :
    Link4D (fun _ ↦ n) → G :=
  fun e ↦ stepLinkElem4D U (turnSite g x e.1) (turnStep g (e.2, true))

/-- The element of a step of the turned field is the element of the turned step. -/
theorem stepLinkElem_turn (g : SignedPerm4) (x : Site4D (fun _ ↦ n)) (U : Link4D (fun _ ↦ n) → G)
    (y : Site4D (fun _ ↦ n)) (st : Fin 4 × Bool) :
    stepLinkElem4D (turnLinks g x U) y st =
      stepLinkElem4D U (turnSite g x y) (turnStep g st) := by
  rcases st with ⟨μ, _ | _⟩
  · have h1 : turnStep g (μ, true) =
        ((turnStep g (μ, false)).1, !(turnStep g (μ, false)).2) := by
      simp [turnStep]
    have h2 : stepLinkElem4D (turnLinks g x U) y (μ, false) =
        (stepLinkElem4D U (turnSite g x (stepSite4D y (μ, false))) (turnStep g (μ, true)))⁻¹ := rfl
    rw [h2, turnSite_step, h1]
    exact stepLinkElem_flip U (turnSite g x y) (turnStep g (μ, false))
  · rfl

/-- **THE HOLONOMY OF A WALK IN THE TURNED FIELD** is the holonomy of the turned walk. -/
theorem pathHolonomy_turn (g : SignedPerm4) (x : Site4D (fun _ ↦ n))
    (U : Link4D (fun _ ↦ n) → G) (A : List (Fin 4 × Bool)) :
    ∀ y : Site4D (fun _ ↦ n), pathHolonomy4D (turnLinks g x U) y A =
      pathHolonomy4D U (turnSite g x y) (A.map (turnStep g)) := by
  induction A with
  | nil => exact fun _ ↦ rfl
  | cons st rest ih =>
      intro y
      change stepLinkElem4D (turnLinks g x U) y st *
          pathHolonomy4D (turnLinks g x U) (stepSite4D y st) rest =
        stepLinkElem4D U (turnSite g x y) (turnStep g st) *
          pathHolonomy4D U (stepSite4D (turnSite g x y) (turnStep g st)) (rest.map (turnStep g))
      rw [stepLinkElem_turn, ih, turnSite_step]

variable [TopologicalSpace G] {d : ℕ}

/-- The trace of a loop in the turned field is the trace of the turned loop. -/
theorem trace_turn (R : ContUnitaryRep G d) (g : SignedPerm4) (x : Site4D (fun _ ↦ n))
    (U : Link4D (fun _ ↦ n) → G) (δ : Fin 4 → ℤ) (A : List (Fin 4 × Bool)) (im : Bool) :
    closedLoopTraceObs R δ A im (0 : Site4D (fun _ ↦ n)) (turnLinks g x U) =
      closedLoopTraceObs R (actCellLoopItem g (δ, A, im)).1 (actCellLoopItem g (δ, A, im)).2.1 im
        x U := by
  have hs : turnSite g x ((0 : Site4D (fun _ ↦ n)) + idxSite (fun _ ↦ n) δ) =
      x + idxSite (fun _ ↦ n) (actCellLoopItem g (δ, A, im)).1 := by
    funext α
    change (x α : ZMod n) + (if g.neg α then (1 : ZMod n) - ((0 : ZMod n) +
        ((δ (g.perm α) : ℤ) : ZMod n)) else (0 : ZMod n) + ((δ (g.perm α) : ℤ) : ZMod n)) =
      (x α : ZMod n) + (((if g.neg α then 1 - δ (g.perm α) else δ (g.perm α) : ℤ)) : ZMod n)
    cases g.neg α <;> simp
  have hA : (actCellLoopItem g (δ, A, im)).2.1 = A.map (turnStep g) := rfl
  unfold closedLoopTraceObs
  rw [hA, netLoopDisp_turn]
  by_cases h : netLoopDisp4D A = 0
  · rw [ite_eq_left h, ite_eq_left ((turn_eq_zero_iff g _).2 h), pathHolonomy_turn, hs]
  · rw [ite_eq_right h, ite_eq_right fun h' ↦ h ((turn_eq_zero_iff g _).1 h')]

/-- **A LOOP MONOMIAL AT THE TURNED FIELD IS THE TURNED LOOP MONOMIAL.** -/
theorem monomial_turn (R : ContUnitaryRep G d) (g : SignedPerm4) (x : Site4D (fun _ ↦ n))
    (U : Link4D (fun _ ↦ n) → G) (p : ClosedLoopPoly4D) :
    closedLoopMonomial R p (0 : Site4D (fun _ ↦ n)) (turnLinks g x U) =
      closedLoopMonomial R (actCellClosedLoopPoly g p) x U := by
  unfold closedLoopMonomial actCellClosedLoopPoly
  rw [List.map_map]
  exact congrArg List.prod
    (List.map_congr_left fun it _ ↦ trace_turn R g x U it.1 it.2.1 it.2.2)

/-- The point that a signed permutation makes from a site and a link field. -/
def turnPoint (h : SignedPerm4) (y : Site4D (cube4 n) × (Link4D (cube4 n) → G)) :
    Site4D (cube4 n) × (Link4D (cube4 n) → G) :=
  (0, turnLinks (n := n) h y.1 y.2)

/-- A loop monomial at the turned point is the turned loop monomial. -/
theorem loopFn_turnPoint (R : ContUnitaryRep G d) (h : SignedPerm4) (p : ClosedLoopPoly4D)
    (y : Site4D (cube4 n) × (Link4D (cube4 n) → G)) :
    loopFn R (cube4 n) p (turnPoint h y) = loopFn R (cube4 n) (actCellClosedLoopPoly h p) y :=
  monomial_turn (n := n) R h y.1 y.2 p

/-- **THE SUM OF THE IMAGES OF A LOOP MONOMIAL** under the 384 signed permutations. -/
def loopOrbit (R : ContUnitaryRep G d) (n : ℕ) (p : ClosedLoopPoly4D)
    (y : Site4D (cube4 n) × (Link4D (cube4 n) → G)) : ℝ :=
  ∑ g : SignedPerm4, loopFn R (cube4 n) (actCellClosedLoopPoly g p) y

/-- The images of an image are the images. -/
theorem loopOrbit_act (R : ContUnitaryRep G d) (n : ℕ) (g : SignedPerm4) (p : ClosedLoopPoly4D)
    (y : Site4D (cube4 n) × (Link4D (cube4 n) → G)) :
    loopOrbit R n (actCellClosedLoopPoly g p) y = loopOrbit R n p y := by
  unfold loopOrbit
  simp only [← actCellClosedLoopPoly_mul_ls]
  exact Equiv.sum_comp (Equiv.mulRight g)
    (fun h ↦ loopFn R (cube4 n) (actCellClosedLoopPoly h p) y)

/-- The sum of a loop monomial over the turned points is the sum of its images. -/
theorem sum_loopFn_turnPoint (R : ContUnitaryRep G d) (p : ClosedLoopPoly4D)
    (y : Site4D (cube4 n) × (Link4D (cube4 n) → G)) :
    ∑ h : SignedPerm4, loopFn R (cube4 n) p (turnPoint h y) = loopOrbit R n p y :=
  Finset.sum_congr rfl fun h _ ↦ loopFn_turnPoint R h p y

end Moves

/-! ## Section 2. The criterion for the rows of the loop monomials -/

section Criterion

/-- The sums of nonnegative multiples of the functions in `E`. -/
inductive SumOfMultiples {X : Type*} (E : Set (X → ℝ)) : (X → ℝ) → Prop
  | zero : SumOfMultiples E fun _ ↦ 0
  | add {f w : X → ℝ} {b : ℝ} (hb : 0 ≤ b) (hf : f ∈ E) (hw : SumOfMultiples E w) :
      SumOfMultiples E fun y ↦ b * f y + w y

variable {X : Type*} {E : Set (X → ℝ)} {w : X → ℝ}

/-- A list of nonnegative multiples adds up to a sum of nonnegative multiples. -/
theorem SumOfMultiples.of_list {α : Type*} (b : α → ℝ) (f : α → X → ℝ) (l : List α)
    (hb : ∀ r ∈ l, 0 ≤ b r) (hf : ∀ r ∈ l, f r ∈ E) :
    SumOfMultiples E fun y ↦ (l.map fun r ↦ b r * f r y).sum := by
  induction l with
  | nil => exact SumOfMultiples.zero
  | cons r l ih =>
      have h1 := SumOfMultiples.add (hb r List.mem_cons_self) (hf r List.mem_cons_self)
        (ih (fun s hs ↦ hb s (List.mem_cons_of_mem _ hs))
          fun s hs ↦ hf s (List.mem_cons_of_mem _ hs))
      have h2 : (fun y ↦ ((r :: l).map fun r ↦ b r * f r y).sum) =
          fun y ↦ b r * f r y + (l.map fun r ↦ b r * f r y).sum := by
        funext y
        rw [List.map_cons, List.sum_cons]
      rw [h2]
      exact h1

/-- Sums over functions that are nonnegative multiples of functions in `E'`. -/
theorem SumOfMultiples.mono {E' : Set (X → ℝ)} (hw : SumOfMultiples E w)
    (h : ∀ f ∈ E, ∃ c : ℝ, 0 ≤ c ∧ ∃ f' ∈ E', ∀ y, f y = c * f' y) : SumOfMultiples E' w := by
  induction hw with
  | zero => exact SumOfMultiples.zero
  | @add f w b hb hf _ ih =>
      obtain ⟨c, hc, f', hf', he⟩ := h f hf
      have h1 : (fun y ↦ b * f y + w y) = fun y ↦ b * c * f' y + w y := by
        funext y
        rw [he y, mul_assoc]
      rw [h1]
      exact SumOfMultiples.add (mul_nonneg hb hc) hf' ih

/-- What every function of `E` has at two points, the sums have. -/
theorem SumOfMultiples.le_of_le (hw : SumOfMultiples E w) {y z : X}
    (h : ∀ f ∈ E, f y ≤ f z) : w y ≤ w z := by
  induction hw with
  | zero => exact le_rfl
  | @add f w b hb hf _ ih => exact add_le_add (mul_le_mul_of_nonneg_left (h f hf) hb) ih

/-- A linear space that holds `E` holds the sums. -/
theorem SumOfMultiples.mem (hw : SumOfMultiples E w) (W : Submodule ℝ (X → ℝ))
    (h : ∀ f ∈ E, f ∈ W) : w ∈ W := by
  induction hw with
  | zero => exact W.zero_mem
  | @add f w b _ hf _ ih => exact W.add_mem (W.smul_mem b (h f hf)) ih

/-- Where every function of `E` is a polynomial in one number whose coefficient of the order `N` is
at least 0, so is every sum. -/
theorem SumOfMultiples.exists_poly (hw : SumOfMultiples E w) {I : Type*} (y : I → X) (τ : I → ℝ)
    (N : ℕ) (h : ∀ f ∈ E, ∃ Q : Polynomial ℝ, (∀ i, f (y i) = Q.eval (τ i)) ∧ 0 ≤ Q.coeff N) :
    ∃ Q : Polynomial ℝ, (∀ i, w (y i) = Q.eval (τ i)) ∧ 0 ≤ Q.coeff N := by
  induction hw with
  | zero => exact ⟨0, fun i ↦ Polynomial.eval_zero.symm, (Polynomial.coeff_zero N).ge⟩
  | @add f w b hb hf _ ih =>
      obtain ⟨Q, hQ, hQN⟩ := h f hf
      obtain ⟨Q', hQ', hQN'⟩ := ih
      refine ⟨Polynomial.C b * Q + Q', fun i ↦ ?_, ?_⟩
      · change b * f (y i) + w (y i) = _
        rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hQ i, hQ' i]
      · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul]
        exact add_nonneg (mul_nonneg hb hQN) hQN'

variable {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}

/-- The entries of a list as functions: every entry with its coefficient and the sum of its
images. -/
def entryFns (R : ContUnitaryRep G d) (n : ℕ) (S : List (ℝ × ClosedLoopPoly4D)) :
    Set (Site4D (cube4 n) × (Link4D (cube4 n) → G) → ℝ) :=
  {f | ∃ r ∈ S, f = fun y ↦ r.1 * loopOrbit R n r.2 y}

/-- **THE OWN SUM IS NOT CANCELLED**: no sum of nonnegative multiples of the entries of `S` cancels
the sum of the images of `p` up to a constant. -/
def OwnSumNotCancelled (R : ContUnitaryRep G d) (n : ℕ) (p : ClosedLoopPoly4D)
    (S : List (ℝ × ClosedLoopPoly4D)) : Prop :=
  ∀ w, SumOfMultiples (entryFns R n S) w → ∀ k : ℝ, ¬ ∀ y, loopOrbit R n p y + w y = k

private lemma finsetSum_listSum {Γ α : Type*} [Fintype Γ] (l : List α) (f : α → Γ → ℝ) :
    ∑ h, (l.map fun q ↦ f q h).sum = (l.map fun q ↦ ∑ h, f q h).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- The shares of the images of one entry, summed over the turned points. -/
private lemma sum_shares (R : ContUnitaryRep G d) {n : ℕ} (t : ℝ × ClosedLoopPoly4D → ℝ) (c : ℝ)
    (v : ClosedLoopPoly4D) (y : Site4D (cube4 n) × (Link4D (cube4 n) → G)) :
    ∑ h : SignedPerm4, ∑ g : SignedPerm4, t (c, actCellClosedLoopPoly g v) *
        (c * loopFn R (cube4 n) (actCellClosedLoopPoly g v) (turnPoint h y)) =
      (∑ g : SignedPerm4, t (c, actCellClosedLoopPoly g v)) * (c * loopOrbit R n v y) := by
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_loopFn_turnPoint, loopOrbit_act]

/-- **THE ROW OF A LOOP MONOMIAL KEEPS ITS OWN TERM** if no sum of nonnegative multiples of the
entries cancels the own sum up to a constant. The list takes the monomial away, adds its 384 images,
and adds the images of the entries of `S`. -/
theorem loop_row_kept (R : ContUnitaryRep G d) {n : ℕ} {p : ClosedLoopPoly4D}
    {S : List (ℝ × ClosedLoopPoly4D)} (hS : OwnSumNotCancelled R n p S) :
    OwnTermKept (loopFn R (cube4 n)) p (genericLoopMix p ++ expandSignedPermLoopList S) := by
  intro t ht htm lam k hsum _
  by_contra hneg
  rw [not_le] at hneg
  have himg : ∀ g : SignedPerm4,
      ((1 : ℝ), actCellClosedLoopPoly g p) ∈ genericLoopMix p ++ expandSignedPermLoopList S :=
    fun g ↦ List.mem_append_left _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨g, Finset.mem_toList.mpr (Finset.mem_univ g), rfl⟩))
  have hexp : ∀ r ∈ S, ∀ g : SignedPerm4,
      (r.1, actCellClosedLoopPoly g r.2) ∈ genericLoopMix p ++ expandSignedPermLoopList S :=
    fun r hr g ↦ List.mem_append_right _ (mem_expandLoop_of_mem hr g)
  have hself : ∀ x, loopFn R (cube4 n) p x = 1 * loopFn R (cube4 n) p x + 0 := fun x ↦ by
    rw [one_mul, add_zero]
  have hown : t (-1, p) = 1 :=
    htm (-1, p) (List.mem_append_left _ List.mem_cons_self) 1 0 one_ne_zero hself
  have hunit : t (1, actCellClosedLoopPoly 1 p) = 1 :=
    htm _ (himg 1) 1 0 one_ne_zero fun x ↦ by
      change loopFn R (cube4 n) (actCellClosedLoopPoly 1 p) x = _
      rw [actCellClosedLoopPoly_one]
      exact hself x
  -- the row at one point
  have hE1 : ∀ y, 1 * (-1 * loopFn R (cube4 n) p y) +
      (∑ g : SignedPerm4, t (1, actCellClosedLoopPoly g p) *
          (1 * loopFn R (cube4 n) (actCellClosedLoopPoly g p) y) +
        (S.map fun r ↦ ∑ g : SignedPerm4, t (r.1, actCellClosedLoopPoly g r.2) *
          (r.1 * loopFn R (cube4 n) (actCellClosedLoopPoly g r.2) y)).sum) =
      lam * loopFn R (cube4 n) p y + k := by
    intro y
    have hx := hsum y
    unfold genericLoopMix at hx
    rw [List.cons_append, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
      sum_map_images, sum_map_expandLoop, hown] at hx
    exact hx
  -- the row summed over the turned points
  have hE2 : ∀ y, (∑ g : SignedPerm4, t (1, actCellClosedLoopPoly g p) - (lam + 1)) *
      loopOrbit R n p y + (S.map fun r ↦ (∑ g : SignedPerm4,
        t (r.1, actCellClosedLoopPoly g r.2)) * (r.1 * loopOrbit R n r.2 y)).sum =
      (Fintype.card SignedPerm4 : ℝ) * k := by
    intro y
    have h0 := Finset.sum_congr rfl
      fun (h : SignedPerm4) (_ : h ∈ Finset.univ) ↦ hE1 (turnPoint h y)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_shares R t 1 p y, finsetSum_listSum,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_loopFn_turnPoint, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h0
    have h1 : (S.map fun r ↦ ∑ h : SignedPerm4, ∑ g : SignedPerm4,
        t (r.1, actCellClosedLoopPoly g r.2) *
          (r.1 * loopFn R (cube4 n) (actCellClosedLoopPoly g r.2) (turnPoint h y))) =
        S.map fun r ↦ (∑ g : SignedPerm4, t (r.1, actCellClosedLoopPoly g r.2)) *
          (r.1 * loopOrbit R n r.2 y) :=
      List.map_congr_left fun r _ ↦ sum_shares R t r.1 r.2 y
    rw [h1] at h0
    linear_combination h0
  have hA : 1 ≤ ∑ g : SignedPerm4, t (1, actCellClosedLoopPoly g p) :=
    hunit.ge.trans (Finset.single_le_sum
      (f := fun g : SignedPerm4 ↦ t (1, actCellClosedLoopPoly g p))
      (fun g _ ↦ (ht _ (himg g)).1) (Finset.mem_univ 1))
  have ha : 0 < ∑ g : SignedPerm4, t (1, actCellClosedLoopPoly g p) - (lam + 1) := by linarith
  have h2 : ∀ y, (S.map fun r ↦ (∑ g : SignedPerm4, t (r.1, actCellClosedLoopPoly g r.2)) /
      (∑ g : SignedPerm4, t (1, actCellClosedLoopPoly g p) - (lam + 1)) *
        (r.1 * loopOrbit R n r.2 y)).sum =
      (S.map fun r ↦ (∑ g : SignedPerm4, t (r.1, actCellClosedLoopPoly g r.2)) *
        (r.1 * loopOrbit R n r.2 y)).sum /
        (∑ g : SignedPerm4, t (1, actCellClosedLoopPoly g p) - (lam + 1)) := by
    intro y
    rw [div_eq_mul_inv, ← List.sum_map_mul_right]
    exact congrArg List.sum (List.map_congr_left fun r _ ↦ by ring)
  have hkey : ∀ y, loopOrbit R n p y +
      (S.map fun r ↦ (∑ g : SignedPerm4, t (r.1, actCellClosedLoopPoly g r.2)) /
        (∑ g : SignedPerm4, t (1, actCellClosedLoopPoly g p) - (lam + 1)) *
          (r.1 * loopOrbit R n r.2 y)).sum =
      (Fintype.card SignedPerm4 : ℝ) * k /
        (∑ g : SignedPerm4, t (1, actCellClosedLoopPoly g p) - (lam + 1)) := by
    intro y
    rw [h2 y, eq_div_iff ha.ne', add_mul, div_mul_cancel₀ _ ha.ne', ← hE2 y]
    ring
  exact hS _ (SumOfMultiples.of_list
    (fun r ↦ (∑ g : SignedPerm4, t (r.1, actCellClosedLoopPoly g r.2)) /
      (∑ g : SignedPerm4, t (1, actCellClosedLoopPoly g p) - (lam + 1)))
    (fun r y ↦ r.1 * loopOrbit R n r.2 y) S
    (fun r hr ↦ div_nonneg (Finset.sum_nonneg fun g _ ↦ (ht _ (hexp r hr g)).1) ha.le)
    fun r hr ↦ ⟨r, hr, rfl⟩) _ hkey

/-- **WHERE THE OWN SUM IS NOT CANCELLED: INDEPENDENCE.** The own sum is not in the span of the
constants and of the sums of the images of the entries. The signs of the entries are free. -/
theorem ownSumNotCancelled_of_independent (R : ContUnitaryRep G d) {n : ℕ} {p : ClosedLoopPoly4D}
    {S : List (ℝ × ClosedLoopPoly4D)}
    (h : loopOrbit R n p ∉ Submodule.span ℝ
      (insert (fun _ ↦ (1 : ℝ)) {f | ∃ r ∈ S, f = loopOrbit R n r.2})) :
    OwnSumNotCancelled R n p S := by
  intro w hw k hk
  refine h ?_
  have hwW := hw.mem (Submodule.span ℝ
      (insert (fun _ ↦ (1 : ℝ)) {f | ∃ r ∈ S, f = loopOrbit R n r.2})) fun f hf ↦ by
    obtain ⟨r, hr, rfl⟩ := hf
    exact Submodule.smul_mem _ r.1
      (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨r, hr, rfl⟩))
  have h1 : loopOrbit R n p = k • (fun _ ↦ (1 : ℝ)) - w := by
    funext y
    change loopOrbit R n p y = k * 1 - w y
    linarith [hk y]
  rw [h1]
  exact Submodule.sub_mem _
    (Submodule.smul_mem _ k (Submodule.subset_span (Set.mem_insert _ _))) hwW

/-- The condition for a list whose entries are nonnegative multiples of the entries of another. -/
theorem OwnSumNotCancelled.mono {R : ContUnitaryRep G d} {n : ℕ} {p : ClosedLoopPoly4D}
    {S S' : List (ℝ × ClosedLoopPoly4D)} (h : OwnSumNotCancelled R n p S')
    (hS : ∀ r ∈ S, ∃ c : ℝ, 0 ≤ c ∧ ∃ r' ∈ S', r.2 = r'.2 ∧ r.1 = c * r'.1) :
    OwnSumNotCancelled R n p S := by
  intro w hw
  refine h w (hw.mono fun f hf ↦ ?_)
  obtain ⟨r, hr, rfl⟩ := hf
  obtain ⟨c, hc, r', hr', h2, h1⟩ := hS r hr
  refine ⟨c, hc, fun y ↦ r'.1 * loopOrbit R n r'.2 y, ⟨r', hr', rfl⟩, fun y ↦ ?_⟩
  change r.1 * loopOrbit R n r.2 y = c * (r'.1 * loopOrbit R n r'.2 y)
  rw [h2, h1, mul_assoc]

end Criterion

/-! ## Section 3. Where the own sum is not cancelled, for `SU(2)` -/

section SU2

variable {n : ℕ}

local notation "χ" => charPlaq SU2Group su2FundRep

/-- The trace of an element of `SU(2)` is real. -/
theorem char_im_eq_zero (u : SU2Group) : (su2FundRep.char u).im = 0 := by
  obtain ⟨a, b, h, rfl⟩ : ∃ a b h, u = su2OfPair a b h := ⟨_, _, _, su2_eq_su2OfPair u⟩
  change ((!![a, -star b; b, star a] : Matrix (Fin 2) (Fin 2) ℂ).trace).im = 0
  rw [Matrix.trace_fin_two_of, Complex.add_im, Complex.star_def, Complex.conj_im]
  ring

/-- The holonomies of the field that is the unit at every link. -/
theorem pathHolonomy_one {N : Fin 4 → ℕ} {G : Type*} [Group G] (A : List (Fin 4 × Bool)) :
    ∀ y : Site4D N, pathHolonomy4D (fun _ : Link4D N ↦ (1 : G)) y A = 1 := by
  induction A with
  | nil => exact fun _ ↦ rfl
  | cons st rest ih =>
      intro y
      have h1 : stepLinkElem4D (fun _ : Link4D N ↦ (1 : G)) y st = 1 := by
        rcases st with ⟨μ, _ | _⟩ <;> simp [stepLinkElem4D]
      change stepLinkElem4D (fun _ : Link4D N ↦ (1 : G)) y st *
        pathHolonomy4D (fun _ : Link4D N ↦ (1 : G)) (stepSite4D y st) rest = 1
      rw [h1, ih, mul_one]

/-- Every trace of a loop of `SU(2)` is largest at the unit field. -/
theorem abs_trace_le (N : Fin 4 → ℕ) (δ : Fin 4 → ℤ) (A : List (Fin 4 × Bool)) (im : Bool)
    (x x' : Site4D N) (U : Link4D N → SU2Group) :
    |closedLoopTraceObs su2FundRep δ A im x U| ≤
      closedLoopTraceObs su2FundRep δ A im x' fun _ ↦ 1 := by
  unfold closedLoopTraceObs
  by_cases h : netLoopDisp4D A = 0
  · rw [ite_eq_left h, ite_eq_left h, pathHolonomy_one]
    cases im
    · have h1 : |charPlaq SU2Group su2FundRep (pathHolonomy4D U (x + idxSite N δ) A)| ≤
          charPlaq SU2Group su2FundRep 1 := by
        rw [char_one]
        exact (abs_charPlaq_le_dim SU2Group su2FundRep _).trans_eq (by norm_num)
      exact h1
    · have h1 : |(su2FundRep.char (pathHolonomy4D U (x + idxSite N δ) A)).im| ≤
          (su2FundRep.char 1).im := by
        rw [char_im_eq_zero, char_im_eq_zero, abs_zero]
      exact h1
  · rw [ite_eq_right h, ite_eq_right h, abs_zero]

private lemma abs_prod_le_prod {α : Type*} (f g : α → ℝ) (l : List α) (h : ∀ a, |f a| ≤ g a) :
    |(l.map f).prod| ≤ (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, abs_mul]
      exact mul_le_mul (h a) ih (abs_nonneg _) ((abs_nonneg _).trans (h a))

/-- **EVERY LOOP MONOMIAL OF `SU(2)` IS LARGEST AT THE UNIT FIELD.** -/
theorem loopFn_le_unit (N : Fin 4 → ℕ) (v : ClosedLoopPoly4D)
    (y : Site4D N × (Link4D N → SU2Group)) :
    loopFn su2FundRep N v y ≤ loopFn su2FundRep N v (0, fun _ ↦ 1) :=
  (le_abs_self _).trans (abs_prod_le_prod _ _ v fun it ↦
    abs_trace_le N it.1 it.2.1 it.2.2 y.1 0 y.2)

/-- **WHERE THE OWN SUM IS NOT CANCELLED: COEFFICIENTS OF AT LEAST 0**, at every loop monomial of
`SU(2)` that is not constant. -/
theorem ownSumNotCancelled_of_nonneg {p : ClosedLoopPoly4D} {S : List (ℝ × ClosedLoopPoly4D)}
    (hne : ∃ y z, loopFn su2FundRep (cube4 n) p y ≠ loopFn su2FundRep (cube4 n) p z)
    (hS : ∀ r ∈ S, 0 ≤ r.1) : OwnSumNotCancelled su2FundRep n p S := by
  intro w hw k hk
  have horb : ∀ (v : ClosedLoopPoly4D) (y : Site4D (cube4 n) × (Link4D (cube4 n) → SU2Group)),
      loopOrbit su2FundRep n v y ≤ loopOrbit su2FundRep n v (0, fun _ ↦ 1) :=
    fun v y ↦ Finset.sum_le_sum fun g _ ↦ loopFn_le_unit _ _ y
  have hunit : ∀ y, loopFn su2FundRep (cube4 n) p y =
      loopFn su2FundRep (cube4 n) p (0, fun _ ↦ 1) := by
    intro y
    have h1 : w y ≤ w (0, fun _ ↦ 1) := hw.le_of_le fun f hf ↦ by
      obtain ⟨r, hr, rfl⟩ := hf
      exact mul_le_mul_of_nonneg_left (horb r.2 y) (hS r hr)
    have h2 : loopOrbit su2FundRep n p y = loopOrbit su2FundRep n p (0, fun _ ↦ 1) :=
      le_antisymm (horb p y) (by linarith [hk y, hk (0, fun _ ↦ 1)])
    have h3 := (Finset.sum_eq_sum_iff_of_le
      fun (g : SignedPerm4) (_ : g ∈ Finset.univ) ↦
        loopFn_le_unit (cube4 n) (actCellClosedLoopPoly g p) y).mp h2 1 (Finset.mem_univ 1)
    rwa [actCellClosedLoopPoly_one] at h3
  obtain ⟨y, z, hyz⟩ := hne
  exact hyz ((hunit y).trans (hunit z).symm)

/-- The constant field of the angle `θ` as a point. -/
def tetPoint (n : ℕ) (θ : ℝ) : Site4D (cube4 n) × (Link4D (cube4 n) → SU2Group) :=
  (0, fun e ↦ tetElem θ e.2)

/-- **THE LOOP MONOMIAL OF A WORD**: the product of the traces of the walks round its plaquettes. -/
def plaqLoops (w : DisplacedPlaqMonomial4D) : ClosedLoopPoly4D :=
  w.map fun it ↦ (it.1, icnrPlaqSteps it.2.1 it.2.2, false)

/-- The walk round a plaquette is closed. -/
theorem netLoopDisp_plaq (μ ν : Fin 4) : netLoopDisp4D (icnrPlaqSteps μ ν) = 0 := by
  funext α
  simp only [icnrPlaqSteps, netLoopDisp4D, ↓reduceIte, Bool.false_eq_true, Pi.add_apply,
    Pi.neg_apply, Pi.zero_apply]
  ring

/-- The trace of a commutator does not change when one of the two elements is inverted. -/
theorem char_commutator_inv (A B : SU2Group) :
    χ (A⁻¹ * B * A⁻¹⁻¹ * B⁻¹) = χ (A * B * A⁻¹ * B⁻¹) ∧
      χ (A * B⁻¹ * A⁻¹ * B⁻¹⁻¹) = χ (A * B * A⁻¹ * B⁻¹) := by
  obtain ⟨a, b, h, rfl⟩ : ∃ a b h, A = su2OfPair a b h := ⟨_, _, _, su2_eq_su2OfPair A⟩
  obtain ⟨c, d, h', rfl⟩ : ∃ c d h', B = su2OfPair c d h' := ⟨_, _, _, su2_eq_su2OfPair B⟩
  rw [char_commutator a b c d h h']
  constructor
  · rw [su2OfPair_inv a b h, char_commutator]
    simp only [Complex.star_def, Complex.conj_im, Complex.neg_re, Complex.neg_im]
    ring
  · rw [su2OfPair_inv c d h', char_commutator]
    simp only [Complex.star_def, Complex.conj_im, Complex.neg_re, Complex.neg_im]
    ring

/-- The element of the direction `μ` of the constant field of the angle `θ`, turned by a signed
permutation. -/
def tetTurn (g : SignedPerm4) (θ : ℝ) (μ : Fin 4) : SU2Group :=
  if g.neg (g.perm⁻¹ μ) then (tetElem θ (g.perm⁻¹ μ))⁻¹ else tetElem θ (g.perm⁻¹ μ)

/-- Every plaquette with two different directions has the same trace at the turned field. -/
theorem char_tetTurn_plaq (g : SignedPerm4) (θ : ℝ) {μ ν : Fin 4} (h : μ ≠ ν) :
    χ (tetTurn g θ μ * tetTurn g θ ν * (tetTurn g θ μ)⁻¹ * (tetTurn g θ ν)⁻¹) = tetTrace θ := by
  have h1 : g.perm⁻¹ μ ≠ g.perm⁻¹ ν := fun h' ↦ h (g.perm⁻¹.injective h')
  have h2 := char_tet_plaq θ h1
  unfold tetTurn
  split_ifs
  · rw [(char_commutator_inv _ _).1, (char_commutator_inv _ _).2, h2]
  · rw [(char_commutator_inv _ _).1, h2]
  · rw [(char_commutator_inv _ _).2, h2]
  · exact h2

/-- The turned constant field is the constant field of the turned elements. -/
theorem turnLinks_tet (g : SignedPerm4) (x : Site4D (cube4 n)) (θ : ℝ) :
    turnLinks (n := n) g x (fun e ↦ tetElem θ e.2) = fun e ↦ tetTurn g θ e.2 := by
  funext e
  change (if (true).xor (g.neg (g.perm⁻¹ e.2)) then tetElem θ (g.perm⁻¹ e.2)
      else (tetElem θ (g.perm⁻¹ e.2))⁻¹) =
    if g.neg (g.perm⁻¹ e.2) then (tetElem θ (g.perm⁻¹ e.2))⁻¹ else tetElem θ (g.perm⁻¹ e.2)
  cases g.neg (g.perm⁻¹ e.2) <;> rfl

/-- **EVERY IMAGE OF THE LOOP MONOMIAL OF A WORD IS ONE POWER OF ONE NUMBER** at the constant
fields, times a positive constant: the order is the number of the plaquettes in two different
directions. -/
theorem plaqLoops_image_at_tet (g : SignedPerm4) (w : DisplacedPlaqMonomial4D) (θ : ℝ) :
    loopFn su2FundRep (cube4 n) (actCellClosedLoopPoly g (plaqLoops w)) (tetPoint n θ) =
      flatFactor w * tetTrace θ ^ properCount w := by
  have hpt : turnPoint g (tetPoint n θ) =
      ((0 : Site4D (cube4 n)), fun e : Link4D (cube4 n) ↦ tetTurn g θ e.2) :=
    congrArg (Prod.mk (0 : Site4D (cube4 n))) (turnLinks_tet g 0 θ)
  rw [← loopFn_turnPoint, hpt]
  change closedLoopMonomial su2FundRep (plaqLoops w) (0 : Site4D (cube4 n))
    (fun e : Link4D (cube4 n) ↦ tetTurn g θ e.2) = _
  unfold closedLoopMonomial plaqLoops flatFactor properCount
  induction w with
  | nil => simp
  | cons it w ih =>
      have h1 : closedLoopTraceObs su2FundRep it.1 (icnrPlaqSteps it.2.1 it.2.2) false
          (0 : Site4D (cube4 n)) (fun e : Link4D (cube4 n) ↦ tetTurn g θ e.2) =
          (if it.2.1 = it.2.2 then (2 : ℝ) else 1) *
            tetTrace θ ^ (if it.2.1 = it.2.2 then 0 else 1) := by
        rw [loopTrace_eq it.1 (netLoopDisp_plaq it.2.1 it.2.2)]
        change χ (tetTurn g θ it.2.1 * (tetTurn g θ it.2.2 * ((tetTurn g θ it.2.1)⁻¹ *
          ((tetTurn g θ it.2.2)⁻¹ * 1)))) = _
        rw [mul_one, ← mul_assoc, ← mul_assoc]
        split_ifs with h
        · rw [h, mul_inv_cancel_right, mul_inv_cancel, char_one, pow_zero, mul_one]
        · rw [char_tetTurn_plaq g θ h, pow_one, one_mul]
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [h1, ih, pow_add]
      ring

/-- The sum of the images of the loop monomial of a word at the constant fields. -/
theorem plaqLoops_orbit_at_tet (w : DisplacedPlaqMonomial4D) (θ : ℝ) :
    loopOrbit su2FundRep n (plaqLoops w) (tetPoint n θ) =
      (Fintype.card SignedPerm4 : ℝ) * (flatFactor w * tetTrace θ ^ properCount w) := by
  unfold loopOrbit
  rw [Finset.sum_congr rfl fun g _ ↦ plaqLoops_image_at_tet g w θ, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

/-- **WHERE THE OWN SUM IS NOT CANCELLED: SUBTRACTIONS OF EITHER SIGN.** The monomial is the loop
monomial of a word `w` and every entry is the loop monomial of a word `v`. An entry with as many
plaquettes in two different directions as `w` has a coefficient of at least 0; the signs of all
other entries are free. At the constant fields the own sum is a power of one number, and no sum of
the entries holds that power with a negative coefficient. -/
theorem ownSumNotCancelled_of_plaqLoops {w : DisplacedPlaqMonomial4D}
    {S : List (ℝ × ClosedLoopPoly4D)} (hw : properCount w ≠ 0)
    (hS : ∀ r ∈ S, ∃ v, r.2 = plaqLoops v ∧ (properCount v = properCount w → 0 ≤ r.1)) :
    OwnSumNotCancelled su2FundRep n (plaqLoops w) S := by
  intro f hf k hk
  have : Nonempty SignedPerm4 := ⟨1⟩
  have hcard : 0 < (Fintype.card SignedPerm4 : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨Q, hQ, hQN⟩ := hf.exists_poly (tetPoint n) tetTrace (properCount w) fun q hq ↦ by
    obtain ⟨r, hr, rfl⟩ := hq
    obtain ⟨v, hv, hsign⟩ := hS r hr
    refine ⟨Polynomial.C (r.1 * ((Fintype.card SignedPerm4 : ℝ) * flatFactor v)) *
      Polynomial.X ^ properCount v, fun θ ↦ ?_, ?_⟩
    · change r.1 * loopOrbit su2FundRep n r.2 (tetPoint n θ) = _
      rw [hv, plaqLoops_orbit_at_tet, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      ring
    · rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with h
      · exact mul_nonneg (hsign h.symm) (mul_nonneg hcard.le (flatFactor_pos v).le)
      · exact le_rfl
  have hP : Polynomial.C ((Fintype.card SignedPerm4 : ℝ) * flatFactor w) *
      Polynomial.X ^ properCount w + Q = Polynomial.C k := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (tetTrace_range_infinite.mono ?_)
    rintro _ ⟨θ, rfl⟩
    change Polynomial.eval (tetTrace θ) _ = Polynomial.eval (tetTrace θ) _
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, ← hQ θ, ← hk (tetPoint n θ), plaqLoops_orbit_at_tet]
    ring
  have h5 := congrArg (fun P : Polynomial ℝ ↦ P.coeff (properCount w)) hP
  have h6 : (Polynomial.C ((Fintype.card SignedPerm4 : ℝ) * flatFactor w) *
      Polynomial.X ^ properCount w).coeff (properCount w) =
        (Fintype.card SignedPerm4 : ℝ) * flatFactor w :=
    (Polynomial.coeff_C_mul_X_pow _ _ _).trans (ite_eq_left rfl)
  have h7 : (Fintype.card SignedPerm4 : ℝ) * flatFactor w + Q.coeff (properCount w) = 0 := by
    rw [← h6, ← Polynomial.coeff_add]
    exact h5.trans (Polynomial.coeff_C_of_ne_zero hw)
  linarith [mul_pos hcard (flatFactor_pos w)]

/-- The number of the plaquettes of a word of a family. -/
theorem properCount_famWord (i : Σ D : ℕ, Fin D) : properCount (famWord i) = i.1 + 1 := by
  unfold properCount famWord
  rw [List.map_replicate, List.sum_replicate]
  simp

/-- The loops of the families of root 2767 are the loop monomials of the words of the families. -/
theorem famLoop_eq_plaqLoops (i : Σ D : ℕ, Fin D) : famLoop i = plaqLoops (famWord i) := by
  unfold famLoop plaqLoops famWord
  exact Eq.symm List.map_replicate

/-- The entries of a power of the Laplacian are loop monomials of words of one plaquette. -/
theorem lapLoops_entry {j : ℕ} {κ : ℝ} {r : ℝ × ClosedLoopPoly4D} (hr : r ∈ lapLoops j κ) :
    ∃ v, r.2 = plaqLoops v ∧ properCount v = 1 := by
  unfold lapLoops at hr
  obtain ⟨s, -, rfl⟩ := List.mem_map.mp hr
  exact ⟨[(s.2, 0, 1)], rfl, by simp [properCount]⟩

/-- Two words with one loop monomial have the same number of plaquettes in two different
directions. -/
theorem properCount_eq_of_plaqLoops {w v : DisplacedPlaqMonomial4D} (h : plaqLoops w = plaqLoops v)
    (hw : properCount w ≠ 0) : properCount w = properCount v := by
  by_contra hne
  refine not_multiple_of_orders (c' := flatFactor v) (mu := 1) (k := 0) tetTrace_range_infinite
    (flatFactor_pos w).ne' hw hne fun θ ↦ ?_
  have h1 := plaqLoops_image_at_tet (n := 1) 1 w θ
  have h2 := plaqLoops_image_at_tet (n := 1) 1 v θ
  rw [h] at h1
  rw [one_mul, add_zero, ← h1, ← h2]

/-- **WHERE THE OWN SUM IS NOT CANCELLED: THE FAMILIES OF LOOPS** of root 2767, with the entries of
any power of the lattice Laplacian at any coefficient, and with any list of loop monomials of words
in which the entries with as many plaquettes as the loop have coefficients of at least 0. -/
theorem famLoop_ownSumNotCancelled (i : Σ D : ℕ, Fin D) {S : List (ℝ × ClosedLoopPoly4D)}
    (hS : ∀ r ∈ S, ∃ v, r.2 = plaqLoops v ∧ (properCount v = i.1 + 1 → 0 ≤ r.1)) (j : ℕ)
    (κ : ℝ) : OwnSumNotCancelled su2FundRep n (famLoop i) (S ++ lapLoops j κ) := by
  have hi : 0 < i.1 := Nat.zero_lt_of_lt i.2.2
  have hc := properCount_famWord i
  rw [famLoop_eq_plaqLoops]
  refine ownSumNotCancelled_of_plaqLoops (by omega) fun r hr ↦ ?_
  rcases List.mem_append.mp hr with h | h
  · obtain ⟨v, hv, hs⟩ := hS r h
    exact ⟨v, hv, fun h' ↦ hs (h'.trans hc)⟩
  · obtain ⟨v, hv, h1⟩ := lapLoops_entry h
    exact ⟨v, hv, fun h' ↦ absurd (h1.symm.trans (h'.trans hc)) (by omega)⟩

/-- The loop monomial of a word with a plaquette in two different directions is not constant, for
`SU(2)` on every torus. -/
theorem plaqLoops_not_constant (n : ℕ) {w : DisplacedPlaqMonomial4D} (hw : properCount w ≠ 0) :
    ∃ y z, loopFn su2FundRep (cube4 n) (plaqLoops w) y ≠
      loopFn su2FundRep (cube4 n) (plaqLoops w) z := by
  by_contra hcon
  push Not at hcon
  refine not_multiple_of_orders (c' := 0) (mu := 0) (n' := 0)
    (k := loopFn su2FundRep (cube4 n) (plaqLoops w) (tetPoint n 0)) tetTrace_range_infinite
    (flatFactor_pos w).ne' hw hw fun θ ↦ ?_
  have h1 := plaqLoops_image_at_tet (n := n) 1 w θ
  rw [actCellClosedLoopPoly_one] at h1
  rw [zero_mul, zero_add, ← h1]
  exact hcon (tetPoint n θ) (tetPoint n 0)

/-- The loops of the families are not constant, for `SU(2)` on every torus. -/
theorem famLoop_not_constant (n : ℕ) (i : Σ D : ℕ, Fin D) :
    ∃ y z, loopFn su2FundRep (cube4 n) (famLoop i) y ≠
      loopFn su2FundRep (cube4 n) (famLoop i) z := by
  rw [famLoop_eq_plaqLoops]
  exact plaqLoops_not_constant n (by rw [properCount_famWord]; exact Nat.succ_ne_zero _)

end SU2

/-! ## Section 4. The rows of the words, for `SU(2)` -/

section Words

local notation "χ" => charPlaq SU2Group su2FundRep

/-- A word whose plaquettes all have one direction only is constant. -/
theorem word_eq_of_properCount {N : Fin 4 → ℕ} {G : Type*} [Group G] (s : G → ℝ)
    {w : DisplacedPlaqMonomial4D} (hw : properCount w = 0) (x : Site4D N) (U : Link4D N → G) :
    displacedPlaqMonomial s w x U = (w.map fun _ ↦ s 1).prod := by
  induction w with
  | nil => rfl
  | cons it w ih =>
      have h0 : (if it.2.1 = it.2.2 then 0 else 1) + properCount w = 0 := hw
      obtain ⟨h1, h2⟩ := Nat.add_eq_zero_iff.mp h0
      have h3 : it.2.1 = it.2.2 := by
        by_contra hne
        rw [ite_eq_right hne] at h1
        exact one_ne_zero h1
      have h4 : orientedPlaqHolonomy4D U (x + idxSite N it.1) it.2.1 it.2.2 = 1 := by
        rw [h3]
        unfold orientedPlaqHolonomy4D
        rw [mul_inv_cancel_right, mul_inv_cancel]
      change s (orientedPlaqHolonomy4D U (x + idxSite N it.1) it.2.1 it.2.2) *
        displacedPlaqMonomial s w x U = s 1 * (w.map fun _ ↦ s 1).prod
      rw [h4, ih h2]

/-- **THE ROW OF A WORD KEEPS ITS OWN TERM.** The list takes the word away, adds its 384 images, and
adds the images of the entries of `S`. The entries with as many plaquettes in two different
directions as the word have coefficients of at least 0; all others are free. -/
theorem word_row_kept (N : Fin 4 → ℕ) (w : DisplacedPlaqMonomial4D)
    {S : List (ℝ × DisplacedPlaqMonomial4D)}
    (hS : properCount w ≠ 0 → ∀ r ∈ S, properCount r.2 = properCount w → 0 ≤ r.1) :
    OwnTermKept (wordFn χ N) w ((-1, w) ::
      (((Finset.univ : Finset SignedPerm4).toList.map fun g ↦ ((1 : ℝ), actCellPlaqWord g w)) ++
        expandSignedPermPlaqList S)) := by
  by_cases hw : properCount w = 0
  · exact ownTermKept_of_constant (fun y z ↦ (word_eq_of_properCount χ hw y.1 y.2).trans
      (word_eq_of_properCount χ hw z.1 z.2).symm) _
  · refine ownTermKept_cons_of_degrees tetTrace_range_infinite
      (fun θ ↦ ((0 : Site4D N), fun e ↦ tetElem θ e.2)) flatFactor properCount
      (fun q _ θ ↦ word_at_tet q.2 (0 : Site4D N) θ) (fun q _ ↦ flatFactor_pos q.2) ?_ hw ?_
    · exact List.mem_append_left _ (List.mem_map.mpr
        ⟨1, Finset.mem_toList.mpr (Finset.mem_univ 1),
          congrArg (Prod.mk (1 : ℝ)) (actCellPlaqWord_one w)⟩)
    · intro q hq hn
      rcases List.mem_append.mp hq with h | h
      · obtain ⟨g, -, rfl⟩ := List.mem_map.mp h
        exact zero_le_one
      · obtain ⟨r, hr, g, rfl⟩ := mem_expandPlaq h
        exact hS hw r hr ((properCount_act g r.2).symm.trans hn)

/-! ### The rows of the centred words -/

/-- The plaquettes of a word that lie in two different directions. -/
def properPart (w : DisplacedPlaqMonomial4D) : DisplacedPlaqMonomial4D :=
  w.filter fun it ↦ decide (it.2.1 ≠ it.2.2)

/-- Their number. -/
theorem length_properPart (w : DisplacedPlaqMonomial4D) :
    (properPart w).length = properCount w := by
  induction w with
  | nil => rfl
  | cons it w ih =>
      have h0 : properCount (it :: w) = (if it.2.1 = it.2.2 then 0 else 1) + properCount w := rfl
      rw [h0, ← ih]
      unfold properPart
      by_cases h : it.2.1 = it.2.2
      · rw [ite_eq_left h, zero_add, List.filter_cons_of_neg (by simp [h])]
      · rw [ite_eq_right h, List.filter_cons_of_pos (by simp [h]), List.length_cons, add_comm]

/-- Where every plaquette lies in two different directions the number is the length. -/
theorem properCount_eq_length {v : DisplacedPlaqMonomial4D} (h : ∀ it ∈ v, it.2.1 ≠ it.2.2) :
    properCount v = v.length := by
  have h1 : properPart v = v := List.filter_eq_self.mpr fun it hit ↦ decide_eq_true (h it hit)
  rw [← length_properPart, h1]

/-- **THE SUBTRACTIONS OF THE CENTRED WORD**: the proper parts of the word at the coefficients with
which the word becomes the product of the deviations of its plaquettes from the numbers `mu`. The
expansion is that of `centeredProduct_eq_combo`; the plaquettes with one direction only are the
factor `flatFactor`. -/
def centredSubs (mu : (Fin 4 → ℤ) × Fin 4 × Fin 4 → ℝ) (w : DisplacedPlaqMonomial4D) :
    List (ℝ × DisplacedPlaqMonomial4D) :=
  (centeredSublistMix mu (properPart w)).map fun q ↦ (flatFactor w * q.1, q.2)

/-- Every entry is a part of the word with fewer plaquettes in two different directions. -/
theorem centredSubs_entry {mu : (Fin 4 → ℤ) × Fin 4 × Fin 4 → ℝ} {w : DisplacedPlaqMonomial4D}
    {r : ℝ × DisplacedPlaqMonomial4D} (hr : r ∈ centredSubs mu w) :
    r.2.Sublist w ∧ properCount r.2 < properCount w := by
  unfold centredSubs at hr
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  obtain ⟨-, hs, hl⟩ := (centeredProduct_eq_combo (fun _ ↦ (0 : ℝ)) mu (properPart w)).2 q hq
  refine ⟨hs.trans List.filter_sublist, ?_⟩
  have h1 : properCount q.2 = q.2.length :=
    properCount_eq_length fun it hit ↦ of_decide_eq_true (List.mem_filter.mp (hs.subset hit)).2
  change properCount q.2 < properCount w
  rw [h1, ← length_properPart]
  exact hl

/-- The lists are valid entries of a tuned row: none of them is left out by its filter. -/
theorem tunedPlaqSubValid_centredSubs (mu : (Fin 4 → ℤ) × Fin 4 × Fin 4 → ℝ)
    (w : DisplacedPlaqMonomial4D) : tunedPlaqSubValid w (centredSubs mu w) = centredSubs mu w := by
  unfold tunedPlaqSubValid
  refine List.filter_eq_self.mpr fun r hr ↦ decide_eq_true ?_
  have h := (centredSubs_entry hr).1
  exact ⟨h.length_le, plaqWordRadius_mono_sublist r.2 w h⟩

/-- **THE COEFFICIENTS HAVE A BOUND** that reads the word and a bound of the numbers alone. -/
theorem sum_abs_centredSubs_le {mu : (Fin 4 → ℤ) × Fin 4 × Fin 4 → ℝ} {B : ℝ} (hB : 1 ≤ B)
    (hmu : ∀ it, |mu it| ≤ B) (w : DisplacedPlaqMonomial4D) :
    ((centredSubs mu w).map fun r ↦ |r.1|).sum ≤ flatFactor w * (2 * B) ^ properCount w := by
  have hB0 : (0 : ℝ) ≤ B := zero_le_one.trans hB
  have h1 : ((centredSubs mu w).map fun r ↦ |r.1|).sum =
      flatFactor w * ((centeredSublistMix mu (properPart w)).map fun q ↦ |q.1|).sum := by
    unfold centredSubs
    rw [List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun q _ ↦ ?_)
    change |flatFactor w * q.1| = flatFactor w * |q.1|
    rw [abs_mul, abs_of_pos (flatFactor_pos w)]
  have h2 : ((centeredSublistMix mu (properPart w)).map fun q ↦ |q.1|).sum ≤
      ((centeredSublistMix mu (properPart w)).map fun q ↦ |q.1| * B ^ q.2.length).sum :=
    List.sum_le_sum fun q _ ↦ le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hB)
  have h3 := centeredSublistMix_abs_sum_le_two_mul_pow mu hB0 (properPart w) fun x _ ↦ hmu x
  rw [h1, ← length_properPart]
  refine mul_le_mul_of_nonneg_left (h2.trans ?_) (flatFactor_pos w).le
  linarith [pow_nonneg hB0 (properPart w).length]

/-- A word is its constant factor times its plaquettes in two different directions, for every value
of the plaquettes that is 2 where there is one direction only. -/
theorem prod_eq_properPart {F : (Fin 4 → ℤ) × Fin 4 × Fin 4 → ℝ}
    (hF : ∀ it, it.2.1 = it.2.2 → F it = 2) (w : DisplacedPlaqMonomial4D) :
    (w.map F).prod = flatFactor w * ((properPart w).map F).prod := by
  induction w with
  | nil => exact (one_mul (1 : ℝ)).symm
  | cons it w ih =>
      have h1 : flatFactor (it :: w) =
          (if it.2.1 = it.2.2 then (2 : ℝ) else 1) * flatFactor w := rfl
      rw [List.map_cons, List.prod_cons, ih, h1]
      unfold properPart
      by_cases h : it.2.1 = it.2.2
      · rw [ite_eq_left h, List.filter_cons_of_neg (by simp [h]), hF it h, mul_assoc]
      · rw [ite_eq_right h, List.filter_cons_of_pos (by simp [h]), List.map_cons, List.prod_cons]
        ring

/-- **THE CENTRED WORD**: the word and its subtractions make up the product of the deviations of its
plaquettes from the numbers `mu`, up to a constant. -/
theorem centredSubs_value {F : (Fin 4 → ℤ) × Fin 4 × Fin 4 → ℝ}
    (hF : ∀ it, it.2.1 = it.2.2 → F it = 2) (mu : (Fin 4 → ℤ) × Fin 4 × Fin 4 → ℝ)
    (w : DisplacedPlaqMonomial4D) :
    (w.map F).prod + ((centredSubs mu w).map fun r ↦ r.1 * (r.2.map F).prod).sum =
      flatFactor w * (((properPart w).map fun it ↦ F it - mu it).prod +
        centeredEmptyConst mu (properPart w)) := by
  have h0 : ((properPart w).map fun it ↦ F it - mu it).prod = ((properPart w).map F).prod +
      ((centeredSublistMix mu (properPart w)).map fun q ↦ q.1 * (q.2.map F).prod).sum -
        centeredEmptyConst mu (properPart w) :=
    (centeredProduct_eq_combo F mu (properPart w)).1
  have h1 : ((centredSubs mu w).map fun r ↦ r.1 * (r.2.map F).prod).sum = flatFactor w *
      ((centeredSublistMix mu (properPart w)).map fun q ↦ q.1 * (q.2.map F).prod).sum := by
    unfold centredSubs
    rw [List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun q _ ↦ ?_)
    change flatFactor w * q.1 * (q.2.map F).prod = flatFactor w * (q.1 * (q.2.map F).prod)
    rw [mul_assoc]
  rw [h1, h0, prod_eq_properPart hF w]
  ring

/-- A plaquette with one direction only has the value 2. -/
theorem singlePlaqObs_of_eq {N : Fin 4 → ℕ} {it : (Fin 4 → ℤ) × Fin 4 × Fin 4}
    (h : it.2.1 = it.2.2) (x : Site4D N) (U : Link4D N → SU2Group) :
    singlePlaqObs χ it x U = 2 := by
  have h1 : orientedPlaqHolonomy4D U (x + idxSite N it.1) it.2.1 it.2.2 = 1 := by
    rw [h]
    unfold orientedPlaqHolonomy4D
    rw [mul_inv_cancel_right, mul_inv_cancel]
  change χ (orientedPlaqHolonomy4D U (x + idxSite N it.1) it.2.1 it.2.2) = 2
  rw [h1, char_one]

/-- The image of a word as the product of the values of the images of its plaquettes. -/
theorem wordFn_act {N : Fin 4 → ℕ} (g : SignedPerm4) (v : DisplacedPlaqMonomial4D)
    (y : Site4D N × (Link4D N → SU2Group)) : wordFn χ N (actCellPlaqWord g v) y =
      (v.map fun it ↦ singlePlaqObs χ (actCellPlaqItem g it) y.1 y.2).prod := by
  change ((v.map (actCellPlaqItem g)).map fun it ↦ singlePlaqObs χ it y.1 y.2).prod = _
  exact congrArg List.prod List.map_map

/-- **THE ROW OF THE CENTRED WORD.** The word and its row with the subtractions `centredSubs` are
the sum over the 384 turns of the products of the deviations of the turned plaquettes from the
numbers `mu`, up to a constant and the constant factor: the row reads the centred word itself. -/
theorem centred_word_row (mu : (Fin 4 → ℤ) × Fin 4 × Fin 4 → ℝ) {N : Fin 4 → ℕ}
    (w : DisplacedPlaqMonomial4D) (y : Site4D N × (Link4D N → SU2Group)) :
    wordFn χ N w y + ((((-1 : ℝ), w) :: (((Finset.univ : Finset SignedPerm4).toList.map
      fun g ↦ ((1 : ℝ), actCellPlaqWord g w)) ++ expandSignedPermPlaqList
        (tunedPlaqSubValid w (centredSubs mu w)))).map fun q ↦ q.1 * wordFn χ N q.2 y).sum =
      flatFactor w * ∑ g : SignedPerm4, (((properPart w).map fun it ↦
        singlePlaqObs χ (actCellPlaqItem g it) y.1 y.2 - mu it).prod +
          centeredEmptyConst mu (properPart w)) := by
  have h1 : ∀ g : SignedPerm4, flatFactor w * (((properPart w).map fun it ↦
      singlePlaqObs χ (actCellPlaqItem g it) y.1 y.2 - mu it).prod +
        centeredEmptyConst mu (properPart w)) = wordFn χ N (actCellPlaqWord g w) y +
      ((centredSubs mu w).map fun r ↦ r.1 * wordFn χ N (actCellPlaqWord g r.2) y).sum := by
    intro g
    rw [← centredSubs_value (F := fun it ↦ singlePlaqObs χ (actCellPlaqItem g it) y.1 y.2)
      (fun it h ↦ singlePlaqObs_of_eq (it := actCellPlaqItem g it)
        (congrArg (fun a ↦ g.perm⁻¹ a) h) y.1 y.2) mu w, wordFn_act]
    refine congrArg (fun c ↦ (w.map fun it ↦
      singlePlaqObs χ (actCellPlaqItem g it) y.1 y.2).prod + c)
        (congrArg List.sum (List.map_congr_left fun r _ ↦ ?_))
    exact congrArg (fun c ↦ r.1 * c) (wordFn_act g r.2 y).symm
  rw [tunedPlaqSubValid_centredSubs, List.map_cons, List.sum_cons, List.map_append,
    List.sum_append, sum_map_images, sum_map_expandPlaq, Finset.mul_sum,
    Finset.sum_congr rfl fun g _ ↦ h1 g, Finset.sum_add_distrib]
  change wordFn χ N w y + (-1 * wordFn χ N w y +
    (∑ g : SignedPerm4, 1 * wordFn χ N (actCellPlaqWord g w) y + ((centredSubs mu w).map fun r ↦
      ∑ g : SignedPerm4, r.1 * wordFn χ N (actCellPlaqWord g r.2) y).sum)) = _
  rw [← finsetSum_listSum]
  simp only [one_mul]
  ring

end Words

/-! ## Section 5. The coefficients of the entries of the Laplacian -/

section Coefficients

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The coefficient of the entries of the power `j` of the Laplacian, for a multiplier `ζ a⁻ᴾ` with
`P = 4 + 2 j + e`. -/
theorem lapCoefficient_eq (L : IsCompactConnectedSimpleLieGroup G) (ℓ_conf : ℝ) (M : ℕ)
    (j e : ℕ) {ζ : ℝ} (hζ : ζ ≠ 0) (c : ℝ) {m : ℕ} (ha : twoLoopSpacing ℓ_conf M m ≠ 0) :
    lapCoefficient L ℓ_conf M j (ζ * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ (4 + 2 * j + e)) c m =
      c * ((killingRatio L)⁻¹ / (384 * L.carrier.wilsonPlaq 1) *
        (twoLoopSpacing ℓ_conf M m ^ e / ζ)) := by
  have hs : 384 * L.carrier.wilsonPlaq 1 ≠ 0 :=
    mul_ne_zero (by norm_num) (wilsonPlaq_one_pos L.carrier).ne'
  unfold lapCoefficient entryCoefficient canonicalCubeScale
  generalize 384 * L.carrier.wilsonPlaq 1 = s at hs ⊢
  generalize twoLoopSpacing ℓ_conf M m = a at ha ⊢
  generalize (killingRatio L)⁻¹ = κ
  have h1 : a⁻¹ ^ (2 * j) * a ^ (2 * j) = 1 := by rw [← mul_pow, inv_mul_cancel₀ ha, one_pow]
  have h2 : a ^ e * a⁻¹ ^ e = 1 := by rw [← mul_pow, mul_inv_cancel₀ ha, one_pow]
  have h3 : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
  have h4 : ζ⁻¹ * ζ = 1 := inv_mul_cancel₀ hζ
  have hd : ζ * a⁻¹ ^ (4 + 2 * j + e) * (a ^ 2) ^ j * s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hζ (pow_ne_zero _ (inv_ne_zero ha)))
      (pow_ne_zero _ (pow_ne_zero _ ha))) hs
  rw [div_eq_iff hd]
  linear_combination (-(c * κ * a⁻¹ ^ 4)) * h1 +
    (-(c * κ * a⁻¹ ^ 4 * (a⁻¹ ^ (2 * j) * a ^ (2 * j)))) * h2 +
    (-(c * κ * a⁻¹ ^ 4 * (a⁻¹ ^ (2 * j) * a ^ (2 * j)) * (a ^ e * a⁻¹ ^ e))) * h3 +
    (-(c * κ * a⁻¹ ^ 4 * (a⁻¹ ^ (2 * j) * a ^ (2 * j)) * (a ^ e * a⁻¹ ^ e) * (s⁻¹ * s))) * h4

/-- The coefficient of the entries is not negative. -/
theorem lapCoefficient_nonneg (L : IsCompactConnectedSimpleLieGroup G) (ℓ_conf : ℝ) (M : ℕ)
    (j : ℕ) {Z c : ℝ} (hZ : 0 ≤ Z) (hc : 0 ≤ c) {m : ℕ}
    (ha : 0 ≤ twoLoopSpacing ℓ_conf M m) : 0 ≤ lapCoefficient L ℓ_conf M j Z c m := by
  unfold lapCoefficient entryCoefficient canonicalCubeScale
  exact div_nonneg (mul_nonneg hc (mul_nonneg (inv_nonneg.2 (killingRatio_pos L).le)
    (pow_nonneg (inv_nonneg.2 ha) 4))) (mul_nonneg (mul_nonneg hZ (pow_nonneg (pow_nonneg ha 2) j))
      (mul_nonneg (by norm_num) (wilsonPlaq_one_pos L.carrier).le))

/-- **THE COEFFICIENT OF THE ENTRIES IS BOUNDED** where the multiplier has at least the power
`4 + 2 j` of the inverse spacing: at most a constant times the bound `B` of `aᵉ / ζ`. -/
theorem abs_lapCoefficient_le (L : IsCompactConnectedSimpleLieGroup G) (ℓ_conf : ℝ) (M : ℕ)
    (j e : ℕ) {ζ B c : ℝ} (hζ : 0 < ζ) (hc : c = 0 ∨ c = 1) {m : ℕ}
    (ha : 0 < twoLoopSpacing ℓ_conf M m) (hB : twoLoopSpacing ℓ_conf M m ^ e ≤ B * ζ) :
    |lapCoefficient L ℓ_conf M j (ζ * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ (4 + 2 * j + e)) c m| ≤
      (killingRatio L)⁻¹ / (384 * L.carrier.wilsonPlaq 1) * B := by
  have hk : 0 ≤ (killingRatio L)⁻¹ / (384 * L.carrier.wilsonPlaq 1) :=
    div_nonneg (inv_nonneg.2 (killingRatio_pos L).le)
      (mul_nonneg (by norm_num) (wilsonPlaq_one_pos L.carrier).le)
  have h0 : 0 ≤ twoLoopSpacing ℓ_conf M m ^ e / ζ := div_nonneg (pow_nonneg ha.le e) hζ.le
  have h1 : twoLoopSpacing ℓ_conf M m ^ e / ζ ≤ B := (div_le_iff₀ hζ).2 hB
  rw [lapCoefficient_eq L ℓ_conf M j e hζ.ne' c ha.ne']
  rcases hc with rfl | rfl
  · rw [zero_mul, abs_zero]
    exact mul_nonneg hk (h0.trans h1)
  · rw [one_mul, abs_of_nonneg (mul_nonneg hk h0)]
    exact mul_le_mul_of_nonneg_left h1 hk

/-- The exponent of a word leaves room for the entries of its order. -/
theorem wordOrder_le (w : DisplacedPlaqMonomial4D) :
    4 + 2 * wordOrder w ≤ canonicalReflWiredPUV (embedPoly4D w) := by
  change 4 + 2 * wordOrder w ≤ 4 * max 1 w.length
  by_cases h : ∃ i, famWord i = w
  · obtain ⟨i, rfl⟩ := h
    have h1 : (famWord i).length = i.1 + 1 := List.length_replicate
    have h2 : (i.2 : ℕ) < i.1 := i.2.2
    have h3 : i.1 + 1 ≤ max 1 (i.1 + 1) := le_max_right _ _
    rw [wordOrder_famWord, h1]
    omega
  · have h3 : 1 ≤ max 1 w.length := le_max_left _ _
    rw [wordOrder_of_ne h]
    omega

/-- The exponent of a loop monomial leaves room for the entries of its order. -/
theorem loopOrder_le (p : ClosedLoopPoly4D) :
    4 + 2 * loopOrder p ≤ canonicalReflWiredPUV (embedLoopPoly4D p) := by
  by_cases h : ∃ i, famLoop i = p
  · obtain ⟨⟨D, i⟩, rfl⟩ := h
    cases D with
    | zero => exact i.elim0
    | succ D =>
        have h0 : canonicalReflWiredPUV (embedLoopPoly4D (famLoop ⟨D + 1, i⟩)) =
            4 * max 1 (famLoop ⟨D + 1, i⟩).length := rfl
        have h1 : (famLoop ⟨D + 1, i⟩).length = D + 1 + 1 := List.length_replicate
        have h2 : (i : ℕ) < D + 1 := i.2
        have h3 : D + 1 + 1 ≤ max 1 (D + 1 + 1) := le_max_right _ _
        have h4 : loopOrder (famLoop ⟨D + 1, i⟩) = (i : ℕ) := loopOrder_famLoop ⟨D + 1, i⟩
        rw [h0, h1, h4]
        omega
  · have key : ∀ k : ℕ, k = canonicalReflWiredPUV (Sum.inr (Sum.inr (Sum.inl p))) → 4 ≤ k := by
      intro k hk
      have h4 := (fullChanDim4D_loop_ge_length p).2
      simp only [canonicalReflWiredPUV] at hk
      split at hk <;> omega
    rw [loopOrder_of_ne h, mul_zero, add_zero]
    exact key _ rfl

end Coefficients

/-! ## Section 6. The rows of the tower -/

section Tower

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "L₂" => su2IsCompactConnectedSimpleLieGroup

/-- The sum of the absolute coefficients of the row of a word. -/
theorem sum_abs_wordRow (w : DisplacedPlaqMonomial4D) (S : List (ℝ × DisplacedPlaqMonomial4D)) :
    ((((-1 : ℝ), w) :: (((Finset.univ : Finset SignedPerm4).toList.map
      fun g ↦ ((1 : ℝ), actCellPlaqWord g w)) ++ expandSignedPermPlaqList S)).map
        fun q ↦ |q.1|).sum =
      1 + ((Fintype.card SignedPerm4 : ℝ) +
        (Fintype.card SignedPerm4 : ℝ) * (S.map fun r ↦ |r.1|).sum) := by
  rw [List.map_cons, List.sum_cons, List.map_append, List.sum_append, sum_map_images,
    sum_map_expandPlaq]
  have h1 : (S.map fun r ↦ ∑ _g : SignedPerm4, |r.1|) =
      S.map fun r ↦ (Fintype.card SignedPerm4 : ℝ) * |r.1| :=
    List.map_congr_left fun r _ ↦ by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change |(-1 : ℝ)| + (∑ _g : SignedPerm4, |(1 : ℝ)| +
    (S.map fun r ↦ ∑ _g : SignedPerm4, |r.1|).sum) = _
  rw [h1, List.sum_map_mul_left, abs_neg, abs_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]

/-- The sum of the absolute coefficients of the row of a loop monomial. -/
theorem sum_abs_loopRow (p : ClosedLoopPoly4D) (S : List (ℝ × ClosedLoopPoly4D)) :
    ((genericLoopMix p ++ expandSignedPermLoopList S).map fun q ↦ |q.1|).sum =
      1 + ((Fintype.card SignedPerm4 : ℝ) +
        (Fintype.card SignedPerm4 : ℝ) * (S.map fun r ↦ |r.1|).sum) := by
  unfold genericLoopMix
  rw [List.cons_append, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
    sum_map_images, sum_map_expandLoop]
  have h1 : (S.map fun r ↦ ∑ _g : SignedPerm4, |r.1|) =
      S.map fun r ↦ (Fintype.card SignedPerm4 : ℝ) * |r.1| :=
    List.map_congr_left fun r _ ↦ by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change |(-1 : ℝ)| + (∑ _g : SignedPerm4, |(1 : ℝ)| +
    (S.map fun r ↦ ∑ _g : SignedPerm4, |r.1|).sum) = _
  rw [h1, List.sum_map_mul_left, abs_neg, abs_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]

/-- **THE CONDITIONS ON THE FREE DATA OF THE ROWS** of `SU(2)`, along the spacings and the tori of a
two-loop schedule. They read the free lists and the factors alone. -/
structure KeepsOwnTerms (R : RowData) (ℓ_conf : ℝ) (M : ℕ) [NeZero M] (K : ℕ → ℕ) : Prop where
  /-- The entries of a word with as many plaquettes in two different directions as the word have
  coefficients of at least 0. -/
  words : ∀ (w : DisplacedPlaqMonomial4D) (m : ℕ), properCount w ≠ 0 →
    ∀ r ∈ R.polySub w m, properCount r.2 = properCount w → 0 ≤ r.1
  /-- One bound of the coefficients of the entries of a word for all levels. -/
  words_le : ∀ w : DisplacedPlaqMonomial4D, ∃ B : ℝ, ∀ m : ℕ,
    ((R.polySub w m).map fun r ↦ |r.1|).sum ≤ B
  /-- The own sum of a loop monomial that is not constant is not cancelled by the entries of its
  free list and of the power of the Laplacian that belongs to it. -/
  loops : ∀ (p : ClosedLoopPoly4D) (m : ℕ),
    (∃ y z, loopFn su2FundRep (cube4 (twoLoopTorusSide M K m)) p y ≠
      loopFn su2FundRep (cube4 (twoLoopTorusSide M K m)) p z) →
    OwnSumNotCancelled su2FundRep (twoLoopTorusSide M K m) p
      (tunedLoopSubValid p (R.loopSub p m) ++ lapLoops (loopOrder p) 1)
  /-- One bound of the coefficients of the entries of a loop monomial for all levels. -/
  loops_le : ∀ p : ClosedLoopPoly4D, ∃ B : ℝ, ∀ m : ℕ,
    ((R.loopSub p m).map fun r ↦ |r.1|).sum ≤ B
  /-- The factor of a loop monomial is at least a constant times the power of the spacing by which
  its exponent exceeds the power that its entries of the Laplacian need. -/
  factor_ge : ∀ p : ClosedLoopPoly4D, ∃ B : ℝ, ∀ m : ℕ,
    twoLoopSpacing ℓ_conf M m ^
      (canonicalReflWiredPUV (embedLoopPoly4D p) - (4 + 2 * loopOrder p)) ≤ B * R.loopFactor p m

/-- **THE ROWS OF THE WORDS OF THE TOWER KEEP THEIR OWN TERMS**, at all levels, for all
coefficients 0 or 1 of the entries of the Laplacian. -/
theorem tower_words_kept {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M : ℕ} [NeZero M] {K : ℕ → ℕ}
    {R : RowData} (hR : KeepsOwnTerms R ℓ_conf M K) {cw : DisplacedPlaqMonomial4D → ℕ → ℝ}
    (hcw : ∀ w m, cw w m = 0 ∨ cw w m = 1) :
    RowsKeepOwnTerm (fun m ↦ wordFn χ (cube4 (twoLoopTorusSide M K m)))
      (fun w m ↦ (-1, w) :: (((Finset.univ : Finset SignedPerm4).toList.map
        fun g ↦ ((1 : ℝ), actCellPlaqWord g w)) ++ expandSignedPermPlaqList
          (tunedPlaqSubValid w (withEntries R.polySub (wordLapEntry ℓ_conf M cw) w m)))) := by
  have ha := (twoLoopSpacing_properties hℓ (NeZero.pos M)).1
  refine ⟨fun w m ↦ word_row_kept _ w fun hw r hr hn ↦ ?_, fun w ↦ ?_⟩
  · rcases List.mem_append.mp (List.mem_filter.mp hr).1 with h | h
    · exact hR.words w m hw r h hn
    · unfold wordLapEntry lapWords at h
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
      have h1 : 1 = properCount w := hn
      have hord : wordOrder w = 0 := by
        refine wordOrder_of_ne fun hex ↦ ?_
        obtain ⟨i, rfl⟩ := hex
        have h2 : 0 < i.1 := Nat.zero_lt_of_lt i.2.2
        rw [properCount_famWord] at h1
        omega
      rw [hord] at hs
      have hs' : s = (1, 0) := List.mem_singleton.mp hs
      have hκ : 0 ≤ lapCoefficient L₂ ℓ_conf M (wordOrder w) (wordMultiplier ℓ_conf M w m)
          (cw w m) m := by
        refine lapCoefficient_nonneg L₂ ℓ_conf M _ (pow_nonneg (inv_nonneg.2 (ha m).le) _) ?_
          (ha m).le
        rcases hcw w m with h | h
        · exact h.ge
        · rw [h]
          exact zero_le_one
      rw [hs']
      exact mul_nonneg hκ zero_le_one
  · obtain ⟨B₀, hB₀⟩ := hR.words_le w
    have hP : canonicalReflWiredPUV (embedPoly4D w) = 4 + 2 * wordOrder w +
        (canonicalReflWiredPUV (embedPoly4D w) - (4 + 2 * wordOrder w)) :=
      (Nat.add_sub_of_le (wordOrder_le w)).symm
    refine ⟨1 + ((Fintype.card SignedPerm4 : ℝ) + (Fintype.card SignedPerm4 : ℝ) *
      (B₀ + 16 ^ wordOrder w * ((killingRatio L₂)⁻¹ / (384 * charPlaq SU2Group su2FundRep 1) *
        twoLoopSpacing ℓ_conf M 0 ^
          (canonicalReflWiredPUV (embedPoly4D w) - (4 + 2 * wordOrder w))))), fun m ↦ ?_⟩
    have hκ : |lapCoefficient L₂ ℓ_conf M (wordOrder w) (wordMultiplier ℓ_conf M w m)
        (cw w m) m| ≤ (killingRatio L₂)⁻¹ / (384 * charPlaq SU2Group su2FundRep 1) *
          twoLoopSpacing ℓ_conf M 0 ^
            (canonicalReflWiredPUV (embedPoly4D w) - (4 + 2 * wordOrder w)) := by
      have hZ : wordMultiplier ℓ_conf M w m = 1 * (twoLoopSpacing ℓ_conf M m)⁻¹ ^
          (4 + 2 * wordOrder w +
            (canonicalReflWiredPUV (embedPoly4D w) - (4 + 2 * wordOrder w))) := by
        rw [one_mul]
        exact congrArg (fun k ↦ (twoLoopSpacing ℓ_conf M m)⁻¹ ^ k) hP
      rw [hZ]
      refine abs_lapCoefficient_le L₂ ℓ_conf M _ _ one_pos (hcw w m) (ha m) ?_
      rw [mul_one]
      exact pow_le_pow_left₀ (ha m).le (twoLoopSpacing_le_first hℓ M m) _
    have h1 : ((tunedPlaqSubValid w (withEntries R.polySub (wordLapEntry ℓ_conf M cw) w m)).map
        fun r ↦ |r.1|).sum ≤ B₀ + 16 ^ wordOrder w *
          ((killingRatio L₂)⁻¹ / (384 * charPlaq SU2Group su2FundRep 1) *
            twoLoopSpacing ℓ_conf M 0 ^
              (canonicalReflWiredPUV (embedPoly4D w) - (4 + 2 * wordOrder w))) := by
      refine (sum_filter_map_le _ (fun r : ℝ × DisplacedPlaqMonomial4D ↦ |r.1|)
        (fun r ↦ abs_nonneg r.1) _).trans ?_
      change ((R.polySub w m ++ lapWords (wordOrder w) (lapCoefficient L₂ ℓ_conf M (wordOrder w)
        (wordMultiplier ℓ_conf M w m) (cw w m) m)).map fun r ↦ |r.1|).sum ≤ _
      rw [List.map_append, List.sum_append, sum_abs_lapWords]
      exact add_le_add (hB₀ m) (mul_le_mul_of_nonneg_left hκ (pow_nonneg (by norm_num) _))
    have hcard : (0 : ℝ) ≤ (Fintype.card SignedPerm4 : ℝ) := Nat.cast_nonneg _
    refine (sum_abs_wordRow w _).trans_le ?_
    linarith [mul_le_mul_of_nonneg_left h1 hcard]

/-- **THE ROWS OF THE LOOP MONOMIALS OF THE TOWER KEEP THEIR OWN TERMS**, at all levels, for all
coefficients 0 or 1 of the entries of the Laplacian. -/
theorem tower_loops_kept {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M : ℕ} [NeZero M] {K : ℕ → ℕ}
    {R : RowData} (hR : KeepsOwnTerms R ℓ_conf M K) {cl : ClosedLoopPoly4D → ℕ → ℝ}
    (hcl : ∀ p m, cl p m = 0 ∨ cl p m = 1) :
    RowsKeepOwnTerm (fun m ↦ loopFn su2FundRep (cube4 (twoLoopTorusSide M K m)))
      (scalarLoopMix (withEntries R.loopSub (loopLapEntry ℓ_conf M R.loopFactor cl))) := by
  have ha := (twoLoopSpacing_properties hℓ (NeZero.pos M)).1
  refine ⟨fun p m ↦ ?_, fun p ↦ ?_⟩
  · by_cases hne : ∃ y z, loopFn su2FundRep (cube4 (twoLoopTorusSide M K m)) p y ≠
        loopFn su2FundRep (cube4 (twoLoopTorusSide M K m)) p z
    · refine loop_row_kept su2FundRep ((hR.loops p m hne).mono fun r hr ↦ ?_)
      have hr1 := List.mem_filter.mp hr
      rcases List.mem_append.mp hr1.1 with h | h
      · exact ⟨1, zero_le_one, r, List.mem_append_left _ (List.mem_filter.mpr ⟨h, hr1.2⟩), rfl,
          (one_mul _).symm⟩
      · unfold loopLapEntry lapLoops at h
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
        have hκ : 0 ≤ lapCoefficient L₂ ℓ_conf M (loopOrder p)
            (loopMultiplier ℓ_conf M R.loopFactor p m) (cl p m) m := by
          refine lapCoefficient_nonneg L₂ ℓ_conf M _ (mul_nonneg (R.loopFactor_pos p m).le
            (pow_nonneg (inv_nonneg.2 (ha m).le) _)) ?_ (ha m).le
          rcases hcl p m with h | h
          · exact h.ge
          · rw [h]
            exact zero_le_one
        refine ⟨_, hκ, (1 * s.1, [(s.2, icnrPlaqSteps 0 1, false)]),
          List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩), rfl, ?_⟩
        dsimp only
        rw [one_mul]
    · push Not at hne
      exact ownTermKept_of_constant hne _
  · obtain ⟨B₀, hB₀⟩ := hR.loops_le p
    obtain ⟨B₁, hB₁⟩ := hR.factor_ge p
    have hP : canonicalReflWiredPUV (embedLoopPoly4D p) = 4 + 2 * loopOrder p +
        (canonicalReflWiredPUV (embedLoopPoly4D p) - (4 + 2 * loopOrder p)) :=
      (Nat.add_sub_of_le (loopOrder_le p)).symm
    refine ⟨1 + ((Fintype.card SignedPerm4 : ℝ) + (Fintype.card SignedPerm4 : ℝ) *
      (B₀ + 16 ^ loopOrder p *
        ((killingRatio L₂)⁻¹ / (384 * charPlaq SU2Group su2FundRep 1) * B₁))),
      fun m ↦ ?_⟩
    have hκ : |lapCoefficient L₂ ℓ_conf M (loopOrder p)
        (loopMultiplier ℓ_conf M R.loopFactor p m) (cl p m) m| ≤
          (killingRatio L₂)⁻¹ / (384 * charPlaq SU2Group su2FundRep 1) * B₁ := by
      have hZ : loopMultiplier ℓ_conf M R.loopFactor p m = R.loopFactor p m *
          (twoLoopSpacing ℓ_conf M m)⁻¹ ^ (4 + 2 * loopOrder p +
            (canonicalReflWiredPUV (embedLoopPoly4D p) - (4 + 2 * loopOrder p))) :=
        congrArg (fun k ↦ R.loopFactor p m * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ k) hP
      rw [hZ]
      exact abs_lapCoefficient_le L₂ ℓ_conf M _ _ (R.loopFactor_pos p m) (hcl p m) (ha m) (hB₁ m)
    have h1 : ((tunedLoopSubValid p (withEntries R.loopSub
        (loopLapEntry ℓ_conf M R.loopFactor cl) p m)).map fun r ↦ |r.1|).sum ≤
          B₀ + 16 ^ loopOrder p *
            ((killingRatio L₂)⁻¹ / (384 * charPlaq SU2Group su2FundRep 1) * B₁) := by
      refine (sum_filter_map_le _ (fun r : ℝ × ClosedLoopPoly4D ↦ |r.1|)
        (fun r ↦ abs_nonneg r.1) _).trans ?_
      change ((R.loopSub p m ++ lapLoops (loopOrder p) (lapCoefficient L₂ ℓ_conf M (loopOrder p)
        (loopMultiplier ℓ_conf M R.loopFactor p m) (cl p m) m)).map fun r ↦ |r.1|).sum ≤ _
      rw [List.map_append, List.sum_append, sum_abs_lapLoops]
      exact add_le_add (hB₀ m) (mul_le_mul_of_nonneg_left hκ (pow_nonneg (by norm_num) _))
    have hcard : (0 : ℝ) ≤ (Fintype.card SignedPerm4 : ℝ) := Nat.cast_nonneg _
    refine (sum_abs_loopRow p _).trans_le ?_
    linarith [mul_le_mul_of_nonneg_left h1 hcard]

/-- The one entry of the power 0 of the Laplacian has the coefficient 1. -/
private lemma lapLoops_zero_nonneg {r : ℝ × ClosedLoopPoly4D} (hr : r ∈ lapLoops 0 1) :
    0 ≤ r.1 := by
  unfold lapLoops at hr
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  have hs' : s = (1, 0) := List.mem_singleton.mp hs
  rw [hs']
  exact mul_nonneg zero_le_one zero_le_one

/-- **THE CONDITIONS HOLD FOR SUBTRACTIONS OF EITHER SIGN WITH OTHER NUMBERS OF PLAQUETTES.** At a
word the entries with as many plaquettes in two different directions as the word have coefficients
of at least 0, and all others are free. At the loop monomial of a word the entries are loop
monomials of words, with the same condition; at a loop monomial of no family the coefficients may
also be at least 0 at every entry. The coefficients of every monomial have one bound for all levels,
and the factors are at least a constant times the power of the spacing that the entries of the
Laplacian need. -/
theorem keepsOwnTerms_of_subtractions {R : RowData} {ℓ_conf : ℝ} {M : ℕ} [NeZero M] {K : ℕ → ℕ}
    (hw : ∀ (w : DisplacedPlaqMonomial4D) (m : ℕ), properCount w ≠ 0 →
      ∀ r ∈ R.polySub w m, properCount r.2 = properCount w → 0 ≤ r.1)
    (hw_le : ∀ w : DisplacedPlaqMonomial4D, ∃ B : ℝ, ∀ m : ℕ,
      ((R.polySub w m).map fun r ↦ |r.1|).sum ≤ B)
    (hl : ∀ (p : ClosedLoopPoly4D) (m : ℕ),
      ((¬ ∃ i, famLoop i = p) ∧ ∀ r ∈ R.loopSub p m, 0 ≤ r.1) ∨
        ∃ w, p = plaqLoops w ∧ properCount w ≠ 0 ∧ ∀ r ∈ R.loopSub p m, ∃ v, r.2 = plaqLoops v ∧
          (properCount v = properCount w → 0 ≤ r.1))
    (hl_le : ∀ p : ClosedLoopPoly4D, ∃ B : ℝ, ∀ m : ℕ,
      ((R.loopSub p m).map fun r ↦ |r.1|).sum ≤ B)
    (hf : ∀ p : ClosedLoopPoly4D, ∃ B : ℝ, ∀ m : ℕ, twoLoopSpacing ℓ_conf M m ^
      (canonicalReflWiredPUV (embedLoopPoly4D p) - (4 + 2 * loopOrder p)) ≤
        B * R.loopFactor p m) : KeepsOwnTerms R ℓ_conf M K where
  words := hw
  words_le := hw_le
  loops := by
    intro p m hne
    rcases hl p m with ⟨h, h0⟩ | ⟨w, rfl, hw0, h0⟩
    · rw [loopOrder_of_ne h]
      refine ownSumNotCancelled_of_nonneg hne fun r hr ↦ ?_
      rcases List.mem_append.mp hr with h' | h'
      · exact h0 r (List.mem_filter.mp h').1
      · exact lapLoops_zero_nonneg h'
    · refine ownSumNotCancelled_of_plaqLoops hw0 fun r hr ↦ ?_
      rcases List.mem_append.mp hr with h' | h'
      · exact h0 r (List.mem_filter.mp h').1
      · obtain ⟨v, hv, h1⟩ := lapLoops_entry h'
        by_cases hfam : ∃ i, famLoop i = plaqLoops w
        · obtain ⟨i, hi⟩ := hfam
          have h2 : 0 < i.1 := Nat.zero_lt_of_lt i.2.2
          have h3 := properCount_eq_of_plaqLoops (hi.symm.trans (famLoop_eq_plaqLoops i)) hw0
          rw [properCount_famWord] at h3
          exact ⟨v, hv, fun h4 ↦ absurd (h1.symm.trans (h4.trans h3)) (by omega)⟩
        · rw [loopOrder_of_ne hfam] at h'
          exact ⟨v, hv, fun _ ↦ lapLoops_zero_nonneg h'⟩
  loops_le := hl_le
  factor_ge := hf

open Classical in
/-- **THE ROWS OF THE CENTRED WORDS.** The data `R` with the subtractions of the centred word at
every word and at the loop monomial of every word, at numbers `mu m` of every level. -/
def centredRows (R : RowData) (mu : ℕ → (Fin 4 → ℤ) × Fin 4 × Fin 4 → ℝ) : RowData :=
  { R with
    polySub := fun w m ↦ centredSubs (mu m) w
    loopSub := fun p m ↦ if h : ∃ w, p = plaqLoops w ∧ properCount w ≠ 0 then
      (centredSubs (mu m) h.choose).map fun r ↦ (r.1, plaqLoops r.2) else [] }

/-- The list at the loop monomial of a word. -/
theorem centredRows_loopSub {R : RowData} {mu : ℕ → (Fin 4 → ℤ) × Fin 4 × Fin 4 → ℝ}
    {p : ClosedLoopPoly4D} {m : ℕ} (h : ∃ w, p = plaqLoops w ∧ properCount w ≠ 0) :
    (centredRows R mu).loopSub p m =
      (centredSubs (mu m) h.choose).map fun r ↦ (r.1, plaqLoops r.2) := by
  dsimp only [centredRows]
  exact dite_eq_left h

/-- The list at every other loop monomial is empty. -/
theorem centredRows_loopSub_of_not {R : RowData} {mu : ℕ → (Fin 4 → ℤ) × Fin 4 × Fin 4 → ℝ}
    {p : ClosedLoopPoly4D} {m : ℕ} (h : ¬ ∃ w, p = plaqLoops w ∧ properCount w ≠ 0) :
    (centredRows R mu).loopSub p m = [] := by
  dsimp only [centredRows]
  exact dite_eq_right h

/-- The coefficients at a loop monomial have one bound for all levels. -/
theorem sum_abs_centredRows_loopSub_le {R : RowData}
    {mu : ℕ → (Fin 4 → ℤ) × Fin 4 × Fin 4 → ℝ} {B : ℝ} (hB : 1 ≤ B)
    (hmu : ∀ m it, |mu m it| ≤ B) (p : ClosedLoopPoly4D) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      (((centredRows R mu).loopSub p m).map fun r ↦ |r.1|).sum ≤ C := by
  by_cases h : ∃ w, p = plaqLoops w ∧ properCount w ≠ 0
  · refine ⟨flatFactor h.choose * (2 * B) ^ properCount h.choose,
      mul_nonneg (flatFactor_pos _).le (pow_nonneg (by linarith) _), fun m ↦ ?_⟩
    rw [centredRows_loopSub h, List.map_map]
    exact sum_abs_centredSubs_le hB (hmu m) h.choose
  · refine ⟨0, le_rfl, fun m ↦ ?_⟩
    rw [centredRows_loopSub_of_not h]
    exact le_rfl

/-- The rows of the centred words have polynomial bounds where the data has them. -/
theorem centredRows_polyBounded {R : RowData} {a_lat : ℕ → ℝ} {d_aux : ℕ}
    (hR : R.PolyBounded a_lat d_aux) {mu : ℕ → (Fin 4 → ℤ) × Fin 4 × Fin 4 → ℝ} {B : ℝ}
    (hB : 1 ≤ B) (hmu : ∀ m it, |mu m it| ≤ B) :
    (centredRows R mu).PolyBounded a_lat d_aux where
  polySub_le w := by
    refine ⟨flatFactor w * (2 * B) ^ properCount w, 0,
      mul_nonneg (flatFactor_pos w).le (pow_nonneg (by linarith) _), fun m ↦ ?_⟩
    rw [pow_zero, mul_one]
    exact sum_abs_centredSubs_le hB (hmu m) w
  loopSub_le p := by
    obtain ⟨C, hC, h⟩ := sum_abs_centredRows_loopSub_le (R := R) hB hmu p
    refine ⟨C, 0, hC, fun m ↦ ?_⟩
    rw [pow_zero, mul_one]
    exact h m
  loopFactor_le := hR.loopFactor_le
  aux_le := hR.aux_le

/-- **THE ROWS OF THE CENTRED WORDS KEEP THEIR OWN TERMS**, for all numbers `mu` with one bound for
all levels and all plaquettes, which the mean values of the plaquettes have: the conditions hold for
these lists, and what is left to ask is the bound of the factors of the loop monomials. -/
theorem keepsOwnTerms_centredRows {R : RowData} {mu : ℕ → (Fin 4 → ℤ) × Fin 4 × Fin 4 → ℝ} {B : ℝ}
    (hB : 1 ≤ B) (hmu : ∀ m it, |mu m it| ≤ B) {ℓ_conf : ℝ} {M : ℕ} [NeZero M] (K : ℕ → ℕ)
    (hf : ∀ p : ClosedLoopPoly4D, ∃ C : ℝ, ∀ m : ℕ, twoLoopSpacing ℓ_conf M m ^
      (canonicalReflWiredPUV (embedLoopPoly4D p) - (4 + 2 * loopOrder p)) ≤
        C * R.loopFactor p m) : KeepsOwnTerms (centredRows R mu) ℓ_conf M K := by
  refine keepsOwnTerms_of_subtractions (fun w m _ r hr h ↦ ?_)
    (fun w ↦ ⟨flatFactor w * (2 * B) ^ properCount w,
      fun m ↦ sum_abs_centredSubs_le hB (hmu m) w⟩) (fun p m ↦ ?_)
    (fun p ↦ (sum_abs_centredRows_loopSub_le (R := R) hB hmu p).imp fun _ h ↦ h.2) hf
  · have hr' : r ∈ centredSubs (mu m) w := hr
    exact absurd h (centredSubs_entry hr').2.ne
  · by_cases h : ∃ w, p = plaqLoops w ∧ properCount w ≠ 0
    · refine Or.inr ⟨h.choose, h.choose_spec.1, h.choose_spec.2, fun r hr ↦ ?_⟩
      rw [centredRows_loopSub h] at hr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
      exact ⟨q.2, rfl, fun h' ↦ absurd h' (centredSubs_entry hq).2.ne⟩
    · refine Or.inl ⟨fun ⟨i, hi⟩ ↦ h ⟨famWord i, hi.symm.trans (famLoop_eq_plaqLoops i), ?_⟩,
        fun r hr ↦ ?_⟩
      · rw [properCount_famWord]
        exact Nat.succ_ne_zero _
      · rw [centredRows_loopSub_of_not h] at hr
        cases hr

/-- The conditions at empty free lists: they read the factors alone, which have a positive lower
bound at every loop monomial. -/
theorem keepsOwnTerms_of_empty {R : RowData} {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M : ℕ} [NeZero M]
    (K : ℕ → ℕ) (hw : ∀ (w : DisplacedPlaqMonomial4D) (m : ℕ), R.polySub w m = [])
    (hl : ∀ (p : ClosedLoopPoly4D) (m : ℕ), R.loopSub p m = [])
    (hf : ∀ p : ClosedLoopPoly4D, ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, c ≤ R.loopFactor p m) :
    KeepsOwnTerms R ℓ_conf M K := by
  have ha := (twoLoopSpacing_properties hℓ (NeZero.pos M)).1
  refine keepsOwnTerms_of_subtractions (fun w m _ r hr ↦ ?_) (fun w ↦ ⟨0, fun m ↦ ?_⟩)
    (fun p m ↦ ?_) (fun p ↦ ⟨0, fun m ↦ ?_⟩) fun p ↦ ?_
  · rw [hw w m] at hr
    cases hr
  · rw [hw w m]
    exact le_rfl
  · by_cases h : ∃ i, famLoop i = p
    · obtain ⟨i, rfl⟩ := h
      refine Or.inr ⟨famWord i, famLoop_eq_plaqLoops i, ?_, fun r hr ↦ ?_⟩
      · rw [properCount_famWord]
        exact Nat.succ_ne_zero _
      · rw [hl _ m] at hr
        cases hr
    · refine Or.inl ⟨h, fun r hr ↦ ?_⟩
      rw [hl p m] at hr
      cases hr
  · rw [hl p m]
    exact le_rfl
  · obtain ⟨c, hc, h⟩ := hf p
    refine ⟨twoLoopSpacing ℓ_conf M 0 ^
      (canonicalReflWiredPUV (embedLoopPoly4D p) - (4 + 2 * loopOrder p)) / c, fun m ↦ ?_⟩
    calc twoLoopSpacing ℓ_conf M m ^
          (canonicalReflWiredPUV (embedLoopPoly4D p) - (4 + 2 * loopOrder p))
        ≤ twoLoopSpacing ℓ_conf M 0 ^
          (canonicalReflWiredPUV (embedLoopPoly4D p) - (4 + 2 * loopOrder p)) :=
          pow_le_pow_left₀ (ha m).le (twoLoopSpacing_le_first hℓ M m) _
      _ = twoLoopSpacing ℓ_conf M 0 ^
          (canonicalReflWiredPUV (embedLoopPoly4D p) - (4 + 2 * loopOrder p)) / c * c :=
          (div_mul_cancel₀ _ hc.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (h m) (div_nonneg (pow_nonneg (ha 0).le _) hc.le)

/-- **CONTROL: THE ROW THAT IS ZERO.** The wired tower of root 2768 has at the loops of the families
the list that takes the monomial away and adds nothing; the clause refuses it, for every data and
every torus. -/
theorem wired_row_refused (S : ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D))
    (T0 : CurvatureRenormTower4D) (n m : ℕ) (i : Σ D : ℕ, Fin D) :
    ¬ OwnTermKept (loopFn su2FundRep (cube4 n)) (famLoop i) (wiredLoopMix S T0 (famLoop i) m) := by
  have h1 : famLoop i ≠ shiftLoop (famLoop i).dropLast := by
    intro h
    have h2 : emptyTrace ∈ famLoop i := by
      rw [h]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    have h3 := List.eq_of_mem_replicate h2
    exact List.cons_ne_nil _ _
      (congrArg (fun t : (Fin 4 → ℤ) × List (Fin 4 × Bool) × Bool ↦ t.2.1) h3).symm
  have h4 : wiredLoopMix S T0 (famLoop i) m = [(-1, famLoop i)] := by
    unfold wiredLoopMix
    rw [ite_eq_right h1, ite_eq_right (famLoop_not_head i)]
  rw [h4]
  exact not_ownTermKept_zero_row (famLoop_not_constant n i)

end Tower

end

end Aperanton.RowsOfTheTowerOfSU2KeepTheirOwnTerms4D
