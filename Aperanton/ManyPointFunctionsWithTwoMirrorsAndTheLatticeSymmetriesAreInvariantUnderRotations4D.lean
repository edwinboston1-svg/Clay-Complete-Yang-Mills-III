/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TurnsOfAFunctionOfLabelledPlacesOfThePlaneWithTwoMirrors4D
import Aperanton.ChainOfSmearedInsertionsGainsHalfTheTransverseDimensionForEach4D
import Aperanton.O4InvarianceOfAManyPointFunctionFromTheWordsOfTheSemigroupOfOneDirection4D

/-!
# Many-point functions with two mirrors and the symmetries of the lattice are invariant under `O(4)`

Namespace `Aperanton.FamilyWithTwoMirrors4D`.

* `sum_mean_nonneg`: THE MEAN OF A KERNEL WITH POSITIVE SUMS: kernels between the points of finitely
  many spaces whose sums over all pairs of finitely many points are nonnegative have a nonnegative
  sum of their means over two independent points (`N` independent points, the sum over the pairs,
  and `N → ∞`).
* `MirrorFamily H s K₀`: a function `H k` of `k` points of the four-space for every `k`: continuous
  at the configurations of pairwise distinct points; one at no point; invariant under the moves of
  the space, the signed permutations of the axes and the order of the points; with positive sums
  over the pairs of words in the mirror of the time and in the mirror of the exchange of the time
  and the first axis; and at most `K₀ ^ k` times the product over the points of
  `1 + ∑ |x_i - x_j| ^ (-s)`.
* `Patch`, `mean`, `onList`: the means of `H` as every point moves across the plane of the time and
  the first axis with a law of bounded density; a function of the finite lists of places of the
  plane with labels.
* `MirrorFamily.oneMirror_zero`, `MirrorFamily.oneMirror_eighth`: this function and its turn by an
  eighth of a turn are functions with one mirror (`OneMirror`), an insertion costing `s - 1` powers
  of its spread.
* `MirrorFamily.rotation_invariant`: THE STATEMENT: with `3 < s < 5` every `H k` is invariant under
  `O(4)` at every configuration of pairwise distinct points.

FROM WHICH HYPOTHESES: the fields of `MirrorFamily` and `3 < s < 5`. No continuous symmetry is among
them, and no analyticity.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: only `s < 5` enters, by the four powers of
`turn_of_two_mirrors` and the one power that the mean over the two transverse coordinates gains; a
field of dimension four has `s = 4`, and every `s` in `(4, 5)` holds its logarithms.

THE CONTROLS: the function that is one at every configuration is a `MirrorFamily` with `K₀ = 1` and
is invariant; the product over the axes of the functions `exp (- |x_μ|)` has the mirror of the time
in every axis and the symmetries of the lattice and is not invariant: the field `exch` is what it
does not have.

THE FIELD IT WORKS TOWARDS: the invariance of the limits of the correlators under `O(4)`
(`InvariantLimits` of `MidpointClauseIsTheInvarianceOfTheLimitsOfTheCorrelators4D`) at every number
of points, and with it the midpoint clause of the premise `h2A` of the end theorems.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal

namespace Aperanton.FamilyWithTwoMirrors4D

open Aperanton.ClayYangMillsDefs (Spacetime4 SpacetimeN o4EquivN)
open Aperanton.LatticeGroup4D Aperanton.LatticeGroup4D.SignedPerm4
open Aperanton.TurnFromTwoMirrors4D Aperanton.PlaneFamily4D
open Aperanton.ChainOfSmearedInsertions4D
open Aperanton.ContinuumO4Restoration4D (rot01Orthogonal closedSubmonoid_perm_and_rot01_eq_top)
open Aperanton.RotationInvarianceOfAManyPointFunctionAtEverySeparationFromShortSeparations4D
  (rotPt rotPlane rotPt_fst rotPt_snd rotPt_of_ne rotPlane_injective)
open Aperanton.O4InvarianceOfAManyPointFunctionAtEverySeparationFromOneTurnAtShortSeparations4D
  (symmetrySubmonoid mem_symmetrySubmonoid isClosed_symmetrySubmonoid o4EquivN_rot01Orthogonal)
open Aperanton.O4InvarianceOfAManyPointFunctionFromTheWordsOfTheSemigroupOfOneDirection4D
  (o4EquivN_ofPerm)

noncomputable section

/-! ## 1. The mean of a kernel over independent points -/

section Samples

open ProbabilityTheory

variable {X : Type*} [Fintype X] {Ω : X → Type*} [∀ x, MeasurableSpace (Ω x)]
  (P : ∀ x, Measure (Ω x)) [∀ x, IsProbabilityMeasure (P x)]

/-- The law of two coordinates, each of another one of `N` independent points. -/
lemma law_of_two {N : ℕ} {p q : Fin N} (hpq : p ≠ q) (x y : X) :
    (Measure.pi fun _ : Fin N ↦ Measure.pi P).map (fun w ↦ (w p x, w q y))
      = (P x).prod (P y) := by
  have h1 : ∀ (r : Fin N) (z : X),
      (Measure.pi fun _ : Fin N ↦ Measure.pi P).map (fun w ↦ w r z) = P z := fun r z ↦
    ((measurePreserving_eval P z).comp
      (measurePreserving_eval (fun _ : Fin N ↦ Measure.pi P) r)).map_eq
  have hi : iIndepFun (fun (r : Fin N) (w : Fin N → ∀ z, Ω z) ↦ w r)
      (Measure.pi fun _ : Fin N ↦ Measure.pi P) :=
    iIndepFun_pi (X := fun (_ : Fin N) (ω : ∀ z, Ω z) ↦ ω) fun _ ↦ aemeasurable_id
  have h2 := (hi.indepFun hpq).comp (measurable_pi_apply x) (measurable_pi_apply y)
  have m : ∀ (r : Fin N) (z : X), Measurable fun w : Fin N → ∀ z, Ω z ↦ w r z := fun r z ↦
    (measurable_pi_apply z).comp (measurable_pi_apply r)
  exact ((indepFun_iff_map_prod_eq_prod_map_map (m p x).aemeasurable (m q y).aemeasurable).mp
    h2).trans (congrArg₂ Measure.prod (h1 p x) (h1 q y))

/-- **THE MEAN OF A KERNEL WITH POSITIVE SUMS**: kernels between the points of finitely many spaces
    whose sums over all pairs of finitely many points are nonnegative have a nonnegative sum of
    their means over two independent points. -/
theorem sum_mean_nonneg (K : ∀ x y, Ω x → Ω y → ℝ)
    (hK : ∀ x y, Measurable fun ab : Ω x × Ω y ↦ K x y ab.1 ab.2) {C : X → X → ℝ}
    (hC : ∀ x y a b, |K x y a b| ≤ C x y)
    (hpos : ∀ (N : ℕ) (w : Fin N → ∀ x, Ω x),
      0 ≤ ∑ p, ∑ q, ∑ x, ∑ y, K x y (w p x) (w q y)) :
    0 ≤ ∑ x, ∑ y, ∫ ab, K x y ab.1 ab.2 ∂((P x).prod (P y)) := by
  obtain ⟨I, hI⟩ : ∃ I, I = ∑ x, ∑ y, ∫ ab, K x y ab.1 ab.2 ∂((P x).prod (P y)) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = ∑ x, ∑ y, C x y := ⟨_, rfl⟩
  rw [← hI]
  have m : ∀ {N : ℕ} (p q : Fin N) (x y : X),
      Measurable fun w : Fin N → ∀ z, Ω z ↦ (w p x, w q y) := fun p q x y ↦
    ((measurable_pi_apply x).comp (measurable_pi_apply p)).prodMk
      ((measurable_pi_apply y).comp (measurable_pi_apply q))
  have hint : ∀ {N : ℕ} (p q : Fin N) (x y : X),
      Integrable (fun w : Fin N → ∀ z, Ω z ↦ K x y (w p x) (w q y))
        (Measure.pi fun _ : Fin N ↦ Measure.pi P) := fun p q x y ↦
    Integrable.of_bound ((hK x y).comp (m p q x y)).aestronglyMeasurable (C x y)
      (Eventually.of_forall fun w ↦ hC x y _ _)
  have hint2 : ∀ {N : ℕ} (p q : Fin N),
      Integrable (fun w : Fin N → ∀ z, Ω z ↦ ∑ x, ∑ y, K x y (w p x) (w q y))
        (Measure.pi fun _ : Fin N ↦ Measure.pi P) := fun p q ↦
    integrable_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ hint p q x y
  have hpair : ∀ {N : ℕ} (p q : Fin N),
      ∫ w, ∑ x, ∑ y, K x y (w p x) (w q y) ∂(Measure.pi fun _ : Fin N ↦ Measure.pi P)
        ≤ I + if p = q then c - I else 0 := by
    intro N p q
    by_cases h : p = q
    · rw [ite_eq_left h, add_sub_cancel]
      refine (integral_mono (hint2 p q) (integrable_const c) fun w ↦ ?_).trans (le_of_eq ?_)
      · change ∑ x, ∑ y, K x y (w p x) (w q y) ≤ c
        rw [hc]
        exact Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
          (le_abs_self _).trans (hC x y _ _)
      · rw [integral_const, probReal_univ, one_smul]
    · rw [ite_eq_right h, add_zero, hI,
        integral_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ hint p q x y]
      refine le_of_eq (Finset.sum_congr rfl fun x _ ↦ ?_)
      rw [integral_finsetSum _ fun y _ ↦ hint p q x y]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← law_of_two P h x y,
        integral_map (m p q x y).aemeasurable (hK x y).aestronglyMeasurable]
  have key : ∀ N : ℕ, 0 ≤ (N : ℝ) * (N * I + (c - I)) := by
    intro N
    calc 0 ≤ ∫ w, ∑ p, ∑ q, ∑ x, ∑ y, K x y (w p x) (w q y)
          ∂(Measure.pi fun _ : Fin N ↦ Measure.pi P) := integral_nonneg fun w ↦ hpos N w
      _ = ∑ p, ∑ q, ∫ w, ∑ x, ∑ y, K x y (w p x) (w q y)
          ∂(Measure.pi fun _ : Fin N ↦ Measure.pi P) := by
        rw [integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hint2 p q]
        exact Finset.sum_congr rfl fun p _ ↦ integral_finsetSum _ fun q _ ↦ hint2 p q
      _ ≤ ∑ p : Fin N, ∑ q : Fin N, (I + if p = q then c - I else 0) :=
        Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ hpair p q
      _ = (N : ℝ) * (N * I + (c - I)) := by
        have h : ∀ p : Fin N, ∑ q : Fin N, (I + if p = q then c - I else 0)
            = N * I + (c - I) := fun p ↦ by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ p)]
        rw [Finset.sum_congr rfl fun p _ ↦ h p, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨N, hN⟩ := exists_nat_gt (c / -I)
  have h2 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr N.succ_pos
  have h3 := (mul_nonneg_iff_of_pos_left h2).mp (key (N + 1))
  rw [div_lt_iff₀ (neg_pos.mpr hneg)] at hN
  push_cast at h3
  nlinarith [h3, hN]

end Samples

/-! ## 2. Means over points of the transverse plane -/

/-- the plane of the two axes across the plane of the time and the first axis -/
abbrev Tr : Type := Fin 2 → ℝ

/-- A mean over a product of laws, read at another set of indices. -/
lemma integral_pi_equiv {J J' : Type*} [Fintype J] [Fintype J'] (e : J ≃ J')
    (ν : J' → Measure Tr) [∀ j, IsProbabilityMeasure (ν j)] (F : (J' → Tr) → ℝ) :
    ∫ y, F y ∂Measure.pi ν
      = ∫ y : J → Tr, F (fun j' ↦ y (e.symm j')) ∂Measure.pi fun j ↦ ν (e j) := by
  have h := measurePreserving_piCongrLeft (α := fun _ : J' ↦ Tr) ν e
  rw [← h.integral_comp' F]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  refine congrArg F (funext fun j' ↦ ?_)
  obtain ⟨j, rfl⟩ := e.surjective j'
  exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : J' ↦ Tr) e y j).trans
    (congrArg y (e.symm_apply_apply j).symm)

lemma continuous_append {m n : ℕ} : Continuous fun ab : (Fin m → Tr) × (Fin n → Tr) ↦
    (Fin.append ab.1 ab.2 : Fin (m + n) → Tr) := by
  refine continuous_pi fun j ↦ ?_
  induction j using Fin.addCases with
  | left i =>
    simp only [Fin.append_left]
    exact (continuous_apply i).comp continuous_fst
  | right i =>
    simp only [Fin.append_right]
    exact (continuous_apply i).comp continuous_snd

/-- A mean over two blocks of points, one after the other. -/
lemma integral_pi_append {m n : ℕ} (ν : Fin (m + n) → Measure Tr)
    [∀ j, IsProbabilityMeasure (ν j)] (F : (Fin (m + n) → Tr) → ℝ) :
    ∫ y, F y ∂Measure.pi ν = ∫ ab, F (Fin.append ab.1 ab.2)
      ∂((Measure.pi fun i ↦ ν (Fin.castAdd n i)).prod
        (Measure.pi fun i ↦ ν (Fin.natAdd m i))) := by
  rw [integral_pi_equiv finSumFinEquiv ν F]
  have h := measurePreserving_sumPiEquivProdPi_symm (X := fun _ : Fin m ⊕ Fin n ↦ Tr)
    fun s ↦ ν (finSumFinEquiv s)
  rw [← h.integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun ab ↦ ?_)
  refine congrArg F (funext fun j ↦ ?_)
  change (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin m ⊕ Fin n ↦ Tr).symm ab
    (finSumFinEquiv.symm j) = Fin.append ab.1 ab.2 j
  induction j using Fin.addCases with
  | left i =>
    rw [Fin.append_left, finSumFinEquiv_symm_apply_castAdd]
    rfl
  | right i =>
    rw [Fin.append_right, finSumFinEquiv_symm_apply_natAdd]
    rfl

/-! ## 3. Places of the four-space over places of the plane -/

/-- the place whose time and first axis are read from `z`, with the transverse coordinates `y` -/
def pt (z : ℂ) (y : Tr) : Spacetime4 := ![z.re, z.im, y 0, y 1]

lemma continuous_pt : Continuous fun p : ℂ × Tr ↦ pt p.1 p.2 := by
  refine continuous_pi fun μ ↦ ?_
  fin_cases μ
  · exact Complex.continuous_re.comp continuous_fst
  · exact Complex.continuous_im.comp continuous_fst
  · exact (continuous_apply (0 : Fin 2)).comp continuous_snd
  · exact (continuous_apply (1 : Fin 2)).comp continuous_snd

lemma pt_sub (z z' : ℂ) (y y' : Tr) : pt z y - pt z' y' = pt (z - z') (y - y') := by
  funext μ
  fin_cases μ <;> rfl

lemma injective_pt {J : Type*} {z : J → ℂ} (hz : Function.Injective z) (y : J → Tr) :
    Function.Injective fun j ↦ pt (z j) (y j) := fun _ _ hij ↦
  hz (Complex.ext (congrFun hij 0) (congrFun hij 1))

/-- The lengths in the plane and across it, by the length in the space. -/
lemma norm_add_norm_le (z : ℂ) (y : Tr) : ‖z‖ + ‖y‖ ≤ 3 * ‖pt z y‖ := by
  have h0 : |z.re| ≤ ‖pt z y‖ := norm_le_pi_norm (pt z y) 0
  have h1 : |z.im| ≤ ‖pt z y‖ := norm_le_pi_norm (pt z y) 1
  have h2 : ‖y‖ ≤ ‖pt z y‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
    fin_cases i
    · exact norm_le_pi_norm (pt z y) 2
    · exact norm_le_pi_norm (pt z y) 3
  linarith [Complex.norm_le_abs_re_add_abs_im z]

lemma rpow_norm_pt_le {s : ℝ} (hs : 0 ≤ s) {z : ℂ} (hz : z ≠ 0) (y : Tr) :
    ‖pt z y‖ ^ (-s) ≤ 3 ^ s * (‖z‖ + ‖y‖) ^ (-s) := by
  have h0 : 0 < ‖z‖ + ‖y‖ := add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hz) (norm_nonneg y)
  have h1 : (‖z‖ + ‖y‖) / 3 ≤ ‖pt z y‖ := by linarith [norm_add_norm_le z y]
  refine (Real.rpow_le_rpow_of_nonpos (div_pos h0 (by norm_num)) h1
    (neg_nonpos.mpr hs)).trans (le_of_eq ?_)
  rw [Real.div_rpow h0.le (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
    div_inv_eq_mul, mul_comm]

/-- Finitely many positive numbers have a positive lower bound. -/
lemma exists_pos_le {J : Type*} [Finite J] {f : J → ℝ} (hf : ∀ j, 0 < f j) :
    ∃ t : ℝ, 0 < t ∧ ∀ j, t ≤ f j := by
  rcases isEmpty_or_nonempty J with h | h
  · exact ⟨1, one_pos, fun j ↦ (h.false j).elim⟩
  · obtain ⟨j₀, hj⟩ := Finite.exists_min f
    exact ⟨f j₀, hf j₀, hj⟩

lemma exists_sep_of_injective {J : Type*} [Finite J] {z : J → ℂ} (hz : Function.Injective z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j, i ≠ j → δ ≤ ‖z i - z j‖ := by
  obtain ⟨t, ht, h⟩ := exists_pos_le (J := {p : J × J // p.1 ≠ p.2})
    (f := fun p ↦ ‖z p.1.1 - z p.1.2‖) fun p ↦
      norm_pos_iff.mpr (sub_ne_zero.mpr (hz.ne p.2))
  exact ⟨t, ht, fun i j hij ↦ h ⟨(i, j), hij⟩⟩

lemma injective_of_sep {J : Type*} {z : J → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ i j, i ≠ j → δ ≤ ‖z i - z j‖) : Function.Injective z := by
  intro i j hij
  by_contra hne
  have h1 := h i j hne
  rw [hij, sub_self, norm_zero] at h1
  linarith

/-! ## 4. The family and its means over patches -/

/-- **A FAMILY OF MANY-POINT FUNCTIONS OF THE FOUR-SPACE WITH TWO MIRRORS**: for every `k` a
    function of `k` points, continuous at the configurations of pairwise distinct points, one at
    no point, invariant under the moves of the space, the signed permutations of the axes and the
    order of the points, with positive sums over the pairs of words in the mirror of the time (all
    times positive) and in the mirror of the exchange of the time and the first axis (all times
    ahead of the first axis), and at most `K₀ ^ k` times the product over the points of
    `1 + ∑ |x_i - x_j| ^ (-s)`. -/
structure MirrorFamily (H : ∀ k, SpacetimeN k → ℝ) (s K₀ : ℝ) : Prop where
  cont : ∀ (k : ℕ) (x : SpacetimeN k), Function.Injective x → ContinuousAt (H k) x
  zero : ∀ x : SpacetimeN 0, H 0 x = 1
  add : ∀ (k : ℕ) (x : SpacetimeN k) (v : Spacetime4), Function.Injective x →
    H k (fun i ↦ x i + v) = H k x
  act : ∀ (k : ℕ) (g : SignedPerm4) (x : SpacetimeN k), Function.Injective x →
    H k (fun i ↦ g • x i) = H k x
  perm : ∀ (k : ℕ) (π : Equiv.Perm (Fin k)) (x : SpacetimeN k), Function.Injective x →
    H k (fun i ↦ x (π i)) = H k x
  time : ∀ {I : Type} (S : Finset I) (κ : I → ℕ) (w : ∀ i, SpacetimeN (κ i)),
    (∀ i ∈ S, Function.Injective (w i)) → (∀ i ∈ S, ∀ l, 0 < w i l 0) → ∀ c : I → ℝ,
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, c i * c j
      * H (κ i + κ j) (Fin.append (fun l ↦ (reflAxis 0 • w i l : Spacetime4)) (w j))
  exch : ∀ {I : Type} (S : Finset I) (κ : I → ℕ) (w : ∀ i, SpacetimeN (κ i)),
    (∀ i ∈ S, Function.Injective (w i)) → (∀ i ∈ S, ∀ l, w i l 1 < w i l 0) → ∀ c : I → ℝ,
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, c i * c j * H (κ i + κ j)
      (Fin.append (fun l ↦ (ofPerm (Equiv.swap 0 1) • w i l : Spacetime4)) (w j))
  nonneg : 0 ≤ K₀
  bound : ∀ (k : ℕ) (x : SpacetimeN k), Function.Injective x →
    |H k x| ≤ K₀ ^ k * ∏ i, (1 + ∑ j ∈ Finset.univ.erase i, ‖x i - x j‖ ^ (-s))

/-- **A PATCH**: a law of a point of the transverse plane with a bounded density. -/
structure Patch where
  /-- the law -/
  ν : Measure Tr
  prob : IsProbabilityMeasure ν
  /-- the bound of the density -/
  M : ℝ
  nonneg : 0 ≤ M
  dom : ν ≤ ENNReal.ofReal M • volume

instance (i : Patch) : IsProbabilityMeasure i.ν := i.prob

/-- the mean of the function of `k` points over patches across the places `z` of the plane -/
def mean (H : ∀ k, SpacetimeN k → ℝ) (k : ℕ) (z : Fin k → ℂ) (i : Fin k → Patch) : ℝ :=
  ∫ y : Fin k → Tr, H k (fun j ↦ pt (z j) (y j)) ∂Measure.pi fun j ↦ (i j).ν

/-- the means as a function of the lists of places with patches -/
def onList (H : ∀ k, SpacetimeN k → ℝ) (l : List (ℂ × Patch)) : ℝ :=
  mean H l.length (fun j ↦ (l.get j).1) fun j ↦ (l.get j).2

/-- the bound at places at mutual distances of at least `δ` -/
def cap (s K₀ : ℝ) (k : ℕ) (δ : ℝ) : ℝ := K₀ ^ k * (1 + 3 ^ s * (k * δ ^ (-s))) ^ k

lemma fac_nonneg {J : Type*} [Fintype J] [DecidableEq J] {A s : ℝ} (hA : 0 ≤ A) {r : J → J → ℝ}
    (hr : ∀ i j, 0 ≤ r i j) (y : J → Tr) (i : J) : 0 ≤ fac A s r y i :=
  add_nonneg zero_le_one (mul_nonneg hA (Finset.sum_nonneg fun j _ ↦ wt_nonneg (hr i j) _))

lemma fac_le {J : Type*} [Fintype J] [DecidableEq J] {A s δ : ℝ} (hA : 0 ≤ A) (hs : 0 ≤ s)
    (hδ : 0 < δ) {r : J → J → ℝ} (hr : ∀ i j, i ≠ j → δ ≤ r i j) (y : J → Tr) (i : J) :
    fac A s r y i ≤ 1 + A * (Fintype.card J * δ ^ (-s)) := by
  have h1 : ∀ j ∈ Finset.univ.erase i,
      ChainOfSmearedInsertions4D.wt s (r i j) (y i - y j) ≤ δ ^ (-s) := fun j hj ↦ by
    have h2 := hr i j (Finset.ne_of_mem_erase hj).symm
    exact (wt_le hs (hδ.trans_le h2) _).trans
      (Real.rpow_le_rpow_of_nonpos hδ h2 (neg_nonpos.mpr hs))
  have h3 := Finset.sum_le_card_nsmul _ _ _ h1
  rw [nsmul_eq_mul] at h3
  have h4 : (((Finset.univ : Finset J).erase i).card : ℝ) ≤ Fintype.card J := by
    exact_mod_cast Finset.card_le_univ _
  have h5 := h3.trans (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hδ.le (-s)))
  have h6 := mul_le_mul_of_nonneg_left h5 hA
  unfold fac
  linarith

/-- The factors, read at another set of indices. -/
lemma prod_fac_equiv {J J' : Type*} [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']
    (e : J ≃ J') (A s : ℝ) (r : J' → J' → ℝ) (y : J → Tr) :
    ∏ j', fac A s r (fun j ↦ y (e.symm j)) j'
      = ∏ j, fac A s (fun i j ↦ r (e i) (e j)) y j := by
  rw [← Equiv.prod_comp e]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h : (Finset.univ : Finset J').erase (e i) = (Finset.univ.erase i).map e.toEmbedding := by
    ext j'
    obtain ⟨j, rfl⟩ := e.surjective j'
    simp
  unfold fac
  rw [h, Finset.sum_map]
  simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply]

namespace MirrorFamily

variable {H : ∀ k, SpacetimeN k → ℝ} {s K₀ : ℝ} (hH : MirrorFamily H s K₀)

include hH

/-- The values, read at another set of `k` indices. -/
lemma equiv {k k' : ℕ} (e : Fin k ≃ Fin k') {x : SpacetimeN k'} (hx : Function.Injective x) :
    H k (fun i ↦ x (e i)) = H k' x := by
  obtain rfl : k = k' := by simpa using Fintype.card_congr e
  exact hH.perm k e x hx

lemma abs_le (hs : 0 ≤ s) {k : ℕ} {z : Fin k → ℂ} (hz : Function.Injective z)
    (y : Fin k → Tr) : |H k (fun j ↦ pt (z j) (y j))|
      ≤ K₀ ^ k * ∏ i, fac (3 ^ s) s (fun i j ↦ ‖z i - z j‖) y i := by
  refine (hH.bound k _ (injective_pt hz y)).trans
    (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hH.nonneg k))
  refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_
  · exact add_nonneg zero_le_one (Finset.sum_nonneg fun j _ ↦
      Real.rpow_nonneg (norm_nonneg _) _)
  · unfold fac
    rw [Finset.mul_sum]
    refine add_le_add le_rfl (Finset.sum_le_sum fun j hj ↦ ?_)
    have hij : z i - z j ≠ 0 := sub_ne_zero.mpr (hz.ne (Finset.ne_of_mem_erase hj).symm)
    rw [pt_sub]
    exact rpow_norm_pt_le hs hij (y i - y j)

lemma abs_le_cap (hs : 0 ≤ s) {k : ℕ} {z : Fin k → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ i j, i ≠ j → δ ≤ ‖z i - z j‖) (y : Fin k → Tr) :
    |H k (fun j ↦ pt (z j) (y j))| ≤ cap s K₀ k δ := by
  have hA : (0 : ℝ) ≤ 3 ^ s := Real.rpow_nonneg (by norm_num) s
  refine (hH.abs_le hs (injective_of_sep hδ h) y).trans
    (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hH.nonneg k))
  refine (Finset.prod_le_prod₀ (fun i _ ↦ fac_nonneg hA (fun _ _ ↦ norm_nonneg _) y i)
    fun i _ ↦ fac_le hA hs hδ h y i).trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma continuous_transverse {k : ℕ} {z : Fin k → ℂ} (hz : Function.Injective z) :
    Continuous fun y : Fin k → Tr ↦ H k (fun j ↦ pt (z j) (y j)) := by
  refine continuous_iff_continuousAt.mpr fun y ↦ ?_
  have h : Continuous fun y : Fin k → Tr ↦ fun j ↦ pt (z j) (y j) :=
    continuous_pi fun j ↦ continuous_pt.comp
      ((continuous_const (y := z j)).prodMk (continuous_apply j))
  exact (hH.cont k _ (injective_pt hz y)).comp_of_eq h.continuousAt rfl

/-- The means at places at mutual distances of at least `δ`. -/
lemma abs_mean_le (hs : 0 ≤ s) {k : ℕ} {z : Fin k → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ i j, i ≠ j → δ ≤ ‖z i - z j‖) (i : Fin k → Patch) :
    |mean H k z i| ≤ cap s K₀ k δ := by
  have h1 := norm_integral_le_of_norm_le_const (μ := Measure.pi fun j ↦ (i j).ν)
    (f := fun y : Fin k → Tr ↦ H k fun j ↦ pt (z j) (y j)) (C := cap s K₀ k δ)
    (Eventually.of_forall fun y ↦ hH.abs_le_cap hs hδ h y)
  rwa [probReal_univ, mul_one] at h1

/-- The means are continuous along moving places that stay apart. -/
lemma tendsto_mean (hs : 0 ≤ s) {k : ℕ} {T : Type*} {L : Filter T} [L.IsCountablyGenerated]
    {z : T → Fin k → ℂ} {z₀ : Fin k → ℂ} (hz : Tendsto z L (𝓝 z₀)) {δ : ℝ} (hδ : 0 < δ)
    (hz₀ : ∀ i j, i ≠ j → δ ≤ ‖z₀ i - z₀ j‖)
    (hsep : ∀ᶠ t in L, ∀ i j, i ≠ j → δ ≤ ‖z t i - z t j‖) (i : Fin k → Patch) :
    Tendsto (fun t ↦ mean H k (z t) i) L (𝓝 (mean H k z₀ i)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ cap s K₀ k δ) ?_ ?_
    (integrable_const _) ?_
  · filter_upwards [hsep] with t ht
    exact (hH.continuous_transverse (injective_of_sep hδ ht)).aestronglyMeasurable
  · filter_upwards [hsep] with t ht
    exact Eventually.of_forall fun y ↦ hH.abs_le_cap hs hδ ht y
  · refine Eventually.of_forall fun y ↦ ?_
    refine (hH.cont k _ (injective_pt (injective_of_sep hδ hz₀) y)).tendsto.comp ?_
    exact tendsto_pi_nhds.mpr fun j ↦ (continuous_pt.tendsto (z₀ j, y j)).comp
      ((tendsto_pi_nhds.mp hz j).prodMk_nhds tendsto_const_nhds)

/-- The means, read at another set of `k` indices. -/
lemma mean_equiv {k k' : ℕ} (e : Fin k ≃ Fin k') {z : Fin k' → ℂ} (hz : Function.Injective z)
    (i : Fin k' → Patch) :
    mean H k (fun j ↦ z (e j)) (fun j ↦ i (e j)) = mean H k' z i := by
  unfold mean
  rw [integral_pi_equiv e fun j ↦ (i j).ν]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  have h := hH.equiv e (injective_pt hz fun j' ↦ y (e.symm j'))
  simpa only [e.symm_apply_apply] using h

omit hH in
lemma mean_congr {k : ℕ} {z z' : Fin k → ℂ}
    (h : ∀ y : Fin k → Tr, H k (fun j ↦ pt (z j) (y j)) = H k (fun j ↦ pt (z' j) (y j)))
    (i : Fin k → Patch) : mean H k z i = mean H k z' i :=
  integral_congr_ae (Eventually.of_forall fun y ↦ h y)

/-! ### The lists -/

lemma onList_ofFn {k : ℕ} {p : Fin k → ℂ × Patch} (hp : Function.Injective fun j ↦ (p j).1) :
    onList H (List.ofFn p) = mean H k (fun j ↦ (p j).1) fun j ↦ (p j).2 := by
  have hk : (List.ofFn p).length = k := List.length_ofFn
  rw [← hH.mean_equiv (finCongr hk) hp fun j ↦ (p j).2]
  unfold onList
  have e : ∀ j, (List.ofFn p).get j = p (finCongr hk j) := fun j ↦ List.get_ofFn p j
  simp only [e]

end MirrorFamily

lemma ofFn_get_map {A B : Type*} (l : List A) (f : A → B) :
    l.map f = List.ofFn fun j : Fin l.length ↦ f (l.get j) :=
  (List.ofFn_getElem_eq_map l f).symm

lemma injective_places {A : Type*} {l : List (ℂ × A)} (h : (l.map Prod.fst).Nodup) :
    Function.Injective fun j : Fin l.length ↦ (l.get j).1 := by
  rw [ofFn_get_map] at h
  exact List.nodup_ofFn.mp h

lemma injective_places_ofFn {A : Type*} {k : ℕ} {p : Fin k → ℂ × A}
    (h : ((List.ofFn p).map Prod.fst).Nodup) : Function.Injective fun j ↦ (p j).1 := by
  rw [List.map_ofFn] at h
  exact List.nodup_ofFn.mp h

namespace MirrorFamily

variable {H : ∀ k, SpacetimeN k → ℝ} {s K₀ : ℝ} (hH : MirrorFamily H s K₀)

include hH

lemma onList_nil : onList H [] = 1 := by
  unfold onList mean
  have h : (fun y : Fin ([] : List (ℂ × Patch)).length → Tr ↦
      H ([] : List (ℂ × Patch)).length fun j ↦
        pt (([] : List (ℂ × Patch)).get j).1 (y j)) = fun _ ↦ 1 := funext fun y ↦ hH.zero _
  rw [h, integral_const, probReal_univ, one_smul]

lemma onList_perm {l l' : List (ℂ × Patch)} (h : l.Perm l') (hl : (l.map Prod.fst).Nodup) :
    onList H l = onList H l' := by
  classical
  have hl' : (l'.map Prod.fst).Nodup := (h.map _).nodup_iff.mp hl
  have n1 : l.Nodup := hl.of_map _
  have n2 : l'.Nodup := hl'.of_map _
  obtain ⟨e, he⟩ : ∃ e : Fin l.length ≃ Fin l'.length, ∀ i, l'.get (e i) = l.get i := by
    refine ⟨(List.Nodup.getEquiv l n1).trans ((Equiv.subtypeEquivRight fun _ ↦ h.mem_iff).trans
      (List.Nodup.getEquiv l' n2).symm), fun i ↦ ?_⟩
    exact congrArg Subtype.val ((List.Nodup.getEquiv l' n2).apply_symm_apply
      ⟨l.get i, h.mem_iff.mp (List.get_mem _ _)⟩)
  have h1 := hH.mean_equiv e (injective_places hl') fun j ↦ (l'.get j).2
  simp only [he] at h1
  exact h1

/-- A symmetry of the functions of the places passes to the lists. -/
lemma onList_map {φ : ℂ → ℂ} (hφ : Function.Injective φ)
    (h : ∀ (k : ℕ) (z : Fin k → ℂ) (y : Fin k → Tr), Function.Injective z →
      H k (fun j ↦ pt (φ (z j)) (y j)) = H k (fun j ↦ pt (z j) (y j)))
    {l : List (ℂ × Patch)} (hl : (l.map Prod.fst).Nodup) :
    onList H (l.map fun p ↦ (φ p.1, p.2)) = onList H l := by
  have hz := injective_places hl
  rw [ofFn_get_map, hH.onList_ofFn (p := fun j ↦ (φ (l.get j).1, (l.get j).2)) (hφ.comp hz)]
  exact mean_congr (fun y ↦ h _ _ y hz) _

end MirrorFamily

/-! ## 5. The maps of the plane -/

lemma exp_ne_zero' (θ : ℝ) : Complex.exp (θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _

lemma norm_turned (θ : ℝ) (u v : ℂ) :
    ‖Complex.exp (θ * Complex.I) * u - Complex.exp (θ * Complex.I) * v‖ = ‖u - v‖ := by
  rw [← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma norm_mirror (u v : ℂ) : ‖-conj u - -conj v‖ = ‖u - v‖ := by
  rw [← neg_sub_neg, neg_neg, neg_neg, ← map_sub, RCLike.norm_conj, norm_sub_rev]

lemma pt_add_plane (z a : ℂ) (y : Tr) : pt (z + a) y = pt z y + pt a 0 := by
  funext μ
  fin_cases μ
  · rfl
  · rfl
  · exact (add_zero (y 0)).symm
  · exact (add_zero (y 1)).symm

lemma pt_mirror (z : ℂ) (y : Tr) : pt (-conj z) y = (reflAxis 0 • pt z y : Spacetime4) := by
  funext μ
  rw [reflAxis_smul]
  fin_cases μ
  · exact (Complex.neg_re _).trans (congrArg Neg.neg (Complex.conj_re z))
  · exact ((Complex.neg_im _).trans (congrArg Neg.neg (Complex.conj_im z))).trans (neg_neg _)
  · rfl
  · rfl

lemma pt_quarter (z : ℂ) (y : Tr) : pt (Complex.I * z) y
    = (reflAxis 0 • (ofPerm (Equiv.swap 0 1) • pt z y : Spacetime4) : Spacetime4) := by
  funext μ
  rw [reflAxis_smul, ofPerm_smul]
  fin_cases μ
  · exact Complex.I_mul_re z
  · exact Complex.I_mul_im z
  · rfl
  · rfl

/-- The mirror of the time, seen after a turn by an eighth: the mirror of the other diagonal. -/
lemma pt_diagonal (z : ℂ) (y : Tr) : pt (-(Complex.I * conj z)) y
    = (reflAxis 1 • (ofPerm (Equiv.swap 0 1) • (reflAxis 1 • pt z y : Spacetime4) :
        Spacetime4) : Spacetime4) := by
  funext μ
  rw [reflAxis_smul, ofPerm_smul, reflAxis_smul]
  fin_cases μ
  · refine (Complex.neg_re _).trans ?_
    rw [Complex.I_mul_re, Complex.conj_im, neg_neg]
    rfl
  · refine (Complex.neg_im _).trans ?_
    rw [Complex.I_mul_im, Complex.conj_re]
    rfl
  · rfl
  · rfl

/-! ## 6. A word in a mirror and a second word -/

/-- a word in the mirror of the time and a second word moved on by `a`, all turned by `θ` -/
def pairing (θ : ℝ) (l l' : List (ℂ × Patch)) (a : ℂ) :
    Fin (l.length + l'.length) → ℂ × Patch :=
  Fin.append (fun j ↦ turn θ (mir (l.get j))) fun j ↦ turn θ (mv a (l'.get j))

lemma ofFn_pairing (θ : ℝ) (l l' : List (ℂ × Patch)) (a : ℂ) :
    (l.map mir ++ l'.map (mv a)).map (turn θ) = List.ofFn (pairing θ l l' a) := by
  unfold pairing
  rw [List.ofFn_fin_append, List.map_append, List.map_map, List.map_map, ofFn_get_map l,
    ofFn_get_map l']
  rfl

lemma pairing_left (θ : ℝ) (l l' : List (ℂ × Patch)) (a : ℂ) (j : Fin l.length) :
    pairing θ l l' a (Fin.castAdd _ j) = turn θ (mir (l.get j)) := Fin.append_left _ _ j

lemma pairing_right (θ : ℝ) (l l' : List (ℂ × Patch)) (a : ℂ) (j : Fin l'.length) :
    pairing θ l l' a (Fin.natAdd _ j) = turn θ (mv a (l'.get j)) := Fin.append_right _ _ j

lemma pairing_snd (θ : ℝ) (l l' : List (ℂ × Patch)) (a : ℂ) :
    (fun j ↦ (pairing θ l l' a j).2) = fun j ↦ (pairing θ l l' 0 j).2 := by
  funext j
  induction j using Fin.addCases with
  | left j => rw [pairing_left, pairing_left]
  | right j =>
    rw [pairing_right, pairing_right]
    rfl

lemma continuous_pairing (θ : ℝ) (l l' : List (ℂ × Patch)) :
    Continuous fun a : ℂ ↦ fun j ↦ (pairing θ l l' a j).1 := by
  refine continuous_pi fun j ↦ ?_
  induction j using Fin.addCases with
  | left j =>
    simp only [pairing_left]
    exact continuous_const
  | right j =>
    simp only [pairing_right]
    change Continuous fun a : ℂ ↦ Complex.exp (θ * Complex.I) * ((l'.get j).1 + a)
    exact continuous_const.mul (continuous_const.add continuous_id)

/-- The places of a word in the mirror and of a second word moved on stay apart. -/
lemma exists_sep_pairing (θ : ℝ) {l l' : List (ℂ × Patch)} (h : IsWord l) (h' : IsWord l') :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℂ, 0 ≤ a.re → ∀ i j, i ≠ j →
      δ ≤ ‖(pairing θ l l' a i).1 - (pairing θ l l' a j).1‖ := by
  obtain ⟨δ₁, hp₁, h₁⟩ := exists_sep_of_injective (injective_places h.apart)
  obtain ⟨δ₂, hp₂, h₂⟩ := exists_sep_of_injective (injective_places h'.apart)
  obtain ⟨t, ht, h₃⟩ := exists_pos_le (f := fun j : Fin l.length ↦ (l.get j).1.re)
    fun j ↦ h.pos _ (List.get_mem _ _)
  have hL : ∀ (a : ℂ) (j : Fin l.length), (pairing θ l l' a (Fin.castAdd _ j)).1
      = Complex.exp (θ * Complex.I) * -conj (l.get j).1 := fun a j ↦ by
    rw [pairing_left]
    rfl
  have hR : ∀ (a : ℂ) (j : Fin l'.length), (pairing θ l l' a (Fin.natAdd _ j)).1
      = Complex.exp (θ * Complex.I) * ((l'.get j).1 + a) := fun a j ↦ by
    rw [pairing_right]
    rfl
  have hX : ∀ a : ℂ, 0 ≤ a.re → ∀ (i : Fin l.length) (j : Fin l'.length),
      t ≤ ‖-conj (l.get i).1 - ((l'.get j).1 + a)‖ := fun a ha i j ↦ by
    have h4 := h'.pos _ (List.get_mem l' j)
    refine (h₃ i).trans (le_trans ?_ (Complex.abs_re_le_norm _))
    rw [Complex.sub_re, Complex.neg_re, Complex.conj_re, Complex.add_re, abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    linarith
  refine ⟨min (min δ₁ δ₂) t, lt_min (lt_min hp₁ hp₂) ht, fun a ha i j hij ↦ ?_⟩
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      rw [hL, hL, norm_turned, norm_mirror]
      exact ((min_le_left _ _).trans (min_le_left _ _)).trans
        (h₁ i j fun e ↦ hij (congrArg _ e))
    | right j =>
      rw [hL, hR, norm_turned]
      exact (min_le_right _ _).trans (hX a ha i j)
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      rw [hL, hR, norm_turned, norm_sub_rev]
      exact (min_le_right _ _).trans (hX a ha j i)
    | right j =>
      rw [hR, hR, norm_turned, add_sub_add_right_eq_sub]
      exact ((min_le_left _ _).trans (min_le_right _ _)).trans
        (h₂ i j fun e ↦ hij (congrArg _ e))

lemma reflAxis_reflAxis (μ : Fin 4) (v : Spacetime4) :
    (reflAxis μ • (reflAxis μ • v : Spacetime4) : Spacetime4) = v := by
  funext ν
  rw [reflAxis_smul, reflAxis_smul]
  by_cases h : ν = μ
  · rw [ite_eq_left h, ite_eq_left h, neg_neg]
  · rw [ite_eq_right h, ite_eq_right h]

namespace MirrorFamily

variable {H : ∀ k, SpacetimeN k → ℝ} {s K₀ : ℝ} (hH : MirrorFamily H s K₀)

include hH

lemma onList_pairing (θ : ℝ) {l l' : List (ℂ × Patch)} (h : IsWord l) (h' : IsWord l') {a : ℂ}
    (ha : 0 ≤ a.re) : onList H ((l.map mir ++ l'.map (mv a)).map (turn θ))
      = mean H (l.length + l'.length) (fun j ↦ (pairing θ l l' a j).1)
        fun j ↦ (pairing θ l l' 0 j).2 := by
  obtain ⟨δ, hδ, hsep⟩ := exists_sep_pairing θ h h'
  rw [ofFn_pairing, hH.onList_ofFn (injective_of_sep hδ (hsep a ha)), pairing_snd]

lemma onList_pairing_zero (θ : ℝ) {l l' : List (ℂ × Patch)} (h : IsWord l) (h' : IsWord l') :
    onList H ((l.map mir ++ l').map (turn θ))
      = mean H (l.length + l'.length) (fun j ↦ (pairing θ l l' 0 j).1)
        fun j ↦ (pairing θ l l' 0 j).2 := by
  have h1 := hH.onList_pairing θ h h' (a := 0) (le_of_eq Complex.zero_re.symm)
  rwa [map_mv_zero] at h1

/-- The kernel of the means is a mean over the points of the two words. -/
lemma kern_eq_mean (θ : ℝ) (x y : Word Patch) :
    kern (fun l ↦ onList H (l.map (turn θ))) x y
      = ∫ ab : (Fin x.1.length → Tr) × (Fin y.1.length → Tr), H (x.1.length + y.1.length)
          (fun j ↦ pt (pairing θ x.1 y.1 0 j).1 (Fin.append ab.1 ab.2 j))
        ∂((Measure.pi fun j ↦ (x.1.get j).2.ν).prod
          (Measure.pi fun j ↦ (y.1.get j).2.ν)) := by
  refine (hH.onList_pairing_zero θ x.2 y.2).trans ?_
  unfold mean
  rw [integral_pi_append]
  have eL : (fun i ↦ (pairing θ x.1 y.1 0 (Fin.castAdd y.1.length i)).2.ν)
      = fun i ↦ (x.1.get i).2.ν := funext fun i ↦ by
    rw [pairing_left]
    rfl
  have eR : (fun i ↦ (pairing θ x.1 y.1 0 (Fin.natAdd x.1.length i)).2.ν)
      = fun i ↦ (y.1.get i).2.ν := funext fun i ↦ by
    rw [pairing_right]
    rfl
  rw [eL, eR]

/-- **THE POSITIVE SUMS PASS TO THE MEANS OVER PATCHES.** -/
theorem pos_of_mirror (hs : 0 ≤ s) {θ : ℝ} {R : Spacetime4 → Spacetime4} {D : Set Spacetime4}
    (h1 : ∀ (z : ℂ) (y : Tr), 0 < z.re → pt (Complex.exp (θ * Complex.I) * z) y ∈ D)
    (h2 : ∀ (z : ℂ) (y : Tr), pt (Complex.exp (θ * Complex.I) * -conj z) y
      = R (pt (Complex.exp (θ * Complex.I) * z) y))
    (hpos : ∀ {I : Type} (S : Finset I) (κ : I → ℕ) (w : ∀ i, SpacetimeN (κ i)),
      (∀ i ∈ S, Function.Injective (w i)) → (∀ i ∈ S, ∀ l, w i l ∈ D) → ∀ c : I → ℝ,
      0 ≤ ∑ i ∈ S, ∑ j ∈ S, c i * c j
        * H (κ i + κ j) (Fin.append (fun l ↦ R (w i l)) (w j)))
    (u : Word Patch →₀ ℝ) :
    0 ≤ ∑ x ∈ u.support, ∑ y ∈ u.support, u x * u y
      * kern (fun l ↦ onList H (l.map (turn θ))) x y := by
  have hb : ∀ x y : {x // x ∈ u.support}, ∃ C : ℝ, ∀ (a : Fin x.1.1.length → Tr)
      (b : Fin y.1.1.length → Tr), |u x.1 * u y.1 * H (x.1.1.length + y.1.1.length)
        (fun j ↦ pt (pairing θ x.1.1 y.1.1 0 j).1 (Fin.append a b j))| ≤ C := fun x y ↦ by
    obtain ⟨δ, hδ, hsep⟩ := exists_sep_pairing θ x.1.2 y.1.2
    refine ⟨|u x.1 * u y.1| * cap s K₀ (x.1.1.length + y.1.1.length) δ, fun a b ↦ ?_⟩
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hH.abs_le_cap hs hδ
      (hsep 0 (le_of_eq Complex.zero_re.symm)) (Fin.append a b)) (abs_nonneg _)
  choose C hC using hb
  have hm : ∀ x y : {x // x ∈ u.support},
      Measurable fun ab : (Fin x.1.1.length → Tr) × (Fin y.1.1.length → Tr) ↦
        u x.1 * u y.1 * H (x.1.1.length + y.1.1.length)
          (fun j ↦ pt (pairing θ x.1.1 y.1.1 0 j).1 (Fin.append ab.1 ab.2 j)) := fun x y ↦ by
    obtain ⟨δ, hδ, hsep⟩ := exists_sep_pairing θ x.1.2 y.1.2
    exact (((hH.continuous_transverse (injective_of_sep hδ
      (hsep 0 (le_of_eq Complex.zero_re.symm)))).comp continuous_append).measurable).const_mul _
  have hp : ∀ (N : ℕ) (w : Fin N → ∀ x : {x // x ∈ u.support}, Fin x.1.1.length → Tr),
      0 ≤ ∑ p, ∑ q, ∑ x : {x // x ∈ u.support}, ∑ y : {x // x ∈ u.support},
        u x.1 * u y.1 * H (x.1.1.length + y.1.1.length)
          (fun j ↦ pt (pairing θ x.1.1 y.1.1 0 j).1 (Fin.append (w p x) (w q y) j)) := by
    intro N w
    have h := hpos (I := Fin N × {x // x ∈ u.support}) Finset.univ (fun i ↦ i.2.1.1.length)
      (fun i j ↦ pt (Complex.exp (θ * Complex.I) * (i.2.1.1.get j).1) (w i.1 i.2 j))
      (fun i _ ↦ injective_pt ((mul_right_injective₀ (exp_ne_zero' θ)).comp
        (injective_places i.2.1.2.apart)) _)
      (fun i _ j ↦ h1 _ _ (i.2.1.2.pos _ (List.get_mem _ _))) fun i ↦ u i.2.1
    refine h.trans (le_of_eq ?_)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    refine ((Finset.sum_congr rfl fun x _ ↦ Fintype.sum_prod_type _).trans
      Finset.sum_comm).trans ?_
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun x _ ↦
      Finset.sum_congr rfl fun y _ ↦ ?_
    refine congrArg (u x.1 * u y.1 * H (x.1.1.length + y.1.1.length) ·) (funext fun j ↦ ?_)
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left, Fin.append_left, pairing_left, ← h2]
      rfl
    | right j =>
      rw [Fin.append_right, Fin.append_right, pairing_right]
      change _ = pt (Complex.exp (θ * Complex.I) * ((y.1.1.get j).1 + 0)) (w q y j)
      rw [add_zero]
  have key := sum_mean_nonneg (X := {x // x ∈ u.support}) (Ω := fun x ↦ Fin x.1.1.length → Tr)
    (fun x ↦ Measure.pi fun j ↦ (x.1.1.get j).2.ν)
    (fun x y a b ↦ u x.1 * u y.1 * H (x.1.1.length + y.1.1.length)
      (fun j ↦ pt (pairing θ x.1.1 y.1.1 0 j).1 (Fin.append a b j))) hm hC hp
  obtain ⟨g, hg⟩ : ∃ g : Word Patch → Word Patch → ℝ, ∀ x y, g x y
      = u x * u y * kern (fun l ↦ onList H (l.map (turn θ))) x y := ⟨_, fun _ _ ↦ rfl⟩
  have e1 : ∀ x y : {x // x ∈ u.support},
      ∫ ab : (Fin x.1.1.length → Tr) × (Fin y.1.1.length → Tr),
        u x.1 * u y.1 * H (x.1.1.length + y.1.1.length)
          (fun j ↦ pt (pairing θ x.1.1 y.1.1 0 j).1 (Fin.append ab.1 ab.2 j))
        ∂((Measure.pi fun j ↦ (x.1.1.get j).2.ν).prod
          (Measure.pi fun j ↦ (y.1.1.get j).2.ν)) = g x.1 y.1 := fun x y ↦ by
    rw [hg, integral_const_mul, hH.kern_eq_mean θ x.1 y.1]
  have e2 : ∑ x ∈ u.support, ∑ y ∈ u.support, g x y
      = ∑ x : {x // x ∈ u.support}, ∑ y : {x // x ∈ u.support}, g x.1 y.1 :=
    (Finset.sum_coe_sort u.support fun x ↦ ∑ y ∈ u.support, g x y).symm.trans
      (Finset.sum_congr rfl fun x _ ↦
        (Finset.sum_coe_sort u.support fun y ↦ g x.1 y).symm)
  have e3 : ∑ x ∈ u.support, ∑ y ∈ u.support, u x * u y
      * kern (fun l ↦ onList H (l.map (turn θ))) x y
        = ∑ x ∈ u.support, ∑ y ∈ u.support, g x y :=
    Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ (hg x y).symm
  rw [e3, e2]
  exact key.trans (le_of_eq (Finset.sum_congr rfl fun x _ ↦
    Finset.sum_congr rfl fun y _ ↦ e1 x y))

/-- The sums of the words in the mirror of the other diagonal. -/
lemma diagonal_pos {I : Type} (S : Finset I) (κ : I → ℕ) (w : ∀ i, SpacetimeN (κ i))
    (hw : ∀ i ∈ S, Function.Injective (w i)) (hD : ∀ i ∈ S, ∀ l, -(w i l 1) < w i l 0)
    (c : I → ℝ) : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, c i * c j * H (κ i + κ j)
      (Fin.append (fun l ↦ (reflAxis 1 • (ofPerm (Equiv.swap 0 1) •
        (reflAxis 1 • w i l : Spacetime4) : Spacetime4) : Spacetime4)) (w j)) := by
  have r0 : ∀ v : Spacetime4, (reflAxis 1 • v : Spacetime4) 0 = v 0 := fun v ↦ by
    rw [reflAxis_smul, ite_eq_right (by decide)]
  have r1 : ∀ v : Spacetime4, (reflAxis 1 • v : Spacetime4) 1 = -(v 1) := fun v ↦ by
    rw [reflAxis_smul, ite_eq_left rfl]
  have hv : ∀ i ∈ S, ∀ l, (reflAxis 1 • w i l : Spacetime4) 1
      < (reflAxis 1 • w i l : Spacetime4) 0 := fun i hi l ↦ by
    rw [r0, r1]
    exact hD i hi l
  have hi' : ∀ i ∈ S, Function.Injective fun l ↦ (reflAxis 1 • w i l : Spacetime4) :=
    fun i hi ↦ (MulAction.injective (reflAxis 1)).comp (hw i hi)
  have h := hH.exch S κ (fun i l ↦ (reflAxis 1 • w i l : Spacetime4)) hi' hv c
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_))
  have hinj : Function.Injective (Fin.append (fun l ↦ (ofPerm (Equiv.swap 0 1) •
      (reflAxis 1 • w i l : Spacetime4) : Spacetime4))
        fun l ↦ (reflAxis 1 • w j l : Spacetime4)) := by
    refine Fin.append_injective_iff.mpr ⟨(MulAction.injective _).comp (hi' i hi), hi' j hj,
      fun l l' e ↦ ?_⟩
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    rw [ofPerm_smul, Equiv.swap_apply_left] at e0
    rw [ofPerm_smul, Equiv.swap_apply_right] at e1
    linarith [hv i hi l, hv j hj l']
  refine congrArg (c i * c j * ·) ((hH.act _ (reflAxis 1) _ hinj).symm.trans
    (congrArg (H (κ i + κ j)) (funext fun l ↦ ?_)))
  induction l using Fin.addCases with
  | left l => rw [Fin.append_left, Fin.append_left]
  | right l => rw [Fin.append_right, Fin.append_right, reflAxis_reflAxis]

end MirrorFamily

/-! ## 7. Chains of new letters -/

/-- the word with `n` new letters, as a function of its places -/
def chainWord (i : Patch) (q : ℝ) (l : List (ℂ × Patch)) (n : ℕ) :
    Fin (n + l.length) → ℂ × Patch :=
  Fin.append (fun k : Fin n ↦ ((((2 * ((k : ℕ) : ℝ) + 1) * q : ℝ) : ℂ), i))
    fun j ↦ mv ((2 * n * q : ℝ) : ℂ) (l.get j)

lemma iterate_ins (i : Patch) (q : ℝ) (l : List (ℂ × Patch)) (n : ℕ) :
    (PlaneFamily4D.ins i q)^[n] l = List.ofFn (chainWord i q l n) := by
  have h : (PlaneFamily4D.ins i q)^[n] l
      = List.ofFn (fun k : Fin n ↦ ((((2 * ((k : ℕ) : ℝ) + 1) * q : ℝ) : ℂ), i))
        ++ l.map (mv ((2 * n * q : ℝ) : ℂ)) := by
    induction n with
    | zero =>
      have h0 : ((2 * ((0 : ℕ) : ℝ) * q : ℝ) : ℂ) = 0 := by
        rw [Nat.cast_zero, mul_zero, zero_mul, Complex.ofReal_zero]
      rw [Function.iterate_zero, id_eq, List.ofFn_zero, List.nil_append, h0, map_mv_zero]
    | succ n ih =>
      have h0 : ((((2 * (((0 : Fin (n + 1)) : ℕ) : ℝ) + 1) * q : ℝ) : ℂ), i) = ((q : ℂ), i) := by
        rw [Fin.val_zero, Nat.cast_zero, mul_zero, zero_add, one_mul]
      have h1 : ((mv (2 * (q : ℂ)) : ℂ × Patch → ℂ × Patch) ∘
            fun k : Fin n ↦ ((((2 * ((k : ℕ) : ℝ) + 1) * q : ℝ) : ℂ), i))
          = fun k : Fin n ↦ ((((2 * ((k.succ : ℕ) : ℝ) + 1) * q : ℝ) : ℂ), i) := by
        funext k
        refine Prod.ext ?_ rfl
        change (((2 * ((k : ℕ) : ℝ) + 1) * q : ℝ) : ℂ) + 2 * (q : ℂ)
          = (((2 * ((k.succ : ℕ) : ℝ) + 1) * q : ℝ) : ℂ)
        rw [Fin.val_succ]
        push_cast
        ring
      have h2 : ((2 * n * q : ℝ) : ℂ) + 2 * (q : ℂ) = ((2 * ((n + 1 : ℕ) : ℝ) * q : ℝ) : ℂ) := by
        push_cast
        ring
      rw [Function.iterate_succ_apply', ih]
      unfold PlaneFamily4D.ins
      rw [List.map_append, map_mv_mv, List.ofFn_succ, List.cons_append, List.map_ofFn, h0, h1, h2]
  unfold chainWord
  rw [h, List.ofFn_fin_append, ofFn_get_map l]

/-- the indices of the places of a word with `n` new letters in the mirror and of the word itself -/
abbrev Idx (n m : ℕ) : Type := (Fin n ⊕ Fin m) ⊕ (Fin n ⊕ Fin m)

/-- the numbering of the indices -/
def num (n m : ℕ) : Idx n m ≃ Fin ((n + m) + (n + m)) :=
  (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv

/-- the places, before the turn -/
def place (q : ℝ) (l : List (ℂ × Patch)) (n : ℕ) : Idx n l.length → ℂ
  | .inl (.inl k) => -conj (((2 * ((k : ℕ) : ℝ) + 1) * q : ℝ) : ℂ)
  | .inl (.inr j) => -conj ((l.get j).1 + ((2 * n * q : ℝ) : ℂ))
  | .inr (.inl k) => (((2 * ((k : ℕ) : ℝ) + 1) * q : ℝ) : ℂ)
  | .inr (.inr j) => (l.get j).1 + ((2 * n * q : ℝ) : ℂ)

/-- the labels -/
def label (i : Patch) (l : List (ℂ × Patch)) (n : ℕ) : Idx n l.length → Patch
  | .inl (.inl _) => i
  | .inl (.inr j) => (l.get j).2
  | .inr (.inl _) => i
  | .inr (.inr j) => (l.get j).2

/-- is the place one of a new letter -/
def isNew {n m : ℕ} : Idx n m → Bool
  | .inl (.inl _) => true
  | .inl (.inr _) => false
  | .inr (.inl _) => true
  | .inr (.inr _) => false

/-- the rank of a new letter in the time -/
def rk {n m : ℕ} : Idx n m → ℕ
  | .inl (.inl k) => n - 1 - k
  | .inl (.inr _) => 0
  | .inr (.inl k) => n + k
  | .inr (.inr _) => 0

/-- the turned places with their labels, a word with `n` new letters in the mirror first -/
def chainPairing (θ : ℝ) (i : Patch) (q : ℝ) (l : List (ℂ × Patch)) (n : ℕ) :
    Fin ((n + l.length) + (n + l.length)) → ℂ × Patch :=
  Fin.append (fun j ↦ turn θ (mir (chainWord i q l n j))) fun j ↦ turn θ (chainWord i q l n j)

lemma ofFn_chainPairing (θ : ℝ) (i : Patch) (q : ℝ) (l : List (ℂ × Patch)) (n : ℕ) :
    (((PlaneFamily4D.ins i q)^[n] l).map mir ++ (PlaneFamily4D.ins i q)^[n] l).map (turn θ)
      = List.ofFn (chainPairing θ i q l n) := by
  unfold chainPairing
  rw [iterate_ins, List.ofFn_fin_append, List.map_append, List.map_ofFn, List.map_ofFn,
    List.map_ofFn]
  rfl

lemma chainPairing_num (θ : ℝ) (i : Patch) (q : ℝ) (l : List (ℂ × Patch)) (n : ℕ)
    (j : Idx n l.length) : chainPairing θ i q l n (num n l.length j)
      = (Complex.exp (θ * Complex.I) * place q l n j, label i l n j) := by
  rcases j with (k | j) | (k | j)
  · change Fin.append _ _ (Fin.castAdd _ (Fin.castAdd _ k)) = _
    rw [Fin.append_left]
    unfold chainWord
    rw [Fin.append_left]
    rfl
  · change Fin.append _ _ (Fin.castAdd _ (Fin.natAdd _ j)) = _
    rw [Fin.append_left]
    unfold chainWord
    rw [Fin.append_right]
    rfl
  · change Fin.append _ _ (Fin.natAdd _ (Fin.castAdd _ k)) = _
    rw [Fin.append_right]
    unfold chainWord
    rw [Fin.append_left]
    rfl
  · change Fin.append _ _ (Fin.natAdd _ (Fin.natAdd _ j)) = _
    rw [Fin.append_right]
    unfold chainWord
    rw [Fin.append_right]
    rfl

lemma rk_lt {n m : ℕ} {j : Idx n m} (hj : isNew j = true) : rk j < 2 * n := by
  rcases j with (k | j) | (k | j)
  · have := k.isLt
    change n - 1 - (k : ℕ) < 2 * n
    omega
  · exact absurd hj Bool.false_ne_true
  · have := k.isLt
    change n + (k : ℕ) < 2 * n
    omega
  · exact absurd hj Bool.false_ne_true

/-- The time of a new letter by its rank. -/
lemma place_re (q : ℝ) (l : List (ℂ × Patch)) (n : ℕ) {j : Idx n l.length}
    (hj : isNew j = true) : (place q l n j).re = (2 * (rk j : ℝ) + 1 - 2 * n) * q := by
  rcases j with (k | j) | (k | j)
  · have hk := k.isLt
    have h : ((n - 1 - (k : ℕ) : ℕ) : ℝ) + (k : ℕ) + 1 = n := by
      exact_mod_cast (by omega : n - 1 - (k : ℕ) + (k : ℕ) + 1 = n)
    change (-conj (((2 * ((k : ℕ) : ℝ) + 1) * q : ℝ) : ℂ)).re
      = (2 * ((n - 1 - (k : ℕ) : ℕ) : ℝ) + 1 - 2 * n) * q
    rw [Complex.neg_re, Complex.conj_re, Complex.ofReal_re]
    linear_combination (-2 * q) * h
  · exact absurd hj Bool.false_ne_true
  · change ((((2 * ((k : ℕ) : ℝ) + 1) * q : ℝ) : ℂ)).re
      = (2 * ((n + (k : ℕ) : ℕ) : ℝ) + 1 - 2 * n) * q
    rw [Complex.ofReal_re]
    push_cast
    ring
  · exact absurd hj Bool.false_ne_true

lemma rk_injOn {n m : ℕ} : Set.InjOn (rk : Idx n m → ℕ) {j | isNew j = true} := by
  rintro ((k | j) | (k | j)) hj ((k' | j') | (k' | j')) hj' h
  · have e : n - 1 - (k : ℕ) = n - 1 - (k' : ℕ) := h
    have h1 := k.isLt
    have h2 := k'.isLt
    exact congrArg (Sum.inl ∘ Sum.inl) (Fin.ext (by omega))
  · exact absurd hj' Bool.false_ne_true
  · have e : n - 1 - (k : ℕ) = n + (k' : ℕ) := h
    have h1 := k.isLt
    omega
  · exact absurd hj' Bool.false_ne_true
  · exact absurd hj Bool.false_ne_true
  · exact absurd hj Bool.false_ne_true
  · exact absurd hj Bool.false_ne_true
  · exact absurd hj Bool.false_ne_true
  · have e : n + (k : ℕ) = n - 1 - (k' : ℕ) := h
    have h1 := k'.isLt
    omega
  · exact absurd hj' Bool.false_ne_true
  · have e : n + (k : ℕ) = n + (k' : ℕ) := h
    exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by omega))
  · exact absurd hj' Bool.false_ne_true
  · exact absurd hj Bool.false_ne_true
  · exact absurd hj Bool.false_ne_true
  · exact absurd hj Bool.false_ne_true
  · exact absurd hj Bool.false_ne_true

lemma card_new (n m : ℕ) :
    (Finset.univ.filter fun j : Idx n m ↦ isNew j = true).card = 2 * n := by
  rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [isNew, ite_true, Bool.false_eq_true, ite_false, Finset.sum_const_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

lemma card_old (n m : ℕ) :
    (Finset.univ.filter fun j : Idx n m ↦ isNew j = true)ᶜ.card = 2 * m := by
  rw [Finset.card_compl, card_new, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin]
  omega

/-- The places of the first word, moved behind the chain, and their images. -/
lemma old_places {q : ℝ} (hq : 0 < q) {l : List (ℂ × Patch)} (hl : IsWord l) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ,
      (∀ e : Idx n l.length, isNew e = false → ∃ σ' : Idx n l.length → ℕ,
        Set.InjOn σ' {j | isNew j = true} ∧ ∀ j, isNew j = true →
          δ + 2 * q * σ' j ≤ ‖place q l n e - place q l n j‖) ∧
      ∀ e e' : Idx n l.length, isNew e = false → isNew e' = false → e ≠ e' →
        δ ≤ ‖place q l n e - place q l n e'‖ := by
  obtain ⟨δ₁, hp₁, h₁⟩ := exists_sep_of_injective (injective_places hl.apart)
  obtain ⟨t, ht, h₃⟩ := exists_pos_le (f := fun j : Fin l.length ↦ (l.get j).1.re)
    fun j ↦ hl.pos _ (List.get_mem _ _)
  refine ⟨min δ₁ t, lt_min hp₁ ht, fun n ↦ ⟨?_, ?_⟩⟩
  · have hmin := min_le_right δ₁ t
    rintro ((k | e) | (k | e)) he
    · exact absurd he.symm Bool.false_ne_true
    · refine ⟨rk, rk_injOn, fun j hj ↦ ?_⟩
      have h := h₃ e
      have hre := place_re q l n hj
      have hr : (place q l n (.inl (.inr e))).re = -((l.get e).1.re + 2 * n * q) := by
        change (-conj ((l.get e).1 + ((2 * n * q : ℝ) : ℂ))).re = _
        rw [Complex.neg_re, Complex.conj_re, Complex.add_re, Complex.ofReal_re]
      refine le_trans ?_ (Complex.abs_re_le_norm _)
      rw [Complex.sub_re, hr, hre, abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      nlinarith
    · exact absurd he.symm Bool.false_ne_true
    · refine ⟨fun j ↦ 2 * n - 1 - rk j, fun j hj j' hj' hjj ↦ ?_, fun j hj ↦ ?_⟩
      · have h1 := rk_lt hj
        have h2 := rk_lt hj'
        have h3 : 2 * n - 1 - rk j = 2 * n - 1 - rk j' := hjj
        exact rk_injOn hj hj' (by omega)
      · have h := h₃ e
        have hre := place_re q l n hj
        have hlt := rk_lt hj
        have hr : (place q l n (.inr (.inr e))).re = (l.get e).1.re + 2 * n * q := by
          change ((l.get e).1 + ((2 * n * q : ℝ) : ℂ)).re = _
          rw [Complex.add_re, Complex.ofReal_re]
        have hc : ((2 * n - 1 - rk j : ℕ) : ℝ) + rk j + 1 = 2 * n := by
          exact_mod_cast (by omega : 2 * n - 1 - rk j + rk j + 1 = 2 * n)
        have hc2 : ((2 * n - 1 - rk j : ℕ) : ℝ) = 2 * n - 1 - rk j := by linarith
        change min δ₁ t + 2 * q * ((2 * n - 1 - rk j : ℕ) : ℝ) ≤ _
        refine le_trans ?_ (Complex.abs_re_le_norm _)
        rw [Complex.sub_re, hr, hre, hc2]
        refine le_trans ?_ (le_abs_self _)
        nlinarith
  · have hn : (0 : ℝ) ≤ 2 * n * q := by positivity
    have hX : ∀ e e' : Fin l.length, min δ₁ t ≤ ‖-conj ((l.get e).1 + ((2 * n * q : ℝ) : ℂ))
        - ((l.get e').1 + ((2 * n * q : ℝ) : ℂ))‖ := fun e e' ↦ by
      refine (min_le_right _ _).trans ((h₃ e).trans (le_trans ?_ (Complex.abs_re_le_norm _)))
      rw [Complex.sub_re, Complex.neg_re, Complex.conj_re, Complex.add_re, Complex.add_re,
        Complex.ofReal_re, abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      linarith [h₃ e']
    rintro ((k | e) | (k | e)) ((k' | e') | (k' | e')) he he' hne
    · exact absurd he.symm Bool.false_ne_true
    · exact absurd he.symm Bool.false_ne_true
    · exact absurd he.symm Bool.false_ne_true
    · exact absurd he.symm Bool.false_ne_true
    · exact absurd he'.symm Bool.false_ne_true
    · change min δ₁ t ≤ ‖-conj ((l.get e).1 + ((2 * n * q : ℝ) : ℂ))
        - -conj ((l.get e').1 + ((2 * n * q : ℝ) : ℂ))‖
      rw [norm_mirror, add_sub_add_right_eq_sub]
      exact (min_le_left _ _).trans (h₁ e e' fun h ↦ hne (h ▸ rfl))
    · exact absurd he'.symm Bool.false_ne_true
    · exact hX e e'
    · exact absurd he.symm Bool.false_ne_true
    · exact absurd he.symm Bool.false_ne_true
    · exact absurd he.symm Bool.false_ne_true
    · exact absurd he.symm Bool.false_ne_true
    · exact absurd he'.symm Bool.false_ne_true
    · rw [norm_sub_rev]
      exact hX e' e
    · exact absurd he'.symm Bool.false_ne_true
    · change min δ₁ t ≤ ‖(l.get e).1 + ((2 * n * q : ℝ) : ℂ)
        - ((l.get e').1 + ((2 * n * q : ℝ) : ℂ))‖
      rw [add_sub_add_right_eq_sub]
      exact (min_le_left _ _).trans (h₁ e e' fun h ↦ hne (h ▸ rfl))

namespace MirrorFamily

variable {H : ∀ k, SpacetimeN k → ℝ} {s K₀ : ℝ} (hH : MirrorFamily H s K₀)

include hH

/-- **THE COST OF A NEW LETTER**: the means at a word with `n` new letters at the time `q` in the
    mirror and the word itself grow at most like the power `2 n` of `R (1 + q ^ (-(s - 1)))`. -/
theorem chain_growth (hs : 3 < s) (θ : ℝ) (i : Patch) {q : ℝ} (hq : 0 < q)
    {l : List (ℂ × Patch)} (hl : IsWord l) : ∃ C : ℝ, ∀ n : ℕ,
      onList H ((((PlaneFamily4D.ins i q)^[n] l).map mir
          ++ (PlaneFamily4D.ins i q)^[n] l).map (turn θ))
        ≤ C * (K₀ * rate (volume : Measure Tr) (3 ^ s) s i.M * (1 + q ^ (-(s - 1)))) ^ (2 * n) := by
  have hs0 : 0 ≤ s := by linarith
  have hA : (0 : ℝ) ≤ 3 ^ s := Real.rpow_nonneg (by norm_num) s
  have hfin : (Module.finrank ℝ Tr : ℝ) = 2 := by
    have h : Module.finrank ℝ Tr = 2 := Module.finrank_fin_fun ℝ
    exact_mod_cast h
  obtain ⟨δ, hδ, hold⟩ := old_places hq hl
  refine ⟨K₀ ^ (2 * l.length) * endC (3 ^ s) s q δ δ (2 * l.length), fun n ↦ ?_⟩
  have hw : IsWord ((PlaneFamily4D.ins i q)^[n] l) := by
    have h : ((insW i hq)^[n] ⟨l, hl⟩).1 = (PlaneFamily4D.ins i q)^[n] l :=
      insW_iterate i hq ⟨l, hl⟩ n
    rw [← h]
    exact ((insW i hq)^[n] ⟨l, hl⟩).2
  have hnd : ((List.ofFn (chainPairing θ i q l n)).map Prod.fst).Nodup := by
    rw [← ofFn_chainPairing]
    exact nodup_turn θ (nodup_mirror hw hw)
  have hz := injective_places_ofFn hnd
  rw [ofFn_chainPairing, hH.onList_ofFn hz]
  obtain ⟨T, hT⟩ : ∃ T : Finset (Idx n l.length), T = Finset.univ.filter fun j ↦ isNew j = true :=
    ⟨_, rfl⟩
  have hmem : ∀ j, j ∈ T ↔ isNew j = true := fun j ↦ by
    rw [hT, Finset.mem_filter, and_iff_right (Finset.mem_univ j)]
  have hmem' : ∀ j, j ∉ T → isNew j = false := fun j hj ↦
    Bool.eq_false_iff.mpr fun h ↦ hj ((hmem j).mpr h)
  have hset : (T : Set (Idx n l.length)) = {j | isNew j = true} := Set.ext fun j ↦ hmem j
  have hdist : ∀ a b : Idx n l.length, ‖(chainPairing θ i q l n (num n l.length a)).1
      - (chainPairing θ i q l n (num n l.length b)).1‖ = ‖place q l n a - place q l n b‖ :=
    fun a b ↦ by
      rw [chainPairing_num, chainPairing_num]
      exact norm_turned θ _ _
  have hν : ∀ j ∈ T, (chainPairing θ i q l n (num n l.length j)).2.ν
      ≤ ENNReal.ofReal i.M • (volume : Measure Tr) := fun j hj ↦ by
    have h : label i l n j = i := by
      have hj' := (hmem j).mp hj
      rcases j with (k | j) | (k | j)
      · rfl
      · exact absurd hj' Bool.false_ne_true
      · rfl
      · exact absurd hj' Bool.false_ne_true
    rw [chainPairing_num, h]
    exact i.dom
  have h1 : ∀ a ∈ T, ∀ b ∈ T, rk a < rk b →
      2 * q * ((rk b : ℝ) - rk a) ≤ ‖(chainPairing θ i q l n (num n l.length a)).1
          - (chainPairing θ i q l n (num n l.length b)).1‖ ∧
        2 * q * ((rk b : ℝ) - rk a) ≤ ‖(chainPairing θ i q l n (num n l.length b)).1
          - (chainPairing θ i q l n (num n l.length a)).1‖ := fun a ha b hb _ ↦ by
    have ra := place_re q l n ((hmem a).mp ha)
    have rb := place_re q l n ((hmem b).mp hb)
    have h : 2 * q * ((rk b : ℝ) - rk a) ≤ ‖place q l n b - place q l n a‖ := by
      refine le_trans (le_of_eq ?_) ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      rw [Complex.sub_re, ra, rb]
      ring
    rw [hdist, hdist]
    exact ⟨by rw [norm_sub_rev]; exact h, h⟩
  have h2 : ∀ e, e ∉ T → ∃ σ' : Idx n l.length → ℕ, Set.InjOn σ' T ∧ ∀ a ∈ T,
      δ + 2 * q * σ' a ≤ ‖(chainPairing θ i q l n (num n l.length e)).1
          - (chainPairing θ i q l n (num n l.length a)).1‖ ∧
        δ + 2 * q * σ' a ≤ ‖(chainPairing θ i q l n (num n l.length a)).1
          - (chainPairing θ i q l n (num n l.length e)).1‖ := fun e he ↦ by
    obtain ⟨σ', hi, hσ⟩ := (hold n).1 e (hmem' e he)
    refine ⟨σ', by rw [hset]; exact hi, fun a ha ↦ ?_⟩
    have h := hσ a ((hmem a).mp ha)
    rw [hdist, hdist]
    exact ⟨h, by rw [norm_sub_rev]; exact h⟩
  have h3 : ∀ e, e ∉ T → ∀ e', e' ∉ T → e ≠ e' →
      δ ≤ ‖(chainPairing θ i q l n (num n l.length e)).1
        - (chainPairing θ i q l n (num n l.length e')).1‖ := fun e he e' he' hne ↦ by
    rw [hdist]
    exact (hold n).2 e e' (hmem' e he) (hmem' e' he') hne
  have hF : ∀ y : Idx n l.length → Tr, |H ((n + l.length) + (n + l.length)) fun j' ↦
      pt (chainPairing θ i q l n j').1 (y ((num n l.length).symm j'))|
        ≤ K₀ ^ ((n + l.length) + (n + l.length)) * ∏ a, fac (3 ^ s) s
          (fun a b ↦ ‖(chainPairing θ i q l n (num n l.length a)).1
            - (chainPairing θ i q l n (num n l.length b)).1‖) y a := fun y ↦ by
    have h := hH.abs_le hs0 hz fun j' ↦ y ((num n l.length).symm j')
    rwa [prod_fac_equiv (num n l.length) (3 ^ s) s (fun a b ↦
      ‖(chainPairing θ i q l n a).1 - (chainPairing θ i q l n b).1‖) y] at h
  have hT1 : Set.InjOn (rk : Idx n l.length → ℕ) T := by
    rw [hset]
    exact rk_injOn
  have hs1 : (Module.finrank ℝ Tr : ℝ) + 1 < s := by
    rw [hfin]
    linarith
  have hb := abs_integral_le_of_chain (volume : Measure Tr)
    (fun j ↦ (chainPairing θ i q l n (num n l.length j)).2.ν) hA i.nonneg hq hδ hδ hs1 T hν
    (r := fun a b ↦ ‖(chainPairing θ i q l n (num n l.length a)).1
      - (chainPairing θ i q l n (num n l.length b)).1‖) (fun _ _ _ ↦ norm_nonneg _) hT1
    h1 h2 h3 (pow_nonneg hH.nonneg _) hF
  have hTc : T.card = 2 * n := by
    rw [hT]
    exact card_new n l.length
  have hTcc : Tᶜ.card = 2 * l.length := by
    rw [hT]
    exact card_old n l.length
  have e1 : s - 2 / 2 = s - 1 := by norm_num
  have e2 : K₀ ^ ((n + l.length) + (n + l.length)) = K₀ ^ (2 * l.length) * K₀ ^ (2 * n) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hTc, hTcc, hfin, e1, e2] at hb
  have hmean := integral_pi_equiv (num n l.length) (fun j ↦ (chainPairing θ i q l n j).2.ν)
    fun y ↦ H ((n + l.length) + (n + l.length)) fun j ↦ pt (chainPairing θ i q l n j).1 (y j)
  unfold mean
  rw [hmean]
  refine (le_abs_self _).trans (hb.trans (le_of_eq ?_))
  rw [mul_assoc K₀, mul_pow K₀]
  ring

end MirrorFamily

/-! ## 8. The function of the lists has two mirrors, and it is invariant under the turns -/

namespace MirrorFamily

variable {H : ∀ k, SpacetimeN k → ℝ} {s K₀ : ℝ} (hH : MirrorFamily H s K₀)

include hH

/-- **ONE MIRROR**: the means, turned by `θ`, are a function with one mirror when the turned mirror
    is a symmetry with positive sums. -/
theorem oneMirror (hs : 3 < s) (θ : ℝ)
    (hmir : ∀ (k : ℕ) (z : Fin k → ℂ) (y : Fin k → Tr), Function.Injective z →
      H k (fun j ↦ pt (-(Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) * conj (z j))) (y j))
        = H k (fun j ↦ pt (z j) (y j)))
    (hpos : ∀ u : Word Patch →₀ ℝ, 0 ≤ ∑ x ∈ u.support, ∑ y ∈ u.support, u x * u y
      * kern (fun l ↦ onList H (l.map (turn θ))) x y) :
    OneMirror (fun l ↦ onList H (l.map (turn θ))) (s - 1) where
  nil := hH.onList_nil
  perm l l' h hl := hH.onList_perm (h.map _) (nodup_turn θ hl)
  move l a hl := by
    have e : (l.map (mv a)).map (turn θ)
        = (l.map (turn θ)).map fun p ↦ (p.1 + Complex.exp (θ * Complex.I) * a, p.2) := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun p _ ↦ turn_mv θ a p
    change onList H ((l.map (mv a)).map (turn θ)) = onList H (l.map (turn θ))
    rw [e]
    refine hH.onList_map (φ := fun z ↦ z + Complex.exp (θ * Complex.I) * a)
      (add_left_injective _) (fun k z y hz ↦ ?_) (nodup_turn θ hl)
    simp only [pt_add_plane]
    exact hH.add k _ _ (injective_pt hz y)
  mirror l hl := by
    have e : (l.map mir).map (turn θ) = (l.map (turn θ)).map fun p ↦
        (-(Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) * conj p.1), p.2) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun p _ ↦ Prod.ext ?_ rfl
      change Complex.exp (θ * Complex.I) * -conj p.1
        = -(Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)
          * conj (Complex.exp (θ * Complex.I) * p.1))
      have h : Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)
          * conj (Complex.exp (θ * Complex.I)) = Complex.exp (θ * Complex.I) := by
        rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [map_mul, ← mul_assoc, h, mul_neg]
    change onList H ((l.map mir).map (turn θ)) = onList H (l.map (turn θ))
    rw [e]
    refine hH.onList_map
      (φ := fun z ↦ -(Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) * conj z)) (fun z z' h ↦ ?_)
      hmir (nodup_turn θ hl)
    exact (starRingEnd ℂ).injective (mul_left_cancel₀ (exp_ne_zero' _) (neg_injective h))
  pos := hpos
  bdd l l' h h' := by
    obtain ⟨δ, hδ, hsep⟩ := exists_sep_pairing θ h h'
    refine ⟨cap s K₀ (l.length + l'.length) δ, fun t ht ↦ ?_⟩
    have ht' : 0 ≤ (t : ℂ).re := by rwa [Complex.ofReal_re]
    change |onList H ((l.map mir ++ l'.map (mv (t : ℂ))).map (turn θ))| ≤ _
    rw [hH.onList_pairing θ h h' ht']
    exact hH.abs_mean_le (by linarith) hδ (hsep _ ht') _
  cont_t l l' h h' := by
    obtain ⟨δ, hδ, hsep⟩ := exists_sep_pairing θ h h'
    rw [hH.onList_pairing_zero θ h h']
    have hz : Tendsto (fun (t : ℝ) j ↦ (pairing θ l l' (t : ℂ) j).1) (𝓝[>] 0)
        (𝓝 fun j ↦ (pairing θ l l' 0 j).1) := by
      have h1 := ((continuous_pairing θ l l').comp Complex.continuous_ofReal).tendsto 0
      have h2 := h1.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simp only [Function.comp_def, Complex.ofReal_zero] at h2
      exact h2
    refine (hH.tendsto_mean (by linarith) hz hδ (hsep 0 (le_of_eq Complex.zero_re.symm)) ?_
      _).congr' ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact hsep _ (by rw [Complex.ofReal_re]; exact (Set.mem_Ioi.mp ht).le)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hH.onList_pairing θ h h'
        (by rw [Complex.ofReal_re]; exact (Set.mem_Ioi.mp ht).le)).symm
  cont_s l l' h h' := by
    obtain ⟨δ, hδ, hsep⟩ := exists_sep_pairing θ h h'
    have hre : ∀ a : ℝ, 0 ≤ ((a : ℂ) * Complex.I).re := fun a ↦ by
      rw [Complex.re_ofReal_mul, Complex.I_re, mul_zero]
    have e : (fun a : ℝ ↦ onList H ((l.map mir ++ l'.map (mv ((a : ℂ) * Complex.I))).map
        (turn θ))) = fun a : ℝ ↦ mean H (l.length + l'.length)
          (fun j ↦ (pairing θ l l' ((a : ℂ) * Complex.I) j).1)
          fun j ↦ (pairing θ l l' 0 j).2 := funext fun a ↦ hH.onList_pairing θ h h' (hre a)
    change Continuous fun a : ℝ ↦ onList H ((l.map mir ++ l'.map (mv ((a : ℂ) * Complex.I))).map
      (turn θ))
    rw [e]
    have hz : Continuous fun (a : ℝ) j ↦ (pairing θ l l' ((a : ℂ) * Complex.I) j).1 :=
      (continuous_pairing θ l l').comp (Complex.continuous_ofReal.mul continuous_const)
    exact continuous_iff_continuousAt.mpr fun a ↦ hH.tendsto_mean (by linarith) (hz.tendsto a) hδ
      (hsep _ (hre a)) (Eventually.of_forall fun b ↦ hsep _ (hre b)) _
  chain i := ⟨K₀ * rate (volume : Measure Tr) (3 ^ s) s i.M,
    mul_nonneg hH.nonneg (rate_nonneg _ _ _ _), fun _ hq _ hl ↦ hH.chain_growth hs θ i hq hl⟩

/-- The means have the mirror of the time. -/
theorem oneMirror_zero (hs : 3 < s) : OneMirror (onList H) (s - 1) := by
  have hexp : Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  have hmir : ∀ (k : ℕ) (z : Fin k → ℂ) (y : Fin k → Tr), Function.Injective z →
      H k (fun j ↦ pt (-(Complex.exp (((2 * 0 : ℝ) : ℂ) * Complex.I) * conj (z j))) (y j))
        = H k (fun j ↦ pt (z j) (y j)) := fun k z y hz ↦ by
    rw [mul_zero, hexp]
    simp only [one_mul, pt_mirror]
    exact hH.act k (reflAxis 0) _ (injective_pt hz y)
  have h1 : ∀ (z : ℂ) (y : Tr), 0 < z.re →
      pt (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * z) y ∈ {v : Spacetime4 | 0 < v 0} :=
    fun z y hz ↦ by
      rw [hexp, one_mul]
      exact hz
  have h2 : ∀ (z : ℂ) (y : Tr), pt (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * -conj z) y
      = (reflAxis 0 • pt (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * z) y : Spacetime4) :=
    fun z y ↦ by
      rw [hexp, one_mul, one_mul]
      exact pt_mirror z y
  have h := hH.oneMirror hs 0 hmir (hH.pos_of_mirror (by linarith)
    (R := fun v ↦ (reflAxis 0 • v : Spacetime4)) (D := {v | 0 < v 0}) h1 h2
    fun S κ w hw hD c ↦ hH.time S κ w hw hD c)
  have e : (fun l : List (ℂ × Patch) ↦ onList H (l.map (turn 0))) = onList H :=
    funext fun l ↦ by rw [map_turn_zero]
  rwa [e] at h

/-- The means, turned by an eighth of a turn, have the mirror of the time. -/
theorem oneMirror_eighth (hs : 3 < s) :
    OneMirror (fun l ↦ onList H (l.map (turn (Real.pi / 4)))) (s - 1) := by
  have hI : Complex.exp (((2 * (Real.pi / 4) : ℝ) : ℂ) * Complex.I) = Complex.I := by
    have e : ((2 * (Real.pi / 4) : ℝ) : ℂ) * Complex.I = Real.pi / 2 * Complex.I := by
      push_cast
      ring
    rw [e, Complex.exp_pi_div_two_mul_I]
  have hcs : Real.cos (Real.pi / 4) = Real.sin (Real.pi / 4) := by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hc : 0 < Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]
    positivity
  have hmir : ∀ (k : ℕ) (z : Fin k → ℂ) (y : Fin k → Tr), Function.Injective z →
      H k (fun j ↦ pt (-(Complex.exp (((2 * (Real.pi / 4) : ℝ) : ℂ) * Complex.I)
        * conj (z j))) (y j)) = H k (fun j ↦ pt (z j) (y j)) := fun k z y hz ↦ by
    rw [hI]
    simp only [pt_diagonal]
    have h1 := injective_pt hz y
    have h2 := (MulAction.injective (β := Spacetime4) (reflAxis 1)).comp h1
    have h3 := (MulAction.injective (β := Spacetime4) (ofPerm (Equiv.swap 0 1))).comp h2
    exact (hH.act k (reflAxis 1) _ h3).trans ((hH.act k (ofPerm (Equiv.swap 0 1)) _ h2).trans
      (hH.act k (reflAxis 1) _ h1))
  have h1 : ∀ (z : ℂ) (y : Tr), 0 < z.re →
      pt (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * z) y
        ∈ {v : Spacetime4 | -(v 1) < v 0} := fun z y hz ↦ by
    change -(Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * z).im
      < (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * z).re
    rw [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      ← hcs]
    nlinarith [mul_pos hc hz]
  have h4 : Complex.I * conj (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I))
      = Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    have h5 : conj (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I))
        = Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    calc Complex.I * conj (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I))
        = Complex.exp (((2 * (Real.pi / 4) : ℝ) : ℂ) * Complex.I)
          * Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) := by rw [hI, h5]
      _ = _ := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
  have h2 : ∀ (z : ℂ) (y : Tr), pt (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * -conj z) y
      = (reflAxis 1 • (ofPerm (Equiv.swap 0 1) • (reflAxis 1 •
        pt (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * z) y : Spacetime4) :
          Spacetime4) : Spacetime4) := fun z y ↦ by
    have h : Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * -conj z
        = -(Complex.I * conj (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * z)) := by
      rw [map_mul, ← mul_assoc, h4, mul_neg]
    rw [h]
    exact pt_diagonal _ y
  exact hH.oneMirror hs (Real.pi / 4) hmir (hH.pos_of_mirror (by linarith)
    (R := fun v ↦ (reflAxis 1 • (ofPerm (Equiv.swap 0 1) • (reflAxis 1 • v : Spacetime4) :
      Spacetime4) : Spacetime4)) (D := {v | -(v 1) < v 0}) h1 h2
    fun S κ w hw hD c ↦ hH.diagonal_pos S κ w hw hD c)

/-- The means are invariant under a quarter turn. -/
lemma quarter {l : List (ℂ × Patch)} (hl : (l.map Prod.fst).Nodup) :
    onList H (l.map (turn (Real.pi / 2))) = onList H l := by
  have hI : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have e : l.map (turn (Real.pi / 2)) = l.map fun p ↦ (Complex.I * p.1, p.2) :=
    List.map_congr_left fun p _ ↦ Prod.ext (congrArg (· * p.1) hI) rfl
  rw [e]
  refine hH.onList_map (φ := fun z ↦ Complex.I * z) (mul_right_injective₀ Complex.I_ne_zero)
    (fun k z y hz ↦ ?_) hl
  simp only [pt_quarter]
  have h1 := injective_pt hz y
  have h2 := (MulAction.injective (β := Spacetime4) (ofPerm (Equiv.swap 0 1))).comp h1
  exact (hH.act k (reflAxis 0) _ h2).trans (hH.act k (ofPerm (Equiv.swap 0 1)) _ h1)

lemma continuous_turns (hs : 0 ≤ s) {l : List (ℂ × Patch)} (hl : (l.map Prod.fst).Nodup) :
    Continuous fun θ : ℝ ↦ onList H (l.map (turn θ)) := by
  have hz := injective_places hl
  obtain ⟨δ, hδ, hsep⟩ := exists_sep_of_injective hz
  have hsep' : ∀ θ : ℝ, ∀ i j : Fin l.length, i ≠ j →
      δ ≤ ‖Complex.exp (θ * Complex.I) * (l.get i).1 - Complex.exp (θ * Complex.I) * (l.get j).1‖ :=
    fun θ i j hij ↦ by
      rw [norm_turned]
      exact hsep i j hij
  have e : (fun θ : ℝ ↦ onList H (l.map (turn θ))) = fun θ : ℝ ↦ mean H l.length
      (fun j ↦ Complex.exp (θ * Complex.I) * (l.get j).1) fun j ↦ (l.get j).2 := funext fun θ ↦ by
    rw [ofFn_get_map]
    exact hH.onList_ofFn (p := fun j ↦ turn θ (l.get j)) (injective_of_sep hδ (hsep' θ))
  rw [e]
  have hc : Continuous fun (θ : ℝ) (j : Fin l.length) ↦
      Complex.exp (θ * Complex.I) * (l.get j).1 :=
    continuous_pi fun j ↦ (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const
  exact continuous_iff_continuousAt.mpr fun θ ↦ hH.tendsto_mean hs (hc.tendsto θ) hδ (hsep' θ)
    (Eventually.of_forall fun η ↦ hsep' η) _

/-- **THE MEANS ARE INVARIANT UNDER THE TURNS OF THE PLANE.** -/
theorem onList_turn (hs3 : 3 < s) (hs5 : s < 5) {l : List (ℂ × Patch)}
    (hl : (l.map Prod.fst).Nodup) (θ : ℝ) : onList H (l.map (turn θ)) = onList H l :=
  (hH.oneMirror_zero hs3).turn_of_two_mirrors (hH.oneMirror_eighth hs3) (by linarith)
    (by linarith) (fun _ _ ↦ rfl) (fun _ hl ↦ hH.quarter hl)
    (fun _ hl ↦ hH.continuous_turns (by linarith) hl) hl θ

end MirrorFamily

/-! ## 9. From the means to the points, and the whole of `O(4)` -/

/-- the patch of a ball -/
def ballPatch (c : Tr) {ε : ℝ} (hε : 0 < ε) : Patch where
  ν := (volume (Metric.ball c ε))⁻¹ • volume.restrict (Metric.ball c ε)
  prob := ⟨by
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel (Metric.measure_ball_pos volume c hε).ne'
        measure_ball_lt_top.ne]⟩
  M := ((volume (Metric.ball c ε))⁻¹).toReal
  nonneg := ENNReal.toReal_nonneg
  dom := by
    rw [ENNReal.ofReal_toReal
      (ENNReal.inv_ne_top.mpr (Metric.measure_ball_pos volume c hε).ne')]
    refine Measure.le_iff'.mpr fun t ↦ ?_
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_right (Measure.le_iff'.mp Measure.restrict_le_self t) _

lemma ae_mem_ballPatch (c : Tr) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ y ∂(ballPatch c hε).ν, y ∈ Metric.ball c ε :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_ball) _

/-- Two continuous bounded functions of the transverse coordinates with the same means over all
    patches are equal. -/
lemma eq_of_means {k : ℕ} {F F' : (Fin k → Tr) → ℝ} (hF : Continuous F) (hF' : Continuous F')
    {C : ℝ} (hC : ∀ y, |F y| ≤ C) (hC' : ∀ y, |F' y| ≤ C)
    (h : ∀ i : Fin k → Patch, ∫ y, F y ∂(Measure.pi fun j ↦ (i j).ν)
      = ∫ y, F' y ∂(Measure.pi fun j ↦ (i j).ν)) (y₀ : Fin k → Tr) : F y₀ = F' y₀ := by
  by_contra hne
  obtain ⟨d, hd⟩ : ∃ d, d = F y₀ - F' y₀ := ⟨_, rfl⟩
  have hd0 : 0 < |d| := abs_pos.mpr (by rw [hd]; exact sub_ne_zero.mpr hne)
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp ((hF.sub hF').continuousAt (x := y₀))
    (|d| / 2) (half_pos hd0)
  have hae : ∀ᵐ y ∂(Measure.pi fun j ↦ (ballPatch (y₀ j) hε).ν),
      ‖F y - F' y - d‖ ≤ |d| / 2 := by
    have h1 : ∀ᵐ y ∂(Measure.pi fun j ↦ (ballPatch (y₀ j) hε).ν),
        ∀ j, y j ∈ Metric.ball (y₀ j) ε := eventually_all.mpr fun j ↦
      Measure.tendsto_eval_ae_ae.eventually (ae_mem_ballPatch (y₀ j) hε)
    filter_upwards [h1] with y hy
    have h2 : dist y y₀ < ε := (dist_pi_lt_iff hε).mpr hy
    have h3 : |F y - F' y - (F y₀ - F' y₀)| < |d| / 2 := hball h2
    rw [← hd] at h3
    exact h3.le
  have h1 := norm_integral_le_of_norm_le_const hae
  have iF : Integrable F (Measure.pi fun j ↦ (ballPatch (y₀ j) hε).ν) :=
    Integrable.of_bound hF.aestronglyMeasurable C (Eventually.of_forall hC)
  have iF' : Integrable F' (Measure.pi fun j ↦ (ballPatch (y₀ j) hε).ν) :=
    Integrable.of_bound hF'.aestronglyMeasurable C (Eventually.of_forall hC')
  have h2 := h fun j ↦ ballPatch (y₀ j) hε
  have h3 : ∫ y, F y - F' y - d ∂(Measure.pi fun j ↦ (ballPatch (y₀ j) hε).ν) = -d := by
    have h4 : ∫ y, F y - F' y - d ∂(Measure.pi fun j ↦ (ballPatch (y₀ j) hε).ν)
        = ∫ y, F y - F' y ∂(Measure.pi fun j ↦ (ballPatch (y₀ j) hε).ν)
          - ∫ _y, d ∂(Measure.pi fun j ↦ (ballPatch (y₀ j) hε).ν) :=
      integral_sub (iF.sub iF') (integrable_const d)
    rw [h4, integral_sub iF iF', h2, sub_self, zero_sub, integral_const, probReal_univ, one_smul]
  rw [h3, norm_neg, Real.norm_eq_abs, probReal_univ, mul_one] at h1
  linarith

/-- the place of the plane under a point of the space -/
def under (v : Spacetime4) : ℂ := ⟨v 0, v 1⟩

/-- the transverse coordinates of a point of the space -/
def across (v : Spacetime4) : Tr := ![v 2, v 3]

lemma pt_under_across (v : Spacetime4) : pt (under v) (across v) = v := by
  funext μ
  fin_cases μ <;> rfl

lemma pt_turn (θ : ℝ) (z : ℂ) (y : Tr) : pt (Complex.exp (θ * Complex.I) * z) y
    = rotPt (0 : Fin 4) 1 θ (pt z y) := by
  funext μ
  fin_cases μ
  · change (Complex.exp (θ * Complex.I) * z).re = rotPt (0 : Fin 4) 1 θ (pt z y) 0
    rw [rotPt_fst, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rfl
  · change (Complex.exp (θ * Complex.I) * z).im = rotPt (0 : Fin 4) 1 θ (pt z y) 1
    rw [rotPt_snd (by decide), Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    exact add_comm _ _
  · have h : rotPt (0 : Fin 4) 1 θ (pt z y) 2 = pt z y 2 :=
      rotPt_of_ne (by decide) (by decide) θ (pt z y)
    exact h.symm
  · have h : rotPt (0 : Fin 4) 1 θ (pt z y) 3 = pt z y 3 :=
      rotPt_of_ne (by decide) (by decide) θ (pt z y)
    exact h.symm

/-- Places moved apart in the time by multiples of a small number are pairwise distinct. -/
lemma eventually_injective_spread {k : ℕ} (u : Fin k → ℂ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    Function.Injective fun j : Fin k ↦ u j + ((ε * (j : ℕ) : ℝ) : ℂ) := by
  have h : ∀ i j : Fin k, ∀ᶠ ε in 𝓝[>] (0 : ℝ), i ≠ j →
      u i + ((ε * (i : ℕ) : ℝ) : ℂ) ≠ u j + ((ε * (j : ℕ) : ℝ) : ℂ) := by
    intro i j
    rw [eventually_imp_distrib_left]
    intro hij
    by_cases hu : u i = u j
    · filter_upwards [self_mem_nhdsWithin] with ε hε he
      rw [hu] at he
      have h1 : ε * ((i : ℕ) : ℝ) = ε * ((j : ℕ) : ℝ) :=
        Complex.ofReal_injective (add_left_cancel he)
      have h2 := mul_left_cancel₀ (Set.mem_Ioi.mp hε).ne' h1
      exact hij (Fin.ext (Nat.cast_injective h2))
    · have hc : Continuous fun ε : ℝ ↦ u i + ((ε * (i : ℕ) : ℝ) : ℂ)
          - (u j + ((ε * (j : ℕ) : ℝ) : ℂ)) :=
        (continuous_const.add (Complex.continuous_ofReal.comp
          (continuous_id.mul continuous_const))).sub (continuous_const.add
            (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
      have h1 : u i + (((0 : ℝ) * (i : ℕ) : ℝ) : ℂ)
          - (u j + (((0 : ℝ) * (j : ℕ) : ℝ) : ℂ)) ≠ 0 := by
        rw [zero_mul, zero_mul, Complex.ofReal_zero, add_zero, add_zero]
        exact sub_ne_zero.mpr hu
      have h2 : ∀ᶠ ε in 𝓝 (0 : ℝ), u i + ((ε * (i : ℕ) : ℝ) : ℂ)
          - (u j + ((ε * (j : ℕ) : ℝ) : ℂ)) ≠ 0 := hc.continuousAt.eventually_ne h1
      filter_upwards [h2.filter_mono nhdsWithin_le_nhds] with ε hε he
      exact hε (sub_eq_zero.mpr he)
  filter_upwards [eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ h i j] with ε hε
  intro i j hij
  by_contra hne
  exact hε i j hne hij

/-- The function that is one everywhere is such a family. -/
theorem mirrorFamily_one (s : ℝ) : MirrorFamily (fun _ _ ↦ 1) s 1 where
  cont _ _ _ := continuousAt_const
  zero _ := rfl
  add _ _ _ _ := rfl
  act _ _ _ _ := rfl
  perm _ _ _ _ := rfl
  time S _ _ _ _ c := by
    simp only [mul_one]
    rw [← Finset.sum_mul_sum]
    exact mul_self_nonneg _
  exch S _ _ _ _ c := by
    simp only [mul_one]
    rw [← Finset.sum_mul_sum]
    exact mul_self_nonneg _
  nonneg := zero_le_one
  bound k x _ := by
    rw [one_pow, one_mul, abs_one]
    have h := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin k ↦ (1 : ℝ))
      (g := fun i ↦ 1 + ∑ j ∈ Finset.univ.erase i, ‖x i - x j‖ ^ (-s))
      (fun _ _ ↦ zero_le_one) fun i _ ↦ le_add_of_nonneg_right
        (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    rwa [Finset.prod_const_one] at h

namespace MirrorFamily

variable {H : ∀ k, SpacetimeN k → ℝ} {s K₀ : ℝ} (hH : MirrorFamily H s K₀)

include hH

/-- **THE TURNS AT POINTS OVER DISTINCT PLACES OF THE PLANE.** -/
lemma turn_over (hs3 : 3 < s) (hs5 : s < 5) {k : ℕ} {z : Fin k → ℂ} (hz : Function.Injective z)
    (y : Fin k → Tr) (θ : ℝ) :
    H k (fun j ↦ pt (Complex.exp (θ * Complex.I) * z j) (y j)) = H k fun j ↦ pt (z j) (y j) := by
  have hz' : Function.Injective fun j ↦ Complex.exp (θ * Complex.I) * z j :=
    (mul_right_injective₀ (exp_ne_zero' θ)).comp hz
  have hs0 : 0 ≤ s := by linarith
  obtain ⟨δ, hδ, hsep⟩ := exists_sep_of_injective hz
  have hsep' : ∀ i j, i ≠ j → δ ≤ ‖Complex.exp (θ * Complex.I) * z i
      - Complex.exp (θ * Complex.I) * z j‖ := fun i j hij ↦ by
    rw [norm_turned]
    exact hsep i j hij
  refine eq_of_means (F := fun y ↦ H k fun j ↦ pt (Complex.exp (θ * Complex.I) * z j) (y j))
    (F' := fun y ↦ H k fun j ↦ pt (z j) (y j)) (hH.continuous_transverse hz')
    (hH.continuous_transverse hz) (fun y ↦ hH.abs_le_cap hs0 hδ hsep' y)
    (fun y ↦ hH.abs_le_cap hs0 hδ hsep y) (fun i ↦ ?_) y
  have hl : ((List.ofFn fun j ↦ (z j, i j)).map Prod.fst).Nodup := by
    rw [List.map_ofFn]
    exact List.nodup_ofFn.mpr hz
  have h := hH.onList_turn hs3 hs5 hl θ
  rw [List.map_ofFn] at h
  have e1 := hH.onList_ofFn (p := fun j ↦ (z j, i j)) hz
  have e2 := hH.onList_ofFn (p := turn θ ∘ fun j ↦ (z j, i j)) hz'
  exact e2.symm.trans (h.trans e1)

lemma tendsto_spread {k : ℕ} (a : ℂ) {x : SpacetimeN k}
    (hx : Function.Injective fun j ↦ pt (a * under (x j)) (across (x j))) :
    Tendsto (fun ε : ℝ ↦ H k fun j ↦
        pt (a * (under (x j) + ((ε * (j : ℕ) : ℝ) : ℂ))) (across (x j)))
      (𝓝[>] 0) (𝓝 (H k fun j ↦ pt (a * under (x j)) (across (x j)))) := by
  have hc : Continuous fun ε : ℝ ↦ (fun j ↦
      pt (a * (under (x j) + ((ε * (j : ℕ) : ℝ) : ℂ))) (across (x j)) : SpacetimeN k) := by
    refine continuous_pi fun j ↦ ?_
    have h1 : Continuous fun ε : ℝ ↦ ((ε * (j : ℕ) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)
    have h2 : Continuous fun ε : ℝ ↦ a * (under (x j) + ((ε * (j : ℕ) : ℝ) : ℂ)) :=
      continuous_const.mul (continuous_const.add h1)
    have h3 : Continuous fun ε : ℝ ↦
        (a * (under (x j) + ((ε * (j : ℕ) : ℝ) : ℂ)), across (x j)) :=
      h2.prodMk continuous_const
    exact continuous_pt.comp h3
  have h0 : (fun j ↦ pt (a * (under (x j) + (((0 : ℝ) * (j : ℕ) : ℝ) : ℂ))) (across (x j)))
      = fun j ↦ pt (a * under (x j)) (across (x j)) := funext fun j ↦ by
    rw [zero_mul, Complex.ofReal_zero, add_zero]
  have h1 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [h0] at h1
  exact (hH.cont k _ hx).tendsto.comp h1

/-- **THE TURNS OF THE PLANE OF THE TIME AND THE FIRST AXIS**, at every configuration of pairwise
    distinct points. -/
theorem rot_invariant (hs3 : 3 < s) (hs5 : s < 5) {k : ℕ} {x : SpacetimeN k}
    (hx : Function.Injective x) (θ : ℝ) : H k (rotPlane (0 : Fin 4) 1 θ x) = H k x := by
  have e1 : (fun j ↦ pt (1 * under (x j)) (across (x j))) = x := funext fun j ↦ by
    rw [one_mul, pt_under_across]
  have e2 : (fun j ↦ pt (Complex.exp (θ * Complex.I) * under (x j)) (across (x j)))
      = rotPlane (0 : Fin 4) 1 θ x := funext fun j ↦ by
    rw [pt_turn, pt_under_across]
    rfl
  have t1 := hH.tendsto_spread 1 (x := x) (by rw [e1]; exact hx)
  have t2 := hH.tendsto_spread (Complex.exp (θ * Complex.I)) (x := x)
    (by rw [e2]; exact rotPlane_injective (by decide) θ hx)
  rw [e1] at t1
  rw [e2] at t2
  refine tendsto_nhds_unique (t2.congr' ?_) t1
  filter_upwards [eventually_injective_spread fun j ↦ under (x j)] with ε hε
  simp only [one_mul]
  exact hH.turn_over hs3 hs5 hε (fun j ↦ across (x j)) θ

/-- **`O(4)`**: with `3 < s < 5` the functions of a family with two mirrors are invariant under
    every element of `O(4)`, at every configuration of pairwise distinct points. -/
theorem rotation_invariant (hs3 : 3 < s) (hs5 : s < 5) (k : ℕ)
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ) {x : SpacetimeN k} (hx : Function.Injective x) :
    H k (o4EquivN k Q x) = H k x := by
  have hC : ContinuousOn (H k) {x : SpacetimeN k | Function.Injective x} := fun x hx ↦
    (hH.cont k x hx).continuousWithinAt
  have hcos : Real.cos (Real.arccos (3 / 5)) = 3 / 5 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have hsin : Real.sin (Real.arccos (3 / 5)) = 4 / 5 := by
    rw [Real.sin_arccos, show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hrot : rot01Orthogonal (3 / 5) (4 / 5) (by norm_num) ∈ symmetrySubmonoid (H k) := by
    refine mem_symmetrySubmonoid.mpr fun y hy ↦ ?_
    rw [o4EquivN_rot01Orthogonal (by norm_num) hcos hsin y]
    exact hH.rot_invariant hs3 hs5 hy _
  have hperm : ∀ σ : Equiv.Perm (Fin 4), toOrthogonal (ofPerm σ) ∈ symmetrySubmonoid (H k) :=
    fun σ ↦ by
      refine mem_symmetrySubmonoid.mpr fun y hy ↦ ?_
      rw [o4EquivN_ofPerm]
      exact (congrArg (H k) (funext fun i ↦ funext fun m ↦ (ofPerm_smul σ (y i) m).symm)).trans
        (hH.act k (ofPerm σ) y hy)
  have hM := closedSubmonoid_perm_and_rot01_eq_top (symmetrySubmonoid (H k))
    (isClosed_symmetrySubmonoid hC) hperm hrot
  have hQ : Q ∈ symmetrySubmonoid (H k) := by
    rw [hM]
    exact Submonoid.mem_top Q
  exact mem_symmetrySubmonoid.mp hQ x hx

end MirrorFamily

end

end Aperanton.FamilyWithTwoMirrors4D
