/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LevelOfSU2RisesWithTheTiltAndTheBoundOfAWordAtTheLevelOfFourCouplings4D

/-!
# A factor for every link of a word of SU(2), one link at a time, over any set of links

## What it binds
`spatW`, `sliceHaar3D`, `plaquetteHolonomy3D` (the law of the slice); `wilsonP` of
`Aperanton.LayerBlockSplit4D` and `charPlaq SU2Group su2FundRep` (Wilson's weight of SU(2), the
weight of the hypothesis `h` of `su2_first_rung_from_tenth_of_centred`, root 1976); `starSet`,
`starW`, `condLink`, `integral_condLink`, `condLink_update_of_ne` of root 1978; `linkMean`,
`condLink_trace_sandwich` of root 1979; `su2Level`, `linkMean_conjTranspose`, `starW_wilsonP`
and `staple_case0` to `staple_case3` of root 1981; `card_starSet_le` of root 1983;
`su2Level_eq` of root 1985; `tilted_link_mean` of root 1974; `QShape`, `qn`, `exists_polar` of
`Aperanton.Su2OneLinkSharpRow4D`.

## The statement it supplies
Lemma F (b) of `hand_20261210b/d2_1221/PROOF.md` bounds the mean of a word under the law of the
slice by one factor for every link of a set of which no square holds two. This module bounds it
by one factor for every link of any finite set of links: the links are integrated one at a
time, and a link that shares a square with a link still to come keeps a factor.

## What it proves
* `stapleAt`, `stapleAt_spec`: the staple of a square at one of its links, in closed form.
* `incid`, `stapleSum`, `su2_linkMean_staples`: the mean of the matrix of a link, the other
  links given, is `su2Level (β r)` times the matrix of `u⁻¹`, where `r` times the matrix of `u`
  is the sum of the matrices of the staples of the squares at the link, `0 ≤ r ≤ 4`.
* `remMat`, `remMat_shape`: with `|Re su2Level (β r) - c r| ≤ η` on `0 ≤ r ≤ 4`, the mean of
  the link is `c` times the sum of the conjugate transposes of the staples plus a remainder of
  quaternion shape and of size at most `η`.
* `Letter`, `wordVal`, `slotLinks`, `GoodOff`, `demote`: words of slots and matrix functions;
  a slot can be turned into a matrix function, and the word keeps its value.
* `WordBound`, `wordBound_step`: if the words over `T` less the links of a square `q` at `e`
  are bounded by `K q`, and the words over `T` less the links of all the squares at `e` by
  `K0`, the words over `T` are bounded by `c` times the sum of the `K q` plus `η K0`.
* `wordBound_peel`, `wordBound_ranked`: along an order of the links, with a factor `lam x` for
  every link, the words over every subset `T` are bounded by `2` times the product of the
  factors of `T`.
* `wordBound_chain`: when at most one other link not before `e` lies on the squares at `e`,
  and on at most one of them, the bound is `2 lam ^ card T` for `3 c lam + c + η ≤ lam ^ 2`.
* `wordBound_chain_numbers`: the same at `c = 139/1000`, `η = 31/1000`, `lam = 27/40`.
* `trailWord`, `norm_integral_trail_le`: the bound of the words over `T` holds for the trace of
  the product of the matrices of the links of a list of different links that holds `T`.

## From which hypotheses
The sides of the slice are even; `0 ≤ c`, `0 < η` and `|Re su2Level (β r) - c r| ≤ η` for
`0 ≤ r ≤ 4`, an enclosure of numbers that this module takes as a hypothesis; the matrix
functions of a word are continuous, of quaternion shape, of size at most one, and do not see
the links in the slots; the function `Φ` is continuous and does not see the links of `T`.

## The domain of the theorems
SU(2) with the defining representation at Wilson's weight; every slice of even sides.
-/

set_option autoImplicit false

open MeasureTheory
open scoped Matrix

namespace Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D
open Aperanton.WordOfMutuallyFreeLinks4D
open Aperanton.LinkOfSU2OnTheSlice4D
open Aperanton.FourSquaresOfALink4D (card_starSet_le)
open Aperanton.LevelOfSU2Rises4D (su2Level_eq)
open Aperanton.MeanOfATiltedLink4D (tiltLevel tilted_link_mean)
open Aperanton.Su2OneLinkSharpRow4D (pr pr_rho pr_sum pr_smul qn qn_rho qn_sum_le qn_mul qn_smul
  qn_nonneg qn_conjTranspose qShape_rho qShape_one qShape_mul qShape_smul qShape_conjTranspose
  exists_polar)
open Aperanton.Su2SharpEquipartition4D (QShape qShape_sum)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The staple of a square at one of its links -/

section Staple

variable {M : Fin 3 → ℕ} {H : Type*} [Group H]

/-- The staple of the square `p` at its link number `i`: the product of the three other links
of the square for which a class function at the holonomy is the function at the staple times
the link. -/
def stapleAt (p : Plaquette3D M) (i : Fin 4) (V : Link3D M → H) : H :=
  if i = 0 then V (plaqLinks3D p 1) * (V (plaqLinks3D p 2))⁻¹ * (V (plaqLinks3D p 3))⁻¹
  else if i = 1 then (V (plaqLinks3D p 2))⁻¹ * (V (plaqLinks3D p 3))⁻¹ * V (plaqLinks3D p 0)
  else if i = 2 then (V (plaqLinks3D p 1))⁻¹ * (V (plaqLinks3D p 0))⁻¹ * V (plaqLinks3D p 3)
  else V (plaqLinks3D p 2) * (V (plaqLinks3D p 1))⁻¹ * (V (plaqLinks3D p 0))⁻¹

/-- **The staple of a square.** For a class function `s` with `s u⁻¹ = s u`: the value of `s`
at the holonomy of the square `p`, as a function of the value `x` of its link number `i`, is
`s (stapleAt p i V * x)`. -/
theorem stapleAt_spec (hM : ∀ a, 2 ∣ M a) {s : H → ℝ}
    (hconj : ∀ h u : H, s (h * u * h⁻¹) = s u) (hinv : ∀ u : H, s u⁻¹ = s u)
    (V : Link3D M → H) (p : Plaquette3D M) (i : Fin 4) (x : H) :
    s (plaquetteHolonomy3D (Function.update V (plaqLinks3D p i) x) p) =
      s (stapleAt p i V * x) := by
  have hinj := plaqLinks3D_injective hM p
  have hne : ∀ j, j ≠ i → plaqLinks3D p j ≠ plaqLinks3D p i := fun j hj h ↦ hj (hinj h)
  have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    fin_cases i <;> simp
  rcases h4 with rfl | rfl | rfl | rfl
  · rw [plaquetteHolonomy3D_eq_plaqLinks3D, Function.update_self,
      Function.update_of_ne (hne 1 (by decide)), Function.update_of_ne (hne 2 (by decide)),
      Function.update_of_ne (hne 3 (by decide)), stapleAt, ite_eq_left rfl]
    exact staple_case0 hconj _ _ _ x
  · rw [plaquetteHolonomy3D_eq_plaqLinks3D, Function.update_self,
      Function.update_of_ne (hne 0 (by decide)), Function.update_of_ne (hne 2 (by decide)),
      Function.update_of_ne (hne 3 (by decide)), stapleAt,
      ite_eq_right (show (1 : Fin 4) ≠ 0 by decide), ite_eq_left rfl]
    exact staple_case1 hconj _ _ _ x
  · rw [plaquetteHolonomy3D_eq_plaqLinks3D, Function.update_self,
      Function.update_of_ne (hne 0 (by decide)), Function.update_of_ne (hne 1 (by decide)),
      Function.update_of_ne (hne 3 (by decide)), stapleAt,
      ite_eq_right (show (2 : Fin 4) ≠ 0 by decide), ite_eq_right (show (2 : Fin 4) ≠ 1 by decide),
      ite_eq_left rfl]
    exact staple_case2 hconj hinv _ _ _ x
  · rw [plaquetteHolonomy3D_eq_plaqLinks3D, Function.update_self,
      Function.update_of_ne (hne 0 (by decide)), Function.update_of_ne (hne 1 (by decide)),
      Function.update_of_ne (hne 2 (by decide)), stapleAt,
      ite_eq_right (show (3 : Fin 4) ≠ 0 by decide), ite_eq_right (show (3 : Fin 4) ≠ 1 by decide),
      ite_eq_right (show (3 : Fin 4) ≠ 2 by decide)]
    exact staple_case3 hconj hinv _ _ _ x

/-- The staple of a square does not change when a link off the square is changed. -/
theorem stapleAt_update_of_forall_ne (p : Plaquette3D M) (i : Fin 4) (V : Link3D M → H)
    (e : Link3D M) (x : H) (he : ∀ j, plaqLinks3D p j ≠ e) :
    stapleAt p i (Function.update V e x) = stapleAt p i V := by
  unfold stapleAt
  rw [Function.update_of_ne (he 0), Function.update_of_ne (he 1), Function.update_of_ne (he 2),
    Function.update_of_ne (he 3)]

end Staple

section StapleCont

variable {M : Fin 3 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The staple of a square is continuous in the field. -/
theorem continuous_stapleAt (p : Plaquette3D M) (i : Fin 4) :
    Continuous fun V : Link3D M → G ↦ stapleAt p i V := by
  have h : ∀ l : Link3D M, Continuous fun V : Link3D M → G ↦ V l := fun l ↦
    continuous_apply l
  unfold stapleAt
  split_ifs
  · exact ((h _).mul (h _).inv).mul (h _).inv
  · exact ((h _).inv.mul (h _).inv).mul (h _)
  · exact ((h _).inv.mul (h _).inv).mul (h _)
  · exact ((h _).mul (h _).inv).mul (h _).inv

end StapleCont

/-! ## Section 2. The squares at a link -/

section LinkSets

variable {M : Fin 3 → ℕ}

open Classical in
/-- The four links of a square, as a set. -/
def plaqLinkSet (p : Plaquette3D M) : Finset (Link3D M) :=
  Finset.univ.image (plaqLinks3D p)

theorem mem_plaqLinkSet {p : Plaquette3D M} {e : Link3D M} :
    e ∈ plaqLinkSet p ↔ ∃ i, plaqLinks3D p i = e := by
  classical
  unfold plaqLinkSet
  rw [Finset.mem_image]
  exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, hi⟩⟩

end LinkSets

section Squares

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

open Classical in
/-- The squares at the link `e`, each with the place of `e` among its four links. -/
def incid (e : Link3D M) : Finset (Plaquette3D M × Fin 4) :=
  Finset.univ.filter fun q ↦ plaqLinks3D q.1 q.2 = e

theorem mem_incid {q : Plaquette3D M × Fin 4} {e : Link3D M} :
    q ∈ incid e ↔ plaqLinks3D q.1 q.2 = e := by
  unfold incid
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ q, h⟩⟩

theorem self_mem_plaqLinkSet {e : Link3D M} {q : Plaquette3D M × Fin 4} (hq : q ∈ incid e) :
    e ∈ plaqLinkSet q.1 :=
  mem_plaqLinkSet.mpr ⟨q.2, mem_incid.mp hq⟩

open Classical in
theorem starSet_eq_image (e : Link3D M) : starSet e = (incid e).image Prod.fst := by
  ext p
  rw [mem_starSet, Finset.mem_image]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨(p, i), mem_incid.mpr hi, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.2, mem_incid.mp hq⟩

/-- A square holds a link at one place. -/
theorem fst_injOn_incid (hM : ∀ a, 2 ∣ M a) (e : Link3D M) :
    Set.InjOn Prod.fst (incid e : Set (Plaquette3D M × Fin 4)) := by
  intro q hq q' hq' h
  have h1 := mem_incid.mp (Finset.mem_coe.mp hq)
  have h2 := mem_incid.mp (Finset.mem_coe.mp hq')
  have h3 : plaqLinks3D q.1 q.2 = plaqLinks3D q.1 q'.2 := by
    rw [h1, h, h2]
  exact Prod.ext h (plaqLinks3D_injective hM q.1 h3)

theorem sum_starSet_eq (hM : ∀ a, 2 ∣ M a) (e : Link3D M) (F : Plaquette3D M → ℝ) :
    ∑ p ∈ starSet e, F p = ∑ q ∈ incid e, F q.1 := by
  classical
  rw [starSet_eq_image, Finset.sum_image (fst_injOn_incid hM e)]

/-- At most four squares hold a link. -/
theorem card_incid_le (hM : ∀ a, 2 ∣ M a) (e : Link3D M) : (incid e).card ≤ 4 := by
  classical
  rw [← Finset.card_image_of_injOn (fst_injOn_incid hM e), ← starSet_eq_image]
  exact card_starSet_le e

open Classical in
/-- The link `e` with the links of the squares at `e`. -/
def nbhd (e : Link3D M) : Finset (Link3D M) :=
  insert e ((incid e).biUnion fun q ↦ plaqLinkSet q.1)

theorem mem_nbhd_self (e : Link3D M) : e ∈ nbhd e := by
  classical
  exact Finset.mem_insert_self _ _

theorem plaqLinkSet_subset_nbhd {e : Link3D M} {q : Plaquette3D M × Fin 4}
    (hq : q ∈ incid e) : plaqLinkSet q.1 ⊆ nbhd e := by
  classical
  exact fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨q, hq, hx⟩)

end Squares

/-! ## Section 3. Matrices of quaternion shape -/

section Quaternion

/-- The trace of a matrix of quaternion shape and of size at most one is at most two. -/
theorem norm_trace_le_two {Q : Matrix (Fin 2) (Fin 2) ℂ} (hQ : QShape Q) (hq : qn Q ≤ 1) :
    ‖Q.trace‖ ≤ 2 := by
  have h1 : Q.trace = Q 0 0 + (starRingEnd ℂ) (Q 0 0) := by
    rw [Matrix.trace_fin_two, hQ.1]
  have h2 : ‖Q 0 0‖ ≤ 1 := by
    have h3 : Complex.normSq (Q 0 0) ≤ 1 :=
      le_trans (le_add_of_nonneg_right (Complex.normSq_nonneg _)) hq
    rw [Complex.normSq_eq_norm_sq] at h3
    nlinarith [norm_nonneg (Q 0 0)]
  calc ‖Q.trace‖ = ‖Q 0 0 + (starRingEnd ℂ) (Q 0 0)‖ := by rw [h1]
    _ ≤ ‖Q 0 0‖ + ‖(starRingEnd ℂ) (Q 0 0)‖ := norm_add_le _ _
    _ = ‖Q 0 0‖ + ‖Q 0 0‖ := by rw [Complex.norm_conj]
    _ ≤ 2 := by linarith

/-- The matrix of a link in a slot: the defining representation, or its conjugate
transpose. -/
def slotRho : Bool → SU2Group → Matrix (Fin 2) (Fin 2) ℂ
  | false, g => su2FundRep.ρ g
  | true, g => (su2FundRep.ρ g)ᴴ

theorem slotRho_cont (b : Bool) : ∀ i j, Continuous fun g : SU2Group ↦ slotRho b g i j := by
  intro i j
  cases b
  · exact su2FundRep.ρ_cont i j
  · change Continuous fun g : SU2Group ↦ star (su2FundRep.ρ g j i)
    exact continuous_star.comp (su2FundRep.ρ_cont j i)

theorem slotRho_shape (b : Bool) (g : SU2Group) :
    QShape (slotRho b g) ∧ qn (slotRho b g) = 1 := by
  cases b
  · exact ⟨qShape_rho g, qn_rho g⟩
  · refine ⟨qShape_conjTranspose (qShape_rho g), ?_⟩
    change qn (su2FundRep.ρ g)ᴴ = 1
    rw [qn_conjTranspose (qShape_rho g), qn_rho]

end Quaternion

/-! ## Section 4. Matrix functions, letters and words -/

section Words

variable {M : Fin 3 → ℕ}

/-- The conjugate transpose of a continuous matrix function is continuous. -/
theorem matCont_conjTranspose {F : (Link3D M → SU2Group) → Matrix (Fin 2) (Fin 2) ℂ}
    (hF : MatCont F) : MatCont fun V ↦ (F V)ᴴ := fun i j ↦ by
  change Continuous fun V : Link3D M → SU2Group ↦ star (F V j i)
  exact continuous_star.comp (hF j i)

theorem matCont_stapleRho (q : Plaquette3D M × Fin 4) :
    MatCont fun V : Link3D M → SU2Group ↦ su2FundRep.ρ (stapleAt q.1 q.2 V) := fun i j ↦
  (su2FundRep.ρ_cont i j).comp (continuous_stapleAt q.1 q.2)

/-- The matrix that stands for a link in a slot when the link is replaced by the staple of a
square: the conjugate transpose of the matrix of the staple, or the matrix of the staple in a
slot of the conjugate transpose. -/
def stapleFill : Bool → Plaquette3D M × Fin 4 → (Link3D M → SU2Group) →
    Matrix (Fin 2) (Fin 2) ℂ
  | false, q, V => (su2FundRep.ρ (stapleAt q.1 q.2 V))ᴴ
  | true, q, V => su2FundRep.ρ (stapleAt q.1 q.2 V)

/-- A matrix function that is continuous, of quaternion shape and of size at most one. -/
def QFill (F : (Link3D M → SU2Group) → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  MatCont F ∧ ∀ V, QShape (F V) ∧ qn (F V) ≤ 1

theorem qFill_stapleFill (b : Bool) (q : Plaquette3D M × Fin 4) : QFill (stapleFill b q) := by
  cases b
  · refine ⟨matCont_conjTranspose (matCont_stapleRho q), fun V ↦
      ⟨qShape_conjTranspose (qShape_rho _), ?_⟩⟩
    change qn (su2FundRep.ρ (stapleAt q.1 q.2 V))ᴴ ≤ 1
    rw [qn_conjTranspose (qShape_rho _), qn_rho]
  · exact ⟨matCont_stapleRho q, fun V ↦ ⟨qShape_rho _, le_of_eq (qn_rho _)⟩⟩

theorem stapleFill_update (b : Bool) (q : Plaquette3D M × Fin 4) (V : Link3D M → SU2Group)
    {e' : Link3D M} (h : e' ∉ plaqLinkSet q.1) (x : SU2Group) :
    stapleFill b q (Function.update V e' x) = stapleFill b q V := by
  have hst : stapleAt q.1 q.2 (Function.update V e' x) = stapleAt q.1 q.2 V :=
    stapleAt_update_of_forall_ne q.1 q.2 V e' x fun j hj ↦ h (mem_plaqLinkSet.mpr ⟨j, hj⟩)
  cases b
  · change (su2FundRep.ρ (stapleAt q.1 q.2 (Function.update V e' x)))ᴴ =
      (su2FundRep.ρ (stapleAt q.1 q.2 V))ᴴ
    rw [hst]
  · change su2FundRep.ρ (stapleAt q.1 q.2 (Function.update V e' x)) =
      su2FundRep.ρ (stapleAt q.1 q.2 V)
    rw [hst]

/-- A letter of a word: a link in a slot, in the defining representation or in its conjugate
transpose, or a matrix function of the field. -/
inductive Letter (M : Fin 3 → ℕ) : Type
  | slot (e : Link3D M) (b : Bool) : Letter M
  | fill (F : (Link3D M → SU2Group) → Matrix (Fin 2) (Fin 2) ℂ) : Letter M

/-- The matrix of a letter at a field. -/
def letterVal : Letter M → (Link3D M → SU2Group) → Matrix (Fin 2) (Fin 2) ℂ
  | Letter.slot e b, V => slotRho b (V e)
  | Letter.fill F, V => F V

/-- The product of the matrices of the letters of a word. -/
def wordVal : List (Letter M) → (Link3D M → SU2Group) → Matrix (Fin 2) (Fin 2) ℂ
  | [], _ => 1
  | x :: l, V => letterVal x V * wordVal l V

/-- The links in the slots of a word. -/
def slotLinks : List (Letter M) → List (Link3D M)
  | [] => []
  | Letter.slot e _ :: l => e :: slotLinks l
  | Letter.fill _ :: l => slotLinks l

theorem letterVal_slot (e : Link3D M) (b : Bool) (V : Link3D M → SU2Group) :
    letterVal (Letter.slot e b) V = slotRho b (V e) := rfl

theorem letterVal_fill (F : (Link3D M → SU2Group) → Matrix (Fin 2) (Fin 2) ℂ)
    (V : Link3D M → SU2Group) : letterVal (Letter.fill F) V = F V := rfl

theorem wordVal_cons (x : Letter M) (l : List (Letter M)) (V : Link3D M → SU2Group) :
    wordVal (x :: l) V = letterVal x V * wordVal l V := rfl

theorem slotLinks_slot (e : Link3D M) (b : Bool) (l : List (Letter M)) :
    slotLinks (Letter.slot e b :: l) = e :: slotLinks l := rfl

theorem slotLinks_fill (F : (Link3D M → SU2Group) → Matrix (Fin 2) (Fin 2) ℂ)
    (l : List (Letter M)) : slotLinks (Letter.fill F :: l) = slotLinks l := rfl

theorem wordVal_append (l₁ l₂ : List (Letter M)) (V : Link3D M → SU2Group) :
    wordVal (l₁ ++ l₂) V = wordVal l₁ V * wordVal l₂ V := by
  induction l₁ with
  | nil =>
      change wordVal l₂ V = 1 * wordVal l₂ V
      rw [Matrix.one_mul]
  | cons x l ih =>
      change letterVal x V * wordVal (l ++ l₂) V = letterVal x V * wordVal l V * wordVal l₂ V
      rw [ih, Matrix.mul_assoc]

theorem slotLinks_append (l₁ l₂ : List (Letter M)) :
    slotLinks (l₁ ++ l₂) = slotLinks l₁ ++ slotLinks l₂ := by
  induction l₁ with
  | nil => rfl
  | cons x l ih =>
      cases x with
      | slot e b =>
          change e :: slotLinks (l ++ l₂) = e :: slotLinks l ++ slotLinks l₂
          rw [ih, List.cons_append]
      | fill F =>
          change slotLinks (l ++ l₂) = slotLinks l ++ slotLinks l₂
          exact ih

theorem mem_slotLinks {l : List (Letter M)} {e : Link3D M} :
    e ∈ slotLinks l ↔ ∃ b, Letter.slot e b ∈ l := by
  induction l with
  | nil =>
      constructor
      · intro h
        exact absurd h (by simp [slotLinks])
      · rintro ⟨b, hb⟩
        exact absurd hb (by simp)
  | cons x l ih =>
      cases x with
      | slot e' b' =>
          rw [slotLinks_slot]
          constructor
          · intro h
            rcases List.mem_cons.mp h with h | h
            · exact ⟨b', by rw [h]; exact List.mem_cons.mpr (Or.inl rfl)⟩
            · obtain ⟨b, hb⟩ := ih.mp h
              exact ⟨b, List.mem_cons.mpr (Or.inr hb)⟩
          · rintro ⟨b, hb⟩
            rcases List.mem_cons.mp hb with h | h
            · exact List.mem_cons.mpr (Or.inl (Letter.slot.inj h).1)
            · exact List.mem_cons.mpr (Or.inr (ih.mpr ⟨b, h⟩))
      | fill F =>
          rw [slotLinks_fill]
          constructor
          · intro h
            obtain ⟨b, hb⟩ := ih.mp h
            exact ⟨b, List.mem_cons.mpr (Or.inr hb)⟩
          · rintro ⟨b, hb⟩
            rcases List.mem_cons.mp hb with h | h
            · exact nomatch h
            · exact ih.mpr ⟨b, h⟩

/-- A word whose slots hold different links and whose matrix functions are continuous, of
quaternion shape, of size at most one, and do not see the links of the slots off `S`. -/
def GoodOff (S : Finset (Link3D M)) (l : List (Letter M)) : Prop :=
  (slotLinks l).Nodup ∧ ∀ F, Letter.fill F ∈ l → QFill F ∧
    ∀ e ∈ slotLinks l, e ∉ S → ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      F (Function.update V e x) = F V

theorem letterVal_q {x : Letter M} (hx : ∀ F, x = Letter.fill F → QFill F) :
    MatCont (letterVal x) ∧ ∀ V, QShape (letterVal x V) ∧ qn (letterVal x V) ≤ 1 := by
  cases x with
  | slot e b =>
      refine ⟨fun i j ↦ (slotRho_cont b i j).comp (continuous_apply e), fun V ↦ ?_⟩
      have h := slotRho_shape b (V e)
      exact ⟨h.1, le_of_eq h.2⟩
  | fill F => exact hx F rfl

/-- A word of letters of quaternion shape is continuous, of quaternion shape and of size at
most one. -/
theorem wordVal_q {l : List (Letter M)} (hl : ∀ F, Letter.fill F ∈ l → QFill F) :
    MatCont (wordVal l) ∧ ∀ V, QShape (wordVal l V) ∧ qn (wordVal l V) ≤ 1 := by
  induction l with
  | nil =>
      refine ⟨matCont_one, fun V ↦ ⟨qShape_one, ?_⟩⟩
      change qn (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ 1
      simp [qn]
  | cons x l ih =>
      have hx := letterVal_q (x := x) fun F hF ↦ hl F (by
        rw [hF]
        exact List.mem_cons.mpr (Or.inl rfl))
      have hr := ih fun F hF ↦ hl F (List.mem_cons.mpr (Or.inr hF))
      refine ⟨matCont_mul hx.1 hr.1, fun V ↦ ?_⟩
      have h1 := hx.2 V
      have h2 := hr.2 V
      refine ⟨qShape_mul h1.1 h2.1, ?_⟩
      change qn (letterVal x V * wordVal l V) ≤ 1
      rw [qn_mul h1.1 h2.1]
      calc qn (letterVal x V) * qn (wordVal l V) ≤ 1 * 1 :=
            mul_le_mul h1.2 h2.2 (qn_nonneg _) zero_le_one
        _ = 1 := one_mul 1

theorem wordVal_update {l : List (Letter M)} {e : Link3D M}
    (h : ∀ x ∈ l, ∀ (V : Link3D M → SU2Group) (g : SU2Group),
      letterVal x (Function.update V e g) = letterVal x V)
    (V : Link3D M → SU2Group) (g : SU2Group) :
    wordVal l (Function.update V e g) = wordVal l V := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      change letterVal x (Function.update V e g) * wordVal l (Function.update V e g) =
        letterVal x V * wordVal l V
      rw [h x (List.mem_cons.mpr (Or.inl rfl)) V g,
        ih fun y hy ↦ h y (List.mem_cons.mpr (Or.inr hy))]

/-- A word does not see a link that is in none of its slots and that its matrix functions do
not see. -/
theorem wordVal_update_of_not_mem {l : List (Letter M)} {e : Link3D M}
    (hne : e ∉ slotLinks l)
    (hf : ∀ F, Letter.fill F ∈ l → ∀ (V : Link3D M → SU2Group) (g : SU2Group),
      F (Function.update V e g) = F V)
    (V : Link3D M → SU2Group) (g : SU2Group) :
    wordVal l (Function.update V e g) = wordVal l V := by
  refine wordVal_update (fun x hx V g ↦ ?_) V g
  cases x with
  | slot e' b =>
      have hne' : e' ≠ e := fun h ↦ hne (mem_slotLinks.mpr ⟨b, by
        rw [← h]
        exact hx⟩)
      change slotRho b (Function.update V e g e') = slotRho b (V e')
      rw [Function.update_of_ne hne']
  | fill F => exact hf F hx V g

open Classical in
/-- A slot whose link is in `S` becomes a matrix function. -/
def demoteLetter (S : Finset (Link3D M)) : Letter M → Letter M
  | Letter.slot e b =>
      if e ∈ S then Letter.fill (letterVal (Letter.slot e b)) else Letter.slot e b
  | Letter.fill F => Letter.fill F

/-- The word with every slot whose link is in `S` turned into a matrix function. -/
def demote (S : Finset (Link3D M)) (l : List (Letter M)) : List (Letter M) :=
  l.map (demoteLetter S)

theorem demoteLetter_slot_mem {S : Finset (Link3D M)} {e : Link3D M} (b : Bool) (h : e ∈ S) :
    demoteLetter S (Letter.slot e b) = Letter.fill (letterVal (Letter.slot e b)) := by
  simp [demoteLetter, h]

theorem demoteLetter_slot_not_mem {S : Finset (Link3D M)} {e : Link3D M} (b : Bool)
    (h : e ∉ S) : demoteLetter S (Letter.slot e b) = Letter.slot e b := by
  simp [demoteLetter, h]

theorem demoteLetter_fill (S : Finset (Link3D M))
    (F : (Link3D M → SU2Group) → Matrix (Fin 2) (Fin 2) ℂ) :
    demoteLetter S (Letter.fill F) = Letter.fill F := rfl

theorem letterVal_demoteLetter (S : Finset (Link3D M)) (x : Letter M)
    (V : Link3D M → SU2Group) : letterVal (demoteLetter S x) V = letterVal x V := by
  cases x with
  | slot e b =>
      by_cases h : e ∈ S
      · rw [demoteLetter_slot_mem b h, letterVal_fill]
      · rw [demoteLetter_slot_not_mem b h]
  | fill F => rfl

/-- A word keeps its value when slots are turned into matrix functions. -/
theorem wordVal_demote (S : Finset (Link3D M)) (l : List (Letter M))
    (V : Link3D M → SU2Group) : wordVal (demote S l) V = wordVal l V := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      change letterVal (demoteLetter S x) V * wordVal (demote S l) V =
        letterVal x V * wordVal l V
      rw [letterVal_demoteLetter, ih]

theorem slotLinks_demote_sublist (S : Finset (Link3D M)) (l : List (Letter M)) :
    (slotLinks (demote S l)).Sublist (slotLinks l) := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons x l ih =>
      cases x with
      | slot e b =>
          by_cases h : e ∈ S
          · change (slotLinks (demoteLetter S (Letter.slot e b) :: demote S l)).Sublist _
            rw [demoteLetter_slot_mem b h, slotLinks_fill, slotLinks_slot]
            exact List.Sublist.cons _ ih
          · change (slotLinks (demoteLetter S (Letter.slot e b) :: demote S l)).Sublist _
            rw [demoteLetter_slot_not_mem b h, slotLinks_slot, slotLinks_slot]
            exact List.Sublist.cons_cons _ ih
      | fill F =>
          change (slotLinks (Letter.fill F :: demote S l)).Sublist _
          rw [slotLinks_fill, slotLinks_fill]
          exact ih

theorem mem_slotLinks_demote {S : Finset (Link3D M)} {l : List (Letter M)} {e : Link3D M} :
    e ∈ slotLinks (demote S l) ↔ e ∈ slotLinks l ∧ e ∉ S := by
  induction l with
  | nil =>
      change e ∈ ([] : List (Link3D M)) ↔ e ∈ ([] : List (Link3D M)) ∧ e ∉ S
      simp
  | cons x l ih =>
      cases x with
      | slot e' b =>
          by_cases h : e' ∈ S
          · change e ∈ slotLinks (demoteLetter S (Letter.slot e' b) :: demote S l) ↔ _
            rw [demoteLetter_slot_mem b h, slotLinks_fill, slotLinks_slot, ih, List.mem_cons]
            constructor
            · rintro ⟨h1, h2⟩
              exact ⟨Or.inr h1, h2⟩
            · rintro ⟨h1 | h1, h2⟩
              · exact absurd (by rw [h1]; exact h) h2
              · exact ⟨h1, h2⟩
          · change e ∈ slotLinks (demoteLetter S (Letter.slot e' b) :: demote S l) ↔ _
            rw [demoteLetter_slot_not_mem b h, slotLinks_slot, slotLinks_slot, List.mem_cons,
              List.mem_cons, ih]
            constructor
            · rintro (h1 | ⟨h1, h2⟩)
              · exact ⟨Or.inl h1, by rw [h1]; exact h⟩
              · exact ⟨Or.inr h1, h2⟩
            · rintro ⟨h1 | h1, h2⟩
              · exact Or.inl h1
              · exact Or.inr ⟨h1, h2⟩
      | fill F =>
          change e ∈ slotLinks (Letter.fill F :: demote S l) ↔ _
          rw [slotLinks_fill, slotLinks_fill, ih]

theorem fill_mem_demote {S : Finset (Link3D M)} {l : List (Letter M)}
    {F : (Link3D M → SU2Group) → Matrix (Fin 2) (Fin 2) ℂ}
    (h : Letter.fill F ∈ demote S l) :
    Letter.fill F ∈ l ∨
      ∃ e b, Letter.slot e b ∈ l ∧ e ∈ S ∧ F = letterVal (Letter.slot e b) := by
  obtain ⟨x, hx, hxF⟩ := List.mem_map.mp h
  cases x with
  | slot e b =>
      by_cases hS : e ∈ S
      · rw [demoteLetter_slot_mem b hS] at hxF
        exact Or.inr ⟨e, b, hx, hS, (Letter.fill.inj hxF).symm⟩
      · rw [demoteLetter_slot_not_mem b hS] at hxF
        exact nomatch hxF
  | fill F' =>
      rw [demoteLetter_fill] at hxF
      rw [← Letter.fill.inj hxF]
      exact Or.inl hx

/-- **Slots turned into matrix functions.** A word that is good off `S` is good once the slots
whose links are in `S` are turned into matrix functions. -/
theorem good_demote {S : Finset (Link3D M)} {l : List (Letter M)} (hl : GoodOff S l) :
    GoodOff ∅ (demote S l) := by
  refine ⟨List.Nodup.sublist (slotLinks_demote_sublist S l) hl.1, fun F hF ↦ ?_⟩
  rcases fill_mem_demote hF with h | ⟨e, b, _, hS, rfl⟩
  · refine ⟨(hl.2 F h).1, fun e' he' _ V x ↦ ?_⟩
    have h2 := mem_slotLinks_demote.mp he'
    exact (hl.2 F h).2 e' h2.1 h2.2 V x
  · refine ⟨?_, fun e' he' _ V x ↦ ?_⟩
    · have h := letterVal_q (x := Letter.slot e b) fun F hF ↦ nomatch hF
      exact ⟨h.1, h.2⟩
    · have h2 := mem_slotLinks_demote.mp he'
      have hne : e ≠ e' := fun h ↦ h2.2 (by
        rw [← h]
        exact hS)
      change slotRho b (Function.update V e' x e) = slotRho b (V e)
      rw [Function.update_of_ne hne]

/-- **A slot replaced by a matrix function.** If a word is good, and the slot of the link `e`
is replaced by a matrix function of quaternion shape that does not see the links off `S`, the
word is good off `S`. -/
theorem goodOff_replace {S : Finset (Link3D M)} {l₁ l₂ : List (Letter M)} {e : Link3D M}
    {b : Bool} (hl : GoodOff ∅ (l₁ ++ Letter.slot e b :: l₂))
    {F : (Link3D M → SU2Group) → Matrix (Fin 2) (Fin 2) ℂ} (hF : QFill F)
    (hFree : ∀ e' : Link3D M, e' ∉ S → ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      F (Function.update V e' x) = F V) :
    GoodOff S (l₁ ++ Letter.fill F :: l₂) := by
  have hsl : slotLinks (l₁ ++ Letter.slot e b :: l₂) = slotLinks l₁ ++ e :: slotLinks l₂ := by
    rw [slotLinks_append, slotLinks_slot]
  have hsl' : slotLinks (l₁ ++ Letter.fill F :: l₂) = slotLinks l₁ ++ slotLinks l₂ := by
    rw [slotLinks_append, slotLinks_fill]
  have hnd := hl.1
  rw [hsl, List.nodup_middle, List.nodup_cons] at hnd
  have hsub : ∀ e', e' ∈ slotLinks (l₁ ++ Letter.fill F :: l₂) →
      e' ∈ slotLinks (l₁ ++ Letter.slot e b :: l₂) := fun e' he' ↦ by
    rw [hsl]
    rw [hsl'] at he'
    rcases List.mem_append.mp he' with h1 | h1
    · exact List.mem_append.mpr (Or.inl h1)
    · exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr h1)))
  have hold : ∀ F', Letter.fill F' ∈ l₁ ++ Letter.slot e b :: l₂ → QFill F' ∧
      ∀ e' ∈ slotLinks (l₁ ++ Letter.fill F :: l₂), e' ∉ S →
        ∀ (V : Link3D M → SU2Group) (x : SU2Group), F' (Function.update V e' x) = F' V :=
    fun F' hF' ↦ ⟨(hl.2 F' hF').1, fun e' he' _ V x ↦
      (hl.2 F' hF').2 e' (hsub e' he') (Finset.notMem_empty e') V x⟩
  refine ⟨by rw [hsl']; exact hnd.2, fun F' hF' ↦ ?_⟩
  rcases List.mem_append.mp hF' with h | h
  · exact hold F' (List.mem_append.mpr (Or.inl h))
  · rcases List.mem_cons.mp h with h | h
    · rw [Letter.fill.inj h]
      exact ⟨hF, fun e' _ he'S V x ↦ hFree e' he'S V x⟩
    · exact hold F' (List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr h))))

open Classical in
/-- The links in the slots after a slot is replaced and the slots of `S` are turned into
matrix functions. -/
theorem slot_cond_replace {S T : Finset (Link3D M)} {l₁ l₂ : List (Letter M)} {e : Link3D M}
    {b : Bool} {F : (Link3D M → SU2Group) → Matrix (Fin 2) (Fin 2) ℂ}
    (hT : ∀ e', e' ∈ slotLinks (l₁ ++ Letter.slot e b :: l₂) ↔ e' ∈ T) (heS : e ∈ S) :
    ∀ e', e' ∈ slotLinks (demote S (l₁ ++ Letter.fill F :: l₂)) ↔ e' ∈ T \ S := by
  intro e'
  rw [mem_slotLinks_demote, Finset.mem_sdiff, ← hT e', slotLinks_append, slotLinks_append,
    slotLinks_fill, slotLinks_slot, List.mem_append, List.mem_append, List.mem_cons]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact ⟨Or.inl h1, h2⟩
    · exact ⟨Or.inr (Or.inr h1), h2⟩
  · rintro ⟨h1 | h1 | h1, h2⟩
    · exact ⟨Or.inl h1, h2⟩
    · exact absurd (by rw [h1]; exact heS) h2
    · exact ⟨Or.inr h1, h2⟩

/-- The word of the links of a trail: every link in a slot, in its direction. -/
def trailWord (g : List (Link3D M × Bool)) : List (Letter M) :=
  g.map fun x ↦ Letter.slot x.1 x.2

theorem slotLinks_trailWord (g : List (Link3D M × Bool)) :
    slotLinks (trailWord g) = g.map Prod.fst := by
  induction g with
  | nil => rfl
  | cons x g ih =>
      change x.1 :: slotLinks (trailWord g) = x.1 :: g.map Prod.fst
      rw [ih]

/-- The word of a trail is the product of the matrices of its links. -/
theorem wordVal_trailWord (g : List (Link3D M × Bool)) (V : Link3D M → SU2Group) :
    wordVal (trailWord g) V = (g.map fun x ↦ slotRho x.2 (V x.1)).prod := by
  induction g with
  | nil => rfl
  | cons x g ih =>
      rw [List.map_cons, List.prod_cons, ← ih]
      rfl

theorem goodOff_trailWord (S : Finset (Link3D M)) {g : List (Link3D M × Bool)}
    (hnd : (g.map Prod.fst).Nodup) : GoodOff S (trailWord g) := by
  refine ⟨by rw [slotLinks_trailWord]; exact hnd, fun F hF ↦ ?_⟩
  obtain ⟨x, _, hx⟩ := List.mem_map.mp hF
  exact nomatch hx

end Words

/-! ## Section 5. The mean of a link of SU(2) through its staples -/

section SU2

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

theorem wilsonP_cont (β : ℝ) : ∀ p : Plane4, Continuous (wilsonP χ β p) := fun _ ↦
  Real.continuous_exp.comp (continuous_const.mul (continuous_charPlaq SU2Group su2FundRep))

theorem wilsonP_pos (β : ℝ) : ∀ (p : Plane4) (g : SU2Group), 0 < wilsonP χ β p g := fun _ _ ↦
  Real.exp_pos _

theorem spatW_nonneg (β : ℝ) (V : Link3D M → SU2Group) :
    0 ≤ spatW SU2Group (wilsonP χ β) V := by
  unfold spatW
  exact Finset.prod_nonneg fun p _ ↦ (wilsonP_pos β _ _).le

/-- The sum of the matrices of the staples of the squares at the link `e`. -/
def stapleSum (e : Link3D M) (V : Link3D M → SU2Group) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ q ∈ incid e, su2FundRep.ρ (stapleAt q.1 q.2 V)

/-- The weight of a link at Wilson's weight, through the staples of the squares at it. -/
theorem starW_wilsonP_staples (hM : ∀ a, 2 ∣ M a) (β : ℝ) (e : Link3D M)
    (V : Link3D M → SU2Group) (x : SU2Group) :
    starW (wilsonP χ β) (Function.update V e x) e =
      Real.exp (β * ∑ q ∈ incid e, χ (stapleAt q.1 q.2 V * x)) := by
  have hconj : ∀ h u : SU2Group, χ (h * u * h⁻¹) = χ u := fun h u ↦
    charPlaq_conj SU2Group su2FundRep h u
  have hinv : ∀ u : SU2Group, χ u⁻¹ = χ u := fun u ↦ charPlaq_inv SU2Group su2FundRep u
  rw [starW_wilsonP, sum_starSet_eq hM e fun p ↦
    χ (plaquetteHolonomy3D (Function.update V e x) p)]
  refine congrArg Real.exp (congrArg (fun t ↦ β * t) (Finset.sum_congr rfl fun q hq ↦ ?_))
  have h := stapleAt_spec hM hconj hinv V q.1 q.2 x
  rw [mem_incid.mp hq] at h
  exact h

/-- **The weight of a link of SU(2) through its staples.** The sum of the matrices of the
staples at the link is `r` times the matrix of a member `u`, `0 ≤ r ≤ 4`, and the weight of
the link, the other links given, is `exp (β r χ(x u))`. -/
theorem su2_link_tilt_staples (hM : ∀ a, 2 ∣ M a) (β : ℝ) (e : Link3D M)
    (V : Link3D M → SU2Group) :
    ∃ (r : ℝ) (u : SU2Group), 0 ≤ r ∧ r ≤ 4 ∧ stapleSum e V = (r : ℂ) • su2FundRep.ρ u ∧
      ∀ x : SU2Group, starW (wilsonP χ β) (Function.update V e x) e =
        Real.exp (β * r * χ (x * u)) := by
  have hconj : ∀ h u : SU2Group, χ (h * u * h⁻¹) = χ u := fun h u ↦
    charPlaq_conj SU2Group su2FundRep h u
  have hQ : QShape (stapleSum e V) := qShape_sum _ _ fun q _ ↦ qShape_rho _
  obtain ⟨r, u, hr, hr2, hMu⟩ := exists_polar hQ
  refine ⟨r, u, hr, ?_, hMu, fun x ↦ ?_⟩
  · have h1 : qn (stapleSum e V) ≤ ((incid e).card : ℝ) *
        ∑ q ∈ incid e, qn (su2FundRep.ρ (stapleAt q.1 q.2 V)) :=
      qn_sum_le (incid e) fun q ↦ su2FundRep.ρ (stapleAt q.1 q.2 V)
    have h2 : ∑ q ∈ incid e, qn (su2FundRep.ρ (stapleAt q.1 q.2 V)) =
        ((incid e).card : ℝ) := by
      simp only [qn_rho, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h2, ← hr2] at h1
    have hc : ((incid e).card : ℝ) ≤ 4 := by exact_mod_cast card_incid_le hM e
    have hc0 : (0 : ℝ) ≤ ((incid e).card : ℝ) := Nat.cast_nonneg _
    by_contra hlt
    have hlt' := not_le.mp hlt
    have h3 : 0 < (r - 4) * (r + 4) := mul_pos (sub_pos.mpr hlt') (by linarith)
    nlinarith [h3, mul_le_mul hc hc hc0 (by norm_num : (0 : ℝ) ≤ 4)]
  · rw [starW_wilsonP_staples hM β e V x]
    have hsum : ∑ q ∈ incid e, χ (stapleAt q.1 q.2 V * x) = r * χ (x * u) := by
      calc ∑ q ∈ incid e, χ (stapleAt q.1 q.2 V * x)
          = ∑ q ∈ incid e, pr (su2FundRep.ρ (stapleAt q.1 q.2 V)) x :=
            Finset.sum_congr rfl fun q _ ↦ by rw [pr_rho]
        _ = pr (stapleSum e V) x := (pr_sum _ _ x).symm
        _ = r * χ (u * x) := by rw [hMu, pr_smul, pr_rho]
        _ = r * χ (x * u) := by rw [class_comm' hconj u x]
    rw [hsum, mul_assoc]

/-- **The mean of the matrix of a link of SU(2) through its staples.** With `r` times the
matrix of `u` the sum of the matrices of the staples at the link, the mean is the level at
`β r` times the matrix of `u⁻¹`. -/
theorem su2_linkMean_staples (hM : ∀ a, 2 ∣ M a) (β : ℝ) (e : Link3D M)
    (V : Link3D M → SU2Group) :
    ∃ (r : ℝ) (u : SU2Group), 0 ≤ r ∧ r ≤ 4 ∧ stapleSum e V = (r : ℂ) • su2FundRep.ρ u ∧
      linkMean SU2Group (wilsonP χ β) su2FundRep.ρ e V =
        su2Level (β * r) • su2FundRep.ρ u⁻¹ := by
  obtain ⟨r, u, hr, hr4, hMu, hstar⟩ := su2_link_tilt_staples hM β e V
  refine ⟨r, u, hr, hr4, hMu, ?_⟩
  have hχc : Continuous (χ) := continuous_charPlaq SU2Group su2FundRep
  have hfc : Continuous fun g : SU2Group ↦ Real.exp (β * r * χ g) :=
    Real.continuous_exp.comp (continuous_const.mul hχc)
  have hfclass : ∀ h g : SU2Group,
      Real.exp (β * r * χ (h * g * h⁻¹)) = Real.exp (β * r * χ g) := fun h g ↦ by
    rw [charPlaq_conj SU2Group su2FundRep h g]
  have hfpos : 0 < ∫ g, Real.exp (β * r * χ g) ∂(probHaar SU2Group) := by
    refine (integral_pos_iff_support_of_nonneg (fun g ↦ (Real.exp_pos _).le)
      (hfc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr ?_
    have hsupp : Function.support (fun g : SU2Group ↦ Real.exp (β * r * χ g)) = Set.univ :=
      Set.eq_univ_of_forall fun g ↦ (Real.exp_pos _).ne'
    rw [hsupp, measure_univ]
    exact one_pos
  ext i j
  have key := tilted_link_mean (by norm_num : 0 < 2) su2FundRep
    su2FundRep_isSubspaceIrreducible.toIsSchurIrreducible hfc hfclass hfpos.ne' u 1 1 i j
  simp only [Matrix.one_mul, Matrix.mul_one] at key
  change condLink SU2Group (wilsonP χ β) e (fun V ↦ su2FundRep.ρ (V e) i j) V =
    (su2Level (β * r) • su2FundRep.ρ u⁻¹) i j
  unfold condLink linkTotal
  simp only [Function.update_self, hstar]
  rw [Matrix.smul_apply, smul_eq_mul]
  unfold su2Level
  rw [← key]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact mul_comm _ _

/-- The remainder of the mean of a link after `c` times the conjugate transposes of its
staples. -/
def remMat (β c : ℝ) (e : Link3D M) (V : Link3D M → SU2Group) : Matrix (Fin 2) (Fin 2) ℂ :=
  linkMean SU2Group (wilsonP χ β) su2FundRep.ρ e V - (c : ℂ) • (stapleSum e V)ᴴ

theorem linkMean_eq_staples_add_rem (β c : ℝ) (e : Link3D M) (V : Link3D M → SU2Group) :
    linkMean SU2Group (wilsonP χ β) su2FundRep.ρ e V =
      (c : ℂ) • (stapleSum e V)ᴴ + remMat β c e V := by
  unfold remMat
  abel

theorem linkMean_conj_eq_staples_add_rem (β c : ℝ) (e : Link3D M)
    (V : Link3D M → SU2Group) :
    (linkMean SU2Group (wilsonP χ β) su2FundRep.ρ e V)ᴴ =
      (c : ℂ) • stapleSum e V + (remMat β c e V)ᴴ := by
  unfold remMat
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose,
    Complex.star_def, Complex.conj_ofReal]
  abel

/-- **The remainder is of quaternion shape and of size at most `η`**, when the level is
within `η` of `c r` on `0 ≤ r ≤ 4`. -/
theorem remMat_shape (hM : ∀ a, 2 ∣ M a) {β c η : ℝ}
    (hlev : ∀ r : ℝ, 0 ≤ r → r ≤ 4 → |(su2Level (β * r)).re - c * r| ≤ η)
    (e : Link3D M) (V : Link3D M → SU2Group) :
    QShape (remMat β c e V) ∧ qn (remMat β c e V) ≤ η ^ 2 := by
  obtain ⟨r, u, hr, hr4, hMu, hmean⟩ := su2_linkMean_staples hM β e V
  have hlv : su2Level (β * r) = (((su2Level (β * r)).re : ℝ) : ℂ) := by
    have h := su2Level_eq (β * r)
    rw [h, Complex.ofReal_re]
  have h1 : (stapleSum e V)ᴴ = (r : ℂ) • su2FundRep.ρ u⁻¹ := by
    rw [hMu, Matrix.conjTranspose_smul, ρ_inv_eq_conjTranspose SU2Group su2FundRep u,
      Complex.star_def, Complex.conj_ofReal]
  have hrem : remMat β c e V =
      ((((su2Level (β * r)).re - c * r : ℝ)) : ℂ) • su2FundRep.ρ u⁻¹ := by
    unfold remMat
    rw [hmean, h1, smul_smul, ← sub_smul]
    congr 1
    rw [Complex.ofReal_sub, Complex.ofReal_mul, ← hlv]
  have hb := hlev r hr hr4
  rw [hrem]
  refine ⟨qShape_smul (qShape_rho _) _, ?_⟩
  rw [qn_smul, qn_rho, mul_one]
  exact sq_le_sq' (neg_le_of_abs_le hb) (le_of_abs_le hb)

theorem matCont_stapleSum (e : Link3D M) : MatCont (stapleSum e) := fun i j ↦ by
  unfold stapleSum
  simp only [Matrix.sum_apply]
  exact continuous_finsetSum _ fun q _ ↦ matCont_stapleRho q i j

theorem matCont_remMat (β c : ℝ) (e : Link3D M) : MatCont (remMat β c e) := fun i j ↦ by
  unfold remMat
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  exact (matCont_linkMean SU2Group (wilsonP_cont β) (wilsonP_pos β) su2FundRep.ρ_cont e i j).sub
    (continuous_const.mul (matCont_conjTranspose (matCont_stapleSum e) i j))

theorem stapleSum_update (e e' : Link3D M) (V : Link3D M → SU2Group) (x : SU2Group)
    (h : ∀ q ∈ incid e, e' ∉ plaqLinkSet q.1) :
    stapleSum e (Function.update V e' x) = stapleSum e V := by
  unfold stapleSum
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [stapleAt_update_of_forall_ne q.1 q.2 V e' x fun j hj ↦
    h q hq (mem_plaqLinkSet.mpr ⟨j, hj⟩)]

/-- The mean of a link does not see a link that lies on no square at it. -/
theorem linkMean_update_of_not_mem_nbhd (hM : ∀ a, 2 ∣ M a) (β : ℝ) {e e' : Link3D M}
    (he' : e' ∉ nbhd e) (V : Link3D M → SU2Group) (x : SU2Group) :
    linkMean SU2Group (wilsonP χ β) su2FundRep.ρ e (Function.update V e' x) =
      linkMean SU2Group (wilsonP χ β) su2FundRep.ρ e V := by
  classical
  have hne : e' ≠ e := fun h ↦ he' (by
    rw [h]
    exact mem_nbhd_self e)
  have hno : ∀ (p : Plaquette3D M) (i j : Fin 4), plaqLinks3D p i = e →
      plaqLinks3D p j = e' → False := fun p i j hi hj ↦
    he' (plaqLinkSet_subset_nbhd (q := (p, i)) (mem_incid.mpr hi)
      (mem_plaqLinkSet.mpr ⟨j, hj⟩))
  have hfree : MutuallyFree ({e, e'} : Finset (Link3D M)) := by
    intro p i j hi hj
    rw [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact plaqLinks3D_injective hM p (hi.trans hj.symm)
    · exact (hno p i j hi hj).elim
    · exact (hno p j i hj hi).elim
    · exact plaqLinks3D_injective hM p (hi.trans hj.symm)
  ext i j
  exact condLink_update_of_ne SU2Group (wilsonP χ β) hfree (Finset.mem_insert_self e _)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self e')) hne
    (fun V y ↦ by simp only [Function.update_of_ne (Ne.symm hne)]) V x

theorem remMat_update (hM : ∀ a, 2 ∣ M a) (β c : ℝ) {e e' : Link3D M} (he' : e' ∉ nbhd e)
    (V : Link3D M → SU2Group) (x : SU2Group) :
    remMat β c e (Function.update V e' x) = remMat β c e V := by
  unfold remMat
  rw [linkMean_update_of_not_mem_nbhd hM β he' V x,
    stapleSum_update e e' V x fun q hq h ↦ he' (plaqLinkSet_subset_nbhd hq h)]

/-- The matrix that stands for a link in a slot when the link is replaced by the remainder of
its mean, divided by `η`. -/
def remFill (β c η : ℝ) : Bool → Link3D M → (Link3D M → SU2Group) → Matrix (Fin 2) (Fin 2) ℂ
  | false, e, V => ((η⁻¹ : ℝ) : ℂ) • remMat β c e V
  | true, e, V => ((η⁻¹ : ℝ) : ℂ) • (remMat β c e V)ᴴ

theorem qFill_remFill (hM : ∀ a, 2 ∣ M a) {β c η : ℝ} (hη : 0 < η)
    (hlev : ∀ r : ℝ, 0 ≤ r → r ≤ 4 → |(su2Level (β * r)).re - c * r| ≤ η)
    (b : Bool) (e : Link3D M) : QFill (remFill β c η b e) := by
  have hsh := fun V : Link3D M → SU2Group ↦ remMat_shape hM hlev e V
  have key : ∀ Q : Matrix (Fin 2) (Fin 2) ℂ, QShape Q → qn Q ≤ η ^ 2 →
      QShape (((η⁻¹ : ℝ) : ℂ) • Q) ∧ qn (((η⁻¹ : ℝ) : ℂ) • Q) ≤ 1 := fun Q hQ hq ↦ by
    refine ⟨qShape_smul hQ _, ?_⟩
    rw [qn_smul]
    calc η⁻¹ ^ 2 * qn Q ≤ η⁻¹ ^ 2 * η ^ 2 := mul_le_mul_of_nonneg_left hq (sq_nonneg _)
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hη.ne', one_pow]
  cases b
  · refine ⟨fun i j ↦ ?_, fun V ↦ key _ (hsh V).1 (hsh V).2⟩
    change Continuous fun V : Link3D M → SU2Group ↦ (((η⁻¹ : ℝ) : ℂ) • remMat β c e V) i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact continuous_const.mul (matCont_remMat β c e i j)
  · refine ⟨fun i j ↦ ?_, fun V ↦ key _ (qShape_conjTranspose (hsh V).1) (by
      rw [qn_conjTranspose (hsh V).1]
      exact (hsh V).2)⟩
    change Continuous fun V : Link3D M → SU2Group ↦
      (((η⁻¹ : ℝ) : ℂ) • (remMat β c e V)ᴴ) i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact continuous_const.mul (matCont_conjTranspose (matCont_remMat β c e) i j)

theorem remFill_update (hM : ∀ a, 2 ∣ M a) (β c η : ℝ) (b : Bool) {e e' : Link3D M}
    (he' : e' ∉ nbhd e) (V : Link3D M → SU2Group) (x : SU2Group) :
    remFill β c η b e (Function.update V e' x) = remFill β c η b e V := by
  have h := remMat_update hM β c he' V x
  cases b
  · change ((η⁻¹ : ℝ) : ℂ) • remMat β c e (Function.update V e' x) =
      ((η⁻¹ : ℝ) : ℂ) • remMat β c e V
    rw [h]
  · change ((η⁻¹ : ℝ) : ℂ) • (remMat β c e (Function.update V e' x))ᴴ =
      ((η⁻¹ : ℝ) : ℂ) • (remMat β c e V)ᴴ
    rw [h]

/-- **The mean of a link in a slot**: `c` times the sum over the squares at the link of the
matrices of the staples, plus `η` times the remainder divided by `η`. -/
theorem linkMean_slotRho_eq {β c η : ℝ} (hη : η ≠ 0) (b : Bool) (e : Link3D M)
    (V : Link3D M → SU2Group) :
    linkMean SU2Group (wilsonP χ β) (slotRho b) e V =
      ∑ q ∈ incid e, (c : ℂ) • stapleFill b q V + (η : ℂ) • remFill β c η b e V := by
  have hη' : (η : ℂ) * ((η⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hη, Complex.ofReal_one]
  cases b
  · change linkMean SU2Group (wilsonP χ β) su2FundRep.ρ e V =
      ∑ q ∈ incid e, (c : ℂ) • (su2FundRep.ρ (stapleAt q.1 q.2 V))ᴴ +
        (η : ℂ) • (((η⁻¹ : ℝ) : ℂ) • remMat β c e V)
    rw [smul_smul, hη', one_smul, ← Finset.smul_sum, ← Matrix.conjTranspose_sum]
    exact linkMean_eq_staples_add_rem β c e V
  · change linkMean SU2Group (wilsonP χ β) (fun g ↦ (su2FundRep.ρ g)ᴴ) e V =
      ∑ q ∈ incid e, (c : ℂ) • su2FundRep.ρ (stapleAt q.1 q.2 V) +
        (η : ℂ) • (((η⁻¹ : ℝ) : ℂ) • (remMat β c e V)ᴴ)
    rw [linkMean_conjTranspose, smul_smul, hη', one_smul, ← Finset.smul_sum]
    exact linkMean_conj_eq_staples_add_rem β c e V

/-! ## Section 6. The bound of the words over a set of links -/

/-- **The bound of the words over `T`.** For every good word whose slots hold the links of
`T`, and every continuous `Φ` that does not see the links of `T`: the integral of the trace of
the word times `Φ` against the weight of the slice is at most `K` times the integral of `‖Φ‖`
against the weight. -/
def WordBound (β : ℝ) (T : Finset (Link3D M)) (K : ℝ) : Prop :=
  ∀ l : List (Letter M), GoodOff ∅ l → (∀ e, e ∈ slotLinks l ↔ e ∈ T) →
    ∀ Φ : (Link3D M → SU2Group) → ℂ, Continuous Φ →
      (∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
        Φ (Function.update V e x) = Φ V) →
      ‖∫ V, (wordVal l V).trace * Φ V * ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ)
          ∂(sliceHaar3D SU2Group M)‖ ≤
        K * ∫ V, ‖Φ V‖ * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)

theorem norm_integral_le_of_bound (β : ℝ) {Y Φ : (Link3D M → SU2Group) → ℂ} {C : ℝ}
    (hY : ∀ V, ‖Y V‖ ≤ C) (hΦc : Continuous Φ) :
    ‖∫ V, Y V * Φ V * ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ)
        ∂(sliceHaar3D SU2Group M)‖ ≤
      C * ∫ V, ‖Φ V‖ * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  have hs0 : ∀ V : Link3D M → SU2Group, 0 ≤ spatW SU2Group (wilsonP χ β) V := spatW_nonneg β
  have hcR : Continuous fun V : Link3D M → SU2Group ↦
      ‖Φ V‖ * spatW SU2Group (wilsonP χ β) V :=
    hΦc.norm.mul (continuous_spatW SU2Group (wilsonP_cont β))
  calc ‖∫ V, Y V * Φ V * ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ)
        ∂(sliceHaar3D SU2Group M)‖
      ≤ ∫ V, ‖Y V * Φ V * ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ)‖
          ∂(sliceHaar3D SU2Group M) := norm_integral_le_integral_norm _
    _ ≤ ∫ V, C * (‖Φ V‖ * spatW SU2Group (wilsonP χ β) V) ∂(sliceHaar3D SU2Group M) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun V ↦ norm_nonneg _)
          ((continuous_const.mul hcR).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (Filter.Eventually.of_forall fun V ↦ ?_)
        change ‖Y V * Φ V * ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ)‖ ≤
          C * (‖Φ V‖ * spatW SU2Group (wilsonP χ β) V)
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs0 V), mul_assoc]
        exact mul_le_mul_of_nonneg_right (hY V) (mul_nonneg (norm_nonneg _) (hs0 V))
    _ = C * ∫ V, ‖Φ V‖ * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
        integral_const_mul _ _

/-- The integral against the weight of the slice of a sum of terms and a last term. -/
theorem integral_lincomb (β : ℝ) {ι : Type*} (s : Finset ι) (a b : ℂ)
    {Y : ι → (Link3D M → SU2Group) → ℂ} {Z X Φ : (Link3D M → SU2Group) → ℂ}
    (hY : ∀ i, Continuous (Y i)) (hZ : Continuous Z) (hΦc : Continuous Φ)
    (hX : ∀ V, X V = ∑ i ∈ s, a * Y i V + b * Z V) :
    ∫ V, X V * Φ V * ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) ∂(sliceHaar3D SU2Group M) =
      a * ∑ i ∈ s, ∫ V, Y i V * Φ V * ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ)
          ∂(sliceHaar3D SU2Group M) +
        b * ∫ V, Z V * Φ V * ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ)
          ∂(sliceHaar3D SU2Group M) := by
  have hW : Continuous fun V : Link3D M → SU2Group ↦
      ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_spatW SU2Group (wilsonP_cont β))
  have hI : ∀ {F : (Link3D M → SU2Group) → ℂ}, Continuous F →
      Integrable (fun V ↦ F V * Φ V * ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ))
        (sliceHaar3D SU2Group M) := fun hF ↦
    ((hF.mul hΦc).mul hW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ∫ V, X V * Φ V * ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) ∂(sliceHaar3D SU2Group M)
      = ∫ V, (∑ i ∈ s, a * (Y i V * Φ V * ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ))) +
          b * (Z V * Φ V * ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ))
          ∂(sliceHaar3D SU2Group M) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
        change X V * Φ V * ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) = _
        rw [hX V, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
        congr 1
        · exact Finset.sum_congr rfl fun i _ ↦ by ring
        · ring
    _ = (∫ V, ∑ i ∈ s, a * (Y i V * Φ V * ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ))
          ∂(sliceHaar3D SU2Group M)) +
        ∫ V, b * (Z V * Φ V * ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ))
          ∂(sliceHaar3D SU2Group M) :=
        integral_add (integrable_finsetSum _ fun i _ ↦ (hI (hY i)).const_mul a)
          ((hI hZ).const_mul b)
    _ = a * ∑ i ∈ s, ∫ V, Y i V * Φ V * ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ)
          ∂(sliceHaar3D SU2Group M) +
        b * ∫ V, Z V * Φ V * ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ)
          ∂(sliceHaar3D SU2Group M) := by
        rw [integral_finsetSum _ fun i _ ↦ (hI (hY i)).const_mul a, integral_const_mul,
          Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _

/-- The words over any set are bounded by two. -/
theorem wordBound_two (β : ℝ) (T : Finset (Link3D M)) : WordBound β T 2 := by
  intro l hl _ Φ hΦc _
  have hq := wordVal_q fun F hF ↦ (hl.2 F hF).1
  exact norm_integral_le_of_bound β (fun V ↦ norm_trace_le_two (hq.2 V).1 (hq.2 V).2) hΦc

theorem wordBound_mono {β : ℝ} {T : Finset (Link3D M)} {K K' : ℝ} (h : WordBound β T K)
    (hK : K ≤ K') : WordBound β T K' := by
  intro l hl hT Φ hΦc hΦ
  refine le_trans (h l hl hT Φ hΦc hΦ) (mul_le_mul_of_nonneg_right hK ?_)
  exact integral_nonneg fun V ↦ mul_nonneg (norm_nonneg _) (spatW_nonneg β V)

/-- A word that is good off `S`, with the links of `T` in its slots off `S`, has the bound
of the words over `T`. -/
theorem wordBound_of_goodOff {β K : ℝ} {T S : Finset (Link3D M)} (h : WordBound β T K)
    {l : List (Letter M)} (hl : GoodOff S l)
    (hT : ∀ e, (e ∈ slotLinks l ∧ e ∉ S) ↔ e ∈ T)
    {Φ : (Link3D M → SU2Group) → ℂ} (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) :
    ‖∫ V, (wordVal l V).trace * Φ V * ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ)
        ∂(sliceHaar3D SU2Group M)‖ ≤
      K * ∫ V, ‖Φ V‖ * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  have h1 := h (demote S l) (good_demote hl)
    (fun e ↦ by
      rw [mem_slotLinks_demote]
      exact hT e) Φ hΦc hΦ
  simp only [wordVal_demote] at h1
  exact h1

open Classical in
/-- **One more link.** Let `e` be a link of `T`. If the words over `T` less the links of the
square `q` are bounded by `K q`, for every square `q` at `e`, and the words over `T` less the
links of all the squares at `e` are bounded by `K0`, then the words over `T` are bounded by
`c` times the sum of the `K q` plus `η K0`. -/
theorem wordBound_step (hM : ∀ a, 2 ∣ M a) {β c η : ℝ} (hc : 0 ≤ c) (hη : 0 < η)
    (hlev : ∀ r : ℝ, 0 ≤ r → r ≤ 4 → |(su2Level (β * r)).re - c * r| ≤ η)
    {T : Finset (Link3D M)} {e : Link3D M} (he : e ∈ T)
    {K : Plaquette3D M × Fin 4 → ℝ} {K0 : ℝ}
    (hK : ∀ q ∈ incid e, WordBound β (T \ plaqLinkSet q.1) (K q))
    (hK0 : WordBound β (T \ nbhd e) K0) :
    WordBound β T (c * ∑ q ∈ incid e, K q + η * K0) := by
  intro l hl hT Φ hΦc hΦ
  obtain ⟨b, hb⟩ := mem_slotLinks.mp ((hT e).mpr he)
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hb
  have heS : e ∈ slotLinks (l₁ ++ Letter.slot e b :: l₂) := (hT e).mpr he
  have hsl : slotLinks (l₁ ++ Letter.slot e b :: l₂) = slotLinks l₁ ++ e :: slotLinks l₂ := by
    rw [slotLinks_append, slotLinks_slot]
  have hnd := hl.1
  rw [hsl, List.nodup_middle, List.nodup_cons] at hnd
  have he1 : e ∉ slotLinks l₁ := fun h ↦ hnd.1 (List.mem_append.mpr (Or.inl h))
  have he2 : e ∉ slotLinks l₂ := fun h ↦ hnd.1 (List.mem_append.mpr (Or.inr h))
  have hm1 : ∀ F, Letter.fill F ∈ l₁ → Letter.fill F ∈ l₁ ++ Letter.slot e b :: l₂ :=
    fun F hF ↦ List.mem_append.mpr (Or.inl hF)
  have hm2 : ∀ F, Letter.fill F ∈ l₂ → Letter.fill F ∈ l₁ ++ Letter.slot e b :: l₂ :=
    fun F hF ↦ List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr hF)))
  have hq1 := wordVal_q (l := l₁) fun F hF ↦ (hl.2 F (hm1 F hF)).1
  have hq2 := wordVal_q (l := l₂) fun F hF ↦ (hl.2 F (hm2 F hF)).1
  have hf1 : ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      wordVal l₁ (Function.update V e x) = wordVal l₁ V :=
    wordVal_update_of_not_mem he1 fun F hF V g ↦
      (hl.2 F (hm1 F hF)).2 e heS (Finset.notMem_empty e) V g
  have hf2 : ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      wordVal l₂ (Function.update V e x) = wordVal l₂ V :=
    wordVal_update_of_not_mem he2 fun F hF V g ↦
      (hl.2 F (hm2 F hF)).2 e heS (Finset.notMem_empty e) V g
  have hrepl : ∀ (F : (Link3D M → SU2Group) → Matrix (Fin 2) (Fin 2) ℂ)
      (V : Link3D M → SU2Group),
      wordVal (l₁ ++ Letter.fill F :: l₂) V = wordVal l₁ V * F V * wordVal l₂ V :=
    fun F V ↦ by
      rw [wordVal_append, wordVal_cons, letterVal_fill, Matrix.mul_assoc]
  have hword : ∀ V : Link3D M → SU2Group,
      wordVal (l₁ ++ Letter.slot e b :: l₂) V =
        wordVal l₁ V * slotRho b (V e) * wordVal l₂ V := fun V ↦ by
    rw [wordVal_append, wordVal_cons, letterVal_slot, Matrix.mul_assoc]
  have hXc : Continuous fun V : Link3D M → SU2Group ↦
      (wordVal l₁ V * slotRho b (V e) * wordVal l₂ V).trace :=
    matCont_trace (matCont_mul (matCont_mul hq1.1 (matCont_link (slotRho_cont b) e)) hq2.1)
  have h1 := integral_condLink SU2Group hM (wilsonP_cont β) (wilsonP_pos β) e hXc hΦc
    (hΦ e he)
  have h2 : ∀ V : Link3D M → SU2Group,
      condLink SU2Group (wilsonP χ β) e
          (fun V ↦ (wordVal l₁ V * slotRho b (V e) * wordVal l₂ V).trace) V =
        ∑ q ∈ incid e, (c : ℂ) * (wordVal l₁ V * stapleFill b q V * wordVal l₂ V).trace +
          (η : ℂ) * (wordVal l₁ V * remFill β c η b e V * wordVal l₂ V).trace := fun V ↦ by
    rw [condLink_trace_sandwich SU2Group (wilsonP_cont β) e hq1.1 hq2.1 hf1 hf2
        (slotRho_cont b) V,
      linkMean_slotRho_eq (c := c) hη.ne' b e V, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add,
      Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hY : ∀ q : Plaquette3D M × Fin 4, Continuous fun V : Link3D M → SU2Group ↦
      (wordVal l₁ V * stapleFill b q V * wordVal l₂ V).trace := fun q ↦
    matCont_trace (matCont_mul (matCont_mul hq1.1 (qFill_stapleFill b q).1) hq2.1)
  have hZ : Continuous fun V : Link3D M → SU2Group ↦
      (wordVal l₁ V * remFill β c η b e V * wordVal l₂ V).trace :=
    matCont_trace (matCont_mul (matCont_mul hq1.1 (qFill_remFill hM hη hlev b e).1) hq2.1)
  have heq := integral_lincomb β (incid e) (c : ℂ) (η : ℂ) hY hZ hΦc h2
  have hbq : ∀ q ∈ incid e,
      ‖∫ V, (wordVal l₁ V * stapleFill b q V * wordVal l₂ V).trace * Φ V *
          ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) ∂(sliceHaar3D SU2Group M)‖ ≤
        K q * ∫ V, ‖Φ V‖ * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
    fun q hq ↦ by
      have hg : GoodOff (plaqLinkSet q.1) (l₁ ++ Letter.fill (stapleFill b q) :: l₂) :=
        goodOff_replace hl (qFill_stapleFill b q) fun e' he' V x ↦
          stapleFill_update b q V he' x
      have h := hK q hq (demote (plaqLinkSet q.1) (l₁ ++ Letter.fill (stapleFill b q) :: l₂))
        (good_demote hg) (slot_cond_replace hT (self_mem_plaqLinkSet hq)) Φ hΦc
        fun e' he' ↦ hΦ e' (Finset.mem_sdiff.mp he').1
      simp only [wordVal_demote, hrepl] at h
      exact h
  have hb0 : ‖∫ V, (wordVal l₁ V * remFill β c η b e V * wordVal l₂ V).trace * Φ V *
        ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) ∂(sliceHaar3D SU2Group M)‖ ≤
      K0 * ∫ V, ‖Φ V‖ * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
    have hg : GoodOff (nbhd e) (l₁ ++ Letter.fill (remFill β c η b e) :: l₂) :=
      goodOff_replace hl (qFill_remFill hM hη hlev b e) fun e' he' V x ↦
        remFill_update hM β c η b he' V x
    have h := hK0 (demote (nbhd e) (l₁ ++ Letter.fill (remFill β c η b e) :: l₂))
      (good_demote hg) (slot_cond_replace hT (mem_nbhd_self e)) Φ hΦc
      fun e' he' ↦ hΦ e' (Finset.mem_sdiff.mp he').1
    simp only [wordVal_demote, hrepl] at h
    exact h
  simp only [hword]
  rw [h1, heq]
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hc,
    Real.norm_of_nonneg hη.le]
  have h3 := add_le_add
    (mul_le_mul_of_nonneg_left (le_trans (norm_sum_le _ _) (Finset.sum_le_sum hbq)) hc)
    (mul_le_mul_of_nonneg_left hb0 hη.le)
  refine le_trans h3 (le_of_eq ?_)
  rw [← Finset.sum_mul]
  ring

/-- A product over a smaller set of numbers that are at least one is smaller. -/
theorem prod_le_prod_of_subset_of_one_le_real {ι : Type*} {s t : Finset ι} {f : ι → ℝ}
    (h : s ⊆ t) (hf : ∀ i ∈ t, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  classical
  rw [← Finset.prod_sdiff h]
  have h1 : 1 ≤ ∏ i ∈ t \ s, f i :=
    Finset.prod_induction f (fun x ↦ 1 ≤ x) (fun a b ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb)
      le_rfl fun i hi ↦ hf i (Finset.mem_sdiff.mp hi).1
  have h0 : 0 ≤ ∏ i ∈ s, f i :=
    Finset.prod_nonneg fun i hi ↦ le_trans zero_le_one (hf i (h hi))
  exact le_mul_of_one_le_left h0 h1

open Classical in
/-- **A factor for every link.** Let `lam x > 0` be a number for every link, and `U` a set of
links such that every nonempty subset `T` of `U` holds a link `e` with `c` times the sum over
the squares `q` at `e` of the product of the `(lam x)⁻¹` over the links of `T` on `q`, plus
`η` times the product of the `(lam x)⁻¹` over the links of `T` on the squares at `e`, at most
one. Then the words over every subset `T` of `U` are bounded by `2` times the product of the
`lam x` over `T`. -/
theorem wordBound_peel (hM : ∀ a, 2 ∣ M a) {β c η : ℝ} (hc : 0 ≤ c) (hη : 0 < η)
    (hlev : ∀ r : ℝ, 0 ≤ r → r ≤ 4 → |(su2Level (β * r)).re - c * r| ≤ η)
    (lam : Link3D M → ℝ) (hlam : ∀ x, 0 < lam x) (U : Finset (Link3D M))
    (hpeel : ∀ T : Finset (Link3D M), T ⊆ U → T.Nonempty → ∃ e ∈ T,
      c * ∑ q ∈ incid e, ∏ x ∈ T ∩ plaqLinkSet q.1, (lam x)⁻¹ +
        η * ∏ x ∈ T ∩ nbhd e, (lam x)⁻¹ ≤ 1) :
    ∀ T : Finset (Link3D M), T ⊆ U → WordBound β T (2 * ∏ x ∈ T, lam x) := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
      intro hTU
      rcases T.eq_empty_or_nonempty with rfl | hne
      · rw [Finset.prod_empty, mul_one]
        exact wordBound_two β ∅
      · obtain ⟨e, he, hineq⟩ := hpeel T hTU hne
        have hsplit : ∀ S : Finset (Link3D M), ∏ x ∈ T \ S, lam x =
            (∏ x ∈ T, lam x) * ∏ x ∈ T ∩ S, (lam x)⁻¹ := fun S ↦ by
          have h1 : (∏ x ∈ T \ (T ∩ S), lam x) * ∏ x ∈ T ∩ S, lam x = ∏ x ∈ T, lam x :=
            Finset.prod_sdiff Finset.inter_subset_left
          rw [Finset.sdiff_inter_self_left] at h1
          have h2 : (∏ x ∈ T ∩ S, lam x) * ∏ x ∈ T ∩ S, (lam x)⁻¹ = 1 := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_eq_one fun x _ ↦ mul_inv_cancel₀ (hlam x).ne'
          rw [← h1, mul_assoc, h2, mul_one]
        have hss : ∀ S : Finset (Link3D M), e ∈ S → T \ S ⊂ T := fun S heS ↦
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun h ↦ by
            have h1 : e ∈ T \ S := by
              rw [h]
              exact he
            exact (Finset.mem_sdiff.mp h1).2 heS⟩
        have hstep := wordBound_step hM hc hη hlev he
          (K := fun q ↦ 2 * ∏ x ∈ T \ plaqLinkSet q.1, lam x)
          (K0 := 2 * ∏ x ∈ T \ nbhd e, lam x)
          (fun q hq ↦ ih (T \ plaqLinkSet q.1) (hss _ (self_mem_plaqLinkSet hq))
            (Finset.sdiff_subset.trans hTU))
          (ih (T \ nbhd e) (hss _ (mem_nbhd_self e)) (Finset.sdiff_subset.trans hTU))
        refine wordBound_mono hstep ?_
        simp only [hsplit]
        have hP : 0 ≤ 2 * ∏ x ∈ T, lam x :=
          mul_nonneg zero_le_two (Finset.prod_nonneg fun x _ ↦ (hlam x).le)
        have e1 : ∑ q ∈ incid e,
            2 * ((∏ x ∈ T, lam x) * ∏ x ∈ T ∩ plaqLinkSet q.1, (lam x)⁻¹) =
            2 * (∏ x ∈ T, lam x) *
              ∑ q ∈ incid e, ∏ x ∈ T ∩ plaqLinkSet q.1, (lam x)⁻¹ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ ↦ by ring
        rw [e1]
        calc c * (2 * (∏ x ∈ T, lam x) *
                ∑ q ∈ incid e, ∏ x ∈ T ∩ plaqLinkSet q.1, (lam x)⁻¹) +
              η * (2 * ((∏ x ∈ T, lam x) * ∏ x ∈ T ∩ nbhd e, (lam x)⁻¹))
            = 2 * (∏ x ∈ T, lam x) *
                (c * ∑ q ∈ incid e, ∏ x ∈ T ∩ plaqLinkSet q.1, (lam x)⁻¹ +
                  η * ∏ x ∈ T ∩ nbhd e, (lam x)⁻¹) := by ring
          _ ≤ 2 * (∏ x ∈ T, lam x) * 1 := mul_le_mul_of_nonneg_left hineq hP
          _ = 2 * ∏ x ∈ T, lam x := mul_one _

open Classical in
/-- **A factor for every link, along an order.** Let `rank` order the links, `lam x` be a
number of `(0, 1]` for every link, and `U` a set of links such that for every link `e` of `U`,
with `L` the links of `U` not before `e`: `c` times the sum over the squares `q` at `e` of
the product of the `(lam x)⁻¹` over the links of `L` on `q`, plus `η` times the product of the
`(lam x)⁻¹` over the links of `L` on the squares at `e`, is at most one. Then the words over
every subset `T` of `U` are bounded by `2` times the product of the `lam x` over `T`. -/
theorem wordBound_ranked (hM : ∀ a, 2 ∣ M a) {β c η : ℝ} (hc : 0 ≤ c) (hη : 0 < η)
    (hlev : ∀ r : ℝ, 0 ≤ r → r ≤ 4 → |(su2Level (β * r)).re - c * r| ≤ η)
    (lam : Link3D M → ℝ) (hlam : ∀ x, 0 < lam x) (hlam1 : ∀ x, lam x ≤ 1)
    (rank : Link3D M → ℕ) (U : Finset (Link3D M))
    (hord : ∀ e ∈ U,
      c * ∑ q ∈ incid e,
          ∏ x ∈ (U.filter fun x ↦ rank e ≤ rank x) ∩ plaqLinkSet q.1, (lam x)⁻¹ +
        η * ∏ x ∈ (U.filter fun x ↦ rank e ≤ rank x) ∩ nbhd e, (lam x)⁻¹ ≤ 1) :
    ∀ T : Finset (Link3D M), T ⊆ U → WordBound β T (2 * ∏ x ∈ T, lam x) := by
  refine wordBound_peel hM hc hη hlev lam hlam U fun T hTU hne ↦ ?_
  obtain ⟨e, he, hmin⟩ := Finset.exists_min_image T rank hne
  refine ⟨e, he, le_trans ?_ (hord e (hTU he))⟩
  have hsub : T ⊆ U.filter fun x ↦ rank e ≤ rank x := fun x hx ↦
    Finset.mem_filter.mpr ⟨hTU hx, hmin x hx⟩
  have hmono : ∀ S : Finset (Link3D M), ∏ x ∈ T ∩ S, (lam x)⁻¹ ≤
      ∏ x ∈ (U.filter fun x ↦ rank e ≤ rank x) ∩ S, (lam x)⁻¹ := fun S ↦
    prod_le_prod_of_subset_of_one_le_real (Finset.inter_subset_inter hsub (Finset.Subset.refl S))
      fun x _ ↦ (one_le_inv₀ (hlam x)).mpr (hlam1 x)
  exact add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ hmono _) hc)
    (mul_le_mul_of_nonneg_left (hmono _) hη.le)

open Classical in
/-- **A chain.** Let `rank` order the links and `U` be a set of links such that for every link
`e` of `U`: at most two links of `U` not before `e` lie on the squares at `e`, the link `e`
counted, and at most one square at `e` holds a link of `U` not before `e` other than `e`.
For `0 < lam ≤ 1` with `3 c lam + c + η ≤ lam ^ 2`, the words over every subset `T` of `U` are
bounded by `2 lam ^ card T`. -/
theorem wordBound_chain (hM : ∀ a, 2 ∣ M a) {β c η lam : ℝ} (hc : 0 ≤ c) (hη : 0 < η)
    (hlev : ∀ r : ℝ, 0 ≤ r → r ≤ 4 → |(su2Level (β * r)).re - c * r| ≤ η)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hclose : 3 * c * lam + c + η ≤ lam ^ 2)
    (rank : Link3D M → ℕ) (U : Finset (Link3D M))
    (hnb : ∀ e ∈ U, ((U.filter fun x ↦ rank e ≤ rank x) ∩ nbhd e).card ≤ 2)
    (hsq : ∀ e ∈ U, ((incid e).filter fun q ↦
      ∃ x ∈ U, rank e ≤ rank x ∧ x ≠ e ∧ x ∈ plaqLinkSet q.1).card ≤ 1) :
    ∀ T : Finset (Link3D M), T ⊆ U → WordBound β T (2 * lam ^ T.card) := by
  intro T hTU
  have h := wordBound_ranked hM hc hη hlev (fun _ ↦ lam) (fun _ ↦ hlam0) (fun _ ↦ hlam1) rank U
    (fun e he ↦ ?_) T hTU
  · rw [Finset.prod_const] at h
    exact h
  · have ha1 : 1 ≤ lam⁻¹ := (one_le_inv₀ hlam0).mpr hlam1
    have ha0 : 0 ≤ lam⁻¹ := le_trans zero_le_one ha1
    have hd : 0 ≤ lam⁻¹ ^ 2 - lam⁻¹ := by nlinarith
    simp only [Finset.prod_const]
    have hterm : ∀ q ∈ incid e,
        lam⁻¹ ^ ((U.filter fun x ↦ rank e ≤ rank x) ∩ plaqLinkSet q.1).card ≤
          lam⁻¹ + if (∃ x ∈ U, rank e ≤ rank x ∧ x ≠ e ∧ x ∈ plaqLinkSet q.1)
            then (lam⁻¹ ^ 2 - lam⁻¹) else 0 := fun q hq ↦ by
      by_cases hx : ∃ x ∈ U, rank e ≤ rank x ∧ x ≠ e ∧ x ∈ plaqLinkSet q.1
      · rw [ite_eq_left hx]
        have hcard : ((U.filter fun x ↦ rank e ≤ rank x) ∩ plaqLinkSet q.1).card ≤ 2 :=
          le_trans (Finset.card_le_card (Finset.inter_subset_inter (Finset.Subset.refl _)
            (plaqLinkSet_subset_nbhd hq))) (hnb e he)
        have hp := pow_le_pow_right₀ ha1 hcard
        linarith
      · rw [ite_eq_right hx, add_zero]
        have hsub : (U.filter fun x ↦ rank e ≤ rank x) ∩ plaqLinkSet q.1 ⊆ {e} := fun x hx' ↦ by
          rw [Finset.mem_singleton]
          by_contra hxe
          have h1 := Finset.mem_filter.mp (Finset.mem_inter.mp hx').1
          exact hx ⟨x, h1.1, h1.2, hxe, (Finset.mem_inter.mp hx').2⟩
        have hcard : ((U.filter fun x ↦ rank e ≤ rank x) ∩ plaqLinkSet q.1).card ≤ 1 :=
          le_trans (Finset.card_le_card hsub) (by rw [Finset.card_singleton])
        have hp := pow_le_pow_right₀ ha1 hcard
        rw [pow_one] at hp
        exact hp
    have hsum : ∑ q ∈ incid e,
        lam⁻¹ ^ ((U.filter fun x ↦ rank e ≤ rank x) ∩ plaqLinkSet q.1).card ≤
          3 * lam⁻¹ + lam⁻¹ ^ 2 := by
      refine le_trans (Finset.sum_le_sum hterm) ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul]
      have hn : ((incid e).card : ℝ) ≤ 4 := by exact_mod_cast card_incid_le hM e
      have hk : (((incid e).filter fun q ↦
          ∃ x ∈ U, rank e ≤ rank x ∧ x ≠ e ∧ x ∈ plaqLinkSet q.1).card : ℝ) ≤ 1 := by
        exact_mod_cast hsq e he
      nlinarith [mul_le_mul_of_nonneg_right hn ha0, mul_le_mul_of_nonneg_right hk hd]
    have hrem : lam⁻¹ ^ ((U.filter fun x ↦ rank e ≤ rank x) ∩ nbhd e).card ≤ lam⁻¹ ^ 2 :=
      pow_le_pow_right₀ ha1 (hnb e he)
    have hfin : c * (3 * lam⁻¹ + lam⁻¹ ^ 2) + η * lam⁻¹ ^ 2 ≤ 1 := by
      have h1 : c * (3 * lam⁻¹ + lam⁻¹ ^ 2) + η * lam⁻¹ ^ 2 =
          (3 * c * lam + c + η) * lam⁻¹ ^ 2 := by
        field_simp
      have h2 : lam ^ 2 * lam⁻¹ ^ 2 = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hlam0.ne', one_pow]
      rw [h1, ← h2]
      exact mul_le_mul_of_nonneg_right hclose (sq_nonneg _)
    exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hsum hc)
      (mul_le_mul_of_nonneg_left hrem hη.le)) hfin

open Classical in
/-- **A trail through the links of `T`.** For a list of different links with directions that
holds the links of `T`, and a bound `K` of the words over `T`: the integral of the trace of
the product of the matrices of the links, times a continuous `Φ` that does not see the links
of `T`, against the weight of the slice is at most `K` times the integral of `‖Φ‖`. -/
theorem norm_integral_trail_le {β K : ℝ} {T : Finset (Link3D M)} (h : WordBound β T K)
    {g : List (Link3D M × Bool)} (hnd : (g.map Prod.fst).Nodup)
    (hT : ∀ e ∈ T, e ∈ g.map Prod.fst)
    {Φ : (Link3D M → SU2Group) → ℂ} (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) :
    ‖∫ V, ((g.map fun x ↦ slotRho x.2 (V x.1)).prod).trace * Φ V *
        ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) ∂(sliceHaar3D SU2Group M)‖ ≤
      K * ∫ V, ‖Φ V‖ * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  have h1 := wordBound_of_goodOff h
    (goodOff_trailWord ((g.map Prod.fst).toFinset.filter fun e ↦ e ∉ T) hnd)
    (fun e ↦ by
      rw [slotLinks_trailWord, Finset.mem_filter, List.mem_toFinset]
      constructor
      · rintro ⟨h1, h2⟩
        by_contra h3
        exact h2 ⟨h1, h3⟩
      · intro h3
        exact ⟨hT e h3, fun h4 ↦ h4.2 h3⟩) hΦc hΦ
  simp only [wordVal_trailWord] at h1
  exact h1

open Classical in
/-- **A chain, in numbers.** With the level within `31/1000` of `(139/1000) r` on
`0 ≤ r ≤ 4`, the words over every subset `T` of a chain are bounded by
`2 (27/40) ^ card T`. -/
theorem wordBound_chain_numbers (hM : ∀ a, 2 ∣ M a) {β : ℝ}
    (hlev : ∀ r : ℝ, 0 ≤ r → r ≤ 4 →
      |(su2Level (β * r)).re - 139 / 1000 * r| ≤ 31 / 1000)
    (rank : Link3D M → ℕ) (U : Finset (Link3D M))
    (hnb : ∀ e ∈ U, ((U.filter fun x ↦ rank e ≤ rank x) ∩ nbhd e).card ≤ 2)
    (hsq : ∀ e ∈ U, ((incid e).filter fun q ↦
      ∃ x ∈ U, rank e ≤ rank x ∧ x ≠ e ∧ x ∈ plaqLinkSet q.1).card ≤ 1) :
    ∀ T : Finset (Link3D M), T ⊆ U → WordBound β T (2 * (27 / 40 : ℝ) ^ T.card) :=
  wordBound_chain hM (by norm_num) (by norm_num) hlev (by norm_num) (by norm_num)
    (by norm_num) rank U hnb hsq

end SU2

end

end Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D
