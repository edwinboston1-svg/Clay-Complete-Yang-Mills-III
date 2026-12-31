/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheSquaresOfWeightedSumsOfTheLinksOfABoxAreBoundedByThePlaquettesNearIt4D
/-!
# A plaquette of a clean field is bounded by the squares of the boxes near it

Namespace `Aperanton.APlaquetteOfACleanFieldIsBoundedByTheSquaresOfTheBoxesNearIt4D`.

## What it binds

The weighted sums `boxRow` of the links of a box in the gauge of a comb, taken at the images of the
box under the moves of a set `J`, and one plaquette `P` of a field `U` of SU(2). `SeesPlaquette`
says that for REAL link fields the square of the signed sum round `P` is at most the sum of the
squares of the linear parts of the rows with the weights `ω`, up to `τ` times the square of the
field: this is a property of the weights alone.

## What it proves

1. `rowForm_map`, `plaqSum_map`: the linear parts go with linear maps of the values. `sees_quat`: so
   the property for real fields gives the same for fields of quaternions, coordinate by coordinate.
2. `sq_plaquette_near_le`: for a field with links within `s` of the unit the square of the plaquette
   is at most four times the weighted squares of the sums `boxRow`, up to `4 ∑ ω (∑ |c|) ^ 2` times
   `(17 n s) ^ 4`, `2 (4 s) ^ 4` and `2 τ` times the square of the field.
3. `sq_plaquette_le`: THE SAME FOR EVERY FIELD THAT IS WITHIN `s` OF THE UNIT IN SOME GAUGE on a set
   of links that holds the plaquette and the images of the box.

## The proof

Near the unit a plaquette and a weighted sum are equal to their linear parts up to squares of the
size of the links. The field is changed to the unit off the set of links that are read; the
plaquette and the sums keep their lengths under gauge transformations.

## The row

The quadratic part of the action of a level is bounded from below by the plaquettes: the curl of the
coarse field is a mean of the finest curls above it plus differences of the noises. This is known
for real fields (the weighted curl form of a chain). This module carries it to clean fields of the
group with an error of a higher order, each plaquette in the gauge of its own box, so that no gauge
on a large box is used.

## The constants at the values the hypotheses force

With `s` the size of the links in the gauge of the box, a power of the logarithm of the side times
the largest plaquette there, the error is a power of this logarithm times the fourth power of the
plaquette: small against its square for clean fields.

## The controls

The unit field: both sides are zero. The forged claim leaves the errors out.

## The field it works towards

The comparison of the action of a level with its quadratic part on clean fields, for the chance of a
rough place at the next level and the exchange of outsides (roots 2982, 3002) in the second
hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`plaqSum`; `plaqSum_eq`; `plaqSum_map`; `rowForm_map`; `coord`; `sq_norm_eq_sum`; `sq_norm_le_two`;
`SeesPlaquette`; `sees_quat`; `sq_plaquette_near_le`; `norm_dev_conj`; `linksOf`; `sq_plaquette_le`.

## The domain of the statements

Every torus in four dimensions, every plaquette, every finite set of moves, all weights that are at
least zero, and every field of SU(2) that is near the unit in some gauge on the links that are read.
-/

set_option autoImplicit false

namespace Aperanton.APlaquetteOfACleanFieldIsBoundedByTheSquaresOfTheBoxesNearIt4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat norm_quat)
open Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D
open Aperanton.TheChangeOfAFunctionInABoxIsReadOffItsTilesByCopiesOfTheBox4D (isoMap isoMap_fit)
open Aperanton.TheSumOfALocalFunctionOverAllMovesOfATorusSeesTwoFarChangesSeparately4D
open Aperanton.ALinkInTheGaugeOfACombNearTheUnitIsASumOfLinksUpToASquare4D
open Aperanton.TheSquaresOfWeightedSumsOfTheLinksOfABoxAreBoundedByThePlaquettesNearIt4D

/-! ## Section 1. Real fields and fields of quaternions -/

section Maps

variable {N : Fin 4 → ℕ} {n : ℕ} {α M M' : Type*} [AddCommGroup M] [AddCommGroup M']

/-- The signed sum of the links of a plaquette. -/
def plaqSum (A : Link4D N → M) (P : Plaquette4D N) : M :=
  (plaquetteHolonomy4D (sumField A) P).toAdd

theorem plaqSum_eq (A : Link4D N → M) (P : Plaquette4D N) :
    plaqSum A P = A (P.1, P.2.1.1) + A (shiftSite4D P.1 P.2.1.1, P.2.1.2) +
      -A (shiftSite4D P.1 P.2.1.2, P.2.1.1) + -A (P.1, P.2.1.2) := rfl

theorem plaqSum_map (f : M →+ M') (A : Link4D N → M) (P : Plaquette4D N) :
    plaqSum (fun e ↦ f (A e)) P = f (plaqSum A P) := by
  rw [plaqSum_eq, plaqSum_eq, map_add, map_add, map_add, map_neg, map_neg]

variable [Module ℝ M] [Module ℝ M']

/-- **THE LINEAR PART OF A WEIGHTED SUM OF THE LINKS** goes with linear maps of the values. -/
theorem rowForm_map (w : α → Fin 4 → Fin n) (c : α → Place n → ℝ) (f : M →ₗ[ℝ] M')
    (p : (Fin 4 → Bool) × Site4D N) (A : Link4D N → M) (a : α) :
    rowForm w c p (fun e ↦ f (A e)) a = f (rowForm w c p A a) := by
  have h : moveField p (fun e ↦ f (A e)) = fun e ↦ f (moveField p A e) := funext fun e ↦
    congrArg Multiplicative.toAdd (pullBack_map (AddMonoidHom.toMultiplicative f.toAddMonoidHom)
      (isoMap p.1 p.2) (sumField A) e)
  unfold rowForm
  rw [map_sum]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [map_smul, h]
  exact congrArg (c a q • ·) (combSum_map f.toAddMonoidHom (moveField p A) _ _ _ _)

/-- The four coordinates of a quaternion. -/
def coord : Fin 4 → ℍ →ₗ[ℝ] ℝ
  | 0 => { toFun := fun q ↦ q.re, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  | 1 => { toFun := fun q ↦ q.imI, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  | 2 => { toFun := fun q ↦ q.imJ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  | 3 => { toFun := fun q ↦ q.imK, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

theorem sq_norm_eq_sum (q : ℍ) : ‖q‖ ^ 2 = ∑ k, coord k q ^ 2 := by
  rw [Fin.sum_univ_four, sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  rfl

theorem sq_norm_le_two (x y : ℍ) : ‖x‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * ‖x - y‖ ^ 2 := by
  have h1 : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := norm_le_norm_add_norm_sub' x y
  refine (pow_le_pow_left₀ (norm_nonneg x) h1 2).trans (add_sq_le.trans (le_of_eq ?_))
  ring

end Maps

/-! ## Section 2. One plaquette of a field near the unit -/

section Near

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} {α : Type*} [Fintype α]
  {w : α → Fin 4 → Fin n} {c : α → Place n → ℝ} {ω : (Fin 4 → Bool) × Site4D N → α → ℝ}
  {J : Finset ((Fin 4 → Bool) × Site4D N)} {τ s : ℝ} {P : Plaquette4D N}

/-- **THE QUADRATIC FORM SEES A PLAQUETTE**: for real fields the square of the plaquette is at most
    the weighted sum of the squares of the rows over the moves of the set `J`, up to a small number
    `τ` times the square of the field. -/
def SeesPlaquette (w : α → Fin 4 → Fin n) (c : α → Place n → ℝ)
    (ω : (Fin 4 → Bool) × Site4D N → α → ℝ) (J : Finset ((Fin 4 → Bool) × Site4D N)) (τ : ℝ)
    (P : Plaquette4D N) : Prop :=
  ∀ A : Link4D N → ℝ, plaqSum A P ^ 2 ≤
    ∑ p ∈ J, ∑ a, ω p a * rowForm w c p A a ^ 2 + τ * ∑ e, A e ^ 2

/-- **THE SAME FOR FIELDS OF QUATERNIONS.** -/
theorem sees_quat (h : SeesPlaquette w c ω J τ P) (A : Link4D N → ℍ) :
    ‖plaqSum A P‖ ^ 2 ≤
      ∑ p ∈ J, ∑ a, ω p a * ‖rowForm w c p A a‖ ^ 2 + τ * ∑ e, ‖A e‖ ^ 2 := by
  have h1 : ∀ k, coord k (plaqSum A P) ^ 2 ≤
      ∑ p ∈ J, ∑ a, ω p a * coord k (rowForm w c p A a) ^ 2 + τ * ∑ e, coord k (A e) ^ 2 := by
    intro k
    have h2 := h fun e ↦ coord k (A e)
    have h3 : plaqSum (fun e ↦ coord k (A e)) P = coord k (plaqSum A P) :=
      plaqSum_map (coord k).toAddMonoidHom A P
    rw [h3] at h2
    simp only [rowForm_map w c (coord k)] at h2
    exact h2
  rw [sq_norm_eq_sum]
  refine (sum_le_sum fun k _ ↦ h1 k).trans (le_of_eq ?_)
  rw [sum_add_distrib, ← mul_sum, sum_comm]
  refine congrArg₂ (· + ·) (sum_congr rfl fun p _ ↦ ?_) (congrArg (τ * ·) ?_)
  · rw [sum_comm]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [← mul_sum, sq_norm_eq_sum]
  · rw [sum_comm]
    exact sum_congr rfl fun e _ ↦ (sq_norm_eq_sum (A e)).symm

/-- **A PLAQUETTE OF A FIELD NEAR THE UNIT** is bounded by the weighted squares of the sums over
    the boxes of the moves, up to fourth powers of the size of the links. -/
theorem sq_plaquette_near_le (hω : ∀ p a, 0 ≤ ω p a) (hS : SeesPlaquette w c ω J τ P)
    (hs : 0 ≤ s) {V : Link4D N → SU2Group} (hV : ∀ e, ‖dev (V e)‖ ≤ s) :
    ‖dev (plaquetteHolonomy4D V P)‖ ^ 2 ≤
      4 * ∑ p ∈ J, ∑ a, ω p a * ‖boxRow w c (pullBack (isoMap p.1 p.2) V) a‖ ^ 2 +
        4 * (∑ p ∈ J, ∑ a, ω p a * (∑ q, |c a q|) ^ 2) * (((17 * n : ℕ) : ℝ) * s) ^ 4 +
          2 * (τ * ∑ e, ‖dev (V e)‖ ^ 2) + 2 * (4 * s) ^ 4 := by
  have hA : ∀ e, Second s 1 (V e) (dev (V e)) := fun e ↦ second_letter (hV e)
  obtain ⟨b, hb⟩ : ∃ b, b = ((17 * n : ℕ) : ℝ) * s := ⟨_, rfl⟩
  have h1 := sq_norm_le_two (dev (plaquetteHolonomy4D V P)) (plaqSum (fun e ↦ dev (V e)) P)
  have h2 : ‖dev (plaquetteHolonomy4D V P) - plaqSum (fun e ↦ dev (V e)) P‖ ^ 2 ≤
      (4 * s) ^ 4 := by
    have h3 := (second_plaquette hA P).out
    refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans (le_of_eq ?_)
    push_cast
    ring
  have h4 := sees_quat hS fun e ↦ dev (V e)
  have h5 : ∀ p a, ω p a * ‖rowForm w c p (fun e ↦ dev (V e)) a‖ ^ 2 ≤
      2 * (ω p a * ‖boxRow w c (pullBack (isoMap p.1 p.2) V) a‖ ^ 2) +
        2 * b ^ 4 * (ω p a * (∑ q, |c a q|) ^ 2) := by
    intro p a
    have h6 := sq_norm_le_two (rowForm w c p (fun e ↦ dev (V e)) a)
      (boxRow w c (pullBack (isoMap p.1 p.2) V) a)
    have h7 := norm_rowForm_sub_le (w := w) (c := c) hs hA p a
    rw [← hb, norm_sub_rev] at h7
    have h8 := pow_le_pow_left₀ (norm_nonneg _) h7 2
    have h9 : ‖rowForm w c p (fun e ↦ dev (V e)) a‖ ^ 2 ≤
        2 * ‖boxRow w c (pullBack (isoMap p.1 p.2) V) a‖ ^ 2 +
          2 * ((∑ q, |c a q|) * b ^ 2) ^ 2 := by
      linarith only [h6, h8]
    refine (mul_le_mul_of_nonneg_left h9 (hω p a)).trans (le_of_eq ?_)
    ring
  have h10 : ∑ p ∈ J, ∑ a, ω p a * ‖rowForm w c p (fun e ↦ dev (V e)) a‖ ^ 2 ≤
      2 * (∑ p ∈ J, ∑ a, ω p a * ‖boxRow w c (pullBack (isoMap p.1 p.2) V) a‖ ^ 2) +
        2 * b ^ 4 * ∑ p ∈ J, ∑ a, ω p a * (∑ q, |c a q|) ^ 2 := by
    refine (sum_le_sum fun p _ ↦ sum_le_sum fun a _ ↦ h5 p a).trans (le_of_eq ?_)
    simp only [sum_add_distrib, mul_sum]
  rw [← hb]
  linarith only [h1, h2, h4, h10]

end Near

/-! ## Section 3. One plaquette of a field that is small in some gauge near it -/

section Clean

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} {α : Type*} [Fintype α]
  {w : α → Fin 4 → Fin n} {c : α → Place n → ℝ} {ω : (Fin 4 → Bool) × Site4D N → α → ℝ}
  {J : Finset ((Fin 4 → Bool) × Site4D N)} {τ s : ℝ} {P : Plaquette4D N}

theorem norm_dev_conj (h g : SU2Group) : ‖dev (h * g * h⁻¹)‖ = ‖dev g‖ := by
  rw [dev_conj, norm_mul, norm_mul, norm_quat, norm_quat, one_mul, mul_one]

/-- The links of a plaquette. -/
def linksOf (P : Plaquette4D N) : Finset (Link4D N) :=
  {(P.1, P.2.1.1), (shiftSite4D P.1 P.2.1.1, P.2.1.2), (shiftSite4D P.1 P.2.1.2, P.2.1.1),
    (P.1, P.2.1.2)}

/-- **A PLAQUETTE OF A FIELD THAT IS SMALL IN SOME GAUGE** on the links of a set `K`, which holds
    the plaquette and the images of the box under the moves of `J`, is bounded by the weighted
    squares of these moves, up to fourth powers of the size of the links. -/
theorem sq_plaquette_le (hc : Inside c) (hω : ∀ p a, 0 ≤ ω p a)
    (hS : SeesPlaquette w c ω J τ P) (hs : 0 ≤ s) (hτ : 0 ≤ τ) {U : Link4D N → SU2Group}
    {K : Finset (Link4D N)}
    (g : Site4D N → SU2Group) (hK : ∀ e ∈ K, ‖dev (gaugeTransform4D g U e)‖ ≤ s)
    (hJ : ∀ p ∈ J, ∀ e ∈ boxSet (0 : Site4D N) n, movedLink p.1 p.2 e ∈ K)
    (hP : ∀ e ∈ linksOf P, e ∈ K) :
    ‖dev (plaquetteHolonomy4D U P)‖ ^ 2 ≤
      4 * ∑ p ∈ J, ∑ a, ω p a * ‖boxRow w c (pullBack (isoMap p.1 p.2) U) a‖ ^ 2 +
        4 * (∑ p ∈ J, ∑ a, ω p a * (∑ q, |c a q|) ^ 2) * (((17 * n : ℕ) : ℝ) * s) ^ 4 +
          2 * (τ * (K.card * s ^ 2)) + 2 * (4 * s) ^ 4 := by
  classical
  obtain ⟨V, hV⟩ : ∃ V : Link4D N → SU2Group,
      ∀ e, V e = if e ∈ K then gaugeTransform4D g U e else 1 := ⟨_, fun _ ↦ rfl⟩
  have on : ∀ e ∈ K, V e = gaugeTransform4D g U e := fun e he ↦ by rw [hV, ite_eq_left he]
  have off : ∀ e, e ∉ K → V e = 1 := fun e he ↦ by rw [hV, ite_eq_right he]
  have small : ∀ e, ‖dev (V e)‖ ≤ s := by
    intro e
    by_cases he : e ∈ K
    · rw [on e he]
      exact hK e he
    · rw [off e he, dev_one, norm_zero]
      exact hs
  have h1 : ‖dev (plaquetteHolonomy4D V P)‖ = ‖dev (plaquetteHolonomy4D U P)‖ := by
    have e1 : plaquetteHolonomy4D V P = plaquetteHolonomy4D (gaugeTransform4D g U) P := by
      have k1 := on _ (hP (P.1, P.2.1.1) (by unfold linksOf; simp))
      have k2 := on _ (hP (shiftSite4D P.1 P.2.1.1, P.2.1.2) (by unfold linksOf; simp))
      have k3 := on _ (hP (shiftSite4D P.1 P.2.1.2, P.2.1.1) (by unfold linksOf; simp))
      have k4 := on _ (hP (P.1, P.2.1.2) (by unfold linksOf; simp))
      change V (P.1, P.2.1.1) * V (shiftSite4D P.1 P.2.1.1, P.2.1.2) *
        (V (shiftSite4D P.1 P.2.1.2, P.2.1.1))⁻¹ * (V (P.1, P.2.1.2))⁻¹ = _
      rw [k1, k2, k3, k4]
      rfl
    rw [e1, plaquetteHolonomy4D_gaugeTransform, norm_dev_conj]
  have h2 : ∀ p ∈ J, ∀ a, ‖boxRow w c (pullBack (isoMap p.1 p.2) V) a‖ =
      ‖boxRow w c (pullBack (isoMap p.1 p.2) U) a‖ := by
    intro p hp a
    have e1 : boxRow w c (pullBack (isoMap p.1 p.2) V) a =
        boxRow w c (pullBack (isoMap p.1 p.2) (gaugeTransform4D g U)) a :=
      boxRow_congr hc (fun e he ↦ pullBack_isoMap_congr p.1 p.2 (on _ (hJ p hp e he))) a
    rw [e1, pullBack_gauge (isoMap_fit p.1 p.2), norm_boxRow_gauge]
  have h3 : ∑ e, ‖dev (V e)‖ ^ 2 ≤ K.card * s ^ 2 := by
    have e1 : ∑ e ∈ K, ‖dev (V e)‖ ^ 2 = ∑ e, ‖dev (V e)‖ ^ 2 := by
      refine sum_subset (subset_univ K) fun e _ he ↦ ?_
      rw [off e he, dev_one, norm_zero]
      norm_num
    rw [← e1, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun e _ ↦ pow_le_pow_left₀ (norm_nonneg _) (small e) 2
  have h5 : ∑ p ∈ J, ∑ a, ω p a * ‖boxRow w c (pullBack (isoMap p.1 p.2) V) a‖ ^ 2 =
      ∑ p ∈ J, ∑ a, ω p a * ‖boxRow w c (pullBack (isoMap p.1 p.2) U) a‖ ^ 2 :=
    sum_congr rfl fun p hp ↦ sum_congr rfl fun a _ ↦ by rw [h2 p hp a]
  have main := sq_plaquette_near_le hω hS hs small
  rw [h1, h5] at main
  have h4 := mul_le_mul_of_nonneg_left h3 hτ
  linarith only [main, h4]

end Clean

end

end Aperanton.APlaquetteOfACleanFieldIsBoundedByTheSquaresOfTheBoxesNearIt4D
