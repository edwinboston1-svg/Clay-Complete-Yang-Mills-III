/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DerivativesOfAFreeEnergyAlongLiftsThatVanishAtRoughFields4D
import Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
/-!
# Derivatives of a gauge function along lifts in a gauge, and at a field near the unit

Namespace
`Aperanton.DerivativesOfAGaugeFunctionAlongLiftsInAGaugeAndAtAFieldNearTheUnit4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`linDer`, `rightField`, `leftField`, `rightDers`, `brk`, `brkDers`, `srcField`, `tgtField` (root
2684): the derivatives of a function of matrix link fields along linear fields, the right and the
left moves, the bracket. `GaugeFun F S₀ T₀`, `GroupField`, `atLink`, `BoundTwo`, `BoundThree`
(root 2688): a smooth function unchanged by the gauge changes at the fields with values in `S₀`,
the directions `T₀`, the local bounds of the derivatives at one link. `linDers` (root 2704): the
iterated derivative along a list of linear fields.

## What it proves

1. `gaugeLift ψ Y`, THE LIFT OF A DIRECTION `Y` IN THE GAUGE OF A SITE FUNCTION `ψ`: the linear
   field `U ↦ ψ (source) U + U (Y - ψ (target))`. `gaugeLift_eq_zero_at`: at a link where the
   field is the unit and `Y = ψ (target) - ψ (source)` it is zero, so with `ψ` the tree potential
   of `Y` THE LINKS OF THE BLOCK TREES STAY AT THE UNIT.
2. `linDer_gaugeLift_rightDers`: for a gauge function `F` and a list `l` of directions, at every
   field of the group,

       ∂ (lift of Y) (∂_l F) = ∂_(Y :: l) F - Σ (∂_l F with one entry X of l replaced by [ψ', X]),

   `ψ'` the values of `ψ` at the targets.
3. `linDers_gaugeLifts`: THE ITERATED DERIVATIVE ALONG ANY LIST OF LIFTS is the signed sum of the
   iterated derivatives along the lists `liftWords`; `liftWords_eq_cons`: the first list is the
   list of the directions, and every other one is shorter and has at least one entry.
4. `abs_linDers_gaugeLifts_sub_le`: with `K` a bound of the derivatives of the orders from one to
   `n - 1` in units of the sums of the norms, the derivative along `n` lifts and the one along the
   `n` directions differ by at most

       K (Π (|Y_i|₁ + 2 n τ) - Π |Y_i|₁),    τ a bound of the `ψ_i`.

   THE DIFFERENCE HOLDS DERIVATIVES OF THE LOWER ORDERS ALONE.
   `abs_rightDers_two_le_linkNormSum`, `abs_rightDers_three_le_linkNormSum`: such a `K` at the
   orders two and three from the local bounds at one link.
5. `abs_rightDer_atLink_sub_le`: between `V` and `V exp x` the first derivative at one link changes
   by at most `|a| Σ_e h (e) |x (e)|`, `h` the weights of the local bound of the second order.
   `abs_rightDer_atLink_near_unit_le`: THE FIRST DERIVATIVE AT A FIELD `V exp x` NEAR THE UNIT, `V`
   the unit at the links of a set `Λ`, at a link of `Λ`:

       |∂F (V exp x) (a)| ≤ |a| (Σ_e h (e) |x (e)| + 2 γ Σ_(e outside Λ) h (e)),

   `γ` the constant with which every direction is a sum of brackets (`PerfectWith`).

## The row

Root 2684 has the identity of the gauge invariance at every order along right moves, root 2688 the
expansion at one link, root 2694 the derivatives of a free energy along lifts that are linear in the
point, root 2704 the same with a cut-off. Here the lifts are the right moves put into a gauge, and
the derivatives of a gauge function along them are read by its derivatives along right moves.

## The constants at the values the hypotheses force

4: `τ = 0` gives the bound 0; for `n = 3` and `|Y_i|₁ = A` the bound is `K ((A + 6 τ)³ - A³)`. The
potential of `Y` along paths of at most four links has `τ` at most four times the largest `|Y (e)|`.
AGAINST THE QUANTITY IT STANDS BESIDE: `K` is the constant of the class at the orders
below, in units of the stiffness, fixed before the constant of the order `n`; the bound enters the
additive part of the next constant. 5: at `V = 1` everywhere the second sum is empty and the bound
is `|a| Σ h |x|`, of the size of the distance to the unit times the stiffness; for the directions of
SU(2) in the operator norm `γ = 1/2` (`[e₁, e₂] = e₃` for `e_i` of the norm `1/2`).

## The controls

`ψ = 0`: the lift is the right move of `Y` and 3 has one list. One lift: the derivative along it
is the one along `Y`, for every `ψ`. `x = 0` and `V` the unit field: 5 gives 0, the unit field is a
critical point of every gauge function with directions that are sums of brackets.

## The field it works towards

The induction over the levels in the form of the plan page of the wall, section 24.76: the fine
field given the coarse one is integrated with the links of the block trees at the unit, the law of
the other links is unchanged by the moves of `gaugeLift` there, and the second and third joint
derivatives of the potential along these lifts are read by 3 and 4 from the derivatives along the
smooth directions `Y` (roots 2688, 2697); 5 bounds the first derivatives that stand beside them at
clean fields. For the chart modulus of the weight of every level (the ingredient (iii-a) of root
845; parts (d1), (d2) of the rung theorem, the plan of the seven statements, section 3), the first
clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`brkLists`; `length_of_mem_brkLists`; `forall_mem_brkLists`; `prod_map_nonneg`;
`sum_size_brkLists_le`; `wordsValue`; `contDiff_wordsValue`; `wordsValue_append`;
`wordsValue_coeff`; `rightDer_wordsValue`; `brkDers_eq_wordsValue`; `gaugeLift`;
`gaugeLift_apply`; `gaugeLift_eq_zero_at`; `linDer_gaugeLift`; `ConjStable`;
`linDer_gaugeLift_eq_zero_on`; `linDer_gaugeLift_rightDers`; `liftWords`; `forall_mem_liftWords`;
`liftWords_eq_cons`; `linDer_gaugeLift_wordsValue`; `linDers_gaugeLifts`; `linkNormSum`;
`linkNormSum_nonneg`; `linkNormSum_brk_le`; `wordsSize`; `wordsSize_append`; `wordsSize_coeff`;
`wordsSize_liftWords_le`; `abs_wordsValue_le`; `abs_linDers_gaugeLifts_sub_le`;
`abs_rightDers_two_le_linkNormSum`; `abs_rightDers_three_le_linkNormSum`;
`abs_rightDer_rightDer_atLink_le`; `abs_rightDer_atLink_sub_le`; `abs_rightDer_atLink_brk_le`;
`PerfectWith`; `abs_rightDer_atLink_near_unit_le`.

## The domain of the statements

Every torus of four dimensions, every complete normed ring over the reals as the values of a link,
every set `S₀` of its elements and every subspace `T₀` of directions with the rules of `GaugeFun`,
in 2 to 4 with a right inverse of every element of `S₀` whose conjugation keeps the directions.
-/

set_option autoImplicit false

namespace Aperanton.DerivativesOfAGaugeFunctionAlongLiftsInAGaugeAndAtAFieldNearTheUnit4D

open Filter Set Topology MeasureTheory Matrix Finset ComplexConjugate MvPolynomial
open scoped RealInnerProductSpace ENNReal
open Aperanton.LatticeGaugeModel4D
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D

noncomputable section

open scoped ContDiff
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (linDer contDiff_linDer linDer_add_fun linDer_sub_fun linDer_const_mul_fun linDer_zero_fun
    rightField leftField brk rightDer leftDer rightDer_apply rightDer_sub_dir rightDer_add_dir
    rightDer_zero_dir rightDer_comm rightDers rightDers_cons rightDers_append contDiff_rightDers
    contDiff_rightDer hasDerivAt_rightMove RightStable rightDer_eq_zero_of_zero_on
    rightDers_rightDer_eq_leftDer leftDer_eq_rightDer_of_mul_eq brkDers brkDers_cons
    brkDers_singleton rightDers_cons_eq srcField tgtField exp_link
    rightDer_tgtField_eq_leftDer_srcField rightStable_links rightDers_append_tgt_sub_eq_brkDers)
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
  (rightDer_add_fun GaugeFun GroupField atLink atLink_same atLink_ne atLink_mem carriedField
    srcField_mul_eq sumTwo sumThree BoundTwo BoundThree rightDers_expand norm_brk_link_le)
open Aperanton.DerivativesOfAFreeEnergyAlongLiftsThatVanishAtRoughFields4D
  (linDers contDiff_linDers)

/-! ## Section 1. The lists of directions with one entry in a bracket -/

section Lists

variable {A : Type*} [NormedRing A]

/-- **The lists in which one entry is replaced by its bracket with `T`.** -/
def brkLists (T : A) : List A → List (List A)
  | [] => []
  | X :: l => (brk T X :: l) :: (brkLists T l).map (X :: ·)

theorem length_of_mem_brkLists (T : A) (l : List A) :
    ∀ l' ∈ brkLists T l, l'.length = l.length := by
  induction l with
  | nil => exact fun l' h ↦ absurd h List.not_mem_nil
  | cons X l ih =>
    intro l' h
    rcases List.mem_cons.mp h with h | h
    · rw [h]
      rfl
    · obtain ⟨l₀, h₀, h₁⟩ := List.mem_map.mp h
      rw [← h₁, List.length_cons, List.length_cons, ih l₀ h₀]

theorem forall_mem_brkLists {T : A} {p : A → Prop} (hT : ∀ X, p X → p (brk T X)) (l : List A)
    (hl : ∀ X ∈ l, p X) : ∀ l' ∈ brkLists T l, ∀ X ∈ l', p X := by
  induction l with
  | nil => exact fun l' h ↦ absurd h List.not_mem_nil
  | cons X l ih =>
    have hX := hl X List.mem_cons_self
    have hl' : ∀ Z ∈ l, p Z := fun Z hZ ↦ hl Z (List.mem_cons_of_mem X hZ)
    intro l' h
    rcases List.mem_cons.mp h with h | h
    · rw [h]
      intro Z hZ
      rcases List.mem_cons.mp hZ with hZ | hZ
      · rw [hZ]
        exact hT X hX
      · exact hl' Z hZ
    · obtain ⟨l₀, h₀, h₁⟩ := List.mem_map.mp h
      rw [← h₁]
      intro Z hZ
      rcases List.mem_cons.mp hZ with hZ | hZ
      · rw [hZ]
        exact hX
      · exact ih hl' l₀ h₀ Z hZ

omit [NormedRing A] in
theorem prod_map_nonneg {n : A → ℝ} (hn : ∀ X, 0 ≤ n X) (l : List A) : 0 ≤ (l.map n).prod :=
  List.prod_nonneg fun a ha ↦ by
    obtain ⟨b, _, hb⟩ := List.mem_map.mp ha
    rw [← hb]
    exact hn b

/-- **The sizes of the lists with one bracket** sum to at most the length times the size of the
    bracket times the size of the list. -/
theorem sum_size_brkLists_le {T : A} {n : A → ℝ} (hn : ∀ X, 0 ≤ n X) {t : ℝ}
    (hT : ∀ X, n (brk T X) ≤ t * n X) (l : List A) :
    ((brkLists T l).map fun l' ↦ (l'.map n).prod).sum ≤ l.length * t * (l.map n).prod := by
  induction l with
  | nil =>
    change (0 : ℝ) ≤ ((0 : ℕ) : ℝ) * t * 1
    rw [Nat.cast_zero, zero_mul, zero_mul]
  | cons X l ih =>
    have e : ((brkLists T (X :: l)).map fun l' ↦ (l'.map n).prod).sum =
        n (brk T X) * (l.map n).prod +
          n X * ((brkLists T l).map fun l' ↦ (l'.map n).prod).sum := by
      change (((brk T X :: l) :: (brkLists T l).map (X :: ·)).map
        fun l' ↦ (l'.map n).prod).sum = _
      rw [List.map_cons, List.sum_cons, List.map_map, ← List.sum_map_mul_left]
      rfl
    have h1 := mul_le_mul_of_nonneg_right (hT X) (prod_map_nonneg hn l)
    have h2 := mul_le_mul_of_nonneg_left ih (hn X)
    rw [e, List.map_cons, List.prod_cons, List.length_cons]
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    push_cast
    ring

variable [NormedAlgebra ℝ A]

/-- **A finite signed sum of iterated derivatives along lists of right moves.** -/
def wordsValue (W : List (ℝ × List A)) (F : A → ℝ) (U : A) : ℝ :=
  (W.map fun q ↦ q.1 * rightDers q.2 F U).sum

theorem contDiff_wordsValue {F : A → ℝ} (hF : ContDiff ℝ ∞ F) (W : List (ℝ × List A)) :
    ContDiff ℝ ∞ (wordsValue W F) := by
  induction W with
  | nil => exact contDiff_const
  | cons q W ih => exact (contDiff_const.mul (contDiff_rightDers hF q.2)).add ih

theorem wordsValue_append (W W' : List (ℝ × List A)) (F : A → ℝ) (U : A) :
    wordsValue (W ++ W') F U = wordsValue W F U + wordsValue W' F U := by
  unfold wordsValue
  rw [List.map_append, List.sum_append]

theorem wordsValue_coeff (c : ℝ) (L : List (List A)) (F : A → ℝ) (U : A) :
    wordsValue (L.map fun l ↦ (c, l)) F U =
      c * wordsValue (L.map fun l ↦ ((1 : ℝ), l)) F U := by
  induction L with
  | nil => exact (mul_zero c).symm
  | cons l L ih =>
    change c * rightDers l F U + wordsValue (L.map fun l ↦ (c, l)) F U =
      c * (1 * rightDers l F U + wordsValue (L.map fun l ↦ ((1 : ℝ), l)) F U)
    rw [ih]
    ring

theorem rightDer_wordsValue {F : A → ℝ} (hF : ContDiff ℝ ∞ F) (X : A) (W : List (ℝ × List A))
    (U : A) :
    rightDer X (wordsValue W F) U = wordsValue (W.map fun q ↦ (q.1, X :: q.2)) F U := by
  induction W with
  | nil => exact linDer_zero_fun _ U
  | cons q W ih =>
    have h := rightDer_add_fun ((contDiff_const (c := q.1)).mul (contDiff_rightDers hF q.2))
      (contDiff_wordsValue hF W) X U
    have h1 : rightDer X (fun V ↦ q.1 * rightDers q.2 F V) U = q.1 * rightDers (X :: q.2) F U :=
      linDer_const_mul_fun (contDiff_rightDers hF q.2) q.1 (rightField X) U
    change rightDer X (fun V ↦ q.1 * rightDers q.2 F V + wordsValue W F V) U =
      q.1 * rightDers (X :: q.2) F U + wordsValue (W.map fun q ↦ (q.1, X :: q.2)) F U
    rw [h, h1, ih]

/-- The sum of the brackets of root 2684 as the sum over the lists with one bracket. -/
theorem brkDers_eq_wordsValue {F : A → ℝ} (hF : ContDiff ℝ ∞ F) (T : A) (l : List A) :
    brkDers T l F = wordsValue ((brkLists T l).map fun l' ↦ ((1 : ℝ), l')) F := by
  induction l with
  | nil => rfl
  | cons X l ih =>
    funext U
    rw [brkDers_cons, ih]
    change rightDers (brk T X :: l) F U + rightDer X (wordsValue _ F) U =
      1 * rightDers (brk T X :: l) F U +
        wordsValue (((brkLists T l).map (X :: ·)).map fun l' ↦ ((1 : ℝ), l')) F U
    rw [rightDer_wordsValue hF, one_mul, List.map_map, List.map_map]
    rfl

end Lists

/-! ## Section 2. The lift of a direction in a gauge -/

section Lifts

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]

/-- **The lift of a direction `Y` in the gauge of a site function `ψ`**: the linear field
    `U ↦ ψ (source) U + U (Y - ψ (target))`. It is the right move of `Y` with the gauge change of
    `ψ`; where `Y` is the gradient of `ψ` it keeps a link at the unit. -/
def gaugeLift (ψ : Site4D N → M) (Y : Link4D N → M) : (Link4D N → M) →L[ℝ] Link4D N → M :=
  leftField (srcField ψ) + rightField (Y - tgtField ψ)

theorem gaugeLift_apply (ψ : Site4D N → M) (Y U : Link4D N → M) (e : Link4D N) :
    gaugeLift ψ Y U e = ψ e.1 * U e + U e * (Y e - ψ (shiftSite4D e.1 e.2)) := rfl

theorem gaugeLift_eq_zero_at {ψ : Site4D N → M} {Y U : Link4D N → M} {e : Link4D N}
    (hU : U e = 1) (hY : Y e = ψ (shiftSite4D e.1 e.2) - ψ e.1) : gaugeLift ψ Y U e = 0 := by
  rw [gaugeLift_apply, hU, hY, mul_one, one_mul]
  abel

theorem linDer_gaugeLift (ψ : Site4D N → M) (Y : Link4D N → M) (G : (Link4D N → M) → ℝ)
    (U : Link4D N → M) :
    linDer (gaugeLift ψ Y) G U =
      leftDer (srcField ψ) G U + (rightDer Y G U - rightDer (tgtField ψ) G U) := by
  rw [← rightDer_sub_dir]
  change fderiv ℝ G U (srcField ψ * U + U * (Y - tgtField ψ)) = _
  rw [map_add]
  rfl

/-- Every element of `S₀` has a right inverse whose conjugation keeps the directions. -/
def ConjStable (S₀ : Set M) (T₀ : Submodule ℝ M) : Prop :=
  ∀ u ∈ S₀, ∃ u' : M, u * u' = 1 ∧ ∀ a ∈ T₀, u' * a * u ∈ T₀

variable [CompleteSpace M] {S₀ : Set M} {T₀ : Submodule ℝ M} {F : (Link4D N → M) → ℝ}

/-- A function that is zero on the fields of the group has there the derivative zero along every
    lift. -/
theorem linDer_gaugeLift_eq_zero_on
    (hmove : ∀ u ∈ S₀, ∀ a ∈ (T₀ : Set M), ∀ t : ℝ, u * NormedSpace.exp (t • a) ∈ S₀)
    (hc : ConjStable S₀ T₀) {G : (Link4D N → M) → ℝ} (hG : ContDiff ℝ ∞ G)
    (h0 : ∀ V : Link4D N → M, (∀ e, V e ∈ S₀) → G V = 0) {ψ : Site4D N → M}
    {Y : Link4D N → M} (hψ : ∀ x, ψ x ∈ T₀) (hY : ∀ e, Y e ∈ T₀) {U : Link4D N → M}
    (hU : ∀ e, U e ∈ S₀) : linDer (gaugeLift ψ Y) G U = 0 := by
  have hS := rightStable_links (N := N) hmove
  choose u' h1 h2 using fun e ↦ hc (U e) (hU e)
  have hL : srcField ψ * U = U * fun e ↦ u' e * ψ e.1 * U e := by
    funext e
    change ψ e.1 * U e = U e * (u' e * ψ e.1 * U e)
    rw [← mul_assoc, ← mul_assoc, h1, one_mul]
  have a1 : rightDer (fun e ↦ u' e * ψ e.1 * U e) G U = 0 :=
    rightDer_eq_zero_of_zero_on hS hG h0 (fun e ↦ h2 e _ (hψ e.1)) hU
  have a2 : rightDer Y G U = 0 := rightDer_eq_zero_of_zero_on hS hG h0 hY hU
  have a3 : rightDer (tgtField ψ) G U = 0 :=
    rightDer_eq_zero_of_zero_on hS hG h0 (fun e ↦ hψ _) hU
  rw [linDer_gaugeLift, leftDer_eq_rightDer_of_mul_eq hL, a1, a2, a3, sub_zero, add_zero]

/-- **THE DERIVATIVE ALONG A LIFT OF AN ITERATED DERIVATIVE OF A GAUGE FUNCTION**: the direction is
    put in front of the list, less the sum of the brackets of the entries with the gauge function
    at the targets. -/
theorem linDer_gaugeLift_rightDers (hF : GaugeFun F S₀ T₀) {ψ : Site4D N → M}
    (hψ : ∀ x, ψ x ∈ T₀) (Y : Link4D N → M) (l : List (Link4D N → M))
    (hl : ∀ X ∈ l, ∀ e, X e ∈ T₀) {U : Link4D N → M} (hU : ∀ e, U e ∈ S₀) :
    linDer (gaugeLift ψ Y) (rightDers l F) U =
      rightDers (Y :: l) F U - brkDers (tgtField ψ) l F U := by
  have h1 : ∀ V ∈ {V : Link4D N → M | ∀ e, V e ∈ S₀},
      rightDer (tgtField ψ) F V = leftDer (srcField ψ) F V := fun V hV ↦
    rightDer_tgtField_eq_leftDer_srcField hF.smooth hF.inv hψ hV
  have h2 := rightDers_rightDer_eq_leftDer (rightStable_links hF.move) hF.smooth h1 l hl U hU
  have h3 := congrFun (rightDers_cons_eq hF.smooth (tgtField ψ) l) U
  rw [rightDers_append] at h3
  change rightDer (tgtField ψ) (rightDers l F) U =
    rightDers l (rightDer (tgtField ψ) F) U + brkDers (tgtField ψ) l F U at h3
  rw [linDer_gaugeLift, ← h2, h3, rightDers_cons]
  ring

/-! ## Section 3. The iterated derivative along a list of lifts -/

/-- **The signed lists of directions of the iterated derivative along a list of lifts**
    `(ψ, Y)`. -/
def liftWords : List ((Site4D N → M) × (Link4D N → M)) → List (ℝ × List (Link4D N → M))
  | [] => [(1, [])]
  | r :: L => (liftWords L).flatMap fun q ↦
      (q.1, r.2 :: q.2) :: (brkLists (tgtField r.1) q.2).map fun l ↦ (-q.1, l)

omit [NormedAlgebra ℝ M] [CompleteSpace M] in
theorem forall_mem_liftWords {p : (Link4D N → M) → Prop}
    (L : List ((Site4D N → M) × (Link4D N → M))) (hL : ∀ r ∈ L, p r.2)
    (hb : ∀ r ∈ L, ∀ X, p X → p (brk (tgtField r.1) X)) :
    ∀ q ∈ liftWords L, ∀ X ∈ q.2, p X := by
  induction L with
  | nil =>
    intro q hq X hX
    rw [List.mem_singleton.mp hq] at hX
    exact absurd hX List.not_mem_nil
  | cons r L ih =>
    have ih' := ih (fun s hs ↦ hL s (List.mem_cons_of_mem r hs))
      fun s hs ↦ hb s (List.mem_cons_of_mem r hs)
    intro q hq X hX
    obtain ⟨q₀, h₀, h₁⟩ := List.mem_flatMap.mp hq
    rcases List.mem_cons.mp h₁ with h | h
    · rw [h] at hX
      rcases List.mem_cons.mp hX with hX | hX
      · rw [hX]
        exact hL r List.mem_cons_self
      · exact ih' q₀ h₀ X hX
    · obtain ⟨l, hl, hl'⟩ := List.mem_map.mp h
      rw [← hl'] at hX
      exact forall_mem_brkLists (hb r List.mem_cons_self) q₀.2 (ih' q₀ h₀) l hl X hX

omit [NormedAlgebra ℝ M] [CompleteSpace M] in
/-- **The first list is the list of the directions, and every other one is shorter.** -/
theorem liftWords_eq_cons (L : List ((Site4D N → M) × (Link4D N → M))) :
    ∃ W, liftWords L = (1, L.map Prod.snd) :: W ∧
      ∀ q ∈ W, 1 ≤ q.2.length ∧ q.2.length < L.length := by
  induction L with
  | nil => exact ⟨[], rfl, fun q hq ↦ absurd hq List.not_mem_nil⟩
  | cons r L ih =>
    obtain ⟨W, hW, hW'⟩ := ih
    have e : liftWords (r :: L) = (1, (r :: L).map Prod.snd) ::
        (((brkLists (tgtField r.1) (L.map Prod.snd)).map fun l ↦ (-(1 : ℝ), l)) ++
          W.flatMap fun q ↦
            (q.1, r.2 :: q.2) :: (brkLists (tgtField r.1) q.2).map fun l ↦ (-q.1, l)) := by
      change (liftWords L).flatMap _ = _
      rw [hW, List.flatMap_cons]
      rfl
    refine ⟨_, e, fun q hq ↦ ?_⟩
    rw [List.length_cons]
    rcases List.mem_append.mp hq with h | h
    · obtain ⟨l, hl, hl'⟩ := List.mem_map.mp h
      have h1 := length_of_mem_brkLists _ _ l hl
      rw [List.length_map] at h1
      rw [← hl', h1]
      refine ⟨Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_, Nat.lt_succ_self _⟩
      rw [List.length_eq_zero_iff.mp h0] at hl
      exact absurd hl List.not_mem_nil
    · obtain ⟨q₀, h₀, h₁⟩ := List.mem_flatMap.mp h
      obtain ⟨b1, b2⟩ := hW' q₀ h₀
      rcases List.mem_cons.mp h₁ with h' | h'
      · rw [h', List.length_cons]
        exact ⟨Nat.le_add_left 1 _, Nat.succ_lt_succ b2⟩
      · obtain ⟨l, hl, hl'⟩ := List.mem_map.mp h'
        rw [← hl', length_of_mem_brkLists _ _ l hl]
        exact ⟨b1, b2.trans (Nat.lt_succ_self _)⟩

theorem linDer_gaugeLift_wordsValue (hF : GaugeFun F S₀ T₀) {ψ : Site4D N → M}
    (hψ : ∀ x, ψ x ∈ T₀) (Y : Link4D N → M) (W : List (ℝ × List (Link4D N → M)))
    (hW : ∀ q ∈ W, ∀ X ∈ q.2, ∀ e, X e ∈ T₀) {U : Link4D N → M} (hU : ∀ e, U e ∈ S₀) :
    linDer (gaugeLift ψ Y) (wordsValue W F) U =
      wordsValue (W.flatMap fun q ↦
        (q.1, Y :: q.2) :: (brkLists (tgtField ψ) q.2).map fun l ↦ (-q.1, l)) F U := by
  induction W with
  | nil => exact linDer_zero_fun _ U
  | cons q W ih =>
    have hq := contDiff_rightDers hF.smooth q.2
    have e : wordsValue (q :: W) F =
        fun V ↦ q.1 * rightDers q.2 F V + wordsValue W F V := rfl
    rw [e, linDer_add_fun (contDiff_const.mul hq) (contDiff_wordsValue hF.smooth W),
      linDer_const_mul_fun hq, linDer_gaugeLift_rightDers hF hψ Y q.2 (hW q List.mem_cons_self) hU,
      ih fun r hr ↦ hW r (List.mem_cons_of_mem q hr), List.flatMap_cons, wordsValue_append,
      brkDers_eq_wordsValue hF.smooth]
    have e1 : wordsValue ((q.1, Y :: q.2) ::
        (brkLists (tgtField ψ) q.2).map fun l ↦ (-q.1, l)) F U =
        q.1 * rightDers (Y :: q.2) F U +
          wordsValue ((brkLists (tgtField ψ) q.2).map fun l ↦ (-q.1, l)) F U := rfl
    rw [e1, wordsValue_coeff (-q.1)]
    ring

/-- **THE ITERATED DERIVATIVE OF A GAUGE FUNCTION ALONG A LIST OF LIFTS** at every field of the
    group: the signed sum of the iterated derivatives along the lists `liftWords`. -/
theorem linDers_gaugeLifts (hF : GaugeFun F S₀ T₀) (hc : ConjStable S₀ T₀)
    (L : List ((Site4D N → M) × (Link4D N → M)))
    (hL : ∀ r ∈ L, (∀ x, r.1 x ∈ T₀) ∧ ∀ e, r.2 e ∈ T₀) :
    ∀ U : Link4D N → M, (∀ e, U e ∈ S₀) →
      linDers (L.map fun r ↦ gaugeLift r.1 r.2) F U = wordsValue (liftWords L) F U := by
  induction L with
  | nil =>
    intro U _
    change F U = 1 * F U + 0
    rw [one_mul, add_zero]
  | cons r L ih =>
    have hr := hL r List.mem_cons_self
    have hL' : ∀ s ∈ L, (∀ x, s.1 x ∈ T₀) ∧ ∀ e, s.2 e ∈ T₀ := fun s hs ↦
      hL s (List.mem_cons_of_mem r hs)
    have s1 := contDiff_linDers hF.smooth (L.map fun r ↦ gaugeLift r.1 r.2)
    have s2 := contDiff_wordsValue hF.smooth (liftWords L)
    intro U hU
    have h0 := linDer_gaugeLift_eq_zero_on hF.move hc (s1.sub s2)
      (fun V hV ↦ sub_eq_zero.mpr (ih hL' V hV)) hr.1 hr.2 hU
    have h1 := sub_eq_zero.mp ((linDer_sub_fun s1 s2 (gaugeLift r.1 r.2) U).symm.trans h0)
    have hm : ∀ q ∈ liftWords L, ∀ X ∈ q.2, ∀ e, X e ∈ T₀ :=
      forall_mem_liftWords (p := fun X ↦ ∀ e, X e ∈ T₀) L (fun s hs ↦ (hL' s hs).2)
        fun s hs X hX e ↦ hF.brk_mem _ ((hL' s hs).1 _) _ (hX e)
    exact h1.trans (linDer_gaugeLift_wordsValue hF hr.1 r.2 (liftWords L) hm hU)

/-! ## Section 4. The parts of the lower orders -/

/-- **The sum of the norms of a link field over the links.** -/
def linkNormSum (X : Link4D N → M) : ℝ := ∑ e, ‖X e‖

omit [NormedAlgebra ℝ M] [CompleteSpace M] in
theorem linkNormSum_nonneg (X : Link4D N → M) : 0 ≤ linkNormSum X :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

omit [NormedAlgebra ℝ M] [CompleteSpace M] in
theorem linkNormSum_brk_le {T : Link4D N → M} {t : ℝ} (hT : ∀ e, ‖T e‖ ≤ t)
    (X : Link4D N → M) : linkNormSum (brk T X) ≤ 2 * t * linkNormSum X := by
  unfold linkNormSum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ (norm_brk_link_le T X e).trans ?_
  have h := mul_le_mul_of_nonneg_right (hT e) (norm_nonneg (X e))
  linarith

/-- The size of a signed sum of lists: the sum of the products of the norm sums. -/
def wordsSize (W : List (ℝ × List (Link4D N → M))) : ℝ :=
  (W.map fun q ↦ |q.1| * (q.2.map linkNormSum).prod).sum

omit [NormedAlgebra ℝ M] [CompleteSpace M] in
theorem wordsSize_append (W W' : List (ℝ × List (Link4D N → M))) :
    wordsSize (W ++ W') = wordsSize W + wordsSize W' := by
  unfold wordsSize
  rw [List.map_append, List.sum_append]

omit [NormedAlgebra ℝ M] [CompleteSpace M] in
theorem wordsSize_coeff (c : ℝ) (L : List (List (Link4D N → M))) :
    wordsSize (L.map fun l ↦ (c, l)) =
      |c| * (L.map fun l ↦ (l.map linkNormSum).prod).sum := by
  unfold wordsSize
  rw [List.map_map, ← List.sum_map_mul_left]
  rfl

omit [NormedAlgebra ℝ M] [CompleteSpace M] in
/-- **The size of the lists of an iterated derivative along lifts** whose gauge functions are at
    most `τ`: at most the product of the norm sums of the directions, each with `2 n τ` added, `n`
    at least the number of the lifts. -/
theorem wordsSize_liftWords_le {τ : ℝ} (hτ : 0 ≤ τ) (n : ℕ)
    (L : List ((Site4D N → M) × (Link4D N → M))) (hL : ∀ r ∈ L, ∀ x, ‖r.1 x‖ ≤ τ)
    (hn : L.length ≤ n) :
    wordsSize (liftWords L) ≤ (L.map fun r ↦ linkNormSum r.2 + n * (2 * τ)).prod := by
  induction L with
  | nil =>
    change |(1 : ℝ)| * 1 + 0 ≤ 1
    rw [abs_one, mul_one, add_zero]
  | cons r L ih =>
    have hn' : L.length ≤ n := (Nat.le_succ _).trans hn
    have ih' := ih (fun s hs ↦ hL s (List.mem_cons_of_mem r hs)) hn'
    have hr : ∀ e, ‖tgtField r.1 e‖ ≤ τ := fun e ↦ hL r List.mem_cons_self _
    have hc : 0 ≤ linkNormSum r.2 + n * (2 * τ) :=
      add_nonneg (linkNormSum_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
    obtain ⟨W₀, hW₀, hW₀'⟩ := liftWords_eq_cons L
    have hlen : ∀ q ∈ liftWords L, q.2.length ≤ n := by
      intro q hq
      rw [hW₀] at hq
      rcases List.mem_cons.mp hq with h | h
      · rw [h, List.length_map]
        exact hn'
      · exact (hW₀' q h).2.le.trans hn'
    have key : ∀ W : List (ℝ × List (Link4D N → M)), (∀ q ∈ W, q.2.length ≤ n) →
        wordsSize (W.flatMap fun q ↦ (q.1, r.2 :: q.2) ::
          (brkLists (tgtField r.1) q.2).map fun l ↦ (-q.1, l)) ≤
          (linkNormSum r.2 + n * (2 * τ)) * wordsSize W := by
      intro W
      induction W with
      | nil =>
        intro _
        change (0 : ℝ) ≤ _ * 0
        rw [mul_zero]
      | cons q W ihW =>
        intro hW
        have h1 := ihW fun s hs ↦ hW s (List.mem_cons_of_mem q hs)
        have h2 := sum_size_brkLists_le linkNormSum_nonneg (linkNormSum_brk_le hr) q.2
        have hp := prod_map_nonneg linkNormSum_nonneg q.2
        have hq : (q.2.length : ℝ) ≤ n := by exact_mod_cast hW q List.mem_cons_self
        have h3 : (q.2.length : ℝ) * (2 * τ) * (q.2.map linkNormSum).prod ≤
            n * (2 * τ) * (q.2.map linkNormSum).prod :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq (by linarith)) hp
        have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) (abs_nonneg q.1)
        have e1 : wordsSize ((q.1, r.2 :: q.2) ::
            (brkLists (tgtField r.1) q.2).map fun l ↦ (-q.1, l)) =
            |q.1| * (linkNormSum r.2 * (q.2.map linkNormSum).prod) +
              wordsSize ((brkLists (tgtField r.1) q.2).map fun l ↦ (-q.1, l)) := rfl
        have e2 : wordsSize (q :: W) =
            |q.1| * (q.2.map linkNormSum).prod + wordsSize W := rfl
        rw [List.flatMap_cons, wordsSize_append, e1, wordsSize_coeff, abs_neg, e2]
        refine (add_le_add (add_le_add le_rfl h4) h1).trans (le_of_eq ?_)
        ring
    refine (key (liftWords L) hlen).trans ?_
    rw [List.map_cons, List.prod_cons]
    exact mul_le_mul_of_nonneg_left ih' hc

omit [CompleteSpace M] in
theorem abs_wordsValue_le {K : ℝ} (F : (Link4D N → M) → ℝ) (U : Link4D N → M)
    (W : List (ℝ × List (Link4D N → M)))
    (hK : ∀ q ∈ W, |rightDers q.2 F U| ≤ K * (q.2.map linkNormSum).prod) :
    |wordsValue W F U| ≤ K * wordsSize W := by
  induction W with
  | nil =>
    change |(0 : ℝ)| ≤ K * 0
    rw [abs_zero, mul_zero]
  | cons q W ih =>
    have h1 := ih fun s hs ↦ hK s (List.mem_cons_of_mem q hs)
    have h2 := mul_le_mul_of_nonneg_left (hK q List.mem_cons_self) (abs_nonneg q.1)
    change |q.1 * rightDers q.2 F U + wordsValue W F U| ≤
      K * (|q.1| * (q.2.map linkNormSum).prod + wordsSize W)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add h2 h1).trans (le_of_eq ?_)
    ring

/-- **ALONG LIFTS IN A GAUGE THE ITERATED DERIVATIVE OF A GAUGE FUNCTION IS THE ONE ALONG THE
    DIRECTIONS UP TO DERIVATIVES OF THE LOWER ORDERS**, which hold no derivative of the highest
    order: `K` bounds the derivatives of the orders from one to the number of the lifts less one,
    along lists of directions of a class `p` that is closed under the brackets. -/
theorem abs_linDers_gaugeLifts_sub_le (hF : GaugeFun F S₀ T₀) (hc : ConjStable S₀ T₀)
    (L : List ((Site4D N → M) × (Link4D N → M)))
    (hL : ∀ r ∈ L, (∀ x, r.1 x ∈ T₀) ∧ ∀ e, r.2 e ∈ T₀) {τ K : ℝ} (hτ : 0 ≤ τ) (hK0 : 0 ≤ K)
    (hLτ : ∀ r ∈ L, ∀ x, ‖r.1 x‖ ≤ τ) {p : (Link4D N → M) → Prop} (hp : ∀ r ∈ L, p r.2)
    (hb : ∀ r ∈ L, ∀ X, p X → p (brk (tgtField r.1) X)) {U : Link4D N → M}
    (hU : ∀ e, U e ∈ S₀)
    (hK : ∀ l : List (Link4D N → M), 1 ≤ l.length → l.length < L.length → (∀ X ∈ l, p X) →
      |rightDers l F U| ≤ K * (l.map linkNormSum).prod) :
    |linDers (L.map fun r ↦ gaugeLift r.1 r.2) F U - rightDers (L.map Prod.snd) F U| ≤
      K * ((L.map fun r ↦ linkNormSum r.2 + L.length * (2 * τ)).prod -
        (L.map fun r ↦ linkNormSum r.2).prod) := by
  obtain ⟨W, hW, hW'⟩ := liftWords_eq_cons L
  have hm := forall_mem_liftWords (p := p) L hp hb
  have hs := wordsSize_liftWords_le hτ L.length L hLτ le_rfl
  rw [hW] at hm hs
  have e1 : wordsSize ((1, L.map Prod.snd) :: W) =
      |(1 : ℝ)| * ((L.map Prod.snd).map linkNormSum).prod + wordsSize W := rfl
  rw [e1, abs_one, one_mul, List.map_map] at hs
  have h1 := abs_wordsValue_le F U W fun q hq ↦
    hK q.2 (hW' q hq).1 (hW' q hq).2 (hm q (List.mem_cons_of_mem _ hq))
  have e2 : wordsValue ((1, L.map Prod.snd) :: W) F U =
      1 * rightDers (L.map Prod.snd) F U + wordsValue W F U := rfl
  rw [linDers_gaugeLifts hF hc L hL U hU, hW, e2, one_mul, add_sub_cancel_left]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hK0)
  have e3 : (L.map (linkNormSum ∘ Prod.snd)).prod = (L.map fun r ↦ linkNormSum r.2).prod := rfl
  rw [e3] at hs
  linarith

end Lifts

/-! ## Section 5. The bounds of the orders two and three by the sums of the norms -/

section Crude

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]
  {T₀ : Submodule ℝ M} {F : (Link4D N → M) → ℝ}

/-- **The second derivative along two link fields** by the sums of their norms, from the local bound
    at the links where the first one is not zero. -/
theorem abs_rightDers_two_le_linkNormSum (hF : ContDiff ℝ ∞ F) {U : Link4D N → M} {K : ℝ}
    {Λ : Finset (Link4D N)}
    (hb : ∀ e₀ ∈ Λ, ∃ h : Link4D N → ℝ, BoundTwo F T₀ U e₀ h ∧ ∀ e, h e ≤ K)
    {X W : Link4D N → M} (hX : ∀ e, X e ∈ T₀) (hXΛ : ∀ e, e ∉ Λ → X e = 0)
    (hW : ∀ e, W e ∈ T₀) :
    |rightDers [X, W] F U| ≤ K * (linkNormSum X * linkNormSum W) := by
  have h := congrFun (rightDers_expand hF [] [W] X) U
  rw [List.nil_append] at h
  rw [h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold linkNormSum
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  by_cases he : e ∈ Λ
  · obtain ⟨k, hk, hk'⟩ := hb e he
    refine (hk (X e) (hX e) W hW).trans ?_
    have h1 : sumTwo k (fun e ↦ ‖W e‖) ≤ K * ∑ e, ‖W e‖ := by
      unfold sumTwo
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun e' _ ↦ mul_le_mul_of_nonneg_right (hk' e') (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_left h1 (norm_nonneg (X e))).trans (le_of_eq ?_)
    ring
  · have h0 : atLink e (X e) = 0 := by
      rw [hXΛ e he]
      exact Pi.single_zero e
    rw [h0, hXΛ e he, norm_zero, zero_mul, mul_zero]
    change |rightDer 0 (rightDers [W] F) U| ≤ 0
    rw [rightDer_zero_dir, abs_zero]

/-- **The third derivative along three link fields** by the sums of their norms. -/
theorem abs_rightDers_three_le_linkNormSum (hF : ContDiff ℝ ∞ F) {U : Link4D N → M} {K : ℝ}
    {Λ : Finset (Link4D N)}
    (hb : ∀ e₀ ∈ Λ, ∃ k : Link4D N → Link4D N → ℝ, BoundThree F T₀ U e₀ k ∧ ∀ e e', k e e' ≤ K)
    {X W W' : Link4D N → M} (hX : ∀ e, X e ∈ T₀) (hXΛ : ∀ e, e ∉ Λ → X e = 0)
    (hW : ∀ e, W e ∈ T₀) (hW' : ∀ e, W' e ∈ T₀) :
    |rightDers [X, W, W'] F U| ≤ K * (linkNormSum X * (linkNormSum W * linkNormSum W')) := by
  have h := congrFun (rightDers_expand hF [] [W, W'] X) U
  rw [List.nil_append] at h
  rw [h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold linkNormSum
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  by_cases he : e ∈ Λ
  · obtain ⟨k, hk, hk'⟩ := hb e he
    refine (hk (X e) (hX e) W W' hW hW').trans ?_
    have h1 : sumThree k (fun e ↦ ‖W e‖) (fun e ↦ ‖W' e‖) ≤
        K * ((∑ e, ‖W e‖) * ∑ e, ‖W' e‖) := by
      unfold sumThree
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun e' _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun e'' _ ↦ mul_le_mul_of_nonneg_right (hk' e' e'')
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_left h1 (norm_nonneg (X e))).trans (le_of_eq ?_)
    ring
  · have h0 : atLink e (X e) = 0 := by
      rw [hXΛ e he]
      exact Pi.single_zero e
    rw [h0, hXΛ e he, norm_zero, zero_mul, mul_zero]
    change |rightDer 0 (rightDers [W, W'] F) U| ≤ 0
    rw [rightDer_zero_dir, abs_zero]

end Crude

/-! ## Section 6. The first derivative at a field near the unit -/

section First

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]
  [CompleteSpace M] {S₀ : Set M} {T₀ : Submodule ℝ M} {F : (Link4D N → M) → ℝ}

omit [CompleteSpace M] in
/-- The second derivative with the field `x` applied last and one link first, from the local bound
    at the link. -/
theorem abs_rightDer_rightDer_atLink_le (hF : ContDiff ℝ ∞ F) {V x : Link4D N → M}
    (hx : ∀ e, x e ∈ T₀) {e₀ : Link4D N} {a : M} (ha : a ∈ T₀) {h : Link4D N → ℝ}
    (hb : BoundTwo F T₀ V e₀ h) :
    |rightDer x (rightDer (atLink e₀ a) F) V| ≤ ‖a‖ * sumTwo h fun e ↦ ‖x e‖ := by
  classical
  set y : Link4D N → M := x - atLink e₀ (x e₀) with hy
  have y0 : y e₀ = 0 := by
    change x e₀ - atLink e₀ (x e₀) e₀ = 0
    rw [atLink_same, sub_self]
  have y1 : ∀ e, e ≠ e₀ → y e = x e := fun e he ↦ by
    change x e - atLink e₀ (x e₀) e = x e
    rw [atLink_ne he, sub_zero]
  have hyT : ∀ e, y e ∈ T₀ := fun e ↦ T₀.sub_mem (hx e) (atLink_mem e₀ (hx e₀) e)
  have hbr : brk y (atLink e₀ a) = 0 := by
    funext e
    change y e * atLink e₀ a e - atLink e₀ a e * y e = 0
    by_cases he : e = e₀
    · rw [he, y0, zero_mul, mul_zero, sub_zero]
    · rw [atLink_ne he, mul_zero, zero_mul, sub_zero]
  have hsplit : x = atLink e₀ (x e₀) + y := by rw [hy, add_sub_cancel]
  have h1 : rightDer x (rightDer (atLink e₀ a) F) V =
      rightDers [atLink e₀ (x e₀), atLink e₀ a] F V + rightDers [atLink e₀ a, y] F V := by
    have a1 := rightDer_add_dir (atLink e₀ (x e₀)) y (rightDer (atLink e₀ a) F) V
    rw [← hsplit] at a1
    have a2 := rightDer_comm hF y (atLink e₀ a) V
    rw [hbr, rightDer_zero_dir, add_zero] at a2
    rw [a1, a2]
    rfl
  have b1 := hb (x e₀) (hx e₀) (atLink e₀ a) (atLink_mem e₀ ha)
  have b2 := hb a ha y hyT
  have s1 : sumTwo h (fun e ↦ ‖atLink e₀ a e‖) = h e₀ * ‖a‖ := by
    unfold sumTwo
    rw [Finset.sum_eq_single e₀ (fun e _ he ↦ by
        change h e * ‖atLink e₀ a e‖ = 0
        rw [atLink_ne he, norm_zero, mul_zero])
      fun hn ↦ absurd (Finset.mem_univ e₀) hn]
    change h e₀ * ‖atLink e₀ a e₀‖ = h e₀ * ‖a‖
    rw [atLink_same]
  have s2 : sumTwo h (fun e ↦ ‖x e‖) = h e₀ * ‖x e₀‖ + sumTwo h fun e ↦ ‖y e‖ := by
    unfold sumTwo
    rw [← Finset.add_sum_erase Finset.univ (fun e ↦ h e * ‖x e‖) (Finset.mem_univ e₀),
      ← Finset.add_sum_erase Finset.univ (fun e ↦ h e * ‖y e‖) (Finset.mem_univ e₀), y0,
      norm_zero, mul_zero, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [y1 e (Finset.ne_of_mem_erase he)]
  rw [h1, s2]
  rw [s1] at b1
  refine (abs_add_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_))
  ring

/-- **The first derivative at one link along a path**: between `V` and `V exp x` it changes by at
    most the size of the direction times the sum of `x` with the weights of the local bound. -/
theorem abs_rightDer_atLink_sub_le (hF : ContDiff ℝ ∞ F) {V x : Link4D N → M}
    (hx : ∀ e, x e ∈ T₀) {e₀ : Link4D N} {a : M} (ha : a ∈ T₀) {h : Link4D N → ℝ}
    (hb : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      BoundTwo F T₀ (fun e ↦ V e * NormedSpace.exp (s • x e)) e₀ h) :
    |rightDer (atLink e₀ a) F (fun e ↦ V e * NormedSpace.exp (x e)) -
      rightDer (atLink e₀ a) F V| ≤ ‖a‖ * sumTwo h fun e ↦ ‖x e‖ := by
  have hG := contDiff_rightDer hF (atLink e₀ a)
  have hp : ∀ s : ℝ, V * NormedSpace.exp (s • x) =
      fun e ↦ V e * NormedSpace.exp (s • x e) := fun s ↦ funext fun e ↦ by
    change V e * NormedSpace.exp (s • x) e = _
    rw [exp_link]
    rfl
  have hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun s : ℝ ↦ rightDer (atLink e₀ a) F (V * NormedSpace.exp (s • x)))
      (rightDer x (rightDer (atLink e₀ a) F) (V * NormedSpace.exp (s • x))) (Set.Icc 0 1) s :=
    fun s _ ↦ (hasDerivAt_rightMove hG V x s).hasDerivWithinAt
  have hB : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      ‖rightDer x (rightDer (atLink e₀ a) F) (V * NormedSpace.exp (s • x))‖ ≤
        ‖a‖ * sumTwo h fun e ↦ ‖x e‖ := fun s hs ↦ by
    rw [Real.norm_eq_abs, hp s]
    exact abs_rightDer_rightDer_atLink_le hF hx ha (hb s (Set.Ico_subset_Icc_self hs))
  have h1 := norm_image_sub_le_of_norm_deriv_le_segment_01' hd hB
  have e1 : V * NormedSpace.exp ((1 : ℝ) • x) = fun e ↦ V e * NormedSpace.exp (x e) := by
    rw [hp 1]
    funext e
    rw [one_smul]
  have e0 : V * NormedSpace.exp ((0 : ℝ) • x) = V := by
    rw [zero_smul, NormedSpace.exp_zero, mul_one]
  rw [e1, e0, Real.norm_eq_abs] at h1
  exact h1

/-- **The first derivative at a link that is at the unit, along a bracket** `[c, b]`: it reads the
    second derivative at the links where the field moves `c`. -/
theorem abs_rightDer_atLink_brk_le (hF : GaugeFun F S₀ T₀) {V V' : Link4D N → M}
    (hV : GroupField S₀ T₀ V V') {c b : M} (hc : c ∈ T₀) (hb : b ∈ T₀) {e₀ : Link4D N}
    (h0 : V e₀ = 1) {h : Link4D N → ℝ} (hB : BoundTwo F T₀ V e₀ h) :
    |rightDer (atLink e₀ (brk c b)) F V| ≤
      ‖b‖ * sumTwo h fun e ↦ ‖c - V' e * c * V e‖ := by
  have hφ : ∀ _x : Site4D N, c ∈ T₀ := fun _ ↦ hc
  have h1 := rightDers_append_tgt_sub_eq_brkDers hF.smooth hF.move hF.inv (φ := fun _ ↦ c) hφ
    hV.mem (srcField_mul_eq hV fun _ ↦ c) [atLink e₀ b] fun X hX e ↦ by
      rw [List.mem_singleton.mp hX]
      exact atLink_mem e₀ hb e
  rw [brkDers_singleton] at h1
  have h2 : V' e₀ = 1 := by
    have h := hV.mul_inv e₀
    rw [h0, one_mul] at h
    exact h
  have h3 : brk (carriedField V V' fun _ ↦ c) (atLink e₀ b) = atLink e₀ (brk c b) := by
    funext e
    change V' e * c * V e * atLink e₀ b e - atLink e₀ b e * (V' e * c * V e) = _
    by_cases he : e = e₀
    · rw [he, atLink_same, atLink_same, h0, h2, one_mul, mul_one]
      rfl
    · rw [atLink_ne he, atLink_ne he, mul_zero, zero_mul, sub_zero]
  rw [h3] at h1
  rw [← h1]
  exact hB b hb _ fun e ↦ T₀.sub_mem hc (hV.conj_mem e c hc)

/-- **Every direction is a sum of brackets**, with the constant `γ` for the sizes. -/
def PerfectWith (T₀ : Submodule ℝ M) (γ : ℝ) : Prop :=
  ∀ a ∈ T₀, ∃ (n : ℕ) (c b : Fin n → M), (∀ j, c j ∈ T₀ ∧ b j ∈ T₀) ∧
    a = ∑ j, brk (c j) (b j) ∧ ∑ j, ‖c j‖ * ‖b j‖ ≤ γ * ‖a‖

/-- **THE FIRST DERIVATIVE OF A GAUGE FUNCTION AT A FIELD NEAR THE UNIT.** The field is `V exp x`,
    `V` a field of the group that is the unit at the links of the set `Λ`. The derivative at a link
    of `Λ` is at most the size of the direction times the sum of the norms of `x`, plus `2 γ` times
    the weights of the links off `Λ`, in the weights of the local bound of the second order. -/
theorem abs_rightDer_atLink_near_unit_le (hF : GaugeFun F S₀ T₀) {γ : ℝ} (hγ : PerfectWith T₀ γ)
    {V V' x : Link4D N → M} (hV : GroupField S₀ T₀ V V') {Λ : Finset (Link4D N)}
    (h1 : ∀ e ∈ Λ, V e = 1) (hx : ∀ e, x e ∈ T₀) {e₀ : Link4D N} (he₀ : e₀ ∈ Λ) {a : M}
    (ha : a ∈ T₀) {h : Link4D N → ℝ} (hh : ∀ e, 0 ≤ h e)
    (hb : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      BoundTwo F T₀ (fun e ↦ V e * NormedSpace.exp (s • x e)) e₀ h) :
    |rightDer (atLink e₀ a) F fun e ↦ V e * NormedSpace.exp (x e)| ≤
      ‖a‖ * ((sumTwo h fun e ↦ ‖x e‖) + 2 * γ * ∑ e ∈ Finset.univ \ Λ, h e) := by
  have hb0 : BoundTwo F T₀ V e₀ h := by
    have h' := hb 0 (Set.left_mem_Icc.mpr zero_le_one)
    have e : (fun e ↦ V e * NormedSpace.exp ((0 : ℝ) • x e)) = V := funext fun e ↦ by
      rw [zero_smul, NormedSpace.exp_zero, mul_one]
    rwa [e] at h'
  obtain ⟨n, c, b, hcb, hab, hs⟩ := hγ a ha
  have hone : ∀ j, |rightDer (atLink e₀ (brk (c j) (b j))) F V| ≤
      ‖c j‖ * ‖b j‖ * (2 * ∑ e ∈ Finset.univ \ Λ, h e) := by
    intro j
    refine (abs_rightDer_atLink_brk_le hF hV (hcb j).1 (hcb j).2 (h1 e₀ he₀) hb0).trans ?_
    have h2 : sumTwo h (fun e ↦ ‖c j - V' e * c j * V e‖) ≤
        2 * ‖c j‖ * ∑ e ∈ Finset.univ \ Λ, h e := by
      unfold sumTwo
      rw [← Finset.sum_sdiff (Finset.subset_univ Λ), Finset.mul_sum]
      have z : ∑ e ∈ Λ, h e * ‖c j - V' e * c j * V e‖ = 0 :=
        Finset.sum_eq_zero fun e he ↦ by
          have h3 : V' e = 1 := by
            have h4 := hV.mul_inv e
            rw [h1 e he, one_mul] at h4
            exact h4
          rw [h1 e he, h3, one_mul, mul_one, sub_self, norm_zero, mul_zero]
      rw [z, add_zero]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      have h5 : ‖V' e * c j * V e‖ ≤ ‖c j‖ :=
        (hV.norm_right e _).trans (hV.norm_left e _)
      have h6 : ‖c j - V' e * c j * V e‖ ≤ 2 * ‖c j‖ := by
        linarith [norm_sub_le (c j) (V' e * c j * V e)]
      linarith [mul_le_mul_of_nonneg_left h6 (hh e)]
    refine (mul_le_mul_of_nonneg_left h2 (norm_nonneg (b j))).trans (le_of_eq ?_)
    ring
  have hsum : rightDer (atLink e₀ a) F V =
      ∑ j, rightDer (atLink e₀ (brk (c j) (b j))) F V := by
    have e : atLink e₀ a = ∑ j, atLink e₀ (brk (c j) (b j)) := by
      rw [hab]
      funext e
      rw [Finset.sum_apply]
      by_cases he : e = e₀
      · rw [he, atLink_same]
        exact Finset.sum_congr rfl fun j _ ↦ (atLink_same e₀ _).symm
      · rw [atLink_ne he]
        exact (Finset.sum_eq_zero fun j _ ↦ atLink_ne he _).symm
    rw [e, rightDer_apply, Finset.mul_sum, map_sum]
    rfl
  have hw : 0 ≤ ∑ e ∈ Finset.univ \ Λ, h e := Finset.sum_nonneg fun e _ ↦ hh e
  have h2 : |rightDer (atLink e₀ a) F V| ≤ γ * ‖a‖ * (2 * ∑ e ∈ Finset.univ \ Λ, h e) := by
    rw [hsum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ hone j).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hs (by linarith)
  have h3 := abs_rightDer_atLink_sub_le hF.smooth (V := V) hx ha hb
  have h4 := abs_sub_abs_le_abs_sub
    (rightDer (atLink e₀ a) F fun e ↦ V e * NormedSpace.exp (x e)) (rightDer (atLink e₀ a) F V)
  have e : ‖a‖ * ((sumTwo h fun e ↦ ‖x e‖) + 2 * γ * ∑ e ∈ Finset.univ \ Λ, h e) =
      ‖a‖ * (sumTwo h fun e ↦ ‖x e‖) + γ * ‖a‖ * (2 * ∑ e ∈ Finset.univ \ Λ, h e) := by ring
  rw [e]
  linarith

end First

end

end Aperanton.DerivativesOfAGaugeFunctionAlongLiftsInAGaugeAndAtAFieldNearTheUnit4D
