/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheMeanOfANearlyQuadraticFunctionOfAClusterOfLinksReadsTheLiftOfTheCoarseField4D

/-!
# The linear form of a coarse field on a cluster is the second derivative at its lift

Namespace `Aperanton.TheLinearFormOfACoarseFieldOnAClusterIsTheSecondDerivativeAtItsLift4D`.

## What it binds

`UnitForm`, `IsLift`, `LiftTail`, `UnitForm.exists_nearMoves`, `liftNum`, `cutNum` (the module
LiftsOfAFewSetsOfLinksFromACoerciveSecondDerivativeAtTheUnitField4D): the class of a potential at
the unit field and its lifts; `SetFrame`, `FarPart`, `linkLaw` (the module
LawOfAFewSetsOfLinksUnderAPotentialOfLinkFieldsNearTheUnit4D); `backNum`, `hess` (the module
PairAndFourthCumulantOfFourClustersUnderAMixtureOfCoarseFields4D); `quadOf`, `tiltErr`, `quadErr`
(the module TheLawOfAClusterTiltedByALinearFormIsTheLawOfTheMovedField4D);
`abs_mean_nearQuadratic_of_links`, `moveCo`, `formNear`, `clusterLaw` (the module
TheMeanOfANearlyQuadraticFunctionOfAClusterOfLinksReadsTheLiftOfTheCoarseField4D): one step.

## What it holds

1. THE LINEAR FORM that a coarse field `v` puts on the coordinates of a few sets of links, against
   the second derivative at the coordinates `z` of ITS LIFT TO ALL FREE LINKS
   (`abs_backNum_sub_hess_le`, `abs_back_sub_quadOf_le`):

       | - d²P (E i, v) - sum j, d²P (E i, E j) z j | ≤ R₀ (l om) ( (sum j, |z j|) u₀ + b₀ ) ,

   `om` the sum of the exponentials over the links that the cut of the lifts leaves out
   (`abs_tail_pair_le`, `sum_dir_own`); and THE FLOOR of the second derivative on the coordinates of
   the sets (`quadOf_hess_ge`).
2. THE MOVE OF THE LINKS WITH THE EXPONENTIALS OF A FIELD OF THE LIE ALGEBRA has the coordinates of
   the field (`co_ex`, `coOf`, `dirOf_coOf`, `abs_coOf_le`, `linkFamily_canonicalLieBasis`,
   `moveCo_ex`, `moveDir_ex`, `norm_ex_sub_one_le`).
3. THE LINEAR FORM AGAINST THE MOVE OF THE LINKS WITH THE EXPONENTIALS OF THE LIFT, at the near
   fields of the cluster (`abs_back_sub_moveCo_le`, with `sum_abs_coOf_le`, `mul_num_le`), and ONE
   STEP, FROM THE CLASS OF ITS POTENTIAL (`exists_family_abs_mean_nearQuadratic`; `meanNear`,
   `meanErr`, `readErr`): the lifts, the reading of the potential as two moves, the symmetry of the
   second derivative and the linear form of the coarse field are derived. What the statement asks is
   listed in the next section.

## From which hypotheses, and what supplies each

* `UnitForm`: the unit field is critical, the second derivative there has exponentially weighted
  rows and a floor on the free links;
* the third derivative near the unit is at most `K₃` along the directions near the cluster;
* `FarPart`: the potential is local round the cluster, whatever the far links are;
* `σ`: the share of the fields that are not near round the cluster (a healing of the step, root
  2860);
* `τ`: the weight of the boundary of the near set (`boundary_formNear` with `quadOf_hess_ge`);
* the function `Ψ`: bounded, nearly quadratic, with one value at the lift of the coarse field and at
  a second move (a gauge change of it), whose linear form is small.

## The names that this module holds

`abs_tail_pair_le`; `sum_dir_own`; `abs_backNum_sub_hess_le`; `abs_back_sub_quadOf_le`;
`quadOf_hess_ge`; `co_ex`; `coOf`; `dirOf_coOf`; `abs_coOf_le`; `linkFamily_canonicalLieBasis`;
`moveCo_ex`; `moveDir_ex`; `norm_ex_sub_one_le`; `meanNear`; `meanErr`; `readErr`; `mul_num_le`;
`sum_abs_coOf_le`; `abs_back_sub_moveCo_le`; `exists_family_abs_mean_nearQuadratic`.

## The domain of the statement

Section 1: every potential of coarse and fine fields with values in a normed ring. Sections 2 and 3:
every compact connected simple Lie group, every cluster of finitely many links, every coarse field.

## The proof

The coarse field with its lift `Y` is critical along every free link. It differs from the coarse
field with the combination of the cut lifts that has the values of `Y` at the sets by a field of the
free links off the sets. The exact lift of a coordinate pairs to zero with every such field, so the
cut lift pairs to minus what the cut leaves out.

## The constants at the values the hypotheses force

With `R₀` and `c₀` of the order of the sharpness `κ`, `l = 2 b² R₀ / c₀` is a number, `om` falls
exponentially with the distance `D` of the cut, and the coordinates of near fields and of the lift
are of the order `κ^(-1/2)`: the error of the linear form is `om` times a power of `log κ`. AGAINST
THE QUANTITY IT STANDS BESIDE: the form itself is of the order one, so `D` is taken as a number
times `log κ`.

## The row

The module TheMeanOfANearlyQuadraticFunctionOfAClusterOfLinksReadsTheLiftOfTheCoarseField4D has one
step with the lifts, the reading of the potential, the symmetry and the linear form as hypotheses.
Here they are consequences of the class of the potential.

## The controls

With `v = 0` the lift is zero and both sides of 1 vanish. With no cut, `om = 0`, the linear form is
the second derivative at the lift exactly. The forged claim leaves the size of the lift out of the
error; a coarse field whose lift vanishes at the sets and not next to them refutes it.

## The field it works towards

One step of the chain from the finest level to a coarser one, for the four-point member of the
second premise of the end theorem of SU(2) (root 2769): of what a step asks, the class of the
potential, its locality and the share of the fields that are not near are left.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Aperanton.TheLinearFormOfACoarseFieldOnAClusterIsTheSecondDerivativeAtItsLift4D

open MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius ContDiff
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D (abs_frobInner_le_frobNorm_mul)
open Aperanton.DividedDifferencesOfAOneParameterCurveOfACoarseLinkAreBounded4D
  (frobNorm_exp_sub_one_sub_self_le)
open Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D
  (ringNorm_eq_frobNorm)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  (matrixHom unitaryHom_matrixHom)
open Aperanton.LawOfAFewClustersFromTheRatioOfTwoFibreIntegrals4D
open Aperanton.PairAndFourthCumulantOfFourClustersUnderAMixtureOfCoarseFields4D
open Aperanton.LawOfAFewSetsOfLinksUnderAPotentialOfLinkFieldsNearTheUnit4D
open Aperanton.EveryFunctionOfASetOfLinksThatConstantRotationsKeepHasAResponse4D
open Aperanton.TheLawOfAClusterTiltedByALinearFormIsTheLawOfTheMovedField4D
open Aperanton.LiftsOfAFewSetsOfLinksFromACoerciveSecondDerivativeAtTheUnitField4D
open Aperanton.TheMeanOfANearlyQuadraticFunctionOfAClusterOfLinksReadsTheLiftOfTheCoarseField4D
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D (unitOn)

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

noncomputable section


/-! ## Section 1. The linear form of a coarse field against the second derivative at its lift -/

section Back

variable {M : Type*} [NormedRing M] [NormedAlgebra ℝ M] {A₀ C B I J₀ : Type*} [Fintype A₀]
  [Fintype C] [Fintype B] [Fintype I] [Fintype J₀] [DecidableEq A₀] [DecidableEq C]
  [DecidableEq I] {P : (J₀ → M) × (I → M) → ℝ} {T₀ : Submodule ℝ M} {T : B → M} {S : Finset I}
  {d A : J₀ ⊕ I → J₀ ⊕ I → ℝ} {α₀ R₀ c : ℝ} {ι : A₀ × C → I} {Λ Λ' : Finset I} {Λ₀ : Finset J₀}
  {E : A₀ × (C × B) → (J₀ → M) × (I → M)} {t : A₀ × (C × B) → I → M} {l t₀ om : ℝ}

/-- **(1) `abs_tail_pair_le`.** THE PAIRING OF A CUT LIFT WITH A FIELD OF THE FREE LINKS OFF THE
    SETS, near or far: at most the number `R₀` of the rows of the kernel, times the size `b₀` of the
    field, times what the cut leaves out, `om` the sum of the exponentials over those links. -/
theorem abs_tail_pair_le (H : UnitForm P T₀ T S d A α₀ R₀ c)
    (K : LiftTail P T₀ S Λ' ι d l t₀ E t) (hl : 0 ≤ l)
    (hom : ∀ p, ∑ e with (e ∉ S ∧ e ∉ Λ' ∧ ∀ q, ι q ≠ e),
      Real.exp (-(t₀ * d (Sum.inr e) (Sum.inr (ι p)))) ≤ om)
    {x : I → M} (hx : ∀ e, x e ∈ T₀) (hx0 : ∀ e, (e ∈ S ∨ ∃ p, ι p = e) → x e = 0) {b₀ : ℝ}
    (hb₀ : 0 ≤ b₀) (hb : ∀ e, ‖x e‖ ≤ b₀) (i : A₀ × (C × B)) :
    |rightDers [((0 : J₀ → M), x), E i] P 1| ≤ R₀ * (l * om) * b₀ := by
  have hR : 0 ≤ R₀ := (Finset.sum_nonneg fun b _ ↦
    H.nonneg (Sum.inr (ι (i.1, i.2.1))) b).trans (H.row_le (Sum.inr (ι (i.1, i.2.1))))
  rw [K.pair i x hx hx0, abs_neg]
  refine (H.rows _ _ (inAlg_fine hx) (inAlg_fine (K.mem i))).trans ?_
  rw [Finset.sum_comm]
  have k1 : ∀ b : J₀ ⊕ I, ∑ a, A a b * (‖valAt ((0 : J₀ → M), x) a‖ *
      ‖valAt ((0 : J₀ → M), t i) b‖) ≤ R₀ * b₀ * ‖valAt ((0 : J₀ → M), t i) b‖ := fun b ↦ by
    have h1 : ∀ a, ‖valAt ((0 : J₀ → M), x) a‖ ≤ b₀ := fun a ↦ by
      cases a with
      | inl ℓ =>
        change ‖(0 : M)‖ ≤ b₀
        rwa [norm_zero]
      | inr e => exact hb e
    have h2 : ∑ a, A a b * (‖valAt ((0 : J₀ → M), x) a‖ * ‖valAt ((0 : J₀ → M), t i) b‖) ≤
        ∑ a, A b a * (b₀ * ‖valAt ((0 : J₀ → M), t i) b‖) :=
      Finset.sum_le_sum fun a _ ↦ by
        rw [H.symm_kernel a b]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (h1 a) (norm_nonneg _)) (H.nonneg b a)
    refine h2.trans ?_
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right (H.row_le b)
      (mul_nonneg hb₀ (norm_nonneg _))).trans (le_of_eq ?_)
    ring
  refine (Finset.sum_le_sum fun b _ ↦ k1 b).trans ?_
  rw [← Finset.mul_sum, Fintype.sum_sum_type]
  have k2 : ∑ ℓ : J₀, ‖valAt ((0 : J₀ → M), t i) (Sum.inl ℓ)‖ = 0 :=
    Finset.sum_eq_zero fun ℓ _ ↦ by
      change ‖(0 : M)‖ = 0
      exact norm_zero
  have k3 : ∑ e : I, ‖valAt ((0 : J₀ → M), t i) (Sum.inr e)‖ ≤ l * om := by
    have e0 : ∑ e : I, ‖valAt ((0 : J₀ → M), t i) (Sum.inr e)‖ = ∑ e : I, ‖t i e‖ := rfl
    have e1 : ∑ e with (e ∉ S ∧ e ∉ Λ' ∧ ∀ q, ι q ≠ e), ‖t i e‖ = ∑ e : I, ‖t i e‖ := by
      refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
      rw [K.off i e, norm_zero]
      by_contra h
      push Not at h
      exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.1, h.2.2⟩)
    rw [e0, ← e1]
    refine (Finset.sum_le_sum fun e _ ↦ K.le i e).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hom (i.1, i.2.1)) hl
  rw [k2, zero_add]
  refine (mul_le_mul_of_nonneg_left k3 (mul_nonneg hR hb₀)).trans (le_of_eq ?_)
  ring

/-- **(1) `sum_dir_own`.** A combination of the directions of a frame at a link of the sets. -/
theorem sum_dir_own {w : (J₀ → M) × (I → M)} (F : SetFrame T₀ T ι S Λ Λ' Λ₀ E w)
    (z : A₀ × (C × B) → ℝ) (a : A₀) (k : C) :
    ∑ j, z j • (E j).2 (ι (a, k)) = ∑ β, z (a, (k, β)) • T β := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a (fun a' _ ha ↦ ?_)
    fun h ↦ absurd (Finset.mem_univ _) h]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single k (fun k' _ hk ↦ ?_)
      fun h ↦ absurd (Finset.mem_univ _) h]
    · refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [F.dir_own, ite_eq_left rfl]
    · refine Finset.sum_eq_zero fun β _ ↦ ?_
      rw [F.dir_own, ite_eq_right fun h ↦ hk (congrArg Prod.snd h).symm, smul_zero]
  · refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [F.dir_own, ite_eq_right fun h ↦ ha (congrArg Prod.fst h).symm, smul_zero]

/-- **(1) `abs_backNum_sub_hess_le`.** THE LINEAR FORM OF A COARSE FIELD ON THE SETS IS THE SECOND
    DERIVATIVE AT THE COORDINATES OF ITS LIFT. `Y` is the exact lift of the coarse field `v` to ALL
    free links, those of the sets among them, and `z` are its coordinates at the links of the sets.
    The coarse field with `Y` is critical along every free link; it differs from the coarse field
    with the combination `z` of the cut lifts by a field of the free links off the sets, whose
    pairing with a cut lift is what the cut leaves out. -/
theorem abs_backNum_sub_hess_le (H : UnitForm P T₀ T S d A α₀ R₀ c) (hT : LinkFamily T₀ T)
    (K : LiftTail P T₀ S Λ' ι d l t₀ E t) (hl : 0 ≤ l)
    (hom : ∀ p, ∑ e with (e ∉ S ∧ e ∉ Λ' ∧ ∀ q, ι q ≠ e),
      Real.exp (-(t₀ * d (Sum.inr e) (Sum.inr (ι p)))) ≤ om)
    {v : J₀ → M} (F : SetFrame T₀ T ι S Λ Λ' Λ₀ E (v, 0)) {u₀ : ℝ} (hE : ∀ i e, ‖(E i).2 e‖ ≤ u₀)
    {Y : I → M} (hY : IsLift P T₀ {e | e ∉ S} (v, 0) Y) {b₀ : ℝ} (hb : ∀ e, ‖Y e‖ ≤ b₀)
    {z : A₀ × (C × B) → ℝ} (hz : ∀ a k, Y (ι (a, k)) = ∑ β, z (a, (k, β)) • T β)
    (i : A₀ × (C × B)) :
    |backNum P 1 E (v, 0) i - ∑ j, hess P 1 E i j * z j| ≤
      R₀ * (l * om) * ((∑ j, |z j|) * u₀ + b₀) := by
  have hb₀ : 0 ≤ b₀ := (norm_nonneg _).trans (hb (ι (i.1, i.2.1)))
  have hu₀ : 0 ≤ u₀ := (norm_nonneg _).trans (hE i (ι (i.1, i.2.1)))
  have hES : ∀ j e, e ∈ S → (E j).2 e = 0 := fun j e he ↦
    F.dir_off j e (fun h ↦ F.rest_free e (F.sub h) he) fun p hp ↦ F.own_free p (by rwa [hp])
  obtain ⟨x, hxd⟩ : ∃ x : I → M, ∀ e, x e = ∑ j, z j • (E j).2 e - Y e := ⟨_, fun _ ↦ rfl⟩
  have hx : ∀ e, x e ∈ T₀ := fun e ↦ by
    rw [hxd]
    exact T₀.sub_mem (T₀.sum_mem fun j _ ↦ T₀.smul_mem _ (F.dir_mem j e)) (hY.mem e)
  have hx0 : ∀ e, (e ∈ S ∨ ∃ p, ι p = e) → x e = 0 := fun e he ↦ by
    rw [hxd]
    rcases he with he | ⟨p, rfl⟩
    · rw [hY.off e fun h ↦ h he, sub_zero]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [hES j e he, smul_zero]
    · rw [sum_dir_own F z p.1 p.2, ← hz p.1 p.2, sub_self]
  have hxb : ∀ e, ‖x e‖ ≤ (∑ j, |z j|) * u₀ + b₀ := fun e ↦ by
    rw [hxd]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sum_le _ _).trans ?_) (hb e))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hE j e) (abs_nonneg _)
  have hEi : E i = ((0 : J₀ → M), (E i).2) := Prod.ext (F.dir_coarse i) rfl
  have hEa : ∀ j, InAlg T₀ (E j) := fun j ↦ by
    rw [show E j = ((0 : J₀ → M), (E j).2) from Prod.ext (F.dir_coarse j) rfl]
    exact inAlg_fine (F.dir_mem j)
  have hva : InAlg T₀ ((v, 0) : (J₀ → M) × (I → M)) := inAlg_coarse F.back_coarse
  -- the coarse field with its lift is critical along the direction `E i`
  have h1 : rightDers [E i, ((v, 0) : (J₀ → M) × (I → M)) + (0, Y)] P 1 = 0 := by
    have k := hY.zero (E i).2 (F.dir_mem i) fun e he ↦ hES i e (not_not.mp he)
    rwa [← hEi] at k
  have h2 : ((v, 0) : (J₀ → M) × (I → M)) + ∑ j, z j • E j =
      ((v, 0) + (0, Y)) + ((0 : J₀ → M), x) := by
    refine Prod.ext ?_ (funext fun e ↦ ?_)
    · have k : (∑ j, z j • E j).1 = 0 := by
        rw [Prod.fst_sum]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [Prod.smul_fst, F.dir_coarse, smul_zero]
      change v + (∑ j, z j • E j).1 = v + 0 + 0
      rw [k, add_zero, add_zero]
    · have k : (∑ j, z j • E j).2 e = ∑ j, z j • (E j).2 e := by
        rw [Prod.snd_sum, Finset.sum_apply]
        rfl
      change (0 : M) + (∑ j, z j • E j).2 e = 0 + Y e + x e
      rw [k, hxd]
      abel
  have h3 : rightDers [E i, ((v, 0) : (J₀ → M) × (I → M))] P 1 +
      ∑ j, hess P 1 E i j * z j = rightDers [E i, ((0 : J₀ → M), x)] P 1 := by
    have k : unitBil H.smooth (E i) ((v, 0) + ∑ j, z j • E j) =
        unitBil H.smooth (E i) (((v, 0) + (0, Y)) + ((0 : J₀ → M), x)) := by rw [h2]
    rw [map_add, map_add, map_sum, unitBil_apply, unitBil_apply, unitBil_apply, h1,
      zero_add] at k
    rw [← k]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, unitBil_apply, mul_comm]
    rfl
  have h4 : backNum P 1 E (v, 0) i = -rightDers [E i, ((v, 0) : (J₀ → M) × (I → M))] P 1 := by
    unfold backNum
    rw [H.symm hT hva (hEa i)]
    ring
  have h5 : rightDers [E i, ((0 : J₀ → M), x)] P 1 = rightDers [((0 : J₀ → M), x), E i] P 1 :=
    H.symm hT (hEa i) (inAlg_fine hx)
  have h6 : backNum P 1 E (v, 0) i - ∑ j, hess P 1 E i j * z j =
      -rightDers [((0 : J₀ → M), x), E i] P 1 := by
    rw [h4, ← h5, ← h3]
    ring
  rw [h6, abs_neg]
  exact abs_tail_pair_le H K hl hom hx hx0
    (add_nonneg (mul_nonneg (Finset.sum_nonneg fun j _ ↦ abs_nonneg _) hu₀) hb₀) hxb i

/-- **(1) `abs_back_sub_quadOf_le`.** The same as a form of the coordinates `y` of a field of the
    sets: the linear form that the coarse field puts on them is the bilinear form of the second
    derivative at `y` and at the coordinates of its lift. -/
theorem abs_back_sub_quadOf_le (H : UnitForm P T₀ T S d A α₀ R₀ c) (hT : LinkFamily T₀ T)
    (K : LiftTail P T₀ S Λ' ι d l t₀ E t) (hl : 0 ≤ l)
    (hom : ∀ p, ∑ e with (e ∉ S ∧ e ∉ Λ' ∧ ∀ q, ι q ≠ e),
      Real.exp (-(t₀ * d (Sum.inr e) (Sum.inr (ι p)))) ≤ om)
    {v : J₀ → M} (F : SetFrame T₀ T ι S Λ Λ' Λ₀ E (v, 0)) {u₀ : ℝ} (hE : ∀ i e, ‖(E i).2 e‖ ≤ u₀)
    {Y : I → M} (hY : IsLift P T₀ {e | e ∉ S} (v, 0) Y) {b₀ : ℝ} (hb : ∀ e, ‖Y e‖ ≤ b₀)
    {z : A₀ × (C × B) → ℝ} (hz : ∀ a k, Y (ι (a, k)) = ∑ β, z (a, (k, β)) • T β)
    (y : A₀ × (C × B) → ℝ) :
    |∑ i, backNum P 1 E (v, 0) i * y i - quadOf (hess P 1 E) y z| ≤
      (∑ i, |y i|) * (R₀ * (l * om) * ((∑ j, |z j|) * u₀ + b₀)) := by
  have e : ∑ i, backNum P 1 E (v, 0) i * y i - quadOf (hess P 1 E) y z =
      ∑ i, y i * (backNum P 1 E (v, 0) i - ∑ j, hess P 1 E i j * z j) := by
    unfold quadOf
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_sub, Finset.mul_sum, mul_comm (y i)]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [e, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_backNum_sub_hess_le H hT K hl hom F hE hY hb hz i)
    (abs_nonneg _)

/-- **(1) `quadOf_hess_ge`.** THE FLOOR OF THE SECOND DERIVATIVE ON THE COORDINATES OF THE SETS: a
    lift does not lower it, since the coordinates at the links of the sets are among those of the
    lifted direction. It is the floor that the weight of the boundary of the near set reads
    (`boundary_formNear`). -/
theorem quadOf_hess_ge (H : UnitForm P T₀ T S d A α₀ R₀ c) (hT : LinkFamily T₀ T)
    {w : (J₀ → M) × (I → M)} (F : SetFrame T₀ T ι S Λ Λ' Λ₀ E w) (y : A₀ × (C × B) → ℝ) :
    c * ∑ i, y i ^ 2 ≤ quadOf (hess P 1 E) y y := by
  classical
  have hES : ∀ j e, e ∈ S → (E j).2 e = 0 := fun j e he ↦
    F.dir_off j e (fun h ↦ F.rest_free e (F.sub h) he) fun p hp ↦ F.own_free p (by rwa [hp])
  obtain ⟨x, hxd⟩ : ∃ x : I → M, ∀ e, x e = ∑ j, y j • (E j).2 e := ⟨_, fun _ ↦ rfl⟩
  have hx : ∀ e, x e ∈ T₀ := fun e ↦ by
    rw [hxd]
    exact T₀.sum_mem fun j _ ↦ T₀.smul_mem _ (F.dir_mem j e)
  have hxS : ∀ e, e ∈ S → x e = 0 := fun e he ↦ by
    rw [hxd]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hES j e he, smul_zero]
  choose u hu hu' using fun e ↦ hT.coords (x e) (hx e)
  obtain ⟨v, hv⟩ : ∃ v : I × B → ℝ, ∀ p, v p = if h : ∃ q, ι q = p.1 then
      y (h.choose.1, (h.choose.2, p.2)) else u p.1 p.2 := ⟨_, fun _ ↦ rfl⟩
  have hv1 : ∀ a k β, v (ι (a, k), β) = y (a, (k, β)) := fun a k β ↦ by
    have h : ∃ q, ι q = ι (a, k) := ⟨(a, k), rfl⟩
    have h' : h.choose = (a, k) := F.inj h.choose_spec
    rw [hv, dite_eq_left h, h']
  have hv2 : ∀ e, x e = ∑ β, v (e, β) • T β := fun e ↦ by
    by_cases h : ∃ q, ι q = e
    · obtain ⟨q, rfl⟩ := h
      rw [hxd, sum_dir_own F y q.1 q.2]
      exact Finset.sum_congr rfl fun β _ ↦ by rw [hv1]
    · refine (hu e).trans (Finset.sum_congr rfl fun β _ ↦ ?_)
      rw [hv, dite_eq_right h]
  have hvS : ∀ p, p.1 ∈ S → v p = 0 := fun p hp ↦ by
    have h : ¬ ∃ q, ι q = p.1 := fun ⟨q, hq⟩ ↦ F.own_free q (by rwa [hq])
    rw [hv, dite_eq_right h]
    have k := hu' p.1 p.2
    rw [hxS p.1 hp, norm_zero] at k
    exact abs_nonpos_iff.mp k
  have e1 : ∑ p, v p • atom J₀ T p = ∑ i, y i • E i := by
    rw [sum_smul_atom]
    refine Prod.ext ?_ (funext fun e ↦ ?_)
    · change (0 : J₀ → M) = (∑ i, y i • E i).1
      rw [Prod.fst_sum]
      exact (Finset.sum_eq_zero fun j _ ↦ by rw [Prod.smul_fst, F.dir_coarse, smul_zero]).symm
    · change ∑ β, v (e, β) • T β = (∑ i, y i • E i).2 e
      rw [Prod.snd_sum, Finset.sum_apply, ← hv2 e, hxd]
      rfl
  have e2 : rightDers [∑ i, y i • E i, ∑ i, y i • E i] P 1 = quadOf (hess P 1 E) y y :=
    rightDers_sum_smul H.smooth E y 1
  have e3 : ∑ i, y i ^ 2 ≤ ∑ p, v p ^ 2 := by
    have hf : Function.Injective fun i : A₀ × (C × B) ↦ (ι (i.1, i.2.1), i.2.2) := fun i j h ↦ by
      have h1 := F.inj (congrArg Prod.fst h)
      have h2 := congrArg Prod.snd h
      have h3 := congrArg Prod.fst h1
      have h4 := congrArg Prod.snd h1
      exact Prod.ext h3 (Prod.ext h4 h2)
    have k := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.map ⟨_, hf⟩)
      (f := fun p : I × B ↦ v p ^ 2) fun p ↦ sq_nonneg _
    rw [Finset.sum_map] at k
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)) k
    exact congrArg (· ^ 2) (hv1 i.1 i.2.1 i.2.2).symm
  have k := H.coercive v hvS
  rw [e1, e2] at k
  exact (mul_le_mul_of_nonneg_left e3 H.floor_pos.le).trans k

end Back

/-! ## Section 2. A move of the links with given coordinates -/

section First

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)

variable {A₀ C : Type*}
  {co : Fin (Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L))) →
    carrierRange L → ℝ}
  {ex : Matrix (Fin L.repDim) (Fin L.repDim) ℂ → carrierRange L} {ϑ₀ r₀ : ℝ}

/-- **(2) `co_ex`.** The coordinates of a small exponential are those of its direction. -/
theorem co_ex (H : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀)
    (z : Fin (Module.finrank ℝ 𝔤) → ℝ) (h1 : ‖dirOf L z‖ ≤ 1 / 40) (h2 : 2 * ‖dirOf L z‖ ≤ ϑ₀)
    (β : Fin (Module.finrank ℝ 𝔤)) : co β (ex (dirOf L z)) = z β := by
  have hm := dirOf_mem L z
  have hn : ‖matrixHom L (ex (dirOf L z)) - 1‖ ≤ 2 * ‖dirOf L z‖ := by
    rw [H.ex_eq _ hm]
    exact H.exp_near _ hm (h1.trans (by norm_num))
  have k := norm_linkLog_sub_le L H h2 (by linarith) hn (X := dirOf L z) (h1.trans (by norm_num))
  have k0 := k.trans (le_of_eq (mul_eq_zero_of_right 2
    (norm_eq_zero.mpr (sub_eq_zero.mpr (H.ex_eq _ hm)))))
  have k2 := abs_co_sub_le L (co := co) β (ex (dirOf L z)) (dirOf L z)
  rw [frobInner_dirOf] at k2
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (k2.trans k0))

/-- **(2) `coOf`.** The coordinates of a matrix in the orthonormal basis of the Lie algebra. -/
def coOf (X : 𝓜) (β : Fin (Module.finrank ℝ 𝔤)) : ℝ := frobInner (canonicalLieBasis L β).1 X

/-- **(2) `dirOf_coOf`.** An element of the Lie algebra has these coordinates. -/
theorem dirOf_coOf {X : 𝓜} (hX : X ∈ 𝔤) : dirOf L (coOf L X) = X :=
  (span_canonicalLieBasis L ⟨X, hX⟩).symm

theorem abs_coOf_le (X : 𝓜) (β : Fin (Module.finrank ℝ 𝔤)) : |coOf L X β| ≤ ‖X‖ := by
  rw [ringNorm_eq_frobNorm]
  refine (abs_frobInner_le_frobNorm_mul _ _).trans (le_of_eq ?_)
  rw [(isFrobOrthonormal_canonicalLieBasis L).1 β, one_mul]

/-- **(2) `linkFamily_canonicalLieBasis`.** The orthonormal basis of the Lie algebra is a family as
    the lifts ask for. -/
theorem linkFamily_canonicalLieBasis :
    LinkFamily 𝔤 (fun β ↦ (canonicalLieBasis L β).1) where
  mem β := (canonicalLieBasis L β).2
  norm_le β := by
    rw [ringNorm_eq_frobNorm]
    exact ((isFrobOrthonormal_canonicalLieBasis L).1 β).le
  coords a ha := ⟨coOf L a, (dirOf_coOf L ha).symm, abs_coOf_le L a⟩
  bracket _ ha _ hb := lieTangent_commutator_mem ha hb

/-- **(2) `moveCo_ex`.** THE MOVE FROM THE LEFT WITH THE EXPONENTIALS OF A SMALL FIELD `Y` of the
    links of a cluster has the coordinates of `Y`. -/
theorem moveCo_ex (H : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀)
    {Y : A₀ → C → 𝓜} (hY : ∀ a k, Y a k ∈ 𝔤) (hb : ∀ a k, ‖Y a k‖ ≤ r₀) (h1 : r₀ ≤ 1 / 40)
    (h2 : 2 * r₀ ≤ ϑ₀) :
    moveCo L co (fun a k ↦ ex (Y a k)) (fun _ _ ↦ 1) =
      fun i ↦ coOf L (Y i.1 i.2.1) i.2.2 := by
  refine funext fun i ↦ ?_
  have k1 : co i.2.2 (1 : carrierRange L) = 0 := by
    have k := H.co_le i.2.2 1 (by
      rw [map_one, sub_self, norm_zero]
      exact H.radius_pos.le)
    rw [map_one, sub_self, norm_zero, mul_zero] at k
    exact abs_nonpos_iff.mp k
  have k2 := co_ex L H (coOf L (Y i.1 i.2.1)) (by
      rw [dirOf_coOf L (hY _ _)]
      exact (hb _ _).trans h1) (by
      rw [dirOf_coOf L (hY _ _)]
      exact (mul_le_mul_of_nonneg_left (hb _ _) zero_le_two).trans h2) i.2.2
  rw [dirOf_coOf L (hY _ _)] at k2
  unfold moveCo
  rw [k1, add_zero]
  exact k2

/-- **(2) `moveDir_ex`.** Its direction at a link is the value of `Y`. -/
theorem moveDir_ex (H : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀)
    {Y : A₀ → C → 𝓜} (hY : ∀ a k, Y a k ∈ 𝔤) (hb : ∀ a k, ‖Y a k‖ ≤ r₀) (h1 : r₀ ≤ 1 / 40)
    (h2 : 2 * r₀ ≤ ϑ₀) (ℓ : A₀ × C) :
    moveDir L co (fun a k ↦ ex (Y a k)) (fun _ _ ↦ 1) ℓ = Y ℓ.1 ℓ.2 := by
  have e : moveDir L co (fun a k ↦ ex (Y a k)) (fun _ _ ↦ 1) ℓ =
      dirOf L fun β ↦ moveCo L co (fun a k ↦ ex (Y a k)) (fun _ _ ↦ 1) (ℓ.1, (ℓ.2, β)) := by
    unfold moveDir moveCo dirOf linkLog
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun β _ ↦ (add_smul _ _ _).symm
  have e2 : (fun β ↦ moveCo L co (fun a k ↦ ex (Y a k)) (fun _ _ ↦ 1) (ℓ.1, (ℓ.2, β))) =
      coOf L (Y ℓ.1 ℓ.2) :=
    funext fun β ↦ congrFun (moveCo_ex L H hY hb h1 h2) (ℓ.1, (ℓ.2, β))
  rw [e, e2, dirOf_coOf L (hY ℓ.1 ℓ.2)]

/-- **(2) `norm_ex_sub_one_le`.** Its elements are near the unit. -/
theorem norm_ex_sub_one_le
    (H : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀) {X : 𝓜}
    (hX : X ∈ 𝔤) (hb : ‖X‖ ≤ r₀) (h1 : r₀ ≤ 1 / 40) : ‖matrixHom L (ex X) - 1‖ ≤ 2 * r₀ := by
  rw [H.ex_eq _ hX]
  exact (H.exp_near _ hX (hb.trans (by linarith))).trans
    (mul_le_mul_of_nonneg_left hb zero_le_two)

end First

/-! ## Section 3. One step with its hypotheses read from the class of the potential -/

section Closed

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)

variable {A₀ C I J₀ Fo : Type*} [Fintype A₀] [Fintype C] [Fintype I] [Fintype J₀]
  [DecidableEq A₀] [DecidableEq C] [DecidableEq I] [Countable Fo]
  {co : Fin (Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L))) →
    carrierRange L → ℝ}
  {ex : Matrix (Fin L.repDim) (Fin L.repDim) ℂ → carrierRange L}
  {S Λ Λ' : Finset I}
  {P : (J₀ → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) ×
    (I → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ}
  {ι : A₀ × C → I} {c : Fo → A₀ × C → ℝ} {d A : J₀ ⊕ I → J₀ ⊕ I → ℝ}
  {α₀ R₀ c₀ s₀ D om ϑ₀ ϑ ϑ₁ ϑ₂ r m s : ℝ}

/-- **(3) `meanNear`.** THE MEAN OF A NEARLY QUADRATIC FUNCTION `Ψ` of a cluster when the coarse
    field moves it by the coordinates `z`: a number, the value of the quadratic function `q` at `z`,
    the linear and the quadratic response of the rest at `h₀ z`. All integrals are with the law of
    the cluster alone in the unit coarse field. -/
def meanNear (co : Fin (Module.finrank ℝ 𝔤) → carrierRange L → ℝ) (c : Fo → A₀ × C → ℝ)
    (ϑ₂ s : ℝ)
    (h₀ q : A₀ × (C × Fin (Module.finrank ℝ 𝔤)) → A₀ × (C × Fin (Module.finrank ℝ 𝔤)) → ℝ)
    (Ψ : (A₀ → C → carrierRange L) → ℝ) (z : A₀ × (C × Fin (Module.finrank ℝ 𝔤)) → ℝ) : ℝ :=
  (∫ x, quadOf q (fun k ↦ legs L co k x) (fun k ↦ legs L co k x) ∂clusterLaw L co c ϑ₂ s h₀ +
      ∫ x, restOf (formNear L co c ϑ₂ s) (legs L co) q Ψ x ∂clusterLaw L co c ϑ₂ s h₀) +
    quadOf q z z +
  (∑ k, (∑ l, z l * h₀ k l) * linPart (clusterLaw L co c ϑ₂ s h₀) (legs L co)
      (restOf (formNear L co c ϑ₂ s) (legs L co) q Ψ) k +
    quadOf (quadPart (clusterLaw L co c ϑ₂ s h₀) (legs L co)
        (restOf (formNear L co c ϑ₂ s) (legs L co) q Ψ))
      (fun k ↦ ∑ l, z l * h₀ k l) fun k ↦ ∑ l, z l * h₀ k l)

/-- **(3) `meanErr`.** Its error: `σ` the share of the fields that are not near, `η` the error of
    the reading of the potential, `τ` the weight of the boundary of the near set, `ε` the linear
    form of the second move, `S₀` the bound of the function and `E₀` of its rest. -/
def meanErr (h₀ q : A₀ × (C × Fin (Module.finrank ℝ 𝔤)) → A₀ × (C × Fin (Module.finrank ℝ 𝔤)) → ℝ)
    (ϑ₂ σ η τ ε S₀ E₀ : ℝ) : ℝ :=
  S₀ * (3 * σ + 5 * η + 4 * tiltErr h₀ (3 * ϑ₂) (144 * ϑ₂ ^ 2) τ + 2 * (τ + τ) +
      tiltErr h₀ (3 * ϑ₂) (144 * ϑ₂ ^ 2) τ) +
    E₀ * (4 * ε ^ 3 + 2 * tiltErr h₀ (3 * ϑ₂) (144 * ϑ₂ ^ 2) τ) +
      quadErr h₀ q (3 * ϑ₂) (144 * ϑ₂ ^ 2) τ

/-- **(3) `readErr`.** The error of the reading of the potential: the far part `τ₀`, the cut of the
    lifts at the distance `D`, the third derivative `K₃`, and the linear form of the coarse field
    with a lift of the size `b₀`. -/
def readErr (n l b : ℕ) (R₀ c₀ t ϑ₁ ϑ₂ r D om b₀ τ₀ K₃ : ℝ) : ℝ :=
  (τ₀ + 0 + cutNum n l b R₀ c₀ t ϑ₂ D * (2 * ϑ₁) + (K₃ * ((2 * ϑ₁) * (2 * ϑ₁) * r) +
      K₃ * ((2 * ϑ₁) * r * r) + K₃ * (r * r * r)) / 2) +
    (n : ℝ) * (2 * ϑ₂) * (R₀ * (liftNum b R₀ c₀ * om) *
      ((n : ℝ) * b₀ * (1 + liftNum b R₀ c₀) + b₀))

/-- A product of two sums, each below its number. -/
theorem mul_num_le {p p' q q' R u b : ℝ} (hp : p ≤ p') (hq : q ≤ q') (hp0 : 0 ≤ p') (hq0 : 0 ≤ q)
    (hR : 0 ≤ R) (hu : 0 ≤ u) (hb : 0 ≤ b) :
    p * (R * (q * u + b)) ≤ p' * (R * (q' * u + b)) := by
  have h1 : 0 ≤ q * u + b := add_nonneg (mul_nonneg hq0 hu) hb
  have h2 : q * u + b ≤ q' * u + b := by
    have := mul_le_mul_of_nonneg_right hq hu
    linarith
  exact mul_le_mul hp (mul_le_mul_of_nonneg_left h2 hR) (mul_nonneg hR h1) hp0

/-- **(3) `sum_abs_coOf_le`.** The coordinates of a field at the links of the sets: their sum is at
    most their number times the size of the field. -/
theorem sum_abs_coOf_le {Y : I → 𝓜} {b₀ : ℝ} (hb : ∀ e, ‖Y e‖ ≤ b₀) :
    ∑ j : A₀ × (C × Fin (Module.finrank ℝ 𝔤)), |coOf L (Y (ι (j.1, j.2.1))) j.2.2| ≤
      (Fintype.card (A₀ × (C × Fin (Module.finrank ℝ 𝔤))) : ℝ) * b₀ := by
  have k : ∀ j ∈ (Finset.univ : Finset (A₀ × (C × Fin (Module.finrank ℝ 𝔤)))),
      |coOf L (Y (ι (j.1, j.2.1))) j.2.2| ≤ b₀ := fun j _ ↦
    (abs_coOf_le L (Y (ι (j.1, j.2.1))) j.2.2).trans (hb (ι (j.1, j.2.1)))
  refine (Finset.sum_le_card_nsmul _ _ _ k).trans (le_of_eq ?_)
  rw [Finset.card_univ, nsmul_eq_mul]

/-- **(3) `abs_back_sub_moveCo_le`.** THE LINEAR FORM OF THE COARSE FIELD AGAINST THE MOVE OF THE
    LINKS WITH THE EXPONENTIALS OF ITS LIFT, at the near fields of the cluster. -/
theorem abs_back_sub_moveCo_le
    (hL : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀)
    (H : UnitForm P 𝔤 (fun β ↦ (canonicalLieBasis L β).1) S d A α₀ R₀ c₀)
    {E : A₀ × (C × Fin (Module.finrank ℝ 𝔤)) → (J₀ → 𝓜) × (I → 𝓜)}
    {t : A₀ × (C × Fin (Module.finrank ℝ 𝔤)) → I → 𝓜} {l t₀ u₀ : ℝ}
    (K : LiftTail P 𝔤 S Λ' ι d l t₀ E t) (hl : 0 ≤ l)
    (hom : ∀ p, ∑ e with (e ∉ S ∧ e ∉ Λ' ∧ ∀ q, ι q ≠ e),
      Real.exp (-(t₀ * d (Sum.inr e) (Sum.inr (ι p)))) ≤ om) (hom0 : 0 ≤ om) (hR₀ : 0 ≤ R₀)
    {Λ₀ : Finset J₀} {v : J₀ → 𝓜}
    (F : SetFrame 𝔤 (fun β ↦ (canonicalLieBasis L β).1) ι S Λ Λ' Λ₀ E (v, 0))
    (hE : ∀ i e, ‖(E i).2 e‖ ≤ u₀) (hu : 0 ≤ u₀) {Y : I → 𝓜}
    (hY : IsLift P 𝔤 {e | e ∉ S} (v, 0) Y) {b₀ : ℝ} (hb0 : 0 ≤ b₀) (hb : ∀ e, ‖Y e‖ ≤ b₀)
    (hb1 : b₀ ≤ 1 / 40) (hb2 : 2 * b₀ ≤ ϑ₀) (hϑ₂ : 0 ≤ ϑ₂) (hϑ₂0 : ϑ₂ ≤ ϑ₀)
    {x : A₀ → C → carrierRange L} (hx : x ∈ formNear L co c ϑ₂ s) :
    |∑ i, backNum P 1 E (v, 0) i * legs L co i x -
        quadOf (hess P 1 E) (fun k ↦ legs L co k x)
          (moveCo L co (fun a k ↦ ex (Y (ι (a, k)))) (fun _ _ ↦ 1))| ≤
      (Fintype.card (A₀ × (C × Fin (Module.finrank ℝ 𝔤))) : ℝ) * (2 * ϑ₂) * (R₀ * (l * om) *
        ((Fintype.card (A₀ × (C × Fin (Module.finrank ℝ 𝔤))) : ℝ) * b₀ * u₀ + b₀)) := by
  obtain ⟨z, hz⟩ : ∃ z : A₀ × (C × Fin (Module.finrank ℝ 𝔤)) → ℝ,
      z = fun i ↦ coOf L (Y (ι (i.1, i.2.1))) i.2.2 := ⟨_, rfl⟩
  have hz0 : moveCo L co (fun a k ↦ ex (Y (ι (a, k)))) (fun _ _ ↦ 1) = z := by
    rw [hz]
    exact moveCo_ex L hL (Y := fun a k ↦ Y (ι (a, k))) (fun a k ↦ hY.mem (ι (a, k)))
      (fun a k ↦ hb (ι (a, k))) hb1 hb2
  have hz1 : ∀ a k, Y (ι (a, k)) = ∑ β, z (a, (k, β)) • (canonicalLieBasis L β).1 := fun a k ↦ by
    rw [hz]
    exact (dirOf_coOf L (hY.mem (ι (a, k)))).symm
  have hz2 : ∑ j, |z j| ≤ (Fintype.card (A₀ × (C × Fin (Module.finrank ℝ 𝔤))) : ℝ) * b₀ := by
    rw [hz]
    exact sum_abs_coOf_le L hb
  have k1 : ∑ i, |legs L co i x| ≤
      (Fintype.card (A₀ × (C × Fin (Module.finrank ℝ 𝔤))) : ℝ) * (2 * ϑ₂) :=
    sum_abs_co_le hL hϑ₂0 (near_of_mem L hx.1)
  rw [hz0]
  exact (abs_back_sub_quadOf_le H (linkFamily_canonicalLieBasis L) K hl hom F hE hY hb hz1
    fun k ↦ legs L co k x).trans (mul_num_le k1 hz2
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg zero_le_two hϑ₂))
      (Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (mul_nonneg hR₀ (mul_nonneg hl hom0)) hu hb0)

set_option maxHeartbeats 1600000 in
-- the statement carries the data of the class, of the lift and of the second move at once
/-- **(3) `exists_family_abs_mean_nearQuadratic`.** ONE STEP, FROM THE CLASS OF ITS POTENTIAL. The
    potential has at the unit field a second derivative with exponentially weighted rows `R₀` and
    a floor `c₀` (`UnitForm`). There is ONE family `E` of cut lifts of the cluster for every
    coarse field `V`: wherever the third derivative near the unit is at most `K₃` and the potential
    is local round the cluster (`FarPart`), the mean of a nearly quadratic function `Ψ` under the
    law of ALL free links in the coarse field is `meanNear` at the coordinates of a second move
    `g', h'` that has the same value of `Ψ` as the lift `Y` of the coarse field. Asked beyond the
    class: the share `σ` of the fields that are not near round the cluster, the weight `τ` of the
    boundary of the near set, and the sizes of the lift and of the second move. -/
theorem exists_family_abs_mean_nearQuadratic
    (hL : LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀)
    (H : UnitForm P 𝔤 (fun β ↦ (canonicalLieBasis L β).1) S d A α₀ R₀ c₀)
    (hι : Function.Injective ι) (hown : ∀ p, ι p ∉ S) (hΛS : ∀ e ∈ Λ, e ∉ S)
    (hΛι : ∀ p, ι p ∉ Λ) (hsub : Λ' ⊆ Λ) (hs0 : 0 ≤ s₀) (hs1 : s₀ ≤ 1)
    (hs₀ : s₀ * (Fintype.card (Fin (Module.finrank ℝ 𝔤)) * R₀) ≤ c₀ / 2)
    (hD : ∀ e, e ∉ S → e ∉ Λ' → (∀ p, ι p ≠ e) → ∀ p, D ≤ d (Sum.inr e) (Sum.inr (ι p)))
    (hom : ∀ p, ∑ e with (e ∉ S ∧ e ∉ Λ' ∧ ∀ q, ι q ≠ e),
      Real.exp (-(s₀ * α₀ * d (Sum.inr e) (Sum.inr (ι p)))) ≤ om) (hom0 : 0 ≤ om)
    (hϑ₂ : 0 < ϑ₂) (hϑ₂0 : 2 * ϑ₂ ≤ ϑ₀) (hϑ₁0 : ϑ₁ ≤ ϑ₀) (hϑ₁1 : ϑ₁ ≤ 1 / 20)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 10) (h12 : 2 * ϑ₂ + 2 * r ≤ ϑ₁) (h13 : 8 * ϑ₁ + 2 * r ≤ ϑ)
    (hR₀ : 0 ≤ R₀) (hr2 : (Fintype.card (A₀ × (C × Fin (Module.finrank ℝ 𝔤))) : ℝ) * (2 * ϑ₂) *
      (1 + liftNum (Fintype.card (Fin (Module.finrank ℝ 𝔤))) R₀ c₀) ≤ r)
    (hs : 0 < s) (hm : ∀ p, ∑ ℓ, |c p ℓ| ≤ m) :
    ∃ E : A₀ × (C × Fin (Module.finrank ℝ 𝔤)) → (J₀ → 𝓜) × (I → 𝓜),
      (∀ i e, ‖(E i).2 e‖ ≤ 1 + liftNum (Fintype.card (Fin (Module.finrank ℝ 𝔤))) R₀ c₀) ∧
      ∀ (Λ₀ : Finset J₀) (v V : J₀ → 𝓜) {τ₀ K₃ : ℝ}, (∀ ℓ, v ℓ ∈ 𝔤) →
        (∀ ℓ, ℓ ∉ Λ₀ → v ℓ = 0) → (∀ ℓ, ‖v ℓ‖ ≤ r) → 0 ≤ K₃ →
        (∀ (V' : J₀ → carrierRange L) (U : I → carrierRange L),
          (∀ ℓ, ‖matrixHom L (V' ℓ) - 1‖ ≤ ϑ) → (∀ e, ‖matrixHom L (U e) - 1‖ ≤ ϑ) →
          ∀ X Y Z, DirOn 𝔤 (Λ₀ : Set J₀) {e | e ∈ Λ ∨ ∃ p, ι p = e} X →
            DirOn 𝔤 (Λ₀ : Set J₀) {e | e ∈ Λ ∨ ∃ p, ι p = e} Y →
            DirOn 𝔤 (Λ₀ : Set J₀) {e | e ∈ Λ ∨ ∃ p, ι p = e} Z →
            |rightDers [X, Y, Z] P (pointOf (matrixHom L) V' U)| ≤ K₃ * (‖X‖ * ‖Y‖ * ‖Z‖)) →
        FarPart P V (fun ℓ ↦ NormedSpace.exp (v ℓ)) S (matrixHom L) Λ Λ' ι ϑ τ₀ →
        ∀ {Y : I → 𝓜}, IsLift P 𝔤 {e | e ∉ S} (v, 0) Y → ∀ {b₀ : ℝ}, 0 ≤ b₀ →
        (∀ e, ‖Y e‖ ≤ b₀) →
        16 * b₀ ≤ ϑ₂ → ∀ {g' h' : A₀ → C → carrierRange L} {s₁ δ η σ τ ε : ℝ},
        (∀ a k, ‖matrixHom L (g' a k) - 1‖ ≤ 2 * b₀) →
        (∀ a k, ‖matrixHom L (h' a k) - 1‖ ≤ 2 * b₀) →
        (∀ p, ‖∑ ℓ : A₀ × C, c p ℓ • Y (ι ℓ)‖ ≤ s₁) →
        (∀ p, ‖∑ ℓ, c p ℓ • moveDir L co g' h' ℓ‖ ≤ s₁) → 0 ≤ δ →
        s₁ + m * (144 * ϑ₂ ^ 2) ≤ δ →
        massOf (hess P 1 E) * (2 * (3 * ϑ₂) * (144 * ϑ₂ ^ 2) + (144 * ϑ₂ ^ 2) ^ 2) ≤ 2 →
        ∫ x in formNear L co c (ϑ₂ + 2 * (2 * b₀)) (s + δ) \
              formNear L co c (ϑ₂ - 2 * (2 * b₀)) (s - δ),
            Real.exp (-selfPot (hess P 1 E) (legs L co) x)
              ∂(Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ probHaar (carrierRange L)) ≤
          τ * nearNum (Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ probHaar (carrierRange L))
            (formNear L co c ϑ₂ s) (selfPot (hess P 1 E) (legs L co)) →
        tiltErr (hess P 1 E) (3 * ϑ₂) (144 * ϑ₂ ^ 2) τ ≤ 1 / 8 →
        readErr (Fintype.card (A₀ × (C × Fin (Module.finrank ℝ 𝔤)))) Λ.card
          (Fintype.card (Fin (Module.finrank ℝ 𝔤))) R₀ c₀ (s₀ * α₀) ϑ₁ ϑ₂ r D om b₀ τ₀ K₃ ≤ η →
        η ≤ 1 / 8 → 0 ≤ τ₀ → ε ≤ 1 / 8 →
        (∀ x ∈ formNear L co c ϑ₂ s,
          |quadOf (hess P 1 E) (fun k ↦ legs L co k x) (moveCo L co g' h')| ≤ ε) →
        (linkLaw (probHaar (carrierRange L)) fun U ↦ P (V, unitOn S (matrixHom L) U)).real
          (goodLinks L co c ι (Λ : Set I) ϑ₂ s)ᶜ ≤ σ →
        ∀ {q : A₀ × (C × Fin (Module.finrank ℝ 𝔤)) → A₀ × (C × Fin (Module.finrank ℝ 𝔤)) → ℝ}
          {Ψ : (A₀ → C → carrierRange L) → ℝ}, Measurable Ψ → ∀ {S₀ E₀ : ℝ}, 0 ≤ S₀ →
        (∀ x, |Ψ x| ≤ S₀) → (∀ x ∈ formNear L co c (ϑ₂ - 2 * (2 * b₀)) (s - δ),
          Ψ (moveBy L (fun a k ↦ ex (Y (ι (a, k)))) (fun _ _ ↦ 1) x) = Ψ (moveBy L g' h' x)) →
        (∀ x ∈ formNear L co c ϑ₂ s,
          |Ψ x - quadOf q (fun k ↦ legs L co k x) fun k ↦ legs L co k x| ≤ E₀) →
        |∫ U, Ψ (fun a k ↦ U (ι (a, k))) ∂linkLaw (probHaar (carrierRange L))
            (fun U ↦ P (V, unitOn S (matrixHom L) U)) -
          meanNear L co c ϑ₂ s (hess P 1 E) q Ψ (moveCo L co g' h')| ≤
          meanErr L (hess P 1 E) q ϑ₂ σ η τ ε S₀ E₀ := by
  have hT := linkFamily_canonicalLieBasis L
  have hc₀ := H.floor_pos
  obtain ⟨E, hE2, -, ⟨t, hK⟩, hE⟩ := H.exists_nearMoves hT hL hι hown hΛS hΛι hsub hs0 hs1 hs₀ hD
    (ϑ := ϑ) (ϑ₁ := ϑ₁) (ϑ₂ := ϑ₂) (r := r) (by linarith) hϑ₁0 hϑ₂.le (by linarith) hϑ₁1 hr0 hr1
    h13 (by linarith) hR₀ hr2
  refine ⟨E, hE2, ?_⟩
  intro Λ₀ v V τ₀ K₃ hv hv0 hvr hK₃ hthree hfar Y hY b₀ hb0 hb hb₁ g' h' s₁ δ η σ τ ε hg' hh' hs₁
    hs₁' hδ0 hδ hd hτ hδt hη hη1 hτ₀ hε hEq hσ q Ψ hΨ S₀ E₀ hS₀ hΨb hΨg hΨq
  obtain ⟨F, hsize, hN⟩ := hE Λ₀ v V hv hv0 hvr hK₃ hthree hfar
  obtain ⟨l, hl⟩ : ∃ l, l = liftNum (Fintype.card (Fin (Module.finrank ℝ 𝔤))) R₀ c₀ := ⟨_, rfl⟩
  have hl0 : 0 ≤ l := by
    rw [hl]
    unfold liftNum
    positivity
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card (A₀ × (C × Fin (Module.finrank ℝ 𝔤))) := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := by
    rw [hn]
    exact Nat.cast_nonneg _
  -- the first move: the exponentials of the lift
  have hYm : ∀ a k, Y (ι (a, k)) ∈ 𝔤 := fun a k ↦ hY.mem _
  have hYb : ∀ a k, ‖Y (ι (a, k))‖ ≤ b₀ := fun a k ↦ hb _
  have hb1 : b₀ ≤ 1 / 40 := by linarith
  have hb2 : 2 * b₀ ≤ ϑ₀ := by linarith
  have hg : ∀ a k, ‖matrixHom L (ex (Y (ι (a, k)))) - 1‖ ≤ 2 * b₀ := fun a k ↦
    norm_ex_sub_one_le L hL (hYm a k) (hYb a k) hb1
  have hh : ∀ (_ : A₀) (_ : C), ‖matrixHom L (1 : carrierRange L) - 1‖ ≤ 2 * b₀ := fun _ _ ↦ by
    rw [map_one, sub_self, norm_zero]
    linarith
  have hsf : ∀ p, ‖∑ ℓ : A₀ × C, c p ℓ • moveDir L co (fun a k ↦ ex (Y (ι (a, k))))
      (fun _ _ ↦ 1) ℓ‖ ≤ s₁ := fun p ↦ by
    have e : ∑ ℓ : A₀ × C, c p ℓ • moveDir L co (fun a k ↦ ex (Y (ι (a, k)))) (fun _ _ ↦ 1) ℓ =
        ∑ ℓ : A₀ × C, c p ℓ • Y (ι ℓ) := Finset.sum_congr rfl fun ℓ _ ↦
      congrArg (c p ℓ • ·) (moveDir_ex L hL (Y := fun a k ↦ Y (ι (a, k))) hYm hYb hb1 hb2 ℓ)
    rw [e]
    exact hs₁ p
  -- the symmetry of the second derivative
  have hEa : ∀ j, InAlg 𝔤 (E j) := fun j ↦ by
    rw [show E j = ((0 : J₀ → 𝓜), (E j).2) from Prod.ext (F.dir_coarse j) rfl]
    exact inAlg_fine (F.dir_mem j)
  have hsym : ∀ k l, hess P 1 E k l = hess P 1 E l k := fun k l ↦ H.symm hT (hEa k) (hEa l)
  -- the linear form of the coarse field
  obtain ⟨η₁, hη₁⟩ : ∃ e, e = n * (2 * ϑ₂) * (R₀ * (l * om) * (n * b₀ * (1 + l) + b₀)) := ⟨_, rfl⟩
  have hη₁0 : 0 ≤ η₁ := by
    rw [hη₁]
    positivity
  have hcut : ∀ x ∈ formNear L co c ϑ₂ s, |∑ i, backNum P 1 E (v, 0) i * legs L co i x -
      quadOf (hess P 1 E) (fun k ↦ legs L co k x)
        (moveCo L co (fun a k ↦ ex (Y (ι (a, k)))) (fun _ _ ↦ 1))| ≤ η₁ := fun x hx ↦ by
    have hl1 : 0 ≤ liftNum (Fintype.card (Fin (Module.finrank ℝ 𝔤))) R₀ c₀ := by
      rw [← hl]
      exact hl0
    rw [hη₁, hn, hl]
    exact abs_back_sub_moveCo_le L hL H hK hl1 hom hom0 hR₀ F hE2 (add_nonneg zero_le_one hl1) hY
      hb0 hb hb1 hb2 hϑ₂.le (by linarith) hx
  -- the reading of the potential
  obtain ⟨η₂, hη₂⟩ : ∃ e, e = τ₀ + 0 + cutNum (Fintype.card (A₀ × (C × Fin (Module.finrank ℝ 𝔤))))
      Λ.card (Fintype.card (Fin (Module.finrank ℝ 𝔤))) R₀ c₀ (s₀ * α₀) ϑ₂ D * (2 * ϑ₁) +
        (K₃ * ((2 * ϑ₁) * (2 * ϑ₁) * r) + K₃ * ((2 * ϑ₁) * r * r) + K₃ * (r * r * r)) / 2 :=
    ⟨_, rfl⟩
  have hϑ₁ : 0 ≤ ϑ₁ := by linarith
  have hη₂0 : 0 ≤ η₂ := by
    have k : 0 ≤ cutNum (Fintype.card (A₀ × (C × Fin (Module.finrank ℝ 𝔤)))) Λ.card
        (Fintype.card (Fin (Module.finrank ℝ 𝔤))) R₀ c₀ (s₀ * α₀) ϑ₂ D := by
      unfold cutNum
      rw [← hl]
      positivity
    rw [hη₂]
    positivity
  have hsum : η₂ + η₁ ≤ η := by
    refine le_trans (le_of_eq ?_) hη
    unfold readErr
    rw [hη₂, hη₁, hn, hl]
  rw [← hη₂] at hN
  have main := abs_mean_nearQuadratic_of_links L hL F H.smooth.continuous V
    (fun ℓ ↦ NormedSpace.exp (v ℓ)) hr1 h12 hϑ₂ hϑ₁0 hϑ₂0 (by linarith) hsize hN hs
    (ζ := 2 * b₀) (by linarith) (by linarith) hg hh hg' hh' hm hsf hs₁' hδ0 hδ hsym hcut hd hτ hδt
    hη₂0 hη₁0 (hsum.trans hη1) hε hEq hσ hΨ hS₀ hΨb hΨg hΨq
  unfold meanNear meanErr
  refine main.trans ?_
  have k := mul_le_mul_of_nonneg_left hsum hS₀
  linarith

end Closed
end

end Aperanton.TheLinearFormOfACoarseFieldOnAClusterIsTheSecondDerivativeAtItsLift4D
