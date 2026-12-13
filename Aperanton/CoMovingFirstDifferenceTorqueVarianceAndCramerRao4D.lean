/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WilsonActionUnderTheCoMovingMoveAtCentralTurns4D
import Aperanton.IntegratedSliceSofteningByOneLinkFlowCramerRao4D

/-!
# The second difference of the integrated slice along a lift, with the variance kept

## What it binds

Wilson's expectation `ymExpect4D`, the fibre mean `softFibreMean` and the fibre variance
`softFibreVar` under a positive weight, the Haar-preserving moves of the fine field (root 995),
the stapled block kernel `stapledBlockKer`, the transported co-moving move `transMove` (root
1014) with its plaquettes class by class (root 1007), the far loop `farEdgeLoop`, the one-link
Cramér-Rao inequality (root 985), and the character `charPlaq` of a unitary representation.

## What it proves

* `CMV1` (`neg_log_softFibreMean_exp_neg_le_mean_sub_var`). THE CUMULANT WITH THE VARIANCE KEPT.
  For a continuous `D` with `|D| ≤ 1` and a continuous positive weight `κ`:
  `-log E[exp (-D)] ≤ E[D] - Var(D) / 5`, means and variance under the fibre law of `κ`.
  Jensen's inequality is this statement with the variance dropped.
* `CMV2` (`ymExpect4D_eq_mul_softFibreMean_ratio_of_lift`,
  `neg_log_ymExpect4D_sub_le_mean_sub_var_of_lift`). ONE MOVE. For a continuous Haar-preserving
  move `T` and continuous positive weights `κ`, `κ'`: Wilson's mean of `κ'` is Wilson's mean of
  `κ` times the fibre mean under `κ` of the ratio of the two exponents along the move; so, when
  the first difference `D` of the whole exponent along the move is at most `1` in absolute
  value, the first difference of `-log` of the integrated weight is at most `E[D] - Var(D) / 5`.
* `CMV3` (`neg_log_ymExpect4D_secondDifference_le_mean_sub_var_of_lift`). THE SECOND DIFFERENCE
  ALONG ANY TWO MOVES, WITH BOTH VARIANCES: at most the fibre mean of the second difference of
  the exponent (the right side of root 998) MINUS one fifth of the two fibre variances of its
  first differences.
* `CMV4` (`transFirstDiff`, `continuous_transFirstDiff`,
  `stapled_integratedSlice_secondDifference_le_mean_sub_var_of_transMove`). ON THE LATTICE: the
  second difference of the integrated slice along a coarse field `W`, the fine field moved by
  the transported move, is at most the fibre mean at `V` of the two first differences
  `transFirstDiff` minus one fifth of their fibre variances.
* `CMV5` (`softFibreMean_flowDerivSq_sq_le_var_mul_generatorSq`,
  `softFibreVar_ge_flowDeriv_sq_div_scoreSq`, `softFibreVar_transFirstDiff_ge_of_flowData`). THE
  FLOOR OF THE VARIANCE. THE GRADIENT FLOOR: FROM the flow data of one fine link to the second
  order, `E[(∂p)²]² ≤ Var(p) · E[(∂²p + S ∂p)²]`, with `∂` the derivative along the link's flow
  and `S` the score of the fibre law; its left side is the square of a MEAN SQUARE. The floor of
  root 985: `E[∂p]² / E[S²] ≤ Var(p)`; the same for `transFirstDiff`.
* `CMV6` (`frobNorm_rho_commutatorWord_sub_one`, `abs_charPlaq_conj_commutatorWord_mul_sub_le`,
  `abs_charPlaq_transMove_firstDifference_exitFst`,
  `abs_charPlaq_transMove_firstDifference_exitSnd`,
  `plaquetteHolonomy4D_transMove_exitFst_of_commute`,
  `plaquetteHolonomy4D_transMove_exitSnd_of_commute`). THE SIDE-WALL PLAQUETTES. The first
  difference of a fine plaquette with one exit direction under the transported move is at most
  `‖1‖` times the Frobenius norm of THE MATRIX COMMUTATOR of the coarse turn with the loop of
  the far cell, `ρ(w) ρ(g) - ρ(g) ρ(w)`; where the turn commutes with the loop the plaquette is
  unchanged.

## How it meets the other roots

Root 995 holds the second derivative of the integrated slice along a lift as the fibre mean of
the second derivative of the exponent minus the fibre variance of its first derivative, FROM
derivative data. Roots 998, 1007 and 1014 to 1017 are second-difference inequalities by Jensen:
the variance is not in them. `CMV3` and `CMV4` are those inequalities with the variance kept, at
finite turns and with no derivative: for small turns the first differences are the turn times
the first derivative, the bound `|D| ≤ 1` holds, and the right side tends to the mean second
derivative minus the variance of the first, root 995's value, as the constant `1 / 5` is
replaced by the `1 / 2` of the expansion. The reading of 2026-12-10 (the operator's paste, its
Seam 1) names this variance as the place of the softening of the non-abelian fine field: at the
plaquettes with one exit direction the first difference is the commutator of the coarse turn
with a loop of the far cell (`CMV6`), which is `0` in a commutative group. `CMV5` is its lower
bound by a test flow of one fine link. The count read from root 961 stays seven.

## Its strength

`CMV1` to `CMV4` and `CMV6` take no named hypothesis; `CMV3` and `CMV4` take the bound `1` of the
two first differences, which holds for turns close to the unit. `CMV5` takes the flow data of
root 985 (to the second order in the gradient floor). The floor of root 985 reads the MEAN of a
derivative, and at a coarse field fixed by the conjugations a flow of constant direction has
mean derivative `0`; the gradient floor reads the mean of its SQUARE, which is positive as soon
as the first difference depends on the link. No statement here gives the number: the value of
`E[(∂p)²]² / E[(∂²p + S ∂p)²]` for `p = transFirstDiff` on a link of a far cell, at each
coupling of a compact band, is the quantity that the two-wall argument asks.

## The domain of the theorems

Every compact second countable Hausdorff group with its Haar probability; every doubled
four-dimensional torus; every continuous positive weight and every continuous Haar-preserving
move in `CMV1` to `CMV3`; the character of a continuous unitary representation, every coupling,
every sharpness and every coarse fields in `CMV4`, `CMV5`; every group with a unitary
representation in `CMV6`.
-/

set_option autoImplicit false

namespace Aperanton.CoMovingFirstDifferenceTorqueVarianceAndCramerRao4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.IntegratedSliceStiffnessAtMostTheKernelContact4D
open Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D
open Aperanton.IntegratedSliceSofteningByOneLinkFlowCramerRao4D
open Aperanton.SU2HaarLieIBPCasimirAndWittenStein4D
open Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D
open Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D
open Aperanton.KernelBracketAlongAnyPairOfMovesAndUnitaryWordCalculus4D
open Aperanton.WilsonActionUnderTheCoMovingMoveAtCentralTurns4D

noncomputable section

/-! ## Section 0. The fibre mean is linear -/

section Linear

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

private lemma softFibreMean_const' {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) {κ : (Link4D N → G) → ℝ} (hκ : Continuous κ)
    (hκpos : ∀ U, 0 < κ U) (c : ℝ) :
    softFibreMean G s β κ (fun _ ↦ c) = c := by
  have hD : 0 < ymExpect4D G s β N κ := ymExpect4D_pos_of_pos hs β hκ hκpos
  unfold softFibreMean
  have h1 : (fun U : Link4D N → G ↦ κ U * c) = fun U ↦ c * κ U := funext fun _ ↦ mul_comm _ _
  rw [h1, WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N c κ,
    mul_div_cancel_right₀ c hD.ne']

private lemma softFibreMean_add' {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) {κ F₁ F₂ : (Link4D N → G) → ℝ} (hκ : Continuous κ)
    (h₁ : Continuous F₁) (h₂ : Continuous F₂) :
    softFibreMean G s β κ (fun U ↦ F₁ U + F₂ U) =
      softFibreMean G s β κ F₁ + softFibreMean G s β κ F₂ := by
  unfold softFibreMean
  have h1 : (fun U : Link4D N → G ↦ κ U * (F₁ U + F₂ U)) =
      fun U ↦ (κ * F₁) U + (κ * F₂) U := funext fun _ ↦ mul_add _ _ _
  rw [h1, WilsonTimeSymmetries4D.ymExpect4D_add G hs β N (hκ.mul h₁) (hκ.mul h₂), add_div]
  rfl

private lemma softFibreMean_const_mul' {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (β : ℝ) (κ F : (Link4D N → G) → ℝ) (c : ℝ) :
    softFibreMean G s β κ (fun U ↦ c * F U) = c * softFibreMean G s β κ F := by
  unfold softFibreMean
  have h1 : (fun U : Link4D N → G ↦ κ U * (c * F U)) = fun U ↦ c * (κ U * F U) :=
    funext fun _ ↦ by ring
  rw [h1, WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N c (fun U ↦ κ U * F U),
    mul_div_assoc]

/-! ## Section 1 (`CMV1`). The cumulant with the variance kept -/

/-- **`CMV1` (`neg_log_softFibreMean_exp_neg_le_mean_sub_var`).** THE CUMULANT WITH THE VARIANCE
    KEPT: for a continuous `D` bounded by `1` in absolute value, under the fibre law of a
    continuous positive weight, `-log E[exp (-D)] ≤ E[D] - Var(D) / 5`. -/
theorem neg_log_softFibreMean_exp_neg_le_mean_sub_var
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {κ D : (Link4D N → G) → ℝ} (hκ : Continuous κ) (hκpos : ∀ U, 0 < κ U)
    (hD : Continuous D) (hD1 : ∀ U, |D U| ≤ 1) :
    -Real.log (softFibreMean G s β κ (fun U ↦ Real.exp (-D U))) ≤
      softFibreMean G s β κ D - softFibreVar G s β κ D / 5 := by
  set m : ℝ := softFibreMean G s β κ D with hm
  set A : ℝ := softFibreMean G s β κ (fun U ↦ Real.exp (-D U)) with hA
  have hD2c : Continuous fun U : Link4D N → G ↦ D U ^ 2 := hD.pow 2
  set q : ℝ := softFibreMean G s β κ (fun U ↦ D U ^ 2) with hq
  have hm1 : |m| ≤ 1 := abs_softFibreMean_le hs β hκ hκpos hD hD1
  have hq1 : |q| ≤ 1 := abs_softFibreMean_le hs β hκ hκpos hD2c fun U ↦ by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hD1 U)
  have hvar : softFibreVar G s β κ D = q - m ^ 2 := rfl
  have hvar_nn : 0 ≤ q - m ^ 2 := by
    have h := softFibreVar_nonneg hs β hκ hκpos hD
    rw [hvar] at h
    exact h
  have hexpc : Continuous fun U : Link4D N → G ↦ Real.exp (-D U) :=
    Real.continuous_exp.comp hD.neg
  have hQc : Continuous fun U : Link4D N → G ↦
      (1 + m / 2) ^ 2 + (-(1 + m / 2) * D U + 1 / 4 * D U ^ 2) :=
    continuous_const.add ((continuous_const.mul hD).add (continuous_const.mul hD2c))
  have hRc : Continuous fun U : Link4D N → G ↦ Real.exp m * Real.exp (-D U) :=
    continuous_const.mul hexpc
  have hpt : ∀ U : Link4D N → G,
      (1 + m / 2) ^ 2 + (-(1 + m / 2) * D U + 1 / 4 * D U ^ 2) ≤
        Real.exp m * Real.exp (-D U) := fun U ↦ by
    have hx : D U - m ≤ 2 := by
      have h1 := (abs_le.mp (hD1 U)).2
      have h2 := (abs_le.mp hm1).1
      linarith
    have hnn : 0 ≤ 1 - (D U - m) / 2 := by linarith
    have hle : 1 - (D U - m) / 2 ≤ Real.exp (-((D U - m) / 2)) := by
      have h := Real.add_one_le_exp (-((D U - m) / 2))
      linarith
    have hsq : (1 - (D U - m) / 2) ^ 2 ≤ Real.exp (-((D U - m) / 2)) ^ 2 :=
      pow_le_pow_left₀ hnn hle 2
    have hexp : Real.exp (-((D U - m) / 2)) ^ 2 = Real.exp m * Real.exp (-D U) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hpoly : (1 + m / 2) ^ 2 + (-(1 + m / 2) * D U + 1 / 4 * D U ^ 2) =
        (1 - (D U - m) / 2) ^ 2 := by ring
    rw [hpoly, ← hexp]
    exact hsq
  have hmean := softFibreMean_mono' G hs β hκ hκpos hQc hRc hpt
  have e0 : softFibreMean G s β κ (fun _ : Link4D N → G ↦ (1 + m / 2) ^ 2) =
      (1 + m / 2) ^ 2 := softFibreMean_const' hs β hκ hκpos _
  have e1 : softFibreMean G s β κ
        (fun U ↦ (1 + m / 2) ^ 2 + (-(1 + m / 2) * D U + 1 / 4 * D U ^ 2)) =
      softFibreMean G s β κ (fun _ : Link4D N → G ↦ (1 + m / 2) ^ 2) +
        softFibreMean G s β κ (fun U ↦ -(1 + m / 2) * D U + 1 / 4 * D U ^ 2) :=
    softFibreMean_add' hs β hκ (F₁ := fun _ ↦ (1 + m / 2) ^ 2)
      (F₂ := fun U ↦ -(1 + m / 2) * D U + 1 / 4 * D U ^ 2) continuous_const
      ((continuous_const.mul hD).add (continuous_const.mul hD2c))
  have e2 : softFibreMean G s β κ (fun U ↦ -(1 + m / 2) * D U + 1 / 4 * D U ^ 2) =
      softFibreMean G s β κ (fun U ↦ -(1 + m / 2) * D U) +
        softFibreMean G s β κ (fun U ↦ 1 / 4 * D U ^ 2) :=
    softFibreMean_add' hs β hκ (F₁ := fun U ↦ -(1 + m / 2) * D U)
      (F₂ := fun U ↦ 1 / 4 * D U ^ 2) (continuous_const.mul hD) (continuous_const.mul hD2c)
  have e3 : softFibreMean G s β κ (fun U ↦ -(1 + m / 2) * D U) = -(1 + m / 2) * m :=
    softFibreMean_const_mul' β κ D (-(1 + m / 2))
  have e4 : softFibreMean G s β κ (fun U ↦ 1 / 4 * D U ^ 2) = 1 / 4 * q :=
    softFibreMean_const_mul' β κ (fun U ↦ D U ^ 2) (1 / 4)
  have e5 : softFibreMean G s β κ (fun U ↦ Real.exp m * Real.exp (-D U)) = Real.exp m * A :=
    softFibreMean_const_mul' β κ (fun U ↦ Real.exp (-D U)) (Real.exp m)
  rw [e1, e2, e3, e4, e0, e5] at hmean
  set y : ℝ := (q - m ^ 2) / 4 with hy
  have hmean' : 1 + y ≤ Real.exp m * A := by
    have hrw : (1 + m / 2) ^ 2 + (-(1 + m / 2) * m + 1 / 4 * q) = 1 + y := by
      rw [hy]
      ring
    rw [hrw] at hmean
    exact hmean
  have hy0 : 0 ≤ y := div_nonneg hvar_nn (by norm_num)
  have hy4 : y ≤ 1 / 4 := by
    have hq_le : q ≤ 1 := (abs_le.mp hq1).2
    have hsq := sq_nonneg m
    rw [hy]
    linarith
  have h1y : 0 < 1 + y := by linarith
  have hA_pos : 0 < A := by
    by_contra hA0
    have h := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos m).le (not_lt.mp hA0)
    linarith
  have hlog1 : Real.log (1 + y) ≤ m + Real.log A := by
    have h := Real.log_le_log h1y hmean'
    rw [Real.log_mul (Real.exp_pos m).ne' hA_pos.ne', Real.log_exp] at h
    exact h
  have hlog2 : 4 / 5 * y ≤ Real.log (1 + y) := by
    have h := Real.one_sub_inv_le_log_of_pos h1y
    have hz : (1 + y)⁻¹ * (1 + y) = 1 := inv_mul_cancel₀ h1y.ne'
    have hz_le : (1 + y)⁻¹ ≤ 1 - 4 / 5 * y := by
      refine le_of_mul_le_mul_right ?_ h1y
      rw [hz]
      nlinarith [mul_nonneg hy0 (by linarith : (0 : ℝ) ≤ 1 - 4 * y)]
    linarith
  have hfifth : softFibreVar G s β κ D / 5 = 4 / 5 * y := by
    rw [hvar, hy]
    ring
  rw [hfifth]
  linarith

/-! ## Section 2 (`CMV2`). One move: the ratio of the integrated weights -/

/-- **`CMV2` (`ymExpect4D_eq_mul_softFibreMean_ratio_of_lift`).** Wilson's mean of a weight `κ'`
    is Wilson's mean of `κ` times the fibre mean under `κ` of the ratio of the two exponents
    along a continuous Haar-preserving move. -/
theorem ymExpect4D_eq_mul_softFibreMean_ratio_of_lift
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {κ κ' : (Link4D N → G) → ℝ} (hκ : Continuous κ) (hκ' : Continuous κ')
    (hκpos : ∀ U, 0 < κ U)
    {T : (Link4D N → G) → (Link4D N → G)}
    (hT : MeasurePreserving T (linkHaar4D G N) (linkHaar4D G N)) :
    ymExpect4D G s β N κ' =
      ymExpect4D G s β N κ * softFibreMean G s β κ (fun U ↦
        wilsonBoltzmann4D s β (T U) * κ' (T U) / (wilsonBoltzmann4D s β U * κ U)) := by
  have hD : 0 < ymExpect4D G s β N κ := ymExpect4D_pos_of_pos hs β hκ hκpos
  have h2 : ymExpect4D G s β N (fun U ↦ κ U *
      (wilsonBoltzmann4D s β (T U) * κ' (T U) / (wilsonBoltzmann4D s β U * κ U))) =
      ymExpect4D G s β N κ' := by
    unfold ymExpect4D
    congr 1
    have hpt : (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * (κ U *
        (wilsonBoltzmann4D s β (T U) * κ' (T U) / (wilsonBoltzmann4D s β U * κ U)))) =
        fun U ↦ wilsonBoltzmann4D s β (T U) * κ' (T U) := by
      funext U
      have hwk : wilsonBoltzmann4D s β U * κ U ≠ 0 :=
        mul_ne_zero (wilsonBoltzmann4D_pos s β U).ne' (hκpos U).ne'
      rw [← mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hwk]
    rw [hpt]
    exact integral_comp_of_measurePreserving hT
      (F := fun V ↦ wilsonBoltzmann4D s β V * κ' V)
      ((continuous_wilsonBoltzmann4D G hs β).mul hκ')
  unfold softFibreMean
  rw [h2, ← mul_div_assoc, mul_div_cancel_left₀ _ hD.ne']

/-- **`CMV2` (`neg_log_ymExpect4D_sub_le_mean_sub_var_of_lift`).** ONE MOVE, WITH THE VARIANCE:
    when the first difference of the whole exponent along a continuous Haar-preserving move is
    at most `1` in absolute value, the first difference of `-log` of the integrated weight is
    at most its fibre mean minus one fifth of its fibre variance. -/
theorem neg_log_ymExpect4D_sub_le_mean_sub_var_of_lift
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {κ κ' : (Link4D N → G) → ℝ} (hκ : Continuous κ) (hκ' : Continuous κ')
    (hκpos : ∀ U, 0 < κ U) (hκ'pos : ∀ U, 0 < κ' U)
    {T : (Link4D N → G) → (Link4D N → G)} (hTc : Continuous T)
    (hT : MeasurePreserving T (linkHaar4D G N) (linkHaar4D G N))
    (hD1 : ∀ U, |Real.log (wilsonBoltzmann4D s β U * κ U) -
      Real.log (wilsonBoltzmann4D s β (T U) * κ' (T U))| ≤ 1) :
    -Real.log (ymExpect4D G s β N κ') - -Real.log (ymExpect4D G s β N κ) ≤
      softFibreMean G s β κ (fun U ↦ Real.log (wilsonBoltzmann4D s β U * κ U) -
          Real.log (wilsonBoltzmann4D s β (T U) * κ' (T U))) -
        softFibreVar G s β κ (fun U ↦ Real.log (wilsonBoltzmann4D s β U * κ U) -
          Real.log (wilsonBoltzmann4D s β (T U) * κ' (T U))) / 5 := by
  have hwκ_pos : ∀ U : Link4D N → G, 0 < wilsonBoltzmann4D s β U * κ U := fun U ↦
    mul_pos (wilsonBoltzmann4D_pos s β U) (hκpos U)
  have hwκ'_pos : ∀ U : Link4D N → G, 0 < wilsonBoltzmann4D s β U * κ' U := fun U ↦
    mul_pos (wilsonBoltzmann4D_pos s β U) (hκ'pos U)
  have hcΦ : Continuous fun U : Link4D N → G ↦ Real.log (wilsonBoltzmann4D s β U * κ U) :=
    ((continuous_wilsonBoltzmann4D G hs β).mul hκ).log fun U ↦ (hwκ_pos U).ne'
  have hcΦ' : Continuous fun U : Link4D N → G ↦ Real.log (wilsonBoltzmann4D s β U * κ' U) :=
    ((continuous_wilsonBoltzmann4D G hs β).mul hκ').log fun U ↦ (hwκ'_pos U).ne'
  set D : (Link4D N → G) → ℝ := fun U ↦ Real.log (wilsonBoltzmann4D s β U * κ U) -
    Real.log (wilsonBoltzmann4D s β (T U) * κ' (T U)) with hDdef
  have hDc : Continuous D := hcΦ.sub (hcΦ'.comp hTc)
  have hfun : (fun U : Link4D N → G ↦
      wilsonBoltzmann4D s β (T U) * κ' (T U) / (wilsonBoltzmann4D s β U * κ U)) =
      fun U ↦ Real.exp (-D U) := by
    funext U
    rw [hDdef]
    dsimp only
    rw [neg_sub, Real.exp_sub, Real.exp_log (hwκ'_pos (T U)), Real.exp_log (hwκ_pos U)]
  have hid := ymExpect4D_eq_mul_softFibreMean_ratio_of_lift hs β hκ hκ' hκpos hT
  rw [hfun] at hid
  have hZ : 0 < ymExpect4D G s β N κ := ymExpect4D_pos_of_pos hs β hκ hκpos
  have hZ' : 0 < ymExpect4D G s β N κ' := ymExpect4D_pos_of_pos hs β hκ' hκ'pos
  have hA_pos : 0 < softFibreMean G s β κ (fun U ↦ Real.exp (-D U)) := by
    by_contra h0
    have h := mul_nonpos_of_nonneg_of_nonpos hZ.le (not_lt.mp h0)
    rw [← hid] at h
    linarith
  have hlog : Real.log (ymExpect4D G s β N κ') =
      Real.log (ymExpect4D G s β N κ) +
        Real.log (softFibreMean G s β κ (fun U ↦ Real.exp (-D U))) :=
    (congrArg Real.log hid).trans (Real.log_mul hZ.ne' hA_pos.ne')
  have hcum := neg_log_softFibreMean_exp_neg_le_mean_sub_var hs β hκ hκpos hDc hD1
  linarith

/-! ## Section 3 (`CMV3`). The second difference along any two moves, with both variances -/

/-- **`CMV3` (`neg_log_ymExpect4D_secondDifference_le_mean_sub_var_of_lift`).** THE SECOND
    DIFFERENCE OF THE INTEGRATED WEIGHT ALONG ANY TWO HAAR-PRESERVING MOVES, WITH THE VARIANCES
    KEPT: at most the fibre means of the two first differences of the whole exponent (their sum
    is the mean second difference of root 998) minus one fifth of their fibre variances, when
    the two first differences are at most `1` in absolute value. -/
theorem neg_log_ymExpect4D_secondDifference_le_mean_sub_var_of_lift
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {κp κm κ : (Link4D N → G) → ℝ} (hκp : Continuous κp) (hκm : Continuous κm)
    (hκ : Continuous κ) (hκppos : ∀ U, 0 < κp U) (hκmpos : ∀ U, 0 < κm U)
    (hκpos : ∀ U, 0 < κ U)
    {Tp Tm : (Link4D N → G) → (Link4D N → G)} (hTpc : Continuous Tp) (hTmc : Continuous Tm)
    (hTp : MeasurePreserving Tp (linkHaar4D G N) (linkHaar4D G N))
    (hTm : MeasurePreserving Tm (linkHaar4D G N) (linkHaar4D G N))
    (hp1 : ∀ U, |Real.log (wilsonBoltzmann4D s β U * κ U) -
      Real.log (wilsonBoltzmann4D s β (Tp U) * κp (Tp U))| ≤ 1)
    (hm1 : ∀ U, |Real.log (wilsonBoltzmann4D s β U * κ U) -
      Real.log (wilsonBoltzmann4D s β (Tm U) * κm (Tm U))| ≤ 1) :
    -Real.log (ymExpect4D G s β N κp) + -Real.log (ymExpect4D G s β N κm) -
        2 * -Real.log (ymExpect4D G s β N κ) ≤
      softFibreMean G s β κ (fun U ↦ Real.log (wilsonBoltzmann4D s β U * κ U) -
          Real.log (wilsonBoltzmann4D s β (Tp U) * κp (Tp U))) +
        softFibreMean G s β κ (fun U ↦ Real.log (wilsonBoltzmann4D s β U * κ U) -
          Real.log (wilsonBoltzmann4D s β (Tm U) * κm (Tm U))) -
        (softFibreVar G s β κ (fun U ↦ Real.log (wilsonBoltzmann4D s β U * κ U) -
            Real.log (wilsonBoltzmann4D s β (Tp U) * κp (Tp U))) +
          softFibreVar G s β κ (fun U ↦ Real.log (wilsonBoltzmann4D s β U * κ U) -
            Real.log (wilsonBoltzmann4D s β (Tm U) * κm (Tm U)))) / 5 := by
  have h1 := neg_log_ymExpect4D_sub_le_mean_sub_var_of_lift hs β hκ hκp hκpos hκppos hTpc hTp
    hp1
  have h2 := neg_log_ymExpect4D_sub_le_mean_sub_var_of_lift hs β hκ hκm hκpos hκmpos hTmc hTm
    hm1
  linarith

/-! ## Section 3b (`CMV5`). The gradient floor of the fibre variance along one fine link -/

/-- **`CMV5` (`softFibreMean_flowDerivSq_sq_le_var_mul_generatorSq`).** THE GRADIENT FLOOR OF THE
    FIBRE VARIANCE: FROM the flow data of one fine link to the second order, the square of the
    fibre mean of the SQUARED derivative of `p` along the flow is at most the fibre variance of
    `p` times the fibre mean of the square of `∂²p + S ∂p` (the generator of the one-link
    dynamics applied to `p`). The left side is the square of a mean square: no symmetry of the
    fibre law makes it vanish. -/
theorem softFibreMean_flowDerivSq_sq_le_var_mul_generatorSq
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (e : Link4D N) (γ : ℝ → G) (hγ : Continuous γ)
    (hγ0 : γ 0 = 1) {κ p S : (Link4D N → G) → ℝ} (hκ : Continuous κ)
    (hκpos : ∀ U, 0 < κ U) (hp : Continuous p) (hS : Continuous S)
    (dw dp d2p : ℝ → (Link4D N → G) → ℝ)
    (hdw_c : Continuous (Function.uncurry dw)) (hdp_c : Continuous (Function.uncurry dp))
    (hd2p_c : Continuous (Function.uncurry d2p))
    (hdw : ∀ (σ : ℝ) (U : Link4D N → G), HasDerivAt
      (fun τ ↦ wilsonBoltzmann4D s β (linkRightMul e (γ τ) U) * κ (linkRightMul e (γ τ) U))
      (dw σ U) σ)
    (hdp : ∀ (σ : ℝ) (U : Link4D N → G),
      HasDerivAt (fun τ ↦ p (linkRightMul e (γ τ) U)) (dp σ U) σ)
    (hd2p : ∀ (σ : ℝ) (U : Link4D N → G),
      HasDerivAt (fun τ ↦ dp 0 (linkRightMul e (γ τ) U)) (d2p σ U) σ)
    (hscore : ∀ U, dw 0 U = wilsonBoltzmann4D s β U * κ U * S U) :
    softFibreMean G s β κ (fun U ↦ dp 0 U ^ 2) ^ 2 ≤
      softFibreVar G s β κ p *
        softFibreMean G s β κ (fun U ↦ (d2p 0 U + dp 0 U * S U) ^ 2) := by
  set m : ℝ := softFibreMean G s β κ p with hm
  have hp1c : Continuous fun U : Link4D N → G ↦ dp 0 U :=
    hdp_c.comp (continuous_const.prodMk continuous_id)
  have hd2c : Continuous fun U : Link4D N → G ↦ d2p 0 U :=
    hd2p_c.comp (continuous_const.prodMk continuous_id)
  have hpm : Continuous fun U : Link4D N → G ↦ p U - m := hp.sub continuous_const
  have hmove : Continuous fun q : ℝ × (Link4D N → G) ↦ linkRightMul e (γ q.1) q.2 :=
    (continuous_linkRightMul_joint G e).comp ((hγ.comp continuous_fst).prodMk continuous_snd)
  have hdf_c : Continuous fun q : ℝ × (Link4D N → G) ↦
      dp q.1 q.2 * dp 0 (linkRightMul e (γ q.1) q.2) +
        (p (linkRightMul e (γ q.1) q.2) - m) * d2p q.1 q.2 :=
    (hdp_c.mul (hp1c.comp hmove)).add (((hp.comp hmove).sub continuous_const).mul hd2p_c)
  have hdf_d : ∀ (σ : ℝ) (U : Link4D N → G), HasDerivAt
      (fun τ ↦ (p (linkRightMul e (γ τ) U) - m) * dp 0 (linkRightMul e (γ τ) U))
      (dp σ U * dp 0 (linkRightMul e (γ σ) U) +
        (p (linkRightMul e (γ σ) U) - m) * d2p σ U) σ := fun σ U ↦
    ((hdp σ U).sub_const m).mul (hd2p σ U)
  have hf_c : Continuous fun U : Link4D N → G ↦ (p U - m) * dp 0 U := hpm.mul hp1c
  have hibp : softFibreMean G s β κ (fun U ↦
        dp 0 U * dp 0 (linkRightMul e (γ 0) U) + (p (linkRightMul e (γ 0) U) - m) * d2p 0 U) =
      softFibreMean G s β κ (fun U ↦ (p U - m) * dp 0 U * -S U) :=
    softFibreMean_flowDeriv_eq hs β e γ hγ hγ0 (f := fun U ↦ (p U - m) * dp 0 U) (S := S)
      hκ hf_c dw
      (fun σ U ↦ dp σ U * dp 0 (linkRightMul e (γ σ) U) +
        (p (linkRightMul e (γ σ) U) - m) * d2p σ U)
      hdw_c hdf_c hdw hdf_d hscore
  have hdf0 : (fun U : Link4D N → G ↦
      dp 0 U * dp 0 (linkRightMul e (γ 0) U) + (p (linkRightMul e (γ 0) U) - m) * d2p 0 U) =
      fun U ↦ dp 0 U ^ 2 + (p U - m) * d2p 0 U := by
    funext U
    rw [hγ0, linkRightMul_one]
    ring
  rw [hdf0] at hibp
  have hA_c : Continuous fun U : Link4D N → G ↦ dp 0 U ^ 2 := hp1c.pow 2
  have hB_c : Continuous fun U : Link4D N → G ↦ (p U - m) * d2p 0 U := hpm.mul hd2c
  have hC_c : Continuous fun U : Link4D N → G ↦ (p U - m) * dp 0 U * -S U :=
    (hpm.mul hp1c).mul hS.neg
  have hH_c : Continuous fun U : Link4D N → G ↦ -(d2p 0 U + dp 0 U * S U) :=
    (hd2c.add (hp1c.mul hS)).neg
  have e1 : softFibreMean G s β κ (fun U ↦ dp 0 U ^ 2 + (p U - m) * d2p 0 U) =
      softFibreMean G s β κ (fun U ↦ dp 0 U ^ 2) +
        softFibreMean G s β κ (fun U ↦ (p U - m) * d2p 0 U) :=
    softFibreMean_add' hs β hκ (F₁ := fun U ↦ dp 0 U ^ 2)
      (F₂ := fun U ↦ (p U - m) * d2p 0 U) hA_c hB_c
  have hsplit : (fun U : Link4D N → G ↦ (p U - m) * -(d2p 0 U + dp 0 U * S U)) =
      fun U ↦ -1 * ((p U - m) * d2p 0 U) + (p U - m) * dp 0 U * -S U := by
    funext U
    ring
  have e3 : softFibreMean G s β κ
        (fun U ↦ -1 * ((p U - m) * d2p 0 U) + (p U - m) * dp 0 U * -S U) =
      softFibreMean G s β κ (fun U ↦ -1 * ((p U - m) * d2p 0 U)) +
        softFibreMean G s β κ (fun U ↦ (p U - m) * dp 0 U * -S U) :=
    softFibreMean_add' hs β hκ (F₁ := fun U ↦ -1 * ((p U - m) * d2p 0 U))
      (F₂ := fun U ↦ (p U - m) * dp 0 U * -S U) (continuous_const.mul hB_c) hC_c
  have e4 : softFibreMean G s β κ (fun U ↦ -1 * ((p U - m) * d2p 0 U)) =
      -1 * softFibreMean G s β κ (fun U ↦ (p U - m) * d2p 0 U) :=
    softFibreMean_const_mul' β κ (fun U ↦ (p U - m) * d2p 0 U) (-1)
  have e2 : softFibreMean G s β κ (fun U ↦ (p U - m) * -(d2p 0 U + dp 0 U * S U)) =
      softFibreMean G s β κ (fun U ↦ dp 0 U ^ 2) := by
    rw [hsplit, e3, e4, ← hibp, e1]
    ring
  have hcs : softFibreMean G s β κ (fun U ↦ (p U - m) * -(d2p 0 U + dp 0 U * S U)) ^ 2 ≤
      softFibreMean G s β κ (fun U ↦ (p U - m) ^ 2) *
        softFibreMean G s β κ (fun U ↦ (-(d2p 0 U + dp 0 U * S U)) ^ 2) :=
    softFibreMean_cauchy_schwarz hs β hκ hκpos (F := fun U ↦ p U - m)
      (H := fun U ↦ -(d2p 0 U + dp 0 U * S U)) hpm hH_c
  have hneg : (fun U : Link4D N → G ↦ (-(d2p 0 U + dp 0 U * S U)) ^ 2) =
      fun U ↦ (d2p 0 U + dp 0 U * S U) ^ 2 := by
    funext U
    ring
  have hvar : softFibreMean G s β κ (fun U ↦ (p U - m) ^ 2) = softFibreVar G s β κ p := by
    have hsq : (fun U : Link4D N → G ↦ (p U - m) ^ 2) =
        fun U ↦ p U ^ 2 + (-(2 * m) * p U + m ^ 2) := by
      funext U
      ring
    have a1 : softFibreMean G s β κ (fun U ↦ p U ^ 2 + (-(2 * m) * p U + m ^ 2)) =
        softFibreMean G s β κ (fun U ↦ p U ^ 2) +
          softFibreMean G s β κ (fun U ↦ -(2 * m) * p U + m ^ 2) :=
      softFibreMean_add' hs β hκ (F₁ := fun U ↦ p U ^ 2)
        (F₂ := fun U ↦ -(2 * m) * p U + m ^ 2) (hp.pow 2)
        ((continuous_const.mul hp).add continuous_const)
    have a2 : softFibreMean G s β κ (fun U ↦ -(2 * m) * p U + m ^ 2) =
        softFibreMean G s β κ (fun U ↦ -(2 * m) * p U) +
          softFibreMean G s β κ (fun _ : Link4D N → G ↦ m ^ 2) :=
      softFibreMean_add' hs β hκ (F₁ := fun U ↦ -(2 * m) * p U) (F₂ := fun _ ↦ m ^ 2)
        (continuous_const.mul hp) continuous_const
    have a3 : softFibreMean G s β κ (fun U ↦ -(2 * m) * p U) = -(2 * m) * m :=
      softFibreMean_const_mul' β κ p (-(2 * m))
    have a4 : softFibreMean G s β κ (fun _ : Link4D N → G ↦ m ^ 2) = m ^ 2 :=
      softFibreMean_const' hs β hκ hκpos _
    have hv : softFibreVar G s β κ p = softFibreMean G s β κ (fun U ↦ p U ^ 2) - m ^ 2 := rfl
    rw [hsq, a1, a2, a3, a4, hv]
    ring
  rw [e2, hvar, hneg] at hcs
  exact hcs

end Linear

/-! ## Section 4 (`CMV4`). On the lattice: the stapled kernel under the transported move -/

/-- **`CMV4` (`transFirstDiff`).** THE FIRST DIFFERENCE OF THE WHOLE EXPONENT UNDER THE
    TRANSPORTED MOVE: minus the logarithm of Wilson's weight times the stapled kernel, at the
    moved fine field and the turned coarse field `V * W`, minus its value at the fine field and
    the coarse field `V`. For a turn close to the unit it is the turn times the first
    derivative of the exponent along the lift. -/
def transFirstDiff {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ)
    (σ₀ : Equiv.Perm (Fin 4)) (W V : Link4D Nc → G) (U : Link4D Nf → G) : ℝ :=
  Real.log (wilsonBoltzmann4D (charPlaq G R) β U *
      stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V) -
    Real.log (wilsonBoltzmann4D (charPlaq G R) β (transMove hNf σ₀ W U) *
      stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a (transMove hNf σ₀ W U) (V * W))

/-- **`CMV4` (`continuous_transFirstDiff`).** The first difference is continuous in the fine
    field. -/
theorem continuous_transFirstDiff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ)
    (σ₀ : Equiv.Perm (Fin 4)) (W V : Link4D Nc → G) :
    Continuous (transFirstDiff R hNf a β σ₀ W V) := by
  have hs := continuous_charPlaq G R
  have hc : ∀ V' : Link4D Nc → G, Continuous fun U : Link4D Nf → G ↦
      Real.log (wilsonBoltzmann4D (charPlaq G R) β U *
        stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V') := fun V' ↦
    ((continuous_wilsonBoltzmann4D G hs β).mul
      (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V')).log fun U ↦
        (mul_pos (wilsonBoltzmann4D_pos (charPlaq G R) β U)
          (stapledBlockKer_pos G hs a U V')).ne'
  unfold transFirstDiff
  exact (hc V).sub ((hc (V * W)).comp (continuous_transMove hNf σ₀ W))

/-- **`CMV4` (`stapled_integratedSlice_secondDifference_le_mean_sub_var_of_transMove`).** THE
    SECOND DIFFERENCE OF THE INTEGRATED SLICE ALONG A COARSE FIELD `W`, WITH THE VARIANCES OF THE
    FIRST DIFFERENCES KEPT: for the character of a continuous unitary representation, every
    sharpness and every coupling, when the first differences of the whole exponent under the
    transported moves of `W` and of `W⁻¹` are at most `1` in absolute value, it is at most the
    fibre mean at `V` of the two first differences minus one fifth of their fibre variances. -/
theorem stapled_integratedSlice_secondDifference_le_mean_sub_var_of_transMove
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (σ₀ : Equiv.Perm (Fin 4))
    (W V : Link4D Nc → G)
    (hp1 : ∀ U, |transFirstDiff R hNf a β σ₀ W V U| ≤ 1)
    (hm1 : ∀ U, |transFirstDiff R hNf a β σ₀ W⁻¹ V U| ≤ 1) :
    -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (V * W))) +
        -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (V * W⁻¹))) -
        2 * -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)) ≤
      softFibreMean G (charPlaq G R) β
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
          (transFirstDiff R hNf a β σ₀ W V) +
        softFibreMean G (charPlaq G R) β
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
          (transFirstDiff R hNf a β σ₀ W⁻¹ V) -
        (softFibreVar G (charPlaq G R) β
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
            (transFirstDiff R hNf a β σ₀ W V) +
          softFibreVar G (charPlaq G R) β
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
            (transFirstDiff R hNf a β σ₀ W⁻¹ V)) / 5 := by
  have hs := continuous_charPlaq G R
  exact neg_log_ymExpect4D_secondDifference_le_mean_sub_var_of_lift hs β
    (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a (V * W))
    (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a (V * W⁻¹))
    (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V)
    (fun U ↦ stapledBlockKer_pos G hs a U (V * W))
    (fun U ↦ stapledBlockKer_pos G hs a U (V * W⁻¹))
    (fun U ↦ stapledBlockKer_pos G hs a U V)
    (continuous_transMove hNf σ₀ W) (continuous_transMove hNf σ₀ W⁻¹)
    (measurePreserving_transMove_linkHaar4D G hNf σ₀ W)
    (measurePreserving_transMove_linkHaar4D G hNf σ₀ W⁻¹) hp1 hm1

/-! ## Section 5 (`CMV5`). The floor of the variance by a test flow of one fine link -/

/-- **`CMV5` (`softFibreVar_ge_flowDeriv_sq_div_scoreSq`).** THE FLOOR OF THE VARIANCE: FROM the
    flow data of one fine link (root 985), when the mean square of the score is positive, the
    fibre variance of `p` is at least the square of the fibre mean of its derivative along the
    flow over the mean square of the score. -/
theorem softFibreVar_ge_flowDeriv_sq_div_scoreSq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (e : Link4D N) (γ : ℝ → G) (hγ : Continuous γ)
    (hγ0 : γ 0 = 1) {κ p S : (Link4D N → G) → ℝ} (hκ : Continuous κ)
    (hκpos : ∀ U, 0 < κ U) (hp : Continuous p) (hS : Continuous S)
    (dw dp : ℝ → (Link4D N → G) → ℝ)
    (hdw_c : Continuous (Function.uncurry dw)) (hdp_c : Continuous (Function.uncurry dp))
    (hdw : ∀ (σ : ℝ) (U : Link4D N → G), HasDerivAt
      (fun τ ↦ wilsonBoltzmann4D s β (linkRightMul e (γ τ) U) * κ (linkRightMul e (γ τ) U))
      (dw σ U) σ)
    (hdp : ∀ (σ : ℝ) (U : Link4D N → G),
      HasDerivAt (fun τ ↦ p (linkRightMul e (γ τ) U)) (dp σ U) σ)
    (hscore : ∀ U, dw 0 U = wilsonBoltzmann4D s β U * κ U * S U)
    (hSpos : 0 < softFibreMean G s β κ (fun U ↦ S U ^ 2)) :
    softFibreMean G s β κ (dp 0) ^ 2 / softFibreMean G s β κ (fun U ↦ S U ^ 2) ≤
      softFibreVar G s β κ p := by
  rw [div_le_iff₀ hSpos]
  exact softFibreMean_flowDeriv_sq_le_var_mul_scoreSq hs β e γ hγ hγ0 hκ hκpos hp hS dw dp
    hdw_c hdp_c hdw hdp hscore

/-- **`CMV5` (`softFibreVar_transFirstDiff_ge_of_flowData`).** THE FLOOR OF THE VARIANCE OF THE
    FIRST DIFFERENCE UNDER THE TRANSPORTED MOVE: FROM the flow data of one fine link for the
    weight `stapledBlockKer (·, V)` and for `transFirstDiff`, the fibre variance at `V` of the
    first difference is at least the square of the fibre mean of its derivative along the flow
    over the mean square of the score. -/
theorem softFibreVar_transFirstDiff_ge_of_flowData
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (σ₀ : Equiv.Perm (Fin 4))
    (W V : Link4D Nc → G) (e : Link4D Nf) (γ : ℝ → G) (hγ : Continuous γ) (hγ0 : γ 0 = 1)
    {S : (Link4D Nf → G) → ℝ} (hS : Continuous S)
    (dw dp : ℝ → (Link4D Nf → G) → ℝ)
    (hdw_c : Continuous (Function.uncurry dw)) (hdp_c : Continuous (Function.uncurry dp))
    (hdw : ∀ (σ : ℝ) (U : Link4D Nf → G), HasDerivAt
      (fun τ ↦ wilsonBoltzmann4D (charPlaq G R) β (linkRightMul e (γ τ) U) *
        stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a (linkRightMul e (γ τ) U) V)
      (dw σ U) σ)
    (hdp : ∀ (σ : ℝ) (U : Link4D Nf → G), HasDerivAt
      (fun τ ↦ transFirstDiff R hNf a β σ₀ W V (linkRightMul e (γ τ) U)) (dp σ U) σ)
    (hscore : ∀ U, dw 0 U = wilsonBoltzmann4D (charPlaq G R) β U *
      stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V * S U)
    (hSpos : 0 < softFibreMean G (charPlaq G R) β
      (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
      (fun U ↦ S U ^ 2)) :
    softFibreMean G (charPlaq G R) β
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V) (dp 0) ^ 2 /
        softFibreMean G (charPlaq G R) β
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
          (fun U ↦ S U ^ 2) ≤
      softFibreVar G (charPlaq G R) β
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
        (transFirstDiff R hNf a β σ₀ W V) := by
  have hs := continuous_charPlaq G R
  exact softFibreVar_ge_flowDeriv_sq_div_scoreSq hs β e γ hγ hγ0
    (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V)
    (fun U ↦ stapledBlockKer_pos G hs a U V) (continuous_transFirstDiff R hNf a β σ₀ W V) hS
    dw dp hdw_c hdp_c hdw hdp hscore hSpos

/-! ## Section 6 (`CMV6`). The side-wall plaquettes: the commutator of the turn with the loop -/

/-- **`CMV6` (`frobNorm_rho_commutatorWord_sub_one`).** The commutator word `w g w⁻¹ g⁻¹` is at
    the distance of the matrix commutator `ρ(w) ρ(g) - ρ(g) ρ(w)` from the unit. -/
theorem frobNorm_rho_commutatorWord_sub_one {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (w g : G) :
    frobNorm (R.ρ (w * g * w⁻¹ * g⁻¹) - 1) = frobNorm (R.ρ w * R.ρ g - R.ρ g * R.ρ w) := by
  have hid : R.ρ (w * g * w⁻¹ * g⁻¹) - 1 =
      (R.ρ w * R.ρ g - R.ρ g * R.ρ w) * R.ρ (w⁻¹ * g⁻¹) := by
    have h1 : w * g * (w⁻¹ * g⁻¹) = w * g * w⁻¹ * g⁻¹ := by group
    have h2 : g * w * (w⁻¹ * g⁻¹) = 1 := by group
    simp only [Matrix.sub_mul, ← R.ρ_mul]
    rw [h1, h2, R.ρ_one]
  rw [hid]
  exact frobNorm_unitary_mul_right (R.ρ w * R.ρ g - R.ρ g * R.ρ w) (rhoUnitary R (w⁻¹ * g⁻¹))

/-- **`CMV6` (`abs_charPlaq_conj_commutatorWord_mul_sub_le`).** The character of a group element
    times a conjugate of the commutator word of `w` and `g` differs from the character of the
    element by at most `‖1‖` times the Frobenius norm of the matrix commutator. -/
theorem abs_charPlaq_conj_commutatorWord_mul_sub_le {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (A w g p : G) :
    |charPlaq G R (A * (w * g * w⁻¹ * g⁻¹) * A⁻¹ * p) - charPlaq G R p| ≤
      frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
        frobNorm (R.ρ w * R.ρ g - R.ρ g * R.ρ w) := by
  have hρ : R.ρ (A * (w * g * w⁻¹ * g⁻¹) * A⁻¹ * p) - R.ρ p =
      R.ρ A * (R.ρ (w * g * w⁻¹ * g⁻¹) - 1) * R.ρ (A⁻¹ * p) := by
    have h1 : A * (w * g * w⁻¹ * g⁻¹) * (A⁻¹ * p) = A * (w * g * w⁻¹ * g⁻¹) * A⁻¹ * p := by
      group
    have h2 : A * (A⁻¹ * p) = p := by group
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← R.ρ_mul]
    rw [h1, h2]
  have hnorm : frobNorm (R.ρ (A * (w * g * w⁻¹ * g⁻¹) * A⁻¹ * p) - R.ρ p) =
      frobNorm (R.ρ w * R.ρ g - R.ρ g * R.ρ w) := by
    rw [hρ]
    calc frobNorm (R.ρ A * (R.ρ (w * g * w⁻¹ * g⁻¹) - 1) * R.ρ (A⁻¹ * p))
        = frobNorm (R.ρ A * (R.ρ (w * g * w⁻¹ * g⁻¹) - 1)) :=
          frobNorm_unitary_mul_right (R.ρ A * (R.ρ (w * g * w⁻¹ * g⁻¹) - 1))
            (rhoUnitary R (A⁻¹ * p))
      _ = frobNorm (R.ρ (w * g * w⁻¹ * g⁻¹) - 1) :=
          frobNorm_unitary_mul_left (rhoUnitary R A) (R.ρ (w * g * w⁻¹ * g⁻¹) - 1)
      _ = frobNorm (R.ρ w * R.ρ g - R.ρ g * R.ρ w) := frobNorm_rho_commutatorWord_sub_one R w g
  have h := abs_charPlaq_sub_le_frobNorm R (A * (w * g * w⁻¹ * g⁻¹) * A⁻¹ * p) p
  rw [hnorm] at h
  exact h

/-- **`CMV6` (`abs_charPlaq_transMove_firstDifference_exitFst`).** THE FIRST DIFFERENCE OF A
    PLAQUETTE WITH EXIT LINKS IN ITS FIRST DIRECTION ALONE under the transported move, for the
    character of a unitary representation: at most `‖1‖` times the Frobenius norm of the matrix
    commutator of the turn `W (X, a)` with the loop `farEdgeLoop` of the far cell. -/
theorem abs_charPlaq_transMove_firstDifference_exitFst {G : Type*} [Group G]
    [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4))
    (W : Link4D Nc → G) (U : Link4D Nf → G) (X : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (ha : ξ pq.1.1 = true)
    (hb : ξ pq.1.2 = false) :
    |charPlaq G R
          (plaquetteHolonomy4D (transMove hNf σ₀ W U) (blockSite4D (Nf := Nf) X ξ, pq)) -
        charPlaq G R (plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq))| ≤
      frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
        frobNorm (R.ρ (W (X, pq.1.1)) *
            R.ρ (farEdgeLoop σ₀ U (X, pq.1.1) (Function.update ξ pq.1.1 false) pq.1.2) -
          R.ρ (farEdgeLoop σ₀ U (X, pq.1.1) (Function.update ξ pq.1.1 false) pq.1.2) *
            R.ρ (W (X, pq.1.1))) := by
  rw [plaquetteHolonomy4D_transMove_exitFst hNf σ₀ W U X ξ pq ha hb]
  exact abs_charPlaq_conj_commutatorWord_mul_sub_le R _ _ _ _

/-- **`CMV6` (`abs_charPlaq_transMove_firstDifference_exitSnd`).** The same for a plaquette with
    exit links in its second direction alone: at most `‖1‖` times the Frobenius norm of the
    matrix commutator of the turn `W (X, b)` with the inverse of the loop `farEdgeLoop`. -/
theorem abs_charPlaq_transMove_firstDifference_exitSnd {G : Type*} [Group G]
    [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4))
    (W : Link4D Nc → G) (U : Link4D Nf → G) (X : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (ha : ξ pq.1.1 = false)
    (hb : ξ pq.1.2 = true) :
    |charPlaq G R
          (plaquetteHolonomy4D (transMove hNf σ₀ W U) (blockSite4D (Nf := Nf) X ξ, pq)) -
        charPlaq G R (plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq))| ≤
      frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
        frobNorm (R.ρ (W (X, pq.1.2)) *
            R.ρ (farEdgeLoop σ₀ U (X, pq.1.2) (Function.update ξ pq.1.2 false) pq.1.1)⁻¹ -
          R.ρ (farEdgeLoop σ₀ U (X, pq.1.2) (Function.update ξ pq.1.2 false) pq.1.1)⁻¹ *
            R.ρ (W (X, pq.1.2))) := by
  rw [plaquetteHolonomy4D_transMove_exitSnd hNf σ₀ W U X ξ pq ha hb]
  exact abs_charPlaq_conj_commutatorWord_mul_sub_le R _ _ _ _

/-- **`CMV6` (`plaquetteHolonomy4D_transMove_exitFst_of_commute`).** WHERE THE TURN COMMUTES WITH
    THE LOOP OF THE FAR CELL, the plaquette with exit links in its first direction alone is
    unchanged by the transported move. In a commutative group this is every such plaquette. -/
theorem plaquetteHolonomy4D_transMove_exitFst_of_commute {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G) (U : Link4D Nf → G) (X : Site4D Nc)
    (ξ : Fin 4 → Bool) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (ha : ξ pq.1.1 = true)
    (hb : ξ pq.1.2 = false)
    (hcomm : Commute (W (X, pq.1.1))
      (farEdgeLoop σ₀ U (X, pq.1.1) (Function.update ξ pq.1.1 false) pq.1.2)) :
    plaquetteHolonomy4D (transMove hNf σ₀ W U) (blockSite4D (Nf := Nf) X ξ, pq) =
      plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq) := by
  have hc : W (X, pq.1.1) *
      farEdgeLoop σ₀ U (X, pq.1.1) (Function.update ξ pq.1.1 false) pq.1.2 *
      (W (X, pq.1.1))⁻¹ *
      (farEdgeLoop σ₀ U (X, pq.1.1) (Function.update ξ pq.1.1 false) pq.1.2)⁻¹ = 1 := by
    rw [hcomm.eq]
    group
  rw [plaquetteHolonomy4D_transMove_exitFst hNf σ₀ W U X ξ pq ha hb, hc]
  group

/-- **`CMV6` (`plaquetteHolonomy4D_transMove_exitSnd_of_commute`).** The same for a plaquette
    with exit links in its second direction alone. -/
theorem plaquetteHolonomy4D_transMove_exitSnd_of_commute {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G) (U : Link4D Nf → G) (X : Site4D Nc)
    (ξ : Fin 4 → Bool) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (ha : ξ pq.1.1 = false)
    (hb : ξ pq.1.2 = true)
    (hcomm : Commute (W (X, pq.1.2))
      (farEdgeLoop σ₀ U (X, pq.1.2) (Function.update ξ pq.1.2 false) pq.1.1)) :
    plaquetteHolonomy4D (transMove hNf σ₀ W U) (blockSite4D (Nf := Nf) X ξ, pq) =
      plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq) := by
  have hc : W (X, pq.1.2) *
      (farEdgeLoop σ₀ U (X, pq.1.2) (Function.update ξ pq.1.2 false) pq.1.1)⁻¹ *
      (W (X, pq.1.2))⁻¹ *
      ((farEdgeLoop σ₀ U (X, pq.1.2) (Function.update ξ pq.1.2 false) pq.1.1)⁻¹)⁻¹ = 1 := by
    rw [hcomm.inv_right.eq]
    group
  rw [plaquetteHolonomy4D_transMove_exitSnd hNf σ₀ W U X ξ pq ha hb, hc]
  group

end

end Aperanton.CoMovingFirstDifferenceTorqueVarianceAndCramerRao4D
