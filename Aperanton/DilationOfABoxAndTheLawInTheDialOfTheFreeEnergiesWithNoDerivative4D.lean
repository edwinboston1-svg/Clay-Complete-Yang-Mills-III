/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ShareOfARungInTheDialForThreeFamiliesOfPotentialsOnOneBox4D
/-!
# The dilation of a box, and the law in the dial of the free energies with no derivative

Namespace `Aperanton.DilationOfABoxAndTheLawInTheDialOfTheFreeEnergiesWithNoDerivative4D`.

## What it binds

The box integral `boxIterIntegral`, the box `boxSet`, the free energy `boxFreeEnergy` and the
box mean `boxProbExpect` of a box; the second differences `freeSecondDiff` of root 2054 and
`meanSecondDiff3`, `freeSecondDiffFam` of the module on three families of potentials; the
increment bound `abs_increment_sub_mul_le_of_le` of root 2054.

## What it proves

1. `smul_boxSet`, `boxIterIntegral_comp_smul`, `boxFreeEnergy_comp_smul`: THE DILATION OF A
   BOX. For `μ > 0` the box `[-r, r]^D` dilated by `μ` is `[-(μ r), μ r]^D`; the box integral of
   `f (μ x)` over `[-r, r]^D` is `μ^(-D)` times the box integral of `f` over the dilated box;
   and the free energy of the potential `P (μ x)` on `[-r, r]^D` is `D log μ` plus the free
   energy of `P` on the dilated box.
2. `abs_freeSecondDiff_tilt_sub_le`: for three pairs of continuous functions `Q`, `T` on one
   box, if at every `τ` of `[0, 1]` the second difference of the box means of the three `T`
   under the laws `Q + τ T` is within `e` of `s`, the second difference of the free energies of
   `Q + T` less that of `Q` is within `e` of `s`.
3. `abs_freeSecondDiff_dilation_sub_le`: THE LAW IN THE DIAL WITH NO DERIVATIVE. For three
   pairs of continuous potentials `P` (read on the dilated box) and `Q` (read on `[-r, r]^D`),
   with the tilts `T x = P (μ x) - Q x`: under the same hypothesis the second difference of
   the free energies of the `P` on the dilated box less that of the `Q` on `[-r, r]^D` is
   within `e` of `s`. The term `D log μ` is the same at the three potentials and leaves the
   second difference.
4. `meanSecondDiff3_shift`, `abs_freeSecondDiff_dial_dilation_sub_le`: for three continuous
   energies with levels `mm`, `m₀`, `mp` at the dials `κ` and `μ ^ 2 κ`: if at every `τ` of
   `[0, 1]` the second difference of the box means of the centred dilation defects
   `κ (w (μ x) - m) - μ ^ 2 κ (w x - m)` under the laws `μ ^ 2 κ w + τ` (defect) is at most `e`,
   then `freeSecondDiff` at the dial `κ` on the dilated box less `freeSecondDiff` at the dial
   `μ ^ 2 κ` on `[-r, r]^D` is `(κ - μ ^ 2 κ)` times the second difference of the levels up
   to `e`.
5. `meanSecondDiff3_neg`, `abs_freeSecondDiff_sub_gaussian_le`: THE FREE ENERGIES AT A DIAL
   AGAINST THE GAUSSIAN LAWS OF THREE FORMS. For three continuous functions `q` with
   `q (sqrt κ x) = κ q x`: if at every `τ` of `[0, 1]` the second difference of the box means of
   the remainders `κ (w - m - q)` under the laws `κ w - τ κ (w - m - q)` on the box of the radius
   `R / sqrt κ` is at most `e`, then `freeSecondDiff` at the dial `κ` on that box is
   `κ (mp + mm - 2 m₀)` plus the second difference of the free energies of the three forms on
   `[-R, R]^D`, up to `e`.

## Its place

The law in the dial of root 2054 reads the error of the share through the virial identity of
root 1982, which asks the energies to be differentiable at every point. The chart potential
of the block step is continuous, and its Jacobian term is cut off by a maximum. Here no
derivative is taken: a dilation of the box by `μ` carries the law at the dial `κ` onto the law
at the dial `μ ^ 2 κ` up to a tilt, the dilation defect, which vanishes for an energy that is
its level plus a form of the second degree; the count `D log μ` of the coordinates is the same
at the three backgrounds. What is asked is a second difference of box means of the defects
under three laws, the object of roots 2021 and 2048, at continuous functions. It works towards
the premises `hlin` and `hε` of `multiRung_dialShare_product_invSq_bounds` (root 1010) and,
through them, the rung terms of `RungMomentSignProductsUVWindowHyp` (root 1180).

## Domain of the theorems

Every dimension; `μ > 0`; boxes `[-r, r]^D` with `r > 0` (`r ≥ 0` for the box integral), and
any box with `lo < hi` for statement 2; `κ > 0` and `R > 0` for statement 5; continuous
functions.
-/

set_option autoImplicit false

namespace Aperanton.DilationOfABoxAndTheLawInTheDialOfTheFreeEnergiesWithNoDerivative4D

open MeasureTheory Set
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxMeanExpansionWithARemainderFreeOfTheDimension4D
open Aperanton.CovarianceAndBracketUnderTheChartLawOfACleanRingGroup4D
open Aperanton.SecondDifferenceOfABoxMeanInTheCovarianceAndTheBracket4D
open Aperanton.SecondDifferenceOfABoxMeanFromCovariancesWithTheChangesAndTheirSquares4D
open Aperanton.SecondDifferenceOfABoxMeanInAFrameThatMovesWithTheParameter4D
open Aperanton.ExcessEnergyOfABoxLawByTheVirialIdentityInEveryCoordinate4D
open Aperanton.ErrorOfTheShareOfARungInAMovingFrameFromCovariancesOnTheBox4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.ErrorOfTheShareWithChangesOfMeanZeroAndCovariancesOfSumsOfLocalTermsOnABox4D
open Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.DialDerivativeOfTheBoxFreeEnergyAndItsSecondDifferenceOverThreeEnergies4D
open Aperanton.ShareOfARungInTheDialForThreeFamiliesOfPotentialsOnOneBox4D

noncomputable section

open scoped Pointwise

variable {D : ℕ}

/-! ## Section 1. The dilation of a box -/

/-- **The dilated box.** For `μ > 0` the box `[-r, r]^D` dilated by `μ` is the box
    `[-(μ r), μ r]^D`. -/
theorem smul_boxSet (D : ℕ) {μ : ℝ} (hμ : 0 < μ) (r : ℝ) :
    μ • boxSet D (-r) r = boxSet D (-(μ * r)) (μ * r) := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hμ.ne']
  simp only [boxSet, Set.mem_univ_pi, Pi.smul_apply, smul_eq_mul, Set.mem_Icc]
  refine forall_congr' fun i ↦ ?_
  have hi : 0 ≤ μ⁻¹ := (inv_pos.mpr hμ).le
  constructor
  · rintro ⟨h1, h2⟩
    have a1 := mul_le_mul_of_nonneg_left h1 hμ.le
    have a2 := mul_le_mul_of_nonneg_left h2 hμ.le
    rw [mul_inv_cancel_left₀ hμ.ne'] at a1 a2
    rw [mul_neg] at a1
    exact ⟨a1, a2⟩
  · rintro ⟨h1, h2⟩
    have a1 := mul_le_mul_of_nonneg_left h1 hi
    have a2 := mul_le_mul_of_nonneg_left h2 hi
    rw [inv_mul_cancel_left₀ hμ.ne'] at a2
    rw [mul_neg, inv_mul_cancel_left₀ hμ.ne'] at a1
    exact ⟨a1, a2⟩

/-- **The box integral under a dilation.** For `μ > 0`, `r ≥ 0` and a continuous `f`: the box
    integral of `f (μ x)` over `[-r, r]^D` is `(μ ^ D)⁻¹` times the box integral of `f` over
    `[-(μ r), μ r]^D`. -/
theorem boxIterIntegral_comp_smul {μ r : ℝ} (hμ : 0 < μ) (hr : 0 ≤ r)
    {f : (Fin D → ℝ) → ℝ} (hf : Continuous f) :
    boxIterIntegral D (-r) r (fun x ↦ f (μ • x)) =
      (μ ^ D)⁻¹ * boxIterIntegral D (-(μ * r)) (μ * r) f := by
  have h1 : -r ≤ r := by linarith
  have h2 : -(μ * r) ≤ μ * r := by linarith [mul_nonneg hμ.le hr]
  have hc : Continuous fun x : Fin D → ℝ ↦ f (μ • x) := hf.comp (continuous_const_smul μ)
  rw [boxIterIntegral_eq_setIntegral h1 D hc, boxIterIntegral_eq_setIntegral h2 D hf,
    MeasureTheory.Measure.setIntegral_comp_smul_of_pos MeasureTheory.volume f
      (boxSet D (-r) r) hμ,
    smul_boxSet D hμ r, Module.finrank_fin_fun, smul_eq_mul]

/-- **The free energy of a box under a dilated potential.** For `μ > 0`, `r > 0` and a
    continuous `P`: the free energy of `P (μ x)` on `[-r, r]^D` is `D log μ` plus the free
    energy of `P` on `[-(μ r), μ r]^D`. -/
theorem boxFreeEnergy_comp_smul {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) {P : (Fin D → ℝ) → ℝ}
    (hP : Continuous P) :
    boxFreeEnergy D (-r) r (fun x ↦ P (μ • x)) =
      (D : ℝ) * Real.log μ + boxFreeEnergy D (-(μ * r)) (μ * r) P := by
  have hc : Continuous fun y : Fin D → ℝ ↦ Real.exp (-P y) := Real.continuous_exp.comp hP.neg
  have e := boxIterIntegral_comp_smul (D := D) hμ hr.le hc
  have hlt : -(μ * r) < μ * r := by linarith [mul_pos hμ hr]
  have hpos : 0 < boxIterIntegral D (-(μ * r)) (μ * r) (fun y ↦ Real.exp (-P y)) :=
    boxPartition_pos hlt hP
  unfold boxFreeEnergy
  rw [e, Real.log_mul (inv_ne_zero (pow_ne_zero D hμ.ne')) hpos.ne', Real.log_inv,
    Real.log_pow]
  ring

/-! ## Section 2. The second difference of the free energies along a tilt -/

/-- **The second difference of the free energies along a tilt.** For three pairs of
    continuous functions `Q`, `T` on one box: if at every `τ` of `[0, 1]` the second
    difference of the box means of the three `T` under the laws `Q + τ T` is within `e` of
    `s`, then the second difference of the free energies of `Q + T` less that of `Q` is within
    `e` of `s`. -/
theorem abs_freeSecondDiff_tilt_sub_le {lo hi : ℝ} (h : lo < hi)
    {Qm Q₀ Qp Tm T₀ Tp : (Fin D → ℝ) → ℝ} (hQm : Continuous Qm) (hQ₀ : Continuous Q₀)
    (hQp : Continuous Qp) (hTm : Continuous Tm) (hT₀ : Continuous T₀) (hTp : Continuous Tp)
    {s e : ℝ}
    (hε : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      |meanSecondDiff3 D lo hi (fun x ↦ Qm x + τ * Tm x) (fun x ↦ Q₀ x + τ * T₀ x)
        (fun x ↦ Qp x + τ * Tp x) Tm T₀ Tp - s| ≤ e) :
    |(boxFreeEnergy D lo hi (fun x ↦ Qp x + Tp x) +
          boxFreeEnergy D lo hi (fun x ↦ Qm x + Tm x) -
          2 * boxFreeEnergy D lo hi (fun x ↦ Q₀ x + T₀ x)) -
        (boxFreeEnergy D lo hi Qp + boxFreeEnergy D lo hi Qm -
          2 * boxFreeEnergy D lo hi Q₀) - s| ≤ e := by
  have cΦ : ∀ {Q T : (Fin D → ℝ) → ℝ}, Continuous Q → Continuous T →
      Continuous fun p : ℝ × (Fin D → ℝ) ↦ Q p.2 + p.1 * T p.2 := fun hQ hT ↦
    (hQ.comp continuous_snd).add (continuous_fst.mul (hT.comp continuous_snd))
  have cW : ∀ {T : (Fin D → ℝ) → ℝ}, Continuous T →
      Continuous fun p : ℝ × (Fin D → ℝ) ↦ T p.2 := fun hT ↦ hT.comp continuous_snd
  have hd : ∀ (Q T : (Fin D → ℝ) → ℝ) (τ : ℝ) (x : Fin D → ℝ),
      HasDerivAt (fun σ : ℝ ↦ Q x + σ * T x) (T x) τ := fun Q T τ x ↦ by
    simpa using ((hasDerivAt_id τ).mul_const (T x)).const_add (Q x)
  have key := abs_increment_sub_mul_le_of_le
    (F := freeSecondDiffFam D lo hi (fun τ x ↦ Qm x + τ * Tm x) (fun τ x ↦ Q₀ x + τ * T₀ x)
      (fun τ x ↦ Qp x + τ * Tp x))
    (F' := fun τ ↦ meanSecondDiff3 D lo hi (fun x ↦ Qm x + τ * Tm x)
      (fun x ↦ Q₀ x + τ * T₀ x) (fun x ↦ Qp x + τ * Tp x) Tm T₀ Tp)
    (κ₀ := 0) (κ₁ := 1) (s := s) (e := e) zero_le_one
    (fun τ _ ↦ hasDerivAt_freeSecondDiffFam h (Φm := fun τ x ↦ Qm x + τ * Tm x)
      (Wm := fun _ x ↦ Tm x) (Φ₀ := fun τ x ↦ Q₀ x + τ * T₀ x) (W₀ := fun _ x ↦ T₀ x)
      (Φp := fun τ x ↦ Qp x + τ * Tp x) (Wp := fun _ x ↦ Tp x)
      (cΦ hQm hTm) (cW hTm) (hd Qm Tm) (cΦ hQ₀ hT₀) (cW hT₀) (hd Q₀ T₀)
      (cΦ hQp hTp) (cW hTp) (hd Qp Tp) τ) hε
  have e1 : freeSecondDiffFam D lo hi (fun τ x ↦ Qm x + τ * Tm x)
      (fun τ x ↦ Q₀ x + τ * T₀ x) (fun τ x ↦ Qp x + τ * Tp x) 1 =
      boxFreeEnergy D lo hi (fun x ↦ Qp x + Tp x) +
        boxFreeEnergy D lo hi (fun x ↦ Qm x + Tm x) -
        2 * boxFreeEnergy D lo hi (fun x ↦ Q₀ x + T₀ x) := by
    unfold freeSecondDiffFam
    simp only [one_mul]
  have e0 : freeSecondDiffFam D lo hi (fun τ x ↦ Qm x + τ * Tm x)
      (fun τ x ↦ Q₀ x + τ * T₀ x) (fun τ x ↦ Qp x + τ * Tp x) 0 =
      boxFreeEnergy D lo hi Qp + boxFreeEnergy D lo hi Qm - 2 * boxFreeEnergy D lo hi Q₀ := by
    unfold freeSecondDiffFam
    simp only [zero_mul, add_zero]
  rw [e1, e0, sub_zero, mul_one, mul_one] at key
  exact key

/-! ## Section 3. The law in the dial with no derivative -/

/-- **THE LAW IN THE DIAL WITH NO DERIVATIVE.** For `μ > 0`, `r > 0` and three pairs of
    continuous potentials `P` and `Q` with the tilts `T x = P (μ x) - Q x`: if at every `τ` of
    `[0, 1]` the second difference of the box means of the three tilts under the laws
    `Q + τ T` on `[-r, r]^D` is within `e` of `s`, then the second difference of the free
    energies of the `P` on `[-(μ r), μ r]^D` less that of the `Q` on `[-r, r]^D` is within `e`
    of `s`. -/
theorem abs_freeSecondDiff_dilation_sub_le {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r)
    {Pm P₀ Pp Qm Q₀ Qp : (Fin D → ℝ) → ℝ} (hPm : Continuous Pm) (hP₀ : Continuous P₀)
    (hPp : Continuous Pp) (hQm : Continuous Qm) (hQ₀ : Continuous Q₀) (hQp : Continuous Qp)
    {s e : ℝ}
    (hε : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      |meanSecondDiff3 D (-r) r (fun x ↦ Qm x + τ * (Pm (μ • x) - Qm x))
        (fun x ↦ Q₀ x + τ * (P₀ (μ • x) - Q₀ x)) (fun x ↦ Qp x + τ * (Pp (μ • x) - Qp x))
        (fun x ↦ Pm (μ • x) - Qm x) (fun x ↦ P₀ (μ • x) - Q₀ x)
        (fun x ↦ Pp (μ • x) - Qp x) - s| ≤ e) :
    |(boxFreeEnergy D (-(μ * r)) (μ * r) Pp + boxFreeEnergy D (-(μ * r)) (μ * r) Pm -
          2 * boxFreeEnergy D (-(μ * r)) (μ * r) P₀) -
        (boxFreeEnergy D (-r) r Qp + boxFreeEnergy D (-r) r Qm -
          2 * boxFreeEnergy D (-r) r Q₀) - s| ≤ e := by
  have c : ∀ {P Q : (Fin D → ℝ) → ℝ}, Continuous P → Continuous Q →
      Continuous fun x : Fin D → ℝ ↦ P (μ • x) - Q x := fun hP hQ ↦
    (hP.comp (continuous_const_smul μ)).sub hQ
  have key := abs_freeSecondDiff_tilt_sub_le (neg_lt_self hr) hQm hQ₀ hQp (c hPm hQm)
    (c hP₀ hQ₀) (c hPp hQp) hε
  have e : ∀ P Q : (Fin D → ℝ) → ℝ,
      (fun x : Fin D → ℝ ↦ Q x + (P (μ • x) - Q x)) = fun x ↦ P (μ • x) := fun P Q ↦ by
    funext x
    ring
  rw [e Pp Qp, e Pm Qm, e P₀ Q₀, boxFreeEnergy_comp_smul hμ hr hPp,
    boxFreeEnergy_comp_smul hμ hr hPm, boxFreeEnergy_comp_smul hμ hr hP₀] at key
  refine le_of_eq_of_le (congrArg (fun z : ℝ ↦ |z|) ?_) key
  ring

/-- **The second difference of three box means under shifts by constants.** Constants added
    to the three potentials leave it, and constants `am`, `a₀`, `ap` added to the three
    functions add `ap + am - 2 a₀`. -/
theorem meanSecondDiff3_shift {lo hi : ℝ} (h : lo < hi)
    {Qm Q₀ Qp Gm G₀ Gp : (Fin D → ℝ) → ℝ} (hQm : Continuous Qm) (hQ₀ : Continuous Q₀)
    (hQp : Continuous Qp) (hGm : Continuous Gm) (hG₀ : Continuous G₀) (hGp : Continuous Gp)
    (km k₀ kp am a₀ ap : ℝ) :
    meanSecondDiff3 D lo hi (fun x ↦ Qm x + km) (fun x ↦ Q₀ x + k₀) (fun x ↦ Qp x + kp)
        (fun x ↦ Gm x + am) (fun x ↦ G₀ x + a₀) (fun x ↦ Gp x + ap) =
      meanSecondDiff3 D lo hi Qm Q₀ Qp Gm G₀ Gp + (ap + am - 2 * a₀) := by
  have sh : ∀ {Q G : (Fin D → ℝ) → ℝ}, Continuous Q → Continuous G → ∀ k a : ℝ,
      boxProbExpect D lo hi (fun x ↦ Q x + k) (fun x ↦ G x + a) =
        boxProbExpect D lo hi Q G + a := fun {Q G} hQ hG k a ↦ by
    have cG : Continuous fun x : Fin D → ℝ ↦ G x + a := hG.add continuous_const
    rw [boxProbExpect_add_const_potential hQ cG k, boxProbExpect_add hQ hG continuous_const,
      boxProbExpect_const h hQ a]
  unfold meanSecondDiff3
  rw [sh hQp hGp kp ap, sh hQm hGm km am, sh hQ₀ hG₀ k₀ a₀]
  ring

/-- **The law in the dial for three energies, with no derivative.** For `μ > 0`, `r > 0`,
    three continuous energies and levels `mm`, `m₀`, `mp`, at the dials `κ` and `μ ^ 2 κ`: if
    at every `τ` of `[0, 1]` the second difference of the box means of the centred dilation
    defects `κ (w (μ x) - m) - μ ^ 2 κ (w x - m)` under the laws
    `μ ^ 2 κ w + τ (defect)` on `[-r, r]^D` is at most `e`, then `freeSecondDiff` at the dial
    `κ` on `[-(μ r), μ r]^D` less `freeSecondDiff` at the dial `μ ^ 2 κ` on `[-r, r]^D` is
    `(κ - μ ^ 2 κ) (mp + mm - 2 m₀)` up to `e`. -/
theorem abs_freeSecondDiff_dial_dilation_sub_le {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r)
    {wm w₀ wp : (Fin D → ℝ) → ℝ} (hwm : Continuous wm) (hw₀ : Continuous w₀)
    (hwp : Continuous wp) (mm m₀ mp κ : ℝ) {e : ℝ}
    (hε : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      |meanSecondDiff3 D (-r) r
        (fun x ↦ μ ^ 2 * κ * wm x +
          τ * (κ * (wm (μ • x) - mm) - μ ^ 2 * κ * (wm x - mm)))
        (fun x ↦ μ ^ 2 * κ * w₀ x +
          τ * (κ * (w₀ (μ • x) - m₀) - μ ^ 2 * κ * (w₀ x - m₀)))
        (fun x ↦ μ ^ 2 * κ * wp x +
          τ * (κ * (wp (μ • x) - mp) - μ ^ 2 * κ * (wp x - mp)))
        (fun x ↦ κ * (wm (μ • x) - mm) - μ ^ 2 * κ * (wm x - mm))
        (fun x ↦ κ * (w₀ (μ • x) - m₀) - μ ^ 2 * κ * (w₀ x - m₀))
        (fun x ↦ κ * (wp (μ • x) - mp) - μ ^ 2 * κ * (wp x - mp))| ≤ e) :
    |freeSecondDiff D (-(μ * r)) (μ * r) wm w₀ wp κ -
        freeSecondDiff D (-r) r wm w₀ wp (μ ^ 2 * κ) -
        (κ - μ ^ 2 * κ) * (mp + mm - 2 * m₀)| ≤ e := by
  have cP : ∀ {w : (Fin D → ℝ) → ℝ}, Continuous w →
      Continuous fun x : Fin D → ℝ ↦ κ * w x := fun hw ↦ continuous_const.mul hw
  have cQ : ∀ {w : (Fin D → ℝ) → ℝ}, Continuous w →
      Continuous fun x : Fin D → ℝ ↦ μ ^ 2 * κ * w x := fun hw ↦ continuous_const.mul hw
  have cC : ∀ {w : (Fin D → ℝ) → ℝ}, Continuous w → ∀ m : ℝ,
      Continuous fun x : Fin D → ℝ ↦ κ * (w (μ • x) - m) - μ ^ 2 * κ * (w x - m) :=
    fun hw m ↦ (continuous_const.mul ((hw.comp (continuous_const_smul μ)).sub
      continuous_const)).sub (continuous_const.mul (hw.sub continuous_const))
  have cL : ∀ {w : (Fin D → ℝ) → ℝ}, Continuous w → ∀ m τ : ℝ,
      Continuous fun x : Fin D → ℝ ↦ μ ^ 2 * κ * w x +
        τ * (κ * (w (μ • x) - m) - μ ^ 2 * κ * (w x - m)) := fun hw m τ ↦
    (cQ hw).add (continuous_const.mul (cC hw m))
  have key := abs_freeSecondDiff_dilation_sub_le (D := D) hμ hr (cP hwm) (cP hw₀) (cP hwp)
    (cQ hwm) (cQ hw₀) (cQ hwp) (s := (κ - μ ^ 2 * κ) * (mp + mm - 2 * m₀)) (e := e) ?_
  · unfold freeSecondDiff
    exact key
  · intro τ hτ
    have eL : ∀ (w : (Fin D → ℝ) → ℝ) (m : ℝ),
        (fun x : Fin D → ℝ ↦ μ ^ 2 * κ * w x + τ * (κ * w (μ • x) - μ ^ 2 * κ * w x)) =
          fun x ↦ (μ ^ 2 * κ * w x +
            τ * (κ * (w (μ • x) - m) - μ ^ 2 * κ * (w x - m))) + τ * ((κ - μ ^ 2 * κ) * m) :=
      fun w m ↦ by
        funext x
        ring
    have eT : ∀ (w : (Fin D → ℝ) → ℝ) (m : ℝ),
        (fun x : Fin D → ℝ ↦ κ * w (μ • x) - μ ^ 2 * κ * w x) =
          fun x ↦ (κ * (w (μ • x) - m) - μ ^ 2 * κ * (w x - m)) + (κ - μ ^ 2 * κ) * m :=
      fun w m ↦ by
        funext x
        ring
    rw [eL wm mm, eL w₀ m₀, eL wp mp, eT wm mm, eT w₀ m₀, eT wp mp,
      meanSecondDiff3_shift (neg_lt_self hr) (cL hwm mm τ) (cL hw₀ m₀ τ) (cL hwp mp τ)
        (cC hwm mm) (cC hw₀ m₀) (cC hwp mp)]
    refine le_of_eq_of_le (congrArg (fun z : ℝ ↦ |z|) ?_) (hε τ hτ)
    ring

/-! ## Section 4. The box law at a dial against the Gaussian law of its form -/

/-- The second difference of three box means of the negatives of three functions. -/
theorem meanSecondDiff3_neg {lo hi : ℝ} {Qm Q₀ Qp Gm G₀ Gp : (Fin D → ℝ) → ℝ}
    (hQm : Continuous Qm) (hQ₀ : Continuous Q₀) (hQp : Continuous Qp) (hGm : Continuous Gm)
    (hG₀ : Continuous G₀) (hGp : Continuous Gp) :
    meanSecondDiff3 D lo hi Qm Q₀ Qp (fun x ↦ -Gm x) (fun x ↦ -G₀ x) (fun x ↦ -Gp x) =
      -meanSecondDiff3 D lo hi Qm Q₀ Qp Gm G₀ Gp := by
  have ng : ∀ {Q G : (Fin D → ℝ) → ℝ}, Continuous Q → Continuous G →
      boxProbExpect D lo hi Q (fun x ↦ -G x) = -boxProbExpect D lo hi Q G :=
    fun {Q G} hQ hG ↦ by
      have e : (fun x : Fin D → ℝ ↦ -G x) = fun x ↦ (-1 : ℝ) * G x := by
        funext x
        ring
      rw [e, boxProbExpect_const_mul hQ hG (-1)]
      ring
  unfold meanSecondDiff3
  rw [ng hQp hGp, ng hQm hGm, ng hQ₀ hG₀]
  ring

/-- **THE FREE ENERGIES AT A DIAL AGAINST THE GAUSSIAN LAWS OF THREE FORMS.** For `κ > 0`,
    `R > 0`, three continuous energies with levels `mm`, `m₀`, `mp`, and three continuous
    functions `qm`, `q₀`, `qp` with `q (sqrt κ x) = κ q x`: if at every `τ` of `[0, 1]` the
    second difference of the box means of the remainders `κ (w - m - q)` under the laws
    `κ w - τ κ (w - m - q)` on the box of the radius `R / sqrt κ` is at most `e`, then
    `freeSecondDiff` at the dial `κ` on that box is `κ (mp + mm - 2 m₀)` plus the second
    difference of the free energies of the three forms on `[-R, R]^D`, up to `e`. -/
theorem abs_freeSecondDiff_sub_gaussian_le {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    {wm w₀ wp qm q₀ qp : (Fin D → ℝ) → ℝ} (hwm : Continuous wm) (hw₀ : Continuous w₀)
    (hwp : Continuous wp) (hqm : Continuous qm) (hq₀ : Continuous q₀) (hqp : Continuous qp)
    (hhm : ∀ x, qm (Real.sqrt κ • x) = κ * qm x) (hh₀ : ∀ x, q₀ (Real.sqrt κ • x) = κ * q₀ x)
    (hhp : ∀ x, qp (Real.sqrt κ • x) = κ * qp x) (mm m₀ mp : ℝ) {e : ℝ}
    (hε : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      |meanSecondDiff3 D (-(R / Real.sqrt κ)) (R / Real.sqrt κ)
        (fun x ↦ κ * wm x - τ * (κ * (wm x - mm - qm x)))
        (fun x ↦ κ * w₀ x - τ * (κ * (w₀ x - m₀ - q₀ x)))
        (fun x ↦ κ * wp x - τ * (κ * (wp x - mp - qp x)))
        (fun x ↦ κ * (wm x - mm - qm x)) (fun x ↦ κ * (w₀ x - m₀ - q₀ x))
        (fun x ↦ κ * (wp x - mp - qp x))| ≤ e) :
    |freeSecondDiff D (-(R / Real.sqrt κ)) (R / Real.sqrt κ) wm w₀ wp κ -
        κ * (mp + mm - 2 * m₀) -
        (boxFreeEnergy D (-R) R qp + boxFreeEnergy D (-R) R qm -
          2 * boxFreeEnergy D (-R) R q₀)| ≤ e := by
  have hs : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hr : 0 < R / Real.sqrt κ := div_pos hR hs
  have hμr : Real.sqrt κ * (R / Real.sqrt κ) = R := mul_div_cancel₀ R hs.ne'
  have cQ : ∀ {w : (Fin D → ℝ) → ℝ}, Continuous w →
      Continuous fun x : Fin D → ℝ ↦ κ * w x := fun hw ↦ continuous_const.mul hw
  have cG : ∀ {w q : (Fin D → ℝ) → ℝ}, Continuous w → Continuous q → ∀ m : ℝ,
      Continuous fun x : Fin D → ℝ ↦ κ * (w x - m - q x) := fun hw hq m ↦
    continuous_const.mul ((hw.sub continuous_const).sub hq)
  have cL : ∀ {w q : (Fin D → ℝ) → ℝ}, Continuous w → Continuous q → ∀ m τ : ℝ,
      Continuous fun x : Fin D → ℝ ↦ κ * w x - τ * (κ * (w x - m - q x)) := fun hw hq m τ ↦
    (cQ hw).sub (continuous_const.mul (cG hw hq m))
  have key := abs_freeSecondDiff_dilation_sub_le (D := D) hs hr hqm hq₀ hqp (cQ hwm)
    (cQ hw₀) (cQ hwp) (s := -(κ * (mp + mm - 2 * m₀))) (e := e) ?_
  · rw [hμr] at key
    unfold freeSecondDiff
    have e2 : boxFreeEnergy D (-(R / Real.sqrt κ)) (R / Real.sqrt κ) (fun x ↦ κ * wp x) +
          boxFreeEnergy D (-(R / Real.sqrt κ)) (R / Real.sqrt κ) (fun x ↦ κ * wm x) -
          2 * boxFreeEnergy D (-(R / Real.sqrt κ)) (R / Real.sqrt κ) (fun x ↦ κ * w₀ x) -
          κ * (mp + mm - 2 * m₀) -
          (boxFreeEnergy D (-R) R qp + boxFreeEnergy D (-R) R qm -
            2 * boxFreeEnergy D (-R) R q₀) =
        -((boxFreeEnergy D (-R) R qp + boxFreeEnergy D (-R) R qm -
            2 * boxFreeEnergy D (-R) R q₀) -
          (boxFreeEnergy D (-(R / Real.sqrt κ)) (R / Real.sqrt κ) (fun x ↦ κ * wp x) +
            boxFreeEnergy D (-(R / Real.sqrt κ)) (R / Real.sqrt κ) (fun x ↦ κ * wm x) -
            2 * boxFreeEnergy D (-(R / Real.sqrt κ)) (R / Real.sqrt κ) (fun x ↦ κ * w₀ x)) -
          -(κ * (mp + mm - 2 * m₀))) := by ring
    rw [e2, abs_neg]
    exact key
  · intro τ hτ
    have eL : ∀ (w q : (Fin D → ℝ) → ℝ) (m : ℝ), (∀ x, q (Real.sqrt κ • x) = κ * q x) →
        (fun x : Fin D → ℝ ↦ κ * w x + τ * (q (Real.sqrt κ • x) - κ * w x)) =
          fun x ↦ (κ * w x - τ * (κ * (w x - m - q x))) + τ * (-(κ * m)) := fun w q m hh ↦ by
      funext x
      rw [hh x]
      ring
    have eT : ∀ (w q : (Fin D → ℝ) → ℝ) (m : ℝ), (∀ x, q (Real.sqrt κ • x) = κ * q x) →
        (fun x : Fin D → ℝ ↦ q (Real.sqrt κ • x) - κ * w x) =
          fun x ↦ -(κ * (w x - m - q x)) + -(κ * m) := fun w q m hh ↦ by
      funext x
      rw [hh x]
      ring
    have cN : ∀ {w q : (Fin D → ℝ) → ℝ}, Continuous w → Continuous q → ∀ m : ℝ,
        Continuous fun x : Fin D → ℝ ↦ -(κ * (w x - m - q x)) := fun hw hq m ↦
      (cG hw hq m).neg
    rw [eL wm qm mm hhm, eL w₀ q₀ m₀ hh₀, eL wp qp mp hhp, eT wm qm mm hhm, eT w₀ q₀ m₀ hh₀,
      eT wp qp mp hhp,
      meanSecondDiff3_shift (neg_lt_self hr) (cL hwm hqm mm τ) (cL hw₀ hq₀ m₀ τ)
        (cL hwp hqp mp τ) (cN hwm hqm mm) (cN hw₀ hq₀ m₀) (cN hwp hqp mp),
      meanSecondDiff3_neg (cL hwm hqm mm τ) (cL hw₀ hq₀ m₀ τ) (cL hwp hqp mp τ)
        (cG hwm hqm mm) (cG hw₀ hq₀ m₀) (cG hwp hqp mp)]
    have e3 : -meanSecondDiff3 D (-(R / Real.sqrt κ)) (R / Real.sqrt κ)
          (fun x ↦ κ * wm x - τ * (κ * (wm x - mm - qm x)))
          (fun x ↦ κ * w₀ x - τ * (κ * (w₀ x - m₀ - q₀ x)))
          (fun x ↦ κ * wp x - τ * (κ * (wp x - mp - qp x)))
          (fun x ↦ κ * (wm x - mm - qm x)) (fun x ↦ κ * (w₀ x - m₀ - q₀ x))
          (fun x ↦ κ * (wp x - mp - qp x)) + (-(κ * mp) + -(κ * mm) - 2 * -(κ * m₀)) -
        -(κ * (mp + mm - 2 * m₀)) =
        -meanSecondDiff3 D (-(R / Real.sqrt κ)) (R / Real.sqrt κ)
          (fun x ↦ κ * wm x - τ * (κ * (wm x - mm - qm x)))
          (fun x ↦ κ * w₀ x - τ * (κ * (w₀ x - m₀ - q₀ x)))
          (fun x ↦ κ * wp x - τ * (κ * (wp x - mp - qp x)))
          (fun x ↦ κ * (wm x - mm - qm x)) (fun x ↦ κ * (w₀ x - m₀ - q₀ x))
          (fun x ↦ κ * (wp x - mp - qp x)) := by ring
    rw [e3, abs_neg]
    exact hε τ hτ

end

end Aperanton.DilationOfABoxAndTheLawInTheDialOfTheFreeEnergiesWithNoDerivative4D
