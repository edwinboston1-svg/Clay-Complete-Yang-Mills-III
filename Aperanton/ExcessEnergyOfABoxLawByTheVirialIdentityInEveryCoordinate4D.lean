/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.BoxMeanExpansionWithARemainderFreeOfTheDimension4D
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# The excess energy of a box law by the virial identity in every coordinate

Namespace `Aperanton.ExcessEnergyOfABoxLawByTheVirialIdentityInEveryCoordinate4D`.

## What it binds

The box as a set `boxSet` (root 870), the box law `boxLaw` of root 1977 (the Lebesgue measure
of the box tilted by minus the potential), and the divergence theorem on a box of Mathlib.

## What it proves

* `boxSet_eq_Icc`: the box `[lo, hi]^D` is the order interval of the two constant vectors.
* `setIntegral_virial_eq_faces`: THE VIRIAL IDENTITY IN EVERY COORDINATE. For a differentiable
  `u` on `ℝ^(n+1)` with a continuous derivative and every centre `c`:
  the integral over the box of `((n+1) − ∑ i, (x i − c i) ∂ᵢu(x)) exp(−u(x))` is the sum over
  the coordinates `i` of `(hi − c i)` times the integral of `exp(−u)` over the face `x i = hi`
  minus `(lo − c i)` times the integral over the face `x i = lo`.
* `virialDefect w w' c m`: the function `∑ i, (x i − c i) ∂ᵢw(x) − 2 (w(x) − m)`. For
  `w(x) = m + ½ (x − c)·H(x − c) + r(x − c)` it is `(x − c)·∇r − 2 r`: the quadratic part
  drops out, and a cubic `r` gives `r` itself.
* `faceDefect lo hi κ w c`: the sum of the face terms of the potential `κ w`, over the box
  integral of `exp(−κ w)`.
* `setIntegral_excess_energy`: the same identity for `u = κ w`, solved for the integral of
  `(w − m) exp(−κ w)`.
* `integral_boxLaw_excess_energy`: THE EXCESS ENERGY. For `κ > 0`, under the box law of `κ w`:
  `E[w − m] = ((n+1) − faceDefect) / (2 κ) − ½ E[virialDefect]`.

## How it is used

With `c` a minimiser of the fibre energy `w` at a coarse field and `m` its minimum, the mean
energy of the fibre is `m + (n+1)/(2κ)` up to the face terms and half of the mean of the
virial defect. The first term is the energy of the minimiser; the second does not hold the
coarse field. So the variation of the mean energy in the coarse field beyond the variation
of the minimum is the variation of the mean of the virial defect and of the face terms: the
derivative of the stiffness of a rung in the dial of the fine weight is the share up to that
variation (part (d3) of the rung tool, root 1010). The virial defect is a sum of local terms
of the third order; roots 1975, 1977 and 1980 bound the mean of a local term and its
responses with no volume in the bounds, and root 1010 (`virialFaceDefect_abs_le_of_midpoint_convex`)
bounds the face terms of one coordinate.

## Its strength

Every dimension `n + 1`, every box with `lo < hi` (`lo ≤ hi` for the identities of the set
integrals), every centre `c` and number `m`; `w` differentiable at every point with a
continuous derivative.
-/

namespace Aperanton.ExcessEnergyOfABoxLawByTheVirialIdentityInEveryCoordinate4D

open MeasureTheory Set
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
  (boxIterIntegral_pos_of_continuous_pos)
open Aperanton.BoxMeanExpansionWithARemainderFreeOfTheDimension4D

set_option autoImplicit false

noncomputable section

/-- The box is the order interval of the two constant vectors. -/
theorem boxSet_eq_Icc (D : ℕ) (lo hi : ℝ) :
    boxSet D lo hi = Set.Icc (fun _ : Fin D ↦ lo) (fun _ : Fin D ↦ hi) := by
  unfold boxSet
  exact Set.pi_univ_Icc _ _

/-- **The virial identity in every coordinate of a box, with its faces.** -/
theorem setIntegral_virial_eq_faces {n : ℕ} {lo hi : ℝ} (hle : lo ≤ hi)
    {u : (Fin (n + 1) → ℝ) → ℝ} {u' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ}
    (hu : ∀ x, HasFDerivAt u (u' x) x) (hu' : Continuous u') (c : Fin (n + 1) → ℝ) :
    ∫ x in boxSet (n + 1) lo hi,
        ((n + 1 : ℝ) - ∑ i, (x i - c i) * u' x (Pi.single i 1)) * Real.exp (-u x) =
      ∑ i : Fin (n + 1),
        ((hi - c i) * (∫ y in boxSet n lo hi, Real.exp (-u (i.insertNth hi y))) -
          (lo - c i) * (∫ y in boxSet n lo hi, Real.exp (-u (i.insertNth lo y)))) := by
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun x ↦ (hu x).continuousAt
  have hec : Continuous fun x ↦ Real.exp (-u x) := Real.continuous_exp.comp huc.neg
  let f : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun i x ↦ (x i - c i) * Real.exp (-u x)
  let f' : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ := fun i x ↦
    (x i - c i) • (Real.exp (-u x) • -u' x) + Real.exp (-u x) • ContinuousLinearMap.proj i
  have hd : ∀ x i, HasFDerivAt (f i) (f' i x) x := fun x i ↦ by
    have h1 : HasFDerivAt (fun y : Fin (n + 1) → ℝ ↦ y i - c i)
        (ContinuousLinearMap.proj i : (Fin (n + 1) → ℝ) →L[ℝ] ℝ) x := by
      have h0 : HasFDerivAt (fun y : Fin (n + 1) → ℝ ↦ y i)
          (ContinuousLinearMap.proj i : (Fin (n + 1) → ℝ) →L[ℝ] ℝ) x :=
        (ContinuousLinearMap.proj i : (Fin (n + 1) → ℝ) →L[ℝ] ℝ).hasFDerivAt
      have h := h0.sub (hasFDerivAt_const (c i) x)
      rw [sub_zero] at h
      exact h
    have h2 : HasFDerivAt (fun y ↦ Real.exp (-u y)) (Real.exp (-u x) • -u' x) x :=
      (hu x).neg.exp
    exact h1.mul h2
  have hterm : ∀ x i, f' i x (Pi.single i 1) =
      Real.exp (-u x) - (x i - c i) * u' x (Pi.single i 1) * Real.exp (-u x) := fun x i ↦ by
    simp only [f', add_apply, smul_apply, neg_apply, ContinuousLinearMap.proj_apply,
      Pi.single_eq_same, smul_eq_mul]
    ring
  have hdiv : ∀ x, ∑ i, f' i x (Pi.single i 1) =
      ((n + 1 : ℝ) - ∑ i, (x i - c i) * u' x (Pi.single i 1)) * Real.exp (-u x) := fun x ↦ by
    simp only [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.sum_mul, nsmul_eq_mul]
    push_cast
    ring
  have hcd : Continuous fun x ↦
      ((n + 1 : ℝ) - ∑ i, (x i - c i) * u' x (Pi.single i 1)) * Real.exp (-u x) :=
    (continuous_const.sub (continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).sub continuous_const).mul (hu'.clm_apply continuous_const))).mul hec
  have hmain := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'
    (fun _ : Fin (n + 1) ↦ lo) (fun _ : Fin (n + 1) ↦ hi) (fun _ ↦ hle) f f' ∅
    Set.countable_empty
    (fun i ↦ (((continuous_apply i).sub continuous_const).mul hec).continuousOn)
    (fun x _ i ↦ hd x i)
    (by
      simp only [hdiv]
      exact hcd.continuousOn.integrableOn_compact isCompact_Icc)
  simp only [hdiv] at hmain
  rw [boxSet_eq_Icc, hmain]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [f, Fin.insertNth_apply_same, Function.comp_def, boxSet_eq_Icc, integral_const_mul]

/-- The virial defect of `w` about the centre `c` with the level `m`. -/
def virialDefect {n : ℕ} (w : (Fin (n + 1) → ℝ) → ℝ)
    (w' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ) (c : Fin (n + 1) → ℝ) (m : ℝ)
    (x : Fin (n + 1) → ℝ) : ℝ :=
  (∑ i, (x i - c i) * w' x (Pi.single i 1)) - 2 * (w x - m)

/-- The sum of the face terms of the potential `κ w`, over the box integral. -/
def faceDefect {n : ℕ} (lo hi κ : ℝ) (w : (Fin (n + 1) → ℝ) → ℝ) (c : Fin (n + 1) → ℝ) : ℝ :=
  (∑ i : Fin (n + 1),
      ((hi - c i) * (∫ y in boxSet n lo hi, Real.exp (-(κ * w (i.insertNth hi y)))) -
        (lo - c i) * (∫ y in boxSet n lo hi, Real.exp (-(κ * w (i.insertNth lo y)))))) /
    ∫ x in boxSet (n + 1) lo hi, Real.exp (-(κ * w x))

theorem continuous_virialDefect {n : ℕ} {w : (Fin (n + 1) → ℝ) → ℝ}
    {w' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ} (hw : Continuous w)
    (hw' : Continuous w') (c : Fin (n + 1) → ℝ) (m : ℝ) :
    Continuous (virialDefect w w' c m) := by
  unfold virialDefect
  exact (continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).sub continuous_const).mul (hw'.clm_apply continuous_const)).sub
    (continuous_const.mul (hw.sub continuous_const))

/-- The identity of the set integrals for `u = κ w`. -/
theorem setIntegral_excess_energy {n : ℕ} {lo hi κ : ℝ} (hle : lo ≤ hi) (hκ : κ ≠ 0)
    {w : (Fin (n + 1) → ℝ) → ℝ} {w' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ}
    (hw : ∀ x, HasFDerivAt w (w' x) x) (hw' : Continuous w') (c : Fin (n + 1) → ℝ) (m : ℝ) :
    ∫ x in boxSet (n + 1) lo hi, (w x - m) * Real.exp (-(κ * w x)) =
      ((n + 1 : ℝ) * (∫ x in boxSet (n + 1) lo hi, Real.exp (-(κ * w x))) -
          ∑ i : Fin (n + 1),
            ((hi - c i) * (∫ y in boxSet n lo hi, Real.exp (-(κ * w (i.insertNth hi y)))) -
              (lo - c i) * (∫ y in boxSet n lo hi, Real.exp (-(κ * w (i.insertNth lo y)))))) /
          (2 * κ) -
        1 / 2 * ∫ x in boxSet (n + 1) lo hi,
          virialDefect w w' c m x * Real.exp (-(κ * w x)) := by
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun x ↦ (hw x).continuousAt
  have hec : Continuous fun x ↦ Real.exp (-(κ * w x)) :=
    Real.continuous_exp.comp (continuous_const.mul hwc).neg
  have hTc := continuous_virialDefect hwc hw' c m
  have hbox : IsCompact (boxSet (n + 1) lo hi) := by
    rw [boxSet_eq_Icc]
    exact isCompact_Icc
  have hI0 : IntegrableOn (fun x ↦ (n + 1 : ℝ) * Real.exp (-(κ * w x)))
      (boxSet (n + 1) lo hi) :=
    (continuous_const.mul hec).continuousOn.integrableOn_compact hbox
  have hI1 : IntegrableOn (fun x ↦ κ * (virialDefect w w' c m x * Real.exp (-(κ * w x))))
      (boxSet (n + 1) lo hi) :=
    (continuous_const.mul (hTc.mul hec)).continuousOn.integrableOn_compact hbox
  have hI2 : IntegrableOn (fun x ↦ 2 * κ * ((w x - m) * Real.exp (-(κ * w x))))
      (boxSet (n + 1) lo hi) :=
    (continuous_const.mul ((hwc.sub continuous_const).mul hec)).continuousOn.integrableOn_compact
      hbox
  have hv := setIntegral_virial_eq_faces hle (u := fun x ↦ κ * w x)
    (u' := fun x ↦ κ • w' x) (fun x ↦ (hw x).const_mul κ)
    (show Continuous fun x ↦ κ • w' x from hw'.const_smul κ) c
  have e1 : (fun x : Fin (n + 1) → ℝ ↦
        ((n + 1 : ℝ) - ∑ i, (x i - c i) * (κ • w' x) (Pi.single i 1)) *
          Real.exp (-(κ * w x))) =
      fun x ↦ (n + 1 : ℝ) * Real.exp (-(κ * w x)) -
        (κ * (virialDefect w w' c m x * Real.exp (-(κ * w x))) +
          2 * κ * ((w x - m) * Real.exp (-(κ * w x)))) := by
    funext x
    have hs : ∑ i, (x i - c i) * (κ • w' x) (Pi.single i 1) =
        κ * ∑ i, (x i - c i) * w' x (Pi.single i 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_apply, smul_eq_mul]
      ring
    rw [hs]
    unfold virialDefect
    ring
  have hI12 : IntegrableOn (fun x ↦ κ * (virialDefect w w' c m x * Real.exp (-(κ * w x))) +
      2 * κ * ((w x - m) * Real.exp (-(κ * w x)))) (boxSet (n + 1) lo hi) := hI1.add hI2
  beta_reduce at hv
  rw [e1, integral_sub hI0 hI12, integral_add hI1 hI2, integral_const_mul,
    integral_const_mul, integral_const_mul] at hv
  have key : ∀ Z N₁ N₂ F : ℝ, (n + 1 : ℝ) * Z - (κ * N₂ + 2 * κ * N₁) = F →
      N₁ = ((n + 1 : ℝ) * Z - F) / (2 * κ) - 1 / 2 * N₂ := by
    intro Z N₁ N₂ F hF
    rw [← hF]
    field_simp
    ring
  exact key _ _ _ _ hv

/-- **The excess energy of a box law.** The mean of `w - m` under the box law of `κ w` is
    `((n+1) - faceDefect) / (2 κ)` minus half of the mean of the virial defect. -/
theorem integral_boxLaw_excess_energy {n : ℕ} {lo hi κ : ℝ} (h : lo < hi) (hκ : 0 < κ)
    {w : (Fin (n + 1) → ℝ) → ℝ} {w' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ}
    (hw : ∀ x, HasFDerivAt w (w' x) x) (hw' : Continuous w') (c : Fin (n + 1) → ℝ) (m : ℝ) :
    ∫ x, (w x - m) ∂(boxLaw (n + 1) lo hi (fun x ↦ κ * w x)) =
      ((n + 1 : ℝ) - faceDefect lo hi κ w c) / (2 * κ) -
        1 / 2 * ∫ x, virialDefect w w' c m x ∂(boxLaw (n + 1) lo hi (fun x ↦ κ * w x)) := by
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun x ↦ (hw x).continuousAt
  have hQ : Continuous fun x ↦ κ * w x := continuous_const.mul hwc
  have hTc := continuous_virialDefect hwc hw' c m
  have hec : Continuous fun x : Fin (n + 1) → ℝ ↦ Real.exp (-(κ * w x)) :=
    Real.continuous_exp.comp hQ.neg
  have hmean : ∀ {g : (Fin (n + 1) → ℝ) → ℝ}, Continuous g →
      ∫ x, g x ∂(boxLaw (n + 1) lo hi (fun x ↦ κ * w x)) =
        (∫ x in boxSet (n + 1) lo hi, g x * Real.exp (-(κ * w x))) /
          ∫ x in boxSet (n + 1) lo hi, Real.exp (-(κ * w x)) := fun {g} hg ↦ by
    have hc1 : Continuous fun x ↦ g x * Real.exp (-(κ * w x)) := hg.mul hec
    rw [integral_boxLaw h.le hQ hg (G := g) (fun _ _ ↦ rfl),
      boxIterIntegral_eq_setIntegral h.le (n + 1) hc1,
      boxIterIntegral_eq_setIntegral h.le (n + 1) hec]
  have hZ : 0 < ∫ x in boxSet (n + 1) lo hi, Real.exp (-(κ * w x)) := by
    rw [← boxIterIntegral_eq_setIntegral h.le (n + 1) hec]
    exact boxIterIntegral_pos_of_continuous_pos h (n + 1) hec (fun x _ ↦ Real.exp_pos _)
  rw [hmean (g := fun x ↦ w x - m) (hwc.sub continuous_const),
    hmean (g := virialDefect w w' c m) hTc,
    setIntegral_excess_energy h.le hκ.ne' hw hw' c m]
  unfold faceDefect
  have key : ∀ Z N₂ F : ℝ, Z ≠ 0 →
      (((n + 1 : ℝ) * Z - F) / (2 * κ) - 1 / 2 * N₂) / Z =
        ((n + 1 : ℝ) - F / Z) / (2 * κ) - 1 / 2 * (N₂ / Z) := by
    intro Z N₂ F hZ0
    field_simp
  exact key _ _ _ hZ.ne'

end

end Aperanton.ExcessEnergyOfABoxLawByTheVirialIdentityInEveryCoordinate4D
