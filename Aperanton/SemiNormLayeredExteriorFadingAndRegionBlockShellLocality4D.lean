/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
import Aperanton.LayerSchurModulusAndExteriorFadingRate4D
import Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
import Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D

/-!
# Semi-Norm Layered Exterior Fading and 4D Region Block-Shell Nearest-Neighbor Locality

## What this file proves

* SNLF1 (`MidConvexSemiNormOn`, `MidConvexSemiNormOn.add`, `MidConvexSemiNormOn.mono`,
  `midConvexSemiNormOn_eucl_iff`, `PathCrossSemiNormLipOn`, `pathCrossSemiNormLipOn_eucl_iff`,
  `boxProbExpect_variance_le_of_semiNorm`, `boxProbExpect_mean_response_sq_le_of_semiNorm`,
  `boxProbExpect_mean_response_le_of_family_semiNorm`,
  `boxFreeEnergy_mixed_step_le_of_semiNorm`, `boxFreeEnergy_mixed_difference_le_of_semiNorm`,
  `boxFreeEnergy_abs_mixed_difference_le_of_semiNorm`).
  Generalizes the sharp variance bound, the mean response bound along a family, and the free
  energy mixed-difference bound on a box from the isotropic Euclidean square to any
  non-negative functional q on R^D, flat directions q(v) = 0 included.
* SNLF2 (`IsQuadSemiNormOn`, `isQuadSemiNormOn_eucl`, `IsQuadSemiNormOn.map_neg_sub`,
  `IsQuadSemiNormOn.sqrt_smul`, `midConvexSemiNormOn_boxFreeEnergy_of_layer`,
  `pathCrossSemiNormLipOn_boxFreeEnergy_of_layer`,
  `boxProbExpect_response_of_pathCrossSemiNormLipOn`).
  Across two layers of arbitrary dimensions D and D' carrying quadratic semi-norms, one
  integrated layer has Schur convexity modulus m_y - l^2 / kappa and multiplies the
  path-coupling constant by l / kappa.
* SNLF3 (`pathCrossSemiNormLipOn_layeredExteriorV`,
  `layeredExteriorV_midConvexSemiNorm_and_coupling`,
  `boxProbExpect_flatLayered_response_with_semiNorm_rate`, `firstCoordSemiNorm`,
  `twoCoordCoupling`, `twoCoordSchurRoot`,
  `twoCoordLayer_isotropic_neg_and_semiNorm_contraction`).
  Across n layers of varying dimensions on one flat chart box, when
  0 <= mu <= m_y - l^2 / (m_x + mu) and 0 < m_x + mu, the innermost mean moves by at most
  L_g * (lam * (l / (m_x + mu))^n) / (m_0 + mu) between the two ends of an exterior path.
  On `twoCoordCoupling` with 0 < eps < 1 / 2, the isotropic Schur difference is strictly
  negative, whereas `firstCoordSemiNorm` has positive fixed point `twoCoordSchurRoot` > 0
  and contraction rate 1 / ((1 + eps) + twoCoordSchurRoot eps) < 1 for every 0 < eps.
* SNLF4 (`plaquetteLinks4D`, `fwdTransLinks4D`, `longTwoStepLinks4D`,
  `stapledBlockPathLinks4D`, `fineBlock4D_shiftSite4D_siteInfDist_le_one`,
  `plaquette4D_links_fineBlock_siteInfDist_le_one`,
  `stapledBlockPath_links_fineBlock_mem_pair_and_dist_le_one`).
  On any doubled 4D torus Nf = 2 * Nc, shifting a fine site by one lattice step moves its
  coarse block by supremum torus distance at most 1, all four boundary links of any fine
  plaquette have coarse blocks at pairwise distance at most 1, and every fine link read by
  any of the 192 stapled paths of a coarse link lies in the two endpoint blocks of that
  coarse link (pairwise distance at most 1).

## Domain of the theorems

SNLF1 through SNLF3 apply to continuous densities and observables on finite boxes [a, b]^D
with a < b, variable layer dimensions, and arbitrary 2-homogeneous non-negative layer
semi-norms (zero-stiffness directions included). SNLF4 applies to arbitrary doubled 4D tori
Nf = 2 * Nc with positive side lengths.
GRADE AT ENTRY (2026-12-08, the desk; root 879).

WHAT IT PROVES, WITH NO ANALYTIC PREMISE. A TOOL in SNLF1 to SNLF3 (box integrals: it carries
roots 865 to 868, 871 and 873 from the Euclidean square to a nonnegative functional q of the
coordinates, directions of zero stiffness allowed); SNLF4 is geometry of the doubled 4D torus.
(1) SNLF1 (MidConvexSemiNormOn, PathCrossSemiNormLipOn and their Euclidean forms;
    boxProbExpect_variance_le_of_semiNorm, boxProbExpect_mean_response_sq_le_of_semiNorm,
    boxProbExpect_mean_response_le_of_family_semiNorm, the three mixed-difference bounds of
    the free energy): the sharp variance bound, the response of a mean along a family and
    the mixed difference m + l1 l2 / kappa, with the modulus and the Lipschitz constants
    measured by q.
(2) SNLF2 (IsQuadSemiNormOn, midConvexSemiNormOn_boxFreeEnergy_of_layer,
    pathCrossSemiNormLipOn_boxFreeEnergy_of_layer,
    boxProbExpect_response_of_pathCrossSemiNormLipOn): for two layers with nonnegative
    functionals homogeneous of degree 2, one integrated layer has the Schur modulus
    m_y - l^2 / kappa and multiplies the coupling of a path of exteriors by l / kappa.
(3) SNLF3 (pathCrossSemiNormLipOn_layeredExteriorV,
    layeredExteriorV_midConvexSemiNorm_and_coupling,
    boxProbExpect_flatLayered_response_with_semiNorm_rate): through n layers of varying
    dimensions on one flat box, when mu <= m_y - l^2 / (m_x + mu) and 0 < m_x + mu in the
    layers' functionals, the mean of a function of the innermost layer that is
    L_g-Lipschitz in its functional moves by at most
    L_g lam (l / (m_x + mu))^n / (m_0 + mu) between the two ends of a path of exteriors.
    (firstCoordSemiNorm, twoCoordCoupling, twoCoordSchurRoot,
    twoCoordLayer_isotropic_neg_and_semiNorm_contraction): a layer of two coordinates for
    which the Euclidean Schur difference is negative for every admissible mu, while in the
    functional that reads the first coordinate only the fixed point is positive and the rate
    is below one.
(4) SNLF4 (plaquetteLinks4D, fwdTransLinks4D, longTwoStepLinks4D, stapledBlockPathLinks4D,
    fineBlock4D_shiftSite4D_siteInfDist_le_one,
    plaquette4D_links_fineBlock_siteInfDist_le_one,
    stapledBlockPath_links_fineBlock_mem_pair_and_dist_le_one): on a doubled torus
    Nf = 2 Nc, a step of the fine lattice moves the block of a site by supremum distance at
    most 1; the four links of a fine plaquette lie in blocks at pairwise distance at most 1;
    every fine link read by a stapled path of a coarse link lies in one of its two end
    blocks.

THE DOMAIN OF ITS THEOREMS. SNLF1 to SNLF3: continuous densities and functions on boxes
[a, b]^D with a < b, varying dimensions, the layers' functionals nonnegative and homogeneous
of degree 2; the three constants m_x, m_y, l of the layers and the fixed-point condition are
hypotheses, measured in the layers' functionals. SNLF4: doubled 4D tori with positive sides.

THE CONTROL WORKS: the forged file claims 0 <= 1/10 - 1 / (1 + 1/10 + mu) for
0 <= mu <= 1/10; the module's example gives that this number is negative (the proved
inequality is among the facts of the record), and the claim is rejected, LEAN_RC=1.

Every one of the thirty-three names of the module's header is a declaration of the module.
-/

set_option autoImplicit false

namespace Aperanton.SemiNormLayeredExteriorFadingAndRegionBlockShellLocality4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.IntegratedLayerCouplingContractionAndExteriorFading4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D

noncomputable section

/-!
## Section 1 (`SNLF1`): Semi-Norm Sharp Variance, Mean Response, and Free-Energy Mixed Difference
-/

/-- `W` is midpoint convex on `[a, b]^D` with modulus `κ` with respect to `q`. -/
def MidConvexSemiNormOn (D : ℕ) (a b : ℝ) (q : (Fin D → ℝ) → ℝ)
    (W : (Fin D → ℝ) → ℝ) (κ : ℝ) : Prop :=
  ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
    W (fun i ↦ (x i + y i) / 2) ≤ (W x + W y) / 2 - (κ / 8) * q (fun i ↦ x i - y i)

/-- Moduli with respect to the same `q` add under pointwise addition of densities. -/
theorem MidConvexSemiNormOn.add {D : ℕ} {a b κ₁ κ₂ : ℝ} {q : (Fin D → ℝ) → ℝ}
    {W₁ W₂ : (Fin D → ℝ) → ℝ}
    (h₁ : MidConvexSemiNormOn D a b q W₁ κ₁)
    (h₂ : MidConvexSemiNormOn D a b q W₂ κ₂) :
    MidConvexSemiNormOn D a b q (fun x ↦ W₁ x + W₂ x) (κ₁ + κ₂) := by
  intro x y hx hy
  have e₁ := h₁ x y hx hy
  have e₂ := h₂ x y hx hy
  have e : (κ₁ + κ₂) / 8 * q (fun i ↦ x i - y i) =
      κ₁ / 8 * q (fun i ↦ x i - y i) + κ₂ / 8 * q (fun i ↦ x i - y i) := by ring
  rw [e]
  linarith

/-- Monotonicity of the modulus for a non-negative functional `q`. -/
theorem MidConvexSemiNormOn.mono {D : ℕ} {a b κ κ' : ℝ} {q : (Fin D → ℝ) → ℝ}
    {W : (Fin D → ℝ) → ℝ} (hq : ∀ v : Fin D → ℝ, 0 ≤ q v)
    (h : MidConvexSemiNormOn D a b q W κ) (hκ : κ' ≤ κ) :
    MidConvexSemiNormOn D a b q W κ' := by
  intro x y hx hy
  have e := h x y hx hy
  have hQ : 0 ≤ q (fun i ↦ x i - y i) := hq _
  have h2 : κ' / 8 * q (fun i ↦ x i - y i) ≤ κ / 8 * q (fun i ↦ x i - y i) :=
    mul_le_mul_of_nonneg_right (by linarith) hQ
  linarith

/-- On the Euclidean sum of squares, `MidConvexSemiNormOn` coincides with `MidConvexOn`. -/
theorem midConvexSemiNormOn_eucl_iff (D : ℕ) (a b : ℝ)
    (W : (Fin D → ℝ) → ℝ) (κ : ℝ) :
    MidConvexSemiNormOn D a b (fun v ↦ ∑ i : Fin D, (v i) ^ 2) W κ ↔
      MidConvexOn D a b W κ := Iff.rfl

/-- Path cross-Lipschitz coupling of `H` on `[a, b]^D` measured in `q`. -/
def PathCrossSemiNormLipOn (D : ℕ) (a b : ℝ) (q : (Fin D → ℝ) → ℝ)
    (H : ℝ → (Fin D → ℝ) → ℝ) (lam : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1, ∀ x y : Fin D → ℝ,
    (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
    |(H t' x - H t x) - (H t' y - H t y)| ≤
      lam * |t' - t| * Real.sqrt (q (fun i ↦ x i - y i))

/-- On the Euclidean sum of squares, `PathCrossSemiNormLipOn` coincides with `PathCrossLipOn`. -/
theorem pathCrossSemiNormLipOn_eucl_iff (D : ℕ) (a b : ℝ)
    (H : ℝ → (Fin D → ℝ) → ℝ) (lam : ℝ) :
    PathCrossSemiNormLipOn D a b (fun v ↦ ∑ i : Fin D, (v i) ^ 2) H lam ↔
      PathCrossLipOn D a b H lam := Iff.rfl

/-- **`SNLF1` (`boxProbExpect_variance_le_of_semiNorm`).**
    Under `MidConvexSemiNormOn D a b q W κ` (`0 < κ`, `0 ≤ q`, flat directions allowed),
    any `q`-Lipschitz function `f` with constant `L` satisfies `Var_W(f) ≤ L^2 / κ`. -/
theorem boxProbExpect_variance_le_of_semiNorm {D : ℕ} {a b κ L : ℝ}
    (hlt : a < b) (hκ : 0 < κ) (_hL : 0 ≤ L)
    {q : (Fin D → ℝ) → ℝ} (hq : ∀ v : Fin D → ℝ, 0 ≤ q v)
    {W f : (Fin D → ℝ) → ℝ} (hW : Continuous W) (hf : Continuous f)
    (hW_sc : MidConvexSemiNormOn D a b q W κ)
    (hf_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |f x - f y| ≤ L * Real.sqrt (q (fun i ↦ x i - y i))) :
    boxProbExpect D a b W (fun x ↦ f x ^ 2) - (boxProbExpect D a b W f) ^ 2 ≤ L ^ 2 / κ := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = boxProbExpect D a b W f := ⟨_, rfl⟩
  rw [← hm, ← boxProbExpect_centered_sq hlt hW hf m hm]
  have hh : Continuous fun x : Fin D → ℝ ↦ f x - m := hf.sub continuous_const
  have hmean : boxProbExpect D a b W (fun x ↦ f x - m) = 0 := by
    rw [boxProbExpect_sub hW hf continuous_const, boxProbExpect_const hlt hW, ← hm, sub_self]
  refine le_of_one_add_sq_mul_le_exp (div_nonneg (sq_nonneg L) hκ.le) fun t ↦ ?_
  have hq_fib_nn : ∀ d : Fin D → ℝ, 0 ≤ κ * q d := fun d ↦ mul_nonneg hκ.le (hq d)
  have hW_fib : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + y i) / 2) ≤
        (W x + W y) / 2 - (κ * q (fun i ↦ x i - y i)) / 8 := by
    intro x y hx hy
    have hsc := hW_sc x y hx hy
    have heq : (κ * q (fun i ↦ x i - y i)) / 8 = (κ / 8) * q (fun i ↦ x i - y i) := by ring
    rw [heq]
    exact hsc
  have hh_sq : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      ((f x - m) - (f y - m)) ^ 2 ≤ (L ^ 2 / κ) * (κ * q (fun i ↦ x i - y i)) := by
    intro x y hx hy
    have he : (f x - m) - (f y - m) = f x - f y := by ring
    rw [he]
    have hlip := hf_lip x y hx hy
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hlip 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (hq _)] at hsq
    have hrhs : (L ^ 2 / κ) * (κ * q (fun i ↦ x i - y i)) =
        L ^ 2 * q (fun i ↦ x i - y i) := by
      field_simp [hκ.ne']
    rw [hrhs]
    exact hsq
  have hprod := (maurey_box_gaugeForm_subgaussian_mgf D hlt
    (div_nonneg (sq_nonneg L) hκ.le) hq_fib_nn hW hh hW_fib hh_sq t).1
  obtain ⟨A, hA⟩ : ∃ A : ℝ,
      A = boxProbExpect D a b W (fun x ↦ Real.exp (t * (f x - m))) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ,
      B = boxProbExpect D a b W (fun y ↦ Real.exp (-(t * (f y - m)))) := ⟨_, rfl⟩
  rw [← hA, ← hB] at hprod
  have hcA : Continuous fun x : Fin D → ℝ ↦ Real.exp (t * (f x - m)) :=
    Real.continuous_exp.comp (continuous_const.mul hh)
  have hcB : Continuous fun x : Fin D → ℝ ↦ Real.exp (-(t * (f x - m))) :=
    Real.continuous_exp.comp (continuous_const.mul hh).neg
  have hA1 : 1 ≤ A := by
    have h1 : boxProbExpect D a b W (fun x ↦ t * (f x - m) + 1) ≤
        boxProbExpect D a b W (fun x ↦ Real.exp (t * (f x - m))) :=
      boxProbExpect_mono hlt hW ((continuous_const.mul hh).add continuous_const) hcA
        (fun _ _ ↦ Real.add_one_le_exp _)
    rw [boxProbExpect_add (φ := fun x ↦ t * (f x - m)) (ψ := fun _ ↦ (1 : ℝ)) hW
        (continuous_const.mul hh) continuous_const,
      boxProbExpect_const_mul (φ := fun x ↦ f x - m) hW hh t, hmean, mul_zero, zero_add,
      boxProbExpect_const hlt hW, ← hA] at h1
    exact h1
  have hB1 : 1 ≤ B := by
    have h1 : boxProbExpect D a b W (fun x ↦ (-t) * (f x - m) + 1) ≤
        boxProbExpect D a b W (fun x ↦ Real.exp (-(t * (f x - m)))) :=
      boxProbExpect_mono hlt hW ((continuous_const.mul hh).add continuous_const) hcB
        (fun x _ ↦ by
          have h2 := Real.add_one_le_exp (-(t * (f x - m)))
          have e : (-t) * (f x - m) + 1 = -(t * (f x - m)) + 1 := by ring
          rw [e]; exact h2)
    rw [boxProbExpect_add (φ := fun x ↦ (-t) * (f x - m)) (ψ := fun _ ↦ (1 : ℝ)) hW
        (continuous_const.mul hh) continuous_const,
      boxProbExpect_const_mul (φ := fun x ↦ f x - m) hW hh (-t), hmean, mul_zero, zero_add,
      boxProbExpect_const hlt hW, ← hB] at h1
    exact h1
  have hAB : 2 + t ^ 2 * boxProbExpect D a b W (fun x ↦ (f x - m) ^ 2) ≤ A + B := by
    have h1 : boxProbExpect D a b W (fun x ↦ 2 + t ^ 2 * (f x - m) ^ 2) ≤
        boxProbExpect D a b W
          (fun x ↦ Real.exp (t * (f x - m)) + Real.exp (-(t * (f x - m)))) :=
      boxProbExpect_mono hlt hW (continuous_const.add (continuous_const.mul (hh.pow 2)))
        (hcA.add hcB) (fun x _ ↦ by
          have h2 := two_add_sq_le_exp_add_exp_neg (t * (f x - m))
          have e : (t * (f x - m)) ^ 2 = t ^ 2 * (f x - m) ^ 2 := by ring
          rw [e] at h2; exact h2)
    rw [boxProbExpect_add (φ := fun _ ↦ (2 : ℝ)) (ψ := fun x ↦ t ^ 2 * (f x - m) ^ 2) hW
        continuous_const (continuous_const.mul (hh.pow 2)),
      boxProbExpect_const hlt hW,
      boxProbExpect_const_mul (φ := fun x ↦ (f x - m) ^ 2) hW (hh.pow 2) (t ^ 2),
      boxProbExpect_add (φ := fun x ↦ Real.exp (t * (f x - m)))
        (ψ := fun x ↦ Real.exp (-(t * (f x - m)))) hW hcA hcB, ← hA, ← hB] at h1
    exact h1
  have hmul : A + B - 1 ≤ A * B := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hA1) (sub_nonneg.mpr hB1)]
  linarith

/-- **`SNLF1` (`boxProbExpect_mean_response_sq_le_of_semiNorm`).**
    Two-density mean response bound with respect to any non-negative functional `q`:
    `(E_{W'} g - E_W g)^2 ≤ (L_g^2 / κ) * (exp (L_b^2 / κ') - 1)`. -/
theorem boxProbExpect_mean_response_sq_le_of_semiNorm {D : ℕ} {a b κ κ' L_g L_b : ℝ}
    (hlt : a < b) (hκ : 0 < κ) (hκ' : 0 < κ') (_hLg : 0 ≤ L_g) (_hLb : 0 ≤ L_b)
    {q : (Fin D → ℝ) → ℝ} (hq : ∀ v : Fin D → ℝ, 0 ≤ q v)
    {W W' g : (Fin D → ℝ) → ℝ}
    (hW : Continuous W) (hW' : Continuous W') (hg : Continuous g)
    (hW_sc : MidConvexSemiNormOn D a b q W κ)
    (hW'_sc : MidConvexSemiNormOn D a b q W' κ')
    (hg_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |g x - g y| ≤ L_g * Real.sqrt (q (fun i ↦ x i - y i)))
    (hb_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |(W' x - W x) - (W' y - W y)| ≤ L_b * Real.sqrt (q (fun i ↦ x i - y i))) :
    (boxProbExpect D a b W' g - boxProbExpect D a b W g) ^ 2 ≤
      L_g ^ 2 / κ * (Real.exp (L_b ^ 2 / κ') - 1) := by
  have hbf : Continuous fun x : Fin D → ℝ ↦ W' x - W x := hW'.sub hW
  have he : Continuous fun x : Fin D → ℝ ↦ Real.exp (-(W' x - W x)) :=
    Real.continuous_exp.comp hbf.neg
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = boxProbExpect D a b W g := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ,
      r = boxProbExpect D a b W (fun x ↦ Real.exp (-(W' x - W x))) := ⟨_, rfl⟩
  have hr_pos : 0 < r := by
    rw [hr]
    exact boxProbExpect_pos hlt hW he (fun _ _ ↦ Real.exp_pos _)
  have hgm : Continuous fun x : Fin D → ℝ ↦ g x - m := hg.sub continuous_const
  have her : Continuous fun x : Fin D → ℝ ↦ Real.exp (-(W' x - W x)) - r :=
    he.sub continuous_const
  have hmean : boxProbExpect D a b W (fun x ↦ g x - m) = 0 := by
    rw [boxProbExpect_sub hW hg continuous_const, boxProbExpect_const hlt hW, ← hm, sub_self]
  have hdiff : boxProbExpect D a b W' g - m =
      boxProbExpect D a b W (fun x ↦ (g x - m) * Real.exp (-(W' x - W x))) / r := by
    have h1 : boxProbExpect D a b W' (fun x ↦ g x - m) = boxProbExpect D a b W' g - m := by
      rw [boxProbExpect_sub hW' hg continuous_const, boxProbExpect_const hlt hW']
    rw [← h1, boxProbExpect_tilt hlt hW (W' := W') (φ := fun x ↦ g x - m), ← hr]
  have hN : boxProbExpect D a b W (fun x ↦ (g x - m) * Real.exp (-(W' x - W x))) =
      boxProbExpect D a b W (fun x ↦ (g x - m) * (Real.exp (-(W' x - W x)) - r)) := by
    have hsplit : (fun x : Fin D → ℝ ↦ (g x - m) * Real.exp (-(W' x - W x))) =
        fun x ↦ (g x - m) * (Real.exp (-(W' x - W x)) - r) + r * (g x - m) := by
      funext x; ring
    rw [hsplit,
      boxProbExpect_add (φ := fun x ↦ (g x - m) * (Real.exp (-(W' x - W x)) - r))
        (ψ := fun x ↦ r * (g x - m)) hW (hgm.mul her) (continuous_const.mul hgm),
      boxProbExpect_const_mul (φ := fun x ↦ g x - m) hW hgm r, hmean, mul_zero, add_zero]
  have hX : boxProbExpect D a b W' g - boxProbExpect D a b W g =
      boxProbExpect D a b W (fun x ↦ (g x - m) * (Real.exp (-(W' x - W x)) - r)) / r := by
    rw [← hm, hdiff, hN]
  have hCS := boxProbExpect_mul_sq_le hlt hW hgm her
  have hVar : boxProbExpect D a b W (fun x ↦ (g x - m) ^ 2) ≤ L_g ^ 2 / κ := by
    rw [boxProbExpect_centered_sq hlt hW hg m hm, hm]
    exact boxProbExpect_variance_le_of_semiNorm hlt hκ _hLg hq hW hg hW_sc hg_lip
  have hVar0 : 0 ≤ boxProbExpect D a b W (fun x ↦ (g x - m) ^ 2) :=
    boxProbExpect_nonneg hlt hW (hgm.pow 2) (fun _ _ ↦ sq_nonneg _)
  have hE2 := boxProbExpect_centered_sq hlt hW he r hr
  have hT1 : boxProbExpect D a b W' (fun x ↦ Real.exp (-(W' x - W x))) =
      boxProbExpect D a b W (fun x ↦ Real.exp (-(W' x - W x)) ^ 2) / r := by
    rw [boxProbExpect_tilt hlt hW (W' := W') (φ := fun x ↦ Real.exp (-(W' x - W x))), ← hr]
    have hsq : (fun x : Fin D → ℝ ↦ Real.exp (-(W' x - W x)) * Real.exp (-(W' x - W x))) =
        fun x ↦ Real.exp (-(W' x - W x)) ^ 2 := by
      funext x; rw [sq]
    rw [hsq]
  have hT2 : boxProbExpect D a b W' (fun x ↦ Real.exp (W' x - W x)) = 1 / r := by
    rw [boxProbExpect_tilt hlt hW (W' := W') (φ := fun x ↦ Real.exp (W' x - W x)), ← hr]
    have hone : (fun x : Fin D → ℝ ↦ Real.exp (W' x - W x) * Real.exp (-(W' x - W x))) =
        fun _ ↦ (1 : ℝ) := by
      funext x; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hone, boxProbExpect_const hlt hW]
  have hq'_nn : ∀ d : Fin D → ℝ, 0 ≤ κ' * q d := fun d ↦ mul_nonneg hκ'.le (hq d)
  have hW'_fib : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      W' (fun i ↦ (x i + y i) / 2) ≤
        (W' x + W' y) / 2 - (κ' * q (fun i ↦ x i - y i)) / 8 := by
    intro x y hx hy
    have hsc := hW'_sc x y hx hy
    have heq : (κ' * q (fun i ↦ x i - y i)) / 8 = (κ' / 8) * q (fun i ↦ x i - y i) := by ring
    rw [heq]; exact hsc
  have hb_sq : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      ((W' x - W x) - (W' y - W y)) ^ 2 ≤
        (L_b ^ 2 / κ') * (κ' * q (fun i ↦ x i - y i)) := by
    intro x y hx hy
    have hlip := hb_lip x y hx hy
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hlip 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (hq _)] at hsq
    have hrhs : (L_b ^ 2 / κ') * (κ' * q (fun i ↦ x i - y i)) =
        L_b ^ 2 * q (fun i ↦ x i - y i) := by
      field_simp [hκ'.ne']
    rw [hrhs]; exact hsq
  have hM := (maurey_box_gaugeForm_subgaussian_mgf D hlt
    (div_nonneg (sq_nonneg L_b) hκ'.le) hq'_nn hW' hbf hW'_fib hb_sq 1).1
  simp only [one_mul, one_pow, mul_one] at hM
  rw [hT2, hT1] at hM
  have he1 : 1 ≤ Real.exp (L_b ^ 2 / κ') :=
    Real.one_le_exp (div_nonneg (sq_nonneg L_b) hκ'.le)
  exact response_algebra hr_pos hX hCS hVar0 hVar hE2 hM he1

/-- **`SNLF1` (`boxProbExpect_mean_response_le_of_family_semiNorm`).**
    Along a family `W s`, `s ∈ [0, 1]`, of densities with `q`-modulus `κ > 0` and
    `PathCrossSemiNormLipOn D a b q W ℓ`, the mean of any `q`-Lipschitz `g` moves by at most
    `L_g * ℓ / κ`. -/
theorem boxProbExpect_mean_response_le_of_family_semiNorm {D : ℕ} {a b κ L_g ℓ : ℝ}
    (hlt : a < b) (hκ : 0 < κ) (hLg : 0 ≤ L_g) (hℓ : 0 ≤ ℓ)
    {q : (Fin D → ℝ) → ℝ} (hq : ∀ v : Fin D → ℝ, 0 ≤ q v)
    {W : ℝ → (Fin D → ℝ) → ℝ} {g : (Fin D → ℝ) → ℝ}
    (hW : ∀ s ∈ Set.Icc (0 : ℝ) 1, Continuous (W s)) (hg : Continuous g)
    (hW_sc : ∀ s ∈ Set.Icc (0 : ℝ) 1, MidConvexSemiNormOn D a b q (W s) κ)
    (hg_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |g x - g y| ≤ L_g * Real.sqrt (q (fun i ↦ x i - y i)))
    (hcross : PathCrossSemiNormLipOn D a b q W ℓ) :
    |boxProbExpect D a b (W 1) g - boxProbExpect D a b (W 0) g| ≤ L_g * ℓ / κ := by
  have hN : ∀ N : ℕ, 0 < N →
      (boxProbExpect D a b (W 1) g - boxProbExpect D a b (W 0) g) ^ 2 ≤
        (N : ℝ) ^ 2 * (L_g ^ 2 / κ * (Real.exp ((ℓ * (1 / (N : ℝ))) ^ 2 / κ) - 1)) := by
    intro N hNpos
    have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
    obtain ⟨σ2, hσ2⟩ : ∃ σ2 : ℝ,
        σ2 = L_g ^ 2 / κ * (Real.exp ((ℓ * (1 / (N : ℝ))) ^ 2 / κ) - 1) := ⟨_, rfl⟩
    have hσ0 : 0 ≤ σ2 := by
      rw [hσ2]
      refine mul_nonneg (div_nonneg (sq_nonneg _) hκ.le) ?_
      have h := Real.one_le_exp (div_nonneg (sq_nonneg (ℓ * (1 / (N : ℝ)))) hκ.le)
      linarith
    have hs_mem : ∀ i : ℕ, i ≤ N → ((i : ℝ) / N) ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦
      ⟨div_nonneg (Nat.cast_nonneg i) hNr.le, (div_le_one hNr).mpr (by exact_mod_cast hi)⟩
    have hstep : ∀ i ∈ Finset.range N,
        |boxProbExpect D a b (W (((i + 1 : ℕ) : ℝ) / N)) g -
          boxProbExpect D a b (W ((i : ℝ) / N)) g| ≤ Real.sqrt σ2 := by
      intro i hi
      have hiN : i < N := Finset.mem_range.mp hi
      have h0 := hs_mem i hiN.le
      have h1 := hs_mem (i + 1) hiN
      have hgap : |((i + 1 : ℕ) : ℝ) / N - (i : ℝ) / N| = 1 / (N : ℝ) := by
        have e : ((i + 1 : ℕ) : ℝ) / N - (i : ℝ) / N = 1 / (N : ℝ) := by push_cast; ring
        rw [e, abs_of_pos (one_div_pos.mpr hNr)]
      refine Real.abs_le_sqrt ?_
      rw [hσ2]
      refine boxProbExpect_mean_response_sq_le_of_semiNorm hlt hκ hκ hLg
        (mul_nonneg hℓ (one_div_pos.mpr hNr).le) hq
        (hW _ h0) (hW _ h1) hg (hW_sc _ h0) (hW_sc _ h1) hg_lip (fun x y hx hy ↦ ?_)
      have hc := hcross _ h0 _ h1 x y hx hy
      rwa [hgap] at hc
    have htel := Finset.sum_range_sub
      (fun i : ℕ ↦ boxProbExpect D a b (W ((i : ℝ) / N)) g) N
    simp only [Nat.cast_zero, zero_div, div_self hNr.ne'] at htel
    have habs : |boxProbExpect D a b (W 1) g - boxProbExpect D a b (W 0) g| ≤
        N * Real.sqrt σ2 := by
      rw [← htel]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hstep).trans ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsq : (boxProbExpect D a b (W 1) g - boxProbExpect D a b (W 0) g) ^ 2 ≤
        (N * Real.sqrt σ2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [mul_pow, Real.sq_sqrt hσ0, hσ2] at hsq
    exact hsq
  have hc0 : 0 ≤ ℓ ^ 2 / κ := div_nonneg (sq_nonneg ℓ) hκ.le
  have hfinal : (boxProbExpect D a b (W 1) g - boxProbExpect D a b (W 0) g) ^ 2 ≤
      L_g ^ 2 / κ * (ℓ ^ 2 / κ) := by
    obtain ⟨X, hX⟩ : ∃ X : ℝ,
        X = (boxProbExpect D a b (W 1) g - boxProbExpect D a b (W 0) g) ^ 2 := ⟨_, rfl⟩
    rw [← hX]
    have hX0 : 0 ≤ X := by rw [hX]; exact sq_nonneg _
    refine le_of_not_gt fun hgt ↦ ?_
    have hgap : 0 < X - L_g ^ 2 / κ * (ℓ ^ 2 / κ) := by linarith
    have hterm0 : 0 ≤ X * (ℓ ^ 2 / κ) / (X - L_g ^ 2 / κ * (ℓ ^ 2 / κ)) :=
      div_nonneg (mul_nonneg hX0 hc0) hgap.le
    obtain ⟨N, hNbig⟩ := exists_nat_gt
      (ℓ ^ 2 / κ + X * (ℓ ^ 2 / κ) / (X - L_g ^ 2 / κ * (ℓ ^ 2 / κ)) + 1)
    have hN1 : (1 : ℝ) ≤ N := by linarith
    have hNr : (0 : ℝ) < N := by linarith
    have hNpos : 0 < N := by exact_mod_cast hNr
    have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := pow_pos hNr 2
    have hNsq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hlarge : ℓ ^ 2 / κ < (N : ℝ) ^ 2 := by linarith
    have hstepN : X ≤ (N : ℝ) ^ 2 *
        (L_g ^ 2 / κ * (Real.exp (ℓ ^ 2 / κ / (N : ℝ) ^ 2) - 1)) := by
      rw [hX]
      have hN' := hN N hNpos
      have hu_eq : (ℓ * (1 / (N : ℝ))) ^ 2 / κ = ℓ ^ 2 / κ / (N : ℝ) ^ 2 := by ring
      rwa [hu_eq] at hN'
    have h := mul_one_sub_le_of_steps (div_nonneg (sq_nonneg L_g) hκ.le) hN2 hlarge hstepN
    have h6 : X * (ℓ ^ 2 / κ) / (X - L_g ^ 2 / κ * (ℓ ^ 2 / κ)) < (N : ℝ) := by linarith
    have h6a := (div_lt_iff₀ hgap).mp h6
    have h6b : (N : ℝ) * (X - L_g ^ 2 / κ * (ℓ ^ 2 / κ)) ≤
        (N : ℝ) ^ 2 * (X - L_g ^ 2 / κ * (ℓ ^ 2 / κ)) :=
      mul_le_mul_of_nonneg_right hNsq hgap.le
    have h6c := lt_of_lt_of_le h6a h6b
    have h5 : X * (ℓ ^ 2 / κ) / (N : ℝ) ^ 2 < X - L_g ^ 2 / κ * (ℓ ^ 2 / κ) := by
      rw [div_lt_iff₀ hN2, mul_comm (X - L_g ^ 2 / κ * (ℓ ^ 2 / κ)) ((N : ℝ) ^ 2)]
      exact h6c
    have h7 : X * (1 - ℓ ^ 2 / κ / (N : ℝ) ^ 2) =
        X - X * (ℓ ^ 2 / κ) / (N : ℝ) ^ 2 := by ring
    rw [h7] at h
    linarith
  have hA2 : L_g ^ 2 / κ * (ℓ ^ 2 / κ) = (L_g * ℓ / κ) ^ 2 := by ring
  rw [hA2] at hfinal
  exact abs_le_of_sq_le_sq hfinal (div_nonneg (mul_nonneg hLg hℓ) hκ.le)

/-- One step in `s` of the mixed difference of `boxFreeEnergy` under a semi-norm `q`. -/
theorem boxFreeEnergy_mixed_step_le_of_semiNorm {D : ℕ} {a b κ ℓ₁ ℓ₂ m : ℝ}
    (hlt : a < b) (hκ : 0 < κ) (hℓ₁ : 0 ≤ ℓ₁) (hℓ₂ : 0 ≤ ℓ₂)
    {q : (Fin D → ℝ) → ℝ} (hq : ∀ v : Fin D → ℝ, 0 ≤ q v)
    {Φ : ℝ → ℝ → (Fin D → ℝ) → ℝ}
    (hc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (Φ s t))
    (hsc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      MidConvexSemiNormOn D a b q (Φ s t) κ)
    (h1 : PathCrossSemiNormLipOn D a b q (fun s ↦ Φ s 0) ℓ₁)
    (h2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, PathCrossSemiNormLipOn D a b q (Φ s) ℓ₂)
    (h3 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, ∀ x : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) →
      (Φ s' 1 x - Φ s 1 x) - (Φ s' 0 x - Φ s 0 x) ≤ m * |s' - s|)
    {s s' : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hs' : s' ∈ Set.Icc (0 : ℝ) 1) :
    (boxFreeEnergy D a b (Φ s' 1) - boxFreeEnergy D a b (Φ s 1)) -
        (boxFreeEnergy D a b (Φ s' 0) - boxFreeEnergy D a b (Φ s 0)) ≤
      m * |s' - s| + ℓ₁ * |s' - s| * ℓ₂ / κ +
        ℓ₁ * |s' - s| * (ℓ₁ * |s' - s|) / κ := by
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hd1 : Continuous fun x : Fin D → ℝ ↦ Φ s' 1 x - Φ s 1 x :=
    (hc s' hs' 1 h11).sub (hc s hs 1 h11)
  have hd0 : Continuous fun x : Fin D → ℝ ↦ Φ s' 0 x - Φ s 0 x :=
    (hc s' hs' 0 h01).sub (hc s hs 0 h01)
  have hL : 0 ≤ ℓ₁ * |s' - s| := mul_nonneg hℓ₁ (abs_nonneg _)
  have hup := boxFreeEnergy_sub_le hlt (hc s hs 1 h11) (hc s' hs' 1 h11)
  have hlow := le_boxFreeEnergy_sub hlt (hc s hs 0 h01) (hc s' hs' 0 h01)
  have ht1 : boxProbExpect D a b (Φ s 1) (fun x ↦ Φ s' 1 x - Φ s 1 x) ≤
      boxProbExpect D a b (Φ s 1) (fun x ↦ Φ s' 0 x - Φ s 0 x) + m * |s' - s| := by
    have h := boxProbExpect_mono (φ := fun x ↦ Φ s' 1 x - Φ s 1 x)
      (ψ := fun x ↦ (Φ s' 0 x - Φ s 0 x) + m * |s' - s|) hlt (hc s hs 1 h11) hd1
      (hd0.add continuous_const) (fun x hx ↦ by
        have h4 := h3 s hs s' hs' x hx
        linarith)
    rw [boxProbExpect_add (φ := fun x ↦ Φ s' 0 x - Φ s 0 x) (ψ := fun _ ↦ m * |s' - s|)
        (hc s hs 1 h11) hd0 continuous_const,
      boxProbExpect_const hlt (hc s hs 1 h11)] at h
    exact h
  have ht2 : |boxProbExpect D a b (Φ s 1) (fun x ↦ Φ s' 0 x - Φ s 0 x) -
      boxProbExpect D a b (Φ s 0) (fun x ↦ Φ s' 0 x - Φ s 0 x)| ≤
      ℓ₁ * |s' - s| * ℓ₂ / κ :=
    boxProbExpect_mean_response_le_of_family_semiNorm hlt hκ hL hℓ₂ hq (W := Φ s)
      (g := fun x ↦ Φ s' 0 x - Φ s 0 x) (fun u hu ↦ hc s hs u hu) hd0
      (fun u hu ↦ hsc s hs u hu) (h1 s hs s' hs') (h2 s hs)
  have hmem : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      s + u * (s' - s) ∈ Set.Icc (0 : ℝ) 1 := fun u hu ↦ by
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) hs.1, mul_nonneg hu.1 hs'.1]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hs.2),
        mul_nonneg hu.1 (sub_nonneg.mpr hs'.2)]
  have ht3 : |boxProbExpect D a b (Φ (s + 1 * (s' - s)) 0) (fun x ↦ Φ s' 0 x - Φ s 0 x) -
      boxProbExpect D a b (Φ (s + 0 * (s' - s)) 0) (fun x ↦ Φ s' 0 x - Φ s 0 x)| ≤
      ℓ₁ * |s' - s| * (ℓ₁ * |s' - s|) / κ :=
    boxProbExpect_mean_response_le_of_family_semiNorm hlt hκ hL hL hq
      (W := fun u ↦ Φ (s + u * (s' - s)) 0) (g := fun x ↦ Φ s' 0 x - Φ s 0 x)
      (fun u hu ↦ hc _ (hmem u hu) 0 h01) hd0 (fun u hu ↦ hsc _ (hmem u hu) 0 h01)
      (h1 s hs s' hs') (fun u hu u' hu' x y hx hy ↦ by
        have h := h1 _ (hmem u hu) _ (hmem u' hu') x y hx hy
        have e : s + u' * (s' - s) - (s + u * (s' - s)) = (u' - u) * (s' - s) := by ring
        rw [e, abs_mul] at h
        have e2 : ℓ₁ * (|u' - u| * |s' - s|) = ℓ₁ * |s' - s| * |u' - u| := by ring
        rw [e2] at h; exact h)
  have e1 : s + 1 * (s' - s) = s' := by ring
  have e0 : s + 0 * (s' - s) = s := by ring
  rw [e1, e0] at ht3
  have h2' := (abs_le.mp ht2).2
  have h3' := (abs_le.mp ht3).1
  linarith

/-- One-sided mixed difference bound of `boxFreeEnergy` over `[0, 1]^2` under `q`. -/
theorem boxFreeEnergy_mixed_difference_le_of_semiNorm {D : ℕ} {a b κ ℓ₁ ℓ₂ m : ℝ}
    (hlt : a < b) (hκ : 0 < κ) (hℓ₁ : 0 ≤ ℓ₁) (hℓ₂ : 0 ≤ ℓ₂)
    {q : (Fin D → ℝ) → ℝ} (hq : ∀ v : Fin D → ℝ, 0 ≤ q v)
    {Φ : ℝ → ℝ → (Fin D → ℝ) → ℝ}
    (hc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (Φ s t))
    (hsc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      MidConvexSemiNormOn D a b q (Φ s t) κ)
    (h1 : PathCrossSemiNormLipOn D a b q (fun s ↦ Φ s 0) ℓ₁)
    (h2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, PathCrossSemiNormLipOn D a b q (Φ s) ℓ₂)
    (h3 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, ∀ x : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) →
      (Φ s' 1 x - Φ s 1 x) - (Φ s' 0 x - Φ s 0 x) ≤ m * |s' - s|) :
    (boxFreeEnergy D a b (Φ 1 1) - boxFreeEnergy D a b (Φ 0 1)) -
        (boxFreeEnergy D a b (Φ 1 0) - boxFreeEnergy D a b (Φ 0 0)) ≤
      m + ℓ₁ * ℓ₂ / κ := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ,
      M = (boxFreeEnergy D a b (Φ 1 1) - boxFreeEnergy D a b (Φ 0 1)) -
        (boxFreeEnergy D a b (Φ 1 0) - boxFreeEnergy D a b (Φ 0 0)) := ⟨_, rfl⟩
  rw [← hM]
  have hNb : ∀ N : ℕ, 0 < N →
      M ≤ m + ℓ₁ * ℓ₂ / κ + ℓ₁ ^ 2 / κ * (1 / (N : ℝ)) := by
    intro N hNpos
    rw [hM]
    have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
    obtain ⟨h, hh⟩ : ∃ h : ℝ, h = 1 / (N : ℝ) := ⟨_, rfl⟩
    have hNh : (N : ℝ) * h = 1 := by rw [hh]; exact mul_one_div_cancel hNr.ne'
    have hs_mem : ∀ i : ℕ, i ≤ N → ((i : ℝ) / N) ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦
      ⟨div_nonneg (Nat.cast_nonneg i) hNr.le, (div_le_one hNr).mpr (by exact_mod_cast hi)⟩
    have hstep : ∀ i ∈ Finset.range N,
        (boxFreeEnergy D a b (Φ (((i + 1 : ℕ) : ℝ) / N) 1) -
            boxFreeEnergy D a b (Φ ((i : ℝ) / N) 1)) -
          (boxFreeEnergy D a b (Φ (((i + 1 : ℕ) : ℝ) / N) 0) -
            boxFreeEnergy D a b (Φ ((i : ℝ) / N) 0)) ≤
        m * h + ℓ₁ * h * ℓ₂ / κ + ℓ₁ * h * (ℓ₁ * h) / κ := by
      intro i hi
      have hiN : i < N := Finset.mem_range.mp hi
      have hst := boxFreeEnergy_mixed_step_le_of_semiNorm hlt hκ hℓ₁ hℓ₂ hq hc hsc h1 h2 h3
        (hs_mem i hiN.le) (hs_mem (i + 1) hiN)
      have hgap : |((i + 1 : ℕ) : ℝ) / N - (i : ℝ) / N| = h := by
        have e : ((i + 1 : ℕ) : ℝ) / N - (i : ℝ) / N = 1 / (N : ℝ) := by push_cast; ring
        rw [e, abs_of_pos (one_div_pos.mpr hNr), hh]
      rwa [hgap] at hst
    have htel1 := Finset.sum_range_sub
      (fun i : ℕ ↦ boxFreeEnergy D a b (Φ ((i : ℝ) / N) 1)) N
    have htel0 := Finset.sum_range_sub
      (fun i : ℕ ↦ boxFreeEnergy D a b (Φ ((i : ℝ) / N) 0)) N
    simp only [Nat.cast_zero, zero_div, div_self hNr.ne'] at htel1 htel0
    have hsum := Finset.sum_le_sum hstep
    rw [Finset.sum_sub_distrib, htel1, htel0, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hsum
    have e : (N : ℝ) * (m * h + ℓ₁ * h * ℓ₂ / κ + ℓ₁ * h * (ℓ₁ * h) / κ) =
        m * ((N : ℝ) * h) + ℓ₁ * ℓ₂ / κ * ((N : ℝ) * h) +
          ℓ₁ ^ 2 / κ * h * ((N : ℝ) * h) := by ring
    rw [e, hNh, mul_one, mul_one, mul_one, hh] at hsum
    exact hsum
  refine le_of_not_gt fun hgt ↦ ?_
  have hgap : 0 < M - (m + ℓ₁ * ℓ₂ / κ) := by linarith
  have he0 : 0 ≤ ℓ₁ ^ 2 / κ := div_nonneg (sq_nonneg _) hκ.le
  obtain ⟨N, hNbig⟩ := exists_nat_gt (ℓ₁ ^ 2 / κ / (M - (m + ℓ₁ * ℓ₂ / κ)) + 1)
  have hq0 : 0 ≤ ℓ₁ ^ 2 / κ / (M - (m + ℓ₁ * ℓ₂ / κ)) := div_nonneg he0 hgap.le
  have hNr : (0 : ℝ) < N := by linarith
  have hNpos : 0 < N := by exact_mod_cast hNr
  have hb := hNb N hNpos
  have h2 : ℓ₁ ^ 2 / κ / (M - (m + ℓ₁ * ℓ₂ / κ)) < N := by linarith
  have h3 := (div_lt_iff₀ hgap).mp h2
  have h4 : ℓ₁ ^ 2 / κ * (1 / (N : ℝ)) < M - (m + ℓ₁ * ℓ₂ / κ) := by
    rw [mul_one_div, div_lt_iff₀ hNr, mul_comm (M - (m + ℓ₁ * ℓ₂ / κ)) (N : ℝ)]
    exact h3
  linarith

/-- **`SNLF1` (`boxFreeEnergy_abs_mixed_difference_le_of_semiNorm`).**
    Two-sided mixed second-difference bound of `boxFreeEnergy` over `[0, 1]^2` under any
    non-negative functional `q`:
    `|(F (Φ 1 1) - F (Φ 0 1)) - (F (Φ 1 0) - F (Φ 0 0))| ≤ m + ℓ₁ * ℓ₂ / κ`. -/
theorem boxFreeEnergy_abs_mixed_difference_le_of_semiNorm {D : ℕ} {a b κ ℓ₁ ℓ₂ m : ℝ}
    (hlt : a < b) (hκ : 0 < κ) (hℓ₁ : 0 ≤ ℓ₁) (hℓ₂ : 0 ≤ ℓ₂)
    {q : (Fin D → ℝ) → ℝ} (hq : ∀ v : Fin D → ℝ, 0 ≤ q v)
    {Φ : ℝ → ℝ → (Fin D → ℝ) → ℝ}
    (hc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (Φ s t))
    (hsc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      MidConvexSemiNormOn D a b q (Φ s t) κ)
    (h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, PathCrossSemiNormLipOn D a b q (fun s ↦ Φ s t) ℓ₁)
    (h2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, PathCrossSemiNormLipOn D a b q (Φ s) ℓ₂)
    (h3 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, ∀ x : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) →
      |(Φ s' 1 x - Φ s 1 x) - (Φ s' 0 x - Φ s 0 x)| ≤ m * |s' - s|) :
    |(boxFreeEnergy D a b (Φ 1 1) - boxFreeEnergy D a b (Φ 0 1)) -
        (boxFreeEnergy D a b (Φ 1 0) - boxFreeEnergy D a b (Φ 0 0))| ≤
      m + ℓ₁ * ℓ₂ / κ := by
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hup := boxFreeEnergy_mixed_difference_le_of_semiNorm (m := m)
    hlt hκ hℓ₁ hℓ₂ hq hc hsc
    (h1 0 h01) h2 (fun s hs s' hs' x hx ↦ (abs_le.mp (h3 s hs s' hs' x hx)).2)
  have hrev : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) ∈ Set.Icc (0 : ℝ) 1 := fun t ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have e1 : (1 : ℝ) - 1 = 0 := sub_self 1
  have e0 : (1 : ℝ) - 0 = 1 := sub_zero 1
  have hdown := boxFreeEnergy_mixed_difference_le_of_semiNorm (m := m) hlt hκ hℓ₁ hℓ₂ hq
    (Φ := fun s t ↦ Φ s (1 - t))
    (fun s hs t ht ↦ hc s hs _ (hrev t ht)) (fun s hs t ht ↦ hsc s hs _ (hrev t ht))
    (h1 _ (hrev 0 h01))
    (fun s hs t ht t' ht' x y hx hy ↦ by
      have h := h2 s hs _ (hrev t ht) _ (hrev t' ht') x y hx hy
      have e : 1 - t' - (1 - t) = -(t' - t) := by ring
      rw [e, abs_neg] at h; exact h)
    (fun s hs s' hs' x hx ↦ by
      have h := (abs_le.mp (h3 s hs s' hs' x hx)).1
      rw [e1, e0]; linarith)
  rw [e1, e0] at hdown
  rw [abs_le]
  constructor <;> linarith

/-!
## Section 2 (`SNLF2`): One-Layer Variable-Dimension Semi-Norm Schur Modulus and Contraction
-/

/-- A non-negative `2`-homogeneous functional on `Fin D → ℝ` (degenerate kernel directions
    `q v = 0` allowed). -/
def IsQuadSemiNormOn (D : ℕ) (q : (Fin D → ℝ) → ℝ) : Prop :=
  (∀ v : Fin D → ℝ, 0 ≤ q v) ∧
  (∀ (c : ℝ) (v : Fin D → ℝ), q (fun i ↦ c * v i) = c ^ 2 * q v)

/-- The Euclidean sum of squares is a quadratic semi-norm. -/
theorem isQuadSemiNormOn_eucl (D : ℕ) :
    IsQuadSemiNormOn D (fun v : Fin D → ℝ ↦ ∑ i : Fin D, (v i) ^ 2) :=
  ⟨fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _,
   fun c v ↦ by
     rw [Finset.mul_sum]
     exact Finset.sum_congr rfl fun _ _ ↦ by ring⟩

/-- Reversing a difference preserves a `2`-homogeneous functional. -/
theorem IsQuadSemiNormOn.map_neg_sub {D : ℕ} {q : (Fin D → ℝ) → ℝ}
    (hq : IsQuadSemiNormOn D q) (y y' : Fin D → ℝ) :
    q (fun j ↦ y' j - y j) = q (fun j ↦ y j - y' j) := by
  have heq : (fun j ↦ y' j - y j) = (fun j ↦ (-1 : ℝ) * (y j - y' j)) := by
    funext j; ring
  rw [heq, hq.2 (-1)]
  ring

/-- `√(q (c • v)) = |c| * √(q v)` for any `2`-homogeneous non-negative functional `q`. -/
theorem IsQuadSemiNormOn.sqrt_smul {D : ℕ} {q : (Fin D → ℝ) → ℝ}
    (hq : IsQuadSemiNormOn D q) (c : ℝ) (v : Fin D → ℝ) :
    Real.sqrt (q (fun j ↦ c * v j)) = |c| * Real.sqrt (q v) := by
  rw [hq.2 c v, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- **`SNLF2` (`midConvexSemiNormOn_boxFreeEnergy_of_layer`).**
    One-layer semi-norm Schur modulus across dimensions `D` and `D'`: if `x ↦ A y x + H₀ x` has
    `q_x`-modulus `κ > 0`, `y ↦ A y x` has `q_y`-modulus `m_y`, and `A` has `(q_y, q_x)`-cross
    constant `ℓ`, then `y ↦ boxFreeEnergy D a b (fun x ↦ A y x + H₀ x)` has `q_y`-modulus
    `m_y - ℓ^2 / κ`. -/
theorem midConvexSemiNormOn_boxFreeEnergy_of_layer {D D' : ℕ} {a b a' b' κ ℓ m_y : ℝ}
    (hlt : a < b) (hκ : 0 < κ) (_hℓ : 0 ≤ ℓ)
    {q_x : (Fin D → ℝ) → ℝ} {q_y : (Fin D' → ℝ) → ℝ}
    (hqx : ∀ v : Fin D → ℝ, 0 ≤ q_x v) (hqy : IsQuadSemiNormOn D' q_y)
    {A : (Fin D' → ℝ) → (Fin D → ℝ) → ℝ} {H₀ : (Fin D → ℝ) → ℝ}
    (hc : ∀ y : Fin D' → ℝ, (∀ j, y j ∈ Set.Icc a' b') →
      Continuous fun x ↦ A y x + H₀ x)
    (hsc : ∀ y : Fin D' → ℝ, (∀ j, y j ∈ Set.Icc a' b') →
      MidConvexSemiNormOn D a b q_x (fun x ↦ A y x + H₀ x) κ)
    (hmy : ∀ y y' : Fin D' → ℝ,
      (∀ j, y j ∈ Set.Icc a' b') → (∀ j, y' j ∈ Set.Icc a' b') →
      ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      A (fun j ↦ (y j + y' j) / 2) x ≤
        (A y x + A y' x) / 2 - (m_y / 8) * q_y (fun j ↦ y j - y' j))
    (hA : ∀ y y' : Fin D' → ℝ,
      (∀ j, y j ∈ Set.Icc a' b') → (∀ j, y' j ∈ Set.Icc a' b') →
      ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A y' x - A y x) - (A y' x' - A y x')| ≤
        ℓ * Real.sqrt (q_y (fun j ↦ y' j - y j)) * Real.sqrt (q_x (fun i ↦ x i - x' i))) :
    MidConvexSemiNormOn D' a' b' q_y
      (fun y ↦ boxFreeEnergy D a b (fun x ↦ A y x + H₀ x)) (m_y - ℓ ^ 2 / κ) := by
  intro y y' hy hy'
  have hym : ∀ j, (y j + y' j) / 2 ∈ Set.Icc a' b' := fun j ↦
    ⟨by linarith [(hy j).1, (hy' j).1], by linarith [(hy j).2, (hy' j).2]⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = q_y (fun j ↦ y j - y' j) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; exact hqy.1 _
  have hS_rev : q_y (fun j ↦ y' j - y j) = S := by
    rw [hqy.map_neg_sub y y', ← hS]
  have hq_fib_nn : ∀ dx : Fin D → ℝ, 0 ≤ κ * q_x dx :=
    fun dx ↦ mul_nonneg hκ.le (hqx dx)
  have hVs_nn : 0 ≤ (ℓ ^ 2 * S) / (4 * κ) :=
    div_nonneg (mul_nonneg (sq_nonneg ℓ) hS0) (by linarith)
  have h := boxMarginalNegLog_midpoint_defect_ge_of_gaugeForm hlt D (Y := Fin D' → ℝ)
    (Φ := fun x y ↦ A y x + H₀ x) (y := y) (y' := y') (ym := fun j ↦ (y j + y' j) / 2)
    (hc y hy) (hc y' hy') (hc _ hym) hq_fib_nn
    (V_s := (ℓ ^ 2 * S) / (4 * κ)) (d₀ := m_y / 8 * S) hVs_nn
    (fun x x' hx hx' ↦ by
      have hfib := hsc _ hym x x' hx hx'
      have heq : (κ * q_x (fun i ↦ x i - x' i)) / 8 =
          (κ / 8) * q_x (fun i ↦ x i - x' i) := by ring
      rw [heq]; exact hfib)
    (fun x x' hx hx' ↦ by
      have h1 := hA y y' hy hy' x x' hx hx'
      rw [hS_rev] at h1
      have habs : |((A y x + H₀ x - (A y' x + H₀ x)) / 2 -
          (A y x' + H₀ x' - (A y' x' + H₀ x')) / 2)| ≤
          (ℓ / 2) * Real.sqrt S * Real.sqrt (q_x (fun i ↦ x i - x' i)) := by
        have hid : (A y x + H₀ x - (A y' x + H₀ x)) / 2 -
            (A y x' + H₀ x' - (A y' x' + H₀ x')) / 2 =
            -((A y' x - A y x) - (A y' x' - A y x')) / 2 := by ring
        rw [hid, abs_div, abs_neg, abs_two]
        linarith
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hS0, Real.sq_sqrt (hqx _)] at hsq
      have hrhs : (ℓ ^ 2 * S) / (4 * κ) * (κ * q_x (fun i ↦ x i - x' i)) =
          (ℓ / 2) ^ 2 * S * q_x (fun i ↦ x i - x' i) := by
        field_simp [hκ.ne']; ring
      rw [hrhs]; exact hsq)
    (fun x hx ↦ by
      have h2 := hmy y y' hy hy' x hx
      rw [← hS] at h2
      linarith)
  have h' : boxFreeEnergy D a b (fun x ↦ A (fun j ↦ (y j + y' j) / 2) x + H₀ x) +
      (m_y / 8 * S - ((ℓ ^ 2 * S) / (4 * κ)) / 2) ≤
      (boxFreeEnergy D a b (fun x ↦ A y x + H₀ x) +
        boxFreeEnergy D a b (fun x ↦ A y' x + H₀ x)) / 2 := h
  rw [← hS]
  have e : (m_y - ℓ ^ 2 / κ) / 8 * S = m_y / 8 * S - ((ℓ ^ 2 * S) / (4 * κ)) / 2 := by ring
  rw [e]
  linarith

/-- **`SNLF2` (`pathCrossSemiNormLipOn_boxFreeEnergy_of_layer`).**
    One integrated layer multiplies the path cross-Lipschitz coupling by `ℓ / κ` across
    dimensions `D` and `D'` with semi-norms `q_x` and `q_y`. -/
theorem pathCrossSemiNormLipOn_boxFreeEnergy_of_layer {D D' : ℕ} {a b a' b' κ ℓ lam : ℝ}
    (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam)
    {q_x : (Fin D → ℝ) → ℝ} {q_y : (Fin D' → ℝ) → ℝ}
    (hqx : ∀ v : Fin D → ℝ, 0 ≤ q_x v) (hqy : IsQuadSemiNormOn D' q_y)
    {A : (Fin D' → ℝ) → (Fin D → ℝ) → ℝ} {H : ℝ → (Fin D → ℝ) → ℝ}
    (hc : ∀ y : Fin D' → ℝ, (∀ j, y j ∈ Set.Icc a' b') → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Continuous fun x ↦ A y x + H t x)
    (hsc : ∀ y : Fin D' → ℝ, (∀ j, y j ∈ Set.Icc a' b') → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      MidConvexSemiNormOn D a b q_x (fun x ↦ A y x + H t x) κ)
    (hA : ∀ y y' : Fin D' → ℝ,
      (∀ j, y j ∈ Set.Icc a' b') → (∀ j, y' j ∈ Set.Icc a' b') →
      ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A y' x - A y x) - (A y' x' - A y x')| ≤
        ℓ * Real.sqrt (q_y (fun j ↦ y' j - y j)) * Real.sqrt (q_x (fun i ↦ x i - x' i)))
    (hH : PathCrossSemiNormLipOn D a b q_x H lam) :
    PathCrossSemiNormLipOn D' a' b' q_y
      (fun t y ↦ boxFreeEnergy D a b (fun x ↦ A y x + H t x)) (ℓ * lam / κ) := by
  intro t ht t' ht' p p' hp hp'
  have hys : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ j, p' j + s * (p j - p' j) ∈ Set.Icc a' b' :=
    fun s hs j ↦ by
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr (hp' j).1),
          mul_nonneg hs.1 (sub_nonneg.mpr (hp j).1)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr (hp' j).2),
          mul_nonneg hs.1 (sub_nonneg.mpr (hp j).2)]
  have hts : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      t + τ * (t' - t) ∈ Set.Icc (0 : ℝ) 1 := fun τ hτ ↦ by
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hτ.2) ht.1, mul_nonneg hτ.1 ht'.1]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hτ.2) (sub_nonneg.mpr ht.2),
        mul_nonneg hτ.1 (sub_nonneg.mpr ht'.2)]
  have hY0 : 0 ≤ Real.sqrt (q_y (fun j ↦ p j - p' j)) := Real.sqrt_nonneg _
  have key := boxFreeEnergy_abs_mixed_difference_le_of_semiNorm (m := 0)
    (ℓ₁ := ℓ * Real.sqrt (q_y (fun j ↦ p j - p' j))) (ℓ₂ := lam * |t' - t|) hlt hκ
    (mul_nonneg hℓ hY0) (mul_nonneg hlam (abs_nonneg _)) hqx
    (Φ := fun s τ x ↦ A (fun j ↦ p' j + s * (p j - p' j)) x + H (t + τ * (t' - t)) x)
    (fun s hs τ hτ ↦ hc _ (hys s hs) _ (hts τ hτ))
    (fun s hs τ hτ ↦ hsc _ (hys s hs) _ (hts τ hτ))
    (fun τ _ s hs s' hs' x x' hx hx' ↦ by
      have h := hA _ _ (hys s hs) (hys s' hs') x x' hx hx'
      have e : (fun j : Fin D' ↦
          (p' j + s' * (p j - p' j)) - (p' j + s * (p j - p' j))) =
          (fun j ↦ (s' - s) * (p j - p' j)) := by funext j; ring
      rw [e, hqy.sqrt_smul] at h
      have e3 : ℓ * (|s' - s| * Real.sqrt (q_y (fun j ↦ p j - p' j))) =
          ℓ * Real.sqrt (q_y (fun j ↦ p j - p' j)) * |s' - s| := by ring
      rw [e3] at h
      exact (le_of_eq (by congr 1; ring)).trans h)
    (fun s _ τ hτ τ' hτ' x x' hx hx' ↦ by
      have h := hH _ (hts τ hτ) _ (hts τ' hτ') x x' hx hx'
      have e : t + τ' * (t' - t) - (t + τ * (t' - t)) = (τ' - τ) * (t' - t) := by ring
      rw [e, abs_mul] at h
      have e3 : lam * (|τ' - τ| * |t' - t|) = lam * |t' - t| * |τ' - τ| := by ring
      rw [e3] at h
      exact (le_of_eq (by congr 1; ring)).trans h)
    (fun s _ s' _ _ _ ↦ by
      rw [zero_mul (|s' - s|)]
      exact le_of_eq (by rw [abs_eq_zero]; ring))
  have hp1 : (fun j ↦ p' j + 1 * (p j - p' j)) = p := by funext j; ring
  have hq0 : (fun j ↦ p' j + 0 * (p j - p' j)) = p' := by funext j; ring
  have ht1 : t + 1 * (t' - t) = t' := by ring
  have ht0 : t + 0 * (t' - t) = t := by ring
  rw [hp1, hq0, ht1, ht0] at key
  exact (le_of_eq (by congr 1; ring)).trans (key.trans (le_of_eq (by ring)))

/-- Innermost response bound from `PathCrossSemiNormLipOn`. -/
theorem boxProbExpect_response_of_pathCrossSemiNormLipOn {D : ℕ} {a b κ L_g lam : ℝ}
    (hlt : a < b) (hκ : 0 < κ) (hLg : 0 ≤ L_g) (hlam : 0 ≤ lam)
    {q : (Fin D → ℝ) → ℝ} (hq : ∀ v : Fin D → ℝ, 0 ≤ q v)
    {A₀ g : (Fin D → ℝ) → ℝ} {H : ℝ → (Fin D → ℝ) → ℝ}
    (hc : ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous fun x ↦ A₀ x + H t x) (hg : Continuous g)
    (hsc : ∀ t ∈ Set.Icc (0 : ℝ) 1, MidConvexSemiNormOn D a b q (fun x ↦ A₀ x + H t x) κ)
    (hg_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |g x - g y| ≤ L_g * Real.sqrt (q (fun i ↦ x i - y i)))
    (hH : PathCrossSemiNormLipOn D a b q H lam) :
    |boxProbExpect D a b (fun x ↦ A₀ x + H 1 x) g -
        boxProbExpect D a b (fun x ↦ A₀ x + H 0 x) g| ≤ L_g * lam / κ :=
  boxProbExpect_mean_response_le_of_family_semiNorm hlt hκ hLg hlam hq
    (W := fun t x ↦ A₀ x + H t x) hc hg hsc hg_lip
    (fun t ht t' ht' x y hx hy ↦ by
      have h := hH t ht t' ht' x y hx hy
      exact (le_of_eq (by congr 1; ring)).trans h)

/-!
## Section 3 (`SNLF3`): Variable-Dimension `layeredExteriorV` / `flatLayeredDensity` Fading and
   Multi-Coordinate Isotropic-Breakdown Cure
-/

/-- Through `n` variable-dimension layers of `layeredExteriorV`, the path coupling in `q n` is
    `lam * (ℓ / κ)^n`. -/
theorem pathCrossSemiNormLipOn_layeredExteriorV {D : ℕ → ℕ} {a b κ ℓ lam : ℝ}
    (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam)
    {q : (k : ℕ) → (Fin (D k) → ℝ) → ℝ}
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} (n : ℕ)
    (hq : ∀ k ≤ n, IsQuadSemiNormOn (D k) (q k))
    (hc : ∀ k < n, ∀ y : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Continuous fun x ↦ A k y x + layeredExteriorV D a b A B k t x)
    (hsc : ∀ k < n, ∀ y : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
      MidConvexSemiNormOn (D k) a b (q k)
        (fun x ↦ A k y x + layeredExteriorV D a b A B k t x) κ)
    (hA : ∀ k < n, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) → ∀ x x' : Fin (D k) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (q (k + 1) (fun j ↦ y' j - y j)) *
          Real.sqrt (q k (fun i ↦ x i - x' i)))
    (hB : PathCrossSemiNormLipOn (D 0) a b (q 0) B lam) :
    PathCrossSemiNormLipOn (D n) a b (q n) (layeredExteriorV D a b A B n)
      (lam * (ℓ / κ) ^ n) := by
  induction n with
  | zero =>
      rw [pow_zero, mul_one]
      exact hB
  | succ n ih =>
      have ih' := ih (fun k hk ↦ hq k (Nat.le_succ_of_le hk))
        (fun k hk ↦ hc k (Nat.lt_succ_of_lt hk))
        (fun k hk ↦ hsc k (Nat.lt_succ_of_lt hk))
        (fun k hk ↦ hA k (Nat.lt_succ_of_lt hk))
      have hpos : 0 ≤ lam * (ℓ / κ) ^ n :=
        mul_nonneg hlam (pow_nonneg (div_nonneg hℓ hκ.le) n)
      have h := pathCrossSemiNormLipOn_boxFreeEnergy_of_layer (a' := a) (b' := b)
        hlt hκ hℓ hpos (hq n (Nat.le_succ n)).1 (hq (n + 1) le_rfl)
        (A := A n) (H := layeredExteriorV D a b A B n)
        (hc n (Nat.lt_succ_self n)) (hsc n (Nat.lt_succ_self n))
        (hA n (Nat.lt_succ_self n)) ih'
      have e : ℓ * (lam * (ℓ / κ) ^ n) / κ = lam * (ℓ / κ) ^ (n + 1) := by
        rw [pow_succ]; ring
      rw [e] at h
      exact h

/-- **`SNLF3` (`layeredExteriorV_midConvexSemiNorm_and_coupling`).**
    Across `n` variable-dimension layers of `layeredExteriorV D a b A B n`, if
    `μ ≤ m_y - ℓ^2 / (m_x + μ)` and `0 < m_x + μ`, then every integrated layer keeps
    `(q k)`-modulus `μ` and `layeredExteriorV D a b A B n` has `(q n)`-path-coupling
    `lam * (ℓ / (m_x + μ))^n`. -/
theorem layeredExteriorV_midConvexSemiNorm_and_coupling {D : ℕ → ℕ}
    {a b m_x m_y ℓ μ lam : ℝ}
    (hlt : a < b) (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam) (hκ : 0 < m_x + μ)
    (hfix : μ ≤ m_y - ℓ ^ 2 / (m_x + μ))
    {q : (k : ℕ) → (Fin (D k) → ℝ) → ℝ}
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} (n : ℕ)
    (hq : ∀ k ≤ n, IsQuadSemiNormOn (D k) (q k))
    (hAc : ∀ k < n, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2)
    (hAx : ∀ k < n, ∀ y : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      MidConvexSemiNormOn (D k) a b (q k) (A k y) m_x)
    (hAy : ∀ k < n, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) → ∀ x : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      A k (fun j ↦ (y j + y' j) / 2) x ≤
        (A k y x + A k y' x) / 2 - (m_y / 8) * q (k + 1) (fun j ↦ y j - y' j))
    (hA : ∀ k < n, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) → ∀ x x' : Fin (D k) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (q (k + 1) (fun j ↦ y' j - y j)) *
          Real.sqrt (q k (fun i ↦ x i - x' i)))
    (hBc : ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (B t))
    (hBx : ∀ t ∈ Set.Icc (0 : ℝ) 1, MidConvexSemiNormOn (D 0) a b (q 0) (B t) μ)
    (hB : PathCrossSemiNormLipOn (D 0) a b (q 0) B lam) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (layeredExteriorV D a b A B n t) ∧
        MidConvexSemiNormOn (D n) a b (q n) (layeredExteriorV D a b A B n t) μ) ∧
      PathCrossSemiNormLipOn (D n) a b (q n) (layeredExteriorV D a b A B n)
        (lam * (ℓ / (m_x + μ)) ^ n) := by
  have hC : ∀ k, k ≤ n → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Continuous (layeredExteriorV D a b A B k t) ∧
        MidConvexSemiNormOn (D k) a b (q k) (layeredExteriorV D a b A B k t) μ := by
    intro k
    induction k with
    | zero =>
        intro _ t ht
        exact ⟨hBc t ht, hBx t ht⟩
    | succ k ih =>
        intro hk t ht
        have hkn : k < n := hk
        obtain ⟨hcont, hconv⟩ := ih hkn.le t ht
        have hcont_succ : Continuous (layeredExteriorV D a b A B (k + 1) t) :=
          continuous_layeredExteriorV hlt (hBc t ht) (k + 1)
            (fun j hj ↦ hAc j (Nat.lt_of_lt_of_le hj hk))
        have hcy : ∀ y : Fin (D (k + 1)) → ℝ,
            Continuous fun x ↦ A k y x + layeredExteriorV D a b A B k t x := fun y ↦
          ((hAc k hkn).comp ((continuous_const (y := y)).prodMk continuous_id)).add hcont
        have hlay := midConvexSemiNormOn_boxFreeEnergy_of_layer (a' := a) (b' := b)
          hlt hκ hℓ (hq k hkn.le).1 (hq (k + 1) hk)
          (A := A k) (H₀ := layeredExteriorV D a b A B k t)
          (fun y _ ↦ hcy y) (fun y hy ↦ (hAx k hkn y hy).add hconv)
          (hAy k hkn) (hA k hkn)
        exact ⟨hcont_succ, hlay.mono (hq (k + 1) hk).1 hfix⟩
  refine ⟨hC n le_rfl, ?_⟩
  exact pathCrossSemiNormLipOn_layeredExteriorV hlt hκ hℓ hlam n hq
    (fun k hk y _ t ht ↦
      ((hAc k hk).comp ((continuous_const (y := y)).prodMk continuous_id)).add
        (hC k hk.le t ht).1)
    (fun k hk y hy t ht ↦ (hAx k hk y hy).add (hC k hk.le t ht).2)
    hA hB

/-- **`SNLF3` (`boxProbExpect_flatLayered_response_with_semiNorm_rate`).**
    Flat-box exterior fading across `n` layers of varying dimensions `D 0, …, D n` on the single
    box `[a, b]^{flatDim D n}`: under `A₀ (flatHead D n z) + flatLayeredDensity D A B n t z`, the
    mean of `z ↦ g (flatHead D n z)` moves between `t = 0` and `t = 1` by at most
    `L_g * (lam * (ℓ / (m_x + μ))^n) / (m₀ + μ)`. -/
theorem boxProbExpect_flatLayered_response_with_semiNorm_rate {D : ℕ → ℕ}
    {a b m_x m_y m₀ ℓ μ lam L_g : ℝ}
    (hlt : a < b) (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam) (hLg : 0 ≤ L_g)
    (hκ : 0 < m_x + μ) (hκ₀ : 0 < m₀ + μ)
    (hfix : μ ≤ m_y - ℓ ^ 2 / (m_x + μ))
    {q : (k : ℕ) → (Fin (D k) → ℝ) → ℝ}
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ}
    {n : ℕ} {A₀ g : (Fin (D n) → ℝ) → ℝ}
    (hq : ∀ k ≤ n, IsQuadSemiNormOn (D k) (q k))
    (hAc : ∀ k < n, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2)
    (hAx : ∀ k < n, ∀ y : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      MidConvexSemiNormOn (D k) a b (q k) (A k y) m_x)
    (hAy : ∀ k < n, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) → ∀ x : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      A k (fun j ↦ (y j + y' j) / 2) x ≤
        (A k y x + A k y' x) / 2 - (m_y / 8) * q (k + 1) (fun j ↦ y j - y' j))
    (hA : ∀ k < n, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) → ∀ x x' : Fin (D k) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (q (k + 1) (fun j ↦ y' j - y j)) *
          Real.sqrt (q k (fun i ↦ x i - x' i)))
    (hBc : ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (B t))
    (hBx : ∀ t ∈ Set.Icc (0 : ℝ) 1, MidConvexSemiNormOn (D 0) a b (q 0) (B t) μ)
    (hB : PathCrossSemiNormLipOn (D 0) a b (q 0) B lam)
    (hA₀c : Continuous A₀)
    (hA₀x : MidConvexSemiNormOn (D n) a b (q n) A₀ m₀)
    (hg : Continuous g)
    (hg_lip : ∀ x y : Fin (D n) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |g x - g y| ≤ L_g * Real.sqrt (q n (fun i ↦ x i - y i))) :
    |boxProbExpect (flatDim D n) a b
        (fun z ↦ A₀ (flatHead D n z) + flatLayeredDensity D A B n 1 z)
        (fun z ↦ g (flatHead D n z)) -
      boxProbExpect (flatDim D n) a b
        (fun z ↦ A₀ (flatHead D n z) + flatLayeredDensity D A B n 0 z)
        (fun z ↦ g (flatHead D n z))| ≤
      L_g * (lam * (ℓ / (m_x + μ)) ^ n) / (m₀ + μ) := by
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [boxProbExpect_flatLayered_head_eq hlt (hBc 1 h11) n hAc hA₀c hg,
    boxProbExpect_flatLayered_head_eq hlt (hBc 0 h01) n hAc hA₀c hg]
  obtain ⟨hC, hP⟩ := layeredExteriorV_midConvexSemiNorm_and_coupling hlt hℓ hlam hκ hfix n
    hq hAc hAx hAy hA hBc hBx hB
  exact boxProbExpect_response_of_pathCrossSemiNormLipOn hlt hκ₀ hLg
    (mul_nonneg hlam (pow_nonneg (div_nonneg hℓ hκ.le) n)) (hq n le_rfl).1
    (fun t ht ↦ hA₀c.add (hC t ht).1) hg
    (fun t ht ↦ hA₀x.add (hC t ht).2) hg_lip hP

/-- Interface quadratic semi-norm on `ℝ^2` reading only coordinate `0`. -/
def firstCoordSemiNorm (v : Fin 2 → ℝ) : ℝ := (v 0) ^ 2

/-- Two-coordinate layer coupling `(ε / 2)(x_0^2 + x_1^2) + (1 / 2)(y_0 - x_0)^2` modelling an
    interface coordinate `0` (`O(1)` stiffness) paired with an internal coordinate `1` (`O(ε)`
    stiffness). -/
def twoCoordCoupling (ε : ℝ) (y x : Fin 2 → ℝ) : ℝ :=
  (ε / 2) * ((x 0) ^ 2 + (x 1) ^ 2) + (1 / 2) * (y 0 - x 0) ^ 2

/-- Positive Schur fixed-point root `(-ε + √(ε^2 + 4 ε)) / 2` for `twoCoordCoupling ε`. -/
def twoCoordSchurRoot (ε : ℝ) : ℝ := (-ε + Real.sqrt (ε ^ 2 + 4 * ε)) / 2

/-- **`SNLF3` (`twoCoordLayer_isotropic_neg_and_semiNorm_contraction`).**
    On `ℝ^2` with `0 < ε < 1 / 2`:
    1. Any isotropic data `m_y ≤ ε`, `m_x ≤ 1 + ε`, `0 ≤ μ ≤ ε` with `0 < m_x + μ` and
       `ℓ = 1` gives `m_y - 1^2 / (m_x + μ) < 0`;
    2. Under `firstCoordSemiNorm` (which vanishes on `(0, 1)`), for **every** `0 < ε`,
       `twoCoordCoupling ε` has `x`-modulus `1 + ε`, `y`-modulus `1`, cross constant `1`, positive
       fixed point `twoCoordSchurRoot ε > 0` solving
       `twoCoordSchurRoot ε = 1 - 1^2 / ((1 + ε) + twoCoordSchurRoot ε)`, and strict contraction
       rate `1 / ((1 + ε) + twoCoordSchurRoot ε) < 1`. -/
theorem twoCoordLayer_isotropic_neg_and_semiNorm_contraction {ε a b : ℝ}
    (hε_pos : 0 < ε) (hε_half : ε < 1 / 2) (_hlt : a < b) :
    (∀ m_y m_x μ : ℝ, m_y ≤ ε → m_x ≤ 1 + ε → 0 ≤ μ → μ ≤ ε →
      0 < m_x + μ → m_y - (1 : ℝ) ^ 2 / (m_x + μ) < 0) ∧
    IsQuadSemiNormOn 2 firstCoordSemiNorm ∧
    firstCoordSemiNorm (fun i : Fin 2 ↦ if i = 0 then 0 else 1) = 0 ∧
    0 < twoCoordSchurRoot ε ∧
    twoCoordSchurRoot ε = 1 - (1 : ℝ) ^ 2 / ((1 + ε) + twoCoordSchurRoot ε) ∧
    (1 : ℝ) / ((1 + ε) + twoCoordSchurRoot ε) < 1 ∧
    (∀ y : Fin 2 → ℝ, MidConvexSemiNormOn 2 a b firstCoordSemiNorm
      (twoCoordCoupling ε y) (1 + ε)) ∧
    (∀ y y' x : Fin 2 → ℝ,
      twoCoordCoupling ε (fun j ↦ (y j + y' j) / 2) x ≤
        (twoCoordCoupling ε y x + twoCoordCoupling ε y' x) / 2 -
          (1 / 8 : ℝ) * firstCoordSemiNorm (fun j ↦ y j - y' j)) ∧
    (∀ y y' x x' : Fin 2 → ℝ,
      |(twoCoordCoupling ε y' x - twoCoordCoupling ε y x) -
          (twoCoordCoupling ε y' x' - twoCoordCoupling ε y x')| ≤
        (1 : ℝ) * Real.sqrt (firstCoordSemiNorm (fun j ↦ y' j - y j)) *
          Real.sqrt (firstCoordSemiNorm (fun i ↦ x i - x' i))) := by
  have hiso : ∀ m_y m_x μ : ℝ, m_y ≤ ε → m_x ≤ 1 + ε → 0 ≤ μ → μ ≤ ε →
      0 < m_x + μ → m_y - (1 : ℝ) ^ 2 / (m_x + μ) < 0 := by
    intro m_y m_x μ hmy hmx hμ0 hμε hpos
    have hprod_lt : m_y * (m_x + μ) < 1 := by
      rcases le_or_gt m_y 0 with hmy0 | hmy_pos
      · have hle0 : m_y * (m_x + μ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hmy0 hpos.le
        linarith
      · have h1 : m_y * (m_x + μ) ≤ ε * (1 + 2 * ε) := by
          have hsum : m_x + μ ≤ 1 + 2 * ε := by linarith
          exact (mul_le_mul hmy hsum hpos.le hε_pos.le)
        have h2 : ε * (1 + 2 * ε) < 1 := by
          nlinarith [mul_neg_of_neg_of_pos (by linarith : 2 * ε - 1 < 0)
            (by linarith : 0 < ε + 1)]
        exact lt_of_le_of_lt h1 h2
    have hdiv := (lt_div_iff₀ hpos).mpr hprod_lt
    linarith
  have hquad : IsQuadSemiNormOn 2 firstCoordSemiNorm :=
    ⟨fun v ↦ sq_nonneg (v 0), fun c v ↦ by unfold firstCoordSemiNorm; ring⟩
  have hker : firstCoordSemiNorm (fun i : Fin 2 ↦ if i = 0 then 0 else 1) = 0 := by
    unfold firstCoordSemiNorm; simp
  set S : ℝ := Real.sqrt (ε ^ 2 + 4 * ε)
  have hrad_pos : 0 < ε ^ 2 + 4 * ε := by positivity
  have hS_sq : S ^ 2 = ε ^ 2 + 4 * ε := Real.sq_sqrt hrad_pos.le
  have hε_lt_S : ε < S := by
    rw [← Real.sqrt_sq hε_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg ε) (by linarith)
  have hμ_pos : 0 < twoCoordSchurRoot ε := by
    unfold twoCoordSchurRoot; change 0 < (-ε + S) / 2; linarith
  have hden_pos : 0 < (1 + ε) + twoCoordSchurRoot ε := by linarith
  have hμ_eq : twoCoordSchurRoot ε = 1 - (1 : ℝ) ^ 2 / ((1 + ε) + twoCoordSchurRoot ε) := by
    have hquad_eq : (twoCoordSchurRoot ε) ^ 2 + ε * twoCoordSchurRoot ε = ε := by
      unfold twoCoordSchurRoot
      change ((-ε + S) / 2) ^ 2 + ε * ((-ε + S) / 2) = ε
      nlinarith [hS_sq]
    rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', div_eq_iff hden_pos.ne']
    nlinarith [hquad_eq]
  have hrate_lt : (1 : ℝ) / ((1 + ε) + twoCoordSchurRoot ε) < 1 := by
    rw [div_lt_one hden_pos]; linarith
  have hAx : ∀ y : Fin 2 → ℝ, MidConvexSemiNormOn 2 a b firstCoordSemiNorm
      (twoCoordCoupling ε y) (1 + ε) := by
    intro y x x' _ _
    unfold twoCoordCoupling firstCoordSemiNorm
    have hid : ((ε / 2) * ((x 0) ^ 2 + (x 1) ^ 2) + (1 / 2) * (y 0 - x 0) ^ 2 +
          ((ε / 2) * ((x' 0) ^ 2 + (x' 1) ^ 2) + (1 / 2) * (y 0 - x' 0) ^ 2)) / 2 -
        ((ε / 2) * (((x 0 + x' 0) / 2) ^ 2 + ((x 1 + x' 1) / 2) ^ 2) +
          (1 / 2) * (y 0 - (x 0 + x' 0) / 2) ^ 2) =
        ((1 + ε) / 8) * (x 0 - x' 0) ^ 2 + (ε / 8) * (x 1 - x' 1) ^ 2 := by ring
    have hextra : 0 ≤ (ε / 8) * (x 1 - x' 1) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hAy : ∀ y y' x : Fin 2 → ℝ,
      twoCoordCoupling ε (fun j ↦ (y j + y' j) / 2) x ≤
        (twoCoordCoupling ε y x + twoCoordCoupling ε y' x) / 2 -
          (1 / 8 : ℝ) * firstCoordSemiNorm (fun j ↦ y j - y' j) := by
    intro y y' x
    unfold twoCoordCoupling firstCoordSemiNorm
    linarith [sq_nonneg (y 0 - y' 0),
      show ((ε / 2) * ((x 0) ^ 2 + (x 1) ^ 2) + (1 / 2) * (y 0 - x 0) ^ 2 +
          ((ε / 2) * ((x 0) ^ 2 + (x 1) ^ 2) + (1 / 2) * (y' 0 - x 0) ^ 2)) / 2 -
        ((ε / 2) * ((x 0) ^ 2 + (x 1) ^ 2) + (1 / 2) * ((y 0 + y' 0) / 2 - x 0) ^ 2) =
        (1 / 8 : ℝ) * (y 0 - y' 0) ^ 2 by ring]
  have hAcross : ∀ y y' x x' : Fin 2 → ℝ,
      |(twoCoordCoupling ε y' x - twoCoordCoupling ε y x) -
          (twoCoordCoupling ε y' x' - twoCoordCoupling ε y x')| ≤
        (1 : ℝ) * Real.sqrt (firstCoordSemiNorm (fun j ↦ y' j - y j)) *
          Real.sqrt (firstCoordSemiNorm (fun i ↦ x i - x' i)) := by
    intro y y' x x'
    unfold twoCoordCoupling firstCoordSemiNorm
    have hid : (ε / 2 * (x 0 ^ 2 + x 1 ^ 2) + 1 / 2 * (y' 0 - x 0) ^ 2 -
          (ε / 2 * (x 0 ^ 2 + x 1 ^ 2) + 1 / 2 * (y 0 - x 0) ^ 2)) -
        (ε / 2 * (x' 0 ^ 2 + x' 1 ^ 2) + 1 / 2 * (y' 0 - x' 0) ^ 2 -
          (ε / 2 * (x' 0 ^ 2 + x' 1 ^ 2) + 1 / 2 * (y 0 - x' 0) ^ 2)) =
        -((y' 0 - y 0) * (x 0 - x' 0)) := by ring
    rw [hid, abs_neg, abs_mul, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, one_mul]
  exact ⟨hiso, hquad, hker, hμ_pos, hμ_eq, hrate_lt, hAx, hAy, hAcross⟩

/-!
## Section 4 (`SNLF4`): 4D Doubled-Torus `fineBlock4D` Plaquette and Stapled-Path Nearest-Neighbor
   Block-Shell Locality
-/

private lemma shiftSite4D_blockSite4D_false_snlf {Nc Nf : Fin 4 → ℕ}
    (x : Site4D Nc) {ξ : Fin 4 → Bool} {μ : Fin 4} (hξ : ξ μ = false) :
    shiftSite4D (blockSite4D (Nf := Nf) x ξ) μ =
      blockSite4D (Nf := Nf) x (Function.update ξ μ true) := by
  funext ρ
  by_cases hρ : ρ = μ
  · subst hρ
    simp [shiftSite4D, blockSite4D, fineOffset, boolStep, hξ]
  · simp [shiftSite4D, blockSite4D, fineOffset, hρ]

private lemma shift2_dblSite4D_snlf {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nc) (μ : Fin 4) :
    shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) x) μ) μ =
      dblSite4D (Nf := Nf) (shiftSite4D x μ) := by
  funext ν
  by_cases hν : ν = μ
  · subst hν
    simp only [shiftSite4D, Function.update_self, dblSite4D]
    let s : ℕ := (x ν).val + 1
    have hval_add : (x ν + 1).val = s % Nc ν := by
      rcases eq_or_ne (Nc ν) 1 with h1 | hne1
      · have hx10 : (x ν + 1).val = 0 := by
          have := ZMod.val_lt (x ν + 1); omega
        rw [hx10, h1, Nat.mod_one]
      · have hpos_c : 0 < Nc ν := Nat.pos_of_ne_zero (NeZero.ne (Nc ν))
        have : Fact (1 < Nc ν) := ⟨by omega⟩
        rw [ZMod.val_add, ZMod.val_one]
    rw [hval_add]
    have hdiv : s % Nc ν + Nc ν * (s / Nc ν) = s := Nat.mod_add_div s (Nc ν)
    have hmul : 2 * (s % Nc ν) + Nf ν * (s / Nc ν) = 2 * (x ν).val + 2 := by
      rw [hNf ν]
      have h2 : 2 * (s % Nc ν) + 2 * Nc ν * (s / Nc ν) =
          2 * (s % Nc ν + Nc ν * (s / Nc ν)) := by ring
      rw [h2, hdiv]; dsimp [s]; ring
    have hcast := congrArg (fun k : ℕ ↦ (k : ZMod (Nf ν))) hmul
    push_cast at hcast ⊢
    rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
    linear_combination -hcast
  · simp [shiftSite4D, hν, dblSite4D]

private lemma shiftSite4D_blockSite4D_true_snlf {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (x : Site4D Nc) {ξ : Fin 4 → Bool} {μ : Fin 4} (hξ : ξ μ = true) :
    shiftSite4D (blockSite4D (Nf := Nf) x ξ) μ =
      blockSite4D (Nf := Nf) (shiftSite4D x μ) (Function.update ξ μ false) := by
  let ξ0 := Function.update ξ μ false
  have h0 : ξ0 μ = false := Function.update_self μ false ξ
  have hup : Function.update ξ0 μ true = ξ := by
    funext ρ
    by_cases h : ρ = μ
    · subst h; simp [ξ0, hξ]
    · simp [ξ0, h]
  have h1 : blockSite4D (Nf := Nf) x ξ = shiftSite4D (blockSite4D (Nf := Nf) x ξ0) μ := by
    rw [shiftSite4D_blockSite4D_false_snlf x h0, hup]
  rw [h1]
  unfold blockSite4D
  rw [Peristrophe.shiftSite4D_add, Peristrophe.shiftSite4D_add, shift2_dblSite4D_snlf hNf x μ]

private lemma condStepSite_blockSite4D_false_snlf {Nc Nf : Fin 4 → ℕ}
    (x : Site4D Nc) {ζ : Fin 4 → Bool} {ν : Fin 4} (b : Bool)
    (hb : b = true → ζ ν = false) :
    condStepSite (blockSite4D (Nf := Nf) x ζ) ν b =
      blockSite4D (Nf := Nf) x (Function.update ζ ν (b || ζ ν)) := by
  cases b
  · simp only [condStepSite, Bool.cond_false, Bool.false_or]
    congr 1; funext ρ
    by_cases h : ρ = ν
    · subst h; simp
    · simp [h]
  · simp only [condStepSite, Bool.cond_true, Bool.true_or]
    exact shiftSite4D_blockSite4D_false_snlf x (hb rfl)

/-- The four boundary links traversed by a `4D` plaquette `p : Plaquette4D Nf`. -/
def plaquetteLinks4D {Nf : Fin 4 → ℕ} (p : Plaquette4D Nf) : List (Link4D Nf) :=
  [(p.1, p.2.1.1), (shiftSite4D p.1 p.2.1.1, p.2.1.2),
   (shiftSite4D p.1 p.2.1.2, p.2.1.1), (p.1, p.2.1.2)]

private def condStepLinks4D {Nf : Fin 4 → ℕ} (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    List (Link4D Nf) :=
  bif b then [(y, ν)] else []

/-- The fine links traversed by `fwdTransPath U z η σ`. -/
def fwdTransLinks4D {Nf : Fin 4 → ℕ} (z : Site4D Nf) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) : List (Link4D Nf) :=
  let y0 := z
  let y1 := condStepSite y0 (σ 0) (η (σ 0))
  let y2 := condStepSite y1 (σ 1) (η (σ 1))
  let y3 := condStepSite y2 (σ 2) (η (σ 2))
  condStepLinks4D y0 (σ 0) (η (σ 0)) ++
    condStepLinks4D y1 (σ 1) (η (σ 1)) ++
    condStepLinks4D y2 (σ 2) (η (σ 2)) ++
    condStepLinks4D y3 (σ 3) (η (σ 3))

/-- The two longitudinal fine links traversed by `longTwoStep U z μ`. -/
def longTwoStepLinks4D {Nf : Fin 4 → ℕ} (z : Site4D Nf) (μ : Fin 4) : List (Link4D Nf) :=
  [(z, μ), (shiftSite4D z μ, μ)]

/-- The fine links traversed by `stapledPathHolonomy U ℓ η σ`. -/
def stapledBlockPathLinks4D {Nc Nf : Fin 4 → ℕ} (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) : List (Link4D Nf) :=
  fwdTransLinks4D (dblSite4D (Nf := Nf) ℓ.1) η σ ++
    longTwoStepLinks4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2 ++
    fwdTransLinks4D (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) η σ

/-- **`SNLF4` (`fineBlock4D_shiftSite4D_siteInfDist_le_one`).**
    Shifting any fine site `y` by one lattice step in direction `ρ` either keeps `fineBlock4D`
    unchanged or advances it to `shiftSite4D (fineBlock4D hNf y) ρ`, hence moves `fineBlock4D` by
    `siteInfDist ≤ 1`. -/
theorem fineBlock4D_shiftSite4D_siteInfDist_le_one
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (y : Site4D Nf) (ρ : Fin 4) :
    (fineBlock4D hNf (shiftSite4D y ρ) = fineBlock4D hNf y ∨
      fineBlock4D hNf (shiftSite4D y ρ) = shiftSite4D (fineBlock4D hNf y) ρ) ∧
    siteInfDist (fineBlock4D hNf y) (fineBlock4D hNf (shiftSite4D y ρ)) ≤ 1 := by
  let q := (blockSiteEquiv hNf).symm y
  have hy_eq : y = blockSite4D (Nf := Nf) q.1 q.2 :=
    ((blockSiteEquiv hNf).apply_symm_apply y).symm
  have hdich : fineBlock4D hNf (shiftSite4D y ρ) = fineBlock4D hNf y ∨
      fineBlock4D hNf (shiftSite4D y ρ) = shiftSite4D (fineBlock4D hNf y) ρ := by
    rw [hy_eq, fineBlock4D_blockSite4D]
    cases hξ : q.2 ρ
    · left
      rw [shiftSite4D_blockSite4D_false_snlf q.1 hξ, fineBlock4D_blockSite4D]
    · right
      rw [shiftSite4D_blockSite4D_true_snlf hNf q.1 hξ, fineBlock4D_blockSite4D]
  refine ⟨hdich, ?_⟩
  rcases hdich with heq | hsh
  · rw [heq, siteInfDist_self]; exact Nat.zero_le 1
  · rw [hsh]; exact siteInfDist_shiftSite4D_le_one (fineBlock4D hNf y) ρ

private lemma fineBlock4D_shift_coord_eq_of_ne
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (y : Site4D Nf) {μ ρ : Fin 4} (hne : ρ ≠ μ) :
    fineBlock4D hNf (shiftSite4D y μ) ρ = fineBlock4D hNf y ρ := by
  rcases (fineBlock4D_shiftSite4D_siteInfDist_le_one hNf y μ).1 with heq | hsh
  · rw [heq]
  · rw [hsh]; simp [shiftSite4D, hne]

private lemma torusCoordDist_le_siteInfDist_snlf {N : Fin 4 → ℕ}
    (x y : Site4D N) (ρ : Fin 4) :
    torusCoordDist (N ρ) (x ρ) (y ρ) ≤ siteInfDist x y :=
  Finset.le_sup (f := fun μ : Fin 4 ↦ torusCoordDist (N μ) (x μ) (y μ))
    (Finset.mem_univ ρ)

/-- **`SNLF4` (`plaquette4D_links_fineBlock_siteInfDist_le_one`).**
    For every fine plaquette `p : Plaquette4D Nf`:
    1. `plaquetteLinks4D p` supports `plaquetteHolonomy4D · p`;
    2. Every pair `e₁, e₂ ∈ plaquetteLinks4D p` has coarse blocks at
       `siteInfDist ≤ 1`. -/
theorem plaquette4D_links_fineBlock_siteInfDist_le_one
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (p : Plaquette4D Nf) :
    (∀ {G : Type*} [Group G] (U₁ U₂ : Link4D Nf → G),
      (∀ e ∈ plaquetteLinks4D p, U₁ e = U₂ e) →
      plaquetteHolonomy4D U₁ p = plaquetteHolonomy4D U₂ p) ∧
    (∀ e₁ ∈ plaquetteLinks4D p, ∀ e₂ ∈ plaquetteLinks4D p,
      siteInfDist (fineBlock4D hNf e₁.1) (fineBlock4D hNf e₂.1) ≤ 1) := by
  set y := p.1
  set μ := p.2.1.1
  set ν := p.2.1.2
  have hμν : μ ≠ ν := ne_of_lt p.2.2
  refine ⟨fun {G} _ U₁ U₂ h ↦ ?_, ?_⟩
  · have h1 : U₁ (y, μ) = U₂ (y, μ) := h _ (by simp [plaquetteLinks4D, y, μ])
    have h2 : U₁ (shiftSite4D y μ, ν) = U₂ (shiftSite4D y μ, ν) :=
      h _ (by simp [plaquetteLinks4D, y, μ, ν])
    have h3 : U₁ (shiftSite4D y ν, μ) = U₂ (shiftSite4D y ν, μ) :=
      h _ (by simp [plaquetteLinks4D, y, μ, ν])
    have h4 : U₁ (y, ν) = U₂ (y, ν) := h _ (by simp [plaquetteLinks4D, y, ν])
    unfold plaquetteHolonomy4D
    change U₁ (y, μ) * U₁ (shiftSite4D y μ, ν) * (U₁ (shiftSite4D y ν, μ))⁻¹ *
        (U₁ (y, ν))⁻¹ = _
    rw [h1, h2, h3, h4]
  · have hsite : ∀ u ∈ ([y, shiftSite4D y μ, shiftSite4D y ν] : List (Site4D Nf)),
        ∀ v ∈ ([y, shiftSite4D y μ, shiftSite4D y ν] : List (Site4D Nf)),
        siteInfDist (fineBlock4D hNf u) (fineBlock4D hNf v) ≤ 1 := by
      have hdμ : siteInfDist (fineBlock4D hNf y) (fineBlock4D hNf (shiftSite4D y μ)) ≤ 1 :=
        (fineBlock4D_shiftSite4D_siteInfDist_le_one hNf y μ).2
      have hdν : siteInfDist (fineBlock4D hNf y) (fineBlock4D hNf (shiftSite4D y ν)) ≤ 1 :=
        (fineBlock4D_shiftSite4D_siteInfDist_le_one hNf y ν).2
      have hdμν : siteInfDist (fineBlock4D hNf (shiftSite4D y μ))
          (fineBlock4D hNf (shiftSite4D y ν)) ≤ 1 := by
        unfold siteInfDist
        refine Finset.sup_le fun ρ _ ↦ ?_
        by_cases hρμ : ρ = μ
        · subst hρμ
          rw [fineBlock4D_shift_coord_eq_of_ne hNf y hμν]
          have hsym := hdμ
          rw [siteInfDist_symm] at hsym
          exact (torusCoordDist_le_siteInfDist_snlf _ _ _).trans hsym
        · rw [fineBlock4D_shift_coord_eq_of_ne hNf y hρμ]
          exact (torusCoordDist_le_siteInfDist_snlf _ _ _).trans hdν
      intro u hu v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · rw [siteInfDist_self]; exact Nat.zero_le 1
      · exact hdμ
      · exact hdν
      · rw [siteInfDist_symm]; exact hdμ
      · rw [siteInfDist_self]; exact Nat.zero_le 1
      · exact hdμν
      · rw [siteInfDist_symm]; exact hdν
      · rw [siteInfDist_symm]; exact hdμν
      · rw [siteInfDist_self]; exact Nat.zero_le 1
    intro e₁ he₁ e₂ he₂
    have hm1 : e₁.1 ∈ ([y, shiftSite4D y μ, shiftSite4D y ν] : List (Site4D Nf)) := by
      simp only [plaquetteLinks4D, List.mem_cons, List.not_mem_nil, or_false] at he₁
      rcases he₁ with rfl | rfl | rfl | rfl <;> simp [y, μ, ν]
    have hm2 : e₂.1 ∈ ([y, shiftSite4D y μ, shiftSite4D y ν] : List (Site4D Nf)) := by
      simp only [plaquetteLinks4D, List.mem_cons, List.not_mem_nil, or_false] at he₂
      rcases he₂ with rfl | rfl | rfl | rfl <;> simp [y, μ, ν]
    exact hsite e₁.1 hm1 e₂.1 hm2

private lemma condStepLinks4D_congr {G : Type*} [One G] {Nf : Fin 4 → ℕ}
    {U₁ U₂ : Link4D Nf → G} (y : Site4D Nf) (ν : Fin 4) (b : Bool)
    (h : ∀ e ∈ condStepLinks4D y ν b, U₁ e = U₂ e) :
    condStepHol U₁ y ν b = condStepHol U₂ y ν b := by
  cases b
  · rfl
  · exact h (y, ν) (by simp [condStepLinks4D])

private lemma fwdTransLinks4D_congr_and_block
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (w : Site4D Nc)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    (∀ {G : Type*} [Group G] (U₁ U₂ : Link4D Nf → G),
      (∀ e ∈ fwdTransLinks4D (dblSite4D (Nf := Nf) w) η σ, U₁ e = U₂ e) →
      fwdTransPath U₁ (dblSite4D (Nf := Nf) w) η σ =
        fwdTransPath U₂ (dblSite4D (Nf := Nf) w) η σ) ∧
    (∀ e ∈ fwdTransLinks4D (dblSite4D (Nf := Nf) w) η σ, fineBlock4D hNf e.1 = w) := by
  refine ⟨fun {G} _ U₁ U₂ h ↦ ?_, ?_⟩
  · unfold fwdTransPath
    unfold fwdTransLinks4D at h
    dsimp only at h ⊢
    have h0 := condStepLinks4D_congr (U₁ := U₁) (U₂ := U₂) _ _ _
      (fun e he ↦ h e (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ he))))
    have h1 := condStepLinks4D_congr (U₁ := U₁) (U₂ := U₂) _ _ _
      (fun e he ↦ h e (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ he))))
    have h2 := condStepLinks4D_congr (U₁ := U₁) (U₂ := U₂) _ _ _
      (fun e he ↦ h e (List.mem_append_left _ (List.mem_append_right _ he)))
    have h3 := condStepLinks4D_congr (U₁ := U₁) (U₂ := U₂) _ _ _
      (fun e he ↦ h e (List.mem_append_right _ he))
    rw [h0, h1, h2, h3]
  · let ζ0 : Fin 4 → Bool := fun _ ↦ false
    let ζ1 : Fin 4 → Bool := Function.update ζ0 (σ 0) (η (σ 0) || ζ0 (σ 0))
    let ζ2 : Fin 4 → Bool := Function.update ζ1 (σ 1) (η (σ 1) || ζ1 (σ 1))
    let ζ3 : Fin 4 → Bool := Function.update ζ2 (σ 2) (η (σ 2) || ζ2 (σ 2))
    have h1_ν : η (σ 1) = true → ζ1 (σ 1) = false := fun _ ↦ by
      have hne : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
      simp [ζ1, ζ0, hne]
    have h2_ν : η (σ 2) = true → ζ2 (σ 2) = false := fun _ ↦ by
      have hne21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
      have hne20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
      simp [ζ2, ζ1, ζ0, hne21, hne20]
    have hy0 : dblSite4D (Nf := Nf) w = blockSite4D (Nf := Nf) w ζ0 :=
      (blockSite4D_zeroParity w).symm
    have hs0 := condStepSite_blockSite4D_false_snlf (Nf := Nf) w
      (ζ := ζ0) (ν := σ 0) (η (σ 0)) (fun _ ↦ rfl)
    have hs1 := condStepSite_blockSite4D_false_snlf (Nf := Nf) w
      (ζ := ζ1) (ν := σ 1) (η (σ 1)) h1_ν
    have hs2 := condStepSite_blockSite4D_false_snlf (Nf := Nf) w
      (ζ := ζ2) (ν := σ 2) (η (σ 2)) h2_ν
    have hcs_blk : ∀ (ζ : Fin 4 → Bool) (ν : Fin 4) (b : Bool) (e : Link4D Nf),
        e ∈ condStepLinks4D (blockSite4D (Nf := Nf) w ζ) ν b →
        fineBlock4D hNf e.1 = w := by
      intro ζ ν b e he
      cases b
      · simp [condStepLinks4D] at he
      · simp only [condStepLinks4D, Bool.cond_true, List.mem_singleton] at he
        rw [he, fineBlock4D_blockSite4D]
    intro e he
    unfold fwdTransLinks4D at he
    dsimp only at he
    rw [hy0, hs0, hs1, hs2] at he
    simp only [List.mem_append] at he
    rcases he with ((he0 | he1) | he2) | he3
    · exact hcs_blk ζ0 (σ 0) (η (σ 0)) e he0
    · exact hcs_blk ζ1 (σ 1) (η (σ 1)) e he1
    · exact hcs_blk ζ2 (σ 2) (η (σ 2)) e he2
    · exact hcs_blk ζ3 (σ 3) (η (σ 3)) e he3

/-- **`SNLF4` (`stapledBlockPath_links_fineBlock_mem_pair_and_dist_le_one`).**
    For every coarse link `ℓ : Link4D Nc`, transverse wire `η ∈ faceOffsets4D ℓ.2`, and axis
    permutation `σ : Equiv.Perm (Fin 4)`:
    1. `stapledBlockPathLinks4D ℓ η σ` supports `stapledPathHolonomy · ℓ η σ`;
    2. Every fine link `e ∈ stapledBlockPathLinks4D ℓ η σ` has coarse block in
       `{ℓ.1, shiftSite4D ℓ.1 ℓ.2}`;
    3. Every pair `e₁, e₂ ∈ stapledBlockPathLinks4D ℓ η σ` has coarse blocks at
       `siteInfDist ≤ 1`. -/
theorem stapledBlockPath_links_fineBlock_mem_pair_and_dist_le_one
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (ℓ : Link4D Nc)
    {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2) (σ : Equiv.Perm (Fin 4)) :
    (∀ {G : Type*} [Group G] (U₁ U₂ : Link4D Nf → G),
      (∀ e ∈ stapledBlockPathLinks4D (Nf := Nf) ℓ η σ, U₁ e = U₂ e) →
      stapledPathHolonomy U₁ ℓ η σ = stapledPathHolonomy U₂ ℓ η σ) ∧
    (∀ e ∈ stapledBlockPathLinks4D (Nf := Nf) ℓ η σ,
      fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) ∧
    (∀ e₁ ∈ stapledBlockPathLinks4D (Nf := Nf) ℓ η σ,
      ∀ e₂ ∈ stapledBlockPathLinks4D (Nf := Nf) ℓ η σ,
      siteInfDist (fineBlock4D hNf e₁.1) (fineBlock4D hNf e₂.1) ≤ 1) := by
  have hημ : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
  obtain ⟨hcongr_z, hblk_z⟩ := fwdTransLinks4D_congr_and_block hNf ℓ.1 η σ
  obtain ⟨hcongr_z1, hblk_z1⟩ :=
    fwdTransLinks4D_congr_and_block hNf (shiftSite4D ℓ.1 ℓ.2) η σ
  have hpair : ∀ e ∈ stapledBlockPathLinks4D (Nf := Nf) ℓ η σ,
      fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2 := by
    intro e he
    unfold stapledBlockPathLinks4D at he
    simp only [List.mem_append] at he
    rcases he with (he_z | he_long) | he_z1
    · exact Or.inl (hblk_z e he_z)
    · simp only [longTwoStepLinks4D, List.mem_cons, List.not_mem_nil, or_false] at he_long
      rcases he_long with rfl | rfl
      · exact Or.inl (fineBlock4D_blockSite4D hNf ℓ.1 η)
      · left
        rw [shiftSite4D_blockSite4D_false_snlf ℓ.1 hημ, fineBlock4D_blockSite4D]
    · exact Or.inr (hblk_z1 e he_z1)
  refine ⟨fun {G} _ U₁ U₂ h ↦ ?_, hpair, ?_⟩
  · unfold stapledPathHolonomy longTwoStep
    have hf1 := hcongr_z U₁ U₂ (fun e he ↦ h e
      (by unfold stapledBlockPathLinks4D; exact List.mem_append_left _ (List.mem_append_left _ he)))
    have hf2 := hcongr_z1 U₁ U₂ (fun e he ↦ h e
      (by unfold stapledBlockPathLinks4D; exact List.mem_append_right _ he))
    have hl1 : U₁ (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2) =
        U₂ (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2) :=
      h _ (by unfold stapledBlockPathLinks4D longTwoStepLinks4D; simp)
    have hl2 : U₁ (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2) =
        U₂ (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2) :=
      h _ (by unfold stapledBlockPathLinks4D longTwoStepLinks4D; simp)
    rw [hf1, hf2, hl1, hl2]
  · intro e₁ he₁ e₂ he₂
    rcases hpair e₁ he₁ with h1 | h1 <;> rcases hpair e₂ he₂ with h2 | h2
    · rw [h1, h2, siteInfDist_self]; exact Nat.zero_le 1
    · rw [h1, h2]; exact siteInfDist_shiftSite4D_le_one ℓ.1 ℓ.2
    · rw [h1, h2, siteInfDist_symm]; exact siteInfDist_shiftSite4D_le_one ℓ.1 ℓ.2
    · rw [h1, h2, siteInfDist_self]; exact Nat.zero_le 1

end

end Aperanton.SemiNormLayeredExteriorFadingAndRegionBlockShellLocality4D
