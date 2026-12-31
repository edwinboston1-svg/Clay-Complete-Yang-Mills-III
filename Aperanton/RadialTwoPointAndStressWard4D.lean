/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ClayCompleteJaffeWittenTarget4D
import Aperanton.MultiChannelWightmanAndEMT4D
import Aperanton.OSBorchersPositivityAndWightmanTarget4D
import Aperanton.OSReconstructionAndJost4D
import Aperanton.LatticeStressSliceAndWard4D

/-!
# Continuum Radial Two-Point Kernel, Two-Loop Short-Distance Asymptotic Freedom, and Borchers
Stress-Energy Ward Conservation in 4D

Serves `DOCS/III-MULTI-CHANNEL-CURVATURE-EMT-AND-QUOTIENT-SYNTHESIS-4D-PREREGISTRATION.md` (§3.2)
and `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`
(`RSW1`–`RSW6`).

## Summary of Sections

1. **Spherical `O(4)` Radial Two-Point Representation (`twoPointRadialOfOffDiag`,
   `schwinger2_eq_integral_twoPointRadial`, `buildShortDistanceAFClause4D`):**
   Continuity on `(0, ∞)`, forward-tube Wick evaluation, off-diagonal integral representation,
   lattice convergence, and two-loop asymptotic freedom constructor (`JW-2` / `CP-7`).
2. **Separability of `𝓢((ℝ⁴)^r, ℂ)` and Compact-Support Product Density
   (`dense_span_schwartzProdOfCpt`, `instSeparableSpaceSchwartzSpacetimeN`):**
   Box cutoff convergence and Riemann convolution bump density in all Schwartz seminorms.
3. **Borchers Stress-Energy Operator, Symmetry, Translational Ward Conservation, and Momentum
   Generation (`stressBorchersOp`, `stressMatrixElem`, `P_borchers`,
   `buildConservedContinuumStressTensor4D`):**
   Well-definedness on `D_borchers`, lattice-to-continuum index symmetry `T_{μν} = T_{νμ}`,
   distributional divergence vanishing `∂^μ T_{μν} = 0`, and Poincaré momentum generation (`JW-3`).

Classical Schwartz-space convolution density and Ward-Takahashi identities carry `W = 0`; the 4D
radial off-diagonal two-point extraction and Borchers stress-energy tensor construction are
machine-checked here with zero `sorry` and zero custom axioms.

## What this file does not prove

* `buildShortDistanceAFClause4D` is a constructor. It takes the short-distance limit `hAF_lim`
  (`r ^ 8 * (log (1 / r)) ^ 2` times the connected radial kernel tends to `c_AF > 0`), the two
  scaling limits of the coupling (`hBeta_log`, `hBeta_twoLoop`) and the limit laws `hlaws` as
  hypotheses, and packages them. Asymptotic freedom of the two-point function is not proved here.
* `buildConservedContinuumStressTensor4D` is a constructor. It takes the symmetry `hOp_symm`, the
  conservation `hOp_div`, the trace relation with a nonzero coefficient `hQuantum_trace_anomaly`,
  the non-vanishing `hStress00_nonzero` and the plateau limit `hWeak` as hypotheses, and packages
  them.
* `stressBorchersOp_symm_of_wightman` and `stressBorchersOp_conserved_of_wightman` take the
  symmetry and the vanishing divergence of the Wightman family (`hW_symm`, `hW_div`) as
  hypotheses.
* The radial kernel `twoPointRadialOfOffDiag` exists GIVEN the limit laws and the rotation
  invariance of a limit family. That a limit of the lattice theory has them is not proved here.
* `(UNB)` is not proved. The four-dimensional continuum gap is not proved.
-/

namespace Aperanton.RadialTwoPointAndStressWard4D

open Aperanton.LatticeStressFieldDiagonalSignChanged4D


open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate ENNReal
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagTimeGap Aperanton.L1Translates
open Aperanton.LorentzForwardTube4D Aperanton.OSPoincareAndTube4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.ClayCompleteJaffeWittenTarget4D

open Aperanton.MultiChannelWightmanAndEMT4D

noncomputable section

/-!
## Section 1 (`RW1`): `O(4)`-Invariant Radial Two-Point Kernel (`twoPointRadialOfOffDiag`, `JW-2`)

In four-dimensional Euclidean space, rotational and reflection symmetry `O(4)` implies that the
two-point correlation at non-coincident points `x_0 ≠ x_1` depends solely on the Euclidean distance
`r = |x_0 - x_1| > 0`. Starting from the holomorphic forward-tube kernel `tubeKernel`, we extract
its radial profile along the imaginary-time axis `r ↦ (i r, 0, 0, 0)`, prove continuity on `(0, ∞)`,
align arbitrary positive-time vectors `w_0 > 0` by four-dimensional Householder reflections in
`O(4)`,
and glue all directions of `ℝ⁴ \ {0}` via an explicit smooth eight-hemisphere partition of unity.
-/

section RadialTwoPointJW2

/-- **The `O(4)`-Invariant Radial Two-Point Profile (`twoPointRadialOfOffDiag`):**
    Evaluates the real part of the forward-tube two-point kernel `tubeKernel ... 1` along the
    positive imaginary-time ray `r ↦ (i r, 0, 0, 0)` for `0 < r`, and `0` for `r ≤ 0`. -/
def twoPointRadialOfOffDiag
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    (r : ℝ) : ℝ :=
  if 0 < r then
    (tubeKernel hC₀ hlaws ho4 hreal 1 (fun _ ↦ ![Complex.I * (r : ℂ), 0, 0, 0])).re
  else 0

private def radialRayTube1 (r : ℝ) : Fin 1 → Fin 4 → ℂ :=
  fun _ ↦ ![Complex.I * (r : ℂ), 0, 0, 0]

private lemma radialRayTube1_mem_forwardTube {r : ℝ} (hr : 0 < r) :
    radialRayTube1 r ∈ ForwardTubeSet 1 := by
  intro j
  fin_cases j
  have him : imVec4 (radialRayTube1 r 0) = ![r, 0, 0, 0] := by
    ext μ; fin_cases μ <;> simp [radialRayTube1, imVec4]
  change imVec4 (radialRayTube1 r 0) ∈ ForwardCone4D
  rw [him]
  refine ⟨hr, ?_⟩
  unfold minkowskiSq4
  have h0 : (![r, 0, 0, 0] : Spacetime4) 0 = r := rfl
  have h1 : (![r, 0, 0, 0] : Spacetime4) 1 = 0 := rfl
  have h2 : (![r, 0, 0, 0] : Spacetime4) 2 = 0 := rfl
  have h3 : (![r, 0, 0, 0] : Spacetime4) 3 = 0 := rfl
  rw [h0, h1, h2, h3]
  nlinarith [sq_pos_of_pos hr]

private lemma continuous_radialRayTube1 : Continuous radialRayTube1 := by
  refine continuous_pi fun _ ↦ continuous_pi fun μ ↦ ?_
  fin_cases μ
  · exact continuous_const.mul Complex.continuous_ofReal
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

/-- **Continuity of `twoPointRadialOfOffDiag` on `(0, ∞)`
    (`continuousOn_twoPointRadialOfOffDiag`):**
    Follows directly from forward-tube holomorphy `tubeKernel_differentiableOn ... 1` restricted
    to the positive imaginary-time ray. -/
theorem continuousOn_twoPointRadialOfOffDiag
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0) :
    ContinuousOn (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal) (Set.Ioi 0) := by
  have hcont_ray : ContinuousOn
      (fun r : ℝ ↦ (tubeKernel hC₀ hlaws ho4 hreal 1 (radialRayTube1 r)).re) (Set.Ioi 0) := by
    refine Complex.continuous_re.comp_continuousOn ?_
    exact (tubeKernel_differentiableOn hC₀ hlaws ho4 hreal 1).continuousOn.comp
      continuous_radialRayTube1.continuousOn (fun _ hr ↦ radialRayTube1_mem_forwardTube hr)
  refine hcont_ray.congr fun r hr ↦ ?_
  have hr_pos : 0 < r := hr
  change (if 0 < r then (tubeKernel hC₀ hlaws ho4 hreal 1 (radialRayTube1 r)).re else 0) =
    (tubeKernel hC₀ hlaws ho4 hreal 1 (radialRayTube1 r)).re
  exact ite_eq_left hr_pos

/-- Along the positive imaginary-time ray `r > 0`, `tubeKernel ... 1 (radialRayTube1 r)` is purely
    real because `-star (radialRayTube1 r) = radialRayTube1 r` under `star_tubeKernel_eq`. -/
lemma tubeKernel_radialRay_eq_ofReal
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    {r : ℝ} (hr : 0 < r) :
    tubeKernel hC₀ hlaws ho4 hreal 1 (radialRayTube1 r) =
      (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal r : ℂ) := by
  have hstar_eq := star_tubeKernel_eq hC₀ hlaws ho4 hreal 1 (radialRayTube1_mem_forwardTube hr)
  have hrefl : (fun (j : Fin 1) (μ : Fin 4) ↦ -star (radialRayTube1 r (Fin.rev j) μ)) =
      radialRayTube1 r := by
    ext j μ
    fin_cases j
    fin_cases μ <;> simp [radialRayTube1]
  rw [hrefl] at hstar_eq
  have him0 : (tubeKernel hC₀ hlaws ho4 hreal 1 (radialRayTube1 r)).im = 0 := by
    have h1 := congrArg Complex.im hstar_eq
    simp only [Complex.star_def, Complex.conj_im] at h1
    linarith
  have hre : (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal r : ℂ).re =
      (tubeKernel hC₀ hlaws ho4 hreal 1 (radialRayTube1 r)).re := by
    rw [Complex.ofReal_re]
    change (if 0 < r then (tubeKernel hC₀ hlaws ho4 hreal 1 (radialRayTube1 r)).re else 0) =
      (tubeKernel hC₀ hlaws ho4 hreal 1 (radialRayTube1 r)).re
    exact ite_eq_left hr
  apply Complex.ext
  · exact hre.symm
  · rw [him0, Complex.ofReal_im]

/-- Four-dimensional Householder alignment in `O(4)`: every vector `w : Spacetime4` is mapped by an
    orthogonal matrix `Q : Matrix.orthogonalGroup (Fin 4) ℝ` to `(euclidNorm4 w, 0, 0, 0)`. -/
private lemma exists_o4_align_axis0 (w : Spacetime4) :
    ∃ Q : Matrix.orthogonalGroup (Fin 4) ℝ,
      o4Equiv4 Q w = ![euclidNorm4 w, 0, 0, 0] := by
  let r : ℝ := euclidNorm4 w
  have hr_sq : r ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 + (w 3) ^ 2 := by
    dsimp [r, euclidNorm4]
    rw [Real.sq_sqrt (euclidNormSq4_nonneg w), euclidNormSq4_eq]
  let target : Spacetime4 := ![r, 0, 0, 0]
  let u : Spacetime4 := w - target
  by_cases hu0 : euclidNormSq4 u = 0
  · have hweq : w = target := sub_eq_zero.mp ((euclidNormSq4_eq_zero_iff u).mp hu0)
    refine ⟨1, ?_⟩
    change Matrix.mulVec (1 : Matrix (Fin 4) (Fin 4) ℝ) w = target
    rw [Matrix.one_mulVec, hweq]
  · let d : ℝ := (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2
    have hd_eq : euclidNormSq4 u = d := euclidNormSq4_eq u
    have hd_ne : d ≠ 0 := hd_eq ▸ hu0
    let H : Matrix (Fin 4) (Fin 4) ℝ :=
      fun i j ↦ (if i = j then (1 : ℝ) else 0) - 2 * u i * u j / d
    have hH_symm : H.transpose = H := by
      ext i j
      change H j i = H i j
      dsimp only [H]
      by_cases hij : j = i
      · subst hij; rfl
      · have hji : i ≠ j := Ne.symm hij
        simp only [hij, hji, ↓reduceIte]
        ring
    have hH_sq : H * H = 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      fin_cases i <;> fin_cases j <;>
      · simp only [H, Matrix.one_apply, Fin.isValue, ↓reduceIte]
        field_simp [hd_ne]
        dsimp [d]
        ring
    have hH_orth : H ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff, hH_symm]
      exact hH_sq
    refine ⟨⟨H, hH_orth⟩, ?_⟩
    have hu0_eq : u 0 = w 0 - r := rfl
    have hu1_eq : u 1 = w 1 - 0 := rfl
    have hu2_eq : u 2 = w 2 - 0 := rfl
    have hu3_eq : u 3 = w 3 - 0 := rfl
    have hdot2 : 2 * (u 0 * w 0 + u 1 * w 1 + u 2 * w 2 + u 3 * w 3) = d := by
      dsimp [d]
      rw [hu0_eq, hu1_eq, hu2_eq, hu3_eq]
      linear_combination -hr_sq
    have h_sum_if : ∀ i : Fin 4,
        (if i = 0 then (1 : ℝ) else 0) * w 0 + (if i = 1 then 1 else 0) * w 1 +
          (if i = 2 then 1 else 0) * w 2 + (if i = 3 then 1 else 0) * w 3 = w i :=
      fun i ↦ by fin_cases i <;> simp
    ext i
    change Matrix.mulVec H w i = target i
    have hmul_i : Matrix.mulVec H w i =
        ((if i = 0 then (1 : ℝ) else 0) * w 0 + (if i = 1 then 1 else 0) * w 1 +
          (if i = 2 then 1 else 0) * w 2 + (if i = 3 then 1 else 0) * w 3) -
        u i * (2 * (u 0 * w 0 + u 1 * w 1 + u 2 * w 2 + u 3 * w 3)) / d := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      dsimp only [H]
      ring
    rw [hmul_i, h_sum_if i, hdot2, mul_div_cancel_right₀ (u i) hd_ne]
    change w i - (w i - target i) = target i
    ring

/-- **Positive-Time Radial Reduction of `tubeKernel` (`tubeKernel_wickVec_eq_twoPointRadial`):**
    For every four-vector `w : Spacetime4` in the positive Euclidean time half-space `0 < w 0`,
    `tubeKernel ... 1` at the Wick-rotated vector `(i w_0, w_1, w_2, w_3)` equals the real radial
    value `(twoPointRadialOfOffDiag ... (euclidNorm4 w) : ℂ)`. -/
theorem tubeKernel_wickVec_eq_twoPointRadial
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    {w : Spacetime4} (hw0 : 0 < w 0) :
    tubeKernel hC₀ hlaws ho4 hreal 1
      (fun _ μ ↦ if μ = 0 then Complex.I * (w 0 : ℂ) else (w μ : ℂ)) =
      (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ) := by
  have hr_pos : 0 < euclidNorm4 w := by
    unfold euclidNorm4
    refine Real.sqrt_pos.mpr ?_
    rw [euclidNormSq4_eq]
    nlinarith [sq_pos_of_pos hw0, sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
  obtain ⟨Q, hQ⟩ := exists_o4_align_axis0 w
  let x₀ : SpacetimeN 2 := ![0, w]
  have hx₀_ord : ∀ j : Fin 1, 0 < x₀ j.succ 0 - x₀ j.castSucc 0 := by
    intro j; fin_cases j
    simpa [x₀] using hw0
  have hQx₀_ord : ∀ j : Fin 1,
      0 < (o4EquivN 2 Q x₀) j.succ 0 - (o4EquivN 2 Q x₀) j.castSucc 0 := by
    intro j; fin_cases j
    have h0 : o4EquivN 2 Q x₀ 0 = 0 := map_zero (o4Equiv4 Q)
    have h1 : o4EquivN 2 Q x₀ 1 = ![euclidNorm4 w, 0, 0, 0] := hQ
    simp [h0, h1, hr_pos]
  have ho4_eq := wickDiff_o4_eq_of_schwinger_bridge
    (tubeKernel_differentiableOn hC₀ hlaws ho4 hreal 1).continuousOn
    (ho4 2)
    (fun F hord ↦ (tubeKernel_bridge_and_integrable hC₀ hlaws ho4 hreal 1 F hord).2)
    Q x₀ hx₀_ord hQx₀_ord
  have hwick_x₀ : wickDiff 1 x₀ =
      (fun _ μ ↦ if μ = 0 then Complex.I * (w 0 : ℂ) else (w μ : ℂ)) := by
    ext j μ; fin_cases j
    by_cases hμ : μ = 0 <;> simp [wickDiff, x₀, hμ]
  have hwick_Qx₀ : wickDiff 1 (o4EquivN 2 Q x₀) = radialRayTube1 (euclidNorm4 w) := by
    have h0 : o4EquivN 2 Q x₀ 0 = 0 := map_zero (o4Equiv4 Q)
    have h1 : o4EquivN 2 Q x₀ 1 = ![euclidNorm4 w, 0, 0, 0] := hQ
    ext j μ; fin_cases j
    fin_cases μ <;> simp [wickDiff, radialRayTube1, h0, h1]
  rw [← hwick_x₀, ← ho4_eq, hwick_Qx₀]
  exact tubeKernel_radialRay_eq_ofReal hC₀ hlaws ho4 hreal hr_pos

/-- Signed coordinate swap matrix in `O(4)` sending `(o4Equiv4 (hemiOrthogonal (μ, b)) y) μ = ± y
    0`,
    rotating the open coordinate hemisphere `{± w μ > euclidNorm4 w / 4}` onto `{y 0 >
    euclidNorm4 y / 4}`. -/
private def hemiMat (a : Fin 4 × Bool) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j ↦
    (if i = a.1 then (if a.2 then (1 : ℝ) else -1) else 1) *
      (if Equiv.swap (0 : Fin 4) a.1 i = j then 1 else 0)

private lemma hemiMat_mem_orthogonal (a : Fin 4 × Bool) :
    hemiMat a ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rcases a with ⟨μ, b⟩
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases μ <;> cases b <;> fin_cases i <;> fin_cases j <;>
    simp [hemiMat, Matrix.mul_apply, Equiv.swap_apply_def]

/-- Orthogonal transformation in `orthogonalGroup (Fin 4) ℝ` associated to signed axis `a : Fin 4 ×
    Bool`. -/
def hemiOrthogonal (a : Fin 4 × Bool) : Matrix.orthogonalGroup (Fin 4) ℝ :=
  ⟨hemiMat a, hemiMat_mem_orthogonal a⟩

private lemma hemiOrthogonal_apply_coord (a : Fin 4 × Bool) (y : Spacetime4) :
    (if a.2 then (1 : ℝ) else -1) * o4Equiv4 (hemiOrthogonal a) y a.1 = y 0 := by
  rcases a with ⟨μ, b⟩
  change (if b then (1 : ℝ) else -1) * Matrix.mulVec (hemiMat (μ, b)) y μ = y 0
  fin_cases μ <;> cases b <;>
    simp [hemiMat, Matrix.mulVec, dotProduct]

/-- Smooth regularized Euclidean radius `sqrt((δ / 8)^2 + |w|^2)`, strictly positive and `C^∞` on
    all `ℝ⁴`. -/
private def regRadius4 (δ : ℝ) (w : Spacetime4) : ℝ :=
  Real.sqrt ((δ / 8) ^ 2 + euclidNormSq4 w)

private lemma regRadius4_pos {δ : ℝ} (hδ : 0 < δ) (w : Spacetime4) :
    0 < regRadius4 δ w :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (pow_pos (by positivity) 2) (euclidNormSq4_nonneg w))

private lemma euclidNorm4_lt_regRadius4 {δ : ℝ} (hδ : 0 < δ) (w : Spacetime4) :
    euclidNorm4 w < regRadius4 δ w := by
  unfold euclidNorm4 regRadius4
  exact Real.sqrt_lt_sqrt (euclidNormSq4_nonneg w) (lt_add_of_pos_left _ (pow_pos (by positivity)
      2))

private lemma contDiff_regRadius4 {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (regRadius4 δ) := by
  unfold regRadius4 euclidNormSq4
  have hpoly : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun w : Spacetime4 ↦ (δ / 8) ^ 2 + ∑ μ : Fin 4, (w μ) ^ 2) :=
    contDiff_const.add (ContDiff.sum fun μ _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) μ).contDiff).pow 2)
  exact hpoly.sqrt fun w ↦ (add_pos_of_pos_of_nonneg (pow_pos (by positivity) 2)
    (Finset.sum_nonneg fun μ _ ↦ sq_nonneg (w μ))).ne'

/-- Unnormalized smooth hemisphere bump supported inside `{± w μ > euclidNorm4 w / 4}` and equal to
    `1`
    on the dominant coordinate sector whenever `euclidNormSq4 w ≥ (δ / 2)^2`. -/
private def hemiRawWeight (δ : ℝ) (a : Fin 4 × Bool) (w : Spacetime4) : ℝ :=
  Real.smoothTransition
    (2 * (4 * (if a.2 then (1 : ℝ) else -1) * w a.1 / regRadius4 δ w - 1))

private lemma hemiRawWeight_nonneg (δ : ℝ) (a : Fin 4 × Bool) (w : Spacetime4) :
    0 ≤ hemiRawWeight δ a w :=
  Real.smoothTransition.nonneg _

private lemma hemiRawWeight_contDiff {δ : ℝ} (hδ : 0 < δ) (a : Fin 4 × Bool) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (hemiRawWeight δ a) := by
  have hc_coord : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun w : Spacetime4 ↦ w a.1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) a.1).contDiff
  have hc_num : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun w : Spacetime4 ↦ 4 * (if a.2 then (1 : ℝ) else -1) * w a.1) :=
    contDiff_const.mul hc_coord
  have hc_div : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun w : Spacetime4 ↦ 4 * (if a.2 then (1 : ℝ) else -1) * w a.1 / regRadius4 δ w) :=
    hc_num.div (contDiff_regRadius4 hδ) (fun w ↦ (regRadius4_pos hδ w).ne')
  exact Real.smoothTransition.contDiff.comp (contDiff_const.mul (hc_div.sub contDiff_const))

private lemma hemiRawWeight_supp_hemisphere {δ : ℝ} (hδ : 0 < δ) {a : Fin 4 × Bool} {w : Spacetime4}
    (hne : hemiRawWeight δ a w ≠ 0) :
    euclidNorm4 w / 4 < (if a.2 then (1 : ℝ) else -1) * w a.1 := by
  have harg_pos : 0 < 2 * (4 * (if a.2 then (1 : ℝ) else -1) * w a.1 / regRadius4 δ w - 1) := by
    by_contra hle
    exact hne (Real.smoothTransition.zero_of_nonpos (not_lt.mp hle))
  have hr_pos := regRadius4_pos hδ w
  have h1 : 1 < 4 * (if a.2 then (1 : ℝ) else -1) * w a.1 / regRadius4 δ w := by linarith
  have h2 : regRadius4 δ w < 4 * ((if a.2 then (1 : ℝ) else -1) * w a.1) := by
    have := (lt_div_iff₀ hr_pos).mp h1
    linarith
  have h3 := euclidNorm4_lt_regRadius4 hδ w
  linarith

private lemma sum_hemiRawWeight_ge_one {δ : ℝ} (hδ : 0 < δ) {w : Spacetime4}
    (hw : (δ / 2) ^ 2 ≤ euclidNormSq4 w) :
    1 ≤ ∑ a : Fin 4 × Bool, hemiRawWeight δ a w := by
  have hmax : ∃ μ : Fin 4, euclidNormSq4 w / 4 ≤ (w μ) ^ 2 := by
    by_contra hall
    push Not at hall
    have h0 := hall 0; have h1 := hall 1; have h2 := hall 2; have h3 := hall 3
    have hsum := euclidNormSq4_eq w
    linarith
  obtain ⟨μ, hμ⟩ := hmax
  let b : Bool := decide (0 ≤ w μ)
  have hsgn : (if b then (1 : ℝ) else -1) * w μ = |w μ| := by
    by_cases h0 : 0 ≤ w μ
    · simp [b, h0, abs_of_nonneg h0]
    · have hlt : w μ < 0 := not_le.mp h0
      simp [b, h0, abs_of_neg hlt]
  have hsq_cmp : (3 * regRadius4 δ w) ^ 2 ≤ (8 * |w μ|) ^ 2 := by
    have hr_sq : (regRadius4 δ w) ^ 2 = (δ / 8) ^ 2 + euclidNormSq4 w :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (euclidNormSq4_nonneg w))
    rw [mul_pow, mul_pow, sq_abs, hr_sq]
    nlinarith
  have hr_pos := regRadius4_pos hδ w
  have hlt_lin : 3 * regRadius4 δ w ≤ 8 * |w μ| := by
    have habs := sq_le_sq.mp hsq_cmp
    rwa [abs_of_pos (by positivity), abs_of_nonneg (by positivity)] at habs
  have hge1 : 1 ≤ 2 * (4 * (if b then (1 : ℝ) else -1) * w μ / regRadius4 δ w - 1) := by
    rw [mul_assoc 4, hsgn]
    have hdiv : (3 : ℝ) ≤ 8 * |w μ| / regRadius4 δ w :=
      (le_div_iff₀ hr_pos).mpr (by linarith)
    have hsplit : 8 * |w μ| / regRadius4 δ w = 2 * (4 * |w μ| / regRadius4 δ w) := by ring
    linarith
  have hone : hemiRawWeight δ (μ, b) w = 1 :=
    Real.smoothTransition.one_of_one_le hge1
  calc (1 : ℝ) = hemiRawWeight δ (μ, b) w := hone.symm
    _ ≤ ∑ a : Fin 4 × Bool, hemiRawWeight δ a w :=
        Finset.single_le_sum (fun a _ ↦ hemiRawWeight_nonneg δ a w) (Finset.mem_univ (μ, b))

/-- Globally positive `C^∞` denominator `(1 - cutoff_δ(w)) + ∑_a hemiRawWeight δ a w ≥ 1` on `ℝ⁴`,
    agreeing identically with `∑_a hemiRawWeight δ a w` on `{euclidNormSq4 w ≥ δ^2}`. -/
private def hemiDenom (δ : ℝ) (w : Spacetime4) : ℝ :=
  (1 - Real.smoothTransition (2 * euclidNormSq4 w / δ ^ 2 - 1 / 2)) +
    ∑ a : Fin 4 × Bool, hemiRawWeight δ a w

private lemma hemiDenom_ge_one {δ : ℝ} (hδ : 0 < δ) (w : Spacetime4) :
    1 ≤ hemiDenom δ w := by
  unfold hemiDenom
  have hsum_nn : 0 ≤ ∑ a : Fin 4 × Bool, hemiRawWeight δ a w :=
    Finset.sum_nonneg fun a _ ↦ hemiRawWeight_nonneg δ a w
  have h1_sub_nn : 0 ≤ 1 - Real.smoothTransition (2 * euclidNormSq4 w / δ ^ 2 - 1 / 2) :=
    sub_nonneg.mpr (Real.smoothTransition.le_one _)
  by_cases hfar : (δ / 2) ^ 2 ≤ euclidNormSq4 w
  · linarith [sum_hemiRawWeight_ge_one hδ hfar]
  · replace hfar : euclidNormSq4 w < (δ / 2) ^ 2 := not_le.mp hfar
    have hle0 : 2 * euclidNormSq4 w / δ ^ 2 - 1 / 2 ≤ 0 := by
      have hdiv : 2 * euclidNormSq4 w / δ ^ 2 < 1 / 2 := by
        rw [div_lt_iff₀ (pow_pos hδ 2)]
        nlinarith
      linarith
    rw [Real.smoothTransition.zero_of_nonpos hle0]
    linarith

private lemma hemiDenom_contDiff {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (hemiDenom δ) := by
  unfold hemiDenom
  have heucl : ContDiff ℝ (↑(⊤ : ℕ∞)) euclidNormSq4 := by
    unfold euclidNormSq4
    exact ContDiff.sum fun μ _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) μ).contDiff).pow 2
  have hcut : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun w : Spacetime4 ↦ 1 - Real.smoothTransition (2 * euclidNormSq4 w / δ ^ 2 - 1 / 2)) :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul heucl).div_const (δ ^ 2)).sub contDiff_const))
  exact hcut.add (ContDiff.sum fun a _ ↦ hemiRawWeight_contDiff hδ a)

/-- Smooth normalized `O(4)`-hemisphere partition weight `hemiPartWeight δ a w ∈ [0, 1]`, summing
    to `1` on `{euclidNormSq4 w ≥ δ^2}` and supported strictly in `{± w μ > euclidNorm4 w / 4}`. -/
def hemiPartWeight (δ : ℝ) (a : Fin 4 × Bool) (w : Spacetime4) : ℝ :=
  hemiRawWeight δ a w / hemiDenom δ w

private lemma hemiPartWeight_contDiff {δ : ℝ} (hδ : 0 < δ) (a : Fin 4 × Bool) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (hemiPartWeight δ a) :=
  (hemiRawWeight_contDiff hδ a).div (hemiDenom_contDiff hδ)
    fun w ↦ (lt_of_lt_of_le one_pos (hemiDenom_ge_one hδ w)).ne'

private lemma sum_hemiPartWeight_eq_one {δ : ℝ} (hδ : 0 < δ) {w : Spacetime4}
    (hw : δ ^ 2 ≤ euclidNormSq4 w) :
    (∑ a : Fin 4 × Bool, hemiPartWeight δ a w) = 1 := by
  have hd_pos : 0 < hemiDenom δ w := lt_of_lt_of_le one_pos (hemiDenom_ge_one hδ w)
  have hcut1 : Real.smoothTransition (2 * euclidNormSq4 w / δ ^ 2 - 1 / 2) = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    have hdiv : (2 : ℝ) ≤ 2 * euclidNormSq4 w / δ ^ 2 :=
      (le_div_iff₀ (pow_pos hδ 2)).mpr (by linarith)
    linarith
  have hden_eq : hemiDenom δ w = ∑ a : Fin 4 × Bool, hemiRawWeight δ a w := by
    unfold hemiDenom; rw [hcut1]; ring
  unfold hemiPartWeight
  rw [← Finset.sum_div, ← hden_eq, div_self hd_pos.ne']

private lemma hemiPartWeight_supp_hemisphere {δ : ℝ} (hδ : 0 <
    δ) {a : Fin 4 × Bool} {w : Spacetime4}
    (hne : hemiPartWeight δ a w ≠ 0) :
    euclidNorm4 w / 4 < (if a.2 then (1 : ℝ) else -1) * w a.1 :=
  hemiRawWeight_supp_hemisphere hδ fun h0 ↦ hne (by simp [hemiPartWeight, h0])

/-- **Global Radial Integral Representation of `S 2` on `OffDiagSchwartzSubmodule 2`
    (`schwinger2_eq_integral_twoPointRadial`):**
    For **every** off-diagonal two-point test function `F : OffDiagSchwartzSubmodule 2`, the
    Euclidean two-point Schwinger pairing `S 2 F` equals the Bochner integral
    `∫ x : SpacetimeN 2, F.1 x * (twoPointRadialOfOffDiag ... (euclidNorm4 (x 0 - x 1)) : ℂ)`. -/
theorem schwinger2_eq_integral_twoPointRadial
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    (F : OffDiagSchwartzSubmodule 2) :
    S 2 F = ∫ x : SpacetimeN 2,
      F.1 x * (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 (x 0 - x 1)) : ℂ) := by
  rcases F.2 with ⟨δ, R, hδ, hR, hFsep⟩
  let rawPiece (a : Fin 4 × Bool) : SpacetimeN 2 → ℂ :=
    fun x ↦ (hemiPartWeight δ a (x 1 - x 0) : ℂ) * F.1 x
  have hPiece_cd : ∀ a : Fin 4 × Bool, ContDiff ℝ (↑(⊤ : ℕ∞)) (rawPiece a) := fun a ↦ by
    have hdiff_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : SpacetimeN 2 ↦ x 1 - x 0) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Spacetime4) 1).contDiff).sub
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Spacetime4) 0).contDiff)
    exact (Complex.ofRealCLM.contDiff.comp ((hemiPartWeight_contDiff hδ a).comp hdiff_cd)).mul
      F.1.smooth'
  have hPiece_cs : ∀ a : Fin 4 × Bool, HasCompactSupport (rawPiece a) := fun a ↦ by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : SpacetimeN 2)
        R) ?_
    intro x hx
    rw [Function.mem_support] at hx
    have hFx : F.1 x ≠ 0 := right_ne_zero_of_mul hx
    obtain ⟨hb, _⟩ := hFsep x hFx
    rw [Metric.mem_closedBall, dist_pi_le_iff hR.le]
    intro i
    rw [dist_pi_le_iff hR.le]
    intro μ
    have hsq : (x i μ) ^ 2 ≤ R ^ 2 :=
      (Finset.single_le_sum (fun ν _ ↦ sq_nonneg (x i ν)) (Finset.mem_univ μ)).trans (hb i)
    have habs : |x i μ| ≤ R := by
      have h2 := sq_le_sq.mp hsq
      rwa [abs_of_pos hR] at h2
    simpa [Real.dist_eq] using habs
  let F_piece (a : Fin 4 × Bool) : OffDiagSchwartzSubmodule 2 :=
    ⟨(hPiece_cs a).toSchwartzMap (hPiece_cd a),
      ⟨δ, R, hδ, hR, fun x hx ↦ hFsep x (right_ne_zero_of_mul hx)⟩⟩
  have hF_sum : F = ∑ a : Fin 4 × Bool, F_piece a := by
    apply Subtype.ext
    ext x
    change F.1 x = (∑ a : Fin 4 × Bool, (F_piece a).1) x
    have hsum_eval : (∑ a : Fin 4 × Bool, (F_piece a).1) x =
        ∑ a : Fin 4 × Bool, (hemiPartWeight δ a (x 1 - x 0) : ℂ) * F.1 x := by
      simp only [_root_.sum_apply]
      rfl
    rw [hsum_eval, ← Finset.sum_mul]
    by_cases hFx : F.1 x = 0
    · simp [hFx]
    · have hsep_x : δ ^ 2 ≤ euclidNormSq4 (x 1 - x 0) := (hFsep x hFx).2 1 0 (by decide)
      have h1 : (∑ a : Fin 4 × Bool, (hemiPartWeight δ a (x 1 - x 0) : ℂ)) = 1 := by
        rw [← Complex.ofReal_sum, sum_hemiPartWeight_eq_one hδ hsep_x, Complex.ofReal_one]
      rw [h1, one_mul]
  have hS_piece : ∀ a : Fin 4 × Bool,
      S 2 (F_piece a) = ∫ x : SpacetimeN 2,
        (F_piece a).1 x *
          (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 (x 0 - x 1)) : ℂ) := by
    intro a
    let Q := hemiOrthogonal a
    have hord_rot : ∀ y : SpacetimeN 2, (offDiagO4N 2 Q (F_piece a)).1 y ≠ 0 →
        ∀ j : Fin 1, 0 < y j.succ 0 - y j.castSucc 0 := by
      intro y hy j
      fin_cases j
      change rawPiece a (o4EquivN 2 Q y) ≠ 0 at hy
      have hw_ne : hemiPartWeight δ a (o4EquivN 2 Q y 1 - o4EquivN 2 Q y 0) ≠ 0 := by
        intro h0
        exact hy (by simp [rawPiece, h0])
      have hhemi := hemiPartWeight_supp_hemisphere hδ hw_ne
      have hmap_sub : o4EquivN 2 Q y 1 - o4EquivN 2 Q y 0 = o4Equiv4 Q (y 1 - y 0) :=
        (map_sub (o4Equiv4 Q) (y 1) (y 0)).symm
      rw [hmap_sub, hemiOrthogonal_apply_coord a (y 1 - y 0)] at hhemi
      have hnn : 0 ≤ euclidNorm4 (o4Equiv4 Q (y 1 - y 0)) / 4 := by
        unfold euclidNorm4; positivity
      have hpos : 0 < (y 1 - y 0) 0 := lt_of_le_of_lt hnn hhemi
      simpa using hpos
    rw [← ho4 2 Q (F_piece a),
      (tubeKernel_bridge_and_integrable hC₀ hlaws ho4 hreal 1 (offDiagO4N 2 Q (F_piece a))
          hord_rot).2]
    have hcongr_rot : ∀ y : SpacetimeN 2,
        (offDiagO4N 2 Q (F_piece a)).1 y * tubeKernel hC₀ hlaws ho4 hreal 1 (wickDiff 1 y) =
        (F_piece a).1 (o4EquivN 2 Q y) *
          (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal
            (euclidNorm4 (o4EquivN 2 Q y 0 - o4EquivN 2 Q y 1)) : ℂ) := by
      intro y
      by_cases hy : (offDiagO4N 2 Q (F_piece a)).1 y = 0
      · change (F_piece a).1 (o4EquivN 2 Q y) = 0 at hy
        simp [offDiagO4N, schwartzO4N, hy]
      · have hy_pos : 0 < (y 1 - y 0) 0 := hord_rot y hy 0
        have hw_eq : wickDiff 1 y =
            (fun _ μ ↦ if μ = 0 then Complex.I * (((y 1 - y 0) 0 : ℝ) : ℂ) else (((y 1
                - y 0) μ : ℝ) : ℂ)) := by
          ext j μ; fin_cases j; by_cases hμ : μ = 0 <;> simp [wickDiff, hμ]
        have hrad := tubeKernel_wickVec_eq_twoPointRadial hC₀ hlaws ho4 hreal hy_pos
        rw [hw_eq, hrad]
        have hnorm_eq : euclidNorm4 (y 1 - y 0) =
            euclidNorm4 (o4EquivN 2 Q y 0 - o4EquivN 2 Q y 1) := by
          unfold euclidNorm4
          congr 1
          have h1 : o4EquivN 2 Q y 0 - o4EquivN 2 Q y 1 = -(o4Equiv4 Q (y 1 - y 0)) := by
            change o4Equiv4 Q (y 0) - o4Equiv4 Q (y 1) = _
            rw [← map_sub, ← map_neg, neg_sub]
          rw [h1, euclidNormSq4_neg, euclidNormSq4_o4Equiv4]
        rw [hnorm_eq]
        rfl
    simp_rw [hcongr_rot]
    have hmp := Aperanton.Peristrophe.measurePreserving_o4EquivN 2 Q
    exact MeasurePreserving.integral_comp'
      (f := (o4EquivN 2 Q).toHomeomorph.toMeasurableEquiv) hmp
      (fun x : SpacetimeN 2 ↦ (F_piece a).1 x *
        (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 (x 0 - x 1)) : ℂ))
  have hcont_rad := continuousOn_twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal
  have hint_piece : ∀ a : Fin 4 × Bool, Integrable (fun x : SpacetimeN 2 ↦
      (F_piece a).1 x *
        (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 (x 0 - x 1)) : ℂ)) volume :=
    fun a ↦ integrable_offDiag2_mul_radial (F_piece a) hcont_rad
  conv_lhs => rw [hF_sum, map_sum]
  simp_rw [hS_piece]
  rw [← integral_finsetSum Finset.univ (fun a _ ↦ hint_piece a)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [← Finset.sum_mul]
  congr 1
  have hF_x := congrArg (fun H : OffDiagSchwartzSubmodule 2 ↦ H.1 x) hF_sum
  have hsum_eval : (∑ a : Fin 4 × Bool, F_piece a).1 x = ∑ a : Fin 4 × Bool, (F_piece a).1 x := by
    have hcoe : ((∑ a : Fin 4 × Bool, F_piece a : OffDiagSchwartzSubmodule 2).1) =
        ∑ a : Fin 4 × Bool, (F_piece a).1 := AddSubmonoidClass.coe_finsetSum F_piece Finset.univ
    rw [hcoe]
    simp only [_root_.sum_apply]
  exact (hF_x.trans hsum_eval).symm

/-- **Lattice-Origin Radial Two-Point Convergence (`latticeSchwinger2_tendsto_twoPointRadial`):**
    Whenever `latticeSchwinger` at bare couplings `β_lat m` converges to an `O(4)`-invariant real
    limit `S` obeying `OffDiagLimitLaws C₀ S`, the two-point lattice Schwinger pairings converge
    directly to the radial integral of `twoPointRadialOfOffDiag`. -/
theorem latticeSchwinger2_tendsto_twoPointRadial
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_lat : ℕ → ℝ)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    (hLat : ∀ F : OffDiagSchwartzSubmodule 2,
      Tendsto (fun m : ℕ ↦
        latticeSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) 2 F.1)
        atTop (𝓝 (S 2 F)))
    (F : OffDiagSchwartzSubmodule 2) :
    Tendsto (fun m : ℕ ↦
      latticeSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) 2 F.1)
      atTop
      (𝓝 (∫ x : SpacetimeN 2,
        F.1 x * (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 (x 0 - x 1)) : ℂ))) := by
  rw [← schwinger2_eq_integral_twoPointRadial hC₀ hlaws ho4 hreal F]
  exact hLat F

/-- **Connected Radial Two-Point Kernel & Turnkey `JW-2` Constructor
    (`buildShortDistanceAFClause4D`):**
    Subtracts `(vac1 ^ 2).re` (`vac1 : ℂ` with `(vac1 ^ 2).im = 0`, e.g. `vac1 = 0` or real `vac1`)
    from `twoPointRadialOfOffDiag` to assemble `ShortDistanceAsymptoticFreedomClause4D G L core`
    directly. -/
def buildShortDistanceAFClause4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (hlaws : OffDiagLimitLaws C₀ core.schwinger)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (core.schwinger n F).im = 0)
    {Λ_YM c_AF : ℝ} (hΛ_pos : 0 < Λ_YM) (hc_AF_pos : 0 < c_AF)
    (hBeta_log : Tendsto (fun m : ℕ ↦ core.β_lat m / Real.log (1 / core.a_lat m))
      atTop (𝓝 (oneLoopBetaSlope4D G L)))
    (hBeta_twoLoop : Tendsto
      (fun m : ℕ ↦
        core.β_lat m -
          oneLoopBetaSlope4D G L * Real.log (1 / (Λ_YM * core.a_lat m)) -
          oneLoopBetaSlope4D G L *
            (Hyperbaino.ymBeta1 (L.quotientDatum.root.dualCoxeter : ℝ) /
              (2 * Hyperbaino.ymBeta0 (L.quotientDatum.root.dualCoxeter : ℝ) ^ 2)) *
            Real.log (Real.log (1 / (Λ_YM * core.a_lat m))))
      atTop (𝓝 0))
    (vac1 : ℂ) (hvac_sq_im : (vac1 ^ 2).im = 0)
    (hSchw1 : ∀ f : OffDiagSchwartzSubmodule 1,
      core.schwinger 1 f = vac1 * (∫ x : SpacetimeN 1, f.1 x))
    (hAF_lim : Tendsto
      (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 *
        (twoPointRadialOfOffDiag hC₀ hlaws core.hSchwinger_o4 hreal r - (vac1 ^ 2).re))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 c_AF)) :
    ShortDistanceAsymptoticFreedomClause4D G L core where
  Λ_YM := Λ_YM
  hΛ_YM_pos := hΛ_pos
  c_AF := c_AF
  hc_AF_pos := hc_AF_pos
  hBeta_log_scaling := hBeta_log
  hBeta_twoLoop_asymptotic := hBeta_twoLoop
  vac1 := vac1
  hSchwinger1_const := hSchw1
  twoPointRadial := fun r ↦
    twoPointRadialOfOffDiag hC₀ hlaws core.hSchwinger_o4 hreal r - (vac1 ^ 2).re
  hTwoPointRadial_cont :=
    (continuousOn_twoPointRadialOfOffDiag hC₀ hlaws core.hSchwinger_o4 hreal).sub continuousOn_const
  hTwoPoint_conn_schwinger_rep := fun F ↦ by
    rw [schwinger2_eq_integral_twoPointRadial hC₀ hlaws core.hSchwinger_o4 hreal F]
    have hvac_eq : (((vac1 ^ 2).re : ℝ) : ℂ) = vac1 ^ 2 := by
      apply Complex.ext
      · exact Complex.ofReal_re _
      · rw [Complex.ofReal_im, hvac_sq_im]
    have hint1 := integrable_offDiag2_mul_radial F
      (continuousOn_twoPointRadialOfOffDiag hC₀ hlaws core.hSchwinger_o4 hreal)
    have hint2 : Integrable (fun x : SpacetimeN 2 ↦ F.1 x * vac1 ^ 2) volume :=
      (F.1.integrable (μ := volume)).mul_const (vac1 ^ 2)
    have hmul_int : vac1 ^ 2 * (∫ x : SpacetimeN 2, F.1 x) =
        ∫ x : SpacetimeN 2, F.1 x * vac1 ^ 2 := by
      rw [integral_mul_const, mul_comm]
    rw [hmul_int, ← integral_sub hint1 hint2]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Complex.ofReal_sub, hvac_eq]
    ring
  hShortDistance_af_limit := hAF_lim

end RadialTwoPointJW2

/-!
## Section 2 (`RW2`): Schwartz Directional Derivatives, Tensor Insertion `schwartzCons`, and
Product-State Density

Inserting a local quantum observable smeared with `h : 𝓢(ℝ⁴, ℂ)` at the front of an `s`-point
test function `G_fn : 𝓢((ℝ⁴)^s, ℂ)` forms `(schwartzCons h G_fn)(x) = h(x 0) * G_fn(Fin.tail x)`.
We establish joint Schwartz seminorm bounds and continuity of `schwartzCons`, prove directional
differentiation rules on Schwartz spaces, show that smooth compactly supported box cutoffs and
finite linear combinations of `schwartzProdOfCpt` are dense in every `SchwartzMap (SpacetimeN s) ℂ`,
and deduce the general multi-channel inner-product and formal Hermiticity laws across all Schwartz
functions on `MultiChannelCurvatureFieldSystem4D`.
-/

section SchwartzConsAndDensity

/-- Continuous linear directional derivative `(schwartzDirDerivCLM u F) x = fderiv ℝ F x u` on any
    real normed space `E`. -/
def schwartzDirDerivCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : E) :
    SchwartzMap E ℂ →L[ℂ] SchwartzMap E ℂ :=
  (SchwartzMap.evalCLM ℂ E ℂ u).comp (SchwartzMap.fderivCLM ℂ E ℂ)

@[simp]
lemma schwartzDirDerivCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E) (F : SchwartzMap E ℂ) (x : E) :
    schwartzDirDerivCLM u F x = fderiv ℝ F x u := rfl

private lemma iteratedFDeriv_succ_cons_eq_fderiv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (m : ℕ) (v₀ : E) (vt : Fin m → E) (z : E) :
    iteratedFDeriv ℝ (m + 1) g z (Fin.cons v₀ vt) =
      fderiv ℝ (fun w : E ↦ iteratedFDeriv ℝ m g w vt) z v₀ := by
  rw [iteratedFDeriv_succ_apply_left]
  simp only [Fin.cons_zero, Fin.tail_cons]
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ m g) z :=
    (hg.differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top m))) z
  have hcomp := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) ℂ vt).hasFDerivAt.comp z
    hd.hasFDerivAt).fderiv
  exact (ContinuousLinearMap.ext_iff.mp hcomp v₀).symm

/-- Commutation of directional `fderiv` and `iteratedFDeriv` on smooth functions via symmetry of
    second Fréchet derivatives (`isSymmSndFDerivAt`). -/
private lemma fderiv_iteratedFDeriv_apply_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    ∀ (m : ℕ) (vs : Fin m → E) (y u : E),
      fderiv ℝ (fun z : E ↦ iteratedFDeriv ℝ m g z vs) y u =
        iteratedFDeriv ℝ m (fun z : E ↦ fderiv ℝ g z u) y vs := by
  intro m
  induction m with
  | zero =>
    intro vs y u
    simp only [iteratedFDeriv_zero_apply]
  | succ m ih =>
    intro vs y u
    rw [← Fin.cons_self_tail vs]
    set v₀ := vs 0
    set vt := Fin.tail vs
    have hgu_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun z : E ↦ fderiv ℝ g z u) :=
      (ContinuousLinearMap.apply ℝ ℂ u).contDiff.comp (hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
    have hL_eq : (fun z : E ↦ iteratedFDeriv ℝ (m + 1) g z (Fin.cons v₀ vt)) =
        fun z : E ↦ fderiv ℝ (fun w : E ↦ iteratedFDeriv ℝ m g w vt) z v₀ :=
      funext fun z ↦ iteratedFDeriv_succ_cons_eq_fderiv hg m v₀ vt z
    have hR : iteratedFDeriv ℝ (m + 1) (fun z : E ↦ fderiv ℝ g z u) y (Fin.cons v₀ vt) =
        fderiv ℝ (fun z : E ↦ iteratedFDeriv ℝ m (fun w : E ↦ fderiv ℝ g w u) z vt) y v₀ :=
      iteratedFDeriv_succ_cons_eq_fderiv hgu_cd m v₀ vt y
    have hih_fn : (fun z : E ↦ iteratedFDeriv ℝ m (fun w : E ↦ fderiv ℝ g w u) z vt) =
        fun z : E ↦ fderiv ℝ (fun w : E ↦ iteratedFDeriv ℝ m g w vt) z u :=
      funext fun z ↦ (ih vt z u).symm
    rw [hL_eq, hR, hih_fn]
    let ψ : E → ℂ := fun w ↦ iteratedFDeriv ℝ m g w vt
    have hψ_diff : Differentiable ℝ (fderiv ℝ ψ) := by
      have hψ_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) ℂ vt).contDiff.comp
          (contDiff_infty.mpr fun k ↦ by
            have hk := hg.iteratedFDeriv_right (m := (k : ℕ∞)) (i := m) (by exact_mod_cast le_top)
            exact hk)
      exact (hψ_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)
    have hψ_c2 : ContDiffAt ℝ 2 ψ y := by
      have hψ_2 : ContDiff ℝ 2 ψ :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) ℂ vt).contDiff.comp
          (hg.iteratedFDeriv_right (m := (2 : ℕ∞)) (i := m) (by exact_mod_cast le_top))
      exact hψ_2.contDiffAt
    have heval_v₀ : fderiv ℝ (fun z : E ↦ fderiv ℝ ψ z v₀) y =
        (ContinuousLinearMap.apply ℝ ℂ v₀).comp (fderiv ℝ (fderiv ℝ ψ) y) :=
      ((ContinuousLinearMap.apply ℝ ℂ v₀).hasFDerivAt.comp y (hψ_diff y).hasFDerivAt).fderiv
    have heval_u : fderiv ℝ (fun z : E ↦ fderiv ℝ ψ z u) y =
        (ContinuousLinearMap.apply ℝ ℂ u).comp (fderiv ℝ (fderiv ℝ ψ) y) :=
      ((ContinuousLinearMap.apply ℝ ℂ u).hasFDerivAt.comp y (hψ_diff y).hasFDerivAt).fderiv
    change fderiv ℝ (fun z : E ↦ fderiv ℝ ψ z v₀) y u =
      fderiv ℝ (fun z : E ↦ fderiv ℝ ψ z u) y v₀
    rw [heval_v₀, heval_u]
    have hsymm : IsSymmSndFDerivAt ℝ ψ y :=
      hψ_c2.isSymmSndFDerivAt (by simp)
    exact hsymm.eq u v₀

private def headCLM (s : ℕ) : SpacetimeN (s + 1) →L[ℝ] Spacetime4 :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (s + 1) ↦ Spacetime4) 0

private def tailCLM (s : ℕ) : SpacetimeN (s + 1) →L[ℝ] SpacetimeN s :=
  ContinuousLinearMap.pi fun j : Fin s ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (s + 1) ↦ Spacetime4) j.succ

private lemma opNorm_headCLM_le_one (s : ℕ) : ‖headCLM s‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    change ‖x 0‖ ≤ 1 * ‖x‖
    rw [one_mul]
    exact norm_le_pi_norm x (0 : Fin (s + 1))

private lemma opNorm_tailCLM_le_one (s : ℕ) : ‖tailCLM s‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg x)]
    intro j
    exact norm_le_pi_norm x j.succ

private lemma norm_pow_le_add_head_tail {s : ℕ} (k : ℕ) (x : SpacetimeN (s + 1)) :
    ‖x‖ ^ k ≤ ‖headCLM s x‖ ^ k + ‖tailCLM s x‖ ^ k := by
  have hmax : ‖x‖ ≤ max ‖headCLM s x‖ ‖tailCLM s x‖ := by
    rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))]
    intro i
    refine Fin.cases ?_ ?_ i
    · exact le_max_left _ _
    · intro j
      exact (norm_le_pi_norm (tailCLM s x) j).trans (le_max_right _ _)
  rcases max_choice ‖headCLM s x‖ ‖tailCLM s x‖ with hL | hR
  · calc ‖x‖ ^ k ≤ (max ‖headCLM s x‖ ‖tailCLM s x‖) ^ k :=
          pow_le_pow_left₀ (norm_nonneg x) hmax k
      _ = ‖headCLM s x‖ ^ k := by rw [hL]
      _ ≤ ‖headCLM s x‖ ^ k + ‖tailCLM s x‖ ^ k :=
          le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) k)
  · calc ‖x‖ ^ k ≤ (max ‖headCLM s x‖ ‖tailCLM s x‖) ^ k :=
          pow_le_pow_left₀ (norm_nonneg x) hmax k
      _ = ‖tailCLM s x‖ ^ k := by rw [hR]
      _ ≤ ‖headCLM s x‖ ^ k + ‖tailCLM s x‖ ^ k :=
          le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) k)

private lemma norm_iteratedFDeriv_comp_clm_le_one {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (L : E₁ →L[ℝ] E₂) (hL : ‖L‖ ≤ 1) {f : E₂ → ℂ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (i : ℕ) (x : E₁) :
    ‖iteratedFDeriv ℝ i (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ i f (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right (hf.of_le (WithTop.coe_le_coe.mpr le_top)) x le_rfl]
  have hcomp := (iteratedFDeriv ℝ i f (L x)).norm_compContinuousLinearMap_le (fun _ : Fin i ↦ L)
  have hprod : (∏ _ : Fin i, ‖L‖) ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg L) hL
  calc ‖(iteratedFDeriv ℝ i f (L x)).compContinuousLinearMap (fun _ : Fin i ↦ L)‖
      ≤ ‖iteratedFDeriv ℝ i f (L x)‖ * ∏ _ : Fin i, ‖L‖ := hcomp
    _ ≤ ‖iteratedFDeriv ℝ i f (L x)‖ * 1 := mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ i f (L x)‖ := mul_one _

private def schwartzConsRaw {s : ℕ} (h : SchwartzMap Spacetime4 ℂ)
    (G_fn : SchwartzMap (SpacetimeN s) ℂ) (x : SpacetimeN (s + 1)) : ℂ :=
  h (headCLM s x) * G_fn (tailCLM s x)

private lemma schwartzConsRaw_decay_bound {s : ℕ} (h : SchwartzMap Spacetime4 ℂ)
    (G_fn : SchwartzMap (SpacetimeN s) ℂ) (k n : ℕ) (x : SpacetimeN (s + 1)) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (schwartzConsRaw h G_fn) x‖ ≤
      (2 : ℝ) ^ (n + 1) *
        ((Finset.Iic ((k, n) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ Spacetime4 ℂ) h) *
        ((Finset.Iic ((k, n) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN s) ℂ) G_fn) := by
  let fL : SpacetimeN (s + 1) → ℂ := h ∘ headCLM s
  let gR : SpacetimeN (s + 1) → ℂ := G_fn ∘ tailCLM s
  have hfL_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) fL := h.smooth'.comp (headCLM s).contDiff
  have hgR_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) gR := G_fn.smooth'.comp (tailCLM s).contDiff
  have hmul_le := norm_iteratedFDeriv_mul_le hfL_cd hgR_cd x (n :=
      n) (WithTop.coe_le_coe.mpr le_top)
  let Sh : ℝ := (Finset.Iic ((k, n) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ Spacetime4 ℂ) h
  let SG : ℝ := (Finset.Iic ((k, n) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN s) ℂ) G_fn
  have hSh_nn : 0 ≤ Sh := apply_nonneg _ _
  have hterm : ∀ i ∈ Finset.range (n + 1),
      ‖x‖ ^ k * (‖iteratedFDeriv ℝ i fL x‖ * ‖iteratedFDeriv ℝ (n - i) gR x‖) ≤ 2 * Sh * SG := by
    intro i hi
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hni_le : n - i ≤ n := Nat.sub_le n i
    have hL_norm : ‖iteratedFDeriv ℝ i fL x‖ ≤ ‖iteratedFDeriv ℝ i h (headCLM s x)‖ :=
      norm_iteratedFDeriv_comp_clm_le_one (headCLM s) (opNorm_headCLM_le_one s) h.smooth' i x
    have hR_norm : ‖iteratedFDeriv ℝ (n - i) gR x‖ ≤
        ‖iteratedFDeriv ℝ (n - i) G_fn (tailCLM s x)‖ :=
      norm_iteratedFDeriv_comp_clm_le_one (tailCLM s) (opNorm_tailCLM_le_one s) G_fn.smooth' (n
          - i) x
    have hsem_hk : ‖headCLM s x‖ ^ k * ‖iteratedFDeriv ℝ i h (headCLM s x)‖ ≤ Sh :=
      (SchwartzMap.le_seminorm ℂ k i h (headCLM s x)).trans
        (Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ Spacetime4 ℂ)
          (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨le_rfl, hi_le⟩))) h)
    have hsem_h0 : ‖iteratedFDeriv ℝ i h (headCLM s x)‖ ≤ Sh := by
      have h0 := SchwartzMap.le_seminorm ℂ 0 i h (headCLM s x)
      rw [pow_zero, one_mul] at h0
      exact h0.trans (Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ Spacetime4 ℂ)
        (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨Nat.zero_le k, hi_le⟩))) h)
    have hsem_Gk : ‖tailCLM s x‖ ^ k * ‖iteratedFDeriv ℝ (n - i) G_fn (tailCLM s x)‖ ≤ SG :=
      (SchwartzMap.le_seminorm ℂ k (n - i) G_fn (tailCLM s x)).trans
        (Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ (SpacetimeN s) ℂ)
          (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨le_rfl, hni_le⟩))) G_fn)
    have hsem_G0 : ‖iteratedFDeriv ℝ (n - i) G_fn (tailCLM s x)‖ ≤ SG := by
      have h0 := SchwartzMap.le_seminorm ℂ 0 (n - i) G_fn (tailCLM s x)
      rw [pow_zero, one_mul] at h0
      exact h0.trans (Seminorm.le_def.mp (Finset.le_sup (f :=
          schwartzSeminormFamily ℂ (SpacetimeN s) ℂ)
        (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨Nat.zero_le k, hni_le⟩))) G_fn)
    have hsplit := norm_pow_le_add_head_tail k x
    calc ‖x‖ ^ k * (‖iteratedFDeriv ℝ i fL x‖ * ‖iteratedFDeriv ℝ (n - i) gR x‖)
        ≤ (‖headCLM s x‖ ^ k + ‖tailCLM s x‖ ^ k) *
            (‖iteratedFDeriv ℝ i h (headCLM s x)‖ *
             ‖iteratedFDeriv ℝ (n - i) G_fn (tailCLM s x)‖) :=
          mul_le_mul hsplit (mul_le_mul hL_norm hR_norm (norm_nonneg _) (norm_nonneg _))
            (by positivity) (by positivity)
      _ = (‖headCLM s x‖ ^ k * ‖iteratedFDeriv ℝ i h (headCLM s x)‖) *
            ‖iteratedFDeriv ℝ (n - i) G_fn (tailCLM s x)‖ +
          ‖iteratedFDeriv ℝ i h (headCLM s x)‖ *
            (‖tailCLM s x‖ ^ k * ‖iteratedFDeriv ℝ (n - i) G_fn (tailCLM s x)‖) := by ring
      _ ≤ Sh * SG + Sh * SG :=
          add_le_add (mul_le_mul hsem_hk hsem_G0 (norm_nonneg _) hSh_nn)
            (mul_le_mul hsem_h0 hsem_Gk (by positivity) hSh_nn)
      _ = 2 * Sh * SG := by ring
  have hsum_choose : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = (2 : ℝ) ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (schwartzConsRaw h G_fn) x‖
      ≤ ‖x‖ ^ k * ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i fL x‖ * ‖iteratedFDeriv ℝ (n - i) gR x‖ :=
        mul_le_mul_of_nonneg_left hmul_le (by positivity)
    _ = ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * (‖x‖ ^ k * (‖iteratedFDeriv ℝ i fL x‖ * ‖iteratedFDeriv ℝ (n
              - i) gR x‖)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (2 * Sh * SG) :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hterm i hi) (Nat.cast_nonneg _)
    _ = (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) * (2 * Sh * SG) :=
        (Finset.sum_mul _ _ _).symm
    _ = (2 : ℝ) ^ (n + 1) * Sh * SG := by rw [hsum_choose, pow_succ]; ring

/-- **Schwartz Tensor Insertion (`schwartzCons`):**
    Prepends a single-point test function `h : SchwartzMap Spacetime4 ℂ` to an `s`-point test
    function `G_fn : SchwartzMap (SpacetimeN s) ℂ` via `(schwartzCons h G_fn) x = h (x 0) * G_fn
    (Fin.tail x)`. -/
def schwartzCons {s : ℕ} (h : SchwartzMap Spacetime4 ℂ)
    (G_fn : SchwartzMap (SpacetimeN s) ℂ) : SchwartzMap (SpacetimeN (s + 1)) ℂ where
  toFun := schwartzConsRaw h G_fn
  smooth' := (h.smooth'.comp (headCLM s).contDiff).mul (G_fn.smooth'.comp (tailCLM s).contDiff)
  decay' k n :=
    ⟨(2 : ℝ) ^ (n + 1) *
        ((Finset.Iic ((k, n) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ Spacetime4 ℂ) h) *
        ((Finset.Iic ((k, n) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN s) ℂ) G_fn),
      fun x ↦ schwartzConsRaw_decay_bound h G_fn k n x⟩

@[simp]
lemma schwartzCons_apply {s : ℕ} (h : SchwartzMap Spacetime4 ℂ)
    (G_fn : SchwartzMap (SpacetimeN s) ℂ) (x : SpacetimeN (s + 1)) :
    schwartzCons h G_fn x = h (x 0) * G_fn (Fin.tail x) := rfl

lemma schwartzCons_seminorm_le {s : ℕ} (h : SchwartzMap Spacetime4 ℂ)
    (G_fn : SchwartzMap (SpacetimeN s) ℂ) (k n : ℕ) :
    SchwartzMap.seminorm ℂ k n (schwartzCons h G_fn) ≤
      (2 : ℝ) ^ (n + 1) *
        ((Finset.Iic ((k, n) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ Spacetime4 ℂ) h) *
        ((Finset.Iic ((k, n) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN s) ℂ) G_fn) :=
  SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity) (schwartzConsRaw_decay_bound h G_fn k n)

lemma schwartzCons_add_left {s : ℕ} (h₁ h₂ : SchwartzMap Spacetime4 ℂ)
    (G_fn : SchwartzMap (SpacetimeN s) ℂ) :
    schwartzCons (h₁ + h₂) G_fn = schwartzCons h₁ G_fn + schwartzCons h₂ G_fn := by
  ext x; simp [schwartzCons_apply, add_mul]

lemma schwartzCons_add_right {s : ℕ} (h : SchwartzMap Spacetime4 ℂ)
    (G₁ G₂ : SchwartzMap (SpacetimeN s) ℂ) :
    schwartzCons h (G₁ + G₂) = schwartzCons h G₁ + schwartzCons h G₂ := by
  ext x; simp [schwartzCons_apply, mul_add]

lemma schwartzCons_smul_left {s : ℕ} (c : ℂ) (h : SchwartzMap Spacetime4 ℂ)
    (G_fn : SchwartzMap (SpacetimeN s) ℂ) :
    schwartzCons (c • h) G_fn = c • schwartzCons h G_fn := by
  ext x; simp [schwartzCons_apply, mul_assoc]

lemma schwartzCons_smul_right {s : ℕ} (c : ℂ) (h : SchwartzMap Spacetime4 ℂ)
    (G_fn : SchwartzMap (SpacetimeN s) ℂ) :
    schwartzCons h (c • G_fn) = c • schwartzCons h G_fn := by
  ext x; simp [schwartzCons_apply]; ring

lemma schwartzCons_zero_left {s : ℕ} (G_fn : SchwartzMap (SpacetimeN s) ℂ) :
    schwartzCons 0 G_fn = 0 := by
  ext x; simp [schwartzCons_apply]

lemma schwartzCons_zero_right {s : ℕ} (h : SchwartzMap Spacetime4 ℂ) :
    schwartzCons h (0 : SchwartzMap (SpacetimeN s) ℂ) = 0 := by
  ext x; simp [schwartzCons_apply]

private lemma continuous_of_schwartz_seminorm_bound
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (T : SchwartzMap E₁ ℂ → SchwartzMap E₂ ℂ)
    (hsub : ∀ f g : SchwartzMap E₁ ℂ, T f - T g = T (f - g))
    (hbound : ∀ k n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ f : SchwartzMap E₁ ℂ,
      SchwartzMap.seminorm ℂ k n (T f) ≤
        C * ((Finset.Iic ((k, n) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ E₁ ℂ) f)) :
    Continuous T := by
  rw [continuous_iff_continuousAt]
  intro f₀
  rw [ContinuousAt, (schwartz_withSeminorms ℂ E₂ ℂ).tendsto_nhds _ _]
  intro ⟨k, n⟩ ε hε
  obtain ⟨C, hC_nn, hC_le⟩ := hbound k n
  let C₁ : ℝ := C + 1
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; linarith
  let p : Seminorm ℂ (SchwartzMap E₁ ℂ) :=
    (Finset.Iic ((k, n) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ E₁ ℂ)
  have hp_cont : Continuous p :=
    Seminorm.continuous_finsetSup fun i _ ↦
      (schwartz_withSeminorms ℂ E₁ ℂ).continuous_seminorm i
  have hnhds : ∀ᶠ f in 𝓝 f₀, p (f - f₀) < ε / C₁ :=
    (isOpen_lt (hp_cont.comp (continuous_id.sub continuous_const)) continuous_const).mem_nhds
      (by simp [sub_self, div_pos hε hC₁_pos])
  filter_upwards [hnhds] with f hf
  change SchwartzMap.seminorm ℂ k n (T f - T f₀) < ε
  rw [hsub f f₀]
  calc SchwartzMap.seminorm ℂ k n (T (f - f₀))
      ≤ C * p (f - f₀) := hC_le (f - f₀)
    _ ≤ C₁ * p (f - f₀) := mul_le_mul_of_nonneg_right (by dsimp [C₁]; linarith) (apply_nonneg p _)
    _ < C₁ * (ε / C₁) := mul_lt_mul_of_pos_left hf hC₁_pos
    _ = ε := mul_div_cancel₀ ε hC₁_pos.ne'

/-- Continuous linear map `h ↦ schwartzCons h G_fn` for fixed
    `G_fn : SchwartzMap (SpacetimeN s) ℂ`. -/
def schwartzConsLeftCLM {s : ℕ} (G_fn : SchwartzMap (SpacetimeN s) ℂ) :
    SchwartzMap Spacetime4 ℂ →L[ℂ] SchwartzMap (SpacetimeN (s + 1)) ℂ where
  toFun h := schwartzCons h G_fn
  map_add' h₁ h₂ := schwartzCons_add_left h₁ h₂ G_fn
  map_smul' c h := schwartzCons_smul_left c h G_fn
  cont := continuous_of_schwartz_seminorm_bound (fun h ↦ schwartzCons h G_fn)
    (fun h₁ h₂ ↦ by ext x; simp [schwartzCons_apply, sub_mul])
    (fun k n ↦ ⟨(2 : ℝ) ^ (n + 1) *
        ((Finset.Iic ((k, n) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN s) ℂ) G_fn),
      by positivity,
      fun h ↦ by
        have hb := schwartzCons_seminorm_le h G_fn k n
        linarith⟩)

@[simp]
lemma schwartzConsLeftCLM_apply {s : ℕ} (G_fn : SchwartzMap (SpacetimeN s) ℂ)
    (h : SchwartzMap Spacetime4 ℂ) :
    schwartzConsLeftCLM G_fn h = schwartzCons h G_fn := rfl

/-- Continuous linear map `G_fn ↦ schwartzCons h G_fn` for fixed `h : SchwartzMap Spacetime4 ℂ`. -/
def schwartzConsRightCLM (s : ℕ) (h : SchwartzMap Spacetime4 ℂ) :
    SchwartzMap (SpacetimeN s) ℂ →L[ℂ] SchwartzMap (SpacetimeN (s + 1)) ℂ where
  toFun G_fn := schwartzCons h G_fn
  map_add' G₁ G₂ := schwartzCons_add_right h G₁ G₂
  map_smul' c G_fn := schwartzCons_smul_right c h G_fn
  cont := continuous_of_schwartz_seminorm_bound (fun G_fn ↦ schwartzCons h G_fn)
    (fun G₁ G₂ ↦ by ext x; simp [schwartzCons_apply, mul_sub])
    (fun k n ↦ ⟨(2 : ℝ) ^ (n + 1) *
        ((Finset.Iic ((k, n) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ Spacetime4 ℂ) h),
      by positivity,
      fun G_fn ↦ schwartzCons_seminorm_le h G_fn k n⟩)

@[simp]
lemma schwartzConsRightCLM_apply (s : ℕ) (h : SchwartzMap Spacetime4 ℂ)
    (G_fn : SchwartzMap (SpacetimeN s) ℂ) :
    schwartzConsRightCLM s h G_fn = schwartzCons h G_fn := rfl

/-- Continuous linear map `G_fn ↦ schwartzStarRevProd r s F G_fn` for fixed `F`. -/
def schwartzStarRevProdRightCLM (r s : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ) :
    SchwartzMap (SpacetimeN s) ℂ →L[ℂ] SchwartzMap (SpacetimeN (r + s)) ℂ where
  toFun G_fn := schwartzStarRevProd r s F G_fn
  map_add' G₁ G₂ := schwartzStarRevProd_add_right r s F G₁ G₂
  map_smul' c G_fn := schwartzStarRevProd_smul_right r s c F G_fn
  cont := continuous_of_schwartz_seminorm_bound (fun G_fn ↦ schwartzStarRevProd r s F G_fn)
    (fun G₁ G₂ ↦ by ext x; simp [schwartzStarRevProd_apply, mul_sub])
    (fun k n ↦ ⟨(2 : ℝ) ^ (n + 1) *
        ((Finset.Iic ((k, n) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN r) ℂ) F),
      by positivity,
      fun G_fn ↦ schwartzStarRevProd_seminorm_le r s F G_fn k n⟩)

/-- Continuous `ℝ`-linear map `F ↦ schwartzStarRevProd r s F G_fn` for fixed `G_fn`. -/
def schwartzStarRevProdLeftCLM (r s : ℕ) (G_fn : SchwartzMap (SpacetimeN s) ℂ) :
    SchwartzMap (SpacetimeN r) ℂ →L[ℝ] SchwartzMap (SpacetimeN (r + s)) ℂ where
  toFun F := schwartzStarRevProd r s F G_fn
  map_add' F₁ F₂ := schwartzStarRevProd_add_left r s F₁ F₂ G_fn
  map_smul' c F := by
    change schwartzStarRevProd r s ((c : ℂ) • F) G_fn = c • schwartzStarRevProd r s F G_fn
    rw [schwartzStarRevProd_smul_left, Complex.star_def, Complex.conj_ofReal]
    rfl
  cont := continuous_of_schwartz_seminorm_bound (fun F ↦ schwartzStarRevProd r s F G_fn)
    (fun F₁ F₂ ↦ by ext x; simp [schwartzStarRevProd_apply, sub_mul])
    (fun k n ↦ ⟨(2 : ℝ) ^ (n + 1) *
        ((Finset.Iic ((k, n) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN s) ℂ) G_fn),
      by positivity,
      fun F ↦ by
        have hb := schwartzStarRevProd_seminorm_le r s F G_fn k n
        linarith⟩)

/-- Exact agreement of `schwartzCons` with `schwartzProdOfCpt (s + 1)` on compactly supported
    factors. -/
theorem schwartzCons_prodOfCpt {s : ℕ} (R : ℝ) (hR : 0 < R)
    (h : SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
    (hh : ∀ v : Spacetime4, h v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) :
    schwartzCons h (schwartzProdOfCpt s R g hR hg) =
      schwartzProdOfCpt (s + 1) R (Fin.cons h g) hR (fun k ↦ by
        refine Fin.cases ?_ ?_ k
        · exact hh
        · intro j; exact hg j) := by
  ext x
  rw [schwartzCons_apply, schwartzProdOfCpt_apply, schwartzProdOfCpt_apply, Fin.prod_univ_succ]
  rfl

/-- Set of compactly supported `s`-point tensor-product Schwartz test functions
    `schwartzProdOfCpt`. -/
def CptProdSchwartzSet (s : ℕ) : Set (SchwartzMap (SpacetimeN s) ℂ) :=
  {P | ∃ (R : ℝ) (hR : 0 < R) (g : Fin s → SchwartzMap Spacetime4 ℂ)
    (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2),
    P = schwartzProdOfCpt s R g hR hg}

private lemma contDiff_finset_prod_real {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset ι) (g : ι → E → ℝ)
    (hg : ∀ i ∈ S, ContDiff ℝ (↑(⊤ : ℕ∞)) (g i)) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x ↦ ∏ i ∈ S, g i x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using (contDiff_const : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun _ : E ↦ (1 : ℝ)))
  | @insert a S ha ih =>
    have heq : (fun x : E ↦ ∏ i ∈ insert a S, g i x) =
        fun x : E ↦ g a x * ∏ i ∈ S, g i x :=
      funext fun _ ↦ Finset.prod_insert ha
    rw [heq]
    exact (hg a (Finset.mem_insert_self a S)).mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Smooth unit sup-ball plateau bump on `SpacetimeN s`, equal to `1` on `‖x‖ < 1` and vanishing
    for `‖x‖ > 2`. -/
private def unitBoxBumpRaw (s : ℕ) (x : SpacetimeN s) : ℂ :=
  ((∏ i : Fin s, ∏ μ : Fin 4,
      Real.smoothTransition (2 - x i μ) * Real.smoothTransition (2 + x i μ) : ℝ) : ℂ)

private lemma unitBoxBumpRaw_props (s : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (unitBoxBumpRaw s) ∧
    HasCompactSupport (unitBoxBumpRaw s) ∧
    (∀ x : SpacetimeN s, ‖x‖ < 1 → unitBoxBumpRaw s x = 1) ∧
    (∀ x : SpacetimeN s, unitBoxBumpRaw s x ≠ 0 → ‖x‖ ≤ 2) := by
  have hcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (unitBoxBumpRaw s) := by
    have hcd_re : ContDiff ℝ (↑(⊤ : ℕ∞))
        (fun x : SpacetimeN s ↦ ∏ i : Fin s, ∏ μ : Fin 4,
          Real.smoothTransition (2 - x i μ) * Real.smoothTransition (2 + x i μ)) :=
      contDiff_finset_prod_real Finset.univ _ fun i _ ↦
        contDiff_finset_prod_real Finset.univ _ fun μ _ ↦ by
          have hc : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : SpacetimeN s ↦ x i μ) :=
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) μ).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ Spacetime4) i)).contDiff
          exact (Real.smoothTransition.contDiff.comp (contDiff_const.sub hc)).mul
            (Real.smoothTransition.contDiff.comp (contDiff_const.add hc))
    exact Complex.ofRealCLM.contDiff.comp hcd_re
  have hsupp : ∀ x : SpacetimeN s, unitBoxBumpRaw s x ≠ 0 → ‖x‖ ≤ 2 := by
    intro x hx
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro μ
    rw [Real.norm_eq_abs]
    have hre_ne : (∏ a : Fin s, ∏ ν : Fin 4,
        Real.smoothTransition (2 - x a ν) * Real.smoothTransition (2 + x a ν)) ≠ 0 :=
      fun h0 ↦ hx (by simp [unitBoxBumpRaw, h0])
    have hi := (Finset.prod_ne_zero_iff.mp hre_ne) i (Finset.mem_univ i)
    have hμ := (Finset.prod_ne_zero_iff.mp hi) μ (Finset.mem_univ μ)
    have hp1 : 0 < 2 - x i μ := by
      by_contra hle; exact (left_ne_zero_of_mul hμ) (Real.smoothTransition.zero_of_nonpos
          (not_lt.mp hle))
    have hp2 : 0 < 2 + x i μ := by
      by_contra hle; exact (right_ne_zero_of_mul hμ) (Real.smoothTransition.zero_of_nonpos
          (not_lt.mp hle))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcs : HasCompactSupport (unitBoxBumpRaw s) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : SpacetimeN s) 2)
      fun x hx ↦ by simpa [Metric.mem_closedBall,
          dist_zero_right] using hsupp x (Function.mem_support.mp hx)
  refine ⟨hcd, hcs, fun x hx ↦ ?_, hsupp⟩
  unfold unitBoxBumpRaw
  have hprod1 : (∏ i : Fin s, ∏ μ : Fin 4,
      Real.smoothTransition (2 - x i μ) * Real.smoothTransition (2 + x i μ)) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun μ _ ↦ ?_
    have hc : |x i μ| < 1 := by
      have h1 : ‖x i μ‖ ≤ ‖x i‖ := norm_le_pi_norm (x i) μ
      have h2 : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
      rw [Real.norm_eq_abs] at h1
      linarith
    have hd := abs_lt.mp hc
    rw [Real.smoothTransition.one_of_one_le (by linarith [hd.2]),
      Real.smoothTransition.one_of_one_le (by linarith [hd.1]), mul_one]
  simp [hprod1]

private def unitBoxSchwartzN (s : ℕ) : SchwartzMap (SpacetimeN s) ℂ :=
  (unitBoxBumpRaw_props s).2.1.toSchwartzMap (unitBoxBumpRaw_props s).1

/-- Smooth box cutoff `schwartzBoxCutoffN s N G` equal to `G` on `‖x‖ < N + 1` and supported in
    `‖x‖ ≤ 2 * (N + 1)`. -/
def schwartzBoxCutoffN (s N : ℕ) (G : SchwartzMap (SpacetimeN s) ℂ) :
    SchwartzMap (SpacetimeN s) ℂ :=
  let R_N : ℝ := (N : ℝ) + 1
  have hR_pos : 0 < R_N := by positivity
  have hcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : SpacetimeN s ↦ unitBoxSchwartzN s (R_N⁻¹ • x) * G x) :=
    ((unitBoxSchwartzN s).smooth'.comp (contDiff_id.const_smul R_N⁻¹)).mul G.smooth'
  have hcs : HasCompactSupport (fun x : SpacetimeN s ↦ unitBoxSchwartzN s (R_N⁻¹ • x) * G x) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : SpacetimeN s) (2 * R_N)) fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    have hb := (unitBoxBumpRaw_props s).2.2.2 (R_N⁻¹ • x) (left_ne_zero_of_mul hx)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)] at hb
    rw [Metric.mem_closedBall, dist_zero_right]
    have hm := mul_le_mul_of_nonneg_left hb hR_pos.le
    have hc : R_N * (R_N⁻¹ * ‖x‖) = ‖x‖ := mul_inv_cancel_left₀ hR_pos.ne' ‖x‖
    linarith
  hcs.toSchwartzMap hcd

@[simp]
lemma schwartzBoxCutoffN_apply (s N : ℕ) (G : SchwartzMap (SpacetimeN s) ℂ) (x : SpacetimeN s) :
    schwartzBoxCutoffN s N G x = unitBoxSchwartzN s (((N : ℝ) + 1)⁻¹ • x) * G x := rfl

lemma schwartzBoxCutoffN_eq_zero_of_lt_norm (s N : ℕ) (G : SchwartzMap (SpacetimeN s) ℂ)
    {x : SpacetimeN s} (hx : 2 * ((N : ℝ) + 1) < ‖x‖) :
    schwartzBoxCutoffN s N G x = 0 := by
  let R_N : ℝ := (N : ℝ) + 1
  have hR_pos : 0 < R_N := by positivity
  have hb0 : unitBoxSchwartzN s (R_N⁻¹ • x) = 0 := by
    by_contra hne
    have hb := (unitBoxBumpRaw_props s).2.2.2 (R_N⁻¹ • x) hne
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)] at hb
    have hm := mul_le_mul_of_nonneg_left hb hR_pos.le
    rw [mul_inv_cancel_left₀ hR_pos.ne' ‖x‖] at hm
    dsimp [R_N] at hm
    linarith
  rw [schwartzBoxCutoffN_apply, hb0, zero_mul]

private lemma norm_iteratedFDeriv_zero_fn (s m : ℕ) (x : SpacetimeN s) :
    ‖iteratedFDeriv ℝ m (0 : SpacetimeN s → ℂ) x‖ = 0 := by
  have hle := SchwartzMap.le_seminorm ℂ 0 m (0 : SchwartzMap (SpacetimeN s) ℂ) x
  rw [pow_zero, one_mul, map_zero] at hle
  exact le_antisymm hle (norm_nonneg _)

private lemma schwartz_iteratedFDeriv_sub_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SchwartzMap E ℂ) (a : E) :
    ∀ (m : ℕ) (x : E),
      iteratedFDeriv ℝ m (fun y : E ↦ F (y - a)) x = iteratedFDeriv ℝ m F (x - a)
  | 0, x => by
    ext vs
    simp [iteratedFDeriv_zero_apply]
  | m + 1, x => by
    have ih_fn : iteratedFDeriv ℝ m (fun y : E ↦ F (y - a)) =
        fun y : E ↦ iteratedFDeriv ℝ m F (y - a) :=
      funext fun y ↦ schwartz_iteratedFDeriv_sub_const F a m y
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ m F) (x - a) :=
      (F.smooth'.differentiable_iteratedFDeriv
        (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top m))) (x - a)
    have hfd : fderiv ℝ (fun y : E ↦ iteratedFDeriv ℝ m F (y - a)) x =
        fderiv ℝ (iteratedFDeriv ℝ m F) (x - a) := by
      have hc := hdiff.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const a)
      rw [ContinuousLinearMap.comp_id] at hc
      exact hc.fderiv
    ext vs
    rw [iteratedFDeriv_succ_apply_left, ih_fn, hfd, ← iteratedFDeriv_succ_apply_left]

private lemma iteratedFDeriv_finset_sum_eq {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset ι) (f : ι → E → ℂ) (m : ℕ) (x : E)
    (hf : ∀ i ∈ S, ContDiff ℝ (↑(⊤ : ℕ∞)) (f i)) :
    iteratedFDeriv ℝ m (fun y : E ↦ ∑ i ∈ S, f i y) x =
      ∑ i ∈ S, iteratedFDeriv ℝ m (f i) x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rcases m with _ | m'
    · ext vs; simp
    · exact congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m') (0 : ℂ)) x
  | @insert a S ha ih =>
    have hsum : (fun y : E ↦ ∑ i ∈ insert a S, f i y) =
        (f a) + (fun y : E ↦ ∑ i ∈ S, f i y) :=
      funext fun y ↦ Finset.sum_insert ha
    have hcd1 : ContDiffAt ℝ m (f a) x :=
      ((hf a (Finset.mem_insert_self a S)).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    have hcd2 : ContDiffAt ℝ m (fun y : E ↦ ∑ i ∈ S, f i y) x :=
      ((ContDiff.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)).of_le
        (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    rw [hsum, iteratedFDeriv_add_apply hcd1 hcd2, Finset.sum_insert ha,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- **Smooth Compact-Support Cutoff Convergence in `SchwartzMap` (`tendsto_schwartzBoxCutoffN`):**
    For every `s : ℕ` and `G : SchwartzMap (SpacetimeN s) ℂ`, `schwartzBoxCutoffN s N G → G`
    in the Fréchet topology of `SchwartzMap (SpacetimeN s) ℂ` as `N → ∞`. -/
theorem tendsto_schwartzBoxCutoffN (s : ℕ) (G : SchwartzMap (SpacetimeN s) ℂ) :
    Tendsto (fun N : ℕ ↦ schwartzBoxCutoffN s N G) atTop (𝓝 G) := by
  rw [(schwartz_withSeminorms ℂ (SpacetimeN s) ℂ).tendsto_nhds _ _]
  intro ⟨k, m⟩ ε hε
  let B₁ := unitBoxSchwartzN s
  let S_B : ℝ := 1 + (Finset.Iic ((0, m) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN s) ℂ)
      B₁
  let S_G : ℝ := (Finset.Iic ((k + 1, m) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN s) ℂ) G
  let C_tot : ℝ := (2 : ℝ) ^ m * S_B * S_G
  have hSB_pos : 0 < S_B := by
    have h0 : 0 ≤ (Finset.Iic ((0, m) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN s) ℂ) B₁
        :=
      apply_nonneg _ _
    dsimp [S_B]; linarith
  have hC_nn : 0 ≤ C_tot := by
    have hSG_nn : 0 ≤ S_G := apply_nonneg _ _
    dsimp [C_tot]; positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C_tot / ε)
  filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
  let R_N : ℝ := (N : ℝ) + 1
  have hR_ge1 : 1 ≤ R_N := by dsimp [R_N]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hR_pos : 0 < R_N := lt_of_lt_of_le one_pos hR_ge1
  have hquot_lt : C_tot / R_N < ε := by
    have hgt : C_tot / ε < R_N := by
      have h1 : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      dsimp [R_N]; linarith
    exact (div_lt_iff₀ hR_pos).mpr ((div_lt_iff₀ hε).mp hgt |>.trans_eq (mul_comm R_N ε))
  change SchwartzMap.seminorm ℂ k m (schwartzBoxCutoffN s N G - G) < ε
  refine lt_of_le_of_lt ?_ hquot_lt
  refine SchwartzMap.seminorm_le_bound ℂ k m _ (div_nonneg hC_nn hR_pos.le) fun x ↦ ?_
  by_cases hx_in : ‖x‖ < R_N
  · have hev0 : (⇑(schwartzBoxCutoffN s N G - G) : SpacetimeN s → ℂ) =ᶠ[𝓝 x] 0 := by
      refine eventually_of_mem
        ((Metric.isOpen_ball (x := (0 : SpacetimeN s)) (ε := R_N)).mem_nhds
          (by simpa [Metric.mem_ball, dist_zero_right] using hx_in)) fun y hy ↦ ?_
      rw [Metric.mem_ball, dist_zero_right] at hy
      have hsm : ‖R_N⁻¹ • y‖ < 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
        exact (inv_mul_lt_iff₀ hR_pos).mpr (by linarith)
      have hb1 : B₁ (R_N⁻¹ • y) = 1 := (unitBoxBumpRaw_props s).2.2.1 _ hsm
      change schwartzBoxCutoffN s N G y - G y = 0
      rw [schwartzBoxCutoffN_apply, hb1, one_mul, sub_self]
    rw [(hev0.iteratedFDeriv ℝ m).eq_of_nhds, norm_iteratedFDeriv_zero_fn, mul_zero]
    exact div_nonneg hC_nn hR_pos.le
  · replace hx_in : R_N ≤ ‖x‖ := not_lt.mp hx_in
    let L_scale : SpacetimeN s →L[ℝ] SpacetimeN s := R_N⁻¹ • ContinuousLinearMap.id ℝ (SpacetimeN s)
    have hL_le1 : ‖L_scale‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
      rw [one_mul]
      change ‖R_N⁻¹ • y‖ ≤ ‖y‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
      exact mul_le_of_le_one_left (norm_nonneg y) (inv_le_one_of_one_le₀ hR_ge1)
    let w_fn : SpacetimeN s → ℂ := fun y ↦ B₁ (L_scale y) - 1
    have hw_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) w_fn := (B₁.smooth'.comp L_scale.contDiff).sub
        contDiff_const
    have hfun_eq : (⇑(schwartzBoxCutoffN s N G - G) : SpacetimeN s → ℂ) = fun y ↦ w_fn y * G y := by
      funext y
      change unitBoxSchwartzN s (R_N⁻¹ • y) * G y - G y = (B₁ (R_N⁻¹ • y) - 1) * G y
      ring
    rw [hfun_eq]
    have hmul_le := norm_iteratedFDeriv_mul_le hw_cd G.smooth' x (n :=
        m) (WithTop.coe_le_coe.mpr le_top)
    have hterm : ∀ i ∈ Finset.range (m + 1),
        ‖x‖ ^ k * (‖iteratedFDeriv ℝ i w_fn x‖ * ‖iteratedFDeriv ℝ (m - i) G x‖) ≤
          S_B * S_G / R_N := by
      intro i hi
      have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hmi_le : m - i ≤ m := Nat.sub_le m i
      have hw_le : ‖iteratedFDeriv ℝ i w_fn x‖ ≤ S_B := by
        rcases i with _ | j
        · rw [norm_iteratedFDeriv_zero]
          have h0 := SchwartzMap.le_seminorm ℂ 0 0 B₁ (L_scale x)
          rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
          have h0' : ‖B₁ (L_scale x)‖ ≤
              (Finset.Iic ((0, m) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN s) ℂ) B₁ :=
            h0.trans (Seminorm.le_def.mp (Finset.le_sup
              (f := schwartzSeminormFamily ℂ (SpacetimeN s) ℂ)
              (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.zero_le m⟩))) B₁)
          calc ‖w_fn x‖ = ‖B₁ (L_scale x) - 1‖ := rfl
            _ ≤ ‖B₁ (L_scale x)‖ + 1 := (norm_sub_le _ _).trans (by rw [norm_one])
            _ ≤ S_B := by dsimp [S_B]; linarith
        · have hsub_eq : iteratedFDeriv ℝ (j + 1) w_fn x =
              iteratedFDeriv ℝ (j + 1) (B₁ ∘ L_scale) x := by
            have hconst0 : iteratedFDeriv ℝ (j + 1) (fun _ : SpacetimeN s ↦ (1 : ℂ)) x = 0 :=
              congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (Nat.succ_ne_zero j) (1 : ℂ)) x
            have hcd1 : ContDiffAt ℝ ((j + 1 : ℕ)) (B₁ ∘ L_scale) x :=
              ((B₁.smooth'.comp L_scale.contDiff).of_le
                (by exact_mod_cast le_top : ((j + 1 : ℕ) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞))).contDiffAt
            have hcd2 : ContDiffAt ℝ ((j + 1 : ℕ)) (fun _ : SpacetimeN s ↦ (1 : ℂ)) x :=
                contDiffAt_const
            change iteratedFDeriv ℝ (j + 1) ((B₁ ∘ L_scale) - fun _ ↦ (1 : ℂ)) x = _
            rw [iteratedFDeriv_sub_apply hcd1 hcd2, hconst0, sub_zero]
          rw [hsub_eq]
          have h1 : ‖iteratedFDeriv ℝ (j + 1) (B₁ ∘ L_scale) x‖ ≤
              ‖iteratedFDeriv ℝ (j + 1) B₁ (L_scale x)‖ :=
            norm_iteratedFDeriv_comp_clm_le_one L_scale hL_le1 B₁.smooth' (j + 1) x
          have h2 := SchwartzMap.le_seminorm ℂ 0 (j + 1) B₁ (L_scale x)
          rw [pow_zero, one_mul] at h2
          have h3 : ‖iteratedFDeriv ℝ (j + 1) B₁ (L_scale x)‖ ≤
              (Finset.Iic ((0, m) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN s) ℂ) B₁ :=
            h2.trans (Seminorm.le_def.mp (Finset.le_sup
              (f := schwartzSeminormFamily ℂ (SpacetimeN s) ℂ)
              (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨le_rfl, hi_le⟩))) B₁)
          calc ‖iteratedFDeriv ℝ (j + 1) (B₁ ∘ L_scale) x‖
              ≤ ‖iteratedFDeriv ℝ (j + 1) B₁ (L_scale x)‖ := h1
            _ ≤ (Finset.Iic ((0, m) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN s) ℂ) B₁ :=
                h3
            _ ≤ S_B := by dsimp [S_B]; linarith
      have hG_sem : ‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (m - i) G x‖ ≤ S_G :=
        (SchwartzMap.le_seminorm ℂ (k + 1) (m - i) G x).trans
          (Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ (SpacetimeN s) ℂ)
            (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨le_rfl, hmi_le⟩))) G)
      have hG_tail : ‖x‖ ^ k * ‖iteratedFDeriv ℝ (m - i) G x‖ ≤ S_G / R_N := by
        rw [le_div_iff₀ hR_pos]
        calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ (m - i) G x‖ * R_N
            ≤ ‖x‖ ^ k * ‖iteratedFDeriv ℝ (m - i) G x‖ * ‖x‖ :=
              mul_le_mul_of_nonneg_left hx_in (mul_nonneg (pow_nonneg (norm_nonneg x) k)
                  (norm_nonneg _))
          _ = ‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (m - i) G x‖ := by rw [pow_succ]; ring
          _ ≤ S_G := hG_sem
      calc ‖x‖ ^ k * (‖iteratedFDeriv ℝ i w_fn x‖ * ‖iteratedFDeriv ℝ (m - i) G x‖)
          = ‖iteratedFDeriv ℝ i w_fn x‖ * (‖x‖ ^ k * ‖iteratedFDeriv ℝ (m - i) G x‖) := by ring
        _ ≤ S_B * (S_G / R_N) := mul_le_mul hw_le hG_tail (by positivity) hSB_pos.le
        _ = S_B * S_G / R_N := (mul_div_assoc S_B S_G R_N).symm
    have hsum_choose : (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) = (2 : ℝ) ^ m := by
      exact_mod_cast Nat.sum_range_choose m
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (fun y ↦ w_fn y * G y) x‖
        ≤ ‖x‖ ^ k * ∑ i ∈ Finset.range (m + 1),
            (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i w_fn x‖ * ‖iteratedFDeriv ℝ (m - i) G x‖ :=
          mul_le_mul_of_nonneg_left hmul_le (by positivity)
      _ = ∑ i ∈ Finset.range (m + 1),
            (m.choose i : ℝ) * (‖x‖ ^ k * (‖iteratedFDeriv ℝ i w_fn x‖ * ‖iteratedFDeriv ℝ (m
                - i) G x‖)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (S_B * S_G / R_N) :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hterm i hi) (Nat.cast_nonneg _)
      _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * (S_B * S_G / R_N) :=
          (Finset.sum_mul _ _ _).symm
      _ = C_tot / R_N := by rw [hsum_choose]; dsimp [C_tot]; ring

/-- Every translated normalized product bump `trS y (prodBump δ hδ s)` belongs to
    `CptProdSchwartzSet s`. -/
private lemma trS_prodBump_mem_cptProdSchwartzSet {s : ℕ} {δ : ℝ} (hδ : 0 < δ) (y : SpacetimeN s) :
    trS y (prodBump δ hδ s) ∈ CptProdSchwartzSet s := by
  let R : ℝ := 2 * δ + 3 * ‖y‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let g : Fin s → SchwartzMap Spacetime4 ℂ :=
    fun k ↦ SchwartzMap.compSubConstCLM ℂ (y k) (nbump δ hδ)
  have hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2 := by
    intro k v hv
    have hnb : euclidNormSq4 (v - y k) < δ ^ 2 := lt_of_nbump_ne_zero hδ hv
    have hyk_sq : euclidNormSq4 (y k) ≤ 4 * ‖y‖ ^ 2 := by
      unfold euclidNormSq4
      calc ∑ μ : Fin 4, (y k μ) ^ 2
          ≤ ∑ _μ : Fin 4, ‖y‖ ^ 2 := by
            refine Finset.sum_le_sum fun μ _ ↦ ?_
            have h1 : |y k μ| ≤ ‖y‖ := by
              have ha : ‖y k μ‖ ≤ ‖y k‖ := norm_le_pi_norm (y k) μ
              have hb : ‖y k‖ ≤ ‖y‖ := norm_le_pi_norm y k
              simpa [Real.norm_eq_abs] using ha.trans hb
            nlinarith [abs_nonneg (y k μ), norm_nonneg y, sq_abs (y k μ)]
        _ = 4 * ‖y‖ ^ 2 := by simp [Finset.sum_const]
    have htri : euclidNormSq4 v ≤ 2 * euclidNormSq4 (v - y k) + 2 * euclidNormSq4 (y k) := by
      simpa only [sub_add_cancel] using euclidNormSq4_add_le_two_mul (v - y k) (y k)
    dsimp [R]
    nlinarith [hδ, norm_nonneg y]
  refine ⟨R, hR, g, hg, ?_⟩
  ext x
  rw [trS_prodBump_apply, schwartzProdOfCpt_apply]
  rfl

/-- Convolution `(schwartzConvFn H Φ) x = ∫ y, H y * Φ (x - y)` of two Schwartz functions. -/
private def schwartzConvFn {s : ℕ} (H Φ : SchwartzMap (SpacetimeN s) ℂ) (x : SpacetimeN s) : ℂ :=
  ∫ y : SpacetimeN s, H y * Φ (x - y)

private lemma integrable_mul_shift_schwartz {s : ℕ}
    (H Φ : SchwartzMap (SpacetimeN s) ℂ) (x : SpacetimeN s) :
    Integrable (fun y : SpacetimeN s ↦ H y * Φ (x - y)) volume := by
  refine Integrable.mono'
    ((H.integrable (μ := volume)).norm.mul_const (SchwartzMap.seminorm ℂ 0 0 Φ))
    (H.continuous.mul (Φ.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hle := SchwartzMap.le_seminorm ℂ 0 0 Φ (x - y)
  rwa [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hle

private lemma schwartzConvFn_comm {s : ℕ} (H Φ : SchwartzMap (SpacetimeN s) ℂ) (x : SpacetimeN s) :
    schwartzConvFn H Φ x = schwartzConvFn Φ H x := by
  unfold schwartzConvFn
  have hsub := integral_sub_left_eq_self
    (fun z : SpacetimeN s ↦ H (x - z) * Φ z) volume x
  simpa only [sub_sub_cancel, mul_comm] using hsub

private lemma hasFDerivAt_schwartzConvFn {s : ℕ} (H Φ : SchwartzMap (SpacetimeN s) ℂ)
    (x : SpacetimeN s) :
    HasFDerivAt (schwartzConvFn H Φ)
      (∫ y : SpacetimeN s, H y • fderiv ℝ Φ (x - y)) x ∧
    Continuous (fun x' : SpacetimeN s ↦ ∫ y : SpacetimeN s, H y • fderiv ℝ Φ (x' - y)) := by
  let F_fn : SpacetimeN s → SpacetimeN s → ℂ := fun x' y ↦ H y * Φ (x' - y)
  let F'_fn : SpacetimeN s → SpacetimeN s → (SpacetimeN s →L[ℝ] ℂ) :=
    fun x' y ↦ H y • fderiv ℝ Φ (x' - y)
  let B_dom : SpacetimeN s → ℝ := fun y ↦ ‖H y‖ * SchwartzMap.seminorm ℂ 0 1 Φ
  have hc_fd : Continuous (fderiv ℝ Φ) := Φ.smooth'.continuous_fderiv (by simp)
  have hdom_le : ∀ (x' y : SpacetimeN s), ‖F'_fn x' y‖ ≤ B_dom y := fun x' y ↦ by
    dsimp [F'_fn, B_dom]
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hle := SchwartzMap.le_seminorm ℂ 0 1 Φ (x' - y)
    rwa [pow_zero, one_mul, norm_iteratedFDeriv_one] at hle
  have hhd : HasFDerivAt (schwartzConvFn H Φ) (∫ y : SpacetimeN s, F'_fn x y) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x one_pos)
      (Eventually.of_forall fun x' ↦
        (H.continuous.mul (Φ.continuous.comp (continuous_const.sub
            continuous_id))).aestronglyMeasurable)
      (integrable_mul_shift_schwartz H Φ x)
      (H.continuous.smul (hc_fd.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (Eventually.of_forall fun y x' _ ↦ hdom_le x' y)
      ((H.integrable (μ := volume)).norm.mul_const _)
      (Eventually.of_forall fun y x' _ ↦ ?_)
    have hd1 : HasFDerivAt (fun z : SpacetimeN s ↦ z
        - y) (ContinuousLinearMap.id ℝ (SpacetimeN s)) x' :=
      (hasFDerivAt_id x').sub_const y
    have hd2 : HasFDerivAt Φ (fderiv ℝ Φ (x' - y)) (x' - y) :=
      (Φ.differentiableAt).hasFDerivAt
    have hcomp := hd2.comp x' hd1
    rw [ContinuousLinearMap.comp_id] at hcomp
    exact (hcomp.const_smul (H y)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [smul_eq_mul])
  have hcont : Continuous (fun x' : SpacetimeN s ↦ ∫ y : SpacetimeN s, F'_fn x' y) := by
    rw [continuous_iff_continuousAt]
    intro x₀
    exact continuousAt_of_dominated (bound := B_dom)
      (Eventually.of_forall fun x' ↦
        (H.continuous.smul (hc_fd.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
      (Eventually.of_forall fun x' ↦ Eventually.of_forall fun y ↦ hdom_le x' y)
      ((H.integrable (μ := volume)).norm.mul_const _)
      (Eventually.of_forall fun y ↦
        ((hc_fd.comp (continuous_id.sub continuous_const)).const_smul (H y)).continuousAt)
  exact ⟨hhd, hcont⟩

private lemma fderiv_schwartzConvFn_apply {s : ℕ} (H Φ : SchwartzMap (SpacetimeN s) ℂ)
    (x w : SpacetimeN s) :
    fderiv ℝ (schwartzConvFn H Φ) x w =
      schwartzConvFn H (schwartzDirDerivCLM w Φ) x := by
  rw [(hasFDerivAt_schwartzConvFn H Φ x).1.fderiv]
  have hc_fd : Continuous (fderiv ℝ Φ) := Φ.smooth'.continuous_fderiv (by simp)
  have hint : Integrable (fun y : SpacetimeN s ↦ H y • fderiv ℝ Φ (x - y)) volume := by
    refine Integrable.mono'
      ((H.integrable (μ := volume)).norm.mul_const (SchwartzMap.seminorm ℂ 0 1 Φ))
      (H.continuous.smul (hc_fd.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hle := SchwartzMap.le_seminorm ℂ 0 1 Φ (x - y)
    rwa [pow_zero, one_mul, norm_iteratedFDeriv_one] at hle
  have heval := ContinuousLinearMap.integral_comp_comm (ContinuousLinearMap.apply ℝ ℂ w) hint
  simpa [schwartzConvFn, schwartzDirDerivCLM_apply,
      ContinuousLinearMap.apply_apply] using heval.symm

private def coordBasisN (s : ℕ) (a : Fin s) (μ : Fin 4) : SpacetimeN s :=
  fun b ν ↦ if b = a ∧ ν = μ then 1 else 0

private def coordProjN (s : ℕ) (a : Fin s) (μ : Fin 4) : SpacetimeN s →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) μ).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ Spacetime4) a)

private def coordSmulRightCLM (s : ℕ) (a : Fin s) (μ : Fin 4) :
    ℂ →L[ℝ] (SpacetimeN s →L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ (coordProjN s a μ).smulRight z
      map_add' := fun z₁ z₂ ↦ by ext w; simp [smul_add]
      map_smul' := fun r z ↦ by
        ext w
        simp only [_root_.smul_apply, ContinuousLinearMap.smulRight_apply,
          Complex.real_smul, RingHom.id_apply]
        ring }
    ‖coordProjN s a μ‖
    (fun z ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.smulRight_apply,
        norm_smul, Real.norm_eq_abs]
      calc |(coordProjN s a μ) w| * ‖z‖
          ≤ (‖coordProjN s a μ‖ * ‖w‖) * ‖z‖ :=
            mul_le_mul_of_nonneg_right ((coordProjN s a μ).le_opNorm w) (norm_nonneg z)
        _ = ‖coordProjN s a μ‖ * ‖z‖ * ‖w‖ := by ring)

private lemma contDiff_schwartzConvFn {s : ℕ} (H Φ : SchwartzMap (SpacetimeN s) ℂ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (schwartzConvFn H Φ) := by
  have hk : ∀ (k : ℕ) (Ψ : SchwartzMap (SpacetimeN s) ℂ),
      ContDiff ℝ k (schwartzConvFn H Ψ) := by
    intro k
    induction k with
    | zero =>
      intro Ψ
      exact contDiff_zero.mpr
        (contDiff_one_iff_fderiv.mpr
          ⟨fun x ↦ (hasFDerivAt_schwartzConvFn H Ψ x).1.differentiableAt,
           by
             have heq : fderiv ℝ (schwartzConvFn H Ψ) =
                 fun x ↦ ∫ y : SpacetimeN s, H y • fderiv ℝ Ψ (x - y) :=
               funext fun x ↦ (hasFDerivAt_schwartzConvFn H Ψ x).1.fderiv
             rw [heq]
             exact (hasFDerivAt_schwartzConvFn H Ψ (0 : SpacetimeN s)).2⟩).continuous
    | succ k ih =>
      intro Ψ
      rw [Nat.cast_add_one, contDiff_succ_iff_fderiv]
      refine ⟨fun x ↦ (hasFDerivAt_schwartzConvFn H Ψ x).1.differentiableAt, by simp, ?_⟩
      have hf_basis : fderiv ℝ (schwartzConvFn H Ψ) =
          fun x ↦ ∑ a : Fin s, ∑ μ : Fin 4,
            coordSmulRightCLM s a μ
              (schwartzConvFn H (schwartzDirDerivCLM (coordBasisN s a μ) Ψ) x) := by
        funext x
        ext w
        rw [fderiv_schwartzConvFn_apply]
        simp only [_root_.sum_apply, coordSmulRightCLM, LinearMap.mkContinuous_apply,
          LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.smulRight_apply,
          coordProjN, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          Complex.real_smul]
        have hw_sum : w = ∑ a : Fin s, ∑ μ : Fin 4,
            (w a μ) • coordBasisN s a μ := by
          ext b ν
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coordBasisN]
          rw [Finset.sum_eq_single b, Finset.sum_eq_single ν]
          · simp
          · intro ν' _ hν'; simp [Ne.symm hν']
          · intro h; exact (h (Finset.mem_univ ν)).elim
          · intro a' _ ha'; simp [Ne.symm ha']
          · intro h; exact (h (Finset.mem_univ b)).elim
        have hlin : schwartzDirDerivCLM w Ψ = ∑ a : Fin s, ∑ μ : Fin 4,
            ((w a μ : ℂ) • schwartzDirDerivCLM (coordBasisN s a μ) Ψ) := by
          ext z
          simp only [schwartzDirDerivCLM_apply, _root_.sum_apply, _root_.smul_apply]
          conv_lhs => rw [hw_sum]
          rw [map_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [map_smul, Complex.real_smul, smul_eq_mul]
        rw [hlin]
        unfold schwartzConvFn
        have hint_term : ∀ (a : Fin s) (μ : Fin 4),
            Integrable (fun y : SpacetimeN s ↦
              (w a μ : ℂ) * (H y * schwartzDirDerivCLM (coordBasisN s a μ) Ψ (x - y))) volume :=
          fun a μ ↦ (integrable_mul_shift_schwartz H
            (schwartzDirDerivCLM (coordBasisN s a μ) Ψ) x).const_mul (w a μ : ℂ)
        have h1 : (∫ y : SpacetimeN s, H y *
            (∑ a : Fin s, ∑ μ : Fin 4,
              (w a μ : ℂ) • schwartzDirDerivCLM (coordBasisN s a μ) Ψ) (x - y)) =
            ∫ y : SpacetimeN s, ∑ a : Fin s, ∑ μ : Fin 4,
              (w a μ : ℂ) * (H y * schwartzDirDerivCLM (coordBasisN s a μ) Ψ (x - y)) := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun μ _ ↦ by ring
        rw [h1, integral_finsetSum Finset.univ (fun a _ ↦
          integrable_finsetSum Finset.univ (fun μ _ ↦ hint_term a μ))]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [integral_finsetSum Finset.univ (fun μ _ ↦ hint_term a μ)]
        refine Finset.sum_congr rfl fun μ _ ↦ integral_const_mul _ _
      rw [hf_basis]
      refine ContDiff.sum fun a _ ↦ ContDiff.sum fun μ _ ↦ ?_
      exact (coordSmulRightCLM s a μ).contDiff.comp
        (ih (schwartzDirDerivCLM (coordBasisN s a μ) Ψ))
  exact contDiff_infty.mpr fun k ↦ hk k Φ

private lemma iteratedFDeriv_schwartzConvFn_apply {s : ℕ}
    (H : SchwartzMap (SpacetimeN s) ℂ) :
    ∀ (m : ℕ) (Φ : SchwartzMap (SpacetimeN s) ℂ) (x : SpacetimeN s) (vs : Fin m → SpacetimeN s),
      iteratedFDeriv ℝ m (schwartzConvFn H Φ) x vs =
        ∫ y : SpacetimeN s, H y * (iteratedFDeriv ℝ m Φ (x - y) vs) := by
  intro m
  induction m with
  | zero =>
    intro Φ x vs
    simp only [iteratedFDeriv_zero_apply, schwartzConvFn]
  | succ m ih =>
    intro Φ x vs
    rw [← Fin.cons_self_tail vs]
    set v₀ := vs 0
    set vt := Fin.tail vs
    rw [iteratedFDeriv_succ_cons_eq_fderiv (contDiff_schwartzConvFn H Φ) m v₀ vt x]
    rw [fderiv_iteratedFDeriv_apply_comm (contDiff_schwartzConvFn H Φ) m vt x v₀]
    have hfn : (fun z : SpacetimeN s ↦ fderiv ℝ (schwartzConvFn H Φ) z v₀) =
        schwartzConvFn H (schwartzDirDerivCLM v₀ Φ) :=
      funext fun z ↦ fderiv_schwartzConvFn_apply H Φ z v₀
    rw [hfn, ih (schwartzDirDerivCLM v₀ Φ) x vt]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    congr 1
    have hcomm := (fderiv_iteratedFDeriv_apply_comm Φ.smooth' m vt (x - y) v₀).symm
    have hsucc := iteratedFDeriv_succ_cons_eq_fderiv Φ.smooth' m v₀ vt (x - y)
    exact hcomm.trans hsucc.symm

/-- Half-open subcube `∏_{i, μ} [-B + q_{i,μ} h, -B + (q_{i,μ} + 1) h)` partitioning
    `[-B, B)^{4s}`. -/
private def riemannSubCube (s : ℕ) (B : ℝ) (M : ℕ) (q : Fin s → Fin 4 → Fin M) :
    Set (SpacetimeN s) :=
  Set.univ.pi fun i : Fin s ↦
    Set.univ.pi fun μ : Fin 4 ↦
      Set.Ico (-B + (q i μ : ℝ) * (2 * B / M)) (-B + ((q i μ : ℝ) + 1) * (2 * B / M))

private lemma measurableSet_riemannSubCube (s : ℕ) (B : ℝ) (M : ℕ) (q : Fin s → Fin 4 → Fin M) :
    MeasurableSet (riemannSubCube s B M q) :=
  MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

private lemma volume_riemannSubCube_real (s : ℕ) {B : ℝ} (hB : 0 < B) {M : ℕ} (hM : 0 < M)
    (q : Fin s → Fin 4 → Fin M) :
    (volume (riemannSubCube s B M q)).toReal = (2 * B / (M : ℝ)) ^ (4 * s) := by
  have hh_nn : 0 ≤ 2 * B / (M : ℝ) := (div_pos (mul_pos two_pos hB) (Nat.cast_pos.mpr hM)).le
  have hvol_eq : volume (riemannSubCube s B M q) =
      ENNReal.ofReal ((2 * B / (M : ℝ)) ^ (4 * s)) := by
    unfold riemannSubCube
    change Measure.pi (fun _ : Fin s ↦ (volume : Measure Spacetime4)) _ = _
    rw [Measure.pi_pi]
    have hinner : ∀ i : Fin s,
        volume (Set.univ.pi fun μ : Fin 4 ↦
          Set.Ico (-B + (q i μ : ℝ) * (2 * B / M)) (-B + ((q i μ : ℝ) + 1) * (2 * B / M))) =
          ENNReal.ofReal ((2 * B / (M : ℝ)) ^ 4) := by
      intro i
      change Measure.pi (fun _ : Fin 4 ↦ (volume : Measure ℝ)) _ = _
      rw [Measure.pi_pi]
      have h1d : ∀ μ : Fin 4,
          volume (Set.Ico (-B + (q i μ : ℝ) * (2 * B / M)) (-B + ((q i μ : ℝ) + 1) * (2 * B / M))) =
            ENNReal.ofReal (2 * B / (M : ℝ)) := by
        intro μ
        rw [Real.volume_Ico]
        congr 1; ring
      simp_rw [h1d, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow hh_nn 4]
    simp_rw [hinner, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (pow_nonneg hh_nn 4) s, ← pow_mul]
  rw [hvol_eq, ENNReal.toReal_ofReal (pow_nonneg hh_nn _)]

private lemma pairwiseDisjoint_riemannSubCube (s : ℕ) {B : ℝ} (hB : 0 < B) {M : ℕ} (hM : 0 < M) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin s → Fin 4 → Fin M)))
      (riemannSubCube s B M) := by
  intro q₁ _ q₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro y hy₁ hy₂
  apply hne
  ext i μ
  have h1 := hy₁ i (Set.mem_univ i) μ (Set.mem_univ μ)
  have h2 := hy₂ i (Set.mem_univ i) μ (Set.mem_univ μ)
  rw [Set.mem_Ico] at h1 h2
  have hh_pos : 0 < 2 * B / (M : ℝ) := div_pos (mul_pos two_pos hB) (Nat.cast_pos.mpr hM)
  by_contra hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle_n : ((q₁ i μ : ℕ) : ℝ) + 1 ≤ ((q₂ i μ : ℕ) : ℝ) := by exact_mod_cast hlt
    have hm := mul_le_mul_of_nonneg_right hle_n hh_pos.le
    linarith [h1.2, h2.1]
  · have hle_n : ((q₂ i μ : ℕ) : ℝ) + 1 ≤ ((q₁ i μ : ℕ) : ℝ) := by exact_mod_cast hgt
    have hm := mul_le_mul_of_nonneg_right hle_n hh_pos.le
    linarith [h2.2, h1.1]

private def riemannCenter (s : ℕ) (B : ℝ) (M : ℕ) (q : Fin s → Fin 4 → Fin M) : SpacetimeN s :=
  fun i μ ↦ -B + ((q i μ : ℝ) + 1 / 2) * (2 * B / M)

private lemma norm_riemannCenter_le (s : ℕ) {B : ℝ} (hB : 0 < B) {M : ℕ} (hM : 0 < M)
    (q : Fin s → Fin 4 → Fin M) :
    ‖riemannCenter s B M q‖ ≤ B := by
  rw [pi_norm_le_iff_of_nonneg hB.le]
  intro i
  rw [pi_norm_le_iff_of_nonneg hB.le]
  intro μ
  rw [Real.norm_eq_abs]
  dsimp [riemannCenter]
  have hh_pos : 0 < 2 * B / (M : ℝ) := by positivity
  have hq_nn : 0 ≤ (q i μ : ℝ) := Nat.cast_nonneg _
  have hq_lt : (q i μ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (q i μ).2
  have hlo : 0 ≤ ((q i μ : ℝ) + 1 / 2) * (2 * B / M) := by positivity
  have hhi : ((q i μ : ℝ) + 1 / 2) * (2 * B / M) ≤ 2 * B := by
    have h1 : ((q i μ : ℝ) + 1 / 2) * (2 * B / M) ≤ (M : ℝ) * (2 * B / M) :=
      mul_le_mul_of_nonneg_right (by linarith) hh_pos.le
    have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    have h2 : (M : ℝ) * (2 * B / M) = 2 * B := mul_div_cancel₀ (2 * B) hM_ne
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma norm_sub_riemannCenter_le (s : ℕ) {B : ℝ} (hB : 0 < B) {M : ℕ} (hM : 0 < M)
    {q : Fin s → Fin 4 → Fin M} {y : SpacetimeN s} (hy : y ∈ riemannSubCube s B M q) :
    ‖y - riemannCenter s B M q‖ ≤ 2 * B / (M : ℝ) := by
  have hh_pos : 0 < 2 * B / (M : ℝ) := div_pos (mul_pos two_pos hB) (Nat.cast_pos.mpr hM)
  rw [pi_norm_le_iff_of_nonneg hh_pos.le]
  intro i
  rw [pi_norm_le_iff_of_nonneg hh_pos.le]
  intro μ
  rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs]
  have h1 := hy i (Set.mem_univ i) μ (Set.mem_univ μ)
  rw [Set.mem_Ico] at h1
  dsimp [riemannCenter]
  exact abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩

private lemma mem_biUnion_riemannSubCube (s : ℕ) {B : ℝ} (hB : 0 < B) {M : ℕ} (hM : 0 < M)
    {y : SpacetimeN s} (hy : ‖y‖ < B) :
    y ∈ ⋃ q ∈ (Finset.univ : Finset (Fin s → Fin 4 → Fin M)), riemannSubCube s B M q := by
  let h_step : ℝ := 2 * B / (M : ℝ)
  have hh_pos : 0 < h_step := by dsimp [h_step]; positivity
  have hM_pos_r : 0 < (M : ℝ) := by exact_mod_cast hM
  have hcoord : ∀ (i : Fin s) (μ : Fin 4),
      0 < (y i μ + B) / h_step ∧ (y i μ + B) / h_step < (M : ℝ) := by
    intro i μ
    have hc : |y i μ| < B := by
      have h1 : ‖y i μ‖ ≤ ‖y i‖ := norm_le_pi_norm (y i) μ
      have h2 : ‖y i‖ ≤ ‖y‖ := norm_le_pi_norm y i
      rw [Real.norm_eq_abs] at h1
      linarith
    have hd := abs_lt.mp hc
    refine ⟨div_pos (by linarith [hd.1]) hh_pos, ?_⟩
    rw [div_lt_iff₀ hh_pos]
    have hmul : (M : ℝ) * h_step = 2 * B := by
      dsimp [h_step]; exact mul_div_cancel₀ (2 * B) hM_pos_r.ne'
    linarith [hd.2, hmul]
  let q : Fin s → Fin 4 → Fin M := fun i μ ↦
    ⟨Nat.floor ((y i μ + B) / h_step), by
      have hlt := (hcoord i μ).2
      have hnn := (hcoord i μ).1.le
      exact (Nat.floor_lt hnn).mpr hlt⟩
  refine Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨Finset.mem_univ q, ?_⟩⟩
  intro i _ μ _
  rw [Set.mem_Ico]
  have hnn := (hcoord i μ).1.le
  have hfl_le : ((q i μ : ℕ) : ℝ) ≤ (y i μ + B) / h_step := Nat.floor_le hnn
  have hlt_fl : (y i μ + B) / h_step < ((q i μ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1 := (le_div_iff₀ hh_pos).mp hfl_le
  have h2 := (div_lt_iff₀ hh_pos).mp hlt_fl
  exact ⟨by dsimp [h_step] at h1; linarith, by dsimp [h_step] at h2; linarith⟩

/-- Countable index family for Riemann-sum bump generators of `SchwartzMap (SpacetimeN s) ℂ`:
    `(N, k_d, M₀) : ℕ × ℕ × ℕ` together with `q : Fin s → Fin 4 → Fin (M₀ + 1)`. -/
abbrev RiemannBumpIdx (s : ℕ) : Type :=
  Σ p : ℕ × ℕ × ℕ, (Fin s → Fin 4 → Fin (p.2.2 + 1))

/-- Shifted smooth product bump generator indexed by `RiemannBumpIdx s`, belonging to
    `CptProdSchwartzSet s`. -/
def riemannBumpGen (s : ℕ) (idx : RiemannBumpIdx s) : SchwartzMap (SpacetimeN s) ℂ :=
  trS (riemannCenter s (2 * ((idx.1.1 : ℝ) + 1) + 1) (idx.1.2.2 + 1) idx.2)
    (prodBump (1 / ((idx.1.2.1 : ℝ) + 1)) (by positivity) s)

lemma riemannBumpGen_mem_cptProdSchwartzSet (s : ℕ) (idx : RiemannBumpIdx s) :
    riemannBumpGen s idx ∈ CptProdSchwartzSet s :=
  trS_prodBump_mem_cptProdSchwartzSet (by positivity) _

/-- **Countable-Basis Density in `SchwartzMap (SpacetimeN s) ℂ` (`dense_span_riemannBumpGen`):**
    For every `s : ℕ`, the `ℂ`-linear span of the countable set `Set.range (riemannBumpGen s)`
    is dense in `SchwartzMap (SpacetimeN s) ℂ`. -/
theorem dense_span_riemannBumpGen (s : ℕ) :
    Dense (Submodule.span ℂ (Set.range (riemannBumpGen s)) :
      Set (SchwartzMap (SpacetimeN s) ℂ)) := by
  rcases Nat.eq_zero_or_pos s with rfl | _
  · intro G
    refine subset_closure ?_
    let idx₀ : RiemannBumpIdx 0 := ⟨(0, 0, 0), Fin.elim0⟩
    let P₀ : SchwartzMap (SpacetimeN 0) ℂ := riemannBumpGen 0 idx₀
    have hP₀_mem : P₀ ∈ Set.range (riemannBumpGen 0) := ⟨idx₀, rfl⟩
    have hG_eq : G = G 0 • P₀ := by
      ext x
      have hx0 : x = 0 := Subsingleton.elim x 0
      subst hx0
      simp [P₀, riemannBumpGen, trS_prodBump_apply]
    rw [hG_eq]
    exact Submodule.smul_mem _ (G 0) (Submodule.subset_span hP₀_mem)
  · intro G
    have hsup_le_sem : ∀ (S_set : Finset (ℕ × ℕ)) (Ψ : SchwartzMap (SpacetimeN s) ℂ) {B_up : ℝ},
        0 ≤ B_up →
        (∀ p ∈ S_set, schwartzSeminormFamily ℂ (SpacetimeN s) ℂ p Ψ ≤ B_up) →
        (S_set.sup (schwartzSeminormFamily ℂ (SpacetimeN s) ℂ)) Ψ ≤ B_up := by
      intro S_set Ψ B_up hB_up
      induction S_set using Finset.cons_induction with
      | empty =>
        intro _
        simp [Seminorm.bot_eq_zero, hB_up]
      | cons a t _ ih =>
        intro hs
        rw [Finset.sup_cons, Seminorm.sup_apply]
        exact max_le (hs a (Finset.mem_cons_self a t))
          (ih fun b hb ↦ hs b (Finset.mem_cons_of_mem hb))
    have hex_approx : ∀ (I_sem : Finset (ℕ × ℕ)) (ε : ℝ), 0 < ε →
        ∃ P ∈ Submodule.span ℂ (Set.range (riemannBumpGen s)),
          (I_sem.sup (schwartzSeminormFamily ℂ (SpacetimeN s) ℂ)) (P - G) < ε := by
      intro I_sem ε hε
      -- Step 1: Truncate `G` to compact support via `tendsto_schwartzBoxCutoffN`
      have hcut_nhds : ∀ᶠ N : ℕ in atTop,
          (I_sem.sup (schwartzSeminormFamily ℂ (SpacetimeN s) ℂ)) (schwartzBoxCutoffN s N G
              - G) < ε / 2 := by
        have ht := (schwartz_withSeminorms ℂ (SpacetimeN s) ℂ).tendsto_nhds _ _ |>.mp
          (tendsto_schwartzBoxCutoffN s G)
        have hall : ∀ p ∈ I_sem, ∀ᶠ N : ℕ in atTop,
            schwartzSeminormFamily ℂ (SpacetimeN s) ℂ p (schwartzBoxCutoffN s N G - G) < ε / 4 :=
          fun p _ ↦ ht p (ε / 4) (by positivity)
        have hfin : ∀ᶠ N : ℕ in atTop, ∀ p ∈ I_sem,
            schwartzSeminormFamily ℂ (SpacetimeN s) ℂ p (schwartzBoxCutoffN s N G - G) < ε / 4 :=
          (Filter.eventually_all_finset I_sem).mpr hall
        filter_upwards [hfin] with N hN
        have hle := hsup_le_sem I_sem (schwartzBoxCutoffN s N G - G) (by positivity)
          (fun p hp ↦ (hN p hp).le)
        linarith
      obtain ⟨N, hN_cut⟩ := hcut_nhds.exists
      let H := schwartzBoxCutoffN s N G
      let B : ℝ := 2 * ((N : ℝ) + 1) + 1
      have hB_pos : 0 < B := by dsimp [B]; positivity
      have hH_zero : ∀ y : SpacetimeN s, B ≤ ‖y‖ → H y = 0 := fun y hy ↦
        schwartzBoxCutoffN_eq_zero_of_lt_norm s N G (by dsimp [B] at hy; linarith)
      -- Bound max `(k, m)` in `I_sem` by `(K, D)`
      let K : ℕ := I_sem.sup Prod.fst
      let D : ℕ := I_sem.sup Prod.snd
      let R_x : ℝ := B + 2
      have hRx_ge1 : 1 ≤ R_x := by dsimp [R_x, B]; linarith [Nat.cast_nonneg (α := ℝ) N]
      let η : ℝ := ε / (8 * ((D : ℝ) + 1) * R_x ^ K)
      have hη_pos : 0 < η := by dsimp [η]; positivity
      -- Step 2: Choose `δ ∈ (0, 1)` by uniform continuity of `iteratedFDeriv ℝ m H` (`m ≤ D`) on
      -- `closedBall 0 (R_x + 1)`
      have hδ_ex : ∀ m ≤ D, ∃ δ_m > 0, ∀ x ∈ Metric.closedBall (0 : SpacetimeN s) R_x,
          ∀ z : SpacetimeN s, ‖z‖ ≤ δ_m →
            ‖iteratedFDeriv ℝ m H (x - z) - iteratedFDeriv ℝ m H x‖ < η := by
        intro m _
        have hc : Continuous (iteratedFDeriv ℝ m H) :=
          (H.smooth m).continuous_iteratedFDeriv le_rfl
        have huc := (isCompact_closedBall (0 : SpacetimeN s) (R_x
            + 1)).uniformContinuousOn_of_continuous
          hc.continuousOn
        obtain ⟨r_m, hr_m, huc_m⟩ := Metric.uniformContinuousOn_iff.mp huc η hη_pos
        refine ⟨min (1 / 2) (r_m / 2), lt_min (by norm_num) (half_pos hr_m), fun x hx z hz ↦ ?_⟩
        have hx_in : x ∈ Metric.closedBall (0 : SpacetimeN s) (R_x + 1) := by
          rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
          linarith
        have hxz_in : x - z ∈ Metric.closedBall (0 : SpacetimeN s) (R_x + 1) := by
          rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
          have hz1 : ‖z‖ ≤ 1 / 2 := hz.trans (min_le_left _ _)
          calc ‖x - z‖ ≤ ‖x‖ + ‖z‖ := norm_sub_le x z
            _ ≤ R_x + 1 := by linarith
        have hdist : dist (x - z) x < r_m := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
          exact lt_of_le_of_lt hz (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_m))
        simpa only [dist_eq_norm] using huc_m (x - z) hxz_in x hx_in hdist
      choose δ_fn hδ_fn_pos hδ_fn_uc using fun m : Fin (D + 1) ↦ hδ_ex m.1 (Nat.lt_succ_iff.mp m.2)
      obtain ⟨δ₀, hδ₀_pos, hδ₀_le⟩ := exists_pos_le_of_finite (Finset.univ : Finset (Fin (D + 1)))
        (fun m ↦ δ_fn m) (fun m _ ↦ hδ_fn_pos m)
      obtain ⟨k_d, hk_d⟩ := exists_nat_one_div_lt (lt_min (by norm_num : (0 : ℝ) < 1 / 2) hδ₀_pos)
      let δ : ℝ := 1 / ((k_d : ℝ) + 1)
      have hδ_pos : 0 < δ := by dsimp [δ]; positivity
      have hδ_le_half : δ ≤ 1 / 2 := hk_d.le.trans (min_le_left _ _)
      have hδ_le_δ₀ : δ ≤ δ₀ := hk_d.le.trans (min_le_right _ _)
      let Φ := prodBump δ hδ_pos s
      -- Step 3: Choose Riemann grid size `M ≥ 1` by uniform continuity of `(y, x) ↦ H y •
      -- iteratedFDeriv ℝ m Φ (x - y)`
      let V_box : ℝ := (2 * B) ^ (4 * s)
      have hV_pos : 0 < V_box := by dsimp [V_box]; positivity
      have hM_ex : ∀ m ≤ D, ∃ r_uc > 0,
          ∀ y₁ ∈ Metric.closedBall (0 : SpacetimeN s) B,
          ∀ y₂ ∈ Metric.closedBall (0 : SpacetimeN s) B,
          ∀ x ∈ Metric.closedBall (0 : SpacetimeN s) R_x,
          dist y₁ y₂ < r_uc →
            ‖H y₁ • iteratedFDeriv ℝ m Φ (x - y₁) - H y₂ • iteratedFDeriv ℝ m Φ (x - y₂)‖ <
              η / V_box := by
        intro m _
        let Ψ_m : SpacetimeN s × SpacetimeN s →
            ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ SpacetimeN s) ℂ :=
          fun p ↦ H p.1 • iteratedFDeriv ℝ m Φ (p.2 - p.1)
        have hΨ_cont : Continuous Ψ_m :=
          (H.continuous.comp continuous_fst).smul
            (((Φ.smooth m).continuous_iteratedFDeriv le_rfl).comp (continuous_snd.sub
                continuous_fst))
        have hK_cpt : IsCompact (Metric.closedBall (0 : SpacetimeN s) B ×ˢ
            Metric.closedBall (0 : SpacetimeN s) R_x) :=
          (isCompact_closedBall _ B).prod (isCompact_closedBall _ R_x)
        have huc := hK_cpt.uniformContinuousOn_of_continuous hΨ_cont.continuousOn
        obtain ⟨r_uc, hr_uc, huc_r⟩ := Metric.uniformContinuousOn_iff.mp huc (η / V_box) (div_pos
            hη_pos hV_pos)
        refine ⟨r_uc, hr_uc, fun y₁ hy₁ y₂ hy₂ x hx hd ↦ ?_⟩
        have hpdist : dist (y₁, x) (y₂, x) < r_uc := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          exact hd
        simpa only [dist_eq_norm, Ψ_m] using huc_r (y₁, x) ⟨hy₁, hx⟩ (y₂, x) ⟨hy₂, hx⟩ hpdist
      choose rM_fn hrM_pos hrM_uc using fun m : Fin (D + 1) ↦ hM_ex m.1 (Nat.lt_succ_iff.mp m.2)
      obtain ⟨r_all, hr_all_pos, hr_all_le⟩ := exists_pos_le_of_finite (Finset.univ : Finset (Fin
          (D + 1)))
        (fun m ↦ rM_fn m) (fun m _ ↦ hrM_pos m)
      obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * B / r_all)
      let M : ℕ := M₀ + 1
      have hM_pos : 0 < M := Nat.succ_pos M₀
      have hstep_lt : 2 * B / (M : ℝ) < r_all := by
        have hgt : 2 * B / r_all < (M : ℝ) := by
          have h1 : (M₀ : ℝ) < (M : ℝ) := by dsimp [M]; exact_mod_cast Nat.lt_succ_self M₀
          linarith
        exact (div_lt_iff₀ (by exact_mod_cast hM_pos)).mpr
          ((div_lt_iff₀ hr_all_pos).mp hgt |>.trans_eq (mul_comm (M : ℝ) r_all))
      -- Define the finite Riemann sum `P_riem ∈ Submodule.span ℂ (CptProdSchwartzSet s)`
      let w_vol : ℝ := (2 * B / (M : ℝ)) ^ (4 * s)
      let P_riem : SchwartzMap (SpacetimeN s) ℂ :=
        ∑ q : Fin s → Fin 4 → Fin M,
          ((w_vol : ℂ) * H (riemannCenter s B M q)) • trS (riemannCenter s B M q) Φ
      have hP_mem : P_riem ∈ Submodule.span ℂ (Set.range (riemannBumpGen s)) := by
        refine Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exact ⟨⟨(N, k_d, M₀), q⟩, rfl⟩
      refine ⟨P_riem, hP_mem, ?_⟩
      -- Verify `(p.1, p.2)` seminorm of `P_riem - G` is `< ε` for every `p ∈ I_sem`
      have htri_sup : (I_sem.sup (schwartzSeminormFamily ℂ (SpacetimeN s) ℂ)) (P_riem - G) ≤
          (I_sem.sup (schwartzSeminormFamily ℂ (SpacetimeN s) ℂ)) (P_riem - H) +
          (I_sem.sup (schwartzSeminormFamily ℂ (SpacetimeN s) ℂ)) (H - G) := by
        have heq : P_riem - G = (P_riem - H) + (H - G) := by abel
        rw [heq]
        exact map_add_le_add _ _ _
      suffices hp_bound : ∀ p ∈ I_sem,
          schwartzSeminormFamily ℂ (SpacetimeN s) ℂ p (P_riem - H) ≤ ε / 4 by
        have hsup_le : (I_sem.sup (schwartzSeminormFamily ℂ (SpacetimeN s) ℂ)) (P_riem - H) ≤
            ε / 4 :=
          hsup_le_sem I_sem (P_riem - H) (by positivity) hp_bound
        linarith [htri_sup, hsup_le, hN_cut]
      intro ⟨k, m⟩ hp_mem
      have hk_le : k ≤ K := Finset.le_sup (f := Prod.fst) hp_mem
      have hm_le : m ≤ D := Finset.le_sup (f := Prod.snd) hp_mem
      let m_idx : Fin (D + 1) := ⟨m, Nat.lt_succ_of_le hm_le⟩
      change SchwartzMap.seminorm ℂ k m (P_riem - H) ≤ ε / 4
      refine SchwartzMap.seminorm_le_bound ℂ k m _ (by positivity) fun x ↦ ?_
      by_cases hx_out : R_x < ‖x‖
      · have hev0 : (⇑(P_riem - H) : SpacetimeN s → ℂ) =ᶠ[𝓝 x] 0 := by
          refine eventually_of_mem
            ((isOpen_lt continuous_const continuous_norm).mem_nhds hx_out) fun x' hx' ↦ ?_
          have hH0 : H x' = 0 := hH_zero x' (by dsimp [R_x] at hx'; linarith)
          have hP0 : P_riem x' = 0 := by
            dsimp [P_riem]
            rw [_root_.sum_apply]
            refine Finset.sum_eq_zero fun q _ ↦ ?_
            rw [_root_.smul_apply]
            have hcen := norm_riemannCenter_le s hB_pos hM_pos q
            have hdiff_gt : δ < ‖x' - riemannCenter s B M q‖ := by
              have htri : ‖x'‖ ≤ ‖x' - riemannCenter s B M q‖ + ‖riemannCenter s B M q‖ := by
                simpa [sub_add_cancel] using norm_add_le (x'
                    - riemannCenter s B M q) (riemannCenter s B M q)
              dsimp [R_x] at hx'
              linarith [hδ_le_half]
            have htr0 : trS (riemannCenter s B M q) Φ x' = 0 := by
              by_contra hne
              have hlt_coord : ∀ i : Fin s, ∀ μ : Fin 4,
                  |(x' - riemannCenter s B M q) i μ| ≤ δ := by
                intro i μ
                have heq_sq := near_of_trS_prodBump_ne_zero hδ_pos hne i
                have h1 : ((x' i μ - riemannCenter s B M q i μ)) ^ 2 ≤
                    euclidNormSq4 (x' i - riemannCenter s B M q i) := by
                  unfold euclidNormSq4
                  exact Finset.single_le_sum
                    (f := fun ν : Fin 4 ↦ (x' i ν - riemannCenter s B M q i ν) ^ 2)
                    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ μ)
                have habs := sq_le_sq.mp (h1.trans heq_sq.le)
                rwa [abs_of_pos hδ_pos] at habs
              have hle_norm : ‖x' - riemannCenter s B M q‖ ≤ δ := by
                rw [pi_norm_le_iff_of_nonneg hδ_pos.le]
                intro i
                rw [pi_norm_le_iff_of_nonneg hδ_pos.le]
                intro μ
                simpa [Real.norm_eq_abs] using hlt_coord i μ
              linarith
            rw [htr0, smul_zero]
          change P_riem x' - H x' = 0
          rw [hP0, hH0, sub_self]
        rw [(hev0.iteratedFDeriv ℝ m).eq_of_nhds, norm_iteratedFDeriv_zero_fn, mul_zero]
        positivity
      · replace hx_out : ‖x‖ ≤ R_x := not_lt.mp hx_out
        have hx_ball : x ∈ Metric.closedBall (0 : SpacetimeN s) R_x := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hx_out
        -- Bound `‖iteratedFDeriv ℝ m (P_riem - H) x‖ ≤ 2 * η` via `opNorm_le_bound` on `vs : Fin m
        -- → SpacetimeN s`
        have hderiv_le : ‖iteratedFDeriv ℝ m (P_riem - H) x‖ ≤ 2 * η := by
          refine (iteratedFDeriv ℝ m (P_riem - H) x).opNorm_le_bound (by positivity) fun vs ↦ ?_
          -- Homogeneity: reduce to unit-norm `vs` if all `vs j ≠ 0`, else `0`
          by_cases hvs0 : ∃ j : Fin m, vs j = 0
          · obtain ⟨j, hj0⟩ := hvs0
            rw [(iteratedFDeriv ℝ m (P_riem - H) x).map_coord_zero j hj0, norm_zero]
            exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦ norm_nonneg (vs i))
          · push Not at hvs0
            let us : Fin m → SpacetimeN s := fun j ↦ (‖vs j‖)⁻¹ • vs j
            have hus_norm : ∀ j : Fin m, ‖us j‖ = 1 := fun j ↦ by
              dsimp [us]
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hvs0 j))),
                inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hvs0 j))]
            have hvs_eq : vs = fun j ↦ ‖vs j‖ • us j := by
              funext j; dsimp [us]
              rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hvs0 j)), one_smul]
            have hscale : iteratedFDeriv ℝ m (P_riem - H) x vs =
                (∏ j : Fin m, ‖vs j‖) • iteratedFDeriv ℝ m (P_riem - H) x us := by
              conv_lhs => rw [hvs_eq]
              exact (iteratedFDeriv ℝ m (P_riem - H) x).map_smul_univ (fun j ↦ ‖vs j‖) us
            rw [hscale, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ norm_nonneg (vs j)), mul_comm]
            refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun j _ ↦ norm_nonneg (vs j))
            -- Now prove `‖iteratedFDeriv ℝ m (P_riem - H) x us‖ ≤ 2 * η` for `‖us j‖ = 1`!
            have hsub_eval : iteratedFDeriv ℝ m (P_riem - H) x us =
                iteratedFDeriv ℝ m P_riem x us - iteratedFDeriv ℝ m H x us := by
              have hfn : (⇑(P_riem - H) : SpacetimeN s → ℂ) = ⇑P_riem - ⇑H := rfl
              rw [hfn, iteratedFDeriv_sub_apply (P_riem.smooth m).contDiffAt (H.smooth
                  m).contDiffAt,
                _root_.sub_apply]
            rw [hsub_eval]
            -- Express `iteratedFDeriv ℝ m P_riem x us` as finite Riemann sum
            have hP_eval : iteratedFDeriv ℝ m P_riem x us =
                ∑ q : Fin s → Fin 4 → Fin M,
                  (w_vol : ℂ) * (H (riemannCenter s B M q) *
                    iteratedFDeriv ℝ m Φ (x - riemannCenter s B M q) us) := by
              let f_term : (Fin s → Fin 4 → Fin M) → SpacetimeN s → ℂ :=
                fun q x' ↦ ((w_vol : ℂ) * H (riemannCenter s B M q)) * Φ (x'
                    - riemannCenter s B M q)
              have hsum_fn : (⇑P_riem : SpacetimeN s → ℂ) =
                  fun x' : SpacetimeN s ↦ ∑ q : Fin s → Fin 4 → Fin M, f_term q x' := by
                funext x'
                dsimp [P_riem, f_term]
                rw [_root_.sum_apply]
                refine Finset.sum_congr rfl fun q _ ↦ ?_
                rw [_root_.smul_apply, smul_eq_mul, trS_apply]
              have hf_cd : ∀ q ∈ (Finset.univ : Finset (Fin s → Fin 4 → Fin M)),
                  ContDiff ℝ (⊤ : ℕ∞) (f_term q) :=
                fun _ _ ↦ contDiff_const.mul (Φ.smooth'.comp (contDiff_id.sub contDiff_const))
              rw [hsum_fn, iteratedFDeriv_finset_sum_eq Finset.univ f_term m x hf_cd,
                _root_.sum_apply]
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              dsimp [f_term]
              have hcd_sh : ContDiffAt ℝ m (fun x' : SpacetimeN s ↦ Φ (x'
                  - riemannCenter s B M q)) x :=
                ((Φ.smooth'.comp (contDiff_id.sub contDiff_const)).of_le
                  (WithTop.coe_le_coe.mpr le_top)).contDiffAt
              have hsm_fn : (fun x' : SpacetimeN s ↦ (w_vol : ℂ) * H (riemannCenter s B M q)
                  * Φ (x' - riemannCenter s B M q)) =
                  ((w_vol : ℂ) * H (riemannCenter s B M q)) • (fun x' : SpacetimeN s ↦ Φ (x'
                      - riemannCenter s B M q)) := rfl
              rw [hsm_fn, iteratedFDeriv_const_smul_apply hcd_sh]
              have hsh_iter : iteratedFDeriv ℝ m (fun x' : SpacetimeN s ↦ Φ (x'
                  - riemannCenter s B M q)) x =
                  iteratedFDeriv ℝ m Φ (x - riemannCenter s B M q) :=
                schwartz_iteratedFDeriv_sub_const Φ (riemannCenter s B M q) m x
              rw [_root_.smul_apply, hsh_iter, smul_eq_mul, mul_assoc]
            -- Compare both against `iteratedFDeriv ℝ m (schwartzConvFn H Φ) x us`!
            have hconv_R := iteratedFDeriv_schwartzConvFn_apply H m Φ x us
            have hconv_L : iteratedFDeriv ℝ m (schwartzConvFn H Φ) x us =
                ∫ z : SpacetimeN s, Φ z * (iteratedFDeriv ℝ m H (x - z) us) := by
              have hcomm : schwartzConvFn H Φ = schwartzConvFn Φ H :=
                funext fun x' ↦ schwartzConvFn_comm H Φ x'
              rw [hcomm]
              exact iteratedFDeriv_schwartzConvFn_apply Φ m H x us
            -- Half A: `‖∫ z, Φ z * iteratedFDeriv ℝ m H (x - z) us - iteratedFDeriv ℝ m H x us‖ ≤
            -- η`
            have hhalfA : ‖(∫ z : SpacetimeN s, Φ z * (iteratedFDeriv ℝ m H (x - z) us)) -
                iteratedFDeriv ℝ m H x us‖ ≤ η := by
              have hint1 : Integrable (fun z : SpacetimeN s ↦
                  Φ z * (iteratedFDeriv ℝ m H (x - z) us)) volume := by
                have hc : Continuous (fun u : SpacetimeN s ↦ iteratedFDeriv ℝ m H u us) :=
                  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ SpacetimeN s) ℂ
                      us).continuous.comp
                    ((H.smooth m).continuous_iteratedFDeriv le_rfl)
                refine Integrable.mono'
                  ((Φ.integrable (μ := volume)).norm.mul_const (SchwartzMap.seminorm ℂ 0 m H))
                  (Φ.continuous.mul (hc.comp (continuous_const.sub
                      continuous_id))).aestronglyMeasurable
                  (Eventually.of_forall fun z ↦ ?_)
                rw [norm_mul]
                refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                have h1 := (iteratedFDeriv ℝ m H (x - z)).le_opNorm us
                have hp1 : (∏ j : Fin m, ‖us j‖) = 1 := Finset.prod_eq_one fun j _ ↦ hus_norm j
                have h2 := SchwartzMap.le_seminorm ℂ 0 m H (x - z)
                rw [pow_zero, one_mul] at h2
                exact (hp1 ▸ h1).trans (mul_one _ |>.trans_le h2)
              have hint2 : Integrable (fun z : SpacetimeN s ↦ Φ z
                  * (iteratedFDeriv ℝ m H x us)) volume :=
                (Φ.integrable (μ := volume)).mul_const _
              have hint_one : ∫ z : SpacetimeN s, Φ z * (iteratedFDeriv ℝ m H x us) =
                  iteratedFDeriv ℝ m H x us := by
                rw [integral_mul_const, integral_prodBump δ hδ_pos s, one_mul]
              rw [← hint_one, ← integral_sub hint1 hint2]
              have hdom_Φ : Integrable (fun z : SpacetimeN s ↦ ‖Φ z‖ * η) volume :=
                (Φ.integrable (μ := volume)).norm.mul_const η
              have hle := norm_integral_le_of_norm_le
                (f := fun z : SpacetimeN s ↦
                  Φ z * (iteratedFDeriv ℝ m H (x - z) us) - Φ z * (iteratedFDeriv ℝ m H x us))
                hdom_Φ (Eventually.of_forall fun z ↦ ?_)
              · rw [integral_mul_const, integral_norm_prodBump δ hδ_pos s, one_mul] at hle
                exact hle
              · rw [← mul_sub, norm_mul]
                by_cases hΦz : Φ z = 0
                · simp [hΦz]
                · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                  have hz_le_δ : ‖z‖ ≤ δ := by
                    rw [pi_norm_le_iff_of_nonneg hδ_pos.le]
                    intro i
                    rw [pi_norm_le_iff_of_nonneg hδ_pos.le]
                    intro μ
                    have hsq := lt_of_prodBump_ne_zero hδ_pos hΦz i
                    have h1 : (z i μ) ^ 2 ≤ euclidNormSq4 (z i) :=
                      Finset.single_le_sum (fun ν _ ↦ sq_nonneg _) (Finset.mem_univ μ)
                    have habs := sq_le_sq.mp (h1.trans hsq.le)
                    rw [Real.norm_eq_abs]
                    rwa [abs_of_pos hδ_pos] at habs
                  have hz_le_fn : ‖z‖ ≤ δ_fn m_idx :=
                    hz_le_δ.trans (hδ_le_δ₀.trans (hδ₀_le m_idx (Finset.mem_univ m_idx)))
                  have huc_z := hδ_fn_uc m_idx x hx_ball z hz_le_fn
                  have hop := (iteratedFDeriv ℝ m H (x - z) - iteratedFDeriv ℝ m H x).le_opNorm us
                  have hp1 : (∏ j : Fin m, ‖us j‖) = 1 := Finset.prod_eq_one fun j _ ↦ hus_norm j
                  rw [hp1, mul_one] at hop
                  exact hop.trans huc_z.le
            -- Half B: `‖∑_q w_vol * (...) - ∫ y, H y * iteratedFDeriv ℝ m Φ (x - y) us‖ ≤ η`
            have hhalfB : ‖(∑ q : Fin s → Fin 4 → Fin M,
                  (w_vol : ℂ) * (H (riemannCenter s B M q) *
                    iteratedFDeriv ℝ m Φ (x - riemannCenter s B M q) us)) -
                (∫ y : SpacetimeN s, H y * (iteratedFDeriv ℝ m Φ (x - y) us))‖ ≤ η := by
              let U_tot := ⋃ q ∈ (Finset.univ : Finset (Fin s → Fin 4 → Fin M)),
                  riemannSubCube s B M q
              let g_int : SpacetimeN s → ℂ := fun y ↦ H y * (iteratedFDeriv ℝ m Φ (x - y) us)
              have hg_int : Integrable g_int volume := by
                have hc : Continuous (fun u : SpacetimeN s ↦ iteratedFDeriv ℝ m Φ u us) :=
                  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ SpacetimeN s) ℂ
                      us).continuous.comp
                    ((Φ.smooth m).continuous_iteratedFDeriv le_rfl)
                refine Integrable.mono'
                  ((H.integrable (μ := volume)).norm.mul_const (SchwartzMap.seminorm ℂ 0 m Φ))
                  (H.continuous.mul (hc.comp (continuous_const.sub
                      continuous_id))).aestronglyMeasurable
                  (Eventually.of_forall fun y ↦ ?_)
                dsimp [g_int]; rw [norm_mul]
                refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                have h1 := (iteratedFDeriv ℝ m Φ (x - y)).le_opNorm us
                have hp1 : (∏ j : Fin m, ‖us j‖) = 1 := Finset.prod_eq_one fun j _ ↦ hus_norm j
                have h2 := SchwartzMap.le_seminorm ℂ 0 m Φ (x - y)
                rw [pow_zero, one_mul] at h2
                exact (hp1 ▸ h1).trans (mul_one _ |>.trans_le h2)
              have hint_eq_set : (∫ y : SpacetimeN s, g_int y) = ∫ y in U_tot, g_int y := by
                rw [← integral_indicator (Finset.measurableSet_biUnion _ fun q _ ↦
                  measurableSet_riemannSubCube s B M q)]
                refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
                by_cases hyU : y ∈ U_tot
                · rw [Set.indicator_of_mem hyU]
                · rw [Set.indicator_of_notMem hyU]
                  have hy_ge : B ≤ ‖y‖ := by
                    by_contra hlt
                    exact hyU (mem_biUnion_riemannSubCube s hB_pos hM_pos (not_le.mp hlt))
                  dsimp [g_int]
                  rw [hH_zero y hy_ge, zero_mul]
              have hbiUnion : (∫ y in U_tot, g_int y) =
                  ∑ q : Fin s → Fin 4 → Fin M, ∫ y in riemannSubCube s B M q, g_int y :=
                integral_biUnion_finset Finset.univ
                  (fun q _ ↦ measurableSet_riemannSubCube s B M q)
                  (pairwiseDisjoint_riemannSubCube s hB_pos hM_pos)
                  (fun q _ ↦ hg_int.integrableOn)
              rw [hint_eq_set, hbiUnion, ← Finset.sum_sub_distrib]
              have hterm_q : ∀ q : Fin s → Fin 4 → Fin M,
                  ‖(w_vol : ℂ) * (H (riemannCenter s B M q) *
                      iteratedFDeriv ℝ m Φ (x - riemannCenter s B M q) us) -
                    (∫ y in riemannSubCube s B M q, g_int y)‖ ≤ w_vol * (η / V_box) := by
                intro q
                let c_q : ℂ := H (riemannCenter s B M q) *
                  iteratedFDeriv ℝ m Φ (x - riemannCenter s B M q) us
                have hvol_fin : volume (riemannSubCube s B M q) < ⊤ := by
                  have hsub : riemannSubCube s B M q ⊆ Metric.closedBall (0 : SpacetimeN s) (3
                      * B) := by
                    intro y hy
                    rw [Metric.mem_closedBall, dist_zero_right]
                    have h1 := norm_sub_riemannCenter_le s hB_pos hM_pos hy
                    have h2 := norm_riemannCenter_le s hB_pos hM_pos q
                    have h3 : ‖y‖ ≤ ‖y - riemannCenter s B M q‖ + ‖riemannCenter s B M q‖ := by
                      simpa [sub_add_cancel] using norm_add_le (y
                          - riemannCenter s B M q) (riemannCenter s B M q)
                    have hh_le : 2 * B / (M : ℝ) ≤ 2 * B :=
                      div_le_self (by positivity) (by exact_mod_cast hM_pos)
                    linarith
                  exact lt_of_le_of_lt (measure_mono hsub) (isCompact_closedBall _ _).measure_lt_top
                have hconst_int : (∫ _y in riemannSubCube s B M q, c_q) = (w_vol : ℂ) * c_q := by
                  rw [setIntegral_const, Measure.real, volume_riemannSubCube_real s hB_pos hM_pos q,
                    Complex.real_smul]
                rw [show (w_vol : ℂ) * (H (riemannCenter s B M q) *
                  iteratedFDeriv ℝ m Φ (x - riemannCenter s B M q) us) = (w_vol : ℂ) * c_q from rfl,
                  ← hconst_int, ← integral_sub (integrableOn_const hvol_fin.ne) hg_int.integrableOn]
                have hdom_q : IntegrableOn (fun _ : SpacetimeN s ↦ η / V_box) (riemannSubCube s B M
                    q) volume :=
                  integrableOn_const hvol_fin.ne
                have hle_q := norm_integral_le_of_norm_le
                  (f := fun y : SpacetimeN s ↦ c_q - g_int y) hdom_q
                  (ae_restrict_of_forall_mem (measurableSet_riemannSubCube s B M q) fun y hy ↦ ?_)
                · rw [setIntegral_const, Measure.real, volume_riemannSubCube_real s hB_pos hM_pos q,
                    smul_eq_mul] at hle_q
                  exact hle_q
                · have hy_ball : y ∈ Metric.closedBall (0 : SpacetimeN s) B := by
                    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hB_pos.le]
                    intro i
                    rw [pi_norm_le_iff_of_nonneg hB_pos.le]
                    intro μ
                    rw [Real.norm_eq_abs]
                    have hIco := Set.mem_Ico.mp (hy i (Set.mem_univ i) μ (Set.mem_univ μ))
                    have hq_nn : 0 ≤ (q i μ : ℝ) * (2 * B / M) := by positivity
                    have hq_le : ((q i μ : ℝ) + 1) * (2 * B / M) ≤ 2 * B := by
                      have h1 : (q i μ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (q i μ).2
                      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * B / (M : ℝ))
                      have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast hM_pos.ne'
                      rwa [mul_div_cancel₀ (2 * B) hM_ne] at h2
                    exact abs_le.mpr ⟨by linarith [hIco.1], by linarith [hIco.2]⟩
                  have hcen_ball : riemannCenter s B M q ∈ Metric.closedBall (0 : SpacetimeN s) B
                      := by
                    simpa [Metric.mem_closedBall, dist_zero_right] using
                      norm_riemannCenter_le s hB_pos hM_pos q
                  have hd_lt : dist (riemannCenter s B M q) y < rM_fn m_idx := by
                    rw [dist_comm, dist_eq_norm]
                    exact lt_of_le_of_lt (norm_sub_riemannCenter_le s hB_pos hM_pos hy)
                      (lt_of_lt_of_le hstep_lt (hr_all_le m_idx (Finset.mem_univ m_idx)))
                  have huc_q := hrM_uc m_idx (riemannCenter s B M q) hcen_ball y hy_ball x hx_ball
                      hd_lt
                  have hop := (H (riemannCenter s B M q) • iteratedFDeriv ℝ m Φ (x
                      - riemannCenter s B M q) -
                    H y • iteratedFDeriv ℝ m Φ (x - y)).le_opNorm us
                  have hp1 : (∏ j : Fin m, ‖us j‖) = 1 := Finset.prod_eq_one fun j _ ↦ hus_norm j
                  rw [hp1, mul_one] at hop
                  exact hop.trans huc_q.le
              have hcard_q : ((Finset.univ : Finset (Fin s → Fin 4 → Fin M)).card : ℝ) * w_vol =
                  V_box := by
                simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const]
                push_cast
                dsimp [w_vol, V_box]
                have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast hM_pos.ne'
                rw [div_pow, ← pow_mul, mul_div_cancel₀ _ (pow_ne_zero (4 * s) hM_ne)]
              calc ‖∑ q : Fin s → Fin 4 → Fin M,
                    ((w_vol : ℂ) * (H (riemannCenter s B M q) *
                      iteratedFDeriv ℝ m Φ (x - riemannCenter s B M q) us) -
                    (∫ y in riemannSubCube s B M q, g_int y))‖
                  ≤ ∑ q : Fin s → Fin 4 → Fin M,
                      ‖(w_vol : ℂ) * (H (riemannCenter s B M q) *
                        iteratedFDeriv ℝ m Φ (x - riemannCenter s B M q) us) -
                      (∫ y in riemannSubCube s B M q, g_int y)‖ := norm_sum_le _ _
                _ ≤ ∑ _q : Fin s → Fin 4 → Fin M, w_vol * (η / V_box) :=
                    Finset.sum_le_sum fun q _ ↦ hterm_q q
                _ = (((Finset.univ : Finset (Fin s → Fin 4 →
                    Fin M)).card : ℝ) * w_vol) * (η / V_box) := by
                    rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
                _ = η := by rw [hcard_q, mul_div_cancel₀ η hV_pos.ne']
            -- Combine Half A and Half B!
            rw [hP_eval]
            have hsplit_tri : ‖(∑ q : Fin s → Fin 4 → Fin M,
                  (w_vol : ℂ) * (H (riemannCenter s B M q) *
                    iteratedFDeriv ℝ m Φ (x - riemannCenter s B M q) us)) -
                iteratedFDeriv ℝ m H x us‖ ≤
                ‖(∑ q : Fin s → Fin 4 → Fin M,
                  (w_vol : ℂ) * (H (riemannCenter s B M q) *
                    iteratedFDeriv ℝ m Φ (x - riemannCenter s B M q) us)) -
                  (∫ y : SpacetimeN s, H y * (iteratedFDeriv ℝ m Φ (x - y) us))‖ +
                ‖(∫ z : SpacetimeN s, Φ z * (iteratedFDeriv ℝ m H (x - z) us)) -
                  iteratedFDeriv ℝ m H x us‖ := by
              rw [← hconv_R, ← hconv_L]
              exact norm_sub_le_norm_sub_add_norm_sub _ _ _
            linarith [hsplit_tri, hhalfA, hhalfB]
        -- Multiply by `‖x‖ ^ k ≤ R_x ^ K`
        have hx_pow : ‖x‖ ^ k ≤ R_x ^ K := by
          calc ‖x‖ ^ k ≤ R_x ^ k := pow_le_pow_left₀ (norm_nonneg x) hx_out k
            _ ≤ R_x ^ K := pow_le_pow_right₀ hRx_ge1 hk_le
        calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (P_riem - H) x‖
            ≤ R_x ^ K * (2 * η) :=
              mul_le_mul hx_pow hderiv_le (norm_nonneg _) (by positivity)
          _ = ε / (4 * ((D : ℝ) + 1)) := by
              dsimp [η]
              have hRxK_ne : R_x ^ K ≠ 0 := by positivity
              field_simp [hRxK_ne]
              ring
          _ ≤ ε / 4 := by
              refine div_le_div_of_nonneg_left hε.le (by positivity) ?_
              have hD_nn : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
              linarith
    choose P_seq hP_seq_mem hP_seq_lt using fun n : ℕ ↦
      hex_approx (Finset.Iic ((n, n) : ℕ × ℕ)) (1 / ((n : ℝ) + 1)) (by positivity)
    have hP_tend : Tendsto P_seq atTop (𝓝 G) := by
      rw [(schwartz_withSeminorms ℂ (SpacetimeN s) ℂ).tendsto_nhds _ _]
      intro ⟨k, m⟩ ε hε
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
      let N₁ : ℕ := max (max k m) N₀
      filter_upwards [Filter.eventually_ge_atTop N₁] with n hn
      have hk_le : k ≤ n := (le_max_left k m).trans ((le_max_left _ _).trans hn)
      have hm_le : m ≤ n := (le_max_right k m).trans ((le_max_left _ _).trans hn)
      have hN₀_le : N₀ ≤ n := (le_max_right _ _).trans hn
      have hinv_lt : 1 / ((n : ℝ) + 1) < ε := by
        have hgt : 1 / ε < (n : ℝ) + 1 := by
          have h1 : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN₀_le
          linarith
        exact (div_lt_iff₀ (by positivity)).mpr
          ((div_lt_iff₀ hε).mp hgt |>.trans_eq (mul_comm ((n : ℝ) + 1) ε))
      have hle_sup : SchwartzMap.seminorm ℂ k m (P_seq n - G) ≤
          (Finset.Iic ((n, n) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN s) ℂ)
            (P_seq n - G) :=
        Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ (SpacetimeN s) ℂ)
          (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨hk_le, hm_le⟩))) (P_seq n - G)
      exact hle_sup.trans_lt ((hP_seq_lt n).trans hinv_lt)
    exact mem_closure_of_tendsto hP_tend (Eventually.of_forall hP_seq_mem)

/-- **Density of Compactly Supported Product Functions in `SchwartzMap`
    (`dense_span_schwartzProdOfCpt`):**
    For every `s : ℕ`, the `ℂ`-linear span of `CptProdSchwartzSet s` (`schwartzProdOfCpt`) is
    dense in `SchwartzMap (SpacetimeN s) ℂ`. -/
theorem dense_span_schwartzProdOfCpt (s : ℕ) :
    Dense (Submodule.span ℂ (CptProdSchwartzSet s) : Set (SchwartzMap (SpacetimeN s) ℂ)) := by
  refine (dense_span_riemannBumpGen s).mono (Submodule.span_mono ?_)
  rintro _ ⟨idx, rfl⟩
  exact riemannBumpGen_mem_cptProdSchwartzSet s idx

/-- **Separability of `SchwartzMap (SpacetimeN s) ℂ` (`instSeparableSpaceSchwartzSpacetimeN`):**
    Every multi-point Schwartz test space `𝓢((ℝ⁴)^s, ℂ)` is separable, spanned densely by the
    countable Riemann-bump family `Set.range (riemannBumpGen s)`. -/
instance instSeparableSpaceSchwartzSpacetimeN (s : ℕ) :
    TopologicalSpace.SeparableSpace (SchwartzMap (SpacetimeN s) ℂ) := by
  have : ∀ p : ℕ × ℕ × ℕ, Countable (Fin s → Fin 4 → Fin (p.2.2 + 1)) :=
    fun _ ↦ Finite.to_countable
  have : Countable (RiemannBumpIdx s) := inferInstance
  have : TopologicalSpace.SeparableSpace ℂ :=
    Complex.equivRealProdCLM.symm.surjective.denseRange.separableSpace
      Complex.equivRealProdCLM.symm.continuous
  exact (dense_span_riemannBumpGen s).isSeparable_iff.mp
    (Set.countable_range (riemannBumpGen s)).isSeparable.span

/-- **Multi-Channel Dense Borchers Subspace (`D_borchers`):**
    The `ℂ`-linear span inside `jw1.H_full` of all multi-channel states `jw1.mixedState s βs
    G_fn`. -/
def D_borchers
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core) : Submodule ℂ jw1.H_full :=
  Submodule.span ℂ (⋃ (s : ℕ) (βs : Fin s → jw1.ChannelIdx), Set.range (jw1.mixedState s βs))

lemma dense_D_borchers
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core) :
    Dense (D_borchers jw1 : Set jw1.H_full) :=
  jw1.hMixedState_dense

lemma mixedState_mem_D_borchers
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (s : ℕ) (βs : Fin s → jw1.ChannelIdx) (G_fn : SchwartzMap (SpacetimeN s) ℂ) :
    jw1.mixedState s βs G_fn ∈ D_borchers jw1 :=
  Submodule.subset_span (Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨βs, ⟨G_fn, rfl⟩⟩⟩)

lemma vacuum_mem_D_borchers
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core) :
    jw1.Ω_full ∈ D_borchers jw1 := by
  have h0 := jw1.hMixedState_zero Fin.elim0 vacTest0
  rw [vacTest0_apply, one_smul] at h0
  rw [← h0]
  exact mixedState_mem_D_borchers jw1 0 Fin.elim0 vacTest0

/-- **Density of Compactly Supported Product States in `jw1.H_full` (`dense_span_cptMixedState`):**
    Finite linear combinations of `jw1.mixedState r αs (schwartzProdOfCpt r R f hR hf)` are dense
    in `jw1.H_full`. -/
theorem dense_span_cptMixedState
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core) :
    Dense (Submodule.span ℂ
      {ψ : jw1.H_full | ∃ (r : ℕ) (αs : Fin r → jw1.ChannelIdx) (P : SchwartzMap (SpacetimeN r) ℂ),
        P ∈ CptProdSchwartzSet r ∧ ψ = jw1.mixedState r αs P} : Set jw1.H_full) := by
  let S_cpt : Submodule ℂ jw1.H_full := Submodule.span ℂ
    {ψ : jw1.H_full | ∃ (r : ℕ) (αs : Fin r → jw1.ChannelIdx) (P : SchwartzMap (SpacetimeN r) ℂ),
      P ∈ CptProdSchwartzSet r ∧ ψ = jw1.mixedState r αs P}
  have hgen_in_cl : ∀ (r : ℕ) (αs : Fin r → jw1.ChannelIdx) (F : SchwartzMap (SpacetimeN r) ℂ),
      jw1.mixedState r αs F ∈ S_cpt.topologicalClosure := by
    intro r αs F
    have hmap : Set.MapsTo (jw1.mixedState r αs)
        (Submodule.span ℂ (CptProdSchwartzSet r) : Set (SchwartzMap (SpacetimeN r) ℂ))
        (S_cpt : Set jw1.H_full) := by
      intro Q hQ
      refine Submodule.span_induction
        (p := fun x _ ↦ jw1.mixedState r αs x ∈ S_cpt)
        (fun P hP ↦ Submodule.subset_span ⟨r, αs, P, hP, rfl⟩)
        (by rw [map_zero]; exact S_cpt.zero_mem)
        (fun x y _ _ hx hy ↦ by rw [map_add]; exact S_cpt.add_mem hx hy)
        (fun c x _ hx ↦ by rw [map_smul]; exact S_cpt.smul_mem c hx) hQ
    have hcl_sub : jw1.mixedState r αs ''
        closure (Submodule.span ℂ (CptProdSchwartzSet r) : Set (SchwartzMap (SpacetimeN r) ℂ)) ⊆
        closure (S_cpt : Set jw1.H_full) :=
      (image_closure_subset_closure_image (jw1.mixedState r αs).continuous).trans
        (closure_mono (Set.mapsTo_iff_image_subset.mp hmap))
    exact hcl_sub ⟨F, dense_span_schwartzProdOfCpt r F, rfl⟩
  have hD_sub : (D_borchers jw1 : Set jw1.H_full) ⊆ (S_cpt.topologicalClosure : Set jw1.H_full) :=
      by
    intro u hu
    refine Submodule.span_induction
      (p := fun x _ ↦ x ∈ S_cpt.topologicalClosure)
      (fun v hv ↦ by
        rcases Set.mem_iUnion.mp hv with ⟨r, hv'⟩
        rcases Set.mem_iUnion.mp hv' with ⟨αs, F, rfl⟩
        exact hgen_in_cl r αs F)
      S_cpt.topologicalClosure.zero_mem
      (fun _ _ _ _ hx hy ↦ S_cpt.topologicalClosure.add_mem hx hy)
      (fun c _ _ hx ↦ S_cpt.topologicalClosure.smul_mem c hx) hu
  intro ψ
  have hmem := closure_mono hD_sub (jw1.hMixedState_dense ψ)
  rwa [S_cpt.topologicalClosure_coe, closure_closure] at hmem

/-- **General Multi-Channel Borchers Inner Product (`mixedState_inner_general`):**
    Extends `jw1.hMixedState_inner` from compactly supported product test functions to **all**
    Schwartz test functions `F : 𝓢((ℝ⁴)^r, ℂ)` and `G_fn : 𝓢((ℝ⁴)^s, ℂ)` via
    `dense_span_schwartzProdOfCpt` and continuity of `mixedState` and `schwartzStarRevProd`. -/
theorem mixedState_inner_general
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (r s : ℕ) (αs : Fin r → jw1.ChannelIdx) (βs : Fin s → jw1.ChannelIdx)
    (F : SchwartzMap (SpacetimeN r) ℂ) (G_fn : SchwartzMap (SpacetimeN s) ℂ) :
    ⟪jw1.mixedState r αs F, jw1.mixedState s βs G_fn⟫_ℂ =
      jw1.wightman_mixed (r + s) (Fin.append (fun k : Fin r ↦ αs (Fin.rev k)) βs)
        (schwartzStarRevProd r s F G_fn) := by
  -- Step 1: When `F ∈ CptProdSchwartzSet r` and `G_fn ∈ CptProdSchwartzSet s`, put both on `max R₁
  -- R₂`
  have hboth_cpt : ∀ {F₀ : SchwartzMap (SpacetimeN r) ℂ} (_ : F₀ ∈ CptProdSchwartzSet r)
      {G₀ : SchwartzMap (SpacetimeN s) ℂ} (_ : G₀ ∈ CptProdSchwartzSet s),
      ⟪jw1.mixedState r αs F₀, jw1.mixedState s βs G₀⟫_ℂ =
        jw1.wightman_mixed (r + s) (Fin.append (fun k : Fin r ↦ αs (Fin.rev k)) βs)
          (schwartzStarRevProd r s F₀ G₀) := by
    rintro _ ⟨R₁, hR₁, f, hf, rfl⟩ _ ⟨R₂, hR₂, g, hg, rfl⟩
    let R := max R₁ R₂
    have hR : 0 < R := lt_of_lt_of_le hR₁ (le_max_left _ _)
    have hfR : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2 :=
      fun k v hv ↦ (hf k v hv).trans (pow_le_pow_left₀ hR₁.le (le_max_left _ _) 2)
    have hgR : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2 :=
      fun k v hv ↦ (hg k v hv).trans (pow_le_pow_left₀ hR₂.le (le_max_right _ _) 2)
    have hfeq : schwartzProdOfCpt r R₁ f hR₁ hf = schwartzProdOfCpt r R f hR hfR := by ext x; rfl
    have hgeq : schwartzProdOfCpt s R₂ g hR₂ hg = schwartzProdOfCpt s R g hR hgR := by ext x; rfl
    rw [hfeq, hgeq, jw1.hMixedState_inner r s αs βs R hR f g hfR hgR,
      schwartzStarRevProd_prodOfCpt r s R hR f g hfR hgR]
  -- Step 2: Fix `F₀ ∈ CptProdSchwartzSet r` and extend to all `G_fn` by `ℂ`-linearity + density
  have hleft_cpt : ∀ {F₀ : SchwartzMap (SpacetimeN r) ℂ} (_ : F₀ ∈ CptProdSchwartzSet r)
      (G' : SchwartzMap (SpacetimeN s) ℂ),
      ⟪jw1.mixedState r αs F₀, jw1.mixedState s βs G'⟫_ℂ =
        jw1.wightman_mixed (r + s) (Fin.append (fun k : Fin r ↦ αs (Fin.rev k)) βs)
          (schwartzStarRevProd r s F₀ G') := by
    intro F₀ hF₀
    let L₁ : SchwartzMap (SpacetimeN s) ℂ →L[ℂ] ℂ :=
      (innerSL ℂ (jw1.mixedState r αs F₀)).comp (jw1.mixedState s βs)
    let L₂ : SchwartzMap (SpacetimeN s) ℂ →L[ℂ] ℂ :=
      (jw1.wightman_mixed (r + s) (Fin.append (fun k : Fin r ↦ αs (Fin.rev k)) βs)).comp
        (schwartzStarRevProdRightCLM r s F₀)
    have hspan_eq : ∀ Q ∈ Submodule.span ℂ (CptProdSchwartzSet s), L₁ Q = L₂ Q := by
      intro Q hQ
      refine Submodule.span_induction (p := fun x _ ↦ L₁ x = L₂ x)
        (fun P hP ↦ by
          change ⟪jw1.mixedState r αs F₀, jw1.mixedState s βs P⟫_ℂ =
            jw1.wightman_mixed (r + s) (Fin.append (fun k : Fin r ↦ αs (Fin.rev k)) βs)
              (schwartzStarRevProd r s F₀ P)
          exact hboth_cpt hF₀ hP)
        (by rw [map_zero, map_zero])
        (fun x y _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
        (fun c x _ hx ↦ by rw [map_smul, map_smul, hx]) hQ
    have hclosed : IsClosed {Q : SchwartzMap (SpacetimeN s) ℂ | L₁ Q = L₂ Q} :=
      isClosed_eq L₁.continuous L₂.continuous
    intro G'
    have hmem_eq : G' ∈ {Q : SchwartzMap (SpacetimeN s) ℂ | L₁ Q = L₂ Q} :=
      hclosed.closure_subset_iff.mpr hspan_eq (dense_span_schwartzProdOfCpt s G')
    exact hmem_eq
  -- Step 3: Fix `G_fn` and extend to all `F` by `ℝ`-linearity (`ℂ`-antilinearity) + density
  let M₁ : (SchwartzMap (SpacetimeN r) ℂ) → ℂ :=
    fun F' ↦ ⟪jw1.mixedState r αs F', jw1.mixedState s βs G_fn⟫_ℂ
  let M₂ : (SchwartzMap (SpacetimeN r) ℂ) → ℂ :=
    fun F' ↦ jw1.wightman_mixed (r + s) (Fin.append (fun k : Fin r ↦ αs (Fin.rev k)) βs)
      (schwartzStarRevProd r s F' G_fn)
  have hM₁_cont : Continuous M₁ :=
    (jw1.mixedState r αs).continuous.inner continuous_const
  have hM₂_cont : Continuous M₂ :=
    (jw1.wightman_mixed (r + s) (Fin.append (fun k : Fin r ↦ αs (Fin.rev k)) βs)).continuous.comp
      (schwartzStarRevProdLeftCLM r s G_fn).continuous
  have hspan_F : ∀ Q ∈ Submodule.span ℂ (CptProdSchwartzSet r), M₁ Q = M₂ Q := by
    intro Q hQ
    refine Submodule.span_induction (p := fun x _ ↦ M₁ x = M₂ x)
      (fun P hP ↦ hleft_cpt hP G_fn)
      (by simp [M₁, M₂, schwartzStarRevProd_zero_left])
      (fun x y _ _ hx hy ↦ by
        dsimp only [M₁, M₂] at hx hy ⊢
        rw [map_add, inner_add_left, schwartzStarRevProd_add_left, map_add, hx, hy])
      (fun c x _ hx ↦ by
        dsimp only [M₁, M₂] at hx ⊢
        rw [map_smul, inner_smul_left, schwartzStarRevProd_smul_left, map_smul, smul_eq_mul, hx,
          Complex.star_def]) hQ
  exact (isClosed_eq hM₁_cont hM₂_cont).closure_subset_iff.mpr hspan_F
    (dense_span_schwartzProdOfCpt r F)

private def oneSpacetimeCLE : SpacetimeN 1 ≃L[ℝ] Spacetime4 where
  toFun x := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := fun _ ↦ v
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_apply 0
  continuous_invFun := continuous_pi fun _ ↦ continuous_id

/-- Exact identity `jw1.mixedState 1 ![α] (schwartzCons f vacTest0) = jw1.channelState α f` for
    **every** `f : SchwartzMap Spacetime4 ℂ` (extending `jw1.hMixedState_one` via smooth box
    cutoff). -/
theorem mixedState_one_eq_channelState
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (α : jw1.ChannelIdx) (f : SchwartzMap Spacetime4 ℂ) :
    jw1.mixedState 1 ![α] (schwartzCons f vacTest0) = jw1.channelState α f := by
  let e_to : SchwartzMap Spacetime4 ℂ →L[ℂ] SchwartzMap (SpacetimeN 1) ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ oneSpacetimeCLE
  let e_from : SchwartzMap (SpacetimeN 1) ℂ →L[ℂ] SchwartzMap Spacetime4 ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ oneSpacetimeCLE.symm
  let f_seq : ℕ → SchwartzMap Spacetime4 ℂ := fun N ↦ e_from (schwartzBoxCutoffN 1 N (e_to f))
  have hf_id : e_from (e_to f) = f := by
    ext v; rfl
  have hf_tend : Tendsto f_seq atTop (𝓝 f) := by
    rw [← hf_id]
    exact (e_from.continuous.tendsto (e_to f)).comp (tendsto_schwartzBoxCutoffN 1 (e_to f))
  let L₁ : SchwartzMap Spacetime4 ℂ →L[ℂ] jw1.H_full :=
    (jw1.mixedState 1 ![α]).comp (schwartzConsLeftCLM vacTest0)
  have hseq_eq : ∀ N : ℕ, L₁ (f_seq N) = jw1.channelState α (f_seq N) := by
    intro N
    let R : ℝ := 4 * ((N : ℝ) + 1) + 1
    have hR : 0 < R := by dsimp [R]; positivity
    have hf_bdd : ∀ v : Spacetime4, f_seq N v ≠ 0 → euclidNormSq4 v ≤ R ^ 2 := by
      intro v hv
      have hne : schwartzBoxCutoffN 1 N (e_to f) (fun _ : Fin 1 ↦ v) ≠ 0 := hv
      have hnorm_le : ‖(fun _ : Fin 1 ↦ v : SpacetimeN 1)‖ ≤ 2 * ((N : ℝ) + 1) := by
        by_contra hgt
        exact hne (schwartzBoxCutoffN_eq_zero_of_lt_norm 1 N (e_to f) (not_le.mp hgt))
      have hcoord : ∀ μ : Fin 4, |v μ| ≤ 2 * ((N : ℝ) + 1) := fun μ ↦ by
        have h1 : ‖v μ‖ ≤ ‖v‖ := norm_le_pi_norm v μ
        have h2 : ‖v‖ ≤ ‖(fun _ : Fin 1 ↦ v : SpacetimeN 1)‖ :=
          norm_le_pi_norm (fun _ : Fin 1 ↦ v) 0
        rw [Real.norm_eq_abs] at h1
        linarith
      rw [euclidNormSq4_eq]
      have hsq : ∀ μ : Fin 4, (v μ) ^ 2 ≤ (2 * ((N : ℝ) + 1)) ^ 2 := fun μ ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoord μ) 2
      have h0 := hsq 0; have h1 := hsq 1; have h2 := hsq 2; have h3 := hsq 3
      dsimp [R]
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    have hcons_eq : schwartzCons (f_seq N) vacTest0 =
        schwartzProdOfCpt 1 R (fun _ ↦ f_seq N) hR (fun _ ↦ hf_bdd) := by
      ext x
      rw [schwartzCons_apply, vacTest0_apply, mul_one, schwartzProdOfCpt_apply, Fin.prod_univ_one]
    change jw1.mixedState 1 ![α] (schwartzCons (f_seq N) vacTest0) = jw1.channelState α (f_seq N)
    rw [hcons_eq]
    exact jw1.hMixedState_one α R hR (f_seq N) hf_bdd
  have ht1 : Tendsto (fun N : ℕ ↦ L₁ (f_seq N)) atTop (𝓝 (L₁ f)) :=
    (L₁.continuous.tendsto f).comp hf_tend
  have ht2 : Tendsto (fun N : ℕ ↦ L₁ (f_seq N)) atTop (𝓝 (jw1.channelState α f)) := by
    simp_rw [hseq_eq]
    exact ((jw1.channelState α).continuous.tendsto f).comp hf_tend
  exact tendsto_nhds_unique ht1 ht2

/-- **Formal Hermiticity of Multi-Channel `schwartzCons` Insertion (`mixedState_cons_adjoint`):**
    For every channel `γ : jw1.ChannelIdx` and every `h : 𝓢(ℝ⁴, ℂ)`, `F : 𝓢((ℝ⁴)^r, ℂ)`,
    `G_fn : 𝓢((ℝ⁴)^s, ℂ)`, prepending `(γ, h)` on the right of the Hilbert inner product equals
    prepending `(γ, schwartzConj4 h)` on the left. -/
theorem mixedState_cons_adjoint
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (γ : jw1.ChannelIdx) (h : SchwartzMap Spacetime4 ℂ)
    {r s : ℕ} (αs : Fin r → jw1.ChannelIdx) (βs : Fin s → jw1.ChannelIdx)
    (F : SchwartzMap (SpacetimeN r) ℂ) (G_fn : SchwartzMap (SpacetimeN s) ℂ) :
    ⟪jw1.mixedState r αs F,
      jw1.mixedState (s + 1) (Fin.cons γ βs) (schwartzCons h G_fn)⟫_ℂ =
    ⟪jw1.mixedState (r + 1) (Fin.cons γ αs) (schwartzCons (schwartzConj4 h) F),
      jw1.mixedState s βs G_fn⟫_ℂ := by
  rw [mixedState_inner_general, mixedState_inner_general]
  have hlen : r + (s + 1) = (r + 1) + s := by omega
  have heq_wm : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂)
      (ξ₁ : Fin m₁ → jw1.ChannelIdx) (ξ₂ : Fin m₂ → jw1.ChannelIdx)
      (H₁ : SchwartzMap (SpacetimeN m₁) ℂ) (H₂ : SchwartzMap (SpacetimeN m₂) ℂ),
      (∀ k : Fin m₂, ξ₁ (Fin.cast hm.symm k) = ξ₂ k) →
      (∀ x : SpacetimeN m₂, H₁ (fun i ↦ x (Fin.cast hm i)) = H₂ x) →
      jw1.wightman_mixed m₁ ξ₁ H₁ = jw1.wightman_mixed m₂ ξ₂ H₂ := by
    intro m₁ m₂ hm ξ₁ ξ₂ H₁ H₂ hξ hH
    subst hm
    have hξ_eq : ξ₁ = ξ₂ := funext hξ
    have hH_eq : H₁ = H₂ := by ext x; exact hH x
    rw [hξ_eq, hH_eq]
  refine heq_wm (r + (s + 1)) ((r + 1) + s) hlen _ _ _ _ ?_ ?_
  · intro k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have hc1 : Fin.cast hlen.symm (Fin.castAdd s (Fin.last r)) =
            Fin.natAdd r (0 : Fin (s + 1)) := by ext; simp
        have hrev0 : Fin.rev (Fin.last r) = (0 : Fin (r + 1)) := by ext; simp
        rw [hc1, Fin.append_right, Fin.append_left, hrev0]
        rfl
      · have hc2 : Fin.cast hlen.symm (Fin.castAdd s j.castSucc) =
            Fin.castAdd (s + 1) j := by ext; simp
        have hrev_cs : Fin.rev (j.castSucc : Fin (r + 1)) = (Fin.rev j).succ := by
          ext; simp [Fin.val_rev]; omega
        rw [hc2, Fin.append_left, Fin.append_left, hrev_cs, Fin.cons_succ]
    · have hc3 : Fin.cast hlen.symm (Fin.natAdd (r + 1) j) =
          Fin.natAdd r j.succ := by ext; simp; omega
      rw [hc3, Fin.append_right, Fin.append_right, Fin.cons_succ]
  · intro x
    let x' : SpacetimeN (r + (s + 1)) := fun i ↦ x (Fin.cast hlen i)
    change schwartzStarRevProd r (s + 1) F (schwartzCons h G_fn) x' =
      schwartzStarRevProd (r + 1) s (schwartzCons (schwartzConj4 h) F) G_fn x
    rw [schwartzStarRevProd_apply, schwartzStarRevProd_apply, schwartzCons_apply,
      schwartzCons_apply, schwartzConj4_apply, star_mul', star_star]
    have hF_arg : leftRevCLM r (s + 1) x' = Fin.tail (leftRevCLM (r + 1) s x) := by
      funext i
      change x (Fin.cast hlen (Fin.castAdd (s + 1) (Fin.rev i))) =
        x (Fin.castAdd s (Fin.rev i.succ))
      exact congrArg x (by ext; simp [Fin.val_rev])
    have hh_arg : rightPartCLM r (s + 1) x' 0 = leftRevCLM (r + 1) s x 0 := by
      change x (Fin.cast hlen (Fin.natAdd r 0)) = x (Fin.castAdd s (Fin.rev (0 : Fin (r + 1))))
      exact congrArg x (by ext; simp)
    have hG_arg : Fin.tail (rightPartCLM r (s + 1) x') = rightPartCLM (r + 1) s x := by
      funext j
      change x (Fin.cast hlen (Fin.natAdd r j.succ)) = x (Fin.natAdd (r + 1) j)
      exact congrArg x (by ext; simp; omega)
    rw [hF_arg, hh_arg, hG_arg]
    ring

end SchwartzConsAndDensity

/-!
## Section 3 (`RW3`): Well-Defined Borchers Stress-Energy Map `stressBorchersOp` and
`stressMatrixElem`

Distinct linear combinations of multi-channel Schwartz test functions can represent the same state
in `jw1.H_full`. Using `mixedState_cons_adjoint` and `inner_self_eq_zero`, we prove that whenever
`∑_j c_j • jw1.mixedState (s_j) (βs_j) (G_j) = 0` in `jw1.H_full`, prepending the stress channel
`jw1.embedTag (.stress2pp μ ν)` with `schwartzCons h (G_j)` still sums to `0`. This yields the
well-defined linear map `stressBorchersOp` on `D_borchers jw1`, continuous in `h`, and the global
matrix-element tempered distribution `stressMatrixElem` across all `φ, ψ : jw1.H_full`.
-/

section BorchersStressMatrixElem

/-- Formal generator tuple `(s, βs, G_fn)` for `D_borchers jw1`. -/
abbrev BorchersMixWord
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core) :=
  Σ s : ℕ, (Fin s → jw1.ChannelIdx) × SchwartzMap (SpacetimeN s) ℂ

/-- State evaluation of a formal multi-channel Borchers tuple inside `jw1.H_full`. -/
def evalBorchersMixWord
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (w : BorchersMixWord jw1) : jw1.H_full :=
  jw1.mixedState w.1 w.2.1 w.2.2

/-- **Well-Definedness of Channel Insertion on `D_borchers` (`channelBorchersOp_wellDefined`):**
    If `∑ j ∈ J, c_j • jw1.mixedState (s_j) (βs_j) (G_j) = 0` in `jw1.H_full`, then for every
    channel `γ : jw1.ChannelIdx` and every `h : SchwartzMap Spacetime4 ℂ`,
    `∑ j ∈ J, c_j • jw1.mixedState (s_j + 1) (Fin.cons γ (βs_j)) (schwartzCons h (G_j)) = 0`. -/
theorem channelBorchersOp_wellDefined
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (γ : jw1.ChannelIdx) (h : SchwartzMap Spacetime4 ℂ)
    {ι : Type*} (J : Finset ι) (c : ι → ℂ)
    (s : ι → ℕ) (βs : ∀ j : ι, Fin (s j) → jw1.ChannelIdx)
    (G_fn : ∀ j : ι, SchwartzMap (SpacetimeN (s j)) ℂ)
    (hzero : ∑ j ∈ J, c j • jw1.mixedState (s j) (βs j) (G_fn j) = 0) :
    ∑ j ∈ J, c j •
      jw1.mixedState (s j + 1) (Fin.cons γ (βs j)) (schwartzCons h (G_fn j)) = 0 := by
  set v : jw1.H_full := ∑ j ∈ J, c j •
    jw1.mixedState (s j + 1) (Fin.cons γ (βs j)) (schwartzCons h (G_fn j))
  have hleft : ∀ (r : ℕ) (αs : Fin r → jw1.ChannelIdx) (F : SchwartzMap (SpacetimeN r) ℂ),
      ⟪jw1.mixedState r αs F, v⟫_ℂ = 0 := by
    intro r αs F
    dsimp only [v]
    rw [inner_sum]
    have hterm : ∀ j ∈ J,
        ⟪jw1.mixedState r αs F,
          c j • jw1.mixedState (s j + 1) (Fin.cons γ (βs j)) (schwartzCons h (G_fn j))⟫_ℂ =
        ⟪jw1.mixedState (r + 1) (Fin.cons γ αs) (schwartzCons (schwartzConj4 h) F),
          c j • jw1.mixedState (s j) (βs j) (G_fn j)⟫_ℂ := fun j _ ↦ by
      rw [inner_smul_right, inner_smul_right]
      congr 1
      exact mixedState_cons_adjoint jw1 γ h αs (βs j) F (G_fn j)
    rw [Finset.sum_congr rfl hterm, ← inner_sum, hzero, inner_zero_right]
  have hself0 : ⟪v, v⟫_ℂ = 0 := by
    conv_lhs => dsimp only [v]
    rw [sum_inner]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [inner_smul_left, hleft (s j + 1) (Fin.cons γ (βs j)) (schwartzCons h (G_fn j)), mul_zero]
  exact inner_self_eq_zero.mp hself0

/-- **Well-Definedness of Stress-Energy Insertion on `D_borchers`
    (`stressBorchersOp_wellDefined`):**
    Whenever `∑ j ∈ J, c_j • jw1.mixedState (s_j) (βs_j) (G_j) = 0` in `jw1.H_full`, prepending
    `jw1.embedTag (.stress2pp μ ν)` and `schwartzCons h` preserves `= 0` for all `μ, ν : Fin 4`
    and `h : SchwartzMap Spacetime4 ℂ`. -/
theorem stressBorchersOp_wellDefined
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (μ ν : Fin 4) (h : SchwartzMap Spacetime4 ℂ)
    {ι : Type*} (J : Finset ι) (c : ι → ℂ)
    (s : ι → ℕ) (βs : ∀ j : ι, Fin (s j) → jw1.ChannelIdx)
    (G_fn : ∀ j : ι, SchwartzMap (SpacetimeN (s j)) ℂ)
    (hzero : ∑ j ∈ J, c j • jw1.mixedState (s j) (βs j) (G_fn j) = 0) :
    ∑ j ∈ J, c j •
      jw1.mixedState (s j + 1) (Fin.cons (jw1.embedTag (.stress2pp μ ν)) (βs j))
        (schwartzCons h (G_fn j)) = 0 :=
  channelBorchersOp_wellDefined jw1 (jw1.embedTag (.stress2pp μ ν)) h J c s βs G_fn hzero

private def borchersMixSpanMap
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core) :
    (BorchersMixWord jw1 →₀ ℂ) →ₗ[ℂ] jw1.H_full :=
  Finsupp.linearCombination ℂ (evalBorchersMixWord jw1)

private lemma borchersMixSpanMap_range
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core) :
    LinearMap.range (borchersMixSpanMap jw1) = D_borchers jw1 := by
  unfold borchersMixSpanMap D_borchers
  rw [Finsupp.range_linearCombination]
  congr 1
  ext ψ
  simp only [Set.mem_iUnion, Set.mem_range, evalBorchersMixWord, Sigma.exists, Prod.exists, eq_comm]

private lemma mem_borchersMixSpanMap_range
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (ψ : D_borchers jw1) :
    ψ.1 ∈ LinearMap.range (borchersMixSpanMap jw1) := by
  rw [borchersMixSpanMap_range]
  exact ψ.2

private def borchersMixRep
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (ψ : D_borchers jw1) : BorchersMixWord jw1 →₀ ℂ :=
  Classical.choose (mem_borchersMixSpanMap_range jw1 ψ)

private lemma borchersMixRep_spec
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (ψ : D_borchers jw1) :
    borchersMixSpanMap jw1 (borchersMixRep jw1 ψ) = ψ.1 :=
  Classical.choose_spec (mem_borchersMixSpanMap_range jw1 ψ)

/-- Clean submodule induction directly on `D_borchers jw1` subtypes without unfolding
    `D_borchers`. -/
lemma D_borchers_induction
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    {P : D_borchers jw1 → Prop}
    (hgen : ∀ (s : ℕ) (βs : Fin s → jw1.ChannelIdx) (G_fn : SchwartzMap (SpacetimeN s) ℂ),
      P ⟨jw1.mixedState s βs G_fn, mixedState_mem_D_borchers jw1 s βs G_fn⟩)
    (hzero : P 0)
    (hadd : ∀ x y : D_borchers jw1, P x → P y → P (x + y))
    (hsmul : ∀ (c : ℂ) (x : D_borchers jw1), P x → P (c • x))
    (ψ : D_borchers jw1) : P ψ := by
  let α := borchersMixRep jw1 ψ
  have hsum_P : ∀ S : Finset (BorchersMixWord jw1),
      P (∑ w ∈ S, α w •
        ⟨jw1.mixedState w.1 w.2.1 w.2.2, mixedState_mem_D_borchers jw1 w.1 w.2.1 w.2.2⟩) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simpa using hzero
    | @insert w S hw ih =>
      rw [Finset.sum_insert hw]
      exact hadd _ _ (hsmul (α w) _ (hgen w.1 w.2.1 w.2.2)) ih
  have hψ_eq : ψ = ∑ w ∈ α.support, α w •
      ⟨jw1.mixedState w.1 w.2.1 w.2.2, mixedState_mem_D_borchers jw1 w.1 w.2.1 w.2.2⟩ := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    have hspec := (borchersMixRep_spec jw1 ψ).symm
    dsimp only [α]
    rw [hspec]
    simp [borchersMixSpanMap, evalBorchersMixWord, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hψ_eq]
  exact hsum_P α.support

private def stressLiftLM
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (μ ν : Fin 4) (h : SchwartzMap Spacetime4 ℂ) :
    (BorchersMixWord jw1 →₀ ℂ) →ₗ[ℂ] jw1.H_full :=
  Finsupp.linearCombination ℂ fun w : BorchersMixWord jw1 ↦
    jw1.mixedState (w.1 + 1) (Fin.cons (jw1.embedTag (.stress2pp μ ν)) w.2.1)
      (schwartzCons h w.2.2)

private lemma stressLiftLM_eq_of_spanMap_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (μ ν : Fin 4) (h : SchwartzMap Spacetime4 ℂ)
    {α β : BorchersMixWord jw1 →₀ ℂ}
    (heq : borchersMixSpanMap jw1 α = borchersMixSpanMap jw1 β) :
    stressLiftLM jw1 μ ν h α = stressLiftLM jw1 μ ν h β := by
  have hker : borchersMixSpanMap jw1 (α - β) = 0 := by rw [map_sub, heq, sub_self]
  have h0 : stressLiftLM jw1 μ ν h (α - β) = 0 := by
    have hval : stressLiftLM jw1 μ ν h (α - β) =
        ∑ w ∈ (α - β).support, (α - β) w •
          jw1.mixedState (w.1 + 1) (Fin.cons (jw1.embedTag (.stress2pp μ ν)) w.2.1)
            (schwartzCons h w.2.2) := by
      simp [stressLiftLM, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [hval]
    refine stressBorchersOp_wellDefined jw1 μ ν h (α - β).support (fun w ↦ (α - β) w)
      (fun w ↦ w.1) (fun w ↦ w.2.1) (fun w ↦ w.2.2) ?_
    simpa [borchersMixSpanMap, evalBorchersMixWord, Finsupp.linearCombination_apply,
      Finsupp.sum] using hker
  exact sub_eq_zero.mp (by rwa [← map_sub])

/-- **Smeared Borchers Stress-Energy Linear Map (`stressBorchersOp`):**
    The well-defined `ℂ`-linear map `D_borchers jw1 →ₗ[ℂ] jw1.H_full` sending every multi-channel
    generator `jw1.mixedState s βs G_fn` to
    `jw1.mixedState (s + 1) (Fin.cons (jw1.embedTag (.stress2pp μ ν)) βs) (schwartzCons h G_fn)`. -/
def stressBorchersOp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (μ ν : Fin 4) (h : SchwartzMap Spacetime4 ℂ) :
    D_borchers jw1 →ₗ[ℂ] jw1.H_full where
  toFun ψ := stressLiftLM jw1 μ ν h (borchersMixRep jw1 ψ)
  map_add' ψ₁ ψ₂ := by
    have h1 := stressLiftLM_eq_of_spanMap_eq jw1 μ ν h
      (α := borchersMixRep jw1 (ψ₁ + ψ₂))
      (β := borchersMixRep jw1 ψ₁ + borchersMixRep jw1 ψ₂)
      (by rw [borchersMixRep_spec, map_add, borchersMixRep_spec, borchersMixRep_spec]; rfl)
    rw [h1, map_add]
  map_smul' c ψ := by
    have h1 := stressLiftLM_eq_of_spanMap_eq jw1 μ ν h
      (α := borchersMixRep jw1 (c • ψ))
      (β := c • borchersMixRep jw1 ψ)
      (by rw [borchersMixRep_spec, map_smul, borchersMixRep_spec]; rfl)
    rw [h1, map_smul]
    rfl

theorem stressBorchersOp_apply_mixedState
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (μ ν : Fin 4) (h : SchwartzMap Spacetime4 ℂ)
    (s : ℕ) (βs : Fin s → jw1.ChannelIdx) (G_fn : SchwartzMap (SpacetimeN s) ℂ) :
    stressBorchersOp jw1 μ ν h ⟨jw1.mixedState s βs G_fn, mixedState_mem_D_borchers jw1 s βs G_fn⟩ =
      jw1.mixedState (s + 1) (Fin.cons (jw1.embedTag (.stress2pp μ ν)) βs)
        (schwartzCons h G_fn) := by
  let w : BorchersMixWord jw1 := ⟨s, βs, G_fn⟩
  let α₀ : BorchersMixWord jw1 →₀ ℂ := Finsupp.single w 1
  have h1 := stressLiftLM_eq_of_spanMap_eq jw1 μ ν h
    (α := borchersMixRep jw1 ⟨jw1.mixedState s βs G_fn, mixedState_mem_D_borchers jw1 s βs G_fn⟩)
    (β := α₀)
    (by
      rw [borchersMixRep_spec]
      simp [borchersMixSpanMap, α₀, evalBorchersMixWord, w])
  change stressLiftLM jw1 μ ν h _ = _
  rw [h1]
  simp [stressLiftLM, α₀, w]

lemma stressBorchersOp_mem_D_borchers
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (μ ν : Fin 4) (h : SchwartzMap Spacetime4 ℂ) (ψ : D_borchers jw1) :
    stressBorchersOp jw1 μ ν h ψ ∈ D_borchers jw1 := by
  refine D_borchers_induction jw1
    (P := fun ψ' ↦ stressBorchersOp jw1 μ ν h ψ' ∈ D_borchers jw1)
    (fun s βs G_fn ↦ by
      rw [stressBorchersOp_apply_mixedState]
      exact mixedState_mem_D_borchers jw1 (s + 1) _ _)
    (by rw [map_zero]; exact (D_borchers jw1).zero_mem)
    (fun x y ihx ihy ↦ by rw [map_add]; exact (D_borchers jw1).add_mem ihx ihy)
    (fun c x ihx ↦ by rw [map_smul]; exact (D_borchers jw1).smul_mem c ihx) ψ

/-- Action of `stressBorchersOp` on `jw1.Ω_full` reproduces `jw1.channelState (jw1.embedTag
    (.stress2pp μ ν)) h`. -/
theorem stressBorchersOp_vacuum
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (μ ν : Fin 4) (h : SchwartzMap Spacetime4 ℂ) :
    stressBorchersOp jw1 μ ν h ⟨jw1.Ω_full, vacuum_mem_D_borchers jw1⟩ =
      jw1.channelState (jw1.embedTag (.stress2pp μ ν)) h := by
  have h0 : jw1.mixedState 0 Fin.elim0 vacTest0 = jw1.Ω_full := by
    simpa [vacTest0_apply] using jw1.hMixedState_zero Fin.elim0 vacTest0
  have hsub : (⟨jw1.Ω_full, vacuum_mem_D_borchers jw1⟩ : D_borchers jw1) =
      ⟨jw1.mixedState 0 Fin.elim0 vacTest0, mixedState_mem_D_borchers jw1 0 Fin.elim0 vacTest0⟩ :=
    Subtype.ext h0.symm
  rw [hsub, stressBorchersOp_apply_mixedState]
  have hchan : Fin.cons (jw1.embedTag (.stress2pp μ ν)) Fin.elim0 =
      ![jw1.embedTag (.stress2pp μ ν)] := by
    ext i; fin_cases i; rfl
  rw [hchan]
  exact mixedState_one_eq_channelState jw1 (jw1.embedTag (.stress2pp μ ν)) h

/-- Formal Hermiticity of `stressBorchersOp` across the entire dense domain `D_borchers jw1`. -/
theorem stressBorchersOp_adjoint
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (μ ν : Fin 4) (h : SchwartzMap Spacetime4 ℂ)
    (φ ψ : D_borchers jw1) :
    ⟪φ.1, stressBorchersOp jw1 μ ν h ψ⟫_ℂ =
      ⟪stressBorchersOp jw1 μ ν (schwartzConj4 h) φ, ψ.1⟫_ℂ := by
  refine D_borchers_induction jw1
    (P := fun φ' ↦ ⟪φ'.1, stressBorchersOp jw1 μ ν h ψ⟫_ℂ =
      ⟪stressBorchersOp jw1 μ ν (schwartzConj4 h) φ', ψ.1⟫_ℂ)
    (fun r αs F ↦ ?_)
    (by simp)
    (fun x y ihx ihy ↦ by simp only [Submodule.coe_add, map_add, inner_add_left, ihx, ihy])
    (fun c x ihx ↦ by simp only [SetLike.val_smul, map_smul, inner_smul_left, ihx]) φ
  refine D_borchers_induction jw1
    (P := fun ψ' ↦ ⟪jw1.mixedState r αs F, stressBorchersOp jw1 μ ν h ψ'⟫_ℂ =
      ⟪stressBorchersOp jw1 μ ν (schwartzConj4 h)
        ⟨jw1.mixedState r αs F, mixedState_mem_D_borchers jw1 r αs F⟩, ψ'.1⟫_ℂ)
    (fun s βs G_fn ↦ by
      rw [stressBorchersOp_apply_mixedState, stressBorchersOp_apply_mixedState]
      exact mixedState_cons_adjoint jw1 (jw1.embedTag (.stress2pp μ ν)) h αs βs F G_fn)
    (by simp)
    (fun x y ihx ihy ↦ by simp only [Submodule.coe_add, map_add, inner_add_right, ihx, ihy])
    (fun c x ihx ↦ by simp only [SetLike.val_smul, map_smul, inner_smul_right, ihx]) ψ

lemma stressBorchersOp_add_h
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (μ ν : Fin 4) (h₁ h₂ : SchwartzMap Spacetime4 ℂ) (ψ : D_borchers jw1) :
    stressBorchersOp jw1 μ ν (h₁ + h₂) ψ =
      stressBorchersOp jw1 μ ν h₁ ψ + stressBorchersOp jw1 μ ν h₂ ψ := by
  refine D_borchers_induction jw1
    (P := fun ψ' ↦ stressBorchersOp jw1 μ ν (h₁ + h₂) ψ' =
      stressBorchersOp jw1 μ ν h₁ ψ' + stressBorchersOp jw1 μ ν h₂ ψ')
    (fun s βs G_fn ↦ by
      simp only [stressBorchersOp_apply_mixedState, schwartzCons_add_left, map_add])
    (by simp)
    (fun x y ihx ihy ↦ by rw [map_add, map_add, map_add, ihx, ihy]; abel)
    (fun c x ihx ↦ by rw [map_smul, map_smul, map_smul, ihx, smul_add]) ψ

lemma stressBorchersOp_smul_h
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (μ ν : Fin 4) (c : ℂ) (h : SchwartzMap Spacetime4 ℂ) (ψ : D_borchers jw1) :
    stressBorchersOp jw1 μ ν (c • h) ψ = c • stressBorchersOp jw1 μ ν h ψ := by
  refine D_borchers_induction jw1
    (P := fun ψ' ↦ stressBorchersOp jw1 μ ν (c • h) ψ' = c • stressBorchersOp jw1 μ ν h ψ')
    (fun s βs G_fn ↦ by
      simp only [stressBorchersOp_apply_mixedState, schwartzCons_smul_left, map_smul])
    (by simp)
    (fun x y ihx ihy ↦ by rw [map_add, map_add, ihx, ihy, smul_add])
    (fun d x ihx ↦ by rw [map_smul, map_smul, ihx, smul_comm]) ψ

/-- **Schwartz Continuity of `stressBorchersOp` in the Smearing Function `h`
    (`continuous_stressBorchersOp_h`):**
    For every `ψ : D_borchers jw1` and `μ, ν : Fin 4`, `h ↦ stressBorchersOp jw1 μ ν h ψ` is
    continuous from `SchwartzMap Spacetime4 ℂ` to `jw1.H_full`. -/
theorem continuous_stressBorchersOp_h
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (μ ν : Fin 4) (ψ : D_borchers jw1) :
    Continuous (fun h : SchwartzMap Spacetime4 ℂ ↦ stressBorchersOp jw1 μ ν h ψ) := by
  refine D_borchers_induction jw1
    (P := fun ψ' ↦ Continuous (fun h : SchwartzMap Spacetime4 ℂ ↦ stressBorchersOp jw1 μ ν h ψ'))
    (fun s βs G_fn ↦ by
      have hfn : (fun h : SchwartzMap Spacetime4 ℂ ↦
            stressBorchersOp jw1 μ ν h ⟨jw1.mixedState s βs G_fn,
                mixedState_mem_D_borchers jw1 s βs G_fn⟩) =
          (jw1.mixedState (s + 1) (Fin.cons (jw1.embedTag (.stress2pp μ ν)) βs)).comp
            (schwartzConsLeftCLM G_fn) := by
        funext h
        rw [stressBorchersOp_apply_mixedState]
        rfl
      rw [hfn]
      exact ((jw1.mixedState (s + 1) (Fin.cons (jw1.embedTag (.stress2pp μ ν)) βs)).comp
        (schwartzConsLeftCLM G_fn)).continuous)
    (by simpa only [map_zero] using (continuous_const : Continuous fun _ : SchwartzMap Spacetime4 ℂ
        ↦ (0 : jw1.H_full)))
    (fun x y ihx ihy ↦ by
      have hadd : (fun h : SchwartzMap Spacetime4 ℂ ↦ stressBorchersOp jw1 μ ν h (x + y)) =
          fun h ↦ stressBorchersOp jw1 μ ν h x + stressBorchersOp jw1 μ ν h y :=
        funext fun h ↦ map_add _ _ _
      rw [hadd]; exact ihx.add ihy)
    (fun c x ihx ↦ by
      have hsm : (fun h : SchwartzMap Spacetime4 ℂ ↦ stressBorchersOp jw1 μ ν h (c • x)) =
          fun h ↦ c • stressBorchersOp jw1 μ ν h x :=
        funext fun h ↦ map_smul _ _ _
      rw [hsm]; exact continuous_const.smul ihx) ψ

/-- Bundled continuous `ℂ`-linear map `h ↦ stressBorchersOp jw1 μ ν h ψ` for fixed `ψ : D_borchers
    jw1`. -/
def stressBorchersCLM
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (μ ν : Fin 4) (ψ : D_borchers jw1) :
    SchwartzMap Spacetime4 ℂ →L[ℂ] jw1.H_full where
  toFun h := stressBorchersOp jw1 μ ν h ψ
  map_add' h₁ h₂ := stressBorchersOp_add_h jw1 μ ν h₁ h₂ ψ
  map_smul' c h := stressBorchersOp_smul_h jw1 μ ν c h ψ
  cont := continuous_stressBorchersOp_h jw1 μ ν ψ

private lemma schwartzConj4_add (h₁ h₂ : SchwartzMap Spacetime4 ℂ) :
    schwartzConj4 (h₁ + h₂) = schwartzConj4 h₁ + schwartzConj4 h₂ := by
  ext v; simp [schwartzConj4_apply]

private lemma schwartzConj4_smul (c : ℂ) (h : SchwartzMap Spacetime4 ℂ) :
    schwartzConj4 (c • h) = star c • schwartzConj4 h := by
  ext v; simp [schwartzConj4_apply]

private lemma continuous_schwartzConj4 :
    Continuous (schwartzConj4 : SchwartzMap Spacetime4 ℂ → SchwartzMap Spacetime4 ℂ) :=
  (SchwartzMap.postcompCLM (𝕜 := ℝ) (starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap).continuous

/-- Left-domain continuous linear functional `h ↦ ⟪stressBorchersOp jw1 μ ν (schwartzConj4 h) φ,
    ψ⟫_ℂ`
    for `φ : D_borchers jw1` and arbitrary `ψ : jw1.H_full`. -/
private def stressLeftMatrixElemCLM
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (φ : D_borchers jw1) (ψ : jw1.H_full) (μ ν : Fin 4) :
    SchwartzMap Spacetime4 ℂ →L[ℂ] ℂ where
  toFun h := ⟪stressBorchersOp jw1 μ ν (schwartzConj4 h) φ, ψ⟫_ℂ
  map_add' h₁ h₂ := by
    rw [schwartzConj4_add, stressBorchersOp_add_h, inner_add_left]
  map_smul' c h := by
    rw [schwartzConj4_smul, stressBorchersOp_smul_h, inner_smul_left]
    simp
  cont := ((continuous_stressBorchersOp_h jw1 μ ν φ).comp continuous_schwartzConj4).inner
    continuous_const

/-- **Global Stress-Energy Matrix-Element Tempered Distribution (`stressMatrixElem`, `JW-3`):**
    - `h ↦ ⟪φ, stressBorchersOp jw1 μ ν h ⟨ψ, hψ⟩⟫_ℂ` when `ψ ∈ D_borchers jw1`;
    - `h ↦ ⟪stressBorchersOp jw1 μ ν (schwartzConj4 h) ⟨φ, hφ⟩, ψ⟫_ℂ` when `ψ ∉ D_borchers jw1`
      and `φ ∈ D_borchers jw1`;
    - `0` when neither `φ` nor `ψ` lies in `D_borchers jw1`. -/
def stressMatrixElem
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (φ ψ : jw1.H_full) (μ ν : Fin 4) :
    TemperedDistribution Spacetime4 ℂ :=
  open Classical in
  if hψ : ψ ∈ D_borchers jw1 then
    ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _
      ((innerSL ℂ φ).comp (stressBorchersCLM jw1 μ ν ⟨ψ, hψ⟩))
  else if hφ : φ ∈ D_borchers jw1 then
    ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _
      (stressLeftMatrixElemCLM jw1 ⟨φ, hφ⟩ ψ μ ν)
  else
    0

theorem stressMatrixElem_of_right_mem
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (φ : jw1.H_full) {ψ : jw1.H_full} (hψ : ψ ∈ D_borchers jw1)
    (μ ν : Fin 4) (h : SchwartzMap Spacetime4 ℂ) :
    stressMatrixElem jw1 φ ψ μ ν h = ⟪φ, stressBorchersOp jw1 μ ν h ⟨ψ, hψ⟩⟫_ℂ := by
  classical
  have hd : stressMatrixElem jw1 φ ψ μ ν =
      ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _
        ((innerSL ℂ φ).comp (stressBorchersCLM jw1 μ ν ⟨ψ, hψ⟩)) := by
    unfold stressMatrixElem
    exact dite_eq_left_of_eq_true (eq_true hψ)
  rw [hd]
  rfl

/-- Overlap consistency: whenever `φ ∈ D_borchers jw1`, `stressMatrixElem jw1 φ ψ μ ν h` equals
    `⟪stressBorchersOp jw1 μ ν (schwartzConj4 h) ⟨φ, hφ⟩, ψ⟫_ℂ` for **all** `ψ : jw1.H_full`
    (whether `ψ ∈ D_borchers jw1` or `ψ ∉ D_borchers jw1`). -/
theorem stressMatrixElem_of_left_mem
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    {φ : jw1.H_full} (hφ : φ ∈ D_borchers jw1) (ψ : jw1.H_full)
    (μ ν : Fin 4) (h : SchwartzMap Spacetime4 ℂ) :
    stressMatrixElem jw1 φ ψ μ ν h =
      ⟪stressBorchersOp jw1 μ ν (schwartzConj4 h) ⟨φ, hφ⟩, ψ⟫_ℂ := by
  classical
  by_cases hψ : ψ ∈ D_borchers jw1
  · rw [stressMatrixElem_of_right_mem jw1 φ hψ μ ν h]
    exact stressBorchersOp_adjoint jw1 μ ν h ⟨φ, hφ⟩ ⟨ψ, hψ⟩
  · have hd : stressMatrixElem jw1 φ ψ μ ν =
        ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _
          (stressLeftMatrixElemCLM jw1 ⟨φ, hφ⟩ ψ μ ν) := by
      unfold stressMatrixElem
      rw [dite_eq_right_of_eq_false (eq_false hψ), dite_eq_left_of_eq_true (eq_true hφ)]
    rw [hd]
    rfl

private lemma stressMatrixElem_of_neither_mem
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    {φ ψ : jw1.H_full} (hφ : φ ∉ D_borchers jw1) (hψ : ψ ∉ D_borchers jw1)
    (μ ν : Fin 4) (h : SchwartzMap Spacetime4 ℂ) :
    stressMatrixElem jw1 φ ψ μ ν h = 0 := by
  classical
  have hd : stressMatrixElem jw1 φ ψ μ ν = 0 := by
    unfold stressMatrixElem
    rw [dite_eq_right_of_eq_false (eq_false hψ), dite_eq_right_of_eq_false (eq_false hφ)]
  rw [hd]
  rfl

/-- **Vacuum Matrix Element Identity (`stressMatrixElem_vacuum_state`, `hStress_vacuum_state`):**
    Holds for **every** vector `φ : jw1.H_full` inside or outside `D_borchers jw1`. -/
theorem stressMatrixElem_vacuum_state
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (φ : jw1.H_full) (μ ν : Fin 4) (f : SchwartzMap Spacetime4 ℂ) :
    stressMatrixElem jw1 φ jw1.Ω_full μ ν f =
      ⟪φ, jw1.channelState (jw1.embedTag (.stress2pp μ ν)) f⟫_ℂ := by
  rw [stressMatrixElem_of_right_mem jw1 φ (vacuum_mem_D_borchers jw1) μ ν f,
    stressBorchersOp_vacuum]

/-- General Schwartz Borchers matrix-element identity for `stressMatrixElem` across arbitrary
    `F : 𝓢((ℝ⁴)^r, ℂ)`, `h : 𝓢(ℝ⁴, ℂ)`, and `G_fn : 𝓢((ℝ⁴)^s, ℂ)`. -/
theorem stressMatrixElem_borchers_general
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (r s : ℕ) (αs : Fin r → jw1.ChannelIdx) (βs : Fin s → jw1.ChannelIdx)
    (F : SchwartzMap (SpacetimeN r) ℂ) (h : SchwartzMap Spacetime4 ℂ)
    (G_fn : SchwartzMap (SpacetimeN s) ℂ) (μ ν : Fin 4) :
    stressMatrixElem jw1 (jw1.mixedState r αs F) (jw1.mixedState s βs G_fn) μ ν h =
      jw1.wightman_mixed (r + (s + 1))
        (Fin.append (fun k : Fin r ↦ αs (Fin.rev k))
          (Fin.cons (jw1.embedTag (.stress2pp μ ν)) βs))
        (schwartzStarRevProd r (s + 1) F (schwartzCons h G_fn)) := by
  rw [stressMatrixElem_of_right_mem jw1 _ (mixedState_mem_D_borchers jw1 s βs G_fn) μ ν h,
    stressBorchersOp_apply_mixedState, mixedState_inner_general]

/-- **Compact-Product Borchers Matrix-Element Law (`stressMatrixElem_borchers_prod`,
    `hStress_borchers_matrix_elem`):**
    Matches the exact `hStress_borchers_matrix_elem` specification of
    `ConservedContinuumStressTensorClause4D`. -/
theorem stressMatrixElem_borchers_prod
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (r s : ℕ) (αs : Fin r → jw1.ChannelIdx) (βs : Fin s → jw1.ChannelIdx)
    (R : ℝ) (hR : 0 < R)
    (f : Fin r → SchwartzMap Spacetime4 ℂ)
    (h : SchwartzMap Spacetime4 ℂ)
    (g : Fin s → SchwartzMap Spacetime4 ℂ)
    (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hh : ∀ v : Spacetime4, h v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (μ ν : Fin 4) :
    stressMatrixElem jw1
      (jw1.mixedState r αs (schwartzProdOfCpt r R f hR hf))
      (jw1.mixedState s βs (schwartzProdOfCpt s R g hR hg))
      μ ν h =
    jw1.wightman_mixed (r + (s + 1))
      (Fin.append (fun k : Fin r ↦ αs (Fin.rev k))
        (Fin.cons (jw1.embedTag (.stress2pp μ ν)) βs))
      (schwartzProdOfCpt (r + (s + 1)) R (starRevAppend f (Fin.cons h g)) hR
        (starRevAppend_bdd hf (fun k ↦ by
          refine Fin.cases ?_ ?_ k
          · simpa using hh
          · intro j; simpa using hg j))) := by
  rw [stressMatrixElem_borchers_general, schwartzCons_prodOfCpt R hR h g hh hg,
    schwartzStarRevProd_prodOfCpt]

end BorchersStressMatrixElem

/-!
## Section 4 (`RW4`): Stress Symmetry, Divergence Conservation, Translation Derivative, and
Momentum Generator

We establish:
1. Finite-lattice and continuum Euclidean stress symmetry (`jw1_phi_chan_stress_symm`,
   `jw1_schwinger_mixed_stress_symm`) together with Borchers and matrix-element symmetry;
2. The Fréchet-space difference-quotient derivative theorem `tendsto_schwartzCompSubConst_slope`
   and `hasDerivAt_clm_compSubConst`, giving `hStress_conserved_state` and `hStress_conserved_elem`
   across all `φ, ψ : jw1.H_full`;
3. Concrete unit-integral temporal bump `canonicalTimeCutoff` and spatial plateau sequence
   `canonicalSpatialCutoffSeq`;
4. The well-defined Borchers four-momentum generator `P_borchers`, strong differentiability
   `HasDerivAt (fun t ↦ jw1.U_full ⟨t • basisVec4 ν, 1⟩ ψ) (Complex.I • P_borchers jw1 ν ⟨ψ, hψ⟩)
   0`,
   reduction of `hPoincare_momentum_gen` to cutoff convergence, and
   `buildConservedContinuumStressTensor4D`.
-/

section StressSymmetryConservationAndMomentum

/-- Exact lattice expectation symmetry `⟨T_{μν}(x) O⟩ = ⟨T_{νμ}(x) O⟩` on any 4D torus `N`. -/
theorem ymExpect4D_plaqStress_symm
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (β : ℝ) (N : Fin 4 → ℕ) [∀ κ, NeZero (N κ)]
    (μ ν : Fin 4) (x : Site4D N) (O : (Link4D N → G) → ℝ) :
    ymExpect4D G C.wilsonPlaq β N (fun U ↦ plaqStressTensorFieldCov C.wilsonPlaq μ ν x U * O U) =
      ymExpect4D G C.wilsonPlaq β N
        (fun U ↦ plaqStressTensorFieldCov C.wilsonPlaq ν μ x U * O U) := by
  congr 1
  funext U
  rw [plaqStressTensorFieldCov_symm C.wilsonPlaq C.wilsonPlaq_conj C.wilsonPlaq_inv μ ν x U]

/-- **Lattice Renormalized Stress Channel Symmetry (`jw1_phi_chan_stress_symm`):**
    `jw1.φ_chan (jw1.embedTag (.stress2pp μ ν)) = jw1.φ_chan (jw1.embedTag (.stress2pp ν μ))`
    at every grid step `m`, proved directly from `jw1.hPin_stress2pp` and
    `plaqStressTensorFieldCov_symm`. -/
theorem jw1_phi_chan_stress_symm
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (μ ν : Fin 4) :
    jw1.φ_chan (jw1.embedTag (.stress2pp μ ν)) =
      jw1.φ_chan (jw1.embedTag (.stress2pp ν μ)) := by
  funext m x U
  rw [jw1.hPin_stress2pp μ ν m x U, jw1.hPin_stress2pp ν μ m x U,
    plaqStressTensorFieldCov_symm L.carrier.wilsonPlaq L.carrier.wilsonPlaq_conj
      L.carrier.wilsonPlaq_inv μ ν x U]
  by_cases h : μ = ν
  · subst h; rfl
  · have h' : ν ≠ μ := Ne.symm h
    simp [h, h']

/-- **Continuum Mixed Euclidean Schwinger Stress Symmetry (`jw1_schwinger_mixed_stress_symm`):**
    Swapping `.stress2pp μ ν` with `.stress2pp ν μ` at any slot `i₀ : Fin n` leaves
    `jw1.schwinger_mixed n` unchanged, proved directly from `jw1_phi_chan_stress_symm` and
    `jw1.hLattice_origin_mixed`. -/
theorem jw1_schwinger_mixed_stress_symm
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (n : ℕ) (αs : Fin n → jw1.ChannelIdx) (i₀ : Fin n) (μ ν : Fin 4) :
    jw1.schwinger_mixed n (Function.update αs i₀ (jw1.embedTag (.stress2pp μ ν))) =
      jw1.schwinger_mixed n (Function.update αs i₀ (jw1.embedTag (.stress2pp ν μ))) := by
  ext F
  have hphi_eq : ∀ m : ℕ,
      (fun i : Fin n ↦ jw1.φ_chan (Function.update αs i₀ (jw1.embedTag (.stress2pp μ ν)) i) m) =
      (fun i : Fin n ↦ jw1.φ_chan (Function.update αs i₀ (jw1.embedTag (.stress2pp ν μ)) i) m) := by
    intro m
    funext i
    by_cases hi : i = i₀
    · subst hi
      simp only [Function.update_self]
      exact congrFun (jw1_phi_chan_stress_symm jw1 μ ν) m
    · simp [hi]
  have ht1 := jw1.hLattice_origin_mixed n
    (Function.update αs i₀ (jw1.embedTag (.stress2pp μ ν))) F
  have ht2 := jw1.hLattice_origin_mixed n
    (Function.update αs i₀ (jw1.embedTag (.stress2pp ν μ))) F
  have hlat_eq : (fun m : ℕ ↦
      have : NeZero (core.N_lat m) := ⟨(core.hN_pos m).ne'⟩
      latticeMixedSchwinger L.carrier.wilsonPlaq (core.β_lat m)
        (cube4 (core.N_lat m)) (core.a_lat m) n
        (fun i ↦ jw1.φ_chan (Function.update αs i₀ (jw1.embedTag (.stress2pp μ ν)) i) m) F.1) =
      (fun m : ℕ ↦
      have : NeZero (core.N_lat m) := ⟨(core.hN_pos m).ne'⟩
      latticeMixedSchwinger L.carrier.wilsonPlaq (core.β_lat m)
        (cube4 (core.N_lat m)) (core.a_lat m) n
        (fun i ↦ jw1.φ_chan (Function.update αs i₀ (jw1.embedTag (.stress2pp ν μ)) i) m) F.1) := by
    funext m
    rw [hphi_eq m]
  rw [hlat_eq] at ht1
  exact tendsto_nhds_unique ht1 ht2

/-- Symmetry of `stressBorchersOp` in `(μ, ν)` from `jw1.wightman_mixed` stress-slot symmetry. -/
theorem stressBorchersOp_symm_of_wightman
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (hW_symm : ∀ (n : ℕ) (ξ : Fin n → jw1.ChannelIdx) (i₀ : Fin n) (a b : Fin 4),
      jw1.wightman_mixed n (Function.update ξ i₀ (jw1.embedTag (.stress2pp a b))) =
        jw1.wightman_mixed n (Function.update ξ i₀ (jw1.embedTag (.stress2pp b a))))
    (μ ν : Fin 4) (h : SchwartzMap Spacetime4 ℂ) (ψ : D_borchers jw1) :
    stressBorchersOp jw1 μ ν h ψ = stressBorchersOp jw1 ν μ h ψ := by
  refine D_borchers_induction jw1
    (P := fun ψ' ↦ stressBorchersOp jw1 μ ν h ψ' = stressBorchersOp jw1 ν μ h ψ')
    (fun s βs G_fn ↦ ?_)
    (by simp)
    (fun x y ihx ihy ↦ by rw [map_add, map_add, ihx, ihy])
    (fun c x ihx ↦ by rw [map_smul, map_smul, ihx]) ψ
  rw [stressBorchersOp_apply_mixedState, stressBorchersOp_apply_mixedState]
  set v : jw1.H_full :=
    jw1.mixedState (s + 1) (Fin.cons (jw1.embedTag (.stress2pp μ ν)) βs) (schwartzCons h G_fn) -
    jw1.mixedState (s + 1) (Fin.cons (jw1.embedTag (.stress2pp ν μ)) βs) (schwartzCons h G_fn)
  suffices hv0 : v = 0 from sub_eq_zero.mp hv0
  have hleft : ∀ (r : ℕ) (αs : Fin r → jw1.ChannelIdx) (F : SchwartzMap (SpacetimeN r) ℂ),
      ⟪jw1.mixedState r αs F, v⟫_ℂ = 0 := by
    intro r αs F
    dsimp only [v]
    rw [inner_sub_right, mixedState_inner_general, mixedState_inner_general]
    let ξ₀ : Fin (r + (s + 1)) → jw1.ChannelIdx :=
      Fin.append (fun k : Fin r ↦ αs (Fin.rev k))
        (Fin.cons (jw1.embedTag (.stress2pp μ ν)) βs)
    have hupd1 : Fin.append (fun k : Fin r ↦ αs (Fin.rev k))
        (Fin.cons (jw1.embedTag (.stress2pp μ ν)) βs) =
        Function.update ξ₀ (Fin.natAdd r 0) (jw1.embedTag (.stress2pp μ ν)) := by
      ext k
      by_cases hk : k = Fin.natAdd r 0
      · subst hk; simp [ξ₀]
      · simp [ξ₀, hk]
    have hupd2 : Fin.append (fun k : Fin r ↦ αs (Fin.rev k))
        (Fin.cons (jw1.embedTag (.stress2pp ν μ)) βs) =
        Function.update ξ₀ (Fin.natAdd r 0) (jw1.embedTag (.stress2pp ν μ)) := by
      ext k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · have hne : Fin.castAdd (s + 1) i ≠ Fin.natAdd r 0 := by
          intro he; have hv := congrArg Fin.val he; simp at hv; omega
        simp [ξ₀, hne]
      · refine Fin.cases ?_ (fun j' ↦ ?_) j
        · simp [ξ₀]
        · have hne : Fin.natAdd r j'.succ ≠ Fin.natAdd r 0 := by
            intro he; have hv := congrArg Fin.val he; simp at hv
          simp [ξ₀, hne]
    rw [hupd1, hupd2, hW_symm]
    exact sub_self _
  have hself0 : ⟪v, v⟫_ℂ = 0 := by
    conv_lhs => dsimp only [v]
    rw [inner_sub_left, hleft, hleft, sub_zero]
  exact inner_self_eq_zero.mp hself0

/-- Symmetry of `jw1.channelState` and `stressMatrixElem` across **all** `φ, ψ : jw1.H_full`
    from symmetry of `stressBorchersOp`. -/
theorem stressMatrixElem_and_state_symm_of_borchers
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (hOp_symm : ∀ (μ ν : Fin 4) (h : SchwartzMap Spacetime4 ℂ) (ψ : D_borchers jw1),
      stressBorchersOp jw1 μ ν h ψ = stressBorchersOp jw1 ν μ h ψ) :
    (∀ μ ν : Fin 4,
      jw1.channelState (jw1.embedTag (.stress2pp μ ν)) =
        jw1.channelState (jw1.embedTag (.stress2pp ν μ))) ∧
    (∀ (φ ψ : jw1.H_full) (μ ν : Fin 4),
      stressMatrixElem jw1 φ ψ μ ν = stressMatrixElem jw1 φ ψ ν μ) := by
  refine ⟨fun μ ν ↦ ?_, fun φ ψ μ ν ↦ ?_⟩
  · ext f
    rw [← stressBorchersOp_vacuum jw1 μ ν f, ← stressBorchersOp_vacuum jw1 ν μ f,
      hOp_symm μ ν f]
  · ext h
    classical
    by_cases hψ : ψ ∈ D_borchers jw1
    · rw [stressMatrixElem_of_right_mem jw1 φ hψ μ ν h,
        stressMatrixElem_of_right_mem jw1 φ hψ ν μ h, hOp_symm μ ν h]
    · by_cases hφ : φ ∈ D_borchers jw1
      · rw [stressMatrixElem_of_left_mem jw1 hφ ψ μ ν h,
          stressMatrixElem_of_left_mem jw1 hφ ψ ν μ h, hOp_symm μ ν (schwartzConj4 h)]
      · rw [stressMatrixElem_of_neither_mem jw1 hφ hψ μ ν h,
          stressMatrixElem_of_neither_mem jw1 hφ hψ ν μ h]

private lemma one_add_pow_le_two_pow_mul {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    (1 + a) ^ k ≤ (2 : ℝ) ^ k * (1 + a ^ k) := by
  have hmax : 1 + a ≤ 2 * max 1 a := by
    rcases max_choice 1 a with h1 | h2 <;> linarith [le_max_left 1 a, le_max_right 1 a]
  calc (1 + a) ^ k ≤ (2 * max 1 a) ^ k := pow_le_pow_left₀ (by positivity) hmax k
    _ = (2 : ℝ) ^ k * (max 1 a) ^ k := mul_pow 2 (max 1 a) k
    _ ≤ (2 : ℝ) ^ k * (1 + a ^ k) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases max_choice 1 a with h1 | h2
        · rw [h1, one_pow]; linarith [pow_nonneg ha k]
        · rw [h2]; linarith

/-- **Fréchet Difference-Quotient Convergence of Schwartz Translations
    (`tendsto_schwartzCompSubConst_slope`):**
    On any real normed space `E`, `(F(· - t u) - F) / t + ∂_u F → 0` in the Fréchet seminorm
    topology of `SchwartzMap E ℂ` as `t → 0` (`t ≠ 0`). -/
theorem tendsto_schwartzCompSubConst_slope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E) (F : SchwartzMap E ℂ) :
    Tendsto (fun t : ℝ ↦
        t⁻¹ • (SchwartzMap.compSubConstCLM ℂ (t • u) F - F) + schwartzDirDerivCLM u F)
      (nhdsWithin 0 {0}ᶜ) (𝓝 0) := by
  rw [(schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ _]
  intro ⟨k, m⟩ ε hε
  let DF : SchwartzMap E ℂ := schwartzDirDerivCLM u F
  let D2F : SchwartzMap E ℂ := schwartzDirDerivCLM u DF
  let C_bound : ℝ := (2 * (1 + ‖u‖)) ^ k *
    (SchwartzMap.seminorm ℂ 0 m D2F + SchwartzMap.seminorm ℂ k m D2F)
  have hC_nn : 0 ≤ C_bound := by
    have h0 : 0 ≤ SchwartzMap.seminorm ℂ 0 m D2F := apply_nonneg _ _
    have hk_nn : 0 ≤ SchwartzMap.seminorm ℂ k m D2F := apply_nonneg _ _
    dsimp [C_bound]; positivity
  let δ : ℝ := min 1 (ε / (C_bound + 1))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε (by linarith))
  -- 1D curve differentiation helper for any `Ψ : SchwartzMap E ℂ`
  have h1d_deriv : ∀ (Ψ : SchwartzMap E ℂ) (x : E) (us : Fin m → E) (s : ℝ),
      HasDerivAt (fun τ : ℝ ↦ iteratedFDeriv ℝ m Ψ (x - τ • u) us)
        (- iteratedFDeriv ℝ m (schwartzDirDerivCLM u Ψ) (x - s • u) us) s := by
    intro Ψ x us s
    have h_in : HasDerivAt (fun τ : ℝ ↦ x - τ • u) (-u) s := by
      simpa using ((hasDerivAt_id s).smul_const u).const_sub x
    have h_out_diff : Differentiable ℝ (fun z : E ↦ iteratedFDeriv ℝ m Ψ z us) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) ℂ us).differentiable.comp
        (Ψ.smooth'.differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top m)))
    have h_out : HasFDerivAt (fun z : E ↦ iteratedFDeriv ℝ m Ψ z us)
        (fderiv ℝ (fun z : E ↦ iteratedFDeriv ℝ m Ψ z us) (x - s • u)) (x - s • u) :=
      (h_out_diff (x - s • u)).hasFDerivAt
    have hcomp := h_out.comp_hasDerivAt s h_in
    have hcomm := fderiv_iteratedFDeriv_apply_comm
      (show ContDiff ℝ (↑(⊤ : ℕ∞)) ⇑Ψ from Ψ.smooth') m us (x - s • u) u
    rw [ContinuousLinearMap.map_neg, hcomm] at hcomp
    exact hcomp
  have hmem_nhds : Metric.ball (0 : ℝ) δ ∩ {0}ᶜ ∈ nhdsWithin (0 : ℝ) {0}ᶜ :=
    Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ_pos)) self_mem_nhdsWithin
  filter_upwards [hmem_nhds] with t ⟨ht_ball, ht_ne⟩
  replace ht_ne : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht_ne
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht_ball
  have ht_le1 : |t| ≤ 1 := ht_ball.le.trans (min_le_left _ _)
  have hCt_lt : C_bound * |t| < ε := by
    have ht_lt2 : |t| < ε / (C_bound + 1) := ht_ball.trans_le (min_le_right _ _)
    have hm := (lt_div_iff₀ (by linarith : 0 < C_bound + 1)).mp ht_lt2
    nlinarith [abs_nonneg t]
  let Ψ_t : SchwartzMap E ℂ :=
    t⁻¹ • (SchwartzMap.compSubConstCLM ℂ (t • u) F - F) + DF
  change SchwartzMap.seminorm ℂ k m (Ψ_t - 0) < ε
  rw [sub_zero]
  refine lt_of_le_of_lt ?_ hCt_lt
  refine SchwartzMap.seminorm_le_bound ℂ k m Ψ_t (mul_nonneg hC_nn (abs_nonneg t)) fun x ↦ ?_
  let W_x : ℝ := max 1 (‖x‖ ^ k)
  have hWx_pos : 0 < W_x := lt_of_lt_of_le one_pos (le_max_left _ _)
  let M_x : ℝ := C_bound / W_x
  have hMx_nn : 0 ≤ M_x := div_nonneg hC_nn hWx_pos.le
  have hderiv_op : ‖iteratedFDeriv ℝ m Ψ_t x‖ ≤ M_x * |t| := by
    refine (iteratedFDeriv ℝ m Ψ_t x).opNorm_le_bound (mul_nonneg hMx_nn (abs_nonneg t)) fun vs ↦ ?_
    by_cases hvs0 : ∃ j : Fin m, vs j = 0
    · obtain ⟨j, hj0⟩ := hvs0
      rw [(iteratedFDeriv ℝ m Ψ_t x).map_coord_zero j hj0, norm_zero]
      exact mul_nonneg (mul_nonneg hMx_nn (abs_nonneg t))
        (Finset.prod_nonneg fun i _ ↦ norm_nonneg (vs i))
    · push Not at hvs0
      let us : Fin m → E := fun j ↦ (‖vs j‖)⁻¹ • vs j
      have hus_norm : ∀ j : Fin m, ‖us j‖ = 1 := fun j ↦ by
        dsimp [us]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hvs0 j))),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hvs0 j))]
      have hvs_eq : vs = fun j ↦ ‖vs j‖ • us j := by
        funext j; dsimp [us]
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hvs0 j)), one_smul]
      have hscale : iteratedFDeriv ℝ m Ψ_t x vs =
          (∏ j : Fin m, ‖vs j‖) • iteratedFDeriv ℝ m Ψ_t x us := by
        conv_lhs => rw [hvs_eq]
        exact (iteratedFDeriv ℝ m Ψ_t x).map_smul_univ (fun j ↦ ‖vs j‖) us
      rw [hscale, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ norm_nonneg (vs j)), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun j _ ↦ norm_nonneg (vs j))
      let g : ℝ → ℂ := fun s ↦ iteratedFDeriv ℝ m F (x - s • u) us
      let g₁ : ℝ → ℂ := fun s ↦ - iteratedFDeriv ℝ m DF (x - s • u) us
      let g₂ : ℝ → ℂ := fun s ↦ iteratedFDeriv ℝ m D2F (x - s • u) us
      have hg_deriv : ∀ s : ℝ, HasDerivAt g (g₁ s) s := fun s ↦ h1d_deriv F x us s
      have hg₁_deriv : ∀ s : ℝ, HasDerivAt g₁ (g₂ s) s := fun s ↦ by
        have h := (h1d_deriv DF x us s).neg
        rw [neg_neg] at h
        exact h
      have hg₂_le : ∀ s ∈ Set.uIcc 0 t, ‖g₂ s‖ ≤ M_x := by
        intro s hs
        have hs_le1 : |s| ≤ 1 := by
          rw [Set.mem_uIcc] at hs
          rcases hs with ⟨h0s, hst⟩ | ⟨hts, hs0⟩
          · rw [abs_of_nonneg h0s]
            exact hst.trans (le_abs_self t |>.trans ht_le1)
          · rw [abs_of_nonpos hs0]
            exact (neg_le_neg hts).trans (neg_le_abs t |>.trans ht_le1)
        have hnorm_x : ‖x‖ ≤ (1 + ‖u‖) * (1 + ‖x - s • u‖) := by
          have htri : ‖x‖ ≤ ‖x - s • u‖ + ‖s • u‖ := by
            simpa [sub_add_cancel] using norm_add_le (x - s • u) (s • u)
          have hsu : ‖s • u‖ ≤ ‖u‖ := by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_of_le_one_left (norm_nonneg u) hs_le1
          nlinarith [norm_nonneg (x - s • u), norm_nonneg u]
        have hx_pow : ‖x‖ ^ k ≤ (2 * (1 + ‖u‖)) ^ k * (1 + ‖x - s • u‖ ^ k) := by
          calc ‖x‖ ^ k ≤ ((1 + ‖u‖) * (1 + ‖x - s • u‖)) ^ k :=
                pow_le_pow_left₀ (norm_nonneg x) hnorm_x k
            _ = (1 + ‖u‖) ^ k * (1 + ‖x - s • u‖) ^ k := mul_pow _ _ k
            _ ≤ (1 + ‖u‖) ^ k * ((2 : ℝ) ^ k * (1 + ‖x - s • u‖ ^ k)) :=
                mul_le_mul_of_nonneg_left (one_add_pow_le_two_pow_mul (norm_nonneg _) k) (by
                    positivity)
            _ = (2 * (1 + ‖u‖)) ^ k * (1 + ‖x - s • u‖ ^ k) := by rw [mul_pow]; ring
        have hop : ‖g₂ s‖ ≤ ‖iteratedFDeriv ℝ m D2F (x - s • u)‖ := by
          have h1 := (iteratedFDeriv ℝ m D2F (x - s • u)).le_opNorm us
          have hp1 : (∏ j : Fin m, ‖us j‖) = 1 := Finset.prod_eq_one fun j _ ↦ hus_norm j
          rwa [hp1, mul_one] at h1
        have hsem0 : ‖iteratedFDeriv ℝ m D2F (x - s • u)‖ ≤ SchwartzMap.seminorm ℂ 0 m D2F := by
          have h0 := SchwartzMap.le_seminorm ℂ 0 m D2F (x - s • u)
          rwa [pow_zero, one_mul] at h0
        have hsemk : ‖x - s • u‖ ^ k * ‖iteratedFDeriv ℝ m D2F (x - s • u)‖ ≤
            SchwartzMap.seminorm ℂ k m D2F :=
          SchwartzMap.le_seminorm ℂ k m D2F (x - s • u)
        have hprod_le : W_x * ‖g₂ s‖ ≤ C_bound := by
          have hfac_ge1 : 1 ≤ (2 * (1 + ‖u‖)) ^ k :=
            one_le_pow₀ (by linarith [norm_nonneg u])
          rcases max_choice 1 (‖x‖ ^ k) with hW1 | hWk
          · dsimp [W_x, C_bound]; rw [hW1, one_mul]
            have h0_nn : 0 ≤ SchwartzMap.seminorm ℂ k m D2F := apply_nonneg _ _
            have h1_le : ‖g₂ s‖ ≤ 1 * (SchwartzMap.seminorm ℂ 0 m D2F
                + SchwartzMap.seminorm ℂ k m D2F) := by
              linarith [hop, hsem0]
            exact h1_le.trans (mul_le_mul_of_nonneg_right hfac_ge1 (by linarith [norm_nonneg (g₂
                s), h1_le]))
          · dsimp [W_x, C_bound]; rw [hWk]
            calc ‖x‖ ^ k * ‖g₂ s‖
                ≤ ((2 * (1 + ‖u‖)) ^ k * (1 + ‖x - s • u‖ ^ k)) * ‖iteratedFDeriv ℝ m D2F (x
                    - s • u)‖ :=
                  mul_le_mul hx_pow hop (norm_nonneg _) (by positivity)
              _ = (2 * (1 + ‖u‖)) ^ k *
                    (‖iteratedFDeriv ℝ m D2F (x - s • u)‖ +
                     ‖x - s • u‖ ^ k * ‖iteratedFDeriv ℝ m D2F (x - s • u)‖) := by ring
              _ ≤ (2 * (1 + ‖u‖)) ^ k *
                    (SchwartzMap.seminorm ℂ 0 m D2F + SchwartzMap.seminorm ℂ k m D2F) :=
                  mul_le_mul_of_nonneg_left (add_le_add hsem0 hsemk) (by positivity)
        exact (le_div_iff₀ hWx_pos).mpr (by rwa [mul_comm])
      have hg₁_diff : ∀ s ∈ Set.uIcc 0 t, ‖g₁ s - g₁ 0‖ ≤ M_x * |t| := by
        intro s hs
        have hmvt1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := g₁) (f' := g₂) (s := Set.uIcc 0 t)
          (fun τ _ ↦ (hg₁_deriv τ).hasDerivWithinAt) hg₂_le
          (convex_uIcc 0 t) Set.left_mem_uIcc hs
        rw [Real.norm_eq_abs, sub_zero] at hmvt1
        have hs_le_t : |s| ≤ |t| := by
          rw [Set.mem_uIcc] at hs
          rcases hs with ⟨h0s, hst⟩ | ⟨hts, hs0⟩
          · rw [abs_of_nonneg h0s]; exact hst.trans (le_abs_self t)
          · rw [abs_of_nonpos hs0]; exact (neg_le_neg hts).trans (neg_le_abs t)
        exact hmvt1.trans (mul_le_mul_of_nonneg_left hs_le_t hMx_nn)
      let h_lin : ℝ → ℂ := fun s ↦ g s - s • g₁ 0
      have hh_deriv : ∀ s : ℝ, HasDerivAt h_lin (g₁ s - g₁ 0) s := fun s ↦ by
        have hsm : HasDerivAt (fun τ : ℝ ↦ τ • g₁ 0) (g₁ 0) s := by
          simpa using (hasDerivAt_id s).smul_const (g₁ 0)
        exact (hg_deriv s).sub hsm
      have hmvt2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := h_lin) (f' := fun s ↦ g₁ s - g₁ 0) (s := Set.uIcc 0 t)
        (fun s _ ↦ (hh_deriv s).hasDerivWithinAt) hg₁_diff
        (convex_uIcc 0 t) Set.left_mem_uIcc Set.right_mem_uIcc
      have hh0 : h_lin 0 = g 0 := by simp [h_lin]
      rw [hh0, Real.norm_eq_abs, sub_zero] at hmvt2
      have hΨ_eval : iteratedFDeriv ℝ m Ψ_t x us = t⁻¹ • (h_lin t - g 0) := by
        let G_sh : SchwartzMap E ℂ := SchwartzMap.compSubConstCLM ℂ (t • u) F
        have hcd1 : ContDiffAt ℝ m (t⁻¹ • (G_sh - F) : SchwartzMap E ℂ) x :=
          ((t⁻¹ • (G_sh - F) : SchwartzMap E ℂ).smooth m).contDiffAt
        have hcd2 : ContDiffAt ℝ m DF x := (DF.smooth m).contDiffAt
        have h1 : iteratedFDeriv ℝ m Ψ_t x =
            t⁻¹ • (iteratedFDeriv ℝ m G_sh x - iteratedFDeriv ℝ m F x)
                + iteratedFDeriv ℝ m DF x := by
          have hfn1 : (⇑Ψ_t : E → ℂ) = ((t⁻¹ • (G_sh - F) : SchwartzMap E ℂ) : E → ℂ) + (DF : E →
              ℂ) := rfl
          rw [hfn1, iteratedFDeriv_add_apply hcd1 hcd2]
          congr 1
          have hfn2 : ((t⁻¹ • (G_sh - F) : SchwartzMap E ℂ) : E → ℂ) =
              t⁻¹ • ((G_sh - F : SchwartzMap E ℂ) : E → ℂ) := rfl
          rw [hfn2, iteratedFDeriv_const_smul_apply ((G_sh - F).smooth m).contDiffAt]
          congr 1
          have hfn3 : ((G_sh - F : SchwartzMap E ℂ) : E → ℂ) = (G_sh : E → ℂ) - (F : E → ℂ) := rfl
          rw [hfn3]
          exact iteratedFDeriv_sub_apply (G_sh.smooth m).contDiffAt (F.smooth m).contDiffAt
        have hG_sh_eq : iteratedFDeriv ℝ m G_sh x = iteratedFDeriv ℝ m F (x - t • u) :=
          schwartz_iteratedFDeriv_sub_const F (t • u) m x
        rw [h1, hG_sh_eq]
        simp only [_root_.add_apply, _root_.smul_apply, _root_.sub_apply, Complex.real_smul]
        dsimp [h_lin, g, g₁]
        simp only [zero_smul, sub_zero]
        have ht_c_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_ne
        push_cast
        field_simp [ht_c_ne]
        ring
      rw [hΨ_eval, norm_smul, Real.norm_eq_abs, abs_inv]
      have ht_pos : 0 < |t| := abs_pos.mpr ht_ne
      calc |t|⁻¹ * ‖h_lin t - g 0‖
          ≤ |t|⁻¹ * (M_x * |t| * |t|) := mul_le_mul_of_nonneg_left hmvt2 (inv_nonneg.mpr ht_pos.le)
        _ = M_x * |t| := by
            have ht_abs_ne : |t| ≠ 0 := ht_pos.ne'
            field_simp [ht_abs_ne]
  have hx_le_W : ‖x‖ ^ k ≤ W_x := le_max_right 1 (‖x‖ ^ k)
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ m Ψ_t x‖
      ≤ W_x * (M_x * |t|) := mul_le_mul hx_le_W hderiv_op (norm_nonneg _) (by positivity)
    _ = C_bound * |t| := by
        dsimp [M_x]
        rw [← mul_assoc, mul_div_cancel₀ C_bound hWx_pos.ne']

/-- **Chain Rule for Continuous `ℝ`-Linear Maps Composed with `SchwartzMap.compSubConstCLM`
    (`hasDerivAt_clm_compSubConst`):**
    For every continuous `ℝ`-linear map `L : SchwartzMap E ℂ →L[ℝ] W` into a normed space `W`,
    `t ↦ L (SchwartzMap.compSubConstCLM ℂ (t • u) F)` has derivative `- L (schwartzDirDerivCLM u
    F)` at `0`. -/
theorem hasDerivAt_clm_compSubConst
    {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : SchwartzMap E ℂ →L[ℝ] W) (u : E) (F : SchwartzMap E ℂ) :
    HasDerivAt (fun t : ℝ ↦ L (SchwartzMap.compSubConstCLM ℂ (t • u) F))
      (- L (schwartzDirDerivCLM u F)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hF0 : SchwartzMap.compSubConstCLM ℂ ((0 : ℝ) • u) F = F := by
    ext x; simp
  rw [hF0]
  have ht0 := (L.continuous.tendsto 0).comp (tendsto_schwartzCompSubConst_slope u F)
  rw [map_zero] at ht0
  have ht1 := ht0.sub_const (L (schwartzDirDerivCLM u F))
  rw [zero_sub] at ht1
  refine ht1.congr fun t ↦ ?_
  dsimp [Function.comp]
  rw [zero_add, map_add, map_smul, map_sub, add_sub_cancel_right]

private lemma schwartzConj4_schwartzDirDerivCLM (u : Spacetime4) (f : SchwartzMap Spacetime4 ℂ) :
    schwartzConj4 (schwartzDirDerivCLM u f) = schwartzDirDerivCLM u (schwartzConj4 f) := by
  ext x
  change Complex.conjCLE (fderiv ℝ f x u) = fderiv ℝ (Complex.conjCLE ∘ f) x u
  have hd : fderiv ℝ (Complex.conjCLE ∘ f) x =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f x) :=
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x f.differentiableAt.hasFDerivAt).fderiv
  rw [hd]
  rfl

/-- **Stress Conservation on `jw1.channelState` and `stressMatrixElem`
    (`stressMatrixElem_and_state_conserved_of_borchers`):**
    If `stressBorchersOp` vanishes on Minkowski divergences across `D_borchers jw1`, then both
    `hStress_conserved_state` and `hStress_conserved_elem` hold for **all** `φ, ψ : jw1.H_full`. -/
theorem stressMatrixElem_and_state_conserved_of_borchers
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (hOp_div : ∀ (ν : Fin 4) (f : SchwartzMap Spacetime4 ℂ) (ψ : D_borchers jw1),
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
        stressBorchersOp jw1 μ ν (schwartzDirDerivCLM (basisVec4 μ) f) ψ) = 0) :
    (∀ (ν : Fin 4) (f : SchwartzMap Spacetime4 ℂ),
      HasDerivAt
        (fun s : ℝ ↦ ∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
          jw1.channelState (jw1.embedTag (.stress2pp μ ν))
            (SchwartzMap.compSubConstCLM ℂ (s • basisVec4 μ) f))
        0 0) ∧
    (∀ (φ ψ : jw1.H_full) (ν : Fin 4) (f : SchwartzMap Spacetime4 ℂ),
      HasDerivAt
        (fun s : ℝ ↦ ∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) *
          stressMatrixElem jw1 φ ψ μ ν (SchwartzMap.compSubConstCLM ℂ (s • basisVec4 μ) f))
        0 0) := by
  refine ⟨fun ν f ↦ ?_, fun φ ψ ν f ↦ ?_⟩
  · have hterm : ∀ μ : Fin 4,
        HasDerivAt
          (fun s : ℝ ↦ (minkowskiMetricSign μ : ℂ) •
            jw1.channelState (jw1.embedTag (.stress2pp μ ν))
              (SchwartzMap.compSubConstCLM ℂ (s • basisVec4 μ) f))
          (- ((minkowskiMetricSign μ : ℂ) •
            jw1.channelState (jw1.embedTag (.stress2pp μ ν))
              (schwartzDirDerivCLM (basisVec4 μ) f))) 0 := fun μ ↦
      hasDerivAt_clm_compSubConst
        (((minkowskiMetricSign μ : ℂ) •
          jw1.channelState (jw1.embedTag (.stress2pp μ ν))).restrictScalars ℝ)
        (basisVec4 μ) f
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 4))) fun μ _ ↦ hterm μ
    have hzero : (∑ μ : Fin 4, - ((minkowskiMetricSign μ : ℂ) •
        jw1.channelState (jw1.embedTag (.stress2pp μ ν))
          (schwartzDirDerivCLM (basisVec4 μ) f))) = 0 := by
      rw [Finset.sum_neg_distrib, neg_eq_zero]
      have hvac := hOp_div ν f ⟨jw1.Ω_full, vacuum_mem_D_borchers jw1⟩
      simpa only [stressBorchersOp_vacuum] using hvac
    rw [hzero] at hsum
    exact hsum
  · have hterm : ∀ μ : Fin 4,
        HasDerivAt
          (fun s : ℝ ↦ (minkowskiMetricSign μ : ℂ) *
            stressMatrixElem jw1 φ ψ μ ν (SchwartzMap.compSubConstCLM ℂ (s • basisVec4 μ) f))
          (- ((minkowskiMetricSign μ : ℂ) *
            stressMatrixElem jw1 φ ψ μ ν (schwartzDirDerivCLM (basisVec4 μ) f))) 0 := fun μ ↦ by
      let L_μ : SchwartzMap Spacetime4 ℂ →L[ℝ] ℂ :=
        { toFun := fun g ↦ (minkowskiMetricSign μ : ℂ) * stressMatrixElem jw1 φ ψ μ ν g
          map_add' := fun g₁ g₂ ↦ by rw [map_add, mul_add]
          map_smul' := fun r g ↦ by
            change (minkowskiMetricSign μ : ℂ) * stressMatrixElem jw1 φ ψ μ ν ((r : ℂ) • g) =
              r • ((minkowskiMetricSign μ : ℂ) * stressMatrixElem jw1 φ ψ μ ν g)
            rw [map_smul, Complex.real_smul, smul_eq_mul]
            ring
          cont := continuous_const.mul (stressMatrixElem jw1 φ ψ μ ν).continuous }
      exact hasDerivAt_clm_compSubConst L_μ (basisVec4 μ) f
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 4))) fun μ _ ↦ hterm μ
    have hzero : (∑ μ : Fin 4, - ((minkowskiMetricSign μ : ℂ) *
        stressMatrixElem jw1 φ ψ μ ν (schwartzDirDerivCLM (basisVec4 μ) f))) = 0 := by
      rw [Finset.sum_neg_distrib, neg_eq_zero]
      classical
      by_cases hψ : ψ ∈ D_borchers jw1
      · simp_rw [stressMatrixElem_of_right_mem jw1 φ hψ _ ν _]
        have hpull : (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) *
            ⟪φ, stressBorchersOp jw1 μ ν (schwartzDirDerivCLM (basisVec4 μ) f) ⟨ψ, hψ⟩⟫_ℂ) =
            ⟪φ, ∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
              stressBorchersOp jw1 μ ν (schwartzDirDerivCLM (basisVec4 μ) f) ⟨ψ, hψ⟩⟫_ℂ := by
          rw [inner_sum]
          refine Finset.sum_congr rfl fun μ _ ↦ (inner_smul_right _ _ _).symm
        rw [hpull, hOp_div ν f ⟨ψ, hψ⟩, inner_zero_right]
      · by_cases hφ : φ ∈ D_borchers jw1
        · simp_rw [stressMatrixElem_of_left_mem jw1 hφ ψ _ ν _, schwartzConj4_schwartzDirDerivCLM]
          have hpull : (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) *
              ⟪stressBorchersOp jw1 μ ν
                (schwartzDirDerivCLM (basisVec4 μ) (schwartzConj4 f)) ⟨φ, hφ⟩, ψ⟫_ℂ) =
              ⟪∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
                stressBorchersOp jw1 μ ν
                  (schwartzDirDerivCLM (basisVec4 μ) (schwartzConj4 f)) ⟨φ, hφ⟩, ψ⟫_ℂ := by
            rw [sum_inner]
            refine Finset.sum_congr rfl fun μ _ ↦ by rw [inner_smul_left, map_intCast]
          rw [hpull, hOp_div ν (schwartzConj4 f) ⟨φ, hφ⟩, inner_zero_left]
        · simp_rw [stressMatrixElem_of_neither_mem jw1 hφ hψ _ ν _, mul_zero, Finset.sum_const_zero]
    rw [hzero] at hsum
    exact hsum

/-- Derivation of `stressBorchersOp` divergence conservation from `jw1.wightman_mixed` divergence
    vanishing. -/
theorem stressBorchersOp_conserved_of_wightman
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (hW_div : ∀ (r s : ℕ) (αs : Fin r → jw1.ChannelIdx) (βs : Fin s → jw1.ChannelIdx)
      (ν : Fin 4) (F : SchwartzMap (SpacetimeN r) ℂ) (f : SchwartzMap Spacetime4 ℂ)
      (G_fn : SchwartzMap (SpacetimeN s) ℂ),
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) *
        jw1.wightman_mixed (r + (s + 1))
          (Fin.append (fun k : Fin r ↦ αs (Fin.rev k))
            (Fin.cons (jw1.embedTag (.stress2pp μ ν)) βs))
          (schwartzStarRevProd r (s + 1) F
            (schwartzCons (schwartzDirDerivCLM (basisVec4 μ) f) G_fn))) = 0)
    (ν : Fin 4) (f : SchwartzMap Spacetime4 ℂ) (ψ : D_borchers jw1) :
    (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
      stressBorchersOp jw1 μ ν (schwartzDirDerivCLM (basisVec4 μ) f) ψ) = 0 := by
  refine D_borchers_induction jw1
    (P := fun ψ' ↦ (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
      stressBorchersOp jw1 μ ν (schwartzDirDerivCLM (basisVec4 μ) f) ψ') = 0)
    (fun s βs G_fn ↦ ?_)
    (by simp)
    (fun x y ihx ihy ↦ by
      have hadd : (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
          stressBorchersOp jw1 μ ν (schwartzDirDerivCLM (basisVec4 μ) f) (x + y)) =
          (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
            stressBorchersOp jw1 μ ν (schwartzDirDerivCLM (basisVec4 μ) f) x) +
          (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
            stressBorchersOp jw1 μ ν (schwartzDirDerivCLM (basisVec4 μ) f) y) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun μ _ ↦ by rw [map_add, smul_add]
      rw [hadd, ihx, ihy, add_zero])
    (fun c x ihx ↦ by
      have hsm : (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
          stressBorchersOp jw1 μ ν (schwartzDirDerivCLM (basisVec4 μ) f) (c • x)) =
          c • ∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
            stressBorchersOp jw1 μ ν (schwartzDirDerivCLM (basisVec4 μ) f) x := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun μ _ ↦ by rw [map_smul, smul_comm]
      rw [hsm, ihx, smul_zero]) ψ
  set v : jw1.H_full := ∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
    stressBorchersOp jw1 μ ν (schwartzDirDerivCLM (basisVec4 μ) f)
      ⟨jw1.mixedState s βs G_fn, mixedState_mem_D_borchers jw1 s βs G_fn⟩
  have hleft : ∀ (r : ℕ) (αs : Fin r → jw1.ChannelIdx) (F : SchwartzMap (SpacetimeN r) ℂ),
      ⟪jw1.mixedState r αs F, v⟫_ℂ = 0 := by
    intro r αs F
    dsimp only [v]
    rw [inner_sum]
    have hterm : ∀ μ : Fin 4,
        ⟪jw1.mixedState r αs F,
          (minkowskiMetricSign μ : ℂ) •
            stressBorchersOp jw1 μ ν (schwartzDirDerivCLM (basisVec4 μ) f)
              ⟨jw1.mixedState s βs G_fn, mixedState_mem_D_borchers jw1 s βs G_fn⟩⟫_ℂ =
        (minkowskiMetricSign μ : ℂ) *
          jw1.wightman_mixed (r + (s + 1))
            (Fin.append (fun k : Fin r ↦ αs (Fin.rev k))
              (Fin.cons (jw1.embedTag (.stress2pp μ ν)) βs))
            (schwartzStarRevProd r (s + 1) F
              (schwartzCons (schwartzDirDerivCLM (basisVec4 μ) f) G_fn)) := fun μ ↦ by
      rw [inner_smul_right, stressBorchersOp_apply_mixedState, mixedState_inner_general]
    simp_rw [hterm]
    exact hW_div r s αs βs ν F f G_fn
  have hself0 : ⟪v, v⟫_ℂ = 0 := by
    conv_lhs => dsimp only [v]
    rw [sum_inner]
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    rw [inner_smul_left, stressBorchersOp_apply_mixedState, hleft, mul_zero]
  exact inner_self_eq_zero.mp hself0

private lemma schwartzShiftN_eq_compSubConst (r : ℕ) (a : Spacetime4)
    (F : SchwartzMap (SpacetimeN r) ℂ) :
    schwartzShiftN r a F = SchwartzMap.compSubConstCLM ℂ (fun _ : Fin r ↦ a) F := by
  ext x; rfl

/-- Strong derivative of spacetime translations on a single multi-channel Borchers state:
    `d/dt|_{t=0} jw1.U_full ⟨t • basisVec4 ν, 1⟩ (jw1.mixedState r αs F) = - jw1.mixedState r αs
    (∂_ν F)`. -/
theorem hasDerivAt_U_full_mixedState
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (r : ℕ) (αs : Fin r → jw1.ChannelIdx) (F : SchwartzMap (SpacetimeN r) ℂ) (ν : Fin 4) :
    HasDerivAt (fun t : ℝ ↦ jw1.U_full ⟨t • basisVec4 ν, 1⟩ (jw1.mixedState r αs F))
      (- jw1.mixedState r αs (schwartzDirDerivCLM (fun _ : Fin r ↦ basisVec4 ν) F)) 0 := by
  have hfn : (fun t : ℝ ↦ jw1.U_full ⟨t • basisVec4 ν, 1⟩ (jw1.mixedState r αs F)) =
      fun t : ℝ ↦ jw1.mixedState r αs
        (SchwartzMap.compSubConstCLM ℂ (t • (fun _ : Fin r ↦ basisVec4 ν)) F) := by
    funext t
    rw [jw1.hMixedState_trans, schwartzShiftN_eq_compSubConst]
    rfl
  rw [hfn]
  exact hasDerivAt_clm_compSubConst ((jw1.mixedState r αs).restrictScalars ℝ)
    (fun _ : Fin r ↦ basisVec4 ν) F

/-- **Well-Definedness of the Borchers Four-Momentum Generator (`P_borchers_wellDefined`):**
    If `∑ j ∈ J, c_j • jw1.mixedState (s_j) (βs_j) (G_j) = 0`, differentiating
    `jw1.U_full ⟨t • basisVec4 ν, 1⟩ 0 = 0` at `t = 0` via `HasDerivAt.unique` proves that
    `∑ j ∈ J, c_j • (Complex.I • jw1.mixedState (s_j) (βs_j) (∂_ν G_j)) = 0`. -/
theorem P_borchers_wellDefined
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (ν : Fin 4) {ι : Type*} (J : Finset ι) (c : ι → ℂ)
    (s : ι → ℕ) (βs : ∀ j : ι, Fin (s j) → jw1.ChannelIdx)
    (G_fn : ∀ j : ι, SchwartzMap (SpacetimeN (s j)) ℂ)
    (hzero : ∑ j ∈ J, c j • jw1.mixedState (s j) (βs j) (G_fn j) = 0) :
    ∑ j ∈ J, c j •
      (Complex.I • jw1.mixedState (s j) (βs j)
        (schwartzDirDerivCLM (fun _ : Fin (s j) ↦ basisVec4 ν) (G_fn j))) = 0 := by
  have hsum_deriv : HasDerivAt
      (fun t : ℝ ↦ ∑ j ∈ J, c j •
        jw1.U_full ⟨t • basisVec4 ν, 1⟩ (jw1.mixedState (s j) (βs j) (G_fn j)))
      (∑ j ∈ J, c j •
        (- jw1.mixedState (s j) (βs j)
          (schwartzDirDerivCLM (fun _ : Fin (s j) ↦ basisVec4 ν) (G_fn j)))) 0 :=
    HasDerivAt.fun_sum (u := J) fun j _ ↦
      (hasDerivAt_U_full_mixedState jw1 (s j) (βs j) (G_fn j) ν).const_smul (c j)
  have hconst_fn : (fun t : ℝ ↦ ∑ j ∈ J, c j •
      jw1.U_full ⟨t • basisVec4 ν, 1⟩ (jw1.mixedState (s j) (βs j) (G_fn j))) = fun _ ↦ 0 := by
    funext t
    have hsm : (∑ j ∈ J, c j •
          jw1.U_full ⟨t • basisVec4 ν, 1⟩ (jw1.mixedState (s j) (βs j) (G_fn j))) =
        ∑ j ∈ J, jw1.U_full ⟨t • basisVec4 ν, 1⟩
          (c j • jw1.mixedState (s j) (βs j) (G_fn j)) :=
      Finset.sum_congr rfl fun j _ ↦ (map_smul _ _ _).symm
    rw [hsm, ← map_sum, hzero, map_zero]
  rw [hconst_fn] at hsum_deriv
  have hneg_zero : (∑ j ∈ J, c j •
      (- jw1.mixedState (s j) (βs j)
        (schwartzDirDerivCLM (fun _ : Fin (s j) ↦ basisVec4 ν) (G_fn j)))) = 0 :=
    hsum_deriv.unique (hasDerivAt_const (0 : ℝ) (0 : jw1.H_full))
  have hmulI := congrArg (fun v : jw1.H_full ↦ (-Complex.I) • v) hneg_zero
  rw [smul_zero, Finset.smul_sum] at hmulI
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hmulI
  rw [smul_neg, smul_neg, neg_smul, neg_neg, smul_comm Complex.I (c j)]

private def momentumLiftLM
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core) (ν : Fin 4) :
    (BorchersMixWord jw1 →₀ ℂ) →ₗ[ℂ] jw1.H_full :=
  Finsupp.linearCombination ℂ fun w : BorchersMixWord jw1 ↦
    Complex.I • jw1.mixedState w.1 w.2.1
      (schwartzDirDerivCLM (fun _ : Fin w.1 ↦ basisVec4 ν) w.2.2)

private lemma momentumLiftLM_eq_of_spanMap_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core) (ν : Fin 4)
    {α β : BorchersMixWord jw1 →₀ ℂ}
    (heq : borchersMixSpanMap jw1 α = borchersMixSpanMap jw1 β) :
    momentumLiftLM jw1 ν α = momentumLiftLM jw1 ν β := by
  have hker : borchersMixSpanMap jw1 (α - β) = 0 := by rw [map_sub, heq, sub_self]
  have h0 : momentumLiftLM jw1 ν (α - β) = 0 := by
    have hval : momentumLiftLM jw1 ν (α - β) =
        ∑ w ∈ (α - β).support, (α - β) w •
          (Complex.I • jw1.mixedState w.1 w.2.1
            (schwartzDirDerivCLM (fun _ : Fin w.1 ↦ basisVec4 ν) w.2.2)) := by
      simp [momentumLiftLM, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [hval]
    refine P_borchers_wellDefined jw1 ν (α - β).support (fun w ↦ (α - β) w)
      (fun w ↦ w.1) (fun w ↦ w.2.1) (fun w ↦ w.2.2) ?_
    simpa [borchersMixSpanMap, evalBorchersMixWord, Finsupp.linearCombination_apply,
      Finsupp.sum] using hker
  exact sub_eq_zero.mp (by rwa [← map_sub])

/-- **Borchers Four-Momentum Generator (`P_borchers`):**
    The well-defined `ℂ`-linear generator `D_borchers jw1 →ₗ[ℂ] jw1.H_full` acting on every
    `jw1.mixedState s βs G_fn` by `Complex.I • jw1.mixedState s βs (∂_ν G_fn)`. -/
def P_borchers
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core) (ν : Fin 4) :
    D_borchers jw1 →ₗ[ℂ] jw1.H_full where
  toFun ψ := momentumLiftLM jw1 ν (borchersMixRep jw1 ψ)
  map_add' ψ₁ ψ₂ := by
    have h1 := momentumLiftLM_eq_of_spanMap_eq jw1 ν
      (α := borchersMixRep jw1 (ψ₁ + ψ₂))
      (β := borchersMixRep jw1 ψ₁ + borchersMixRep jw1 ψ₂)
      (by rw [borchersMixRep_spec, map_add, borchersMixRep_spec, borchersMixRep_spec]; rfl)
    rw [h1, map_add]
  map_smul' c ψ := by
    have h1 := momentumLiftLM_eq_of_spanMap_eq jw1 ν
      (α := borchersMixRep jw1 (c • ψ))
      (β := c • borchersMixRep jw1 ψ)
      (by rw [borchersMixRep_spec, map_smul, borchersMixRep_spec]; rfl)
    rw [h1, map_smul]
    rfl

theorem P_borchers_apply_mixedState
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core) (ν : Fin 4)
    (s : ℕ) (βs : Fin s → jw1.ChannelIdx) (G_fn : SchwartzMap (SpacetimeN s) ℂ) :
    P_borchers jw1 ν ⟨jw1.mixedState s βs G_fn, mixedState_mem_D_borchers jw1 s βs G_fn⟩ =
      Complex.I • jw1.mixedState s βs
        (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν) G_fn) := by
  let w : BorchersMixWord jw1 := ⟨s, βs, G_fn⟩
  let α₀ : BorchersMixWord jw1 →₀ ℂ := Finsupp.single w 1
  have h1 := momentumLiftLM_eq_of_spanMap_eq jw1 ν
    (α := borchersMixRep jw1 ⟨jw1.mixedState s βs G_fn, mixedState_mem_D_borchers jw1 s βs G_fn⟩)
    (β := α₀)
    (by
      rw [borchersMixRep_spec]
      simp [borchersMixSpanMap, α₀, evalBorchersMixWord, w])
  change momentumLiftLM jw1 ν _ = _
  rw [h1]
  simp [momentumLiftLM, α₀, w]

/-- **Strong Differentiability of Spacetime Translations on `D_borchers`
    (`hasDerivAt_U_full_borchers`):**
    For every `ψ : D_borchers jw1` and `ν : Fin 4`,
    `HasDerivAt (fun t : ℝ ↦ jw1.U_full ⟨t • basisVec4 ν, 1⟩ ψ.1) (Complex.I • P_borchers jw1 ν
    ψ) 0`. -/
theorem hasDerivAt_U_full_borchers
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (ν : Fin 4) (ψ : D_borchers jw1) :
    HasDerivAt (fun t : ℝ ↦ jw1.U_full ⟨t • basisVec4 ν, 1⟩ ψ.1)
      (Complex.I • P_borchers jw1 ν ψ) 0 := by
  refine D_borchers_induction jw1
    (P := fun ψ' ↦ HasDerivAt (fun t : ℝ ↦ jw1.U_full ⟨t • basisVec4 ν, 1⟩ ψ'.1)
      (Complex.I • P_borchers jw1 ν ψ') 0)
    (fun r αs F ↦ by
      rw [P_borchers_apply_mixedState, smul_smul, Complex.I_mul_I, neg_one_smul]
      exact hasDerivAt_U_full_mixedState jw1 r αs F ν)
    (by
      simp only [Submodule.coe_zero, map_zero, smul_zero]
      exact hasDerivAt_const 0 0)
    (fun x y ihx ihy ↦ by
      simp only [Submodule.coe_add, map_add, smul_add]
      exact ihx.add ihy)
    (fun c x ihx ↦ by
      simp only [SetLike.val_smul, map_smul]
      rw [smul_comm Complex.I c]
      exact ihx.const_smul c) ψ

/-- Weak inner-product corollary of `hasDerivAt_U_full_borchers` against any `φ : jw1.H_full`. -/
theorem hasDerivAt_inner_U_full_borchers
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (φ : jw1.H_full) (ν : Fin 4) (ψ : D_borchers jw1) :
    HasDerivAt (fun t : ℝ ↦ ⟪φ, jw1.U_full ⟨t • basisVec4 ν, 1⟩ ψ.1⟫_ℂ)
      (Complex.I * ⟪φ, P_borchers jw1 ν ψ⟫_ℂ) 0 := by
  have hd := ((innerSL ℂ φ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_U_full_borchers jw1 ν ψ)
  change HasDerivAt (fun t : ℝ ↦ ⟪φ, jw1.U_full ⟨t • basisVec4 ν, 1⟩ ψ.1⟫_ℂ)
    ⟪φ, Complex.I • P_borchers jw1 ν ψ⟫_ℂ 0 at hd
  rwa [inner_smul_right] at hd

/-- **Reduction of `hPoincare_momentum_gen` to Weak Cutoff Convergence
    (`poincare_momentum_gen_of_weak_tendsto`):**
    Discharges `HasDerivAt (fun t ↦ ⟪φ, jw1.U_full ⟨t • basisVec4 ν, 1⟩ ψ⟫_ℂ) (Complex.I * p_val) 0`
    automatically with `p_val = ⟪φ, P_borchers jw1 ν ⟨ψ, hψ⟩⟫_ℂ`, reducing `hPoincare_momentum_gen`
    solely to weak convergence of `stressBorchersOp jw1 0 ν (canonicalSpatialCutoffSeq R_idx)`. -/
theorem poincare_momentum_gen_of_weak_tendsto
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (hWeak : ∀ (r : ℕ) (αs : Fin r → jw1.ChannelIdx) (F : SchwartzMap (SpacetimeN r) ℂ)
      (φ : jw1.H_full) (ν : Fin 4),
      let hψ := mixedState_mem_D_borchers jw1 r αs F
      Tendsto (fun R_idx : ℕ ↦
        ⟪φ, stressBorchersOp jw1 0 ν (canonicalSpatialCutoffSeq R_idx) ⟨jw1.mixedState r αs F,
            hψ⟩⟫_ℂ)
        atTop (𝓝 ⟪φ, P_borchers jw1 ν ⟨jw1.mixedState r αs F, hψ⟩⟫_ℂ)) :
    ∀ (r : ℕ) (αs : Fin r → jw1.ChannelIdx)
      (F : SchwartzMap (SpacetimeN r) ℂ) (φ : jw1.H_full) (ν : Fin 4),
      let ψ := jw1.mixedState r αs F
      ∃ p_val : ℂ,
        HasDerivAt (fun t : ℝ ↦ ⟪φ, jw1.U_full ⟨t • basisVec4 ν, 1⟩ ψ⟫_ℂ)
          (Complex.I * p_val) 0 ∧
        Tendsto (fun R_idx : ℕ ↦
          stressMatrixElem jw1 φ ψ 0 ν (canonicalSpatialCutoffSeq R_idx))
          atTop (𝓝 p_val) := by
  intro r αs F φ ν
  let hψ := mixedState_mem_D_borchers jw1 r αs F
  refine ⟨⟪φ, P_borchers jw1 ν ⟨jw1.mixedState r αs F, hψ⟩⟫_ℂ,
    hasDerivAt_inner_U_full_borchers jw1 φ ν ⟨jw1.mixedState r αs F, hψ⟩, ?_⟩
  refine (hWeak r αs F φ ν).congr fun R_idx ↦ ?_
  exact (stressMatrixElem_of_right_mem jw1 φ hψ 0 ν (canonicalSpatialCutoffSeq R_idx)).symm

/-- **Reduction of `hPoincare_momentum_gen` to Strong Cutoff Convergence
    (`poincare_momentum_gen_of_strong_tendsto`):**
    Strong convergence `stressBorchersOp jw1 0 ν (canonicalSpatialCutoffSeq R_idx) ψ → P_borchers
    jw1 ν ψ`
    in `jw1.H_full` immediately implies `hPoincare_momentum_gen`. -/
theorem poincare_momentum_gen_of_strong_tendsto
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (hStrong : ∀ (ψ : D_borchers jw1) (ν : Fin 4),
      Tendsto (fun R_idx : ℕ ↦ stressBorchersOp jw1 0 ν (canonicalSpatialCutoffSeq R_idx) ψ)
        atTop (𝓝 (P_borchers jw1 ν ψ))) :
    ∀ (r : ℕ) (αs : Fin r → jw1.ChannelIdx)
      (F : SchwartzMap (SpacetimeN r) ℂ) (φ : jw1.H_full) (ν : Fin 4),
      let ψ := jw1.mixedState r αs F
      ∃ p_val : ℂ,
        HasDerivAt (fun t : ℝ ↦ ⟪φ, jw1.U_full ⟨t • basisVec4 ν, 1⟩ ψ⟫_ℂ)
          (Complex.I * p_val) 0 ∧
        Tendsto (fun R_idx : ℕ ↦
          stressMatrixElem jw1 φ ψ 0 ν (canonicalSpatialCutoffSeq R_idx))
          atTop (𝓝 p_val) :=
  poincare_momentum_gen_of_weak_tendsto jw1 fun r αs F φ ν ↦
    ((innerSL ℂ φ).continuous.tendsto _).comp
      (hStrong ⟨jw1.mixedState r αs F, mixedState_mem_D_borchers jw1 r αs F⟩ ν)

/-- **Turnkey `JW-3` Constructor (`buildConservedContinuumStressTensor4D`):**
    Packages `stressMatrixElem`, `canonicalTimeCutoff`, `canonicalSpatialCutoffSeq`, and
    `P_borchers`
    into a complete `ConservedContinuumStressTensorClause4D G L core jw1`. -/
def buildConservedContinuumStressTensor4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (hOp_symm : ∀ (μ ν : Fin 4) (h : SchwartzMap Spacetime4 ℂ) (ψ : D_borchers jw1),
      stressBorchersOp jw1 μ ν h ψ = stressBorchersOp jw1 ν μ h ψ)
    (hOp_div : ∀ (ν : Fin 4) (f : SchwartzMap Spacetime4 ℂ) (ψ : D_borchers jw1),
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
        stressBorchersOp jw1 μ ν (schwartzDirDerivCLM (basisVec4 μ) f) ψ) = 0)
    {c_trace_anom : ℝ} (hc_trace_anom_ne_zero : c_trace_anom ≠ 0)
    (hQuantum_trace_anomaly : ∀ f : SchwartzMap Spacetime4 ℂ,
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
        jw1.channelState (jw1.embedTag (.stress2pp μ μ)) f) =
        (c_trace_anom : ℂ) • jw1.channelState (jw1.embedTag .scalar0pp) f)
    (hStress00_nonzero : ∃ f : SchwartzMap Spacetime4 ℂ,
      jw1.channelState (jw1.embedTag (.stress2pp 0 0)) f ≠ 0)
    (hWeak : ∀ (r : ℕ) (αs : Fin r → jw1.ChannelIdx) (F : SchwartzMap (SpacetimeN r) ℂ)
      (φ : jw1.H_full) (ν : Fin 4),
      let hψ := mixedState_mem_D_borchers jw1 r αs F
      Tendsto (fun R_idx : ℕ ↦
        ⟪φ, stressBorchersOp jw1 0 ν (canonicalSpatialCutoffSeq R_idx) ⟨jw1.mixedState r αs F,
            hψ⟩⟫_ℂ)
        atTop (𝓝 ⟪φ, P_borchers jw1 ν ⟨jw1.mixedState r αs F, hψ⟩⟫_ℂ)) :
    ConservedContinuumStressTensorClause4D G L core jw1 where
  stressMatrixElem := stressMatrixElem jw1
  hStress_vacuum_state := stressMatrixElem_vacuum_state jw1
  hStress_borchers_matrix_elem := stressMatrixElem_borchers_prod jw1
  hStress_symm_state := (stressMatrixElem_and_state_symm_of_borchers jw1 hOp_symm).1
  hStress_symm_elem := (stressMatrixElem_and_state_symm_of_borchers jw1 hOp_symm).2
  hStress_conserved_state := (stressMatrixElem_and_state_conserved_of_borchers jw1 hOp_div).1
  hStress_conserved_elem := (stressMatrixElem_and_state_conserved_of_borchers jw1 hOp_div).2
  c_trace_anom := c_trace_anom
  hc_trace_anom_ne_zero := hc_trace_anom_ne_zero
  hQuantum_trace_anomaly := hQuantum_trace_anomaly
  hStress00_nonzero := hStress00_nonzero
  timeCutoff := canonicalTimeCutoff
  hTimeCutoff_int_one := canonicalTimeCutoff_int_one_and_supp.1
  hTimeCutoff_supp := canonicalTimeCutoff_int_one_and_supp.2
  spatialCutoffSeq := canonicalSpatialCutoffSeq
  hSpatialCutoff_plateau := canonicalSpatialCutoffSeq_plateau
  hPoincare_momentum_gen := poincare_momentum_gen_of_weak_tendsto jw1 hWeak

end StressSymmetryConservationAndMomentum

end

end Aperanton.RadialTwoPointAndStressWard4D
