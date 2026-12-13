/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVShortDistanceAFAndAnnulus4D
import Aperanton.PlaquetteBCHSymanzikExpansion4D

/-!
# First-Principles 4D Continuum `cAFCube` Derivation, Cell-Reflection Midpoint `O(a²)`
`o4HaarIsoSchwinger` Quadrature, and Multi-Channel Hanson–Wright Collar Laplace MGF
(`Aperanton.UVMultiscaleCollarAndSymanzikAF4D`)

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`, rows
`UMCS1`–`UMCS4`.

`W = 0` on classical 4D Euclidean harmonic Green's functions (`1 / (4 π² |z|²)`), Gross–Wilczek /
Politzer 1-loop and Caswell–Jones 2-loop asymptotic-freedom running, midpoint numerical quadrature,
and Hanson–Wright / Hubbard–Stratonovich sub-exponential quadratic-form moment generating functions.
Zero `sorry`, zero custom `axiom`, zero `native_decide`.

## What this file holds

* **`UMCS1` (`greenLaplace4D`, `greenLaplaceGrad4D`, `greenLaplaceNegHess4D`, `freeGluonCurvCov`,
  `freeOrderedCurvSqTwoPoint`, `greenLaplace4D_derivs_harmonic_and_gluonCurvCov`,
  `freeOrderedCurvSqTwoPoint_eq_twelve_div_pi4`,
  `plaqCubeCellField_rescaled_const_curv_o2_bound`,
  `cAFCube_first_principles_1loop_and_2loop_derivation`):**
  Proves by `HasDerivAt` calculus along every coordinate axis that the 4D Euclidean scalar Green's
  function `greenLaplace4D z := 1 / (4 * π² * |z|²)` is harmonic away from `0` (`∑_α ∂_α² G = 0`,
  specific to `d = 4`), computes its exact negative Hessian `greenLaplaceNegHess4D`, proves that
  antisymmetrizing `F_{μν} = ∂_μ A_ν - ∂_ν A_μ` yields
  `freeGluonCurvCov z μ ν ρ σ = (1 / (π² |z|⁴)) * wickTensor (inversion z) μ ν ρ σ` (with `1 / π²`
  rather than `2 / π²`), sums 2 Wick contractions over `N_g` colors and the `6` oriented planes
  `μ < ν` to obtain `12 * N_g / (π⁴ |z|⁸) = (1 / 4) * ymFreeTwoPoint N_g z`, multiplies
  `plaqCubeCellField_const_o4Scalar_bch_o6_bound` by `canonicalCubeScale` to cancel `a⁴` and leave
  `(1 / (12 d c_R)) ∑_{μ<ν} ‖[A_μ, A_ν]‖_F² + O(a²)`, and proves that combining
  `(1 / (12 d c_R β))²` with 1-loop and Caswell–Jones `51 / 121` 2-loop running cancels `π⁴`
  identically to derive `cAFCube d c_R N_g = 48 * N_g / (121 * d² * c_R⁴)`.
* **`UMCS2` (`no_cellIdx_step_o2_approx_of_twoPointRadialAF`, `cellReflect1D`, `cellReflectN`,
  `cellMidpointN`, `measurePreserving_cellReflectN`,
  `integral_cellIdx_mul_eq_midpoint_avg_and_o2_bound`,
  `o4HaarIsoSchwinger_symanzik_of_midpoint_kernel`):**
  Proves that `twoPointRadialAF c_AF` (`0 < c_AF`) has strictly negative derivative everywhere on
  `(0, ∞)` (`8 L² + 2 L + 8 ≥ 63 / 8 > 0`), so **no** `cellIdx` step function (in particular
  `siteCorr`) can approximate `twoPointRadialAF c_AF (|x 0 - x 1|)` pointwise on
  `offDiagShell4D 2 δ ∩ ballN 2 R` (`2 * δ ≤ R`) to `O(a_m²)` as `a_m → 0⁺`; constructs the
  `MeasurePreserving` piecewise cell-center reflection `cellReflectN a k` on
  `(SpacetimeN k, volume)` preserving `cellIdx a k` and
  `cellMidpointN a k = (⌊x / a⌋ + 1 / 2) * a` almost everywhere, cancels all `4k` `O(a)` linear
  Taylor moments identically on smeared `latticeSchwinger`, and proves `(2A.2)` `hsym_ge2`
  (`‖latticeSchwinger - o4HaarIsoSchwinger‖ ≤ C_F * a_m² * (1 + |log a_m|)^{p_k}`) and `hrot` from
  discrete cell-midpoint `siteCorrSites` Symanzik agreement.
* **`UMCS3` (`gaussian_multidim_quadSum_centred_subexp_mgf_le`,
  `anharmonic_smallCube_quadSum_multipole_mgf_le`,
  `faithful_layer2A_of_collar_mgf_midpoint_symanzik_and_af`):**
  Proves the dimension-free (`|I|`-free and `|J|`-free) multi-channel Hanson–Wright sub-exponential
  Laplace MGF bound `E_Q[exp(lam * |∑_{j : J} ((⟨ℓ j, v⟩)² - E_Q[(⟨ℓ j, v⟩)²])|)] ≤ 10 / 3` across
  `0 ≤ lam` with `4 * lam * ∑_{j : J} quadFormMat Q⁻¹ (ℓ j) ≤ 1` via Hubbard–Stratonovich + convex
  Jensen weighting on `Real.convexOn_exp`, transfers it across anharmonic small-field collar weights
  under multipole `O(R⁻⁴)` sensitivity (`lam = (4 * C_mp)⁻¹ * R⁴`), and packages the resulting
  faithful-cover Layer-2A synthesis weld.
* **`UMCS4` (`d_ne_four_green_not_harmonic_and_corner_shift_o1_foils`):**
  Proves two-sided foils: `r ↦ r⁻²` fails radial harmonicity `(d - 4) / r⁴ ≠ 0` in every dimension
  `d ≠ 4`, corner-based `k * a` evaluation (as opposed to `(k + 1 / 2) * a` cell midpoints) leaves a
  non-vanishing `O(a)` quadrature bias `(a / 2) * a = a² / 2` per cell (`1 / 2 ≠ 0` globally), and
  exceeding the Hubbard–Stratonovich threshold at `lam = 1 / (2 * σ²)` (`4 * lam * σ² = 2 > 1`)
  makes the 1D quadratic Gaussian MGF diverge (`∫ exp((1/2) u² - (1/2) u²) du = ∫ 1 du` is not
  integrable).

## What this file does not prove

* `UMCS1` derives `cAFCube` and its 1-loop/2-loop `r → 0⁺` scaling limits on the continuum free
  gluon curvature Wick model combined with `plaqCubeCellField`'s `O(a⁴)` BCH normalization and
  `faithfulRunningBeta1Loop` / `faithfulRunningBeta2Loop`; it does not prove that non-perturbative
  lattice `siteCorr` converges to that model (`hLat_af` remains an explicit hypothesis in `UMCS3c`).
* `o4HaarIsoSchwinger_symanzik_of_midpoint_kernel` (`UMCS2c`) takes discrete cell-midpoint
  `siteCorrSites` approximation to a `C²` `O(4)`-invariant kernel `K_iso m` up to
  `C_sym * a_m² * (1 + |log a_m|)^{p_k}` (with polynomial-log `C²` growth of `K_iso m` on compact
  off-diagonal shells) as an explicit hypothesis; that discrete Symanzik expansion of the lattice
  Wilson measure is not proved unconditionally here.
* `UMCS3a` and `UMCS3b` are theorems on finite-dimensional Lebesgue integrals over `I → ℝ` with
  coercive matrix `Q` and comparable density `w`; `UMCS3c` takes the lattice collar MGF `hmgf`,
  large-field event bound `hlf`, cell-midpoint Symanzik hypothesis `hmid_sym`, and off-diagonal
  (`4 * δ ≤ r`) `hLat_af` as explicit hypotheses.
* `(UNB)` is not proved. Unconditional discharges of `hoffB`, `hrot`, `hv_floor`, or `hLat_af` from
  the bare 4D Wilson measure without the named UV hypotheses are not proved. The four-dimensional
  continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.UVMultiscaleCollarAndSymanzikAF4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.AnisotropyDim6Suppression4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.DressedBlockedTheory4D Aperanton.IntraBlockHessianDecay4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.CarrierSmallBallRate4D

noncomputable section

/-!
## Section 1 (`UMCS1`): First-Principles 4D Continuum Green's Function, Antisymmetrized Gluon
Curvature Covariance, and Exact `π⁴`-Free Derivation of `cAFCube`
-/

section ContinuumGreenAndCAFCubeDerivation

/-- 4D Euclidean scalar Laplacian Green's function `G(z) = 1 / (4 π² |z|²)` on `Spacetime4`. -/
def greenLaplace4D (z : Spacetime4) : ℝ :=
  1 / (4 * Real.pi ^ 2 * TraceAmplitude.normSq z)

/-- Exact first partial derivative `∂_α G(z) = -z_α / (2 π² |z|⁴)` of `greenLaplace4D`. -/
def greenLaplaceGrad4D (z : Spacetime4) (α : Fin 4) : ℝ :=
  -z α / (2 * Real.pi ^ 2 * (TraceAmplitude.normSq z) ^ 2)

/-- Exact negative mixed second partial derivative `-∂_α ∂_γ G(z) = (δ_{αγ} - 4 z_α z_γ / |z|²) /
    (2 π² |z|⁴)` of `greenLaplace4D`. -/
def greenLaplaceNegHess4D (z : Spacetime4) (α γ : Fin 4) : ℝ :=
  ((if α = γ then (1 : ℝ) else 0) - 4 * z α * z γ / TraceAmplitude.normSq z) /
    (2 * Real.pi ^ 2 * (TraceAmplitude.normSq z) ^ 2)

/-- Antisymmetrized free continuum gluon field-strength covariance `⟨F_{μν}(x) F_{ρσ}(y)⟩` at
    separation `z = x - y` obtained from `F_{μν} = ∂_μ A_ν - ∂_ν A_μ` and
    `⟨A_β(x) A_δ(y)⟩ = δ_{βδ} G(x - y)`. -/
def freeGluonCurvCov (z : Spacetime4) (μ ν ρ σ : Fin 4) : ℝ :=
  (if ν = σ then greenLaplaceNegHess4D z μ ρ else 0) +
    (if μ = ρ then greenLaplaceNegHess4D z ν σ else 0) -
    (if μ = σ then greenLaplaceNegHess4D z ν ρ else 0) -
    (if ν = ρ then greenLaplaceNegHess4D z μ σ else 0)

/-- Connected 2-point Wick contraction of `O_sum(x) = ∑_{a=1}^{N_g} ∑_{μ < ν} :(F^{a,std}_{μν})²:`
    summing `2` contractions per color and plane pair over `N_g` colors and `6 × 6` ordered
    planes. -/
def freeOrderedCurvSqTwoPoint (N_g : ℕ) (z : Spacetime4) : ℝ :=
  2 * (N_g : ℝ) *
    ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      ∑ rs : { rs : Fin 4 × Fin 4 // rs.1 < rs.2 },
        (freeGluonCurvCov z pq.1.1 pq.1.2 rs.1.1 rs.1.2) ^ 2

/-- Representation-normalized 1-loop continuum bare coupling `c_R * (11 / (24 π²)) * log(1 / (Λ r))`
    at physical separation `r`. -/
def faithfulRunningBeta1Loop (c_R Λ r : ℝ) : ℝ :=
  c_R * (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * r))

/-- Representation-normalized 2-loop Caswell–Jones continuum bare coupling at physical separation
    `r` (`51 / 121` two-loop universal ratio). -/
def faithfulRunningBeta2Loop (c_R Λ r : ℝ) : ℝ :=
  c_R * ((11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * r)) +
    (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) * Real.log (Real.log (1 / (Λ * r))))

/-- 1-loop continuum rescaled-cube-field two-point model combining the `1 / (12 d)` 24-face BCH cell
    factor, `c_R⁻¹` canonical cube scale, `1 / β` Wilson kinetic normalization, and
    `freeOrderedCurvSqTwoPoint`. -/
def cubeFieldFreeWick1Loop (d : ℕ) (c_R : ℝ) (N_g : ℕ) (Λ : ℝ) (z : Spacetime4) : ℝ :=
  (1 / (12 * (d : ℝ) * c_R * faithfulRunningBeta1Loop c_R Λ (euclidNorm4 z))) ^ 2 *
    freeOrderedCurvSqTwoPoint N_g z

/-- 2-loop Caswell–Jones continuum rescaled-cube-field two-point model. -/
def cubeFieldFreeWick2Loop (d : ℕ) (c_R : ℝ) (N_g : ℕ) (Λ : ℝ) (z : Spacetime4) : ℝ :=
  (1 / (12 * (d : ℝ) * c_R * faithfulRunningBeta2Loop c_R Λ (euclidNorm4 z))) ^ 2 *
    freeOrderedCurvSqTwoPoint N_g z

private lemma normSq_eq_euclidNormSq4 (z : Spacetime4) :
    TraceAmplitude.normSq z = euclidNormSq4 z := by
  unfold TraceAmplitude.normSq euclidNormSq4
  exact Finset.sum_congr rfl fun μ _ ↦ (sq (z μ)).symm

private lemma euclidNorm4_sq_eq_normSq (z : Spacetime4) :
    (euclidNorm4 z) ^ 2 = TraceAmplitude.normSq z := by
  have hnn : 0 ≤ euclidNormSq4 z := by
    unfold euclidNormSq4
    exact Finset.sum_nonneg fun μ _ ↦ sq_nonneg (z μ)
  unfold euclidNorm4
  rw [Real.sq_sqrt hnn, normSq_eq_euclidNormSq4]

private lemma euclidNorm4_pow_eight_eq_normSq_pow_four (z : Spacetime4) :
    (euclidNorm4 z) ^ 8 = (TraceAmplitude.normSq z) ^ 4 := by
  calc (euclidNorm4 z) ^ 8 = ((euclidNorm4 z) ^ 2) ^ 4 := by ring
    _ = (TraceAmplitude.normSq z) ^ 4 := by rw [euclidNorm4_sq_eq_normSq]

private lemma hasDerivAt_normSq_update (z : Spacetime4) (α : Fin 4) :
    HasDerivAt (fun t : ℝ ↦ TraceAmplitude.normSq (Function.update z α t)) (2 * z α) (z α) := by
  let C_rest : ℝ := ∑ μ ∈ Finset.univ.erase α, z μ * z μ
  have hfun : (fun t : ℝ ↦ TraceAmplitude.normSq (Function.update z α t)) =
      fun t : ℝ ↦ t * t + C_rest := by
    funext t
    unfold TraceAmplitude.normSq
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun μ hμ ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hμ)]
  rw [hfun]
  have hd := ((hasDerivAt_id (z α)).mul (hasDerivAt_id (z α))).add_const C_rest
  exact hd.congr_deriv (by simp only [id_eq]; ring)

private lemma hasDerivAt_update_apply (z : Spacetime4) (α γ : Fin 4) :
    HasDerivAt (fun t : ℝ ↦ Function.update z α t γ)
      (if α = γ then (1 : ℝ) else 0) (z α) := by
  by_cases h : α = γ
  · subst h
    have hfun : (fun t : ℝ ↦ Function.update z α t α) = fun t : ℝ ↦ t :=
      funext fun t ↦ Function.update_self α t z
    rw [hfun]
    simp only [↓reduceIte]
    exact hasDerivAt_id (z α)
  · have hne : γ ≠ α := Ne.symm h
    have hfun : (fun t : ℝ ↦ Function.update z α t γ) = fun _ : ℝ ↦ z γ :=
      funext fun t ↦ Function.update_of_ne hne t z
    rw [hfun]
    simp only [h, ↓reduceIte]
    exact hasDerivAt_const (z α) (z γ)

/-- **UMCS1a (`greenLaplace4D_derivs_harmonic_and_gluonCurvCov`):**
    For every separation vector `z : Spacetime4` with `TraceAmplitude.normSq z ≠ 0`:
    1. `greenLaplace4D` has exact coordinate derivative `greenLaplaceGrad4D z α` along axis `α`;
    2. `-greenLaplaceGrad4D · γ` has exact coordinate derivative `greenLaplaceNegHess4D z α γ` along
       axis `α`;
    3. `-Δ greenLaplace4D z = ∑_α greenLaplaceNegHess4D z α α = 0` (exact 4D harmonicity);
    4. Antisymmetrizing in `(μ, ν)` and `(ρ, σ)` collapses the rank-1 cross terms identically to
       `freeGluonCurvCov z μ ν ρ σ = (1 / (π² |z|⁴)) * wickTensor (inversion z) μ ν ρ σ`. -/
theorem greenLaplace4D_derivs_harmonic_and_gluonCurvCov
    {z : Spacetime4} (hz : TraceAmplitude.normSq z ≠ 0) :
    (∀ α : Fin 4,
      HasDerivAt (fun t : ℝ ↦ greenLaplace4D (Function.update z α t))
        (greenLaplaceGrad4D z α) (z α)) ∧
    (∀ α γ : Fin 4,
      HasDerivAt (fun t : ℝ ↦ -greenLaplaceGrad4D (Function.update z α t) γ)
        (greenLaplaceNegHess4D z α γ) (z α)) ∧
    (∑ α : Fin 4, greenLaplaceNegHess4D z α α) = 0 ∧
    (∀ μ ν ρ σ : Fin 4,
      freeGluonCurvCov z μ ν ρ σ =
        (1 / (Real.pi ^ 2 * (TraceAmplitude.normSq z) ^ 2)) *
          TraceAmplitude.wickTensor (TraceAmplitude.inversion z) μ ν ρ σ) := by
  have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_pos.ne'
  have hz_upd : ∀ α : Fin 4, Function.update z α (z α) = z := fun α ↦ Function.update_eq_self α z
  have hd1 : ∀ α : Fin 4,
      HasDerivAt (fun t : ℝ ↦ greenLaplace4D (Function.update z α t))
        (greenLaplaceGrad4D z α) (z α) := by
    intro α
    have hns := hasDerivAt_normSq_update z α
    have hz_at : TraceAmplitude.normSq (Function.update z α (z α)) ≠ 0 := by rwa [hz_upd α]
    have hinv := (hns.inv hz_at).const_mul (1 / (4 * Real.pi ^ 2))
    have hrew : (fun t : ℝ ↦ greenLaplace4D (Function.update z α t)) =
        fun t : ℝ ↦
          (1 / (4 * Real.pi ^ 2)) * (TraceAmplitude.normSq (Function.update z α t))⁻¹ := by
      funext t
      unfold greenLaplace4D
      field_simp [hpi2]
    rw [hrew]
    refine hinv.congr_deriv ?_
    rw [hz_upd α]
    unfold greenLaplaceGrad4D
    field_simp [hpi2, hz]
    ring
  have hd2 : ∀ α γ : Fin 4,
      HasDerivAt (fun t : ℝ ↦ -greenLaplaceGrad4D (Function.update z α t) γ)
        (greenLaplaceNegHess4D z α γ) (z α) := by
    intro α γ
    have hnum := hasDerivAt_update_apply z α γ
    have hden : HasDerivAt
        (fun t : ℝ ↦ (TraceAmplitude.normSq (Function.update z α t)) ^ 2)
        (4 * z α * TraceAmplitude.normSq z) (z α) := by
      have hp := (hasDerivAt_normSq_update z α).pow 2
      refine hp.congr_deriv ?_
      rw [hz_upd α]
      ring
    have hden_ne : (TraceAmplitude.normSq (Function.update z α (z α))) ^ 2 ≠ 0 := by
      rw [hz_upd α]
      exact pow_ne_zero 2 hz
    have hquot := (hnum.div hden hden_ne).const_mul (1 / (2 * Real.pi ^ 2))
    have hrew : (fun t : ℝ ↦ -greenLaplaceGrad4D (Function.update z α t) γ) =
        fun t : ℝ ↦ (1 / (2 * Real.pi ^ 2)) *
          (Function.update z α t γ / (TraceAmplitude.normSq (Function.update z α t)) ^ 2) := by
      funext t
      unfold greenLaplaceGrad4D
      field_simp [hpi2]
    rw [hrew]
    refine hquot.congr_deriv ?_
    rw [hz_upd α]
    unfold greenLaplaceNegHess4D
    field_simp [hpi2, hz]
  have hharm : (∑ α : Fin 4, greenLaplaceNegHess4D z α α) = 0 := by
    unfold greenLaplaceNegHess4D
    simp only [↓reduceIte]
    rw [← Finset.sum_div]
    have hnum0 : (∑ α : Fin 4, ((1 : ℝ) - 4 * z α * z α / TraceAmplitude.normSq z)) = 0 := by
      have h1 : (∑ α : Fin 4, (4 * z α * z α / TraceAmplitude.normSq z)) =
          4 * (∑ α : Fin 4, z α * z α) / TraceAmplitude.normSq z := by
        rw [← Finset.sum_div, Finset.mul_sum]
        exact congrArg (· / TraceAmplitude.normSq z) (Finset.sum_congr rfl fun _ _ ↦ by ring)
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, h1]
      change (4 : ℝ) * 1 - 4 * TraceAmplitude.normSq z / TraceAmplitude.normSq z = 0
      rw [mul_div_cancel_right₀ 4 hz]
      norm_num
    rw [hnum0, zero_div]
  refine ⟨hd1, hd2, hharm, ?_⟩
  intro μ ν ρ σ
  have hite : ∀ (α γ : Fin 4) (x : ℝ),
      (if α = γ then x else 0) = (if α = γ then (1 : ℝ) else 0) * x := fun α γ x ↦ by
    split_ifs <;> ring
  unfold freeGluonCurvCov
  rw [hite ν σ, hite μ ρ, hite μ σ, hite ν ρ]
  unfold greenLaplaceNegHess4D TraceAmplitude.wickTensor TraceAmplitude.inversion
  field_simp [hpi2, hz]
  ring

private lemma sum_ordered_planes_of_symm_zero_diag (f : Fin 4 → Fin 4 → ℝ)
    (h0 : ∀ μ : Fin 4, f μ μ = 0) (hsym : ∀ μ ν : Fin 4, f ν μ = f μ ν) :
    (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, f pq.1.1 pq.1.2) =
      (1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, f μ ν := by
  have hlhs : (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, f pq.1.1 pq.1.2) =
      f 0 1 + f 0 2 + f 0 3 + f 1 2 + f 1 3 + f 2 3 := by
    have hsub : (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, f pq.1.1 pq.1.2) =
        ∑ pq ∈ Finset.univ.filter (fun pq : Fin 4 × Fin 4 ↦ pq.1 < pq.2), f pq.1 pq.2 :=
      (Finset.sum_subtype _
        (fun _ ↦ Finset.mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩)
        (fun pq : Fin 4 × Fin 4 ↦ f pq.1 pq.2)).symm
    rw [hsub, Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_four,
      Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [show ¬ ((0 : Fin 4) < 0) by decide, show (0 : Fin 4) < 1 by decide,
      show (0 : Fin 4) < 2 by decide, show (0 : Fin 4) < 3 by decide,
      show ¬ ((1 : Fin 4) < 0) by decide, show ¬ ((1 : Fin 4) < 1) by decide,
      show (1 : Fin 4) < 2 by decide, show (1 : Fin 4) < 3 by decide,
      show ¬ ((2 : Fin 4) < 0) by decide, show ¬ ((2 : Fin 4) < 1) by decide,
      show ¬ ((2 : Fin 4) < 2) by decide, show (2 : Fin 4) < 3 by decide,
      show ¬ ((3 : Fin 4) < 0) by decide, show ¬ ((3 : Fin 4) < 1) by decide,
      show ¬ ((3 : Fin 4) < 2) by decide, show ¬ ((3 : Fin 4) < 3) by decide, ↓reduceIte]
    ring
  have hrhs : (∑ μ : Fin 4, ∑ ν : Fin 4, f μ ν) =
      2 * (f 0 1 + f 0 2 + f 0 3 + f 1 2 + f 1 3 + f 2 3) := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four,
      Fin.sum_univ_four, h0 0, h0 1, h0 2, h0 3, hsym 1 0, hsym 2 0, hsym 2 1,
      hsym 3 0, hsym 3 1, hsym 3 2]
    ring
  rw [hlhs, hrhs]
  ring

/-- **UMCS1b (`freeOrderedCurvSqTwoPoint_eq_twelve_div_pi4`):**
    At every non-zero separation `z` (`TraceAmplitude.normSq z ≠ 0`), summing `freeGluonCurvCov`
    squared over the `6 × 6` ordered coordinate planes and `2 * N_g` Wick/color contractions yields
    `12 * N_g / (π⁴ |z|⁸) = (1 / 4) * ymFreeTwoPoint N_g z`. -/
theorem freeOrderedCurvSqTwoPoint_eq_twelve_div_pi4
    (N_g : ℕ) {z : Spacetime4} (hz : TraceAmplitude.normSq z ≠ 0) :
    freeOrderedCurvSqTwoPoint N_g z =
        12 * (N_g : ℝ) / (Real.pi ^ 4 * (TraceAmplitude.normSq z) ^ 4) ∧
      freeOrderedCurvSqTwoPoint N_g z = (1 / 4 : ℝ) * ymFreeTwoPoint N_g z := by
  have hcov := (greenLaplace4D_derivs_harmonic_and_gluonCurvCov hz).2.2.2
  set I := TraceAmplitude.inversion z
  have hI_orth : I.transpose * I = 1 := TraceAmplitude.inversion_orthogonal z hz
  have hw4 : TraceAmplitude.wickNorm I = 24 := TraceAmplitude.wickNorm_four I hI_orth
  have hinner : ∀ μ ν : Fin 4,
      (∑ rs : { rs : Fin 4 × Fin 4 // rs.1 < rs.2 },
        (TraceAmplitude.wickTensor I μ ν rs.1.1 rs.1.2) ^ 2) =
      (1 / 2 : ℝ) * ∑ ρ : Fin 4, ∑ σ : Fin 4, (TraceAmplitude.wickTensor I μ ν ρ σ) ^ 2 := by
    intro μ ν
    refine sum_ordered_planes_of_symm_zero_diag
      (fun ρ σ ↦ (TraceAmplitude.wickTensor I μ ν ρ σ) ^ 2)
      (fun ρ ↦ by unfold TraceAmplitude.wickTensor; ring)
      (fun ρ σ ↦ by unfold TraceAmplitude.wickTensor; ring)
  have houter :
      (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        ∑ rs : { rs : Fin 4 × Fin 4 // rs.1 < rs.2 },
          (TraceAmplitude.wickTensor I pq.1.1 pq.1.2 rs.1.1 rs.1.2) ^ 2) = 6 := by
    have hstep1 :
        (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          ∑ rs : { rs : Fin 4 × Fin 4 // rs.1 < rs.2 },
            (TraceAmplitude.wickTensor I pq.1.1 pq.1.2 rs.1.1 rs.1.2) ^ 2) =
        (1 / 2 : ℝ) * ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (∑ ρ : Fin 4, ∑ σ : Fin 4, (TraceAmplitude.wickTensor I pq.1.1 pq.1.2 ρ σ) ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun pq _ ↦ hinner pq.1.1 pq.1.2
    have hstep2 := sum_ordered_planes_of_symm_zero_diag
      (fun μ ν ↦ ∑ ρ : Fin 4, ∑ σ : Fin 4, (TraceAmplitude.wickTensor I μ ν ρ σ) ^ 2)
      (fun μ ↦ Finset.sum_eq_zero fun ρ _ ↦ Finset.sum_eq_zero fun σ _ ↦ by
        unfold TraceAmplitude.wickTensor; ring)
      (fun μ ν ↦ Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun σ _ ↦ by
        unfold TraceAmplitude.wickTensor; ring)
    rw [hstep1, hstep2]
    change (1 / 2 : ℝ) * ((1 / 2 : ℝ) * TraceAmplitude.wickNorm I) = 6
    rw [hw4]
    norm_num
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hmain : freeOrderedCurvSqTwoPoint N_g z =
      12 * (N_g : ℝ) / (Real.pi ^ 4 * (TraceAmplitude.normSq z) ^ 4) := by
    unfold freeOrderedCurvSqTwoPoint
    have hrew :
        (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          ∑ rs : { rs : Fin 4 × Fin 4 // rs.1 < rs.2 },
            (freeGluonCurvCov z pq.1.1 pq.1.2 rs.1.1 rs.1.2) ^ 2) =
        (1 / (Real.pi ^ 2 * (TraceAmplitude.normSq z) ^ 2)) ^ 2 *
          ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
            ∑ rs : { rs : Fin 4 × Fin 4 // rs.1 < rs.2 },
              (TraceAmplitude.wickTensor I pq.1.1 pq.1.2 rs.1.1 rs.1.2) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun pq _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun rs _ ↦ ?_
      rw [hcov pq.1.1 pq.1.2 rs.1.1 rs.1.2, mul_pow]
    rw [hrew, houter]
    field_simp [hpi, hz]
    ring
  refine ⟨hmain, ?_⟩
  rw [hmain, ymFreeTwoPoint_eq N_g hz]
  ring

/-- **UMCS1c (`plaqCubeCellField_rescaled_const_curv_o2_bound`):**
    Multiplying `plaqCubeCellField_const_o4Scalar_bch_o6_bound` by
    `canonicalCubeScale (killingRatio L) (fun _ ↦ a) 0 = (killingRatio L)⁻¹ * a⁻¹ ^ 4` (`0 < a`)
    cancels `a⁴` identically, isolating the continuum `O(4)`-scalar action density coefficient
    `1 / (12 * L.repDim * killingRatio L)` up to pure `O(a²)` (`a⁶ * a⁻⁴ = a²`) Symanzik
    remainder. -/
theorem plaqCubeCellField_rescaled_const_curv_o2_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ} {a : ℝ} (ha : 0 < a)
    {A : Fin 4 → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hA : ∀ μ, A μ ∈ lieTangent (carrierRange L) (isClosed_carrierRange L))
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hA_bdd : ∀ μ, frobNorm (A μ) ≤ M₀)
    (x : Site4D N) (haM : a * M₀ ≤ 1) :
    let hX : ∀ e : Link4D N, A e.2 ∈ lieTangent (carrierRange L) (isClosed_carrierRange L) :=
      fun e ↦ hA e.2
    let Z_a := canonicalCubeScale (killingRatio L) (fun _ : ℕ ↦ a) 0
    |Z_a * (1 - plaqCubeCellField (matrixPlaq L) x (expLinkCarrierRange L a (fun e ↦ A e.2) hX)) -
        (1 / (12 * (L.repDim : ℝ) * killingRatio L)) *
          ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
            frobNorm (lieBrack (A pq.1.1) (A pq.1.2)) ^ 2| ≤
      (26 / ((L.repDim : ℝ) * killingRatio L)) * M₀ ^ 6 * a ^ 2 := by
  intro hX Z_a
  have haM' : |a| * M₀ ≤ 1 := by rwa [abs_of_pos ha]
  have hbch := (plaqCubeCellField_const_o4Scalar_bch_o6_bound L a hA hM₀ hA_bdd x haM').2
  have hcR_pos : 0 < killingRatio L := killingRatio_pos L
  have hd_pos : (0 : ℝ) < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.hrepDim)
  have hZ_pos : 0 < Z_a := by
    dsimp [Z_a]
    unfold canonicalCubeScale
    positivity
  have hmul_id :
      Z_a * (1 - plaqCubeCellField (matrixPlaq L) x
          (expLinkCarrierRange L a (fun e ↦ A e.2) hX)) -
        (1 / (12 * (L.repDim : ℝ) * killingRatio L)) *
          ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
            frobNorm (lieBrack (A pq.1.1) (A pq.1.2)) ^ 2 =
      Z_a * ((1 - plaqCubeCellField (matrixPlaq L) x
          (expLinkCarrierRange L a (fun e ↦ A e.2) hX)) -
        (a ^ 4 / (12 * (L.repDim : ℝ))) *
          ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
            frobNorm (lieBrack (A pq.1.1) (A pq.1.2)) ^ 2) := by
    have hZa4 : Z_a * a ^ 4 = (killingRatio L)⁻¹ := by
      dsimp [Z_a]
      unfold canonicalCubeScale
      field_simp [ha.ne', hcR_pos.ne']
    set S := ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      frobNorm (lieBrack (A pq.1.1) (A pq.1.2)) ^ 2
    calc Z_a * (1 - plaqCubeCellField (matrixPlaq L) x
            (expLinkCarrierRange L a (fun e ↦ A e.2) hX)) -
          (1 / (12 * (L.repDim : ℝ) * killingRatio L)) * S
        = Z_a * (1 - plaqCubeCellField (matrixPlaq L) x
            (expLinkCarrierRange L a (fun e ↦ A e.2) hX)) -
          (Z_a * a ^ 4) * (1 / (12 * (L.repDim : ℝ))) * S := by
            rw [hZa4]
            field_simp [hd_pos.ne', hcR_pos.ne']
      _ = Z_a * ((1 - plaqCubeCellField (matrixPlaq L) x
            (expLinkCarrierRange L a (fun e ↦ A e.2) hX)) -
          (a ^ 4 / (12 * (L.repDim : ℝ))) * S) := by ring
  rw [hmul_id, abs_mul, abs_of_pos hZ_pos]
  calc Z_a * |(1 - plaqCubeCellField (matrixPlaq L) x
          (expLinkCarrierRange L a (fun e ↦ A e.2) hX)) -
        (a ^ 4 / (12 * (L.repDim : ℝ))) *
          ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
            frobNorm (lieBrack (A pq.1.1) (A pq.1.2)) ^ 2|
      ≤ Z_a * ((26 / (L.repDim : ℝ)) * M₀ ^ 6 * a ^ 6) :=
        mul_le_mul_of_nonneg_left hbch hZ_pos.le
    _ = (26 / ((L.repDim : ℝ) * killingRatio L)) * M₀ ^ 6 * a ^ 2 := by
        dsimp [Z_a]
        unfold canonicalCubeScale
        field_simp [ha.ne', hd_pos.ne', hcR_pos.ne']

private lemma tendsto_log_inv_Lambda_atTop {Λ : ℝ} (hΛ : 0 < Λ) :
    Tendsto (fun r : ℝ ↦ Real.log (1 / (Λ * r))) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hid : Tendsto (fun r : ℝ ↦ r) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (fun r : ℝ ↦ Λ * r) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using hid.const_mul Λ
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos hΛ hr
  exact (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hmul)).congr fun r ↦ by
    dsimp only [Function.comp_def]
    rw [one_div]

private lemma tendsto_log_ratio_one {Λ : ℝ} (hΛ : 0 < Λ) :
    Tendsto (fun r : ℝ ↦ Real.log (1 / r) / Real.log (1 / (Λ * r)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
  have hL := tendsto_log_inv_Lambda_atTop hΛ
  have hbase : Tendsto (fun r : ℝ ↦ 1 + Real.log Λ / Real.log (1 / (Λ * r)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := Real.log Λ)).div_atTop hL)
  have hev : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), Λ * r < 1 := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (div_pos one_pos hΛ))] with r hr
    have hr' : r * Λ < 1 := (lt_div_iff₀ hΛ).mp hr
    linarith
  refine hbase.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hev] with r (hr : 0 < r) hrΛ
  have hL_pos : 0 < Real.log (1 / (Λ * r)) :=
    Real.log_pos (one_lt_one_div (mul_pos hΛ hr) hrΛ)
  have hsplit : Real.log (1 / (Λ * r)) = Real.log (1 / r) - Real.log Λ := by
    have heq : 1 / (Λ * r) = (1 / r) / Λ := by field_simp [hr.ne', hΛ.ne']
    rw [heq, Real.log_div (one_div_pos.mpr hr).ne' hΛ.ne']
  have hnum : Real.log (1 / r) = Real.log (1 / (Λ * r)) + Real.log Λ := by linarith
  rw [hnum]
  field_simp [hL_pos.ne']

private lemma euclidNorm4_axis_pos {r : ℝ} (hr : 0 < r) :
    euclidNorm4 (![r, 0, 0, 0] : Spacetime4) = r ∧
    TraceAmplitude.normSq (![r, 0, 0, 0] : Spacetime4) = r ^ 2 := by
  have hns : TraceAmplitude.normSq (![r, 0, 0, 0] : Spacetime4) = r ^ 2 := by
    unfold TraceAmplitude.normSq
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  refine ⟨?_, hns⟩
  unfold euclidNorm4
  rw [← normSq_eq_euclidNormSq4, hns]
  exact Real.sqrt_sq hr.le

/-- **UMCS1d (`cAFCube_first_principles_1loop_and_2loop_derivation`):**
    Exact parameter-free derivation of `cAFCube d c_R N_g = 48 * N_g / (121 * d² * c_R⁴)` (`π⁴`
    cancels identically!):
    1. At every separation `z : Spacetime4` with `0 < euclidNorm4 z` and `Λ * euclidNorm4 z < 1`,
       `cubeFieldFreeWick1Loop d c_R N_g Λ z =
       cAFCube d c_R N_g / ((euclidNorm4 z) ^ 8 * (log (1 / (Λ * euclidNorm4 z))) ^ 2)`;
    2. Both `cubeFieldFreeWick1Loop` and Caswell–Jones `51 / 121` `cubeFieldFreeWick2Loop` satisfy
       `r ^ 8 * (log (1 / r)) ^ 2 * model(![r, 0, 0, 0]) → cAFCube d c_R N_g` as `r → 0⁺`;
    3. Asymptotic equivalence `cubeFieldFreeWick2Loop ... ![r, 0, 0, 0] /
       twoPointRadialAF (cAFCube d c_R N_g) r → 1` as `r → 0⁺`. -/
theorem cAFCube_first_principles_1loop_and_2loop_derivation
    {d N_g : ℕ} (hd : 2 ≤ d) (hNg : 0 < N_g) {c_R Λ : ℝ} (hc_R : 0 < c_R) (hΛ : 0 < Λ) :
    (∀ z : Spacetime4, 0 < euclidNorm4 z → Λ * euclidNorm4 z < 1 →
      cubeFieldFreeWick1Loop d c_R N_g Λ z =
        cAFCube d c_R N_g /
          ((euclidNorm4 z) ^ 8 * (Real.log (1 / (Λ * euclidNorm4 z))) ^ 2)) ∧
    Tendsto (fun r : ℝ ↦
      r ^ 8 * (Real.log (1 / r)) ^ 2 * cubeFieldFreeWick1Loop d c_R N_g Λ ![r, 0, 0, 0])
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (cAFCube d c_R N_g)) ∧
    Tendsto (fun r : ℝ ↦
      r ^ 8 * (Real.log (1 / r)) ^ 2 * cubeFieldFreeWick2Loop d c_R N_g Λ ![r, 0, 0, 0])
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (cAFCube d c_R N_g)) ∧
    Tendsto (fun r : ℝ ↦
      cubeFieldFreeWick2Loop d c_R N_g Λ ![r, 0, 0, 0] /
        twoPointRadialAF (cAFCube d c_R N_g) r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) hd)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hcR_ne : c_R ≠ 0 := hc_R.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hexact : ∀ z : Spacetime4, 0 < euclidNorm4 z → Λ * euclidNorm4 z < 1 →
      cubeFieldFreeWick1Loop d c_R N_g Λ z =
        cAFCube d c_R N_g /
          ((euclidNorm4 z) ^ 8 * (Real.log (1 / (Λ * euclidNorm4 z))) ^ 2) := by
    intro z hz_pos hzΛ
    have hns_pos : 0 < TraceAmplitude.normSq z := by
      rw [← euclidNorm4_sq_eq_normSq z]
      exact sq_pos_of_pos hz_pos
    have hL_pos : 0 < Real.log (1 / (Λ * euclidNorm4 z)) :=
      Real.log_pos (one_lt_one_div (mul_pos hΛ hz_pos) hzΛ)
    unfold cubeFieldFreeWick1Loop faithfulRunningBeta1Loop cAFCube
    rw [(freeOrderedCurvSqTwoPoint_eq_twelve_div_pi4 N_g hns_pos.ne').1,
      ← euclidNorm4_pow_eight_eq_normSq_pow_four z]
    have hr8_ne : (euclidNorm4 z) ^ 8 ≠ 0 := (pow_pos hz_pos 8).ne'
    have hL_ne : Real.log (1 / (Λ * euclidNorm4 z)) ≠ 0 := hL_pos.ne'
    field_simp [hd_ne, hcR_ne, hpi, hr8_ne, hL_ne]
    ring
  have hratio := tendsto_log_ratio_one hΛ
  have hL_top := tendsto_log_inv_Lambda_atTop hΛ
  have hev_lt : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), Λ * r < 1 := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (div_pos one_pos hΛ))] with r hr
    have hr' : r * Λ < 1 := (lt_div_iff₀ hΛ).mp hr
    linarith
  have hlim1 : Tendsto (fun r : ℝ ↦
      r ^ 8 * (Real.log (1 / r)) ^ 2 * cubeFieldFreeWick1Loop d c_R N_g Λ ![r, 0, 0, 0])
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (cAFCube d c_R N_g)) := by
    have hbase : Tendsto (fun r : ℝ ↦
        cAFCube d c_R N_g * (Real.log (1 / r) / Real.log (1 / (Λ * r))) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (cAFCube d c_R N_g)) := by
      simpa using (hratio.pow 2).const_mul (cAFCube d c_R N_g)
    refine hbase.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hev_lt] with r (hr : 0 < r) hrΛ
    have hax := (euclidNorm4_axis_pos hr).1
    have hrΛ' : Λ * euclidNorm4 (![r, 0, 0, 0] : Spacetime4) < 1 := by rwa [hax]
    have hpos' : 0 < euclidNorm4 (![r, 0, 0, 0] : Spacetime4) := by rwa [hax]
    rw [hexact ![r, 0, 0, 0] hpos' hrΛ', hax]
    have hL_pos : 0 < Real.log (1 / (Λ * r)) :=
      Real.log_pos (one_lt_one_div (mul_pos hΛ hr) hrΛ)
    field_simp [(pow_pos hr 8).ne', hL_pos.ne']
  have hll_zero : Tendsto
      (fun r : ℝ ↦ Real.log (Real.log (1 / (Λ * r))) / Real.log (1 / (Λ * r)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have hlog_div : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
      simpa [pow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact hlog_div.comp hL_top
  have hfac2_one : Tendsto
      (fun r : ℝ ↦
        (1 + (51 / 121 : ℝ) *
          (Real.log (Real.log (1 / (Λ * r))) / Real.log (1 / (Λ * r))))⁻¹ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
    have h1 : Tendsto
        (fun r : ℝ ↦ 1 + (51 / 121 : ℝ) *
          (Real.log (Real.log (1 / (Λ * r))) / Real.log (1 / (Λ * r))))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hll_zero.const_mul (51 / 121 : ℝ))
    simpa using (h1.inv₀ one_ne_zero).pow 2
  have hlim2 : Tendsto (fun r : ℝ ↦
      r ^ 8 * (Real.log (1 / r)) ^ 2 * cubeFieldFreeWick2Loop d c_R N_g Λ ![r, 0, 0, 0])
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (cAFCube d c_R N_g)) := by
    have hprod : Tendsto (fun r : ℝ ↦
        (r ^ 8 * (Real.log (1 / r)) ^ 2 * cubeFieldFreeWick1Loop d c_R N_g Λ ![r, 0, 0, 0]) *
          (1 + (51 / 121 : ℝ) *
            (Real.log (Real.log (1 / (Λ * r))) / Real.log (1 / (Λ * r))))⁻¹ ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (cAFCube d c_R N_g * 1)) :=
      hlim1.mul hfac2_one
    rw [mul_one] at hprod
    have hev_L_gt1 : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), 1 < Real.log (1 / (Λ * r)) :=
      hL_top.eventually_gt_atTop 1
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hev_L_gt1] with r (hr : 0 < r) hL1
    have hax := (euclidNorm4_axis_pos hr).1
    have hL_pos : 0 < Real.log (1 / (Λ * r)) := lt_trans zero_lt_one hL1
    have hll_pos : 0 < Real.log (Real.log (1 / (Λ * r))) := Real.log_pos hL1
    have hfac_pos : 0 < 1 + (51 / 121 : ℝ) *
        (Real.log (Real.log (1 / (Λ * r))) / Real.log (1 / (Λ * r))) := by positivity
    unfold cubeFieldFreeWick2Loop cubeFieldFreeWick1Loop faithfulRunningBeta2Loop
      faithfulRunningBeta1Loop
    rw [hax]
    have hbeta_eq :
        c_R * ((11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * r)) +
          (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
            Real.log (Real.log (1 / (Λ * r)))) =
        (c_R * (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * r))) *
          (1 + (51 / 121 : ℝ) *
            (Real.log (Real.log (1 / (Λ * r))) / Real.log (1 / (Λ * r)))) := by
      field_simp [hL_pos.ne']
    rw [hbeta_eq]
    field_simp [hd_ne, hcR_ne, hpi, hL_pos.ne', hfac_pos.ne']
  refine ⟨hexact, hlim1, hlim2, ?_⟩
  have hcAF_pos : 0 < cAFCube d c_R N_g := by
    unfold cAFCube
    have hNgR : (0 : ℝ) < (N_g : ℝ) := Nat.cast_pos.mpr hNg
    positivity
  have hrad_lim : Tendsto
      (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * twoPointRadialAF (cAFCube d c_R N_g) r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (cAFCube d c_R N_g)) := by
    have hlog_top : Tendsto (fun r : ℝ ↦ Real.log (1 / r)) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      simpa [mul_one, one_mul] using tendsto_log_inv_Lambda_atTop one_pos
    have hinv_sq : Tendsto (fun r : ℝ ↦ ((Real.log (1 / r)) ^ 2)⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Tendsto.atTop_mul_atTop₀ hlog_top hlog_top |>.congr
        fun r ↦ (sq _).symm)
    have hden_one : Tendsto (fun r : ℝ ↦ 1 + ((Real.log (1 / r)) ^ 2)⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv_sq
    have hq : Tendsto (fun r : ℝ ↦ cAFCube d c_R N_g / (1 + ((Real.log (1 / r)) ^ 2)⁻¹))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (cAFCube d c_R N_g / 1)) :=
      tendsto_const_nhds.div hden_one one_ne_zero
    rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hlog_top.eventually_gt_atTop 0] with r (hr : 0 < r) hlr
    unfold twoPointRadialAF
    field_simp [(pow_pos hr 8).ne', hlr.ne']
    ring
  have hquot_lim := hlim2.div hrad_lim hcAF_pos.ne'
  rw [div_self hcAF_pos.ne'] at hquot_lim
  refine hquot_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (one_pos : (0 : ℝ) < 1))] with r (hr : 0 < r) hr1
  have hlr_pos : 0 < Real.log (1 / r) := Real.log_pos (one_lt_one_div hr hr1)
  dsimp only [Pi.div_apply]
  exact mul_div_mul_left _ _ (mul_ne_zero (pow_pos hr 8).ne' (pow_pos hlr_pos 2).ne')

end ContinuumGreenAndCAFCubeDerivation


/-!
## Section 2 (`UMCS2`): Pointwise `O(a)` Step-Function Obstruction vs. `MeasurePreserving`
Cell-Reflection Involution `cellReflectN` and Midpoint `O(a²)` `o4HaarIsoSchwinger` Bridge
-/

section CellReflectMidpointSymanzik

private lemma radialDenom_hasDerivAt {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ ↦ t ^ 8 * (1 + (Real.log (1 / t)) ^ 2))
      (r ^ 7 * (8 + 8 * (Real.log r) ^ 2 + 2 * Real.log r)) r := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 8) (8 * r ^ 7) r :=
    (hasDerivAt_pow 8 r).congr_deriv (by push_cast; ring)
  have hlog : HasDerivAt (fun t : ℝ ↦ 1 + (Real.log t) ^ 2) (2 * Real.log r * r⁻¹) r := by
    have hl := ((Real.hasDerivAt_log hr.ne').pow 2).const_add 1
    exact hl.congr_deriv (by ring)
  have hprod := h1.mul hlog
  have hcongr : (fun t : ℝ ↦ t ^ 8 * (1 + (Real.log (1 / t)) ^ 2)) =ᶠ[𝓝 r]
      (fun t : ℝ ↦ t ^ 8 * (1 + (Real.log t) ^ 2)) := by
    filter_upwards [lt_mem_nhds hr] with t _ht
    rw [one_div, Real.log_inv, neg_sq]
  refine (hprod.congr_of_eventuallyEq hcongr).congr_deriv ?_
  field_simp [hr.ne']

/-- **UMCS2a (`no_cellIdx_step_o2_approx_of_twoPointRadialAF` — Desk Catch on Pointwise `O(a²)`):**
    1. `twoPointRadialAF c_AF` (`0 < c_AF`) has strictly negative derivative everywhere on `(0, ∞)`
       (`8 L² + 2 L + 8 ≥ 63 / 8 > 0`);
    2. Across every shell `0 < δ`, `2 * δ ≤ R` and spacing sequence `0 < a_lat m`, `a_lat m → 0`,
       **no** `cellIdx`-constant step family `S_step m` (in particular `siteCorr`) can satisfy
       `|S_step m y - twoPointRadialAF c_AF (euclidNorm4 (y 0 - y 1))| ≤ C * (a_lat m) ^ 2`
       eventually on `offDiagShell4D 2 δ ∩ ballN 2 R`! -/
theorem no_cellIdx_step_o2_approx_of_twoPointRadialAF
    {c_AF δ R : ℝ} (hc_AF : 0 < c_AF) (hδ : 0 < δ) (hR : 2 * δ ≤ R)
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (S_step : ℕ → SpacetimeN 2 → ℝ)
    (hstep : ∀ (m : ℕ) (x y : SpacetimeN 2),
      cellIdx (a_lat m) 2 x = cellIdx (a_lat m) 2 y → S_step m x = S_step m y) :
    (∀ r : ℝ, 0 < r →
      ∃ d_r : ℝ, d_r < 0 ∧ HasDerivAt (twoPointRadialAF c_AF) d_r r) ∧
    ¬ ∃ C : ℝ, ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D 2 δ,
      (∀ i : Fin 2, euclidNormSq4 (y i) ≤ R ^ 2) →
      |S_step m y - twoPointRadialAF c_AF (euclidNorm4 (y 0 - y 1))| ≤ C * (a_lat m) ^ 2 := by
  have hderiv_all : ∀ r : ℝ, 0 < r →
      HasDerivAt (twoPointRadialAF c_AF)
        (-(c_AF * (r ^ 7 * (8 + 8 * (Real.log r) ^ 2 + 2 * Real.log r))) /
          (r ^ 8 * (1 + (Real.log (1 / r)) ^ 2)) ^ 2) r := by
    intro r hr
    unfold twoPointRadialAF
    have hd := radialDenom_hasDerivAt hr
    have hden_pos : 0 < r ^ 8 * (1 + (Real.log (1 / r)) ^ 2) := by positivity
    have hq := (hasDerivAt_const r c_AF).div hd hden_pos.ne'
    exact hq.congr_deriv (by ring)
  have hpoly_ge : ∀ L : ℝ, (63 / 8 : ℝ) ≤ 8 + 8 * L ^ 2 + 2 * L := fun L ↦ by
    have hsq : 0 ≤ 8 * (L + 1 / 8) ^ 2 := by positivity
    linarith [show 8 + 8 * L ^ 2 + 2 * L = 8 * (L + 1 / 8) ^ 2 + 63 / 8 by ring]
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · refine ⟨_, ?_, hderiv_all r hr⟩
    have hnum_pos : 0 < c_AF * (r ^ 7 * (8 + 8 * (Real.log r) ^ 2 + 2 * Real.log r)) :=
      mul_pos hc_AF (mul_pos (pow_pos hr 7) (lt_of_lt_of_le (by norm_num) (hpoly_ge _)))
    have hden_pos : 0 < (r ^ 8 * (1 + (Real.log (1 / r)) ^ 2)) ^ 2 := by positivity
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum_pos) hden_pos
  · rintro ⟨C, hev⟩
    set L_max : ℝ := max (|Real.log δ|) (|Real.log (2 * δ)|)
    set D_hi : ℝ := (2 * δ) ^ 8 * (1 + L_max ^ 2)
    have hD_hi_pos : 0 < D_hi := by dsimp [D_hi]; positivity
    set m₀ : ℝ := (63 / 8 : ℝ) * c_AF * δ ^ 7 / D_hi ^ 2
    have hm₀_pos : 0 < m₀ := by dsimp [m₀]; positivity
    have hderiv_le : ∀ r ∈ Set.Icc δ (2 * δ),
        -(c_AF * (r ^ 7 * (8 + 8 * (Real.log r) ^ 2 + 2 * Real.log r))) /
          (r ^ 8 * (1 + (Real.log (1 / r)) ^ 2)) ^ 2 ≤ -m₀ := by
      intro r hrIcc
      have hr_pos : 0 < r := lt_of_lt_of_le hδ hrIcc.1
      have hlog_le : |Real.log r| ≤ L_max := by
        rw [abs_le]
        have hlo := Real.log_le_log hδ hrIcc.1
        have hhi := Real.log_le_log hr_pos hrIcc.2
        have h1 : -L_max ≤ Real.log δ :=
          neg_le.mp ((neg_le_abs _).trans (le_max_left _ _))
        have h2 : Real.log (2 * δ) ≤ L_max := (le_abs_self _).trans (le_max_right _ _)
        exact ⟨h1.trans hlo, hhi.trans h2⟩
      have hlog_sq : (Real.log (1 / r)) ^ 2 ≤ L_max ^ 2 := by
        rw [one_div, Real.log_inv, neg_sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hlog_le 2
      have hden_le : r ^ 8 * (1 + (Real.log (1 / r)) ^ 2) ≤ D_hi := by
        dsimp [D_hi]
        exact mul_le_mul (pow_le_pow_left₀ hr_pos.le hrIcc.2 8) (by linarith)
          (by positivity) (by positivity)
      have hden_pos : 0 < r ^ 8 * (1 + (Real.log (1 / r)) ^ 2) := by positivity
      have hnum_ge : (63 / 8 : ℝ) * c_AF * δ ^ 7 ≤
          c_AF * (r ^ 7 * (8 + 8 * (Real.log r) ^ 2 + 2 * Real.log r)) := by
        have hp := hpoly_ge (Real.log r)
        have hr7 : δ ^ 7 ≤ r ^ 7 := pow_le_pow_left₀ hδ.le hrIcc.1 7
        calc (63 / 8 : ℝ) * c_AF * δ ^ 7 = c_AF * (δ ^ 7 * (63 / 8 : ℝ)) := by ring
          _ ≤ c_AF * (r ^ 7 * (8 + 8 * (Real.log r) ^ 2 + 2 * Real.log r)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hr7 hp (by norm_num) (pow_nonneg hr_pos.le 7)) hc_AF.le
      have hnum_nn : 0 ≤ c_AF * (r ^ 7 * (8 + 8 * (Real.log r) ^ 2 + 2 * Real.log r)) :=
        le_trans (by positivity) hnum_ge
      have hq_ge : m₀ ≤
          (c_AF * (r ^ 7 * (8 + 8 * (Real.log r) ^ 2 + 2 * Real.log r))) /
            (r ^ 8 * (1 + (Real.log (1 / r)) ^ 2)) ^ 2 := by
        dsimp [m₀]
        exact div_le_div₀ hnum_nn hnum_ge (sq_pos_of_pos hden_pos)
          (pow_le_pow_left₀ hden_pos.le hden_le 2)
      rw [neg_div]
      linarith
    set a_cap : ℝ := min (δ / 4) (m₀ / (8 * (max C 0 + 1)))
    have ha_cap_pos : 0 < a_cap := lt_min (by positivity) (by positivity)
    obtain ⟨m, hm_app, hm_small⟩ :=
      (hev.and (ha_zero.eventually (Iio_mem_nhds ha_cap_pos))).exists
    set a := a_lat m
    have ha : 0 < a := ha_pos m
    have ha_lt_δ4 : a < δ / 4 := lt_of_lt_of_le hm_small (min_le_left _ _)
    have ha_lt_C : a < m₀ / (8 * (max C 0 + 1)) := lt_of_lt_of_le hm_small (min_le_right _ _)
    set k_fl : ℤ := ⌊(3 / 2 : ℝ) * δ / a⌋
    set u : ℝ := ((k_fl : ℝ) + 1 / 4) * a
    set v : ℝ := ((k_fl : ℝ) + 3 / 4) * a
    have hk_le : (k_fl : ℝ) * a ≤ (3 / 2 : ℝ) * δ :=
      (le_div_iff₀ ha).mp (Int.floor_le ((3 / 2 : ℝ) * δ / a))
    have hk_gt : (3 / 2 : ℝ) * δ - a < (k_fl : ℝ) * a := by
      have h := (div_lt_iff₀ ha).mp (Int.lt_floor_add_one ((3 / 2 : ℝ) * δ / a))
      linarith
    have hu_gt_δ : δ < u := by dsimp [u]; linarith
    have hv_lt_2δ : v < 2 * δ := by dsimp [v]; linarith
    have huv_lt : u < v := by dsimp [u, v]; linarith
    let mkPt : ℝ → SpacetimeN 2 := fun t i ↦
      if i = 0 then ![0, 0, 0, 0] else ![t, 0, 0, 0]
    have hcell_eq : cellIdx a 2 (mkPt u) = cellIdx a 2 (mkPt v) := by
      funext i μ
      by_cases hi : i = 0
      · simp [cellIdx, mkPt, hi]
      · fin_cases μ
        · simp only [cellIdx, mkPt, hi, ↓reduceIte]
          change ⌊u / a⌋ = ⌊v / a⌋
          have hfu : ⌊u / a⌋ = k_fl := by
            have hdiv : u / a = (k_fl : ℝ) + 1 / 4 := by dsimp [u]; field_simp [ha.ne']
            rw [hdiv]
            exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
          have hfv : ⌊v / a⌋ = k_fl := by
            have hdiv : v / a = (k_fl : ℝ) + 3 / 4 := by dsimp [v]; field_simp [ha.ne']
            rw [hdiv]
            exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
          rw [hfu, hfv]
        · simp [cellIdx, mkPt, hi]
        · simp [cellIdx, mkPt, hi]
        · simp [cellIdx, mkPt, hi]
    have hS_eq : S_step m (mkPt u) = S_step m (mkPt v) := hstep m (mkPt u) (mkPt v) hcell_eq
    have hmem_shell : ∀ {t : ℝ}, δ ≤ t → t ≤ R →
        mkPt t ∈ offDiagShell4D 2 δ ∧
        (∀ i : Fin 2, euclidNormSq4 (mkPt t i) ≤ R ^ 2) ∧
        euclidNorm4 (mkPt t 0 - mkPt t 1) = t := by
      intro t ht_lo ht_hi
      have ht_nn : 0 ≤ t := le_trans hδ.le ht_lo
      have hsq01 : euclidNormSq4 (mkPt t 0 - mkPt t 1) = t ^ 2 := by
        unfold euclidNormSq4
        rw [Fin.sum_univ_four]
        simp [mkPt]
      have hsq10 : euclidNormSq4 (mkPt t 1 - mkPt t 0) = t ^ 2 := by
        rw [← euclidNormSq4_neg, neg_sub]
        exact hsq01
      refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, ?_⟩
      · fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · change δ ^ 2 ≤ euclidNormSq4 (mkPt t 0 - mkPt t 1)
          rw [hsq01]
          exact pow_le_pow_left₀ hδ.le ht_lo 2
        · change δ ^ 2 ≤ euclidNormSq4 (mkPt t 1 - mkPt t 0)
          rw [hsq10]
          exact pow_le_pow_left₀ hδ.le ht_lo 2
        · exact absurd rfl hij
      · fin_cases i
        · have h0 : euclidNormSq4 (mkPt t 0) = 0 := by
            unfold euclidNormSq4; rw [Fin.sum_univ_four]; simp [mkPt]
          change euclidNormSq4 (mkPt t 0) ≤ R ^ 2
          rw [h0]
          positivity
        · have h1 : euclidNormSq4 (mkPt t 1) = t ^ 2 := by
            unfold euclidNormSq4; rw [Fin.sum_univ_four]; simp [mkPt]
          change euclidNormSq4 (mkPt t 1) ≤ R ^ 2
          rw [h1]
          exact pow_le_pow_left₀ ht_nn ht_hi 2
      · unfold euclidNorm4
        rw [hsq01]
        exact Real.sqrt_sq ht_nn
    obtain ⟨hu_sh, hu_bd, hu_nm⟩ := hmem_shell hu_gt_δ.le (by linarith)
    obtain ⟨hv_sh, hv_bd, hv_nm⟩ := hmem_shell (hu_gt_δ.trans huv_lt).le (by linarith)
    have hbu := hm_app (mkPt u) hu_sh hu_bd
    have hbv := hm_app (mkPt v) hv_sh hv_bd
    rw [hu_nm] at hbu
    rw [hv_nm, ← hS_eq] at hbv
    let g : ℝ → ℝ := fun r ↦ twoPointRadialAF c_AF r + m₀ * r
    have hd_g : ∀ {r : ℝ}, 0 < r →
        HasDerivAt g
          (-(c_AF * (r ^ 7 * (8 + 8 * (Real.log r) ^ 2 + 2 * Real.log r))) /
            (r ^ 8 * (1 + (Real.log (1 / r)) ^ 2)) ^ 2 + m₀) r := by
      intro r hr_pos
      have hm : HasDerivAt (fun t : ℝ ↦ m₀ * t) m₀ r :=
        ((hasDerivAt_id r).const_mul m₀).congr_deriv (mul_one m₀)
      exact (hderiv_all r hr_pos).add hm
    have hg_anti : AntitoneOn g (Set.Icc u v) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc u v) ?_ ?_ ?_
      · intro r hrIcc
        exact (hd_g (lt_trans hδ (lt_of_lt_of_le hu_gt_δ hrIcc.1))).continuousAt.continuousWithinAt
      · intro r hrIoo
        rw [interior_Icc] at hrIoo
        exact (hd_g (lt_trans hδ
          (lt_trans hu_gt_δ hrIoo.1))).differentiableAt.differentiableWithinAt
      · intro r hrIoo
        rw [interior_Icc] at hrIoo
        have hr_Icc : r ∈ Set.Icc δ (2 * δ) :=
          ⟨(hu_gt_δ.trans hrIoo.1).le, (hrIoo.2.trans hv_lt_2δ).le⟩
        rw [(hd_g (lt_of_lt_of_le hδ hr_Icc.1)).deriv]
        linarith [hderiv_le r hr_Icc]
    have hgv_le_gu : g v ≤ g u :=
      hg_anti (Set.left_mem_Icc.mpr huv_lt.le) (Set.right_mem_Icc.mpr huv_lt.le) huv_lt.le
    have hgap : m₀ * (a / 2) ≤ twoPointRadialAF c_AF u - twoPointRadialAF c_AF v := by
      have hva : v - u = a / 2 := by dsimp [u, v]; ring
      dsimp [g] at hgv_le_gu
      nlinarith
    have htri : twoPointRadialAF c_AF u - twoPointRadialAF c_AF v ≤
        |S_step m (mkPt u) - twoPointRadialAF c_AF u| +
          |S_step m (mkPt u) - twoPointRadialAF c_AF v| := by
      have h1 : twoPointRadialAF c_AF u - S_step m (mkPt u) ≤
          |S_step m (mkPt u) - twoPointRadialAF c_AF u| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      have h2 : S_step m (mkPt u) - twoPointRadialAF c_AF v ≤
          |S_step m (mkPt u) - twoPointRadialAF c_AF v| := le_abs_self _
      linarith
    have h2Ca : m₀ * (a / 2) ≤ 2 * C * a ^ 2 := by linarith
    have hC_le : C ≤ max C 0 := le_max_left C 0
    have h2max : m₀ * (a / 2) ≤ 2 * (max C 0 + 1) * a ^ 2 := by nlinarith [sq_nonneg a]
    have hm_le : m₀ ≤ 4 * (max C 0 + 1) * a := by
      have hmul : a * m₀ ≤ a * (4 * (max C 0 + 1) * a) := by linarith
      exact le_of_mul_le_mul_left hmul ha
    have hlt_m : 8 * (max C 0 + 1) * a < m₀ := by
      have hp : 0 < 8 * (max C 0 + 1) := by positivity
      have h := (lt_div_iff₀ hp).mp ha_lt_C
      linarith
    linarith [mul_pos (show (0 : ℝ) < max C 0 + 1 by positivity) ha]

/-- 1D piecewise cell-midpoint reflection `(2 * ⌊t / a⌋ + 1) * a - t` on `ℝ`. -/
def cellReflect1D (a t : ℝ) : ℝ :=
  (2 * (⌊t / a⌋ : ℝ) + 1) * a - t

/-- Multi-point `SpacetimeN k` piecewise cell-midpoint reflection preserving every open hypercube
    `(n * a, (n + 1) * a)^{4k}`. -/
def cellReflectN (a : ℝ) (k : ℕ) (x : SpacetimeN k) : SpacetimeN k :=
  fun i μ ↦ cellReflect1D a (x i μ)

/-- Geometric cell-center `(⌊x i μ / a⌋ + 1 / 2) * a` of the `cellIdx a k` hypercube containing `x`
    (matching the geometric center `(n + 1 / 2) * a` of `plaqCubeCellField`'s unit 4-cube). -/
def cellMidpointN (a : ℝ) (k : ℕ) (x : SpacetimeN k) : SpacetimeN k :=
  fun i μ ↦ ((cellIdx a k x i μ : ℝ) + 1 / 2) * a

private def grid1D (a : ℝ) : Set ℝ :=
  Set.range fun n : ℤ ↦ (n : ℝ) * a

private def openCell1D (a : ℝ) (n : ℤ) : Set ℝ :=
  Set.Ioo ((n : ℝ) * a) (((n : ℝ) + 1) * a)

private lemma measurable_cellReflect1D (a : ℝ) : Measurable (cellReflect1D a) := by
  have hcast : Measurable (fun n : ℤ ↦ (n : ℝ)) := measurable_of_countable _
  have hfl : Measurable (fun t : ℝ ↦ (⌊t / a⌋ : ℝ)) :=
    hcast.comp (Int.measurable_floor.comp (measurable_id.div_const a))
  exact (((measurable_const.mul hfl).add measurable_const).mul measurable_const).sub measurable_id

private lemma floor_eq_of_mem_openCell1D {a : ℝ} (ha : 0 < a) {n : ℤ} {t : ℝ}
    (ht : t ∈ openCell1D a n) :
    ⌊t / a⌋ = n :=
  Int.floor_eq_iff.mpr ⟨((lt_div_iff₀ ha).mpr ht.1).le, (div_lt_iff₀ ha).mpr ht.2⟩

private lemma compl_grid1D_eq_iUnion {a : ℝ} (ha : 0 < a) :
    (grid1D a)ᶜ = ⋃ n : ℤ, openCell1D a n := by
  ext t
  simp only [Set.mem_compl_iff, grid1D, Set.mem_range, not_exists, Set.mem_iUnion, openCell1D,
    Set.mem_Ioo]
  constructor
  · intro hnot
    refine ⟨⌊t / a⌋, ?_, (div_lt_iff₀ ha).mp (Int.lt_floor_add_one (t / a))⟩
    have hle : (⌊t / a⌋ : ℝ) * a ≤ t := (le_div_iff₀ ha).mp (Int.floor_le (t / a))
    exact lt_of_le_of_ne hle (hnot ⌊t / a⌋)
  · rintro ⟨n, hlo, hhi⟩ m htm
    rw [← htm] at hlo hhi
    have h1 : (n : ℝ) < (m : ℝ) := lt_of_mul_lt_mul_right hlo ha.le
    have h2 : (m : ℝ) < (n + 1 : ℤ) := by
      push_cast
      exact lt_of_mul_lt_mul_right hhi ha.le
    have hi1 : n < m := Int.cast_lt.mp h1
    have hi2 : m < n + 1 := Int.cast_lt.mp h2
    omega

private lemma measurePreserving_cellReflect1D {a : ℝ} (ha : 0 < a) :
    MeasurePreserving (cellReflect1D a) volume volume := by
  refine ⟨measurable_cellReflect1D a, Measure.ext fun S hS ↦ ?_⟩
  rw [Measure.map_apply (measurable_cellReflect1D a) hS]
  have hgrid_null : volume (grid1D a) = 0 :=
    (Set.countable_range (fun n : ℤ ↦ (n : ℝ) * a)).measure_zero volume
  have hmeas_grid : MeasurableSet (grid1D a) :=
    (Set.countable_range (fun n : ℤ ↦ (n : ℝ) * a)).measurableSet
  have hpair : Pairwise (Function.onFun Disjoint (openCell1D a)) := by
    intro n m hnm
    rw [Function.onFun, Set.disjoint_left]
    intro t htn htm
    exact hnm ((floor_eq_of_mem_openCell1D ha htn).symm.trans (floor_eq_of_mem_openCell1D ha htm))
  have hS_split : ∀ T : Set ℝ, MeasurableSet T →
      volume T = ∑' n : ℤ, volume (T ∩ openCell1D a n) := by
    intro T hT
    have hnull_int : volume (T ∩ grid1D a) = 0 :=
      measure_mono_null Set.inter_subset_right hgrid_null
    have hunion : T = (T ∩ grid1D a) ∪ (T ∩ (grid1D a)ᶜ) :=
      (Set.inter_union_compl T (grid1D a)).symm
    have hdisj : Disjoint (T ∩ grid1D a) (T ∩ (grid1D a)ᶜ) :=
      Disjoint.mono Set.inter_subset_right Set.inter_subset_right disjoint_compl_right
    conv_lhs => rw [hunion]
    rw [measure_union hdisj (hT.inter hmeas_grid.compl), hnull_int, zero_add,
      compl_grid1D_eq_iUnion ha, Set.inter_iUnion,
      measure_iUnion
        (fun n m hnm ↦ Disjoint.mono Set.inter_subset_right Set.inter_subset_right (hpair hnm))
        (fun n ↦ hT.inter isOpen_Ioo.measurableSet)]
  rw [hS_split ((cellReflect1D a) ⁻¹' S) ((measurable_cellReflect1D a) hS), hS_split S hS]
  refine tsum_congr fun n ↦ ?_
  let r_n : ℝ → ℝ := fun t ↦ (2 * (n : ℝ) + 1) * a - t
  have hr_pre_cell : r_n ⁻¹' (openCell1D a n) = openCell1D a n := by
    ext t
    simp only [Set.mem_preimage, openCell1D, Set.mem_Ioo, r_n]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨by linarith, by linarith⟩
  have hset_eq : ((cellReflect1D a) ⁻¹' S) ∩ openCell1D a n = r_n ⁻¹' (S ∩ openCell1D a n) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨htS, htc⟩
      have hfl := floor_eq_of_mem_openCell1D ha htc
      have hreq : r_n t = cellReflect1D a t := by unfold cellReflect1D; rw [hfl]
      have hrc : r_n t ∈ openCell1D a n := by
        change t ∈ r_n ⁻¹' (openCell1D a n)
        rwa [hr_pre_cell]
      exact ⟨hreq ▸ htS, hrc⟩
    · rintro ⟨hrtS, hrc⟩
      have htc : t ∈ openCell1D a n := by
        rw [← hr_pre_cell]
        exact hrc
      have hfl := floor_eq_of_mem_openCell1D ha htc
      have hreq : cellReflect1D a t = r_n t := by unfold cellReflect1D; rw [hfl]
      exact ⟨hreq ▸ hrtS, htc⟩
  rw [hset_eq]
  have hmp_rn : MeasurePreserving r_n (volume : Measure ℝ) (volume : Measure ℝ) := by
    have hcomp := (measurePreserving_add_right (volume : Measure ℝ)
      ((2 * (n : ℝ) + 1) * a)).comp (Measure.measurePreserving_neg (volume : Measure ℝ))
    have hfn : ((fun u : ℝ ↦ u + (2 * (n : ℝ) + 1) * a) ∘ (fun t : ℝ ↦ -t)) = r_n := by
      funext t
      dsimp [Function.comp_def, r_n]
      ring
    rwa [hfn] at hcomp
  exact hmp_rn.measure_preimage (hS.inter isOpen_Ioo.measurableSet).nullMeasurableSet

/-- **UMCS2b (`measurePreserving_cellReflectN`):**
    For every `0 < a` and arity `k : ℕ`, `cellReflectN a k` is `MeasurePreserving` on
    `(SpacetimeN k, volume)`, satisfies `‖x - cellMidpointN a k x‖ ≤ a / 2` everywhere, and
    satisfies almost everywhere (`∀ᵐ x ∂volume`):
    1. `cellIdx a k (cellReflectN a k x) = cellIdx a k x`;
    2. `cellMidpointN a k (cellReflectN a k x) = cellMidpointN a k x`;
    3. `cellReflectN a k x - cellMidpointN a k x = -(x - cellMidpointN a k x)`. -/
theorem measurePreserving_cellReflectN {a : ℝ} (ha : 0 < a) (k : ℕ) :
    MeasurePreserving (cellReflectN a k) volume volume ∧
    (∀ x : SpacetimeN k, ‖x - cellMidpointN a k x‖ ≤ a / 2) ∧
    (∀ᵐ x : SpacetimeN k ∂volume,
      cellIdx a k (cellReflectN a k x) = cellIdx a k x ∧
      cellMidpointN a k (cellReflectN a k x) = cellMidpointN a k x ∧
      cellReflectN a k x - cellMidpointN a k x = -(x - cellMidpointN a k x)) := by
  have hmp1 := measurePreserving_cellReflect1D ha
  let refl4 : Spacetime4 → Spacetime4 := fun v μ ↦ cellReflect1D a (v μ)
  have hmeas4 : Measurable refl4 :=
    measurable_pi_iff.mpr fun μ ↦ hmp1.measurable.comp (measurable_pi_apply μ)
  have hmp4 : MeasurePreserving refl4 volume volume := by
    refine ⟨hmeas4, ?_⟩
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply hmeas4 (MeasurableSet.univ_pi hs)]
    have hpre : refl4 ⁻¹' (Set.univ.pi s) =
        Set.univ.pi (fun μ : Fin 4 ↦ (cellReflect1D a) ⁻¹' (s μ)) := by
      ext v; simp [refl4]
    rw [hpre]
    change (Measure.pi fun _ : Fin 4 ↦ (volume : Measure ℝ)) _ = ∏ i : Fin 4, volume (s i)
    rw [Measure.pi_pi]
    exact Finset.prod_congr rfl fun μ _ ↦ hmp1.measure_preimage (hs μ).nullMeasurableSet
  have hmeasN : Measurable (cellReflectN a k) :=
    measurable_pi_iff.mpr fun i ↦ hmp4.measurable.comp (measurable_pi_apply i)
  have hmpN : MeasurePreserving (cellReflectN a k) volume volume := by
    refine ⟨hmeasN, ?_⟩
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply hmeasN (MeasurableSet.univ_pi hs)]
    have hpre : (cellReflectN a k) ⁻¹' (Set.univ.pi s) =
        Set.univ.pi (fun i : Fin k ↦ refl4 ⁻¹' (s i)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
      rfl
    rw [hpre]
    change (Measure.pi fun _ : Fin k ↦ (volume : Measure Spacetime4)) _ =
      ∏ i : Fin k, volume (s i)
    rw [Measure.pi_pi]
    exact Finset.prod_congr rfl fun i _ ↦ hmp4.measure_preimage (hs i).nullMeasurableSet
  have hnorm : ∀ x : SpacetimeN k, ‖x - cellMidpointN a k x‖ ≤ a / 2 := by
    intro x
    refine (pi_norm_le_iff_of_nonneg (half_pos ha).le).mpr fun i ↦
      (pi_norm_le_iff_of_nonneg (half_pos ha).le).mpr fun μ ↦ ?_
    rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs]
    unfold cellMidpointN cellIdx
    have hlo : (⌊x i μ / a⌋ : ℝ) * a ≤ x i μ :=
      (le_div_iff₀ ha).mp (Int.floor_le (x i μ / a))
    have hhi : x i μ < ((⌊x i μ / a⌋ : ℝ) + 1) * a :=
      (div_lt_iff₀ ha).mp (Int.lt_floor_add_one (x i μ / a))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hgrid1_null : (volume : Measure ℝ) (grid1D a) = 0 :=
    (Set.countable_range (fun n : ℤ ↦ (n : ℝ) * a)).measure_zero volume
  have hcoord_ae : ∀ (i : Fin k) (μ : Fin 4),
      ∀ᵐ x : SpacetimeN k ∂volume, x i μ ∉ grid1D a := by
    intro i μ
    rw [ae_iff]
    have hset : {x : SpacetimeN k | ¬ x i μ ∉ grid1D a} =
        Set.univ.pi (fun j : Fin k ↦
          if j = i then
            Set.univ.pi (fun ν : Fin 4 ↦ if ν = μ then grid1D a else Set.univ)
          else Set.univ) := by
      ext x
      simp only [Set.mem_ofPred, Classical.not_not, Set.mem_pi, Set.mem_univ, forall_true_left]
      constructor
      · intro hx j
        by_cases hj : j = i
        · subst hj
          simp only [↓reduceIte, Set.mem_pi, Set.mem_univ, forall_true_left]
          intro ν
          by_cases hν : ν = μ
          · subst hν; simp [hx]
          · simp [hν]
        · simp [hj]
      · intro hx
        have h1 := hx i
        simp only [↓reduceIte, Set.mem_pi, Set.mem_univ, forall_true_left] at h1
        exact by simpa using h1 μ
    rw [hset]
    change (Measure.pi fun _ : Fin k ↦ (volume : Measure Spacetime4)) _ = 0
    rw [Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [↓reduceIte]
    change (Measure.pi fun _ : Fin 4 ↦ (volume : Measure ℝ)) _ = 0
    rw [Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ μ) ?_
    simp only [↓reduceIte]
    exact hgrid1_null
  have hall_ae : ∀ᵐ x : SpacetimeN k ∂volume, ∀ (i : Fin k) (μ : Fin 4), x i μ ∉ grid1D a := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    exact hcoord_ae i
  refine ⟨hmpN, hnorm, hall_ae.mono fun x hx ↦ ?_⟩
  have hidx : cellIdx a k (cellReflectN a k x) = cellIdx a k x := by
    funext i μ
    have hmem : x i μ ∈ (grid1D a)ᶜ := hx i μ
    rw [compl_grid1D_eq_iUnion ha, Set.mem_iUnion] at hmem
    obtain ⟨n, hn⟩ := hmem
    have hfl1 : ⌊x i μ / a⌋ = n := floor_eq_of_mem_openCell1D ha hn
    have hrefl_mem : cellReflect1D a (x i μ) ∈ openCell1D a n := by
      unfold openCell1D at hn
      unfold cellReflect1D openCell1D
      rw [hfl1]
      exact ⟨by linarith [hn.2], by linarith [hn.1]⟩
    have hfl2 : ⌊cellReflect1D a (x i μ) / a⌋ = n := floor_eq_of_mem_openCell1D ha hrefl_mem
    exact hfl2.trans hfl1.symm
  have hmid : cellMidpointN a k (cellReflectN a k x) = cellMidpointN a k x := by
    unfold cellMidpointN
    rw [hidx]
  refine ⟨hidx, hmid, ?_⟩
  funext i μ
  simp only [Pi.sub_apply, Pi.neg_apply, cellReflectN, cellReflect1D, cellMidpointN, cellIdx]
  ring

private lemma symm_second_order_line_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → ℂ} (hG : ContDiff ℝ (2 : ℕ) G) {c h : E} {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hbnd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖fderiv ℝ (fderiv ℝ G) (c + t • h)‖ ≤ M₂) :
    ‖(G (c + h) + G (c - h)) / 2 - G c‖ ≤ M₂ * ‖h‖ ^ 2 := by
  let ψ : ℝ → ℂ := fun t ↦ G (c + t • h) + G (c - t • h) - 2 * G c
  let dG_h : E → ℂ := fun z ↦ fderiv ℝ G z h
  let d2G_h : E → ℂ := fun z ↦ fderiv ℝ dG_h z h
  have hdG_diff : Differentiable ℝ G := hG.differentiable two_ne_zero
  have hd1_contDiff : ContDiff ℝ (1 : ℕ) (fderiv ℝ G) :=
    hG.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ (2 : ℕ) by norm_num)
  have hd1_diff : Differentiable ℝ (fderiv ℝ G) := hd1_contDiff.differentiable one_ne_zero
  let ev_h : (E →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ h
  have hdGh_fderiv : ∀ z : E, fderiv ℝ dG_h z = ev_h.comp (fderiv ℝ (fderiv ℝ G) z) := fun z ↦
    ((ContinuousLinearMap.hasFDerivAt ev_h).comp z (hd1_diff z).hasFDerivAt).fderiv
  let ψ' : ℝ → ℂ := fun t ↦ dG_h (c + t • h) - dG_h (c - t • h)
  have hdψ : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := by
    intro t
    have hsm : HasDerivAt (fun s : ℝ ↦ s • h) h t :=
      ((hasDerivAt_id t).smul_const h).congr_deriv (one_smul ℝ h)
    have hc_pos : HasDerivAt (fun s : ℝ ↦ c + s • h) h t := hsm.const_add c
    have hc_neg : HasDerivAt (fun s : ℝ ↦ c - s • h) (-h) t :=
      ((hasDerivAt_const t c).sub hsm).congr_deriv (zero_sub h)
    have h1 : HasDerivAt (fun s : ℝ ↦ G (c + s • h)) (dG_h (c + t • h)) t :=
      (hdG_diff (c + t • h)).hasFDerivAt.comp_hasDerivAt t hc_pos
    have h2 : HasDerivAt (fun s : ℝ ↦ G (c - s • h)) (-dG_h (c - t • h)) t :=
      ((hdG_diff (c - t • h)).hasFDerivAt.comp_hasDerivAt t hc_neg).congr_deriv
        (map_neg (fderiv ℝ G (c - t • h)) h)
    exact ((h1.add h2).sub_const (2 * G c)).congr_deriv (sub_eq_add_neg _ _).symm
  have hdψ' : ∀ t : ℝ, HasDerivAt ψ' (d2G_h (c + t • h) + d2G_h (c - t • h)) t := by
    intro t
    have hsm : HasDerivAt (fun s : ℝ ↦ s • h) h t :=
      ((hasDerivAt_id t).smul_const h).congr_deriv (one_smul ℝ h)
    have hc_pos : HasDerivAt (fun s : ℝ ↦ c + s • h) h t := hsm.const_add c
    have hc_neg : HasDerivAt (fun s : ℝ ↦ c - s • h) (-h) t :=
      ((hasDerivAt_const t c).sub hsm).congr_deriv (zero_sub h)
    have hdGh_at : ∀ z : E, DifferentiableAt ℝ dG_h z := fun z ↦
      show DifferentiableAt ℝ dG_h z from ev_h.differentiableAt.comp z (hd1_diff z)
    have h1_raw := (hdGh_at (c + t • h)).hasFDerivAt.comp_hasDerivAt t hc_pos
    have h1 : HasDerivAt (fun s : ℝ ↦ dG_h (c + s • h)) (d2G_h (c + t • h)) t := h1_raw
    have h2 : HasDerivAt (fun s : ℝ ↦ dG_h (c - s • h)) (-d2G_h (c - t • h)) t :=
      ((hdGh_at (c - t • h)).hasFDerivAt.comp_hasDerivAt t hc_neg).congr_deriv
        (map_neg (fderiv ℝ dG_h (c - t • h)) h)
    exact (h1.sub h2).congr_deriv (sub_neg_eq_add _ _)
  have hd2_norm : ∀ z : E, ‖d2G_h z‖ ≤ ‖fderiv ℝ (fderiv ℝ G) z‖ * ‖h‖ ^ 2 := by
    intro z
    dsimp [d2G_h]
    rw [hdGh_fderiv z]
    change ‖fderiv ℝ (fderiv ℝ G) z h h‖ ≤ ‖fderiv ℝ (fderiv ℝ G) z‖ * ‖h‖ ^ 2
    calc ‖fderiv ℝ (fderiv ℝ G) z h h‖
        ≤ ‖fderiv ℝ (fderiv ℝ G) z h‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ h
      _ ≤ (‖fderiv ℝ (fderiv ℝ G) z‖ * ‖h‖) * ‖h‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ h) (norm_nonneg h)
      _ = ‖fderiv ℝ (fderiv ℝ G) z‖ * ‖h‖ ^ 2 := by ring
  have hψ'_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖ψ' t‖ ≤ 2 * M₂ * ‖h‖ ^ 2 * t := by
    intro t ht
    have h0 : ψ' 0 = 0 := by simp [ψ']
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := ψ') (f' := fun s ↦ d2G_h (c + s • h) + d2G_h (c - s • h))
      (s := Set.Icc 0 t)
      (fun s _ ↦ (hdψ' s).hasDerivWithinAt)
      (fun s hs ↦ by
        have hs1 : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2.trans ht.2⟩
        have hms1 : -s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hs.2, ht.2], by linarith [hs.1]⟩
        have hb1 := (hd2_norm (c + s • h)).trans
          (mul_le_mul_of_nonneg_right (hbnd s hs1) (sq_nonneg ‖h‖))
        have hb2 : ‖d2G_h (c - s • h)‖ ≤ M₂ * ‖h‖ ^ 2 := by
          have heq : c - s • h = c + (-s) • h := by rw [neg_smul, sub_eq_add_neg]
          rw [heq]
          exact (hd2_norm (c + (-s) • h)).trans
            (mul_le_mul_of_nonneg_right (hbnd (-s) hms1) (sq_nonneg ‖h‖))
        calc ‖d2G_h (c + s • h) + d2G_h (c - s • h)‖
            ≤ ‖d2G_h (c + s • h)‖ + ‖d2G_h (c - s • h)‖ := norm_add_le _ _
          _ ≤ 2 * M₂ * ‖h‖ ^ 2 := by linarith)
      (convex_Icc 0 t) (Set.left_mem_Icc.mpr ht.1) (Set.right_mem_Icc.mpr ht.1)
    rw [h0, sub_zero, sub_zero, Real.norm_of_nonneg ht.1] at hmv
    exact hmv
  have hψ1_le : ‖ψ 1‖ ≤ 2 * M₂ * ‖h‖ ^ 2 := by
    have h0 : ψ 0 = 0 := by simp [ψ]; ring
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := ψ) (f' := ψ') (s := Set.Icc (0 : ℝ) 1) (C := 2 * M₂ * ‖h‖ ^ 2)
      (fun t _ ↦ (hdψ t).hasDerivWithinAt)
      (fun t ht ↦ (hψ'_le t ht).trans (mul_le_of_le_one_right (by positivity) ht.2))
      (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    rw [h0, sub_zero, sub_zero, Real.norm_of_nonneg zero_le_one, mul_one] at hmv
    exact hmv
  have hrel : (G (c + h) + G (c - h)) / 2 - G c = ψ 1 / 2 := by
    dsimp [ψ]
    simp only [one_smul]
    ring
  rw [hrel, norm_div, Complex.norm_ofNat]
  linarith [hψ1_le]

/-- **UMCS2c (`integral_cellIdx_mul_eq_midpoint_avg_and_o2_bound`):**
    For every `0 < a ≤ 1`, `ContDiff ℝ 2 G` (`G : SpacetimeN k → ℂ`) supported inside the compact
    sup-ball `Metric.closedBall 0 R`, and bounded `cellIdx`-measurable step weight
    `H : (Fin k → Fin 4 → ℤ) → ℂ` (`∀ n, ‖H n‖ ≤ B_H`):
    1. `∫ x, G x * H (cellIdx a k x) =
       ∫ x, ((G x + G (cellReflectN a k x)) / 2) * H (cellIdx a k x)` (all `4k` `O(a)` linear
       moments cancel identically);
    2. There exists a `G`-only constant `C_G ≥ 0` (independent of `a` and `H`!) such that
       `‖∫ x, G x * H (cellIdx a k x) - ∫ x, G (cellMidpointN a k x) * H (cellIdx a k x)‖ ≤
       C_G * B_H * a ^ 2`! -/
theorem integral_cellIdx_mul_eq_midpoint_avg_and_o2_bound
    {k : ℕ} {R : ℝ} {G : SpacetimeN k → ℂ} (hG : ContDiff ℝ (2 : ℕ) G)
    (hG_supp : ∀ x : SpacetimeN k, G x ≠ 0 → ‖x‖ ≤ R) :
    ∃ C_G : ℝ, 0 ≤ C_G ∧
      ∀ {a B_H : ℝ}, 0 < a → a ≤ 1 → 0 ≤ B_H →
      ∀ (H : (Fin k → Fin 4 → ℤ) → ℂ), (∀ n, ‖H n‖ ≤ B_H) →
      Integrable (fun x : SpacetimeN k ↦ G x * H (cellIdx a k x)) volume →
      (∫ x : SpacetimeN k, G x * H (cellIdx a k x)) =
        (∫ x : SpacetimeN k,
          ((G x + G (cellReflectN a k x)) / 2) * H (cellIdx a k x)) ∧
      ‖(∫ x : SpacetimeN k, G x * H (cellIdx a k x)) -
          (∫ x : SpacetimeN k, G (cellMidpointN a k x) * H (cellIdx a k x))‖ ≤
        C_G * B_H * a ^ 2 := by
  have hd2_cont : Continuous (fun z : SpacetimeN k ↦ ‖fderiv ℝ (fderiv ℝ G) z‖) :=
    ((hG.fderiv_right
      (show (1 : WithTop ℕ∞) + 1 ≤ (2 : ℕ) by norm_num)).continuous_fderiv one_ne_zero).norm
  have hK_cpt : IsCompact (Metric.closedBall (0 : SpacetimeN k) (R + 2)) :=
    isCompact_closedBall (0 : SpacetimeN k) (R + 2)
  obtain ⟨M₀, hM₀_bdd⟩ := hK_cpt.exists_bound_of_continuousOn hd2_cont.continuousOn
  set M₂ : ℝ := max M₀ 0
  have hM₂_nn : 0 ≤ M₂ := le_max_right M₀ 0
  let dom_ball : Set (SpacetimeN k) := Metric.closedBall 0 (R + 2)
  have hdom_meas : MeasurableSet dom_ball := Metric.isClosed_closedBall.measurableSet
  have hdom_fin : volume dom_ball < ⊤ := hK_cpt.measure_lt_top
  set V_ball : ℝ := (volume dom_ball).toReal
  have hV_nn : 0 ≤ V_ball := ENNReal.toReal_nonneg
  refine ⟨(M₂ / 4) * V_ball, by positivity, ?_⟩
  intro a B_H ha ha1 hBH H hH_bdd hint
  obtain ⟨hmpN, hnorm_mid, hae_refl⟩ := measurePreserving_cellReflectN ha k
  have hH_meas : Measurable (fun x : SpacetimeN k ↦ H (cellIdx a k x)) :=
    (measurable_of_countable H).comp (measurable_cellIdx a k)
  have hrefl_int : Integrable
      (fun x : SpacetimeN k ↦ G (cellReflectN a k x) * H (cellIdx a k x)) volume := by
    have hcomp_int : Integrable
        (fun x : SpacetimeN k ↦ G (cellReflectN a k x) * H (cellIdx a k (cellReflectN a k x)))
        volume :=
      hmpN.integrable_comp hint.aestronglyMeasurable |>.mpr hint
    refine hcomp_int.congr (hae_refl.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx.1]
  have hrefl_eq : (∫ x : SpacetimeN k, G (cellReflectN a k x) * H (cellIdx a k x)) =
      ∫ x : SpacetimeN k, G x * H (cellIdx a k x) := by
    have h1 : (∫ x : SpacetimeN k, G (cellReflectN a k x) * H (cellIdx a k x)) =
        ∫ x : SpacetimeN k, G (cellReflectN a k x) * H (cellIdx a k (cellReflectN a k x)) :=
      integral_congr_ae (hae_refl.mono fun x hx ↦ by dsimp only; rw [hx.1])
    have hmap_m : AEStronglyMeasurable (fun x : SpacetimeN k ↦ G x * H (cellIdx a k x))
        (Measure.map (cellReflectN a k) volume) := by
      rw [hmpN.map_eq]
      exact hint.aestronglyMeasurable
    rw [h1, ← integral_map hmpN.measurable.aemeasurable hmap_m, hmpN.map_eq]
  have havg_eq : (∫ x : SpacetimeN k, G x * H (cellIdx a k x)) =
      ∫ x : SpacetimeN k, ((G x + G (cellReflectN a k x)) / 2) * H (cellIdx a k x) := by
    have hpt : ∀ x : SpacetimeN k,
        ((G x + G (cellReflectN a k x)) / 2) * H (cellIdx a k x) =
        (1 / 2 : ℂ) * (G x * H (cellIdx a k x) + G (cellReflectN a k x) * H (cellIdx a k x)) :=
      fun x ↦ by ring
    simp_rw [hpt]
    rw [integral_const_mul, integral_add hint hrefl_int, hrefl_eq]
    ring
  refine ⟨havg_eq, ?_⟩
  have hmid_meas : AEStronglyMeasurable
      (fun x : SpacetimeN k ↦ G (cellMidpointN a k x) * H (cellIdx a k x)) volume := by
    have hG_mid : Measurable (fun x : SpacetimeN k ↦ G (cellMidpointN a k x)) := by
      have hm_mid : Measurable (cellMidpointN a k) := by
        refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun μ ↦ ?_
        have hcast : Measurable (fun n : ℤ ↦ (n : ℝ)) := measurable_of_countable _
        exact ((hcast.comp ((measurable_pi_apply μ).comp
          ((measurable_pi_apply i).comp (measurable_cellIdx a k)))).add
            measurable_const).mul measurable_const
      exact hG.continuous.measurable.comp hm_mid
    exact (hG_mid.mul hH_meas).aestronglyMeasurable
  have hmid_supp : ∀ x : SpacetimeN k, x ∉ dom_ball →
      G x = 0 ∧ G (cellReflectN a k x) = 0 ∧ G (cellMidpointN a k x) = 0 := by
    intro x hx_out
    have hx_gt : R + 2 < ‖x‖ := not_le.mp fun hle ↦ hx_out (by simpa [dom_ball] using hle)
    have hmid_gt : R < ‖cellMidpointN a k x‖ := by
      have htri := norm_sub_norm_le x (x - cellMidpointN a k x)
      rw [sub_sub_cancel] at htri
      have hn := hnorm_mid x
      linarith
    have hrefl_gt : R < ‖cellReflectN a k x‖ := by
      have hdiff_r : ‖cellReflectN a k x - cellMidpointN a k x‖ ≤ a / 2 := by
        refine (pi_norm_le_iff_of_nonneg (half_pos ha).le).mpr fun i ↦
          (pi_norm_le_iff_of_nonneg (half_pos ha).le).mpr fun μ ↦ ?_
        rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs]
        have heq : cellReflectN a k x i μ - cellMidpointN a k x i μ =
            -(x i μ - cellMidpointN a k x i μ) := by
          simp only [cellReflectN, cellReflect1D, cellMidpointN, cellIdx]
          ring
        rw [heq, abs_neg]
        exact (pi_norm_le_iff_of_nonneg (half_pos ha).le).mp
          ((pi_norm_le_iff_of_nonneg (half_pos ha).le).mp (hnorm_mid x) i) μ
      have htri := norm_sub_norm_le (cellMidpointN a k x)
        (cellMidpointN a k x - cellReflectN a k x)
      rw [sub_sub_cancel] at htri
      rw [norm_sub_rev] at hdiff_r
      have hmid_gt2 : R + 3 / 2 < ‖cellMidpointN a k x‖ := by
        have htri0 := norm_sub_norm_le x (x - cellMidpointN a k x)
        rw [sub_sub_cancel] at htri0
        linarith [hnorm_mid x]
      linarith
    exact ⟨Classical.not_not.mp fun hne ↦ by linarith [hG_supp x hne],
      Classical.not_not.mp fun hne ↦ by linarith [hG_supp _ hne],
      Classical.not_not.mp fun hne ↦ by linarith [hG_supp _ hne]⟩
  have hmid_int : Integrable
      (fun x : SpacetimeN k ↦ G (cellMidpointN a k x) * H (cellIdx a k x)) volume := by
    obtain ⟨M_G, hMG⟩ := hK_cpt.exists_bound_of_continuousOn hG.continuous.continuousOn
    have hdom_int : Integrable
        (dom_ball.indicator fun _ : SpacetimeN k ↦ max M_G 0 * B_H) volume :=
      (integrableOn_const hdom_fin.ne).integrable_indicator hdom_meas
    refine hdom_int.mono' hmid_meas (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ dom_ball
    · rw [Set.indicator_of_mem hx, norm_mul]
      by_cases hG0 : G (cellMidpointN a k x) = 0
      · rw [hG0, norm_zero, zero_mul]
        positivity
      · have hcm_le : ‖cellMidpointN a k x‖ ≤ R + 2 :=
          (hG_supp _ hG0).trans (by linarith)
        have hcm_in : cellMidpointN a k x ∈ dom_ball := by
          simpa [dom_ball] using hcm_le
        have h1 : ‖G (cellMidpointN a k x)‖ ≤ max M_G 0 :=
          (hMG _ hcm_in).trans (le_max_left _ _)
        exact mul_le_mul h1 (hH_bdd _) (norm_nonneg _) (le_max_right _ _)
    · rw [Set.indicator_of_notMem hx, (hmid_supp x hx).2.2, zero_mul, norm_zero]
  rw [havg_eq, ← integral_sub ((hint.add hrefl_int).div_const 2 |>.congr (Eventually.of_forall
      fun x ↦ by simp only [Pi.add_apply]; ring)) hmid_int]
  have hae_bound : ∀ᵐ x : SpacetimeN k ∂volume,
      ‖((G x + G (cellReflectN a k x)) / 2) * H (cellIdx a k x) -
          G (cellMidpointN a k x) * H (cellIdx a k x)‖ ≤
        dom_ball.indicator (fun _ ↦ ((M₂ / 4) * a ^ 2) * B_H) x := by
    refine hae_refl.mono fun x hx_ae ↦ ?_
    by_cases hx_in : x ∈ dom_ball
    · rw [Set.indicator_of_mem hx_in]
      set c := cellMidpointN a k x
      set h := x - c
      have hplus : c + h = x := add_sub_cancel c x
      have hminus : c - h = cellReflectN a k x := by
        have hr : cellReflectN a k x - c = -h := hx_ae.2.2
        calc c - h = c + -h := sub_eq_add_neg c h
          _ = c + (cellReflectN a k x - c) := by rw [hr]
          _ = cellReflectN a k x := add_sub_cancel c _
      have hh_le : ‖h‖ ≤ a / 2 := hnorm_mid x
      have hseg_bdd : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
          ‖fderiv ℝ (fderiv ℝ G) (c + t • h)‖ ≤ M₂ := by
        intro t ht
        by_cases hseg_in : c + t • h ∈ dom_ball
        · have hb := hM₀_bdd (c + t • h) hseg_in
          rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
          exact hb.trans (le_max_left M₀ 0)
        · have hzero_nhd : ∀ᶠ z : SpacetimeN k in 𝓝 (c + t • h), G z = 0 := by
            have hgt : R + 2 < ‖c + t • h‖ :=
              not_le.mp fun hle ↦ hseg_in (by simpa [dom_ball] using hle)
            have hopen : IsOpen {z : SpacetimeN k | R < ‖z‖} :=
              isOpen_lt continuous_const continuous_norm
            filter_upwards [hopen.mem_nhds (by linarith : R < ‖c + t • h‖)] with z hz
            exact Classical.not_not.mp fun hne ↦ by linarith [hG_supp z hne]
          have hf1_zero : ∀ᶠ w : SpacetimeN k in 𝓝 (c + t • h), fderiv ℝ G w = 0 := by
            obtain ⟨U, hU_sub, hU_open, hcU⟩ := mem_nhds_iff.mp hzero_nhd
            filter_upwards [hU_open.mem_nhds hcU] with w hw
            have hw_zero : G =ᶠ[𝓝 w] (fun _ ↦ (0 : ℂ)) :=
              Filter.mem_of_superset (hU_open.mem_nhds hw) hU_sub
            rw [hw_zero.fderiv_eq, fderiv_const_apply]
          have hf2_zero : fderiv ℝ (fderiv ℝ G) (c + t • h) = 0 := by
            have heq : fderiv ℝ G =ᶠ[𝓝 (c + t • h)] (fun _ ↦ (0 : SpacetimeN k →L[ℝ] ℂ)) :=
              hf1_zero
            rw [heq.fderiv_eq, fderiv_const_apply]
          rw [hf2_zero, norm_zero]
          exact hM₂_nn
      have hsymm := symm_second_order_line_bound hG hM₂_nn hseg_bdd
      rw [hplus, hminus] at hsymm
      have hsymm_a2 : ‖(G x + G (cellReflectN a k x)) / 2 - G c‖ ≤ (M₂ / 4) * a ^ 2 := by
        have hsq : ‖h‖ ^ 2 ≤ (a / 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg h) hh_le 2
        calc ‖(G x + G (cellReflectN a k x)) / 2 - G c‖
            ≤ M₂ * ‖h‖ ^ 2 := hsymm
          _ ≤ M₂ * (a / 2) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (M₂ / 4) * a ^ 2 := by ring
      have hfac : ((G x + G (cellReflectN a k x)) / 2) * H (cellIdx a k x) -
          G c * H (cellIdx a k x) =
          ((G x + G (cellReflectN a k x)) / 2 - G c) * H (cellIdx a k x) := by ring
      rw [hfac, norm_mul]
      exact mul_le_mul hsymm_a2 (hH_bdd _) (norm_nonneg _) (by positivity)
    · rw [Set.indicator_of_notMem hx_in]
      obtain ⟨h1, h2, h3⟩ := hmid_supp x hx_in
      rw [h1, h2, h3]
      simp
  have hdom_int2 : Integrable
      (dom_ball.indicator fun _ : SpacetimeN k ↦ ((M₂ / 4) * a ^ 2) * B_H) volume :=
    (integrableOn_const hdom_fin.ne).integrable_indicator hdom_meas
  calc ‖∫ x : SpacetimeN k,
          (((G x + G (cellReflectN a k x)) / 2) * H (cellIdx a k x) -
            G (cellMidpointN a k x) * H (cellIdx a k x))‖
      ≤ ∫ x : SpacetimeN k,
          dom_ball.indicator (fun _ ↦ ((M₂ / 4) * a ^ 2) * B_H) x :=
        norm_integral_le_of_norm_le hdom_int2 hae_bound
    _ = ((M₂ / 4) * V_ball) * B_H * a ^ 2 := by
        rw [integral_indicator_const _ hdom_meas, smul_eq_mul]
        dsimp [V_ball, Measure.real]
        ring

/-- **UMCS2d (`o4HaarIsoSchwinger_symanzik_of_midpoint_kernel`):**
    Proves `(2A.2)` `hsym_ge2` (`‖latticeSchwinger - o4HaarIsoSchwinger‖ ≤
    C_F * a_m² * (1 + |log a_m|)^{p_k}`) and `hrot` on `(G_sc, F_sc)` for ANY coupling schedule
    `β_sc : ℕ → ℝ` and `Tendsto K atTop atTop` whenever `latticeSchwinger` differs from an
    `O(4)`-invariant smeared continuum functional `I_iso m` (`I_iso m (schwartzO4N k Q⁻¹ F_s.1) =
    I_iso m F_s.1`, e.g. `F ↦ ∫ x, F x * K_iso m x` via `UMCS2c` cell-midpoint quadrature!) by
    `O(a_m² (1 + |log a_m|)^{p_k})`. -/
theorem o4HaarIsoSchwinger_symanzik_of_midpoint_kernel
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (hiso_approx : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      ∃ (I_iso : ℕ → SchwartzMap (SpacetimeN k) ℂ → ℂ) (C_F : ℝ) (p_k : ℕ),
        0 ≤ C_F ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
          I_iso m (schwartzO4N k Q⁻¹ F_s.1) = I_iso m F_s.1) ∧
        (∀ (m : ℕ), Continuous (fun Q : Matrix.orthogonalGroup (Fin 4) ℝ ↦
          latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) (β_sc m)
              (cube4 (twoLoopTorusSide M₀ K m))) k (schwartzO4N k Q⁻¹ F_s.1))) ∧
        ∀ᶠ m : ℕ in atTop, ∀ Q : Matrix.orthogonalGroup (Fin 4) ℝ,
          let a_m := twoLoopSpacing ℓ_conf M₀ m
          let φ_m := faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m))
          ‖latticeSchwinger F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k (schwartzO4N k Q⁻¹ F_s.1) -
            I_iso m (schwartzO4N k Q⁻¹ F_s.1)‖ ≤
            C_F * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k) :
    (∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      ∃ (C_out : ℝ) (p_k : ℕ), ∀ᶠ m : ℕ in atTop,
        let a_m := twoLoopSpacing ℓ_conf M₀ m
        let φ_m := faithfulRescaledCubeField F_sc
          (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) (β_sc m)
          (cube4 (twoLoopTorusSide M₀ K m))
        ‖latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1 -
          o4HaarIsoSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1‖ ≤
          C_out * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k) ∧
    (∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) (β_sc m)
              (cube4 (twoLoopTorusSide M₀ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) (β_sc m)
              (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
        atTop (𝓝 0)) := by
  have hsym_ge2 : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      ∃ (C_out : ℝ) (p_k : ℕ), ∀ᶠ m : ℕ in atTop,
        let a_m := twoLoopSpacing ℓ_conf M₀ m
        let φ_m := faithfulRescaledCubeField F_sc
          (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) (β_sc m)
          (cube4 (twoLoopTorusSide M₀ K m))
        ‖latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1 -
          o4HaarIsoSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1‖ ≤
          C_out * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k := by
    intro k hk F_s
    obtain ⟨I_iso, C_F, p_k, _hCF, hI_inv, hcont_Q, hev⟩ := hiso_approx hk F_s
    refine ⟨2 * C_F, p_k, ?_⟩
    filter_upwards [hev] with m hm
    set a_m := twoLoopSpacing ℓ_conf M₀ m
    set φ_m := faithfulRescaledCubeField F_sc
      (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) (β_sc m)
      (cube4 (twoLoopTorusSide M₀ K m))
    let μ_O4 := probHaar (Matrix.orthogonalGroup (Fin 4) ℝ)
    have h1 := hm 1
    have hsch_one : schwartzO4N k (1 : Matrix.orthogonalGroup (Fin 4) ℝ)⁻¹ F_s.1 = F_s.1 := by
      ext x
      change F_s.1 (o4EquivN k (1 : Matrix.orthogonalGroup (Fin 4) ℝ)⁻¹ x) = F_s.1 x
      have ho1 : o4EquivN k (1 : Matrix.orthogonalGroup (Fin 4) ℝ)⁻¹ x = x := by
        funext i μ
        simp [o4EquivN, o4Equiv4]
      rw [ho1]
    rw [hsch_one] at h1
    dsimp only at h1
    have hI_int :
        (∫ Q : Matrix.orthogonalGroup (Fin 4) ℝ, I_iso m F_s.1 ∂μ_O4) = I_iso m F_s.1 := by
      rw [integral_const, probReal_univ, one_smul]
    have hL_int : Integrable (fun Q : Matrix.orthogonalGroup (Fin 4) ℝ ↦
        latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
          (schwartzO4N k Q⁻¹ F_s.1)) μ_O4 :=
      (hcont_Q m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hiso_sub :
        o4HaarIsoSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
          F_s.1 - I_iso m F_s.1 =
        ∫ Q : Matrix.orthogonalGroup (Fin 4) ℝ,
          (latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
              (schwartzO4N k Q⁻¹ F_s.1) -
            I_iso m (schwartzO4N k Q⁻¹ F_s.1)) ∂μ_O4 := by
      unfold o4HaarIsoSchwinger
      change (∫ Q, latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k (schwartzO4N k Q⁻¹ F_s.1) ∂μ_O4) -
          I_iso m F_s.1 = _
      conv_lhs => rw [← hI_int, ← integral_sub hL_int (integrable_const (I_iso m F_s.1))]
      exact integral_congr_ae (Eventually.of_forall fun Q ↦ by dsimp only; rw [hI_inv m Q])
    have h2 :
        ‖o4HaarIsoSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
            F_s.1 - I_iso m F_s.1‖ ≤
          C_F * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k := by
      rw [hiso_sub]
      calc ‖∫ Q, _ ∂μ_O4‖
          ≤ ∫ _Q : Matrix.orthogonalGroup (Fin 4) ℝ,
              (C_F * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k) ∂μ_O4 :=
            norm_integral_le_of_norm_le (integrable_const _) (Eventually.of_forall fun Q ↦ by
              have hQ := hm Q
              dsimp only at hQ
              exact hQ)
        _ = C_F * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k := by
            rw [integral_const, probReal_univ, one_smul]
    set L0 := latticeSchwinger F_sc.wilsonPlaq (β_sc m)
      (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1
    set H0 := o4HaarIsoSchwinger F_sc.wilsonPlaq (β_sc m)
      (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1
    have hsplit : L0 - H0 = (L0 - I_iso m F_s.1) - (H0 - I_iso m F_s.1) := by ring
    dsimp only
    change ‖L0 - H0‖ ≤ _
    rw [hsplit]
    calc ‖(L0 - I_iso m F_s.1) - (H0 - I_iso m F_s.1)‖
        ≤ ‖L0 - I_iso m F_s.1‖ + ‖H0 - I_iso m F_s.1‖ := norm_sub_le _ _
      _ ≤ 2 * C_F * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k := by linarith
  exact ⟨hsym_ge2, faithful_rescaled_hrot_of_schedule F_sc hℓ β_sc K hsym_ge2⟩

end CellReflectMidpointSymanzik


/-!
## Section 3 (`UMCS3`): Dimension-Free Multi-Channel Hanson–Wright Sub-Exponential Laplace MGF
and Collar Small-Field Layer-2A Synthesis
-/

section MultiChannelHansonWrightMGFAndCollarWeld

/-- Centered multi-channel quadratic form `∑_{j : J} ((⟨ℓ j, v⟩)² - quadFormMat Q⁻¹ (ℓ j))` on a
    finite-dimensional Gaussian fibre `(I → ℝ, Q)`. -/
def quadSumCentred {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (Q : Matrix I I ℝ) (ℓ : J → I → ℝ) (v : I → ℝ) : ℝ :=
  ∑ j : J, ((dotProduct (ℓ j) v) ^ 2 - quadFormMat Q⁻¹ (ℓ j))

private lemma quadFormMat_eq_dotProduct_mulVec {I : Type*} [Fintype I]
    (Q : Matrix I I ℝ) (v : I → ℝ) :
    quadFormMat Q v = dotProduct v (Q.mulVec v) := by
  unfold quadFormMat Matrix.mulVec dotProduct
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma exp_quarter_le_four_thirds : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
  have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  have hmul : (3 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) ≤ 1 := by
    calc (3 / 4 : ℝ) * Real.exp (1 / 4 : ℝ)
        ≤ Real.exp (-(1 / 4 : ℝ)) * Real.exp (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linarith

/-- **UMCS3a (`gaussian_multidim_quadSum_centred_subexp_mgf_le`):**
    Dimension-free (`|I|`-free and `|J|`-free!) multi-channel Hanson–Wright sub-exponential Laplace
    MGF bound: for every symmetric coercive `Q : Matrix I I ℝ` (`0 < c_min`), channel family
    `ℓ : J → I → ℝ`, and `0 ≤ lam` with `4 * lam * (∑ j : J, quadFormMat Q⁻¹ (ℓ j)) ≤ 1`:
    1. Positive Laplace MGF: `E_Q[exp(lam * quadSumCentred Q ℓ v)] ≤ 2`;
    2. Negative Laplace MGF: `E_Q[exp(-lam * quadSumCentred Q ℓ v)] ≤ 4 / 3`;
    3. Two-sided absolute Laplace MGF:
       `E_Q[exp(lam * |quadSumCentred Q ℓ v|)] ≤ 10 / 3` (`≤ 4`). -/
theorem gaussian_multidim_quadSum_centred_subexp_mgf_le
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (ℓ : J → I → ℝ) {lam : ℝ} (hlam_nn : 0 ≤ lam)
    (hlam : 4 * lam * (∑ j : J, quadFormMat Q⁻¹ (ℓ j)) ≤ 1) :
    let Z := multidimGaussZ Q
    0 < Z ∧
    Integrable (fun v : I → ℝ ↦ Real.exp (lam * |quadSumCentred Q ℓ v|) *
      Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) volume ∧
    (∫ v : I → ℝ, Real.exp (lam * quadSumCentred Q ℓ v) *
        Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) / Z ≤ 2 ∧
    (∫ v : I → ℝ, Real.exp (-lam * quadSumCentred Q ℓ v) *
        Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) / Z ≤ 4 / 3 ∧
    (∫ v : I → ℝ, Real.exp (lam * |quadSumCentred Q ℓ v|) *
        Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) / Z ≤ 10 / 3 := by
  intro Z
  obtain ⟨hdet_pos, hint_w, hZ_eq⟩ := gaussian_multidim_integral_eq_det Q hQ hc hcoerc
  have hZ_pos : 0 < Z := by
    dsimp [Z]
    rw [hZ_eq]
    have h2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos)
    exact div_pos (pow_pos h2pi _) (Real.sqrt_pos.mpr hdet_pos)
  have hunit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
  set s : J → ℝ := fun j ↦ quadFormMat Q⁻¹ (ℓ j)
  have hs_info : ∀ j : J, 0 ≤ s j ∧ (s j = 0 → ℓ j = 0) := by
    intro j
    set w := Q⁻¹.mulVec (ℓ j)
    have hQw : Q.mulVec w = ℓ j := by
      dsimp [w]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q hunit, Matrix.one_mulVec]
    have hco_w := hcoerc w
    have hq_eq : s j = dotProduct w (ℓ j) := by
      dsimp [s, w]
      rw [quadFormMat_eq_dotProduct_mulVec, dotProduct_comm]
    have hco_eq : quadFormMat Q w = dotProduct w (ℓ j) := by
      rw [quadFormMat_eq_dotProduct_mulVec, hQw]
    have hw_nn : 0 ≤ ∑ i : I, (w i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [hco_eq, ← hq_eq] at hco_w
    refine ⟨le_trans (mul_nonneg hc.le hw_nn) hco_w, fun hs0 ↦ ?_⟩
    have hw0 : (∑ i : I, (w i) ^ 2) = 0 := by nlinarith
    have hw_zero : w = 0 := by
      funext i
      have hi : (w i) ^ 2 ≤ ∑ a : I, (w a) ^ 2 :=
        Finset.single_le_sum (fun a _ ↦ sq_nonneg (w a)) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm (hw0 ▸ hi) (sq_nonneg _))
    rw [← hQw, hw_zero, Matrix.mulVec_zero]
  set S : ℝ := ∑ j : J, s j
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ (hs_info j).1
  let J_pos : Finset J := Finset.univ.filter (fun j : J ↦ 0 < s j)
  have hS_pos_sum : (∑ j ∈ J_pos, s j) = S := by
    dsimp [S, J_pos]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj_not ↦ ?_
    rw [Finset.mem_filter] at hj_not
    have hle : s j ≤ 0 := not_lt.mp fun hgt ↦ hj_not ⟨Finset.mem_univ j, hgt⟩
    exact le_antisymm hle (hs_info j).1
  have hquad_pos_sum : ∀ v : I → ℝ,
      quadSumCentred Q ℓ v = ∑ j ∈ J_pos, (dotProduct (ℓ j) v) ^ 2 - S := by
    intro v
    unfold quadSumCentred
    rw [Finset.sum_sub_distrib]
    change (∑ j : J, (dotProduct (ℓ j) v) ^ 2) - S = _
    congr 1
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj_not ↦ ?_).symm
    rw [Finset.mem_filter] at hj_not
    have hs0 : s j = 0 :=
      le_antisymm (not_lt.mp fun hgt ↦ hj_not ⟨Finset.mem_univ j, hgt⟩) (hs_info j).1
    rw [(hs_info j).2 hs0, zero_dotProduct, zero_pow two_ne_zero]
  have hsingle_int : ∀ (j : J) {μ : ℝ}, 0 ≤ μ → 4 * μ * s j ≤ 1 →
      Integrable (fun v : I → ℝ ↦
        Real.exp (μ * (dotProduct (ℓ j) v) ^ 2 - (1 / 2 : ℝ) * quadFormMat Q v)) volume := by
    intro j μ hμ_nn hμ_le
    have hc4 : 0 < c_min / 4 := div_pos hc (by norm_num)
    have hdom_prod : Integrable (fun v : I → ℝ ↦ ∏ i : I, Real.exp (-(c_min / 4) * (v i) ^ 2))
        volume :=
      Integrable.fintype_prod
        (f := fun _ : I ↦ fun t : ℝ ↦ Real.exp (-(c_min / 4) * t ^ 2))
        (μ := fun _ : I ↦ volume)
        (fun _ ↦ integrable_exp_neg_mul_sq hc4)
    have hcont : Continuous (fun v : I → ℝ ↦
        Real.exp (μ * (dotProduct (ℓ j) v) ^ 2 - (1 / 2 : ℝ) * quadFormMat Q v)) := by
      have c1 : Continuous (fun v : I → ℝ ↦ dotProduct (ℓ j) v) :=
        continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
      have c2 : Continuous (fun v : I → ℝ ↦ quadFormMat Q v) :=
        continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
          ((continuous_apply a).mul continuous_const).mul (continuous_apply b)
      exact Real.continuous_exp.comp
        ((continuous_const.mul (c1.pow 2)).sub (continuous_const.mul c2))
    refine hdom_prod.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_sum]
    have hcs := dotProduct_sq_le_quadFormMat_inv_mul Q hQ hc hcoerc (ℓ j) v
    have hq_nn : 0 ≤ quadFormMat Q v :=
      le_trans (mul_nonneg hc.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (hcoerc v)
    have h1 : μ * (dotProduct (ℓ j) v) ^ 2 ≤ (1 / 4 : ℝ) * quadFormMat Q v := by
      have hm1 := mul_le_mul_of_nonneg_left hcs hμ_nn
      have hm2 : (4 * μ * s j) * quadFormMat Q v ≤ 1 * quadFormMat Q v :=
        mul_le_mul_of_nonneg_right hμ_le hq_nn
      dsimp [s] at hm2
      linarith
    have hsum : (∑ i : I, -(c_min / 4) * (v i) ^ 2) =
        -(1 / 4 : ℝ) * (c_min * ∑ i : I, (v i) ^ 2) := by
      rw [← Finset.mul_sum]; ring
    rw [hsum]
    exact Real.exp_le_exp.mpr (by linarith [hcoerc v])
  have hpos_dom_and_le :
      Integrable (fun v : I → ℝ ↦ Real.exp (lam * quadSumCentred Q ℓ v) *
        Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) volume ∧
      (∫ v : I → ℝ, Real.exp (lam * quadSumCentred Q ℓ v) *
        Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) ≤ 2 * Z := by
    by_cases hS0 : S = 0
    · have hJ_empty : J_pos = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        have hle : s j ≤ S := Finset.single_le_sum (fun a _ ↦ (hs_info a).1) (Finset.mem_univ j)
        have hj_pos : 0 < s j := (Finset.mem_filter.mp hj).2
        linarith
      have hzero : ∀ v : I → ℝ, quadSumCentred Q ℓ v = 0 := fun v ↦ by
        rw [hquad_pos_sum v, hJ_empty, Finset.sum_empty, hS0, sub_zero]
      simp_rw [hzero, mul_zero, Real.exp_zero, one_mul]
      exact ⟨hint_w, by change Z ≤ 2 * Z; linarith⟩
    · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
      let p_w : J → ℝ := fun j ↦ s j / S
      let μ_j : J → ℝ := fun j ↦ lam * S / s j
      have hp_nn : ∀ j ∈ J_pos, 0 ≤ p_w j := fun j hj ↦
        div_nonneg (Finset.mem_filter.mp hj).2.le hS_pos.le
      have hp_sum : (∑ j ∈ J_pos, p_w j) = 1 := by
        dsimp [p_w]
        rw [← Finset.sum_div, hS_pos_sum, div_self hS_pos.ne']
      have hμ_cond : ∀ j ∈ J_pos, 0 ≤ μ_j j ∧ 4 * μ_j j * s j ≤ 1 := by
        intro j hj
        have hsj : 0 < s j := (Finset.mem_filter.mp hj).2
        refine ⟨div_nonneg (mul_nonneg hlam_nn hS_pos.le) hsj.le, ?_⟩
        dsimp [μ_j]
        have heq : 4 * (lam * S / s j) * s j = 4 * lam * S := by field_simp [hsj.ne']
        rw [heq]
        exact hlam
      have hjensen_pt : ∀ v : I → ℝ,
          Real.exp (lam * quadSumCentred Q ℓ v) *
            Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) ≤
          ∑ j ∈ J_pos, p_w j *
            Real.exp (μ_j j * (dotProduct (ℓ j) v) ^ 2 - (1 / 2 : ℝ) * quadFormMat Q v) := by
        intro v
        rw [hquad_pos_sum v, mul_sub, Real.exp_sub]
        have hden_ge1 : 1 ≤ Real.exp (lam * S) := Real.one_le_exp (mul_nonneg hlam_nn hS_pos.le)
        have hexp_le : Real.exp (lam * ∑ j ∈ J_pos, (dotProduct (ℓ j) v) ^ 2) /
              Real.exp (lam * S) ≤
            Real.exp (lam * ∑ j ∈ J_pos, (dotProduct (ℓ j) v) ^ 2) :=
          div_le_self (Real.exp_pos _).le hden_ge1
        have hconv_arg : lam * (∑ j ∈ J_pos, (dotProduct (ℓ j) v) ^ 2) =
            ∑ j ∈ J_pos, p_w j • (μ_j j * (dotProduct (ℓ j) v) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hsj : 0 < s j := (Finset.mem_filter.mp hj).2
          change lam * (dotProduct (ℓ j) v) ^ 2 =
            (s j / S) * ((lam * S / s j) * (dotProduct (ℓ j) v) ^ 2)
          field_simp [hS_pos.ne', hsj.ne']
        have hjensen := (convexOn_exp).map_sum_le hp_nn hp_sum
          (fun j _ ↦ Set.mem_univ (μ_j j * (dotProduct (ℓ j) v) ^ 2))
        rw [← hconv_arg] at hjensen
        calc (Real.exp (lam * ∑ j ∈ J_pos, (dotProduct (ℓ j) v) ^ 2) / Real.exp (lam * S)) *
              Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)
            ≤ (∑ j ∈ J_pos, p_w j * Real.exp (μ_j j * (dotProduct (ℓ j) v) ^ 2)) *
                Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) := by
              have h1 := hexp_le.trans hjensen
              simpa [smul_eq_mul] using mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = ∑ j ∈ J_pos, p_w j *
                Real.exp (μ_j j * (dotProduct (ℓ j) v) ^ 2 - (1 / 2 : ℝ) * quadFormMat Q v) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [mul_assoc, ← Real.exp_add]
              ring_nf
      have hdom_sum : Integrable (fun v : I → ℝ ↦
          ∑ j ∈ J_pos, p_w j *
            Real.exp (μ_j j * (dotProduct (ℓ j) v) ^ 2 - (1 / 2 : ℝ) * quadFormMat Q v))
          volume :=
        integrable_finsetSum J_pos fun j hj ↦
          (hsingle_int j (hμ_cond j hj).1 (hμ_cond j hj).2).const_mul (p_w j)
      have hcont_lhs : Continuous (fun v : I → ℝ ↦
          Real.exp (lam * quadSumCentred Q ℓ v) *
            Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) := by
        have cq : Continuous (fun v : I → ℝ ↦ quadSumCentred Q ℓ v) := by
          unfold quadSumCentred
          refine continuous_finsetSum _ fun j _ ↦ ?_
          have cd : Continuous (fun v : I → ℝ ↦ dotProduct (ℓ j) v) :=
            continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
          exact (cd.pow 2).sub continuous_const
        have cQ : Continuous (fun v : I → ℝ ↦ quadFormMat Q v) :=
          continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
            ((continuous_apply a).mul continuous_const).mul (continuous_apply b)
        exact (Real.continuous_exp.comp (continuous_const.mul cq)).mul
          (Real.continuous_exp.comp (continuous_const.mul cQ))
      have hint_lhs : Integrable (fun v : I → ℝ ↦
          Real.exp (lam * quadSumCentred Q ℓ v) *
            Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) volume :=
        hdom_sum.mono' hcont_lhs.aestronglyMeasurable (Eventually.of_forall fun v ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
          exact hjensen_pt v)
      refine ⟨hint_lhs, ?_⟩
      calc (∫ v : I → ℝ, Real.exp (lam * quadSumCentred Q ℓ v) *
              Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v))
          ≤ ∫ v : I → ℝ, ∑ j ∈ J_pos, p_w j *
              Real.exp (μ_j j * (dotProduct (ℓ j) v) ^ 2 - (1 / 2 : ℝ) * quadFormMat Q v) :=
            integral_mono hint_lhs hdom_sum hjensen_pt
        _ = ∑ j ∈ J_pos, p_w j *
              ∫ v : I → ℝ,
                Real.exp (μ_j j * (dotProduct (ℓ j) v) ^ 2 - (1 / 2 : ℝ) * quadFormMat Q v) := by
            rw [integral_finsetSum J_pos fun j hj ↦
              (hsingle_int j (hμ_cond j hj).1 (hμ_cond j hj).2).const_mul (p_w j)]
            exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
        _ ≤ ∑ j ∈ J_pos, p_w j * (2 * Z) := by
            refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (hp_nn j hj)
            exact gaussian_multidim_linear_sq_mgf_le_two Q hQ hc hcoerc (ℓ j)
              (hμ_cond j hj).1 (hμ_cond j hj).2
        _ = 2 * Z := by
            rw [← Finset.sum_mul, hp_sum, one_mul]
  have hneg_dom_and_le :
      Integrable (fun v : I → ℝ ↦ Real.exp (-lam * quadSumCentred Q ℓ v) *
        Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) volume ∧
      (∫ v : I → ℝ, Real.exp (-lam * quadSumCentred Q ℓ v) *
        Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) ≤ (4 / 3 : ℝ) * Z := by
    have hpt : ∀ v : I → ℝ,
        Real.exp (-lam * quadSumCentred Q ℓ v) *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) ≤
        (4 / 3 : ℝ) * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) := by
      intro v
      have hexp_arg : -lam * quadSumCentred Q ℓ v ≤ 1 / 4 := by
        rw [hquad_pos_sum v]
        have hsq_nn : 0 ≤ ∑ j ∈ J_pos, (dotProduct (ℓ j) v) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hm : 0 ≤ lam * ∑ j ∈ J_pos, (dotProduct (ℓ j) v) ^ 2 := mul_nonneg hlam_nn hsq_nn
        linarith
      exact mul_le_mul_of_nonneg_right
        ((Real.exp_le_exp.mpr hexp_arg).trans exp_quarter_le_four_thirds) (Real.exp_pos _).le
    have hcont_neg : Continuous (fun v : I → ℝ ↦
        Real.exp (-lam * quadSumCentred Q ℓ v) *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) := by
      have cq : Continuous (fun v : I → ℝ ↦ quadSumCentred Q ℓ v) := by
        unfold quadSumCentred
        refine continuous_finsetSum _ fun j _ ↦ ?_
        have cd : Continuous (fun v : I → ℝ ↦ dotProduct (ℓ j) v) :=
          continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
        exact (cd.pow 2).sub continuous_const
      have cQ : Continuous (fun v : I → ℝ ↦ quadFormMat Q v) :=
        continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
          ((continuous_apply a).mul continuous_const).mul (continuous_apply b)
      exact (Real.continuous_exp.comp (continuous_const.mul cq)).mul
        (Real.continuous_exp.comp (continuous_const.mul cQ))
    have hint_neg : Integrable (fun v : I → ℝ ↦
        Real.exp (-lam * quadSumCentred Q ℓ v) *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) volume :=
      (hint_w.const_mul (4 / 3 : ℝ)).mono' hcont_neg.aestronglyMeasurable
        (Eventually.of_forall fun v ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
          exact hpt v)
    refine ⟨hint_neg, ?_⟩
    calc (∫ v : I → ℝ, Real.exp (-lam * quadSumCentred Q ℓ v) *
            Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v))
        ≤ ∫ v : I → ℝ, (4 / 3 : ℝ) * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) :=
          integral_mono hint_neg (hint_w.const_mul (4 / 3 : ℝ)) hpt
      _ = (4 / 3 : ℝ) * Z := integral_const_mul _ _
  have habs_dom_and_le :
      Integrable (fun v : I → ℝ ↦ Real.exp (lam * |quadSumCentred Q ℓ v|) *
        Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) volume ∧
      (∫ v : I → ℝ, Real.exp (lam * |quadSumCentred Q ℓ v|) *
        Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) ≤ (10 / 3 : ℝ) * Z := by
    have hpt_abs : ∀ v : I → ℝ,
        Real.exp (lam * |quadSumCentred Q ℓ v|) *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) ≤
        Real.exp (lam * quadSumCentred Q ℓ v) * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) +
          Real.exp (-lam * quadSumCentred Q ℓ v) * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) := by
      intro v
      rcases le_total 0 (quadSumCentred Q ℓ v) with hnn | hnp
      · rw [abs_of_nonneg hnn]
        linarith [mul_pos (Real.exp_pos (-lam * quadSumCentred Q ℓ v))
          (Real.exp_pos (-(1 / 2 : ℝ) * quadFormMat Q v))]
      · rw [abs_of_nonpos hnp]
        have heq : lam * -quadSumCentred Q ℓ v = -lam * quadSumCentred Q ℓ v := by ring
        rw [heq]
        linarith [mul_pos (Real.exp_pos (lam * quadSumCentred Q ℓ v))
          (Real.exp_pos (-(1 / 2 : ℝ) * quadFormMat Q v))]
    have hcont_abs : Continuous (fun v : I → ℝ ↦
        Real.exp (lam * |quadSumCentred Q ℓ v|) *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) := by
      have cq : Continuous (fun v : I → ℝ ↦ quadSumCentred Q ℓ v) := by
        unfold quadSumCentred
        refine continuous_finsetSum _ fun j _ ↦ ?_
        have cd : Continuous (fun v : I → ℝ ↦ dotProduct (ℓ j) v) :=
          continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
        exact (cd.pow 2).sub continuous_const
      have cQ : Continuous (fun v : I → ℝ ↦ quadFormMat Q v) :=
        continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
          ((continuous_apply a).mul continuous_const).mul (continuous_apply b)
      exact (Real.continuous_exp.comp (continuous_const.mul cq.abs)).mul
        (Real.continuous_exp.comp (continuous_const.mul cQ))
    have hint_abs : Integrable (fun v : I → ℝ ↦
        Real.exp (lam * |quadSumCentred Q ℓ v|) *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) volume :=
      (hpos_dom_and_le.1.add hneg_dom_and_le.1).mono' hcont_abs.aestronglyMeasurable
        (Eventually.of_forall fun v ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
          exact hpt_abs v)
    have hmono := integral_mono hint_abs (hpos_dom_and_le.1.add hneg_dom_and_le.1) hpt_abs
    have hadd := integral_add hpos_dom_and_le.1 hneg_dom_and_le.1
    dsimp only [Pi.add_apply] at hmono
    rw [hadd] at hmono
    exact ⟨hint_abs, by linarith [hpos_dom_and_le.2, hneg_dom_and_le.2]⟩
  exact ⟨hZ_pos, habs_dom_and_le.1,
    (div_le_iff₀ hZ_pos).mpr hpos_dom_and_le.2,
    (div_le_iff₀ hZ_pos).mpr hneg_dom_and_le.2,
    (div_le_iff₀ hZ_pos).mpr habs_dom_and_le.2⟩

/-- **UMCS3b (`anharmonic_smallCube_quadSum_multipole_mgf_le`):**
    Transfers `UMCS3a` at multipole sensitivity `∑_{j : J} quadFormMat Q⁻¹ (ℓ j) ≤ C_mp / R ^ 4`
    (`0 < C_mp`, `0 < R`, so `lam_R := (4 * C_mp)⁻¹ * R ^ 4` satisfies `4 * lam_R * S ≤ 1`!) across
    any anharmonic small-field collar weight `w` satisfying `m_lo * w_Q(v) ≤ w(v)` everywhere and
    `w(v) ≤ M_hi * w_Q(v)` on `SmallCube I r_sf` (`0 < m_lo`), yielding the exact `R⁴`-scaled
    Laplace MGF bound `≤ (10 / 3) * (M_hi / m_lo)` with zero auxiliary integrability hypothesis! -/
theorem anharmonic_smallCube_quadSum_multipole_mgf_le
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min r_sf C_mp R m_lo M_hi : ℝ}
    (hc : 0 < c_min) (hC_mp : 0 < C_mp) (hR : 0 < R) (hm_lo : 0 < m_lo) (hM_hi : 0 ≤ M_hi)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (ℓ : J → I → ℝ)
    (hmp : (∑ j : J, quadFormMat Q⁻¹ (ℓ j)) ≤ C_mp / R ^ 4)
    {w : (I → ℝ) → ℝ} (hw_int : Integrable w volume)
    (hw_lo : ∀ v : I → ℝ, m_lo * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) ≤ w v)
    (hw_hi_cube : ∀ v ∈ SmallCube I r_sf,
      w v ≤ M_hi * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) :
    let Z_w := ∫ v : I → ℝ, w v
    let lam_R := (4 * C_mp)⁻¹ * R ^ 4
    0 < Z_w ∧
    (∫ v : I → ℝ, (SmallCube I r_sf).indicator
        (fun v ↦ Real.exp (lam_R * |quadSumCentred Q ℓ v|) * w v) v) / Z_w ≤
      (10 / 3 : ℝ) * (M_hi / m_lo) := by
  intro Z_w lam_R
  obtain ⟨_, hint_wQ, _⟩ := gaussian_multidim_integral_eq_det Q hQ hc hcoerc
  have hlam_nn : 0 ≤ lam_R := by dsimp [lam_R]; positivity
  have hlam_cond : 4 * lam_R * (∑ j : J, quadFormMat Q⁻¹ (ℓ j)) ≤ 1 := by
    calc 4 * lam_R * (∑ j : J, quadFormMat Q⁻¹ (ℓ j))
        ≤ 4 * lam_R * (C_mp / R ^ 4) := mul_le_mul_of_nonneg_left hmp (by positivity)
      _ = 1 := by
          dsimp [lam_R]
          field_simp [hC_mp.ne', (pow_pos hR 4).ne']
  obtain ⟨hZ_Q_pos, hQ_mgf_int, -, -, hmgf_Q⟩ :=
    gaussian_multidim_quadSum_centred_subexp_mgf_le Q hQ hc hcoerc ℓ hlam_nn hlam_cond
  have hZw_ge : m_lo * multidimGaussZ Q ≤ Z_w := by
    change m_lo * (∫ v : I → ℝ, Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) ≤ ∫ v : I → ℝ, w v
    rw [← integral_const_mul]
    exact integral_mono (hint_wQ.const_mul m_lo) hw_int hw_lo
  have hZw_pos : 0 < Z_w := lt_of_lt_of_le (mul_pos hm_lo hZ_Q_pos) hZw_ge
  refine ⟨hZw_pos, ?_⟩
  have hmeas_cube : MeasurableSet (SmallCube I r_sf) := by
    have heq : SmallCube I r_sf = ⋂ i : I, {v : I → ℝ | |v i| ≤ r_sf} := by
      ext v; simp [SmallCube]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      isClosed_le (continuous_abs.comp (continuous_apply i)) continuous_const |>.measurableSet
  have hw_nn : ∀ v : I → ℝ, 0 ≤ w v := fun v ↦
    le_trans (mul_nonneg hm_lo.le (Real.exp_pos _).le) (hw_lo v)
  have hpt_cube : ∀ v : I → ℝ,
      (SmallCube I r_sf).indicator
        (fun v ↦ Real.exp (lam_R * |quadSumCentred Q ℓ v|) * w v) v ≤
      M_hi * (Real.exp (lam_R * |quadSumCentred Q ℓ v|) *
        Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) := by
    intro v
    by_cases hv : v ∈ SmallCube I r_sf
    · rw [Set.indicator_of_mem hv]
      have hm := mul_le_mul_of_nonneg_left (hw_hi_cube v hv)
        (Real.exp_pos (lam_R * |quadSumCentred Q ℓ v|)).le
      linarith
    · rw [Set.indicator_of_notMem hv]
      exact mul_nonneg hM_hi (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hexp_cont : Continuous (fun v : I → ℝ ↦ Real.exp (lam_R * |quadSumCentred Q ℓ v|)) := by
    have cq : Continuous (fun v : I → ℝ ↦ quadSumCentred Q ℓ v) := by
      unfold quadSumCentred
      refine continuous_finsetSum _ fun j _ ↦ ?_
      have cd : Continuous (fun v : I → ℝ ↦ dotProduct (ℓ j) v) :=
        continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
      exact (cd.pow 2).sub continuous_const
    exact Real.continuous_exp.comp (continuous_const.mul cq.abs)
  have hint_ind : Integrable ((SmallCube I r_sf).indicator
      fun v : I → ℝ ↦ Real.exp (lam_R * |quadSumCentred Q ℓ v|) * w v) volume := by
    have hae_m : AEStronglyMeasurable
        (fun v : I → ℝ ↦ Real.exp (lam_R * |quadSumCentred Q ℓ v|) * w v) volume :=
      hexp_cont.aestronglyMeasurable.mul hw_int.aestronglyMeasurable
    refine (hQ_mgf_int.const_mul M_hi).mono' (hae_m.indicator hmeas_cube)
      (Eventually.of_forall fun v ↦ ?_)
    have hnn_ind : 0 ≤ (SmallCube I r_sf).indicator
        (fun v ↦ Real.exp (lam_R * |quadSumCentred Q ℓ v|) * w v) v :=
      Set.indicator_nonneg (fun u _ ↦ mul_nonneg (Real.exp_pos _).le (hw_nn u)) v
    rw [Real.norm_eq_abs, abs_of_nonneg hnn_ind]
    exact hpt_cube v
  have hnum_le :
      (∫ v : I → ℝ, (SmallCube I r_sf).indicator
        (fun v ↦ Real.exp (lam_R * |quadSumCentred Q ℓ v|) * w v) v) ≤
      M_hi * ((10 / 3 : ℝ) * multidimGaussZ Q) := by
    have h1 := integral_mono hint_ind (hQ_mgf_int.const_mul M_hi) hpt_cube
    rw [integral_const_mul] at h1
    have h2 := (div_le_iff₀ hZ_Q_pos).mp hmgf_Q
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hM_hi)
  have hnum_nn : 0 ≤ ∫ v : I → ℝ, (SmallCube I r_sf).indicator
      (fun v ↦ Real.exp (lam_R * |quadSumCentred Q ℓ v|) * w v) v :=
    integral_nonneg fun v ↦
      Set.indicator_nonneg (fun u _ ↦ mul_nonneg (Real.exp_pos _).le (hw_nn u)) v
  calc (∫ v : I → ℝ, (SmallCube I r_sf).indicator
          (fun v ↦ Real.exp (lam_R * |quadSumCentred Q ℓ v|) * w v) v) / Z_w
      ≤ (M_hi * ((10 / 3 : ℝ) * multidimGaussZ Q)) / (m_lo * multidimGaussZ Q) :=
        div_le_div₀ (by positivity) hnum_le (mul_pos hm_lo hZ_Q_pos) hZw_ge
    _ = (10 / 3 : ℝ) * (M_hi / m_lo) := by
        field_simp [hm_lo.ne', hZ_Q_pos.ne']

/-- **UMCS3c (`faithful_layer2A_of_collar_mgf_midpoint_symanzik_and_af`):**
    Welds `USAA3b` (`hann_uv_of_subexp_mgf_and_largeField_event`), `UMCS2d`
    (`o4HaarIsoSchwinger_symanzik_of_midpoint_kernel`), and `USAA4a`
    (`faithful_layer2A_bundle_of_three_uv_inputs`) at the parameter-free 1-loop constant
    `cAFCube d_sc F_sc.c_R (simpleLieDim L_sc)` along any coupling schedule `β_sc : ℕ → ℝ` (in
    particular `faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁`), with `0` `huv_prop` hypothesis. -/
theorem faithful_layer2A_of_collar_mgf_midpoint_symanzik_and_af
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (β_sc : ℕ → ℝ)
    {δ_uv C_ann₀ M_mgf C_lf : ℝ}
    (hδ_uv_pos : 0 < δ_uv) (hδ_uv_le1 : δ_uv ≤ 1)
    (hC_ann₀ : 1 ≤ C_ann₀) (hM_mgf : 1 ≤ M_mgf)
    (G_good : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc))
    (hG_meas : ∀ (m R : ℕ), MeasurableSet (G_good m R))
    (hmgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ, 1 ≤ R →
      (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m)
        (cube4 (twoLoopTorusSide M₁ K m))
        ((G_good m R).indicator fun U ↦
          Real.exp ((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4 *
            |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m)
              (twoLoopTorusSide M₁ K m) R (plaqCubeCellField F_sc.wilsonPlaq) 0 U|)) ≤ M_mgf)
    (hlf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ, 1 ≤ R →
      (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m)
        (cube4 (twoLoopTorusSide M₁ K m))
        ((G_good m R)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
          C_lf * Real.exp (-(kappaBanachUV * (R : ℝ))))
    (hiso_approx : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      ∃ (I_iso : ℕ → SchwartzMap (SpacetimeN k) ℂ → ℂ) (C_F : ℝ) (p_k : ℕ),
        0 ≤ C_F ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
          I_iso m (schwartzO4N k Q⁻¹ F_s.1) = I_iso m F_s.1) ∧
        (∀ (m : ℕ), Continuous (fun Q : Matrix.orthogonalGroup (Fin 4) ℝ ↦
          latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k (schwartzO4N k Q⁻¹ F_s.1))) ∧
        ∀ᶠ m : ℕ in atTop, ∀ Q : Matrix.orthogonalGroup (Fin 4) ℝ,
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let φ_m := faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))
          ‖latticeSchwinger F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) a_m φ_m k (schwartzO4N k Q⁻¹ F_s.1) -
            I_iso m (schwartzO4N k Q⁻¹ F_s.1)‖ ≤
            C_F * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k)
    (hLat_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) :
    let Z_F := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
    let C₀_F := 2 * ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) * (1 + δ_uv ^ (-7 : ℤ))
    0 < cAFCube d_sc F_sc.c_R (simpleLieDim L_sc) ∧
    1 ≤ C₀_F ∧
    (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |siteCorr F_sc.wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
          C₀_F ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
    (∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))) k F_s.1)
        atTop (𝓝 0)) ∧
    ∃ (s₀ : ℕ) (c_uv v₀ : ℝ),
      0 < c_uv ∧ 0 < v₀ ∧
      let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
      (∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
        c_uv ≤ (Z_F m) ^ 2 *
          siteCorr F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (centred F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))
              (plaqCubeCellField F_sc.wilsonPlaq)) 2 x) ∧
      (∀ᶠ m : ℕ in atTop,
        v₀ ≤ (Z_F m) ^ 2 *
          latVar F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (plaqCubeCellField F_sc.wilsonPlaq)
            B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos) := by
  intro Z_F C₀_F
  have hs1_pos : 0 < F_sc.wilsonPlaq 1 := by
    change 0 < charPlaq G_sc F_sc.rep 1
    rw [charPlaq_one_dim]
    exact Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) F_sc.two_le_dim)
  have hs_abs : ∀ g : G_sc, |F_sc.wilsonPlaq g| ≤ F_sc.wilsonPlaq 1 := fun g ↦ by
    change |charPlaq G_sc F_sc.rep g| ≤ charPlaq G_sc F_sc.rep 1
    rw [charPlaq_one_dim]
    exact abs_charPlaq_le_dim G_sc F_sc.rep g
  have hann := hann_uv_of_subexp_mgf_and_largeField_event G_sc (continuous_charPlaq G_sc F_sc.rep)
    hs_abs hs1_pos (twoLoopTorusSide M₁ K) F_sc.hc_R_pos hC_ann₀ hM_mgf
    (twoLoopSpacing ℓ_conf M₁) β_sc G_good hG_meas hmgf hlf
  obtain ⟨hsym_ge2, -⟩ :=
    o4HaarIsoSchwinger_symanzik_of_midpoint_kernel F_sc hℓ β_sc K hiso_approx
  exact faithful_layer2A_bundle_of_three_uv_inputs L_sc F_sc hℓ hann.1 hδ_uv_pos hδ_uv_le1
    hK_top β_sc hann.2 hsym_ge2 hLat_af

end MultiChannelHansonWrightMGFAndCollarWeld


/-!
## Section 4 (`UMCS4`): Staked Two-Sided Foils (`d ≠ 4` Non-Harmonicity, Corner vs. Cell-Midpoint
`O(a)` Bias, and Hubbard–Stratonovich Threshold Blow-Up)
-/

section TwoSidedFoils

/-- **UMCS4 (`d_ne_four_green_not_harmonic_and_corner_shift_o1_foils`):**
    1. In Euclidean dimension `d ≠ 4` (`(d : ℝ) ≠ 4`), the radial `r⁻²` Laplacian trace
       `((d : ℝ) - 4) / (2 * π² * r⁴)` is strictly non-zero at every `r > 0` (`r⁻²` is harmonic
       uniquely in `d = 4`);
    2. On `[0, a]` (`0 < a`), the corner-anchored linear moment `∫ x in 0..a, (x - 0)` equals
       `a ^ 2 / 2 ≠ 0` (leaving a permanent `O(a)` per-unit-length discretization bias
       `(1 / 2) * a`), whereas the cell-midpoint moment `∫ x in 0..a, (x - a / 2)` vanishes
       identically;
    3. At `lam = 1 / 2` and `σ² = 1` (`4 * lam * σ² = 2 > 1`, violating the `≤ 1` threshold of
       `UMCS3a`), `t ↦ exp(lam * t² - (1 / 2) * t²)` equals `1` everywhere and is not integrable on
       `(ℝ, volume)`. -/
theorem d_ne_four_green_not_harmonic_and_corner_shift_o1_foils
    {d : ℕ} (hd : d ≠ 4) {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    (((d : ℝ) - 4) / (2 * Real.pi ^ 2 * r ^ 4) ≠ 0) ∧
    ((∫ x in (0 : ℝ)..a, (x - 0)) = a ^ 2 / 2 ∧
      a ^ 2 / 2 ≠ 0 ∧
      (∫ x in (0 : ℝ)..a, (x - a / 2)) = 0) ∧
    ((4 * (1 / 2 : ℝ) * (1 : ℝ) > 1) ∧
      ¬ Integrable (fun t : ℝ ↦ Real.exp ((1 / 2 : ℝ) * t ^ 2 - (1 / 2 : ℝ) * t ^ 2))
        (volume : Measure ℝ)) := by
  have hd_ne : (d : ℝ) - 4 ≠ 0 := by
    intro h0
    have hcast : (d : ℝ) = (4 : ℝ) := sub_eq_zero.mp h0
    exact hd (Nat.cast_injective hcast)
  have hharm_ne : ((d : ℝ) - 4) / (2 * Real.pi ^ 2 * r ^ 4) ≠ 0 :=
    div_ne_zero hd_ne (by positivity)
  have hcorner : (∫ x in (0 : ℝ)..a, (x - 0)) = a ^ 2 / 2 := by
    have hd1 : ∀ x ∈ Set.uIcc (0 : ℝ) a, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (x - 0) x := by
      intro x _
      exact (((hasDerivAt_id x).pow 2).div_const 2).congr_deriv (by simp only [id_eq]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1
      ((continuous_id.sub continuous_const).intervalIntegrable 0 a)]
    ring
  have hmid0 : (∫ x in (0 : ℝ)..a, (x - a / 2)) = 0 := by
    have hd2 : ∀ x ∈ Set.uIcc (0 : ℝ) a,
        HasDerivAt (fun t : ℝ ↦ (t - a / 2) ^ 2 / 2) (x - a / 2) x := by
      intro x _
      exact ((((hasDerivAt_id x).sub_const (a / 2)).pow 2).div_const 2).congr_deriv
        (by simp only [id_eq]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd2
      ((continuous_id.sub continuous_const).intervalIntegrable 0 a)]
    ring
  refine ⟨hharm_ne, ⟨hcorner, by positivity, hmid0⟩, ⟨by norm_num, ?_⟩⟩
  have hfun : (fun t : ℝ ↦ Real.exp ((1 / 2 : ℝ) * t ^ 2 - (1 / 2 : ℝ) * t ^ 2)) =
      fun _ : ℝ ↦ (1 : ℝ) := by
    funext t
    rw [sub_self, Real.exp_zero]
  rw [hfun]
  intro hint1
  set I_tot : ℝ := ∫ _t : ℝ, (1 : ℝ)
  set B : ℝ := max I_tot 0 + 1
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hle : (∫ t : ℝ, (Set.Ioc (0 : ℝ) B).indicator (fun _ ↦ (1 : ℝ)) t) ≤ I_tot :=
    integral_mono (hint1.indicator measurableSet_Ioc) hint1 fun t ↦ by
      by_cases ht : t ∈ Set.Ioc (0 : ℝ) B <;> simp [ht]
  rw [integral_indicator_const (1 : ℝ) measurableSet_Ioc, smul_eq_mul, mul_one] at hle
  unfold Measure.real at hle
  rw [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hB_pos.le] at hle
  have hgt : I_tot < B := lt_of_le_of_lt (le_max_left I_tot 0) (by dsimp [B]; linarith)
  linarith

end TwoSidedFoils

end

end Aperanton.UVMultiscaleCollarAndSymanzikAF4D
