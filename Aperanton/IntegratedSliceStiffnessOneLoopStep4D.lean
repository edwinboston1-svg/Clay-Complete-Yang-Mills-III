/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OneLoopBackgroundDetShift4D
import Aperanton.IntegratedSliceStiffnessAtMostTheKernelContact4D
import Aperanton.UVTwistedStapledTwoLoopIncrement4D
import Aperanton.GroundedYangMillsSimplyConnected4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Integrated-Slice One-Loop Stiffness Step, Lattice Shell Comparison, and Compliance Telescope

## What this file proves

1. **General linear block-map lift invariance and Haar-cancelled spin-1 log-determinant curvature
   (`ISO1`: `blockKernel_shift_along_lift_eliminates_kernel`, `backgroundLogDetFreeEnergy`,
   `hasDerivAt_backgroundLogDetFreeEnergy_first_and_second`,
   `spin1TransversePair_logDet_secondDeriv_eq_neg_eleven_thirds`, and
   `haarCancelled_nonTree_oneLoop_shift_eq_faithfulOneLoopSlope`)**:
   Proves that shifting fine coordinates by `z + τ • v` along any lift `B v = c` eliminates `τ`
   from the quadratic block kernel `(y + τ • c - B x)`, differentiates the Haar-cancelled Gaussian
   determinant free energy `(1 / 2) ∑_i log(κ (μ_i + σ_i F + γ_i F ^ 2))` twice at `F = 0` to the
   `κ`-independent Nielsen-Hughes eigenvalue sum `∑_i (γ_i / μ_i - (1 / 2) (σ_i / μ_i) ^ 2)`,
   evaluates a transverse spin-1 polarization pair `μ (1 ± 2 F + F ^ 2 / 6)` to `-11 / 3`, and
   welds `chartPullback_cancels_haarExpJacobian` on `NonTreeLink4D` to `faithfulOneLoopSlope`.

2. **Continuum shell `[ε, 1]` vs discrete lattice shell Riemann sum, Symanzik sine dispersion,
   and summable pyramid artifacts (`ISO2`: `continuum4DShell_eq_faithfulOneLoopSlope_mul_log`,
   `latticeShellLeftSum`, `latticeShellLeftSum_sub_continuum_abs_le`,
   `dyadicTorusShellArtifact_abs_and_sum_le`, `latticeSineDispersionSq_sub_continuum_le`, and
   `symanzikDyadicArtifact_sum_le`)**:
   Proves that on `ε ≤ k ≤ 1` (`0 < ε ≤ 1`) the four-dimensional Nielsen-Hughes shell integral
   equals `faithfulOneLoopSlope F * Real.log (1 / ε)`, bounds the discrete `N`-mode shell Riemann
   discrepancy by `O(1 / N)` so dyadic torus artifacts `N_j = 2 ^ j * M_0` satisfy
   `∑_{j ≤ J} |τ_j| ≤ c_1 / M_0`, and bounds the lattice sine-dispersion distortion
   `|((2 / a_sp) * sin(a_sp * k / 2)) ^ 2 - k ^ 2| ≤ (a_sp ^ 2 / 12) * k ^ 4` with geometric
   dyadic summability `∑_{j ≤ J} a_0 ^ 2 / 4 ^ j ≤ (4 / 3) * a_0 ^ 2`.

3. **Four-dimensional base-mode compliance telescope `O(4 ^ (-r))` vs `0D` and `5D` foils and
   lattice integrated-slice variance softening on `ymExpect4D` (`ISO3`:
   `baseModeCompliance4D`, `baseModeStiffness4D`, `baseModeStiffness4D_step_diff_le_four_inv_pow`,
   `unscaledCompliance0D_foil`, `fiveDimShellIntegral_linear_cutoff_foil`, and
   `oneRung_coarseLink_integratedSlice_softening_on_ymExpect4D`)**:
   Proves that `r` vs `r + 1` rungs of 4D `4 ^ (-m)`-scaled stapled compliance agree within
   `(lam ^ 2 / a_ker) * (1 / 4) ^ r` and converge to `((3 / 4) * a_ker * lam) /
   ((3 / 4) * a_ker + lam)`, contrasts against the `0D` unscaled `a_ker / r` collapse and `5D`
   linear UV-cutoff divergence `Λ / 2`, and binds `ymExpect4D` and `coarseBoltzmann4D` across all
   compact connected simple Lie groups.

## Hypotheses and domain

Every theorem in this file has zero custom hypothesis wrappers (`0` `...Hyp` inputs). Section 1
holds for arbitrary linear block maps and all compact connected simple Lie groups and faithful
carriers (`F.c_R = killingRatio L`). Section 2 holds for all `0 < ε ≤ 1`, all `1 ≤ N`, all
`1 ≤ M_0`, and all `0 < a_sp`, `0 ≤ k`. Section 3 holds for all `0 < a_ker`, `0 < lam`, `r : ℕ`,
`0 < Λ`, and all compact connected simple Lie groups `(G, L)` on doubled 4D tori.
GRADE AT ENTRY (2026-12-09, the desk; root 1002; the text read has the digest
4083059988 43259). THE MODULE ENTERS AS TOOLS AND BEDS. IT CARRIES THE FILE NAME THE PLAN
OF THE SEVEN STATEMENTS GIVES TO PART (d2) OF THE RUNG TOOL, AND NO STATEMENT OF IT IS (d2).

WHAT IT BINDS. The quadratic block kernel of a linear block map on a real space; a model
free energy of one real variable, backgroundLogDetFreeEnergy, the half sum over i of
log(kappa (mu_i + sigma_i F + gamma_i F^2)); the one-loop slope faithfulOneLoopSlope of a
faithful carrier, the spin-1 generators lorentzSpin1Gen, the Haar Jacobian haarExpJacobian
of the chart and the one-loop shift subalgebraOneLoopShift2 of a subalgebra (the module of
the one-loop background determinant shift); the coarse Boltzmann weight coarseBoltzmann4D,
Wilson's expectation ymExpect4D, the fibre mean softFibreMean, the fibre variance
softFibreVar and the stapled pair stapledFibrePair (roots 978 to 987).

WHAT IT PROVES.
(1) ISO1 (blockKernel_shift_along_lift_eliminates_kernel, backgroundLogDetFreeEnergy,
    hasDerivAt_backgroundLogDetFreeEnergy_first_and_second,
    spin1TransversePair_logDet_secondDeriv_eq_neg_eleven_thirds,
    haarCancelled_nonTree_oneLoop_shift_eq_faithfulOneLoopSlope): for an additive homogeneous
    block map B and a lift v with B v = c, y + tau c - B (z + tau v) = y - B z: the kernel
    does not read a matched move (the content of root 997 in the form of a translation).
    The model free energy has at F = 0 the first derivative the half sum of sigma_i / mu_i,
    and that derivative has at 0 the derivative the sum of
    gamma_i / mu_i - (1/2)(sigma_i / mu_i)^2; for the pair mu (1 + 2 F + F^2 / 6),
    mu (1 - 2 F + F^2 / 6) the number is -11/3. AN IDENTITY OF NUMBERS: the spin-1 trace term
    minus (4 - 2)/6, times the integral of 2 pi^2 / (2 pi)^4 / k over the shell from
    Lambda / 2 to Lambda, times killingRatio, is faithfulOneLoopSlope * log 2, a positive
    number. For fields of norm at most 1/10 the logarithm of the product of the Haar
    Jacobians minus half the logarithm of its square times detH is -(1/2) log detH. The
    one-loop shift of a commuting subalgebra is 0.
(2) ISO2 (continuum4DShell_eq_faithfulOneLoopSlope_mul_log, latticeShellLeftSum,
    latticeShellLeftSum_sub_continuum_abs_le, dyadicTorusShellArtifact_abs_and_sum_le,
    latticeSineDispersionSq_sub_continuum_le, symanzikDyadicArtifact_sum_le): the same shell
    integral from eps to 1 is faithfulOneLoopSlope * log(1 / eps). The left Riemann sum of
    c_1 / k on that shell with N points is above c_1 log(1 / eps) by at most
    c_1 (1 - eps)^2 / (2 eps^2 N); at N_j = 2^j M_0 and eps = 1/2 the differences tau_j are at
    most (c_1 / (2 M_0)) 2^(-j) and their sum is at most c_1 / M_0. The square of
    (2 / a) sin(a k / 2) is within (a^2 / 12) k^4 of k^2. A geometric sum.
(3) ISO3 (baseModeCompliance4D, baseModeStiffness4D,
    baseModeStiffness4D_step_diff_le_four_inv_pow, unscaledCompliance0D_foil,
    fiveDimShellIntegral_linear_cutoff_foil,
    oneRung_coarseLink_integratedSlice_softening_on_ymExpect4D): A MODEL OF ONE MODE AFTER r
    RUNGS, the inverse of 1 / lam + (1 / a_ker) (1 + 1/4 + ... + 4^(-(r-1))): two consecutive
    values differ by at most (lam^2 / a_ker) 4^(-r), and the value is within
    (4 lam^2 / (3 a_ker)) 4^(-r) of (3/4) a_ker lam / ((3/4) a_ker + lam). Two foils: the
    compliance that is not scaled is at most a_ker / r; the shell integral in five dimensions
    is Lambda / 2. ON THE LATTICE, roots 978 to 987 in one statement: in a coarse link, minus
    the logarithm of the coarse Boltzmann weight has the derivative minus a times the fibre
    mean of the stapled pair, and that has the derivative minus a times the fibre mean of the
    second pair minus a^2 times the fibre variance of the first, a variance that is not
    negative.

HOW IT MEETS THE OTHER ROOTS. Part (d2) of the rung tool is the law
kappa_(j+1) = kappa_j - c_1 log 2 + tau_j - (51/121) c_1^2 log 2 / kappa_j + O(kappa_j^(-2))
for the stiffness of the integrated slices of the lattice, with the sum of |tau_j| bounded.
This module holds the arithmetic of the number c_1 log 2 (the spin-1 trace, the shell
integral, the Haar cancellation), the bound of the sum of the artifacts of a MODEL shell sum,
and a one-mode model of the ladder whose limit (3/4) a_ker lam / ((3/4) a_ker + lam) is the
form of the plan's table for part (d1) with 3 a_ker / 4 in the place of a_ker. Its lattice
statement is a restatement of roots 978 to 987. Roots 995 and 997 hold the matched move on
the lattice's measure and on a chart box. The count read from root 961 stays seven; of the
four parts of the rung tool, none is changed by this entry.

ITS STRENGTH. No statement takes a named hypothesis. No statement is about the stiffness
kappa_j of the lattice's integrated slice at a rung: the model free energy is a function of
given numbers mu_i, sigma_i, gamma_i, the shell sums are sums of c_1 / k, the mode model is a
closed formula. READ AT THE DESK AT ENTRY: every statement of the module is read in full.

THE DOMAIN OF THE THEOREMS. ISO1: every additive homogeneous block map; every kappa > 0 and
positive mu_i; every compact connected simple Lie group with a faithful carrier whose c_R is
the Killing ratio. ISO2: 0 < eps <= 1, N >= 1, M_0 >= 1, a > 0, k >= 0. ISO3: a_ker > 0,
lam > 0, every r; every compact connected simple Lie group on a doubled torus, every a and
beta, every coarse link and tangent direction.

THE CONTROL WORKS: the false claim (the second derivative of the model free energy of the
transverse spin-1 pair equal to +1/3, the number of a screening pair; the module's law gives
-11/3) is rejected with a type mismatch at the claim, after the statement with -11/3 is
taken from the module's law. The record that was in the staging folder had been taken from an
earlier text of the control and stopped at a rewrite before the claim; at entry the control's
present text was run again in the staging folder, and the record on file is of that run.
The probe's first run (the module absent) is on record in the staging folder.
-/

set_option autoImplicit false

namespace Aperanton.IntegratedSliceStiffnessOneLoopStep4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.LieExpHaarJacobian4D Aperanton.FineFibreGaussianShift4D
open Aperanton.KillingBasisForceIdentity4D
open Aperanton.IntegratedSliceStiffnessAtMostTheKernelContact4D
open Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D

noncomputable section

/-! ## Section 1 (`ISO1`). General block-map lift invariance and spin-1 log-det curvature -/

/-- **`ISO1` (`blockKernel_shift_along_lift_eliminates_kernel`).**
    For any additive, homogeneous block map `B` and fine lift `v` with `B v = c`, translating
    `x = z + τ • v` eliminates `τ` identically from `y + τ • c - B x` and its squared norm. -/
theorem blockKernel_shift_along_lift_eliminates_kernel
    {D m : ℕ} (B : (Fin D → ℝ) → (Fin m → ℝ))
    (hB_add : ∀ x w : Fin D → ℝ, B (x + w) = B x + B w)
    (hB_smul : ∀ (τ : ℝ) (w : Fin D → ℝ), B (τ • w) = τ • B w)
    (y c : Fin m → ℝ) (v : Fin D → ℝ) (hlift : B v = c)
    (τ : ℝ) (z : Fin D → ℝ) :
    (fun j : Fin m ↦ y j + τ * c j - B (z + τ • v) j) = (fun j : Fin m ↦ y j - B z j) ∧
    (∑ j : Fin m, (y j + τ * c j - B (z + τ • v) j) ^ 2) =
      ∑ j : Fin m, (y j - B z j) ^ 2 := by
  have hpt : ∀ j : Fin m, y j + τ * c j - B (z + τ • v) j = y j - B z j := fun j ↦ by
    rw [hB_add, hB_smul, hlift]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  exact ⟨funext hpt, Finset.sum_congr rfl fun j _ ↦ by rw [hpt j]⟩

/-- Haar-cancelled one-loop Gaussian log-determinant free energy `(1 / 2) ∑_i log(κ λ_i(F))`
    for background-dependent mode eigenvalues `λ_i(F) = μ_i + σ_i * F + γ_i * F ^ 2`. -/
def backgroundLogDetFreeEnergy {ι : Type*} [Fintype ι]
    (κ : ℝ) (μ σ γ : ι → ℝ) (F : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : ι, Real.log (κ * (μ i + σ i * F + γ i * F ^ 2))

/-- **`ISO1` (`hasDerivAt_backgroundLogDetFreeEnergy_first_and_second`).**
    For `0 < κ` and `0 < μ i`, the first and second derivatives at `F = 0` of
    `backgroundLogDetFreeEnergy` are `(1 / 2) ∑_i (σ_i / μ_i)` and
    `∑_i (γ_i / μ_i - (1 / 2) (σ_i / μ_i) ^ 2)`, both strictly independent of `κ`. -/
theorem hasDerivAt_backgroundLogDetFreeEnergy_first_and_second
    {ι : Type*} [Fintype ι] {κ : ℝ} (hκ : 0 < κ)
    (μ σ γ : ι → ℝ) (hμ : ∀ i : ι, 0 < μ i) :
    (∀ F : ℝ, (∀ i : ι, 0 < μ i + σ i * F + γ i * F ^ 2) →
      HasDerivAt (backgroundLogDetFreeEnergy κ μ σ γ)
        ((1 / 2 : ℝ) * ∑ i : ι, (σ i + 2 * γ i * F) / (μ i + σ i * F + γ i * F ^ 2)) F) ∧
    HasDerivAt (backgroundLogDetFreeEnergy κ μ σ γ)
      ((1 / 2 : ℝ) * ∑ i : ι, σ i / μ i) 0 ∧
    HasDerivAt
      (fun F : ℝ ↦ (1 / 2 : ℝ) * ∑ i : ι, (σ i + 2 * γ i * F) / (μ i + σ i * F + γ i * F ^ 2))
      (∑ i : ι, (γ i / μ i - (1 / 2 : ℝ) * (σ i / μ i) ^ 2)) 0 := by
  have hfirst : ∀ F : ℝ, (∀ i : ι, 0 < μ i + σ i * F + γ i * F ^ 2) →
      HasDerivAt (backgroundLogDetFreeEnergy κ μ σ γ)
        ((1 / 2 : ℝ) * ∑ i : ι, (σ i + 2 * γ i * F) / (μ i + σ i * F + γ i * F ^ 2)) F := by
    intro F hpos
    unfold backgroundLogDetFreeEnergy
    have hsum : HasDerivAt
        (fun t : ℝ ↦ ∑ i : ι, Real.log (κ * (μ i + σ i * t + γ i * t ^ 2)))
        (∑ i : ι, (σ i + 2 * γ i * F) / (μ i + σ i * F + γ i * F ^ 2)) F := by
      have hfn : (fun t : ℝ ↦ ∑ i : ι, Real.log (κ * (μ i + σ i * t + γ i * t ^ 2))) =
          ∑ i : ι, fun t : ℝ ↦ Real.log (κ * (μ i + σ i * t + γ i * t ^ 2)) := by
        funext t; simp only [Finset.sum_apply]
      rw [hfn]
      refine HasDerivAt.sum fun i _ ↦ ?_
      have hpoly : HasDerivAt (fun t : ℝ ↦ μ i + σ i * t + γ i * t ^ 2)
          (σ i + 2 * γ i * F) F := by
        have h1 : HasDerivAt (fun t : ℝ ↦ μ i + σ i * t) (σ i) F :=
          (((hasDerivAt_id F).const_mul (σ i)).congr_deriv (mul_one (σ i))).const_add (μ i)
        have h2 : HasDerivAt (fun t : ℝ ↦ γ i * t ^ 2) (2 * γ i * F) F := by
          refine ((hasDerivAt_pow 2 F).const_mul (γ i)).congr_deriv ?_
          ring
        exact h1.add h2
      have hmul := hpoly.const_mul κ
      have hlog := hmul.log (mul_pos hκ (hpos i)).ne'
      refine hlog.congr_deriv ?_
      field_simp [hκ.ne', (hpos i).ne']
    exact hsum.const_mul (1 / 2 : ℝ)
  have hzero : HasDerivAt (backgroundLogDetFreeEnergy κ μ σ γ)
      ((1 / 2 : ℝ) * ∑ i : ι, σ i / μ i) 0 := by
    have h0 := hfirst 0 (fun i ↦ by simpa using hμ i)
    refine h0.congr_deriv ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  refine ⟨hfirst, hzero, ?_⟩
  have hsec_sum : HasDerivAt
      (fun F : ℝ ↦ ∑ i : ι, (σ i + 2 * γ i * F) / (μ i + σ i * F + γ i * F ^ 2))
      (∑ i : ι, (2 * γ i * μ i - σ i ^ 2) / (μ i) ^ 2) 0 := by
    have hfn : (fun F : ℝ ↦ ∑ i : ι, (σ i + 2 * γ i * F) / (μ i + σ i * F + γ i * F ^ 2)) =
        ∑ i : ι, fun F : ℝ ↦ (σ i + 2 * γ i * F) / (μ i + σ i * F + γ i * F ^ 2) := by
      funext F; simp only [Finset.sum_apply]
    rw [hfn]
    refine HasDerivAt.sum fun i _ ↦ ?_
    have hnum : HasDerivAt (fun F : ℝ ↦ σ i + 2 * γ i * F) (2 * γ i) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul (2 * γ i)).congr_deriv
        (mul_one (2 * γ i))).const_add (σ i)
    have hden : HasDerivAt (fun F : ℝ ↦ μ i + σ i * F + γ i * F ^ 2) (σ i) 0 := by
      have h1 : HasDerivAt (fun F : ℝ ↦ μ i + σ i * F) (σ i) 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_mul (σ i)).congr_deriv (mul_one (σ i))).const_add (μ i)
      have h2 : HasDerivAt (fun F : ℝ ↦ γ i * F ^ 2) 0 0 := by
        refine ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (γ i)).congr_deriv ?_
        ring
      exact (h1.add h2).congr_deriv (add_zero (σ i))
    have hq := hnum.div hden (by simpa using (hμ i).ne')
    refine hq.congr_deriv ?_
    simp only [mul_zero, add_zero, zero_pow two_ne_zero]
    ring
  refine (hsec_sum.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [(hμ i).ne']

/-- **`ISO1` (`spin1TransversePair_logDet_secondDeriv_eq_neg_eleven_thirds`).**
    A spin-1 transverse gluon polarization pair `λ_±(F) = μ₀ (1 ± 2 F + F ^ 2 / 6)` has
    vanishing first derivative and exact `F = 0` second derivative `-11 / 3`, independent of
    both `κ > 0` and `μ₀ > 0`. -/
theorem spin1TransversePair_logDet_secondDeriv_eq_neg_eleven_thirds
    {κ μ₀ : ℝ} (hκ : 0 < κ) (hμ₀ : 0 < μ₀) :
    let μ : Fin 2 → ℝ := fun _ ↦ μ₀
    let σ : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 * μ₀ else -(2 * μ₀)
    let γ : Fin 2 → ℝ := fun _ ↦ (1 / 6 : ℝ) * μ₀
    HasDerivAt (backgroundLogDetFreeEnergy κ μ σ γ) 0 0 ∧
    HasDerivAt
      (fun F : ℝ ↦ (1 / 2 : ℝ) * ∑ i : Fin 2, (σ i + 2 * γ i * F) / (μ i + σ i * F + γ i * F ^ 2))
      (-(11 / 3 : ℝ)) 0 := by
  intro μ σ γ
  have h := hasDerivAt_backgroundLogDetFreeEnergy_first_and_second hκ μ σ γ (fun _ ↦ hμ₀)
  refine ⟨h.2.1.congr_deriv ?_, h.2.2.congr_deriv ?_⟩
  · simp only [μ, σ, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
    field_simp [hμ₀.ne']
    ring
  · simp only [μ, σ, γ, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
    field_simp [hμ₀.ne']
    norm_num

/-- **`ISO1` (`haarCancelled_nonTree_oneLoop_shift_eq_faithfulOneLoopSlope`).**
    Welds `chartPullback_cancels_haarExpJacobian` on `NonTreeLink4D Nc Nf` with
    `nielsenHughes_dyadic_shell_eq_oneLoopBetaShift2` and `faithfulOneLoopSlope`, contrasting
    strictly positive non-abelian anti-screening against the vanishing abelian `U(1)` foil. -/
theorem haarCancelled_nonTree_oneLoop_shift_eq_faithfulOneLoopSlope
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (hcR : F.c_R = killingRatio L)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (A : NonTreeLink4D Nc Nf → lieTangent (carrierRange L) (isClosed_carrierRange L))
    (hA : ∀ w : NonTreeLink4D Nc Nf, frobNorm (A w).1 ≤ 1 / 10)
    {detH Λ : ℝ} (hH : 0 < detH) (hΛ : 0 < Λ) :
    (Real.log (∏ w : NonTreeLink4D Nc Nf, haarExpJacobian (A w)) -
        (1 / 2 : ℝ) * Real.log ((∏ w : NonTreeLink4D Nc Nf, haarExpJacobian (A w)) ^ 2 * detH) =
      -(1 / 2 : ℝ) * Real.log detH) ∧
    ((-(1 / 2 : ℝ) *
          Matrix.trace (((2 : ℝ) • lorentzSpin1Gen 0 1) * ((2 : ℝ) • lorentzSpin1Gen 0 1)) -
        ((4 - 2 : ℝ) * (1 / 6 : ℝ))) *
      (∫ k in (Λ / 2)..Λ, (2 * Real.pi ^ 2 / (2 * Real.pi) ^ 4) * k⁻¹) *
      killingRatio L = faithfulOneLoopSlope F * Real.log 2) ∧
    0 < faithfulOneLoopSlope F * Real.log 2 ∧
    (∀ {d₀ k₀ : ℕ} (V_ab : Submodule ℝ (Matrix (Fin d₀) (Fin d₀) ℂ)),
      (∀ X ∈ V_ab, ∀ Y ∈ V_ab, X * Y = Y * X) →
      ∀ (e : Fin k₀ → V_ab) {X : Matrix (Fin d₀) (Fin d₀) ℂ}, X ∈ V_ab →
        subalgebraOneLoopShift2 V_ab e X = 0) := by
  have hcj := caswellJonesDyadicIncrement_pos_and_abelian_foil L F hcR one_pos
  have hnh := (nielsenHughes_dyadic_shell_eq_oneLoopBetaShift2 G L hΛ).1
  exact ⟨chartPullback_cancels_haarExpJacobian L A hA hH,
    hnh.trans hcj.2.2.1.symm, hcj.1, hcj.2.2.2⟩

/-! ## Section 2 (`ISO2`). Continuum shell `[ε, 1]`, lattice Riemann sums, and Symanzik sums -/

/-- **`ISO2` (`continuum4DShell_eq_faithfulOneLoopSlope_mul_log`).**
    On every momentum shell `ε ≤ k ≤ 1` (`0 < ε ≤ 1`), the four-dimensional Nielsen-Hughes
    spin-1 minus orbital continuum integral equals `faithfulOneLoopSlope F * Real.log (1 / ε)`. -/
theorem continuum4DShell_eq_faithfulOneLoopSlope_mul_log
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (hcR : F.c_R = killingRatio L) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    (-(1 / 2 : ℝ) *
        Matrix.trace (((2 : ℝ) • lorentzSpin1Gen 0 1) * ((2 : ℝ) • lorentzSpin1Gen 0 1)) -
      ((4 - 2 : ℝ) * (1 / 6 : ℝ))) *
      (∫ k in ε..(1 : ℝ), (2 * Real.pi ^ 2 / (2 * Real.pi) ^ 4) * k⁻¹) *
      killingRatio L = faithfulOneLoopSlope F * Real.log (1 / ε) := by
  have hnh := (nielsenHughes_spin1_minus_orbital_eq_11_div_3 (μ := 0) (ν := 1) (by decide)).2
  have hint_inv : (∫ k in ε..(1 : ℝ), k⁻¹) = Real.log (1 / ε) := by
    have hftc : (∫ k in ε..(1 : ℝ), k⁻¹) = Real.log 1 - Real.log ε := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx ↦ ?_)
        (ContinuousOn.intervalIntegrable (continuousOn_inv₀.mono fun x hx ↦ ?_))
      · rw [Set.uIcc_of_le hε_le] at hx
        exact Real.hasDerivAt_log (by linarith [hx.1])
      · rw [Set.uIcc_of_le hε_le] at hx
        exact (by linarith [hx.1] : x ≠ 0)
    rw [hftc, one_div, Real.log_inv, Real.log_one, zero_sub]
  rw [hnh, intervalIntegral.integral_const_mul, hint_inv]
  unfold faithfulOneLoopSlope
  rw [hcR]
  have hpi : 0 < Real.pi := Real.pi_pos
  field_simp [hpi.ne']
  ring

/-- Left-endpoint discrete lattice momentum-shell Riemann sum across `N` uniform subintervals of
    `[ε, 1]` with slope `c₁`. -/
def latticeShellLeftSum (c₁ ε : ℝ) (N : ℕ) : ℝ :=
  ∑ m ∈ Finset.range N, c₁ * ((1 - ε) / (N : ℝ)) * (ε + (1 - ε) * (m : ℝ) / (N : ℝ))⁻¹

private lemma sub_log_one_add_bounds_iso {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ z - Real.log (1 + z) ∧ z - Real.log (1 + z) ≤ z ^ 2 / 2 := by
  have hpos : 0 < 1 + z := by linarith
  have hnn : 0 ≤ z - Real.log (1 + z) := by
    have h := Real.log_le_sub_one_of_pos hpos
    linarith
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) z,
      HasDerivAt (fun t : ℝ ↦ t - Real.log (1 + t)) (s / (1 + s)) s := fun s hs ↦ by
    rw [Set.uIcc_of_le hz] at hs
    have hs1 : 1 + s ≠ 0 := by linarith [hs.1]
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 s := by
      simpa using (hasDerivAt_id s).const_add (1 : ℝ)
    refine ((hasDerivAt_id s).sub (by simpa [one_div] using h1.log hs1)).congr_deriv ?_
    field_simp [hs1]; ring
  have hf_cont : ContinuousOn (fun s : ℝ ↦ s / (1 + s)) (Set.uIcc 0 z) := by
    rw [Set.uIcc_of_le hz]
    exact ContinuousOn.div continuous_id.continuousOn
      (continuous_const.add continuous_id).continuousOn fun s hs ↦ by linarith [hs.1]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (ContinuousOn.intervalIntegrable hf_cont)
  simp only [add_zero, Real.log_one, sub_zero] at hftc
  have hhi : ∫ s in (0 : ℝ)..z, s / (1 + s) ≤ ∫ s in (0 : ℝ)..z, s :=
    intervalIntegral.integral_mono_on hz (ContinuousOn.intervalIntegrable hf_cont)
      (continuous_id.intervalIntegrable 0 z) fun s hs ↦ by
        rw [Set.Icc] at hs
        exact div_le_self hs.1 (by linarith [hs.1])
  have hid_int : ∫ s in (0 : ℝ)..z, s = z ^ 2 / 2 := by
    have hd2 : ∀ s ∈ Set.uIcc (0 : ℝ) z, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) s s := fun s _ ↦ by
      refine ((hasDerivAt_pow 2 s).div_const (2 : ℝ)).congr_deriv ?_; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 (continuous_id.intervalIntegrable 0 z)]
    ring
  exact ⟨hnn, by linarith⟩

/-- **`ISO2` (`latticeShellLeftSum_sub_continuum_abs_le`).**
    For `0 ≤ c₁`, `0 < ε ≤ 1`, and `1 ≤ N`, the discrete `N`-mode shell Riemann sum satisfies
    `0 ≤ latticeShellLeftSum c₁ ε N - c₁ * log(1 / ε) ≤ c₁ * (1 - ε) ^ 2 / (2 * ε ^ 2 * N)`. -/
theorem latticeShellLeftSum_sub_continuum_abs_le
    {c₁ ε : ℝ} (hc₁ : 0 ≤ c₁) (hε_pos : 0 < ε) (hε_le : ε ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ latticeShellLeftSum c₁ ε N - c₁ * Real.log (1 / ε) ∧
    |latticeShellLeftSum c₁ ε N - c₁ * Real.log (1 / ε)| ≤
      c₁ * (1 - ε) ^ 2 / (2 * ε ^ 2 * (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hN)
  let x : ℕ → ℝ := fun m ↦ ε + (1 - ε) * (m : ℝ) / (N : ℝ)
  have hx_pos : ∀ m : ℕ, 0 < x m := fun m ↦ by
    dsimp only [x]
    have hnn : 0 ≤ (1 - ε) * (m : ℝ) / (N : ℝ) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hε_le) (Nat.cast_nonneg m)) hN_pos.le
    linarith
  have hx_ge : ∀ m : ℕ, ε ≤ x m := fun m ↦ by
    dsimp only [x]
    have hnn : 0 ≤ (1 - ε) * (m : ℝ) / (N : ℝ) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hε_le) (Nat.cast_nonneg m)) hN_pos.le
    linarith
  have htele : (∑ m ∈ Finset.range N, (Real.log (x (m + 1)) - Real.log (x m))) =
      Real.log (1 / ε) := by
    rw [Finset.sum_range_sub (fun m ↦ Real.log (x m)) N]
    have hx0 : x 0 = ε := by simp [x]
    have hxN : x N = 1 := by
      dsimp only [x]
      rw [mul_div_cancel_right₀ _ hN_pos.ne']
      ring
    rw [hx0, hxN, one_div, Real.log_inv, Real.log_one, zero_sub]
  have hdiff_eq : latticeShellLeftSum c₁ ε N - c₁ * Real.log (1 / ε) =
      c₁ * ∑ m ∈ Finset.range N,
        (((1 - ε) / (N : ℝ)) / x m - (Real.log (x (m + 1)) - Real.log (x m))) := by
    have hlhs : latticeShellLeftSum c₁ ε N =
        c₁ * ∑ m ∈ Finset.range N, (((1 - ε) / (N : ℝ)) / x m) := by
      unfold latticeShellLeftSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [x]
      ring
    rw [hlhs, ← htele, ← mul_sub, ← Finset.sum_sub_distrib]
  set h : ℝ := (1 - ε) / (N : ℝ)
  have hh_nn : 0 ≤ h := div_nonneg (sub_nonneg.mpr hε_le) hN_pos.le
  have hterm_bounds : ∀ m : ℕ,
      0 ≤ h / x m - (Real.log (x (m + 1)) - Real.log (x m)) ∧
      h / x m - (Real.log (x (m + 1)) - Real.log (x m)) ≤ (h / ε) ^ 2 / 2 := fun m ↦ by
    have hxm_pos := hx_pos m
    have hxm1_eq : x (m + 1) = x m * (1 + h / x m) := by
      dsimp only [x, h]
      push_cast
      field_simp [hN_pos.ne', hxm_pos.ne']
      ring
    have hlog_step : Real.log (x (m + 1)) - Real.log (x m) = Real.log (1 + h / x m) := by
      have h1_pos : 0 < 1 + h / x m := by positivity
      rw [hxm1_eq, Real.log_mul hxm_pos.ne' h1_pos.ne']
      ring
    rw [hlog_step]
    have hz_nn : 0 ≤ h / x m := div_nonneg hh_nn hxm_pos.le
    have hb := sub_log_one_add_bounds_iso hz_nn
    have hz_le : h / x m ≤ h / ε :=
      div_le_div_of_nonneg_left hh_nn hε_pos (hx_ge m)
    refine ⟨hb.1, hb.2.trans ?_⟩
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hz_nn hz_le 2) zero_le_two
  have hsum_nn : 0 ≤ latticeShellLeftSum c₁ ε N - c₁ * Real.log (1 / ε) := by
    rw [hdiff_eq]
    exact mul_nonneg hc₁ (Finset.sum_nonneg fun m _ ↦ (hterm_bounds m).1)
  refine ⟨hsum_nn, ?_⟩
  rw [abs_of_nonneg hsum_nn, hdiff_eq]
  calc c₁ * ∑ m ∈ Finset.range N, (h / x m - (Real.log (x (m + 1)) - Real.log (x m)))
      ≤ c₁ * ∑ _m ∈ Finset.range N, ((h / ε) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ (hterm_bounds m).2) hc₁
    _ = c₁ * ((N : ℝ) * ((h / ε) ^ 2 / 2)) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = c₁ * (1 - ε) ^ 2 / (2 * ε ^ 2 * (N : ℝ)) := by
        dsimp only [h]
        field_simp [hN_pos.ne', hε_pos.ne']

private lemma sum_half_pow_le_two (J : ℕ) :
    (∑ j ∈ Finset.range (J + 1), ((1 / 2 : ℝ) ^ j)) ≤ 2 := by
  have hid : ∀ n : ℕ, (∑ j ∈ Finset.range n, ((1 / 2 : ℝ) ^ j)) =
      2 * (1 - (1 / 2 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
  rw [hid (J + 1)]
  have hp : 0 ≤ (1 / 2 : ℝ) ^ (J + 1) := by positivity
  linarith

/-- **`ISO2` (`dyadicTorusShellArtifact_abs_and_sum_le`).**
    Along the dyadic torus tower `N_j = 2 ^ j * M_0` (`1 ≤ M_0`, dyadic shell `ε = 1 / 2`), the
    lattice Riemann-sum one-loop artifact `τ_j` decays as `(c₁ / (2 * M_0)) * (1 / 2) ^ j` and
    is uniformly summable across all pyramid depths `J`: `∑_{j ≤ J} |τ_j| ≤ c₁ / M_0`. -/
theorem dyadicTorusShellArtifact_abs_and_sum_le
    {c₁ : ℝ} (hc₁ : 0 ≤ c₁) {M₀ : ℕ} (hM₀ : 1 ≤ M₀) (J : ℕ) :
    let τ : ℕ → ℝ := fun j ↦
      latticeShellLeftSum c₁ (1 / 2) (2 ^ j * M₀) - c₁ * Real.log 2
    (∀ j : ℕ, |τ j| ≤ (c₁ / (2 * (M₀ : ℝ))) * ((1 / 2 : ℝ) ^ j)) ∧
    (∑ j ∈ Finset.range (J + 1), |τ j|) ≤ c₁ / (M₀ : ℝ) := by
  intro τ
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hM₀)
  have hpt : ∀ j : ℕ, |τ j| ≤ (c₁ / (2 * (M₀ : ℝ))) * ((1 / 2 : ℝ) ^ j) := fun j ↦ by
    have hNj : 1 ≤ 2 ^ j * M₀ := Nat.mul_le_mul (Nat.one_le_pow j 2 (by norm_num)) hM₀
    have hb := (latticeShellLeftSum_sub_continuum_abs_le hc₁
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hNj).2
    have hlog : Real.log (1 / (1 / 2 : ℝ)) = Real.log 2 := by norm_num
    rw [hlog] at hb
    refine hb.trans (le_of_eq ?_)
    push_cast
    rw [_root_.one_div_pow]
    have h2j : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
    have hpow : (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ j = 1 := by
      rw [← mul_pow]; norm_num
    field_simp [hM₀_pos.ne', h2j]
    norm_num
    calc c₁ = c₁ * 1 := (mul_one c₁).symm
      _ = c₁ * ((1 / 2 : ℝ) ^ j * (2 : ℝ) ^ j) := by rw [hpow]
      _ = c₁ * (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j := by ring
  refine ⟨hpt, ?_⟩
  calc (∑ j ∈ Finset.range (J + 1), |τ j|)
      ≤ ∑ j ∈ Finset.range (J + 1), ((c₁ / (2 * (M₀ : ℝ))) * ((1 / 2 : ℝ) ^ j)) :=
        Finset.sum_le_sum fun j _ ↦ hpt j
    _ = (c₁ / (2 * (M₀ : ℝ))) * ∑ j ∈ Finset.range (J + 1), ((1 / 2 : ℝ) ^ j) := by
        rw [← Finset.mul_sum]
    _ ≤ (c₁ / (2 * (M₀ : ℝ))) * 2 :=
        mul_le_mul_of_nonneg_left (sum_half_pow_le_two J) (by positivity)
    _ = c₁ / (M₀ : ℝ) := by field_simp [hM₀_pos.ne']

private lemma sin_sub_self_bounds_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    Real.sin u ≤ u ∧ u - u ^ 3 / 6 ≤ Real.sin u := by
  have h1 : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ t := fun t ht ↦ by
    have hftc : ∫ s in (0 : ℝ)..t, Real.cos s = Real.sin t - Real.sin 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ Real.hasDerivAt_sin s) (Real.continuous_cos.intervalIntegrable 0 t)
    have hmono : ∫ s in (0 : ℝ)..t, Real.cos s ≤ ∫ _s in (0 : ℝ)..t, (1 : ℝ) :=
      intervalIntegral.integral_mono_on ht (Real.continuous_cos.intervalIntegrable 0 t)
        (continuous_const.intervalIntegrable 0 t) fun s _ ↦ Real.cos_le_one s
    simp only [Real.sin_zero, sub_zero, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_one] at hftc hmono
    linarith
  refine ⟨h1 u hu, ?_⟩
  have h2 : ∀ v : ℝ, 0 ≤ v → 1 - v ^ 2 / 2 ≤ Real.cos v := fun v hv ↦ by
    have hftc : ∫ t in (0 : ℝ)..v, Real.sin t = -Real.cos v - (-Real.cos 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (Real.hasDerivAt_cos t).neg.congr_deriv (by ring))
        (Real.continuous_sin.intervalIntegrable 0 v)
    have hmono : ∫ t in (0 : ℝ)..v, Real.sin t ≤ ∫ t in (0 : ℝ)..v, t :=
      intervalIntegral.integral_mono_on hv (Real.continuous_sin.intervalIntegrable 0 v)
        (continuous_id.intervalIntegrable 0 v) fun t ht ↦ h1 t ht.1
    have hid : ∫ t in (0 : ℝ)..v, t = v ^ 2 / 2 := by
      have hd2 : ∀ t ∈ Set.uIcc (0 : ℝ) v, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t :=
        fun t _ ↦ ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd2
        (continuous_id.intervalIntegrable 0 v)]
      ring
    simp only [Real.cos_zero] at hftc
    linarith
  have hftc3 : ∫ v in (0 : ℝ)..u, (1 - Real.cos v) = (u - Real.sin u) - (0 - Real.sin 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun v _ ↦ ((hasDerivAt_id v).sub (Real.hasDerivAt_sin v)))
      ((continuous_const.sub Real.continuous_cos).intervalIntegrable 0 u)
  have hmono3 : ∫ v in (0 : ℝ)..u, (1 - Real.cos v) ≤ ∫ v in (0 : ℝ)..u, (v ^ 2 / 2) :=
    intervalIntegral.integral_mono_on hu
      ((continuous_const.sub Real.continuous_cos).intervalIntegrable 0 u)
      (((continuous_id.pow 2).div_const 2).intervalIntegrable 0 u)
      fun v hv ↦ by linarith [h2 v hv.1]
  have hid3 : ∫ v in (0 : ℝ)..u, (v ^ 2 / 2) = u ^ 3 / 6 := by
    have hd3 : ∀ v ∈ Set.uIcc (0 : ℝ) u, HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6) (v ^ 2 / 2) v :=
      fun v _ ↦ ((hasDerivAt_pow 3 v).div_const 6).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd3
      (((continuous_id.pow 2).div_const 2).intervalIntegrable 0 u)]
    ring
  simp only [Real.sin_zero, sub_zero] at hftc3
  linarith

/-- **`ISO2` (`latticeSineDispersionSq_sub_continuum_le`).**
    Symanzik `O(a_sp ^ 2)` dispersion error: for every lattice spacing `a_sp > 0` and momentum
    `k ≥ 0`, `|((2 / a_sp) * sin(a_sp * k / 2)) ^ 2 - k ^ 2| ≤ (a_sp ^ 2 / 12) * k ^ 4`. -/
theorem latticeSineDispersionSq_sub_continuum_le
    {a_sp k : ℝ} (ha : 0 < a_sp) (hk : 0 ≤ k) :
    |((2 / a_sp) * Real.sin (a_sp * k / 2)) ^ 2 - k ^ 2| ≤ (a_sp ^ 2 / 12) * k ^ 4 := by
  set u : ℝ := a_sp * k / 2
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have hsin_sq_diff : |Real.sin u ^ 2 - u ^ 2| ≤ u ^ 4 / 3 := by
    by_cases hle3 : u ≤ 3
    · have hsin_nn : 0 ≤ Real.sin u :=
        Real.sin_nonneg_of_nonneg_of_le_pi hu (hle3.trans Real.pi_gt_three.le)
      have hb := sin_sub_self_bounds_of_nonneg hu
      have hdiff_nn : 0 ≤ u ^ 2 - Real.sin u ^ 2 := by nlinarith [hb.1, hsin_nn]
      have hrew : |Real.sin u ^ 2 - u ^ 2| = (u - Real.sin u) * (u + Real.sin u) := by
        rw [abs_sub_comm, abs_of_nonneg hdiff_nn]; ring
      rw [hrew]
      have h1 : u - Real.sin u ≤ u ^ 3 / 6 := by linarith [hb.2]
      have h2 : u + Real.sin u ≤ 2 * u := by linarith [hb.1]
      calc (u - Real.sin u) * (u + Real.sin u)
          ≤ (u ^ 3 / 6) * (2 * u) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = u ^ 4 / 3 := by ring
    · have hgt3 : 3 < u := not_le.mp hle3
      have hsin_le1 : Real.sin u ^ 2 ≤ 1 := Real.sin_sq_le_one u
      have hu2_gt9 : 9 ≤ u ^ 2 := by nlinarith
      have hdiff_nn : 0 ≤ u ^ 2 - Real.sin u ^ 2 := by linarith
      rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
      have hsin_sq_nn : 0 ≤ Real.sin u ^ 2 := sq_nonneg _
      nlinarith
  have hrew : ((2 / a_sp) * Real.sin u) ^ 2 - k ^ 2 =
      (4 / a_sp ^ 2) * (Real.sin u ^ 2 - u ^ 2) := by
    dsimp only [u]
    field_simp [ha.ne']
    ring
  rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < 4 / a_sp ^ 2)]
  calc (4 / a_sp ^ 2) * |Real.sin u ^ 2 - u ^ 2|
      ≤ (4 / a_sp ^ 2) * (u ^ 4 / 3) :=
        mul_le_mul_of_nonneg_left hsin_sq_diff (by positivity)
    _ = (a_sp ^ 2 / 12) * k ^ 4 := by
        dsimp only [u]
        field_simp [ha.ne']
        ring

private lemma sum_quarter_pow_eq (n : ℕ) :
    (∑ m ∈ Finset.range n, ((1 / 4 : ℝ) ^ m)) = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring

/-- **`ISO2` (`symanzikDyadicArtifact_sum_le`).**
    Along dyadic spacings `a_j = a_0 / 2 ^ j` (`a_0 ≥ 0`), the `O(a_j ^ 2)` Symanzik lattice
    artifacts satisfy `∑_{j ≤ J} a_j ^ 2 ≤ (4 / 3) * a_0 ^ 2` across all pyramid depths `J`. -/
theorem symanzikDyadicArtifact_sum_le {a₀ : ℝ} (_ha₀ : 0 ≤ a₀) (J : ℕ) :
    (∑ j ∈ Finset.range (J + 1), (a₀ / (2 : ℝ) ^ j) ^ 2) ≤ (4 / 3 : ℝ) * a₀ ^ 2 := by
  have hfn : (∑ j ∈ Finset.range (J + 1), (a₀ / (2 : ℝ) ^ j) ^ 2) =
      a₀ ^ 2 * ∑ j ∈ Finset.range (J + 1), ((1 / 4 : ℝ) ^ j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_pow, _root_.one_div_pow, ← pow_mul, mul_comm j 2, pow_mul]
    norm_num; ring
  rw [hfn, sum_quarter_pow_eq (J + 1)]
  have hp : 0 ≤ (1 / 4 : ℝ) ^ (J + 1) := by positivity
  have ha2 : 0 ≤ a₀ ^ 2 := sq_nonneg a₀
  nlinarith

/-! ## Section 3 (`ISO3`). 4D compliance telescope `O(4 ^ (-r))`, `0D`/`5D` foils, and lattice -/

/-- Four-dimensional `r`-rung base-mode compliance `1 / lam + (1 / a_ker) ∑_{m < r} 4 ^ (-m)`. -/
def baseModeCompliance4D (a_ker lam : ℝ) (r : ℕ) : ℝ :=
  1 / lam + (1 / a_ker) * ∑ m ∈ Finset.range r, ((1 / 4 : ℝ) ^ m)

/-- Four-dimensional `r`-rung base-mode renormalized quadratic form `1 / baseModeCompliance4D`. -/
def baseModeStiffness4D (a_ker lam : ℝ) (r : ℕ) : ℝ :=
  1 / baseModeCompliance4D a_ker lam r

/-- **`ISO3` (`baseModeStiffness4D_step_diff_le_four_inv_pow`).**
    Comparing `r` rungs vs `r + 1` rungs of 4D `4 ^ (-m)`-scaled stapled compliance (Task B3 Step 1
    bed): `|Q_{r+1}(lam) - Q_r(lam)| ≤ (lam ^ 2 / a_ker) * (1 / 4) ^ r`, and `Q_r(lam)` converges
    geometrically at rate `(1 / 4) ^ r` to `((3 / 4) * a_ker * lam) / ((3 / 4) * a_ker + lam)`. -/
theorem baseModeStiffness4D_step_diff_le_four_inv_pow
    {a_ker lam : ℝ} (ha : 0 < a_ker) (hlam : 0 < lam) (r : ℕ) :
    |baseModeStiffness4D a_ker lam (r + 1) - baseModeStiffness4D a_ker lam r| ≤
      (lam ^ 2 / a_ker) * ((1 / 4 : ℝ) ^ r) ∧
    |baseModeStiffness4D a_ker lam r -
        ((3 / 4 : ℝ) * a_ker * lam) / ((3 / 4 : ℝ) * a_ker + lam)| ≤
      (4 * lam ^ 2 / (3 * a_ker)) * ((1 / 4 : ℝ) ^ r) := by
  have hcomp_ge : ∀ n : ℕ, 1 / lam ≤ baseModeCompliance4D a_ker lam n := fun n ↦ by
    unfold baseModeCompliance4D
    have hnn : 0 ≤ (1 / a_ker) * ∑ m ∈ Finset.range n, ((1 / 4 : ℝ) ^ m) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ by positivity)
    linarith
  have hCr_ge := hcomp_ge r
  have hCr1_ge := hcomp_ge (r + 1)
  have h1lam_pos : 0 < 1 / lam := div_pos zero_lt_one hlam
  have hCr_pos : 0 < baseModeCompliance4D a_ker lam r := lt_of_lt_of_le h1lam_pos hCr_ge
  have hCr1_pos : 0 < baseModeCompliance4D a_ker lam (r + 1) := lt_of_lt_of_le h1lam_pos hCr1_ge
  have hstep_c : baseModeCompliance4D a_ker lam (r + 1) - baseModeCompliance4D a_ker lam r =
      (1 / a_ker) * ((1 / 4 : ℝ) ^ r) := by
    unfold baseModeCompliance4D
    rw [Finset.sum_range_succ]
    ring
  have hdiff1 : |baseModeStiffness4D a_ker lam (r + 1) - baseModeStiffness4D a_ker lam r| ≤
      (lam ^ 2 / a_ker) * ((1 / 4 : ℝ) ^ r) := by
    unfold baseModeStiffness4D
    have hsub : 1 / baseModeCompliance4D a_ker lam (r + 1) -
          1 / baseModeCompliance4D a_ker lam r =
        -(baseModeCompliance4D a_ker lam (r + 1) - baseModeCompliance4D a_ker lam r) /
          (baseModeCompliance4D a_ker lam r * baseModeCompliance4D a_ker lam (r + 1)) := by
      field_simp [hCr_pos.ne', hCr1_pos.ne']
      ring
    rw [hsub, hstep_c, abs_div, abs_neg,
      abs_of_pos (by positivity : 0 < (1 / a_ker) * ((1 / 4 : ℝ) ^ r)),
      abs_of_pos (mul_pos hCr_pos hCr1_pos)]
    have hden_ge : (1 / lam) * (1 / lam) ≤
        baseModeCompliance4D a_ker lam r * baseModeCompliance4D a_ker lam (r + 1) :=
      mul_le_mul hCr_ge hCr1_ge h1lam_pos.le hCr_pos.le
    calc ((1 / a_ker) * ((1 / 4 : ℝ) ^ r)) /
            (baseModeCompliance4D a_ker lam r * baseModeCompliance4D a_ker lam (r + 1))
        ≤ ((1 / a_ker) * ((1 / 4 : ℝ) ^ r)) / ((1 / lam) * (1 / lam)) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos h1lam_pos h1lam_pos) hden_ge
      _ = (lam ^ 2 / a_ker) * ((1 / 4 : ℝ) ^ r) := by
          field_simp [ha.ne', hlam.ne']
  refine ⟨hdiff1, ?_⟩
  set C_inf : ℝ := 1 / lam + 4 / (3 * a_ker)
  have hCinf_ge : 1 / lam ≤ C_inf := by
    dsimp only [C_inf]
    linarith [div_pos (by norm_num : (0 : ℝ) < 4) (by positivity : 0 < 3 * a_ker)]
  have hCinf_pos : 0 < C_inf := lt_of_lt_of_le h1lam_pos hCinf_ge
  have hQinf_eq : ((3 / 4 : ℝ) * a_ker * lam) / ((3 / 4 : ℝ) * a_ker + lam) = 1 / C_inf := by
    dsimp only [C_inf]
    have hden1 : (3 / 4 : ℝ) * a_ker + lam ≠ 0 := by positivity
    field_simp [ha.ne', hlam.ne', hden1]
  have htail_c : C_inf - baseModeCompliance4D a_ker lam r =
      (4 / (3 * a_ker)) * ((1 / 4 : ℝ) ^ r) := by
    dsimp only [C_inf]
    unfold baseModeCompliance4D
    rw [sum_quarter_pow_eq r]
    field_simp [ha.ne']
    ring
  rw [hQinf_eq]
  unfold baseModeStiffness4D
  have hsub2 : 1 / baseModeCompliance4D a_ker lam r - 1 / C_inf =
      (C_inf - baseModeCompliance4D a_ker lam r) /
        (baseModeCompliance4D a_ker lam r * C_inf) := by
    field_simp [hCr_pos.ne', hCinf_pos.ne']
  rw [hsub2, htail_c, abs_div,
    abs_of_pos (by positivity : 0 < (4 / (3 * a_ker)) * ((1 / 4 : ℝ) ^ r)),
    abs_of_pos (mul_pos hCr_pos hCinf_pos)]
  have hden2 : (1 / lam) * (1 / lam) ≤ baseModeCompliance4D a_ker lam r * C_inf :=
    mul_le_mul hCr_ge hCinf_ge h1lam_pos.le hCr_pos.le
  calc ((4 / (3 * a_ker)) * ((1 / 4 : ℝ) ^ r)) / (baseModeCompliance4D a_ker lam r * C_inf)
      ≤ ((4 / (3 * a_ker)) * ((1 / 4 : ℝ) ^ r)) / ((1 / lam) * (1 / lam)) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos h1lam_pos h1lam_pos) hden2
    _ = (4 * lam ^ 2 / (3 * a_ker)) * ((1 / 4 : ℝ) ^ r) := by
        field_simp [ha.ne', hlam.ne']

/-- **`ISO3` (`unscaledCompliance0D_foil`).**
    `0D` unscaled compliance foil: without 4D `4 ^ (-m)` block-volume scaling, `r` rungs of equal
    compliance `1 / a_ker` collapse the base stiffness to at most `a_ker / r → 0`. -/
theorem unscaledCompliance0D_foil
    {a_ker lam : ℝ} (ha : 0 < a_ker) (hlam : 0 < lam) {r : ℕ} (hr : 1 ≤ r) :
    1 / (1 / lam + (r : ℝ) / a_ker) ≤ a_ker / (r : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hr)
  have hge : (r : ℝ) / a_ker ≤ 1 / lam + (r : ℝ) / a_ker := by
    linarith [div_pos zero_lt_one hlam]
  calc 1 / (1 / lam + (r : ℝ) / a_ker)
      ≤ 1 / ((r : ℝ) / a_ker) :=
        div_le_div_of_nonneg_left zero_le_one (div_pos hr_pos ha) hge
    _ = a_ker / (r : ℝ) := one_div_div (r : ℝ) a_ker

/-- **`ISO3` (`fiveDimShellIntegral_linear_cutoff_foil`).**
    `5D` `SU(2)` non-renormalizability foil: in `d = 5`, the dyadic momentum-shell integral
    `∫_{Λ / 2}^Λ k ^ 4 * (k ^ 4)⁻¹ dk` equals `Λ / 2`, scaling linearly with the UV cutoff `Λ`
    rather than remaining cutoff-invariant like 4D `Real.log 2 / (8 * π ^ 2)`. -/
theorem fiveDimShellIntegral_linear_cutoff_foil {Λ : ℝ} (hΛ : 0 < Λ) :
    (∫ k in (Λ / 2)..Λ, k ^ 4 * (k ^ 4)⁻¹) = Λ / 2 ∧
    (∫ k in ((16 * Λ) / 2)..(16 * Λ), k ^ 4 * (k ^ 4)⁻¹) =
      16 * (∫ k in (Λ / 2)..Λ, k ^ 4 * (k ^ 4)⁻¹) := by
  have heval : ∀ M : ℝ, 0 < M → (∫ k in (M / 2)..M, k ^ 4 * (k ^ 4)⁻¹) = M / 2 := fun M hM ↦ by
    have hle : M / 2 ≤ M := by linarith
    have hcongr : ∫ k in (M / 2)..M, k ^ 4 * (k ^ 4)⁻¹ = ∫ _k in (M / 2)..M, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun k hk ↦ ?_
      rw [Set.uIcc_of_le hle] at hk
      have hk_pos : 0 < k := by linarith [hk.1]
      exact mul_inv_cancel₀ (pow_ne_zero 4 hk_pos.ne')
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  have h1 := heval Λ hΛ
  have h16 := heval (16 * Λ) (by positivity)
  refine ⟨h1, ?_⟩
  rw [h1, h16]
  ring

/-- **`ISO3` (`oneRung_coarseLink_integratedSlice_softening_on_ymExpect4D`).**
    Binds `ymExpect4D` and `coarseBoltzmann4D` on any doubled 4D torus across all compact
    connected simple Lie groups `(G, L)`: expresses `coarseBoltzmann4D` as `wilsonPartition4D *
    ymExpect4D` and proves that integrating out the fine slice softens the coarse free energy
    `-log coarseBoltzmann4D` by `-a ^ 2 * softFibreVar ≤ 0`. -/
theorem oneRung_coarseLink_integratedSlice_softening_on_ymExpect4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (a β : ℝ) (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L)
    (X : rangeTangent L) (t : ℝ) :
    coarseBoltzmann4D (carrierRange L)
        (stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a)
        (matrixPlaq L) β (coarseCurve L ℓ₀ V X t) =
      wilsonPartition4D (carrierRange L) (matrixPlaq L) β Nf *
        ymExpect4D (carrierRange L) (matrixPlaq L) β Nf
          (fun U ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
            (coarseCurve L ℓ₀ V X t)) ∧
    HasDerivAt
      (fun τ : ℝ ↦ -Real.log (coarseBoltzmann4D (carrierRange L)
        (stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a)
        (matrixPlaq L) β (coarseCurve L ℓ₀ V X τ)))
      (-(a * softFibreMean (carrierRange L) (matrixPlaq L) β
        (fun U ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
          (coarseCurve L ℓ₀ V X t))
        (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) t))) t ∧
    HasDerivAt
      (fun τ : ℝ ↦ -(a * softFibreMean (carrierRange L) (matrixPlaq L) β
        (fun U ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
          (coarseCurve L ℓ₀ V X τ))
        (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) τ)))
      (-(a * softFibreMean (carrierRange L) (matrixPlaq L) β
          (fun U ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
            (coarseCurve L ℓ₀ V X t))
          (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * (X.1 * 1)) t)) -
        a ^ 2 * softFibreVar (carrierRange L) (matrixPlaq L) β
          (fun U ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
            (coarseCurve L ℓ₀ V X t))
          (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) t)) t ∧
    0 ≤ a ^ 2 * softFibreVar (carrierRange L) (matrixPlaq L) β
      (fun U ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
        (coarseCurve L ℓ₀ V X t))
      (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) t) := by
  have hs := continuous_matrixPlaq L
  have h1 := coarseBoltzmann4D_eq_partition_mul (G := carrierRange L)
    (K := stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a)
    hs β (coarseCurve L ℓ₀ V X t)
  have hd1 : HasDerivAt
      (fun τ : ℝ ↦ -Real.log (coarseBoltzmann4D (carrierRange L)
        (stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a)
        (matrixPlaq L) β (coarseCurve L ℓ₀ V X τ)))
      (-(a * softFibreMean (carrierRange L) (matrixPlaq L) β
        (fun U ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
          (coarseCurve L ℓ₀ V X t))
        (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) t))) t :=
    (hasDerivAt_log_coarseBoltzmann4D_stapled_oneParam L
      (Nf := Nf) (Nc := Nc) a β ℓ₀ V X t).neg
  have hd2 : HasDerivAt
      (fun τ : ℝ ↦ -(a * softFibreMean (carrierRange L) (matrixPlaq L) β
        (fun U ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
          (coarseCurve L ℓ₀ V X τ))
        (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) τ)))
      (-(a * softFibreMean (carrierRange L) (matrixPlaq L) β
          (fun U ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
            (coarseCurve L ℓ₀ V X t))
          (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * (X.1 * 1)) t)) -
        a ^ 2 * softFibreVar (carrierRange L) (matrixPlaq L) β
          (fun U ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
            (coarseCurve L ℓ₀ V X t))
          (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) t)) t := by
    have h0 := (hasDerivAt_coarse_stapled_first_variation_oneParam L
      (Nf := Nf) (Nc := Nc) a β ℓ₀ V X t).neg
    exact h0.congr_deriv (by ring)
  have hvar := softFibreVar_nonneg hs β
    (continuous_stapledBlockKer_left (carrierRange L) (Nf := Nf) (Nc := Nc) hs a
      (coarseCurve L ℓ₀ V X t))
    (fun U ↦ stapledBlockKer_pos (carrierRange L) hs a U (coarseCurve L ℓ₀ V X t))
    (continuous_stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) t)
  exact ⟨h1, hd1, hd2, mul_nonneg (sq_nonneg a) hvar⟩

end

end Aperanton.IntegratedSliceStiffnessOneLoopStep4D
