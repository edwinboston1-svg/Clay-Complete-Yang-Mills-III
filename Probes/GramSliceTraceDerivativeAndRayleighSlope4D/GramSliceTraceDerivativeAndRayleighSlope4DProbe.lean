/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D

/-!
# Sighted Probe for `Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D`

Exercises `GSTR1`–`GSTR4` across:
1. Complex (`ℂ`) non-commuting Hermitian matrix family with a kernel mode (`λ = 0`),
2. Rényi-`1/2` KL inequality and single-point Rayleigh defect derivative bound (`GSTR2`),
3. Concrete `SU2Group` and `SU3Group` `gramSlice` differentiability, `polyAxis0Defect` binding,
   and `1 / 45 → 1 / 80` rung (`GSTR3`), and
4. `2 × 2` and `3 × 3` eigenvalue-crossing foils (`GSTR4`).
-/

set_option autoImplicit false

namespace Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D.Probe

open Filter Set Topology MeasureTheory Matrix
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.TraceRung
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D

/-- Complex Hermitian `2 × 2` family `!![2 + b, I * b; -I * b, 0]` whose value at `b = 0` has a
    zero eigenvalue (`λ = 0`) and does NOT commute with its derivative `!![1, I; -I, 0]`. -/
noncomputable def complexKernelFamily (b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(2 + b : ℂ), Complex.I * (b : ℂ); -Complex.I * (b : ℂ), 0]

noncomputable def complexKernelDeriv : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ), Complex.I; -Complex.I, 0]

theorem probe_complex_noncommuting_and_kernel_vanishing :
    complexKernelFamily 0 * complexKernelDeriv ≠ complexKernelDeriv * complexKernelFamily 0 ∧
    ∃ hT : (complexKernelFamily 0).IsHermitian,
      HasDerivAt (fun b ↦ ((complexKernelFamily b) ^ 3).trace)
        ((3 : ℕ) • ((complexKernelFamily 0) ^ 2 * complexKernelDeriv).trace) 0 ∧
      RCLike.re (((complexKernelFamily 0) ^ 2 * complexKernelDeriv).trace) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ hT.eigenvalues i ≠ 0),
          (hT.eigenvalues i) ^ 2 * rayleighDiag hT complexKernelDeriv i := by
  have hnc :
      complexKernelFamily 0 * complexKernelDeriv ≠ complexKernelDeriv * complexKernelFamily 0 := by
    intro heq
    have h01 := congrFun (congrFun heq 0) 1
    simp [complexKernelFamily, complexKernelDeriv, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hH : (complexKernelFamily 0).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [complexKernelFamily]
  have hentry : ∀ i j : Fin 2,
      HasDerivAt (fun b ↦ complexKernelFamily b i j) (complexKernelDeriv i j) 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp [complexKernelFamily, complexKernelDeriv]
    · simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id 0)).const_add 2
    · have hc := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id 0)).const_mul
        Complex.I
      simpa using hc
    · have hc := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id 0)).const_mul
        (-Complex.I)
      simpa using hc
    · exact hasDerivAt_const 0 0
  refine ⟨hnc, hH, hasDerivAt_matrix_pow_trace_eq_nsmul hentry 3,
    (hermitian_pow_mul_trace_eq_sum_rayleigh (T' := complexKernelDeriv) hH 3).2.2.1 (by decide)⟩

theorem probe_crossing_and_su2_su3 :
    (¬ DifferentiableAt ℝ
      (fun b : ℝ ↦ Finset.univ.sup' Finset.univ_nonempty (crossing2x2_isHermitian b).eigenvalues)
      0) ∧
    (∃ i₀ : Fin 3,
      (crossing3x3_isHermitian 0).eigenvalues i₀ = 3 ∧
      rayleighDefectDeriv (crossing3x3_isHermitian 0) crossing3x3Deriv i₀ 1 ≤
        2 * (1 / Real.log 3) * tracePowDefect (crossing3x3 0) 1 +
          (1 / Real.log 3) * tracePowDefect (crossing3x3 0) 2) ∧
    polyAxis0Defect SU2Group su2FundRep 0 2 1 (fun _ ↦ 2) = 0 ∧
    polyAxis0Defect SU3Group su3FundRep 0 2 1 (fun _ ↦ 2) = 0 ∧
    polyAxis0Defect SU3Group su3FundRep 2 0 2 (fun _ ↦ 2) ≤ 0 ∧
    0 < faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (by decide)) := by
  have hc2 := crossing2x2_top_not_diff_and_smooth_defect (L := 1) le_rfl
  obtain ⟨i₀, hi3, -, hle3⟩ := crossing3x3_excited_crossing_rayleigh_bound (L := 1) le_rfl
  have hsu := su2_su3_gramSlice_concrete_checks (fun _ : Fin 3 ↦ 2) 2 1
    (β₀ := 1) (β₁ := 2) zero_lt_one (by norm_num)
  exact ⟨hc2.2.1, ⟨i₀, hi3, hle3⟩, hsu.1, hsu.2.1,
    (hsu.2.2.2.2.1 2 ⟨by norm_num, le_rfl⟩).2, hsu.2.2.2.2.2⟩

theorem probe_summed_rayleigh_signature
    {T : ℝ → Matrix (Fin 3) (Fin 3) ℂ} {T' : Matrix (Fin 3) (Fin 3) ℂ}
    (hderiv : ∀ i j : Fin 3, HasDerivAt (fun b ↦ T b i j) (T' i j) 0)
    (hT : (T 0).IsHermitian) (hnn : ∀ i : Fin 3, 0 ≤ hT.eigenvalues i)
    {i₀ : Fin 3} (hi₀ : 0 < hT.eigenvalues i₀)
    (htop : ∀ i : Fin 3, hT.eigenvalues i ≤ hT.eigenvalues i₀)
    (hdn_sum :
      ∑ i ∈ excitedPosModes hT i₀,
        (hT.eigenvalues i / hT.eigenvalues i₀) ^ 2 *
          (rayleighDiag hT T' i / hT.eigenvalues i - rayleighDiag hT T' i₀ / hT.eigenvalues i₀) ≤
      ∑ i ∈ excitedPosModes hT i₀,
        (hT.eigenvalues i / hT.eigenvalues i₀) ^ 2 *
          Real.log (hT.eigenvalues i₀ / hT.eigenvalues i))
    (hup_sum :
      ∑ i ∈ excitedPosModes hT i₀,
        (hT.eigenvalues i / hT.eigenvalues i₀) ^ 4 *
          (rayleighDiag hT T' i₀ / hT.eigenvalues i₀ - rayleighDiag hT T' i / hT.eigenvalues i) ≤
      ∑ i ∈ excitedPosModes hT i₀,
        (hT.eigenvalues i / hT.eigenvalues i₀) ^ 4 *
          Real.log (hT.eigenvalues i₀ / hT.eigenvalues i)) :
    rayleighDefectDeriv hT T' i₀ 1 ≤
      2 * tracePowDefect (T 0) 1 + tracePowDefect (T 0) 2 := by
  have hr := rayleigh_renyiHalf_defect_deriv_le_of_summed hderiv hT hnn hi₀ htop
    (L := 1) le_rfl (γ_dn := 1) (γ_up := 1) zero_le_one zero_le_one
    (by simpa using hdn_sum) (by simpa using hup_sum)
  simpa using hr.2.2

theorem probe_rung_signature_su3
    (hA₀ : swapDefect4D SU3Group (charPlaq SU3Group su3FundRep) 1 2 ≤ 1 / 900)
    (hsub : ∀ᶠ K : ℕ in atTop, ∀ b ∈ Icc (1 : ℝ) 2,
      polyAxis0Defect SU3Group su3FundRep b K 4 (slice4 2) ≤ 1 / 45 →
        2 * (1 : ℝ) * polyAxis0Defect SU3Group su3FundRep b K 2 (slice4 2) +
          (1 : ℝ) * (1 / 45) ≤ 11 / 900 ∧
          GramSliceRayleighRates SU3Group (slice4 2) su3FundRep b K 1 1) :
    swapDefect4D SU3Group (charPlaq SU3Group su3FundRep) 2 64 ≤ 1 / 80 := by
  have hr := swapDefect4D_rung_of_eventually_rayleigh_stretch SU3Group su3FundRep
    (β₀ := 1) (β₁ := 2) (γ_dn := 1) (γ_up := 1) (S_max := 11 / 900)
    zero_lt_one (by norm_num) zero_le_one zero_le_one (by norm_num) (by norm_num) 2 hA₀ hsub
  simpa using hr.2

end Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D.Probe
