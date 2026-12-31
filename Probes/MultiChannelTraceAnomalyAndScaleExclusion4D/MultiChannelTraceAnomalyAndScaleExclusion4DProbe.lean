/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4D

/-!
# Known answers `K1`–`K4` for `Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4D`

Serves `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`,
Section 27.2:

1. `K1` (`k1_af_twoPoint_powerLaw_exclusion_and_trace_positivity`): concrete verification on
   `twoPointRadialAF 3` (`c_AF = 3 > 0`, all `Δ_φ : ℝ`, `A ≠ 0` excluded, `A = 0` attained at
   `Δ_φ = 4`) and `MCTA1b` trace-anomaly spectral positivity at `c_anom = 2` on `ℂ`.
2. `K2` (`k2_massGap_ir_exclusion_sharpness_and_pythagorean_sub`): concrete verification of
   `MCTA2a` at `Δ = 1` on `r ↦ Real.exp (-r)`, `Δ = 0` constant sharpness foil `F ≡ 1`, and
   `MCTA2b` Pythagorean vacuum-subtraction on `ℂ`.
3. `K3` (`k3_su2_cube4_centered_stress_div_aniso_and_double_scale_foil`): concrete lattice
   verification on `SU2Group`, `cube4 4` (`β = 2`, `a = 1/4`) of `MCTA3a` (exact centered diagonal
   trace, torus-sum `∑ x, latRenormSymDivStress = 0`, and `SW2` anisotropic covariance response)
   plus the `κ = 2` scaling falsifier (`MCTA3c`).
4. `K4` (`k4_su2_excited_noether_lift_and_clayComplete_cft_exclusion`): concrete instantiation on
   `SU2Group` of `MCTA3b` (lifting `1 ≤ r ∧ 1 ≤ s` Noether normalization to all `r, s`) and
   `MCTA4a` on any `Q : ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup`.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecCellReflection4D Aperanton.ContinuumO4Restoration4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.LorentzForwardTube4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4D

noncomputable section

/-- **`K1` (`k1_af_twoPoint_powerLaw_exclusion_and_trace_positivity`):**
    Concrete verification of `MCTA1a` on `twoPointRadialAF 3` (`c_AF = 3 > 0`, refuting every
    `Δ_φ : ℝ` and `A ≠ 0` while attaining `A = 0` at `Δ_φ = 4`) and of `MCTA1b` at `c_anom = 2`
    on the Hilbert space `ℂ` using the Lebesgue integral functional `f ↦ ∫ x, f x`. -/
theorem k1_af_twoPoint_powerLaw_exclusion_and_trace_positivity :
    (∀ (Δ_φ A : ℝ), A ≠ 0 →
      ¬ Tendsto (fun r : ℝ ↦ r ^ (2 * Δ_φ) * twoPointRadialAF 3 r)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 A)) ∧
    Tendsto (fun r : ℝ ↦ r ^ (2 * (4 : ℝ)) * twoPointRadialAF 3 r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) ∧
    (let ev0 : SchwartzMap Spacetime4 ℂ →L[ℂ] ℂ :=
        SchwartzMap.integralCLM ℂ (volume : Measure Spacetime4)
     let ch_st : Fin 4 → Fin 4 → SchwartzMap Spacetime4 ℂ →L[ℂ] ℂ :=
        fun μ ν ↦ if μ = 0 ∧ ν = 0 then (2 : ℂ) • ev0 else 0
     (∃ f : SchwartzMap Spacetime4 ℂ,
        0 < ‖∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) • ch_st μ μ f‖ ^ 2) ∧
     ¬ ∀ f : SchwartzMap Spacetime4 ℂ,
        (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) • ch_st μ μ f) = 0) := by
  have hc3 : (0 : ℝ) < 3 := by norm_num
  have hlim3 : Tendsto (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * twoPointRadialAF 3 r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 3) :=
    (cAFCube_and_twoPointRadialAF_laws
      (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
        (fun _ _ h ↦ Subtype.ext (Subtype.ext h)))
      su2IsCompactConnectedSimpleLieGroup one_pos hc3).2.2.2.2.2.2.2.2.2.2.2
  have hm1 := af_log_twoPoint_refutes_all_powerLaws_and_cft_scaling (twoPointRadialAF 3) hc3 hlim3
  refine ⟨hm1.1, hm1.2.2.2, ?_⟩
  dsimp only
  let ev0 : SchwartzMap Spacetime4 ℂ →L[ℂ] ℂ :=
    SchwartzMap.integralCLM ℂ (volume : Measure Spacetime4)
  let ch_st : Fin 4 → Fin 4 → SchwartzMap Spacetime4 ℂ →L[ℂ] ℂ :=
    fun μ ν ↦ if μ = 0 ∧ ν = 0 then (2 : ℂ) • ev0 else 0
  have htr : ∀ f : SchwartzMap Spacetime4 ℂ,
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) • ch_st μ μ f) = (2 : ℂ) • ev0 f := fun f ↦ by
    simp [Fin.sum_univ_four, minkowskiMetricSign, ch_st]
  have h0pp_nz : ∃ f : SchwartzMap Spacetime4 ℂ, ev0 f ≠ 0 := by
    refine ⟨cubeBump4D 1 one_pos 0, ?_⟩
    have hre_pos : 0 < (∫ v : Spacetime4, cubeBump4D 1 one_pos 0 v).re := by
      have hint_re : (∫ v : Spacetime4, cubeBump4D 1 one_pos 0 v).re =
          ∫ v : Spacetime4, (cubeBump4D 1 one_pos 0 v).re :=
        (Complex.reCLM.integral_comp_comm
          ((cubeBump4D 1 one_pos 0).integrable (μ := volume))).symm
      rw [hint_re]
      exact MeasureTheory.integral_pos_of_integrable_nonneg_nonzero (x := (0 : Spacetime4))
        (Complex.continuous_re.comp (cubeBump4D 1 one_pos 0).continuous)
        (Complex.reCLM.integrable_comp ((cubeBump4D 1 one_pos 0).integrable (μ := volume)))
        (fun v ↦ cubeBump4D_re_nonneg 1 one_pos 0 v)
        (cubeBump4D_re_center_pos 1 one_pos 0).ne'
    intro h0
    dsimp only [ev0] at h0
    rw [SchwartzMap.integralCLM_apply] at h0
    have hre := congrArg Complex.re h0
    rw [Complex.zero_re] at hre
    linarith
  have hm1b := trace_anomaly_obstruction_and_spectral_positivity
    (2 : ℝ) (by norm_num) ch_st ev0 htr h0pp_nz
  exact ⟨hm1b.2.2.1, hm1b.2.2.2⟩

/-- **`K2` (`k2_massGap_ir_exclusion_sharpness_and_pythagorean_sub`):**
    Concrete verification of `MCTA2a` on `r ↦ Real.exp (-r)` (`Δ = 1 > 0`, refuting every IR
    power-law lower bound and exact IR scale homogeneity), the sharp `Δ = 0` constant foil
    `F ≡ 1`, and `MCTA2b`'s Pythagorean vacuum-subtraction identity on `ℂ`. -/
theorem k2_massGap_ir_exclusion_sharpness_and_pythagorean_sub :
    (∀ (Δ_φ A : ℝ), 0 < A →
      ¬ (∀ᶠ r : ℝ in atTop, A * r ^ (-(2 * Δ_φ)) ≤ |Real.exp (-r)|)) ∧
    (¬ ∃ Δ_φ : ℝ, ∀ (lam : ℝ), 0 < lam → ∀ (r : ℝ), 0 < r →
      Real.exp (-(lam * r)) = lam ^ (-(2 * Δ_φ)) * Real.exp (-r)) ∧
    ((∀ r : ℝ, |(1 : ℝ)| ≤ 1 * Real.exp (-(0 : ℝ) * r)) ∧
      ∀ (lam r : ℝ), 0 < lam → 0 < r →
        (1 : ℝ) = lam ^ (-(2 * (0 : ℝ))) * (1 : ℝ)) ∧
    (‖((3 : ℂ) + 4 * Complex.I) - ⟪(1 : ℂ), (3 : ℂ) + 4 * Complex.I⟫_ℂ • (1 : ℂ)‖ ^ 2 =
      ‖(3 : ℂ) + 4 * Complex.I‖ ^ 2 - ‖⟪(1 : ℂ), (3 : ℂ) + 4 * Complex.I⟫_ℂ‖ ^ 2) := by
  have hm2 := mass_gap_refutes_ir_scale_invariance_and_power_law_tail
    (fun r : ℝ ↦ Real.exp (-r)) (r₀ := 0) (C := 1) (Δ := 1) one_pos zero_le_one
    (fun r _ ↦ by
      rw [abs_of_pos (Real.exp_pos _), one_mul]
      have harg : -(1 : ℝ) * r = -r := by ring
      rw [harg])
  have hnz : ∃ r₁ : ℝ, 0 < r₁ ∧ Real.exp (-r₁) ≠ 0 := ⟨1, one_pos, (Real.exp_pos _).ne'⟩
  have hpyth : ‖((3 : ℂ) + 4 * Complex.I) -
        ⟪(1 : ℂ), (3 : ℂ) + 4 * Complex.I⟫_ℂ • (1 : ℂ)‖ ^ 2 =
      ‖(3 : ℂ) + 4 * Complex.I‖ ^ 2 - ‖⟪(1 : ℂ), (3 : ℂ) + 4 * Complex.I⟫_ℂ‖ ^ 2 := by
    have h1 : ⟪(1 : ℂ), (3 : ℂ) + 4 * Complex.I⟫_ℂ = (3 : ℂ) + 4 * Complex.I := by
      rw [RCLike.inner_apply', map_one, one_mul]
    rw [h1, smul_eq_mul, mul_one, sub_self, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      sub_self]
  exact ⟨hm2.1, hm2.2.1 hnz, hm2.2.2, hpyth⟩

/-- **`K3` (`k3_su2_cube4_centered_stress_div_aniso_and_double_scale_foil`):**
    Concrete lattice verification on `SU2Group`, `cube4 4` (`β = 2`, `a = 1/4`) of `MCTA3a`
    (exact centered diagonal trace `= Z_trace_mix * φ_0pp`, exact torus-sum vanishing of
    `latRenormSymDivStress`, and exact `SW2` anisotropic covariance response on `O ≡ 1`) plus
    the concrete `κ = 2` inhomogeneous scaling falsifier (`MCTA3c`). -/
theorem k3_su2_cube4_centered_stress_div_aniso_and_double_scale_foil
    (base : CurvatureRenormTower4D) :
    let L2 := su2IsCompactConnectedSimpleLieGroup
    let N_lat : ℕ → ℕ := fun _ ↦ 4
    let β_lat : ℕ → ℝ := fun _ ↦ 2
    let φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → SU2Group) → ℝ :=
      fun _ x U ↦ plaqCubeCellField L2.carrier.wilsonPlaq x U
    let P_ctr := mcFullyCenteredRenormTower4D L2.carrier N_lat β_lat base
    (∀ (x : Site4D (cube4 4)) (U : Link4D (cube4 4) → SU2Group),
      (∑ μ : Fin 4, latticeChannelObs4D L2.carrier L2.carrier.rep N_lat φ_0pp P_ctr
        (embedTag4D (.stress2pp μ μ)) 0 x U) =
        P_ctr.Z_trace_mix 0 * φ_0pp 0 x U) ∧
    (∀ (ν : Fin 4) (U : Link4D (cube4 4) → SU2Group),
      (∑ x : Site4D (cube4 4),
        latRenormSymDivStress L2.carrier L2.carrier.rep N_lat φ_0pp P_ctr (1 / 4) 0 ν x U) = 0) ∧
    HasDerivAt
      (fun ξ : ℝ ↦ P_ctr.Z_2pp_diag 0 *
        anisoWilsonExpect4D SU2Group L2.carrier.wilsonPlaq (2 + ξ) (2 - ξ) (cube4 4) (fun _ ↦ 1))
      (2 * L2.carrier.wilsonPlaq 1 *
        (ymExpect4D SU2Group L2.carrier.wilsonPlaq 2 (cube4 4)
          (fun U ↦ (∑ x : Site4D (cube4 4),
            latticeChannelObs4D L2.carrier L2.carrier.rep N_lat φ_0pp P_ctr
              (embedTag4D (.stress2pp 0 0)) 0 x U) * 1) -
         (1 / 4 : ℝ) * P_ctr.Z_trace_mix 0 *
           ymExpect4D SU2Group L2.carrier.wilsonPlaq 2 (cube4 4)
             (fun U ↦ (∑ x : Site4D (cube4 4), φ_0pp 0 x U) * 1)))
      0 ∧
    (¬ Tendsto (fun _ : ℕ ↦ (2 : ℂ) * (1 : ℂ)) atTop (𝓝 (1 : ℂ))) := by
  intro L2 N_lat β_lat φ_0pp P_ctr
  have hcont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_0pp m x) :=
    fun _ x ↦ continuous_plaqCubeCellField L2.carrier.continuous_wilsonPlaq x
  have hm3 := mcFullyCenteredRenormTower_stress_trace_div_and_aniso_response
    L2.carrier L2.carrier.rep N_lat β_lat base φ_0pp hcont 0 2 (1 / 4)
    (O := fun _ ↦ (1 : ℝ)) continuous_const
  have hfoil := (stress_double_scaling_preserves_homog_ward_refutes_noether
    (H := ℂ) (2 : ℝ) (1 : ℝ) (by norm_num) (by norm_num) one_ne_zero
    (fun _ _ ↦ 0) (0 : SchwartzMap Spacetime4 ℂ →L[ℂ] ℂ)
    (fun _ _ ↦ rfl)
    (fun _ _ ↦ by simpa using hasDerivAt_const (0 : ℝ) (0 : ℂ))
    (fun _ ↦ by simp)
    (fun _ ↦ (1 : ℂ)) (1 : ℂ) one_ne_zero tendsto_const_nhds).2.2.2.2
  exact ⟨hm3.1, hm3.2.1, hm3.2.2, hfoil⟩

/-- **`K4` (`k4_su2_excited_noether_lift_and_clayComplete_cft_exclusion`):**
    Concrete instantiation on `SU2Group` of `MCTA3b` (lifting excited-only `1 ≤ r ∧ 1 ≤ s`
    Noether normalization to all `r, s : ℕ`) and `MCTA4a` on any
    `Q : ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup`. -/
theorem k4_su2_excited_noether_lift_and_clayComplete_cft_exclusion
    (Q : ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup)
    (hSchw1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1, Q.schwinger 1 f₁ = 0)
    (hExc : ∀ (r s : ℕ), 1 ≤ r → 1 ≤ s →
      ∀ (αs : Fin r → Q.jw1_local_poly.ChannelIdx) (βs : Fin s → Q.jw1_local_poly.ChannelIdx)
        {R₀ : ℝ} (hR₀ : 0 < R₀)
        (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
        (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (ν : Fin 4),
        let φ_g := Q.jw1_local_poly.mixedState r αs (schwartzProdOfCpt r R₀ f hR₀ hf)
        let ψ_g := Q.jw1_local_poly.mixedState s βs (schwartzProdOfCpt s R₀ g hR₀ hg)
        Tendsto (fun R_idx : ℕ ↦
          ⟪φ_g, stressBorchersOp Q.jw1_local_poly 0 ν (canonicalSpatialCutoffSeq R_idx)
            ⟨ψ_g, mixedState_mem_D_borchers Q.jw1_local_poly s βs _⟩⟫_ℂ)
          atTop (𝓝 ⟪φ_g, P_borchers Q.jw1_local_poly ν
            ⟨ψ_g, mixedState_mem_D_borchers Q.jw1_local_poly s βs _⟩⟫_ℂ)) :
    (∀ (r s : ℕ) (αs : Fin r → Q.jw1_local_poly.ChannelIdx)
      (βs : Fin s → Q.jw1_local_poly.ChannelIdx)
      {R₀ : ℝ} (hR₀ : 0 < R₀)
      (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
      (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
      (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
      (ν : Fin 4),
      let φ_g := Q.jw1_local_poly.mixedState r αs (schwartzProdOfCpt r R₀ f hR₀ hf)
      let ψ_g := Q.jw1_local_poly.mixedState s βs (schwartzProdOfCpt s R₀ g hR₀ hg)
      Tendsto (fun R_idx : ℕ ↦
        ⟪φ_g, stressBorchersOp Q.jw1_local_poly 0 ν (canonicalSpatialCutoffSeq R_idx)
          ⟨ψ_g, mixedState_mem_D_borchers Q.jw1_local_poly s βs _⟩⟫_ℂ)
        atTop (𝓝 ⟪φ_g, P_borchers Q.jw1_local_poly ν
          ⟨ψ_g, mixedState_mem_D_borchers Q.jw1_local_poly s βs _⟩⟫_ℂ)) ∧
    (∀ (Δ_φ A : ℝ), A ≠ 0 →
      ¬ Tendsto (fun r : ℝ ↦ r ^ (2 * Δ_φ) * Q.jw2_asymptotic_freedom.twoPointRadial r)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 A)) ∧
    (¬ ∀ f : SchwartzMap Spacetime4 ℂ,
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
        Q.jw1_local_poly.channelState (Q.jw1_local_poly.embedTag (.stress2pp μ μ)) f) = 0) ∧
    (0 < TraceAmplitude.betaZero su2IsCompactConnectedSimpleLieGroup.quotientDatum.root ∧
      0 < Q.jw2_asymptotic_freedom.Λ_YM) := by
  have hlift := (local_noether_vacuum_edges_discharged Q.jw1_local_poly hSchw1_zero
    Q.jw3_stress_tensor.hStress_conserved_state
    Q.jw3_stress_tensor.hQuantum_trace_anomaly).2.2.2 hExc
  have hexcl := clayComplete_excludes_cft_ir_scale_and_maxwell_u1 Q
  exact ⟨hlift, hexcl.1.1, hexcl.2.1.2, hexcl.2.2.2.2.2.1, hexcl.2.2.2.2.2.2⟩

end

end Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4DProbe
