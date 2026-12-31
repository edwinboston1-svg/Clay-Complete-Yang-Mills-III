/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RadialTwoPointAndStressWard4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Known-Answer Verification Suite (`K1`–`K4`) for `Aperanton.RadialTwoPointAndStressWard4D`

1. `K1` (`k1_coin_modelS_twoPointRadial_and_schwinger2`):
   Evaluates `twoPointRadialOfOffDiag` on the concrete `O(4)`-invariant fair-coin Schwinger
   model `modelS` (`evenWeight 2 = 1` on `(0, ∞)` and `0` on `(-∞, 0]`), and verifies
   `continuousOn_twoPointRadialOfOffDiag`, `tubeKernel_wickVec_eq_twoPointRadial`, and
   `schwinger2_eq_integral_twoPointRadial` across all `OffDiagSchwartzSubmodule 2`.
2. `K2` (`k2_schwartzCons_density_and_translation_slope`):
   Verifies `schwartzCons` against `cubeBump4D`, `tendsto_schwartzBoxCutoffN`,
   `dense_span_schwartzProdOfCpt`, and the Fréchet translation slope limit
   `tendsto_schwartzCompSubConst_slope` along `basisVec4 0`.
3. `K3` (`k3_su2_stress_symmetry_and_borchers_matrix_elem`):
   Concrete `SU(2)` (`su2GaugeCarrier`) verification of `ymExpect4D_plaqStress_symm` on `cube4 2`
   together with `jw1_phi_chan_stress_symm`, `jw1_schwinger_mixed_stress_symm`,
   `stressBorchersOp_vacuum`, and `stressMatrixElem_vacuum_state` across all `φ : jw1.H_full`.
4. `K4` (`k4_canonical_cutoffs_and_vacuum_momentum_zero`):
   Verifies `(∫ t : ℝ, canonicalTimeCutoff t) = 1`, `canonicalTimeCutoff 2 = 0`,
   `canonicalSpatialCutoffSeq R_idx 0 = (canonicalTimeCutoff 0 : ℂ)`, and proves via
   `hasDerivAt_U_full_borchers` and `HasDerivAt.unique` that `P_borchers jw1 ν` annihilates
   `⟨jw1.Ω_full, vacuum_mem_D_borchers jw1⟩` for every `ν : Fin 4`.
-/

set_option autoImplicit false

namespace Aperanton.RadialTwoPointAndStressWard4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D Aperanton.Peristrophe
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OSRealTime
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagTimeGap
open Aperanton.LorentzForwardTube4D Aperanton.OSPoincareAndTube4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.RadialTwoPointAndStressWard4D

/-- **K1 (`k1_coin_modelS_twoPointRadial_and_schwinger2`):**
    Exact evaluation `twoPointRadialOfOffDiag le_rfl coin_limitLaws modelS_o4 modelS_real r = 1`
    for `0 < r` (`= 0` for `r ≤ 0`), continuity on `(0, ∞)`, and exact integral representation of
    `modelS 2 F` across all `F : OffDiagSchwartzSubmodule 2`. -/
theorem k1_coin_modelS_twoPointRadial_and_schwinger2
    {r : ℝ} (hr : 0 < r) (F : OffDiagSchwartzSubmodule 2) :
    twoPointRadialOfOffDiag le_rfl coin_limitLaws modelS_o4 modelS_real r = 1 ∧
    twoPointRadialOfOffDiag le_rfl coin_limitLaws modelS_o4 modelS_real 0 = 0 ∧
    ContinuousOn (twoPointRadialOfOffDiag le_rfl coin_limitLaws modelS_o4 modelS_real)
      (Set.Ioi 0) ∧
    modelS 2 F = ∫ x : SpacetimeN 2,
      F.1 x * (twoPointRadialOfOffDiag le_rfl coin_limitLaws modelS_o4 modelS_real
        (euclidNorm4 (x 0 - x 1)) : ℂ) := by
  have hval : twoPointRadialOfOffDiag le_rfl coin_limitLaws modelS_o4 modelS_real r = 1 := by
    have hwick : 0 < (![r, 0, 0, 0] : Spacetime4) 0 := hr
    have hrad :=
      tubeKernel_wickVec_eq_twoPointRadial le_rfl coin_limitLaws modelS_o4 modelS_real hwick
    have hmem : ∀ j : Fin 1, imVec4
        ((fun _ : Fin 1 ↦ fun μ : Fin 4 ↦
          if μ = 0 then Complex.I * ((![r, 0, 0, 0] : Spacetime4) 0 : ℂ)
          else ((![r, 0, 0, 0] : Spacetime4) μ : ℂ)) j) ∈ ForwardCone4D := by
      intro j
      fin_cases j
      have him : imVec4 (fun μ : Fin 4 ↦
          if μ = 0 then Complex.I * ((![r, 0, 0, 0] : Spacetime4) 0 : ℂ)
          else ((![r, 0, 0, 0] : Spacetime4) μ : ℂ)) = ![r, 0, 0, 0] := by
        ext μ; fin_cases μ <;> simp [imVec4]
      rw [him]
      refine ⟨hr, ?_⟩
      unfold minkowskiSq4
      have h0 : (![r, 0, 0, 0] : Spacetime4) 0 = r := rfl
      have h1 : (![r, 0, 0, 0] : Spacetime4) 1 = 0 := rfl
      have h2 : (![r, 0, 0, 0] : Spacetime4) 2 = 0 := rfl
      have h3 : (![r, 0, 0, 0] : Spacetime4) 3 = 0 := rfl
      rw [h0, h1, h2, h3]
      nlinarith [sq_pos_of_pos hr]
    have hmod := modelS_tubeKernel_eq_evenWeight 1 hmem
    have heven : evenWeight 2 = (1 : ℂ) := by simp [evenWeight]
    have hnorm : euclidNorm4 (![r, 0, 0, 0] : Spacetime4) = r := by
      unfold euclidNorm4
      rw [euclidNormSq4_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
      ring_nf
      exact Real.sqrt_sq hr.le
    rw [hmod, heven, hnorm] at hrad
    exact Complex.ofReal_injective hrad.symm
  refine ⟨hval, by simp [twoPointRadialOfOffDiag],
    continuousOn_twoPointRadialOfOffDiag le_rfl coin_limitLaws modelS_o4 modelS_real,
    schwinger2_eq_integral_twoPointRadial le_rfl coin_limitLaws modelS_o4 modelS_real F⟩

/-- **K2 (`k2_schwartzCons_density_and_translation_slope`):**
    Concrete verification of `schwartzCons`, `tendsto_schwartzBoxCutoffN`,
    `dense_span_schwartzProdOfCpt`, and `tendsto_schwartzCompSubConst_slope` on `cubeBump4D`. -/
theorem k2_schwartzCons_density_and_translation_slope (x : SpacetimeN 1) :
    let b0 := cubeBump4D 1 one_pos 0
    schwartzCons b0 vacTest0 x = b0 (x 0) ∧
    Tendsto (fun N : ℕ ↦ schwartzBoxCutoffN 1 N (schwartzCons b0 vacTest0))
      atTop (𝓝 (schwartzCons b0 vacTest0)) ∧
    Dense (Submodule.span ℂ (CptProdSchwartzSet 2) : Set (SchwartzMap (SpacetimeN 2) ℂ)) ∧
    Tendsto (fun t : ℝ ↦
        t⁻¹ • (SchwartzMap.compSubConstCLM ℂ (t • basisVec4 0) b0 - b0) +
          schwartzDirDerivCLM (basisVec4 0) b0)
      (nhdsWithin 0 {0}ᶜ) (𝓝 0) := by
  intro b0
  refine ⟨by rw [schwartzCons_apply, vacTest0_apply, mul_one],
    tendsto_schwartzBoxCutoffN 1 (schwartzCons b0 vacTest0),
    dense_span_schwartzProdOfCpt 2,
    tendsto_schwartzCompSubConst_slope (basisVec4 0) b0⟩

/-- **K3 (`k3_su2_stress_symmetry_and_borchers_matrix_elem`):**
    Concrete `SU(2)` stress symmetry on `cube4 2` and multi-channel `jw1` verification of
    `jw1_phi_chan_stress_symm`, `jw1_schwinger_mixed_stress_symm`, `stressBorchersOp_vacuum`,
    and `stressMatrixElem_vacuum_state`. -/
theorem k3_su2_stress_symmetry_and_borchers_matrix_elem
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (β : ℝ) (x : Site4D (cube4 2)) (O : (Link4D (cube4 2) → SU2Group) → ℝ)
    (φ : jw1.H_full) (f : SchwartzMap Spacetime4 ℂ) :
    ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq β (cube4 2)
        (fun U ↦ plaqStressTensorField su2GaugeCarrier.wilsonPlaq 0 1 x U * O U) =
      ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq β (cube4 2)
        (fun U ↦ plaqStressTensorField su2GaugeCarrier.wilsonPlaq 1 0 x U * O U) ∧
    jw1.φ_chan (jw1.embedTag (.stress2pp 0 1)) = jw1.φ_chan (jw1.embedTag (.stress2pp 1 0)) ∧
    jw1.schwinger_mixed 1 (Function.update (fun _ : Fin 1 ↦ jw1.embedTag .scalar0pp) 0
        (jw1.embedTag (.stress2pp 0 1))) =
      jw1.schwinger_mixed 1 (Function.update (fun _ : Fin 1 ↦ jw1.embedTag .scalar0pp) 0
        (jw1.embedTag (.stress2pp 1 0))) ∧
    stressBorchersOp jw1 0 1 f ⟨jw1.Ω_full, vacuum_mem_D_borchers jw1⟩ =
      jw1.channelState (jw1.embedTag (.stress2pp 0 1)) f ∧
    stressMatrixElem jw1 φ jw1.Ω_full 0 1 f =
      ⟪φ, jw1.channelState (jw1.embedTag (.stress2pp 0 1)) f⟫_ℂ := by
  have : NeZero (2 : ℕ) := ⟨by decide⟩
  exact ⟨ymExpect4D_plaqStress_symm su2GaugeCarrier β (cube4 2) 0 1 x O,
    jw1_phi_chan_stress_symm jw1 0 1,
    jw1_schwinger_mixed_stress_symm jw1 1 _ 0 0 1,
    stressBorchersOp_vacuum jw1 0 1 f,
    stressMatrixElem_vacuum_state jw1 φ 0 1 f⟩

/-- **K4 (`k4_canonical_cutoffs_and_vacuum_momentum_zero`):**
    Verifies unit normalization and support of `canonicalTimeCutoff`, spatial plateau value at `0`
    of `canonicalSpatialCutoffSeq`, and exact vanishing `P_borchers jw1 ν ⟨jw1.Ω_full, _⟩ = 0`
    from translation invariance of the vacuum via `hasDerivAt_U_full_borchers`. -/
theorem k4_canonical_cutoffs_and_vacuum_momentum_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    (R_idx : ℕ) (ν : Fin 4) :
    (∫ t : ℝ, canonicalTimeCutoff t) = 1 ∧
    canonicalTimeCutoff 2 = 0 ∧
    canonicalSpatialCutoffSeq R_idx 0 = (canonicalTimeCutoff 0 : ℂ) ∧
    P_borchers jw1 ν ⟨jw1.Ω_full, vacuum_mem_D_borchers jw1⟩ = 0 := by
  have hcut2 : canonicalTimeCutoff 2 = 0 := by
    by_contra hne
    have habs := canonicalTimeCutoff_int_one_and_supp.2 2 hne
    norm_num at habs
  have hplat0 : canonicalSpatialCutoffSeq R_idx 0 = (canonicalTimeCutoff 0 : ℂ) :=
    canonicalSpatialCutoffSeq_plateau R_idx 0 (by
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      positivity)
  have hvacP : P_borchers jw1 ν ⟨jw1.Ω_full, vacuum_mem_D_borchers jw1⟩ = 0 := by
    have hd1 := hasDerivAt_U_full_borchers jw1 ν ⟨jw1.Ω_full, vacuum_mem_D_borchers jw1⟩
    have hconst : (fun t : ℝ ↦ jw1.U_full ⟨t • basisVec4 ν, 1⟩ jw1.Ω_full) =
        fun _ ↦ jw1.Ω_full := funext fun t ↦ jw1.hU_full_vacuum ⟨t • basisVec4 ν, 1⟩
    rw [hconst] at hd1
    have hI0 : Complex.I • P_borchers jw1 ν ⟨jw1.Ω_full, vacuum_mem_D_borchers jw1⟩ = 0 :=
      hd1.unique (hasDerivAt_const (0 : ℝ) jw1.Ω_full)
    exact (smul_eq_zero.mp hI0).resolve_left Complex.I_ne_zero
  exact ⟨canonicalTimeCutoff_int_one_and_supp.1, hcut2, hplat0, hvacP⟩

end Aperanton.RadialTwoPointAndStressWard4DProbe
