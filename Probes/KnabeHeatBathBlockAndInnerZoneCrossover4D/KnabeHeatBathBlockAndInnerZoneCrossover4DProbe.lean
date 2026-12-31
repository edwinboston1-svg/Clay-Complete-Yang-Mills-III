/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D

/-! # Positive Probe for `Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D` (`K1`–`K4`) -/

set_option autoImplicit false

namespace Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.ClassicalSpAndSpinGroups4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.PathHomotopyUniversalCover4D Aperanton.QuotientDatumLabelGuard4D
open Aperanton.GradedBridgeReduction4D Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.KoteckyPreissSymanzikDress4D Aperanton.DressedDobrushinColdBase4D
open Aperanton.DressedBlockedTheory4D Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.SharpSchurPolymerContraction4D
open Aperanton.CubicColdBoxCriterion4D Aperanton.CubicColdBoxEquivalence4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.UnboundedCold
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D

/-- `K1`: `gibbsFluctProj_comm_and_inner_nonneg`,
    `patch_operatorSq_of_frozenBoundary_poincare`, `knabe_exactOverlap_poincare`, and
    `knabe_variableOverlap_poincare` (`KHIC1`). -/
theorem probe_K1
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    {s t : S} (hni : NonInteractingPair W s t)
    (A : Finset S)
    (hpatchA : ∀ (ω : S → G) {g : (A → G) → ℝ} {Kg : ℝ}, Measure.Obs g Kg →
      (1 / 2 : ℝ) * gibbsVar μ (fun σ : A → G ↦ W (patchUpdate ω σ)) g ≤
        heatBathDirichlet μ (fun σ : A → G ↦ W (patchUpdate ω σ)) g)
    {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) :
    Measure.gibbs μ W (fun ω ↦ gibbsFluctProj μ W s f ω * gibbsFluctProj μ W t f ω) =
      Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s (gibbsFluctProj μ W t f) ω) ^ 2) ∧
    (1 / 2 : ℝ) * (∑ u ∈ A, Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W u f ω) ^ 2)) ≤
      Measure.gibbs μ W (fun ω ↦ (∑ u ∈ A, gibbsFluctProj μ W u f ω) ^ 2) ∧
    (∀ (B : S → Finset S) (N_int : S → Finset S),
      (∀ u : S, (Finset.univ.filter fun i : S ↦ u ∈ B i).card = 4) →
      (∀ u v : S, u ≠ v → ¬ NonInteractingPair W u v →
        (Finset.univ.filter fun i : S ↦ u ∈ B i ∧ v ∈ B i).card = 3) →
      (∀ u v : S, NonInteractingPair W u v →
        (Finset.univ.filter fun i : S ↦ u ∈ B i ∧ v ∈ B i).card ≤ 3) →
      (∀ u v : S, u ≠ v → ¬ NonInteractingPair W u v → v ∈ N_int u) →
      (∀ u : S, (N_int u).card ≤ 1) →
      (∀ (i : S) {g : (S → G) → ℝ} {Kg : ℝ}, Measure.Obs g Kg →
        (1 / 2 : ℝ) * (∑ u ∈ B i, Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W u g ω) ^ 2)) ≤
          Measure.gibbs μ W (fun ω ↦ (∑ u ∈ B i, gibbsFluctProj μ W u g ω) ^ 2)) →
      (((4 : ℝ) * (1 / 2) - ((4 - 3 : ℕ) : ℝ)) / (3 : ℝ)) * gibbsVar μ W f ≤
        heatBathDirichlet μ W f ∧
      ((1 / 2 : ℝ) - ((4 - 3 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) * gibbsVar μ W f ≤
        heatBathDirichlet μ W f) := by
  refine ⟨(gibbsFluctProj_comm_and_inner_nonneg μ hW hni hf).2.2,
    (patch_operatorSq_of_frozenBoundary_poincare μ hW A (by norm_num) hpatchA hf).2,
    fun B N_int hcov1 hcov2 hcov_ni hsub hcard hop ↦ ⟨?_, ?_⟩⟩
  · exact knabe_exactOverlap_poincare μ hW B (by decide) (by decide)
      hcov1 hcov2 hcov_ni hop (by norm_num) hf
  · exact knabe_variableOverlap_poincare μ hW B N_int (by decide) (by decide)
      hcov1 (fun u v huv hni' ↦ (hcov2 u v huv hni').symm.le)
      hsub hcard hop (by norm_num) hf

/-- `K2`: `simpleLie_izComm_groundState_floor` on `SU3Group` (`SUNGroup 3`) vs
    `abelian_izComm_infimum_zero_and_central_zeroGap` (`KHIC2`). -/
theorem probe_K2
    {g_ym R : ℝ} (hg_pos : 0 < g_ym) (hR : 0 < R)
    (ψ : (Fin (lieDimSubgroup (carrierRange su3IsCompactConnectedSimpleLieGroup)
      (isClosed_carrierRange su3IsCompactConnectedSimpleLieGroup)) → ℝ) ×
      (Fin (lieDimSubgroup (carrierRange su3IsCompactConnectedSimpleLieGroup)
        (isClosed_carrierRange su3IsCompactConnectedSimpleLieGroup)) → ℝ) → ℝ)
    (dψX dψY : Fin (lieDimSubgroup (carrierRange su3IsCompactConnectedSimpleLieGroup)
      (isClosed_carrierRange su3IsCompactConnectedSimpleLieGroup)) →
      (Fin (lieDimSubgroup (carrierRange su3IsCompactConnectedSimpleLieGroup)
        (isClosed_carrierRange su3IsCompactConnectedSimpleLieGroup)) → ℝ) ×
      (Fin (lieDimSubgroup (carrierRange su3IsCompactConnectedSimpleLieGroup)
        (isClosed_carrierRange su3IsCompactConnectedSimpleLieGroup)) → ℝ) → ℝ)
    (hψ_cont : Continuous ψ)
    (hdX_cont : ∀ i, Continuous (dψX i))
    (hdY_cont : ∀ i, Continuous (dψY i))
    (hsupp : ∀ p, (∃ k, R ≤ |p.1 k| ∨ R ≤ |p.2 k|) → ψ p = 0)
    (hderivX : ∀ i X Y t,
      HasDerivAt (fun s ↦ ψ (Function.update X i s, Y))
        (dψX i (Function.update X i t, Y)) t)
    (hderivY : ∀ i X Y t,
      HasDerivAt (fun s ↦ ψ (X, Function.update Y i s))
        (dψY i (X, Function.update Y i t)) t) :
    let L₃ := su3IsCompactConnectedSimpleLieGroup
    let H₃ := carrierRange L₃
    let hCl₃ := isClosed_carrierRange L₃
    let n₃ := lieDimSubgroup H₃ hCl₃
    let e₃ := lieBasis H₃ hCl₃
    0 < izCommFloor n₃ (killingRatio L₃) g_ym ∧
    izCommFloor n₃ (killingRatio L₃) g_ym * (∫ p, (ψ p) ^ 2) ≤
      izCommEnergy (fun i ↦ (e₃ i).1) g_ym ψ dψX dψY ∧
    Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ skewSpace 2 ∧
    ((4 : ℤ) - (4 : ℤ) = 0 ↔ (4 : ℕ) = 4) := by
  have hfl := simpleLie_izComm_groundState_floor su3IsCompactConnectedSimpleLieGroup
    hg_pos hR ψ dψX dψY hψ_cont hdX_cont hdY_cont hsupp hderivX hderivY
  have hab := abelian_izComm_infimum_zero_and_central_zeroGap
  exact ⟨hfl.1, hfl.2, hab.2.1.1.1, hab.2.2 4⟩

/-- `K3`: `twistedPlaneConfig4D_holonomy_and_no_flat_lift` and
    `so3_and_chiralSpin4k_falsifiers_vs_simplyConnected_faithful` on `SONGroup 3`
    (`so3Relabelled.quotientDatum.pi1Order = 1`) and `Spin(8)` (`k = 2`, `KHIC3`). -/
theorem probe_K3 (L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 ≤ β) :
    ¬ SimplyConnectedSpace (SONGroup 3) ∧
    so3Relabelled.quotientDatum.pi1Order = 1 ∧
    (∀ W : Link4D (boxFull4D L) → SU2Group,
      (∀ e, su2ToSO3 (W e) =
        su2ToSO3 (twistedPlaneConfig4D (N := boxFull4D L)
          Aperanton.LatticeGaugeModel4D.su2DiagI su2Swap 0 1 e)) →
      wilsonAction4D (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq β W ≤
        2 * β * (Fintype.card (Plaquette4D (boxFull4D L)) : ℝ) -
          16 * β * (L : ℝ) ^ 2) ∧
    let L_spin8 := spin4kIsCompactConnectedSimpleLieGroup 2 (by decide)
    SimplyConnectedSpace (UnivCover L_spin8) ∧
    ¬ Function.Injective (univCoverIsCompactConnectedSimpleLieGroup L_spin8).carrier.rep.ρ ∧
    ¬ SimplyConnectedSpace (SemiSpin4kGroup 2) := by
  have h := so3_and_chiralSpin4k_falsifiers_vs_simplyConnected_faithful
  have hso3 := h.1.2 L hβ
  have hsp8 := h.2 2 (by decide)
  exact ⟨h.1.1.1, h.1.1.2.1, hso3.2.2.2, hsp8.1, hsp8.2.1, hsp8.2.2.1⟩

/-- `K4`: `rp_kernel_unitaryChar_nonneg`, `pinned_classFunction_centerOdd_and_casimir_bounds`,
    `knabe_dressedCutMid_poincare_of_patch_gap`, `exists_exitSide_for_knabe_gap`, and
    `faithfulFormB_of_generalRangeExit_and_knabe_gap` at `r₀ = sharpReblockPatchRadius`
    (`= 417`, `KHIC4`). -/
theorem probe_K4
    (c_su2 : Fin 3 → ℝ) (hc : ∀ n, 0 ≤ c_su2 n)
    (hZ_pos : 0 < ∑ n : Fin 3, c_su2 n * ((n.1 : ℝ) + 1))
    {m_patch M₀ : ℕ} [NeZero M₀]
    (hrm : sharpReblockPatchRadius < m_patch) (hmM₀ : m_patch ≤ M₀)
    {B_Φ Γ_m : ℝ} (hBΦ : 0 ≤ B_Φ)
    (hγ₀_pos : 0 < Γ_m - 4 * (sharpReblockPatchRadius : ℝ) *
      (4 * ((sharpReblockPatchRadius + 1 : ℕ) : ℝ) ^ 8) / (m_patch : ℝ))
    {β_cross : ℝ}
    (hβc : 2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (by decide)) ≤ β_cross)
    {δβ : ℕ → ℝ}
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (by decide)) ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (as : ℕ → List ℝ) (has_len : ∀ m : ℕ, (as m).length = m)
    (T_exit : ℕ → CoupledL1SchurTheory SU3Group sharpReblockPatchRadius M₀)
    (hT_side : ∀ m : ℕ, (T_exit m).sideTheory =
      GradedBridgeReduction4D.blockAlong SU3Group
        (continuous_charPlaq SU3Group (sunFaithfulGaugeCarrier 3 (by decide)).rep) (as m)
        (GradedBridgeReduction4D.wilsonTheory SU3Group
          (continuous_charPlaq SU3Group (sunFaithfulGaugeCarrier 3 (by decide)).rep)
          (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 3 (by decide)) β_cross δβ m)))
    (hT_splaq : ∀ m : ℕ, (T_exit m).s_plaq = (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq)
    (hΦ_bd : ∀ (m : ℕ) (p : PatchLinkIdx sharpReblockPatchRadius → SU3Group),
      |(T_exit m).Φ_loc p| ≤ B_Φ)
    (hRw_h_bd : ∀ (m : ℕ) (U : Link4D (boxHalf4D M₀) → SU3Group),
      |(T_exit m).R_wrap_h U| ≤ 1 / 2560)
    (hRw_f_bd : ∀ (m : ℕ) (V : Link4D (boxFull4D M₀) → SU3Group),
      |(T_exit m).R_wrap_f V| ≤ 1 / 1280)
    (hElf_h_l1 : ∀ m : ℕ,
      ∫ U, |(T_exit m).E_lf_h U| ∂(linkHaar4D SU3Group (boxHalf4D M₀)) ≤
        (1 / 5120 : ℝ) * ((T_exit m).z_half *
          dressedPartition4D SU3Group (T_exit m).s_plaq (T_exit m).β_eff (T_exit m).c_rect
            (boxHalf4D M₀)
            (fun U' ↦ localPatchAction4D (T_exit m).Φ_loc U' + (T_exit m).R_wrap_h U')))
    (hElf_f_l1 : ∀ m : ℕ,
      ∫ V, |(T_exit m).E_lf_f V| ∂(linkHaar4D SU3Group (boxFull4D M₀)) ≤
        (1 / 2560 : ℝ) * ((T_exit m).z_half ^ 2 *
          dressedPartition4D SU3Group (T_exit m).s_plaq (T_exit m).β_eff (T_exit m).c_rect
            (boxFull4D M₀)
            (fun V' ↦ localPatchAction4D (T_exit m).Φ_loc V' + (T_exit m).R_wrap_f V')))
    (hlen_exit : ∀ m : ℕ,
      500 * (sharpReblockPatchRadius : ℝ) *
        (4 * ((sharpReblockPatchRadius + 1 : ℕ) : ℝ) ^ 8) *
        Real.log (Real.exp 1 +
          (sharpReblockPatchRadius : ℝ) * (6 * (3 : ℝ) * |(T_exit m).β_eff| +
            12 * (3 : ℝ) * |(T_exit m).c_rect| + B_Φ) *
              (M₀ : ℝ) ^ 3) ≤ (M₀ : ℝ))
    (hgap_exit : ∀ m : ℕ,
      1000 * (sharpReblockPatchRadius : ℝ) *
        (4 * ((sharpReblockPatchRadius + 1 : ℕ) : ℝ) ^ 8) *
        Real.log (Real.exp 1 +
          (sharpReblockPatchRadius : ℝ) * (6 * (3 : ℝ) * |(T_exit m).β_eff| +
            12 * (3 : ℝ) * |(T_exit m).c_rect| + B_Φ) *
              (M₀ : ℝ) ^ 3) / (M₀ : ℝ) ≤
        Γ_m - 4 * (sharpReblockPatchRadius : ℝ) *
          (4 * ((sharpReblockPatchRadius + 1 : ℕ) : ℝ) ^ 8) / (m_patch : ℝ))
    (hpatch_half : ∀ (m : ℕ), ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ (x₀ : Site4D (boxHalf4D M₀)) (ω : Link4D (boxHalf4D M₀) → SU3Group)
        {g : (dressedCubePatch4D m_patch x₀ → SU3Group) → ℝ} {Kg : ℝ},
        Measure.Obs g Kg →
        Γ_m * gibbsVar (probHaar SU3Group)
            (fun σ : dressedCubePatch4D m_patch x₀ → SU3Group ↦
              dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ (T_exit m).s_plaq
                (T_exit m).β_eff (T_exit m).c_rect (T_exit m).Φ_loc τ u (patchUpdate ω σ)) g ≤
          heatBathDirichlet (probHaar SU3Group)
            (fun σ : dressedCubePatch4D m_patch x₀ → SU3Group ↦
              dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ (T_exit m).s_plaq
                (T_exit m).β_eff (T_exit m).c_rect (T_exit m).Φ_loc τ u (patchUpdate ω σ)) g)
    (hpatch_full : ∀ (m : ℕ), ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ (x₀ : Site4D (boxFull4D M₀)) (ω : Link4D (boxFull4D M₀) → SU3Group)
        {g : (dressedCubePatch4D m_patch x₀ → SU3Group) → ℝ} {Kg : ℝ},
        Measure.Obs g Kg →
        Γ_m * gibbsVar (probHaar SU3Group)
            (fun σ : dressedCubePatch4D m_patch x₀ → SU3Group ↦
              dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ (T_exit m).s_plaq
                (T_exit m).β_eff (T_exit m).c_rect (T_exit m).Φ_loc τ u (patchUpdate ω σ)) g ≤
          heatBathDirichlet (probHaar SU3Group)
            (fun σ : dressedCubePatch4D m_patch x₀ → SU3Group ↦
              dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ (T_exit m).s_plaq
                (T_exit m).β_eff (T_exit m).c_rect (T_exit m).Φ_loc τ u (patchUpdate ω σ)) g) :
    0 ≤ (∫ u : SU3Group,
      (∫ v : SU3Group,
        (((sunFaithfulGaugeCarrier 3 (by decide)).rep.ρ u *
          (sunFaithfulGaugeCarrier 3 (by decide)).rep.ρ v⁻¹).trace).re *
          (∫ _ω : Unit, (1 : ℝ) * (1 : ℝ) ∂(Measure.dirac ()))
        ∂(probHaar SU3Group)) ∂(probHaar SU3Group)) ∧
    (let Z_one := ∑ n : Fin 3, c_su2 n * ((n.1 : ℝ) + 1)
     let Z_neg1 := ∑ n : Fin 3,
       c_su2 n * ((if n.1 % 2 = 1 then (-1 : ℝ) else 1) * ((n.1 : ℝ) + 1))
     let κ := ∑ n : Fin 3, (c_su2 n * ((n.1 : ℝ) + 1) / Z_one) *
       ((4 / 3 : ℝ) * (((n.1 : ℝ) / 2) * ((n.1 : ℝ) / 2 + 1)))
     1 - Z_neg1 / Z_one ≤ 2 * κ) ∧
    (∃ M_min : ℕ, 6 * sharpReblockPatchRadius + 1 ≤ M_min) ∧
    UnboundedCold (swapDefect4D SU3Group (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq) := by
  have hr₀ : 2 ≤ sharpReblockPatchRadius := by decide
  have hrp := rp_kernel_unitaryChar_nonneg (probHaar SU3Group) (Measure.dirac ())
    (sunFaithfulGaugeCarrier 3 (by decide)).rep (Ψ := fun _ _ ↦ (1 : ℝ))
    measurable_const (B := 1) (fun _ _ ↦ by norm_num)
  have hpin := (pinned_classFunction_centerOdd_and_casimir_bounds.{0}.2 3 c_su2 hc hZ_pos).2.2
  obtain ⟨M_min, hM_min, _⟩ := exists_exitSide_for_knabe_gap sharpReblockPatchRadius hr₀ hBΦ hγ₀_pos
  have hfb := faithfulFormB_of_generalRangeExit_and_knabe_gap SU3Group
    su3IsCompactConnectedSimpleLieGroup (sunFaithfulGaugeCarrier 3 (by decide))
    hr₀ hrm hmM₀ hBΦ hγ₀_pos hβc hδ_lo hδ_zero as has_len T_exit hT_side hT_splaq
    hΦ_bd hRw_h_bd hRw_f_bd hElf_h_l1 hElf_f_l1 hlen_exit hgap_exit hpatch_half hpatch_full
  exact ⟨hrp, hpin, ⟨M_min, hM_min⟩, hfb.2.2.2.2.2⟩

end Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4DProbe
