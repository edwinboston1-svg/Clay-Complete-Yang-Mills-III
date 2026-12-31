import Aperanton.StapledLinkActionMidpointWithEveryOrderKept4D

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.StapledLinkActionMidpointWithEveryOrderKept4D

open private wire1Curl_lbrc twoCellLinkRms_lbrc
  from Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D

/- PROBE. Known answers of the midpoint inequality with every order kept.
   (1) The squares of the intra-block links of the zero field are `0`.
   (2) At `ε = 1` the norm inequality reads `−|B|² ≤ |A + B|²`.
   (3) A wire's norm does not change under a common unit transport.
   (4) The constant: at `ε = 1` it is the `a / 384` of the lemma on file; in general
       `(a / 384) (24 − 23 ε) = (a / 16) (1 − (23 / 24) ε)`.
   (5) The theorem at `ε = 1`: the lemma on file with the squares of the intra-block links
       of the two cells added to its remainder. -/

example {d : ℕ} {Nc Nf : Fin 4 → ℕ} (x : Site4D Nc) :
    intraBlockLinkSq (d := d) (Nf := Nf) (fun _ ↦ 0) x = 0 := by
  simp [intraBlockLinkSq, frobNorm_zero]

example {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    (1 - (1 : ℝ)) * frobNorm A ^ 2 - (1 / (1 : ℝ)) * frobNorm B ^ 2 ≤ frobNorm (A + B) ^ 2 :=
  frobNorm_add_sq_ge A B one_pos le_rfl

example {d : ℕ} (A V : unitaryGroup (Fin d) ℂ) (X Y : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (((1 : unitaryGroup (Fin d) ℂ) * A).1 * X *
          ((((1 : unitaryGroup (Fin d) ℂ) * A)⁻¹ : unitaryGroup (Fin d) ℂ).1) +
        (((1 : unitaryGroup (Fin d) ℂ) * A) * V).1 * Y *
          (((((1 : unitaryGroup (Fin d) ℂ) * A) * V)⁻¹ : unitaryGroup (Fin d) ℂ).1)) =
      frobNorm (A.1 * X * ((A⁻¹ : unitaryGroup (Fin d) ℂ).1) +
        (A * V).1 * Y * (((A * V)⁻¹ : unitaryGroup (Fin d) ℂ).1)) :=
  frobNorm_conj_pair 1 A V X Y

example (a S : ℝ) : (a / 384) * ((24 - 23 * (1 : ℝ)) * S) = (a / 384) * S := by ring

example (a ε S : ℝ) :
    (a / 384) * ((24 - 23 * ε) * S) = (a / 16) * ((1 - 23 / 24 * ε) * S) := by ring

example {d : ℕ}
    (H : Subgroup (unitaryGroup (Fin d) ℂ))
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_bg Up Um U0 : Link4D Nf → H) (VH : Link4D Nc → H)
    (Mf Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    {a r_sf_m r_align : ℝ} (ha_nn : 0 ≤ a) (hr_sf_m_nn : 0 ≤ r_sf_m) (hralign : 0 ≤ r_align)
    (hr_le : 120 * r_sf_m ≤ 1 / 1000000)
    (hV_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), V_bg e = 1)
    (hUp_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Up e = 1)
    (hUm_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Um e = 1)
    (hU0_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U0 e = 1)
    (halign_active : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
      ∀ (η : Fin 4 → Bool), η ∈ faceOffsets4D ℓ.2 →
      ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy V_bg ℓ η σ)⁻¹ * VH ℓ).1.1) - 1) ≤ 2 * r_align)
    (hExt_eq : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ →
      Up e = V_bg e ∧ Um e = V_bg e ∧ U0 e = V_bg e ∧ Hf e = 0)
    (hMH_norm : ∀ e, frobNorm (Mf e) + frobNorm (Hf e) ≤ r_sf_m)
    (hHf_skew : ∀ e, (Hf e)ᴴ = -Hf e)
    (hUp_val : ∀ e,
      (Up e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) ∧
      ((Up e)⁻¹).1.1 = NormedSpace.exp (-(Mf e + Hf e)) * ((V_bg e)⁻¹).1.1)
    (hUm_val : ∀ e,
      (Um e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e) ∧
      ((Um e)⁻¹).1.1 = NormedSpace.exp (-(Mf e - Hf e)) * ((V_bg e)⁻¹).1.1)
    (hU0_val : ∀ e,
      (U0 e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e) ∧
      ((U0 e)⁻¹).1.1 = NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1)
    (ℓ : Link4D Nc) :
    let pl : H → ℝ := fun u ↦ (Matrix.trace u.1.1).re
    let V_u : Link4D Nf → unitaryGroup (Fin d) ℂ := fun e ↦ (V_bg e).1
    let r : ℝ := 120 * r_sf_m
    (-stapledLinkAct pl a U0 ℓ (VH ℓ)) ≤
      ((-stapledLinkAct pl a Up ℓ (VH ℓ)) +
        (-stapledLinkAct pl a Um ℓ (VH ℓ))) / 2 -
      (a / 384) * ((24 - 23 * (1 : ℝ)) *
        (∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl_lbrc V_u Hf ℓ η) ^ 2)) +
      (a / 384) * ((1 / (1 : ℝ)) * (5888 * (intraBlockLinkSq Hf ℓ.1 +
        intraBlockLinkSq Hf (shiftSite4D ℓ.1 ℓ.2)))) +
      100 * a * (1088 * (d : ℝ) * r + 12 * r_align) * (twoCellLinkRms_lbrc hNf Hf ℓ) ^ 2 :=
  stapledLinkAct_active_midpoint_allOrders H hNf Λ V_bg Up Um U0 VH Mf Hf ha_nn hr_sf_m_nn
    hralign hr_le hV_tr1 hUp_tr1 hUm_tr1 hU0_tr1 halign_active hExt_eq hMH_norm hHf_skew
    hUp_val hUm_val hU0_val one_pos le_rfl ℓ
