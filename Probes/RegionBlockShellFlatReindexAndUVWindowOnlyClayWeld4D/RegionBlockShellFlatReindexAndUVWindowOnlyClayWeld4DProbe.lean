/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D

/-!
# Positive KAT and Axiom Probe for `RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D`
-/

set_option autoImplicit false

namespace Aperanton.RegionBlockShellFlatReindexProbe

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe Aperanton.RescaledOffDiagShellBound4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.LowEntropyWeibullCollarAndRiccatiFreeQuantifiedClayWeld4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D

/-- `K1`: Degenerate `n = 0` check of `concentricBlockShell_n_eq_singleton` and concrete
    `SU2Group` check of `regBlockFibreDim_concentricBall_eq_flatDim` for all `(Nc, n)`. -/
theorem kat1_concentric_shell_dim_su2
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc) (n : ℕ) :
    concentricBlockShell4D z₀ 0 0 = {z₀} ∧
    concentricBlockShell4D z₀ n n = {z₀} ∧
    regBlockFibreDim su2IsCompactConnectedSimpleLieGroup
        (Nc := Nc) (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) (concentricBlockBall4D z₀ n) =
      flatDim (concentricShellDim4D su2IsCompactConnectedSimpleLieGroup
        (Nc := Nc) (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) z₀ n) n :=
  ⟨concentricBlockShell_n_eq_singleton z₀ 0,
   concentricBlockShell_n_eq_singleton z₀ n,
   regBlockFibreDim_concentricBall_eq_flatDim su2IsCompactConnectedSimpleLieGroup
     (fun _ ↦ rfl) z₀ n⟩

/-- `K2`: Concrete `K = 0` identity check and general `K`-step `16^{-K}` curl-squared contraction
    plus `R ≤ 32 * 2^K` scale-matching check. -/
theorem kat2_iterated_trilinear_sixteen_pow
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (Y : Link4D Nc → ℝ)
    {M_curl : ℝ} (hM : 0 ≤ M_curl)
    (hY : ∀ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ≤ M_curl) (K : ℕ) :
    iterTrilinearLift4D Nc 0 Y = Y ∧
    (∀ p : Plaquette4D (scaleBox4D K Nc),
      ‖linPlaqCurl (iterTrilinearLift4D Nc K Y) p‖ ^ 2 ≤
        (1 / 16 : ℝ) ^ K * M_curl ^ 2) ∧
    (1 / 16 : ℝ) ^ 3 ≤ ((32 : ℝ) ^ 4) * ((128 : ℕ) : ℝ)⁻¹ ^ 4 :=
  ⟨rfl,
   (iterTrilinearLift4D_plaqCurl_sup_and_sq_sixteen_pow Nc Y hM hY K).2,
   sixteen_inv_pow_le_radius_inv_pow4 (R := 128) (K := 3) (by decide) (by norm_num)⟩

/-- `K3`: Degenerate `β = 0` check of `uvWindowMGF_zero_beta_satisfied` on `SU2Group` (`cube4 6`,
    `R = 2`, `M_mgf = 1`) with `spanningCutSetGoodEvent4D`. -/
theorem kat3_zero_beta_uvWindow_su2 :
    let F_su2 := FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
      su2_carrier_rep_injective
    ymExpect4D SU2Group F_su2.wilsonPlaq 0 (cube4 6)
      (Set.indicator (spanningCutSetGoodEvent4D F_su2 (1 / 10) 6 2)
        (fun U ↦ Real.exp (((F_su2.c_R * 1)⁻¹ * ((2 : ℕ) : ℝ) ^ 4) *
          |annulusCondCentred SU2Group F_su2.wilsonPlaq 0 6 2
            (plaqCubeCellField F_su2.wilsonPlaq) 0 U|))) ≤ 1 := by
  intro F_su2
  exact uvWindowMGF_zero_beta_satisfied F_su2 6 (by decide : 1 ≤ 2) le_rfl _
    (spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell F_su2 (1 / 10)).2.1

#print axioms kat1_concentric_shell_dim_su2
#print axioms kat2_iterated_trilinear_sixteen_pow
#print axioms kat3_zero_beta_uvWindow_su2

end Aperanton.RegionBlockShellFlatReindexProbe
