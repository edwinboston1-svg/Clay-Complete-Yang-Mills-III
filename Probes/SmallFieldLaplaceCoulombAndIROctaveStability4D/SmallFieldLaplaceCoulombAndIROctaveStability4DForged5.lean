import Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D

set_option autoImplicit false

namespace Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4DForged5

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.LatticeGroup4D Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LieExpHaarJacobian4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D
open Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D

noncomputable section

-- Forged 5 (written 2026-12-02): THE OCTAVE-STEP HYPOTHESIS `hstep_ir` of `SFLC3d` is bent and
-- handed to the module's own weld row; the claimed conclusion is the row's third part, the
-- form of `hLat_af`. The row asks the step `k` of the chain at most `η_ir q_uv r / γ_ir ^ k`;
-- here every step is asked at most `η_ir q_uv r`, with no geometric decay. Every other clause
-- is as the row asks it. The unbent copy is `unbent_forged4_5_6` of the second positive text.
theorem forged_hLat_af_from_octave_steps_with_no_geometric_decay
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier SU2Group d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (aSeq : ℕ → ℕ → ℝ)
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross)
    {δβ : ℕ → ℝ} {B_δ : ℝ} (hB_nn : 0 ≤ B_δ)
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_abs : ∀ m : ℕ, |δβ m| ≤ B_δ)
    (M_lat : ℕ → ℝ → SpacetimeN 2 → Matrix (Fin 6) (Fin 6) ℝ)
    {η_uv : ℕ → ℝ} (hη_uv_nn : ∀ q_uv : ℕ, 0 ≤ η_uv q_uv)
    (hη_uv_zero : Tendsto η_uv atTop (𝓝 0))
    (hprop_uv : ∀ (q_uv : ℕ) {r : ℝ}, 0 < r → r ≤ movingOctaveRadiusCap ℓ_conf M₁ →
      ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r → ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        ∀ α γ : Fin 6, |(M_lat q_uv r x - cbpbContCurvCovMat (x 0 - x 1)) α γ| ≤
          η_uv q_uv / r ^ 4)
    (hquartic_pinch : ∀ (q_uv : ℕ) (ε : ℝ), 0 < ε → ∃ r_q : ℝ, 0 < r_q ∧
      ∀ (r : ℝ), 0 < r → r ≤ r_q → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ x : SpacetimeN 2,
          euclidNormSq4 (x 0) ≤ δ ^ 2 →
          euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
          r ^ 8 * (Real.log (1 / r)) ^ 2 *
            |smallFieldCondSiteCorr SU2Group F_sc
                (1 / Real.sqrt
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r)))
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                  (movingOctaveSel ℓ_conf M₁ q_uv r))
                (fixedOctaveSide M₁ q_uv)
                (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                (faithfulRescaledCubeField F_sc
                  (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (cube4 (fixedOctaveSide M₁ q_uv)))
                2 x -
              gaussianCurvWickSiteCorr4D d_sc F_sc.c_R
                (simpleLieDim su2IsCompactConnectedSimpleLieGroup)
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                  (movingOctaveSel ℓ_conf M₁ q_uv r))
                (M_lat q_uv r x)| ≤ ε)
    (C_oct : ℕ → ℝ → ℕ → ℕ → SpacetimeN 2 → ℝ)
    {γ_ir : ℝ} (hγ : 1 < γ_ir)
    {η_ir : ℕ → ℝ → ℝ}
    (hη_ir_nn : ∀ (q_uv : ℕ) {r : ℝ}, 0 < r → r ≤ movingOctaveRadiusCap ℓ_conf M₁ →
      0 ≤ η_ir q_uv r)
    (hη_ir_zero : ∀ q_uv : ℕ, Tendsto (η_ir q_uv) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0))
    (hstep_ir_bent : ∀ (q_uv : ℕ) {r : ℝ}, 0 < r → r ≤ movingOctaveRadiusCap ℓ_conf M₁ →
      ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ᶠ m : ℕ in atTop,
          ∀ (_hsm : movingOctaveSel ℓ_conf M₁ q_uv r ≤ m) (x : SpacetimeN 2),
            euclidNormSq4 (x 0) ≤ δ ^ 2 →
            euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
            C_oct q_uv r m 0 x =
              siteCorr F_sc.wilsonPlaq
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                  (movingOctaveSel ℓ_conf M₁ q_uv r))
                (cube4 (fixedOctaveSide M₁ q_uv))
                (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                (faithfulRescaledCubeField F_sc
                  (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (cube4 (fixedOctaveSide M₁ q_uv)))
                2 x ∧
            C_oct q_uv r m (irOctaveSteps K (movingOctaveSel ℓ_conf M₁ q_uv r) q_uv m) x =
              iterCoarseSiteCorr SU2Group F_sc.wilsonPlaq (aSeq m)
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
                (cube4 (uvCoarseSide M₁ K (movingOctaveSel ℓ_conf M₁ q_uv r) m))
                (m - movingOctaveSel ℓ_conf M₁ q_uv r)
                (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F_sc
                  (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
                  (scaleBox4D (m - movingOctaveSel ℓ_conf M₁ q_uv r)
                    (cube4 (uvCoarseSide M₁ K (movingOctaveSel ℓ_conf M₁ q_uv r) m))))
                2 x ∧
            ∀ k : ℕ,
              r ^ 8 * (Real.log (1 / r)) ^ 2 *
                |C_oct q_uv r m (k + 1) x - C_oct q_uv r m k x| ≤
                η_ir q_uv r) :
    ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF
              (cAFCube d_sc F_sc.c_R (simpleLieDim su2IsCompactConnectedSimpleLieGroup))
              (euclidNorm4 (x 0 - x 1))| ≤ ε :=
  (sflc_master_hLat_af_sc_and_hv_floor_weld
    su2IsCompactConnectedSimpleLieGroup F_sc su2IsCompactConnectedSimpleLieGroup rfl
    hℓ hK_top aSeq hβc hB_nn hδ_lo hδ_abs
    M_lat hη_uv_nn hη_uv_zero hprop_uv hquartic_pinch
    C_oct hγ hη_ir_nn hη_ir_zero hstep_ir_bent).2.2.1

end

end Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4DForged5
