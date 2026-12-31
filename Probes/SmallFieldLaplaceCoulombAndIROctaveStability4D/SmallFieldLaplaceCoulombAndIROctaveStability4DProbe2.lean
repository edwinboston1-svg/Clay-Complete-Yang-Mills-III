import Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D

set_option autoImplicit false

namespace Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4DProbe2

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

-- Second positive text (written 2026-12-02). It holds the UNBENT copy of each control of this
-- folder, the module's weld row kept whole at the kernel's SU(2), and one statement at a
-- degenerate instance of the free binder `M_lat`.

private def su2F : FaithfulGaugeCarrier (SUNGroup 2) 2 :=
  sunFaithfulGaugeCarrier 2 le_rfl

-- The unbent copy of `Forged1`. The control fixes `ε = 0`, where the row's own hypothesis is
-- `32 * 0 ^ 2 < 0`: no number meets it, so this copy is a statement with a false hypothesis.
theorem unbent_forged1
    (hX0 : ∀ e : Link4D (cube4 4),
      frobNorm ((0 : Link4D (cube4 4) → su2F.lieAlg) e).1 ≤ 0)
    (h0_half : (0 : ℝ) ≤ 1 / 2)
    (h32_lt : 32 * (0 : ℝ) ^ 2 < 0) :
    faithfulExpConfig su2F (0 : Link4D (cube4 4) → su2F.lieAlg) ∈
      globalPlaqSmallFieldEvent su2F 0 4 :=
  ((@faithfulExpConfig_smallField_and_wilsonAction4D_quadratic_expansion
    (SUNGroup 2) inferInstance inferInstance
    2 su2F 4 inferInstance (0 : Link4D (cube4 4) → su2F.lieAlg) 0
    le_rfl zero_le_one hX0).1 (ε := 0) h0_half h32_lt).1

-- The unbent copy of `Forged2` (the radius cap as the row asks it).
theorem unbent_forged2 (hr_le : (1 : ℝ) ≤ movingOctaveRadiusCap 1 1) :
    0 + 1 ≤ movingOctaveSel 1 1 0 1 :=
  (@fixedOctave_physicalBox_and_torusImage_bounds
    1 one_pos 1 inferInstance 0 0 1 one_pos hr_le).1

-- The unbent copy of `Forged3`. The control fixes `γ_ir = 1`, where the row's own hypothesis
-- is `1 < 1`: this copy is a statement with a false hypothesis.
theorem unbent_forged3 (hγ : (1 : ℝ) < 1)
    (hstep : ∀ k : ℕ, |(((k + 1 : ℕ) : ℝ) - (k : ℝ))| ≤ (1 : ℝ) / (1 : ℝ) ^ k) :
    |(((0 + 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ))| ≤
      ((1 : ℝ) * 1 / ((1 : ℝ) - 1)) / (1 : ℝ) ^ 0 :=
  @dyadic_octave_geom_telescoping
    (fun k : ℕ ↦ (k : ℝ)) 1 1 zero_le_one hγ hstep 0 1

-- The unbent copy of `Forged4`, `Forged5` and `Forged6` in general position: `SFLC3d`, the weld
-- row of the module, kept WHOLE at the kernel's SU(2) (`SU2Group`) for every faithful carrier,
-- every `ℓ_conf`, `M₁`, `K` and `aSeq`. The numbers of `Forged4` are an instance of it.
theorem unbent_forged4_5_6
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
    (hstep_ir : ∀ (q_uv : ℕ) {r : ℝ}, 0 < r → r ≤ movingOctaveRadiusCap ℓ_conf M₁ →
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
                η_ir q_uv r / γ_ir ^ k) :
    (∀ m : ℕ, 0 < faithfulTwoLoopBetaSchedule F_sc β_cross δβ m) ∧
    0 < cAFCube d_sc F_sc.c_R (simpleLieDim su2IsCompactConnectedSimpleLieGroup) ∧
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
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
              (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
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
                (killingAmplitudeRatio F_sc su2IsCompactConnectedSimpleLieGroup *
                  canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF
              (cAFCube su2IsCompactConnectedSimpleLieGroup.repDim
                (killingRatio su2IsCompactConnectedSimpleLieGroup)
                (simpleLieDim su2IsCompactConnectedSimpleLieGroup))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
    (∃ (s₀ : ℕ) (c_uv v₀ : ℝ),
      0 < c_uv ∧ 0 < v₀ ∧
      (∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        (deepUVReflPairTest4D ℓ_conf hℓ s₀).1 x ≠ 0 →
        c_uv ≤ (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) ^ 2 *
          siteCorr F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m)
            (centred F_sc.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m))
              (plaqCubeCellField F_sc.wilsonPlaq)) 2 x) ∧
      (∀ᶠ m : ℕ in atTop,
        v₀ ≤ (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) ^ 2 *
          deepUVBumpLatVar4D F_sc
            (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
            (twoLoopTorusSide M₁ K m)
            (twoLoopSpacing ℓ_conf M₁ m)
            ℓ_conf hℓ s₀)) :=
  sflc_master_hLat_af_sc_and_hv_floor_weld
    su2IsCompactConnectedSimpleLieGroup F_sc su2IsCompactConnectedSimpleLieGroup rfl
    hℓ hK_top aSeq hβc hB_nn hδ_lo hδ_abs
    M_lat hη_uv_nn hη_uv_zero hprop_uv hquartic_pinch
    C_oct hγ hη_ir_nn hη_ir_zero hstep_ir

-- A degenerate instance of the free binder `M_lat` of `SFLC2c`: at the continuum matrix
-- itself, `hprop_uv` holds with `η_uv = 0` and no hypothesis on the matrices is left; the
-- conclusion of `SFLC2c` then follows from the pinch hypothesis alone, which at that instance
-- is the conclusion with the Wick formula written for the Coulomb law. So `hprop_uv` carries
-- content only for a family `M_lat` that the statement does not name.
theorem sflc2c_at_the_continuum_matrix
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier SU2Group d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross)
    {δβ : ℕ → ℝ} {B_δ : ℝ} (hB_nn : 0 ≤ B_δ)
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_abs : ∀ m : ℕ, |δβ m| ≤ B_δ)
    (hpinch_cont : ∀ (q_uv : ℕ) (ε : ℝ), 0 < ε → ∃ r_q : ℝ, 0 < r_q ∧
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
                (cbpbContCurvCovMat (x 0 - x 1))| ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∃ (q_uv : ℕ) (r_sf : ℝ), 0 < r_sf ∧
      ∀ (r : ℝ), 0 < r → r ≤ r_sf → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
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
              (faithfulOneLoopSlope F_sc /
                faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                  (movingOctaveSel ℓ_conf M₁ q_uv r)) ^ 2 *
                cAFCube d_sc F_sc.c_R (simpleLieDim su2IsCompactConnectedSimpleLieGroup) /
                (euclidNorm4 (x 0 - x 1)) ^ 8| ≤ ε :=
  hsmallField_laplace_of_gaussianWick_and_quartic_pinch F_sc
    su2IsCompactConnectedSimpleLieGroup hℓ hβc hB_nn hδ_lo hδ_abs
    (fun _ _ x ↦ cbpbContCurvCovMat (x 0 - x 1)) (η_uv := fun _ ↦ 0)
    (fun _ ↦ le_rfl) tendsto_const_nhds
    (fun _ {_} _ _ {_} _ _ _ _ _ α γ ↦ by simp) hpinch_cont

#print axioms unbent_forged1
#print axioms unbent_forged2
#print axioms unbent_forged3
#print axioms unbent_forged4_5_6
#print axioms sflc2c_at_the_continuum_matrix

end

end Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4DProbe2
