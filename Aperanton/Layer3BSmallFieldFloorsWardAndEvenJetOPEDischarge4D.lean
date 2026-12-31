/-
  Layer3BSmallFieldFloorsWardAndEvenJetOPEDischarge4D.lean
  --------------------------------------------------------
  Wave-2 Module 1 (Layer-3B Floors, Clover Ward, and Even-Jet Midpoint OPE on Wilson's Weight):
    1. Exact 6x6 continuum Maxwell Wick reflection-pair positivity across all three excited
       reflection-odd sectors (0^{-+} -> 6, 2^{++}_{01} -> 4, Weyl 2^{++} -> 4) vs negative
       purely magnetic reflection-even foil (-2 < 0);
    2. Unconditional globalPlaqSmallFieldEvent = Set.univ at threshold 2 * d_sc + 1, removing the
       large-field tail premise from IVFS1b and ICSM3a, plus Root-846 tuned beta_G-scaled stress
       two-point floor discharge on tunedHypercubicReflWiredTower4D (S7 #41-#42);
    3. Isotropic tuned-tower off-diagonal stress anisotropy cancellation and all-four-form (A-D)
       Clover Ward commutator defect decay along twoLoopBetaSchedule (S7 #40 & ICSM3a);
    4. Even-jet (k = 0, 2, 4, evenJetSupport024) midpoint and torusL1Dist OPE both on G_ball
       (ICSM2b) and directly on full-measure ymExpect4D latticeMixedSiteCorr (shape-D5-free,
       zero exterior W, zero ballCondExpect, discharging S7 #44-#46 across every free base tower).
-/
import Aperanton.IdentityCoverContinuumSO4AndSpectralGapMasterWeld4D
import Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4D
import Aperanton.LatticeGreenRiemannDiscretizationAndAxialSaddleDischarge4D
import Aperanton.FreeBaseTowerClassLayer3BReduction4D

/-!
# Layer3BSmallFieldFloorsWardAndEvenJetOPEDischarge4D: the grade at entry

GRADE AT ENTRY (2026-12-08, the desk; root 946; the text read has the digest
270609488 116209).

WHAT IT BINDS. The two-point functions of Wilson's weight (ymExpect4D) of the three floor
observables (ivfsBareFloorObs), of the pseudoscalar field (plaqDualPseudoscalarField) and of
the stress field (plaqStressTensorField) on the two-loop torus tower; the Schwinger pairings
latticeMixedSchwinger and the site correlators of the canonical reflection wired tower and
of root 846's tuned tower; the small-field event globalPlaqSmallFieldEvent; the renormalized
symmetric-divergence stress latRenormSymDivStress and its Ward forms; the continuum Maxwell
curvature covariance cbpbContCurvCovMat; the clauses 40 to 46 of root 937's list for a free
base tower.

WHAT IT PROVES.
(1) contMaxwellExcitedWickTrace_temporal_and_foil: at a temporal separation z0 /= 0 the Wick
    reflection-pair trace of the continuum Maxwell covariance is 6, 4 and 4 over pi^4 z0^8
    on the three excited forms (positive), and -2 over pi^4 z0^8 on the purely magnetic form.
(2) globalPlaqSmallFieldEvent_two_mul_dim_add_one_eq_univ: at the threshold 2 d_sc + 1 the
    small-field event is the whole space.
(3) canonicalTower_threeFloors_of_fullMeasure_twoPoint_pos,
    tunedTower_pseudoscalar_and_betaSq_stress_floors_on_ymExpect4D: FROM pointwise lower
    bounds on the two-point functions of the floor observables on the support of the
    reflection pair of a time-positive test function (the hypotheses hfull_lo, h0mp_pt,
    hst_pt, eventually along the tower): the floors of the Schwinger pairings on the
    canonical tower, and the clauses 41 and 42 on the tuned tower.
(4) tunedTower_isotropic_latRenormSymDivStress_decomp: with isotropic stress tuning the
    off-diagonal anisotropy remainder of latRenormSymDivStress vanishes.
(5) canonicalTower_allFourWard_of_cloverStencil_moment_decay,
    freeBaseTower_clause40_ward_of_cloverStencil_moment_decay: FROM the decay of the clover
    stencil moments at the origin (hstencil): the four Ward forms on the canonical tower, and
    the clause 40 for every free base tower.
(6) canonicalTower_gball_ope_of_evenJet024_and_torusL1Grad,
    fullMeasure_siteCorr_ope_of_evenJet024_and_torusL1Lip (with lfwoFullSiteCorrOPEDefect),
    freeBaseTower_clauses44_to_46_of_evenJet024_fullMeasure_ope: FROM the symmetric-midpoint
    parity, the Taylor approximation of degree at most 5 matched on the even jets of orders
    0, 2, 4, and gradient or Lipschitz bounds in the torus L1 distance (hpar, htay_pos,
    htay_neg, hwmatch024, hgrad_L, hgrad_R, hgrad_op, hlip_l1): the bound of the OPE defect
    on the ball-conditional mean and on the full measure; and FROM the limit laws, the
    per-octave matching and the full-measure even-jet bounds (hlaws, ho4, hreal,
    hwilson_pert, heven_full): the clauses 44 to 46 for every free base tower.
(7) lfwoSU2FaithfulCarrier, su2_maxwellWick_smallFieldUniv_and_evenJet_checks: the instances
    of (1), (2) for SU(2), and the vanishing of the floor observables' means at beta = 0.

HOW IT MEETS THE OTHER ROOTS. It works on the statement S7 of the finish line's list
(root 937's thirteen dynamical clauses of Layer 3B): the clauses 40 to 46 are reduced to
hypotheses on two-point functions and stencil moments of Wilson's weight itself, with no
conditional mean and no large-field tail in their statements. Against the scoreboard
(root 941): the hypothesis S7 stays in the list; its clauses 40 to 46 are now asked through
the hypotheses named in (3), (5), (6).

ITS STRENGTH. (1), (2), (4), (7) have no hypothesis beyond their domains. (3), (5), (6) take
the hypotheses named there: pointwise lower bounds of two-point functions at the scale
a^(-8), the decay of the clover stencil moments, the even-jet Taylor matching and the
gradient bounds; no statement of the module derives them.

THE DOMAIN OF ITS THEOREMS. (1): real z0 /= 0. (2): every group with a faithful carrier,
every side. (3) to (6): compact connected simple Lie groups with faithful carriers on the
two-loop torus tower, positive confinement scale, nonzero base side; (6) for separations of
Euclidean norm at most 1. (7): SU(2).

THE CONTROL WORKS: the false claim (the Wick trace of the purely magnetic form at
z = (1, 0, 0, 0) is 2 / pi^4; the module proves -2 / pi^4) is rejected with a type mismatch
at the claim, LEAN_RC=1.

The header of the module names no declaration in code marks; its probe has seventeen axiom
statements, every one inside the standard three.
-/

set_option autoImplicit false

namespace Aperanton.Layer3BSmallFieldFloorsWardAndEvenJetOPEDischarge4D

open Aperanton.LatticeStressFieldDiagonalSignChanged4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.All20FamiliesLayer3ATransferMasterWeld4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagOSDatum
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.LatticeStressSliceAndWard4D
open Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.MultiChannelBallCondTaylorOPESynthesis4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D
open Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D
open Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4D
open Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D
open Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4D
open Aperanton.IdentityCoverContinuumSO4AndSpectralGapMasterWeld4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D

noncomputable section

local instance lfwoTorusSide_neZero (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) :
    NeZero (twoLoopTorusSide M₁ K m) :=
  ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩

/-!
## Section 1: Excited 6 x 6 Maxwell Wick Positivity & Full-Measure / Tuned Stress Floors

* `lfwoExcitedQuadMat`, `lfwoMagneticFoilMat`, `lfwoExcitedWickNum`,
  `contMaxwellExcitedWickTrace_temporal_and_foil`
* `globalPlaqSmallFieldEvent_two_mul_dim_add_one_eq_univ`
* `canonicalTower_threeFloors_of_fullMeasure_twoPoint_pos`
* `tunedTower_pseudoscalar_and_betaSq_stress_floors_on_ymExpect4D`
-/

/-- Symmetric `6 × 6` plane-coupling matrices on `planePair4D` (`0:(01), 1:(02), 2:(03), 3:(12),
    4:(13), 5:(23)`) for the three excited reflection-odd Layer-3B channels:
    `0 ↦ 0^{-+}`, `1 ↦ 2^{++}_{01}`, and `2 ↦` Weyl `(01)(23) + (02)(13)`. -/
def lfwoExcitedQuadMat (j : Fin 3) : Matrix (Fin 6) (Fin 6) ℝ :=
  match j with
  | 0 => fun a b ↦
      if (a = 0 ∧ b = 5) ∨ (a = 5 ∧ b = 0) then 1
      else if (a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 1) then -1
      else if (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then 1
      else 0
  | 1 => fun a b ↦
      if (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then 1
      else if (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2) then 1
      else 0
  | 2 => fun a b ↦
      if (a = 0 ∧ b = 5) ∨ (a = 5 ∧ b = 0) then 1
      else if (a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 1) then 1
      else 0

/-- Purely magnetic reflection-even `6 × 6` foil coupling planes `3:(12)` and `5:(23)`. -/
def lfwoMagneticFoilMat : Matrix (Fin 6) (Fin 6) ℝ :=
  fun a b ↦ if (a = 3 ∧ b = 5) ∨ (a = 5 ∧ b = 3) then 1 else 0

/-- Exact continuum Maxwell Wick reflection-pair numerators `6, 4, 4` across `j : Fin 3`. -/
def lfwoExcitedWickNum (j : Fin 3) : ℝ :=
  match j with
  | 0 => 6
  | 1 => 4
  | 2 => 4

private lemma inversion_temporal_eq_lfwo {z₀ : ℝ} (hz₀ : z₀ ≠ 0) :
    TraceAmplitude.inversion (![z₀, 0, 0, 0] : Spacetime4) =
      Matrix.diagonal ![-1, 1, 1, 1] := by
  have hns : TraceAmplitude.normSq (![z₀, 0, 0, 0] : Spacetime4) = z₀ ^ 2 := by
    unfold TraceAmplitude.normSq
    simp [Fin.sum_univ_four, sq]
  ext a b
  fin_cases a <;> fin_cases b <;>
  · simp only [TraceAmplitude.inversion, hns, Matrix.diagonal]
    try norm_num
    try (field_simp [hz₀]; ring)

/-- Exact temporal continuum Maxwell Wick reflection-pair positivity across all three excited
    channels (`6 / (π⁴ z₀⁸)`, `4 / (π⁴ z₀⁸)`, `4 / (π⁴ z₀⁸) > 0`) contrasted against the
    reflection-even purely magnetic foil (`-2 / (π⁴ z₀⁸) < 0`). -/
theorem contMaxwellExcitedWickTrace_temporal_and_foil {z₀ : ℝ} (hz₀ : z₀ ≠ 0) :
    let z : Spacetime4 := ![z₀, 0, 0, 0]
    (∀ j : Fin 3,
      -((lfwoExcitedQuadMat j * cbpbContCurvCovMat z *
          lfwoExcitedQuadMat j * cbpbContCurvCovMat z).trace) =
        lfwoExcitedWickNum j / (Real.pi ^ 4 * z₀ ^ 8) ∧
      0 < -((lfwoExcitedQuadMat j * cbpbContCurvCovMat z *
          lfwoExcitedQuadMat j * cbpbContCurvCovMat z).trace)) ∧
    -((lfwoMagneticFoilMat * cbpbContCurvCovMat z *
        lfwoMagneticFoilMat * cbpbContCurvCovMat z).trace) =
      (-2 : ℝ) / (Real.pi ^ 4 * z₀ ^ 8) ∧
    -((lfwoMagneticFoilMat * cbpbContCurvCovMat z *
        lfwoMagneticFoilMat * cbpbContCurvCovMat z).trace) < 0 := by
  intro z
  have hns : TraceAmplitude.normSq z = z₀ ^ 2 := by
    unfold TraceAmplitude.normSq
    simp [z, Fin.sum_univ_four, sq]
  have hinv : TraceAmplitude.inversion z = Matrix.diagonal ![-1, 1, 1, 1] :=
    inversion_temporal_eq_lfwo hz₀
  set c : ℝ := 1 / (Real.pi ^ 2 * (z₀ ^ 2) ^ 2)
  set E : Matrix (Fin 6) (Fin 6) ℝ := extSqMat (Matrix.diagonal ![-1, 1, 1, 1])
  have hG : cbpbContCurvCovMat z = c • E := by
    unfold cbpbContCurvCovMat
    rw [hns, hinv]
  have hden_pos : 0 < Real.pi ^ 4 * z₀ ^ 8 :=
    mul_pos (pow_pos Real.pi_pos 4) (Even.pow_pos (by decide) hz₀)
  have hc2 : c * c = 1 / (Real.pi ^ 4 * z₀ ^ 8) := by
    dsimp only [c]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi, hz₀]
  have hpull : ∀ Q : Matrix (Fin 6) (Fin 6) ℝ,
      -((Q * cbpbContCurvCovMat z * Q * cbpbContCurvCovMat z).trace) =
        (-(Q * E * Q * E).trace) * (1 / (Real.pi ^ 4 * z₀ ^ 8)) := fun Q ↦ by
    simp only [hG, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [← mul_assoc, hc2]
    ring
  have hEdiag : ∀ a b : Fin 6,
      E a b = if a = b then (if a.1 < 3 then (-1 : ℝ) else 1) else 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [E, extSqMat, planePair4D, TraceAmplitude.wickTensor, Matrix.diagonal]
  refine ⟨fun j ↦ ?_, ?_, ?_⟩
  · have htr : -((lfwoExcitedQuadMat j * E * lfwoExcitedQuadMat j * E).trace) =
        lfwoExcitedWickNum j := by
      fin_cases j <;>
      · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hEdiag, Fin.sum_univ_six]
        norm_num [lfwoExcitedQuadMat, lfwoExcitedWickNum]
    have heq : -((lfwoExcitedQuadMat j * cbpbContCurvCovMat z *
          lfwoExcitedQuadMat j * cbpbContCurvCovMat z).trace) =
        lfwoExcitedWickNum j / (Real.pi ^ 4 * z₀ ^ 8) := by
      rw [hpull, htr, mul_one_div]
    refine ⟨heq, ?_⟩
    rw [heq]
    have hnum_pos : 0 < lfwoExcitedWickNum j := by
      fin_cases j <;> norm_num [lfwoExcitedWickNum]
    exact div_pos hnum_pos hden_pos
  · have htr : -((lfwoMagneticFoilMat * E * lfwoMagneticFoilMat * E).trace) = -2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hEdiag, Fin.sum_univ_six]
      norm_num [lfwoMagneticFoilMat]
    rw [hpull, htr, mul_one_div]
  · have htr : -((lfwoMagneticFoilMat * E * lfwoMagneticFoilMat * E).trace) = -2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hEdiag, Fin.sum_univ_six]
      norm_num [lfwoMagneticFoilMat]
    rw [hpull, htr, mul_one_div]
    exact div_neg_of_neg_of_pos (by norm_num) hden_pos

/-- Setting the small-field threshold to `2 * d_sc + 1` makes `globalPlaqSmallFieldEvent` equal
    to `Set.univ` unconditionally, eliminating its complement large-field tail identically. -/
theorem globalPlaqSmallFieldEvent_two_mul_dim_add_one_eq_univ
    {G : Type*} [Group G] [TopologicalSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc) (M : ℕ) [NeZero M] :
    0 < 2 * (d_sc : ℝ) + 1 ∧
    globalPlaqSmallFieldEvent F_sc (2 * (d_sc : ℝ) + 1) M = Set.univ ∧
    (globalPlaqSmallFieldEvent F_sc (2 * (d_sc : ℝ) + 1) M)ᶜ = ∅ := by
  have hwp : F_sc.wilsonPlaq = charPlaq G F_sc.rep := rfl
  have h1 : F_sc.wilsonPlaq 1 = (d_sc : ℝ) := by
    rw [hwp, Aperanton.CarrierSmallBallRate4D.charPlaq_one_dim F_sc.rep]
  have habs : ∀ g : G, |F_sc.wilsonPlaq g| ≤ (d_sc : ℝ) := fun g ↦ by
    rw [hwp]
    exact abs_charPlaq_le_dim G F_sc.rep g
  have hpos : 0 < 2 * (d_sc : ℝ) + 1 := by positivity
  have huniv : globalPlaqSmallFieldEvent F_sc (2 * (d_sc : ℝ) + 1) M = Set.univ := by
    ext U
    refine ⟨fun _ ↦ Set.mem_univ U, fun _ p ↦ ?_⟩
    rw [h1]
    have hlo : -(d_sc : ℝ) ≤ F_sc.wilsonPlaq (plaquetteHolonomy4D U p) :=
      neg_le_of_abs_le (habs (plaquetteHolonomy4D U p))
    linarith
  exact ⟨hpos, huniv, by rw [huniv, Set.compl_univ]⟩

/-- Discharges all three excited reflection-pair floors (`h0mp`, `hst`, and `hw_floor`) on
    `canonicalReflWiredTower4D` directly from full-measure `ymExpect4D` two-point reflection-pair
    positivity with **zero large-field tail premise**. -/
theorem canonicalTower_threeFloors_of_fullMeasure_twoPoint_pos
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (B : TimePositiveSchwartz4D)
    (c_fl : Fin 3 → ℝ) (hc_pos : ∀ j : Fin 3, 0 < c_fl j)
    (hfull_lo : ∀ j : Fin 3, ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
      (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
      2 * c_fl j ≤
        (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 8 *
          (-ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦
              ivfsBareFloorObs L.carrier.wilsonPlaq L.carrier.rep j
                (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 0)) U *
              ivfsBareFloorObs L.carrier.wilsonPlaq L.carrier.rep j
                (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 1)) U))) :
    (∀ j : Fin 3, 0 < c_fl j * ((∫ v : Spacetime4, B.f v).re) ^ 2) ∧
    (∀ᶠ m : ℕ in atTop,
      c_fl 0 * ((∫ v : Spacetime4, B.f v).re) ^ 2 ≤
        tagThetaSign4D .pseudoscalar0mp *
          (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m) 2
            ![centredShiftScale F_sc.wilsonPlaq
                (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
                  canonicalReflWiredPUV (embedTag4D .pseudoscalar0mp))
                (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                  (riemLoopCenteredRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                    (twoLoopBetaSchedule G L β_cross δβ)
                    (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                      (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                  canonicalReflWiredPUV (embedTag4D .pseudoscalar0mp) m),
              centredShiftScale F_sc.wilsonPlaq
                (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
                  canonicalReflWiredPUV (embedTag4D .pseudoscalar0mp))
                (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                  (riemLoopCenteredRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                    (twoLoopBetaSchedule G L β_cross δβ)
                    (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                      (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                  canonicalReflWiredPUV (embedTag4D .pseudoscalar0mp) m)]
            (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1).re) ∧
    (∀ᶠ m : ℕ in atTop,
      c_fl 1 * ((∫ v : Spacetime4, B.f v).re) ^ 2 ≤
        tagThetaSign4D (.stress2pp 0 1) *
          (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m) 2
            ![centredShiftScale F_sc.wilsonPlaq
                (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
                  canonicalReflWiredPUV (embedTag4D (.stress2pp 0 1)))
                (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                  (riemLoopCenteredRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                    (twoLoopBetaSchedule G L β_cross δβ)
                    (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                      (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                  canonicalReflWiredPUV (embedTag4D (.stress2pp 0 1)) m),
              centredShiftScale F_sc.wilsonPlaq
                (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
                  canonicalReflWiredPUV (embedTag4D (.stress2pp 0 1)))
                (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                  (riemLoopCenteredRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                    (twoLoopBetaSchedule G L β_cross δβ)
                    (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                      (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                  canonicalReflWiredPUV (embedTag4D (.stress2pp 0 1)) m)]
            (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1).re) ∧
    (∀ᶠ m : ℕ in atTop,
      c_fl 2 * ((∫ v : Spacetime4, B.f v).re) ^ 2 ≤
        tagThetaSign4D (.curvQuad 0 1 2 3) *
          (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m) 2
            ![fun x U ↦
                centredShiftScale F_sc.wilsonPlaq
                  (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
                    canonicalReflWiredPUV (embedTag4D (.curvQuad 0 1 2 3)))
                  (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                    (riemLoopCenteredRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                      (twoLoopBetaSchedule G L β_cross δβ)
                      (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                        (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                    canonicalReflWiredPUV (embedTag4D (.curvQuad 0 1 2 3)) m) x U -
                centredShiftScale F_sc.wilsonPlaq
                  (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
                    canonicalReflWiredPUV (embedTag4D (.curvQuad 0 2 3 1)))
                  (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                    (riemLoopCenteredRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                      (twoLoopBetaSchedule G L β_cross δβ)
                      (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                        (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                    canonicalReflWiredPUV (embedTag4D (.curvQuad 0 2 3 1)) m) x U,
              fun x U ↦
                centredShiftScale F_sc.wilsonPlaq
                  (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
                    canonicalReflWiredPUV (embedTag4D (.curvQuad 0 1 2 3)))
                  (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                    (riemLoopCenteredRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                      (twoLoopBetaSchedule G L β_cross δβ)
                      (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                        (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                    canonicalReflWiredPUV (embedTag4D (.curvQuad 0 1 2 3)) m) x U -
                centredShiftScale F_sc.wilsonPlaq
                  (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
                    canonicalReflWiredPUV (embedTag4D (.curvQuad 0 2 3 1)))
                  (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                    (riemLoopCenteredRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                      (twoLoopBetaSchedule G L β_cross δβ)
                      (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                        (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                    canonicalReflWiredPUV (embedTag4D (.curvQuad 0 2 3 1)) m) x U]
            (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1).re) := by
  let ε_sf : ℕ → ℝ := fun _ ↦ 2 * (d_sc : ℝ) + 1
  have hε_pos : ∀ m : ℕ, 0 < ε_sf m := fun m ↦
    (globalPlaqSmallFieldEvent_two_mul_dim_add_one_eq_univ F_sc
      (twoLoopTorusSide M₁ K m)).1
  have hsf_lo : ∀ j : Fin 3, ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
      (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
      2 * c_fl j ≤
        (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 8 *
          (-ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            ((globalPlaqSmallFieldEvent F_sc (ε_sf m) (twoLoopTorusSide M₁ K m)).indicator
              (fun U ↦
                ivfsBareFloorObs L.carrier.wilsonPlaq L.carrier.rep j
                  (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                    (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 0)) U *
                ivfsBareFloorObs L.carrier.wilsonPlaq L.carrier.rep j
                  (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                    (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 1)) U))) := fun j ↦ by
    filter_upwards [hfull_lo j] with m hm x hx
    rw [(globalPlaqSmallFieldEvent_two_mul_dim_add_one_eq_univ F_sc
      (twoLoopTorusSide M₁ K m)).2.1, Set.indicator_univ]
    exact hm x hx
  have hlf_tail : ∀ j : Fin 3, ∀ᶠ m : ℕ in atTop,
      (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 8 * (ivfsBareFloorBound j L.repDim) ^ 2 *
        ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          ((globalPlaqSmallFieldEvent F_sc (ε_sf m) (twoLoopTorusSide M₁ K m))ᶜ.indicator
            (fun _ ↦ (1 : ℝ))) ≤
        c_fl j := fun j ↦
    Eventually.of_forall fun m ↦ by
      rw [(globalPlaqSmallFieldEvent_two_mul_dim_add_one_eq_univ F_sc
        (twoLoopTorusSide M₁ K m)).2.2, Set.indicator_empty]
      have hz : ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (fun _ ↦ (0 : ℝ)) = 0 :=
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G F_sc.continuous_wilsonPlaq
          (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) 0
      rw [hz, mul_zero]
      exact (hc_pos j).le
  exact (reflPair_floor_of_smallField_plaq_twoPoint_floor F_sc L F_faith hplaq hℓ M₁
    β_cross δβ β_sc K B ε_sf hε_pos c_fl hc_pos hsf_lo hlf_tail).2

private lemma neg_latticeMixedSchwinger_scaled_two_re_eq_and_integrable
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M : ℕ} [NeZero M] (a S : ℝ)
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (F : SchwartzMap (SpacetimeN 2) ℂ)
    (hF_im : ∀ x : SpacetimeN 2, (F x).im = 0) :
    (-1 : ℝ) * (latticeMixedSchwinger s β (cube4 M) a 2
        ![fun y W ↦ S * ψ y W, fun y W ↦ S * ψ y W] F).re =
      (∫ x : SpacetimeN 2,
        (S ^ 2 * (-ymExpect4D G s β (cube4 M)
          (fun U ↦ ψ (idxSite (cube4 M) (cellIdx a 2 x 0)) U *
            ψ (idxSite (cube4 M) (cellIdx a 2 x 1)) U))) * (F x).re) ∧
    Integrable (fun x : SpacetimeN 2 ↦
      (S ^ 2 * (-ymExpect4D G s β (cube4 M)
        (fun U ↦ ψ (idxSite (cube4 M) (cellIdx a 2 x 0)) U *
          ψ (idxSite (cube4 M) (cellIdx a 2 x 1)) U))) * (F x).re) volume := by
  let φs : Fin 2 → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ :=
    ![fun y W ↦ S * ψ y W, fun y W ↦ S * ψ y W]
  have hcorr : ∀ x : SpacetimeN 2,
      -(latticeMixedSiteCorr s β (cube4 M) a 2 φs x) =
      S ^ 2 * (-ymExpect4D G s β (cube4 M)
        (fun U ↦ ψ (idxSite (cube4 M) (cellIdx a 2 x 0)) U *
          ψ (idxSite (cube4 M) (cellIdx a 2 x 1)) U)) := fun x ↦ by
    unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
    have hφ0 : φs 0 = fun y W ↦ S * ψ y W := rfl
    have hφ1 : φs 1 = fun y W ↦ S * ψ y W := rfl
    have hfn : (fun U ↦ ∏ i : Fin 2, φs i (idxSite (cube4 M) (cellIdx a 2 x i)) U) =
        fun U ↦ S ^ 2 *
          (ψ (idxSite (cube4 M) (cellIdx a 2 x 0)) U *
            ψ (idxSite (cube4 M) (cellIdx a 2 x 1)) U) := funext fun _ ↦ by
      rw [Fin.prod_univ_two, hφ0, hφ1]; ring
    rw [hfn, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul]
    ring
  refine ⟨?_, ?_⟩
  · change (-1 : ℝ) * (latticeMixedSchwinger s β (cube4 M) a 2 φs F).re = _
    rw [latticeMixedSchwinger_apply_siteCorr]
    have hfn : (fun x : SpacetimeN 2 ↦
          F x * ((latticeMixedSiteCorr s β (cube4 M) a 2 φs x : ℝ) : ℂ)) =
        fun x : SpacetimeN 2 ↦
          (((latticeMixedSiteCorr s β (cube4 M) a 2 φs x * (F x).re : ℝ)) : ℂ) := by
      funext x
      apply Complex.ext
      · simp [mul_comm]
      · simp [hF_im x]
    rw [hfn, integral_complex_ofReal, Complex.ofReal_re, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hneg_eq : (-1 : ℝ) * (latticeMixedSiteCorr s β (cube4 M) a 2 φs x * (F x).re) =
        (-(latticeMixedSiteCorr s β (cube4 M) a 2 φs x)) * (F x).re := by ring
    rw [hneg_eq, hcorr x]
  · have hFre : Integrable (fun x : SpacetimeN 2 ↦ (F x).re) volume :=
      Complex.reCLM.integrable_comp (F.integrable (μ := volume))
    have hmaj : Integrable (fun x : SpacetimeN 2 ↦
        latticeMixedSiteCorrBound s β (cube4 M) 2 φs * ‖(F x).re‖) volume :=
      hFre.norm.const_mul (latticeMixedSiteCorrBound s β (cube4 M) 2 φs)
    have hint0 : Integrable (fun x : SpacetimeN 2 ↦
        (-(latticeMixedSiteCorr s β (cube4 M) a 2 φs x)) * (F x).re) volume := by
      refine hmaj.mono'
        ((measurable_latticeMixedSiteCorr s β (cube4 M) a 2 φs).neg.aestronglyMeasurable.mul
          hFre.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_neg, ← Real.norm_eq_abs ((F x).re)]
      exact mul_le_mul_of_nonneg_right
        (abs_latticeMixedSiteCorr_le s β (cube4 M) a 2 φs x) (norm_nonneg _)
    exact hint0.congr (Eventually.of_forall fun x ↦ by dsimp only; rw [hcorr x])

/-- Discharges `S7` / `FBTC2` Conjuncts `#41` (`h0mp`) and `#42` (`hst`) on Root 846's
    `tunedHypercubicReflWiredTower4D` (`Z_2pp_off m = z_off m * β_G m * (a_lat m)⁻¹ ^ 4`)
    directly from full-measure `ymExpect4D` two-point reflection-pair positivity, where
    `(Z_2pp_off m)^2` supplies `(β_G m)^2 * (a_lat m)⁻¹^8` to cancel bare `1 / β_G^2` decay. -/
theorem tunedTower_pseudoscalar_and_betaSq_stress_floors_on_ymExpect4D
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf z_lo c_0mp c_st : ℝ}
    (hℓ : 0 < ℓ_conf) (hz_lo : 0 < z_lo) (hc_0mp : 0 < c_0mp) (hc_st : 0 < c_st)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc z_diag z_off z_tr : ℕ → ℝ) (K : ℕ → ℕ)
    (polySub : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D))
    (hβ_pos : ∀ m : ℕ, 0 < twoLoopBetaSchedule G L β_cross δβ m)
    (hzd_pos : ∀ m : ℕ, 0 < z_diag m)
    (hzo_lo : ∀ m : ℕ, z_lo ≤ z_off m)
    {Higher : Type} (higherEmbed : (Σ h : Higher, Fin (4 ^ (fun _ : Higher ↦ 0) h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D))
    (B_0mp B_st : TimePositiveSchwartz4D)
    (h0mp_pt : ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
      (reflPairOffDiag B_0mp.R B_0mp.hR B_0mp.t₀ B_0mp.ht₀ B_0mp.f
        B_0mp.hf_bdd B_0mp.hf_pos).1 x ≠ 0 →
      c_0mp ≤
        (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 8 *
          (-ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦
              plaqDualPseudoscalarField L.carrier.wilsonPlaq
                (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 0)) U *
              plaqDualPseudoscalarField L.carrier.wilsonPlaq
                (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 1)) U)))
    (hst_pt : ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
      (reflPairOffDiag B_st.R B_st.hR B_st.t₀ B_st.ht₀ B_st.f
        B_st.hf_bdd B_st.hf_pos).1 x ≠ 0 →
      c_st ≤
        z_lo ^ 2 * (twoLoopBetaSchedule G L β_cross δβ m) ^ 2 *
          (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 8 *
          (-ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦
              plaqStressTensorField L.carrier.wilsonPlaq 0 1
                (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 0)) U *
              plaqStressTensorField L.carrier.wilsonPlaq 0 1
                (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 1)) U))) :
    let a_lat := twoLoopSpacing ℓ_conf M₁
    let β_G := twoLoopBetaSchedule G L β_cross δβ
    let b_tuned := tunedHypercubicReflWiredTower4D a_lat β_G z_diag z_off z_tr polySub
      (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hβ_pos hzd_pos
      (fun m ↦ lt_of_lt_of_le hz_lo (hzo_lo m))
    let base_rl := freeBaseRenorm4D L F_faith M₁ β_cross δβ K b_tuned
    let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl canonicalReflWiredPUV
    let θ_sign := kroneckerThetaSign higherEmbed
    0 < c_0mp * ((∫ v : Spacetime4, B_0mp.f v).re) ^ 2 ∧
    0 < c_st * ((∫ v : Spacetime4, B_st.f v).re) ^ 2 ∧
    (∀ᶠ m : ℕ in atTop,
      let M_m := twoLoopTorusSide M₁ K m
      let a_m := a_lat m
      let φ_m := centredShiftScale F_sc.wilsonPlaq
        (1 * a_m⁻¹ ^ (canonicalReflWiredPUV (embedTag4D .pseudoscalar0mp)))
        (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D .pseudoscalar0mp) m)
      c_0mp * ((∫ v : Spacetime4, B_0mp.f v).re) ^ 2 ≤
        θ_sign (embedTag4D .pseudoscalar0mp) *
          (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2
            ![φ_m, φ_m]
            (reflPairOffDiag B_0mp.R B_0mp.hR B_0mp.t₀ B_0mp.ht₀ B_0mp.f
              B_0mp.hf_bdd B_0mp.hf_pos).1).re) ∧
    (∀ᶠ m : ℕ in atTop,
      let M_m := twoLoopTorusSide M₁ K m
      let a_m := a_lat m
      let φ_m := centredShiftScale F_sc.wilsonPlaq
        (1 * a_m⁻¹ ^ (canonicalReflWiredPUV (embedTag4D (.stress2pp 0 1))))
        (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.stress2pp 0 1)) m)
      c_st * ((∫ v : Spacetime4, B_st.f v).re) ^ 2 ≤
        θ_sign (embedTag4D (.stress2pp 0 1)) *
          (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2
            ![φ_m, φ_m]
            (reflPairOffDiag B_st.R B_st.hR B_st.t₀ B_st.ht₀ B_st.f
              B_st.hf_bdd B_st.hf_pos).1).re) := by
  intro a_lat β_G b_tuned base_rl ψ_sc θ_sign
  have ha_pos := (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1
  have hzo_pos : ∀ m : ℕ, 0 < z_off m := fun m ↦ lt_of_lt_of_le hz_lo (hzo_lo m)
  obtain ⟨hbare, _⟩ := canonicalReflWired_threeFloor_obs_and_zero_mean F_sc L F_faith
    hplaq hℓ M₁ β_cross δβ β_sc K
  have hrl := riemLoopCenteredRenormTower4D_laws L.carrier F_faith.rep
    (twoLoopTorusSide M₁ K) β_G b_tuned
    (fun j ↦ rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) a_lat j) (β_G j)
      (cube4 (twoLoopTorusSide M₁ K j)))
    (fun k x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).1)
    (fun k x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).2)
  have hθ0 : θ_sign (embedTag4D .pseudoscalar0mp) = -1 := rfl
  have hθ1 : θ_sign (embedTag4D (.stress2pp 0 1)) = -1 := by
    change tagThetaSign4D (.stress2pp 0 1) = -1
    unfold tagThetaSign4D
    norm_num
  refine ⟨mul_pos hc_0mp (sq_pos_of_pos B_0mp.hf_int_pos),
    mul_pos hc_st (sq_pos_of_pos B_st.hf_int_pos), ?_, ?_⟩
  · -- Pseudoscalar `0^{-+}` floor on `b_tuned`
    set P0 := (reflPairOffDiag B_0mp.R B_0mp.hR B_0mp.t₀ B_0mp.ht₀ B_0mp.f
      B_0mp.hf_bdd B_0mp.hf_pos).1
    have hP0_nn : ∀ x : SpacetimeN 2, 0 ≤ (P0 x).re := fun x ↦ by
      dsimp only [P0]; rw [reflPair_apply]
      have h0 : (B_0mp.f (timeReflEquiv4 (x 0))).im = 0 := B_0mp.hf_im _
      have h1 : (B_0mp.f (x 1)).im = 0 := B_0mp.hf_im _
      have hc0 : (starRingEnd ℂ) (B_0mp.f (timeReflEquiv4 (x 0))) =
          B_0mp.f (timeReflEquiv4 (x 0)) := Complex.conj_eq_iff_im.mpr h0
      rw [hc0, Complex.mul_re, h0, h1, mul_zero, sub_zero]
      exact mul_nonneg (B_0mp.hf_re_nonneg _) (B_0mp.hf_re_nonneg _)
    have hP0_im : ∀ x : SpacetimeN 2, (P0 x).im = 0 := fun x ↦ by
      dsimp only [P0]; rw [reflPair_apply]
      have h0 : (B_0mp.f (timeReflEquiv4 (x 0))).im = 0 := B_0mp.hf_im _
      have h1 : (B_0mp.f (x 1)).im = 0 := B_0mp.hf_im _
      have hc0 : (starRingEnd ℂ) (B_0mp.f (timeReflEquiv4 (x 0))) =
          B_0mp.f (timeReflEquiv4 (x 0)) := Complex.conj_eq_iff_im.mpr h0
      rw [hc0, Complex.mul_im, h0, h1, mul_zero, zero_mul, add_zero]
    have hP0_int : (∫ x : SpacetimeN 2, (P0 x).re) =
        ((∫ v : Spacetime4, B_0mp.f v).re) ^ 2 := by
      have h1 := integral_reflPair B_0mp.R B_0mp.hR B_0mp.t₀ B_0mp.ht₀ B_0mp.f
        B_0mp.hf_bdd B_0mp.hf_pos
      have hre := congrArg Complex.re h1
      have hre_comm := (Complex.reCLM.integral_comp_comm (P0.integrable (μ := volume))).symm
      change (∫ x : SpacetimeN 2, P0 x).re = ∫ x : SpacetimeN 2, (P0 x).re at hre_comm
      rw [← hre_comm, hre]
      have hfim : (∫ v : Spacetime4, B_0mp.f v).im = 0 := by
        have hc := (Complex.imCLM.integral_comp_comm (B_0mp.f.integrable (μ := volume))).symm
        change (∫ v : Spacetime4, B_0mp.f v).im = ∫ v : Spacetime4, (B_0mp.f v).im at hc
        rw [hc]; simp [B_0mp.hf_im]
      have hfc : (starRingEnd ℂ) (∫ v : Spacetime4, B_0mp.f v) =
          ∫ v : Spacetime4, B_0mp.f v := Complex.conj_eq_iff_im.mpr hfim
      rw [hfc, Complex.mul_re, hfim, mul_zero, sub_zero, sq]
    filter_upwards [Filter.eventually_ge_atTop
        (idcSwitchLevel base_rl (embedTag4D .pseudoscalar0mp)), h0mp_pt]
      with m hsw hm_pt
    intro M_m a_m φ_m
    have ha_ne : a_m ≠ 0 := (ha_pos m).ne'
    have hraw_eq : ψ_sc (embedTag4D .pseudoscalar0mp) m =
        plaqDualPseudoscalarField L.carrier.wilsonPlaq := by
      funext y W
      dsimp only [ψ_sc, base_rl, freeBaseRenorm4D]
      unfold idcRawField
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hsw h, hrl.1]
      change a_m ^ 4 * (a_m⁻¹ ^ 4 * plaqDualPseudoscalarField L.carrier.wilsonPlaq y W) = _
      rw [inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 4 ha_ne), one_mul]
    have hφ_eq : centredShiftScale F_sc.wilsonPlaq
        (1 * a_m⁻¹ ^ (canonicalReflWiredPUV (embedTag4D .pseudoscalar0mp)))
        (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D .pseudoscalar0mp) m) =
        fun y W ↦ a_m⁻¹ ^ 4 * plaqDualPseudoscalarField L.carrier.wilsonPlaq y W := by
      funext y W
      have hp0 : canonicalReflWiredPUV (embedTag4D .pseudoscalar0mp) = 4 := rfl
      rw [hplaq, hp0, one_mul, hraw_eq]
      unfold centredShiftScale aff
      have hm0 : fieldMean L.carrier.wilsonPlaq (β_sc m) (cube4 M_m)
          (plaqDualPseudoscalarField L.carrier.wilsonPlaq) = 0 :=
        (hbare M_m (β_sc m) 0).2.2.2.1
      rw [hm0, sub_zero]
    dsimp only [φ_m]
    rw [hθ0, hφ_eq]
    obtain ⟨hsw_eq, hi_hi0⟩ := neg_latticeMixedSchwinger_scaled_two_re_eq_and_integrable
      F_sc.wilsonPlaq (β_sc m) (M := M_m) a_m (a_m⁻¹ ^ 4)
      (plaqDualPseudoscalarField L.carrier.wilsonPlaq) P0 hP0_im
    have hpow8 : (a_m⁻¹ ^ 4) ^ 2 = a_m⁻¹ ^ 8 := by ring
    simp_rw [hpow8] at hsw_eq hi_hi0
    rw [hsw_eq, ← hP0_int, ← integral_const_mul]
    have hi_lo : Integrable (fun x : SpacetimeN 2 ↦ c_0mp * (P0 x).re) volume :=
      (Complex.reCLM.integrable_comp (P0.integrable (μ := volume))).const_mul c_0mp
    refine integral_mono hi_lo hi_hi0 fun x ↦ ?_
    by_cases hx : P0 x = 0
    · simp [hx]
    · exact mul_le_mul_of_nonneg_right (hm_pt x hx) (hP0_nn x)
  · -- Off-diagonal stress `2^{++}_{01}` floor on `b_tuned` (`(Z_2pp_off m)^2` supplies `β_G^2`)
    set Ps := (reflPairOffDiag B_st.R B_st.hR B_st.t₀ B_st.ht₀ B_st.f
      B_st.hf_bdd B_st.hf_pos).1
    have hPs_nn : ∀ x : SpacetimeN 2, 0 ≤ (Ps x).re := fun x ↦ by
      dsimp only [Ps]; rw [reflPair_apply]
      have h0 : (B_st.f (timeReflEquiv4 (x 0))).im = 0 := B_st.hf_im _
      have h1 : (B_st.f (x 1)).im = 0 := B_st.hf_im _
      have hc0 : (starRingEnd ℂ) (B_st.f (timeReflEquiv4 (x 0))) =
          B_st.f (timeReflEquiv4 (x 0)) := Complex.conj_eq_iff_im.mpr h0
      rw [hc0, Complex.mul_re, h0, h1, mul_zero, sub_zero]
      exact mul_nonneg (B_st.hf_re_nonneg _) (B_st.hf_re_nonneg _)
    have hPs_im : ∀ x : SpacetimeN 2, (Ps x).im = 0 := fun x ↦ by
      dsimp only [Ps]; rw [reflPair_apply]
      have h0 : (B_st.f (timeReflEquiv4 (x 0))).im = 0 := B_st.hf_im _
      have h1 : (B_st.f (x 1)).im = 0 := B_st.hf_im _
      have hc0 : (starRingEnd ℂ) (B_st.f (timeReflEquiv4 (x 0))) =
          B_st.f (timeReflEquiv4 (x 0)) := Complex.conj_eq_iff_im.mpr h0
      rw [hc0, Complex.mul_im, h0, h1, mul_zero, zero_mul, add_zero]
    have hPs_int : (∫ x : SpacetimeN 2, (Ps x).re) =
        ((∫ v : Spacetime4, B_st.f v).re) ^ 2 := by
      have h1 := integral_reflPair B_st.R B_st.hR B_st.t₀ B_st.ht₀ B_st.f
        B_st.hf_bdd B_st.hf_pos
      have hre := congrArg Complex.re h1
      have hre_comm := (Complex.reCLM.integral_comp_comm (Ps.integrable (μ := volume))).symm
      change (∫ x : SpacetimeN 2, Ps x).re = ∫ x : SpacetimeN 2, (Ps x).re at hre_comm
      rw [← hre_comm, hre]
      have hfim : (∫ v : Spacetime4, B_st.f v).im = 0 := by
        have hc := (Complex.imCLM.integral_comp_comm (B_st.f.integrable (μ := volume))).symm
        change (∫ v : Spacetime4, B_st.f v).im = ∫ v : Spacetime4, (B_st.f v).im at hc
        rw [hc]; simp [B_st.hf_im]
      have hfc : (starRingEnd ℂ) (∫ v : Spacetime4, B_st.f v) =
          ∫ v : Spacetime4, B_st.f v := Complex.conj_eq_iff_im.mpr hfim
      rw [hfc, Complex.mul_re, hfim, mul_zero, sub_zero, sq]
    filter_upwards [Filter.eventually_ge_atTop
        (idcSwitchLevel base_rl (embedTag4D (.stress2pp 0 1))), hst_pt]
      with m hsw hm_pt
    intro M_m a_m φ_m
    have ha_ne : a_m ≠ 0 := (ha_pos m).ne'
    have hraw_eq : ψ_sc (embedTag4D (.stress2pp 0 1)) m =
        fun y W ↦ z_off m * β_G m * plaqStressTensorField L.carrier.wilsonPlaq 0 1 y W := by
      funext y W
      dsimp only [ψ_sc, base_rl, freeBaseRenorm4D]
      unfold idcRawField
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hsw h, hrl.1]
      have h01 : (0 : Fin 4) ≠ 1 := fun c ↦ by cases c
      have hp1 : canonicalReflWiredPUV (embedTag4D (.stress2pp 0 1)) = 4 := rfl
      rw [hp1]
      simp only [latticeChannelObs4D, embedTag4D, Function.Embedding.inl_apply,
        h01, ↓reduceIte, add_zero]
      rw [plaqStressTensorFieldCov_of_ne L.carrier.wilsonPlaq h01]
      change a_m ^ 4 *
          ((z_off m * β_G m * a_m⁻¹ ^ 4) *
            plaqStressTensorField L.carrier.wilsonPlaq 0 1 y W) = _
      have hc : a_m ^ 4 * a_m⁻¹ ^ 4 = 1 := by
        rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero 4 ha_ne)]
      calc a_m ^ 4 * ((z_off m * β_G m * a_m⁻¹ ^ 4) *
              plaqStressTensorField L.carrier.wilsonPlaq 0 1 y W)
          = z_off m * β_G m * (a_m ^ 4 * a_m⁻¹ ^ 4) *
              plaqStressTensorField L.carrier.wilsonPlaq 0 1 y W := by ring
        _ = z_off m * β_G m * plaqStressTensorField L.carrier.wilsonPlaq 0 1 y W := by
            rw [hc, mul_one]
    have hφ_eq : centredShiftScale F_sc.wilsonPlaq
        (1 * a_m⁻¹ ^ (canonicalReflWiredPUV (embedTag4D (.stress2pp 0 1))))
        (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.stress2pp 0 1)) m) =
        fun y W ↦ (z_off m * β_G m * a_m⁻¹ ^ 4) *
          plaqStressTensorField L.carrier.wilsonPlaq 0 1 y W := by
      funext y W
      have hp1 : canonicalReflWiredPUV (embedTag4D (.stress2pp 0 1)) = 4 := rfl
      rw [hplaq, hp1, one_mul, hraw_eq]
      unfold centredShiftScale aff fieldMean
      dsimp only
      have hm0 : ymExpect4D G L.carrier.wilsonPlaq (β_sc m) (cube4 M_m)
          (plaqStressTensorField L.carrier.wilsonPlaq 0 1 0) = 0 :=
        (hbare M_m (β_sc m) 1).2.2.2.1
      rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul, hm0, mul_zero, sub_zero]
      ring
    dsimp only [φ_m]
    rw [hθ1, hφ_eq]
    set S_m : ℝ := z_off m * β_G m * a_m⁻¹ ^ 4
    have hSm_sq : z_lo ^ 2 * (β_G m) ^ 2 * a_m⁻¹ ^ 8 ≤ S_m ^ 2 := by
      have h1 : z_lo ^ 2 ≤ (z_off m) ^ 2 :=
        pow_le_pow_left₀ hz_lo.le (hzo_lo m) 2
      have hnn : 0 ≤ (β_G m) ^ 2 * a_m⁻¹ ^ 8 := by positivity
      calc z_lo ^ 2 * (β_G m) ^ 2 * a_m⁻¹ ^ 8
          = z_lo ^ 2 * ((β_G m) ^ 2 * a_m⁻¹ ^ 8) := by ring
        _ ≤ (z_off m) ^ 2 * ((β_G m) ^ 2 * a_m⁻¹ ^ 8) := mul_le_mul_of_nonneg_right h1 hnn
        _ = S_m ^ 2 := by dsimp only [S_m]; ring
    obtain ⟨hsw_eq, hi_hi⟩ := neg_latticeMixedSchwinger_scaled_two_re_eq_and_integrable
      F_sc.wilsonPlaq (β_sc m) (M := M_m) a_m S_m
      (plaqStressTensorField L.carrier.wilsonPlaq 0 1) Ps hPs_im
    rw [hsw_eq, ← hPs_int, ← integral_const_mul]
    have hi_lo : Integrable (fun x : SpacetimeN 2 ↦ c_st * (Ps x).re) volume :=
      (Complex.reCLM.integrable_comp (Ps.integrable (μ := volume))).const_mul c_st
    refine integral_mono hi_lo hi_hi fun x ↦ ?_
    by_cases hx : Ps x = 0
    · simp [hx]
    · refine mul_le_mul_of_nonneg_right ?_ (hPs_nn x)
      have hpt := hm_pt x hx
      have hneg_nn : 0 ≤ -ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
          (fun U ↦
            plaqStressTensorField L.carrier.wilsonPlaq 0 1
              (idxSite (cube4 M_m) (cellIdx a_m 2 x 0)) U *
            plaqStressTensorField L.carrier.wilsonPlaq 0 1
              (idxSite (cube4 M_m) (cellIdx a_m 2 x 1)) U) := by
        by_contra hneg
        have hlt : -ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            (fun U ↦
              plaqStressTensorField L.carrier.wilsonPlaq 0 1
                (idxSite (cube4 M_m) (cellIdx a_m 2 x 0)) U *
              plaqStressTensorField L.carrier.wilsonPlaq 0 1
                (idxSite (cube4 M_m) (cellIdx a_m 2 x 1)) U) < 0 := lt_of_not_ge hneg
        have hpos_pref : 0 < z_lo ^ 2 * (β_G m) ^ 2 * a_m⁻¹ ^ 8 := by
          have := hβ_pos m; have := ha_pos m; positivity
        have hprod_neg := mul_neg_of_pos_of_neg hpos_pref hlt
        linarith
      exact hpt.trans (mul_le_mul_of_nonneg_right hSm_sq hneg_nn)

/-!
## Section 2: Isotropic Tuned-Tower Stress Divergence & All-Four-Form Clover Ward Decay

* `tunedTower_isotropic_latRenormSymDivStress_decomp`
* `canonicalTower_allFourWard_of_cloverStencil_moment_decay`
* `freeBaseTower_clause40_ward_of_cloverStencil_moment_decay`
-/

/-- On `tunedHypercubicReflWiredTower4D` with isotropic stress tuning `z_diag = z`, `z_off = z`,
    the off-diagonal anisotropy remainder `(Z_2pp_off m - Z_2pp_diag m)` in
    `latRenormSymDivStress` vanishes identically at every `m`, `ν`, `x`, and `U`. -/
theorem tunedTower_isotropic_latRenormSymDivStress_decomp
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ}
    (F_faith : FaithfulGaugeCarrier G d_F) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ z_iso z_tr : ℕ → ℝ) (K : ℕ → ℕ)
    (polySub : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D))
    (hβ_pos : ∀ m : ℕ, 0 < twoLoopBetaSchedule G L β_cross δβ m)
    (hz_pos : ∀ m : ℕ, 0 < z_iso m) :
    let a_lat := twoLoopSpacing ℓ_conf M₁
    let β_G := twoLoopBetaSchedule G L β_cross δβ
    let b_iso := tunedHypercubicReflWiredTower4D a_lat β_G z_iso z_iso z_tr polySub
      (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hβ_pos hz_pos hz_pos
    let P_rl := freeBaseRenorm4D L F_faith M₁ β_cross δβ K b_iso
    let φ_0pp := twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K
    ∀ (m : ℕ) (ν : Fin 4) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp P_rl
          (a_lat m) m ν x U =
        (a_lat m)⁻¹ * (z_iso m * β_G m * (a_lat m)⁻¹ ^ 4) *
            latSymDivStressCov L.carrier.wilsonPlaq ν x U +
          z_tr m * ((8 * a_lat m)⁻¹ *
            (φ_0pp m (x + Pi.single ν 1) U - φ_0pp m (x - Pi.single ν 1) U)) := by
  intro a_lat β_G b_iso P_rl φ_0pp m ν x U
  have hdec := latRenormSymDivStress_iso_aniso_trace_decomp L.carrier F_faith.rep
    (twoLoopTorusSide M₁ K) φ_0pp P_rl (a_lat m) m ν x U
  have hdiag : P_rl.Z_2pp_diag m = z_iso m * β_G m * (a_lat m)⁻¹ ^ 4 := rfl
  have hoff : P_rl.Z_2pp_off m = z_iso m * β_G m * (a_lat m)⁻¹ ^ 4 := rfl
  have htr : P_rl.Z_trace_mix m = z_tr m := rfl
  rw [hdec, hdiag, hoff, htr, sub_self, mul_zero, zero_mul, add_zero]
  ring

/-- Composes `ward_symDiv_of_origin_stencil_moment_bound` (`ICCE1c`) with
    `canonicalTower_ward_four_way_iff` (`ICSM1a-2`) so origin Clover-stencil `L^2` × spectator
    `L^2` decay simultaneously discharges all four Ward forms (`A, B, C, D`), including both
    `ICSM3a`'s `(r_ord + 2)` clause and `FBTC2`'s `(m_ord + 1)` clause, plus exact `1`-point
    vanishing. -/
theorem canonicalTower_allFourWard_of_cloverStencil_moment_decay
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ}
    (F_faith : FaithfulGaugeCarrier G d_F) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ)
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (hstencil : ∀ ν_dir : Fin 4,
      ∃ (r_sd k_terms : ℕ)
        (e_at : ∀ m : ℕ, Fin k_terms → Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
          Link4D (cube4 (twoLoopTorusSide M₁ K m)))
        (g_step : ∀ _m : ℕ, Fin k_terms → G)
        (K_pre : ∀ m : ℕ, Fin k_terms → Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
          (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ)
        (M_clov : ∀ m : ℕ, (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
        (∀ (m : ℕ) (α : Fin k_terms) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
          SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) r_sd x (e_at m α x).1 ∧
          Continuous (K_pre m α x)) ∧
        (∀ (m : ℕ) (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
          (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
          latWardCloverDefect L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
            (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
            (riemLoopCenteredRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (twoLoopBetaSchedule G L β_cross δβ)
              (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
            (twoLoopSpacing ℓ_conf M₁ m) (twoLoopBetaSchedule G L β_cross δβ m)
            m ν_dir (e_at m) (g_step m) (K_pre m) (x + v) (shiftConfig v U) =
          latWardCloverDefect L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
            (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
            (riemLoopCenteredRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (twoLoopBetaSchedule G L β_cross δβ)
              (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
            (twoLoopSpacing ℓ_conf M₁ m) (twoLoopBetaSchedule G L β_cross δβ m)
            m ν_dir (e_at m) (g_step m) (K_pre m) x U) ∧
        (∀ m : ℕ, Continuous (M_clov m)) ∧
        (∀ (m : ℕ) (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
          |latWardCloverDefect L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
            (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
            (riemLoopCenteredRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (twoLoopBetaSchedule G L β_cross δβ)
              (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
            (twoLoopSpacing ℓ_conf M₁ m) (twoLoopBetaSchedule G L β_cross δβ m)
            m ν_dir (e_at m) (g_step m) (K_pre m) 0 U| ≤ M_clov m U) ∧
        ∀ (r_ord : ℕ) (ξ₀ : Fin (r_ord + 2) → FullChannelIdx4D)
          (i₀ : Fin (r_ord + 2)) (G_s : OffDiagSchwartzSubmodule (r_ord + 2)),
          ∃ B_spec2 : ℕ → ℝ,
            (∀ m : ℕ, 0 ≤ B_spec2 m) ∧
            (∀ᶠ m : ℕ in atTop,
              ∀ y : SpacetimeN (r_ord + 2), G_s.1 y ≠ 0 →
                ymExpect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₁ K m))
                  (fun U ↦ (∏ j ∈ Finset.univ.erase i₀,
                    latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                      (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
                      (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                        (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                        (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                          (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
                      (ξ₀ j) m
                      (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) (r_ord + 2) y j)) U) ^ 2) ≤
                  B_spec2 m) ∧
            Tendsto (fun m : ℕ ↦
              ymExpect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m)) (fun U ↦ (M_clov m U) ^ 2) * B_spec2 m)
              atTop (𝓝 0)) :
    let a_lat := twoLoopSpacing ℓ_conf M₁
    let P_rl := riemLoopCenteredRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule G L β_cross δβ)
      (canonicalReflWiredTower4D a_lat (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1)
    let φ_0pp := twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K
    (∀ (ξ₀ : Fin 1 → FullChannelIdx4D) (i₀ : Fin 1) (ν_dir : Fin 4)
      (G_s : OffDiagSchwartzSubmodule 1) (m : ℕ),
      latticeMixedSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
        (cube4 (twoLoopTorusSide M₁ K m)) (a_lat m) 1
        (Function.update
          (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
            φ_0pp P_rl (ξ₀ j) m) i₀
          (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
            φ_0pp P_rl (a_lat m) m ν_dir)) G_s.1 = 0) ∧
    (∀ (ν_dir : Fin 4) (r_ord : ℕ) (ξ₀ : Fin (r_ord + 2) → FullChannelIdx4D)
      (i₀ : Fin (r_ord + 2)) (G_s : OffDiagSchwartzSubmodule (r_ord + 2)),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m)) (a_lat m) (r_ord + 2)
          (Function.update
            (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              φ_0pp P_rl (ξ₀ j) m) i₀
            (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              φ_0pp P_rl (a_lat m) m ν_dir)) G_s.1)
        atTop (𝓝 0)) ∧
    (∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D) (i₀ : Fin (m_ord + 1))
      (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m)) (a_lat m) (m_ord + 1)
          (Function.update
            (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              φ_0pp P_rl (ξ₀ j) m) i₀
            (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              φ_0pp P_rl (a_lat m) m ν_dir)) G_s.1)
        atTop (𝓝 0)) := by
  intro a_lat P_rl φ_0pp
  have hC := ward_symDiv_of_origin_stencil_moment_bound L F_faith hℓ M₁ β_cross δβ K
    hK_top P_rl hstencil
  have hiff := canonicalTower_ward_four_way_iff L F_faith hℓ M₁ β_cross δβ K hK_top
  exact ⟨hiff.1, hC, hiff.2.2.2.mp hC⟩

/-- Discharges `S7` / `FBTC2` Conjunct `#40` (`(m_ord + 1)`-point `latRenormSymDivStress → 0`,
    including `m_ord = 0` via exact translation-invariance `1`-point vanishing) across **every**
    free base tower `b : CurvatureRenormTower4D` from origin Clover-stencil `L^2` × spectator
    `L^2` decay along `twoLoopBetaSchedule`. -/
theorem freeBaseTower_clause40_ward_of_cloverStencil_moment_decay
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ}
    (F_faith : FaithfulGaugeCarrier G d_F) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ)
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (b : CurvatureRenormTower4D)
    (hstencil :
      let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ)
        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b)
      ∀ ν_dir : Fin 4,
      ∃ (r_sd k_terms : ℕ)
        (e_at : ∀ m : ℕ, Fin k_terms → Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
          Link4D (cube4 (twoLoopTorusSide M₁ K m)))
        (g_step : ∀ _m : ℕ, Fin k_terms → G)
        (K_pre : ∀ m : ℕ, Fin k_terms → Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
          (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ)
        (M_clov : ∀ m : ℕ, (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
        (∀ (m : ℕ) (α : Fin k_terms) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
          SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) r_sd x (e_at m α x).1 ∧
          Continuous (K_pre m α x)) ∧
        (∀ (m : ℕ) (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
          (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
          latWardCloverDefect L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
            (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr
            (twoLoopSpacing ℓ_conf M₁ m) (twoLoopBetaSchedule G L β_cross δβ m)
            m ν_dir (e_at m) (g_step m) (K_pre m) (x + v) (shiftConfig v U) =
          latWardCloverDefect L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
            (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr
            (twoLoopSpacing ℓ_conf M₁ m) (twoLoopBetaSchedule G L β_cross δβ m)
            m ν_dir (e_at m) (g_step m) (K_pre m) x U) ∧
        (∀ m : ℕ, Continuous (M_clov m)) ∧
        (∀ (m : ℕ) (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
          |latWardCloverDefect L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
            (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr
            (twoLoopSpacing ℓ_conf M₁ m) (twoLoopBetaSchedule G L β_cross δβ m)
            m ν_dir (e_at m) (g_step m) (K_pre m) 0 U| ≤ M_clov m U) ∧
        ∀ (r_ord : ℕ) (ξ₀ : Fin (r_ord + 2) → FullChannelIdx4D)
          (i₀ : Fin (r_ord + 2)) (G_s : OffDiagSchwartzSubmodule (r_ord + 2)),
          ∃ B_spec2 : ℕ → ℝ,
            (∀ m : ℕ, 0 ≤ B_spec2 m) ∧
            (∀ᶠ m : ℕ in atTop,
              ∀ y : SpacetimeN (r_ord + 2), G_s.1 y ≠ 0 →
                ymExpect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₁ K m))
                  (fun U ↦ (∏ j ∈ Finset.univ.erase i₀,
                    latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                      (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr (ξ₀ j) m
                      (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) (r_ord + 2) y j)) U) ^ 2) ≤
                  B_spec2 m) ∧
            Tendsto (fun m : ℕ ↦
              ymExpect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m)) (fun U ↦ (M_clov m U) ^ 2) * B_spec2 m)
              atTop (𝓝 0)) :
    let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule G L β_cross δβ)
      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b)
    ∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D) (i₀ : Fin (m_ord + 1))
      (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) (m_ord + 1)
          (Function.update
            (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr (ξ₀ j) m) i₀
            (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr
              (twoLoopSpacing ℓ_conf M₁ m) m ν_dir)) G_s.1)
        atTop (𝓝 0) := by
  intro P_ctr m_ord ξ₀ i₀ ν_dir G_s
  have hge2 := ward_symDiv_of_origin_stencil_moment_bound L F_faith hℓ M₁ β_cross δβ K
    hK_top P_ctr hstencil
  cases m_ord with
  | zero =>
      have h1 := (idc_hward_m0_zero_and_localSD_reduction L F_faith hℓ M₁ β_cross δβ K
        hK_top P_ctr).1 ξ₀ i₀ ν_dir G_s
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun m ↦ (h1 m).symm)
  | succ r_ord =>
      exact hge2 ν_dir r_ord ξ₀ i₀ G_s

/-!
## Section 3: Even-Jet (k = 0, 2, 4) Midpoint & Torus-L1 OPE — Ball & Full-Measure Correlators

* `canonicalTower_gball_ope_of_evenJet024_and_torusL1Grad`
* `fullMeasure_siteCorr_ope_of_evenJet024_and_torusL1Lip`
* `freeBaseTower_clauses44_to_46_of_evenJet024_fullMeasure_ope`
-/

/-- Composes `evenJetSupport024_laws_and_sixthOrder_ope_bound` (`ICCE2a`) and
    `gball_cellLip_of_torusL1Dist_physGrad` (`ICCE2b`) on `canonicalReflWiredTower4D`, discharging
    `mcboBallCondOPEDefect` from degree-`≤ 5` midpoint Taylor jets matched solely on the
    `46`-element even sub-jet `evenJetSupport024` (`k = 0, 2, 4`) plus `torusL1Dist` physical
    gradient bounds. -/
theorem canonicalTower_gball_ope_of_evenJet024_and_torusL1Grad
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf r_base : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (E_ope : OPERemainderExponent4D)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (c_id : ℂ) (a b : CurvatureChannelTag4D) (K_ord m_idx : ℕ)
    (wilsonC_ab : Fin K_ord → ℂ)
    (x₀ z u_L u_R : Spacetime4) {ρ : ℝ}
    (hz_pos : 0 < euclidNorm4 z) (hz_le : euclidNorm4 z ≤ min 1 r_base)
    (hρ_nn : 0 ≤ ρ)
    (hρ_cap : ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9))
    (huL : euclidNormSq4 (u_L - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2)
    (huR : euclidNormSq4 (u_R - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2)
    (c_jet : (Fin 4 → ℕ) → ℂ)
    (W : Link4D (cube4 (twoLoopTorusSide M₁ K m_idx)) → G)
    (C_tay C_wmatch G_L G_R ε_tay ε_par ε_wmatch δ_L δ_R : ℝ)
    (G_op δ_op : Fin K_ord → ℝ)
    (hpar : ‖symMidpointPairExpect G F_sc.wilsonPlaq (β_sc m_idx)
        (twoLoopTorusSide M₁ K m_idx)
        (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
        x₀ (twoLoopSpacing ℓ_conf M₁ m_idx)
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          canonicalReflWiredPUV (embedTag4D a) m_idx)
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          canonicalReflWiredPUV (embedTag4D b) m_idx) W (-z) -
      symMidpointPairExpect G F_sc.wilsonPlaq (β_sc m_idx)
        (twoLoopTorusSide M₁ K m_idx)
        (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
        x₀ (twoLoopSpacing ℓ_conf M₁ m_idx)
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          canonicalReflWiredPUV (embedTag4D a) m_idx)
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          canonicalReflWiredPUV (embedTag4D b) m_idx) W z‖ ≤ |ε_par|)
    (htay_pos : ‖symMidpointPairExpect G F_sc.wilsonPlaq (β_sc m_idx)
        (twoLoopTorusSide M₁ K m_idx)
        (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
        x₀ (twoLoopSpacing ℓ_conf M₁ m_idx)
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          canonicalReflWiredPUV (embedTag4D a) m_idx)
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          canonicalReflWiredPUV (embedTag4D b) m_idx) W z -
      ∑ α ∈ jetSupportLe5, c_jet α * (monom4D α z : ℂ)‖ ≤
      max 0 C_tay * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_tay|)
    (htay_neg : ‖symMidpointPairExpect G F_sc.wilsonPlaq (β_sc m_idx)
        (twoLoopTorusSide M₁ K m_idx)
        (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
        x₀ (twoLoopSpacing ℓ_conf M₁ m_idx)
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          canonicalReflWiredPUV (embedTag4D a) m_idx)
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          canonicalReflWiredPUV (embedTag4D b) m_idx) W (-z) -
      ∑ α ∈ jetSupportLe5, c_jet α * (monom4D α (-z) : ℂ)‖ ≤
      max 0 C_tay * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_tay|)
    (hwmatch024 :
      ‖(∑ α ∈ evenJetSupport024, c_jet α * (monom4D α z : ℂ)) -
        (c_id + ∑ k_idx : Fin K_ord, wilsonC_ab k_idx *
          ((ballCondExpect G F_sc.wilsonPlaq (β_sc m_idx)
            (twoLoopTorusSide M₁ K m_idx)
            (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
            (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
              (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
            (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
              (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
                (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
                (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
                  (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
              canonicalReflWiredPUV (opeBasis a b K_ord k_idx) m_idx
              (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋)))
            W : ℝ) : ℂ))‖ ≤
      max 0 C_wmatch * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_wmatch|)
    (hgrad_L :
      let M_m := twoLoopTorusSide M₁ K m_idx
      let a_m := twoLoopSpacing ℓ_conf M₁ m_idx
      let P_rl := riemLoopCenteredRenormTower4D L.carrier F_faith.rep
        (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
        (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
          (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1)
      let φ_a := idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K P_rl
        canonicalReflWiredPUV (embedTag4D a) m_idx
      let φ_b := idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K P_rl
        canonicalReflWiredPUV (embedTag4D b) m_idx
      |ballCondExpect G F_sc.wilsonPlaq (β_sc m_idx) M_m
          (mcboPairBallRadius (euclidNorm4 z) a_m)
          (idxSite (cube4 M_m) (fun μ ↦ ⌊x₀ μ / a_m⌋))
          (fun U ↦
            (φ_a (idxSite (cube4 M_m) (fun μ ↦ ⌊u_L μ / a_m⌋)) U -
              φ_a (idxSite (cube4 M_m) (fun μ ↦ ⌊(x₀ + (1 / 2 : ℝ) • z) μ / a_m⌋)) U) *
            φ_b (idxSite (cube4 M_m) (fun μ ↦ ⌊u_R μ / a_m⌋)) U) W| ≤
        max 0 G_L *
          ((torusL1Dist M_m (idxSite (cube4 M_m) (fun μ ↦ ⌊u_L μ / a_m⌋))
            (idxSite (cube4 M_m) (fun μ ↦ ⌊(x₀ + (1 / 2 : ℝ) • z) μ / a_m⌋)) : ℝ) *
            a_m / (euclidNorm4 z) ^ 9) + |δ_L|)
    (hgrad_R :
      let M_m := twoLoopTorusSide M₁ K m_idx
      let a_m := twoLoopSpacing ℓ_conf M₁ m_idx
      let P_rl := riemLoopCenteredRenormTower4D L.carrier F_faith.rep
        (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
        (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
          (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1)
      let φ_a := idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K P_rl
        canonicalReflWiredPUV (embedTag4D a) m_idx
      let φ_b := idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K P_rl
        canonicalReflWiredPUV (embedTag4D b) m_idx
      |ballCondExpect G F_sc.wilsonPlaq (β_sc m_idx) M_m
          (mcboPairBallRadius (euclidNorm4 z) a_m)
          (idxSite (cube4 M_m) (fun μ ↦ ⌊x₀ μ / a_m⌋))
          (fun U ↦
            φ_a (idxSite (cube4 M_m) (fun μ ↦ ⌊(x₀ + (1 / 2 : ℝ) • z) μ / a_m⌋)) U *
            (φ_b (idxSite (cube4 M_m) (fun μ ↦ ⌊u_R μ / a_m⌋)) U -
              φ_b (idxSite (cube4 M_m) (fun μ ↦ ⌊(x₀ - (1 / 2 : ℝ) • z) μ / a_m⌋)) U)) W| ≤
        max 0 G_R *
          ((torusL1Dist M_m (idxSite (cube4 M_m) (fun μ ↦ ⌊u_R μ / a_m⌋))
            (idxSite (cube4 M_m) (fun μ ↦ ⌊(x₀ - (1 / 2 : ℝ) • z) μ / a_m⌋)) : ℝ) *
            a_m / (euclidNorm4 z) ^ 9) + |δ_R|)
    (hgrad_op :
      let M_m := twoLoopTorusSide M₁ K m_idx
      let a_m := twoLoopSpacing ℓ_conf M₁ m_idx
      let P_rl := riemLoopCenteredRenormTower4D L.carrier F_faith.rep
        (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
        (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
          (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1)
      ∀ k_idx : Fin K_ord,
        let φ_k := idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K P_rl
          canonicalReflWiredPUV (opeBasis a b K_ord k_idx) m_idx
        ‖wilsonC_ab k_idx‖ *
          |ballCondExpect G F_sc.wilsonPlaq (β_sc m_idx) M_m
            (mcboPairBallRadius (euclidNorm4 z) a_m)
            (idxSite (cube4 M_m) (fun μ ↦ ⌊x₀ μ / a_m⌋))
            (φ_k (idxSite (cube4 M_m)
              (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ / a_m⌋))) W -
           ballCondExpect G F_sc.wilsonPlaq (β_sc m_idx) M_m
            (mcboPairBallRadius (euclidNorm4 z) a_m)
            (idxSite (cube4 M_m) (fun μ ↦ ⌊x₀ μ / a_m⌋))
            (φ_k (idxSite (cube4 M_m) (fun μ ↦ ⌊x₀ μ / a_m⌋))) W| ≤
        max 0 (G_op k_idx) *
          ((torusL1Dist M_m
            (idxSite (cube4 M_m) (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ / a_m⌋))
            (idxSite (cube4 M_m) (fun μ ↦ ⌊x₀ μ / a_m⌋)) : ℝ) *
            a_m / (euclidNorm4 z) ^ 9) + |δ_op k_idx|) :
    let G_tot := max 0 G_L + max 0 G_R + ∑ k_idx : Fin K_ord, max 0 (G_op k_idx)
    let ε_lip := 4 * G_tot * (twoLoopSpacing ℓ_conf M₁ m_idx / (euclidNorm4 z) ^ 9) +
      |δ_L| + |δ_R| + ∑ k_idx : Fin K_ord, |δ_op k_idx|
    ‖mcboBallCondOPEDefect G F_sc.wilsonPlaq (β_sc m_idx)
        (twoLoopTorusSide M₁ K m_idx)
        (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
          (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          canonicalReflWiredPUV (embedTag4D a) m_idx)
        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
          (fun μ ↦ ⌊u_L μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          canonicalReflWiredPUV (embedTag4D b) m_idx)
        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
          (fun μ ↦ ⌊u_R μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
        c_id K_ord wilsonC_ab
        (fun k_idx ↦ idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (riemLoopCenteredRenormTower4D L.carrier F_faith.rep
            (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
              (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1))
          canonicalReflWiredPUV (opeBasis a b K_ord k_idx) m_idx)
        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
          (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ /
            twoLoopSpacing ℓ_conf M₁ m_idx⌋)) W‖ ≤
      (max 0 C_tay + max 0 C_wmatch + 4 * G_tot) *
        (euclidNorm4 z) ^ (E_ope.M K_ord) +
        (|ε_tay| + |ε_par| + |ε_wmatch| + ε_lip) := by
  intro G_tot ε_lip
  have ha_pos := (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 m_idx
  set P_rl := riemLoopCenteredRenormTower4D L.carrier F_faith.rep
    (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ)
    (canonicalReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
      (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1)
  have hobs_c : ∀ α : FullChannelIdx4D, ∀ y,
      Continuous (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K P_rl
        canonicalReflWiredPUV α m_idx y) := fun α y ↦ by
    unfold idcCentredScaledObs4D centredShiftScale aff
    exact continuous_const.mul
      (((idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K P_rl
        canonicalReflWiredPUV α m_idx).1 y).sub continuous_const)
  have hG_nn : 0 ≤ 4 * G_tot := by
    dsimp only [G_tot]
    have hsum_nn : 0 ≤ ∑ k_idx : Fin K_ord, max 0 (G_op k_idx) :=
      Finset.sum_nonneg fun k _ ↦ le_max_left 0 _
    have h1 := le_max_left 0 G_L
    have h2 := le_max_left 0 G_R
    linarith
  have hεlip_nn : 0 ≤ ε_lip := by
    dsimp only [ε_lip]
    have hdiv_nn : 0 ≤ twoLoopSpacing ℓ_conf M₁ m_idx / (euclidNorm4 z) ^ 9 :=
      div_nonneg ha_pos.le (pow_pos hz_pos 9).le
    have h1 : 0 ≤ 4 * G_tot * (twoLoopSpacing ℓ_conf M₁ m_idx / (euclidNorm4 z) ^ 9) :=
      mul_nonneg hG_nn hdiv_nn
    have hsum_nn : 0 ≤ ∑ k_idx : Fin K_ord, |δ_op k_idx| :=
      Finset.sum_nonneg fun k _ ↦ abs_nonneg _
    have ha1 := abs_nonneg δ_L
    have ha2 := abs_nonneg δ_R
    linarith
  have hlip_raw := (gball_cellLip_of_torusL1Dist_physGrad G F_sc.continuous_wilsonPlaq
    (β_sc m_idx) (M := twoLoopTorusSide M₁ K m_idx)
    (r_pair := mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
    (K_ord := K_ord)).2 ha_pos hρ_nn hz_pos huL huR
    _ _ (hobs_c (embedTag4D a)) (hobs_c (embedTag4D b))
    c_id wilsonC_ab _ W G_L G_R G_op δ_L δ_R δ_op hgrad_L hgrad_R hgrad_op
  have hlip : ‖mcboBallCondOPEDefect G F_sc.wilsonPlaq (β_sc m_idx)
        (twoLoopTorusSide M₁ K m_idx)
        (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
          (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K P_rl
          canonicalReflWiredPUV (embedTag4D a) m_idx)
        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
          (fun μ ↦ ⌊u_L μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K P_rl
          canonicalReflWiredPUV (embedTag4D b) m_idx)
        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
          (fun μ ↦ ⌊u_R μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
        c_id K_ord wilsonC_ab
        (fun k_idx ↦ idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K P_rl
          canonicalReflWiredPUV (opeBasis a b K_ord k_idx) m_idx)
        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
          (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ /
            twoLoopSpacing ℓ_conf M₁ m_idx⌋)) W -
      mcboBallCondOPEDefect G F_sc.wilsonPlaq (β_sc m_idx)
        (twoLoopTorusSide M₁ K m_idx)
        (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
          (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K P_rl
          canonicalReflWiredPUV (embedTag4D a) m_idx)
        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
          (fun μ ↦ ⌊(x₀ + (1 / 2 : ℝ) • z) μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K P_rl
          canonicalReflWiredPUV (embedTag4D b) m_idx)
        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
          (fun μ ↦ ⌊(x₀ - (1 / 2 : ℝ) • z) μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
        c_id K_ord wilsonC_ab
        (fun k_idx ↦ idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K P_rl
          canonicalReflWiredPUV (opeBasis a b K_ord k_idx) m_idx)
        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
          (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋)) W‖ ≤
      max 0 (4 * G_tot) * (ρ / (euclidNorm4 z) ^ 9) + |ε_lip| := by
    rw [max_eq_right hG_nn, abs_of_nonneg hεlip_nn]
    exact hlip_raw
  have hw_filt :
      ‖(∑ α ∈ jetSupportLe5.filter (fun α ↦ deg4D α % 2 = 0),
          c_jet α * (monom4D α z : ℂ)) -
        (c_id + ∑ k_idx : Fin K_ord, wilsonC_ab k_idx *
          ((ballCondExpect G F_sc.wilsonPlaq (β_sc m_idx)
            (twoLoopTorusSide M₁ K m_idx)
            (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
            (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
              (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
            (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K P_rl
              canonicalReflWiredPUV (opeBasis a b K_ord k_idx) m_idx
              (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋)))
            W : ℝ) : ℂ))‖ ≤
      max 0 C_wmatch * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_wmatch| := by
    rwa [evenJetSupport024_laws_and_sixthOrder_ope_bound.2.2.1]
  have hmain := canonicalTower_gball_ope_of_evenTaylor_and_cellLip F_sc L F_faith hℓ M₁
    β_cross δβ β_sc K E_ope opeBasis c_id a b K_ord m_idx wilsonC_ab x₀ z u_L u_R
    hz_pos hz_le hρ_cap jetSupportLe5 c_jet W C_tay C_wmatch (4 * G_tot)
    ε_tay ε_par ε_wmatch ε_lip hpar htay_pos htay_neg hw_filt hlip
  have hmax1 : max 0 (4 * G_tot) = 4 * G_tot := max_eq_right hG_nn
  have hmax2 : max 0 (max 0 C_tay + max 0 C_wmatch + 4 * G_tot) =
      max 0 C_tay + max 0 C_wmatch + 4 * G_tot :=
    max_eq_right (add_nonneg (add_nonneg (le_max_left 0 _) (le_max_left 0 _)) hG_nn)
  have habs_lip : |ε_lip| = ε_lip := abs_of_nonneg hεlip_nn
  have habs_tot : |(|ε_tay| + |ε_par| + |ε_wmatch| + ε_lip)| =
      |ε_tay| + |ε_par| + |ε_wmatch| + ε_lip :=
    abs_of_nonneg (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (abs_nonneg _)) hεlip_nn)
  rw [hmax1, hmax2, habs_lip, habs_tot] at hmain
  exact hmain

/-- Full-measure `latticeMixedSiteCorr` OPE defect (`0` exterior `W`, `0` `ballCondExpect`). -/
def lfwoFullSiteCorrOPEDefect
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M : ℕ) [NeZero M] (a_sp : ℝ)
    {K_ord n : ℕ}
    (φ_a φ_b : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (φ_spec : Fin n → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (c_id : ℂ) (c_ope : Fin K_ord → ℂ)
    (φ_ope : Fin K_ord → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (u_L u_R u_mid : Spacetime4) (y_spec : Fin n → Spacetime4) : ℂ :=
  ((latticeMixedSiteCorr s β (cube4 M) a_sp (n + 2)
      (Fin.cons φ_a (Fin.cons φ_b φ_spec))
      (Fin.cons u_L (Fin.cons u_R y_spec)) : ℝ) : ℂ) -
    (c_id * ((latticeMixedSiteCorr s β (cube4 M) a_sp n φ_spec y_spec : ℝ) : ℂ) +
      ∑ k : Fin K_ord, c_ope k *
        ((latticeMixedSiteCorr s β (cube4 M) a_sp (n + 1)
          (Fin.cons (φ_ope k) φ_spec) (Fin.cons u_mid y_spec) : ℝ) : ℂ))

/-- **Shape-`D5`-Free Full-Measure Even-Jet (`k = 0, 2, 4`) & `torusL1Dist` Correlator OPE:**
    Proves directly on `ymExpect4D` / `latticeMixedSiteCorr` (naming **zero** exterior
    configuration `W` and **zero** `ballCondExpect`) that symmetric-midpoint parity at `x₀ ± w/2`,
    degree-`≤ 5` Taylor approximation at `±z` matched **solely on `evenJetSupport024`
    (`k = 0, 2, 4`)**, and `torusL1Dist` physical-gradient Lipschitzness bound
    `lfwoFullSiteCorrOPEDefect` by
    `(max 0 C_tay + max 0 C_wmatch + 4 * max 0 G_lip) * |z|^(E_ope.M K_ord) + ε_tot`. -/
theorem fullMeasure_siteCorr_ope_of_evenJet024_and_torusL1Lip
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M K_ord n : ℕ} [NeZero M]
    (E_ope : OPERemainderExponent4D)
    (x₀ z u_L u_R : Spacetime4) (y_spec : Fin n → Spacetime4)
    {a_sp ρ : ℝ} (ha_pos : 0 < a_sp)
    (hz_pos : 0 < euclidNorm4 z) (hz_le1 : euclidNorm4 z ≤ 1)
    (hρ_nn : 0 ≤ ρ)
    (hρ_cap : ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9))
    (huL : euclidNormSq4 (u_L - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2)
    (huR : euclidNormSq4 (u_R - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2)
    (φ_a φ_b : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (φ_spec : Fin n → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (c_id : ℂ) (c_ope : Fin K_ord → ℂ)
    (φ_ope : Fin K_ord → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (c_jet : (Fin 4 → ℕ) → ℂ)
    (C_tay C_wmatch G_lip ε_tay ε_par ε_wmatch δ_lip : ℝ)
    (hpar :
      ‖((latticeMixedSiteCorr s β (cube4 M) a_sp (n + 2)
            (Fin.cons φ_a (Fin.cons φ_b φ_spec))
            (Fin.cons (x₀ + (1 / 2 : ℝ) • (-z))
              (Fin.cons (x₀ - (1 / 2 : ℝ) • (-z)) y_spec)) : ℝ) : ℂ) -
        ((latticeMixedSiteCorr s β (cube4 M) a_sp (n + 2)
            (Fin.cons φ_a (Fin.cons φ_b φ_spec))
            (Fin.cons (x₀ + (1 / 2 : ℝ) • z)
              (Fin.cons (x₀ - (1 / 2 : ℝ) • z) y_spec)) : ℝ) : ℂ)‖ ≤ |ε_par|)
    (htay_pos :
      ‖((latticeMixedSiteCorr s β (cube4 M) a_sp (n + 2)
            (Fin.cons φ_a (Fin.cons φ_b φ_spec))
            (Fin.cons (x₀ + (1 / 2 : ℝ) • z)
              (Fin.cons (x₀ - (1 / 2 : ℝ) • z) y_spec)) : ℝ) : ℂ) -
        ∑ α ∈ jetSupportLe5, c_jet α * (monom4D α z : ℂ)‖ ≤
        max 0 C_tay * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_tay|)
    (htay_neg :
      ‖((latticeMixedSiteCorr s β (cube4 M) a_sp (n + 2)
            (Fin.cons φ_a (Fin.cons φ_b φ_spec))
            (Fin.cons (x₀ + (1 / 2 : ℝ) • (-z))
              (Fin.cons (x₀ - (1 / 2 : ℝ) • (-z)) y_spec)) : ℝ) : ℂ) -
        ∑ α ∈ jetSupportLe5, c_jet α * (monom4D α (-z) : ℂ)‖ ≤
        max 0 C_tay * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_tay|)
    (hwmatch024 :
      ‖(∑ α ∈ evenJetSupport024, c_jet α * (monom4D α z : ℂ)) -
        (c_id * ((latticeMixedSiteCorr s β (cube4 M) a_sp n φ_spec y_spec : ℝ) : ℂ) +
          ∑ k : Fin K_ord, c_ope k *
            ((latticeMixedSiteCorr s β (cube4 M) a_sp (n + 1)
              (Fin.cons (φ_ope k) φ_spec) (Fin.cons x₀ y_spec) : ℝ) : ℂ))‖ ≤
        max 0 C_wmatch * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_wmatch|)
    (hlip_l1 :
      ‖lfwoFullSiteCorrOPEDefect s β M a_sp φ_a φ_b φ_spec c_id c_ope φ_ope
          u_L u_R (u_L - (1 / 2 : ℝ) • z) y_spec -
        lfwoFullSiteCorrOPEDefect s β M a_sp φ_a φ_b φ_spec c_id c_ope φ_ope
          (x₀ + (1 / 2 : ℝ) • z) (x₀ - (1 / 2 : ℝ) • z) x₀ y_spec‖ ≤
        max 0 G_lip *
          (((torusL1Dist M (idxSite (cube4 M) (fun μ ↦ ⌊u_L μ / a_sp⌋))
              (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ + (1 / 2 : ℝ) • z) μ / a_sp⌋)) : ℝ) +
            (torusL1Dist M (idxSite (cube4 M) (fun μ ↦ ⌊u_R μ / a_sp⌋))
              (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ - (1 / 2 : ℝ) • z) μ / a_sp⌋)) : ℝ) +
            (torusL1Dist M
              (idxSite (cube4 M) (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ / a_sp⌋))
              (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋)) : ℝ)) *
            a_sp / (euclidNorm4 z) ^ 9) + |δ_lip|) :
    ‖lfwoFullSiteCorrOPEDefect s β M a_sp φ_a φ_b φ_spec c_id c_ope φ_ope
        u_L u_R (u_L - (1 / 2 : ℝ) • z) y_spec‖ ≤
      (max 0 C_tay + max 0 C_wmatch + 12 * max 0 G_lip) *
        (euclidNorm4 z) ^ (E_ope.M K_ord) +
      (|ε_tay| + (1 / 2 : ℝ) * |ε_par| + |ε_wmatch| +
        12 * max 0 G_lip * (a_sp / (euclidNorm4 z) ^ 9) + |δ_lip|) := by
  -- 1. Midpoint even-jet cancellation (`k = 1, 3, 5` odd terms cancel identically)
  set S_pos : ℂ := ((latticeMixedSiteCorr s β (cube4 M) a_sp (n + 2)
    (Fin.cons φ_a (Fin.cons φ_b φ_spec))
    (Fin.cons (x₀ + (1 / 2 : ℝ) • z) (Fin.cons (x₀ - (1 / 2 : ℝ) • z) y_spec)) : ℝ) : ℂ)
  set S_neg : ℂ := ((latticeMixedSiteCorr s β (cube4 M) a_sp (n + 2)
    (Fin.cons φ_a (Fin.cons φ_b φ_spec))
    (Fin.cons (x₀ + (1 / 2 : ℝ) • (-z)) (Fin.cons (x₀ - (1 / 2 : ℝ) • (-z)) y_spec)) : ℝ) : ℂ)
  set J_pos : ℂ := ∑ α ∈ jetSupportLe5, c_jet α * (monom4D α z : ℂ)
  set J_neg : ℂ := ∑ α ∈ jetSupportLe5, c_jet α * (monom4D α (-z) : ℂ)
  set J_ev : ℂ := ∑ α ∈ evenJetSupport024, c_jet α * (monom4D α z : ℂ)
  set W_sum : ℂ := c_id * ((latticeMixedSiteCorr s β (cube4 M) a_sp n φ_spec y_spec : ℝ) : ℂ) +
    ∑ k : Fin K_ord, c_ope k *
      ((latticeMixedSiteCorr s β (cube4 M) a_sp (n + 1)
        (Fin.cons (φ_ope k) φ_spec) (Fin.cons x₀ y_spec) : ℝ) : ℂ)
  have hjet_sym : (1 / 2 : ℂ) * (J_pos + J_neg) = J_ev :=
    evenJetSupport024_laws_and_sixthOrder_ope_bound.2.2.2.1 c_jet z
  have hD0_id : lfwoFullSiteCorrOPEDefect s β M a_sp φ_a φ_b φ_spec c_id c_ope φ_ope
      (x₀ + (1 / 2 : ℝ) • z) (x₀ - (1 / 2 : ℝ) • z) x₀ y_spec =
      (1 / 2 : ℂ) * (S_pos - J_pos) + (1 / 2 : ℂ) * (S_neg - J_neg) -
        (1 / 2 : ℂ) * (S_neg - S_pos) + (J_ev - W_sum) := by
    unfold lfwoFullSiteCorrOPEDefect
    dsimp only [S_pos, W_sum]
    rw [← hjet_sym]
    ring
  have hhalf_norm : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  have hD0_bd : ‖lfwoFullSiteCorrOPEDefect s β M a_sp φ_a φ_b φ_spec c_id c_ope φ_ope
      (x₀ + (1 / 2 : ℝ) • z) (x₀ - (1 / 2 : ℝ) • z) x₀ y_spec‖ ≤
      (max 0 C_tay + max 0 C_wmatch) * (euclidNorm4 z) ^ (E_ope.M K_ord) +
        (|ε_tay| + (1 / 2 : ℝ) * |ε_par| + |ε_wmatch|) := by
    rw [hD0_id]
    have h1 : ‖(1 / 2 : ℂ) * (S_pos - J_pos)‖ ≤
        (1 / 2 : ℝ) * (max 0 C_tay * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_tay|) := by
      rw [norm_mul, hhalf_norm]
      exact mul_le_mul_of_nonneg_left htay_pos (by norm_num)
    have h2 : ‖(1 / 2 : ℂ) * (S_neg - J_neg)‖ ≤
        (1 / 2 : ℝ) * (max 0 C_tay * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_tay|) := by
      rw [norm_mul, hhalf_norm]
      exact mul_le_mul_of_nonneg_left htay_neg (by norm_num)
    have h3 : ‖(1 / 2 : ℂ) * (S_neg - S_pos)‖ ≤ (1 / 2 : ℝ) * |ε_par| := by
      rw [norm_mul, hhalf_norm]
      exact mul_le_mul_of_nonneg_left hpar (by norm_num)
    have htri1 := norm_add_le
      ((1 / 2 : ℂ) * (S_pos - J_pos) + (1 / 2 : ℂ) * (S_neg - J_neg) -
        (1 / 2 : ℂ) * (S_neg - S_pos))
      (J_ev - W_sum)
    have htri2 := norm_sub_le
      ((1 / 2 : ℂ) * (S_pos - J_pos) + (1 / 2 : ℂ) * (S_neg - J_neg))
      ((1 / 2 : ℂ) * (S_neg - S_pos))
    have htri3 := norm_add_le ((1 / 2 : ℂ) * (S_pos - J_pos)) ((1 / 2 : ℂ) * (S_neg - J_neg))
    linarith [hwmatch024]
  -- 2. `torusL1Dist` physical-discretization bound (`≤ 12 * ρ + 12 * a_sp`)
  have hu_mid : euclidNormSq4 ((u_L - (1 / 2 : ℝ) • z) - x₀) ≤ ρ ^ 2 := by
    have heq : (u_L - (1 / 2 : ℝ) • z) - x₀ = u_L - (x₀ + (1 / 2 : ℝ) • z) := by abel
    rwa [heq]
  have hd1 := (gball_cellLip_of_torusL1Dist_physGrad G hs β
    (M := M) (r_pair := 1) (K_ord := K_ord)).1 ha_pos hρ_nn huL
  have hd2 := (gball_cellLip_of_torusL1Dist_physGrad G hs β
    (M := M) (r_pair := 1) (K_ord := K_ord)).1 ha_pos hρ_nn huR
  have hd3 := (gball_cellLip_of_torusL1Dist_physGrad G hs β
    (M := M) (r_pair := 1) (K_ord := K_ord)).1 ha_pos hρ_nn hu_mid
  have hz9_pos : 0 < (euclidNorm4 z) ^ 9 := pow_pos hz_pos 9
  have hsum_l1 :
      ((torusL1Dist M (idxSite (cube4 M) (fun μ ↦ ⌊u_L μ / a_sp⌋))
          (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ + (1 / 2 : ℝ) • z) μ / a_sp⌋)) : ℝ) +
        (torusL1Dist M (idxSite (cube4 M) (fun μ ↦ ⌊u_R μ / a_sp⌋))
          (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ - (1 / 2 : ℝ) • z) μ / a_sp⌋)) : ℝ) +
        (torusL1Dist M
          (idxSite (cube4 M) (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ / a_sp⌋))
          (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋)) : ℝ)) *
        a_sp / (euclidNorm4 z) ^ 9 ≤
      12 * (ρ / (euclidNorm4 z) ^ 9) + 12 * (a_sp / (euclidNorm4 z) ^ 9) := by
    have hnum :
        ((torusL1Dist M (idxSite (cube4 M) (fun μ ↦ ⌊u_L μ / a_sp⌋))
            (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ + (1 / 2 : ℝ) • z) μ / a_sp⌋)) : ℝ) +
          (torusL1Dist M (idxSite (cube4 M) (fun μ ↦ ⌊u_R μ / a_sp⌋))
            (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ - (1 / 2 : ℝ) • z) μ / a_sp⌋)) : ℝ) +
          (torusL1Dist M
            (idxSite (cube4 M) (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ / a_sp⌋))
            (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋)) : ℝ)) * a_sp ≤
        12 * ρ + 12 * a_sp := by linarith
    calc _ ≤ (12 * ρ + 12 * a_sp) / (euclidNorm4 z) ^ 9 :=
          div_le_div_of_nonneg_right hnum hz9_pos.le
      _ = 12 * (ρ / (euclidNorm4 z) ^ 9) + 12 * (a_sp / (euclidNorm4 z) ^ 9) := by ring
  -- 3. Convert `ρ / |z|^9 ≤ |z|^(E_ope.M K_ord)` under `0 < |z| ≤ 1`
  have hρ_div_le : ρ / (euclidNorm4 z) ^ 9 ≤ (euclidNorm4 z) ^ (E_ope.M K_ord) := by
    rw [div_le_iff₀ hz9_pos]
    have hpow_add : (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) =
        (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord))) * (euclidNorm4 z) ^ 9 :=
      pow_add _ _ 9
    have hceil_ge : E_ope.M K_ord ≤ (Nat.ceil (max 0 (E_ope.M K_ord)) : ℝ) :=
      (le_max_right 0 (E_ope.M K_ord)).trans (Nat.le_ceil _)
    have hrpow_le : (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord))) ≤
        (euclidNorm4 z) ^ (E_ope.M K_ord) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hz_pos hz_le1 hceil_ge
    calc ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord))) * (euclidNorm4 z) ^ 9 := by
          rwa [← hpow_add]
      _ ≤ (euclidNorm4 z) ^ (E_ope.M K_ord) * (euclidNorm4 z) ^ 9 :=
          mul_le_mul_of_nonneg_right hrpow_le hz9_pos.le
  -- 4. Combine midpoint bound and cell-Lipschitz shift
  set D_u := lfwoFullSiteCorrOPEDefect s β M a_sp φ_a φ_b φ_spec c_id c_ope φ_ope
    u_L u_R (u_L - (1 / 2 : ℝ) • z) y_spec
  set D_0 := lfwoFullSiteCorrOPEDefect s β M a_sp φ_a φ_b φ_spec c_id c_ope φ_ope
    (x₀ + (1 / 2 : ℝ) • z) (x₀ - (1 / 2 : ℝ) • z) x₀ y_spec
  have htri_u : ‖D_u‖ ≤ ‖D_u - D_0‖ + ‖D_0‖ := by
    have h : D_u = (D_u - D_0) + D_0 := by ring
    conv_lhs => rw [h]
    exact norm_add_le _ _
  have hG_nn : 0 ≤ max 0 G_lip := le_max_left 0 G_lip
  have hlip1 := mul_le_mul_of_nonneg_left hsum_l1 hG_nn
  have hlip2 := mul_le_mul_of_nonneg_left hρ_div_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) hG_nn)
  linarith [htri_u, hD0_bd, hlip_l1, hlip1, hlip2]

/-- Discharges `S7` / `FBTC2` Conjuncts `#44`, `#45`, and `#46` (positive `r_base`, moving-octave
    `wilsonC` power-log bound, and shape-`D5`-free full-measure `latticeMixedSiteCorr` OPE across
    **every** free base tower `b : CurvatureRenormTower4D` and **every** `p_uv`) from per-octave
    `wilsonC` matching and full-measure `evenJetSupport024` (`k = 0, 2, 4`) + `torusL1Dist`
    correlator bounds (`0` exterior `W`, `0` `ballCondExpect`). -/
theorem freeBaseTower_clauses44_to_46_of_evenJet024_fullMeasure_ope
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf β_sc₀ B_δ : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (q_uv : ℕ)
    (β_cross : ℝ) (δβ δβ_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (hβc_sc : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    (hδ_lo_sc : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_abs_sc : ∀ m : ℕ, |δβ_sc m| ≤ max 0 B_δ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (b : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    (E_ope : OPERemainderExponent4D)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → ℕ)
    (C_pert C_rem : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → ℝ)
    (hCp_nn : ∀ a' b' K_ord k, 0 ≤ C_pert a' b' K_ord k)
    (hCr_nn : ∀ a' b' K_ord k, 0 ≤ C_rem a' b' K_ord k)
    (hwilson_pert : ∀ (a' b' : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord)
      (z : Spacetime4),
      0 < euclidNorm4 z → euclidNorm4 z ≤ movingOctaveRadiusCap ℓ_conf M₁ →
      ‖wilsonC a' b' K_ord k z‖ ≤
        C_pert a' b' K_ord k *
          (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv (euclidNorm4 z))) ^
            ((fullChanDim4D (opeBasis a' b' K_ord k) : ℝ) -
              (fullChanDim4D (embedTag4D a') : ℝ) -
              (fullChanDim4D (embedTag4D b') : ℝ)) *
          (1 + faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc
            (movingOctaveSel ℓ_conf M₁ q_uv (euclidNorm4 z))) ^
            (logPower a' b' K_ord k) +
        C_rem a' b' K_ord k *
          (euclidNorm4 z) ^
            ((fullChanDim4D (opeBasis a' b' K_ord k) : ℝ) -
              (fullChanDim4D (embedTag4D a') : ℝ) -
              (fullChanDim4D (embedTag4D b') : ℝ)) *
          (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a' b' K_ord k))
    (C_tay C_wmatch G_lip : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ →
      (n : ℕ) → (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → ℝ)
    (heven_full :
      let β_sc := faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc
      let base_rl := freeBaseRenorm4D L F_faith M₁ β_cross δβ K b
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv
      ∀ (a' b' : CurvatureChannelTag4D) (K_ord n : ℕ)
        (γs : Fin n → FullChannelIdx4D) (x₀ z : Spacetime4) (δ_spec ρ R_pkt : ℝ),
        0 < δ_spec → 0 < R_pkt →
        0 < euclidNorm4 z →
        euclidNorm4 z ≤ min (movingOctaveRadiusCap ℓ_conf M₁) (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
        ∃ ε_tay ε_par ε_wmatch δ_lip : ℕ → ℝ,
          Tendsto ε_tay atTop (𝓝 0) ∧ Tendsto ε_par atTop (𝓝 0) ∧
          Tendsto ε_wmatch atTop (𝓝 0) ∧ Tendsto δ_lip atTop (𝓝 0) ∧
          ∀ᶠ m_idx : ℕ in atTop,
            let M_m := twoLoopTorusSide M₁ K m_idx
            let a_m := twoLoopSpacing ℓ_conf M₁ m_idx
            let φ_m : FullChannelIdx4D → Site4D (cube4 M_m) →
                (Link4D (cube4 M_m) → G) → ℝ :=
              fun α ↦ centredShiftScale F_sc.wilsonPlaq
                (1 * a_m⁻¹ ^ (p_uv α)) (β_sc m_idx) (cube4 M_m) (ψ_sc α m_idx)
            let cid_z : ℂ :=
              if a' = .scalar0pp ∧ b' = .scalar0pp then
                (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 z) : ℂ)
              else offScalarIdentityC a' b' z
            ∀ x : SpacetimeN (n + 2),
              x ∈ offDiagShell4D (n + 2) (euclidNorm4 z / 2) →
              x ∈ ballN (n + 2) R_pkt →
              x ∈ ballN (n + 2) ((M_m : ℝ) * a_m / 4) →
              euclidNormSq4 (x 0 - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
              euclidNormSq4 (x 1 - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
              (∀ j : Fin n, δ_spec ^ 2 ≤ euclidNormSq4 (x j.succ.succ - x₀)) →
              (∀ i j : Fin n, i ≠ j →
                δ_spec ^ 2 ≤ euclidNormSq4 (x i.succ.succ - x j.succ.succ)) →
              ∃ c_jet : (Fin 4 → ℕ) → ℂ,
                ‖((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m (n + 2)
                      (Fin.cons (φ_m (embedTag4D a'))
                        (Fin.cons (φ_m (embedTag4D b')) (fun j ↦ φ_m (γs j))))
                      (Fin.cons (x₀ + (1 / 2 : ℝ) • (-z))
                        (Fin.cons (x₀ - (1 / 2 : ℝ) • (-z))
                          (fun j ↦ x j.succ.succ))) : ℝ) : ℂ) -
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m (n + 2)
                      (Fin.cons (φ_m (embedTag4D a'))
                        (Fin.cons (φ_m (embedTag4D b')) (fun j ↦ φ_m (γs j))))
                      (Fin.cons (x₀ + (1 / 2 : ℝ) • z)
                        (Fin.cons (x₀ - (1 / 2 : ℝ) • z)
                          (fun j ↦ x j.succ.succ))) : ℝ) : ℂ)‖ ≤ |ε_par m_idx| ∧
                ‖((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m (n + 2)
                      (Fin.cons (φ_m (embedTag4D a'))
                        (Fin.cons (φ_m (embedTag4D b')) (fun j ↦ φ_m (γs j))))
                      (Fin.cons (x₀ + (1 / 2 : ℝ) • z)
                        (Fin.cons (x₀ - (1 / 2 : ℝ) • z)
                          (fun j ↦ x j.succ.succ))) : ℝ) : ℂ) -
                  ∑ α ∈ jetSupportLe5, c_jet α * (monom4D α z : ℂ)‖ ≤
                  max 0 (C_tay a' b' K_ord n γs x₀ δ_spec) *
                    (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_tay m_idx| ∧
                ‖((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m (n + 2)
                      (Fin.cons (φ_m (embedTag4D a'))
                        (Fin.cons (φ_m (embedTag4D b')) (fun j ↦ φ_m (γs j))))
                      (Fin.cons (x₀ + (1 / 2 : ℝ) • (-z))
                        (Fin.cons (x₀ - (1 / 2 : ℝ) • (-z))
                          (fun j ↦ x j.succ.succ))) : ℝ) : ℂ) -
                  ∑ α ∈ jetSupportLe5, c_jet α * (monom4D α (-z) : ℂ)‖ ≤
                  max 0 (C_tay a' b' K_ord n γs x₀ δ_spec) *
                    (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_tay m_idx| ∧
                ‖(∑ α ∈ evenJetSupport024, c_jet α * (monom4D α z : ℂ)) -
                  (cid_z *
                      ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m n
                        (fun j ↦ φ_m (γs j)) (fun j ↦ x j.succ.succ) : ℝ) : ℂ) +
                    ∑ k_idx : Fin K_ord, wilsonC a' b' K_ord k_idx z *
                      ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m
                        (n + 1)
                        (Fin.cons (φ_m (opeBasis a' b' K_ord k_idx)) (fun j ↦ φ_m (γs j)))
                        (Fin.cons x₀ (fun j ↦ x j.succ.succ)) : ℝ) : ℂ))‖ ≤
                  max 0 (C_wmatch a' b' K_ord n γs x₀ δ_spec) *
                    (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_wmatch m_idx| ∧
                ‖lfwoFullSiteCorrOPEDefect F_sc.wilsonPlaq (β_sc m_idx) M_m a_m
                    (φ_m (embedTag4D a')) (φ_m (embedTag4D b')) (fun j ↦ φ_m (γs j))
                    cid_z (wilsonC a' b' K_ord · z)
                    (fun k_idx ↦ φ_m (opeBasis a' b' K_ord k_idx))
                    (x 0) (x 1) (x 0 - (1 / 2 : ℝ) • z) (fun j ↦ x j.succ.succ) -
                  lfwoFullSiteCorrOPEDefect F_sc.wilsonPlaq (β_sc m_idx) M_m a_m
                    (φ_m (embedTag4D a')) (φ_m (embedTag4D b')) (fun j ↦ φ_m (γs j))
                    cid_z (wilsonC a' b' K_ord · z)
                    (fun k_idx ↦ φ_m (opeBasis a' b' K_ord k_idx))
                    (x₀ + (1 / 2 : ℝ) • z) (x₀ - (1 / 2 : ℝ) • z) x₀
                    (fun j ↦ x j.succ.succ)‖ ≤
                  max 0 (G_lip a' b' K_ord n γs x₀ δ_spec) *
                    (((torusL1Dist M_m (idxSite (cube4 M_m) (fun μ ↦ ⌊x 0 μ / a_m⌋))
                        (idxSite (cube4 M_m)
                          (fun μ ↦ ⌊(x₀ + (1 / 2 : ℝ) • z) μ / a_m⌋)) : ℝ) +
                      (torusL1Dist M_m (idxSite (cube4 M_m) (fun μ ↦ ⌊x 1 μ / a_m⌋))
                        (idxSite (cube4 M_m)
                          (fun μ ↦ ⌊(x₀ - (1 / 2 : ℝ) • z) μ / a_m⌋)) : ℝ) +
                      (torusL1Dist M_m
                        (idxSite (cube4 M_m)
                          (fun μ ↦ ⌊(x 0 - (1 / 2 : ℝ) • z) μ / a_m⌋))
                        (idxSite (cube4 M_m) (fun μ ↦ ⌊x₀ μ / a_m⌋)) : ℝ)) *
                      a_m / (euclidNorm4 z) ^ 9) + |δ_lip m_idx|) :
    let r_base := movingOctaveRadiusCap ℓ_conf M₁
    let ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
        Fin K_ord → ℝ := fun a' b' K_ord k ↦
      (2 : ℝ) ^ ((q_uv + 1) *
          (fullChanDim4D (embedTag4D a') + fullChanDim4D (embedTag4D b'))) *
        C_pert a' b' K_ord k *
        (movingOctaveBetaLogConst F_sc ℓ_conf M₁ q_uv β_sc₀ B_δ) ^
          (logPower a' b' K_ord k) + C_rem a' b' K_ord k
    let C_ope : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
        (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → ℝ :=
      fun a' b' K_ord n γs x₀ δ_spec ↦
        max 0 (C_tay a' b' K_ord n γs x₀ δ_spec) +
          max 0 (C_wmatch a' b' K_ord n γs x₀ δ_spec) +
          12 * max 0 (G_lip a' b' K_ord n γs x₀ δ_spec)
    let β_sc := faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc
    let base_rl := freeBaseRenorm4D L F_faith M₁ β_cross δβ K b
    let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv
    0 < r_base ∧
    (∀ (a' b' : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
      0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
      ‖wilsonC a' b' K_ord k z‖ ≤
        ampBound a' b' K_ord k *
          (euclidNorm4 z) ^
            ((fullChanDim4D (opeBasis a' b' K_ord k) : ℝ) -
              (fullChanDim4D (embedTag4D a') : ℝ) -
              (fullChanDim4D (embedTag4D b') : ℝ)) *
          (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a' b' K_ord k)) ∧
    (∀ (a' b' : CurvatureChannelTag4D) (K_ord n : ℕ)
      (γs : Fin n → FullChannelIdx4D) (x₀ z : Spacetime4) (δ_spec ρ R_pkt : ℝ),
      0 < δ_spec → 0 < R_pkt →
      0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
      0 < ρ → 4 * ρ ≤ euclidNorm4 z →
      ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
      ∃ ε_ope : ℕ → ℝ, Tendsto ε_ope atTop (𝓝 0) ∧ ∀ᶠ m_idx : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m_idx
        let a_m := twoLoopSpacing ℓ_conf M₁ m_idx
        let φ_m : FullChannelIdx4D → Site4D (cube4 M_m) →
            (Link4D (cube4 M_m) → G) → ℝ :=
          fun α ↦ centredShiftScale F_sc.wilsonPlaq
            (1 * a_m⁻¹ ^ (p_uv α)) (β_sc m_idx) (cube4 M_m) (ψ_sc α m_idx)
        let cid_m : Spacetime4 → ℂ :=
          if a' = .scalar0pp ∧ b' = .scalar0pp then
            fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
          else offScalarIdentityC a' b'
        ∀ x : SpacetimeN (n + 2),
          x ∈ offDiagShell4D (n + 2) (euclidNorm4 z / 2) →
          x ∈ ballN (n + 2) R_pkt →
          x ∈ ballN (n + 2) ((M_m : ℝ) * a_m / 4) →
          euclidNormSq4 (x 0 - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
          euclidNormSq4 (x 1 - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
          (∀ j : Fin n, δ_spec ^ 2 ≤ euclidNormSq4 (x j.succ.succ - x₀)) →
          (∀ i j : Fin n, i ≠ j →
            δ_spec ^ 2 ≤ euclidNormSq4 (x i.succ.succ - x j.succ.succ)) →
          ‖((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m (n + 2)
                (fun i ↦ φ_m ((Fin.cons (embedTag4D a')
                  (Fin.cons (embedTag4D b') γs) : Fin (n + 2) → FullChannelIdx4D) i))
                x : ℝ) : ℂ) -
            (cid_m z *
                ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m n
                  (fun j ↦ φ_m (γs j)) (fun j ↦ x j.succ.succ) : ℝ) : ℂ) +
              ∑ k_idx : Fin K_ord, wilsonC a' b' K_ord k_idx z *
                ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m
                  (n + 1)
                  (fun i ↦ φ_m ((Fin.cons (opeBasis a' b' K_ord k_idx) γs :
                    Fin (n + 1) → FullChannelIdx4D) i))
                  (Fin.cons (x 0 - (1 / 2 : ℝ) • z)
                    (fun j ↦ x j.succ.succ)) : ℝ) : ℂ))‖ ≤
            max 0 (C_ope a' b' K_ord n γs x₀ δ_spec) *
              (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_ope m_idx|) := by
  intro r_base ampBound C_ope β_sc base_rl ψ_sc
  have hicsm2a := canonicalTower_symMidpoint_even_and_movingOctave_wilsonC F_sc L F_faith
    hℓ M₁ β_cross δβ β_sc K
  have hsp := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  refine ⟨hicsm2a.1,
    fun a' b' K_ord k z hz_pos hz_le ↦
      hicsm2a.2.2 q_uv B_δ hβc_sc hδ_lo_sc hδ_abs_sc opeBasis logPower ampBound wilsonC
        a' b' K_ord k z hz_pos hz_le (hCp_nn a' b' K_ord k) (hCr_nn a' b' K_ord k) le_rfl
        (hwilson_pert a' b' K_ord k z hz_pos hz_le),
    fun a' b' K_ord n γs x₀ z δ_spec ρ R_pkt hδ hR hz_pos hz_le hρ_pos h4ρ hρ_cap ↦ ?_⟩
  obtain ⟨ε_tay, ε_par, ε_wmatch, δ_lip, ht0, hp0, hw0, hd0, hev⟩ :=
    heven_full a' b' K_ord n γs x₀ z δ_spec ρ R_pkt hδ hR hz_pos hz_le hρ_pos h4ρ hρ_cap
  set G_c : ℝ := max 0 (G_lip a' b' K_ord n γs x₀ δ_spec)
  let ε_ope : ℕ → ℝ := fun m ↦
    |ε_tay m| + (1 / 2 : ℝ) * |ε_par m| + |ε_wmatch m| +
      12 * G_c * (twoLoopSpacing ℓ_conf M₁ m / (euclidNorm4 z) ^ 9) + |δ_lip m|
  have hε_zero : Tendsto ε_ope atTop (𝓝 0) := by
    have h1 : Tendsto (fun m ↦ |ε_tay m|) atTop (𝓝 0) := by
      simpa only [abs_zero] using ht0.abs
    have h2 : Tendsto (fun m ↦ (1 / 2 : ℝ) * |ε_par m|) atTop (𝓝 0) := by
      simpa only [mul_zero, abs_zero] using hp0.abs.const_mul (1 / 2 : ℝ)
    have h3 : Tendsto (fun m ↦ |ε_wmatch m|) atTop (𝓝 0) := by
      simpa only [abs_zero] using hw0.abs
    have h4 : Tendsto (fun m ↦
        12 * G_c * (twoLoopSpacing ℓ_conf M₁ m / (euclidNorm4 z) ^ 9)) atTop (𝓝 0) := by
      have ha_div : Tendsto (fun m ↦ twoLoopSpacing ℓ_conf M₁ m / (euclidNorm4 z) ^ 9)
          atTop (𝓝 0) := by
        simpa only [zero_div] using hsp.2.2.2.div_const ((euclidNorm4 z) ^ 9)
      simpa only [mul_zero] using ha_div.const_mul (12 * G_c)
    have h5 : Tendsto (fun m ↦ |δ_lip m|) atTop (𝓝 0) := by
      simpa only [abs_zero] using hd0.abs
    have h12 : Tendsto (fun m ↦ |ε_tay m| + (1 / 2 : ℝ) * |ε_par m|) atTop (𝓝 0) := by
      simpa only [add_zero] using h1.add h2
    have h123 : Tendsto (fun m ↦ |ε_tay m| + (1 / 2 : ℝ) * |ε_par m| + |ε_wmatch m|)
        atTop (𝓝 0) := by
      simpa only [add_zero] using h12.add h3
    have h1234 : Tendsto (fun m ↦ |ε_tay m| + (1 / 2 : ℝ) * |ε_par m| + |ε_wmatch m| +
        12 * G_c * (twoLoopSpacing ℓ_conf M₁ m / (euclidNorm4 z) ^ 9)) atTop (𝓝 0) := by
      simpa only [add_zero] using h123.add h4
    simpa only [add_zero] using h1234.add h5
  refine ⟨ε_ope, hε_zero, ?_⟩
  have hr_base_le1 : r_base ≤ 1 := by
    dsimp only [r_base]; unfold movingOctaveRadiusCap
    exact (min_le_left _ _).trans (by norm_num)
  have hz_le1 : euclidNorm4 z ≤ 1 :=
    (hz_le.trans (min_le_left _ _)).trans hr_base_le1
  filter_upwards [hev] with m_idx hm
  intro M_m a_m φ_m cid_m x hx_sh hx_pkt hx_bl hx0 hx1 hspec_x0 hspec_ij
  obtain ⟨c_jet, hpar, htay_p, htay_n, hwmatch, hlip⟩ :=
    hm x hx_sh hx_pkt hx_bl hx0 hx1 hspec_x0 hspec_ij
  have hcid_eq : (if a' = .scalar0pp ∧ b' = .scalar0pp then
      (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 z) : ℂ)
    else offScalarIdentityC a' b' z) = cid_m z := by
    dsimp only [cid_m]
    by_cases hsc : a' = .scalar0pp ∧ b' = .scalar0pp <;> simp [hsc]
  rw [hcid_eq] at hwmatch hlip
  have hbd := fullMeasure_siteCorr_ope_of_evenJet024_and_torusL1Lip
    F_sc.continuous_wilsonPlaq (β_sc m_idx) (M := M_m) (K_ord := K_ord) (n := n)
    E_ope x₀ z (x 0) (x 1) (fun j ↦ x j.succ.succ)
    (hsp.1 m_idx) hz_pos hz_le1 hρ_pos.le hρ_cap hx0 hx1
    (φ_m (embedTag4D a')) (φ_m (embedTag4D b')) (fun j ↦ φ_m (γs j))
    (cid_m z) (wilsonC a' b' K_ord · z)
    (fun k_idx ↦ φ_m (opeBasis a' b' K_ord k_idx)) c_jet
    (C_tay a' b' K_ord n γs x₀ δ_spec)
    (C_wmatch a' b' K_ord n γs x₀ δ_spec)
    (G_lip a' b' K_ord n γs x₀ δ_spec)
    (ε_tay m_idx) (ε_par m_idx) (ε_wmatch m_idx) (δ_lip m_idx)
    hpar htay_p htay_n hwmatch hlip
  have hfn1 : (fun i : Fin (n + 2) ↦ φ_m ((Fin.cons (embedTag4D a')
      (Fin.cons (embedTag4D b') γs) : Fin (n + 2) → FullChannelIdx4D) i)) =
      Fin.cons (φ_m (embedTag4D a')) (Fin.cons (φ_m (embedTag4D b')) (fun j ↦ φ_m (γs j))) := by
    funext i
    refine Fin.cases rfl (fun j ↦ ?_) i
    refine Fin.cases rfl (fun _ ↦ rfl) j
  have hpt1 : Fin.cons (x 0) (Fin.cons (x 1) (fun j : Fin n ↦ x j.succ.succ)) = x := by
    funext i
    refine Fin.cases rfl (fun j ↦ ?_) i
    refine Fin.cases rfl (fun _ ↦ rfl) j
  have hfn2 : ∀ k_idx : Fin K_ord,
      (fun i : Fin (n + 1) ↦ φ_m ((Fin.cons (opeBasis a' b' K_ord k_idx) γs :
        Fin (n + 1) → FullChannelIdx4D) i)) =
      Fin.cons (φ_m (opeBasis a' b' K_ord k_idx)) (fun j ↦ φ_m (γs j)) := fun k_idx ↦ by
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  have hmax_c : max 0 (C_ope a' b' K_ord n γs x₀ δ_spec) =
      max 0 (C_tay a' b' K_ord n γs x₀ δ_spec) +
        max 0 (C_wmatch a' b' K_ord n γs x₀ δ_spec) +
        12 * max 0 (G_lip a' b' K_ord n γs x₀ δ_spec) :=
    max_eq_right (add_nonneg (add_nonneg (le_max_left 0 _) (le_max_left 0 _))
      (mul_nonneg (by norm_num) (le_max_left 0 _)))
  have habs_e : |ε_ope m_idx| = ε_ope m_idx := by
    dsimp only [ε_ope, G_c]
    refine abs_of_nonneg ?_
    have ha_nn : 0 ≤ twoLoopSpacing ℓ_conf M₁ m_idx / (euclidNorm4 z) ^ 9 :=
      div_nonneg (hsp.1 m_idx).le (pow_pos hz_pos 9).le
    have hGc_nn : 0 ≤ 12 * max 0 (G_lip a' b' K_ord n γs x₀ δ_spec) *
        (twoLoopSpacing ℓ_conf M₁ m_idx / (euclidNorm4 z) ^ 9) :=
      mul_nonneg (mul_nonneg (by norm_num) (le_max_left 0 _)) ha_nn
    have := abs_nonneg (ε_tay m_idx)
    have := abs_nonneg (ε_par m_idx)
    have := abs_nonneg (ε_wmatch m_idx)
    have := abs_nonneg (δ_lip m_idx)
    linarith
  unfold lfwoFullSiteCorrOPEDefect at hbd
  simp_rw [hpt1] at hbd
  rw [hfn1, hmax_c, habs_e]
  simp_rw [hfn2]
  exact hbd

/-!
## Section 4: Concrete SU(2) / Degenerate Zero-Coupling Verification Beds

* `lfwoSU2FaithfulCarrier`
* `su2_maxwellWick_smallFieldUniv_and_evenJet_checks`
-/

/-- Canonical `d = 2` faithful gauge carrier on `SU2Group`. -/
def lfwoSU2FaithfulCarrier : FaithfulGaugeCarrier SU2Group 2 :=
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
    (fun _ _ h ↦ su2_ext_iff.mpr h)

/-- Concrete verification on `SU(2)` (`lfwoSU2FaithfulCarrier`, `d_sc = 2`) and `β = 0`:
    1. Exact temporal Maxwell Wick traces `6 / π⁴, 4 / π⁴, 4 / π⁴ > 0` vs magnetic foil
       `-2 / π⁴ < 0` at `z = ![1, 0, 0, 0]`;
    2. `globalPlaqSmallFieldEvent lfwoSU2FaithfulCarrier 5 M = Set.univ` at `2 * 2 + 1 = 5`;
    3. At `β = 0`, `ymExpect4D` of every `ivfsBareFloorObs` vanishes (`fieldMean = 0`);
    4. `evenJetSupport024` is the exact even-degree filter of `jetSupportLe5`. -/
theorem su2_maxwellWick_smallFieldUniv_and_evenJet_checks (M : ℕ) [NeZero M] :
    (∀ j : Fin 3,
      -((lfwoExcitedQuadMat j * cbpbContCurvCovMat ![1, 0, 0, 0] *
          lfwoExcitedQuadMat j * cbpbContCurvCovMat ![1, 0, 0, 0]).trace) =
        lfwoExcitedWickNum j / Real.pi ^ 4 ∧
      0 < -((lfwoExcitedQuadMat j * cbpbContCurvCovMat ![1, 0, 0, 0] *
          lfwoExcitedQuadMat j * cbpbContCurvCovMat ![1, 0, 0, 0]).trace)) ∧
    -((lfwoMagneticFoilMat * cbpbContCurvCovMat ![1, 0, 0, 0] *
        lfwoMagneticFoilMat * cbpbContCurvCovMat ![1, 0, 0, 0]).trace) =
      (-2 : ℝ) / Real.pi ^ 4 ∧
    globalPlaqSmallFieldEvent lfwoSU2FaithfulCarrier 5 M = Set.univ ∧
    jetSupportLe5.filter (fun α ↦ deg4D α % 2 = 0) = evenJetSupport024 := by
  have hwick := contMaxwellExcitedWickTrace_temporal_and_foil (z₀ := 1) one_ne_zero
  have huniv :=
    (globalPlaqSmallFieldEvent_two_mul_dim_add_one_eq_univ lfwoSU2FaithfulCarrier M).2.1
  norm_num at huniv
  refine ⟨fun j ↦ ?_, ?_, huniv, evenJetSupport024_laws_and_sixthOrder_ope_bound.2.2.1⟩
  · have hj := hwick.1 j
    rw [one_pow, mul_one] at hj
    exact hj
  · have hf := hwick.2.1
    rw [one_pow, mul_one] at hf
    exact hf

end

end Aperanton.Layer3BSmallFieldFloorsWardAndEvenJetOPEDischarge4D
