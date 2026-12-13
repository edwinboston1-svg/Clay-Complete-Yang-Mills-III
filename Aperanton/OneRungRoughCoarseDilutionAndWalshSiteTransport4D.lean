/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
import Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D
import Aperanton.DyadicRadixFourStructuresPyramidWeldAndFixedEtaPocket4D
import Aperanton.FinishLineFromRungTermsOfThePyramid4D
import Aperanton.FinishLineFromEndpointBoundsAndOneColdBox4D
import Aperanton.GroundedYangMillsSimplyConnected4D
import Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D

/-!
# One-Rung Rough-Coarse Dilution, Walsh-Site Character Cancellation, and Pyramid Rung-Term Welds

## What this file proves

* Section 1 (`ORWS1`):
  `su2_minusOne_quarterAngle_fourSquares_deficit_lt_two`, `blockFineDeficitSum`,
  `coarseCollar1DeficitSum`, and `canonicalFineField_plaqTouchesBlock_deficitSum_le`.
  Establishes Task A5 Step 1's `SU(2)` central-plaquette quarter-angle four-square dilution bed
  (`4 - 2 * Real.sqrt 2 < 118 / 100 < 2`) and proves that for every compact connected simple Lie
  group and every coarse configuration `Vc` (with zero smallness premise), `canonicalFineField`
  concentrates coarse plaquette deficits onto at most `4` of the `16` fine squares per plane (`12`
  squares equal `1` with zero deficit), bounding the touching fine-plaquette deficit sum around any
  coarse cell `z₀` both by `4 * coarseCollar1DeficitSum L z₀ Vc` and by `72 * T_plaq` whenever
  1-collar coarse plaquettes have deficit at most `T_plaq`.
* Section 2 (`ORWS2`):
  `oneRung_roughCoarse_dilution` and `multiRung_roughCoarse_dilution_to_threshold`.
  Combines `blockStepDensity_le_of_two_fields` (`DRW1`), `stepSetCondExpect_indicator_le_of_ball`
  (`DRW4`), `plaquetteDeficit_le_of_linkwise`, `stapledPathDeficit_le_of_linkwise`, and
  `canonicalFineField_stapledPathDeficit_eq_zero` on `oneRungRefPickup` over `{z₀}` to prove
  one-rung rough-coarse dilution with factor `5 < 16` against `coarseCollar1DeficitSum` and factor
  `14 < 16` (`7 / 8 < 1` per cell) against per-plaquette 1-collar ceilings, plus finite-rung
  geometric descent below any positive small-field threshold `T_target` in `m₀` rungs independent
  of ladder height, coupling, and torus side.
* Section 3 (`ORWS3`):
  `walshBit`, `walshCoordNat`, `walshSite`, `blockSignChar`, `walshBit_signChar_sum_le_eight`,
  `abel_summation_walsh_invBeta_le`, `alignedZeroSite_signChar_sum_eq`, `twoLevelWalshBit`, and
  `twoLevelPairSignChar_sum_le`.
  Constructs the single-level Walsh site (`2^(μ + 1)`-periodic binary digits) and the two-level
  de Bruijn Walsh site (`16 * 8^μ`-periodic binary digits), proving uniform partial-sum ceilings
  (`≤ 8` across all `15` non-empty single-level sign characters and `≤ 8192` across all `255`
  non-empty two-level pair characters), the `16 * |α| / β (n - 1)` Abel-summation bound along
  monotone couplings, and the aligned-origin coherent-accumulation bed (`= n`).
* Section 4 (`ORWS4`):
  `anySite_multiRung_pyramid_origin_annulusCondCentred_mgf`, `WalshRungTermsUVWindowHyp`,
  `WalshRungTermsAlongReadSchedulesHyp`,
  `clayCompleteFourStructures_of_walshRungTerms_and_named_statements`, and
  `clayComplete4D_of_endpointBounds_oneColdBox_walshRungTerms_and_named_statements`.
  Transports pyramid rung-term exponential-moment bounds from any fine site `z_f` (in particular
  `walshSite M_c (r + 1)`) onto the origin `0` `softGoodExteriorEvent` `annulusCondCentred` MGF via
  `BCT3`, `Peristrophe.ymExpect4D_shiftConfig`, `ballCondExpect_shift_site`, and `AWM7`, and welds
  `WalshRungTermsAlongReadSchedulesHyp` into all four Clay-complete 4D finish-line structures.

## Domain of the theorems

Section 1's `SU(2)` bed holds on `SU2Group`; the remaining theorems of Sections 1 and 2 hold for
every compact connected simple Lie group across doubled four-dimensional periodic tori with zero
coarse smallness premise. Section 3 holds on `ℕ`, `Fin 4`, and `ℝ`. Section 4's general-site
pyramid transport holds for every compact second-countable topological group with continuous class
function, and its finish-line welds hold for simply connected compact connected simple Lie groups
with faithful carrier along `ColdReadSchedule`.
GRADE AT ENTRY (2026-12-09, the desk; root 1009; the text read has the digest
4005263635 142576). THE MODULE IS THE OTHER SESSION'S FIRST MODULE OF TASK A5 OF THE PLAN OF
THE SEVEN STATEMENTS: THE ROUGH RUNG, THE WALSH SITE, AND A WELD OF THE FINISH LINE THAT
READS THE RUNG TERMS AT THE WALSH SITE IN THE PLACE OF ROOT 967'S FORM AT THE ORIGIN.

WHAT IT BINDS. The canonical fine field of a coarse field with its plaquettes (root 936),
the one-rung reference pickup oneRungRefPickup, the two-field bound of the block-step
density blockStepDensity_le_of_two_fields (root 919) and the cost of a reference patch
(roots 923, 924), the pyramid telescope and its exponential-moment bound (roots 953, 966),
the named statement RungTermsUVWindowHyp of root 967, the translation of Wilson's
expectation ymExpect4D_shiftConfig, and the finish-line theorem of root 972.

WHAT IT PROVES.
(1) ORWS1 (su2_minusOne_quarterAngle_fourSquares_deficit_lt_two,
    canonicalFineField_plaqTouchesBlock_deficitSum_le): in SU(2) the central element -1
    split over four fine squares has the deficit sum 4 - 2 sqrt 2 < 1.18 < 2 (the bed of
    Task A5's Step 1). For every compact connected simple Lie group and EVERY coarse field:
    the fine deficit sum of a block at the canonical fine field is 4 times the coarse
    deficit sum of the block's six planes; the sum over the plaquettes of the collar is 4
    times the coarse deficit sum of the collar of width 1; the plaquettes that touch the
    block carry at most that, and at most 72 T when the coarse plaquettes of the collar
    have deficits at most T.
(2) ORWS2 (oneRung_roughCoarse_dilution, multiRung_roughCoarse_dilution_to_threshold):
    there is C_th > 0 with: on every doubled torus, for 0 <= a <= beta, beta >= 1, every
    coarse site and EVERY coarse field, the one-rung reference pickup of the fine deficit
    sum of the block is at most 5 times the coarse deficit sum of its collar plus
    C_th (1 + log beta) / beta, and at most 14 (6 T) + C_th (1 + log beta) / beta when the
    coarse plaquettes of the collar have deficits at most T. A sequence with
    T (j + 1) <= (7/8) T j + T_target / 16 is below T_target after m_0 steps, m_0 read
    from the start bound and the target only.
(3) ORWS3 (walshBit, walshSite, blockSignChar, walshBit_signChar_sum_le_eight,
    abel_summation_walsh_invBeta_le, alignedZeroSite_signChar_sum_eq, twoLevelWalshBit,
    twoLevelPairSignChar_sum_le): at the site whose coordinate mu has the binary digits of
    period 2^(mu + 1), each of the 15 nonempty sign characters of the position bits has
    partial sums at most 8 along the rungs; with couplings that do not rise along the rungs
    the sum of the character times alpha / beta_j is at most 16 |alpha| / beta_(n - 1); at
    the site with every bit 0 the partial sum is n; for the two-level digits each of the
    255 nonempty pair characters has partial sums at most 8192.
(4) ORWS4 (anySite_multiRung_pyramid_origin_annulusCondCentred_mgf,
    WalshRungTermsUVWindowHyp, WalshRungTermsAlongReadSchedulesHyp,
    clayCompleteFourStructures_of_walshRungTerms_and_named_statements,
    clayComplete4D_of_endpointBounds_oneColdBox_walshRungTerms_and_named_statements). FROM
    the telescope of the pyramid mean around ANY fine site with the exponential-moment
    bounds of its rung terms: the exponential-moment bound of the annulus-centred mean at
    the origin, by the translation of Wilson's expectation. The two named statements are
    root 967's with the cell and the centre of the telescope at the Walsh site and the bump
    moved by the same shift. THE WELD: FROM the endpoint bounds of S1 and one cold box,
    WalshRungTermsAlongReadSchedulesHyp and the named statements S4 to S7 as root 972 reads
    them: the four finish-line structures.

HOW IT MEETS THE OTHER ROOTS. (2)'s first statement is the plan's
oneRung_roughCoarse_dilution (part (b), second statement) with C_fill = 5, for the
reference pickup: the outside is the canonical one. (3) and (4) are piece (iii) of Task A5:
the plan proves the rung terms for the cell at the Walsh site and moves them by the
translation of the torus; the module does the move inside the weld, so the finish line
reads the rung terms AT THE WALSH SITE. S3 is carried in that form from this root on
(S3 at the Walsh site); root 967's form at the origin stays in the library. The count read
from root 961 stays seven: the rung terms at the Walsh site are a hypothesis of the weld.

ITS STRENGTH. (1), (2) and (3) take no named hypothesis; (2) takes no smallness of the
coarse field. (4)'s transport takes the telescope and its bounds as hypotheses; the welds
take the named statements. PUT ON ITS BED AT ENTRY: the Walsh statement was compared line
by line with root 967's (a diff of the two definitions): the integer relations of the
ladder, the constants and the two exponential-moment clauses are the same lines; the
differences are the site of the cell, the centre of the telescope and the shift of the
bump. READ AT THE DESK AT ENTRY: the statements of (1), (2), (3) in full, the two
definitions and the conclusion of the two welds; the transport at its hypotheses; the 34
private declarations at their names.

THE DOMAIN OF THE THEOREMS. (1)'s first statement on SU(2); the rest of (1) and (2) for
every compact connected simple Lie group on every doubled torus; (3) on the naturals, Fin 4
and the reals; the transport for every compact second countable group and continuous class
function; the welds for simply connected compact connected simple Lie groups with a
faithful carrier along the read schedules.

THE CONTROL WORKS: the false claim (the partial sum of a sign character at the site with
every bit 0 at most 8 at n = 16; the module's law gives 16) is rejected with a type
mismatch at the claim, after the bound 8 at the Walsh site is taken from the module's law.
The probe takes instances of the module's statements. The probe's first run (the module
absent) is on record in the staging folder.
-/

set_option autoImplicit false

namespace Aperanton.OneRungRoughCoarseDilutionAndWalshSiteTransport4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.CarrierSmallBallRate4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.BlockStepDensityRatioAndCrudeConditionalWeight4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D
open Aperanton.DyadicRadixFourStructuresPyramidWeldAndFixedEtaPocket4D
open Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D
open Aperanton.FinishLineFromRungTermsOfThePyramid4D
open Aperanton.FinishLineFromEndpointBoundsAndOneColdBox4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.CompactCrossoverColdCarryingAndAllCoverUNB4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.CompactWindowColdGainFromOneColdBoxAboveTheWindow4D
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.UnboundedCold Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.SwapDefectEnlargement Aperanton.Klitys
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.ColdGainWindowFormAndForwardStepJoin4D
open Aperanton.CompactWindowFreeLandingColdGainAndTwoStageWeld4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D

noncomputable section

/-! ## Section 1 (`ORWS1`). `SU(2)` quarter-angle bed and `canonicalFineField` dilution -/

/-- **`ORWS1` (`su2_minusOne_quarterAngle_fourSquares_deficit_lt_two`).**
    Task A5 Step 1 Bed 1: in `SU2Group`, splitting the central element `su2NegOne` (`-I₂`,
    normalized deficit `2`) equally across four fine squares gives `q` (`q ^ 4 = su2NegOne`) whose
    four-square normalized deficit sum is `4 - 2 * Real.sqrt 2 < 118 / 100 < 2`. -/
theorem su2_minusOne_quarterAngle_fourSquares_deficit_lt_two :
    ∃ q : SU2Group,
      q ^ (4 : ℕ) = su2NegOne ∧
      ((2 : ℝ) - su2GaugeCarrier.wilsonPlaq su2NegOne) / 2 = 2 ∧
      4 * (((2 : ℝ) - su2GaugeCarrier.wilsonPlaq q) / 2) = 4 - 2 * Real.sqrt 2 ∧
      4 * (((2 : ℝ) - su2GaugeCarrier.wilsonPlaq q) / 2) < 118 / 100 ∧
      4 * (((2 : ℝ) - su2GaugeCarrier.wilsonPlaq q) / 2) <
        ((2 : ℝ) - su2GaugeCarrier.wilsonPlaq su2NegOne) / 2 := by
  let s2 : ℝ := Real.sqrt 2 / 2
  let ζ : ℂ := (s2 : ℂ) + (s2 : ℂ) * Complex.I
  have hs2_re : s2 ^ 2 = 1 / 2 := by
    dsimp only [s2]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hnorm : Complex.normSq ζ + Complex.normSq (0 : ℂ) = 1 := by
    rw [Complex.normSq_zero, add_zero, Complex.normSq_apply]
    have hre : ζ.re = s2 := by simp [ζ]
    have him : ζ.im = s2 := by simp [ζ]
    rw [hre, him]
    nlinarith [hs2_re]
  let q : SU2Group := su2OfPair ζ 0 hnorm
  have hs2_c : (s2 : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    have hc := congrArg (fun r : ℝ ↦ (r : ℂ)) hs2_re
    simpa using hc
  have hζ2 : ζ ^ 2 = Complex.I := by
    dsimp only [ζ]
    calc ((s2 : ℂ) + (s2 : ℂ) * Complex.I) ^ 2
        = (s2 : ℂ) ^ 2 + (s2 : ℂ) ^ 2 * (Complex.I * Complex.I) +
            2 * (s2 : ℂ) ^ 2 * Complex.I := by ring
      _ = Complex.I := by rw [hs2_c, Complex.I_mul_I]; ring
  have hζ4 : ζ ^ 4 = -1 := by
    calc ζ ^ 4 = (ζ ^ 2) ^ 2 := by ring
      _ = Complex.I ^ 2 := by rw [hζ2]
      _ = -1 := Complex.I_sq
  have hmul_diag : ∀ a₁ a₂ b₁ b₂ : ℂ,
      (!![a₁, 0; 0, b₁] : Matrix (Fin 2) (Fin 2) ℂ) * !![a₂, 0; 0, b₂] =
        !![a₁ * a₂, 0; 0, b₁ * b₂] := fun a₁ a₂ b₁ b₂ ↦ by
    rw [matrix_mul_fin2]
    simp
  have hq_val : (q.1.1 : Matrix (Fin 2) (Fin 2) ℂ) = !![ζ, 0; 0, star ζ] := by
    simp [q]
  have hq2_val : ((q * q).1.1 : Matrix (Fin 2) (Fin 2) ℂ) =
      !![ζ ^ 2, 0; 0, (star ζ) ^ 2] := by
    change (q.1.1 : Matrix (Fin 2) (Fin 2) ℂ) * q.1.1 = _
    rw [hq_val, hmul_diag]
    simp [sq]
  have hq4_val : ((q ^ (4 : ℕ)).1.1 : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
    have hp4 : q ^ (4 : ℕ) = (q * q) * (q * q) := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [hp4]
    change ((q * q).1.1 : Matrix (Fin 2) (Fin 2) ℂ) * (q * q).1.1 = -1
    rw [hq2_val, hmul_diag]
    have e1 : ζ ^ 2 * ζ ^ 2 = -1 := by rw [← hζ4]; ring
    have e2 : (star ζ) ^ 2 * (star ζ) ^ 2 = -1 := by
      rw [← star_pow, ← star_mul, e1, star_neg, star_one]
    rw [e1, e2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hq4 : q ^ (4 : ℕ) = su2NegOne :=
    Subtype.ext (Subtype.ext (hq4_val.trans su2NegOne_val.symm))
  have hplaq_neg : su2GaugeCarrier.wilsonPlaq su2NegOne = -2 := by
    unfold CompactNonAbelianGaugeCarrier.wilsonPlaq ContUnitaryRep.char su2GaugeCarrier su2FundRep
    dsimp only
    rw [su2NegOne_val]
    simp [Matrix.trace]
  have hplaq_q : su2GaugeCarrier.wilsonPlaq q = Real.sqrt 2 := by
    unfold CompactNonAbelianGaugeCarrier.wilsonPlaq ContUnitaryRep.char su2GaugeCarrier su2FundRep
    dsimp only
    rw [hq_val]
    simp [Matrix.trace, ζ, s2]
  have hsqrt_gt : (141 / 100 : ℝ) < Real.sqrt 2 := by
    by_contra hle
    have hle' : Real.sqrt 2 ≤ 141 / 100 := not_lt.mp hle
    have hsq : (Real.sqrt 2) ^ 2 ≤ (141 / 100 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg 2) hle' 2
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    norm_num at hsq
  refine ⟨q, hq4, ?_, ?_, ?_, ?_⟩
  · rw [hplaq_neg]; norm_num
  · rw [hplaq_q]; ring
  · rw [hplaq_q]; linarith
  · rw [hplaq_q, hplaq_neg]; linarith

/-- **`ORWS1` (`blockFineDeficitSum`).**
    Sum of the `96` fine plaquette deficits `(d - charPlaq U p)` based inside coarse cell `z`. -/
def blockFineDeficitSum {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z : Site4D Nc) (U : Link4D Nf → G) : ℝ :=
  ∑ p ∈ cellPlaqFinset (Nf := Nf) z,
    ((L.repDim : ℝ) - charPlaq G L.carrier.rep (plaquetteHolonomy4D U p))

/-- **`ORWS1` (`coarseCollar1DeficitSum`).**
    Sum of coarse plaquette deficits over the `1`-collar `regCollarBlocks Nc 1 {z₀}`. -/
def coarseCollar1DeficitSum {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (Vc : Link4D Nc → G) : ℝ :=
  ∑ z ∈ regCollarBlocks Nc 1 ({z₀} : Finset (Site4D Nc)),
    ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      ((L.repDim : ℝ) - charPlaq G L.carrier.rep (plaquetteHolonomy4D Vc (z, pq)))

private def shiftBackSite4D {N : Fin 4 → ℕ} (x : Site4D N) (μ : Fin 4) : Site4D N :=
  Function.update x μ (x μ - 1)

private lemma shiftBackSite4D_shiftSite4D {N : Fin 4 → ℕ} (x : Site4D N) (μ : Fin 4) :
    shiftBackSite4D (shiftSite4D x μ) μ = x := by
  funext ν
  by_cases h : ν = μ
  · subst h
    simp [shiftSite4D, shiftBackSite4D]
  · simp [shiftSite4D, shiftBackSite4D, h]

/-- Fine plaquettes with at least one corner in coarse block `z₀`. -/
def plaqTouchesBlockSet {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) : Finset (Plaquette4D Nf) :=
  Finset.univ.filter fun p : Plaquette4D Nf ↦
    fineBlock4D hNf p.1 = z₀ ∨
      fineBlock4D hNf (shiftSite4D p.1 p.2.1.1) = z₀ ∨
      fineBlock4D hNf (shiftSite4D p.1 p.2.1.2) = z₀

private lemma cellPlaqFinset_subset_plaqTouchesBlockSet
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) :
    cellPlaqFinset (Nf := Nf) z₀ ⊆ plaqTouchesBlockSet hNf z₀ := by
  intro p hp
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (fineBlock4D_blockSite4D hNf z₀ q.1)⟩

private lemma plaqTouchesBlockSet_subset_regCollarPlaquettes
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) :
    plaqTouchesBlockSet hNf z₀ ⊆ regCollarPlaquettes hNf ({z₀} : Finset (Site4D Nc)) := by
  intro p hp
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, z₀, Finset.mem_singleton_self z₀, ?_⟩
  rcases (Finset.mem_filter.mp hp).2 with h0 | h1 | h2
  · rw [h0, siteInfDist_self]; exact Nat.zero_le 1
  · rcases fineBlock4D_shiftSite4D_eq_or_shift hNf p.1 p.2.1.1 with he | he
    · rw [he] at h1; rw [h1, siteInfDist_self]; exact Nat.zero_le 1
    · rw [he] at h1; rw [← h1]; exact siteInfDist_shiftSite4D_le_one _ _
  · rcases fineBlock4D_shiftSite4D_eq_or_shift hNf p.1 p.2.1.2 with he | he
    · rw [he] at h2; rw [h2, siteInfDist_self]; exact Nat.zero_le 1
    · rw [he] at h2; rw [← h2]; exact siteInfDist_shiftSite4D_le_one _ _

private lemma card_plaqTouchesBlockSet_le_288
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) :
    (plaqTouchesBlockSet hNf z₀).card ≤ 288 := by
  let enumTouch : Fin 3 × (Fin 4 → Bool) × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } →
      Plaquette4D Nf := fun t ↦
    match t.1 with
    | ⟨0, _⟩ => (blockSite4D (Nf := Nf) z₀ t.2.1, t.2.2)
    | ⟨1, _⟩ => (shiftBackSite4D (blockSite4D (Nf := Nf) z₀ t.2.1) t.2.2.1.1, t.2.2)
    | ⟨2, _⟩ => (shiftBackSite4D (blockSite4D (Nf := Nf) z₀ t.2.1) t.2.2.1.2, t.2.2)
  have hsub : plaqTouchesBlockSet hNf z₀ ⊆ Finset.univ.image enumTouch := by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with h0 | h1 | h2
    · let ξ : Fin 4 → Bool := ((blockSiteEquiv hNf).symm p.1).2
      refine Finset.mem_image.mpr ⟨(0, ξ, p.2), Finset.mem_univ _, ?_⟩
      dsimp only [enumTouch]
      have hp1 : blockSite4D (Nf := Nf) z₀ ξ = p.1 := by
        rw [← h0]; exact (blockSiteEquiv hNf).apply_symm_apply p.1
      exact Prod.ext hp1 rfl
    · let y := shiftSite4D p.1 p.2.1.1
      let ξ : Fin 4 → Bool := ((blockSiteEquiv hNf).symm y).2
      refine Finset.mem_image.mpr ⟨(1, ξ, p.2), Finset.mem_univ _, ?_⟩
      dsimp only [enumTouch]
      have hy : blockSite4D (Nf := Nf) z₀ ξ = y := by
        rw [← h1]; exact (blockSiteEquiv hNf).apply_symm_apply y
      rw [hy, shiftBackSite4D_shiftSite4D]
    · let y := shiftSite4D p.1 p.2.1.2
      let ξ : Fin 4 → Bool := ((blockSiteEquiv hNf).symm y).2
      refine Finset.mem_image.mpr ⟨(2, ξ, p.2), Finset.mem_univ _, ?_⟩
      dsimp only [enumTouch]
      have hy : blockSite4D (Nf := Nf) z₀ ξ = y := by
        rw [← h2]; exact (blockSiteEquiv hNf).apply_symm_apply y
      rw [hy, shiftBackSite4D_shiftSite4D]
  have hdom : Fintype.card
      (Fin 3 × (Fin 4 → Bool) × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) = 288 := by
    rw [Fintype.card_prod, Fintype.card_prod]
    have h3 : Fintype.card (Fin 3) = 3 := by decide
    have h16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
    rw [h3, h16, card_orientedPlanes4D]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [hdom]))

private lemma card_truePairOffsets_eq_four (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    (Finset.univ.filter (fun ξ : Fin 4 → Bool ↦
      ξ pq.1.1 = true ∧ ξ pq.1.2 = true)).card = 4 := by
  rcases pq with ⟨⟨μ, ν⟩, hlt⟩
  dsimp only
  revert hlt
  fin_cases μ <;> fin_cases ν <;> intro hlt <;>
    first
    | exact absurd hlt (by decide)
    | decide +revert

private lemma plaqDeficit_nonneg_orws {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (g : G) :
    0 ≤ (d : ℝ) - charPlaq G R g := by
  have h := abs_charPlaq_le_dim G R g
  linarith [(le_abs_self (charPlaq G R g)).trans h]

private lemma canonicalFineField_blockSite_deficit_eq
    {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Vc : Link4D Nc → G)
    (z : Site4D Nc) (ξ : Fin 4 → Bool) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    (L.repDim : ℝ) -
        charPlaq G L.carrier.rep
          (plaquetteHolonomy4D (canonicalFineField hNf Vc) (blockSite4D (Nf := Nf) z ξ, pq)) =
      if ξ pq.1.1 = true ∧ ξ pq.1.2 = true then
        (L.repDim : ℝ) - charPlaq G L.carrier.rep (plaquetteHolonomy4D Vc (z, pq))
      else 0 := by
  have hcases := canonicalCoarseBg_plaquetteHolonomy4D_cases L hNf Vc
    (blockSite4D (Nf := Nf) z ξ, pq)
  have hinv : (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) z ξ) = (z, ξ) :=
    (blockSiteEquiv hNf).left_inv (z, ξ)
  rw [charPlaq_eq_matrixPlaq_carrierOnto L, ← plaquetteHolonomy4D_carrierOnto L,
    carrierOnto_canonicalFineField L hNf Vc, hcases]
  dsimp only at hinv ⊢
  rw [hinv]
  dsimp only
  split_ifs with hc
  · rw [← charPlaq_eq_matrixPlaq_carrierOnto L]
  · have hm1 : matrixPlaq L (1 : carrierRange L) = (L.repDim : ℝ) :=
      charPlaq_one_dim (carrierRangeRep L)
    rw [hm1, sub_self]

private lemma canonicalFineField_cellPlaqFinset_sum_eq
    {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Vc : Link4D Nc → G) (z : Site4D Nc) :
    blockFineDeficitSum L z (canonicalFineField hNf Vc) =
      4 * ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        ((L.repDim : ℝ) - charPlaq G L.carrier.rep (plaquetteHolonomy4D Vc (z, pq))) := by
  unfold blockFineDeficitSum cellPlaqFinset
  have hinj : ∀ a ∈ (Finset.univ :
      Finset ((Fin 4 → Bool) × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })),
      ∀ b ∈ (Finset.univ :
      Finset ((Fin 4 → Bool) × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })),
      (blockSite4D (Nf := Nf) z a.1, a.2) = (blockSite4D (Nf := Nf) z b.1, b.2) → a = b := by
    intro a _ b _ hab
    have h1 := congrArg (fun x ↦ (blockSiteEquiv hNf).symm x) (Prod.mk.inj hab).1
    change (blockSiteEquiv hNf).symm (blockSiteEquiv hNf (z, a.1)) =
      (blockSiteEquiv hNf).symm (blockSiteEquiv hNf (z, b.1)) at h1
    rw [(blockSiteEquiv hNf).symm_apply_apply, (blockSiteEquiv hNf).symm_apply_apply] at h1
    exact Prod.ext (Prod.mk.inj h1).2 (Prod.mk.inj hab).2
  rw [Finset.sum_image hinj]
  rw [← Finset.univ_product_univ, Finset.sum_product_right]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  have hrew : ∀ ξ : Fin 4 → Bool,
      (L.repDim : ℝ) - charPlaq G L.carrier.rep
          (plaquetteHolonomy4D (canonicalFineField hNf Vc) (blockSite4D (Nf := Nf) z ξ, pq)) =
        if ξ pq.1.1 = true ∧ ξ pq.1.2 = true then
          (L.repDim : ℝ) - charPlaq G L.carrier.rep (plaquetteHolonomy4D Vc (z, pq))
        else 0 := fun ξ ↦ canonicalFineField_blockSite_deficit_eq L hNf Vc z ξ pq
  simp_rw [hrew, ← Finset.sum_filter, Finset.sum_const, card_truePairOffsets_eq_four pq,
    nsmul_eq_mul]
  norm_num

/-- **`ORWS1` (`canonicalFineField_plaqTouchesBlock_deficitSum_le`).**
    For every coarse configuration `Vc` (zero smallness premise), `canonicalFineField hNf Vc`
    scales single-block and `1`-collar plaquette deficit sums by exact factor `4 < 16`, and
    bounds the touching-plaquette deficit sum around `z₀` both by
    `4 * coarseCollar1DeficitSum L z₀ Vc` and by `72 * T_plaq` (`= 12 * (6 * T_plaq)`) under any
    per-plaquette `1`-collar ceiling `T_plaq ≥ 0`. -/
theorem canonicalFineField_plaqTouchesBlock_deficitSum_le
    {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (Vc : Link4D Nc → G) :
    blockFineDeficitSum L z₀ (canonicalFineField hNf Vc) =
      4 * (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        ((L.repDim : ℝ) - charPlaq G L.carrier.rep (plaquetteHolonomy4D Vc (z₀, pq)))) ∧
    (∑ p ∈ regCollarPlaquettes hNf ({z₀} : Finset (Site4D Nc)),
      ((L.repDim : ℝ) -
        charPlaq G L.carrier.rep (plaquetteHolonomy4D (canonicalFineField hNf Vc) p))) =
      4 * coarseCollar1DeficitSum L z₀ Vc ∧
    (∑ p ∈ plaqTouchesBlockSet hNf z₀,
      ((L.repDim : ℝ) -
        charPlaq G L.carrier.rep (plaquetteHolonomy4D (canonicalFineField hNf Vc) p))) ≤
      4 * coarseCollar1DeficitSum L z₀ Vc ∧
    (∀ {T_plaq : ℝ}, 0 ≤ T_plaq →
      (∀ z ∈ regCollarBlocks Nc 1 ({z₀} : Finset (Site4D Nc)),
        ∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (L.repDim : ℝ) - charPlaq G L.carrier.rep (plaquetteHolonomy4D Vc (z, pq)) ≤
            T_plaq) →
      (∑ p ∈ plaqTouchesBlockSet hNf z₀,
        ((L.repDim : ℝ) -
          charPlaq G L.carrier.rep (plaquetteHolonomy4D (canonicalFineField hNf Vc) p))) ≤
        72 * T_plaq) := by
  have hblk := canonicalFineField_cellPlaqFinset_sum_eq L hNf Vc z₀
  have hbiU : regCollarPlaquettes hNf ({z₀} : Finset (Site4D Nc)) =
      (regCollarBlocks Nc 1 ({z₀} : Finset (Site4D Nc))).biUnion
        (fun z ↦ cellPlaqFinset (Nf := Nf) z) := by
    ext p
    simp only [regCollarPlaquettes, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, cellPlaqFinset, Finset.mem_image]
    constructor
    · intro hz
      refine ⟨fineBlock4D hNf p.1, hz, (((blockSiteEquiv hNf).symm p.1).2, p.2), ?_⟩
      exact Prod.ext ((blockSiteEquiv hNf).apply_symm_apply p.1) rfl
    · rintro ⟨z, hz, q, rfl⟩
      rwa [fineBlock4D_blockSite4D hNf z q.1]
  have hdisj : ((regCollarBlocks Nc 1 ({z₀} : Finset (Site4D Nc)) : Finset (Site4D Nc)) :
      Set (Site4D Nc)).PairwiseDisjoint (fun z ↦ cellPlaqFinset (Nf := Nf) z) := by
    intro z₁ _ z₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
    obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨q₂, _, heq⟩ := Finset.mem_image.mp hp₂
    have hb := congrArg (fineBlock4D hNf) (Prod.mk.inj heq).1
    rw [fineBlock4D_blockSite4D hNf, fineBlock4D_blockSite4D hNf] at hb
    exact hb.symm
  have hcol_eq : (∑ p ∈ regCollarPlaquettes hNf ({z₀} : Finset (Site4D Nc)),
        ((L.repDim : ℝ) -
          charPlaq G L.carrier.rep (plaquetteHolonomy4D (canonicalFineField hNf Vc) p))) =
      4 * coarseCollar1DeficitSum L z₀ Vc := by
    rw [hbiU, Finset.sum_biUnion hdisj]
    unfold coarseCollar1DeficitSum
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ canonicalFineField_cellPlaqFinset_sum_eq L hNf Vc z
  have htouch_le_col : (∑ p ∈ plaqTouchesBlockSet hNf z₀,
        ((L.repDim : ℝ) -
          charPlaq G L.carrier.rep (plaquetteHolonomy4D (canonicalFineField hNf Vc) p))) ≤
      4 * coarseCollar1DeficitSum L z₀ Vc := by
    rw [← hcol_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (plaqTouchesBlockSet_subset_regCollarPlaquettes hNf z₀)
      (fun p _ _ ↦ plaqDeficit_nonneg_orws L.carrier.rep _)
  refine ⟨hblk, hcol_eq, htouch_le_col, ?_⟩
  intro T_plaq hT_nn hT_col
  classical
  -- Partition `plaqTouchesBlockSet` terms with `ξ pq.1.1 = true ∧ ξ pq.1.2 = true`
  let activeTouch : Finset (Plaquette4D Nf) :=
    (plaqTouchesBlockSet hNf z₀).filter fun p ↦
      ((blockSiteEquiv hNf).symm p.1).2 p.2.1.1 = true ∧
        ((blockSiteEquiv hNf).symm p.1).2 p.2.1.2 = true
  have hvanish : ∀ p ∈ plaqTouchesBlockSet hNf z₀, p ∉ activeTouch →
      (L.repDim : ℝ) -
        charPlaq G L.carrier.rep (plaquetteHolonomy4D (canonicalFineField hNf Vc) p) = 0 := by
    intro p hp hna
    have hnot : ¬ (((blockSiteEquiv hNf).symm p.1).2 p.2.1.1 = true ∧
        ((blockSiteEquiv hNf).symm p.1).2 p.2.1.2 = true) := fun hc ↦
      hna (Finset.mem_filter.mpr ⟨hp, hc⟩)
    have hp_eq : p = (blockSite4D (Nf := Nf) (fineBlock4D hNf p.1)
        ((blockSiteEquiv hNf).symm p.1).2, p.2) :=
      Prod.ext ((blockSiteEquiv hNf).apply_symm_apply p.1).symm rfl
    conv_lhs => rw [hp_eq]
    rw [canonicalFineField_blockSite_deficit_eq L hNf Vc]
    by_cases hc : ((blockSiteEquiv hNf).symm p.1).2 p.2.1.1 = true ∧
        ((blockSiteEquiv hNf).symm p.1).2 p.2.1.2 = true
    · exact absurd hc hnot
    · simp only [hc, ↓reduceIte]
  have hsum_act : (∑ p ∈ plaqTouchesBlockSet hNf z₀,
        ((L.repDim : ℝ) -
          charPlaq G L.carrier.rep (plaquetteHolonomy4D (canonicalFineField hNf Vc) p))) =
      ∑ p ∈ activeTouch,
        ((L.repDim : ℝ) -
          charPlaq G L.carrier.rep (plaquetteHolonomy4D (canonicalFineField hNf Vc) p)) := by
    symm
    exact Finset.sum_subset (Finset.filter_subset _ _) hvanish
  have hpt_le : ∀ p ∈ activeTouch,
      (L.repDim : ℝ) -
        charPlaq G L.carrier.rep (plaquetteHolonomy4D (canonicalFineField hNf Vc) p) ≤
        T_plaq := by
    intro p hp
    have hp_col := plaqTouchesBlockSet_subset_regCollarPlaquettes hNf z₀
      (Finset.mem_filter.mp hp).1
    have hz_col : fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 ({z₀} : Finset (Site4D Nc)) :=
      (Finset.mem_filter.mp hp_col).2
    exact canonicalFineField_plaquetteDeficit_le L hNf Vc p hT_nn (hT_col _ hz_col p.2)
  -- Enumerate `activeTouch` by `Fin 3 × {pq} × {ξ | ξ μ = true ∧ ξ ν = true}` (`≤ 3 * 6 * 4 = 72`)
  let activeDom : Finset (Fin 3 × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } × (Fin 4 → Bool)) :=
    Finset.univ.filter fun t ↦ t.2.2 t.2.1.1.1 = true ∧ t.2.2 t.2.1.1.2 = true
  let mapAct : Fin 3 × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } × (Fin 4 → Bool) →
      Plaquette4D Nf := fun t ↦
    let z_c : Site4D Nc :=
      match t.1 with
      | ⟨0, _⟩ => z₀
      | ⟨1, _⟩ => shiftBackSite4D z₀ t.2.1.1.1
      | ⟨2, _⟩ => shiftBackSite4D z₀ t.2.1.1.2
    (blockSite4D (Nf := Nf) z_c t.2.2, t.2.1)
  have hsub72 : activeTouch ⊆ activeDom.image mapAct := by
    intro p hp
    obtain ⟨hp_t, hμ_tr, hν_tr⟩ := Finset.mem_filter.mp hp
    let z := fineBlock4D hNf p.1
    let ξ := ((blockSiteEquiv hNf).symm p.1).2
    have hp_id : blockSite4D (Nf := Nf) z ξ = p.1 := (blockSiteEquiv hNf).apply_symm_apply p.1
    have hshift_true : ∀ (ρ : Fin 4), ξ ρ = true →
        fineBlock4D hNf (shiftSite4D p.1 ρ) = shiftSite4D z ρ := fun ρ hρ ↦ by
      have h1 : shiftSite4D (blockSite4D (Nf := Nf) z (Function.update ξ ρ false)) ρ =
          blockSite4D (Nf := Nf) z ξ := by
        funext α
        by_cases hα : ρ = α
        · subst hα; simp [shiftSite4D, blockSite4D, fineOffset, boolStep, hρ]
        · simp [shiftSite4D, blockSite4D, fineOffset, Ne.symm hα]
      have h2 : shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) z) ρ) ρ =
          dblSite4D (Nf := Nf) (shiftSite4D z ρ) := by
        funext α
        by_cases hα : ρ = α
        · subst hα
          simp only [shiftSite4D, dblSite4D, Function.update_self]
          set s : ℕ := (z ρ).val + 1
          have hval_add : (z ρ + 1).val = s % Nc ρ := by
            rcases eq_or_ne (Nc ρ) 1 with h1' | hne1
            · have hz0 : (z ρ + 1).val = 0 := by have := ZMod.val_lt (z ρ + 1); omega
              rw [hz0, h1', Nat.mod_one]
            · have hpos : 0 < Nc ρ := Nat.pos_of_ne_zero (NeZero.ne (Nc ρ))
              have : Fact (1 < Nc ρ) := ⟨by omega⟩
              rw [ZMod.val_add, ZMod.val_one]
          rw [hval_add]
          have hdiv : s % Nc ρ + Nc ρ * (s / Nc ρ) = s := Nat.mod_add_div s (Nc ρ)
          have hmul : 2 * (s % Nc ρ) + Nf ρ * (s / Nc ρ) = 2 * (z ρ).val + 1 + 1 := by
            rw [hNf ρ]
            have h2' : 2 * (s % Nc ρ) + 2 * Nc ρ * (s / Nc ρ) =
                2 * (s % Nc ρ + Nc ρ * (s / Nc ρ)) := by ring
            rw [h2', hdiv]; dsimp [s]; ring
          have hcast := congrArg (fun k : ℕ ↦ (k : ZMod (Nf ρ))) hmul
          push_cast at hcast ⊢
          rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
          linear_combination -hcast
        · simp [shiftSite4D, dblSite4D, Ne.symm hα]
      have h3 : shiftSite4D p.1 ρ =
          blockSite4D (Nf := Nf) (shiftSite4D z ρ) (Function.update ξ ρ false) := by
        rw [← hp_id, ← h1]
        unfold blockSite4D
        rw [Peristrophe.shiftSite4D_add, Peristrophe.shiftSite4D_add, h2]
      rw [h3, fineBlock4D_blockSite4D hNf]
    rcases (Finset.mem_filter.mp hp_t).2 with h0 | h1 | h2
    · refine Finset.mem_image.mpr ⟨(0, p.2, ξ),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμ_tr, hν_tr⟩, ?_⟩
      dsimp only [mapAct]
      rw [← h0]; exact Prod.ext hp_id rfl
    · rw [hshift_true p.2.1.1 hμ_tr] at h1
      have hz_eq : z = shiftBackSite4D z₀ p.2.1.1 := by
        rw [← h1, shiftBackSite4D_shiftSite4D]
      refine Finset.mem_image.mpr ⟨(1, p.2, ξ),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμ_tr, hν_tr⟩, ?_⟩
      dsimp only [mapAct]
      rw [← hz_eq]; exact Prod.ext hp_id rfl
    · rw [hshift_true p.2.1.2 hν_tr] at h2
      have hz_eq : z = shiftBackSite4D z₀ p.2.1.2 := by
        rw [← h2, shiftBackSite4D_shiftSite4D]
      refine Finset.mem_image.mpr ⟨(2, p.2, ξ),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμ_tr, hν_tr⟩, ?_⟩
      dsimp only [mapAct]
      rw [← hz_eq]; exact Prod.ext hp_id rfl
  have hcard72 : activeDom.card = 72 := by
    let idxSet : Finset (Fin 3 × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) := Finset.univ
    let fiber : Fin 3 × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } →
        Finset (Fin 3 × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } × (Fin 4 → Bool)) := fun ip ↦
      (Finset.univ.filter fun ξ : Fin 4 → Bool ↦
        ξ ip.2.1.1 = true ∧ ξ ip.2.1.2 = true).map
        ⟨fun ξ ↦ (ip.1, ip.2, ξ), fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2⟩
    have heq_dom : activeDom = idxSet.biUnion fiber := by
      ext ⟨i, pq, ξ⟩
      simp only [activeDom, idxSet, fiber, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_map]
      constructor
      · intro h
        exact ⟨(i, pq), ⟨ξ, h, rfl⟩⟩
      · rintro ⟨⟨i', pq'⟩, ξ', h, heq⟩
        cases heq
        exact h
    have hdisj_f : (idxSet : Set (Fin 3 × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })).PairwiseDisjoint
        fiber := by
      intro a _ b _ hne
      refine Finset.disjoint_left.mpr fun t hta htb ↦ hne ?_
      obtain ⟨ξa, _, rfl⟩ := Finset.mem_map.mp hta
      obtain ⟨ξb, _, heq⟩ := Finset.mem_map.mp htb
      exact (Prod.ext (Prod.mk.inj heq).1 (Prod.mk.inj (Prod.mk.inj heq).2).1).symm
    rw [heq_dom, Finset.card_biUnion hdisj_f]
    have hfib : ∀ ip ∈ idxSet, (fiber ip).card = 4 := fun ip _ ↦ by
      dsimp only [fiber]
      rw [Finset.card_map, card_truePairOffsets_eq_four ip.2]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    have hcard_idx : idxSet.card = 18 := by
      change (Finset.univ : Finset (Fin 3 × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })).card = 18
      rw [Finset.card_univ, Fintype.card_prod]
      have h3 : Fintype.card (Fin 3) = 3 := by decide
      rw [h3, card_orientedPlanes4D]
    rw [hcard_idx]
  have hact_le72 : activeTouch.card ≤ 72 :=
    (Finset.card_le_card hsub72).trans (Finset.card_image_le.trans (le_of_eq hcard72))
  rw [hsum_act]
  calc (∑ p ∈ activeTouch,
          ((L.repDim : ℝ) -
            charPlaq G L.carrier.rep (plaquetteHolonomy4D (canonicalFineField hNf Vc) p)))
      ≤ ∑ _p ∈ activeTouch, T_plaq := Finset.sum_le_sum hpt_le
    _ = (activeTouch.card : ℝ) * T_plaq := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 72 * T_plaq :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hact_le72) hT_nn

/-! ## Section 2 (`ORWS2`). One-rung rough-coarse dilution and finite-rung threshold entry -/

private lemma card_regActiveCoarseLinks_singleton_le_eight
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc) :
    (regActiveCoarseLinks Nc ({z₀} : Finset (Site4D Nc))).card ≤ 8 := by
  let f : Bool × Fin 4 → Link4D Nc := fun p ↦
    if p.1 then (z₀, p.2) else (shiftBackSite4D z₀ p.2, p.2)
  have hsub : regActiveCoarseLinks Nc ({z₀} : Finset (Site4D Nc)) ⊆ Finset.univ.image f := by
    intro ℓ hℓ
    rcases (Finset.mem_filter.mp hℓ).2 with h1 | h2
    · rw [Finset.mem_singleton] at h1
      refine Finset.mem_image.mpr ⟨(true, ℓ.2), Finset.mem_univ _, ?_⟩
      exact Prod.ext h1.symm rfl
    · rw [Finset.mem_singleton] at h2
      refine Finset.mem_image.mpr ⟨(false, ℓ.2), Finset.mem_univ _, ?_⟩
      have hz : ℓ.1 = shiftBackSite4D z₀ ℓ.2 := by
        rw [← h2, shiftBackSite4D_shiftSite4D]
      exact Prod.ext hz.symm rfl
  have hcard : Fintype.card (Bool × Fin 4) = 8 := by decide
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [hcard]))

private lemma card_regNonTreeLinkSet_singleton_le_64
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) :
    Fintype.card (Subtype (regNonTreeLinkSet hNf ({z₀} : Finset (Site4D Nc)))) ≤ 64 := by
  let g : Subtype (regNonTreeLinkSet hNf ({z₀} : Finset (Site4D Nc))) →
      (Fin 4 → Bool) × Fin 4 := fun e ↦ (((blockSiteEquiv hNf).symm e.1.1).2, e.1.2)
  have hginj : Function.Injective g := by
    intro e₁ e₂ hge
    have hz₁ : ((blockSiteEquiv hNf).symm e₁.1.1).1 = z₀ :=
      Finset.mem_singleton.mp e₁.2.2
    have hz₂ : ((blockSiteEquiv hNf).symm e₂.1.1).1 = z₀ :=
      Finset.mem_singleton.mp e₂.2.2
    have hs : (blockSiteEquiv hNf).symm e₁.1.1 = (blockSiteEquiv hNf).symm e₂.1.1 :=
      Prod.ext (hz₁.trans hz₂.symm) (Prod.mk.inj hge).1
    exact Subtype.ext (Prod.ext ((blockSiteEquiv hNf).symm.injective hs) (Prod.mk.inj hge).2)
  have hcard : Fintype.card ((Fin 4 → Bool) × Fin 4) = 64 := by decide
  exact (Fintype.card_le_of_injective g hginj).trans (le_of_eq hcard)

private lemma plaqHol_congr_outside_plaqTouchesBlockSet
    {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc)
    {U₁ U₂ : Link4D Nf → G}
    (hU : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ≠ z₀ → U₁ e = U₂ e)
    {p : Plaquette4D Nf} (hp : p ∉ plaqTouchesBlockSet hNf z₀) :
    plaquetteHolonomy4D U₁ p = plaquetteHolonomy4D U₂ p := by
  have hnot : ¬ (fineBlock4D hNf p.1 = z₀ ∨
      fineBlock4D hNf (shiftSite4D p.1 p.2.1.1) = z₀ ∨
      fineBlock4D hNf (shiftSite4D p.1 p.2.1.2) = z₀) := fun h ↦
    hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)
  have h0 : fineBlock4D hNf p.1 ≠ z₀ := fun h ↦ hnot (Or.inl h)
  have h1 : fineBlock4D hNf (shiftSite4D p.1 p.2.1.1) ≠ z₀ := fun h ↦ hnot (Or.inr (Or.inl h))
  have h2 : fineBlock4D hNf (shiftSite4D p.1 p.2.1.2) ≠ z₀ := fun h ↦ hnot (Or.inr (Or.inr h))
  unfold plaquetteHolonomy4D
  dsimp only
  rw [hU (p.1, p.2.1.1) h0, hU (shiftSite4D p.1 p.2.1.1, p.2.1.2) h1,
    hU (shiftSite4D p.1 p.2.1.2, p.2.1.1) h2, hU (p.1, p.2.1.2) h0]

/-- **`ORWS2` (`oneRung_roughCoarse_dilution`).**
    Part (b) rough-coarse dilution across one block step (`C_fill = 5 < 16` against the `1`-collar
    deficit sum and `84 = 14 * 6 < 16 * 6` against any per-plaquette `1`-collar ceiling `T_plaq`),
    holding for every coarse configuration `Vc` with zero smallness assumption whenever `1 ≤ β`
    and `0 ≤ a ≤ β`. -/
theorem oneRung_roughCoarse_dilution
    {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ C_th : ℝ, 0 < C_th ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        {a β : ℝ}, 0 ≤ a → a ≤ β → 1 ≤ β →
        ∀ (z₀ : Site4D Nc) (Vc : Link4D Nc → G),
          oneRungRefPickup G hNf (charPlaq G L.carrier.rep) a β
              ({z₀} : Finset (Site4D Nc)) (blockFineDeficitSum L z₀) Vc ≤
            5 * coarseCollar1DeficitSum L z₀ Vc + C_th * (1 + Real.log β) / β ∧
          (∀ {T_plaq : ℝ}, 0 ≤ T_plaq →
            (∀ z ∈ regCollarBlocks Nc 1 ({z₀} : Finset (Site4D Nc)),
              ∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
                (L.repDim : ℝ) - charPlaq G L.carrier.rep (plaquetteHolonomy4D Vc (z, pq)) ≤
                  T_plaq) →
            oneRungRefPickup G hNf (charPlaq G L.carrier.rep) a β
                ({z₀} : Finset (Site4D Nc)) (blockFineDeficitSum L z₀) Vc ≤
              14 * (6 * T_plaq) + C_th * (1 + Real.log β) / β) := by
  let d : ℕ := L.repDim
  have hd_ge2 : 2 ≤ d := L.hrepDim
  have hd1 : 1 ≤ d := le_trans (by decide : 1 ≤ 2) hd_ge2
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hd1)
  let K_poly : ℝ :=
    (192 * (d : ℝ)) *
      (Real.exp 1 * (8 * (d : ℝ) ^ 3) ^ (d * (d * 2))) ^ (8 : ℕ) *
      ((6 * (d : ℝ)) ^ (d * (d * 2))) ^ (64 : ℕ)
  have hK_pos : 0 < K_poly := by dsimp only [K_poly]; positivity
  let C_core : ℝ := 38530 + max 0 (Real.log K_poly) + (144 * ((d * (d * 2) : ℕ) : ℝ) + 2)
  refine ⟨C_core + 1, by dsimp only [C_core]; positivity, ?_⟩
  intro Nc Nf _ _ hNf a β ha0 haβ hβ1 z₀ Vc
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hlog_nn : 0 ≤ Real.log β := Real.log_nonneg hβ1
  let S := regNonTreeLinkSet hNf ({z₀} : Finset (Site4D Nc))
  let U₀ : Link4D Nf → G := canonicalFineField hNf Vc
  let T_ℓ := regActiveCoarseLinks Nc ({z₀} : Finset (Site4D Nc))
  let T_p := plaqTouchesBlockSet hNf z₀
  -- Prove a unified Peierls tail helper for any upper bound `D_ref ≥ ∑_{p ∈ T_p} deficit(U₀, p)`
  have hcore_bound : ∀ {D_ref : ℝ}, 0 ≤ D_ref →
      (∑ p ∈ T_p,
        ((d : ℝ) - charPlaq G L.carrier.rep (plaquetteHolonomy4D U₀ p))) ≤ D_ref →
      oneRungRefPickup G hNf (charPlaq G L.carrier.rep) a β
          ({z₀} : Finset (Site4D Nc)) (blockFineDeficitSum L z₀) Vc ≤
        (7 / 6 : ℝ) * D_ref + (C_core + 1) * (1 + Real.log β) / β := by
    intro D_ref hD_nn hD_ref
    let B_cut : ℝ := (7 / 6 : ℝ) * D_ref + C_core * (1 + Real.log β) / β
    let A : Set (Link4D Nf → G) := { W | B_cut < blockFineDeficitSum L z₀ W }
    have hs : Continuous (charPlaq G L.carrier.rep) := continuous_charPlaq G L.carrier.rep
    have hF_cont : Continuous (blockFineDeficitSum L (Nf := Nf) z₀) := by
      unfold blockFineDeficitSum
      refine continuous_finsetSum _ fun p _ ↦ continuous_const.sub (hs.comp ?_)
      unfold plaquetteHolonomy4D
      exact (((continuous_apply (p.1, p.2.1.1)).mul
        (continuous_apply (shiftSite4D p.1 p.2.1.1, p.2.1.2))).mul
        (continuous_apply (shiftSite4D p.1 p.2.1.2, p.2.1.1)).inv).mul
        (continuous_apply (p.1, p.2.1.2)).inv
    have hA_meas : MeasurableSet A := measurableSet_lt measurable_const hF_cont.measurable
    let M_nat : ℕ := 3 * d * (Nat.floor β + 1)
    have hM_pos : 0 < M_nat :=
      Nat.mul_pos (Nat.mul_pos (by decide : 0 < 3) (lt_of_lt_of_le zero_lt_one hd1))
        (Nat.succ_pos _)
    let ε : ℝ := 1 / β
    have hε_pos : 0 < ε := div_pos zero_lt_one hβ_pos
    have hM_ge : 3 * (d : ℝ) * β ≤ (M_nat : ℝ) := by
      dsimp only [M_nat]
      push_cast
      have hfl : β < (Nat.floor β : ℝ) + 1 := Nat.lt_floor_add_one β
      nlinarith [hd_pos, hfl]
    have hM_le : (M_nat : ℝ) ≤ 6 * (d : ℝ) * β := by
      dsimp only [M_nat]
      push_cast
      have hfl : (Nat.floor β : ℝ) ≤ β := Nat.floor_le hβ_pos.le
      nlinarith [hd_pos, hfl, hβ1]
    have hMε : 4 * (d : ℝ) ^ 2 < ε * (M_nat : ℝ) ^ 2 := by
      have hsq : (3 * (d : ℝ) * β) ^ 2 ≤ (M_nat : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hM_ge 2
      have h1 : 9 * (d : ℝ) ^ 2 * β ≤ ε * (M_nat : ℝ) ^ 2 := by
        dsimp only [ε]
        calc 9 * (d : ℝ) ^ 2 * β = (1 / β) * (3 * (d : ℝ) * β) ^ 2 := by
              field_simp [hβ_pos.ne']; ring
          _ ≤ (1 / β) * (M_nat : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq hε_pos.le
      have hd2_pos : 0 < (d : ℝ) ^ 2 := sq_pos_of_pos hd_pos
      nlinarith [hβ1, hd2_pos]
    let CK : ℝ := Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))
    let θ_ratio : ℝ := CK ^ T_ℓ.card * Real.exp (38528 - C_core * (1 + Real.log β))
    have hθ_nn : 0 ≤ θ_ratio := by dsimp only [θ_ratio, CK]; positivity
    let c_cent : Subtype S → G := fun i ↦ U₀ i.1
    have hcomp : ∀ u u' : Subtype S → G, patchLinks S u U₀ ∈ A →
        (∀ i : Subtype S, (d : ℝ) - charPlaq G L.carrier.rep ((c_cent i)⁻¹ * u' i) < ε) →
        stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G L.carrier.rep) a
            (patchLinks S u U₀) Vc *
          wilsonBoltzmann4D (charPlaq G L.carrier.rep) β (patchLinks S u U₀) ≤
        θ_ratio *
          (stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G L.carrier.rep) a
              (patchLinks S u' U₀) Vc *
            wilsonBoltzmann4D (charPlaq G L.carrier.rep) β (patchLinks S u' U₀)) := by
      intro u u' huA hu'B
      have hoff : ∀ (v : Subtype S → G) (e : Link4D Nf),
          fineBlock4D hNf e.1 ∉ ({z₀} : Finset (Site4D Nc)) →
          patchLinks S v U₀ e = U₀ e :=
        fun v e he ↦ patchLinks_of_neg S v U₀ (fun hS ↦ he hS.2)
      have hoff_ne : ∀ (v : Subtype S → G) (e : Link4D Nf),
          fineBlock4D hNf e.1 ≠ z₀ → patchLinks S v U₀ e = U₀ e :=
        fun v e he ↦ hoff v e (by simpa using he)
      have hℓ_eq : ∀ ℓ ∉ T_ℓ,
          stapledLinkKer G (charPlaq G L.carrier.rep) a (patchLinks S u U₀) ℓ (Vc ℓ) =
            stapledLinkKer G (charPlaq G L.carrier.rep) a (patchLinks S u' U₀) ℓ (Vc ℓ) := by
        intro ℓ hℓ
        rw [stapledLinkKer_congr_off_region G hNf _ a _ (hoff u) hℓ,
          stapledLinkKer_congr_off_region G hNf _ a _ (hoff u') hℓ]
      have hp_eq : ∀ p ∉ T_p,
          charPlaq G L.carrier.rep (plaquetteHolonomy4D (patchLinks S u U₀) p) =
            charPlaq G L.carrier.rep (plaquetteHolonomy4D (patchLinks S u' U₀) p) := by
        intro p hp
        rw [plaqHol_congr_outside_plaqTouchesBlockSet hNf z₀ (hoff_ne u) hp,
          plaqHol_congr_outside_plaqTouchesBlockSet hNf z₀ (hoff_ne u') hp]
      have hdrw1 := blockStepDensity_le_of_two_fields G L.carrier.rep hd1 ha0 β
        (patchLinks S u U₀) (patchLinks S u' U₀) Vc T_ℓ T_p hℓ_eq hp_eq Vc
      have hlink_u' : ∀ e : Link4D Nf,
          pairDeficit L.carrier.rep (U₀ e) (patchLinks S u' U₀ e) ≤ ε := fun e ↦ by
        by_cases hSe : S e
        · rw [patchLinks_of_pos S u' U₀ hSe]
          exact (hu'B ⟨e, hSe⟩).le
        · rw [patchLinks_of_neg S u' U₀ hSe, pairDeficit_self]
          exact hε_pos.le
      have hstap_u' : ∑ ℓ ∈ T_ℓ,
          (stapledPathDeficit L.carrier.rep (patchLinks S u' U₀) ℓ (Vc ℓ) -
            (stapledPathDeficit L.carrier.rep (patchLinks S u U₀) ℓ (Vc ℓ) -
              stapledPathDeficit L.carrier.rep (patchLinks S u U₀) ℓ (Vc ℓ))) ≤
          (T_ℓ.card : ℝ) * (7 * (112 * ε)) := by
        calc ∑ ℓ ∈ T_ℓ, _
            ≤ ∑ _ℓ ∈ T_ℓ, (7 * (112 * ε) : ℝ) := by
              refine Finset.sum_le_sum fun ℓ _ ↦ ?_
              rw [sub_self, sub_zero]
              have hs_le := stapledPathDeficit_le_of_linkwise L.carrier.rep
                (θ := 1 / 6) (τ := 6) (by norm_num) (by norm_num) hε_pos.le hlink_u' ℓ (Vc ℓ)
              rw [canonicalFineField_stapledPathDeficit_eq_zero L hNf Vc ℓ] at hs_le
              linarith
          _ = (T_ℓ.card : ℝ) * (7 * (112 * ε)) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hplaq_u' : ∑ p ∈ T_p,
          ((d : ℝ) - charPlaq G L.carrier.rep (plaquetteHolonomy4D (patchLinks S u' U₀) p)) ≤
          (7 / 6 : ℝ) * D_ref + (T_p.card : ℝ) * (7 * (16 * ε)) := by
        have h1 : ∑ p ∈ T_p,
            ((d : ℝ) - charPlaq G L.carrier.rep (plaquetteHolonomy4D (patchLinks S u' U₀) p)) ≤
            ∑ p ∈ T_p, ((7 / 6 : ℝ) *
                ((d : ℝ) - charPlaq G L.carrier.rep (plaquetteHolonomy4D U₀ p)) +
              7 * (16 * ε)) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          have hp_le := plaquetteDeficit_le_of_linkwise L.carrier.rep
            (θ := 1 / 6) (τ := 6) (by norm_num) (by norm_num) hlink_u' p
          linarith
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h1
        linarith [mul_le_mul_of_nonneg_left hD_ref (by norm_num : (0 : ℝ) ≤ 7 / 6)]
      have hplaq_u : B_cut ≤ ∑ p ∈ T_p,
          ((d : ℝ) - charPlaq G L.carrier.rep (plaquetteHolonomy4D (patchLinks S u U₀) p)) := by
        have hlt : B_cut < blockFineDeficitSum L z₀ (patchLinks S u U₀) := huA
        have hsub_sum : blockFineDeficitSum L z₀ (patchLinks S u U₀) ≤ ∑ p ∈ T_p,
            ((d : ℝ) -
              charPlaq G L.carrier.rep (plaquetteHolonomy4D (patchLinks S u U₀) p)) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (cellPlaqFinset_subset_plaqTouchesBlockSet hNf z₀)
            (fun p _ _ ↦ plaqDeficit_nonneg_orws L.carrier.rep _)
        exact hlt.le.trans hsub_sum
      have hexp_le : a * ∑ ℓ ∈ T_ℓ,
            (stapledPathDeficit L.carrier.rep (patchLinks S u' U₀) ℓ (Vc ℓ) -
              (stapledPathDeficit L.carrier.rep (patchLinks S u U₀) ℓ (Vc ℓ) -
                stapledPathDeficit L.carrier.rep (patchLinks S u U₀) ℓ (Vc ℓ))) +
          β * ∑ p ∈ T_p,
            (((d : ℝ) - charPlaq G L.carrier.rep (plaquetteHolonomy4D (patchLinks S u' U₀) p)) -
              ((d : ℝ) -
                charPlaq G L.carrier.rep (plaquetteHolonomy4D (patchLinks S u U₀) p))) ≤
          38528 - C_core * (1 + Real.log β) := by
        have hTℓ8 : (T_ℓ.card : ℝ) ≤ 8 := by
          exact_mod_cast card_regActiveCoarseLinks_singleton_le_eight z₀
        have hTp288 : (T_p.card : ℝ) ≤ 288 := by
          exact_mod_cast card_plaqTouchesBlockSet_le_288 hNf z₀
        have ha_term : a * ∑ ℓ ∈ T_ℓ,
            (stapledPathDeficit L.carrier.rep (patchLinks S u' U₀) ℓ (Vc ℓ) -
              (stapledPathDeficit L.carrier.rep (patchLinks S u U₀) ℓ (Vc ℓ) -
                stapledPathDeficit L.carrier.rep (patchLinks S u U₀) ℓ (Vc ℓ))) ≤ 6272 := by
          calc a * _ ≤ β * ((T_ℓ.card : ℝ) * (7 * (112 * ε))) := by
                have hnn : 0 ≤ (T_ℓ.card : ℝ) * (7 * (112 * ε)) := by positivity
                exact (mul_le_mul_of_nonneg_left hstap_u' ha0).trans
                  (mul_le_mul_of_nonneg_right haβ hnn)
            _ ≤ β * (8 * (7 * (112 * (1 / β)))) := by
                refine mul_le_mul_of_nonneg_left ?_ hβ_pos.le
                exact mul_le_mul_of_nonneg_right hTℓ8 (by dsimp only [ε]; positivity)
            _ = 6272 := by field_simp [hβ_pos.ne']; ring
        have hβ_Bcut : β * B_cut =
            β * ((7 / 6 : ℝ) * D_ref) + C_core * (1 + Real.log β) := by
          dsimp only [B_cut]
          field_simp [hβ_pos.ne']
        have hβ_term : β * ∑ p ∈ T_p,
              (((d : ℝ) - charPlaq G L.carrier.rep (plaquetteHolonomy4D (patchLinks S u' U₀) p)) -
                ((d : ℝ) -
                  charPlaq G L.carrier.rep (plaquetteHolonomy4D (patchLinks S u U₀) p))) ≤
            32256 - C_core * (1 + Real.log β) := by
          rw [Finset.sum_sub_distrib]
          have hsub_le := sub_le_sub hplaq_u' hplaq_u
          have hm := mul_le_mul_of_nonneg_left hsub_le hβ_pos.le
          have hfl_p : β * ((T_p.card : ℝ) * (7 * (16 * ε))) ≤ 32256 := by
            calc β * ((T_p.card : ℝ) * (7 * (16 * ε)))
                ≤ β * (288 * (7 * (16 * (1 / β)))) := by
                  refine mul_le_mul_of_nonneg_left ?_ hβ_pos.le
                  exact mul_le_mul_of_nonneg_right hTp288 (by dsimp only [ε]; positivity)
              _ = 32256 := by field_simp [hβ_pos.ne']; ring
          linarith [hm, hβ_Bcut, hfl_p]
        linarith [ha_term, hβ_term]
      have hpos_dens : 0 ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G L.carrier.rep) a
              (patchLinks S u' U₀) Vc *
            wilsonBoltzmann4D (charPlaq G L.carrier.rep) β (patchLinks S u' U₀) :=
        mul_nonneg (stapledBlockKer_pos G hs a _ Vc).le (wilsonBoltzmann4D_pos _ β _).le
      refine hdrw1.trans ?_
      dsimp only [θ_ratio, CK]
      refine mul_le_mul_of_nonneg_right ?_ hpos_dens
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
    have hdrw4 := stepSetCondExpect_indicator_le_of_ball G L.carrier.rep a β S
      hM_pos hMε hA_meas hθ_nn Vc U₀ c_cent hcomp
    -- Bound `(192 * d) * (θ_ratio * (M_nat^(2 d^2))^|S|) ≤ 1 / β ≤ (1 + Real.log β) / β`
    have hCK_le : CK ^ T_ℓ.card ≤
        ((Real.exp 1 * (8 * (d : ℝ) ^ 3) ^ (d * (d * 2))) ^ (8 : ℕ)) *
          β ^ (8 * (d * (d * 2))) := by
      have h1a : 1 + a ≤ 2 * β := by linarith
      have hCK1 : CK ≤ (Real.exp 1 * (8 * (d : ℝ) ^ 3) ^ (d * (d * 2))) *
          β ^ (d * (d * 2)) := by
        dsimp only [CK]
        have hbase : 4 * (d : ℝ) ^ 3 * (1 + a) ≤ (8 * (d : ℝ) ^ 3) * β := by
          nlinarith [pow_pos hd_pos 3, h1a]
        have hpow := pow_le_pow_left₀ (by positivity) hbase (d * (d * 2))
        rw [mul_pow (8 * (d : ℝ) ^ 3) β] at hpow
        calc Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))
            ≤ Real.exp 1 * ((8 * (d : ℝ) ^ 3) ^ (d * (d * 2)) * β ^ (d * (d * 2))) :=
              mul_le_mul_of_nonneg_left hpow (Real.exp_pos 1).le
          _ = (Real.exp 1 * (8 * (d : ℝ) ^ 3) ^ (d * (d * 2))) * β ^ (d * (d * 2)) := by ring
      have hbase_ge1 : 1 ≤ (Real.exp 1 * (8 * (d : ℝ) ^ 3) ^ (d * (d * 2))) *
          β ^ (d * (d * 2)) := by
        have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
        have hd8 : (1 : ℝ) ≤ (8 * (d : ℝ) ^ 3) ^ (d * (d * 2)) :=
          one_le_pow₀ (by
            have hd1' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
            nlinarith [pow_le_pow_left₀ zero_le_one hd1' 3])
        have hβp : (1 : ℝ) ≤ β ^ (d * (d * 2)) := one_le_pow₀ hβ1
        calc (1 : ℝ) = 1 * 1 * 1 := by ring
          _ ≤ (Real.exp 1 * (8 * (d : ℝ) ^ 3) ^ (d * (d * 2))) * β ^ (d * (d * 2)) :=
              mul_le_mul (mul_le_mul he1 hd8 zero_le_one (Real.exp_pos 1).le)
                hβp zero_le_one (by positivity)
      have hp1 : CK ^ T_ℓ.card ≤
          ((Real.exp 1 * (8 * (d : ℝ) ^ 3) ^ (d * (d * 2))) * β ^ (d * (d * 2))) ^ T_ℓ.card :=
        pow_le_pow_left₀ (by dsimp only [CK]; positivity) hCK1 T_ℓ.card
      have hp2 : ((Real.exp 1 * (8 * (d : ℝ) ^ 3) ^ (d * (d * 2))) *
            β ^ (d * (d * 2))) ^ T_ℓ.card ≤
          ((Real.exp 1 * (8 * (d : ℝ) ^ 3) ^ (d * (d * 2))) *
            β ^ (d * (d * 2))) ^ (8 : ℕ) :=
        pow_le_pow_right₀ hbase_ge1 (card_regActiveCoarseLinks_singleton_le_eight z₀)
      refine hp1.trans (hp2.trans_eq ?_)
      rw [mul_pow, ← pow_mul β, mul_comm (d * (d * 2)) 8]
    have hMS_le : ((M_nat : ℝ) ^ (d * (d * 2))) ^ Fintype.card (Subtype S) ≤
        (((6 * (d : ℝ)) ^ (d * (d * 2))) ^ (64 : ℕ)) * β ^ (64 * (d * (d * 2))) := by
      have h1 : (M_nat : ℝ) ^ (d * (d * 2)) ≤
          (6 * (d : ℝ)) ^ (d * (d * 2)) * β ^ (d * (d * 2)) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le _
      have hb_ge1 : 1 ≤ (6 * (d : ℝ)) ^ (d * (d * 2)) * β ^ (d * (d * 2)) := by
        have hd1' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        have h6 : (1 : ℝ) ≤ (6 * (d : ℝ)) ^ (d * (d * 2)) := one_le_pow₀ (by linarith)
        have hβp : (1 : ℝ) ≤ β ^ (d * (d * 2)) := one_le_pow₀ hβ1
        nlinarith
      have hp1 := pow_le_pow_left₀ (pow_nonneg (Nat.cast_nonneg _) _) h1
        (Fintype.card (Subtype S))
      have hp2 := pow_le_pow_right₀ hb_ge1 (card_regNonTreeLinkSet_singleton_le_64 hNf z₀)
      refine hp1.trans (hp2.trans_eq ?_)
      rw [mul_pow, ← pow_mul β, mul_comm (d * (d * 2)) 64]
    have htail_small : (192 * (d : ℝ)) *
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) (charPlaq G L.carrier.rep) a β S
          (A.indicator fun _ ↦ (1 : ℝ)) Vc U₀ ≤ (1 + Real.log β) / β := by
      have hprod_le : (192 * (d : ℝ)) *
          (θ_ratio * ((M_nat : ℝ) ^ (d * (d * 2))) ^ Fintype.card (Subtype S)) ≤ 1 / β := by
        dsimp only [θ_ratio]
        have hβ_pow : β ^ (8 * (d * (d * 2))) * β ^ (64 * (d * (d * 2))) =
            Real.exp (((72 * (d * (d * 2)) : ℕ) : ℝ) * Real.log β) := by
          rw [← pow_add, ← Real.rpow_natCast, Real.rpow_def_of_pos hβ_pos]
          congr 1
          push_cast; ring
        have hK_exp : K_poly ≤ Real.exp (max 0 (Real.log K_poly)) := by
          conv_lhs => rw [← Real.exp_log hK_pos]
          exact Real.exp_le_exp.mpr (le_max_right 0 (Real.log K_poly))
        have hcomb : (192 * (d : ℝ)) *
            (CK ^ T_ℓ.card * Real.exp (38528 - C_core * (1 + Real.log β)) *
              ((M_nat : ℝ) ^ (d * (d * 2))) ^ Fintype.card (Subtype S)) ≤
            K_poly * (β ^ (8 * (d * (d * 2))) * β ^ (64 * (d * (d * 2)))) *
              Real.exp (38528 - C_core * (1 + Real.log β)) := by
          have hm := mul_le_mul hCK_le hMS_le (by positivity) (by positivity)
          have hm2 := mul_le_mul_of_nonneg_left hm
            (mul_nonneg (by positivity : (0 : ℝ) ≤ 192 * (d : ℝ))
              (Real.exp_pos (38528 - C_core * (1 + Real.log β))).le)
          dsimp only [K_poly]
          linarith [hm2]
        refine hcomb.trans ?_
        rw [hβ_pow]
        calc K_poly * Real.exp (((72 * (d * (d * 2)) : ℕ) : ℝ) * Real.log β) *
              Real.exp (38528 - C_core * (1 + Real.log β))
            ≤ Real.exp (max 0 (Real.log K_poly)) *
              Real.exp (((72 * (d * (d * 2)) : ℕ) : ℝ) * Real.log β) *
              Real.exp (38528 - C_core * (1 + Real.log β)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hK_exp (Real.exp_pos _).le) (Real.exp_pos _).le
          _ = Real.exp (max 0 (Real.log K_poly) +
                ((72 * (d * (d * 2)) : ℕ) : ℝ) * Real.log β +
                (38528 - C_core * (1 + Real.log β))) := by
              rw [← Real.exp_add, ← Real.exp_add]
          _ ≤ Real.exp (-Real.log β) := by
              apply Real.exp_le_exp.mpr
              dsimp only [C_core]
              have hm0 : 0 ≤ max 0 (Real.log K_poly) := le_max_left 0 _
              have hd_nn : (0 : ℝ) ≤ ((d * (d * 2) : ℕ) : ℝ) := Nat.cast_nonneg _
              push_cast
              nlinarith [hlog_nn, hm0, hd_nn]
          _ = 1 / β := by rw [Real.exp_neg, Real.exp_log hβ_pos, one_div]
      calc (192 * (d : ℝ)) * stepSetCondExpect G (charPlaq G L.carrier.rep) a β S
              (A.indicator fun _ ↦ (1 : ℝ)) Vc U₀
          ≤ (192 * (d : ℝ)) *
              (θ_ratio * ((M_nat : ℝ) ^ (d * (d * 2))) ^ Fintype.card (Subtype S)) :=
            mul_le_mul_of_nonneg_left hdrw4 (by positivity)
        _ ≤ 1 / β := hprod_le
        _ ≤ (1 + Real.log β) / β :=
            div_le_div_of_nonneg_right (by linarith [hlog_nn]) hβ_pos.le
    -- Pointwise bound: `blockFineDeficitSum L z₀ W ≤ B_cut + (192 * d) * A.indicator 1 W`
    have hF_max : ∀ W : Link4D Nf → G, |blockFineDeficitSum L z₀ W| ≤ 192 * (d : ℝ) := by
      intro W
      have hnn : 0 ≤ blockFineDeficitSum L z₀ W :=
        Finset.sum_nonneg fun p _ ↦ plaqDeficit_nonneg_orws L.carrier.rep _
      rw [abs_of_nonneg hnn]
      calc blockFineDeficitSum L z₀ W
          ≤ ∑ _p ∈ cellPlaqFinset (Nf := Nf) z₀, (2 * (d : ℝ)) := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            have hab := abs_charPlaq_le_dim G L.carrier.rep (plaquetteHolonomy4D W p)
            linarith [(neg_le_abs (charPlaq G L.carrier.rep (plaquetteHolonomy4D W p))).trans hab]
        _ = ((cellPlaqFinset (Nf := Nf) z₀).card : ℝ) * (2 * (d : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 96 * (2 * (d : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_cellPlaqFinset_le_96 z₀)
              (by positivity)
        _ = 192 * (d : ℝ) := by ring
    have hpt_split : ∀ W : Link4D Nf → G,
        blockFineDeficitSum L z₀ W ≤
          B_cut + (192 * (d : ℝ)) * A.indicator (fun _ ↦ (1 : ℝ)) W := by
      intro W
      by_cases hW : W ∈ A
      · rw [Set.indicator_of_mem hW, mul_one]
        have hB_nn : 0 ≤ B_cut := by
          dsimp only [B_cut, C_core]
          positivity
        have hW_le : blockFineDeficitSum L z₀ W ≤ 192 * (d : ℝ) :=
          (le_abs_self _).trans (hF_max W)
        linarith
      · rw [Set.indicator_of_notMem hW, mul_zero, add_zero]
        exact not_lt.mp hW
    have hrhs_m : Measurable
        (fun W : Link4D Nf → G ↦
          B_cut + (192 * (d : ℝ)) * A.indicator (fun _ ↦ (1 : ℝ)) W) :=
      measurable_const.add (measurable_const.mul (measurable_const.indicator hA_meas))
    have hB_abs : ∀ W : Link4D Nf → G,
        |B_cut + (192 * (d : ℝ)) * A.indicator (fun _ ↦ (1 : ℝ)) W| ≤
          |B_cut| + 192 * (d : ℝ) := fun W ↦ by
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 192 * (d : ℝ))]
      by_cases hW : W ∈ A
      · rw [Set.indicator_of_mem hW, abs_one, mul_one]
      · rw [Set.indicator_of_notMem hW, abs_zero, mul_zero]; positivity
    unfold oneRungRefPickup
    have hmono := stepSetCondExpect_mono G hs a β S hF_cont.measurable hrhs_m
      hF_max hB_abs hpt_split Vc U₀
    have hlin : stepSetCondExpect G (Nf := Nf) (Nc := Nc) (charPlaq G L.carrier.rep) a β S
          (fun W ↦ B_cut + (192 * (d : ℝ)) * A.indicator (fun _ ↦ (1 : ℝ)) W) Vc U₀ =
        B_cut + (192 * (d : ℝ)) *
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) (charPlaq G L.carrier.rep) a β S
            (A.indicator fun _ ↦ (1 : ℝ)) Vc U₀ := by
      unfold stepSetCondExpect
      have hint1 := integrable_stepSet_of_measurable G hs a β S measurable_const
        (Bh := |B_cut|) (fun _ ↦ le_rfl) Vc U₀
      have hint2 := integrable_stepSet_of_measurable G hs a β S
        (h := fun W ↦ (192 * (d : ℝ)) * A.indicator (fun _ ↦ (1 : ℝ)) W)
        (measurable_const.mul (measurable_const.indicator hA_meas))
        (Bh := 192 * (d : ℝ)) (fun W ↦ by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 192 * (d : ℝ))]
          by_cases hW : W ∈ A <;> simp [hW]) Vc U₀
      have heq_int : (∫ u : Subtype S → G,
            stapledBlockKer G (charPlaq G L.carrier.rep) a (patchLinks S u U₀) Vc *
              wilsonBoltzmann4D (charPlaq G L.carrier.rep) β (patchLinks S u U₀) *
              (B_cut + (192 * (d : ℝ)) * A.indicator (fun _ ↦ (1 : ℝ)) (patchLinks S u U₀))
            ∂(Measure.pi fun _ : Subtype S ↦ probHaar G)) =
          (∫ u : Subtype S → G,
            stapledBlockKer G (charPlaq G L.carrier.rep) a (patchLinks S u U₀) Vc *
              wilsonBoltzmann4D (charPlaq G L.carrier.rep) β (patchLinks S u U₀) * B_cut
            ∂(Measure.pi fun _ : Subtype S ↦ probHaar G)) +
          (192 * (d : ℝ)) * (∫ u : Subtype S → G,
            stapledBlockKer G (charPlaq G L.carrier.rep) a (patchLinks S u U₀) Vc *
              wilsonBoltzmann4D (charPlaq G L.carrier.rep) β (patchLinks S u U₀) *
              A.indicator (fun _ ↦ (1 : ℝ)) (patchLinks S u U₀)
            ∂(Measure.pi fun _ : Subtype S ↦ probHaar G)) := by
        have hadd_fn : (fun u : Subtype S → G ↦
              stapledBlockKer G (charPlaq G L.carrier.rep) a (patchLinks S u U₀) Vc *
                wilsonBoltzmann4D (charPlaq G L.carrier.rep) β (patchLinks S u U₀) *
                (B_cut + (192 * (d : ℝ)) *
                  A.indicator (fun _ ↦ (1 : ℝ)) (patchLinks S u U₀))) =
            fun u : Subtype S → G ↦
              (stapledBlockKer G (charPlaq G L.carrier.rep) a (patchLinks S u U₀) Vc *
                wilsonBoltzmann4D (charPlaq G L.carrier.rep) β (patchLinks S u U₀) * B_cut) +
              (stapledBlockKer G (charPlaq G L.carrier.rep) a (patchLinks S u U₀) Vc *
                wilsonBoltzmann4D (charPlaq G L.carrier.rep) β (patchLinks S u U₀) *
                ((192 * (d : ℝ)) * A.indicator (fun _ ↦ (1 : ℝ)) (patchLinks S u U₀))) := by
          funext u; ring
        rw [hadd_fn, integral_add hint1 hint2]
        congr 1
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
        dsimp only; ring
      rw [heq_int, add_div, mul_div_assoc]
      congr 1
      have hconst := stepSetCondExpect_const G (Nf := Nf) (Nc := Nc) hs a β S B_cut Vc U₀
      exact hconst
    rw [hlin] at hmono
    dsimp only [B_cut] at hmono
    calc stepSetCondExpect G (charPlaq G L.carrier.rep) a β S
            (blockFineDeficitSum L z₀) Vc U₀
        ≤ (7 / 6 : ℝ) * D_ref + C_core * (1 + Real.log β) / β +
            (192 * (d : ℝ)) * stepSetCondExpect G (charPlaq G L.carrier.rep) a β S
              (A.indicator fun _ ↦ (1 : ℝ)) Vc U₀ := hmono
      _ ≤ (7 / 6 : ℝ) * D_ref + C_core * (1 + Real.log β) / β + (1 + Real.log β) / β :=
          add_le_add le_rfl htail_small
      _ = (7 / 6 : ℝ) * D_ref + (C_core + 1) * (1 + Real.log β) / β := by ring
  obtain ⟨_, _, hcol4, hT72⟩ :=
    canonicalFineField_plaqTouchesBlock_deficitSum_le L hNf z₀ Vc
  have hcol_nn : 0 ≤ coarseCollar1DeficitSum L z₀ Vc :=
    Finset.sum_nonneg fun z _ ↦ Finset.sum_nonneg fun pq _ ↦
      plaqDeficit_nonneg_orws L.carrier.rep _
  refine ⟨?_, ?_⟩
  · have h1 := hcore_bound (by positivity : 0 ≤ 4 * coarseCollar1DeficitSum L z₀ Vc) hcol4
    linarith [h1, hcol_nn]
  · intro T_plaq hT_nn hT_col
    have h2 := hcore_bound (by positivity : 0 ≤ 72 * T_plaq) (hT72 hT_nn hT_col)
    linarith [h2]

/-- **`ORWS2` (`multiRung_roughCoarse_dilution_to_threshold`).**
    Iterated `(7 / 8)` per-rung rough-coarse dilution reaches any target small-field threshold
    `0 < T_target` in a fixed finite number of rungs `m₀` depending only on `(B₀, T_target)` and
    independent of ladder height, coupling above the thermal floor, and torus side. -/
theorem multiRung_roughCoarse_dilution_to_threshold
    {B₀ T_target : ℝ} (_hB₀ : 0 ≤ B₀) (hT : 0 < T_target) :
    ∃ m₀ : ℕ,
      ∀ (T : ℕ → ℝ),
        T 0 ≤ B₀ →
        (∀ j : ℕ, T (j + 1) ≤ (7 / 8 : ℝ) * T j + T_target / 16) →
        ∀ k : ℕ, m₀ ≤ k → T k ≤ T_target := by
  have htend : Tendsto (fun m : ℕ ↦ (7 / 8 : ℝ) ^ m * (B₀ + 1)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num) (by norm_num : (7 / 8 : ℝ) < 1)).mul_const (B₀ + 1)
  have hev : ∀ᶠ m : ℕ in atTop, (7 / 8 : ℝ) ^ m * (B₀ + 1) < T_target / 2 :=
    htend.eventually (gt_mem_nhds (by linarith))
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨m₀, fun T hT0 hstep k hkm ↦ ?_⟩
  have hind : ∀ n : ℕ, T n ≤ (7 / 8 : ℝ) ^ n * B₀ + T_target / 2 := by
    intro n
    induction n with
    | zero =>
        rw [pow_zero, one_mul]
        linarith
    | succ j ih =>
        calc T (j + 1) ≤ (7 / 8 : ℝ) * T j + T_target / 16 := hstep j
          _ ≤ (7 / 8 : ℝ) * ((7 / 8 : ℝ) ^ j * B₀ + T_target / 2) + T_target / 16 := by
              linarith [mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 7 / 8)]
          _ = (7 / 8 : ℝ) ^ (j + 1) * B₀ + T_target / 2 := by rw [pow_succ]; ring
  have hk_lt := hm₀ k hkm
  have hB_le : (7 / 8 : ℝ) ^ k * B₀ ≤ (7 / 8 : ℝ) ^ k * (B₀ + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith [hind k, hk_lt, hB_le]

/-! ## Section 3 (`ORWS3`). Walsh-site characters, Abel summation, and two-level Walsh site -/

/-- **`ORWS3` (`walshBit`).**
    Single-level Walsh binary digit at axis `μ : Fin 4` and rung `j : ℕ`, with half-period `2^μ`
    and full period `2^(μ + 1) ≤ 16`. -/
def walshBit (μ : Fin 4) (j : ℕ) : Bool :=
  decide ((j / 2 ^ μ.1) % 2 = 1)

/-- **`ORWS3` (`walshCoordNat`).**
    `r`-bit integer coordinate assembled from `walshBit μ j` across rungs `j = 0 .. r - 1`. -/
def walshCoordNat (r : ℕ) (μ : Fin 4) : ℕ :=
  ∑ j ∈ Finset.range r, if walshBit μ j then 2 ^ j else 0

/-- **`ORWS3` (`walshSite`).**
    The Walsh fine site on `scaleBox4D r (cube4 M_c)` whose `μ`-th coordinate carries the
    `2^(μ + 1)`-periodic binary digits `walshBit μ j`. -/
def walshSite (M_c r : ℕ) : Site4D (scaleBox4D r (cube4 M_c)) :=
  fun μ ↦ (walshCoordNat r μ : ZMod (scaleBox4D r (cube4 M_c) μ))

/-- **`ORWS3` (`blockSignChar`).**
    Intra-block reflection sign character `∏_{μ ∈ S} (-1)^(b μ)` on `b : Fin 4 → Bool`. -/
def blockSignChar (S : Finset (Fin 4)) (b : Fin 4 → Bool) : ℝ :=
  ∏ μ ∈ S, if b μ then (-1 : ℝ) else 1

private def blockSignCharInt (S : Finset (Fin 4)) (b : Fin 4 → Bool) : ℤ :=
  ∏ μ ∈ S, if b μ then -1 else 1

private lemma blockSignCharInt_cast (S : Finset (Fin 4)) (b : Fin 4 → Bool) :
    ((blockSignCharInt S b : ℤ) : ℝ) = blockSignChar S b := by
  unfold blockSignCharInt blockSignChar
  push_cast
  refine Finset.prod_congr rfl fun μ _ ↦ ?_
  cases b μ <;> simp

private lemma walshBit_add_sixteen (μ : Fin 4) (j : ℕ) :
    walshBit μ (j + 16) = walshBit μ j := by
  fin_cases μ <;>
    (unfold walshBit; dsimp only; congr 1; apply propext; omega)

private def coordSignInt (inS : Bool) (bit : Bool) : ℤ :=
  if inS then (if bit then -1 else 1) else 1

private lemma blockSignCharInt_eq_prod_univ (S : Finset (Fin 4)) (b : Fin 4 → Bool) :
    blockSignCharInt S b = ∏ μ : Fin 4, coordSignInt (decide (μ ∈ S)) (b μ) := by
  unfold blockSignCharInt
  rw [← Finset.prod_subset (Finset.subset_univ S)]
  · refine Finset.prod_congr rfl fun μ hμ ↦ ?_
    simp [coordSignInt, hμ]
  · intro μ _ hnot
    simp [coordSignInt, hnot]

private lemma blockSignCharInt_eq_mul_four (S : Finset (Fin 4)) (b : Fin 4 → Bool) :
    blockSignCharInt S b =
      coordSignInt (decide (0 ∈ S)) (b 0) *
        coordSignInt (decide (1 ∈ S)) (b 1) *
        coordSignInt (decide (2 ∈ S)) (b 2) *
        coordSignInt (decide (3 ∈ S)) (b 3) := by
  rw [blockSignCharInt_eq_prod_univ, Fin.prod_univ_four]

private lemma nonempty_fin4_decide_or {S : Finset (Fin 4)} (hS : S.Nonempty) :
    decide (0 ∈ S) = true ∨ decide (1 ∈ S) = true ∨
      decide (2 ∈ S) = true ∨ decide (3 ∈ S) = true := by
  obtain ⟨μ, hμ⟩ := hS
  fin_cases μ
  · exact Or.inl (decide_eq_true hμ)
  · exact Or.inr (Or.inl (decide_eq_true hμ))
  · exact Or.inr (Or.inr (Or.inl (decide_eq_true hμ)))
  · exact Or.inr (Or.inr (Or.inr (decide_eq_true hμ)))

private lemma walshBool_period16_sum_eq_zero :
    ∀ (b₀ b₁ b₂ b₃ : Bool),
      (b₀ = true ∨ b₁ = true ∨ b₂ = true ∨ b₃ = true) →
      (∑ j : Fin 16,
        coordSignInt b₀ (walshBit 0 j.1) *
          coordSignInt b₁ (walshBit 1 j.1) *
          coordSignInt b₂ (walshBit 2 j.1) *
          coordSignInt b₃ (walshBit 3 j.1)) = 0 := by
  decide

private lemma walshBool_rem16_abs_le_eight :
    ∀ (b₀ b₁ b₂ b₃ : Bool),
      (b₀ = true ∨ b₁ = true ∨ b₂ = true ∨ b₃ = true) →
      ∀ r : Fin 16,
        |∑ j : Fin r.1,
          coordSignInt b₀ (walshBit 0 j.1) *
            coordSignInt b₁ (walshBit 1 j.1) *
            coordSignInt b₂ (walshBit 2 j.1) *
            coordSignInt b₃ (walshBit 3 j.1)| ≤ 8 := by
  decide

private lemma periodic_zeroSum_range_eq_mod {P : ℕ} (_hP : 0 < P) {f : ℕ → ℤ}
    (hper : ∀ j : ℕ, f (j + P) = f j)
    (hzero : (∑ j ∈ Finset.range P, f j) = 0) :
    ∀ n : ℕ, (∑ j ∈ Finset.range n, f j) = ∑ j ∈ Finset.range (n % P), f j := by
  have hstep : ∀ (q r : ℕ), (∑ j ∈ Finset.range (P * q + r), f j) =
      ∑ j ∈ Finset.range r, f j := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
        intro r
        have heq : P * (q + 1) + r = P + (P * q + r) := by ring
        rw [heq, Finset.sum_range_add, hzero, zero_add]
        have hsh : (∑ j ∈ Finset.range (P * q + r), f (P + j)) =
            ∑ j ∈ Finset.range (P * q + r), f j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [add_comm P j, hper j]
        rw [hsh, ih r]
  intro n
  conv_lhs => rw [← Nat.div_add_mod n P]
  exact hstep (n / P) (n % P)

/-- **`ORWS3` (`walshBit_signChar_sum_le_eight`).**
    Along `walshBit`, every non-empty intra-block sign character `S ⊆ Fin 4` has partial sums
    uniformly bounded by `8` across all rung counts `n : ℕ`. -/
theorem walshBit_signChar_sum_le_eight
    (S : Finset (Fin 4)) (hS : S.Nonempty) (n : ℕ) :
    |∑ j ∈ Finset.range n, blockSignChar S (fun μ ↦ walshBit μ j)| ≤ 8 := by
  have hor := nonempty_fin4_decide_or hS
  let f : ℕ → ℤ := fun j ↦ blockSignCharInt S (fun μ ↦ walshBit μ j)
  have hf_four : ∀ j : ℕ, f j =
      coordSignInt (decide (0 ∈ S)) (walshBit 0 j) *
        coordSignInt (decide (1 ∈ S)) (walshBit 1 j) *
        coordSignInt (decide (2 ∈ S)) (walshBit 2 j) *
        coordSignInt (decide (3 ∈ S)) (walshBit 3 j) :=
    fun j ↦ blockSignCharInt_eq_mul_four S (fun μ ↦ walshBit μ j)
  have hper : ∀ j : ℕ, f (j + 16) = f j := fun j ↦ by
    dsimp only [f]
    congr 1; funext μ; exact walshBit_add_sixteen μ j
  have hzero16 : (∑ j ∈ Finset.range 16, f j) = 0 := by
    rw [Finset.sum_range]
    simp_rw [hf_four]
    exact walshBool_period16_sum_eq_zero _ _ _ _ hor
  have hmod := periodic_zeroSum_range_eq_mod (by decide : 0 < 16) hper hzero16 n
  have hrem : |∑ j ∈ Finset.range (n % 16), f j| ≤ 8 := by
    rw [Finset.sum_range]
    simp_rw [hf_four]
    exact walshBool_rem16_abs_le_eight _ _ _ _ hor ⟨n % 16, Nat.mod_lt n (by decide)⟩
  have hcast : (∑ j ∈ Finset.range n, blockSignChar S (fun μ ↦ walshBit μ j)) =
      ((∑ j ∈ Finset.range n, f j : ℤ) : ℝ) := by
    push_cast
    exact Finset.sum_congr rfl fun j _ ↦ (blockSignCharInt_cast S _).symm
  rw [hcast, hmod, ← Int.cast_abs]
  exact_mod_cast hrem

private lemma abel_partial_sum_nondecreasing_weight_le
    (c w : ℕ → ℝ) {M_sum : ℝ} (hM_nn : 0 ≤ M_sum)
    (hA_le : ∀ m : ℕ, |∑ j ∈ Finset.range m, c j| ≤ M_sum) :
    ∀ k : ℕ, 0 ≤ w 0 → (∀ j < k, w j ≤ w (j + 1)) →
      |∑ j ∈ Finset.range (k + 1), c j * w j| ≤ 2 * M_sum * w k := by
  let A : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range m, c j
  have hA0 : A 0 = 0 := by simp [A]
  have hA_diff : ∀ j : ℕ, c j = A (j + 1) - A j := fun j ↦ by
    dsimp only [A]; rw [Finset.sum_range_succ]; ring
  have hid : ∀ k : ℕ, (∑ j ∈ Finset.range (k + 1), c j * w j) =
      A (k + 1) * w k - ∑ j ∈ Finset.range k, A (j + 1) * (w (j + 1) - w j) := by
    intro k
    induction k with
    | zero =>
        rw [Finset.range_one, Finset.sum_singleton, Finset.range_zero, Finset.sum_empty,
          sub_zero, hA_diff 0, hA0, sub_zero]
    | succ k ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ k, hA_diff (k + 1)]
        ring
  have htel_w : ∀ k : ℕ, (∑ j ∈ Finset.range k, (w (j + 1) - w j)) = w k - w 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  intro k hw0 hmono
  have hwk_nn : 0 ≤ w k := by
    induction k with
    | zero => exact hw0
    | succ m ih =>
        exact (ih (fun j hj ↦ hmono j (Nat.lt_succ_of_lt hj))).trans
          (hmono m (Nat.lt_succ_self m))
  rw [hid k]
  have htri : |A (k + 1) * w k - ∑ j ∈ Finset.range k, A (j + 1) * (w (j + 1) - w j)| ≤
      |A (k + 1) * w k| + |∑ j ∈ Finset.range k, A (j + 1) * (w (j + 1) - w j)| := by
    simpa only [sub_eq_add_neg, abs_neg] using
      abs_add_le (A (k + 1) * w k) (-(∑ j ∈ Finset.range k, A (j + 1) * (w (j + 1) - w j)))
  have h1 : |A (k + 1) * w k| ≤ M_sum * w k := by
    rw [abs_mul, abs_of_nonneg hwk_nn]
    exact mul_le_mul_of_nonneg_right (hA_le (k + 1)) hwk_nn
  have h2 : |∑ j ∈ Finset.range k, A (j + 1) * (w (j + 1) - w j)| ≤
      M_sum * (w k - w 0) := by
    calc |∑ j ∈ Finset.range k, A (j + 1) * (w (j + 1) - w j)|
        ≤ ∑ j ∈ Finset.range k, |A (j + 1) * (w (j + 1) - w j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range k, M_sum * (w (j + 1) - w j) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hdiff_nn : 0 ≤ w (j + 1) - w j :=
            sub_nonneg.mpr (hmono j (Finset.mem_range.mp hj))
          rw [abs_mul, abs_of_nonneg hdiff_nn]
          exact mul_le_mul_of_nonneg_right (hA_le (j + 1)) hdiff_nn
      _ = M_sum * ∑ j ∈ Finset.range k, (w (j + 1) - w j) := (Finset.mul_sum _ _ _).symm
      _ = M_sum * (w k - w 0) := by rw [htel_w k]
  linarith [htri, h1, h2, mul_nonneg hM_nn hw0]

/-- **`ORWS3` (`abel_summation_walsh_invBeta_le`).**
    Abel summation along a fine-to-coarse nonincreasing positive coupling sequence
    `β 0 ≥ β 1 ≥ … ≥ β (n - 1) > 0` bounds every non-empty Walsh sign-character `O(1 / β_j)` sum
    by `16 * |α| / β (n - 1)`. -/
theorem abel_summation_walsh_invBeta_le
    (S : Finset (Fin 4)) (hS : S.Nonempty) (α : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (β : ℕ → ℝ)
    (hβ_pos : 0 < β (n - 1))
    (hβ_antitone : ∀ j < n - 1, β (j + 1) ≤ β j) :
    |∑ j ∈ Finset.range n, blockSignChar S (fun μ ↦ walshBit μ j) * (α / β j)| ≤
      16 * |α| / β (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel] at hβ_pos hβ_antitone ⊢
  have hβ_all_pos : ∀ j ≤ k, 0 < β j := by
    intro j hj
    suffices hdesc : ∀ d : ℕ, d ≤ k → 0 < β (k - d) by
      have h1 := hdesc (k - j) (Nat.sub_le k j)
      rwa [Nat.sub_sub_self hj] at h1
    intro d
    induction d with
    | zero => intro _; simpa using hβ_pos
    | succ d ih =>
        intro hdk
        have hpos_prev := ih (Nat.le_of_succ_le hdk)
        have hsub : k - (d + 1) + 1 = k - d := by omega
        have hlt : k - (d + 1) < k := by omega
        have hle := hβ_antitone (k - (d + 1)) hlt
        rw [hsub] at hle
        exact lt_of_lt_of_le hpos_prev hle
  let c : ℕ → ℝ := fun j ↦ blockSignChar S (fun μ ↦ walshBit μ j)
  let w : ℕ → ℝ := fun j ↦ 1 / β j
  have hfac : (∑ j ∈ Finset.range (k + 1), c j * (α / β j)) =
      α * ∑ j ∈ Finset.range (k + 1), c j * w j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [w]; ring
  have hw0 : 0 ≤ w 0 := div_nonneg zero_le_one (hβ_all_pos 0 (Nat.zero_le k)).le
  have hw_mono : ∀ j < k, w j ≤ w (j + 1) := fun j hj ↦
    one_div_le_one_div_of_le (hβ_all_pos (j + 1) hj) (hβ_antitone j hj)
  have habel := abel_partial_sum_nondecreasing_weight_le c w (by norm_num : (0 : ℝ) ≤ 8)
    (walshBit_signChar_sum_le_eight S hS) k hw0 hw_mono
  rw [hfac, abs_mul]
  calc |α| * |∑ j ∈ Finset.range (k + 1), c j * w j|
      ≤ |α| * (2 * 8 * w k) := mul_le_mul_of_nonneg_left habel (abs_nonneg α)
    _ = 16 * |α| / β k := by dsimp only [w]; ring

/-- **`ORWS3` (`alignedZeroSite_signChar_sum_eq`).**
    At the aligned zero site (every binary digit `false` at every rung), every sign character
    takes value `+1` at every rung and accumulates linearly as `n`. -/
theorem alignedZeroSite_signChar_sum_eq (S : Finset (Fin 4)) (n : ℕ) :
    (∑ _j ∈ Finset.range n, blockSignChar S (fun _ ↦ false)) = (n : ℝ) := by
  have h1 : blockSignChar S (fun _ ↦ false) = 1 := by
    unfold blockSignChar
    simp
  simp [h1]

private def twoLevelPattern (q : Fin 8) (odd : Bool) : Bool :=
  match q.1 with
  | 0 => false
  | 1 => odd
  | 2 => true
  | 3 => !odd
  | 4 => false
  | 5 => !odd
  | 6 => true
  | _ => odd

/-- **`ORWS3` (`twoLevelWalshBit`).**
    Two-level de Bruijn Walsh binary digit at axis `μ : Fin 4` and rung `j : ℕ` with block length
    `2 * 8^μ` and full period `16 * 8^μ ≤ 8192`, cancelling all `255` non-empty consecutive-rung
    pair characters `(S₁, S₂) ≠ (∅, ∅)`. -/
def twoLevelWalshBit (μ : Fin 4) (j : ℕ) : Bool :=
  let L := 2 * 8 ^ μ.1
  twoLevelPattern ⟨(j / L) % 8, Nat.mod_lt _ (by decide)⟩ (decide (j % 2 = 1))

private lemma twoLevelPattern_eight_sum_interior :
    ∀ (b₁ b₂ odd : Bool), (b₁ = true ∨ b₂ = true) →
      (∑ q : Fin 8,
        coordSignInt b₁ (twoLevelPattern q odd) *
          coordSignInt b₂ (twoLevelPattern q (!odd))) = 0 := by
  decide

private lemma twoLevelPattern_eight_sum_boundary :
    ∀ (b₁ b₂ : Bool), (b₁ = true ∨ b₂ = true) →
      (∑ q : Fin 8,
        coordSignInt b₁ (twoLevelPattern q true) *
          coordSignInt b₂
            (twoLevelPattern ⟨(q.1 + 1) % 8, Nat.mod_lt _ (by decide)⟩ false)) = 0 := by
  decide

private lemma twoLevelWalshBit_lower_period {μ μ_star : Fin 4} (hlt : μ.1 < μ_star.1) (j : ℕ) :
    twoLevelWalshBit μ (j + 2 * 8 ^ μ_star.1) = twoLevelWalshBit μ j := by
  unfold twoLevelWalshBit
  dsimp only
  have hpar : (j + 2 * 8 ^ μ_star.1) % 2 = j % 2 :=
    Nat.add_mul_mod_self_left j 2 (8 ^ μ_star.1)
  rw [hpar]
  congr 1
  ext
  dsimp only
  revert hlt
  fin_cases μ_star <;> fin_cases μ <;> intro hlt <;>
    first
    | exact absurd hlt (by decide)
    | (dsimp only; omega)

private lemma twoLevelWalshBit_lower_period_mul {μ μ_star : Fin 4} (hlt : μ.1 < μ_star.1)
    (q j : ℕ) :
    twoLevelWalshBit μ (q * (2 * 8 ^ μ_star.1) + j) = twoLevelWalshBit μ j := by
  induction q with
  | zero => simp
  | succ q ih =>
      have heq : (q + 1) * (2 * 8 ^ μ_star.1) + j =
          (q * (2 * 8 ^ μ_star.1) + j) + 2 * 8 ^ μ_star.1 := by ring
      rw [heq, twoLevelWalshBit_lower_period hlt, ih]

private lemma blockSignChar_abs_eq_one (S : Finset (Fin 4)) (b : Fin 4 → Bool) :
    |blockSignChar S b| = 1 := by
  unfold blockSignChar
  rw [Finset.abs_prod]
  have h1 : ∀ μ ∈ S, |if b μ then (-1 : ℝ) else 1| = 1 := fun μ _ ↦ by
    cases b μ <;> norm_num
  rw [Finset.prod_congr rfl h1, Finset.prod_const_one]

/-- **`ORWS3` (`twoLevelPairSignChar_sum_le`).**
    Task A5 SWITCH two-level sign-character ceiling: along `twoLevelWalshBit`, every non-empty
    pair `(S₁, S₂)` (`S₁.Nonempty ∨ S₂.Nonempty`) of consecutive-rung sign characters has zero sum
    over `8192` rungs and partial sums uniformly bounded by `8192` across all `n : ℕ`. -/
theorem twoLevelPairSignChar_sum_le
    (S₁ S₂ : Finset (Fin 4)) (hS : S₁.Nonempty ∨ S₂.Nonempty) (n : ℕ) :
    |∑ j ∈ Finset.range n,
      blockSignChar S₁ (fun μ ↦ twoLevelWalshBit μ j) *
        blockSignChar S₂ (fun μ ↦ twoLevelWalshBit μ (j + 1))| ≤ 8192 := by
  have hU : (S₁ ∪ S₂).Nonempty := by
    rcases hS with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact ⟨x, Finset.mem_union_left _ hx⟩
    · exact ⟨x, Finset.mem_union_right _ hx⟩
  let μ_star : Fin 4 := (S₁ ∪ S₂).max' hU
  have hmax_le : ∀ μ ∈ S₁ ∪ S₂, μ ≤ μ_star := fun μ hμ ↦ Finset.le_max' (S₁ ∪ S₂) μ hμ
  have hstar_mem : μ_star ∈ S₁ ∪ S₂ := Finset.max'_mem (S₁ ∪ S₂) hU
  let L : ℕ := 2 * 8 ^ μ_star.1
  have hL_pos : 0 < L := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hL_even : L % 2 = 0 := by dsimp only [L]; omega
  have hL_mod : ∀ m k : ℕ, (m * L + k) % 2 = k % 2 := fun m k ↦ by
    dsimp only [L]
    rw [show m * (2 * 8 ^ μ_star.1) + k = k + 2 * (m * 8 ^ μ_star.1) by ring,
      Nat.add_mul_mod_self_left]
  let f : ℕ → ℤ := fun j ↦
    blockSignCharInt S₁ (fun μ ↦ twoLevelWalshBit μ j) *
      blockSignCharInt S₂ (fun μ ↦ twoLevelWalshBit μ (j + 1))
  have hf_prod : ∀ j : ℕ, f j =
      ∏ μ : Fin 4,
        (coordSignInt (decide (μ ∈ S₁)) (twoLevelWalshBit μ j) *
          coordSignInt (decide (μ ∈ S₂)) (twoLevelWalshBit μ (j + 1))) := fun j ↦ by
    dsimp only [f]
    rw [blockSignCharInt_eq_prod_univ, blockSignCharInt_eq_prod_univ, ← Finset.prod_mul_distrib]
  -- Every `8 * L` block sums to `0` by grouping `j = q * L + r` (`q < 8`, `r < L`)
  have h8L_zero : (∑ j ∈ Finset.range (8 * L), f j) = 0 := by
    have hbij : (∑ j ∈ Finset.range (8 * L), f j) =
        ∑ r ∈ Finset.range L, ∑ q : Fin 8, f (q.1 * L + r) := by
      let e : Fin 8 × Fin L ≃ Fin (8 * L) :=
        { toFun := fun p ↦ ⟨p.1.1 * L + p.2.1, by
            have h1 := p.1.2; have h2 := p.2.2; nlinarith⟩
          invFun := fun k ↦ (⟨k.1 / L, (Nat.div_lt_iff_lt_mul hL_pos).mpr k.2⟩,
            ⟨k.1 % L, Nat.mod_lt k.1 hL_pos⟩)
          left_inv := fun ⟨q, r⟩ ↦ by
            ext
            · dsimp only
              rw [add_comm, Nat.add_mul_div_right _ _ hL_pos, Nat.div_eq_of_lt r.2, zero_add]
            · dsimp only
              rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]
          right_inv := fun k ↦ by
            ext; dsimp only; rw [mul_comm, Nat.div_add_mod] }
      rw [Finset.sum_range, ← Equiv.sum_comp e (fun k : Fin (8 * L) ↦ f k.1),
        Fintype.sum_prod_type_right]
      rw [Finset.sum_range]
      rfl
    rw [hbij]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr_lt : r < L := Finset.mem_range.mp hr
    let lowProd : ℤ := ∏ μ ∈ Finset.univ.erase μ_star,
      (coordSignInt (decide (μ ∈ S₁)) (twoLevelWalshBit μ r) *
        coordSignInt (decide (μ ∈ S₂)) (twoLevelWalshBit μ (r + 1)))
    have hfactor : ∀ q : Fin 8, f (q.1 * L + r) =
        lowProd *
          (coordSignInt (decide (μ_star ∈ S₁)) (twoLevelWalshBit μ_star (q.1 * L + r)) *
            coordSignInt (decide (μ_star ∈ S₂))
              (twoLevelWalshBit μ_star (q.1 * L + r + 1))) := fun q ↦ by
      rw [hf_prod (q.1 * L + r), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ μ_star),
        mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun μ hμ_er ↦ ?_
      have hne : μ ≠ μ_star := (Finset.mem_erase.mp hμ_er).1
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · dsimp only [L]
        rw [twoLevelWalshBit_lower_period_mul hlt q.1 r,
          show q.1 * (2 * 8 ^ μ_star.1) + r + 1 = q.1 * (2 * 8 ^ μ_star.1) + (r + 1) by omega,
          twoLevelWalshBit_lower_period_mul hlt q.1 (r + 1)]
      · have hn1 : μ ∉ S₁ := fun h1 ↦
          not_le_of_gt hgt (hmax_le μ (Finset.mem_union_left _ h1))
        have hn2 : μ ∉ S₂ := fun h2 ↦
          not_le_of_gt hgt (hmax_le μ (Finset.mem_union_right _ h2))
        simp [coordSignInt, hn1, hn2]
    simp_rw [hfactor, ← Finset.mul_sum]
    suffices hq_zero : (∑ q : Fin 8,
        coordSignInt (decide (μ_star ∈ S₁)) (twoLevelWalshBit μ_star (q.1 * L + r)) *
          coordSignInt (decide (μ_star ∈ S₂))
            (twoLevelWalshBit μ_star (q.1 * L + r + 1))) = 0 by
      rw [hq_zero, mul_zero]
    have hb_or : decide (μ_star ∈ S₁) = true ∨ decide (μ_star ∈ S₂) = true := by
      rcases Finset.mem_union.mp hstar_mem with h1 | h2
      · exact Or.inl (decide_eq_true h1)
      · exact Or.inr (decide_eq_true h2)
    have hbit0 : ∀ q : Fin 8,
        twoLevelWalshBit μ_star (q.1 * L + r) = twoLevelPattern q (decide (r % 2 = 1)) :=
      fun q ↦ by
        unfold twoLevelWalshBit
        change twoLevelPattern ⟨((q.1 * L + r) / L) % 8, _⟩ (decide ((q.1 * L + r) % 2 = 1)) = _
        have hdiv : ((q.1 * L + r) / L) % 8 = q.1 := by
          rw [add_comm, Nat.add_mul_div_right _ _ hL_pos, Nat.div_eq_of_lt hr_lt, zero_add,
            Nat.mod_eq_of_lt q.2]
        have hpar : (q.1 * L + r) % 2 = r % 2 := hL_mod q.1 r
        rw [hpar]
        exact congrArg (fun idx ↦ twoLevelPattern idx _) (Fin.ext hdiv)
    by_cases hbd : r + 1 < L
    · have hbit1 : ∀ q : Fin 8,
          twoLevelWalshBit μ_star (q.1 * L + r + 1) =
            twoLevelPattern q (!decide (r % 2 = 1)) := fun q ↦ by
        unfold twoLevelWalshBit
        change twoLevelPattern ⟨((q.1 * L + (r + 1)) / L) % 8, _⟩
          (decide ((q.1 * L + (r + 1)) % 2 = 1)) = _
        have hdiv : ((q.1 * L + (r + 1)) / L) % 8 = q.1 := by
          rw [add_comm, Nat.add_mul_div_right _ _ hL_pos, Nat.div_eq_of_lt hbd, zero_add,
            Nat.mod_eq_of_lt q.2]
        have hpar : decide ((q.1 * L + (r + 1)) % 2 = 1) = !decide (r % 2 = 1) := by
          have h1 : (q.1 * L + (r + 1)) % 2 = (r + 1) % 2 := hL_mod q.1 (r + 1)
          rw [h1]
          rcases Nat.mod_two_eq_zero_or_one r with hr0 | hr1
          · have hr1' : (r + 1) % 2 = 1 := by omega
            simp [hr0, hr1']
          · have hr0' : (r + 1) % 2 = 0 := by omega
            simp [hr1, hr0']
        rw [hpar]
        exact congrArg (fun idx ↦ twoLevelPattern idx _) (Fin.ext hdiv)
      simp_rw [hbit0, hbit1]
      exact twoLevelPattern_eight_sum_interior _ _ _ hb_or
    · have hr_eq : r + 1 = L := by omega
      have hrodd : decide (r % 2 = 1) = true := by
        apply decide_eq_true
        omega
      have hbit1 : ∀ q : Fin 8,
          twoLevelWalshBit μ_star (q.1 * L + r + 1) =
            twoLevelPattern ⟨(q.1 + 1) % 8, Nat.mod_lt _ (by decide)⟩ false := fun q ↦ by
        have hmul : q.1 * L + r + 1 = (q.1 + 1) * L := by
          calc q.1 * L + r + 1 = q.1 * L + (r + 1) := by omega
            _ = q.1 * L + L := by rw [hr_eq]
            _ = (q.1 + 1) * L := by ring
        rw [hmul]
        unfold twoLevelWalshBit
        change twoLevelPattern ⟨(((q.1 + 1) * L) / L) % 8, _⟩
          (decide (((q.1 + 1) * L) % 2 = 1)) = _
        have hdiv : (((q.1 + 1) * L) / L) % 8 = (q.1 + 1) % 8 := by
          rw [Nat.mul_div_cancel _ hL_pos]
        have hpar : decide (((q.1 + 1) * L) % 2 = 1) = false := by
          have hm0 : ((q.1 + 1) * L) % 2 = 0 := by
            simpa using hL_mod (q.1 + 1) 0
          rw [hm0]; decide
        rw [hpar]
        exact congrArg (fun idx ↦ twoLevelPattern idx _) (Fin.ext hdiv)
      simp_rw [hbit0, hrodd, hbit1]
      exact twoLevelPattern_eight_sum_boundary _ _ hb_or
  -- Tile `8192 = (8 * L) * 8^(3 - μ_star.1)` using `8 * L`-shifted periodicity? Wait: `f` itself
  -- is `8192`-periodic, AND wait: is `f` `8 * L`-periodic?!
  -- Check! Every `μ ≤ μ_star` has period dividing `8 * L = 16 * 8^μ_star.1`, and every `μ > μ_star`
  -- has `μ ∉ S₁` and `μ ∉ S₂`, so `f (j + 8 * L) = f j` IDENTICALLY!!
  have hf_per_8L : ∀ j : ℕ, f (j + 8 * L) = f j := fun j ↦ by
    rw [hf_prod (j + 8 * L), hf_prod j]
    refine Finset.prod_congr rfl fun μ _ ↦ ?_
    rcases lt_trichotomy μ.1 μ_star.1 with hlt | heq | hgt
    · have hmul : j + 8 * L = 8 * (2 * 8 ^ μ_star.1) + j := by dsimp only [L]; ring
      have hmul1 : j + 8 * L + 1 = 8 * (2 * 8 ^ μ_star.1) + (j + 1) := by dsimp only [L]; ring
      rw [hmul1, twoLevelWalshBit_lower_period_mul hlt 8 (j + 1),
        hmul, twoLevelWalshBit_lower_period_mul hlt 8 j]
    · have hμ_eq : μ = μ_star := Fin.ext heq
      rw [hμ_eq]
      have hbit : ∀ k : ℕ, twoLevelWalshBit μ_star (k + 8 * L) = twoLevelWalshBit μ_star k :=
        fun k ↦ by
          unfold twoLevelWalshBit
          change twoLevelPattern ⟨((k + 8 * L) / L) % 8, _⟩ (decide ((k + 8 * L) % 2 = 1)) =
            twoLevelPattern ⟨(k / L) % 8, _⟩ (decide (k % 2 = 1))
          have hd : ((k + 8 * L) / L) % 8 = (k / L) % 8 := by
            rw [Nat.add_mul_div_right _ _ hL_pos, Nat.add_mod_right]
          have hp : (k + 8 * L) % 2 = k % 2 := by
            rw [add_comm k (8 * L)]
            exact hL_mod 8 k
          rw [hp]
          exact congrArg (fun idx ↦ twoLevelPattern idx _) (Fin.ext hd)
      rw [hbit j, show j + 8 * L + 1 = (j + 1) + 8 * L by omega, hbit (j + 1)]
    · have hn1 : μ ∉ S₁ := fun h1 ↦
        not_le_of_gt hgt (hmax_le μ (Finset.mem_union_left _ h1))
      have hn2 : μ ∉ S₂ := fun h2 ↦
        not_le_of_gt hgt (hmax_le μ (Finset.mem_union_right _ h2))
      simp [coordSignInt, hn1, hn2]
  have h8L_pos : 0 < 8 * L := Nat.mul_pos (by decide) hL_pos
  have h8L_le : 8 * L ≤ 8192 := by
    suffices hall : ∀ m : Fin 4, 8 * (2 * 8 ^ m.1) ≤ 8192 from hall μ_star
    intro m; fin_cases m <;> decide
  have hmod := periodic_zeroSum_range_eq_mod h8L_pos hf_per_8L h8L_zero n
  have hcast : (∑ j ∈ Finset.range n,
        blockSignChar S₁ (fun μ ↦ twoLevelWalshBit μ j) *
          blockSignChar S₂ (fun μ ↦ twoLevelWalshBit μ (j + 1))) =
      ((∑ j ∈ Finset.range n, f j : ℤ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [f]
    rw [Int.cast_mul, blockSignCharInt_cast, blockSignCharInt_cast]
  have hcast_rem : ((∑ j ∈ Finset.range (n % (8 * L)), f j : ℤ) : ℝ) =
      ∑ j ∈ Finset.range (n % (8 * L)),
        blockSignChar S₁ (fun μ ↦ twoLevelWalshBit μ j) *
          blockSignChar S₂ (fun μ ↦ twoLevelWalshBit μ (j + 1)) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [f]
    rw [Int.cast_mul, blockSignCharInt_cast, blockSignCharInt_cast]
  rw [hcast, hmod, hcast_rem]
  calc |∑ j ∈ Finset.range (n % (8 * L)),
          blockSignChar S₁ (fun μ ↦ twoLevelWalshBit μ j) *
            blockSignChar S₂ (fun μ ↦ twoLevelWalshBit μ (j + 1))|
      ≤ ∑ j ∈ Finset.range (n % (8 * L)),
          |blockSignChar S₁ (fun μ ↦ twoLevelWalshBit μ j) *
            blockSignChar S₂ (fun μ ↦ twoLevelWalshBit μ (j + 1))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ((n % (8 * L) : ℕ) : ℝ) := by
        have h1 : ∀ j : ℕ, |blockSignChar S₁ (fun μ ↦ twoLevelWalshBit μ j) *
            blockSignChar S₂ (fun μ ↦ twoLevelWalshBit μ (j + 1))| = 1 := fun j ↦ by
          rw [abs_mul, blockSignChar_abs_eq_one, blockSignChar_abs_eq_one, mul_one]
        simp [h1]
    _ ≤ (8 * L : ℕ) := by exact_mod_cast (Nat.mod_lt n h8L_pos).le
    _ ≤ 8192 := by exact_mod_cast h8L_le

/-! ## Section 4 (`ORWS4`). Any-site / Walsh-site pyramid transport and finish-line welds -/

private lemma continuous_shiftConfig_orws {G : Type*} [TopologicalSpace G] [MeasurableSpace G]
    {N : Fin 4 → ℕ} (v : Site4D N) :
    Continuous (shiftConfig (G := G) v) := by
  refine continuous_pi fun e ↦ ?_
  have hfun : (fun U : Link4D N → G ↦ shiftConfig (G := G) v U e) =
      fun U ↦ U (e.1 - v, e.2) := by
    funext U
    rcases e with ⟨x, μ⟩
    have hx : x = (x - v) + v := (sub_add_cancel x v).symm
    conv_lhs => rw [hx]
    exact Peristrophe.shiftConfig_apply (G := G) (N := N) v U (x - v) μ
  rw [hfun]
  exact continuous_apply (e.1 - v, e.2)

private lemma shiftConfig_neg_shiftConfig {G : Type*} [MeasurableSpace G] {N : Fin 4 → ℕ}
    (v : Site4D N) (W : Link4D N → G) :
    shiftConfig (-v) (shiftConfig v W) = W := by
  funext ⟨x, μ⟩
  have h1 := Peristrophe.shiftConfig_apply (G := G) (N := N) (-v) (shiftConfig v W) (x + v) μ
  have hxv : x + v + -v = x := add_neg_cancel_right x v
  rw [hxv] at h1
  rw [h1]
  exact Peristrophe.shiftConfig_apply (G := G) (N := N) v W x μ

/-- **`ORWS4` (`anySite_multiRung_pyramid_origin_annulusCondCentred_mgf`).**
    For any fine site `z_f : Site4D (scaleBox4D (r + 1) (cube4 M))` (including
    `walshSite M (r + 1)`), nested trajectory link sets `Q` and rung differences `d j` telescoping
    `pyrCondExpect` around `coarseProjSite (r + 1) z_f` for `ψ (castSite h z_f)` yield the origin
    `0` `softGoodExteriorEvent` `annulusCondCentred` exponential-moment bound
    `Real.exp 1 * (2 * Real.exp S_unif + 1)` on `ymExpect4D` via `BCT3`,
    `Peristrophe.ymExpect4D_shiftConfig`, `ballCondExpect_shift_site`, and `AWM7`. -/
theorem anySite_multiRung_pyramid_origin_annulusCondCentred_mgf
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    {M_base M r R' M' R : ℕ} [NeZero M] [NeZero M']
    (h : scaleBox4D (r + 1) (cube4 M) = cube4 M') (hR : 1 ≤ R)
    (hρ_lo : 2 ^ (r + 1) * (R' + 1) ≤ R + 1)
    (hρ_hi2 : R ≤ 2 ^ (r + 1) * (R' + 2))
    (hRp_hi : R' ≤ 2 * M_base + 1)
    (z_f : Site4D (scaleBox4D (r + 1) (cube4 M)))
    {ψ : Site4D (cube4 M') → (Link4D (cube4 M') → G) → ℝ}
    (hψ_cont : ∀ z, Continuous (ψ z))
    (hψ_shift : ∀ (x u : Site4D (cube4 M')) (U : Link4D (cube4 M') → G),
      ψ (x + u) (shiftConfig u U) = ψ x U)
    {c_R C_ann₀ B C_step ρ_pad : ℝ}
    (hcR : 0 < c_R) (hCann : 0 < C_ann₀)
    (hC : 0 ≤ C_step) (hρ0 : 0 ≤ ρ_pad) (hρ32 : ρ_pad ≤ 1 / 32)
    (hB : ∀ U, |ballCondExpect G s β₀ M' R 0 (ψ 0) U - fieldMean s β₀ (cube4 M') ψ| ≤ B)
    {χ : (Link4D (cube4 M') → G) → ℝ} (hχ : Continuous χ)
    (hχ0 : ∀ U, 0 ≤ χ U) (hχ1 : ∀ U, χ U ≤ 1)
    (hχ_ext : ∀ U₁ U₂ : Link4D (cube4 M') → G,
      (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' R 0 e → U₁ e = U₂ e) → χ U₁ = χ U₂)
    (Q : ℕ → TrajLink4D (cube4 M) (r + 1) → Prop) [∀ k, DecidablePred (Q k)]
    (hQ : ∀ k : ℕ, ∀ q : TrajLink4D (cube4 M) (r + 1), Q k q → Q (k + 1) q)
    (d : ℕ → (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) (r + 1) → G) → ℝ)
    (hd_cont : ∀ j < r + 1, Continuous (d j))
    (hd_off : ∀ j < r + 1, ∀ (V : Link4D (cube4 M) → G)
      (ω₁ ω₂ : TrajLink4D (cube4 M) (r + 1) → G),
      (∀ q : TrajLink4D (cube4 M) (r + 1), ¬ Q j q → ω₁ q = ω₂ q) →
      d j (V, ω₁) = d j (V, ω₂))
    (hχ_off_top : ∀ (V : Link4D (cube4 M) → G)
      (ω₁ ω₂ : TrajLink4D (cube4 M) (r + 1) → G),
      (∀ q : TrajLink4D (cube4 M) (r + 1), ¬ Q (r + 1) q → ω₁ q = ω₂ q) →
      χ (shiftConfig (-castSite h z_f) (castCfg h (towerTopConfig (r + 1)
        ((towerToTrajHomeomorph G (cube4 M) (r + 1)).symm (V, ω₁))))) =
      χ (shiftConfig (-castSite h z_f) (castCfg h (towerTopConfig (r + 1)
        ((towerToTrajHomeomorph G (cube4 M) (r + 1)).symm (V, ω₂))))))
    (htel_eq : ∀ p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) (r + 1) → G),
      pyrCondExpect G s aSeq β₀ M (r + 1) R' (coarseProjSite (r + 1) z_f)
          (fun U ↦ ψ (castSite h z_f) (castCfg h U)) p.1 p.2 -
        fieldMean s β₀ (cube4 M') ψ =
      ∑ j ∈ Finset.range (r + 1), d j p)
    (hstep_pos : ∀ j < r + 1, ∀ (V : Link4D (cube4 M) → G)
      (ω : TrajLink4D (cube4 M) (r + 1) → G),
      trajCondExpect G s aSeq β₀ (cube4 M) (r + 1) (Q (j + 1))
        (fun ω' ↦ Real.exp (((c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) * d j (V, ω'))) V ω ≤
      Real.exp (((c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
        (C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1))))
    (hstep_neg : ∀ j < r + 1, ∀ (V : Link4D (cube4 M) → G)
      (ω : TrajLink4D (cube4 M) (r + 1) → G),
      trajCondExpect G s aSeq β₀ (cube4 M) (r + 1) (Q (j + 1))
        (fun ω' ↦ Real.exp (-(((c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4)) * d j (V, ω'))) V ω ≤
      Real.exp (((c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
        (C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1)))) :
    let a := (c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4
    let S_unif := C_step * ((2 * M_base + 3 : ℕ) : ℝ) ^ 4 / (c_R * C_ann₀)
    ymExpect4D G s β₀ (cube4 M')
        ((softGoodExteriorEvent G s β₀ M' R 0 χ (1 / (a * B + 1))).indicator
          (fun U ↦ Real.exp (a * |annulusCondCentred G s β₀ M' R ψ 0 U|))) ≤
      Real.exp 1 * (2 * Real.exp S_unif + 1) ∧
    ymExpect4D G s β₀ (cube4 M')
        ((softGoodExteriorEvent G s β₀ M' R 0 χ (1 / (a * B + 1)))ᶜ.indicator
          (fun _ ↦ (1 : ℝ))) ≤
      (R : ℝ) * (a * B + 1) * ymExpect4D G s β₀ (cube4 M') (fun U ↦ 1 - χ U) := by
  intro a S_unif
  have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
  let z' : Site4D (cube4 M') := castSite h z_f
  let χ_z : (Link4D (cube4 M') → G) → ℝ := fun U ↦ χ (shiftConfig (-z') U)
  have hχz_c : Continuous χ_z := hχ.comp (continuous_shiftConfig_orws (-z'))
  have hχz0 : ∀ U, 0 ≤ χ_z U := fun U ↦ hχ0 _
  have hχz1 : ∀ U, χ_z U ≤ 1 := fun U ↦ hχ1 _
  have hχz_ext : ∀ U₁ U₂ : Link4D (cube4 M') → G,
      (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' R z' e → U₁ e = U₂ e) →
      χ_z U₁ = χ_z U₂ := by
    intro U₁ U₂ hext
    refine hχ_ext _ _ fun ⟨y, μ⟩ hnot0 ↦ ?_
    have hsh1 : shiftConfig (-z') U₁ (y, μ) = U₁ (y + z', μ) := by
      have h1 := Peristrophe.shiftConfig_apply (G := G) (N := cube4 M') (-z') U₁ (y + z') μ
      rwa [add_neg_cancel_right] at h1
    have hsh2 : shiftConfig (-z') U₂ (y, μ) = U₂ (y + z', μ) := by
      have h1 := Peristrophe.shiftConfig_apply (G := G) (N := cube4 M') (-z') U₂ (y + z') μ
      rwa [add_neg_cancel_right] at h1
    rw [hsh1, hsh2]
    refine hext (y + z', μ) fun hbz ↦ hnot0 ?_
    unfold ballLinkPred at hbz ⊢
    dsimp only at hbz ⊢
    have hdist := torusInfDist_add_right M' 0 y z'
    rw [zero_add] at hdist
    rwa [← hdist]
  let s_step : ℕ → ℝ := fun j ↦
    a * (C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1))
  have hS_sum : (∑ j ∈ Finset.range (r + 1), s_step j) ≤ S_unif := by
    dsimp only [s_step, a, S_unif]
    rw [← Finset.mul_sum]
    have hgeom := geom_sixteenth_rung_sum_mul_quartic_le_allIntegers hρ_hi2 hRp_hi hC hρ0 hρ32
    have hinv_nn : 0 ≤ (c_R * C_ann₀)⁻¹ := inv_nonneg.mpr (mul_pos hcR hCann).le
    calc ((c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            (∑ j ∈ Finset.range (r + 1),
              C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1))
        = (c_R * C_ann₀)⁻¹ *
            ((R : ℝ) ^ 4 * ∑ j ∈ Finset.range (r + 1),
              C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1)) := by ring
      _ ≤ (c_R * C_ann₀)⁻¹ * (C_step * ((2 * M_base + 3 : ℕ) : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left hgeom hinv_nn
      _ = C_step * ((2 * M_base + 3 : ℕ) : ℝ) ^ 4 / (c_R * C_ann₀) := by rw [inv_mul_eq_div]
  let G_ext : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) (r + 1) → G) → ℝ :=
    fun p ↦ χ_z (castCfg h (towerTopConfig (r + 1)
      ((towerToTrajHomeomorph G (cube4 M) (r + 1)).symm p)))
  have hcast_c : Continuous (castCfg (G := G) h) := continuous_castCfg h
  have htop_c : Continuous (towerTopConfig (G := G) (Nc := cube4 M) (r + 1)) := continuous_snd
  have hG_cont : Continuous G_ext :=
    hχz_c.comp (hcast_c.comp (htop_c.comp
      (towerToTrajHomeomorph G (cube4 M) (r + 1)).symm.continuous))
  have hG_nn : ∀ p, 0 ≤ G_ext p := fun _ ↦ hχz0 _
  have hG_le1 : iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
      (fun tr ↦ G_ext (towerToTrajHomeomorph G (cube4 M) (r + 1) tr)) ≤ 1 := by
    have hrew_G : (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦
          G_ext (towerToTrajHomeomorph G (cube4 M) (r + 1) tr)) =
      fun tr ↦ Set.univ.indicator (χ_z ∘ castCfg h) (towerTopConfig (r + 1) tr) := by
      funext tr
      dsimp only [G_ext]
      rw [(towerToTrajHomeomorph G (cube4 M) (r + 1)).symm_apply_apply tr, Set.indicator_univ]
      rfl
    rw [hrew_G, iterTowerExpect4D_indicator_topConfig_eq_ymExpect4D G hs aSeq β₀ (cube4 M)
      (r + 1) MeasurableSet.univ (hχz_c.comp hcast_c)]
    unfold ymExpect4D wilsonPartition4D
    have hW_c : Continuous (wilsonBoltzmann4D s β₀ (N := scaleBox4D (r + 1) (cube4 M))) :=
      continuous_wilsonBoltzmann4D G hs β₀
    have hW_nn : ∀ U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G,
        0 ≤ wilsonBoltzmann4D s β₀ U := fun _ ↦ (Real.exp_pos _).le
    have hF_c : Continuous (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦
        Set.univ.indicator (χ_z ∘ castCfg h) U) := by
      simpa only [Set.indicator_univ] using hχz_c.comp hcast_c
    refine div_le_one_of_le₀
      (integral_mono
        ((hW_c.mul hF_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hW_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun U ↦ by
          rw [Set.indicator_univ, Function.comp_apply]
          exact (mul_le_mul_of_nonneg_left (hχz1 _) (hW_nn U)).trans_eq (mul_one _)))
      (integral_nonneg hW_nn)
  have hbot_eq : ∀ (k : ℕ) (tr : ScaleTower4D G (cube4 M) k),
      (towerToTrajHomeomorph G (cube4 M) k tr).1 = towerBotConfig k tr := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ n ih => intro p; exact ih p.1
  have hpyr_sign : ∀ sgn : ℝ,
      (∀ j < r + 1, ∀ (V : Link4D (cube4 M) → G) (ω : TrajLink4D (cube4 M) (r + 1) → G),
        trajCondExpect G s aSeq β₀ (cube4 M) (r + 1) (Q (j + 1))
          (fun ω' ↦ Real.exp (sgn * d j (V, ω'))) V ω ≤ Real.exp (s_step j)) →
      iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ_z (castCfg h (towerTopConfig (r + 1) tr)) *
          Real.exp (sgn * (pyrCondExpect G s aSeq β₀ M (r + 1) R' (coarseProjSite (r + 1) z_f)
            (fun U ↦ ψ z' (castCfg h U)) (towerBotConfig (r + 1) tr)
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 -
              fieldMean s β₀ (cube4 M') ψ))) ≤ Real.exp S_unif := by
    intro sgn hstep_sgn
    have htel := iterTowerExpect4D_exp_telescope_of_nestedLinkSets_le
      G hs aSeq β₀ (cube4 M) (r + 1) Q hQ (r + 1) sgn d s_step
      hd_cont hd_off hstep_sgn hG_cont hG_nn hχ_off_top
    have hfn_eq : (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦
          χ_z (castCfg h (towerTopConfig (r + 1) tr)) *
            Real.exp (sgn * (pyrCondExpect G s aSeq β₀ M (r + 1) R' (coarseProjSite (r + 1) z_f)
              (fun U ↦ ψ z' (castCfg h U)) (towerBotConfig (r + 1) tr)
              (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 -
                fieldMean s β₀ (cube4 M') ψ))) =
        fun tr ↦
          let p := towerToTrajHomeomorph G (cube4 M) (r + 1) tr
          G_ext p * Real.exp (sgn * ∑ j ∈ Finset.range (r + 1), d j p) := by
      funext tr
      dsimp only [G_ext, z']
      rw [(towerToTrajHomeomorph G (cube4 M) (r + 1)).symm_apply_apply tr,
        ← hbot_eq (r + 1) tr, htel_eq (towerToTrajHomeomorph G (cube4 M) (r + 1) tr)]
    rw [hfn_eq]
    calc iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1) _
        ≤ Real.exp (∑ j ∈ Finset.range (r + 1), s_step j) *
            iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
              (fun tr ↦ G_ext (towerToTrajHomeomorph G (cube4 M) (r + 1) tr)) := htel
      _ ≤ Real.exp (∑ j ∈ Finset.range (r + 1), s_step j) * 1 :=
          mul_le_mul_of_nonneg_left hG_le1 (Real.exp_pos _).le
      _ = Real.exp (∑ j ∈ Finset.range (r + 1), s_step j) := mul_one _
      _ ≤ Real.exp S_unif := Real.exp_le_exp.mpr hS_sum
  have hbct3 := ymExpect4D_weight_mul_exp_abs_ballCondExpect_le_iterTowerExpect4D_pyrCondExpect
    G hs aSeq β₀ h z_f hρ_lo (hψ_cont z') hχz_c hχz0 hχz_ext a (fieldMean s β₀ (cube4 M') ψ)
  have hsingle_z : ymExpect4D G s β₀ (cube4 M')
      (fun U ↦ χ_z U * Real.exp (a * |ballCondExpect G s β₀ M' R z' (ψ z') U -
        fieldMean s β₀ (cube4 M') ψ|)) ≤ 2 * Real.exp S_unif :=
    (hbct3.trans (add_le_add (hpyr_sign a hstep_pos) (hpyr_sign (-a) hstep_neg))).trans_eq
      (two_mul _).symm
  have hshift_eq : ymExpect4D G s β₀ (cube4 M')
        (fun W ↦ χ W * Real.exp (a * |ballCondExpect G s β₀ M' R 0 (ψ 0) W -
          fieldMean s β₀ (cube4 M') ψ|)) =
      ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ χ_z U * Real.exp (a * |ballCondExpect G s β₀ M' R z' (ψ z') U -
          fieldMean s β₀ (cube4 M') ψ|)) := by
    rw [← Peristrophe.ymExpect4D_shiftConfig (G := G) (N := cube4 M') s β₀ z'
      (fun U ↦ χ_z U * Real.exp (a * |ballCondExpect G s β₀ M' R z' (ψ z') U -
        fieldMean s β₀ (cube4 M') ψ|))]
    congr 1
    funext W
    have h1 : χ_z (shiftConfig z' W) = χ W := by
      dsimp only [χ_z]
      rw [shiftConfig_neg_shiftConfig]
    have h2 : ballCondExpect G s β₀ M' R z' (ψ z') (shiftConfig z' W) =
        ballCondExpect G s β₀ M' R 0 (ψ 0) W := by
      have hsh := ballCondExpect_shift_site G s β₀ (r := R) 0 z' ψ hψ_shift W
      simpa only [zero_add] using hsh
    rw [h1, h2]
  have hsingle_0 : ymExpect4D G s β₀ (cube4 M')
      (fun W ↦ χ W * Real.exp (a * |ballCondExpect G s β₀ M' R 0 (ψ 0) W -
        fieldMean s β₀ (cube4 M') ψ|)) ≤ 2 * Real.exp S_unif :=
    hshift_eq.trans_le hsingle_z
  have hawm := ymExpect4D_annulusCondCentred_mgf_and_compl_of_softSingleBall G hs β₀ hR
    (0 : Site4D (cube4 M')) (hψ_cont 0) ha_nn hB hχ hχ0 hχ1 hsingle_0
  exact ⟨hawm.2.1, hawm.2.2⟩

/-- **`ORWS4` (`WalshRungTermsUVWindowHyp`).**
    Walsh-site counterpart of `RungTermsUVWindowHyp` (`FRT2`, Root 967): telescopes `pyrCondExpect`
    around `coarseProjSite (r + 1) (walshSite M_c (r + 1))` for the cell field at
    `castSite h (walshSite M_c (r + 1))`, eliminating aligned-origin `O(1 / β_j)` accumulation. -/
def WalshRungTermsUVWindowHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (C_ann₀ C_step ρ_pad δ_uv ε₀ : ℝ) (R_small M_base : ℕ),
    1 ≤ C_ann₀ ∧ 2 * (R_small : ℝ) ^ 4 / F_sc.c_R ≤ C_ann₀ ∧
    0 ≤ C_step ∧ 0 ≤ ρ_pad ∧ ρ_pad ≤ 1 / 32 ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
    ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      R_small < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∃ (M_c r R' : ℕ) (_ : NeZero M_c) (aSeq : ℕ → ℝ)
        (h : scaleBox4D (r + 1) (cube4 M_c) = cube4 (twoLoopTorusSide M₁ K m))
        (Q : ℕ → TrajLink4D (cube4 M_c) (r + 1) → Prop) (_ : ∀ k, DecidablePred (Q k))
        (d : ℕ → (Link4D (cube4 M_c) → G_sc) × (TrajLink4D (cube4 M_c) (r + 1) → G_sc) → ℝ),
        let z_w := walshSite M_c (r + 1)
        let z_t := castSite h z_w
        2 ^ (r + 1) * (R' + 1) ≤ R + 1 ∧
        R ≤ 2 ^ (r + 1) * (R' + 2) ∧
        R' ≤ 2 * M_base + 1 ∧
        (∀ k : ℕ, ∀ q : TrajLink4D (cube4 M_c) (r + 1), Q k q → Q (k + 1) q) ∧
        (∀ j < r + 1, Continuous (d j)) ∧
        (∀ j < r + 1, ∀ (V : Link4D (cube4 M_c) → G_sc)
          (ω₁ ω₂ : TrajLink4D (cube4 M_c) (r + 1) → G_sc),
          (∀ q : TrajLink4D (cube4 M_c) (r + 1), ¬ Q j q → ω₁ q = ω₂ q) →
          d j (V, ω₁) = d j (V, ω₂)) ∧
        (∀ (V : Link4D (cube4 M_c) → G_sc)
          (ω₁ ω₂ : TrajLink4D (cube4 M_c) (r + 1) → G_sc),
          (∀ q : TrajLink4D (cube4 M_c) (r + 1), ¬ Q (r + 1) q → ω₁ q = ω₂ q) →
          bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R
            (shiftConfig (-z_t) (castCfg h (towerTopConfig (r + 1)
              ((towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1)).symm (V, ω₁))))) =
          bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R
            (shiftConfig (-z_t) (castCfg h (towerTopConfig (r + 1)
              ((towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1)).symm (V, ω₂)))))) ∧
        (∀ p : (Link4D (cube4 M_c) → G_sc) × (TrajLink4D (cube4 M_c) (r + 1) → G_sc),
          pyrCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) M_c (r + 1) R'
              (coarseProjSite (r + 1) z_w)
              (fun U ↦ plaqCubeCellField F_sc.wilsonPlaq z_t (castCfg h U)) p.1 p.2 -
            fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (plaqCubeCellField F_sc.wilsonPlaq) =
          ∑ j ∈ Finset.range (r + 1), d j p) ∧
        (∀ j < r + 1, ∀ (V : Link4D (cube4 M_c) → G_sc)
          (ω : TrajLink4D (cube4 M_c) (r + 1) → G_sc),
          trajCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1) (Q (j + 1))
            (fun ω' ↦ Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) * d j (V, ω'))) V ω ≤
          Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            (C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1)))) ∧
        (∀ j < r + 1, ∀ (V : Link4D (cube4 M_c) → G_sc)
          (ω : TrajLink4D (cube4 M_c) (r + 1) → G_sc),
          trajCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1) (Q (j + 1))
            (fun ω' ↦ Real.exp (-((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) * d j (V, ω'))) V ω ≤
          Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            (C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1))))

/-- **`ORWS4` (`WalshRungTermsAlongReadSchedulesHyp`).**
    `WalshRungTermsUVWindowHyp` along every `ColdReadSchedule` read by Root 961 and Root 972. -/
def WalshRungTermsAlongReadSchedulesHyp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₀ : ℕ) : Prop :=
  ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
    Tendsto K atTop atTop → ColdReadSchedule L F_sc M₀ M₁ β_sc →
    WalshRungTermsUVWindowHyp F_sc ℓ_conf M₁ K β_sc

private lemma faithful_ballCondExpect_sub_fieldMean_le_two_orws
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (β : ℝ) {M' : ℕ} [NeZero M'] (r : ℕ) (z : Site4D (cube4 M'))
    (U : Link4D (cube4 M') → G_sc) :
    |ballCondExpect G_sc F_sc.wilsonPlaq β M' r z
        (plaqCubeCellField F_sc.wilsonPlaq z) U -
      fieldMean F_sc.wilsonPlaq β (cube4 M') (plaqCubeCellField F_sc.wilsonPlaq)| ≤ 2 := by
  have hs : Continuous F_sc.wilsonPlaq := F_sc.continuous_wilsonPlaq
  have hd_pos : 0 < d_sc := lt_of_lt_of_le (by decide : 0 < 2) F_sc.two_le_dim
  have hcell : ∀ (x : Site4D (cube4 M')) (W : Link4D (cube4 M') → G_sc),
      |plaqCubeCellField F_sc.wilsonPlaq x W| ≤ 1 := by
    intro x W
    refine abs_plaqCubeCellField_le F_sc.wilsonPlaq (fun u ↦ ?_) ?_ x W
    · change |charPlaq G_sc F_sc.rep u| ≤ charPlaq G_sc F_sc.rep 1
      rw [charPlaq_one_dim F_sc.rep]
      exact abs_charPlaq_le_dim G_sc F_sc.rep u
    · change 0 < charPlaq G_sc F_sc.rep 1
      rw [charPlaq_one_dim F_sc.rep]
      exact Nat.cast_pos.mpr hd_pos
  have hψz : Continuous (plaqCubeCellField F_sc.wilsonPlaq z) :=
    continuous_plaqCubeCellField hs z
  have hball_le1 : |ballCondExpect G_sc F_sc.wilsonPlaq β M' r z
      (plaqCubeCellField F_sc.wilsonPlaq z) U| ≤ 1 := by
    refine (abs_ballCondExpect_le_ballCondExpect_abs G_sc hs β z hψz U).trans ?_
    have hm := ballCondExpect_mono G_sc hs β (r := r) z hψz.abs
      (continuous_const : Continuous fun _ : Link4D (cube4 M') → G_sc ↦ (1 : ℝ))
      (fun W ↦ hcell z W) U
    have hc1 : ballCondExpect G_sc F_sc.wilsonPlaq β M' r z
        (fun _ ↦ (1 : ℝ)) U = 1 := by
      have ha := ballCondExpect_affine G_sc hs β (r := r) z
        (continuous_const : Continuous fun _ : Link4D (cube4 M') → G_sc ↦ (0 : ℝ)) 1 0 U
      simpa using ha
    exact hm.trans_eq hc1
  have hmean_le1 :
      |fieldMean F_sc.wilsonPlaq β (cube4 M') (plaqCubeCellField F_sc.wilsonPlaq)| ≤ 1 := by
    unfold fieldMean ymExpect4D
    have hZ_pos := wilsonPartition4D_pos G_sc hs β (cube4 M')
    have hW_c := continuous_wilsonBoltzmann4D G_sc (N := cube4 M') hs β
    have hψ0 := continuous_plaqCubeCellField hs (0 : Site4D (cube4 M'))
    rw [abs_div, abs_of_pos hZ_pos, div_le_one hZ_pos]
    calc |∫ W, wilsonBoltzmann4D F_sc.wilsonPlaq β W *
            plaqCubeCellField F_sc.wilsonPlaq 0 W ∂(linkHaar4D G_sc (cube4 M'))|
        ≤ ∫ W, |wilsonBoltzmann4D F_sc.wilsonPlaq β W *
            plaqCubeCellField F_sc.wilsonPlaq 0 W| ∂(linkHaar4D G_sc (cube4 M')) := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun W : Link4D (cube4 M') → G_sc ↦
              wilsonBoltzmann4D F_sc.wilsonPlaq β W * plaqCubeCellField F_sc.wilsonPlaq 0 W)
      _ ≤ ∫ W, wilsonBoltzmann4D F_sc.wilsonPlaq β W ∂(linkHaar4D G_sc (cube4 M')) := by
          refine integral_mono
            (((hW_c.mul hψ0).abs).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            (hW_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            fun W ↦ ?_
          rw [abs_mul, abs_of_pos (wilsonBoltzmann4D_pos F_sc.wilsonPlaq β W)]
          exact mul_le_of_le_one_right (wilsonBoltzmann4D_pos F_sc.wilsonPlaq β W).le (hcell 0 W)
      _ = wilsonPartition4D G_sc F_sc.wilsonPlaq β (cube4 M') := rfl
  have habs_sub : ∀ u v : ℝ, |u - v| ≤ |u| + |v| := fun u v ↦ by
    simpa [sub_eq_add_neg] using abs_add_le u (-v)
  exact (habs_sub _ _).trans (by linarith [hball_le1, hmean_le1])

private lemma uvWindow_mgf_and_compl_of_walshRungTerms
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (hwalsh : WalshRungTermsUVWindowHyp F_sc ℓ_conf M₁ K β_sc) :
    ∃ (C_ann₀ M_ann₀ C_lf_b δ_uv : ℝ)
      (G_good : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc)),
      1 ≤ C_ann₀ ∧ 1 ≤ M_ann₀ ∧ 0 < C_lf_b ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧
      (∀ (m R : ℕ), MeasurableSet (G_good m R)) ∧
      (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (Set.indicator (G_good m R)
            (fun U ↦ Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
              |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
                (plaqCubeCellField F_sc.wilsonPlaq) 0 U|))) ≤ M_ann₀) ∧
      (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (Set.indicator (G_good m R)ᶜ (fun _ ↦ (1 : ℝ))) ≤
          C_lf_b * Real.exp (-(kappaBanachUV * (R : ℝ)))) := by
  obtain ⟨C_ann₀, C_step, ρ_pad, δ_uv, ε₀, R_small, M_base, hC₀, hC_small, hC, hρ0, hρ32,
    huv_pos, huv_le1, hε₀, hev⟩ := hwalsh
  have hs : Continuous F_sc.wilsonPlaq := F_sc.continuous_wilsonPlaq
  have hcR_pos : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hC_pos : 0 < C_ann₀ := lt_of_lt_of_le zero_lt_one hC₀
  let M₁_pyr : ℝ := Real.exp (C_step * ((2 * M_base + 3 : ℕ) : ℝ) ^ 4 / (F_sc.c_R * C_ann₀))
  have hM_nn : 0 ≤ M₁_pyr := (Real.exp_pos _).le
  obtain ⟨C_lf_bottle, hClf_pos, htail_ev⟩ :=
    bottleneckSpanBump4D_softGoodExterior_compl_uvWindow_le F_sc hε₀ hC₀ (M₁ := M₁) K hβ_top
  let G_good : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) :=
    fun m R ↦
      let N_m := twoLoopTorusSide M₁ K m
      haveI : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let a := (F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4
      softGoodExteriorEvent G_sc F_sc.wilsonPlaq (β_sc m) N_m R 0
        (bottleneckSpanBump4D F_sc ε₀ N_m R) (1 / (a * 2 + 1))
  have hG_meas : ∀ (m R : ℕ), MeasurableSet (G_good m R) := fun m R ↦ by
    set N_m := twoLoopTorusSide M₁ K m
    have : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    exact measurableSet_softGoodExteriorEvent G_sc hs (β_sc m) R 0
      (bottleneckSpanBump4D_laws F_sc hε₀ N_m R).1 _
  have h1_le_M : 1 ≤ Real.exp 1 * (2 * M₁_pyr + 1) := by
    have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    nlinarith [hM_nn]
  refine ⟨C_ann₀, Real.exp 1 * (2 * M₁_pyr + 1), C_lf_bottle, δ_uv, G_good,
    hC₀, h1_le_M, hClf_pos, huv_pos, huv_le1, hG_meas, ?_, ?_⟩
  · filter_upwards [hev] with m hm R hR1 huv
    set N_m := twoLoopTorusSide M₁ K m
    have : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    by_cases hle : R ≤ R_small
    · have hsm := (smallRadius_annulusCondCentred_exp_le F_sc (β_sc m) hR1 hle hC_pos hC_small
        (hG_meas m R)).2
      have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
      nlinarith [hM_nn]
    · have hgt : R_small < R := not_le.mp hle
      obtain ⟨M_c, r, R', hMc_nz, aSeq, hsc, Q, hQdec, d, hρ_lo, hρ_hi, hRp, hQ, hd_cont, hd_off,
        hχ_off, htel, hstep_pos, hstep_neg⟩ := hm R hgt huv
      have : NeZero M_c := hMc_nz
      let _instQ : ∀ k, DecidablePred (Q k) := hQdec
      obtain ⟨hχ_c, hχ_bd, hχ_ext, _, _⟩ := bottleneckSpanBump4D_laws F_sc hε₀ N_m R
      exact (anySite_multiRung_pyramid_origin_annulusCondCentred_mgf G_sc hs aSeq (β_sc m)
        (M_base := M_base) hsc hR1 hρ_lo hρ_hi hRp (walshSite M_c (r + 1))
        (fun z ↦ continuous_plaqCubeCellField hs z)
        (fun x u U ↦ plaqCubeCellField_shift F_sc.wilsonPlaq x u U)
        hcR_pos hC_pos hC hρ0 hρ32
        (fun U ↦ faithful_ballCondExpect_sub_fieldMean_le_two_orws F_sc (β_sc m) R 0 U)
        hχ_c (fun U ↦ (hχ_bd U).1) (fun U ↦ (hχ_bd U).2) hχ_ext
        Q hQ d hd_cont hd_off hχ_off htel hstep_pos hstep_neg).1
  · filter_upwards [htail_ev] with m htail R hR1
    set N_m := twoLoopTorusSide M₁ K m
    have : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    set a : ℝ := (F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4
    have ha : 0 ≤ a := mul_nonneg (inv_nonneg.mpr (mul_nonneg hcR_pos.le hC_pos.le))
      (pow_nonneg (Nat.cast_nonneg R) 4)
    have ht_pos : 0 < 1 / (a * 2 + 1) := div_pos zero_lt_one (by linarith [ha])
    obtain ⟨hχ_c, hχ_bd, _, _, _⟩ := bottleneckSpanBump4D_laws F_sc hε₀ N_m R
    have hcompl := ymExpect4D_indicator_compl_softGoodExteriorEvent_le G_sc hs (β_sc m) R 0
      hχ_c (fun U ↦ (hχ_bd U).2) ht_pos
    have hdiv_eq : (R : ℝ) / (1 / (a * 2 + 1)) = (R : ℝ) * (a * 2 + 1) := by
      rw [div_eq_mul_inv, one_div, inv_inv]
    change ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
      ((softGoodExteriorEvent G_sc F_sc.wilsonPlaq (β_sc m) N_m R 0
        (bottleneckSpanBump4D F_sc ε₀ N_m R) (1 / (a * 2 + 1)))ᶜ.indicator
          fun _ ↦ (1 : ℝ)) ≤
      C_lf_bottle * Real.exp (-(kappaBanachUV * (R : ℝ)))
    exact (hcompl.trans_eq (by rw [hdiv_eq])).trans (htail R hR1)

private lemma clayCompleteFourStructures_of_lastCold_twoLoopLaw_and_walshRungTerms
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (htend_lc : Tendsto (dyadicLastColdSchedule G L M₀) atTop atTop)
    {Λ : ℝ} (hΛ_pos : 0 < Λ)
    (hhasymp : Tendsto
      (fun m : ℕ ↦
        dyadicLastColdSchedule G L M₀ m /
            (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).c_R -
          (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m)) -
          (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
            Real.log (Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m))))
      atTop (𝓝 0))
    (hwalsh :
      WalshRungTermsAlongReadSchedulesHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀)
    (hUrsHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetCondPlanarSquareBoxHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ M₁ K β_sc)
    (hmidHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetFiniteModeO4MidpointHyp
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hmatchHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetLogSubgridTwoLoopCoarseHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hfb3B_tl : ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
      {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ),
      Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      ∀ (β_cross : ℝ) (δβ_G : ℕ → ℝ),
        2 * oneLoopBetaSlope4D G L ≤ β_cross →
        (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) →
        Tendsto δβ_G atTop (𝓝 0) →
        (∀ m : ℕ, swapDefect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ_G m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
          (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith ℓ_conf M₁ K
          (twoLoopBetaSchedule G L β_cross δβ_G))
    (hfb3B_lc : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀ K
        (dyadicLastColdSchedule G L M₀)) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) ∧
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  set F_sc := FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  have hbundle : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop → Tendsto β_sc atTop atTop →
      ColdReadSchedule L F_sc M₀ M₁ β_sc →
      CoverUVWindowGoodEventTwoLoopLayer2AHyp L F_sc ℓ_conf M₁ K β_sc ∧
      CoverSubExpMGFLayer2AHyp L F_sc ℓ_conf M₁ K β_sc := by
    intro M₁ _ K β_sc hK_top hβ_top hread
    obtain ⟨C_ann₀, M_ann₀, C_lf_b, δ_uv, G_good, hC₀, h1_le_M, hClf_pos, huv, huv1,
      hG_meas, hmgf_good, hlf_good⟩ :=
      uvWindow_mgf_and_compl_of_walshRungTerms F_sc K hβ_top
        (hwalsh (M₁ := M₁) K β_sc hK_top hread)
    obtain ⟨T₀, δ4, hδ4, hUrs⟩ :=
      hUrs_uvWindow_of_spanningCutSet_condBox L F_sc hℓ M₁ K hβ_top
        (hUrsHyp (M₁ := M₁) K β_sc hK_top hread)
    have hmid := hmid_uvWindow_of_spanningCutSet_finiteModeO4 F_sc hℓ M₁ K hβ_top
      (hmidHyp (M₁ := M₁) K β_sc hK_top hread)
    obtain ⟨Λ_YM, mdl₂, hΛ, hcont, hmdl_eq, hmatch⟩ :=
      hmatch_uvWindow_at_cAFCube_of_spanningCutSet_logSubgrid L F_sc rfl hℓ M₁ K hβ_top
        (hmatchHyp (M₁ := M₁) K β_sc hK_top hread)
    set c_AF := cAFCube L.repDim (killingRatio L) (simpleLieDim L)
    have hc_AF : 0 < c_AF := by
      dsimp only [c_AF]; unfold cAFCube
      have hd_pos : (0 : ℝ) < (L.repDim : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.carrier.two_le_dim)
      have hcR_k : 0 < killingRatio L := killingRatio_pos L
      have hdim_pos : (0 : ℝ) < (simpleLieDim L : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L))
      positivity
    obtain ⟨aSeq_af, s₁, hcoarse_af⟩ :=
      hcoarse_af_of_hmatch_uvWindow L F_sc rfl rfl ℓ_conf M₁ K β_sc hΛ mdl₂ hmdl_eq hmatch
    exact ⟨⟨C_ann₀, M_ann₀, C_lf_b, δ_uv, c_AF, Λ_YM, G_good, mdl₂, T₀,
        δ4, hC₀, h1_le_M, huv, huv1, hc_AF, hΛ, hδ4, hG_meas, hmgf_good,
        by filter_upwards [hlf_good] with m hm R hR1 _; exact hm R hR1,
        hmid, hcont, hmdl_eq, hmatch, hUrs⟩,
      ⟨C_ann₀, M_ann₀, C_lf_b, δ_uv, aSeq_af, s₁, G_good, T₀, δ4,
        hC₀, h1_le_M, hClf_pos.le, huv, huv1, hδ4, hG_meas,
        Or.inl hmgf_good,
        by filter_upwards [hlf_good] with m hm R hR1 _; exact hm R hR1,
        hmid, hcoarse_af, hUrs⟩⟩
  have hcold_all : ∀ᶠ m in atTop,
      swapDefect4D G F_sc.wilsonPlaq (dyadicLastColdSchedule G L M₀ m)
        (dyadicConfBase M₀ m) ≤ 1 / 80 :=
    Eventually.of_forall fun m ↦ dyadicLastColdSchedule_cold G L hM₀ m
  obtain ⟨m₀, β_sc₀, δβ_sc, hβ_sc₀, hδ_lo, hδ_zero, _, _, hcold_sc⟩ :=
    faithfulTwoLoopSchedule_of_twoLoopAsymptotic_cold F_sc hℓ hM₀ hΛ_pos
      (dyadicLastColdSchedule G L M₀) hhasymp hcold_all
  have : NeZero (dyadicConfBase M₀ m₀) := ⟨(dyadicConfBase_pos hM₀ m₀).ne'⟩
  have hlayer2A_sub : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSubExpMGFLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) := by
    intro M₁ _ K hK_top β_sc₁ δβ_sc₁ hβ₁ hδ₁ hδ0 hcold
    have hM₁ : 0 < M₁ := NeZero.pos M₁
    exact (hbundle (M₁ := M₁) K _ hK_top
      (faithfulTwoLoop_and_dyadicLastCold_tendsto_atTop L F_sc hM₁ hβ₁ hδ₁).1
      (coldReadSchedule_of_cold_twoLoop L F_sc M₀ hβ₁ hδ₁ hδ0 hcold)).2
  have hlayer3B_cf : Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf := by
    refine layer3BIdentityCoverClusterFree_of_freeBaseTowerClass L F_sc rfl rfl hℓ ?_
    intro d_F F_faith M₁ _ K hK_top hKm β_cross δβ_G hβc hδ_lo' hδ0 hcold
    exact hfb3B_tl F_faith (M₁ := M₁) K hK_top hKm β_cross δβ_G hβc hδ_lo' hδ0 hcold
  obtain ⟨hgnd, hclay, hfaith_out⟩ :=
    subExpMGF_fourLayer_clayComplete4D L F_sc L (MonoidHom.id G)
      (monoidHom_id_ker_finite G) hℓ (M₀ := dyadicConfBase M₀ m₀) hβ_sc₀ hδ_lo hδ_zero hcold_sc
      hlayer2A_sub 0 (layer3A_transfer_of_same_plaq_and_killing L F_sc rfl rfl ℓ_conf)
      (layer3B_atLatticeLimit_of_identityCover_reduced L F_sc rfl rfl hℓ
        (reducedAtLatticeLimit_of_clusterFree L F_sc rfl hℓ hlayer3B_cf))
  have hcorr : Nonempty (ClayCompleteCorrelatorYangMills4D G L) :=
    clayCompleteCorrelator_of_coldSchedule_uvWindowGoodEvent_and_latticeLimitTarget L
      hfaith hℓ (dyadicLastColdSchedule G L M₀) (dyadicLastColdSchedule_pos G L hM₀)
      (dyadicLastColdSchedule_cold G L hM₀)
      (fun K hK_top _ ↦
        (hbundle (M₁ := M₀) K _ hK_top htend_lc (coldReadSchedule_lastCold L F_sc M₀)).1)
      (fun K hK_top hKm ↦ latticeLimitTarget_of_primitive_or_spectralAtLatticeLimit L
        F_sc rfl rfl F_sc hℓ (dyadicLastColdSchedule_pos G L hM₀) htend_lc hK_top hKm
        (dyadicLastColdSchedule_cold G L hM₀)
        (Or.inl (primitiveAtLatticeLimit_of_freeBaseTowerClass L F_sc rfl F_sc hℓ M₀ hK_top
          (dyadicLastColdSchedule G L M₀) (hfb3B_lc K hK_top hKm))))
  exact ⟨hgnd, hclay, hfaith_out, hcorr⟩

/-- **`ORWS4` (`clayCompleteFourStructures_of_walshRungTerms_and_named_statements`).**
    Upgrades Root 967's finish-line weld `clayComplete4D_of_rungTerms_and_named_statements` from
    the aligned-zero pyramid hypothesis `RungTermsAlongReadSchedulesHyp` to
    `WalshRungTermsAlongReadSchedulesHyp`. -/
theorem clayCompleteFourStructures_of_walshRungTerms_and_named_statements
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_uv C_rem : ℝ} {m_anchor : ℕ}
    (hanchor_uv_enter :
      β_uv ≤ dyadicLastColdSchedule G L M₀ m_anchor)
    (hanchor_c1 :
      faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ β_uv)
    (hanchor_rem :
      C_rem ≤ (1 / 2 : ℝ) *
        (faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) * Real.log 2) *
        β_uv ^ (2 : ℕ))
    (huv_sand :
      UVColdTiltTwoLoopSandwichAboveHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β_uv C_rem)
    (hwalsh :
      WalshRungTermsAlongReadSchedulesHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀)
    (hUrsHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetCondPlanarSquareBoxHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ M₁ K β_sc)
    (hmidHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetFiniteModeO4MidpointHyp
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hmatchHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetLogSubgridTwoLoopCoarseHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hfb3B_tl : ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
      {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ),
      Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      ∀ (β_cross : ℝ) (δβ_G : ℕ → ℝ),
        2 * oneLoopBetaSlope4D G L ≤ β_cross →
        (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) →
        Tendsto δβ_G atTop (𝓝 0) →
        (∀ m : ℕ, swapDefect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ_G m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
          (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith ℓ_conf M₁ K
          (twoLoopBetaSchedule G L β_cross δβ_G))
    (hfb3B_lc : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀ K
        (dyadicLastColdSchedule G L M₀)) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) ∧
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  obtain ⟨_, _, htend_lc, Λ, ⟨hΛ_pos, hhasymp⟩, _⟩ :=
    hstep_invSq_tendsto_and_transmutation_of_uv_coldTilt_sandwich L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ
      hanchor_uv_enter hanchor_c1 hanchor_rem huv_sand
  exact clayCompleteFourStructures_of_lastCold_twoLoopLaw_and_walshRungTerms L hfaith hℓ
    htend_lc hΛ_pos hhasymp hwalsh hUrsHyp hmidHyp hmatchHyp hfb3B_tl hfb3B_lc

/-- **`ORWS4` (`clayComplete4D_of_endpointBounds_oneColdBox_walshRungTerms_and_named_statements`).**
    Upgrades Root 972's endpoint-form finish-line weld (`hend`, one cold box above
    `uvTwoLoopEntranceThreshold`, `S4`, `S5`, `S6`, `S7`) to
    `WalshRungTermsAlongReadSchedulesHyp`. -/
theorem clayComplete4D_of_endpointBounds_oneColdBox_walshRungTerms_and_named_statements
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀] (hM₀_ge : 13728 ≤ M₀)
    {C_rem : ℝ} {N₁ : ℕ} (hN₁ : 0 < N₁)
    (hbox :
      uvTwoLoopEntranceThreshold (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) L.repDim
        C_rem ≤ lastColdOf G L N₁)
    (hend : ∀ (N : ℕ) [NeZero N],
      uvTwoLoopEntranceThreshold (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) L.repDim
        C_rem ≤ lastColdOf G L N →
      let b := lastColdOf G L N
      let Δ₂ := caswellJonesDyadicIncrement (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) b
      swapDefect4D G L.carrier.wilsonPlaq (b + Δ₂ - C_rem / b ^ (2 : ℕ)) (2 * N) ≤ 1 / 80 ∧
      ∀ β' : ℝ, b + Δ₂ + C_rem / b ^ (2 : ℕ) < β' →
        1 / 80 < swapDefect4D G L.carrier.wilsonPlaq β' (2 * N))
    (hwalsh :
      WalshRungTermsAlongReadSchedulesHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀)
    (hUrsHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetCondPlanarSquareBoxHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ M₁ K β_sc)
    (hmidHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetFiniteModeO4MidpointHyp
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hmatchHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetLogSubgridTwoLoopCoarseHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hfb3B_tl : ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
      {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ),
      Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      ∀ (β_cross : ℝ) (δβ_G : ℕ → ℝ),
        2 * oneLoopBetaSlope4D G L ≤ β_cross →
        (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) →
        Tendsto δβ_G atTop (𝓝 0) →
        (∀ m : ℕ, swapDefect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ_G m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
          (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith ℓ_conf M₁ K
          (twoLoopBetaSchedule G L β_cross δβ_G))
    (hfb3B_lc : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀ K
        (dyadicLastColdSchedule G L M₀)) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) ∧
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  have : NeZero N₁ := ⟨hN₁.ne'⟩
  obtain ⟨hlo, -⟩ := hend N₁ hbox
  have hgt := lastColdOf_double_gt_entrance_of_endpoint_lower L
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hN₁ hbox hlo
  have hcross := compactWindowColdGain_dobrushin_uvEntrance_of_lastColdOf_gt L
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) C_rem (N := 2 * N₁) (by omega) hgt
  obtain ⟨_, htend_lc, _, ⟨Λ, ⟨hΛ_pos, hhasymp⟩, _⟩, _⟩ :=
    simplyConnected_twoStage_endpoint_unboundedCold_hasymp_and_clayComplete4D L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl rfl hℓ hM₀_ge hcross hend
  exact clayCompleteFourStructures_of_lastCold_twoLoopLaw_and_walshRungTerms L hfaith hℓ
    htend_lc hΛ_pos hhasymp hwalsh hUrsHyp hmidHyp hmatchHyp hfb3B_tl hfb3B_lc

end

end Aperanton.OneRungRoughCoarseDilutionAndWalshSiteTransport4D
