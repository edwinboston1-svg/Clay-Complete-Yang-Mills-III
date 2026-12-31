/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CarriesOfTheThreeTowerPairsOfSU2FromStepsAtInfinitelyManyLevels4D

/-!
# The end theorem of SU(2) on every base tower of the class with the two rows the carries read

Namespace `Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClass4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The raw field `idcRawField` of a channel of the centred tower on a base tower, the floors of
the reflected pairs of the tuned tower from the two carries (root 2530), the laws of the
four-kind rows on every tower of the class of root 846 (root 2564), the first member of
conjunct 43 on every base tower (root 2557), the remaining conjuncts and the five statements
of a tower (roots 2567 and 2571), the three carries from steps at infinitely many levels (root
2574), and the twin of the end theorem at the tower statement of root 2561 (root 2562).

## What it proves

* `idcRawField_pseudoscalar_eq`, `idcRawField_stress_offDiag_eq`: for EVERY tower `T`, from
  the switch level on, the raw field of the pseudoscalar tag is the power of the spacing times
  `T.Z_0mp` times the pseudoscalar field, and the raw field of an off-diagonal stress tag is
  the power of the spacing times `T.Z_2pp_off` times the component of the stress field. With
  `idcRawField_pseudoscalar_congr`, `idcRawField_stress_offDiag_congr`: two towers with one
  such multiplier at a level have one raw field of the tag at that level.
* `su2_fourKindRows_floors_of_carries_on_base`: conjuncts 41 and 42 from the two carries for
  the four-kind rows on EVERY base tower with the pseudoscalar multiplier `a_m⁻⁴` and the
  off-diagonal stress multiplier `β_m a_m⁻⁴`.
* `su2_towerStatementAtBase_of_three_carries_on_base`: the tower statement with growth at a
  base exponent of root 2561 from the three carries and the remaining conjuncts, for the
  four-kind rows on EVERY base tower with the laws of the class of root 846 and the two rows.
* `su2_complete_of_cold_schedule_frequent_steps_and_five_statements_on_base`: the end theorem
  of root 2574 on every base tower of the class with the two rows.
* `withLoopFactors`, `polyBounded_withLoopFactors`, `package_withLoopFactors`: the class is
  closed under positive factors on the loop rows. A tower with a positive factor on the
  multiplier of every closed-loop channel keeps the polynomial bound of its multipliers when
  the factors are at most a constant times a power of the inverse spacing, and keeps the
  reflection-wired package when the factors of the figure-eight heads and of the
  electric-magnetic heads are at least a positive number.

## Why

Roots 2567 to 2574 ask the remaining conjuncts, and the statements of root 2571 in their
place, of ONE tower whose loop rows are fixed: the multiplier of a loop monomial is the power
`4 * (number of factors)` of the inverse spacing with no factor of its own, and the mixing of
a monomial that is no head is the sum over the signed permutations with no subtraction. Three
of the statements asked there read those rows (argued at the desk, no kernel statement;
`proofplan_1219/hb/tower_1224/CLAUSES.md`, sections 22 and 23). Members 3 and 4 of conjunct
43 ask the state of EVERY non-trivial loop monomial to have a norm between `1/2` and `1` on
one unit ball of test functions, and a planar loop of `ℓ × ℓ` lattice steps has a field of
the order `ℓ⁴` times one scalar field, for every `ℓ`. The bound of the annulus conditionals
asks the exponent `8` at a monomial of two loops, whose field has a part of dimension `4`.
Member 5 of conjunct 43 asks, for every `D`, `D` loop monomials of at least `D / 4` factors
whose channel states are linearly independent, and with no subtraction every loop channel is
in the limit a multiple of one scalar field. A factor on each loop multiplier meets the first
of the three; the second and the third need subtractions in the mixing of the loop rows. The
carries read the rows of four tags only; here every other row of the tower, the mixing of its
loop rows included, is free within the laws of the class.

## The controls

With `T` the tuned tower of root 846 at the off-diagonal factor `1` the hypotheses on `T` are
theorems of the library and the end theorem is the end theorem of root 2574. A tower with
another pseudoscalar multiplier or another off-diagonal stress multiplier is not admitted:
the floors are read off the pairs `a_m⁻⁸ ⟨P P⟩` and `β_m² a_m⁻⁸ ⟨T₀₁ T₀₁⟩`, and the proof takes
the two rows at their one step (`idcRawField_pseudoscalar_congr`,
`idcRawField_stress_offDiag_congr`). With every loop factor `1` the multipliers of
`withLoopFactors T` are those of `T`.

## The field it works towards

The tower statement with growth at a base exponent (root 2561; the argument `hfb` of the end
theorems, retyped): the end theorem of SU(2) with that argument reduced to steps of three
pairs and statements of ONE tower, typed for every tower whose rows the reduction does not
read. The steps, the joint excess variance and the four statements of root 2571 are
hypotheses; no statement of the library holds them, and no tower of the class with
subtractions in its loop rows is written down in the library. It proves no conjunct of the
tower statement beyond conjuncts 41 and 42 and the first member of conjunct 43 from the
carries.
-/

set_option autoImplicit false

namespace Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClass4D

open Aperanton.LatticeStressFieldDiagonalSignChanged4D

noncomputable section

section RawFieldsAndFloors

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
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.TowerWithFourKindsOfCurvatureRows4D
open Aperanton.FourKindTowerAtABaseExponent4D
open Aperanton.FloorsOfTheReflectedPairsOfSU2FromACarry4D
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D (normSq)
open Aperanton.FourKindTowerPseudoscalarAndStressFloors4D

/-! ## Section 1. The raw fields of the pseudoscalar tag and of an off-diagonal stress tag -/

/-- **THE RAW FIELD OF THE PSEUDOSCALAR TAG READS ONE ROW OF THE TOWER.** For every tower `T`,
from the switch level of the tag on, the raw field of the centred tower on `T` at the
pseudoscalar tag is the power `p` of the spacing times the multiplier `T.Z_0mp` times the
pseudoscalar field of the lattice. -/
theorem idcRawField_pseudoscalar_eq
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (T : CurvatureRenormTower4D) (p : FullChannelIdx4D → ℕ) {m : ℕ}
    (hsw : idcSwitchLevel T (embedTag4D .pseudoscalar0mp) ≤ m) :
    idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K T) p (embedTag4D .pseudoscalar0mp) m =
      fun y W ↦ twoLoopSpacing ℓ_conf M₁ m ^ p (embedTag4D .pseudoscalar0mp) *
        (T.Z_0mp m * plaqDualPseudoscalarField L.carrier.wilsonPlaq y W) := by
  have hrl := riemLoopCenteredRenormTower4D_laws L.carrier F_faith.rep
    (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ) T
    (fun j ↦ rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
      (twoLoopBetaSchedule G L β_cross δβ j) (cube4 (twoLoopTorusSide M₁ K j)))
    (fun k x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).1)
    (fun k x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).2)
  have hsw' : idcSwitchLevel (freeBaseRenorm4D L F_faith M₁ β_cross δβ K T)
      (embedTag4D .pseudoscalar0mp) ≤ m := by
    have e : idcSwitchLevel (freeBaseRenorm4D L F_faith M₁ β_cross δβ K T)
        (embedTag4D .pseudoscalar0mp) = idcSwitchLevel T (embedTag4D .pseudoscalar0mp) :=
      hrl.2.2.1 _
    rw [e]
    exact hsw
  have hm : mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) (freeBaseRenorm4D L F_faith M₁ β_cross δβ K T) =
      freeBaseRenorm4D L F_faith M₁ β_cross δβ K T := hrl.1
  funext y W
  unfold idcRawField
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hsw' h, hm]
  rfl

/-- **THE RAW FIELD OF AN OFF-DIAGONAL STRESS TAG READS ONE ROW OF THE TOWER.** For every tower
`T` and every two different directions `μ`, `ν`, from the switch level of the tag on, the raw
field of the centred tower on `T` at the stress tag `(μ, ν)` is the power `p` of the spacing
times the multiplier `T.Z_2pp_off` times the component `(μ, ν)` of the stress field of the
lattice. -/
theorem idcRawField_stress_offDiag_eq
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (T : CurvatureRenormTower4D) (p : FullChannelIdx4D → ℕ) (μ ν : Fin 4) (hμν : μ ≠ ν)
    {m : ℕ} (hsw : idcSwitchLevel T (embedTag4D (.stress2pp μ ν)) ≤ m) :
    idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K T) p (embedTag4D (.stress2pp μ ν)) m =
      fun y W ↦ twoLoopSpacing ℓ_conf M₁ m ^ p (embedTag4D (.stress2pp μ ν)) *
        (T.Z_2pp_off m * plaqStressTensorField L.carrier.wilsonPlaq μ ν y W) := by
  have hrl := riemLoopCenteredRenormTower4D_laws L.carrier F_faith.rep
    (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ) T
    (fun j ↦ rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
      (twoLoopBetaSchedule G L β_cross δβ j) (cube4 (twoLoopTorusSide M₁ K j)))
    (fun k x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).1)
    (fun k x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).2)
  have hsw' : idcSwitchLevel (freeBaseRenorm4D L F_faith M₁ β_cross δβ K T)
      (embedTag4D (.stress2pp μ ν)) ≤ m := by
    have e : idcSwitchLevel (freeBaseRenorm4D L F_faith M₁ β_cross δβ K T)
        (embedTag4D (.stress2pp μ ν)) = idcSwitchLevel T (embedTag4D (.stress2pp μ ν)) :=
      hrl.2.2.1 _
    rw [e]
    exact hsw
  have hm : mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) (freeBaseRenorm4D L F_faith M₁ β_cross δβ K T) =
      freeBaseRenorm4D L F_faith M₁ β_cross δβ K T := hrl.1
  funext y W
  have hobs : latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
        (fun j ↦ rescaledCubeField L.carrier
          (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
          (twoLoopBetaSchedule G L β_cross δβ j) (cube4 (twoLoopTorusSide M₁ K j)))
        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K T) (embedTag4D (.stress2pp μ ν)) m y W =
      (if μ = ν then (freeBaseRenorm4D L F_faith M₁ β_cross δβ K T).Z_2pp_diag m
          else T.Z_2pp_off m) * plaqStressTensorFieldCov L.carrier.wilsonPlaq μ ν y W +
        (if μ = ν then (1 / 4 : ℝ) *
            ((freeBaseRenorm4D L F_faith M₁ β_cross δβ K T).Z_trace_mix m *
                rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                  (twoLoopBetaSchedule G L β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₁ K m)) y W -
              (freeBaseRenorm4D L F_faith M₁ β_cross δβ K T).c_trace_sub m)
          else 0) := rfl
  unfold idcRawField
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hsw' h, hm, hobs,
    ite_eq_right_iff.mpr fun h ↦ absurd h hμν, ite_eq_right_iff.mpr fun h ↦ absurd h hμν,
    add_zero, plaqStressTensorFieldCov_of_ne L.carrier.wilsonPlaq hμν]

/-- **Two towers with one pseudoscalar multiplier at a level have one raw field of the
pseudoscalar tag at that level**, from the two switch levels on, at exponents that agree at
the tag. -/
theorem idcRawField_pseudoscalar_congr
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (T T' : CurvatureRenormTower4D) (p p' : FullChannelIdx4D → ℕ) {m : ℕ}
    (hsw : idcSwitchLevel T (embedTag4D .pseudoscalar0mp) ≤ m)
    (hsw' : idcSwitchLevel T' (embedTag4D .pseudoscalar0mp) ≤ m)
    (hp : p (embedTag4D .pseudoscalar0mp) = p' (embedTag4D .pseudoscalar0mp))
    (hZ : T.Z_0mp m = T'.Z_0mp m) :
    idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K T) p (embedTag4D .pseudoscalar0mp) m =
      idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K T') p' (embedTag4D .pseudoscalar0mp) m := by
  rw [idcRawField_pseudoscalar_eq L F_faith ℓ_conf M₁ β_cross δβ K T p hsw,
    idcRawField_pseudoscalar_eq L F_faith ℓ_conf M₁ β_cross δβ K T' p' hsw', hp, hZ]

/-- **Two towers with one off-diagonal stress multiplier at a level have one raw field of an
off-diagonal stress tag at that level**, from the two switch levels on, at exponents that
agree at the tag. -/
theorem idcRawField_stress_offDiag_congr
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (T T' : CurvatureRenormTower4D) (p p' : FullChannelIdx4D → ℕ) (μ ν : Fin 4) (hμν : μ ≠ ν)
    {m : ℕ} (hsw : idcSwitchLevel T (embedTag4D (.stress2pp μ ν)) ≤ m)
    (hsw' : idcSwitchLevel T' (embedTag4D (.stress2pp μ ν)) ≤ m)
    (hp : p (embedTag4D (.stress2pp μ ν)) = p' (embedTag4D (.stress2pp μ ν)))
    (hZ : T.Z_2pp_off m = T'.Z_2pp_off m) :
    idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K T) p (embedTag4D (.stress2pp μ ν)) m =
      idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K T') p' (embedTag4D (.stress2pp μ ν)) m := by
  rw [idcRawField_stress_offDiag_eq L F_faith ℓ_conf M₁ β_cross δβ K T p μ ν hμν hsw,
    idcRawField_stress_offDiag_eq L F_faith ℓ_conf M₁ β_cross δβ K T' p' μ ν hμν hsw', hp, hZ]

/-! ## Section 2. Conjuncts 41 and 42 on every base tower with the two rows -/

/-- **The reference tower**: the tuned tower of root 846 on the spacing and the couplings of a
two-loop schedule with the two stress factors `1`, the trace mixing `0` and no word
subtraction. Its pseudoscalar multiplier is `a_m⁻⁴` and its off-diagonal stress multiplier is
`1 * β_m * a_m⁻⁴`. -/
abbrev unitTunedTower
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ)
    (hβ_pos : ∀ m : ℕ, 0 < twoLoopBetaSchedule G L β_cross δβ m) : CurvatureRenormTower4D :=
  tunedHypercubicReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
    (twoLoopBetaSchedule G L β_cross δβ) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ _ ↦ [])
    (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hβ_pos (fun _ ↦ one_pos)
    (fun _ ↦ one_pos)

/-- **CONJUNCTS 41 AND 42 FOR THE FOUR-KIND ROWS ON EVERY BASE TOWER WITH THE TWO ROWS, FROM THE
TWO CARRIES, SU(2).** Along a two-loop schedule with positive couplings, for EVERY tower `T`
with the pseudoscalar multiplier `a_m⁻⁴` and the off-diagonal stress multiplier `β_m a_m⁻⁴`,
and every exponents `p'` with the value `4` at the pseudoscalar tag and at the stress tag
`(0, 1)`: if the pair of the pseudoscalar field and the pair of the component `(0, 1)` of the
stress field have the carry `PairCarry` with positive factors (the second at the gaps in the
cone), there are two time-positive test functions and two positive numbers with which the
floors of the reflected two-point functions of the two centred fields hold at all large
rungs, for the tower with four-kind rows on `T`, the exponents `p'` and the signs
`kroneckerThetaSign nonTagBijectiveEmbed`. No other row of `T` is read. -/
theorem su2_fourKindRows_floors_of_carries_on_base
    (L : IsCompactConnectedSimpleLieGroup SU2Group)
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier SU2Group d_sc)
    (F_faith : FaithfulGaugeCarrier SU2Group d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    (hchi : L.carrier.wilsonPlaq = charPlaq SU2Group su2FundRep)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ)
    (δβ ζs ζp ζT ζW : ℕ → ℝ) (K : ℕ → ℕ) (T : CurvatureRenormTower4D)
    (hβ_pos : ∀ m : ℕ, 0 < twoLoopBetaSchedule SU2Group L β_cross δβ m)
    (hW : ∀ m : ℕ, 0 < ζW m)
    (hT0 : ∀ m : ℕ, T.Z_0mp m = (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 4)
    (hT1 : ∀ m : ℕ, T.Z_2pp_off m =
      twoLoopBetaSchedule SU2Group L β_cross δβ m * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 4)
    (p' : FullChannelIdx4D → ℕ)
    (hp0 : p' (embedTag4D .pseudoscalar0mp) = 4)
    (hp1 : p' (embedTag4D (.stress2pp 0 1)) = 4)
    {θ₀ θ₁ : ℝ} (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁)
    (h0 : PairCarry θ₀ (pseudoPair ℓ_conf M₁ K (twoLoopBetaSchedule SU2Group L β_cross δβ))
      (twoLoopSpacing ℓ_conf M₁) (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule SU2Group L β_cross δβ) (fun _ ↦ True))
    (h1 : PairCarry θ₁ (stressPair ℓ_conf M₁ K (twoLoopBetaSchedule SU2Group L β_cross δβ))
      (twoLoopSpacing ℓ_conf M₁) (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule SU2Group L β_cross δβ)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2)) :
    ∃ (B_0mp B_st : TimePositiveSchwartz4D) (c_0mp c_st : ℝ),
      let a_lat := twoLoopSpacing ℓ_conf M₁
      let β_G := twoLoopBetaSchedule SU2Group L β_cross δβ
      let ha_pos := (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1
      let b_fk := withFourKindRows T a_lat ζs ζp ζT ζW ha_pos hW
      let base_rl := freeBaseRenorm4D L F_faith M₁ β_cross δβ K b_fk
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl p'
      let θ_sign := kroneckerThetaSign nonTagBijectiveEmbed
      0 < c_0mp * ((∫ v : Spacetime4, B_0mp.f v).re) ^ 2 ∧
      0 < c_st * ((∫ v : Spacetime4, B_st.f v).re) ^ 2 ∧
      (∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := a_lat m
        let φ_m := centredShiftScale F_sc.wilsonPlaq
          (1 * a_m⁻¹ ^ (p' (embedTag4D .pseudoscalar0mp)))
          (β_G m) (cube4 M_m) (ψ_sc (embedTag4D .pseudoscalar0mp) m)
        c_0mp * ((∫ v : Spacetime4, B_0mp.f v).re) ^ 2 ≤
          θ_sign (embedTag4D .pseudoscalar0mp) *
            (latticeMixedSchwinger F_sc.wilsonPlaq (β_G m) (cube4 M_m) a_m 2
              ![φ_m, φ_m]
              (reflPairOffDiag B_0mp.R B_0mp.hR B_0mp.t₀ B_0mp.ht₀ B_0mp.f
                B_0mp.hf_bdd B_0mp.hf_pos).1).re) ∧
      (∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := a_lat m
        let φ_m := centredShiftScale F_sc.wilsonPlaq
          (1 * a_m⁻¹ ^ (p' (embedTag4D (.stress2pp 0 1))))
          (β_G m) (cube4 M_m) (ψ_sc (embedTag4D (.stress2pp 0 1)) m)
        c_st * ((∫ v : Spacetime4, B_st.f v).re) ^ 2 ≤
          θ_sign (embedTag4D (.stress2pp 0 1)) *
            (latticeMixedSchwinger F_sc.wilsonPlaq (β_G m) (cube4 M_m) a_m 2
              ![φ_m, φ_m]
              (reflPairOffDiag B_st.R B_st.hR B_st.t₀ B_st.ht₀ B_st.f
                B_st.hf_bdd B_st.hf_pos).1).re) := by
  obtain ⟨B0, B1, c0, c1, h⟩ := su2_tunedTower_floors_of_carries L F_sc F_faith hplaq hchi hℓ
    M₁ β_cross δβ (fun _ ↦ 1) (fun _ ↦ 0) K (fun _ _ ↦ []) hβ_pos (fun _ ↦ one_pos)
    nonTagBijectiveEmbed hθ₀ hθ₁ h0 h1
  refine ⟨B0, B1, c0, c1, ?_⟩
  intro a_lat β_G ha_pos b_fk base_rl ψ_sc θ_sign
  obtain ⟨hq0, hq1, hf0, hf1⟩ := h
  have hfk : ∀ (α : FullChannelIdx4D), (∀ i j k l : Fin 4, α ≠ Sum.inl (.curvQuad i j k l)) →
      ∀ m : ℕ, ψ_sc α m = idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K T) p' α m :=
    fun α hα m ↦ idcRawField_withCurvatureRows L F_faith ℓ_conf M₁ β_cross δβ K T
      (fourKindZ a_lat ζW) (fun i j k l m ↦ fourKindZ_pos ha_pos hW i j k l m)
      (fourKindMix a_lat ζs ζp ζT ζW) p' p' α hα rfl m
  refine ⟨hq0, hq1, ?_, ?_⟩
  · filter_upwards [hf0,
      Filter.eventually_ge_atTop (idcSwitchLevel T (embedTag4D .pseudoscalar0mp)),
      Filter.eventually_ge_atTop
        (idcSwitchLevel (unitTunedTower L hℓ M₁ β_cross δβ hβ_pos)
          (embedTag4D .pseudoscalar0mp))] with m hm hs1 hs2
    intro M_m a_m φ_m
    have hc : canonicalReflWiredPUV (embedTag4D .pseudoscalar0mp) = 4 := rfl
    have hψ : ψ_sc (embedTag4D .pseudoscalar0mp) m =
        idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
          (freeBaseRenorm4D L F_faith M₁ β_cross δβ K
            (unitTunedTower L hℓ M₁ β_cross δβ hβ_pos)) canonicalReflWiredPUV
          (embedTag4D .pseudoscalar0mp) m :=
      (hfk (embedTag4D .pseudoscalar0mp) (fun i j k l h ↦ by cases Sum.inl.inj h) m).trans
        (idcRawField_pseudoscalar_congr L F_faith ℓ_conf M₁ β_cross δβ K T
          (unitTunedTower L hℓ M₁ β_cross δβ hβ_pos) p' canonicalReflWiredPUV hs1 hs2
          (hp0.trans hc.symm) (hT0 m))
    have hφ : φ_m = centredShiftScale F_sc.wilsonPlaq
        (1 * a_m⁻¹ ^ (canonicalReflWiredPUV (embedTag4D .pseudoscalar0mp)))
        (β_G m) (cube4 M_m)
        (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
          (freeBaseRenorm4D L F_faith M₁ β_cross δβ K
            (unitTunedTower L hℓ M₁ β_cross δβ hβ_pos)) canonicalReflWiredPUV
          (embedTag4D .pseudoscalar0mp) m) := by
      change centredShiftScale F_sc.wilsonPlaq
        (1 * a_m⁻¹ ^ (p' (embedTag4D .pseudoscalar0mp)))
        (β_G m) (cube4 M_m) (ψ_sc (embedTag4D .pseudoscalar0mp) m) = _
      rw [hψ, hp0, hc]
    rw [hφ]
    exact hm
  · filter_upwards [hf1,
      Filter.eventually_ge_atTop (idcSwitchLevel T (embedTag4D (.stress2pp 0 1))),
      Filter.eventually_ge_atTop
        (idcSwitchLevel (unitTunedTower L hℓ M₁ β_cross δβ hβ_pos)
          (embedTag4D (.stress2pp 0 1)))] with m hm hs1 hs2
    intro M_m a_m φ_m
    have hc : canonicalReflWiredPUV (embedTag4D (.stress2pp 0 1)) = 4 := rfl
    have hZ : T.Z_2pp_off m = (unitTunedTower L hℓ M₁ β_cross δβ hβ_pos).Z_2pp_off m := by
      rw [hT1 m]
      change _ = (1 : ℝ) * twoLoopBetaSchedule SU2Group L β_cross δβ m *
        (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 4
      rw [one_mul]
    have hψ : ψ_sc (embedTag4D (.stress2pp 0 1)) m =
        idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
          (freeBaseRenorm4D L F_faith M₁ β_cross δβ K
            (unitTunedTower L hℓ M₁ β_cross δβ hβ_pos)) canonicalReflWiredPUV
          (embedTag4D (.stress2pp 0 1)) m :=
      (hfk (embedTag4D (.stress2pp 0 1)) (fun i j k l h ↦ by cases Sum.inl.inj h) m).trans
        (idcRawField_stress_offDiag_congr L F_faith ℓ_conf M₁ β_cross δβ K T
          (unitTunedTower L hℓ M₁ β_cross δβ hβ_pos) p' canonicalReflWiredPUV 0 1
          (by decide) hs1 hs2 (hp1.trans hc.symm) hZ)
    have hφ : φ_m = centredShiftScale F_sc.wilsonPlaq
        (1 * a_m⁻¹ ^ (canonicalReflWiredPUV (embedTag4D (.stress2pp 0 1))))
        (β_G m) (cube4 M_m)
        (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
          (freeBaseRenorm4D L F_faith M₁ β_cross δβ K
            (unitTunedTower L hℓ M₁ β_cross δβ hβ_pos)) canonicalReflWiredPUV
          (embedTag4D (.stress2pp 0 1)) m) := by
      change centredShiftScale F_sc.wilsonPlaq
        (1 * a_m⁻¹ ^ (p' (embedTag4D (.stress2pp 0 1))))
        (β_G m) (cube4 M_m) (ψ_sc (embedTag4D (.stress2pp 0 1)) m) = _
      rw [hψ, hp1, hc]
    rw [hφ]
    exact hm

end RawFieldsAndFloors

section TowerStatement

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.PrimitiveLayer3BCorrelatorRoutes4D
open Aperanton.UnboundedCold Aperanton.CentreFluxSwapSplit4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.UVBrillingerCumulantAndGoodEventAF4D
open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
open Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.LargerConditionalMomentProductIsTheRungProxiesAndTheSumFormDepthFactor4D
open Aperanton.FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
open Aperanton.FourthAndSixthStatementsFromWilsonsOwnCorrelators4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheFourLayerWeld4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Filter Topology MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheCoverSchedule4D
open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticePlanarSquareCumulant4D Aperanton.RescaledUrsell4LowerBound4D
open Aperanton.PlanarSquareUrsellAndX3Exclusion4D
open Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.All20FamiliesCentralCoverFreeTowerAndUVWindowWeld4D
open Aperanton.CorrelatorFinishLineScoreboardFromNamedStatements4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.LieExpHaarJacobian4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.IteratedMandatoryCoverAndTwoLoopShooting4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4D
open Aperanton.UnboundedCold Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.CentreFluxEater4D Aperanton.CentreFluxSwapSplit4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.OnePhysicalTorusSequence4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.FreeBaseTowerReductionWithGrowingCurvature4D
open Aperanton.TowerStatementWithGrowingCurvature4D
open Aperanton.FreeBaseTowerReductionWithGrowthAtABaseExponent4D
open Aperanton.TowerStatementWithGrowthAtABaseExponent4D
open Aperanton.TowerWithFourKindsOfCurvatureRows4D (withFourKindRows fourKindGrowth)
open Aperanton.FourKindTowerAtABaseExponent4D
  (withCurvExponent tunedTower_withFourKindRows_classLaws_atBase)
open Aperanton.FloorsOfTheReflectedPairsOfSU2FromACarry4D (PairCarry pseudoPair stressPair)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D (normSq)
open Aperanton.FourKindTowerDifferencePairCarryOfSU2
  (DiffPairCarry su2_fourKindTower_weyl_excited_of_carry)
open Aperanton.FourKindTowerPseudoscalarAndStressFloors4D
  (su2_fourKindTower_floors_of_carries)
open Aperanton.TowerStatementOfSU2FromThreeCarries4D
open Aperanton.FourKindTowerAtABaseExponent4D
  (classLaws_withFourKindRows_atBase withCurvExponent_pseudoscalar withCurvExponent_stress)

/-! ## Section 3. The tower statement on every base tower of the class with the two rows -/

/-- **The four-kind rows on a base tower along a two-loop schedule**: the tower `T` with its
curvature rows replaced by the four-kind rows of root 2553 at the factors `ζs`, `ζp`, `ζT`,
`ζW`, on the spacing of the schedule. Every other row is the row of `T`. -/
abbrev fourKindRowsOn (T : CurvatureRenormTower4D) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (ζs ζp ζT ζW : ℕ → ℝ) (hW : ∀ m : ℕ, 0 < ζW m) :
    CurvatureRenormTower4D :=
  withFourKindRows T (twoLoopSpacing ℓ_conf M₁) ζs ζp ζT ζW
    (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hW

/-- **THE TOWER STATEMENT WITH GROWTH AT A BASE EXPONENT FOR SU(2), ON EVERY BASE TOWER OF THE
CLASS WITH THE TWO ROWS.** For a group datum of SU(2) with the fundamental plaquette function,
along a two-loop schedule with positive couplings, for EVERY tower `T` with the laws of the
class of root 846 at exponents `p_uv` (the polynomial bound of its multipliers, the
reflection-wired package, a nonzero limit of its trace mixing), with the exponent `4` at the
curvature tags, at the pseudoscalar tag and at the stress tag `(0, 1)`, with the pseudoscalar
multiplier `a_m⁻⁴` and the off-diagonal stress multiplier `β_m a_m⁻⁴`: if the pair of the
pseudoscalar field, the pair of the component `(0, 1)` of the stress field and the pair of the
difference field with the factor of the fourth kind have their carries with positive factors,
`fourKindGrowth ^ k * a → 0` for every `k`, and the remaining conjuncts hold for the tower
with the four-kind rows on `T` at the exponents `p_uv` with the curvature tags set to `q`,
then the tower statement with growth at a base exponent holds along the schedule. The word
rows and the loop rows of `T` are free within the laws of the class. -/
theorem su2_towerStatementAtBase_of_three_carries_on_base
    (L : IsCompactConnectedSimpleLieGroup SU2Group)
    (F_sc : FaithfulGaugeCarrier SU2Group L.repDim)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier SU2Group d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    (hchi : L.carrier.wilsonPlaq = charPlaq SU2Group su2FundRep)
    {ℓ_conf z_tr₀ : ℝ} (hℓ : 0 < ℓ_conf) (hz_ne : z_tr₀ ≠ 0)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ ζs ζp ζT ζW : ℕ → ℝ) (K : ℕ → ℕ)
    (T : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    (hβ_pos : ∀ m : ℕ, 0 < twoLoopBetaSchedule SU2Group L β_cross δβ m)
    (hW : ∀ m : ℕ, 0 < ζW m)
    (hpolyT : HasPolyBoundedRenormMultipliers4D (L.carrier.wilsonPlaq 1) L.repDim d_F
      (twoLoopSpacing ℓ_conf M₁) T)
    (hwT : IsReflWiredRenormPackage4D L.carrier F_faith.rep M₁ K (twoLoopSpacing ℓ_conf M₁) T
      p_uv nonTagBijectiveEmbed)
    (htrT : Tendsto T.Z_trace_mix atTop (𝓝 z_tr₀))
    (hp4 : p_uv (embedTag4D (.curvQuad 0 1 2 3)) = 4)
    (hp0 : p_uv (embedTag4D .pseudoscalar0mp) = 4)
    (hp1 : p_uv (embedTag4D (.stress2pp 0 1)) = 4)
    (hT0 : ∀ m : ℕ, T.Z_0mp m = (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 4)
    (hT1 : ∀ m : ℕ, T.Z_2pp_off m =
      twoLoopBetaSchedule SU2Group L β_cross δβ m * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 4)
    (hrate : ∀ k : ℕ, Tendsto
      (fun m : ℕ ↦ fourKindGrowth ζs ζp ζT ζW m ^ k * twoLoopSpacing ℓ_conf M₁ m)
      atTop (𝓝 0))
    (q : ℕ) {θ₀ θ₁ θ₂ : ℝ} (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h0 : PairCarry θ₀ (pseudoPair ℓ_conf M₁ K (twoLoopBetaSchedule SU2Group L β_cross δβ))
      (twoLoopSpacing ℓ_conf M₁) (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule SU2Group L β_cross δβ) (fun _ ↦ True))
    (h1 : PairCarry θ₁ (stressPair ℓ_conf M₁ K (twoLoopBetaSchedule SU2Group L β_cross δβ))
      (twoLoopSpacing ℓ_conf M₁) (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule SU2Group L β_cross δβ)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2))
    (h2 : DiffPairCarry θ₂ ζW ℓ_conf M₁ K (twoLoopBetaSchedule SU2Group L β_cross δβ))
    (hrem : RemainingConjunctsOfTheTowerStatementAtScheduleLimitHyp L F_sc F_faith ℓ_conf M₁
      β_cross δβ K (fourKindRowsOn T hℓ M₁ ζs ζp ζT ζW hW) (withCurvExponent p_uv q)) :
    FreeBaseTowerClassWithGrowthAtBaseAtScheduleLimitHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ
      K := by
  intro C₀ hC₀ c_AF hc_AF ν hν S hlaws ho4 hreal hconv hEuc hgap h1pt hUrs hAF
  obtain ⟨γ_lf, M_mgf, r_UV, L_weib, c_weib, q_norm, r_base, E_ope, opeBasis,
    offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    h6, h7, h8, h9, h13, h39, h40, h43r, h44, h45, h46⟩ :=
    hrem hC₀ hc_AF ν hν S hlaws ho4 hreal hconv hEuc hgap h1pt hUrs hAF
  obtain ⟨B0, B1, c0, c1, hfl⟩ := su2_fourKindRows_floors_of_carries_on_base L F_sc F_faith
    hplaq hchi hℓ M₁ β_cross δβ ζs ζp ζT ζW K T hβ_pos hW hT0 hT1 (withCurvExponent p_uv q)
    ((withCurvExponent_pseudoscalar p_uv q).trans hp0)
    ((withCurvExponent_stress p_uv q 0 1).trans hp1) hθ₀ hθ₁ h0 h1
  obtain ⟨hq0, hq1, hf0, hf1⟩ := hfl
  obtain ⟨hpoly, hwired, hZtr, hone⟩ := classLaws_withFourKindRows_atBase hpolyT hwT htrT hp4
    ζs ζp ζT ζW (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hW hrate q
  refine ⟨fourKindRowsOn T hℓ M₁ ζs ζp ζT ζW hW,
    z_tr₀, withCurvExponent p_uv q, fourKindGrowth ζs ζp ζT ζW, 4,
    γ_lf, M_mgf, r_UV, L_weib, c_weib,
    B0.R, B0.t₀, c0 * ((∫ v : Spacetime4, B0.f v).re) ^ 2, B0.f,
    B1.R, B1.t₀, c1 * ((∫ v : Spacetime4, B1.f v).re) ^ 2, B1.f,
    q_norm, r_base, E_ope, opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    hz_ne, hZtr, hpoly, hone, hrate, hwired, h6, h7, h8, h9, h13, h39, h40,
    ?_, ?_, ?_, h44, h45, h46⟩
  · exact ⟨B0.hR, B0.ht₀, hq0, B0.hf_bdd, B0.hf_pos, hf0⟩
  · exact ⟨B1.hR, B1.ht₀, hq1, B1.hf_bdd, B1.hf_pos, hf1⟩
  · intro μ hμ S_mix hLat sys hTimeRefl
    exact ⟨su2_fourKindTower_weyl_excited_of_carry L F_sc F_faith hplaq hchi hℓ M₁ β_cross δβ
      K ν hν T ζs ζp ζT ζW hW hθ₂ h2 S μ hμ S_mix hLat sys hTimeRefl,
      h43r μ hμ S_mix hLat sys hTimeRefl⟩

/-! ## Section 4. Positive factors on the loop rows of a tower of the class -/

/-- **The tower `T` with a free positive factor on the multiplier of every closed-loop
channel**: the multiplier of the loop monomial `p` at the rung `m` is `ζL p m` times the
multiplier of `T`. Every other field is the field of `T`. -/
def withLoopFactors (T : CurvatureRenormTower4D) (ζL : ClosedLoopPoly4D → ℕ → ℝ)
    (hζL : ∀ (p : ClosedLoopPoly4D) (m : ℕ), 0 < ζL p m) : CurvatureRenormTower4D :=
  { T with
    Z_loopPoly := fun p m ↦ ζL p m * T.Z_loopPoly p m
    hZ_loopPoly_pos := fun p m ↦ mul_pos (hζL p m) (T.hZ_loopPoly_pos p m) }

/-- **The polynomial bound of the multipliers after a change of the loop factors.** On a
positive spacing: a tower with the polynomial bound of its multipliers keeps it when every
loop factor is at most a constant times a power of the inverse spacing. -/
theorem polyBounded_withLoopFactors
    {s1 : ℝ} {d_rep d_aux : ℕ} {a_lat : ℕ → ℝ} {T : CurvatureRenormTower4D}
    (hp : HasPolyBoundedRenormMultipliers4D s1 d_rep d_aux a_lat T)
    (ha : ∀ m : ℕ, 0 < a_lat m)
    (ζL : ClosedLoopPoly4D → ℕ → ℝ) (hζL : ∀ (p : ClosedLoopPoly4D) (m : ℕ), 0 < ζL p m)
    (hζ_poly : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      ζL p m ≤ C * (a_lat m)⁻¹ ^ q) :
    HasPolyBoundedRenormMultipliers4D s1 d_rep d_aux a_lat (withLoopFactors T ζL hζL) := by
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, fun p ↦ ?_, hp.2.2.2.2.2.2⟩
  obtain ⟨C₁, q₁, hC₁, h₁⟩ := hp.2.2.2.2.2.1 p
  obtain ⟨C₂, q₂, hC₂, h₂⟩ := hζ_poly p
  refine ⟨C₂ * C₁, q₂ + q₁, mul_nonneg hC₂ hC₁, fun m ↦ ?_⟩
  have hpos : 0 < ζL p m := hζL p m
  have hZ : |(withLoopFactors T ζL hζL).Z_loopPoly p m| = ζL p m * |T.Z_loopPoly p m| := by
    change |ζL p m * T.Z_loopPoly p m| = _
    rw [abs_mul, abs_of_pos hpos]
  rw [hZ, mul_assoc (ζL p m)]
  refine (mul_le_mul_of_nonneg_left (h₁ m) hpos.le).trans ?_
  refine (mul_le_mul_of_nonneg_right (h₂ m)
    (mul_nonneg hC₁ (pow_nonneg (inv_nonneg.mpr (ha m).le) q₁))).trans (le_of_eq ?_)
  rw [pow_add]
  ring

/-- **The reflection-wired package after a change of the loop factors.** A tower with the
package of root 758 keeps it when the loop factors of the figure-eight heads and of the
electric-magnetic heads are at least a positive number. The package reads no other loop
multiplier, and the combinations of the channels do not read the multipliers. -/
theorem package_withLoopFactors
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_F : ℕ} {C : CompactNonAbelianGaugeCarrier G d} {R_aux : ContUnitaryRep G d_F}
    {M₁ : ℕ} {K : ℕ → ℕ} {a_lat : ℕ → ℝ}
    {T : CurvatureRenormTower4D} {p_uv : FullChannelIdx4D → ℕ}
    {Higher : Type} {higherRank : Higher → ℕ}
    {higherEmbed : (Σ h : Higher, Fin (4 ^ higherRank h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D)}
    (hw : IsReflWiredRenormPackage4D C R_aux M₁ K a_lat T p_uv higherEmbed)
    (ζL : ClosedLoopPoly4D → ℕ → ℝ) (hζL : ∀ (p : ClosedLoopPoly4D) (m : ℕ), 0 < ζL p m)
    {ζ_lo : ℝ} (hlo : 0 < ζ_lo)
    (hfig8 : ∀ (a b c d' : Fin 4) (m : ℕ), ζ_lo ≤ ζL (figEightHead a b c d') m)
    (hem : ∀ (j k l : Fin 4) (m : ℕ), ζ_lo ≤ ζL (emCovDerivHead j k l) m) :
    IsReflWiredRenormPackage4D C R_aux M₁ K a_lat (withLoopFactors T ζL hζL) p_uv
      higherEmbed :=
  { hp_curv_eq := hw.hp_curv_eq
    hcurv_bare_bdd := hw.hcurv_bare_bdd
    hmix_parity := hw.hmix_parity
    hfig8_mix := hw.hfig8_mix
    hp_fig8 := hw.hp_fig8
    hfig8_bare_lo := by
      obtain ⟨c₀, hc₀, h⟩ := hw.hfig8_bare_lo
      refine ⟨ζ_lo * c₀, mul_pos hlo hc₀, fun a b c d' ha hb hc hd m ↦ ?_⟩
      have h1 := h a b c d' ha hb hc hd m
      have h2 := hfig8 a b c d' m
      calc ζ_lo * c₀
          ≤ ζL (figEightHead a b c d') m *
              (a_lat m ^ p_uv (embedLoopPoly4D (figEightHead a b c d')) *
                T.Z_loopPoly (figEightHead a b c d') m) :=
            mul_le_mul h2 h1 hc₀.le (hlo.le.trans h2)
        _ = a_lat m ^ p_uv (embedLoopPoly4D (figEightHead a b c d')) *
              (ζL (figEightHead a b c d') m * T.Z_loopPoly (figEightHead a b c d') m) := by
            ring
    hem_mix := hw.hem_mix
    hp_em := hw.hp_em
    hem_bare_lo := by
      obtain ⟨c₀, hc₀, h⟩ := hw.hem_bare_lo
      refine ⟨ζ_lo * c₀, mul_pos hlo hc₀, fun j k l hj hk hl m ↦ ?_⟩
      have h1 := h j k l hj hk hl m
      have h2 := hem j k l m
      calc ζ_lo * c₀
          ≤ ζL (emCovDerivHead j k l) m *
              (a_lat m ^ p_uv (embedLoopPoly4D (emCovDerivHead j k l)) *
                T.Z_loopPoly (emCovDerivHead j k l) m) :=
            mul_le_mul h2 h1 hc₀.le (hlo.le.trans h2)
        _ = a_lat m ^ p_uv (embedLoopPoly4D (emCovDerivHead j k l)) *
              (ζL (emCovDerivHead j k l) m * T.Z_loopPoly (emCovDerivHead j k l) m) := by
            ring
    hinr_shift_refl := by
      obtain ⟨v, hv⟩ := hw.hinr_shift_refl
      refine ⟨v, fun s ↦ (hv s).mono fun m hm x U ↦ ?_⟩
      have e : ∀ (y : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
          (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
          icnrInrCombo C R_aux (withLoopFactors T ζL hζL) s m y W =
            icnrInrCombo C R_aux T s m y W := by
        intro y W
        rcases s with w | (p | p) <;> rfl
      rw [e (cellRefl0 x) (reflLinkConfig0 U), e]
      exact hm x U }

end TowerStatement

section EndTheorem

set_option autoImplicit false
open Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfTheSmearedNumbersOnTheAxis4D
open Filter Topology Function MeasureTheory ProbabilityTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.RegionConditionalExpectation4D Aperanton.FineFibreGaussianShift4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D
open Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D
open Aperanton.MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (TwoPointCarry)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (CoverTwoAndFourPointCarryLayer2AHyp FourPointCarry
    su2_coverSpanningCutSetLayer2AHyp_of_two_carries_twoLoop)
open Aperanton.SignedWilsonIntervals4D (ColdSchedule)
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
  (FreeBaseTowerClassLayer3BAtScheduleLimitHyp)
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D (su2_carrier_faithful)
open Aperanton.CompleteTheoryFromTheSpanningCutSetStatementWithItsGreatestGap4D
  (complete_of_cold_schedule_and_spanning_cut_set)
open Aperanton.EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D
  (su2_carrier_wilsonPlaq su2_carrier_cR simpleLieDim_su2)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (CoverTwoPointCarryLayer2AHyp su2_coverSpanningCutSetLayer2AHyp_of_carry_twoLoop)
open Aperanton.SplitOfTheExcessVarianceOfABoxAtAReferenceOutsideFieldWithItsCasimirTerm4D
  (momentClause_of_split)
open Aperanton.FourPointClauseFromTheThirdCumulantExcessOfAReflectedPairAtTheLargeRungs4D
  (rungPairing)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (rungStressPairing rungStressThird exists_fourPointClause_of_stress_limits)
open Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D
  (StressThreePointLimits CoverSplitVarianceCarryAndStressLimitsLayer2AHyp)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (TwoPointStepsBeyondReach)
open Aperanton.EndTheoremsOfSU2WithTheStepsOfItsTwoPointFunctionBeyondTheReachOfItsLaw4D
  (CoverSplitVarianceStepsAndStressLimitsLayer2AHyp
    su2_complete_of_cold_schedule_split_steps_and_stress_limits)
open Aperanton.LimitsOfTheReflectedPairingsOfTheSmearedCubeFieldsOfSU2FromItsTwoPointSteps4D
  (StressTwoLimitsAtSmallSupports
    su2_stressThreePointLimits_of_steps_and_small_supports_twoLoop)
open Aperanton.AnnulusMomentBoundsInThePlaceOfTheExponentialMomentClauseOfTheSecondPremise4D
  (CoverAnnulusOrdersLayer2AHyp)
open Aperanton.CompleteTheoryFromAnnulusMomentBoundsInThePlaceOfTheExponentialMomentClause4D
  (complete_of_cold_schedule_and_annulus_orders)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (su2_two_point_clause_of_carry one_loop_relation_twoLoop)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (su2_hUrs_of_carry)
open Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D
  (fourPointConjunct_of_stressThreePointLimits)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (su2_twoPointCarry_of_steps_beyond_reach_twoLoop)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (exists_fourPointClause_of_stress_excess)
open scoped Real
open Aperanton.EndTheoremsOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndEachFourPointForm4D
open Aperanton.EndTheoremOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndTheStressAxisCarry4D
  (CoverAnnulusOrdersStepsAndStressAxisCarryLayer2AHyp)
open Aperanton.TowerStatementWithGrowingCurvature4D
  (FreeBaseTowerClassWithGrowthAtScheduleLimitHyp)
open Aperanton.EndTheoremsAtTheTowerStatementWithGrowth4D
  (su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_excess_grow)
open Aperanton.EndTheoremsAtTheTowerStatementWithGrowthAtABaseExponent4D
  (su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_smeared_axis_carry_base)
open Aperanton.TowerStatementOfSU2FromThreeCarries4D
open Aperanton.TowerWithFourKindsOfCurvatureRows4D
  (fourKindGrowth twoLoopBetaSchedule_le_level_linear twoLoopSpacing_eq_div_two_pow)
open Aperanton.FourKindTowerAtABaseExponent4D (withCurvExponent)
open Aperanton.FloorsOfTheReflectedPairsOfSU2FromACarry4D (PairCarry pseudoPair stressPair)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D (normSq)
open Aperanton.FourKindTowerDifferencePairCarryOfSU2 (DiffPairCarry)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D (canonicalReflWiredPUV)
open Aperanton.ClayCompleteJaffeWittenTarget4D (DisplacedPlaqMonomial4D oneLoopBetaSlope4D)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D (faithfulOneLoopSlope)
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
  (faithfulTwoLoopBetaSchedule_eq_mul_twoLoopBetaSchedule)
open Aperanton.UVOctaveScales4D (killingCouplingRatio)
open Aperanton.SimpleLieKillingCasimir4D (killingRatio killingRatio_pos)
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D (su2_carrier_faithful)
open Aperanton.EndTheoremOfSU2WithThreeTowerCarries4D
open Aperanton.TowerPairRungStepsOfSU2 (PairRungSteps su2_threeTowerCarries_of_rungSteps)
open Aperanton.FourKindTowerDifferencePairCarryOfSU2 (diffPair)
open Aperanton.FiveStatementsOfTheTowerStatement4D
open Aperanton.CarriesOfTheSmearedNumbersOnTheAxisFromTheirStepsOverSingleRungs4D
  (CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp
    smearedAxisCarryBundle_of_smearedAxisStepsBundle)
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
  (JointExcessVarianceHyp)
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D (idcRawField)
open Aperanton.FreeBaseTowerClassLayer3BReduction4D (freeBaseRenorm4D)
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D (HasPolyBoundedRenormMultipliers4D)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
  (IsReflWiredRenormPackage4D)
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D (nonTagBijectiveEmbed)
open Aperanton.TowerPairRungStepsAtInfinitelyManyLevels
  (PairRungStepsFrequently su2_threeTowerCarries_of_frequentRungSteps)

local notation "L₂" => su2IsCompactConnectedSimpleLieGroup
local notation "F₂" =>
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful

/-! ## Section 5. The end theorem on every base tower of the class with the two rows -/

/-- **THE END THEOREM OF SU(2) ON EVERY BASE TOWER OF THE CLASS WITH THE TWO ROWS.** IF a cold
schedule of the defining carrier of SU(2); the bundle with the moment bounds of the annulus
mean, the midpoint clause, the steps of the two-point function and the steps of the smeared
numbers of the four-point member, along its schedule of two loops on the tori of a `K` with
`m ≤ K m`; a tower `T` with the laws of the class of root 846 at exponents `p_uv` (the
polynomial bound of its multipliers, the reflection-wired package, a nonzero limit of its
trace mixing), with the exponent `4` at the curvature tags, at the pseudoscalar tag and at the
stress tag `(0, 1)`, with the pseudoscalar multiplier `a_m⁻⁴` and the off-diagonal stress
multiplier `β_m a_m⁻⁴`; the steps `PairRungStepsFrequently` of the pseudoscalar pair, of the
stress pair and of the pair of the difference field with the factor of the fourth kind;
`fourKindGrowth ^ k * a → 0` for every `k`; the joint excess variance of root 2314 for the raw
fields of the tower with the four-kind rows on `T` at the exponents `p_uv` with the curvature
tags set to `q`; and the rotation conjunct, the Ward conjunct, the conjuncts of every limit
and the conjuncts of the expansion of that tower, THEN `GroundedYangMills4D`,
`ClayCompleteYangMills4D` and `ClayCompleteFaithfulYangMills4D` of SU(2) are inhabited. The
word rows and the loop rows of `T` are free within the laws of the class. -/
theorem su2_complete_of_cold_schedule_frequent_steps_and_five_statements_on_base
    {ℓ_conf z_tr₀ : ℝ} (hℓ : 0 < ℓ_conf) (hz_ne : z_tr₀ ≠ 0) {M : ℕ} [NeZero M] {b : ℝ}
    {e : ℕ → ℝ} (hcs : ColdSchedule F₂ M b e) (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp F₂ hℓ M K
      (faithfulTwoLoopBetaSchedule F₂ b e))
    (T : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ) (ζs ζp ζT ζW : ℕ → ℝ)
    (hW : ∀ m : ℕ, 0 < ζW m)
    (hpolyT : HasPolyBoundedRenormMultipliers4D
      (su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 1)
      su2IsCompactConnectedSimpleLieGroup.repDim su2IsCompactConnectedSimpleLieGroup.repDim
      (twoLoopSpacing ℓ_conf M) T)
    (hwT : IsReflWiredRenormPackage4D su2IsCompactConnectedSimpleLieGroup.carrier
      (FaithfulGaugeCarrier.rep F₂) M K (twoLoopSpacing ℓ_conf M) T p_uv nonTagBijectiveEmbed)
    (htrT : Tendsto T.Z_trace_mix atTop (𝓝 z_tr₀))
    (hp4 : p_uv (embedTag4D (.curvQuad 0 1 2 3)) = 4)
    (hp0 : p_uv (embedTag4D .pseudoscalar0mp) = 4)
    (hp1 : p_uv (embedTag4D (.stress2pp 0 1)) = 4)
    (hT0 : ∀ m : ℕ, T.Z_0mp m = (twoLoopSpacing ℓ_conf M m)⁻¹ ^ 4)
    (hT1 : ∀ m : ℕ, T.Z_2pp_off m =
      twoLoopBetaSchedule SU2Group L₂ b e m * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ 4)
    (hrate : ∀ k : ℕ, Tendsto
      (fun m : ℕ ↦ fourKindGrowth ζs ζp ζT ζW m ^ k * twoLoopSpacing ℓ_conf M m)
      atTop (𝓝 0))
    (q : ℕ)
    (h0 : PairRungStepsFrequently (pseudoPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e) (fun _ ↦ True))
    (h1 : PairRungStepsFrequently (stressPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2))
    (h2 : PairRungStepsFrequently (diffPair ζW ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2))
    {c_weib : FullChannelIdx4D → ℝ} (hcw : ∀ α, 0 < c_weib α)
    {r_UV γ_lf C_v D : ℝ} (hr : 0 < r_UV) (hγ : 0 < γ_lf) (hCv : 0 ≤ C_v) (hD : 0 ≤ D)
    (hjoint : JointExcessVarianceHyp (FaithfulGaugeCarrier.wilsonPlaq F₂) ℓ_conf M K
      (twoLoopBetaSchedule SU2Group L₂ b e) (withCurvExponent p_uv q) c_weib
      (idcRawField L₂ F₂ ℓ_conf M b e K
        (freeBaseRenorm4D L₂ F₂ M b e K (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW))
        (withCurvExponent p_uv q)) r_UV γ_lf C_v D)
    (hrot : RotationConjunctOfTheTowerAtScheduleHyp L₂ F₂ F₂ ℓ_conf M b e K
      (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW) (withCurvExponent p_uv q))
    (hward : WardConjunctOfTheTowerAtScheduleHyp L₂ F₂ ℓ_conf M b e K
      (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW))
    (hlim : EveryLimitConjunctsOfTheTowerAtScheduleLimitHyp L₂ F₂ ℓ_conf M b e K
      (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW))
    (hexp : ExpansionConjunctsOfTheTowerAtScheduleLimitHyp L₂ F₂ F₂ ℓ_conf M b e K
      (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW) (withCurvExponent p_uv q)) :
    Nonempty (GroundedYangMills4D SU2Group L₂) ∧
    Nonempty (ClayCompleteYangMills4D SU2Group L₂) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D SU2Group F₂) := by
  have hKtop : Tendsto K atTop atTop := tendsto_atTop_mono hK tendsto_id
  obtain ⟨c0, c1, c2⟩ := su2_threeTowerCarries_of_frequentRungSteps L₂ F₂ rfl
    (su2_carrier_wilsonPlaq su2_carrier_faithful) hℓ M K
    (twoLoopBetaSchedule SU2Group L₂ b e) ζW h0 h1 h2
  exact su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_smeared_axis_carry_base
    hℓ hcs K hK
    (smearedAxisCarryBundle_of_smearedAxisStepsBundle F₂ hℓ M K
      (faithfulTwoLoopBetaSchedule F₂ b e) h2A)
    (su2_towerStatementAtBase_of_three_carries_on_base L₂ F₂ F₂ rfl
      (su2_carrier_wilsonPlaq su2_carrier_faithful) hℓ hz_ne M b e ζs ζp ζT ζW K T p_uv
      (fun m ↦ su2_twoLoopBetaSchedule_pos hcs m) hW hpolyT hwT htrT hp4 hp0 hp1 hT0 hT1
      hrate q (by norm_num) (by norm_num) (by norm_num) c0 c1 c2
      (remainingConjuncts_of_five_statements L₂ F₂ F₂ ℓ_conf M b e K _ _
        (annulusBound_of_jointExcessVariance L₂ F₂ F₂ hℓ M b e hKtop _ _ hcw hr hγ hCv hD
          hjoint)
        hrot hward hlim hexp))

end EndTheorem

end

end Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClass4D
