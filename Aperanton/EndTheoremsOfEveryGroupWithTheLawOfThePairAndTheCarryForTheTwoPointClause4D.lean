/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ShortDistanceLawOfATwoPointFunctionFromItsLatticeScaleLawAndItsCarry4D
import Aperanton.CompleteTheoryFromAnnulusMomentBoundsInThePlaceOfTheExponentialMomentClause4D

/-!
# The end theorems of every group from the law of the pair and the carry

Namespace
`Aperanton.EndTheoremsOfEveryGroupWithTheLawOfThePairAndTheCarryForTheTwoPointClause4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The end theorem `complete_of_cold_schedule_and_spanning_cut_set` of root 1594 and, with moment
bounds, the end theorem `complete_of_cold_schedule_and_annulus_orders` of root 2374, for a
simply connected compact group with a datum `L` and a faithful carrier; the law and the carry
`TwoPointLawAndCarry` and the bundle `CoverTwoPointLawAndCarryLayer2AHyp` of root 2408; the
second premise with moment bounds `CoverAnnulusOrdersLayer2AHyp` of root 2371.

## What it proves

* `CoverAnnulusOrdersLawAndCarryLayer2AHyp`: the bundle `CoverAnnulusOrdersLayer2AHyp` with the
  law and the carry `TwoPointLawAndCarry`, at the constant of the group, in the place of its
  two-point clause; its three other clauses are those of `CoverAnnulusOrdersLayer2AHyp`.
* `coverAnnulusOrdersLayer2AHyp_of_law_and_carry`: along couplings with the one-loop relation
  `log (1 / a m) / β m → 1 / c_1`, `c_1` the one-loop slope of the carrier, that bundle gives
  `CoverAnnulusOrdersLayer2AHyp`, for every group.
  `coverAnnulusOrdersLayer2AHyp_of_law_and_carry_twoLoop`: the same along every faithful
  two-loop schedule with `δβ → 0`, with no hypothesis on the one-loop relation.
* `complete_of_cold_schedule_law_and_carry`: THE END THEOREM OF ROOT 1594 FOR EVERY GROUP WITH
  THE LAW AND THE CARRY. For a simply connected compact group with a datum `L` whose carrier
  is faithful: from one cold schedule, the bundle `CoverTwoPointLawAndCarryLayer2AHyp` and the
  tower statement, the three structures of the finish line are inhabited.
* `complete_of_cold_schedule_annulus_orders_law_and_carry`: THE SAME FOR THE END THEOREM WITH
  MOMENT BOUNDS of root 2374, from the bundle `CoverAnnulusOrdersLawAndCarryLayer2AHyp`.

## The constant at the values the hypotheses force

The constant of the law is `cAFCube d c_R N_g · c_R² c_1² = N_g / (12 π⁴ d²)` (root 2408): for
SU(2), `1 / (16 π⁴)`; for SU(3) in the fundamental representation, `2 / (27 π⁴)`.

## The controls

For SU(2) the law of the pair is a theorem (root 2354) and the bundle follows from the carry
alone (root 2408); for the other groups the law is a hypothesis of the bundle. The three other
clauses and the two other premises pass unchanged: the statements are those of roots 1594 and
2374 with one clause exchanged.

## The field it works towards

The premise `h2A` of the end theorems of roots 1594 and 2374, in its two-point clause, for
every simply connected compact simple group: after this root the two end theorems read, in
the place of that clause, the law of the two-point function of the cube field at a window of
lattice distances with the constant `N_g / (12 π⁴ d²)`, and its carry beyond the window.
-/

set_option autoImplicit false

namespace Aperanton.EndTheoremsOfEveryGroupWithTheLawOfThePairAndTheCarryForTheTwoPointClause4D

noncomputable section

section Bundle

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
open Aperanton.AnnulusMomentBoundsInThePlaceOfTheExponentialMomentClauseOfTheSecondPremise4D
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (one_loop_relation_twoLoop)
open Aperanton.ShortDistanceLawOfATwoPointFunctionFromItsLatticeScaleLawAndItsCarry4D
  (TwoPointLawAndCarry two_point_clause_of_law_and_carry)
open scoped Real

/-- THE SECOND PREMISE WITH MOMENT BOUNDS, THE LAW AND THE CARRY. The bundle
`CoverAnnulusOrdersLayer2AHyp` of root 2371 with the law and the carry `TwoPointLawAndCarry`, at
the constant of the group, in the place of its two-point clause. The three other clauses are
those of `CoverAnnulusOrdersLayer2AHyp`. -/
def CoverAnnulusOrdersLawAndCarryLayer2AHyp
    {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (C_ann δ_uv : ℝ) (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ),
    1 ≤ C_ann ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < δ4 ∧
    (∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦ |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m)
              (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 U| ^ k) ≤
          (F_sc.c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ)))) ∧
    (∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ} (F_s : OffDiagSchwartzSubmodule k),
      IsOffDiagWithSep k δ R_s F_s.1 →
      ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (ε_mid : ℕ → ℝ) (C_reg : ℝ) (p_k : ℕ),
        (∀ m : ℕ, 0 ≤ ε_mid m) ∧
        Tendsto ε_mid atTop (𝓝 0) ∧
        0 ≤ C_reg ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
          K_iso m (o4EquivN k Q x) = K_iso m x) ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
          ContDiff ℝ (2 : ℕ)
            (fun x : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 x * ((K_iso m x : ℝ) : ℂ))) ∧
        ∀ᶠ m : ℕ in atTop,
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let N_m := twoLoopTorusSide M₁ K m
          let φ_m := faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m) (cube4 N_m)
          (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
            ‖fderiv ℝ (fderiv ℝ
              (fun z : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 z * ((K_iso m z : ℝ) : ℂ))) x‖ ≤
              C_reg * (1 + |Real.log a_m|) ^ p_k) ∧
          (∀ n : Fin k → Fin 4 → ℤ,
            gridMidpointN a_m k n ∈ offDiagShell4D k δ →
            (∀ i : Fin k, euclidNormSq4 (gridMidpointN a_m k n i) ≤ R_s ^ 2) →
            |siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 N_m) φ_m k
                (fun i ↦ idxSite (cube4 N_m) (n i)) -
              K_iso m (gridMidpointN a_m k n)| ≤
              ε_mid m)) ∧
    TwoPointLawAndCarry F_sc ℓ_conf M₁ K β_sc
      (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc) *
        (F_sc.c_R ^ 2 * faithfulOneLoopSlope F_sc ^ 2)) ∧
    (∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
          β_sc (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖)

/-- THE SECOND PREMISE WITH MOMENT BOUNDS FROM THE LAW AND THE CARRY, FOR EVERY GROUP. Along
couplings with the one-loop relation, the bundle with the law and the carry gives
`CoverAnnulusOrdersLayer2AHyp`. -/
theorem coverAnnulusOrdersLayer2AHyp_of_law_and_carry
    {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) {β_sc : ℕ → ℝ}
    (hAF : Tendsto (fun m => Real.log (1 / twoLoopSpacing ℓ_conf M₁ m) / β_sc m) atTop
      (𝓝 (1 / faithfulOneLoopSlope F_sc)))
    (h : CoverAnnulusOrdersLawAndCarryLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc) :
    CoverAnnulusOrdersLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc := by
  obtain ⟨C_ann, δ_uv, T₀, δ4, hC, huv, huv1, hδ4, hmom, hmid, hlc, hUrs⟩ := h
  exact ⟨C_ann, δ_uv, fun _ _ => 0, 0, T₀, δ4, hC, huv, huv1, hδ4, hmom, hmid,
    two_point_clause_of_law_and_carry L_sc F_sc hℓ K hAF hlc (fun _ _ => 0) 0, hUrs⟩

/-- THE SECOND PREMISE WITH MOMENT BOUNDS FROM THE LAW AND THE CARRY ALONG A TWO-LOOP SCHEDULE,
FOR EVERY GROUP. -/
theorem coverAnnulusOrdersLayer2AHyp_of_law_and_carry_twoLoop
    {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ)
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross) {δβ : ℕ → ℝ}
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (h : CoverAnnulusOrdersLawAndCarryLayer2AHyp L_sc F_sc ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ)) :
    CoverAnnulusOrdersLayer2AHyp L_sc F_sc ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ) := by
  have h1 := one_loop_relation_twoLoop F_sc hℓ (M₁ := M₁) hβc hδ_lo hδ_zero
  have e : (11 / (24 * π ^ 2))⁻¹ / F_sc.c_R = 1 / faithfulOneLoopSlope F_sc := by
    unfold faithfulOneLoopSlope
    rw [one_div, mul_inv]
    exact div_eq_mul_inv _ _
  rw [e] at h1
  exact coverAnnulusOrdersLayer2AHyp_of_law_and_carry L_sc F_sc hℓ K h1 h

end Bundle

section EndTheorem

open Filter Topology MeasureTheory
open scoped InnerProductSpace
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.SignedWilsonIntervals4D
open Aperanton.OnePhysicalTorusSequence4D Aperanton.FullEnergySpectrum4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.CompleteTheoryFromTheSpanningCutSetStatementWithItsGreatestGap4D
open Aperanton.AnnulusMomentBoundsInThePlaceOfTheExponentialMomentClauseOfTheSecondPremise4D
open Aperanton.CompleteTheoryFromAnnulusMomentBoundsInThePlaceOfTheExponentialMomentClause4D
open Aperanton.ShortDistanceLawOfATwoPointFunctionFromItsLatticeScaleLawAndItsCarry4D
  (CoverTwoPointLawAndCarryLayer2AHyp coverSpanningCutSetLayer2AHyp_of_law_and_carry_twoLoop)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]

/-- THE END THEOREM OF ROOT 1594 FOR EVERY GROUP, WITH THE LAW OF THE PAIR AND THE CARRY IN THE
PLACE OF ITS TWO-POINT CLAUSE. From one cold schedule of the carrier, the bundle of the second
input with the law and the carry, and the tower statement, on the tori of any `K` with
`m ≤ K m`: the three structures of the finish line are inhabited. -/
theorem complete_of_cold_schedule_law_and_carry
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M b e)
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverTwoPointLawAndCarryLayer2AHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M K
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) b e))
    (hfb : FreeBaseTowerClassLayer3BAtScheduleLimitHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M b e K) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D G
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)) := by
  have hcs' := hcs
  obtain ⟨hb, hlo, h0, _⟩ := hcs
  exact complete_of_cold_schedule_and_spanning_cut_set L hfaith hℓ hcs' K hK
    (coverSpanningCutSetLayer2AHyp_of_law_and_carry_twoLoop L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ K hb hlo h0 h2A) hfb

/-- THE END THEOREM WITH MOMENT BOUNDS OF ROOT 2374 FOR EVERY GROUP, WITH THE LAW OF THE PAIR AND
THE CARRY IN THE PLACE OF ITS TWO-POINT CLAUSE. -/
theorem complete_of_cold_schedule_annulus_orders_law_and_carry
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M b e)
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverAnnulusOrdersLawAndCarryLayer2AHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M K
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) b e))
    (hfb : FreeBaseTowerClassLayer3BAtScheduleLimitHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M b e K) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D G
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)) := by
  have hcs' := hcs
  obtain ⟨hb, hlo, h0, _⟩ := hcs
  exact complete_of_cold_schedule_and_annulus_orders L hfaith hℓ hcs' K hK
    (coverAnnulusOrdersLayer2AHyp_of_law_and_carry_twoLoop L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ K hb hlo h0 h2A) hfb

end EndTheorem

end

end Aperanton.EndTheoremsOfEveryGroupWithTheLawOfThePairAndTheCarryForTheTwoPointClause4D
