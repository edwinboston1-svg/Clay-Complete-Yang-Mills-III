/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D

/-!
# The Layer-3A transfer at the identity cover, and the Clay-complete join for a simply
  connected group without a Layer-3A hypothesis
  (`Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D`)

Staked before the first compile in
`DOCS/III-UNB-AND-SPANNING-CUT-SET-LAYER2A-JOIN-GROUNDED-WELD-4D-PREREGISTRATION.md`, section 9
(commit `23da9d5a88`), rows `IC1`, `IC2`, `IC3`.

## What this file proves

- `IC1` (`killingRatios_eq_one_of_same_killing`): for a faithful carrier `F_sc` on `G` itself, of
  the dimension of `L.carrier` and with `F_sc.c_R = killingRatio L`, both
  `killingCouplingRatio F_sc L` and `killingAmplitudeRatio F_sc L` are `1`.
- `IC2` (`layer3A_transfer_of_same_plaq_and_killing`): for such `F_sc` with
  `F_sc.wilsonPlaq = L.carrier.wilsonPlaq`, the statement `hlayer3A_transfer` of `MGFW3a`
  (`subExpMGF_fourLayer_clayComplete4D`) at the cover `G_sc = G` and the shift `Δβ_1loop = 0`,
  with no analytic hypothesis: the two site correlations it compares are the same number, the
  error sequence is `0` and the radius is `1`.
- `IC3` (`spanningCutSet_clayComplete4D_of_simplyConnected`): for a simply connected `G` and
  such `F_sc`, with the cover map `MonoidHom.id G`: the conclusion of `J2`
  (`GroundedYangMills4D`, `ClayCompleteYangMills4D`, the faithful form) with no Layer-3A
  hypothesis and no shift.

## What this file does not prove

`IC3` is conditional. Its hypotheses, by name: `hcold_sc` (a cold box at every step of the
faithful two-loop schedule of `F_sc`), `hlayer2A_span` (the Layer-2A bundle `J0` on the
spanning-cut-set event, with its conjuncts `hmgf`, `hmid_tendsto`, `hcoarse_af` and the
four-point lower bound, asked for every `M₁`, every divergent `K` and every faithful two-loop
schedule that is cold at the dyadic sides) and `hlayer3B` (the bundle
`Layer3BSubExpMGFWardOPEHyp` at the identity cover; among its conjuncts are an exponential
clustering bound at a rate `Δ_full`, the limits that state covariance and the Ward identity,
spectral witnesses and operator-product bounds). None of these is proved here.

Changed 2026-11-28 (section 9C of the Clay-synthesis stake page): `hlayer3B` of `IC3` is
`Layer3BSubExpMGFAtLatticeLimitHyp` at the identity cover and the shift `0`, the bundle under
the premises that the call site in `MGFW3a` holds; before this date it was asked of every
family `S` with the limit laws, and its excited-channel block of every mixed system, a form a
degenerate system refutes. No hypothesis is proved by this change.

`IC2` is the identity cover only. For a proper cover (a quotient group `G` of `G_sc`) the
Layer-3A transfer is still a hypothesis of `MGFW3a` and of `J2`.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. The
four-dimensional continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D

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
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D

noncomputable section

/-! ## Section 1 (`IC1`, `IC2`). The transfer at the identity cover -/

/-- The kernel of the identity map of a group is finite: it is the trivial subgroup. -/
theorem monoidHom_id_ker_finite (G : Type*) [Group G] :
    ((MonoidHom.id G).ker : Set G).Finite := by
  rw [MonoidHom.ker_id, Subgroup.coe_bot]
  exact Set.finite_singleton 1

/-- **`IC1` (`killingRatios_eq_one_of_same_killing`).** A faithful carrier on `G` itself, of the
    dimension of `L.carrier` and with the Killing ratio of `L`, has coupling ratio `1` and
    amplitude ratio `1` against `L`. -/
theorem killingRatios_eq_one_of_same_killing
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim) (hcR : F_sc.c_R = killingRatio L) :
    killingCouplingRatio F_sc L = 1 ∧ killingAmplitudeRatio F_sc L = 1 := by
  have hk : 0 < killingRatio L := killingRatio_pos L
  have hd : (0 : ℝ) < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two L.hrepDim)
  constructor
  · unfold killingCouplingRatio
    rw [hcR]
    exact div_self hk.ne'
  · unfold killingAmplitudeRatio
    rw [hcR]
    exact div_self (mul_pos hd (pow_pos hk 2)).ne'

/-- **`IC2` (`layer3A_transfer_of_same_plaq_and_killing`).** The Layer-3A transfer statement of
    the master weld at the identity cover and a zero shift. With `IC1` the coupling of the
    second site correlation is `1 * β_G + 0` and its scale is `1 * canonicalCubeScale ..`, and
    with `hplaq` its plaquette function and its field are those of the first: the difference is
    `0`. No hypothesis on the lattice measure is used. -/
theorem layer3A_transfer_of_same_plaq_and_killing
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    (ℓ_conf : ℝ) :
    ∀ {M₁ : ℕ} [NeZero M₁]
      {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G L ≤ β_cross →
      ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m) →
      Tendsto δβ atTop (𝓝 0) →
      ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      (∀ m : ℕ,
        swapDefect4D G F_sc.wilsonPlaq
          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + 0)
          (dyadicConfBase M₁ m) ≤ 1 / 80) →
      ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
        ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
          ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
            y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
            let β_G := twoLoopBetaSchedule G L β_cross δβ m
            let β_sc := killingCouplingRatio F_sc L * β_G + 0
            let Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
            let Z_sc := killingAmplitudeRatio F_sc L *
              canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
            |siteCorr L.carrier.wilsonPlaq β_G (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (rescaledCubeField L.carrier Z_G β_G (cube4 (twoLoopTorusSide M₁ K m))) k y -
              siteCorr F_sc.wilsonPlaq β_sc (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F_sc Z_sc β_sc
                  (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m := by
  obtain ⟨hc, ha⟩ := killingRatios_eq_one_of_same_killing L F_sc hcR
  have hfield : ∀ (Z β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      faithfulRescaledCubeField F_sc Z β N = rescaledCubeField L.carrier Z β N := by
    intro Z β N _
    unfold faithfulRescaledCubeField rescaledCubeField
    rw [hplaq]
  intro _ _ _ _ _ _ _ _ _ _
  refine ⟨1, one_pos, ?_⟩
  intro _ _ _ _ _
  refine ⟨fun _ ↦ 0, tendsto_const_nhds, Eventually.of_forall ?_⟩
  intro _ _ _ _
  simp only [hc, ha, hcR, hplaq, hfield, one_mul, add_zero, sub_self, abs_zero, le_refl]

/-! ## Section 2 (`IC3`). The Clay-complete join for a simply connected group -/

/-- **`IC3` (`spanningCutSet_clayComplete4D_of_simplyConnected`).** `J2` at the identity cover
    of a simply connected group: the Layer-3A hypothesis is `IC2` and the shift is `0`. The cold
    boxes of the faithful two-loop schedule, the Layer-2A bundle `J0` and the Layer-3B bundle
    are hypotheses. -/
theorem spanningCutSet_clayComplete4D_of_simplyConnected
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3B : Layer3BSubExpMGFAtLatticeLimitHyp
      (iFinKerG := (monoidHom_id_ker_finite G).fintype)
      L F_sc (MonoidHom.id G) L ℓ_conf 0) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  spanningCutSet_fourLayer_clayComplete4D L F_sc L (MonoidHom.id G)
    (monoidHom_id_ker_finite G) hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span 0
    (layer3A_transfer_of_same_plaq_and_killing L F_sc hplaq hcR ℓ_conf) hlayer3B

end

end Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
