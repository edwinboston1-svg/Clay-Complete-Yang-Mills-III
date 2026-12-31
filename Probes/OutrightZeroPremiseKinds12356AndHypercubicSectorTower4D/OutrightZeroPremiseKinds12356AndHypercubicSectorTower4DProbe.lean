/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D

/-!
# Positive KATs & Axiom Audit for `OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D`
-/

set_option autoImplicit false

namespace Aperanton.OutrightZeroPremiseKindsProbe

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe Aperanton.ClayMillenniumSpec4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.UVOctaveScales4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.ContinuumO4Restoration4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D

/-- `K1`: Concrete `SU2Group` instantiation verifying Kind-5 signs (`#14–#15`), all `22` Kind-6
    sector & `toBasis` laws (`#17–#38`), and `hypercubicReflWiredTower4D` Kinds 1, 2, 3 (`#1–#5`,
    `#10–#12`) at `ℓ_conf = 1, M₁ = 2` with zero open premises. -/
theorem kat1_su2_outright_kinds12356_at_unit_conf :
    let hℓ : (0 : ℝ) < 1 := zero_lt_one
    let base_renorm := hypercubicBaseRenorm4D su2IsCompactConnectedSimpleLieGroup
      su2FaithfulGaugeCarrier hℓ 2 0 (fun _ ↦ 0) (fun m ↦ m)
    (∀ α : FullChannelIdx4D, fullThetaSign4D α = 1 ∨ fullThetaSign4D α = -1) ∧
    (∀ u : Σ s : FullSectorIdx4D, Fin (fullSecDim4D s),
      fullBijectiveToBasis (fullBasisChan4D u) = Finsupp.single u 1) ∧
    Tendsto base_renorm.Z_trace_mix atTop (𝓝 (1 : ℝ)) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ),
      0 ≤ hypercubicRawBound4D su2IsCompactConnectedSimpleLieGroup su2FaithfulGaugeCarrier
        hℓ 2 0 (fun _ ↦ 0) (fun k ↦ k) α m) := by
  have hk56 := outright_zeroPremise_kind5_signs_and_all22_kind6_sectorLaws
  have hk123 := hypercubicReflWiredTower4D_signedPerm384_and_outright_kinds123
    su2IsCompactConnectedSimpleLieGroup su2FaithfulGaugeCarrier zero_lt_one 2 0 (fun _ ↦ 0)
    (fun m ↦ m)
  exact ⟨hk56.2.1, hk56.2.2.2.2.2.2.2.2.1, hk123.2.2.2.2.2.1,
    hk123.2.2.2.2.2.2.2.2.1⟩

/-- `K2`: Concrete `SU2Group` contrast on `w₀ = [(0, 0, 1)]`: `canonicalReflWiredTower4D` breaks
    `(1 ↔ 2)` spatial axis permutation by `+4`, whereas `hypercubicReflWiredTower4D` satisfies
    exact finite-rung `384`-element `SignedPerm4` Schwinger invariance across all `g : SignedPerm4`
    and all `m, n`. -/
theorem kat2_su2_plaq01_canonical_breaks_perm12_vs_hypercubic_signedPerm384 :
    (∃ U_w : Link4D (cube4 2) → SU2Group,
      displacedPlaqCombo su2GaugeCarrier.wilsonPlaq [(0, 0, 1)]
          ((canonicalReflWiredTower4D (fun _ ↦ 1) (fun _ ↦ zero_lt_one)).polyMix [(0, 0, 1)] 0)
          (actSite (ofPerm (Equiv.swap 1 2)) (isoCompat 2 (ofPerm (Equiv.swap 1 2)))
            (0 : Site4D (cube4 2)))
          (actConfIso SU2Group (ofPerm (Equiv.swap 1 2)) U_w) -
        displacedPlaqCombo su2GaugeCarrier.wilsonPlaq [(0, 0, 1)]
          ((canonicalReflWiredTower4D (fun _ ↦ 1) (fun _ ↦ zero_lt_one)).polyMix [(0, 0, 1)] 0)
          0 U_w = 4) ∧
    (∀ (m : ℕ) (g : SignedPerm4) (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ),
      letI : ∀ k : ℕ, NeZero (twoLoopTorusSide 2 (fun r ↦ r) k) := fun k ↦
        ⟨(twoLoopTorusSide_pos (by decide : 0 < 2) (fun r ↦ r) k).ne'⟩
      let base_renorm := hypercubicBaseRenorm4D su2IsCompactConnectedSimpleLieGroup
        su2FaithfulGaugeCarrier zero_lt_one 2 0 (fun _ ↦ 0) (fun r ↦ r)
      let P_ctr := mcMixCenteredRenormTower4D su2IsCompactConnectedSimpleLieGroup.carrier
        (twoLoopTorusSide 2 (fun r ↦ r))
        (twoLoopBetaSchedule SU2Group su2IsCompactConnectedSimpleLieGroup 0 (fun _ ↦ 0))
        base_renorm
      latticeSchwinger su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          (twoLoopBetaSchedule SU2Group su2IsCompactConnectedSimpleLieGroup 0 (fun _ ↦ 0) m)
          (cube4 (twoLoopTorusSide 2 (fun r ↦ r) m)) (twoLoopSpacing 1 2 m)
          (latticeChannelObs4D su2IsCompactConnectedSimpleLieGroup.carrier
            su2FaithfulGaugeCarrier.rep (twoLoopTorusSide 2 (fun r ↦ r))
            (fun j ↦ rescaledCubeField su2IsCompactConnectedSimpleLieGroup.carrier
              (canonicalCubeScale (killingRatio su2IsCompactConnectedSimpleLieGroup)
                (twoLoopSpacing 1 2) j)
              (twoLoopBetaSchedule SU2Group su2IsCompactConnectedSimpleLieGroup 0 (fun _ ↦ 0) j)
              (cube4 (twoLoopTorusSide 2 (fun r ↦ r) j)))
            P_ctr (embedPoly4D [(0, 0, 1)]) m) n (schwartzO4N n (toOrthogonal g) F) =
        latticeSchwinger su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          (twoLoopBetaSchedule SU2Group su2IsCompactConnectedSimpleLieGroup 0 (fun _ ↦ 0) m)
          (cube4 (twoLoopTorusSide 2 (fun r ↦ r) m)) (twoLoopSpacing 1 2 m)
          (latticeChannelObs4D su2IsCompactConnectedSimpleLieGroup.carrier
            su2FaithfulGaugeCarrier.rep (twoLoopTorusSide 2 (fun r ↦ r))
            (fun j ↦ rescaledCubeField su2IsCompactConnectedSimpleLieGroup.carrier
              (canonicalCubeScale (killingRatio su2IsCompactConnectedSimpleLieGroup)
                (twoLoopSpacing 1 2) j)
              (twoLoopBetaSchedule SU2Group su2IsCompactConnectedSimpleLieGroup 0 (fun _ ↦ 0) j)
              (cube4 (twoLoopTorusSide 2 (fun r ↦ r) j)))
            P_ctr (embedPoly4D [(0, 0, 1)]) m) n F) :=
  ⟨canonicalReflWired_plaq01_breaks_perm12_on_su2 (by decide : 2 ≤ 2)
    (fun _ ↦ zero_lt_one) 0,
   (hypercubicReflWiredTower4D_signedPerm384_and_outright_kinds123
      su2IsCompactConnectedSimpleLieGroup su2FaithfulGaugeCarrier zero_lt_one 2 0
      (fun _ ↦ 0) (fun r ↦ r)).2.2.1 [(0, 0, 1)]⟩

/-- `K3`: Concrete `SU2Group` `cube4 4` refusal of `Higher = PEmpty` (`emptyHigherEmbed4D`) for
    Kind-6 Conjunct `#25` under `canonicalReflWiredTower4D`. -/
theorem kat3_su2_pempty_higher_refutes_toBasis_clause25 :
    ¬ ∃ toBasis : FullChannelIdx4D →
        ((Σ s : KroneckerSectorIdx PEmpty,
          Fin (kroneckerSecDim (fun h : PEmpty ↦ h.elim) s)) →₀ ℝ),
      ∀ (α : FullChannelIdx4D) (U : Link4D (cube4 4) → SU2Group),
        latticeChannelObs4D su2GaugeCarrier su2FundRep (fun _ ↦ 4) (fun _ _ _ ↦ 0)
            (canonicalReflWiredTower4D (fun _ ↦ 1) (fun _ ↦ zero_lt_one)) α 0 0 U =
          ∑ u ∈ (toBasis α).support,
            toBasis α u *
              latticeChannelObs4D su2GaugeCarrier su2FundRep (fun _ ↦ 4) (fun _ _ _ ↦ 0)
                (canonicalReflWiredTower4D (fun _ ↦ 1) (fun _ ↦ zero_lt_one))
                (kroneckerBasisEmbed emptyHigherEmbed4D u) 0 0 U := by
  refine pempty_higher_refutes_toBasis_clause25_on_su2 (fun _ _ _ ↦ 0) (fun _ _ _ ↦ rfl)
    (canonicalReflWiredTower4D (fun _ ↦ 1) (fun _ ↦ zero_lt_one)) ?_
  let w_far : DisplacedPlaqMonomial4D := [(![0, 2, 0, 0], ((0 : Fin 4), (1 : Fin 4)))]
  change (if w_far = reflPlaqWordAt0 w_far then [] else [(1, reflPlaqWordAt0 w_far)]) = []
  have hw : reflPlaqWordAt0 w_far = w_far := by
    simp only [w_far, reflPlaqWordAt0, List.map, true_or, ↓reduceIte]
    congr 2
    funext α; fin_cases α <;> rfl
  rw [hw, ite_eq_left rfl]


end Aperanton.OutrightZeroPremiseKindsProbe
