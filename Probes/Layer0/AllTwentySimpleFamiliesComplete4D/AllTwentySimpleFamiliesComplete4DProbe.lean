/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AllTwentySimpleFamiliesComplete4D

/-!
# Known answers `K1`–`K7` for `Aperanton.AllTwentySimpleFamiliesComplete4D`

Staked on `DOCS/III-CLAY-LAYER0-PETER-WEYL-EXCEPTIONAL-AND-UNIVERSAL-COVER-4D-PREREGISTRATION.md`,
section 9.3 (`4847d89568`), before the module was written.
-/

set_option autoImplicit false

namespace Aperanton.Probes.Layer0.AllTwentySimpleFamiliesComplete4D

open MeasureTheory Aperanton Aperanton.LatticeGaugeModel4D Aperanton.AllCompactSimpleLieGroups
open Aperanton.ClayYangMillsDefs Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.MonopoleFreeOpenCylinder4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.ClayCompleteJaffeWittenTarget4D Aperanton.QuotientDatumLabelGuard4D
open Aperanton.ClassicalSpAndSpinGroups4D Aperanton.ExceptionalCompactLieGroups4D
open Aperanton.AllTwentySimpleFamiliesComplete4D

/-- `K1`. Tag cardinality `20` and `SimplyConnectedSpace` for `SU(2)`, `SU(3)`, and `Sp(1)`. -/
theorem k1_card20_and_simplyConnected_concrete :
    Fintype.card CompactSimpleFamilyTag20 = 20 ∧
      SimplyConnectedSpace SU2Group ∧
      SimplyConnectedSpace (SUNGroup 3) ∧
      SimplyConnectedSpace (SpGroup 1) :=
  ⟨card_compactSimpleFamilyTag20, inferInstance, inferInstance, inferInstance⟩

/-- `K2`. Non-simple-connectivity of `SO(3)` (with `so3Relabelled` label `1`), `E_6^{ad}`,
`E_7^{ad}`, and `.suQuot 2 3`. -/
theorem k2_quotient_not_simplyConnected_and_guard :
    ¬ SimplyConnectedSpace (SONGroup 3) ∧
      so3Relabelled.quotientDatum.pi1Order = 1 ∧
      ¬ SimplyConnectedSpace E6AdCompactGroup ∧
      ¬ SimplyConnectedSpace E7AdCompactGroup ∧
      (∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
        (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
        (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
        (L_F : IsCompactConnectedSimpleLieGroup G_F)
        (_ : FaithfulGaugeCarrier G_F
          (CompactSimpleGaugeFamily.suQuot 2 3 (by decide) (by decide)
            (by decide)).faithfulRepDim),
        L_F.quotientDatum =
          (CompactSimpleGaugeFamily.suQuot 2 3 (by decide) (by decide)
            (by decide)).toCentralQuotientDatum ∧
        ¬ SimplyConnectedSpace G_F) :=
  ⟨so3_not_simplyConnectedSpace_and_guard_refusal.1,
    so3_not_simplyConnectedSpace_and_guard_refusal.2,
    exceptional_adjoint_not_simplyConnectedSpace.1,
    exceptional_adjoint_not_simplyConnectedSpace.2,
    all20_quotient_not_simplyConnectedSpace
      (CompactSimpleGaugeFamily.suQuot 2 3 (by decide) (by decide) (by decide)) (by decide)⟩

/-- `K3`. Unconditional `SU(3) → PSU(3)` universal cover (`r = 2, m = 3`), sheet count `3`, and 4D
`ymExpect4D` pullback. -/
theorem k3_psu3_simplyConnected_cover_and_ymExpect4D :
    SimplyConnectedSpace (SUNGroup 3) ∧
      ¬ SimplyConnectedSpace (SUNQuotientGroup 2 3) ∧
      Nat.card (sunQuotCover 2 3).ker = 3 ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (β : ℝ)
        (Obs : (Link4D N → SUNQuotientGroup 2 3) → ℝ), Continuous Obs →
        ymExpect4D (SUNGroup 3)
            ((sunQuotIsCompactConnectedSimpleLieGroup 2 3 (by decide) (by decide)
              (by decide)).carrier.wilsonPlaq ∘ sunQuotCover 2 3) β N
            (fun U ↦ Obs (fun e ↦ sunQuotCover 2 3 (U e))) =
          ymExpect4D (SUNQuotientGroup 2 3)
            (sunQuotIsCompactConnectedSimpleLieGroup 2 3 (by decide) (by decide)
              (by decide)).carrier.wilsonPlaq β N Obs := by
  have h := sunQuot_simplyConnected_universalCover_and_ymExpect4D 2 3
    (by decide) (by decide) (by decide)
  exact ⟨h.1, h.2.2.1, h.2.2.2.2.1, fun {N} _ β Obs hObs ↦ (h.2.2.2.2.2.2 β).2.2.2 Obs hObs⟩

/-- `K4`. Arbitrary compact connected simple `(G, L)` admits a faithful carrier and a
`SimplyConnectedSpace` universal cover. -/
theorem k4_arbitrary_simple_faithful_and_univCover
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    (∃ d : ℕ, Nonempty (FaithfulGaugeCarrier G d)) ∧
      ∃ (G_sc : Type) (_ : Group G_sc) (_ : TopologicalSpace G_sc)
        (_ : IsTopologicalGroup G_sc) (_ : CompactSpace G_sc) (_ : T2Space G_sc)
        (_ : SecondCountableTopology G_sc) (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc)
        (_ : SimplyConnectedSpace G_sc)
        (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
        (π : G_sc →* G),
        L_sc.quotientDatum.pi1Order = 1 ∧
        Continuous π ∧
        Function.Surjective π ∧
        π.ker ≤ Subgroup.center G_sc ∧
        (π.ker : Set G_sc).Finite ∧
        Measure.map π (probHaar G_sc) = probHaar G :=
  ⟨exists_faithfulGaugeCarrier_of_simple G L,
    exists_simplyConnected_universalCover_of_simple G L⟩

/-- `K5`. `every_compactSimpleGaugeFamily_realized` across all `20` families, including the 4D
`wilsonProb4D` single-plaquette bound. -/
theorem k5_every_compactSimpleGaugeFamily_realized (F : CompactSimpleGaugeFamily) :
    ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
      (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
      (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
      (L_F : IsCompactConnectedSimpleLieGroup G_F)
      (_ : FaithfulGaugeCarrier G_F F.faithfulRepDim),
      L_F.quotientDatum = F.toCentralQuotientDatum ∧
      (2 ≤ F.pi1Order → ¬ SimplyConnectedSpace G_F) ∧
      ∃ C_rate : ℝ, 0 < C_rate ∧
        ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
        ∀ {β : ℝ}, 1 ≤ β → ∀ (p : Plaquette4D N) (δ : ℝ),
          wilsonProb4D G_F L_F.carrier.wilsonPlaq β N
              {U | δ ≤ (L_F.repDim : ℝ) - L_F.carrier.wilsonPlaq (plaquetteHolonomy4D U p)} ≤
            C_rate * β ^ (8 * simpleLieDim L_F) * Real.exp (-(β * δ)) := by
  obtain ⟨G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F, FC_F,
    _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _,
    hq, hnot_sc, _, _, _, _, _, _, _, _, _, _, _, _, hplaq⟩ :=
    every_compactSimpleGaugeFamily_realized F
  exact ⟨G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F, FC_F, hq, hnot_sc, hplaq⟩

/-- `K6`. `all20_ymExpect4D_faithful_closedLoop_gauge_inv` across all `20` families. -/
theorem k6_all20_ymExpect4D_gauge_inv_and_pullback (F : CompactSimpleGaugeFamily) :
    ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
      (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
      (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
      (FC_F : FaithfulGaugeCarrier G_F F.faithfulRepDim)
      (G_sc : Type) (_ : Group G_sc) (_ : TopologicalSpace G_sc)
      (_ : IsTopologicalGroup G_sc) (_ : CompactSpace G_sc) (_ : T2Space G_sc)
      (_ : SecondCountableTopology G_sc) (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc)
      (_ : SimplyConnectedSpace G_sc)
      (π : G_sc →* G_F),
      (∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (β : ℝ)
        (poly : ClosedLoopPoly4D) (mix : List (ℝ × ClosedLoopPoly4D))
        (x : Site4D N) (g : Site4D N → G_F),
        ymExpect4D G_F FC_F.wilsonPlaq β N
            (fun U ↦ closedLoopPolyCombo FC_F.rep poly mix x (gaugeTransform4D g U)) =
          ymExpect4D G_F FC_F.wilsonPlaq β N
            (fun U ↦ closedLoopPolyCombo FC_F.rep poly mix x U)) ∧
      (∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (β : ℝ),
        Measure.map (fun (U : Link4D N → G_sc) (e : Link4D N) ↦ π (U e))
            (linkHaar4D G_sc N) = linkHaar4D G_F N ∧
        wilsonPartition4D G_sc (FC_F.wilsonPlaq ∘ π) β N =
          wilsonPartition4D G_F FC_F.wilsonPlaq β N) := by
  obtain ⟨G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, _, FC_F,
    G_sc, iS1, iS2, iS3, iS4, iS5, iS6, iS7, iS8, iS9, π,
    _, _, _, hginv, _, hpull⟩ := all20_ymExpect4D_faithful_closedLoop_gauge_inv F
  let _ := iG1; let _ := iG2; let _ := iG3; let _ := iG4
  let _ := iG5; let _ := iG6; let _ := iG7; let _ := iG8
  let _ := iS1; let _ := iS2; let _ := iS3; let _ := iS4
  let _ := iS5; let _ := iS6; let _ := iS7; let _ := iS8; let _ := iS9
  exact ⟨G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, FC_F,
    G_sc, iS1, iS2, iS3, iS4, iS5, iS6, iS7, iS8, iS9, π,
    fun {N} _ β poly mix x g ↦ (hginv β poly mix x g).2,
    fun {N} _ β ↦ ⟨(hpull β).1, (hpull β).2.1⟩⟩

/-- `K7`. Two-sided exclusions of `SO(2)` and `SU(2) × SU(2)`. -/
theorem k7_so2_and_su2Prod_exclusions :
    IsEmpty (IsCompactConnectedSimpleLieGroup (SONGroup 2)) ∧
      IsEmpty (IsCompactConnectedSimpleLieGroup (SU2Group × SU2Group)) :=
  ⟨so2_not_compactConnectedSimpleLieGroup,
    Aperanton.AllTwentySimpleFamiliesComplete4D.su2Prod_not_compactConnectedSimpleLieGroup⟩

#print axioms k1_card20_and_simplyConnected_concrete
#print axioms k2_quotient_not_simplyConnected_and_guard
#print axioms k3_psu3_simplyConnected_cover_and_ymExpect4D
#print axioms k4_arbitrary_simple_faithful_and_univCover
#print axioms k5_every_compactSimpleGaugeFamily_realized
#print axioms k6_all20_ymExpect4D_gauge_inv_and_pullback
#print axioms k7_so2_and_su2Prod_exclusions

end Aperanton.Probes.Layer0.AllTwentySimpleFamiliesComplete4D
