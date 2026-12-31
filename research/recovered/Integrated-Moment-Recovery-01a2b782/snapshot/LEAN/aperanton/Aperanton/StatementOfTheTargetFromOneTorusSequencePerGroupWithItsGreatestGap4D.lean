/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CompleteTheoryFromTheSparseGridMinimum4D

/-!
# The statement of the target from one torus sequence per group, with its greatest gap

`ClayYangMillsStatement4D` asks, for every group that has a compact connected simple datum,
ONE datum with the complete structure.  `complete_on_one_torus_sequence` of
`OnePhysicalTorusSequence4D` gives the complete structure of one group from one cold schedule
of a simply connected cover, one torus sequence `K` with `m ≤ K m` and one faithful auxiliary
carrier.  Asked of one datum of every group, its hypotheses give the statement of the target
(`statement_of_one_torus_sequence_per_group`).

`clayStatements4D_of_one_cold_schedule_per_group` of
`FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D` asks the three layer
statements of EVERY datum of every group, on every torus exponent above a floor that tends to
infinity, and the third in the form that quantifies over the auxiliary carriers.  Here they are
asked of one datum, on one torus sequence, with one auxiliary carrier.

The statement of the target carries the spectral conclusion with no further hypothesis
(`least_positive_energy_of_statement`): for every group there are a datum, a complete structure
and a real `m > 0`, at or above the gap of the structure, that is the least positive point of
the energy spectrum and the greatest `d` for which the spectrum has no point in `(0, d)`.
-/

set_option autoImplicit false

namespace Aperanton.StatementOfTheTargetFromOneTorusSequencePerGroupWithItsGreatestGap4D

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.UVOctaveScales4D Aperanton.QuotientContinuumUniversality4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.OnePhysicalTorusSequence4D Aperanton.FullEnergySpectrum4D

noncomputable section

/-- The statement of the target from the hypotheses of `complete_on_one_torus_sequence`, asked
    of one datum of every group: a simply connected cover with a faithful carrier and a
    homomorphism onto the group with finite kernel, one cold faithful two-loop schedule of the
    cover matched to a two-loop schedule of the group, one torus sequence `K` with `m ≤ K m`,
    one faithful auxiliary carrier, and at that schedule and on those tori the Layer-2A bundle,
    the Layer-3A transfer and the mixed bounds. -/
theorem statement_of_one_torus_sequence_per_group
    (hall : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G],
      Nonempty (IsCompactConnectedSimpleLieGroup G) →
      ∃ (L : IsCompactConnectedSimpleLieGroup G) (G_sc : Type)
        (_ : Group G_sc) (_ : TopologicalSpace G_sc) (_ : IsTopologicalGroup G_sc)
        (_ : CompactSpace G_sc) (_ : T2Space G_sc) (_ : SecondCountableTopology G_sc)
        (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc) (_ : SimplyConnectedSpace G_sc)
        (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
        (d_sc : ℕ) (F_sc : FaithfulGaugeCarrier G_sc d_sc)
        (π_G : G_sc →* G) (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
        (ℓ_conf : ℝ) (_hℓ : 0 < ℓ_conf) (M₁ : ℕ) (_ : NeZero M₁)
        (β_sc₁ : ℝ) (_hβ_sc₁ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₁)
        (δβ_sc₁ : ℕ → ℝ) (_hδ_sc₁_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m)
        (β_cross : ℝ) (_hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
        (δβ_G : ℕ → ℝ) (_hδG_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m)
        (_hδG_zero : Tendsto δβ_G atTop (𝓝 0)) (Δβ_1loop : ℝ)
        (K : ℕ → ℕ) (_hK : ∀ m : ℕ, m ≤ K m)
        (d_F : ℕ) (F_faith : FaithfulGaugeCarrier G d_F),
        (∀ m : ℕ,
          swapDefect4D G_sc F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) ∧
        (∀ m : ℕ,
          killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ_G m + Δβ_1loop =
            faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) ∧
        CoverSubExpMGFLayer2AHyp L_sc F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) ∧
        (∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
          ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
            ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
              y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
              let β_G := twoLoopBetaSchedule G L β_cross δβ_G m
              let β_sc := killingCouplingRatio F_sc L * β_G + Δβ_1loop
              let Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
              let Z_sc := killingAmplitudeRatio F_sc L *
                canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
              |siteCorr L.carrier.wilsonPlaq β_G (cube4 (twoLoopTorusSide M₁ K m))
                  (twoLoopSpacing ℓ_conf M₁ m)
                  (rescaledCubeField L.carrier Z_G β_G (cube4 (twoLoopTorusSide M₁ K m))) k y -
                siteCorr F_sc.wilsonPlaq β_sc (cube4 (twoLoopTorusSide M₁ K m))
                  (twoLoopSpacing ℓ_conf M₁ m)
                  (faithfulRescaledCubeField F_sc Z_sc β_sc
                    (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m) ∧
        MixedBoundsForCarrier (iFinKerG := hπG_ker_fin.fintype) L_sc F_sc π_G L ℓ_conf
          Δβ_1loop M₁ β_cross δβ_G (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) K F_faith) :
    ClayYangMillsStatement4D := by
  intro G _ _ _ _ _ _ _ _ hG
  obtain ⟨L, G_sc, _, _, _, _, _, _, _, _, _, L_sc, d_sc, F_sc, π_G, hπG_ker_fin,
    ℓ_conf, hℓ, M₁, hM₁, β_sc₁, hβ_sc₁, δβ_sc₁, hδ_sc₁_lo, β_cross, hβc, δβ_G, hδG_lo,
    hδG_zero, Δβ_1loop, K, hK, d_F, F_faith, hcold₁, hβ_match, hlayer2A_at, hlayer3A_at,
    hlayer3B_at⟩ := hall G hG
  exact ⟨L, (complete_on_one_torus_sequence L_sc F_sc L π_G hπG_ker_fin
    hℓ hβ_sc₁ hδ_sc₁_lo hcold₁ hβc hδG_lo hδG_zero hβ_match K hK F_faith
    hlayer2A_at hlayer3A_at hlayer3B_at).2.1⟩

/-- The statement of the target carries the spectral conclusion: for every group that has a
    datum there are a datum, a complete structure and a real `m > 0`, at or above the gap of
    the structure, that is the least positive point of the energy spectrum and the greatest
    `d` for which the spectrum has no point in `(0, d)`. -/
theorem least_positive_energy_of_statement (h : ClayYangMillsStatement4D) :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G],
      Nonempty (IsCompactConnectedSimpleLieGroup G) →
      ∃ (L : IsCompactConnectedSimpleLieGroup G) (Q : ClayCompleteYangMills4D G L) (m : ℝ),
        0 < m ∧ Q.jw1_local_poly.Δ_full ≤ m ∧
        IsLeast (energySpectrum Q ∩ Set.Ioi 0) m ∧
        IsGreatest {d : ℝ | 0 < d ∧ Disjoint (energySpectrum Q) (Set.Ioo 0 d)} m := by
  intro G _ _ _ _ _ _ _ _ hG
  obtain ⟨L, ⟨Q⟩⟩ := h G hG
  exact ⟨L, Q, finite_positive_mass Q⟩

end
end Aperanton.StatementOfTheTargetFromOneTorusSequencePerGroupWithItsGreatestGap4D
