/-
  A forged claim against root 1606,
  StatementOfTheTargetFromOneTorusSequencePerGroupWithItsGreatestGap4D. STAKED 2026-12-20 BEFORE
  THE RUN: the claim below says that the statement of the target follows when the torus
  sequence of every group satisfies `K m ≤ m`. The module holds the hypothesis `m ≤ K m`. The
  compile is to end with LEAN_RC=1 and one error, a type mismatch at the argument `hall`.
-/
import Aperanton.StatementOfTheTargetFromOneTorusSequencePerGroupWithItsGreatestGap4D

set_option linter.style.header false

set_option autoImplicit false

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

open Aperanton.StatementOfTheTargetFromOneTorusSequencePerGroupWithItsGreatestGap4D

noncomputable section

example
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
        (K : ℕ → ℕ) (_hK : ∀ m : ℕ, K m ≤ m)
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
    ClayYangMillsStatement4D :=
  statement_of_one_torus_sequence_per_group hall

end
