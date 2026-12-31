/-
  Aperanton.FinishLineOnWilsonsOwnCorrelatorsAlongColdTwoLoopSchedules4D
  Root 961's four structures with the binders of the fourth and the sixth statement deleted and, in
  their place, two statements on Wilson's own correlators asked only along the cold faithful
  two-loop schedules.
-/
import Aperanton.FourthAndSixthStatementsFromWilsonsOwnCorrelators4D
import Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D

set_option linter.style.header false

/-!
# The finish line on Wilson's own correlators in the place of the fourth and the sixth statement

WHAT IT PROVES. The four finish-line structures of root 961 with the binders of the fourth and the
sixth named statement deleted and, in their place, two statements on Wilson's own correlators
asked only along the cold faithful two-loop schedules: the planar-square box of the connected
cumulant at tolerance one eighth, and the two-loop LatticeTwoPointMatch at the amplitude cAFCube.
FROM WHICH HYPOTHESES: the other binders of root 961 as they stand, and those two statements. ITS
STRENGTH: a reduction of the fourth and the sixth statement, not a proof of either; the two
statements on Wilson's own correlators are what is left in their place.

The kernel accepted this text on 2026-12-11 (the check `f0b0a582448e`). `Target` is the
statement as it was fixed before the proof was read; `claim` is the proof.
-/

namespace Aperanton.FinishLineOnWilsonsOwnCorrelatorsAlongColdTwoLoopSchedules4D

open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D in
/-- The statement that was put to the kernel, which `claim` proves. -/
def Target : Prop :=
  (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G] (L :
    Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G) (hfaith : Function.Injective
    L.carrier.rep.ρ) (F : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G L.repDim), F =
    Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith → ∀ (ℓ_conf
    : ℝ) (hℓ : 0 < ℓ_conf) (M₀ : ℕ) [NeZero M₀] (β_uv C_rem : ℝ) (m_anchor : ℕ), β_uv ≤
    Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule G L
    M₀ m_anchor → Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F ≤ β_uv →
    C_rem ≤ (1 / 2 : ℝ) * (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F *
    Real.log 2) * β_uv ^ (2 : ℕ) →
    Aperanton.UVTwistedStapledTwoLoopIncrement4D.UVColdTiltTwoLoopSandwichAboveHyp L F β_uv C_rem
    → (∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ), Filter.Tendsto K Filter.atTop
    Filter.atTop →
    Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D.ColdReadSchedule L F M₀
    M₁ β_sc → ∃ (C_ann₀ M_mgf δ_uv ε₀ : ℝ), 1 ≤ C_ann₀ ∧ 1 ≤ M_mgf ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀
    ∧ ∀ᶠ m : ℕ in Filter.atTop, ∀ R : ℕ, 1 ≤ R → (R : ℝ) *
    Aperanton.TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
    Aperanton.LatticeGaugeModel4D.ymExpect4D G F.wilsonPlaq (β_sc m) (Aperanton.Peristrophe.cube4
    (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K m)) (Set.indicator
    (Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D.spanningCutSetGoodEvent4D F ε₀
    (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K m) R) (fun U ↦ Real.exp (((F.c_R *
    C_ann₀)⁻¹ * (R : ℝ) ^ 4) * |Aperanton.UVCompositeOperatorLocalization4D.annulusCondCentred G
    F.wilsonPlaq (β_sc m) (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K m) R
    (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf) → (∀ {M₁
    : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β₁ : ℝ) (δβ : ℕ → ℝ), Filter.Tendsto K Filter.atTop Filter.atTop
    → 2 * Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F ≤ β₁ → (∀ m : ℕ,
    -Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F ≤ δβ m) → Filter.Tendsto
    δβ Filter.atTop (nhds 0) → (∀ m : ℕ, Aperanton.LatticeGaugeModel4D.swapDefect4D G F.wilsonPlaq
    (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule F β₁ δβ m)
    (Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase M₁ m) ≤ 1 / 80) → ∃ (s₀ : ℕ) (g_floor : ℝ)
    (g_eff : ℕ → ℝ), 0 < g_floor ∧ ∀ᶠ m : ℕ in Filter.atTop, g_floor ≤ |g_eff m| ∧ ∀ x :
    Aperanton.ClayYangMillsDefs.SpacetimeN 4, (∀ i : Fin 4,
    (Aperanton.UVPlanarSquareCumulantDischarge4D.uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (x i)
    ≠ 0) → |Aperanton.RescaledScheduleGroundedBridge4D.canonicalCubeScale F.c_R
    (Aperanton.TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf M₁) m ^ 4 *
    Aperanton.LatticePlanarSquareCumulant4D.connSiteCumulant4 G F.wilsonPlaq
    (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule F β₁ δβ m)
    (Aperanton.Peristrophe.cube4 (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K m))
    (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField F.wilsonPlaq) (fun i ↦
    Aperanton.Peristrophe.idxSite (Aperanton.Peristrophe.cube4
    (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K m)) (Aperanton.Peristrophe.cellIdx
    (Aperanton.TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf M₁ m) 4 x i)) -
    Aperanton.SuzukiEMTAndNonTrivial4D.ymFreeUrsell4
    (Aperanton.SimpleLieSharpRateAndE8Group4D.simpleLieDim L) x * (g_eff m) ^ 4| ≤ (1 / 8 : ℝ) *
    (Aperanton.SuzukiEMTAndNonTrivial4D.ymFreeUrsell4
    (Aperanton.SimpleLieSharpRateAndE8Group4D.simpleLieDim L)
    (Aperanton.SuzukiEMTAndNonTrivial4D.squareConfig4D (Aperanton.UVOctaveScales4D.uvOctaveScale
    ℓ_conf s₀ / 20)) * (g_eff m) ^ 4)) → (∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
    Filter.Tendsto K Filter.atTop Filter.atTop →
    Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D.ColdReadSchedule L F M₀
    M₁ β_sc →
    Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D.SpanningCutSetFiniteModeO4MidpointHyp F
    ℓ_conf M₁ K β_sc) → (∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β₁ : ℝ) (δβ : ℕ → ℝ), Filter.Tendsto
    K Filter.atTop Filter.atTop → 2 *
    Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F ≤ β₁ → (∀ m : ℕ,
    -Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F ≤ δβ m) → Filter.Tendsto
    δβ Filter.atTop (nhds 0) → (∀ m : ℕ, Aperanton.LatticeGaugeModel4D.swapDefect4D G F.wilsonPlaq
    (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule F β₁ δβ m)
    (Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase M₁ m) ≤ 1 / 80) → ∃ Λ : ℝ, 0 < Λ ∧
    Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D.LatticeTwoPointMatch L
    (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K) (fun m ↦ Nat.pos_of_ne_zero
    (NeZero.ne (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K m)))
    (Aperanton.TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf M₁)
    (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule F β₁ δβ) (fun m ↦
    Aperanton.RescaledScheduleGroundedBridge4D.rescaledCubeField L.carrier
    (Aperanton.RescaledScheduleGroundedBridge4D.canonicalCubeScale
    (Aperanton.SimpleLieKillingCasimir4D.killingRatio L)
    (Aperanton.TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf M₁) m)
    (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule F β₁ δβ m)
    (Aperanton.Peristrophe.cube4 (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K m)))
    (Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D.twoLoopMatchWeight
    (Aperanton.CorrelatorAsymptoticFreedomTarget4D.twoLoopRatio4D G L) Λ)
    (Aperanton.CorrelatorAsymptoticFreedomTarget4D.twoLoopModelRadial
    (Aperanton.UVShortDistanceAFAndAnnulus4D.cAFCube L.repDim
    (Aperanton.SimpleLieKillingCasimir4D.killingRatio L)
    (Aperanton.SimpleLieSharpRateAndE8Group4D.simpleLieDim L))
    (Aperanton.CorrelatorAsymptoticFreedomTarget4D.twoLoopRatio4D G L) Λ)) → (∀ {d_F : ℕ} (F_faith
    : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G d_F) {M₁ : ℕ} [NeZero M₁] (K : ℕ →
    ℕ), Filter.Tendsto K Filter.atTop Filter.atTop → (∀ m : ℕ, m ≤ K m) → ∀ (β_cross : ℝ) (δβ_G :
    ℕ → ℝ), 2 * Aperanton.ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L ≤ β_cross → (∀ m
    : ℕ, -Aperanton.ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L ≤ δβ_G m) →
    Filter.Tendsto δβ_G Filter.atTop (nhds 0) → (∀ m : ℕ,
    Aperanton.LatticeGaugeModel4D.swapDefect4D G F.wilsonPlaq
    (Aperanton.TwoLoopRescaledSchedule4D.twoLoopBetaSchedule G L β_cross δβ_G m)
    (Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase M₁ m) ≤ 1 / 80) →
    FreeBaseTowerClassLayer3BAtLatticeLimitHyp
    L F F_faith ℓ_conf M₁ K (Aperanton.TwoLoopRescaledSchedule4D.twoLoopBetaSchedule G L β_cross
    δβ_G)) → (∀ (K : ℕ → ℕ), Filter.Tendsto K Filter.atTop Filter.atTop → (∀ m : ℕ, m ≤ K m) →
    FreeBaseTowerClassLayer3BAtLatticeLimitHyp
    L F F ℓ_conf M₀ K
    (Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule G L
    M₀)) → Nonempty (Aperanton.ClayMillenniumSpec4D.GroundedYangMills4D G L) ∧ Nonempty
    (Aperanton.ClayCompleteJaffeWittenTarget4D.ClayCompleteYangMills4D G L) ∧ (∃ d_F : ℕ, ∃
    F_faith : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G d_F, Nonempty
    (Aperanton.ClayCompleteJaffeWittenTarget4D.ClayCompleteFaithfulYangMills4D G F_faith)) ∧
    Nonempty (Aperanton.CorrelatorAsymptoticFreedomTarget4D.ClayCompleteCorrelatorYangMills4D G
    L))

open Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D in
open Aperanton.FourthAndSixthStatementsFromWilsonsOwnCorrelators4D in
theorem claim : Target := by
  unfold Target
  intro G _ _ _ _ _ _ _ _ _ L hfaith F hF ℓ_conf hℓ M₀ _ β_uv C_rem m_anchor
    h1 h2 h3 h4 hmgf hbox hmid hmatch h7a h7b
  subst hF
  obtain ⟨hU, hM⟩ :=
    named_statements_of_wilson_statements_along_cold_twoLoop
      L hfaith hℓ h1 h2 h3 h4 hbox hmatch
  exact clayComplete4D_of_uvSandwich_and_named_statements_along_read_schedules
    L hfaith hℓ h1 h2 h3 h4 hmgf hU hmid hM h7a h7b

end Aperanton.FinishLineOnWilsonsOwnCorrelatorsAlongColdTwoLoopSchedules4D
