/-
  Aperanton.FourthAndSixthStatementsFromWilsonsOwnCorrelators4D
  Under S1 with the anchor of S2, the fourth and the sixth named statement along every read schedule
  (the two binders of root 961) follow from two statements on Wilson's own correlators asked only
  along the cold faithful two-loop schedules: the planar-square box of the connected cumulant at
  tolerance one eighth, and the two-loop LatticeTwoPointMatch at the amplitude cAFCube; a
  reduction that proves neither named statement, with the transport along the tail of the last
  cold schedule and with the NeZero fact introduced by have.
-/
import Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
import Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D
import Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D

set_option linter.style.header false

/-!
THE FOURTH AND SIXTH STATEMENTS FROM WILSON'S OWN CORRELATORS ALONG THE COLD TWO-LOOP
SCHEDULES

WHAT IT BINDS. The fourth named statement of the finish line,
`SpanningCutSetCondPlanarSquareBoxHyp` (the conditioned four-point cumulant of the cell
field on the planar square), and the sixth, `SpanningCutSetLogSubgridTwoLoopCoarseHyp` (the
conditioned two-point function against the two-loop model), both on Wilson's expectation
`ymExpect4D` over the tori `twoLoopTorusSide` with the spacings `twoLoopSpacing`; Wilson's
own connected cumulant `connSiteCumulant4` and the library's predicate
`LatticeTwoPointMatch` on the site two-point function; the read schedules
`ColdReadSchedule`, the last cold schedule `dyadicLastColdSchedule`, and the faithful
two-loop schedules `faithfulTwoLoopBetaSchedule` with the swap defect `swapDefect4D` of
their dyadic boxes.

WHAT IT PROVES.
* `WilsonPlanarSquareBox` and `WilsonTwoLoopTwoPointMatch` are statements and not theorems:
  the two-sided planar-square statement on Wilson's own cumulant at the tolerance one
  eighth with the coupling bounded below, and `LatticeTwoPointMatch` at the two-loop weight
  and the two-loop model with the amplitude `cAFCube` at one scale. No event, no threshold,
  no octave guard.
* `PlanarSquareBoxAt` and `PairMatchAt` (definitions): the clause of the fourth, and of the
  sixth, named statement at one rung with its lattice data as free arguments;
  `planarSquareBoxAt_congr` and `pairMatchAt_congr` carry them along equal arguments.
* `condPlanarSquareBox_lastCold_of_coldTwoLoop` and
  `logSubgridTwoLoopCoarse_lastCold_of_coldTwoLoop`: FROM the two-loop law of the last cold
  schedule at one scale and the named statement along EVERY cold faithful two-loop schedule:
  the named statement along the last cold schedule of the base `M₀`.
* `named_statements_of_wilson_statements_along_cold_twoLoop`: FROM the first named statement
  above a threshold with the anchor of the second and the two size conditions, and FROM
  `WilsonPlanarSquareBox` and `WilsonTwoLoopTwoPointMatch` along every cold faithful
  two-loop schedule: the fourth and the sixth named statement along every read schedule, in
  the words in which the finish line takes them.

HOW. The tail of the last cold schedule from a rung `m₀` IS a cold faithful two-loop schedule
of the base `2 ^ m₀ * M₀` (`faithfulTwoLoopSchedule_of_twoLoopAsymptotic_cold`); under the
shift of the index by `m₀` the lattice data of the tail at `m` are those of the last cold
schedule at `m + m₀`. The event of both statements is taken at the threshold `2 d + 1`,
where it is everything.

FROM WHICH HYPOTHESES. The last theorem is a reduction: it takes the two statements on
Wilson's own correlators as hypotheses and proves neither named statement. The two
statements it takes name neither the base `M₀` nor the last cold coupling.

THE DOMAIN. Compact connected simple groups with a faithful carrier whose plaquette function
is the group's, `0 < ℓ_conf`, a base side `M₀` that is not zero; for the last theorem simply
connected groups whose carrier is faithful.
-/

namespace Aperanton.FourthAndSixthStatementsFromWilsonsOwnCorrelators4D

open Filter
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D
open Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D

/-- **The planar-square statement on Wilson's own cumulant.** At an octave `s₀`, with a
    coupling bounded below in absolute value, at every large rung and every point of the
    support of the planar-square quadruple: the scaled connected cumulant of the cell field
    is within one eighth of the free value at the square, in units of the fourth power of
    the coupling. A statement, not a theorem. -/
def WilsonPlanarSquareBox
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) :
    Prop :=
  ∃ (s₀ : ℕ) (g_floor : ℝ) (g_eff : ℕ → ℝ), 0 < g_floor ∧
    ∀ᶠ m : ℕ in atTop, g_floor ≤ |g_eff m| ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4,
          (UVPlanarSquareCumulantDischarge4D.uvPlanarSquareQuadruple4D
            ℓ_conf hℓ s₀).f i (x i) ≠ 0) →
        |canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m ^ 4 *
            LatticePlanarSquareCumulant4D.connSiteCumulant4 G F.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))
              (plaqCubeCellField F.wilsonPlaq)
              (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 4 x i)) -
          SuzukiEMTAndNonTrivial4D.ymFreeUrsell4
            (SimpleLieSharpRateAndE8Group4D.simpleLieDim L) x * (g_eff m) ^ 4| ≤
        (1 / 8 : ℝ) *
          (SuzukiEMTAndNonTrivial4D.ymFreeUrsell4
            (SimpleLieSharpRateAndE8Group4D.simpleLieDim L)
            (SuzukiEMTAndNonTrivial4D.squareConfig4D
              (UVOctaveScales4D.uvOctaveScale ℓ_conf s₀ / 20)) * (g_eff m) ^ 4)

/-- **The two-loop matching of Wilson's own two-point function.** At one scale `Λ > 0`, the
    library's `LatticeTwoPointMatch` of the site two-point function of the rescaled cube
    field, at the two-loop weight and the two-loop model with the amplitude `cAFCube`. A
    statement, not a theorem. -/
def WilsonTwoLoopTwoPointMatch
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ Λ : ℝ, 0 < Λ ∧
    LatticeTwoPointMatch L (twoLoopTorusSide M₁ K)
      (fun m ↦ Nat.pos_of_ne_zero (NeZero.ne (twoLoopTorusSide M₁ K m)))
      (twoLoopSpacing ℓ_conf M₁) β_sc
      (fun m ↦ rescaledCubeField L.carrier
        (canonicalCubeScale (SimpleLieKillingCasimir4D.killingRatio L)
          (twoLoopSpacing ℓ_conf M₁) m)
        (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)))
      (twoLoopMatchWeight (twoLoopRatio4D G L) Λ)
      (twoLoopModelRadial
        (UVShortDistanceAFAndAnnulus4D.cAFCube L.repDim
          (SimpleLieKillingCasimir4D.killingRatio L)
          (SimpleLieSharpRateAndE8Group4D.simpleLieDim L))
        (twoLoopRatio4D G L) Λ)

/-- The clause of the fourth named statement at one rung, with the torus side, the scale,
    the spacing, the coupling and the radius of the event as free arguments. -/
def PlanarSquareBoxAt
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (s₀ : ℕ) (ε₀ g_floor g : ℝ)
    (N : ℕ) [NeZero N] (Z a b : ℝ) (R : ℕ) : Prop :=
  g_floor ≤ |g| ∧
    ∀ x : SpacetimeN 4,
      (∀ i : Fin 4,
        (UVPlanarSquareCumulantDischarge4D.uvPlanarSquareQuadruple4D
          ℓ_conf hℓ s₀).f i (x i) ≠ 0) →
      |Z ^ 4 *
          condSiteCumulant4Good4D G F.wilsonPlaq b (cube4 N)
            (spanningCutSetGoodEvent4D F ε₀ N R)
            (plaqCubeCellField F.wilsonPlaq)
            (fun i ↦ idxSite (cube4 N) (cellIdx a 4 x i)) -
        SuzukiEMTAndNonTrivial4D.ymFreeUrsell4
          (SimpleLieSharpRateAndE8Group4D.simpleLieDim L) x * g ^ 4| ≤
        (1 / 8 : ℝ) *
          (SuzukiEMTAndNonTrivial4D.ymFreeUrsell4
            (SimpleLieSharpRateAndE8Group4D.simpleLieDim L)
            (SuzukiEMTAndNonTrivial4D.squareConfig4D
              (UVOctaveScales4D.uvOctaveScale ℓ_conf s₀ / 20)) * g ^ 4)

/-- The clause of the fourth named statement at one rung does not change when its torus
    side, scale, spacing, coupling, effective coupling and radius are replaced by equal
    ones. -/
theorem planarSquareBoxAt_congr
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {s₀ : ℕ} {ε₀ g_floor : ℝ}
    {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (hN : N₁ = N₂)
    {Z₁ Z₂ a₁ a₂ b₁ b₂ g₁ g₂ : ℝ} (hZ : Z₁ = Z₂) (ha : a₁ = a₂) (hb : b₁ = b₂)
    (hg : g₁ = g₂) {R₁ R₂ : ℕ} (hR : R₁ = R₂)
    (h : PlanarSquareBoxAt L F hℓ s₀ ε₀ g_floor g₁ N₁ Z₁ a₁ b₁ R₁) :
    PlanarSquareBoxAt L F hℓ s₀ ε₀ g_floor g₂ N₂ Z₂ a₂ b₂ R₂ := by
  subst hN
  subst hZ
  subst ha
  subst hb
  subst hg
  subst hR
  exact h

/-- The clause of the sixth named statement at one rung and one pair window, with the torus
    side, the scale, the spacing, the coupling and the radius of the event as free
    arguments. -/
def PairMatchAt
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ε₀ Λ r δ ε : ℝ) (N : ℕ) [NeZero N] (Z a b : ℝ) (R : ℕ) : Prop :=
  ∀ x : SpacetimeN 2,
    euclidNormSq4 (x 0) ≤ δ ^ 2 →
    euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
    twoLoopMatchWeight (twoLoopRatio4D G L) Λ r *
      |condSiteCorr2Match4D G L.carrier.wilsonPlaq b (cube4 N) a
          (spanningCutSetGoodEvent4D F ε₀ N R)
          (rescaledCubeField L.carrier Z b (cube4 N)) x -
        twoLoopModelRadial
          (UVShortDistanceAFAndAnnulus4D.cAFCube L.repDim
            (SimpleLieKillingCasimir4D.killingRatio L)
            (SimpleLieSharpRateAndE8Group4D.simpleLieDim L))
          (twoLoopRatio4D G L) Λ
          (ClayCompleteJaffeWittenTarget4D.euclidNorm4 (x 0 - x 1))| ≤ ε

/-- The clause of the sixth named statement at one rung does not change when its torus
    side, scale, spacing, coupling and radius are replaced by equal ones. -/
theorem pairMatchAt_congr
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ε₀ Λ r δ ε : ℝ} {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (hN : N₁ = N₂)
    {Z₁ Z₂ a₁ a₂ b₁ b₂ : ℝ} (hZ : Z₁ = Z₂) (ha : a₁ = a₂) (hb : b₁ = b₂)
    {R₁ R₂ : ℕ} (hR : R₁ = R₂)
    (h : PairMatchAt L F ε₀ Λ r δ ε N₁ Z₁ a₁ b₁ R₁) :
    PairMatchAt L F ε₀ Λ r δ ε N₂ Z₂ a₂ b₂ R₂ := by
  subst hN
  subst hZ
  subst ha
  subst hb
  subst hR
  exact h

/-- **The fourth named statement along the last cold schedule FROM the cold two-loop
    schedules.** FROM the two-loop law of the last cold schedule at a scale `Λ > 0` and the
    fourth named statement along every cold faithful two-loop schedule: the fourth named
    statement along the last cold schedule of the base `M₀`, for every torus exponent that
    tends to infinity. -/
theorem condPlanarSquareBox_lastCold_of_coldTwoLoop
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (hplaq : F.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀] {Λ : ℝ} (hΛ : 0 < Λ)
    (hasymp : Tendsto
      (fun m : ℕ ↦ dyadicLastColdSchedule G L M₀ m / F.c_R -
          (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m)) -
          (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
            Real.log (Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m))))
      atTop (nhds 0))
    (h_tl : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β₁ : ℝ) (δβ : ℕ → ℝ),
      Tendsto K atTop atTop →
      2 * faithfulOneLoopSlope F ≤ β₁ →
      (∀ m : ℕ, -faithfulOneLoopSlope F ≤ δβ m) →
      Tendsto δβ atTop (nhds 0) →
      (∀ m : ℕ, swapDefect4D G F.wilsonPlaq (faithfulTwoLoopBetaSchedule F β₁ δβ m)
        (dyadicConfBase M₁ m) ≤ 1 / 80) →
      SpanningCutSetCondPlanarSquareBoxHyp L F hℓ M₁ K
        (faithfulTwoLoopBetaSchedule F β₁ δβ))
    (K : ℕ → ℕ) (hK : Tendsto K atTop atTop) :
    SpanningCutSetCondPlanarSquareBoxHyp L F hℓ M₀ K (dyadicLastColdSchedule G L M₀) := by
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  have hcoldall : ∀ m : ℕ, swapDefect4D G F.wilsonPlaq (dyadicLastColdSchedule G L M₀ m)
      (dyadicConfBase M₀ m) ≤ 1 / 80 := fun m ↦
    coldReadSchedule_cold_dyadic_boxes L F hplaq hM₀ (coldReadSchedule_lastCold L F M₀) m
  obtain ⟨m₀, β₀, δβ, hβ₀, hδlo, hδ0, -, heq, hcold⟩ :=
    TwoLoopScheduleColdnessAndSlopeBridge4D.faithfulTwoLoopSchedule_of_twoLoopAsymptotic_cold
      F hℓ hM₀ hΛ (dyadicLastColdSchedule G L M₀) hasymp (Eventually.of_forall hcoldall)
  have : NeZero (dyadicConfBase M₀ m₀) := ⟨(dyadicConfBase_pos hM₀ m₀).ne'⟩
  obtain ⟨s₀, ε₀, g_floor, g_eff, hε₀, hg, hev⟩ :=
    h_tl (M₁ := dyadicConfBase M₀ m₀) (fun m ↦ K (m + m₀)) β₀ δβ
      (hK.comp (tendsto_add_atTop_nat m₀)) hβ₀ hδlo hδ0 hcold
  refine ⟨s₀, ε₀, g_floor, fun m ↦ g_eff (m - m₀), hε₀, hg, ?_⟩
  obtain ⟨a, ha⟩ := eventually_atTop.mp hev
  refine eventually_atTop.mpr ⟨a + m₀, fun m hm ↦ ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m' : ℕ, m = m' + m₀ := ⟨m - m₀, by omega⟩
  have hD : dyadicConfBase (dyadicConfBase M₀ m₀) m' = dyadicConfBase M₀ (m' + m₀) := by
    unfold dyadicConfBase
    ring
  have hN : twoLoopTorusSide (dyadicConfBase M₀ m₀) (fun m ↦ K (m + m₀)) m' =
      twoLoopTorusSide M₀ K (m' + m₀) := by
    unfold twoLoopTorusSide
    rw [hD]
  have hsp : twoLoopSpacing ℓ_conf (dyadicConfBase M₀ m₀) m' =
      twoLoopSpacing ℓ_conf M₀ (m' + m₀) := by
    unfold twoLoopSpacing
    rw [hD]
  have hZ : canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf (dyadicConfBase M₀ m₀)) m' =
      canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) (m' + m₀) := by
    unfold canonicalCubeScale
    rw [hsp]
  have hgm : g_eff m' = g_eff (m' + m₀ - m₀) := by
    rw [Nat.add_sub_cancel]
  have hsrc : PlanarSquareBoxAt L F hℓ s₀ ε₀ g_floor (g_eff m')
      (twoLoopTorusSide (dyadicConfBase M₀ m₀) (fun m ↦ K (m + m₀)) m')
      (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf (dyadicConfBase M₀ m₀)) m')
      (twoLoopSpacing ℓ_conf (dyadicConfBase M₀ m₀) m')
      (faithfulTwoLoopBetaSchedule F β₀ δβ m')
      (dyadicConfBase (dyadicConfBase M₀ m₀) m') := ha m' (by omega)
  exact planarSquareBoxAt_congr L F hℓ hN hZ hsp (heq m') hgm hD hsrc

/-- **The sixth named statement along the last cold schedule FROM the cold two-loop
    schedules.** FROM the two-loop law of the last cold schedule at a scale `Λ > 0` and the
    sixth named statement along every cold faithful two-loop schedule: the sixth named
    statement along the last cold schedule of the base `M₀`, for every torus exponent that
    tends to infinity. -/
theorem logSubgridTwoLoopCoarse_lastCold_of_coldTwoLoop
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (hplaq : F.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀] {Λ : ℝ} (hΛ : 0 < Λ)
    (hasymp : Tendsto
      (fun m : ℕ ↦ dyadicLastColdSchedule G L M₀ m / F.c_R -
          (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m)) -
          (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
            Real.log (Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m))))
      atTop (nhds 0))
    (h_tl : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β₁ : ℝ) (δβ : ℕ → ℝ),
      Tendsto K atTop atTop →
      2 * faithfulOneLoopSlope F ≤ β₁ →
      (∀ m : ℕ, -faithfulOneLoopSlope F ≤ δβ m) →
      Tendsto δβ atTop (nhds 0) →
      (∀ m : ℕ, swapDefect4D G F.wilsonPlaq (faithfulTwoLoopBetaSchedule F β₁ δβ m)
        (dyadicConfBase M₁ m) ≤ 1 / 80) →
      SpanningCutSetLogSubgridTwoLoopCoarseHyp L F ℓ_conf M₁ K
        (faithfulTwoLoopBetaSchedule F β₁ δβ))
    (K : ℕ → ℕ) (hK : Tendsto K atTop atTop) :
    SpanningCutSetLogSubgridTwoLoopCoarseHyp L F ℓ_conf M₀ K
      (dyadicLastColdSchedule G L M₀) := by
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  have hcoldall : ∀ m : ℕ, swapDefect4D G F.wilsonPlaq (dyadicLastColdSchedule G L M₀ m)
      (dyadicConfBase M₀ m) ≤ 1 / 80 := fun m ↦
    coldReadSchedule_cold_dyadic_boxes L F hplaq hM₀ (coldReadSchedule_lastCold L F M₀) m
  obtain ⟨m₀, β₀, δβ, hβ₀, hδlo, hδ0, -, heq, hcold⟩ :=
    TwoLoopScheduleColdnessAndSlopeBridge4D.faithfulTwoLoopSchedule_of_twoLoopAsymptotic_cold
      F hℓ hM₀ hΛ (dyadicLastColdSchedule G L M₀) hasymp (Eventually.of_forall hcoldall)
  have : NeZero (dyadicConfBase M₀ m₀) := ⟨(dyadicConfBase_pos hM₀ m₀).ne'⟩
  obtain ⟨ε₀, Λ', hε₀, hΛ', hS⟩ :=
    h_tl (M₁ := dyadicConfBase M₀ m₀) (fun m ↦ K (m + m₀)) β₀ δβ
      (hK.comp (tendsto_add_atTop_nat m₀)) hβ₀ hδlo hδ0 hcold
  refine ⟨ε₀, Λ', hε₀, hΛ', ?_⟩
  intro ε hε
  obtain ⟨r₀, hr₀, hr⟩ := hS ε hε
  refine ⟨r₀, hr₀, ?_⟩
  intro r hr_pos hr_le δ hδ h4δ
  obtain ⟨a, ha⟩ := eventually_atTop.mp (hr r hr_pos hr_le hδ h4δ)
  refine eventually_atTop.mpr
    ⟨a + MovingOctaveAsymptoticFreedomAndTreeCumulant4D.movingOctaveSel ℓ_conf
      (dyadicConfBase M₀ m₀) (logSubgridDepth r) r + m₀, fun m hm ↦ ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m' : ℕ, m = m' + m₀ := ⟨m - m₀, by omega⟩
  have hD : dyadicConfBase (dyadicConfBase M₀ m₀) m' = dyadicConfBase M₀ (m' + m₀) := by
    unfold dyadicConfBase
    ring
  have hN : twoLoopTorusSide (dyadicConfBase M₀ m₀) (fun m ↦ K (m + m₀)) m' =
      twoLoopTorusSide M₀ K (m' + m₀) := by
    unfold twoLoopTorusSide
    rw [hD]
  have hsp : twoLoopSpacing ℓ_conf (dyadicConfBase M₀ m₀) m' =
      twoLoopSpacing ℓ_conf M₀ (m' + m₀) := by
    unfold twoLoopSpacing
    rw [hD]
  have hZ : canonicalCubeScale (SimpleLieKillingCasimir4D.killingRatio L)
        (twoLoopSpacing ℓ_conf (dyadicConfBase M₀ m₀)) m' =
      canonicalCubeScale (SimpleLieKillingCasimir4D.killingRatio L)
        (twoLoopSpacing ℓ_conf M₀) (m' + m₀) := by
    unfold canonicalCubeScale
    rw [hsp]
  intro _
  have hsrc : PairMatchAt L F ε₀ Λ' r δ ε
      (twoLoopTorusSide (dyadicConfBase M₀ m₀) (fun m ↦ K (m + m₀)) m')
      (canonicalCubeScale (SimpleLieKillingCasimir4D.killingRatio L)
        (twoLoopSpacing ℓ_conf (dyadicConfBase M₀ m₀)) m')
      (twoLoopSpacing ℓ_conf (dyadicConfBase M₀ m₀) m')
      (faithfulTwoLoopBetaSchedule F β₀ δβ m')
      (dyadicConfBase (dyadicConfBase M₀ m₀) m') := ha m' (by omega) (by omega)
  exact pairMatchAt_congr L F hN hZ hsp (heq m') hD hsrc

/-- **The fourth and the sixth named statement along every read schedule FROM Wilson's own
    correlators along the cold two-loop schedules.** FROM the first named statement above a
    threshold, the inequality of the second with the two size conditions, and the two
    statements `WilsonPlanarSquareBox` and `WilsonTwoLoopTwoPointMatch` along every cold
    faithful two-loop schedule: the two hypotheses of the finish line on the fourth and the
    sixth named statement, in its own words. A reduction: the two statements on Wilson's
    own correlators are hypotheses. -/
theorem named_statements_of_wilson_statements_along_cold_twoLoop
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_uv C_rem : ℝ} {m_anchor : ℕ}
    (hanchor_uv_enter : β_uv ≤ dyadicLastColdSchedule G L M₀ m_anchor)
    (hanchor_c1 :
      faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ β_uv)
    (hanchor_rem :
      C_rem ≤ (1 / 2 : ℝ) *
        (faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) *
          Real.log 2) * β_uv ^ (2 : ℕ))
    (huv_sand :
      UVColdTiltTwoLoopSandwichAboveHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β_uv C_rem)
    (hbox_tl : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β₁ : ℝ) (δβ : ℕ → ℝ),
      Tendsto K atTop atTop →
      2 * faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ β₁ →
      (∀ m : ℕ,
        -faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ δβ m) →
      Tendsto δβ atTop (nhds 0) →
      (∀ m : ℕ,
        swapDefect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
          (faithfulTwoLoopBetaSchedule
            (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β₁ δβ m)
          (dyadicConfBase M₁ m) ≤ 1 / 80) →
      WilsonPlanarSquareBox L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ M₁ K
        (faithfulTwoLoopBetaSchedule
          (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β₁ δβ))
    (hmatch_tl : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β₁ : ℝ) (δβ : ℕ → ℝ),
      Tendsto K atTop atTop →
      2 * faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ β₁ →
      (∀ m : ℕ,
        -faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ δβ m) →
      Tendsto δβ atTop (nhds 0) →
      (∀ m : ℕ,
        swapDefect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
          (faithfulTwoLoopBetaSchedule
            (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β₁ δβ m)
          (dyadicConfBase M₁ m) ≤ 1 / 80) →
      WilsonTwoLoopTwoPointMatch L ℓ_conf M₁ K
        (faithfulTwoLoopBetaSchedule
          (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β₁ δβ)) :
    (∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetCondPlanarSquareBoxHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ M₁ K β_sc) ∧
    (∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetLogSubgridTwoLoopCoarseHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc) := by
  obtain ⟨-, -, -, Λ, ⟨hΛ, hasymp⟩, -⟩ :=
    hstep_invSq_tendsto_and_transmutation_of_uv_coldTilt_sandwich L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ
      hanchor_uv_enter hanchor_c1 hanchor_rem huv_sand
  refine ⟨?_, ?_⟩
  · intro M₁ _ K β_sc hK hread
    rcases hread with ⟨β₁, δβ, hβ₁, hδlo, hδ0, hcold, rfl⟩ | ⟨hM, rfl⟩
    · exact condPlanarSquareBox_of_wilson_box L _ hℓ M₁ K _
        (hbox_tl K β₁ δβ hK hβ₁ hδlo hδ0 hcold)
    · subst hM
      exact condPlanarSquareBox_lastCold_of_coldTwoLoop L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl hℓ hΛ hasymp
        (fun K β₁ δβ hK hβ₁ hδlo hδ0 hcold ↦
          condPlanarSquareBox_of_wilson_box L _ hℓ _ K _
            (hbox_tl K β₁ δβ hK hβ₁ hδlo hδ0 hcold)) K hK
  · intro M₁ _ K β_sc hK hread
    rcases hread with ⟨β₁, δβ, hβ₁, hδlo, hδ0, hcold, rfl⟩ | ⟨hM, rfl⟩
    · exact logSubgridTwoLoopCoarse_of_latticeTwoPointMatch L _ ℓ_conf M₁ K _
        (hmatch_tl K β₁ δβ hK hβ₁ hδlo hδ0 hcold)
    · subst hM
      exact logSubgridTwoLoopCoarse_lastCold_of_coldTwoLoop L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl hℓ hΛ hasymp
        (fun K β₁ δβ hK hβ₁ hδlo hδ0 hcold ↦
          logSubgridTwoLoopCoarse_of_latticeTwoPointMatch L _ ℓ_conf _ K _
            (hmatch_tl K β₁ δβ hK hβ₁ hδlo hδ0 hcold)) K hK

end Aperanton.FourthAndSixthStatementsFromWilsonsOwnCorrelators4D
