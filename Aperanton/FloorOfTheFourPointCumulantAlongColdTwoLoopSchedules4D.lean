/-
  Aperanton.FloorOfTheFourPointCumulantAlongColdTwoLoopSchedules4D
  Under S1 with the anchor of S2, the floor of Wilson's own four-point cumulant of the cell field
  along every read schedule, and the sixth named statement along every read schedule, follow from
  the floor and from WilsonTwoLoopTwoPointMatch asked only along the cold faithful two-loop
  schedules, by the shift of the index along the tail of the last cold schedule; transports that
  prove no statement on Wilson's measure and bring what is left of S4 and S6 to one class of
  schedules.
-/
import Aperanton.FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D
import Aperanton.FourthAndSixthStatementsFromWilsonsOwnCorrelators4D

set_option linter.style.header false

/-!
THE FLOOR OF THE FOUR-POINT CUMULANT ALONG THE COLD TWO-LOOP SCHEDULES

WHAT IT BINDS. The statement `CubeFieldFourPointFloorHyp` on Wilson's own connected
cumulant `connSiteCumulant4` of the cell field `plaqCubeCellField` over the tori
`twoLoopTorusSide`; the sixth named statement `SpanningCutSetLogSubgridTwoLoopCoarseHyp`
and the statement `WilsonTwoLoopTwoPointMatch` on Wilson's own two-point function; the read
schedules `ColdReadSchedule`, the last cold schedule `dyadicLastColdSchedule` and the
faithful two-loop schedules `faithfulTwoLoopBetaSchedule` with the swap defect
`swapDefect4D` of their dyadic boxes.

WHAT IT PROVES.
* `FloorAt` (a definition) is the clause of the floor at one rung with its lattice data as
  free arguments; `floorAt_congr` carries it along equal arguments.
* `cubeFieldFourPointFloor_lastCold_of_coldTwoLoop`: FROM the two-loop law of the last cold
  schedule at one scale and the floor along EVERY cold faithful two-loop schedule: the
  floor along the last cold schedule of the base `M₀`, with the test quadruple and the
  constant of its tail.
* `cubeFieldFourPointFloor_along_read_schedules_of_cold_twoLoop`: FROM the first named
  statement above a threshold with the anchor of the second and the two size conditions,
  and FROM the floor along every cold faithful two-loop schedule: the floor along every read
  schedule.
* `logSubgridTwoLoopCoarse_along_read_schedules_of_cold_twoLoop`: FROM the same four
  hypotheses and `WilsonTwoLoopTwoPointMatch` along every cold faithful two-loop schedule:
  the sixth named statement along every read schedule, in the words of the finish line.

FROM WHICH HYPOTHESES. All three theorems are transports: the floor, and the matching of the
two-point function, along the cold faithful two-loop schedules are hypotheses, and no
statement on Wilson's measure is proved. They bring what the finish line reads of the fourth
and the sixth named statement to one class of schedules.

THE DOMAIN. Compact connected simple groups with a faithful carrier whose plaquette function
is the group's, `0 < ℓ_conf`, a base side `M₀` that is not zero; for the last two theorems
simply connected groups whose carrier is faithful.
-/

namespace Aperanton.FloorOfTheFourPointCumulantAlongColdTwoLoopSchedules4D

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
open Aperanton.FourthAndSixthStatementsFromWilsonsOwnCorrelators4D
open Aperanton.FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D

/-- The clause of the floor at one rung, with the torus side, the scale, the spacing and the
    coupling as free arguments. -/
def FloorAt
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (T₀ : SeparatedTestQuadruple4D) (c : ℝ)
    (N : ℕ) [NeZero N] (Z a b : ℝ) : Prop :=
  ∀ x : SpacetimeN 4, (∀ i : Fin 4, T₀.f i (x i) ≠ 0) →
    c ≤ Z ^ 4 *
      LatticePlanarSquareCumulant4D.connSiteCumulant4 G F.wilsonPlaq b (cube4 N)
        (plaqCubeCellField F.wilsonPlaq)
        (fun i ↦ idxSite (cube4 N) (cellIdx a 4 x i))

/-- The clause of the floor at one rung does not change when its torus side, scale, spacing
    and coupling are replaced by equal ones. -/
theorem floorAt_congr
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {T₀ : SeparatedTestQuadruple4D} {c : ℝ}
    {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (hN : N₁ = N₂)
    {Z₁ Z₂ a₁ a₂ b₁ b₂ : ℝ} (hZ : Z₁ = Z₂) (ha : a₁ = a₂) (hb : b₁ = b₂)
    (h : FloorAt F T₀ c N₁ Z₁ a₁ b₁) : FloorAt F T₀ c N₂ Z₂ a₂ b₂ := by
  subst hN
  subst hZ
  subst ha
  subst hb
  exact h

/-- **The floor along the last cold schedule FROM the cold two-loop schedules.** FROM the
    two-loop law of the last cold schedule at a scale `Λ > 0` and the floor of the four-point
    cumulant along every cold faithful two-loop schedule: the floor along the last cold
    schedule of the base `M₀`, for every torus exponent that tends to infinity. -/
theorem cubeFieldFourPointFloor_lastCold_of_coldTwoLoop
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
      CubeFieldFourPointFloorHyp F ℓ_conf M₁ K (faithfulTwoLoopBetaSchedule F β₁ δβ))
    (K : ℕ → ℕ) (hK : Tendsto K atTop atTop) :
    CubeFieldFourPointFloorHyp F ℓ_conf M₀ K (dyadicLastColdSchedule G L M₀) := by
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  have hcoldall : ∀ m : ℕ, swapDefect4D G F.wilsonPlaq (dyadicLastColdSchedule G L M₀ m)
      (dyadicConfBase M₀ m) ≤ 1 / 80 := fun m ↦
    coldReadSchedule_cold_dyadic_boxes L F hplaq hM₀ (coldReadSchedule_lastCold L F M₀) m
  obtain ⟨m₀, β₀, δβ, hβ₀, hδlo, hδ0, -, heq, hcold⟩ :=
    TwoLoopScheduleColdnessAndSlopeBridge4D.faithfulTwoLoopSchedule_of_twoLoopAsymptotic_cold
      F hℓ hM₀ hΛ (dyadicLastColdSchedule G L M₀) hasymp (Eventually.of_forall hcoldall)
  have : NeZero (dyadicConfBase M₀ m₀) := ⟨(dyadicConfBase_pos hM₀ m₀).ne'⟩
  obtain ⟨T₀, c, him, hnn, hI, hc, hev⟩ :=
    h_tl (M₁ := dyadicConfBase M₀ m₀) (fun m ↦ K (m + m₀)) β₀ δβ
      (hK.comp (tendsto_add_atTop_nat m₀)) hβ₀ hδlo hδ0 hcold
  refine ⟨T₀, c, him, hnn, hI, hc, ?_⟩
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
  have hsrc : FloorAt F T₀ c
      (twoLoopTorusSide (dyadicConfBase M₀ m₀) (fun m ↦ K (m + m₀)) m')
      (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf (dyadicConfBase M₀ m₀)) m')
      (twoLoopSpacing ℓ_conf (dyadicConfBase M₀ m₀) m')
      (faithfulTwoLoopBetaSchedule F β₀ δβ m') := ha m' (by omega)
  exact floorAt_congr F hN hZ hsp (heq m') hsrc

/-- **The floor along every read schedule FROM the cold two-loop schedules.** FROM the first
    named statement above a threshold, the inequality of the second with the two size
    conditions, and the floor of the four-point cumulant along every cold faithful two-loop
    schedule: the floor along every read schedule. A transport: the floor is a hypothesis. -/
theorem cubeFieldFourPointFloor_along_read_schedules_of_cold_twoLoop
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
    (hfloor_tl : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β₁ : ℝ) (δβ : ℕ → ℝ),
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
      CubeFieldFourPointFloorHyp
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K
        (faithfulTwoLoopBetaSchedule
          (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β₁ δβ)) :
    ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      CubeFieldFourPointFloorHyp
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc := by
  obtain ⟨-, -, -, Λ, ⟨hΛ, hasymp⟩, -⟩ :=
    hstep_invSq_tendsto_and_transmutation_of_uv_coldTilt_sandwich L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ
      hanchor_uv_enter hanchor_c1 hanchor_rem huv_sand
  intro M₁ _ K β_sc hK hread
  rcases hread with ⟨β₁, δβ, hβ₁, hδlo, hδ0, hcold, rfl⟩ | ⟨hM, rfl⟩
  · exact hfloor_tl K β₁ δβ hK hβ₁ hδlo hδ0 hcold
  · subst hM
    exact cubeFieldFourPointFloor_lastCold_of_coldTwoLoop L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl hℓ hΛ hasymp
      (fun K β₁ δβ hK hβ₁ hδlo hδ0 hcold ↦
        hfloor_tl K β₁ δβ hK hβ₁ hδlo hδ0 hcold) K hK

/-- **The sixth named statement along every read schedule FROM Wilson's own two-point
    function along the cold two-loop schedules.** FROM the first named statement above a
    threshold, the inequality of the second with the two size conditions, and
    `WilsonTwoLoopTwoPointMatch` along every cold faithful two-loop schedule: the sixth named
    statement along every read schedule, in the words of the finish line. A transport: the
    matching is a hypothesis. -/
theorem logSubgridTwoLoopCoarse_along_read_schedules_of_cold_twoLoop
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
    ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetLogSubgridTwoLoopCoarseHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc := by
  obtain ⟨-, -, -, Λ, ⟨hΛ, hasymp⟩, -⟩ :=
    hstep_invSq_tendsto_and_transmutation_of_uv_coldTilt_sandwich L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ
      hanchor_uv_enter hanchor_c1 hanchor_rem huv_sand
  intro M₁ _ K β_sc hK hread
  rcases hread with ⟨β₁, δβ, hβ₁, hδlo, hδ0, hcold, rfl⟩ | ⟨hM, rfl⟩
  · exact logSubgridTwoLoopCoarse_of_latticeTwoPointMatch L _ ℓ_conf M₁ K _
      (hmatch_tl K β₁ δβ hK hβ₁ hδlo hδ0 hcold)
  · subst hM
    exact logSubgridTwoLoopCoarse_lastCold_of_coldTwoLoop L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl hℓ hΛ hasymp
      (fun K β₁ δβ hK hβ₁ hδlo hδ0 hcold ↦
        logSubgridTwoLoopCoarse_of_latticeTwoPointMatch L _ ℓ_conf _ K _
          (hmatch_tl K β₁ δβ hK hβ₁ hδlo hδ0 hcold)) K hK

end Aperanton.FloorOfTheFourPointCumulantAlongColdTwoLoopSchedules4D
