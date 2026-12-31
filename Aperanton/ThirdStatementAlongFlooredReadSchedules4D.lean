/-
  Aperanton.ThirdStatementAlongFlooredReadSchedules4D
  Under the first two statements every cold read schedule tends to infinity with a linear floor, and
  the finish line holds with the third to the sixth statement asked only along such schedules.
-/
import Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D
import Aperanton.ColdReadSchedulePadRadiusAndPlaqPickupShield4D
import Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D

set_option linter.style.header false

/-!
THE THIRD STATEMENT ASKED WHERE THE FINISH LINE READS IT: the cold read schedules that tend to
infinity with the half one-loop floor, and the conditional mean over an empty set of the
ladder's links.

WHAT IT BINDS. The read schedules `ColdReadSchedule` of root 961, the last cold schedule
`dyadicLastColdSchedule` and the faithful two-loop schedules `faithfulTwoLoopBetaSchedule`,
root 942's sandwich `UVColdTiltTwoLoopSandwichAboveHyp` with its flow theorem, Wilson's
expectation `ymExpect4D` in the clause hmgf on the spanning-cut-set event, the named statements
of roots 933, 934, 935 and 937, the four finish-line structures, and the conditional mean
`trajCondExpect` over a set of the ladder's links.

WHAT IT PROVES.

* `FRF1` (`eventually_linear_floor_of_twoLoop_steps`). A TOOL ON REAL SEQUENCES; it binds no
  lattice object. A sequence `L` that tends to infinity and whose steps are, from some index
  on, the two-loop step `c₁ log 2 + (51/121) c₁² log 2 / L m` within `C_rem / (L m)²`, is
  eventually at least `c₁ log 2 / 2 * (m + 1)`.
* `FRF2` (`coldReadSchedule_tendsto_and_linear_floor_of_uvSandwich`). FROM the four
  hypotheses of root 942's flow theorem, which are H1 to H4 of root 961 (the anchor of S2,
  the two size conditions, S1 above the threshold): EVERY cold read schedule, of either
  family, tends to infinity and is eventually at least `c₁ log 2 / 2 * (m + 1)`, with
  `c₁ = faithfulOneLoopSlope`.
* `FRF3` (`along_read_schedules_of_along_floored_read_schedules`). FROM the same four
  hypotheses: a statement that holds along the cold read schedules which tend to infinity
  with that floor holds along every cold read schedule. The statement is any proposition of
  the base side, the torus exponent and the schedule, so the transfer applies to each form
  in which the library carries the third statement and to S4, S5, S6.
* `FRF4`
  (`clayComplete4D_of_uvSandwich_and_named_statements_along_floored_read_schedules`). THE
  WELD: root 961's finish line with hmgf (S3), S4, S5 and S6 asked ONLY along the cold read
  schedules that tend to infinity with the floor. FROM S1, the inequality of S2, the two
  size conditions, those four statements, and S7 in its two forms as root 961 takes them:
  the four finish-line structures are inhabited.
* `FRF5` (`trajCondExpect_eq_self_of_empty`). With the plaquette function continuous and no
  other hypothesis: the conditional mean over a set of the ladder's links that holds no
  link is evaluation at the trajectory.

HOW IT MEETS THE OTHER ROOTS. Root 961 (`FRS3`) asks S3 to S6 along every `ColdReadSchedule`.
Its second family is the last cold schedule, which is a read schedule with no hypothesis
(`coldReadSchedule_lastCold`) and which tends to infinity exactly when the cold couplings are
unbounded (`unboundedCold_iff_tendsto_dyadicLastColdSchedule`), that is under S2. The parts
of the rung tool are theorems from thresholds of the coupling (roots 1006, 1008) and from a
linear floor of the coupling in the rung (root 1030,
`allRung_twoCase_plaqCubeCell_shield_le_inv32_pow`: `β ≥ β_all`, `β ≥ c_lin (j + 1)`); root
1030 holds the floor for the two-loop family and for a sequence within a bounded distance of
a two-loop law, and its foil `bounded_schedule_fails_linear_floor_foil` says that a bounded
schedule has none. So a proof of S3 through the rung tool, in the form root 961 binds, would
have to prove S2 as well. `FRF2` gives the two facts for both families from hypotheses the
finish line already takes, and `FRF4` is root 961's weld with S3 to S6 asked where the two
facts hold. The count read from root 961 stays seven: S3 along the floored read schedules is
a hypothesis of `FRF4`, and no statement of this module derives one of the seven.
`FRF5` is a bed for the forms of the third statement that leave the family of link sets
free (roots 967, 1156, 1163, 1180): at the empty family every conditional moment is the
exponential itself, so with the first rung term the centred pyramid mean and the others
zero, the two products of root 1180's form are the pyramid's own two moments at the doubled
parameter (ARGUED from `FRF5` and the telescope clause; it is not a statement of this
module).

ITS STRENGTH. `FRF1` and `FRF5` take no named hypothesis. `FRF2` and `FRF3` take S1 above a
threshold with the anchor of S2 and the two size conditions. `FRF4` takes those, S3 to S6
along the floored read schedules, and S7 in its two forms.

DEGENERATE CASES READ. `FRF1` at `C_rem = 0`: the steps are at least `c₁ log 2` and the
floor holds with room. A bounded sequence does not meet `FRF1`'s hypothesis `htop`, and it
has no linear floor. `FRF5` at a constant function is `trajCondExpect_const`.

THE DOMAIN OF THE THEOREMS. `FRF1`: real sequences. `FRF2`, `FRF3`: every compact
second-countable Hausdorff group with the structure of a compact connected simple Lie group
and a faithful carrier, every base side `M₀ ≠ 0`. `FRF4`: simply connected compact connected
simple Lie groups whose carrier is injective, `ℓ_conf > 0`, `M₀ ≠ 0`. `FRF5`: every compact
second-countable Hausdorff group, every continuous plaquette function, every coarsest box
with nonzero sides, every height.
-/

namespace Aperanton.ThirdStatementAlongFlooredReadSchedules4D

/-- **`FRF1` (`eventually_linear_floor_of_twoLoop_steps`).** A tool on real sequences: a
    sequence that tends to infinity and takes the two-loop step within `C_rem / (L m)²` from
    the index `m_a` on is eventually at least `c₁ log 2 / 2 * (m + 1)`. -/
theorem eventually_linear_floor_of_twoLoop_steps
    {Lseq : ℕ → ℝ} {c₁ C_rem : ℝ} {m_a : ℕ} (hc₁ : 0 < c₁) (hC : 0 ≤ C_rem)
    (hstep : ∀ m ≥ m_a,
      |Lseq (m + 1) - Lseq m - c₁ * Real.log 2 -
        (51 / 121 : ℝ) * c₁ ^ (2 : ℕ) * Real.log 2 / Lseq m| ≤ C_rem / (Lseq m) ^ (2 : ℕ))
    (htop : Filter.Tendsto Lseq Filter.atTop Filter.atTop) :
    ∀ᶠ m : ℕ in Filter.atTop, c₁ * Real.log 2 / 2 * ((m : ℝ) + 1) ≤ Lseq m := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hs : 0 < c₁ * Real.log 2 := mul_pos hc₁ hlog2
  have h4 : 0 ≤ 4 * C_rem / (c₁ * Real.log 2) :=
    div_nonneg (mul_nonneg (by norm_num) hC) hs.le
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp
    (htop.eventually_ge_atTop (1 + 4 * C_rem / (c₁ * Real.log 2)))
  obtain ⟨m₁, hm₁a, hm₁0⟩ : ∃ m₁ : ℕ, m_a ≤ m₁ ∧ m₀ ≤ m₁ :=
    ⟨max m₀ m_a, le_max_right _ _, le_max_left _ _⟩
  have hinc : ∀ m : ℕ, m₁ ≤ m →
      Lseq m + 3 / 4 * (c₁ * Real.log 2) ≤ Lseq (m + 1) := by
    intro m hm
    have hLB : 1 + 4 * C_rem / (c₁ * Real.log 2) ≤ Lseq m := hm₀ m (le_trans hm₁0 hm)
    have hL1 : 1 ≤ Lseq m := by linarith
    have hLpos : 0 < Lseq m := by linarith
    have hmul1 : Lseq m * 1 ≤ Lseq m * Lseq m := mul_le_mul_of_nonneg_left hL1 hLpos.le
    have hsq_ge : Lseq m ≤ Lseq m ^ (2 : ℕ) := by nlinarith
    have hsq : 4 * C_rem / (c₁ * Real.log 2) ≤ Lseq m ^ (2 : ℕ) := by linarith
    have hsq_pos : 0 < Lseq m ^ (2 : ℕ) := pow_pos hLpos 2
    have h4C : 4 * C_rem ≤ Lseq m ^ (2 : ℕ) * (c₁ * Real.log 2) := (div_le_iff₀ hs).mp hsq
    have hrem : C_rem / Lseq m ^ (2 : ℕ) ≤ c₁ * Real.log 2 / 4 := by
      rw [div_le_iff₀ hsq_pos]
      linarith
    have ht : 0 ≤ (51 / 121 : ℝ) * c₁ ^ (2 : ℕ) * Real.log 2 / Lseq m :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg c₁)) hlog2.le) hLpos.le
    have hlow := (abs_le.mp (hstep m (le_trans hm₁a hm))).1
    linarith
  have hind : ∀ k : ℕ,
      Lseq m₁ + (k : ℝ) * (3 / 4 * (c₁ * Real.log 2)) ≤ Lseq (m₁ + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep' := hinc (m₁ + k) (Nat.le_add_right m₁ k)
      have e : m₁ + (k + 1) = m₁ + k + 1 := by omega
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by norm_num
      rw [e, hcast]
      linarith
  have hLm₁ : 1 ≤ Lseq m₁ := by
    have hB := hm₀ m₁ hm₁0
    linarith
  refine Filter.eventually_atTop.mpr ⟨m₁ + 2 * (m₁ + 1), fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = m₁ + k := ⟨m - m₁, by omega⟩
  have hk : 2 * (m₁ + 1) ≤ k := by omega
  have hkR : (2 : ℝ) * ((m₁ : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hk
  have hmul := mul_le_mul_of_nonneg_left hkR hs.le
  have h1 := hind k
  push_cast
  linarith

open Aperanton.ColdReadSchedulePadRadiusAndPlaqPickupShield4D in
open Aperanton.UVTwistedStapledTwoLoopIncrement4D in
/-- **`FRF2` (`coldReadSchedule_tendsto_and_linear_floor_of_uvSandwich`).** FROM the
    hypotheses of root 942's flow theorem (H1 to H4 of root 961): every cold read schedule,
    of either family, tends to infinity and is eventually at least
    `c₁ log 2 / 2 * (m + 1)`. -/
theorem coldReadSchedule_tendsto_and_linear_floor_of_uvSandwich
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G) {d : ℕ}
    (F_sc : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G d)
    {M₀ : ℕ} [NeZero M₀] {β_uv C_rem : ℝ} {m_anchor : ℕ}
    (hanchor_uv_enter : β_uv ≤
      Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
        G L M₀ m_anchor)
    (hanchor_c1 : Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F_sc ≤ β_uv)
    (hanchor_rem : C_rem ≤ (1 / 2 : ℝ) *
      (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F_sc * Real.log 2) *
      β_uv ^ (2 : ℕ))
    (huv_sand : Aperanton.UVTwistedStapledTwoLoopIncrement4D.UVColdTiltTwoLoopSandwichAboveHyp
      L F_sc β_uv C_rem)
    {M₁ : ℕ} {β_sc : ℕ → ℝ}
    (hread : Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D.ColdReadSchedule
      L F_sc M₀ M₁ β_sc) :
    Filter.Tendsto β_sc Filter.atTop Filter.atTop ∧
    ∀ᶠ m : ℕ in Filter.atTop,
      Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F_sc * Real.log 2 / 2 *
        ((m : ℝ) + 1) ≤ β_sc m := by
  rcases hread with ⟨β₁, δβ, hβ₁, hδlo, hδ0, -, rfl⟩ | ⟨-, rfl⟩
  · exact ⟨(faithfulTwoLoop_and_dyadicLastCold_tendsto_atTop
        L F_sc (NeZero.pos M₀) hβ₁ hδlo).1,
      (faithfulTwoLoopBetaSchedule_eventually_linear_band
        F_sc hβ₁ hδlo hδ0).mono fun m hm => hm.1⟩
  · obtain ⟨hstep, -, htop, -⟩ :=
      hstep_invSq_tendsto_and_transmutation_of_uv_coldTilt_sandwich
        L F_sc (zero_lt_one : (0 : ℝ) < 1) hanchor_uv_enter hanchor_c1 hanchor_rem huv_sand
    have hc₁ : 0 < Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F_sc := by
      unfold Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope
      exact mul_pos (by positivity) F_sc.hc_R_pos
    exact ⟨htop, eventually_linear_floor_of_twoLoop_steps
      (Lseq :=
          Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
        G L M₀)
      (c₁ := Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F_sc)
      (C_rem := C_rem) (m_a := m_anchor) hc₁ huv_sand.1 hstep htop⟩

/-- **`FRF3` (`along_read_schedules_of_along_floored_read_schedules`).** FROM the hypotheses
    of root 942's flow theorem: a statement that holds along the cold read schedules which
    tend to infinity with the half one-loop floor holds along every cold read schedule. -/
theorem along_read_schedules_of_along_floored_read_schedules
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G) {d : ℕ}
    (F_sc : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G d)
    {M₀ : ℕ} [NeZero M₀] {β_uv C_rem : ℝ} {m_anchor : ℕ}
    (hanchor_uv_enter : β_uv ≤
      Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
        G L M₀ m_anchor)
    (hanchor_c1 : Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F_sc ≤ β_uv)
    (hanchor_rem : C_rem ≤ (1 / 2 : ℝ) *
      (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F_sc * Real.log 2) *
      β_uv ^ (2 : ℕ))
    (huv_sand : Aperanton.UVTwistedStapledTwoLoopIncrement4D.UVColdTiltTwoLoopSandwichAboveHyp
      L F_sc β_uv C_rem)
    (P : (M₁ : ℕ) → [NeZero M₁] → (ℕ → ℕ) → (ℕ → ℝ) → Prop)
    (hP : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Filter.Tendsto K Filter.atTop Filter.atTop →
      Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D.ColdReadSchedule
        L F_sc M₀ M₁ β_sc →
      Filter.Tendsto β_sc Filter.atTop Filter.atTop →
      (∀ᶠ m : ℕ in Filter.atTop,
        Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F_sc * Real.log 2 / 2 *
          ((m : ℝ) + 1) ≤ β_sc m) →
      P M₁ K β_sc) :
    ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Filter.Tendsto K Filter.atTop Filter.atTop →
      Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D.ColdReadSchedule
        L F_sc M₀ M₁ β_sc →
      P M₁ K β_sc := by
  intro M₁ _ K β_sc hK hread
  obtain ⟨hdiv, hfloor⟩ := coldReadSchedule_tendsto_and_linear_floor_of_uvSandwich L F_sc
    hanchor_uv_enter hanchor_c1 hanchor_rem huv_sand hread
  exact hP K β_sc hK hread hdiv hfloor

open Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D in
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D in
/-- **`FRF4`
    (`clayComplete4D_of_uvSandwich_and_named_statements_along_floored_read_schedules`).** THE
    WELD OF THE FOUR STRUCTURES WITH S3 TO S6 ASKED ALONG THE FLOORED READ SCHEDULES ONLY.
    Root 961's finish line, with hmgf (S3), S4, S5, S6 asked only of the cold read schedules
    that tend to infinity and are eventually at least `c₁ log 2 / 2 * (m + 1)`; S1, the
    inequality of S2, the two size conditions and S7 in its two forms are root 961's. -/
theorem clayComplete4D_of_uvSandwich_and_named_statements_along_floored_read_schedules
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_uv C_rem : ℝ} {m_anchor : ℕ}
    (hanchor_uv_enter : β_uv ≤
      Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
        G L M₀ m_anchor)
    (hanchor_c1 :
      Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope
        (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ β_uv)
    (hanchor_rem : C_rem ≤ (1 / 2 : ℝ) *
      (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope
        (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) *
        Real.log 2) * β_uv ^ (2 : ℕ))
    (huv_sand : Aperanton.UVTwistedStapledTwoLoopIncrement4D.UVColdTiltTwoLoopSandwichAboveHyp L
      (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
      β_uv C_rem)
    (hmgf : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Filter.Tendsto K Filter.atTop Filter.atTop →
      Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D.ColdReadSchedule L
        (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        M₀ M₁ β_sc →
      Filter.Tendsto β_sc Filter.atTop Filter.atTop →
      (∀ᶠ m : ℕ in Filter.atTop,
        Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope
          (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) *
          Real.log 2 / 2 * ((m : ℝ) + 1) ≤ β_sc m) →
      ∃ (C_ann₀ M_mgf δ_uv ε₀ : ℝ),
        1 ≤ C_ann₀ ∧ 1 ≤ M_mgf ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
        ∀ᶠ m : ℕ in Filter.atTop, ∀ R : ℕ,
          1 ≤ R →
          (R : ℝ) * Aperanton.TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          Aperanton.LatticeGaugeModel4D.ymExpect4D G
            (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L
                hfaith).wilsonPlaq
            (β_sc m)
            (Aperanton.Peristrophe.cube4 (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K
                m))
            (Set.indicator
              (Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D.spanningCutSetGoodEvent4D
                (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
                    ε₀
                (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K m) R)
              (fun U ↦ Real.exp
                ((((Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L
                    hfaith).c_R *
                    C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
                  |Aperanton.UVCompositeOperatorLocalization4D.annulusCondCentred G
                    (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L
                        hfaith).wilsonPlaq
                    (β_sc m) (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K m) R
                    (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField
                      (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L
                          hfaith).wilsonPlaq)
                    0 U|))) ≤
            M_mgf)
    (hUrsHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Filter.Tendsto K Filter.atTop Filter.atTop →
      Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D.ColdReadSchedule L
        (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        M₀ M₁ β_sc →
      Filter.Tendsto β_sc Filter.atTop Filter.atTop →
      (∀ᶠ m : ℕ in Filter.atTop,
        Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope
          (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) *
          Real.log 2 / 2 * ((m : ℝ) + 1) ≤ β_sc m) →
      Aperanton.UVPlanarSquareGoodEventUrsellFloor4D.SpanningCutSetCondPlanarSquareBoxHyp L
        (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        hℓ M₁ K β_sc)
    (hmidHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Filter.Tendsto K Filter.atTop Filter.atTop →
      Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D.ColdReadSchedule L
        (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        M₀ M₁ β_sc →
      Filter.Tendsto β_sc Filter.atTop Filter.atTop →
      (∀ᶠ m : ℕ in Filter.atTop,
        Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope
          (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) *
          Real.log 2 / 2 * ((m : ℝ) + 1) ≤ β_sc m) →
      Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D.SpanningCutSetFiniteModeO4MidpointHyp
        (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        ℓ_conf M₁ K β_sc)
    (hmatchHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Filter.Tendsto K Filter.atTop Filter.atTop →
      Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D.ColdReadSchedule L
        (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        M₀ M₁ β_sc →
      Filter.Tendsto β_sc Filter.atTop Filter.atTop →
      (∀ᶠ m : ℕ in Filter.atTop,
        Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope
          (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) *
          Real.log 2 / 2 * ((m : ℝ) + 1) ≤ β_sc m) →
      Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D.SpanningCutSetLogSubgridTwoLoopCoarseHyp L
        (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        ℓ_conf M₁ K β_sc)
    (hfb3B_tl : ∀ {d_F : ℕ}
      (F_faith : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G d_F)
      {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ),
      Filter.Tendsto K Filter.atTop Filter.atTop → (∀ m : ℕ, m ≤ K m) →
      ∀ (β_cross : ℝ) (δβ_G : ℕ → ℝ),
        2 * Aperanton.ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L ≤ β_cross →
        (∀ m : ℕ, -Aperanton.ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L ≤ δβ_G m) →
        Filter.Tendsto δβ_G Filter.atTop (nhds 0) →
        (∀ m : ℕ, Aperanton.LatticeGaugeModel4D.swapDefect4D G
          (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L
              hfaith).wilsonPlaq
          (Aperanton.TwoLoopRescaledSchedule4D.twoLoopBetaSchedule G L β_cross δβ_G m)
          (Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase M₁ m) ≤ 1 / 80) →
        FreeBaseTowerClassLayer3BAtLatticeLimitHyp
          L (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
          F_faith ℓ_conf M₁ K
          (Aperanton.TwoLoopRescaledSchedule4D.twoLoopBetaSchedule G L β_cross δβ_G))
    (hfb3B_lc : ∀ (K : ℕ → ℕ), Filter.Tendsto K Filter.atTop Filter.atTop →
      (∀ m : ℕ, m ≤ K m) →
      FreeBaseTowerClassLayer3BAtLatticeLimitHyp
        L (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        ℓ_conf M₀ K
        (Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
          G L M₀)) :
    Nonempty (Aperanton.ClayMillenniumSpec4D.GroundedYangMills4D G L) ∧
    Nonempty (Aperanton.ClayCompleteJaffeWittenTarget4D.ClayCompleteYangMills4D G L) ∧
    (∃ d_F : ℕ, ∃ F_faith : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G d_F,
      Nonempty (Aperanton.ClayCompleteJaffeWittenTarget4D.ClayCompleteFaithfulYangMills4D G
          F_faith)) ∧
    Nonempty (Aperanton.CorrelatorAsymptoticFreedomTarget4D.ClayCompleteCorrelatorYangMills4D G L)
        := by
  have hrs : ∀ (M₁ : ℕ) (β_sc : ℕ → ℝ),
      Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D.ColdReadSchedule L
        (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        M₀ M₁ β_sc →
      Filter.Tendsto β_sc Filter.atTop Filter.atTop ∧
      ∀ᶠ m : ℕ in Filter.atTop,
        Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope
          (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) *
          Real.log 2 / 2 * ((m : ℝ) + 1) ≤ β_sc m :=
    fun M₁ β_sc hread => coldReadSchedule_tendsto_and_linear_floor_of_uvSandwich L
      (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
      hanchor_uv_enter hanchor_c1 hanchor_rem huv_sand hread
  exact clayComplete4D_of_uvSandwich_and_named_statements_along_read_schedules
    L hfaith hℓ hanchor_uv_enter hanchor_c1 hanchor_rem huv_sand
    (fun K β_sc hK hread => hmgf K β_sc hK hread (hrs _ β_sc hread).1 (hrs _ β_sc hread).2)
    (fun K β_sc hK hread => hUrsHyp K β_sc hK hread (hrs _ β_sc hread).1 (hrs _ β_sc hread).2)
    (fun K β_sc hK hread => hmidHyp K β_sc hK hread (hrs _ β_sc hread).1 (hrs _ β_sc hread).2)
    (fun K β_sc hK hread => hmatchHyp K β_sc hK hread (hrs _ β_sc hread).1 (hrs _ β_sc hread).2)
    hfb3B_tl hfb3B_lc

/-- **`FRF5` (`trajCondExpect_eq_self_of_empty`).** The conditional mean over a set of the
    ladder's links that holds no link is evaluation at the trajectory. -/
theorem trajCondExpect_eq_self_of_empty
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : Aperanton.UVCurvedFibreAndCoarseCumulant4D.TrajLink4D Nc r → Prop) [DecidablePred P]
    (hP : ∀ p, ¬ P p)
    (Ψ : (Aperanton.UVCurvedFibreAndCoarseCumulant4D.TrajLink4D Nc r → G) → ℝ)
    (V : Aperanton.LatticeGaugeModel4D.Link4D Nc → G)
    (ω : Aperanton.UVCurvedFibreAndCoarseCumulant4D.TrajLink4D Nc r → G) :
    Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D.trajCondExpect G s aSeq β₀ Nc r P Ψ V ω =
      Ψ ω := by
  have hpatch : ∀ u_in : Subtype P → G,
      Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D.patchTraj P u_in ω = ω := by
    intro u_in
    funext p
    exact Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D.patchTraj_of_neg P u_in ω (hP p)
  have h1 :
      Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D.trajCondExpect G s aSeq β₀ Nc r P Ψ V ω =
      Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D.trajCondExpect G s aSeq β₀ Nc r P
        (fun _ => Ψ ω) V ω := by
    unfold Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D.trajCondExpect
    simp_rw [hpatch]
  exact h1.trans
    (Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D.trajCondExpect_const G hs aSeq β₀ Nc r P
      V ω (Ψ ω))

end Aperanton.ThirdStatementAlongFlooredReadSchedules4D
