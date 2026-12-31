/-
  Aperanton.ThirdStatementAlongColdTwoLoopSchedules4D
  The finish line with the third statement asked only along the cold faithful two-loop schedules, a
  statement that names neither the base nor the last cold coupling.
-/
import Aperanton.ThirdStatementAlongFlooredReadSchedules4D
import Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D
import Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D

set_option linter.style.header false

/-!
THE THIRD STATEMENT ALONG THE COLD TWO-LOOP SCHEDULES ALONE: under the first two statements
the last cold schedule is, from some rung on, a cold faithful two-loop schedule, and the
clause hmgf passes from that tail to the last cold schedule; so the finish line asks the
third statement of the two-loop family only.

WHAT IT BINDS. Wilson's expectation `ymExpect4D` in the clause hmgf on the spanning-cut-set
event with the centred annulus mean `annulusCondCentred` of the cell field
`plaqCubeCellField`, the tori `twoLoopTorusSide` and the spacings `twoLoopSpacing`, the last
cold schedule `dyadicLastColdSchedule`, the faithful two-loop schedules
`faithfulTwoLoopBetaSchedule` with the swap defect `swapDefect4D` of their dyadic boxes, root
942's sandwich with its flow theorem, the read schedules `ColdReadSchedule`, and the four
finish-line structures.

WHAT IT PROVES.

* `TLS1` (`annulusMoment_congr_side`). The clause hmgf at one torus side, one spacing and one
  coupling does not change when the three are replaced by equal ones. The torus side enters
  the types of the clause; the statement is the transport along its equation.
* `TLS2` (`annulusMoment_lastCold_of_coldTwoLoop`). FROM the two-loop law of the last cold
  schedule at one scale `Λ > 0` (a conclusion of root 942's flow theorem) and the clause
  hmgf along EVERY cold faithful two-loop schedule (every base side, every torus exponent
  that tends to infinity): the clause hmgf along the last cold schedule of the base `M₀`,
  for every torus exponent that tends to infinity. The proof is the reparametrization
  `faithfulTwoLoopSchedule_of_twoLoopAsymptotic_cold` (`TSB3`: the tail of the last cold
  schedule from a rung `m₀` IS a cold faithful two-loop schedule of the base `2^m₀ M₀`) and
  the shift of the index by `m₀`, under which the torus, the spacing and the coupling of the
  tail at `m` are those of the last cold schedule at `m + m₀`.
* `TLS3`
  (`clayComplete4D_of_uvSandwich_and_named_statements_with_S3_along_cold_twoLoop_schedules`).
  THE WELD: root 961's finish line with the third statement asked ONLY along the cold
  faithful two-loop schedules. FROM S1 above a threshold, the inequality of S2, the two size
  conditions, hmgf along those schedules, S4, S5, S6 along the floored read schedules, and
  S7 in its two forms: the four finish-line structures are inhabited.

HOW IT MEETS THE OTHER ROOTS. Root 961 asks hmgf along two families: the cold faithful
two-loop schedules of every base side, and the last cold schedule of the base `M₀`. Its
proof reads the second family once, for the correlator structure. Under S1 with the anchor
of S2 the last cold schedule has the two-loop law with one scale, and `TSB3` writes its tail
as a schedule of the first family; the clause hmgf is a statement about all large `m`, so it
passes along the shift (`TLS2`). The third statement is then one statement about explicit
schedules `β₁ + m c₁ log 2 + (51/121) c₁ log (β₁ / c₁ + m log 2) + δβ m` whose dyadic boxes
are cold: it names neither the base `M₀` of the finish line nor the last cold coupling, and
on its schedules the coupling tends to infinity with a linear floor by root 1030's
`faithfulTwoLoopBetaSchedule_eventually_linear_band`, with no hypothesis. The count read
from root 961 stays seven: hmgf along the cold faithful two-loop schedules is a hypothesis
of `TLS3`, and no statement of this module derives one of the seven. S4, S5 and S6 are
taken as the first module of this pair takes them (along the floored read schedules); their
clauses are named statements whose transport along the shift is not made here.

ITS STRENGTH. `TLS1` takes no hypothesis beyond the three equations. `TLS2` takes the
two-loop law of the last cold schedule and hmgf along the first family. `TLS3` takes S1
above a threshold with the anchor of S2 and the two size conditions, hmgf along the first
family, S4 to S6 along the floored read schedules, and S7 in its two forms.

DEGENERATE CASES READ. `TLS2` at `m₀ = 0` is the case in which the last cold schedule is
itself a schedule of the first family; the shift is then the identity. If no cold faithful
two-loop schedule existed, the hypothesis of `TLS2` on the first family would be empty, but
its other hypothesis (the two-loop law of the last cold schedule) produces one, so the
conclusion is not obtained from an empty class.

THE DOMAIN OF THE THEOREMS. `TLS1`: every compact second-countable Hausdorff group with a
faithful carrier, all torus sides that are not zero. `TLS2`: every such group with the
structure of a compact connected simple Lie group whose plaquette function is the
carrier's, `ℓ_conf > 0`, `M₀ ≠ 0`. `TLS3`: simply connected compact connected simple Lie
groups whose carrier is injective, `ℓ_conf > 0`, `M₀ ≠ 0`.
-/

namespace Aperanton.ThirdStatementAlongColdTwoLoopSchedules4D

/-- **`TLS1` (`annulusMoment_congr_side`).** The clause hmgf at a torus side `N₁`, a spacing
    `a₁` and a coupling `b₁` is the clause at equal `N₂`, `a₂`, `b₂`. -/
theorem annulusMoment_congr_side
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (F : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G d)
    {C_ann₀ M_mgf δ_uv ε₀ : ℝ} {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (hN : N₁ = N₂)
    {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (h : ∀ R : ℕ, 1 ≤ R → (R : ℝ) * a₁ ≤ δ_uv / 16 →
      Aperanton.LatticeGaugeModel4D.ymExpect4D G F.wilsonPlaq b₁ (Aperanton.Peristrophe.cube4 N₁)
        (Set.indicator
          (Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D.spanningCutSetGoodEvent4D F ε₀ N₁
              R)
          (fun U ↦ Real.exp
            (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
              |Aperanton.UVCompositeOperatorLocalization4D.annulusCondCentred G F.wilsonPlaq b₁ N₁ R
                (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤
        M_mgf) :
    ∀ R : ℕ, 1 ≤ R → (R : ℝ) * a₂ ≤ δ_uv / 16 →
      Aperanton.LatticeGaugeModel4D.ymExpect4D G F.wilsonPlaq b₂ (Aperanton.Peristrophe.cube4 N₂)
        (Set.indicator
          (Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D.spanningCutSetGoodEvent4D F ε₀ N₂
              R)
          (fun U ↦ Real.exp
            (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
              |Aperanton.UVCompositeOperatorLocalization4D.annulusCondCentred G F.wilsonPlaq b₂ N₂ R
                (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤
        M_mgf := by
  subst hN
  subst ha
  subst hb
  exact h

open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D in
open Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D in
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D in
/-- **`TLS2` (`annulusMoment_lastCold_of_coldTwoLoop`).** FROM the two-loop law of the last
    cold schedule at a scale `Λ > 0` and the clause hmgf along every cold faithful two-loop
    schedule: the clause hmgf along the last cold schedule of the base `M₀`, for every torus
    exponent that tends to infinity. -/
theorem annulusMoment_lastCold_of_coldTwoLoop
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G) {d : ℕ}
    (F : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G d)
    (hplaq : F.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀] {Λ : ℝ} (hΛ : 0 < Λ)
    (hasymp : Filter.Tendsto
      (fun m : ℕ ↦
        Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
            G L M₀ m / F.c_R -
          (11 / (24 * Real.pi ^ 2)) *
            Real.log (1 / (Λ * Aperanton.TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf M₀ m)) -
          (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
            Real.log (Real.log
              (1 / (Λ * Aperanton.TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf M₀ m))))
      Filter.atTop (nhds 0))
    (hmgf_tl : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β₁ : ℝ) (δβ : ℕ → ℝ),
      Filter.Tendsto K Filter.atTop Filter.atTop →
      2 * Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F ≤ β₁ →
      (∀ m : ℕ, -Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F ≤ δβ m) →
      Filter.Tendsto δβ Filter.atTop (nhds 0) →
      (∀ m : ℕ, Aperanton.LatticeGaugeModel4D.swapDefect4D G F.wilsonPlaq
        (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule F β₁ δβ m)
        (Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase M₁ m) ≤ 1 / 80) →
      ∃ (C_ann₀ M_mgf δ_uv ε₀ : ℝ),
        1 ≤ C_ann₀ ∧ 1 ≤ M_mgf ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
        ∀ᶠ m : ℕ in Filter.atTop, ∀ R : ℕ,
          1 ≤ R →
          (R : ℝ) * Aperanton.TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          Aperanton.LatticeGaugeModel4D.ymExpect4D G F.wilsonPlaq
            (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule F β₁ δβ m)
            (Aperanton.Peristrophe.cube4 (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K
                m))
            (Set.indicator
              (Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D.spanningCutSetGoodEvent4D F ε₀
                (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K m) R)
              (fun U ↦ Real.exp
                (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
                  |Aperanton.UVCompositeOperatorLocalization4D.annulusCondCentred G F.wilsonPlaq
                    (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule F β₁
                        δβ m)
                    (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K m) R
                    (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤
            M_mgf)
    (K : ℕ → ℕ) (hK : Filter.Tendsto K Filter.atTop Filter.atTop) :
    ∃ (C_ann₀ M_mgf δ_uv ε₀ : ℝ),
      1 ≤ C_ann₀ ∧ 1 ≤ M_mgf ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
      ∀ᶠ m : ℕ in Filter.atTop, ∀ R : ℕ,
        1 ≤ R →
        (R : ℝ) * Aperanton.TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
        Aperanton.LatticeGaugeModel4D.ymExpect4D G F.wilsonPlaq
          (Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
            G L M₀ m)
          (Aperanton.Peristrophe.cube4 (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₀ K
              m))
          (Set.indicator
            (Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D.spanningCutSetGoodEvent4D F ε₀
              (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₀ K m) R)
            (fun U ↦ Real.exp
              (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
                |Aperanton.UVCompositeOperatorLocalization4D.annulusCondCentred G F.wilsonPlaq
                  (dyadicLastColdSchedule
                    G L M₀ m)
                  (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₀ K m) R
                  (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤
          M_mgf := by
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  have hcoldall : ∀ m : ℕ, Aperanton.LatticeGaugeModel4D.swapDefect4D G F.wilsonPlaq
      (Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
        G L M₀ m)
      (Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase M₀ m) ≤ 1 / 80 := fun m =>
    coldReadSchedule_cold_dyadic_boxes
      L F hplaq hM₀
      (coldReadSchedule_lastCold
        L F M₀) m
  obtain ⟨m₀, β₀, δβ, hβ₀, hδlo, hδ0, -, heq, hcold⟩ :=
    faithfulTwoLoopSchedule_of_twoLoopAsymptotic_cold
      F hℓ hM₀ hΛ
      (Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.dyadicLastColdSchedule
        G L M₀)
      hasymp (Filter.Eventually.of_forall hcoldall)
  have hne : NeZero (Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase M₀ m₀) :=
    ⟨(Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase_pos hM₀ m₀).ne'⟩
  obtain ⟨C_ann₀, M_mgf, δ_uv, ε₀, hC, hM, hδpos, hδ1, hε, hev⟩ :=
    hmgf_tl (M₁ := Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase M₀ m₀)
      (fun m => K (m + m₀)) β₀ δβ (hK.comp (Filter.tendsto_add_atTop_nat m₀)) hβ₀ hδlo hδ0 hcold
  refine ⟨C_ann₀, M_mgf, δ_uv, ε₀, hC, hM, hδpos, hδ1, hε, ?_⟩
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp hev
  refine Filter.eventually_atTop.mpr ⟨a + m₀, fun m hm => ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m' : ℕ, m = m' + m₀ := ⟨m - m₀, by omega⟩
  have hm' : a ≤ m' := by omega
  have hD : Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase
      (Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase M₀ m₀) m' =
      Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase M₀ (m' + m₀) := by
    unfold Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase
    ring
  have hN : Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide
      (Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase M₀ m₀) (fun m => K (m + m₀)) m' =
      Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₀ K (m' + m₀) := by
    unfold Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide
    rw [hD]
  have hsp : Aperanton.TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf
      (Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase M₀ m₀) m' =
      Aperanton.TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf M₀ (m' + m₀) := by
    unfold Aperanton.TwoLoopRescaledSchedule4D.twoLoopSpacing
    rw [hD]
  exact annulusMoment_congr_side F hN hsp (heq m') (ha m' hm')

open Aperanton.ThirdStatementAlongFlooredReadSchedules4D in
open Aperanton.UVTwistedStapledTwoLoopIncrement4D in
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D in
/-- **`TLS3`
    (`clayComplete4D_of_uvSandwich_and_named_statements_with_S3_along_cold_twoLoop_schedules`).**
    THE WELD OF THE FOUR STRUCTURES WITH THE THIRD STATEMENT ASKED ALONG THE COLD FAITHFUL
    TWO-LOOP SCHEDULES ONLY. Root 961's finish line, with hmgf asked of the schedules
    `faithfulTwoLoopBetaSchedule F β₁ δβ` (`2 c₁ ≤ β₁`, `-c₁ ≤ δβ`, `δβ → 0`) whose dyadic
    boxes are cold, at every base side, and of no other schedule; S4, S5, S6 along the
    floored read schedules; S1, the inequality of S2, the two size conditions and S7 in its
    two forms as root 961 takes them. -/
theorem clayComplete4D_of_uvSandwich_and_named_statements_with_S3_along_cold_twoLoop_schedules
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
    (hmgf_tl : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β₁ : ℝ) (δβ : ℕ → ℝ),
      Filter.Tendsto K Filter.atTop Filter.atTop →
      2 * Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope
        (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ β₁ →
      (∀ m : ℕ, -Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope
        (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ≤ δβ m)
            →
      Filter.Tendsto δβ Filter.atTop (nhds 0) →
      (∀ m : ℕ, Aperanton.LatticeGaugeModel4D.swapDefect4D G
        (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L
            hfaith).wilsonPlaq
        (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule
          (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β₁ δβ
              m)
        (Aperanton.TwoLoopRescaledSchedule4D.dyadicConfBase M₁ m) ≤ 1 / 80) →
      ∃ (C_ann₀ M_mgf δ_uv ε₀ : ℝ),
        1 ≤ C_ann₀ ∧ 1 ≤ M_mgf ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
        ∀ᶠ m : ℕ in Filter.atTop, ∀ R : ℕ,
          1 ≤ R →
          (R : ℝ) * Aperanton.TwoLoopRescaledSchedule4D.twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          Aperanton.LatticeGaugeModel4D.ymExpect4D G
            (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L
                hfaith).wilsonPlaq
            (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule
              (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) β₁
                  δβ m)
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
                    (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule
                      (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L
                          hfaith)
                      β₁ δβ m)
                    (Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide M₁ K m) R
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
  obtain ⟨-, -, -, Λ, ⟨hΛ, hasymp⟩, -⟩ :=
    hstep_invSq_tendsto_and_transmutation_of_uv_coldTilt_sandwich
      L (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
      hℓ hanchor_uv_enter hanchor_c1 hanchor_rem huv_sand
  refine clayComplete4D_of_uvSandwich_and_named_statements_along_floored_read_schedules
    L hfaith hℓ hanchor_uv_enter hanchor_c1 hanchor_rem huv_sand ?_
    hUrsHyp hmidHyp hmatchHyp hfb3B_tl hfb3B_lc
  intro M₁ _ K β_sc hK hread _ _
  rcases hread with ⟨β₁, δβ, hβ₁, hδlo, hδ0, hcold, rfl⟩ | ⟨hM, rfl⟩
  · exact hmgf_tl K β₁ δβ hK hβ₁ hδlo hδ0 hcold
  · subst hM
    exact annulusMoment_lastCold_of_coldTwoLoop L
      (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
      rfl hℓ hΛ hasymp hmgf_tl K hK

end Aperanton.ThirdStatementAlongColdTwoLoopSchedules4D
