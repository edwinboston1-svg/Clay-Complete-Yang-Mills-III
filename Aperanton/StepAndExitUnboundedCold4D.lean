import Aperanton.EvenParityJacobianAndFirstCrossingWeld4D

/-!
# (UNB) from the step S and the exit X: the closing row

Proposal P3 of `s4/PROPOSALS_2026-12-03.md` (staked there in section 13.3 before this text).

A record is a `GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀`: the Wilson theory of the side
`2 ^ k * M₀` at a bare coupling, blocked `k` times, written as a dressed weight of the side `M₀`
with an effective coupling `β_eff`, inside the tube `InGeneralRangeCoupledExitTube`.

* `StepS … c_lo M₀` (**S, the step**, at the side `M₀`): for every bare coupling above
  `β_target` and every record of it in the tube whose effective coupling is above `β_target`,
  there is a record with one more blocking, in the tube, whose effective coupling is lower by at
  least `c_lo`.  One-sided: no bound of the fall from above.
* `ExitX … M₀` (**X, the exit**, at the side `M₀`): every record of the side `M₀` in the window
  `[β_floor, β_target]` has a dressed defect of at most `1 / 80`.

## Rows

* `SX0` `generalRangeExit_first_crossing_noUpperBound`: the first crossing from the top with no
  upper bound of the fall and no width of the window (the floor of the exit record is the floor
  of its own tube).
* `SX1` `StepS`, `ExitX`: the two statements.
* `SX2` `coldBox_and_unboundedCold_of_step_and_exit`: S and X at ONE side `M₀` give, for every
  bare coupling above `β_target`, a cold box of the side `2 ^ m * M₀` with
  `m ≤ ⌊(β − β_target) / c_lo⌋ + 1`, and `UnboundedCold (swapDefect4D G F.wilsonPlaq)`; for every
  compact group with a faithful carrier.
* `SX3` `exists_minSide_exitX_of_window_poincare`: X at every side from some side on, from the
  window Poincaré bound of the dressed cut-mid weights.
* `SX4` `unboundedCold_of_step_and_window_poincare`: S at the large sides with the window
  Poincaré bound gives a cold box of a side at least `N_min` at every bare coupling above
  `β_target`, and `UnboundedCold`.

## Hypotheses taken, by name

`SX2` takes `hS : StepS …` and `hX : ExitX …`; `SX3` takes `hwin_poinc`; `SX4` takes `hS` at the
sides `M₀ ≥ 3 * r₀ + 1` and `hwin_poinc`.  The rows are welds: no row constructs a record beyond
the bare one, and none proves a step or a window bound.
-/

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

namespace Aperanton.StepAndExitUnboundedCold4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.ClassicalSpAndSpinGroups4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.SharpSchurPolymerContraction4D
open Aperanton.CubicColdBoxCriterion4D Aperanton.CubicColdBoxEquivalence4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.UnboundedCold (UnboundedCold)
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.EvenParityJacobianAndFirstCrossingWeld4D

/-- The induction of the first crossing with no upper bound of the fall: a state above
`β_target` falls by at least `c_lo`, so some state at most `β_target` is reached. -/
private lemma crossing_step_ind
    {P : ℕ → ℝ → Prop} {β_target c_lo : ℝ}
    (hstep : ∀ (k : ℕ) (β : ℝ), P k β → β_target < β →
      ∃ β' : ℝ, P (k + 1) β' ∧ c_lo ≤ β - β') :
    ∀ (n : ℕ) {k : ℕ} {β : ℝ},
      P k β → β_target < β → β - β_target < ((n + 1 : ℕ) : ℝ) * c_lo →
      ∃ m : ℕ, m ≤ k + (n + 1) ∧ ∃ β_m : ℝ, P m β_m ∧ β_m ≤ β_target
  | 0, k, β, hP, hgt, hlt => by
      obtain ⟨β', hP', hlo⟩ := hstep k β hP hgt
      have hle_t : β' ≤ β_target := by push_cast at hlt; linarith
      exact ⟨k + 1, le_rfl, β', hP', hle_t⟩
  | n + 1, k, β, hP, hgt, hlt => by
      obtain ⟨β', hP', hlo⟩ := hstep k β hP hgt
      rcases le_or_gt β' β_target with hle_t | hgt'
      · exact ⟨k + 1, by omega, β', hP', hle_t⟩
      · have hlt' : β' - β_target < ((n + 1 : ℕ) : ℝ) * c_lo := by
          have hcast : ((n + 1 + 1 : ℕ) : ℝ) * c_lo = ((n + 1 : ℕ) : ℝ) * c_lo + c_lo := by
            push_cast; ring
          linarith
        obtain ⟨m, hm_le, β_m, hPm, hle_t⟩ :=
          crossing_step_ind hstep n hP' hgt' hlt'
        exact ⟨m, by omega, β_m, hPm, hle_t⟩

/-- **`SX0`.** The first crossing from the top with no upper bound of the fall and no width of the
window: the floor of the exit record is the floor of its own tube. -/
theorem generalRangeExit_first_crossing_noUpperBound
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ M₀ : ℕ) [NeZero M₀]
    (hr₀ : 2 ≤ r₀)
    {B_Φ C_rect β_floor β_target β_bare c_lo : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect)
    (hfloor_nn : 0 ≤ β_floor)
    (hc_lo : 0 < c_lo) (hfl_t : β_floor ≤ β_target)
    (hhot : β_target < β_bare)
    (hstep_tube : ∀ (T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀),
      T.β_bare = β_bare →
      InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_bare C_rect T →
      β_target < T.β_eff →
      ∃ T' : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀,
        T'.β_bare = β_bare ∧
        T'.sharpnesses.length = T.sharpnesses.length + 1 ∧
        InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_bare C_rect T' ∧
        c_lo ≤ T.β_eff - T'.β_eff) :
    ∃ (m : ℕ) (T_m : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀),
      m ≤ Nat.floor ((β_bare - β_target) / c_lo) + 1 ∧
      T_m.β_bare = β_bare ∧
      T_m.sharpnesses.length = m ∧
      InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_target C_rect T_m := by
  have hβ_nn : 0 ≤ β_bare := by linarith
  have hfl_le_bare : β_floor ≤ β_bare := by linarith
  let P : ℕ → ℝ → Prop := fun k β ↦
    ∃ T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀,
      T.β_bare = β_bare ∧
      T.sharpnesses.length = k ∧
      T.β_eff = β ∧
      InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_bare C_rect T
  obtain ⟨T₀, _, hT₀_bare, hT₀_nil, hT₀_eff, _, hT₀_tube⟩ :=
    bareWilson_mem_generalRangeCoupledExitTube G F r₀ M₀ hr₀ hBΦ hC_rect hβ_nn hfl_le_bare le_rfl
  have hP0 : P 0 β_bare := ⟨T₀, hT₀_bare, by simp [hT₀_nil], hT₀_eff, hT₀_tube⟩
  have hP_step : ∀ (k : ℕ) (β : ℝ), P k β → β_target < β →
      ∃ β' : ℝ, P (k + 1) β' ∧ c_lo ≤ β - β' := by
    rintro k β ⟨T, hTb, hTlen, rfl, hTtube⟩ hgt
    obtain ⟨T', hT'b, hT'len, hT'tube, hlo⟩ := hstep_tube T hTb hTtube hgt
    exact ⟨T'.β_eff, ⟨T', hT'b, by rw [hT'len, hTlen], rfl, hT'tube⟩, hlo⟩
  let n : ℕ := Nat.floor ((β_bare - β_target) / c_lo)
  have hdiv_lt : (β_bare - β_target) / c_lo < ((n + 1 : ℕ) : ℝ) := by
    dsimp [n]
    exact_mod_cast Nat.lt_floor_add_one ((β_bare - β_target) / c_lo)
  have hlt : β_bare - β_target < ((n + 1 : ℕ) : ℝ) * c_lo :=
    (div_lt_iff₀ hc_lo).mp hdiv_lt
  obtain ⟨m, hm_le, β_m, ⟨T_m, hTmb, hTmlen, hTmeff, hTmtube⟩, hle_t⟩ :=
    crossing_step_ind hP_step n hP0 hhot hlt
  refine ⟨m, T_m, by simpa [n] using hm_le, hTmb, hTmlen, ?_⟩
  exact
    { hr₀ := hTmtube.hr₀
      hBΦ_nn := hTmtube.hBΦ_nn
      hβ_lo := hTmtube.hβ_lo
      hβ_hi := hTmeff ▸ hle_t
      hrect_bd := hTmtube.hrect_bd
      hΦ_bd := hTmtube.hΦ_bd
      hRw_h_bd := hTmtube.hRw_h_bd
      hRw_f_bd := hTmtube.hRw_f_bd
      hElf_h_l1 := hTmtube.hElf_h_l1
      hElf_f_l1 := hTmtube.hElf_f_l1 }

section Named

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {d : ℕ} (F : FaithfulGaugeCarrier G d)
  (r₀ : ℕ) (B_Φ C_rect β_floor β_target c_lo : ℝ) (M₀ : ℕ) [NeZero M₀]

/-- **`SX1`: S, the step, at the side `M₀`.** -/
def StepS : Prop :=
  ∀ {β_bare : ℝ}, β_target < β_bare →
    ∀ (T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀),
      T.β_bare = β_bare →
      InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_bare C_rect T →
      β_target < T.β_eff →
      ∃ T' : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀,
        T'.β_bare = β_bare ∧
        T'.sharpnesses.length = T.sharpnesses.length + 1 ∧
        InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_bare C_rect T' ∧
        c_lo ≤ T.β_eff - T'.β_eff

/-- **`SX1`: X, the exit, at the side `M₀`.** -/
def ExitX : Prop :=
  ∀ T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀,
    InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_target C_rect T →
    GradedBridgeReduction4D.theoryDefect G T.sideTheory M₀ ≤ 1 / 80

end Named

/-- **`SX2`.** The step and the exit at ONE side give a cold box at every bare coupling above
    the window, at a side `2 ^ m * M₀` with a bounded `m`, and (UNB). -/
theorem coldBox_and_unboundedCold_of_step_and_exit
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀)
    {B_Φ C_rect β_floor β_target c_lo : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect)
    (hfloor_nn : 0 ≤ β_floor)
    (hc_lo : 0 < c_lo) (hfl_t : β_floor ≤ β_target)
    (M₀ : ℕ) [NeZero M₀]
    (hS : StepS G F r₀ B_Φ C_rect β_floor β_target c_lo M₀)
    (hX : ExitX G F r₀ B_Φ C_rect β_floor β_target M₀) :
    (∀ {β_bare : ℝ}, β_target < β_bare →
      ∃ m : ℕ, m ≤ Nat.floor ((β_bare - β_target) / c_lo) + 1 ∧
        swapDefect4D G F.wilsonPlaq β_bare (2 ^ m * M₀) ≤ 1 / 80) ∧
    UnboundedCold (swapDefect4D G F.wilsonPlaq) := by
  have hevery : ∀ {β_bare : ℝ}, β_target < β_bare →
      ∃ m : ℕ, m ≤ Nat.floor ((β_bare - β_target) / c_lo) + 1 ∧
        swapDefect4D G F.wilsonPlaq β_bare (2 ^ m * M₀) ≤ 1 / 80 := by
    intro β_bare hhot
    obtain ⟨m, T_m, hm_le, hTm_bare, hTm_len, hTm_tube⟩ :=
      generalRangeExit_first_crossing_noUpperBound G F r₀ M₀ hr₀ hBΦ hC_rect
        hfloor_nn hc_lo hfl_t hhot (hS hhot)
    have htd_cold := hX T_m hTm_tube
    have : NeZero (2 ^ T_m.sharpnesses.length * M₀) :=
      ⟨Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)) (NeZero.ne M₀)⟩
    have htd_eq : GradedBridgeReduction4D.theoryDefect G T_m.sideTheory M₀ =
        swapDefect4D G F.wilsonPlaq β_bare (2 ^ m * M₀) := by
      rw [T_m.hpush,
        GradedBridgeReduction4D.theoryDefect_blockAlong G F.continuous_wilsonPlaq
          T_m.sharpnesses _ M₀,
        GradedBridgeReduction4D.theoryDefect_wilsonTheory G F.continuous_wilsonPlaq
          T_m.hβ_bare (2 ^ T_m.sharpnesses.length * M₀),
        hTm_bare, hTm_len]
    exact ⟨m, hm_le, htd_eq ▸ htd_cold⟩
  refine ⟨hevery, ?_⟩
  intro β_min
  have hhot : β_target < max β_min (β_target + 1) :=
    lt_of_lt_of_le (lt_add_one β_target) (le_max_right _ _)
  obtain ⟨m, _, hswap⟩ := hevery hhot
  exact ⟨max β_min (β_target + 1), le_max_left _ _, 2 ^ m * M₀,
    Nat.mul_pos (Nat.two_pow_pos m) (NeZero.pos M₀), hswap⟩

/-- **`SX3`.** The window Poincaré bound of the dressed cut-mid weights gives the exit X at every
    side from some side on. -/
theorem exists_minSide_exitX_of_window_poincare
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀)
    {B_Φ C_rect β_floor β_target γ₀ : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect)
    (hfloor_nn : 0 ≤ β_floor) (hfl_t : β_floor ≤ β_target)
    (hγ₀ : 0 < γ₀)
    (hwin_poinc : ∀ (M₀ : ℕ) [NeZero M₀], 8 * r₀ ≤ M₀ →
      ∀ {β_eff c_rect : ℝ}, β_floor ≤ β_eff → β_eff ≤ β_target → |c_rect| ≤ C_rect →
      ∀ {Φ : (PatchLinkIdx r₀ → G) → ℝ}, Continuous Φ → IsPatchGaugeInvariant Φ →
        (∀ p, |Φ p| ≤ B_Φ) →
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ {f : (Link4D (boxHalf4D M₀) → G) → ℝ} {Kf : ℝ},
            Measure.Obs f Kf → IsGaugeInvariantObs f →
            γ₀ * gibbsVar (probHaar G)
                (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F.wilsonPlaq
                  β_eff c_rect Φ τ u) f ≤
              heatBathDirichlet (probHaar G)
                (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F.wilsonPlaq
                  β_eff c_rect Φ τ u) f) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ {f : (Link4D (boxFull4D M₀) → G) → ℝ} {Kf : ℝ},
            Measure.Obs f Kf → IsGaugeInvariantObs f →
            γ₀ * gibbsVar (probHaar G)
                (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F.wilsonPlaq
                  β_eff c_rect Φ τ u) f ≤
              heatBathDirichlet (probHaar G)
                (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F.wilsonPlaq
                  β_eff c_rect Φ τ u) f)) :
    ∃ M_min : ℕ, 8 * r₀ ≤ M_min ∧ 3 * r₀ + 1 ≤ M_min ∧
      ∀ (M₀ : ℕ) [NeZero M₀], M_min ≤ M₀ →
        ExitX G F r₀ B_Φ C_rect β_floor β_target M₀ := by
  have htarget_nn : 0 ≤ β_target := by linarith
  obtain ⟨M_min, h8r_min, h3r_min, hscale_min⟩ :=
    exists_exitSide_for_generalRange_heatBath_gap d r₀ hr₀ hBΦ htarget_nn hC_rect hγ₀
  refine ⟨M_min, h8r_min, h3r_min, fun M₀ _ hM T hT ↦ ?_⟩
  have hβeff_abs : |T.β_eff| ≤ β_target :=
    abs_le.mpr ⟨by linarith [hT.hβ_lo], hT.hβ_hi⟩
  obtain ⟨hlen, hgap⟩ := hscale_min hM hβeff_abs hT.hrect_bd
  obtain ⟨hh, hf⟩ := hwin_poinc M₀ (h8r_min.trans hM) hT.hβ_lo hT.hβ_hi
    hT.hrect_bd T.hΦ_cont T.hΦ_gi hT.hΦ_bd
  exact generalRangeCoupledExit_cold_of_dressedCutMid_heatBath_gap
    G F r₀ M₀ T hT hγ₀.le hlen hgap hh hf

/-- **`SX4`.** The step at the large sides with the window Poincaré bound: a cold box of a side
    at least `N_min` at every bare coupling above the window, and (UNB). -/
theorem unboundedCold_of_step_and_window_poincare
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀)
    {B_Φ C_rect β_floor β_target c_lo γ₀ : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect)
    (hfloor_nn : 0 ≤ β_floor)
    (hc_lo : 0 < c_lo) (hfl_t : β_floor ≤ β_target)
    (hγ₀ : 0 < γ₀)
    (hS : ∀ (M₀ : ℕ) [NeZero M₀], 3 * r₀ + 1 ≤ M₀ →
      StepS G F r₀ B_Φ C_rect β_floor β_target c_lo M₀)
    (hwin_poinc : ∀ (M₀ : ℕ) [NeZero M₀], 8 * r₀ ≤ M₀ →
      ∀ {β_eff c_rect : ℝ}, β_floor ≤ β_eff → β_eff ≤ β_target → |c_rect| ≤ C_rect →
      ∀ {Φ : (PatchLinkIdx r₀ → G) → ℝ}, Continuous Φ → IsPatchGaugeInvariant Φ →
        (∀ p, |Φ p| ≤ B_Φ) →
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ {f : (Link4D (boxHalf4D M₀) → G) → ℝ} {Kf : ℝ},
            Measure.Obs f Kf → IsGaugeInvariantObs f →
            γ₀ * gibbsVar (probHaar G)
                (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F.wilsonPlaq
                  β_eff c_rect Φ τ u) f ≤
              heatBathDirichlet (probHaar G)
                (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F.wilsonPlaq
                  β_eff c_rect Φ τ u) f) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ {f : (Link4D (boxFull4D M₀) → G) → ℝ} {Kf : ℝ},
            Measure.Obs f Kf → IsGaugeInvariantObs f →
            γ₀ * gibbsVar (probHaar G)
                (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F.wilsonPlaq
                  β_eff c_rect Φ τ u) f ≤
              heatBathDirichlet (probHaar G)
                (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F.wilsonPlaq
                  β_eff c_rect Φ τ u) f)) :
    (∀ {β_bare : ℝ}, β_target < β_bare → ∀ N_min : ℕ,
      ∃ N : ℕ, N_min ≤ N ∧ 0 < N ∧
        swapDefect4D G F.wilsonPlaq β_bare N ≤ 1 / 80) ∧
    UnboundedCold (swapDefect4D G F.wilsonPlaq) := by
  obtain ⟨M_min, _, h3r_min, hX⟩ :=
    exists_minSide_exitX_of_window_poincare G F r₀ hr₀ hBΦ hC_rect hfloor_nn hfl_t hγ₀
      hwin_poinc
  have hevery : ∀ {β_bare : ℝ}, β_target < β_bare → ∀ N_min : ℕ,
      ∃ N : ℕ, N_min ≤ N ∧ 0 < N ∧
        swapDefect4D G F.wilsonPlaq β_bare N ≤ 1 / 80 := by
    intro β_bare hhot N_min
    have hM₀_pos : 0 < max M_min (N_min + 1) :=
      lt_of_lt_of_le (Nat.succ_pos N_min) (le_max_right _ _)
    have : NeZero (max M_min (N_min + 1)) := ⟨hM₀_pos.ne'⟩
    have hM_ge : M_min ≤ max M_min (N_min + 1) := le_max_left _ _
    obtain ⟨hcold, _⟩ := coldBox_and_unboundedCold_of_step_and_exit G F r₀ hr₀ hBΦ hC_rect
      hfloor_nn hc_lo hfl_t (max M_min (N_min + 1)) (hS _ (h3r_min.trans hM_ge)) (hX _ hM_ge)
    obtain ⟨m, _, hswap⟩ := hcold hhot
    have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 zero_lt_two
    have hN_ge : max M_min (N_min + 1) ≤ 2 ^ m * max M_min (N_min + 1) := by
      calc max M_min (N_min + 1) = 1 * max M_min (N_min + 1) := (one_mul _).symm
        _ ≤ 2 ^ m * max M_min (N_min + 1) := Nat.mul_le_mul_right _ h2m
    exact ⟨2 ^ m * max M_min (N_min + 1),
      (Nat.le_succ N_min).trans ((le_max_right M_min (N_min + 1)).trans hN_ge),
      lt_of_lt_of_le hM₀_pos hN_ge, hswap⟩
  refine ⟨hevery, ?_⟩
  intro β_min
  have hhot : β_target < max β_min (β_target + 1) :=
    lt_of_lt_of_le (lt_add_one β_target) (le_max_right _ _)
  obtain ⟨N, _, hN_pos, hswap⟩ := hevery hhot 1
  exact ⟨max β_min (β_target + 1), le_max_left _ _, N, hN_pos, hswap⟩

end Aperanton.StepAndExitUnboundedCold4D
