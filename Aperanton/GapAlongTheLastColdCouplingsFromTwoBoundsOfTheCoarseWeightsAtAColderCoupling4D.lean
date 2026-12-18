/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
import Aperanton.StepOfTheComparisonFromRelativeBoundsOfTheTwoCoarseWeightsAndTwoMeans4D

/-!
# The gap along the last cold couplings from two bounds of the coarse weights at a colder coupling

Namespace
`Aperanton.GapAlongTheLastColdCouplingsFromTwoBoundsOfTheCoarseWeightsAtAColderCoupling4D`.

For every compact connected simple Lie group, the mass gap of the time-slice datum along the
last cold couplings, the divergence of those couplings and cold boxes at unbounded couplings
follow from two inequalities between the coarse weights of one block step, each on one box,
asked at ANY colder coupling and with the constant loss `131 / 6300`.

* `farSide`, `le_farSide`: the sides of the walk, `32 M₀`, then `16 b 32` times the side before.
* `unboundedCold_of_step_below_far_cold_couplings`: for a gauge carrier, a side `M₀` cold on a
  base window `[β_floor, β_IR]`, a ratio `b ≥ 1` and a shift `Δ > 0`: if at every coupling
  `β_f ≥ β_IR` and every side `N ≥ 32 M₀` whose box is at most `1 / 700` at EVERY coupling of
  `[β_floor, β_f - Δ]` the box of side `b N` is at most `1 / 45` at `β_f`, then cold boxes
  exist at unbounded couplings. It is the ladder of windows with nested windows; the smaller
  box is taken thirty-two times a cold side, where it is at most `1 / 700` (`carrier_far`),
  and the larger one is cooled from `1 / 45` to `1 / 80` by a factor sixteen
  (`swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth`).
* `unboundedCold_of_coarse_step_below`: the same from the coarse step at any colder coupling:
  some `β_c` in `[β_floor, β_f - Δ]` with
  `swapDefect4D β_f (b N) ≤ swapDefect4D β_c N + 131 / 6300` (`131 / 6300 = 1 / 45 - 1 / 700`).
* `simple_unboundedCold_of_coarse_step_below`: for every compact connected simple Lie group the
  base window is proved (`simple_dobrushin_cold_window`, the side `13728`).
* `simple_gap_along_lastCold_and_tendsto_of_coarse_step_below`: the gap `(13 / 80) / (M a_UV)`
  along the last cold couplings and their divergence, from that coarse step.
* `simple_gap_along_lastCold_and_tendsto_of_relative_bounds`: the same, and cold boxes at
  unbounded couplings, from two bounds of the decorations of one block step from the boxes of
  side `2 N` at `β_f` to those of side `N` at a colder coupling `β_c`:
  `log D_half ≤ κ_h + ε_h E_h`, `κ_f - ε_f E_f ≤ log D_full`, with
  `2 κ_h - κ_f + 2 ε_h ⟨E_h⟩ + ε_f ⟨E_f⟩ ≤ 131 / 6300`.
-/

set_option autoImplicit false

namespace Aperanton.GapAlongTheLastColdCouplingsFromTwoBoundsOfTheCoarseWeightsAtAColderCoupling4D

open Filter MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.UnboundedCold Aperanton.SwapDefectEnlargement
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.StepOfTheComparisonFromRelativeBoundsOfTheTwoCoarseWeightsAndTwoMeans4D

noncomputable section

/-! ## Section 1. The walk below every colder coupling -/

/-- The sides of the walk: `32 M₀`, then sixteen times `b` times thirty-two times the side
    before. -/
def farSide (b M₀ : ℕ) : ℕ → ℕ
  | 0 => 32 * M₀
  | n + 1 => 16 * (b * (32 * farSide b M₀ n))

/-- Every side of the walk is at least `32 M₀`. -/
theorem le_farSide {b : ℕ} (hb : 1 ≤ b) (M₀ n : ℕ) : 32 * M₀ ≤ farSide b M₀ n := by
  induction n with
  | zero => exact le_of_eq (by simp only [farSide])
  | succ m ih =>
    simp only [farSide]
    exact ih.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 32)).trans
      ((Nat.le_mul_of_pos_left _ hb).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 16))))

section Carrier

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Cold boxes at unbounded couplings from the step below every colder coupling.** For a
    gauge carrier: from a side `M₀ > 0` cold on a base window `[β_floor, β_IR]`, one ratio
    `b ≥ 1` and one shift `Δ > 0`: if at every coupling `β_f ≥ β_IR` and every side
    `N ≥ 32 M₀` whose box is at most `1 / 700` at every coupling of `[β_floor, β_f - Δ]` the
    box of side `b N` is at most `1 / 45` at `β_f`, then cold boxes exist at unbounded
    couplings. -/
theorem unboundedCold_of_step_below_far_cold_couplings {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d)
    {M₀ b : ℕ} {β_floor β_IR Δ : ℝ} (hM₀ : 0 < M₀) (hb : 1 ≤ b) (hΔ : 0 < Δ)
    (hbase : ∀ γ : ℝ, β_floor ≤ γ → γ ≤ β_IR →
      swapDefect4D G C.wilsonPlaq γ M₀ ≤ 1 / 80)
    (hstep : ∀ (β_f : ℝ) (N : ℕ), 32 * M₀ ≤ N → β_IR ≤ β_f →
      (∀ γ : ℝ, β_floor ≤ γ → γ ≤ β_f - Δ →
        swapDefect4D G C.wilsonPlaq γ N ≤ 1 / 700) →
      swapDefect4D G C.wilsonPlaq β_f (b * N) ≤ 1 / 45) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) := by
  have hbase_far : ∀ {γ : ℝ}, β_floor ≤ γ → γ ≤ β_IR → ∀ (N : ℕ), 32 * M₀ ≤ N →
      swapDefect4D G C.wilsonPlaq γ N ≤ 1 / 700 := fun hlo hhi N hN ↦
    (carrier_far C _ hM₀ (hbase _ hlo hhi) hN).2
  have h32_pos : 0 < 32 * M₀ := Nat.mul_pos (by decide) hM₀
  have hind : ∀ (n : ℕ) {β : ℝ}, β_floor ≤ β → β ≤ β_IR + (n : ℝ) * Δ →
      swapDefect4D G C.wilsonPlaq β (farSide b M₀ n) ≤ 1 / 80 := by
    intro n
    induction n with
    | zero =>
      intro β hlo hhi
      simp only [Nat.cast_zero, zero_mul, add_zero] at hhi
      have h700 := hbase_far hlo hhi (32 * M₀) le_rfl
      simp only [farSide]
      linarith
    | succ m ih =>
      intro β hlo hhi
      by_cases hIR : β ≤ β_IR
      · have h700 := hbase_far hlo hIR (farSide b M₀ (m + 1)) (le_farSide hb M₀ (m + 1))
        linarith
      · have hside_pos : 0 < farSide b M₀ m := lt_of_lt_of_le h32_pos (le_farSide hb M₀ m)
        have hN'_ge : 32 * M₀ ≤ 32 * farSide b M₀ m :=
          (le_farSide hb M₀ m).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 32))
        have hIR_le : β_IR ≤ β := (not_le.mp hIR).le
        have h45 : swapDefect4D G C.wilsonPlaq β (b * (32 * farSide b M₀ m)) ≤ 1 / 45 := by
          refine hstep β (32 * farSide b M₀ m) hN'_ge hIR_le fun γ hγ1 hγ2 ↦ ?_
          have hc : swapDefect4D G C.wilsonPlaq γ (farSide b M₀ m) ≤ 1 / 80 := by
            refine ih hγ1 ?_
            push_cast at hhi
            linarith
          exact (carrier_far C γ hside_pos hc le_rfl).2
        have hplaq : C.wilsonPlaq = charPlaq G C.rep := rfl
        rw [hplaq] at h45
        have h16 := swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth G C.rep β
          (b * (32 * farSide b M₀ m)) h45
        simp only [farSide]
        rwa [← hplaq] at h16
  intro B
  obtain ⟨n, hn⟩ := exists_nat_ge (max 0 ((max B β_floor - β_IR) / Δ))
  have hdiv : (max B β_floor - β_IR) / Δ ≤ (n : ℝ) := (le_max_right _ _).trans hn
  have hβ_le : max B β_floor ≤ β_IR + (n : ℝ) * Δ := by
    have hm := (div_le_iff₀ hΔ).mp hdiv
    linarith
  exact ⟨max B β_floor, le_max_left B β_floor, farSide b M₀ n,
    lt_of_lt_of_le h32_pos (le_farSide hb M₀ n), hind n (le_max_right B β_floor) hβ_le⟩

/-- **Cold boxes at unbounded couplings from the coarse step at any colder coupling.** For a
    gauge carrier, a side `M₀ > 0` cold on `[β_floor, β_IR]`, `b ≥ 1` and `Δ > 0`: if every
    coupling `β_f ≥ β_IR` and every side `N ≥ 32 M₀` admit a coupling `β_c` of
    `[β_floor, β_f - Δ]` with
    `swapDefect4D β_f (b N) ≤ swapDefect4D β_c N + 131 / 6300`, then cold boxes exist at
    unbounded couplings. The loss is `1 / 45 - 1 / 700`. -/
theorem unboundedCold_of_coarse_step_below {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d)
    {M₀ b : ℕ} {β_floor β_IR Δ : ℝ} (hM₀ : 0 < M₀) (hb : 1 ≤ b) (hΔ : 0 < Δ)
    (hbase : ∀ γ : ℝ, β_floor ≤ γ → γ ≤ β_IR →
      swapDefect4D G C.wilsonPlaq γ M₀ ≤ 1 / 80)
    (hstep : ∀ (β_f : ℝ) (N : ℕ), 32 * M₀ ≤ N → β_IR ≤ β_f →
      ∃ β_c : ℝ, β_floor ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        swapDefect4D G C.wilsonPlaq β_f (b * N) ≤
          swapDefect4D G C.wilsonPlaq β_c N + 131 / 6300) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) := by
  refine unboundedCold_of_step_below_far_cold_couplings C hM₀ hb hΔ hbase ?_
  intro β_f N hN hβ hwin
  obtain ⟨β_c, h1, h2, h3⟩ := hstep β_f N hN hβ
  have h4 := hwin β_c h1 h2
  linarith

/-! ## Section 2. Every compact connected simple Lie group -/

/-- **Cold boxes at unbounded couplings of every compact connected simple Lie group from the
    coarse step at any colder coupling.** With `d` the dimension of the carrier and the proved
    cold window `[0, dobrushinColdCeiling d]` at the side `13728`: if for one ratio `b ≥ 1` and
    one shift `Δ > 0` every coupling `β_f ≥ dobrushinColdCeiling d` and every side
    `N ≥ 32 · 13728` admit a coupling `β_c` of `[0, β_f - Δ]` with
    `swapDefect4D β_f (b N) ≤ swapDefect4D β_c N + 131 / 6300`, then cold boxes exist at
    unbounded couplings. -/
theorem simple_unboundedCold_of_coarse_step_below
    (L : IsCompactConnectedSimpleLieGroup G) {b : ℕ} (hb : 1 ≤ b) {Δ : ℝ} (hΔ : 0 < Δ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ), 32 * 13728 ≤ N → dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        swapDefect4D G L.carrier.wilsonPlaq β_f (b * N) ≤
          swapDefect4D G L.carrier.wilsonPlaq β_c N + 131 / 6300) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  unboundedCold_of_coarse_step_below L.carrier (M₀ := 13728) (β_floor := 0)
    (β_IR := dobrushinColdCeiling L.repDim) (by norm_num) hb hΔ
    (fun γ hγ hγ' ↦ ((simple_dobrushin_cold_window G L).2.1 hγ hγ').2 le_rfl) hstep

/-- **The gap along the last cold couplings and their divergence from the coarse step at any
    colder coupling.** For every compact connected simple Lie group, every base side `M > 0`
    and every spacing `a_UV > 0`: from the coarse step of
    `simple_unboundedCold_of_coarse_step_below`, the Osterwalder–Schrader datum of the
    time-slice fields along the last cold couplings of the base has the mass gap
    `(13 / 80) / (M a_UV)`, and those couplings tend to infinity. -/
theorem simple_gap_along_lastCold_and_tendsto_of_coarse_step_below
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {b : ℕ} (hb : 1 ≤ b) {Δ : ℝ} (hΔ : 0 < Δ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ), 32 * 13728 ≤ N → dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        swapDefect4D G L.carrier.wilsonPlaq β_f (b * N) ≤
          swapDefect4D G L.carrier.wilsonPlaq β_c N + 131 / 6300) :
    Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop :=
  ⟨general_slice_gap_along_lastCold L M ha,
    (unboundedCold_iff_tendsto_lastColdScheduleOf G L (NeZero.pos M)).mp
      (simple_unboundedCold_of_coarse_step_below L hb hΔ hstep)⟩

end Carrier

/-! ## Section 3. From two bounds of the coarse weights of one block step -/

section RelativeBounds

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The gap along the last cold couplings, their divergence and cold boxes at unbounded
    couplings from two bounds of the coarse weights of one block step.** Let `(G, L)` be a
    compact connected simple Lie group, `s` its plaquette function, `M > 0` a base side,
    `a_UV > 0` a spacing and `Δ > 0` a shift. Suppose that for every coupling
    `β_f ≥ dobrushinColdCeiling d` and every side `N ≥ 32 · 13728` there are a colder coupling
    `β_c` of `[0, β_f - Δ]`, continuous block kernels `K_h ≥ 0`, `K_f` of unit integral from
    the two boxes of the side `2 N` to those of the side `N`, with positive decorations
    `D_h = decoration G K_h s β_f β_c`, `D_f = decoration G K_f s β_f β_c`, and continuous
    energies `E_h`, `E_f` with

    `log D_h ≤ κ_h + ε_h E_h`,   `κ_f - ε_f E_f ≤ log D_f`

    at every configuration, and

    `2 κ_h - κ_f + 2 ε_h ⟨E_h⟩ + ε_f ⟨E_f⟩ ≤ 131 / 6300`,

    the first mean taken with the coarse weight of the half box at `β_f`, the second with
    Wilson's weight of the full box at `β_c`. Then cold boxes exist at unbounded couplings,
    the datum of the time-slice fields along the last cold couplings of the base has the mass
    gap `(13 / 80) / (M a_UV)`, and the last cold couplings tend to infinity. -/
theorem simple_gap_along_lastCold_and_tendsto_of_relative_bounds
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {Δ : ℝ} (hΔ : 0 < Δ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ) [NeZero N], 32 * 13728 ≤ N →
      dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        ∃ (Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ)
          (Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ)
          (Eh : (Link4D (boxHalf4D N) → G) → ℝ) (Ef : (Link4D (boxFull4D N) → G) → ℝ)
          (κh κf εh εf : ℝ),
          Continuous (Function.uncurry Kh) ∧
          (∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1) ∧
          (∀ U V, 0 ≤ Kh U V) ∧
          Continuous (Function.uncurry Kf) ∧
          (∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1) ∧
          (∀ V, 0 < decoration G Kh L.carrier.wilsonPlaq β_f β_c V) ∧
          (∀ V, 0 < decoration G Kf L.carrier.wilsonPlaq β_f β_c V) ∧
          Continuous Eh ∧ Continuous Ef ∧
          (∀ V, Real.log (decoration G Kh L.carrier.wilsonPlaq β_f β_c V) ≤
            κh + εh * Eh V) ∧
          (∀ V, κf - εf * Ef V ≤
            Real.log (decoration G Kf L.carrier.wilsonPlaq β_f β_c V)) ∧
          2 * κh - κf +
              2 * (εh * ((∫ V, coarseBoltzmann4D G Kh L.carrier.wilsonPlaq β_f V * Eh V
                ∂(linkHaar4D G (boxHalf4D N))) /
                  wilsonPartition4D G L.carrier.wilsonPlaq β_f (boxHalf4D (2 * N)))) +
              εf * ((∫ V, wilsonBoltzmann4D L.carrier.wilsonPlaq β_c V * Ef V
                ∂(linkHaar4D G (boxFull4D N))) /
                  wilsonPartition4D G L.carrier.wilsonPlaq β_c (boxFull4D N)) ≤
            131 / 6300) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  have hcoarse : ∀ (β_f : ℝ) (N : ℕ), 32 * 13728 ≤ N →
      dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        swapDefect4D G L.carrier.wilsonPlaq β_f (2 * N) ≤
          swapDefect4D G L.carrier.wilsonPlaq β_c N + 131 / 6300 := by
    intro β_f N hN hβ
    have : NeZero N := ⟨by omega⟩
    obtain ⟨β_c, h1, h2, Kh, Kf, Eh, Ef, κh, κf, εh, εf, hKh, hKhn, hKh0, hKf, hKfn, hposh,
      hposf, hEh, hEf, hup, hlo, hloss⟩ := hstep β_f N hN hβ
    refine ⟨β_c, h1, h2, ?_⟩
    have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
    have hs : Continuous L.carrier.wilsonPlaq := by
      rw [hplaq]
      exact continuous_charPlaq G L.carrier.rep
    have hy' : 0 ≤ β_f := by linarith
    have h := comparison_step_le_of_relative_bounds_of_decoration hs h1 hy' N hKh hKhn hKh0
      hKf hKfn hposh hposf hEh hEf hup hlo
    linarith
  have hunb := simple_unboundedCold_of_coarse_step_below L (b := 2) (by norm_num) hΔ hcoarse
  exact ⟨hunb, general_slice_gap_along_lastCold L M ha,
    (unboundedCold_iff_tendsto_lastColdScheduleOf G L (NeZero.pos M)).mp hunb⟩

end RelativeBounds

end

end Aperanton.GapAlongTheLastColdCouplingsFromTwoBoundsOfTheCoarseWeightsAtAColderCoupling4D
