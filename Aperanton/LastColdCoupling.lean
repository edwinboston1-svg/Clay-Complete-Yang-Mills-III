/-
  Aperanton/LastColdCoupling.lean -- THE LAST COLD COUPLING OF WILSON'S SU(2) THEORY AT A BOX SIDE.

  For a side `N > 0` write `A(β, N)` for the 4D swap defect of the fundamental Wilson action.  The
  set of couplings at which the box is cold, `{β | A(β, N) ≤ 1/80}`, is closed (continuity),
  contains `0`, and is bounded above (the hot witness in its quantitative form,
  `SU2HotWitness.exp_swapDefect_ge`).  Its largest element is `lastCold N`.

  What is proved, with no hypothesis.
   1. `lastCold_bar`: `A(lastCold N, N) = 1/80` exactly.
   2. `lastCold_pos`, `hot_above_lastCold`: it is positive, and every larger coupling is hot.
   3. `lastCold_le_thirteen`: `lastCold N ≤ lastCold (13 N)`, by lane A3's law that a cold box
      stays cold at thirteen times the side at the same coupling
      (`SwapDefectEnlargement.su2_thirteen`).
   4. `su2_monotone_bar_hitting_sequence`: for every base side `M` the sequence
      `lastCold (13^m M)` is positive, nondecreasing, and bar-hitting.  This is an orbit of the
      crown weld in everything but its rate.
   5. `su2_coldWithARate_iff_lastCold_linear`: a term of `ColdWithARate` of base side `M` exists
      iff that one sequence grows at least linearly in `m`.

  What this says about the cold field of the bridge.  Existence of bar-hitting couplings, their
  exactness and their monotonicity along the rungs are theorems.  The field's whole content is the
  rate: a lower bound `β_lo + m δ`, `δ > 0`, on the last cold coupling of the side `13^m M`, that
  is, a lower bound of order `log N` on the last cold coupling of the side `N`.  Lane A3's law at
  one coupling gives the monotonicity and no rate.  A step in the coupling that is free of the
  side is not proved here.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.SU2HotWitness
import Aperanton.SwapDefectEnlargement

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace Aperanton.LastColdCoupling

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D

local notation "Asu2" =>
  swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq

lemma continuous_Asu2 (N : ℕ) : Continuous fun β : ℝ ↦ Asu2 β N :=
  Aperanton.Ekpyrosis.continuous_swapDefect4D SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq N

/-- The couplings at which the box of side `N` is cold. -/
def coldAt (N : ℕ) : Set ℝ := {β : ℝ | Asu2 β N ≤ 1 / 80}

lemma isClosed_coldAt (N : ℕ) : IsClosed (coldAt N) :=
  isClosed_le (continuous_Asu2 N) continuous_const

lemma zero_mem_coldAt (N : ℕ) : (0 : ℝ) ∈ coldAt N := by
  change Asu2 0 N ≤ 1 / 80
  rw [swapDefect4D_beta_zero]
  norm_num

/-- Past a threshold every coupling is hot at the side `N`. -/
lemma exists_hot_threshold {N : ℕ} (hN : 0 < N) :
    ∃ b : ℝ, ∀ β : ℝ, b < β → 1 / 80 < Asu2 β N := by
  obtain ⟨c, hc, hb⟩ := Aperanton.SU2HotWitness.exp_swapDefect_ge hN
  refine ⟨max 1 ((Real.exp (1 / 80) / c) ^ 2), fun β hβ ↦ ?_⟩
  have h1 : 1 ≤ β := le_trans (le_max_left _ _) hβ.le
  have ht : (Real.exp (1 / 80) / c) ^ 2 < β := lt_of_le_of_lt (le_max_right _ _) hβ
  have hs : Real.exp (1 / 80) / c < Real.sqrt β := (Real.lt_sqrt (by positivity)).mpr ht
  have hlt : Real.exp (1 / 80) < c * Real.sqrt β := by
    rwa [div_lt_iff₀' hc] at hs
  have hexp : Real.exp (1 / 80) < Real.exp (Asu2 β N) := lt_of_lt_of_le hlt (hb β h1)
  exact Real.exp_lt_exp.mp hexp

lemma bddAbove_coldAt {N : ℕ} (hN : 0 < N) : BddAbove (coldAt N) := by
  obtain ⟨b, hb⟩ := exists_hot_threshold hN
  refine ⟨b, fun β hβ ↦ ?_⟩
  by_contra hlt
  have h := hb β (not_le.mp hlt)
  exact absurd hβ (not_le.mpr h)

/-- The last cold coupling at the side `N`. -/
noncomputable def lastCold (N : ℕ) : ℝ := sSup (coldAt N)

lemma lastCold_mem {N : ℕ} (hN : 0 < N) : lastCold N ∈ coldAt N :=
  (isClosed_coldAt N).csSup_mem ⟨0, zero_mem_coldAt N⟩ (bddAbove_coldAt hN)

lemma le_lastCold {N : ℕ} (hN : 0 < N) {β : ℝ} (h : Asu2 β N ≤ 1 / 80) : β ≤ lastCold N :=
  le_csSup (bddAbove_coldAt hN) h

/-- Every coupling above the last cold one is hot. -/
theorem hot_above_lastCold {N : ℕ} (hN : 0 < N) {β : ℝ} (h : lastCold N < β) :
    1 / 80 < Asu2 β N := by
  by_contra hle
  exact absurd (le_lastCold hN (not_lt.mp hle)) (not_le.mpr h)

/-- At the last cold coupling the defect is exactly the bar. -/
theorem lastCold_bar {N : ℕ} (hN : 0 < N) : Asu2 (lastCold N) N = 1 / 80 := by
  refine le_antisymm (lastCold_mem hN) ?_
  by_contra hlt
  have hlt' : Asu2 (lastCold N) N < 1 / 80 := not_le.mp hlt
  have hopen : IsOpen {β : ℝ | Asu2 β N < 1 / 80} :=
    isOpen_lt (continuous_Asu2 N) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (lastCold N) hlt'
  have hin : lastCold N + ε / 2 ∈ Metric.ball (lastCold N) ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    have : lastCold N + ε / 2 - lastCold N = ε / 2 := by ring
    rw [this, abs_of_pos (by positivity)]
    linarith
  have hcold : Asu2 (lastCold N + ε / 2) N < 1 / 80 := hball hin
  have hhot := hot_above_lastCold hN (β := lastCold N + ε / 2) (by linarith)
  linarith

/-- The last cold coupling is positive. -/
theorem lastCold_pos {N : ℕ} (hN : 0 < N) : 0 < lastCold N := by
  have h0 : Asu2 0 N < 1 / 80 := by
    rw [swapDefect4D_beta_zero]
    norm_num
  have hopen : IsOpen {β : ℝ | Asu2 β N < 1 / 80} :=
    isOpen_lt (continuous_Asu2 N) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  have hin : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  have hcold : Asu2 (ε / 2) N < 1 / 80 := hball hin
  have := le_lastCold hN hcold.le
  linarith

/-- Lane A3's law at one coupling: the last cold coupling does not decrease from `N` to `13 N`. -/
theorem lastCold_le_thirteen {N : ℕ} (hN : 0 < N) : lastCold N ≤ lastCold (13 * N) := by
  have h13 : 0 < 13 * N := Nat.mul_pos (by norm_num) hN
  refine csSup_le_csSup (bddAbove_coldAt h13) ⟨0, zero_mem_coldAt N⟩ fun β hβ ↦ ?_
  have hβ' : Asu2 β N ≤ 1 / 80 := hβ
  have h := Aperanton.SwapDefectEnlargement.su2_thirteen β N hβ'
  exact le_trans h hβ'

lemma rungN_succ' (M m : ℕ) : rungN M (m + 1) = 13 * rungN M m := by
  unfold rungN
  ring

/-- Along the rungs the last cold coupling is nondecreasing. -/
theorem lastCold_rung_monotone {M : ℕ} (hM : 0 < M) :
    Monotone fun m : ℕ ↦ lastCold (rungN M m) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  change lastCold (rungN M m) ≤ lastCold (rungN M (m + 1))
  rw [rungN_succ']
  exact lastCold_le_thirteen (rungN_pos hM m)

/-- **An orbit without the rate, with no hypothesis.**  For every base side the last cold
    couplings of the rungs form a positive nondecreasing sequence at which the defect is exactly
    `1/80`, and above which every coupling is hot. -/
theorem su2_monotone_bar_hitting_sequence {M : ℕ} (hM : 0 < M) :
    ∃ β : ℕ → ℝ, Monotone β ∧ (∀ m : ℕ, 0 < β m) ∧
      (∀ m : ℕ, Asu2 (β m) (rungN M m) = 1 / 80) ∧
      (∀ (m : ℕ) (b : ℝ), β m < b → 1 / 80 < Asu2 b (rungN M m)) :=
  ⟨fun m ↦ lastCold (rungN M m), lastCold_rung_monotone hM,
    fun m ↦ lastCold_pos (rungN_pos hM m),
    fun m ↦ lastCold_bar (rungN_pos hM m),
    fun m b hb ↦ hot_above_lastCold (rungN_pos hM m) hb⟩

/-- **THE COLD INPUT IS THE RATE OF ONE SEQUENCE.**  On SU(2) a cold schedule with a rate of base
    side `M` exists iff the last cold couplings of the rungs grow at least linearly. -/
theorem su2_coldWithARate_iff_lastCold_linear {M : ℕ} (hM : 0 < M) :
    (∃ c : ColdWithARate Asu2, c.M = M) ↔
      ∃ (β_lo δ : ℝ), 0 < δ ∧ ∀ m : ℕ, β_lo + (m : ℝ) * δ ≤ lastCold (rungN M m) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c.β_lo, c.δ, c.hδ, fun m ↦ ?_⟩
    have hcold := c.hcold m
    rw [hc] at hcold
    exact le_trans (c.hβ_lin m) (le_lastCold (rungN_pos hM m) hcold)
  · rintro ⟨β_lo, δ, hδ, h⟩
    exact ⟨{
      M := M
      hM := hM
      β_lo := β_lo
      δ := δ
      hδ := hδ
      β_cold := fun m ↦ lastCold (rungN M m)
      hβ_lin := h
      hcold := fun m ↦ lastCold_mem (rungN_pos hM m) }, rfl⟩

end Aperanton.LastColdCoupling

#print axioms Aperanton.LastColdCoupling.lastCold_bar
#print axioms Aperanton.LastColdCoupling.lastCold_pos
#print axioms Aperanton.LastColdCoupling.hot_above_lastCold
#print axioms Aperanton.LastColdCoupling.lastCold_le_thirteen
#print axioms Aperanton.LastColdCoupling.su2_monotone_bar_hitting_sequence
#print axioms Aperanton.LastColdCoupling.su2_coldWithARate_iff_lastCold_linear
