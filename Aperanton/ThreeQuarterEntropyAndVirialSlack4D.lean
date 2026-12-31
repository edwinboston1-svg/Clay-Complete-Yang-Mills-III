/-
  Aperanton/ThreeQuarterEntropyAndVirialSlack4D.lean -- GATE 0 (`File 1.7`, core algebra and an
    obstruction): the level-entropy bound at the fraction `α = 3 / 4` of the time extent (beside
    `HE7`'s `α = 1 / 2`), `KE2`'s one-sided gap-closing bound with an additive slack `+ δ / L`,
    a dyadic cold advance over a finite interval of couplings on any
    `CompactNonAbelianGaugeCarrier` (CONDITIONAL on a slope bound), and the arithmetic of a
    power-law slope against a linear one.

  Serves:
    `DOCS/III-CLAY-PHASE0-GATE0-AND-CLASSICAL-SP-SPIN-GROUPS-4D-PREREGISTRATION.md`
    (Section 2.3, rows `TQ1`–`TQ5`, staked before code at `9851295201`).

  What is proved (`TQ1`–`TQ5`):
    - `TQ1` (`entropy_le_rpow_finset`, `entropy_le_threeQuarter_finset`,
      `entropy_threeQuarter_singleton_eq`):
      for any `α ∈ (0, 1)` and weights `0 ≤ w_i` on a finset `t` (zero weights allowed),
      `∑_{i ∈ t} w_i log(1 / w_i) ≤ (1 / (1 - α)) S log((∑_{i ∈ t} w_i^α) / S)`.  At `α = 3 / 4`
      the multiplier is `4`, with equality on any singleton finset.
    - `TQ2` (`threeQuarter_entropy_le_sublevel`, `gram_entropy_threeQuarter_eventually_le`):
      on `{2 log(1 + S) - log(1 + Q) ≤ 1 / 70}` with `∑ w_i^{3/4} ≤ H`,
      `2 W ≤ (560 / 69) A (log(1 / A) + log(1 + H) + log 2)`.  Applied to the periodic box of
      side `4 * m` under `swapDefect4D G (charPlaq G R) β (4 * m) ≤ 1 / 75`: `2 W_{4m}` is
      bounded, eventually in the truncation `K`, through the slab defect of temporal extent
      `3 * m`, `exactAxis0Defect G R β (3 * m) (slice4 (2 * m))`.  The diagnostic `x9` of the
      page reads numbers about that slab defect; they are readings of a Monte Carlo sweep, on
      the page with their errors, and no statement below uses one.
    - `TQ3` (`hasDerivAt_defect_le_entropy_plus_slack_of_oneSided`,
      `mul_log_inv_le_of_le_seventy_five`):
      `KillingCurvatureAndHalfTimeEntropy4D.hasDerivAt_defect_le_entropy_of_oneSided` (`KE2`)
      with a nonnegative additive slack `+ δ / L` (`0 ≤ δ`): `A'(β) ≤ 2 c₁ W + 2 c₁ δ S` under
      `S ≤ 1`, the modes whose gap opens still contributing `≤ 0`; and
      `A log(1 / A) ≤ log 75 / 75` on `[0, 1 / 75]`.
    - `TQ4` (`finite_interval_dyadic_cold_advance`, CONDITIONAL):
      binds `swapDefect4D` on any `CompactNonAbelianGaugeCarrier G d` (no irreducibility, no
      `lastColdOf`): if `swapDefect4D G C.wilsonPlaq β₀ M₀ ≤ 1 / 80` (`0 < β₀ ≤ β_mid`) and
      the slope on `[β₀, β_mid] ∩ {swapDefect4D ≤ 1 / 75}` at the side `2 ^ k * M₀` is at most
      `c (k + 1)` (`0 < c`; this is the hypothesis `hslope`, proved nowhere), there is `k : ℕ`
      with `swapDefect4D G C.wilsonPlaq β_mid (2 ^ k * M₀) ≤ 1 / 80`.
    - `TQ5` (`powerLaw_transition_violates_linear_sublevel_slope`):
      arithmetic: for `c₀ > 0` and `η > 0` no constant `C` has `c₀ ((2^k)^η) ≤ C (k + 1)` for
      every `k`.  No lattice object occurs in it.

  Scope (law 51; `W = 0` on the classical inequalities):
    the slope bound `hslope` of `TQ4` is a hypothesis.  That the three-quarter slab bound and the
    one-sided gap-closing bound hold uniformly on an interval of couplings in four dimensions is
    NOT proved here.  `(UNB)` (`UnboundedCold`), `hoffB`, `hv_floor`, `hrot`, `hUrsell4_lb` and
    the four-dimensional continuum Yang–Mills mass gap are NOT proved.
    No proof hole, no custom postulate, no kernel-bypass evaluator.
-/
import Aperanton.HalfTimeEntropyAllCouplings4D
import Aperanton.KillingCurvatureAndHalfTimeEntropy4D
import Aperanton.SwapDefectSublevelSlopeAll4D

set_option linter.style.header false
set_option autoImplicit false

namespace Aperanton.ThreeQuarterEntropyAndVirialSlack4D

open Filter Set Topology Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.HalfTimeEntropyAllCouplings4D
open Aperanton.KillingCurvatureAndHalfTimeEntropy4D
open Aperanton.Klitys Aperanton.ContinuumRungBridge4D

noncomputable section

/-! ## Section 1 (`TQ1`): Fractional-Time `α ∈ (0, 1)` & `α = 3 / 4` Jensen Bounds on Finsets -/

/-- **TQ1a (`entropy_le_rpow_finset`):**
    For any `α ∈ (0, 1)` and nonnegative weights `0 ≤ w i` on a finset `t` (zero weights allowed),
    `∑_{i ∈ t} w_i log(1 / w_i) ≤ (1 / (1 - α)) * S * log((∑_{i ∈ t} w_i^α) / S)`. -/
theorem entropy_le_rpow_finset {ι : Type*} (t : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ t, 0 ≤ w i) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∑ i ∈ t, w i * Real.log (1 / w i) ≤
      (1 / (1 - α)) * (∑ i ∈ t, w i) *
        Real.log ((∑ i ∈ t, w i ^ α) / ∑ i ∈ t, w i) := by
  classical
  have hpos : ∀ i ∈ t, w i ≠ 0 → 0 < w i := fun i hi hne ↦
    lt_of_le_of_ne (hw i hi) (Ne.symm hne)
  have h1 : ∑ i ∈ t with 0 < w i, w i * Real.log (1 / w i) =
      ∑ i ∈ t, w i * Real.log (1 / w i) :=
    Finset.sum_filter_of_ne fun i hi hne ↦ hpos i hi (left_ne_zero_of_mul hne)
  have h2 : ∑ i ∈ t with 0 < w i, w i = ∑ i ∈ t, w i :=
    Finset.sum_filter_of_ne fun i hi hne ↦ hpos i hi hne
  have h3 : ∑ i ∈ t with 0 < w i, w i ^ α = ∑ i ∈ t, w i ^ α :=
    Finset.sum_filter_of_ne fun i hi hne ↦
      hpos i hi fun h0 ↦ hne (by rw [h0, Real.zero_rpow hα0.ne'])
  rw [← h1, ← h2, ← h3]
  set tp := t.filter (fun i ↦ 0 < w i)
  rcases tp.eq_empty_or_nonempty with he | hne
  · rw [he]
    simp
  · set S := ∑ i ∈ tp, w i
    set H := ∑ i ∈ tp, w i ^ α
    have hS : 0 < S := Finset.sum_pos (fun i hi ↦ (Finset.mem_filter.mp hi).2) hne
    have hH : 0 < H := Finset.sum_pos
      (fun i hi ↦ Real.rpow_pos_of_pos (Finset.mem_filter.mp hi).2 α) hne
    have h1a : 0 < 1 - α := sub_pos.mpr hα1
    have hterm : ∀ i ∈ tp,
        (1 - α) * (w i * Real.log (1 / w i)) ≤
          w i ^ α * (S / H) - w i + w i * Real.log (H / S) := by
      intro i hi
      have hwi : 0 < w i := (Finset.mem_filter.mp hi).2
      have hwa1 : 0 < w i ^ (α - 1) := Real.rpow_pos_of_pos hwi (α - 1)
      have hq : 0 < w i ^ (α - 1) * S / H := div_pos (mul_pos hwa1 hS) hH
      have hHS : 0 < H / S := div_pos hH hS
      have hmul_id : w i ^ (α - 1) * S / H * (H / S) = w i ^ (α - 1) := by
        field_simp [hS.ne', hH.ne']
      have hlog_id : (1 - α) * Real.log (1 / w i) =
          Real.log (w i ^ (α - 1) * S / H) + Real.log (H / S) := by
        rw [← Real.log_mul hq.ne' hHS.ne', hmul_id, Real.log_rpow hwi, one_div, Real.log_inv]
        ring
      have hub := Real.log_le_sub_one_of_pos hq
      have hpow_add : w i * w i ^ (α - 1) = w i ^ α := by
        calc w i * w i ^ (α - 1)
            = w i ^ (1 : ℝ) * w i ^ (α - 1) := by rw [Real.rpow_one]
          _ = w i ^ (1 + (α - 1)) := (Real.rpow_add hwi 1 (α - 1)).symm
          _ = w i ^ α := by congr 1; ring
      have hstep : w i * ((1 - α) * Real.log (1 / w i)) ≤
          w i * ((w i ^ (α - 1) * S / H - 1) + Real.log (H / S)) := by
        rw [hlog_id]
        exact mul_le_mul_of_nonneg_left (by linarith) hwi.le
      have hrhs : w i * ((w i ^ (α - 1) * S / H - 1) + Real.log (H / S)) =
          w i ^ α * (S / H) - w i + w i * Real.log (H / S) := by
        calc w i * ((w i ^ (α - 1) * S / H - 1) + Real.log (H / S))
            = (w i * w i ^ (α - 1)) * (S / H) - w i + w i * Real.log (H / S) := by ring
          _ = w i ^ α * (S / H) - w i + w i * Real.log (H / S) := by rw [hpow_add]
      linarith
    have hsum_le : (1 - α) * ∑ i ∈ tp, w i * Real.log (1 / w i) ≤ S * Real.log (H / S) := by
      rw [Finset.mul_sum]
      calc ∑ i ∈ tp, (1 - α) * (w i * Real.log (1 / w i))
          ≤ ∑ i ∈ tp, (w i ^ α * (S / H) - w i + w i * Real.log (H / S)) :=
            Finset.sum_le_sum hterm
        _ = (∑ i ∈ tp, w i ^ α) * (S / H) - (∑ i ∈ tp, w i) +
              (∑ i ∈ tp, w i) * Real.log (H / S) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        _ = H * (S / H) - S + S * Real.log (H / S) := rfl
        _ = S * Real.log (H / S) := by
            rw [mul_div_cancel₀ _ hH.ne', sub_self, zero_add]
    have hdiv := mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr h1a.le)
    have hcancel : (1 / (1 - α)) * ((1 - α) * ∑ i ∈ tp, w i * Real.log (1 / w i)) =
        ∑ i ∈ tp, w i * Real.log (1 / w i) := by
      field_simp [h1a.ne']
    rw [hcancel] at hdiv
    simpa [mul_assoc] using hdiv

/-- **TQ1b (`entropy_le_threeQuarter_finset`):**
    Confined three-quarter (`α = 3 / 4`) specialization of `entropy_le_rpow_finset`:
    `∑_{i ∈ t} w_i log(1 / w_i) ≤ 4 * S * log((∑_{i ∈ t} w_i^{3/4}) / S)`. -/
theorem entropy_le_threeQuarter_finset {ι : Type*} (t : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ t, 0 ≤ w i) :
    ∑ i ∈ t, w i * Real.log (1 / w i) ≤
      4 * (∑ i ∈ t, w i) * Real.log ((∑ i ∈ t, w i ^ (3 / 4 : ℝ)) / ∑ i ∈ t, w i) := by
  have h := entropy_le_rpow_finset t w hw (by norm_num : (0 : ℝ) < 3 / 4)
    (by norm_num : (3 / 4 : ℝ) < 1)
  have hc : (1 / (1 - (3 / 4 : ℝ))) = 4 := by norm_num
  rwa [hc] at h

/-- **TQ1c (`entropy_threeQuarter_singleton_eq`):**
    Equality in `entropy_le_threeQuarter_finset` on any singleton finset `{i₀}` (`0 ≤ w i₀`). -/
theorem entropy_threeQuarter_singleton_eq {ι : Type*} (i₀ : ι) (w : ι → ℝ)
    (hw : 0 ≤ w i₀) :
    ∑ i ∈ ({i₀} : Finset ι), w i * Real.log (1 / w i) =
      4 * (∑ i ∈ ({i₀} : Finset ι), w i) *
        Real.log ((∑ i ∈ ({i₀} : Finset ι), w i ^ (3 / 4 : ℝ)) /
          ∑ i ∈ ({i₀} : Finset ι), w i) := by
  simp only [Finset.sum_singleton]
  rcases hw.eq_or_lt with hz | hpos
  · rw [← hz]
    simp
  · have h34 : 0 < w i₀ ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hpos (3 / 4)
    rw [one_div, Real.log_inv, Real.log_div h34.ne' hpos.ne', Real.log_rpow hpos]
    ring

/-! ## Section 2 (`TQ2`): Sublevel & 4D Periodic-Box `swapDefect4D` Entropy Bounds at `α = 3 / 4` -/

/-- **TQ2a (`threeQuarter_entropy_le_sublevel`):**
    For weights `w i ∈ [0, 1]` on a finset `t` with `A = 2 log(1 + S) - log(1 + Q) ≤ 1 / 70` and
    `∑_{i ∈ t} w_i^{3/4} ≤ Hq`, twice the level entropy satisfies
    `2 * ∑_{i ∈ t} w_i log(1 / w_i) ≤ (560 / 69) * A * (log(1 / A) + log(1 + Hq) + log 2)`. -/
theorem threeQuarter_entropy_le_sublevel {ι : Type*} (t : Finset ι) (w : ι → ℝ)
    (hw0 : ∀ i ∈ t, 0 ≤ w i) (hw1 : ∀ i ∈ t, w i ≤ 1) {Hq : ℝ}
    (hH : ∑ i ∈ t, w i ^ (3 / 4 : ℝ) ≤ Hq)
    (hA : 2 * Real.log (1 + ∑ i ∈ t, w i) - Real.log (1 + ∑ i ∈ t, w i ^ 2) ≤ 1 / 70) :
    2 * ∑ i ∈ t, w i * Real.log (1 / w i) ≤
      560 / 69 * ((2 * Real.log (1 + ∑ i ∈ t, w i) - Real.log (1 + ∑ i ∈ t, w i ^ 2)) *
        (Real.log (1 / (2 * Real.log (1 + ∑ i ∈ t, w i) - Real.log (1 + ∑ i ∈ t, w i ^ 2))) +
          Real.log (1 + Hq) + Real.log 2)) := by
  have hJ := entropy_le_threeQuarter_finset t w hw0
  have hS0 : 0 ≤ ∑ i ∈ t, w i := Finset.sum_nonneg hw0
  have hQ0 : 0 ≤ ∑ i ∈ t, w i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hQS : ∑ i ∈ t, w i ^ 2 ≤ ∑ i ∈ t, w i := Finset.sum_le_sum fun i hi ↦ by
    have h0 := hw0 i hi
    have h1 := hw1 i hi
    nlinarith
  have hSH : ∑ i ∈ t, w i ≤ ∑ i ∈ t, w i ^ (3 / 4 : ℝ) := Finset.sum_le_sum fun i hi ↦ by
    rcases (hw0 i hi).eq_or_lt with hz | hpos
    · rw [← hz, Real.zero_rpow (by norm_num)]
    · have hln : Real.log (w i) ≤ 0 := Real.log_nonpos hpos.le (hw1 i hi)
      have hle_ln : Real.log (w i) ≤ Real.log (w i ^ (3 / 4 : ℝ)) := by
        rw [Real.log_rpow hpos]
        linarith
      calc w i = Real.exp (Real.log (w i)) := (Real.exp_log hpos).symm
        _ ≤ Real.exp (Real.log (w i ^ (3 / 4 : ℝ))) := Real.exp_le_exp.mpr hle_ln
        _ = w i ^ (3 / 4 : ℝ) := Real.exp_log (Real.rpow_pos_of_pos hpos (3 / 4))
  generalize ∑ i ∈ t, w i = S at *
  generalize ∑ i ∈ t, w i ^ 2 = Q at *
  generalize ∑ i ∈ t, w i ^ (3 / 4 : ℝ) = H at *
  generalize ∑ i ∈ t, w i * Real.log (1 / w i) = W at *
  have hlogS0 : 0 ≤ Real.log (1 + S) := Real.log_nonneg (by linarith)
  have hlogQ0 : 0 ≤ Real.log (1 + Q) := Real.log_nonneg (by linarith)
  have hlogQS : Real.log (1 + Q) ≤ Real.log (1 + S) :=
    Real.log_le_log (by linarith) (by linarith)
  have hA_lo : Real.log (1 + S) ≤ 2 * Real.log (1 + S) - Real.log (1 + Q) := by linarith
  have hA_le_2S : 2 * Real.log (1 + S) - Real.log (1 + Q) ≤ 2 * S := by
    have h := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + S)
    linarith
  generalize 2 * Real.log (1 + S) - Real.log (1 + Q) = A at *
  have hA0 : 0 ≤ A := le_trans hlogS0 hA_lo
  have hS_le : S ≤ 70 / 69 * A := by
    have h1 : 1 + S ≤ Real.exp A := by
      have h := Real.exp_le_exp.mpr hA_lo
      rwa [Real.exp_log (by linarith)] at h
    have h2 : Real.exp A * (1 - A) ≤ 1 := by
      have h := Real.add_one_le_exp (-A)
      have hpos := Real.exp_pos A
      have hmul : Real.exp A * Real.exp (-A) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith
    have h3 : (1 + S) * (1 - A) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right h1 (by linarith)) h2
    nlinarith
  rcases hS0.eq_or_lt with hz | hSpos
  · have hA_zero : A = 0 := le_antisymm (by linarith) hA0
    rw [← hz, mul_zero, zero_mul] at hJ
    rw [hA_zero, zero_mul, mul_zero]
    linarith
  · have hHpos : 0 < H := lt_of_lt_of_le hSpos hSH
    have hApos : 0 < A := lt_of_lt_of_le (Real.log_pos (by linarith)) hA_lo
    have hlogH : Real.log H ≤ Real.log (1 + Hq) := Real.log_le_log hHpos (by linarith)
    have hlogS : -Real.log S ≤ Real.log 2 + Real.log (1 / A) := by
      have h1 : Real.log (A / 2) ≤ Real.log S :=
        Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_div hApos.ne' (by norm_num)] at h1
      rw [one_div, Real.log_inv]
      linarith
    have hlogA : 0 ≤ Real.log (1 / A) := by
      rw [one_div]
      exact Real.log_nonneg ((one_le_inv₀ hApos).mpr (by linarith))
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlogHq : 0 ≤ Real.log (1 + Hq) := Real.log_nonneg (by linarith)
    rw [Real.log_div hHpos.ne' hSpos.ne'] at hJ
    have hB : Real.log H - Real.log S ≤ Real.log (1 / A) + Real.log (1 + Hq) + Real.log 2 := by
      linarith
    have hB0 : 0 ≤ Real.log (1 / A) + Real.log (1 + Hq) + Real.log 2 := by linarith
    have h4 : 4 * S * (Real.log H - Real.log S) ≤
        4 * S * (Real.log (1 / A) + Real.log (1 + Hq) + Real.log 2) :=
      mul_le_mul_of_nonneg_left hB (by linarith)
    have h5 : S * (Real.log (1 / A) + Real.log (1 + Hq) + Real.log 2) ≤
        70 / 69 * A * (Real.log (1 / A) + Real.log (1 + Hq) + Real.log 2) :=
      mul_le_mul_of_nonneg_right hS_le hB0
    linarith

private lemma rpow_threeQuarter_pow_four_mul {q : ℝ} (hq : 0 ≤ q) (m : ℕ) [NeZero m] :
    (q ^ (4 * m)) ^ (3 / 4 : ℝ) = q ^ (3 * m) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  rcases hq.eq_or_lt with hz | hpos
  · rw [← hz, zero_pow (by positivity), Real.zero_rpow (by norm_num), zero_pow (by positivity)]
  · have h1 : 0 < (q ^ (4 * m)) ^ (3 / 4 : ℝ) :=
      Real.rpow_pos_of_pos (pow_pos hpos (4 * m)) (3 / 4)
    have h2 : 0 < q ^ (3 * m) := pow_pos hpos (3 * m)
    have hlog : Real.log ((q ^ (4 * m)) ^ (3 / 4 : ℝ)) = Real.log (q ^ (3 * m)) := by
      rw [Real.log_rpow (pow_pos hpos (4 * m)), Real.log_pow, Real.log_pow]
      push_cast
      ring
    calc (q ^ (4 * m)) ^ (3 / 4 : ℝ)
        = Real.exp (Real.log ((q ^ (4 * m)) ^ (3 / 4 : ℝ))) := (Real.exp_log h1).symm
      _ = Real.exp (Real.log (q ^ (3 * m))) := congrArg Real.exp hlog
      _ = q ^ (3 * m) := Real.exp_log h2

/-- **TQ2b (`gram_entropy_threeQuarter_eventually_le` — ON `swapDefect4D`):**
    At `β ≥ 0` in the sublevel of the periodic box of side `4 * m`
    (`swapDefect4D G (charPlaq G R) β (4 * m) ≤ 1 / 75`), for every `ε > 0` and all sufficiently
    large truncations `K`: twice the level entropy of `slice4 (2 * m)` (`(8m)³`) at time `4 * m`
    is bounded through the slab defect of temporal extent `3 * m`,
    `exactAxis0Defect G R β (3 * m) (slice4 (2 * m))`. -/
theorem gram_entropy_threeQuarter_eventually_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (m : ℕ) [NeZero m]
    (hA : swapDefect4D G (charPlaq G R) β (4 * m) ≤ 1 / 75) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ [DecidableEq (SliceMode (slice4 (2 * m)) d K)]
      (i₀ : SliceMode (slice4 (2 * m)) d K),
      (∀ i, gramEig G (slice4 (2 * m)) R β K i ≤ gramEig G (slice4 (2 * m)) R β K i₀) →
      2 * ∑ i ∈ Finset.univ.erase i₀,
          gramRatio G (slice4 (2 * m)) R β K i₀ i ^ (4 * m) *
            Real.log (1 / gramRatio G (slice4 (2 * m)) R β K i₀ i ^ (4 * m)) ≤
        560 / 69 * (polyAxis0Defect G R β K (4 * m) (slice4 (2 * m)) *
          (Real.log (1 / polyAxis0Defect G R β K (4 * m) (slice4 (2 * m))) +
            (exactAxis0Defect G R β (3 * m) (slice4 (2 * m)) + ε) + Real.log 2)) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have : NeZero (2 * m) := ⟨by positivity⟩
  have : NeZero (3 * m) := ⟨by positivity⟩
  have : NeZero (4 * m) := ⟨by positivity⟩
  have h4m_pos : 0 < 4 * m := by positivity
  obtain ⟨hdbl, -, -⟩ := kernel_box_facts G R hβ (2 * m)
  have hdbl4 : swapDefect4D G (charPlaq G R) β (4 * m) =
      exactAxis0Defect G R β (4 * m) (slice4 (2 * m)) := by
    convert hdbl using 2 <;> ring
  have hcold : exactAxis0Defect G R β (4 * m) (slice4 (2 * m)) ≤ 1 / 75 :=
    le_of_eq_of_le hdbl4.symm hA
  have hevA : ∀ᶠ K : ℕ in atTop, polyAxis0Defect G R β K (4 * m) (slice4 (2 * m)) ≤ 1 / 70 :=
    ((tendsto_polyAxis0Defect G R hβ (4 * m) (slice4 (2 * m))).eventually
      (gt_mem_nhds (by linarith : exactAxis0Defect G R β (4 * m) (slice4 (2 * m)) < 1 / 70))).mono
        fun _ h ↦ h.le
  have hevP := eventually_polyAxis0Defect_le G R hβ (3 * m) (slice4 (2 * m)) hε
  filter_upwards [hevA, hevP] with K hKA hKP
  intro _inst i₀ hmax
  let M3 := slice4 (2 * m)
  have hq0 := gramRatio_nonneg G M3 R hβ i₀ hmax
  have hq1 := gramRatio_le_one G M3 R hβ i₀ hmax
  let w : SliceMode M3 d K → ℝ := fun i ↦ gramRatio G M3 R β K i₀ i ^ (4 * m)
  have hS : ∑ i ∈ Finset.univ.erase i₀, w i = normTrace G M3 R β K (4 * m) - 1 :=
    sum_gramRatio_pow G M3 R hβ i₀ hmax (4 * m)
  have hQ : ∑ i ∈ Finset.univ.erase i₀, w i ^ 2 = normTrace G M3 R β K (2 * (4 * m)) - 1 := by
    rw [← sum_gramRatio_pow G M3 R hβ i₀ hmax (2 * (4 * m))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [w]
    ring
  have hH : ∑ i ∈ Finset.univ.erase i₀, w i ^ (3 / 4 : ℝ) = normTrace G M3 R β K (3 * m) - 1 := by
    rw [← sum_gramRatio_pow G M3 R hβ i₀ hmax (3 * m)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact rpow_threeQuarter_pow_four_mul (hq0 i) m
  have hAeq : 2 * Real.log (1 + (normTrace G M3 R β K (4 * m) - 1)) -
      Real.log (1 + (normTrace G M3 R β K (2 * (4 * m)) - 1)) =
        polyAxis0Defect G R β K (4 * m) M3 := by
    have hD2 := polyAxis0Defect_eq_normTrace G R (K := K) hβ (4 * m) h4m_pos M3
    have e1 : 1 + (normTrace G M3 R β K (4 * m) - 1) = normTrace G M3 R β K (4 * m) := by ring
    have e2 : 1 + (normTrace G M3 R β K (2 * (4 * m)) - 1) =
        normTrace G M3 R β K (2 * (4 * m)) := by ring
    rw [hD2, e1, e2]
  have hAs : 2 * Real.log (1 + ∑ i ∈ Finset.univ.erase i₀, w i) -
      Real.log (1 + ∑ i ∈ Finset.univ.erase i₀, w i ^ 2) ≤ 1 / 70 := by
    rw [hS, hQ, hAeq]
    exact hKA
  have hsub := threeQuarter_entropy_le_sublevel (Finset.univ.erase i₀) w
    (fun i _ ↦ pow_nonneg (hq0 i) (4 * m)) (fun i _ ↦ pow_le_one₀ (hq0 i) (hq1 i))
    (Hq := normTrace G M3 R β K (3 * m) - 1) (le_of_eq hH) hAs
  rw [hS, hQ, hAeq] at hsub
  have hlogH : Real.log (1 + (normTrace G M3 R β K (3 * m) - 1)) ≤
      polyAxis0Defect G R β K (3 * m) M3 := by
    have e : 1 + (normTrace G M3 R β K (3 * m) - 1) = normTrace G M3 R β K (3 * m) := by ring
    rw [e]
    obtain ⟨hS0, -, -, -⟩ := normTrace_facts G R hβ M3 K (3 * m)
    exact (Real.log_le_iff_le_exp (by linarith)).mpr
      (normTrace_le_exp_polyAxis0Defect G R (K := K) hβ (3 * m) M3)
  have hA0 := polyAxis0Defect_nonneg G R (K := K) hβ (4 * m) M3
  have hmono := mul_le_mul_of_nonneg_left
    (by linarith : Real.log (1 / polyAxis0Defect G R β K (4 * m) M3) +
        Real.log (1 + (normTrace G M3 R β K (3 * m) - 1)) + Real.log 2 ≤
      Real.log (1 / polyAxis0Defect G R β K (4 * m) M3) +
        (exactAxis0Defect G R β (3 * m) M3 + ε) + Real.log 2) hA0
  change 2 * ∑ i ∈ Finset.univ.erase i₀, w i * Real.log (1 / w i) ≤ _
  linarith

/-! ## Section 3 (`TQ3`): `KE2` One-Sided Gap-Closing Bound with Additive Virial Slack `+ δ / L` -/

/-- **TQ3a (`hasDerivAt_defect_le_entropy_plus_slack_of_oneSided`):**
    Extends `KillingCurvatureAndHalfTimeEntropy4D.hasDerivAt_defect_le_entropy_of_oneSided` (`KE2`)
    with nonnegative additive virial slack `+ δ / L` (`0 ≤ δ`): under `S ≤ 1` and the one-sided
    gap-closing bound
    `(Uᵀ M' U)_{kk} / λ_k - (Uᵀ M' U)_{k₀ k₀} / λ_{k₀} ≤ c₁ (log(λ_{k₀} / λ_k) + δ / L)`,
    proves `A'(β) ≤ 2 c₁ W + 2 c₁ δ S` while modes whose gap opens contribute `≤ 0`. -/
theorem hasDerivAt_defect_le_entropy_plus_slack_of_oneSided {I : Type*} [Fintype I] [DecidableEq I]
    {M : ℝ → Matrix I I ℝ} {M' : Matrix I I ℝ} {β c₁ δ : ℝ}
    (hM : ∀ i j, HasDerivAt (fun b ↦ M b i j) (M' i j) β)
    (U : Matrix I I ℝ) (lam : I → ℝ) (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1)
    (hspec : M β = U * diagonal lam * Uᵀ) (L : ℕ) (hL : 0 < L)
    (k₀ : I) (hlam_pos : ∀ k, 0 < lam k) (hlam_le : ∀ k, lam k ≤ lam k₀)
    (hc₁ : 0 ≤ c₁) (hδ : 0 ≤ δ)
    (hS1 : ∑ j ∈ Finset.univ.erase k₀, (lam j / lam k₀) ^ L ≤ 1)
    (hone : ∀ k ∈ Finset.univ.erase k₀,
      (Uᵀ * M' * U) k k / lam k - (Uᵀ * M' * U) k₀ k₀ / lam k₀ ≤
        c₁ * (Real.log (lam k₀ / lam k) + δ / (L : ℝ))) :
    ∃ A' : ℝ,
      HasDerivAt
        (fun b ↦ 2 * Real.log (((M b) ^ L).trace) - Real.log (((M b) ^ (2 * L)).trace)) A' β ∧
      A' ≤ 2 * c₁ * ∑ k ∈ Finset.univ.erase k₀,
          ((lam k / lam k₀) ^ L) * Real.log (1 / ((lam k / lam k₀) ^ L)) +
        2 * c₁ * δ * ∑ k ∈ Finset.univ.erase k₀, (lam k / lam k₀) ^ L := by
  have h1_pos : 0 < ∑ j, lam j ^ L :=
    Finset.sum_pos (fun j _ ↦ pow_pos (hlam_pos j) L) ⟨k₀, Finset.mem_univ k₀⟩
  have h2_pos : 0 < ∑ j, lam j ^ (2 * L) :=
    Finset.sum_pos (fun j _ ↦ pow_pos (hlam_pos j) (2 * L)) ⟨k₀, Finset.mem_univ k₀⟩
  have hd := SliceTransferDeriv4D.hasDerivAt_defect_levels hM U lam hU hU' hspec L hL
    (fun k ↦ (hlam_pos k).ne') h1_pos.ne' h2_pos.ne' k₀
  refine ⟨_, hd, ?_⟩
  set r : I → ℝ := fun k ↦ (lam k / lam k₀) ^ L
  set S : ℝ := ∑ j ∈ Finset.univ.erase k₀, r j
  set Q : ℝ := ∑ j ∈ Finset.univ.erase k₀, r j ^ 2
  have hk₀_pos : 0 < lam k₀ := hlam_pos k₀
  have hL_real : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hr0 : ∀ k ∈ Finset.univ.erase k₀, 0 ≤ r k :=
    fun k _ ↦ pow_nonneg (div_nonneg (hlam_pos k).le hk₀_pos.le) L
  have hsumL : ∑ j : I, lam j ^ L = lam k₀ ^ L * (1 + S) := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ lam j ^ L) (Finset.mem_univ k₀)]
    have hrem : ∑ j ∈ Finset.univ.erase k₀, lam j ^ L = lam k₀ ^ L * S := by
      dsimp only [S, r]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [div_pow, mul_div_cancel₀ _ (pow_pos hk₀_pos L).ne']
    rw [hrem]
    ring
  have hsum2L : ∑ j : I, lam j ^ (2 * L) = lam k₀ ^ (2 * L) * (1 + Q) := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ lam j ^ (2 * L)) (Finset.mem_univ k₀)]
    have hrem : ∑ j ∈ Finset.univ.erase k₀, lam j ^ (2 * L) = lam k₀ ^ (2 * L) * Q := by
      dsimp only [Q, r]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hp : ((lam j / lam k₀) ^ L) ^ 2 = (lam j / lam k₀) ^ (2 * L) := by ring
      rw [hp, div_pow, mul_div_cancel₀ _ (pow_pos hk₀_pos (2 * L)).ne']
    rw [hrem]
    ring
  have hwt_eq : ∀ k : I,
      lam k ^ L / (∑ j, lam j ^ L) - lam k ^ (2 * L) / (∑ j, lam j ^ (2 * L)) =
        r k / (1 + S) - r k ^ 2 / (1 + Q) := by
    intro k
    rw [hsumL, hsum2L]
    have h1 : lam k ^ L / (lam k₀ ^ L * (1 + S)) = r k / (1 + S) := by
      dsimp only [r]
      rw [div_pow, div_mul_eq_div_div]
    have h2 : lam k ^ (2 * L) / (lam k₀ ^ (2 * L) * (1 + Q)) = r k ^ 2 / (1 + Q) := by
      dsimp only [r]
      have hp : ((lam k / lam k₀) ^ L) ^ 2 = (lam k / lam k₀) ^ (2 * L) := by ring
      rw [hp, div_pow, div_mul_eq_div_div]
    rw [h1, h2]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
  simp only [sub_self, mul_zero, zero_add]
  have hstep : ∑ k ∈ Finset.univ.erase k₀,
      (lam k ^ L / (∑ j, lam j ^ L) - lam k ^ (2 * L) / (∑ j, lam j ^ (2 * L))) *
        ((Uᵀ * M' * U) k k / lam k - (Uᵀ * M' * U) k₀ k₀ / lam k₀) ≤
      ∑ k ∈ Finset.univ.erase k₀,
        r k * (c₁ * (Real.log (lam k₀ / lam k) + δ / (L : ℝ))) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [hwt_eq k]
    obtain ⟨hw_nn, hw_le⟩ := td3_excited_weight_nonneg_and_le r k₀ hr0 hS1 hk
    have hrhs_nn : 0 ≤ c₁ * (Real.log (lam k₀ / lam k) + δ / (L : ℝ)) :=
      mul_nonneg hc₁ (add_nonneg (Real.log_nonneg ((one_le_div (hlam_pos k)).mpr (hlam_le k)))
        (div_nonneg hδ hL_real.le))
    calc (r k / (1 + S) - r k ^ 2 / (1 + Q)) *
            ((Uᵀ * M' * U) k k / lam k - (Uᵀ * M' * U) k₀ k₀ / lam k₀)
        ≤ (r k / (1 + S) - r k ^ 2 / (1 + Q)) *
            (c₁ * (Real.log (lam k₀ / lam k) + δ / (L : ℝ))) :=
          mul_le_mul_of_nonneg_left (hone k hk) hw_nn
      _ ≤ r k * (c₁ * (Real.log (lam k₀ / lam k) + δ / (L : ℝ))) :=
          mul_le_mul_of_nonneg_right hw_le hrhs_nn
  have hL_nn : (0 : ℝ) ≤ 2 * (L : ℝ) := by positivity
  calc 2 * (L : ℝ) * ∑ k ∈ Finset.univ.erase k₀,
          (lam k ^ L / (∑ j, lam j ^ L) - lam k ^ (2 * L) / (∑ j, lam j ^ (2 * L))) *
            ((Uᵀ * M' * U) k k / lam k - (Uᵀ * M' * U) k₀ k₀ / lam k₀)
      ≤ 2 * (L : ℝ) * ∑ k ∈ Finset.univ.erase k₀,
          r k * (c₁ * (Real.log (lam k₀ / lam k) + δ / (L : ℝ))) :=
        mul_le_mul_of_nonneg_left hstep hL_nn
    _ = 2 * c₁ * ∑ k ∈ Finset.univ.erase k₀, r k * Real.log (1 / r k) +
          2 * c₁ * δ * ∑ k ∈ Finset.univ.erase k₀, r k := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hinv : 1 / r k = (lam k₀ / lam k) ^ L := by
          dsimp only [r]
          rw [one_div, ← inv_pow, inv_div]
        rw [hinv, Real.log_pow]
        field_simp [hL_real.ne']

/-- **TQ3b (`mul_log_inv_le_of_le_seventy_five`):**
    On the cold sublevel `0 ≤ A ≤ 1 / 75`, `A * log(1 / A) ≤ log 75 / 75`. -/
theorem mul_log_inv_le_of_le_seventy_five {A : ℝ} (hA0 : 0 ≤ A) (hA1 : A ≤ 1 / 75) :
    A * Real.log (1 / A) ≤ Real.log 75 / 75 := by
  rcases hA0.eq_or_lt with hz | hpos
  · rw [← hz, zero_mul]
    exact div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  · rcases hA1.eq_or_lt with heq | hlt
    · rw [heq]
      norm_num
      linarith
    · have hexp1_le4 : Real.exp 1 ≤ 4 := by
        have h1 := Real.add_one_le_exp (-1 / 2)
        have h2 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
          have hm : Real.exp (-1 / 2) * Real.exp (-1 / 2) = Real.exp (-1) := by
            rw [← Real.exp_add]
            norm_num
          nlinarith [Real.exp_pos (-1 / 2)]
        have hpos1 := Real.exp_pos 1
        have hm2 : Real.exp (-1) * Real.exp 1 = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        nlinarith
      let f : ℝ → ℝ := fun t ↦ -t * Real.log t
      have hderiv : ∀ t ∈ Ioo A (1 / 75), HasDerivAt f (-Real.log t - 1) t := by
        intro t ht
        have ht_pos : 0 < t := lt_trans hpos ht.1
        have hd : HasDerivAt (fun x ↦ -x * Real.log x) (-1 * Real.log t + (-t) * t⁻¹) t :=
          (hasDerivAt_neg t).mul (Real.hasDerivAt_log ht_pos.ne')
        refine hd.congr_deriv ?_
        field_simp [ht_pos.ne']
        ring
      have hcont : ContinuousOn f (Icc A (1 / 75)) := by
        refine ContinuousOn.mul continuousOn_id.neg ?_
        exact Real.continuousOn_log.mono fun t ht ↦ (lt_of_lt_of_le hpos ht.1).ne'
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f (fun t ↦ -Real.log t - 1)
        hlt hcont hderiv
      have hc_pos : 0 < c := lt_trans hpos hc_mem.1
      have hexp_lt : Real.exp 1 < 1 / c := by
        have h75 : (75 : ℝ) < 1 / c := by
          rw [lt_one_div (by norm_num) hc_pos]
          exact hc_mem.2
        linarith
      have hlog_ge1 : 1 ≤ -Real.log c := by
        have hl := Real.log_lt_log (Real.exp_pos 1) hexp_lt
        rw [Real.log_exp, one_div, Real.log_inv] at hl
        linarith
      have hdiff_pos : 0 < (1 / 75 : ℝ) - A := sub_pos.mpr hlt
      have hslope_nn : 0 ≤ (f (1 / 75) - f A) / (1 / 75 - A) := by
        rw [← hc_eq]
        linarith
      have hf_le : f A ≤ f (1 / 75) := by
        have hm := mul_nonneg hslope_nn hdiff_pos.le
        rw [div_mul_cancel₀ _ hdiff_pos.ne'] at hm
        linarith
      dsimp only [f] at hf_le
      have he1 : A * Real.log (1 / A) = -A * Real.log A := by
        rw [one_div, Real.log_inv]
        ring
      have he2 : -(1 / 75 : ℝ) * Real.log (1 / 75) = Real.log 75 / 75 := by
        rw [one_div (75 : ℝ), Real.log_inv]
        ring
      linarith

/-! ## Section 4 (`TQ4`): a dyadic cold advance over a finite interval of couplings (CONDITIONAL) -/

private noncomputable def advanceStep (β_mid c : ℝ) : ℕ → ℝ → ℝ
  | 0, β₀ => β₀
  | k + 1, β₀ =>
    let b := advanceStep β_mid c k β₀
    b + min (β_mid - b) (1 / (2400 * (c * ((k : ℝ) + 1))))

/-- **TQ4 (`finite_interval_dyadic_cold_advance` — binds `swapDefect4D`; CONDITIONAL):**
    On any `C : CompactNonAbelianGaugeCarrier G d` (neither irreducibility nor `lastColdOf` is
    asked), if `swapDefect4D G C.wilsonPlaq β₀ M₀ ≤ 1 / 80` (`0 < β₀ ≤ β_mid`, `0 < M₀`) and on
    `[β₀, β_mid]` the slope satisfies `defectSlope C.wilsonPlaq β (2 ^ k * M₀) ≤ c * (k + 1)`
    whenever `swapDefect4D ≤ 1 / 75` (the hypothesis `hslope`, which this module does not prove),
    then there exists `k : ℕ` with `swapDefect4D G C.wilsonPlaq β_mid (2 ^ k * M₀) ≤ 1 / 80`. -/
theorem finite_interval_dyadic_cold_advance
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    {M₀ : ℕ} (hM₀ : 0 < M₀) {β₀ β_mid c : ℝ}
    (hβ₀ : 0 < β₀) (hβ_le : β₀ ≤ β_mid) (hc : 0 < c)
    (hbase : swapDefect4D G C.wilsonPlaq β₀ M₀ ≤ 1 / 80)
    (hslope : ∀ (k : ℕ) (β : ℝ), β₀ ≤ β → β ≤ β_mid →
      swapDefect4D G C.wilsonPlaq β (2 ^ k * M₀) ≤ 1 / 75 →
      defectSlope C.wilsonPlaq β (2 ^ k * M₀) ≤ c * ((k : ℝ) + 1)) :
    ∃ k : ℕ, swapDefect4D G C.wilsonPlaq β_mid (2 ^ k * M₀) ≤ 1 / 80 := by
  let b : ℕ → ℝ := fun k ↦ advanceStep β_mid c k β₀
  have hinv : ∀ k : ℕ,
      β₀ ≤ b k ∧ b k ≤ β_mid ∧
      swapDefect4D G C.wilsonPlaq (b k) (2 ^ k * M₀) ≤ 1 / 80 := by
    intro k
    induction k with
    | zero =>
      refine ⟨le_rfl, hβ_le, ?_⟩
      simpa [b, advanceStep] using hbase
    | succ k ih =>
      obtain ⟨hb0, hb_mid, hbk_cold⟩ := ih
      set δ := min (β_mid - b k) (1 / (2400 * (c * ((k : ℝ) + 1))))
      have hKk : 0 < c * ((k : ℝ) + 1) := mul_pos hc (by positivity)
      have hstep_pos : 0 < 1 / (2400 * (c * ((k : ℝ) + 1))) :=
        one_div_pos.mpr (mul_pos (by norm_num) hKk)
      have hδ0 : 0 ≤ δ := le_min (sub_nonneg.mpr hb_mid) hstep_pos.le
      have hδ_lt : δ < 1 / (1200 * (c * ((k : ℝ) + 1))) := by
        have hlt_half : 1 / (2400 * (c * ((k : ℝ) + 1))) <
            1 / (1200 * (c * ((k : ℝ) + 1))) := by
          rw [one_div_lt_one_div (mul_pos (by norm_num) hKk) (mul_pos (by norm_num) hKk)]
          nlinarith
        exact lt_of_le_of_lt (min_le_right _ _) hlt_half
      have hbk1_eq : b (k + 1) = b k + δ := rfl
      have hbk1_ge : β₀ ≤ b (k + 1) := by rw [hbk1_eq]; linarith
      have hbk1_le : b (k + 1) ≤ β_mid := by
        rw [hbk1_eq]
        have hm : δ ≤ β_mid - b k := min_le_left _ _
        linarith
      have hNk : 0 < 2 ^ k * M₀ := Nat.mul_pos (pow_pos two_pos k) hM₀
      have hbk_pos : 0 < b k := lt_of_lt_of_le hβ₀ hb0
      have h75 : swapDefect4D G C.wilsonPlaq (b (k + 1)) (2 ^ k * M₀) ≤ 1 / 75 := by
        rcases hδ0.eq_or_lt with hδ_zero | hδ_pos
        · rw [hbk1_eq, ← hδ_zero, add_zero]
          linarith
        · let K₂ : ℝ := 2 * (c * ((k : ℝ) + 1))
          have hK₂ : 0 < K₂ := mul_pos (by norm_num) hKk
          have hKK : c * ((k : ℝ) + 1) < K₂ := by dsimp only [K₂]; linarith
          have hBcont : Continuous fun y : ℝ ↦ (1 / 80 : ℝ) + K₂ * (y - b k) := by fun_prop
          have hδ_le_K2 : K₂ * δ ≤ 1 / 75 - 1 / 80 := by
            have hd2 : δ ≤ 1 / (2400 * (c * ((k : ℝ) + 1))) := min_le_right _ _
            have hmul := mul_le_mul_of_nonneg_left hd2 hK₂.le
            have hval : K₂ * (1 / (2400 * (c * ((k : ℝ) + 1)))) = 1 / 75 - 1 / 80 := by
              dsimp only [K₂]
              field_simp [hKk.ne']
              norm_num
            linarith
          have himg := image_le_of_deriv_right_lt_deriv_boundary'
            (f := fun y : ℝ ↦ swapDefect4D G C.wilsonPlaq y (2 ^ k * M₀))
            (f' := fun y : ℝ ↦ defectSlope C.wilsonPlaq y (2 ^ k * M₀))
            (B := fun y : ℝ ↦ (1 / 80 : ℝ) + K₂ * (y - b k))
            (B' := fun _ : ℝ ↦ K₂)
            (a := b k) (b := b k + δ)
            (fun y hy ↦ (hasDerivAt_swapDefect4D C.continuous_wilsonPlaq
              (lt_of_lt_of_le hbk_pos hy.1) hNk).continuousAt.continuousWithinAt)
            (fun y hy ↦ (hasDerivAt_swapDefect4D C.continuous_wilsonPlaq
              (lt_of_lt_of_le hbk_pos hy.1) hNk).hasDerivWithinAt)
            (by simpa using hbk_cold)
            hBcont.continuousOn
            (fun y _ ↦ by
              simpa using ((((hasDerivAt_id' y).sub_const (b k)).const_mul K₂).const_add
                (1 / 80 : ℝ)).hasDerivWithinAt)
            (fun y hy hfy ↦ by
              have hy_mid : y ≤ β_mid := le_trans hy.2.le (by rw [← hbk1_eq]; exact hbk1_le)
              have hy_B : (1 / 80 : ℝ) + K₂ * (y - b k) ≤ 1 / 75 := by
                have hlt_d : y - b k ≤ δ := by linarith [hy.2]
                have hm := mul_le_mul_of_nonneg_left hlt_d hK₂.le
                linarith
              exact lt_of_le_of_lt
                (hslope k y (le_trans hb0 hy.1) hy_mid ((le_of_eq hfy).trans hy_B)) hKK)
            ⟨by linarith, le_rfl⟩
          rw [hbk1_eq]
          linarith
      refine ⟨hbk1_ge, hbk1_le, ?_⟩
      have hdbl := swapDefect4D_double_of_le_seventy_five G C.rep (b (k + 1)) (2 ^ k * M₀) h75
      have hpow_eq : 2 * (2 ^ k * M₀) = 2 ^ (k + 1) * M₀ := by ring
      rwa [hpow_eq] at hdbl
  have hmono : Monotone b := by
    refine monotone_nat_of_le_succ fun k ↦ ?_
    have hKk : 0 < c * ((k : ℝ) + 1) := mul_pos hc (by positivity)
    have hstep_pos : 0 < 1 / (2400 * (c * ((k : ℝ) + 1))) :=
      one_div_pos.mpr (mul_pos (by norm_num) hKk)
    have hδ0 : 0 ≤ min (β_mid - b k) (1 / (2400 * (c * ((k : ℝ) + 1)))) :=
      le_min (sub_nonneg.mpr (hinv k).2.1) hstep_pos.le
    change b k ≤ b k + min (β_mid - b k) (1 / (2400 * (c * ((k : ℝ) + 1))))
    linarith
  have hpos_const : 0 < 1 / (2400 * c) := one_div_pos.mpr (mul_pos (by norm_num) hc)
  have hdiv_raw := Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop hpos_const
  have hdiv : Tendsto
      (fun K : ℕ ↦ ∑ j ∈ Finset.range K, 1 / (2400 * (c * ((j : ℝ) + 1)))) atTop atTop := by
    refine hdiv_raw.congr fun K ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_div_mul_one_div, mul_assoc]
  obtain ⟨K, hK⟩ := (hdiv.eventually_gt_atTop (β_mid - β₀)).exists
  refine ⟨K, ?_⟩
  have hbK_eq : b K = β_mid := by
    by_contra hne
    have hlt_K : b K < β_mid := lt_of_le_of_ne (hinv K).2.1 hne
    have hsum_eq : ∀ n ≤ K, b n =
        β₀ + ∑ j ∈ Finset.range n, 1 / (2400 * (c * ((j : ℝ) + 1))) := by
      intro n hn
      induction n with
      | zero => simp [b, advanceStep]
      | succ m ihm =>
        have hm_le : m ≤ K := Nat.le_of_succ_le hn
        have hbm1_lt : b (m + 1) < β_mid := lt_of_le_of_lt (hmono hn) hlt_K
        have hmin_eq : min (β_mid - b m) (1 / (2400 * (c * ((m : ℝ) + 1)))) =
            1 / (2400 * (c * ((m : ℝ) + 1))) := by
          apply min_eq_right
          by_contra hgt
          have hmin_l : min (β_mid - b m) (1 / (2400 * (c * ((m : ℝ) + 1)))) = β_mid - b m :=
            min_eq_left (le_of_lt (not_le.mp hgt))
          have hbm1_def : b (m + 1) =
              b m + min (β_mid - b m) (1 / (2400 * (c * ((m : ℝ) + 1)))) := rfl
          rw [hmin_l] at hbm1_def
          linarith
        have hbm1_def : b (m + 1) =
            b m + min (β_mid - b m) (1 / (2400 * (c * ((m : ℝ) + 1)))) := rfl
        rw [hbm1_def, hmin_eq, ihm hm_le, Finset.sum_range_succ, add_assoc]
    have hbK_val := hsum_eq K le_rfl
    linarith
  rw [← hbK_eq]
  exact (hinv K).2.2

/-! ## Section 5 (`TQ5`): Critical-Point Power-Law Obstruction to Linear Sublevel Slopes -/

/-- **TQ5 (`powerLaw_transition_violates_linear_sublevel_slope`):**
    Two-sided Gate-0 obstruction: for any `c₀ > 0` and critical exponent `η > 0` (e.g., `η = 1 / ν`
    at a bulk or Coulomb phase transition), no constant `C : ℝ` satisfies
    `∀ k : ℕ, c₀ * ((2 : ℝ) ^ k) ^ η ≤ C * ((k : ℝ) + 1)`. -/
theorem powerLaw_transition_violates_linear_sublevel_slope
    {c₀ η : ℝ} (hc₀ : 0 < c₀) (hη : 0 < η) :
    ¬ ∃ C : ℝ, ∀ k : ℕ, c₀ * ((2 : ℝ) ^ k) ^ η ≤ C * ((k : ℝ) + 1) := by
  rintro ⟨C, hC⟩
  let γ : ℝ := η * Real.log 2
  have hγ : 0 < γ := mul_pos hη (Real.log_pos (by norm_num))
  have hden : 0 < c₀ * γ ^ 2 := mul_pos hc₀ (pow_pos hγ 2)
  let B : ℝ := max C 0
  have hB0 : 0 ≤ B := le_max_right C 0
  have hCB : C ≤ B := le_max_left C 0
  let k : ℕ := Nat.ceil (8 * B / (c₀ * γ ^ 2)) + 1
  have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by
    have hk1 : 1 ≤ k := Nat.le_add_left 1 _
    exact_mod_cast hk1
  have hk_gt : 8 * B / (c₀ * γ ^ 2) < (k : ℝ) := by
    have hceil : 8 * B / (c₀ * γ ^ 2) ≤ (Nat.ceil (8 * B / (c₀ * γ ^ 2)) : ℝ) :=
      Nat.le_ceil _
    have hk_cast : (k : ℝ) = (Nat.ceil (8 * B / (c₀ * γ ^ 2)) : ℝ) + 1 := by
      dsimp only [k]
      push_cast
      ring
    linarith
  have hquad : γ ^ 2 / 4 * (k : ℝ) ^ 2 ≤ ((2 : ℝ) ^ k) ^ η := by
    have hx0 : 0 ≤ (k : ℝ) * γ / 2 := by positivity
    have h1 := Real.add_one_le_exp ((k : ℝ) * γ / 2)
    have hsq : (1 + (k : ℝ) * γ / 2) ^ 2 ≤ Real.exp ((k : ℝ) * γ) := by
      have hexp_sq : Real.exp ((k : ℝ) * γ / 2) * Real.exp ((k : ℝ) * γ / 2) =
          Real.exp ((k : ℝ) * γ) := by
        rw [← Real.exp_add]
        congr 1
        ring
      nlinarith [Real.exp_pos ((k : ℝ) * γ / 2)]
    have hexp_eq : Real.exp ((k : ℝ) * γ) = ((2 : ℝ) ^ k) ^ η := by
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
      have hrpow_pos : (0 : ℝ) < ((2 : ℝ) ^ k) ^ η := Real.rpow_pos_of_pos h2k_pos η
      have hln : Real.log (((2 : ℝ) ^ k) ^ η) = (k : ℝ) * γ := by
        rw [Real.log_rpow h2k_pos, Real.log_pow]
        dsimp only [γ]
        ring
      rw [← hln, Real.exp_log hrpow_pos]
    rw [← hexp_eq]
    nlinarith
  have hub := hC k
  have hub_B : C * ((k : ℝ) + 1) ≤ B * (2 * (k : ℝ)) := by
    have h1 : C * ((k : ℝ) + 1) ≤ B * ((k : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hCB (by positivity)
    nlinarith
  have hmul_quad := mul_le_mul_of_nonneg_left hquad hc₀.le
  have hstrict : 8 * B < (k : ℝ) * (c₀ * γ ^ 2) := (div_lt_iff₀ hden).mp hk_gt
  have hstrict_k : 8 * B * (k : ℝ) < (k : ℝ) ^ 2 * (c₀ * γ ^ 2) := by
    have hm := mul_lt_mul_of_pos_right hstrict (lt_of_lt_of_le one_pos hk_pos)
    nlinarith
  nlinarith

end

#print axioms entropy_le_rpow_finset
#print axioms entropy_le_threeQuarter_finset
#print axioms entropy_threeQuarter_singleton_eq
#print axioms threeQuarter_entropy_le_sublevel
#print axioms gram_entropy_threeQuarter_eventually_le
#print axioms hasDerivAt_defect_le_entropy_plus_slack_of_oneSided
#print axioms mul_log_inv_le_of_le_seventy_five
#print axioms finite_interval_dyadic_cold_advance
#print axioms powerLaw_transition_violates_linear_sublevel_slope

end Aperanton.ThreeQuarterEntropyAndVirialSlack4D
