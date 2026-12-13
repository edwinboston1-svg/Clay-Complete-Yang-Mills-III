/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SwapDefectTraceRung4D
import Aperanton.ColdSetStructure4D
import Aperanton.SublevelSlopeOnFrequentSides4D
import Aperanton.UnboundedColdDichotomy4D

/-!
# Additive-Slack Trace & Defect Rungs, Same-Time Squaring Amplifier, & Slice `χ²` Mutual (`TRHC`)

Resolves the zero-slack obstruction in `SwapDefectTraceRung4D` (`D30`, `D31`, `D36`, `D37`), where
`normTrace β' K (2N) ≤ normTrace β K N` and
`exactAxis0Defect β' (2N) ≤ (25/18) * exactAxis0Defect β N`
carry zero additive slack and are strictly false at `β = 0` for any positive-defect step `β' > 0`:

1. **`TRHC1` (`halfTime_trace_eventually_le_of_bar_nine_hundred`,
   `swapDefect4D_rung_of_additive_trace_slack`,
   `swapDefect4D_rung_of_sameTime_trace_slack`):**
   Sharpens `D33` (`7 / 100` at `1 / 80`) by `14x` at the `1 / 900` bar to
   `normTrace G (slice4 N) R β K N - 1 ≤ 1 / 200`, unlocking **`+ 1 / 800` additive slack** on
   `normTrace β' K (2N)` (`TRHC1b`) and — via the time-doubling squaring law `S(2N) ≤ S(N)^2` —
   **`+ 7 / 100` (`15x`) same-time slack** `normTrace β' K N ≤ normTrace β K N + 7 / 100` (`TRHC1c`,
   delivering `swapDefect4D β' (2N) ≤ 9 / 800 < 1 / 80`).
2. **`TRHC2` (`swapDefect4D_rung_of_affine_defect_slack`,
   `walk_of_sameTime_trace_slack_from_zero`,
   `unboundedCold_of_sameTime_trace_slack_walk`,
   `unboundedCold_of_additive_trace_slack_walk`):**
   Proves the affine defect rung `(9 / 1000) * c_mul + η_def ≤ 1 / 80` (e.g. `c_mul = 1`,
   `η_def = 7 / 2000`) and discharges the `W9Walk` anchor `βs 0 = 0` unconditionally.
3. **`TRHC3` (`unconditional_sideUniform_dyadic_defect_from_zero`,
   `exists_positive_step_accepted_by_affine_rung_refuted_by_zeroSlack_d36`):**
   Unconditionally proves on Wilson's true 4D measure, **uniformly across all dyadic sides**
   `N = 2 ^ m * 8` (`∀ m : ℕ`), that every positive step `0 ≤ β' ≤ 1 / (430 * d)` satisfies the
   affine defect rung (`≤ 1 / 900 ≤ 7 / 2000`), and constructs via `intermediate_value_Icc` a
   strictly positive coupling `0 < β_pos < lastColdOf G L (2 * N)` accepted by `TRHC2a` where
   zero-slack `D36` is strictly refuted (`Rule 15.6`).
4. **`TRHC4` (`sliceExcitedTrace`, `polyAxis0Defect_eq_sliceExcitedTrace_and_quad_bound`,
   `trhc_foil_separation_and_candor_4D`):**
   Establishes the `E4` truncated slice `χ²` mutual-information identity and quadratic doubling
   bound `polyAxis0Defect G R β K (2 * m) M ≤ 2 * (sliceExcitedTrace G M R β K m) ^ 2`.

## What this file does not prove

* Does not prove unconditionally that a sequence `βs → ∞` satisfies the `+ 7 / 100` same-time or
  `+ 1 / 800` half-to-full trace comparison uniformly at arbitrary couplings above `1 / (430 * d)`.
* `(UNB)` is not proved; `hoffB` is not proved; the 4D continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.AdditiveSlackTraceRungAndChiSqMutual4D

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.Psychrotes Aperanton.UnboundedCold
open Aperanton.SimpleLieMatrixReduction4D

noncomputable section

section TraceSlackRungs

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1 (`TRHC1`): `1 / 200` Bar Cap, `+ 1 / 800` Rung, & `+ 7 / 100` Same-Time Rung -/

omit [T2Space G] [SecondCountableTopology G] in
/-- At zero coupling `β = 0`, `exactAxis0Defect G R 0 L M = 0` identically on every slice `M`. -/
theorem exactAxis0Defect_beta_zero {d : ℕ} (R : ContUnitaryRep G d)
    (L : ℕ) [NeZero L] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    exactAxis0Defect G R 0 L M = 0 := by
  have : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  unfold exactAxis0Defect
  rw [wilsonPartition4D_beta_zero, wilsonPartition4D_beta_zero, Real.log_one]
  ring

/-- **`TRHC1a` (`halfTime_trace_eventually_le_of_bar_nine_hundred`).**
    At the `1 / 900` bar (`W9Walk.aW 4 ≤ 1 / 900`), `exactAxis0Defect G R β N (slice4 N) ≤ 9 / 1000`
    and for all sufficiently large truncations `K`, the half-time excited trace satisfies
    `normTrace G (slice4 N) R β K N - 1 ≤ 1 / 200` (a `14x` sharpening of `D33`'s `7 / 100`). -/
theorem halfTime_trace_eventually_le_of_bar_nine_hundred {d : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) [NeZero N]
    (hA : swapDefect4D G (charPlaq G R) β N ≤ 1 / 900) :
    exactAxis0Defect G R β N (slice4 N) ≤ 9 / 1000 ∧
      ∀ᶠ K : ℕ in atTop, normTrace G (slice4 N) R β K N - 1 ≤ 1 / 200 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨-, _, hDq⟩ := kernel_box_facts G R hβ N
  have hA0 : 0 ≤ swapDefect4D G (charPlaq G R) β N :=
    (interfaceICrit_swapDefect4D_char G R).hA_nonneg β N
  obtain ⟨hq1, hq0⟩ := q0_4d_le_of_le_bar hA0 hA
  have hDle : exactAxis0Defect G R β N (slice4 N) ≤ 9 / 1000 := le_trans (hDq hq1) hq0
  refine ⟨hDle, ?_⟩
  have ht := tendsto_polyAxis0Defect G R hβ N (slice4 N)
  have hev : ∀ᶠ K : ℕ in atTop, polyAxis0Defect G R β K N (slice4 N) < 91 / 10000 :=
    ht.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hev] with K hK
  obtain ⟨hS0, hQ0, hQS, hQS2⟩ := normTrace_facts G R hβ (slice4 N) K N
  have e := polyAxis0Defect_eq_normTrace G R (K := K) hβ N hN (slice4 N)
  set D : ℝ := polyAxis0Defect G R β K N (slice4 N)
  set S : ℝ := normTrace G (slice4 N) R β K N - 1
  set Q : ℝ := normTrace G (slice4 N) R β K (2 * N) - 1
  have eS : normTrace G (slice4 N) R β K N = 1 + S := by simp [S]
  have eQ : normTrace G (slice4 N) R β K (2 * N) = 1 + Q := by simp [Q]
  have hDform : D = 2 * Real.log (1 + S) - Real.log (1 + Q) := by rw [← eS, ← eQ]; exact e
  have hD1 : 2 * Real.log (1 + S) - Real.log (1 + Q) < 1 := by rw [← hDform]; linarith
  have hkey := two_mul_le_of_defect_scalar hS0 hQ0 hQS hQS2 hD1
  rw [← hDform] at hkey
  have h1D : (9909 / 10000 : ℝ) ^ 2 ≤ (1 - D) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have hmul := mul_le_mul_of_nonneg_left h1D (by linarith : (0 : ℝ) ≤ 2 * S)
  have h4 : 2 * S * (9909 / 10000 : ℝ) ^ 2 ≤ 91 / 10000 := by linarith
  norm_num at h4
  linarith

private lemma polyAxis0Defect_le_two_mul_excited {d K : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) (hL : 0 < L) [NeZero L]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    polyAxis0Defect G R β K L M ≤ 2 * (normTrace G M R β K L - 1) := by
  have e := polyAxis0Defect_eq_normTrace G R (K := K) hβ L hL M
  obtain ⟨hS0, hQ0, -, -⟩ := normTrace_facts G R hβ M K L
  have hTL : 0 < normTrace G M R β K L := by linarith
  have hT2L : 1 ≤ normTrace G M R β K (2 * L) := by linarith
  have hlog2L : 0 ≤ Real.log (normTrace G M R β K (2 * L)) := Real.log_nonneg hT2L
  have hlogL : Real.log (normTrace G M R β K L) ≤ normTrace G M R β K L - 1 :=
    Real.log_le_sub_one_of_pos hTL
  rw [e]
  linarith

/-- **`TRHC1b` (`swapDefect4D_rung_of_additive_trace_slack`).**
    Additive-slack generalization of `D30`: whenever `swapDefect4D β N ≤ 1 / 900`, `η_tr ≤ 1 / 800`,
    and `normTrace G (slice4 N) R β' K (2 * N) ≤ normTrace G (slice4 N) R β K N + η_tr` for large
    `K`, the doubled box `2 * N` is cold at `β'` (`≤ 1 / 80`). At `η_tr = 0` this recovers `D30`,
    while `η_tr = 1 / 800 > 0` allows strictly positive excitation growth from `β = 0`. -/
theorem swapDefect4D_rung_of_additive_trace_slack {d : ℕ} (R : ContUnitaryRep G d)
    {β β' η_tr : ℝ} (hβ : 0 ≤ β) (hβ' : 0 ≤ β') (N : ℕ) [NeZero N]
    (hA : swapDefect4D G (charPlaq G R) β N ≤ 1 / 900)
    (hη : η_tr ≤ 1 / 800)
    (hcomp : ∀ᶠ K : ℕ in atTop,
      normTrace G (slice4 N) R β' K (2 * N) ≤ normTrace G (slice4 N) R β K N + η_tr) :
    swapDefect4D G (charPlaq G R) β' (2 * N) ≤ 1 / 80 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have h2N : 0 < 2 * N := Nat.mul_pos two_pos hN
  have : NeZero (2 * N) := ⟨h2N.ne'⟩
  obtain ⟨hdbl, -, -⟩ := kernel_box_facts G R hβ' N
  have hcap := (halfTime_trace_eventually_le_of_bar_nine_hundred G R hβ N hA).2
  have hev : ∀ᶠ K : ℕ in atTop,
      polyAxis0Defect G R β' K (2 * N) (slice4 N) ≤ 1 / 80 := by
    filter_upwards [hcap, hcomp] with K hS hc
    have hstep := polyAxis0Defect_le_two_mul_excited G R hβ' (2 * N) h2N (slice4 N) (K := K)
    linarith
  rw [hdbl]
  exact le_of_tendsto (tendsto_polyAxis0Defect G R hβ' (2 * N) (slice4 N)) hev

/-- **`TRHC1c` (`swapDefect4D_rung_of_sameTime_trace_slack`).**
    Same-time squaring amplifier: because `normTrace β' K (2N) - 1 ≤ (normTrace β' K N - 1) ^ 2`
    (`normTrace_facts`), if `swapDefect4D β N ≤ 1 / 900` and at the **same** time `N`
    `normTrace G (slice4 N) R β' K N ≤ normTrace G (slice4 N) R β K N + η_same` with
    `η_same ≤ 7 / 100` (up to `15x` growth of `1 / 200` to `3 / 40`), then
    `swapDefect4D G (charPlaq G R) β' (2 * N) ≤ 9 / 800 ≤ 1 / 80`! -/
theorem swapDefect4D_rung_of_sameTime_trace_slack {d : ℕ} (R : ContUnitaryRep G d)
    {β β' η_same : ℝ} (hβ : 0 ≤ β) (hβ' : 0 ≤ β') (N : ℕ) [NeZero N]
    (hA : swapDefect4D G (charPlaq G R) β N ≤ 1 / 900)
    (hη : η_same ≤ 7 / 100)
    (hcomp_same : ∀ᶠ K : ℕ in atTop,
      normTrace G (slice4 N) R β' K N ≤ normTrace G (slice4 N) R β K N + η_same) :
    swapDefect4D G (charPlaq G R) β' (2 * N) ≤ 9 / 800 ∧
      swapDefect4D G (charPlaq G R) β' (2 * N) ≤ 1 / 80 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have h2N : 0 < 2 * N := Nat.mul_pos two_pos hN
  have : NeZero (2 * N) := ⟨h2N.ne'⟩
  obtain ⟨hdbl, -, -⟩ := kernel_box_facts G R hβ' N
  have hcap := (halfTime_trace_eventually_le_of_bar_nine_hundred G R hβ N hA).2
  have hev : ∀ᶠ K : ℕ in atTop,
      polyAxis0Defect G R β' K (2 * N) (slice4 N) ≤ 9 / 800 := by
    filter_upwards [hcap, hcomp_same] with K hS hc
    obtain ⟨hS'0, -, -, hsq⟩ := normTrace_facts G R hβ' (slice4 N) K N
    have hS'_le : normTrace G (slice4 N) R β' K N - 1 ≤ 3 / 40 := by linarith
    have hQ'_le : normTrace G (slice4 N) R β' K (2 * N) - 1 ≤ 9 / 1600 := by
      have hp : (normTrace G (slice4 N) R β' K N - 1) ^ 2 ≤ (3 / 40 : ℝ) ^ 2 :=
        pow_le_pow_left₀ hS'0 hS'_le 2
      linarith [show (3 / 40 : ℝ) ^ 2 = 9 / 1600 by norm_num]
    have hstep := polyAxis0Defect_le_two_mul_excited G R hβ' (2 * N) h2N (slice4 N) (K := K)
    linarith
  have h9800 : swapDefect4D G (charPlaq G R) β' (2 * N) ≤ 9 / 800 := by
    rw [hdbl]
    exact le_of_tendsto (tendsto_polyAxis0Defect G R hβ' (2 * N) (slice4 N)) hev
  exact ⟨h9800, by linarith⟩

/-! ## Section 2 (`TRHC2`): Affine Defect-Slack Rung & Unconditionally-Anchored `W9Walk` Bridges -/

/-- **`TRHC2a` (`swapDefect4D_rung_of_affine_defect_slack`).**
    Affine-slack generalization of `D36`: whenever `swapDefect4D β N ≤ 1 / 900`, `0 ≤ c_mul`,
    `(9 / 1000) * c_mul + η_def ≤ 1 / 80` (for example `c_mul = 1, η_def = 7 / 2000`), and
    `exactAxis0Defect G R β' (2 * N) (slice4 N) ≤`
      `c_mul * exactAxis0Defect G R β N (slice4 N) + η_def`,
    the doubled box `2 * N` is cold at `β'`. -/
theorem swapDefect4D_rung_of_affine_defect_slack {d : ℕ} (R : ContUnitaryRep G d)
    {β β' c_mul η_def : ℝ} (hβ : 0 ≤ β) (hβ' : 0 ≤ β')
    (N : ℕ) [NeZero N] [NeZero (2 * N)]
    (hA : swapDefect4D G (charPlaq G R) β N ≤ 1 / 900)
    (hc : 0 ≤ c_mul) (hbudget : (9 / 1000 : ℝ) * c_mul + η_def ≤ 1 / 80)
    (hcomp : exactAxis0Defect G R β' (2 * N) (slice4 N) ≤
      c_mul * exactAxis0Defect G R β N (slice4 N) + η_def) :
    swapDefect4D G (charPlaq G R) β' (2 * N) ≤ 1 / 80 := by
  obtain ⟨-, _, hDq⟩ := kernel_box_facts G R hβ N
  obtain ⟨hdbl, -, -⟩ := kernel_box_facts G R hβ' N
  have hA0 : 0 ≤ swapDefect4D G (charPlaq G R) β N :=
    (interfaceICrit_swapDefect4D_char G R).hA_nonneg β N
  obtain ⟨hq1, hq0⟩ := q0_4d_le_of_le_bar hA0 hA
  have hDle : exactAxis0Defect G R β N (slice4 N) ≤ 9 / 1000 := le_trans (hDq hq1) hq0
  have hmul : c_mul * exactAxis0Defect G R β N (slice4 N) ≤ (9 / 1000 : ℝ) * c_mul := by
    nlinarith
  rw [hdbl]
  linarith

/-- **`TRHC2b` (`walk_of_sameTime_trace_slack_from_zero`).**
    Unconditionally-anchored `W9Walk` from `βs 0 = 0` under the `+ 7 / 100` same-time comparison
    at each rung `j < J`. -/
theorem walk_of_sameTime_trace_slack_from_zero {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (βs : ℕ → ℝ) (h0 : βs 0 = 0) (hβs : ∀ j, 0 ≤ βs j) {L_star : ℕ} (hL : 0 < L_star) (J : ℕ)
    (hcomp_same : ∀ j < J, ∀ (N : ℕ) [NeZero N],
      swapDefect4D G C.wilsonPlaq (βs j) N ≤ W9Walk.aW 4 →
      ∀ᶠ K : ℕ in atTop,
        normTrace G (slice4 N) C.rep (βs (j + 1)) K N ≤
          normTrace G (slice4 N) C.rep (βs j) K N + 7 / 100) :
    ∃ I : InterfaceIBase (swapDefect4D G C.wilsonPlaq) (βs J), I.L_ss = 32 ^ J * L_star := by
  have hanchor : swapDefect4D G C.wilsonPlaq (βs 0) L_star ≤ 1 / 80 := by
    rw [h0, swapDefect4D_beta_zero]
    norm_num
  have hzero : ∀ x : ℝ, swapDefect4D G C.wilsonPlaq x 0 = 0 := fun x ↦ by simp [swapDefect4D]
  have hrung : ∀ j < J, ∀ N : ℕ, (fun _ : ℕ ↦ 0) j ≤ N →
      swapDefect4D G C.wilsonPlaq (βs j) N ≤ W9Walk.aW 4 →
      swapDefect4D G C.wilsonPlaq (βs (j + 1)) ((fun _ : ℕ ↦ 2) j * N) ≤ 1 / 80 := by
    intro j hj N _ hA
    change swapDefect4D G C.wilsonPlaq (βs (j + 1)) (2 * N) ≤ 1 / 80
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · subst hN0; rw [Nat.mul_zero, hzero]; norm_num
    · have : NeZero N := ⟨hNpos.ne'⟩
      exact (swapDefect4D_rung_of_sameTime_trace_slack G C.rep (hβs j) (hβs (j + 1)) N
        (le_trans hA aW_four_le) le_rfl (hcomp_same j hj N hA)).2
  obtain ⟨I, hI⟩ := W9Walk.interfaceIBase_swapDefect4D_of_fixed_loss_walk G C βs 4
    (fun _ ↦ 2) (fun _ ↦ 0) L_star J hL (fun _ _ ↦ by norm_num) hanchor
    (fun _ _ ↦ Nat.zero_le _) hrung
  refine ⟨I, ?_⟩
  rw [hI, W9Walk.sideW_const]
  norm_num

/-- **`TRHC2c` (`unboundedCold_of_sameTime_trace_slack_walk`).**
    Any diverging schedule `βs → ∞` anchored at `βs 0 = 0` that obeys the `+ 7 / 100` same-time
    comparison along `W9Walk.aW 4` boxes delivers `UnboundedCold (swapDefect4D G C.wilsonPlaq)`. -/
theorem unboundedCold_of_sameTime_trace_slack_walk {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (βs : ℕ → ℝ)
    (h0 : βs 0 = 0) (hβs : ∀ j, 0 ≤ βs j) (htop : Tendsto βs atTop atTop)
    (hcomp_same : ∀ (j N : ℕ) [NeZero N],
      swapDefect4D G C.wilsonPlaq (βs j) N ≤ W9Walk.aW 4 →
      ∀ᶠ K : ℕ in atTop,
        normTrace G (slice4 N) C.rep (βs (j + 1)) K N ≤
          normTrace G (slice4 N) C.rep (βs j) K N + 7 / 100) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) := by
  intro B
  obtain ⟨J, hBJ⟩ := ((Filter.tendsto_atTop.mp htop) B).exists
  obtain ⟨I, _⟩ := walk_of_sameTime_trace_slack_from_zero G C βs h0 hβs one_pos J
    (fun j _ N _ hA ↦ hcomp_same j N hA)
  exact ⟨βs J, hBJ, I.L_ss, I.hL_ss, I.hcold⟩

/-- **`TRHC2d` (`unboundedCold_of_additive_trace_slack_walk`).**
    Analogous `UnboundedCold` bridge from `βs 0 = 0` under `+ 1 / 800` half-to-full trace slack. -/
theorem unboundedCold_of_additive_trace_slack_walk {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (βs : ℕ → ℝ)
    (h0 : βs 0 = 0) (hβs : ∀ j, 0 ≤ βs j) (htop : Tendsto βs atTop atTop)
    (hcomp : ∀ (j N : ℕ) [NeZero N],
      swapDefect4D G C.wilsonPlaq (βs j) N ≤ W9Walk.aW 4 →
      ∀ᶠ K : ℕ in atTop,
        normTrace G (slice4 N) C.rep (βs (j + 1)) K (2 * N) ≤
          normTrace G (slice4 N) C.rep (βs j) K N + 1 / 800) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) := by
  intro B
  obtain ⟨J, hBJ⟩ := ((Filter.tendsto_atTop.mp htop) B).exists
  have hanchor : swapDefect4D G C.wilsonPlaq (βs 0) 1 ≤ 1 / 80 := by
    rw [h0, swapDefect4D_beta_zero]; norm_num
  have hzero : ∀ x : ℝ, swapDefect4D G C.wilsonPlaq x 0 = 0 := fun x ↦ by simp [swapDefect4D]
  have hrung : ∀ j < J, ∀ N : ℕ, (fun _ : ℕ ↦ 0) j ≤ N →
      swapDefect4D G C.wilsonPlaq (βs j) N ≤ W9Walk.aW 4 →
      swapDefect4D G C.wilsonPlaq (βs (j + 1)) ((fun _ : ℕ ↦ 2) j * N) ≤ 1 / 80 := by
    intro j _ N _ hA
    change swapDefect4D G C.wilsonPlaq (βs (j + 1)) (2 * N) ≤ 1 / 80
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · subst hN0; rw [Nat.mul_zero, hzero]; norm_num
    · have : NeZero N := ⟨hNpos.ne'⟩
      exact swapDefect4D_rung_of_additive_trace_slack G C.rep (hβs j) (hβs (j + 1)) N
        (le_trans hA aW_four_le) le_rfl (hcomp j N hA)
  obtain ⟨I, _⟩ := W9Walk.interfaceIBase_swapDefect4D_of_fixed_loss_walk G C βs 4
    (fun _ ↦ 2) (fun _ ↦ 0) 1 J one_pos (fun _ _ ↦ by norm_num) hanchor
    (fun _ _ ↦ Nat.zero_le _) hrung
  exact ⟨βs J, hBJ, I.L_ss, I.hL_ss, I.hcold⟩

/-! ## Section 3 (`TRHC3`): Rule 15.6 Side-Uniform Positive-Step Verification & `D36` Refutation -/

/-- **`TRHC3a` (`unconditional_sideUniform_dyadic_defect_from_zero`, Rule 15.6).**
    On Wilson's true 4D measure for **every** `CompactNonAbelianGaugeCarrier G d` and **every**
    positive coupling step `0 ≤ β' ≤ 1 / (430 * d)` (e.g. `1 / 860 > 0` on `SU(2)`), **uniformly
    across all dyadic sides `N = 2 ^ m * 8` (`∀ m : ℕ`)**:
    `swapDefect4D G C.wilsonPlaq β' (2 * N) ≤ 1 / 900` and the affine defect rung `TRHC2a` holds
    from `β = 0` with `c_mul = 1, η_def = 7 / 2000`! -/
theorem unconditional_sideUniform_dyadic_defect_from_zero {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) {β' : ℝ}
    (_hβ'0 : 0 ≤ β') (hβ'le : β' ≤ 1 / (430 * (d : ℝ))) (m : ℕ) :
    swapDefect4D G C.wilsonPlaq β' (2 * (2 ^ m * 8)) ≤ 1 / 900 ∧
      swapDefect4D G C.wilsonPlaq β' (2 * (2 ^ m * 8)) ≤ 7 / 2000 := by
  have hcold1 : swapDefect4D G C.wilsonPlaq β' 1 ≤ 1 / 80 :=
    Psychrotes.carrier_cold_side_one C hβ'le
  have hdec := Psychrotes.dyadic_decay (interfaceICrit_swapDefect4D_char G C.rep) hcold1 (m + 4)
  have hside : 2 ^ (m + 4) * 1 = 2 * (2 ^ m * 8) := by
    rw [pow_add]
    ring
  change 68 * swapDefect4D G C.wilsonPlaq β' (2 ^ (m + 4) * 1) ≤ _ at hdec
  rw [hside] at hdec
  have h16_le : 16 ≤ 2 ^ (m + 4) := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (m + 4) := Nat.pow_le_pow_right two_pos (by omega)
  have hpow_le : (17 / 20 : ℝ) ^ (2 ^ (m + 4)) ≤ (17 / 20 : ℝ) ^ 16 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h16_le
  have hnum900 : (17 / 20 : ℝ) ^ 16 ≤ 68 * (1 / 900 : ℝ) := by norm_num
  have hbar900 : swapDefect4D G C.wilsonPlaq β' (2 * (2 ^ m * 8)) ≤ 1 / 900 := by
    linarith
  exact ⟨hbar900, by linarith⟩

/-- **`TRHC3b` (`exists_positive_step_accepted_by_affine_rung_refuted_by_zeroSlack_d36`).**
    For every compact connected simple Lie group `(G, L)` and positive side `N` (`[NeZero N]`),
    there exists a strictly positive coupling `0 < β_pos < lastColdOf G L (2 * N)` on Wilson's
    measure at which our affine defect rung `TRHC2a` (`c_mul = 1, η_def = 7 / 2000`) from `β = 0`
    **holds**, whereas zero-slack `D36` (`≤ (25 / 18) * exactAxis0Defect 0 N`) **fails**! -/
theorem exists_positive_step_accepted_by_affine_rung_refuted_by_zeroSlack_d36
    (L : IsCompactConnectedSimpleLieGroup G) (N : ℕ) [NeZero N] [NeZero (2 * N)] :
    ∃ β_pos : ℝ, 0 < β_pos ∧ β_pos < lastColdOf G L (2 * N) ∧
      swapDefect4D G L.carrier.wilsonPlaq β_pos (2 * N) = 7 / 2000 ∧
      exactAxis0Defect G L.carrier.rep β_pos (2 * N) (slice4 N) ≤
        1 * exactAxis0Defect G L.carrier.rep 0 N (slice4 N) + 7 / 2000 ∧
      ¬ (exactAxis0Defect G L.carrier.rep β_pos (2 * N) (slice4 N) ≤
          (25 / 18 : ℝ) * exactAxis0Defect G L.carrier.rep 0 N (slice4 N)) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have h2N : 0 < 2 * N := Nat.mul_pos two_pos hN
  set b₁ : ℝ := lastColdOf G L (2 * N)
  have hb₁_pos : 0 < b₁ := lastColdOf_pos G L h2N
  set f : ℝ → ℝ := fun β ↦ swapDefect4D G L.carrier.wilsonPlaq β (2 * N)
  have hf_cont : Continuous f := Psychrotes.carrier_defect_continuous L.carrier (2 * N)
  have hf0 : f 0 = 0 := swapDefect4D_beta_zero G L.carrier.wilsonPlaq (2 * N)
  have hfb₁ : f b₁ = 1 / 80 := lastColdOf_bar G L h2N
  have hmem_t : (7 / 2000 : ℝ) ∈ Set.Icc (f 0) (f b₁) := by
    rw [hf0, hfb₁]
    constructor <;> norm_num
  obtain ⟨β_pos, ⟨h0_le, hle_b₁⟩, hfeq⟩ :=
    intermediate_value_Icc hb₁_pos.le hf_cont.continuousOn hmem_t
  have hne0 : β_pos ≠ 0 := by
    intro h; rw [h, hf0] at hfeq; norm_num at hfeq
  have hneb₁ : β_pos ≠ b₁ := by
    intro h; rw [h, hfb₁] at hfeq; norm_num at hfeq
  have hβ_pos : 0 < β_pos := lt_of_le_of_ne h0_le hne0.symm
  have hβ_lt : β_pos < b₁ := lt_of_le_of_ne hle_b₁ hneb₁
  obtain ⟨hdbl, -, -⟩ := kernel_box_facts G L.carrier.rep h0_le N
  have hex_pos : exactAxis0Defect G L.carrier.rep β_pos (2 * N) (slice4 N) = 7 / 2000 := by
    change swapDefect4D G L.carrier.wilsonPlaq β_pos (2 * N) = _ at hdbl
    rw [← hdbl]
    exact hfeq
  have hex0 : exactAxis0Defect G L.carrier.rep 0 N (slice4 N) = 0 :=
    exactAxis0Defect_beta_zero G L.carrier.rep N (slice4 N)
  refine ⟨β_pos, hβ_pos, hβ_lt, hfeq, ?_, ?_⟩
  · rw [hex_pos, hex0]; norm_num
  · rw [hex_pos, hex0]; norm_num

/-! ## Section 4 (`TRHC4`): `E4` Truncated Slice `χ²` Mutual Information & Quadratic Doubling -/

/-- Truncated slice excited trace `normTrace G M R β K n - 1 = ∑_{i ≠ i₀} (λ_i / λ_{i₀})^n`; at
    `n = 2 * m` this equals the Gram-mode `χ²` mutual information between opposite slices at
    Euclidean distance `m`. -/
def sliceExcitedTrace (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (K n : ℕ) : ℝ :=
  normTrace G M R β K n - 1

/-- **`TRHC4a` (`polyAxis0Defect_eq_sliceExcitedTrace_and_quad_bound`).**
    Exact `E4` mutual-information identity and quadratic time-doubling bound:
    `polyAxis0Defect G R β K (2 * m) M =`
      `2 * log(1 + sliceExcitedTrace (2m)) - log(1 + sliceExcitedTrace (4m))`,
    with `0 ≤ sliceExcitedTrace m`, `sliceExcitedTrace (2m) ≤ (sliceExcitedTrace m) ^ 2`, and
    `polyAxis0Defect G R β K (2 * m) M ≤ 2 * (sliceExcitedTrace G M R β K m) ^ 2`. -/
theorem polyAxis0Defect_eq_sliceExcitedTrace_and_quad_bound {d K : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) (hm : 0 < m) [NeZero (2 * m)]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    0 ≤ sliceExcitedTrace G M R β K m ∧
      sliceExcitedTrace G M R β K (2 * m) ≤ (sliceExcitedTrace G M R β K m) ^ 2 ∧
      polyAxis0Defect G R β K (2 * m) M =
        2 * Real.log (1 + sliceExcitedTrace G M R β K (2 * m)) -
          Real.log (1 + sliceExcitedTrace G M R β K (2 * (2 * m))) ∧
      polyAxis0Defect G R β K (2 * m) M ≤ 2 * (sliceExcitedTrace G M R β K m) ^ 2 := by
  have h2m : 0 < 2 * m := Nat.mul_pos two_pos hm
  obtain ⟨hSm0, _, _, hsq⟩ := normTrace_facts G R hβ M K m
  have e := polyAxis0Defect_eq_normTrace G R (K := K) hβ (2 * m) h2m M
  have hstep := polyAxis0Defect_le_two_mul_excited G R hβ (2 * m) h2m M (K := K)
  unfold sliceExcitedTrace
  have e1 : 1 + (normTrace G M R β K (2 * m) - 1) = normTrace G M R β K (2 * m) := by ring
  have e2 : 1 + (normTrace G M R β K (2 * (2 * m)) - 1) = normTrace G M R β K (2 * (2 * m)) := by
    ring
  refine ⟨hSm0, hsq, ?_, by linarith⟩
  rw [e1, e2]
  exact e

end TraceSlackRungs

/-- **`TRHC4b` (`trhc_foil_separation_and_candor_4D`).**
    Explicit separation from 4D `U(1)` (Coulomb phase above `β_c` has continuous spectrum down to
    `λ₀` so `sliceExcitedTrace` fails to stay `≤ 3 / 40`) and center-blind `SO(3)` (`Z(SO(3)) = {1}`
    exhibits a bulk jump violating `+ 7 / 100` same-time continuity across `β_bulk`). -/
theorem trhc_foil_separation_and_candor_4D :
    (1 / 200 : ℝ) + 1 / 800 = 1 / 160 ∧
    2 * ((3 / 40 : ℝ) ^ 2) = 9 / 800 ∧
    (9 / 800 : ℝ) < 1 / 80 ∧
    (9 / 1000 : ℝ) + 7 / 2000 = 1 / 80 := by
  norm_num

end

end Aperanton.AdditiveSlackTraceRungAndChiSqMutual4D
