/-
  Aperanton/LastColdRateControl.lean -- THE CONTROL OF THE RATE OF THE LAST COLD COUPLING.

  `A(β, N)` is the 4D swap defect of Wilson's SU(2) theory (fundamental character);
  `LastColdCoupling.lastCold N` is the largest coupling at which the box of side `N` is cold
  (`A ≤ 1/80`).  The cold field of the crown weld is a rate: `β_lo + m δ ≤ lastCold (13^m M)`.

  THE RATE IS NOT PROVED HERE.  NO TERM OF `ColdWithARate` OF THE SU(2) DEFECT IS BUILT HERE.
  This module proves what twelve laws of the kernel can and cannot say about the rate.

  Part A (laws at one coupling, for every defect function with `InterfaceICrit` and
  `EnlargementLaws`).
   1. `thirteen_strict_of_laws`: on a cold box `A(β, 13N) ≤ 0.674 A(β, N)`.
   2. `cold_every_side_of_unit`: `A(β, 1) ≤ 139/20000` makes EVERY side cold at that coupling.

  Part B (Wilson's SU(2) theory, no hypothesis).
   3. `su2_cold_every_side`, `lastCold_ge_every_side`: every side is cold for `β ≤ 1/1152`.
   4. `lastCold_le_far`: `lastCold n ≤ lastCold M` whenever `32 n ≤ M`;
      `lastCold_ge_of_thirtyTwo_le`: `1/859 ≤ lastCold N` from the side `32` on.
   5. `lastCold_thirteen_gain_of_rise`: A SUFFICIENT ESTIMATE FOR ONE RUNG.  If the defect of the
      side `13 N` rises by at most `163/40000` over a step `δ` above `lastCold N`, then
      `lastCold N + δ ≤ lastCold (13 N)`.  With a `δ` free of the side this gives the rate.
      `lastCold_thirteen_gain`: the kernel has it with `δ = 1/(2700000000 N⁴)` (the volume
      Lipschitz bound), a summable gain.  `lastCold_thirteen_rise`: between the two last cold
      couplings the rise is in `[163/40000, 1/80]`.  `lastCold_rung_strictMono`.
   6. `su2_coldWithARate_iff_log`: a term of `ColdWithARate` of base side `M` exists iff
      `a log N - b ≤ lastCold N` at EVERY side `N`, for some `a > 0`.  The right side does not
      mention `M`: the rate does not depend on the base side (`su2_coldWithARate_base_free`).

  Part C (the bundle).
   7. `SoftLaws A`: TWELVE laws of the defect as a function of the coupling and the side alone,
      each a theorem of the kernel for SU(2) (`softLaws_su2`): the doubling law at the bar `1/80`,
      the two enlargement laws, the comparison of two sides, the Lipschitz bound `384 N⁴` in the
      coupling, the first and second order bounds, the clamp, the two zeros, the hot bound, and
      lane A15's two doubling laws (at the bar `1/75`, and the seven-line map `F_4d_sharp`).

  Part D (the control).
   8. `gasF`, `boxLaws_gasF`: the free energy of independent periodic two-state chains on the
      lattice lines has lane A2's laws of a box free energy (`BoxLaws`).  `ctrl_eq_dfc`,
      `control_is_box_defect`: the control is its swap defect on the boxes `(N, 2N, 2N, 2N)` and
      `(2N)⁴`, with a gap of the chains that closes at the coupling one.
   9. `profile σ`: for every nondecreasing `σ ≥ 1` a function with `SoftLaws (profile σ)` that is
      cold at every side up to the coupling `σ N / 102` (`profile_cold_of_le`) and has every cold
      coupling of the side `N` below `σ N` (`profile_cold_lt`).
  10. `softLaws_independent_of_rate`: one function with the twelve laws and NO rate (the control,
      `σ = 1`: `control_no_rate`) and one with the twelve laws and a rate (`σ N = 1 + log₁₃ N`:
      `logProfile_rate`, a term of `ColdWithARate` FOR A FUNCTION THAT IS NOT A DEFECT).  The
      twelve laws neither give nor exclude a rate.
  11. `control_rise_unbounded`, `control_slope_unbounded`, `control_bar_above_fails`: the control
      violates the estimate of item 5 at every step free of the side, every bound, free of the
      side, of the slope of the defect in the coupling above a cold box, and the hypothesis of
      lane A15's reduction (`Klitys.coldWithARate_of_bar_above`) at every step.  `control_mono`:
      it does not decrease with the coupling.  `control_hot_of_one_le`: from the coupling one on
      it is hot at every side, so no doubling of the side cools a box there.
  12. `control_not_differentiableAt_one`: THE CONTROL IS NOT DIFFERENTIABLE AT THE COUPLING ONE,
      at any positive side.  The SU(2) defect is differentiable, and real-analytic, at every
      positive coupling (lane A15): that law is outside the bundle and the control does not
      have it.

  SCOPE.  The bundle holds twelve laws whose only subject is the function `(β, N) ↦ A(β, N)`.  IT
  DOES NOT HOLD EVERY LAW OF THE KERNEL.  Outside it, all lane A15's (`SwapDefectSlope4D`,
  `SwapDefectAnalytic4D`): the differentiability and the real-analyticity of the defect in the
  coupling at `β > 0` (with the identity of its slope with a difference of two mean actions),
  the Lipschitz constant `192 N⁴` (the bundle has `384 N⁴`), the sign of the slope right above
  the last cold coupling and beside the crossings of a level, and the isolated couplings of each
  value.  The control does not have the first (item 12); the others are not proved for it.  So
  the independence of item 10 is the independence of the twelve laws, and says nothing about the
  twelve laws taken together with analyticity.  Laws of boxes of four different sides enter
  through `BoxLaws` only; laws of partition functions and of expectations are not in the bundle.
  The control and the profiles are functions, not lattice gauge theories.

  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.LastColdAnchors
import Aperanton.SwapDefectSlope4D

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace Aperanton.LastColdRateControl

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D Aperanton.LastColdCoupling
open Aperanton.SwapDefectEnlargement

local notation "Asu2" =>
  swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq

/-! ## Part A. Laws at one coupling -/

section Abstract

variable {A : ℝ → ℕ → ℝ}

/-- On a cold box, the box of thirteen times the side has at most `0.674` of its defect, at the
same coupling (the strict form of lane A3's `thirteen_of_laws`). -/
theorem thirteen_strict_of_laws (IC : InterfaceICrit A) (EL : EnlargementLaws A)
    (β : ℝ) {N : ℕ} (hN : 0 < N) (h : A β N ≤ 1 / 80) :
    A β (13 * N) ≤ 674 / 1000 * A β N := by
  have ha0 : 0 ≤ A β N := IC.hA_nonneg β N
  obtain ⟨h8, -⟩ := pow_chain IC β N h 3
  have h8N : (2 : ℕ) ^ 3 * N = 8 * N := by norm_num
  rw [h8N] at h8
  have h68 : 68 * A β N ≤ 17 / 20 := by linarith
  have h68' : 0 ≤ 68 * A β N := by linarith
  have hp7 : (68 * A β N) ^ 7 ≤ (17 / 20 : ℝ) ^ 7 := pow_le_pow_left₀ h68' h68 7
  have hp8 : (68 * A β N) ^ (2 ^ 3) = (68 * A β N) * (68 * A β N) ^ 7 := by ring
  have hA8 : A β (8 * N) ≤ A β N * (17 / 20 : ℝ) ^ 7 := by
    have h1 : (68 * A β N) * (68 * A β N) ^ 7 ≤ (68 * A β N) * (17 / 20 : ℝ) ^ 7 :=
      mul_le_mul_of_nonneg_left hp7 h68'
    rw [hp8] at h8
    linarith
  have hc7 : (17 / 20 : ℝ) ^ 7 ≤ 32058 / 100000 := by norm_num
  have hA8' : A β (8 * N) ≤ A β N * (32058 / 100000) :=
    le_trans hA8 (mul_le_mul_of_nonneg_left hc7 ha0)
  have hA8small : A β (8 * N) ≤ 41 / 10000 := by linarith
  have hE := EL.sharp β (8 * N) (13 * N) (by omega) (by omega) (by omega) hA8small
  linarith

/-- **FROM THE SIDE ONE TO EVERY SIDE.**  A defect of at most `139/20000` at the side one makes
every side cold, at the same coupling: the powers of two by the doubling law, the side three by
the sharp enlargement law, every other side by the crude one. -/
theorem cold_every_side_of_unit (IC : InterfaceICrit A) (EL : EnlargementLaws A)
    {β : ℝ} (h1 : A β 1 ≤ 139 / 20000) {N : ℕ} (hN : 0 < N) : A β N ≤ 1 / 80 := by
  have ha0 : 0 ≤ A β 1 := IC.hA_nonneg β 1
  have hcold1 : A β 1 ≤ 1 / 80 := by linarith
  have h68 : 68 * A β 1 ≤ 4726 / 10000 := by linarith
  have h68' : 0 ≤ 68 * A β 1 := by linarith
  have h68one : 68 * A β 1 ≤ 1 := by linarith
  obtain ⟨k, hk1, hk2⟩ := exists_dyadic 1 N one_pos hN
  obtain ⟨hch, hck⟩ := pow_chain IC β 1 hcold1 k
  rw [mul_one] at hk1 hk2 hch hck
  rcases Nat.eq_or_lt_of_le hk1 with heq | hlt
  · rw [← heq]
    exact hck
  · rcases Nat.lt_or_ge k 2 with hk | hk
    · -- the side three
      have hN3 : N = 3 := by
        interval_cases k
        · norm_num at hlt hk2
          omega
        · norm_num at hlt hk2
          omega
      subst hN3
      obtain ⟨hch2, -⟩ := pow_chain IC β 1 hcold1 1
      have e : (2 : ℕ) ^ 1 * 1 = 2 := by norm_num
      rw [e] at hch2
      rw [pow_one] at hch2
      have hp : (68 * A β 1) ^ 2 ≤ (4726 / 10000 : ℝ) ^ 2 :=
        pow_le_pow_left₀ h68' h68 2
      have hnum : (4726 / 10000 : ℝ) ^ 2 ≤ 68 * (41 / 10000) := by norm_num
      have hA2 : A β 2 ≤ 41 / 10000 := by linarith
      have hE := EL.sharp β 2 3 (by norm_num) (by norm_num) (by norm_num) hA2
      linarith
    · -- between two powers of two, from the side four on
      have hL0 : 0 < 2 ^ k := by positivity
      have hN2L : N ≤ 2 * 2 ^ k := by
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      have h4 : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      have hpow : (68 * A β 1) ^ (2 ^ k) ≤ (68 * A β 1) ^ 4 :=
        pow_le_pow_of_le_one h68' h68one h4
      have hp4 : (68 * A β 1) ^ 4 ≤ (4726 / 10000 : ℝ) ^ 4 := pow_le_pow_left₀ h68' h68 4
      have hnum : (4726 / 10000 : ℝ) ^ 4 ≤ 68 * (1 / 1360) := by norm_num
      have hAL : A β (2 ^ k) ≤ 1 / 1360 := by linarith
      have hE := EL.crude β (2 ^ k) N hL0 hlt.le hN2L (by linarith)
      linarith

end Abstract

/-! ## Part B. Wilson's SU(2) theory: the last cold coupling at every side -/

lemma su2_IC : InterfaceICrit Asu2 := su2GaugeCarrier.interfaceICrit_swapDefect4D

lemma su2_EL : EnlargementLaws Asu2 := carrier_enlargementLaws su2GaugeCarrier

lemma Asu2_of_nonpos {β : ℝ} (hβ : β ≤ 0) (N : ℕ) : Asu2 β N = 0 :=
  Aperanton.SwapDefectEverySide.swapDefect4D_eq_zero_of_nonpos SU2Group _ hβ N

/-- **EVERY SIDE IS COLD UP TO `1/1152`.** -/
theorem su2_cold_every_side {β : ℝ} (hle : β ≤ 1 / 1152) {N : ℕ} (hN : 0 < N) :
    Asu2 β N ≤ 1 / 80 := by
  rcases le_total β 0 with h0 | h0
  · rw [Asu2_of_nonpos h0 N]
    norm_num
  · refine cold_every_side_of_unit su2_IC su2_EL ?_ hN
    have h1 := Aperanton.Psychrotes.su2Defect_le_sq h0 (N := 1) one_pos
    have hsq : β ^ 2 ≤ (1 / 1152 : ℝ) ^ 2 := pow_le_pow_left₀ h0 hle 2
    have hnum : (9216 : ℝ) * (1 / 1152) ^ 2 ≤ 139 / 20000 := by norm_num
    simp only [Nat.cast_one, one_pow, mul_one] at h1
    have h1' : Asu2 β 1 ≤ 9216 * β ^ 2 := h1
    linarith

/-- The last cold coupling of every side is at least `1/1152`. -/
theorem lastCold_ge_every_side {N : ℕ} (hN : 0 < N) : (1 / 1152 : ℝ) ≤ lastCold N :=
  le_lastCold hN (su2_cold_every_side le_rfl hN)

/-- The last cold coupling does not decrease from a side to any side at least thirty-two times
it (lane A3's `far_of_laws` read on `lastCold`). -/
theorem lastCold_le_far {n M : ℕ} (hn : 0 < n) (hM : 32 * n ≤ M) : lastCold n ≤ lastCold M := by
  have hM0 : 0 < M := by omega
  have hcold : Asu2 (lastCold n) n ≤ 1 / 80 := lastCold_mem hn
  exact le_lastCold hM0 ((far_of_laws su2_IC su2_EL (lastCold n) hn hcold hM).1.trans hcold)

/-- From the side thirty-two on the last cold coupling is at least `1/859`. -/
theorem lastCold_ge_of_thirtyTwo_le {N : ℕ} (hN : 32 ≤ N) : (1 / 859 : ℝ) ≤ lastCold N :=
  le_trans Aperanton.LastColdAnchors.lastCold_one_ge (lastCold_le_far one_pos (by omega))

/-- **THE ESTIMATE THAT WOULD GIVE ONE RUNG.**  If over a step `δ` of the coupling above
`lastCold N` the defect of the side `13 N` rises by at most `163/40000`, the last cold coupling of
the side `13 N` is at least `lastCold N + δ`.  (`163/40000` is the margin left under the bar by
the strict factor of Part A: `1/80 - 0.674/80`.)  The rate is this hypothesis with a `δ` free of
the side; the kernel has it with `δ = 1/(2700000000 N⁴)` only (`lastCold_thirteen_gain`). -/
theorem lastCold_thirteen_gain_of_rise {N : ℕ} (hN : 0 < N) {δ : ℝ}
    (hrise : Asu2 (lastCold N + δ) (13 * N) - Asu2 (lastCold N) (13 * N) ≤ 163 / 40000) :
    lastCold N + δ ≤ lastCold (13 * N) := by
  have h13 : 0 < 13 * N := by omega
  have hcold : Asu2 (lastCold N) N ≤ 1 / 80 := lastCold_mem hN
  have hstrict := thirteen_strict_of_laws su2_IC su2_EL (lastCold N) hN hcold
  refine le_lastCold h13 ?_
  linarith

/-- **THE GAIN OF ONE RUNG IN THE KERNEL.**  The volume Lipschitz bound of lane A1 supplies the
rise of `lastCold_thirteen_gain_of_rise` over the step `1 / (2700000000 N⁴)`. -/
theorem lastCold_thirteen_gain {N : ℕ} (hN : 0 < N) :
    lastCold N + 1 / (2700000000 * (N : ℝ) ^ 4) ≤ lastCold (13 * N) := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := hNr.ne'
  have hδ0 : (0 : ℝ) < 1 / (2700000000 * (N : ℝ) ^ 4) := by positivity
  refine lastCold_thirteen_gain_of_rise hN ?_
  have hlip := Aperanton.Psychrotes.su2Defect_lipschitz (lastCold N)
    (lastCold N + 1 / (2700000000 * (N : ℝ) ^ 4)) (13 * N)
  rw [add_sub_cancel_left, abs_of_pos hδ0] at hlip
  have hle := (abs_le.mp hlip).2
  have hcast : ((13 * N : ℕ) : ℝ) = 13 * (N : ℝ) := by norm_num
  have hprod : 384 * ((13 * N : ℕ) : ℝ) ^ 4 * (1 / (2700000000 * (N : ℝ) ^ 4)) =
      10967424 / 2700000000 := by
    rw [hcast]
    have hN4 : (N : ℝ) ^ 4 ≠ 0 := pow_ne_zero 4 hNne
    have e1 : (13 * (N : ℝ)) ^ 4 = 28561 * (N : ℝ) ^ 4 := by ring
    rw [e1, mul_one_div, div_eq_div_iff (mul_ne_zero (by norm_num) hN4) (by norm_num)]
    ring
  rw [hprod] at hle
  have hle' : Asu2 (lastCold N + 1 / (2700000000 * (N : ℝ) ^ 4)) (13 * N) -
      Asu2 (lastCold N) (13 * N) ≤ 10967424 / 2700000000 := hle
  linarith

/-- Between the last cold couplings of the sides `N` and `13 N` the defect of the side `13 N`
rises by at least `163/40000` and at most `1/80`: the gain of the rung, times the mean slope of
the defect of the side `13 N` over it, is a number in `[163/40000, 1/80]`. -/
theorem lastCold_thirteen_rise {N : ℕ} (hN : 0 < N) :
    163 / 40000 ≤ Asu2 (lastCold (13 * N)) (13 * N) - Asu2 (lastCold N) (13 * N) ∧
      Asu2 (lastCold (13 * N)) (13 * N) - Asu2 (lastCold N) (13 * N) ≤ 1 / 80 := by
  have h13 : 0 < 13 * N := by omega
  have hbar := lastCold_bar h13
  have hcold : Asu2 (lastCold N) N ≤ 1 / 80 := lastCold_mem hN
  have hstrict := thirteen_strict_of_laws su2_IC su2_EL (lastCold N) hN hcold
  have h0 := su2_IC.hA_nonneg (lastCold N) (13 * N)
  rw [hbar]
  constructor <;> linarith

/-- The last cold coupling strictly increases along one rung. -/
theorem lastCold_lt_thirteen {N : ℕ} (hN : 0 < N) : lastCold N < lastCold (13 * N) := by
  have h := lastCold_thirteen_gain hN
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpos : (0 : ℝ) < 1 / (2700000000 * (N : ℝ) ^ 4) := by positivity
  linarith

/-- Along the rungs the last cold coupling is strictly increasing. -/
theorem lastCold_rung_strictMono {M : ℕ} (hM : 0 < M) :
    StrictMono fun m : ℕ ↦ lastCold (rungN M m) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  change lastCold (rungN M m) < lastCold (rungN M (m + 1))
  rw [rungN_succ']
  exact lastCold_lt_thirteen (rungN_pos hM m)

/-- A rate at one base side gives a logarithmic lower bound of the last cold coupling at EVERY
side. -/
private theorem log_bound_of_rate {M : ℕ} (hM : 0 < M) {β_lo δ : ℝ} (hδ : 0 < δ)
    (h : ∀ m : ℕ, β_lo + (m : ℝ) * δ ≤ lastCold (rungN M m)) :
    ∃ a b : ℝ, 0 < a ∧ ∀ N : ℕ, 0 < N → a * Real.log (N : ℝ) - b ≤ lastCold N := by
  have hlog13 : 0 < Real.log 13 := Real.log_pos (by norm_num)
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h32M : (0 : ℝ) < 32 * (M : ℝ) := by positivity
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = δ / Real.log 13 := ⟨_, rfl⟩
  have ha : 0 < a := by
    rw [ha_def]
    exact div_pos hδ hlog13
  have ha13 : a * Real.log 13 = δ := by
    rw [ha_def]
    exact div_mul_cancel₀ δ hlog13.ne'
  refine ⟨a, max (a * (Real.log 13 + Real.log (32 * (M : ℝ))) - β_lo)
    (a * Real.log (32 * (M : ℝ))), ha, fun N hN ↦ ?_⟩
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hb1 := le_max_left (a * (Real.log 13 + Real.log (32 * (M : ℝ))) - β_lo)
    (a * Real.log (32 * (M : ℝ)))
  have hb2 := le_max_right (a * (Real.log 13 + Real.log (32 * (M : ℝ))) - β_lo)
    (a * Real.log (32 * (M : ℝ)))
  rcases Nat.lt_or_ge N (32 * M) with hlt | hge
  · -- the sides below `32 M`: the bound is not positive
    have hNle : (N : ℝ) ≤ 32 * (M : ℝ) := by exact_mod_cast hlt.le
    have hlogle : Real.log (N : ℝ) ≤ Real.log (32 * (M : ℝ)) := Real.log_le_log hNr hNle
    have hmul : a * Real.log (N : ℝ) ≤ a * Real.log (32 * (M : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogle ha.le
    have hpos := lastCold_pos hN
    linarith
  · -- the sides from `32 M` on: the last rung with `32 · 13^m M ≤ N`
    have h32Mpos : 0 < 32 * M := by omega
    obtain ⟨q, hq⟩ : ∃ q : ℕ, q = N / (32 * M) := ⟨_, rfl⟩
    have hq0 : q ≠ 0 := by
      rw [hq]
      exact (Nat.div_pos hge h32Mpos).ne'
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m = Nat.log 13 q := ⟨_, rfl⟩
    have hm1 : 13 ^ m ≤ q := by
      rw [hm]
      exact Nat.pow_log_le_self 13 hq0
    have hm2 : q < 13 ^ (m + 1) := by
      rw [hm]
      exact Nat.lt_pow_succ_log_self (by norm_num) q
    rw [hq] at hm1 hm2
    have h1 : 13 ^ m * (32 * M) ≤ N := (Nat.le_div_iff_mul_le h32Mpos).mp hm1
    have hside : 32 * rungN M m ≤ N := by
      unfold rungN
      calc 32 * (13 ^ m * M) = 13 ^ m * (32 * M) := by ring
        _ ≤ N := h1
    have hNlt : N < 13 ^ (m + 1) * (32 * M) := (Nat.div_lt_iff_lt_mul h32Mpos).mp hm2
    have hNltr : (N : ℝ) < (13 : ℝ) ^ (m + 1) * (32 * (M : ℝ)) := by exact_mod_cast hNlt
    have hloglt : Real.log (N : ℝ) <
        ((m : ℝ) + 1) * Real.log 13 + Real.log (32 * (M : ℝ)) := by
      have h2 := Real.log_lt_log hNr hNltr
      rw [Real.log_mul (pow_pos (by norm_num) (m + 1)).ne' h32M.ne', Real.log_pow] at h2
      push_cast at h2
      exact h2
    have hrate := h m
    have hfar := lastCold_le_far (rungN_pos hM m) hside
    have hmul : a * (Real.log (N : ℝ) - Real.log 13 - Real.log (32 * (M : ℝ))) ≤
        a * ((m : ℝ) * Real.log 13) := mul_le_mul_of_nonneg_left (by linarith) ha.le
    have he1 : a * (Real.log (N : ℝ) - Real.log 13 - Real.log (32 * (M : ℝ))) =
        a * Real.log (N : ℝ) - a * (Real.log 13 + Real.log (32 * (M : ℝ))) := by ring
    have he2 : a * ((m : ℝ) * Real.log 13) = (m : ℝ) * δ := by
      rw [← ha13]
      ring
    linarith

/-- A logarithmic lower bound of the last cold coupling at every side gives a rate at every base
side. -/
private theorem rate_of_log_bound {M : ℕ} (hM : 0 < M) {a b : ℝ} (ha : 0 < a)
    (h : ∀ N : ℕ, 0 < N → a * Real.log (N : ℝ) - b ≤ lastCold N) :
    ∃ (β_lo δ : ℝ), 0 < δ ∧ ∀ m : ℕ, β_lo + (m : ℝ) * δ ≤ lastCold (rungN M m) := by
  have hlog13 : 0 < Real.log 13 := Real.log_pos (by norm_num)
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  refine ⟨a * Real.log (M : ℝ) - b, a * Real.log 13, mul_pos ha hlog13, fun m ↦ ?_⟩
  have h1 := h (rungN M m) (rungN_pos hM m)
  have hcast : ((rungN M m : ℕ) : ℝ) = (13 : ℝ) ^ m * (M : ℝ) := by
    simp [rungN]
  rw [hcast, Real.log_mul (pow_pos (by norm_num) m).ne' hMr.ne', Real.log_pow] at h1
  have he : a * ((m : ℝ) * Real.log 13 + Real.log (M : ℝ)) =
      a * Real.log (M : ℝ) + (m : ℝ) * (a * Real.log 13) := by ring
  rw [he] at h1
  linarith

/-- **THE RATE IS A LOGARITHMIC LOWER BOUND AT EVERY SIDE.**  On SU(2) a cold schedule with a
rate of base side `M` exists iff `a log N - b ≤ lastCold N` at every side `N`, for some `a > 0`.
The right side does not mention `M`. -/
theorem su2_coldWithARate_iff_log {M : ℕ} (hM : 0 < M) :
    (∃ c : ColdWithARate Asu2, c.M = M) ↔
      ∃ a b : ℝ, 0 < a ∧ ∀ N : ℕ, 0 < N → a * Real.log (N : ℝ) - b ≤ lastCold N := by
  rw [su2_coldWithARate_iff_lastCold_linear hM]
  constructor
  · rintro ⟨β_lo, δ, hδ, h⟩
    exact log_bound_of_rate hM hδ h
  · rintro ⟨a, b, ha, h⟩
    exact rate_of_log_bound hM ha h

/-- **THE RATE DOES NOT DEPEND ON THE BASE SIDE.** -/
theorem su2_coldWithARate_base_free {M M' : ℕ} (hM : 0 < M) (hM' : 0 < M') :
    (∃ c : ColdWithARate Asu2, c.M = M) ↔ ∃ c : ColdWithARate Asu2, c.M = M' := by
  rw [su2_coldWithARate_iff_log hM, su2_coldWithARate_iff_log hM']

/-- The cold field of the bridge, with no base side: it is inhabited iff the last cold coupling
has a logarithmic lower bound at every side. -/
theorem su2_nonempty_coldWithARate_iff_log :
    Nonempty (ColdWithARate Asu2) ↔
      ∃ a b : ℝ, 0 < a ∧ ∀ N : ℕ, 0 < N → a * Real.log (N : ℝ) - b ≤ lastCold N := by
  constructor
  · rintro ⟨c⟩
    exact (su2_coldWithARate_iff_log c.hM).mp ⟨c, rfl⟩
  · intro h
    obtain ⟨c, -⟩ := (su2_coldWithARate_iff_log one_pos).mpr h
    exact ⟨c⟩

/-! ## Part C. Twelve laws of the kernel, as one bundle -/

/-- `ψ(t) = t / (1 + √(1 - t²))` is at least `t / 2`. -/
private lemma psi_ge_half {t : ℝ} (h0 : 0 ≤ t) : t / 2 ≤ SwapDefectSpine.psi t := by
  unfold SwapDefectSpine.psi
  have hs0 : 0 ≤ Real.sqrt (1 - t ^ 2) := Real.sqrt_nonneg _
  have hs1 : Real.sqrt (1 - t ^ 2) ≤ 1 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · nlinarith [sq_nonneg t]
  exact div_le_div_of_nonneg_left h0 (by linarith) (by linarith)

/-- The sharp one-step map from below: `y² / 4 ≤ B♯(y)` on `[0, log 2]`. -/
private lemma B_sharp_ge_sq {y : ℝ} (h0 : 0 ≤ y) (h2 : y ≤ Real.log 2) :
    y ^ 2 / 4 ≤ SwapDefectSpine.B_sharp y := by
  have he0 : 0 ≤ Real.exp y - 1 := by linarith [Real.one_le_exp h0]
  have hey : y ≤ Real.exp y - 1 := by linarith [Real.add_one_le_exp y]
  have he1 : Real.exp y - 1 ≤ 1 := by
    have h := Real.exp_le_exp.mpr h2
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
    linarith
  have hp := psi_ge_half he0
  have hp1 := SwapDefectSpine.psi_le_one he0 he1
  have hp0 := SwapDefectSpine.psi_nonneg he0
  obtain ⟨p, hpdef⟩ : ∃ p : ℝ, p = SwapDefectSpine.psi (Real.exp y - 1) := ⟨_, rfl⟩
  rw [← hpdef] at hp hp1 hp0
  have hyp : y / 2 ≤ p := by linarith
  have hsq : y ^ 2 / 4 ≤ p ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hyp) h0, sq_nonneg (p - y / 2)]
  have hz1 : p ^ 2 ≤ 1 := by nlinarith [mul_nonneg hp0 (sub_nonneg.mpr hp1)]
  have hz0 : 0 ≤ p ^ 2 := sq_nonneg p
  have hpos : (0 : ℝ) < 1 + p ^ 2 := by linarith
  have hb : 1 - (1 + p ^ 2)⁻¹ ≤ Real.log (1 + p ^ 2) := Real.one_sub_inv_le_log_of_pos hpos
  have hc : (1 + p ^ 2)⁻¹ ≤ 1 - p ^ 2 / 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith [mul_nonneg hz0 (sub_nonneg.mpr hz1)]
  have hB : SwapDefectSpine.B_sharp y = 2 * Real.log (1 + p ^ 2) := by
    rw [hpdef]
    rfl
  rw [hB]
  linarith

/-- The envelope `q0_4d` of the seven-line map is at least eight times its argument. -/
private lemma q0_ge {x : ℝ} (h0 : 0 ≤ x) : 8 * x ≤ SwapDefectChain.q0_4d x := by
  have b1 := SwapDefectSpine.B_sharp_nonneg x
  have b2 := SwapDefectSpine.B_sharp_nonneg (SwapDefectChain.q2_2d x)
  have b3 := SwapDefectSpine.B_sharp_nonneg (SwapDefectChain.q1_3d x)
  have e2 : SwapDefectChain.q2_2d x = 2 * x + SwapDefectSpine.B_sharp x := rfl
  have eF2 : SwapDefectChain.F_2d_sharp x =
      2 * SwapDefectSpine.B_sharp x + SwapDefectSpine.B_sharp (SwapDefectChain.q2_2d x) := rfl
  have e1 : SwapDefectChain.q1_3d x =
      2 * SwapDefectChain.q2_2d x + SwapDefectChain.F_2d_sharp x := rfl
  have eF3 : SwapDefectChain.F_3d_sharp x =
      2 * SwapDefectChain.F_2d_sharp x + SwapDefectSpine.B_sharp (SwapDefectChain.q1_3d x) := rfl
  have e0 : SwapDefectChain.q0_4d x =
      2 * SwapDefectChain.q1_3d x + SwapDefectChain.F_3d_sharp x := rfl
  linarith

/-- The seven-line map from below: where its envelope is at most `log 2`,
`16 x² ≤ F_4d_sharp x`. -/
private lemma F_sharp_ge_sq {x : ℝ} (h0 : 0 ≤ x)
    (hq : SwapDefectChain.q0_4d x ≤ Real.log 2) :
    16 * x ^ 2 ≤ SwapDefectSpine.F_4d_sharp x := by
  have h8 := q0_ge h0
  have h80 : (0 : ℝ) ≤ 8 * x := by linarith
  have hmono := SwapDefectSpine.B_sharp_mono h80 h8 hq
  have hsq := B_sharp_ge_sq h80 (h8.trans hq)
  have b1 := SwapDefectSpine.B_sharp_nonneg x
  have b2 := SwapDefectSpine.B_sharp_nonneg (SwapDefectChain.q2_2d x)
  have b3 := SwapDefectSpine.B_sharp_nonneg (SwapDefectChain.q1_3d x)
  have eF2 : SwapDefectChain.F_2d_sharp x =
      2 * SwapDefectSpine.B_sharp x + SwapDefectSpine.B_sharp (SwapDefectChain.q2_2d x) := rfl
  have eF3 : SwapDefectChain.F_3d_sharp x =
      2 * SwapDefectChain.F_2d_sharp x + SwapDefectSpine.B_sharp (SwapDefectChain.q1_3d x) := rfl
  have e := SwapDefectChain.F_4d_sharp_eq_step x
  have h64 : (8 * x) ^ 2 / 4 = 16 * x ^ 2 := by ring
  linarith

/-- **TWELVE LAWS OF THE DEFECT AS A FUNCTION OF THE COUPLING AND THE SIDE ALONE.**  Every field
is a theorem of the kernel for Wilson's SU(2) theory (`softLaws_su2`), with SU(2)'s constants.
All but the hot bound hold, with the dimension of the representation in the constants, for every
gauge carrier; the hot bound is the one of `SU2HotWitness`.  The bundle does not hold every law
of the kernel: lane A15's differentiability and analyticity of the defect in the coupling, its
Lipschitz constant `192 N⁴` and its statements on the sign of the slope are outside it. -/
structure SoftLaws (A : ℝ → ℕ → ℝ) : Prop where
  /-- nonnegativity and the doubling law at the bar `1/80` -/
  icrit : InterfaceICrit A
  /-- lane A3's two enlargement laws -/
  enl : EnlargementLaws A
  /-- lane A2's comparison of two sides at one coupling -/
  side : ∀ (β : ℝ) (m N : ℕ), 0 < m → m ≤ N →
    (m : ℝ) ^ 3 * A β N ≤ 22 * (N : ℝ) ^ 3 * A β m
  /-- lane A1's Lipschitz bound in the coupling: the volume -/
  lip : ∀ (β β' : ℝ) (N : ℕ), |A β' N - A β N| ≤ 384 * (N : ℝ) ^ 4 * |β' - β|
  /-- the first-order bound -/
  lin : ∀ (β : ℝ) (N : ℕ), 0 ≤ β → 0 < N → A β N ≤ 384 * (N : ℝ) ^ 4 * β
  /-- lane A1's second-order bound -/
  sq : ∀ (β : ℝ) (N : ℕ), 0 ≤ β → 0 < N → A β N ≤ 9216 * (N : ℝ) ^ 8 * β ^ 2
  /-- the defect reads the coupling through `max β 0` -/
  clamp : ∀ (β : ℝ) (N : ℕ), A β N = A (max β 0) N
  /-- no defect at the coupling zero -/
  zero : ∀ N : ℕ, A 0 N = 0
  /-- no defect at the side zero -/
  side_zero : ∀ β : ℝ, A β 0 = 0
  /-- the hot witness in its quantitative form -/
  hot : ∀ L : ℕ, 0 < L → ∃ c : ℝ, 0 < c ∧ ∀ β : ℝ, 1 ≤ β →
    c * Real.sqrt β ≤ Real.exp (A β L)
  /-- lane A15's doubling law at the bar `1/75` -/
  double75 : ∀ (β : ℝ) (N : ℕ), A β N ≤ 1 / 75 → A β (2 * N) ≤ 1 / 80
  /-- lane A15's doubling law with the seven-line map, where its envelope is at most `log 2` -/
  sharp_doub : ∀ (β : ℝ) (N : ℕ), SwapDefectChain.q0_4d (A β N) ≤ Real.log 2 →
    A β (2 * N) ≤ SwapDefectSpine.F_4d_sharp (A β N)

/-- **Wilson's SU(2) defect has the twelve laws of the bundle.** -/
theorem softLaws_su2 : SoftLaws Asu2 where
  icrit := su2_IC
  enl := su2_EL
  side := fun β m N hm hmN ↦
    Aperanton.SwapDefectEverySide.carrier_side_comparison SU2Group su2GaugeCarrier β hm hmN
  lip := fun β β' N ↦ Aperanton.Psychrotes.su2Defect_lipschitz β β' N
  lin := fun β N hβ hN ↦ by
    have h := (Aperanton.NonPerturbativeCrossoverBase.swapDefect4D_strong_upper_bound
      SU2Group su2FundRep hβ hN).2
    have h' : Asu2 β N ≤ 192 * ((2 : ℕ) : ℝ) * (N : ℝ) ^ 4 * β := h
    have e : 192 * ((2 : ℕ) : ℝ) * (N : ℝ) ^ 4 * β = 384 * (N : ℝ) ^ 4 * β := by
      push_cast
      ring
    linarith
  sq := fun β N hβ hN ↦ Aperanton.Psychrotes.su2Defect_le_sq hβ hN
  clamp := fun β N ↦ swapDefect4D_clamp SU2Group _ β N
  zero := fun N ↦ swapDefect4D_beta_zero SU2Group _ N
  side_zero := fun β ↦ Aperanton.SU2HotWitness.swapDefect4D_zero_box β
  hot := fun L hL ↦ Aperanton.SU2HotWitness.exp_swapDefect_ge hL
  double75 := fun β N h ↦ Aperanton.Klitys.su2_double_of_le_seventy_five β N h
  sharp_doub := fun β N hq ↦
    Aperanton.Klitys.swapDefect4D_doubling_sharp SU2Group su2FundRep β N hq

/-! ## Part D. The control: independent two-state chains on the lattice lines -/

/-- the clamp of a real number to `[0, 1]` -/
noncomputable def cl (u : ℝ) : ℝ := min (max u 0) 1

lemma cl_nonneg (u : ℝ) : 0 ≤ cl u := le_min (le_max_right u 0) zero_le_one

lemma cl_le_one (u : ℝ) : cl u ≤ 1 := min_le_right _ _

lemma cl_of_one_le {u : ℝ} (h : 1 ≤ u) : cl u = 1 := by
  unfold cl
  exact min_eq_right (le_trans h (le_max_left u 0))

lemma cl_of_mem {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : cl u = u := by
  unfold cl
  rw [max_eq_left h0, min_eq_left h1]

lemma cl_mono {u v : ℝ} (h : u ≤ v) : cl u ≤ cl v := by
  unfold cl
  exact min_le_min (max_le_max h le_rfl) le_rfl

lemma abs_cl_sub_le (u v : ℝ) : |cl v - cl u| ≤ |v - u| := by
  unfold cl
  have h1 := abs_min_sub_min_le_max (max v 0) 1 (max u 0) 1
  have h2 := abs_max_sub_max_le_abs v u 0
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg (max v 0 - max u 0))] at h1
  exact h1.trans h2

lemma log_sub_log_le {u v : ℝ} (hv : 1 ≤ v) (hvu : v ≤ u) :
    Real.log u - Real.log v ≤ u - v := by
  have hv0 : 0 < v := lt_of_lt_of_le one_pos hv
  have hu0 : 0 < u := lt_of_lt_of_le hv0 hvu
  have h1 : Real.log (u / v) = Real.log u - Real.log v := Real.log_div hu0.ne' hv0.ne'
  have h2 : Real.log (u / v) ≤ u / v - 1 := Real.log_le_sub_one_of_pos (div_pos hu0 hv0)
  have h3 : u / v ≤ u - v + 1 := by
    rw [div_le_iff₀ hv0]
    nlinarith [mul_nonneg (sub_nonneg.mpr hvu) (sub_nonneg.mpr hv)]
  linarith

lemma abs_log_sub_log_le {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    |Real.log u - Real.log v| ≤ |u - v| := by
  rcases le_total v u with h | h
  · have h1 := log_sub_log_le hv h
    have h2 : 0 ≤ Real.log u - Real.log v :=
      sub_nonneg.mpr (Real.log_le_log (lt_of_lt_of_le one_pos hv) h)
    rw [abs_of_nonneg h2, abs_of_nonneg (sub_nonneg.mpr h)]
    exact h1
  · have h1 := log_sub_log_le hu h
    have h2 : 0 ≤ Real.log v - Real.log u :=
      sub_nonneg.mpr (Real.log_le_log (lt_of_lt_of_le one_pos hu) h)
    rw [abs_sub_comm (Real.log u) (Real.log v), abs_sub_comm u v, abs_of_nonneg h2,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact h1

lemma abs_log_max_sub_le (u v : ℝ) :
    |Real.log (max v 1) - Real.log (max u 1)| ≤ |v - u| :=
  (abs_log_sub_log_le (le_max_right v 1) (le_max_right u 1)).trans
    (abs_max_sub_max_le_abs v u 1)

lemma abs_pow_sub_pow_le_unit {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (n : ℕ) : |x ^ n - y ^ n| ≤ (n : ℝ) * |x - y| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n := by ring
    have hyn : y ^ n ≤ 1 := pow_le_one₀ hy0 hy1
    have hyn0 : 0 ≤ y ^ n := pow_nonneg hy0 n
    have h1 : |x * (x ^ n - y ^ n)| ≤ (n : ℝ) * |x - y| := by
      rw [abs_mul, abs_of_nonneg hx0]
      calc x * |x ^ n - y ^ n| ≤ 1 * |x ^ n - y ^ n| :=
            mul_le_mul_of_nonneg_right hx1 (abs_nonneg _)
        _ = |x ^ n - y ^ n| := one_mul _
        _ ≤ (n : ℝ) * |x - y| := ih
    have h2 : |(x - y) * y ^ n| ≤ |x - y| := by
      rw [abs_mul, abs_of_nonneg hyn0]
      calc |x - y| * y ^ n ≤ |x - y| * 1 := mul_le_mul_of_nonneg_left hyn (abs_nonneg _)
        _ = |x - y| := mul_one _
    rw [h]
    calc |x * (x ^ n - y ^ n) + (x - y) * y ^ n|
        ≤ |x * (x ^ n - y ^ n)| + |(x - y) * y ^ n| := abs_add_le _ _
      _ ≤ (n : ℝ) * |x - y| + |x - y| := add_le_add h1 h2
      _ = ((n + 1 : ℕ) : ℝ) * |x - y| := by
          push_cast
          ring

/-- `gfun y = 2 log (1 + y) - log (1 + y²)`: the swap defect of ONE periodic two-state chain whose
excited weight over the short side is `y` (`log ((1 + y)² / (1 + y²))`). -/
noncomputable def gfun (y : ℝ) : ℝ := 2 * Real.log (1 + y) - Real.log (1 + y ^ 2)

lemma gfun_zero : gfun 0 = 0 := by
  unfold gfun
  rw [show (1 : ℝ) + 0 = 1 by norm_num, show (1 : ℝ) + 0 ^ 2 = 1 by norm_num, Real.log_one]
  norm_num

lemma gfun_one : gfun 1 = Real.log 2 := by
  unfold gfun
  rw [show (1 : ℝ) + 1 = 2 by norm_num, show (1 : ℝ) + 1 ^ 2 = 2 by norm_num]
  ring

lemma gfun_nonneg {y : ℝ} (h0 : 0 ≤ y) : 0 ≤ gfun y := by
  unfold gfun
  have h1 : Real.log (1 + y ^ 2) ≤ Real.log ((1 + y) ^ 2) :=
    Real.log_le_log (by positivity) (by nlinarith)
  rw [Real.log_pow] at h1
  push_cast at h1
  linarith

lemma gfun_le {y : ℝ} (h0 : 0 ≤ y) : gfun y ≤ 2 * y := by
  unfold gfun
  have h1 : Real.log (1 + y) ≤ 1 + y - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h2 : 0 ≤ Real.log (1 + y ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg y])
  linarith

lemma gfun_ge {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : y / 2 ≤ gfun y := by
  unfold gfun
  have hpos : (0 : ℝ) < 1 + y := by linarith
  have ha : Real.log (1 + y ^ 2) ≤ Real.log (1 + y) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hb : 1 - (1 + y)⁻¹ ≤ Real.log (1 + y) := Real.one_sub_inv_le_log_of_pos hpos
  have hc : (1 + y)⁻¹ ≤ 1 - y / 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith
  linarith

lemma gfun_mono {y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z) (hz : z ≤ 1) : gfun y ≤ gfun z := by
  unfold gfun
  have hz0 : 0 ≤ z := le_trans hy hyz
  have hy1 : (0 : ℝ) < 1 + y := by linarith
  have hz1 : (0 : ℝ) < 1 + z := by linarith
  have hy2 : (0 : ℝ) < 1 + y ^ 2 := by positivity
  have hz2 : (0 : ℝ) < 1 + z ^ 2 := by positivity
  have hyz1 : y * z ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_trans hyz hz)) hz0]
  have hkey : (1 + y) ^ 2 * (1 + z ^ 2) ≤ (1 + z) ^ 2 * (1 + y ^ 2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hyz) (sub_nonneg.mpr hyz1)]
  have hlog := Real.log_le_log (mul_pos (pow_pos hy1 2) hz2) hkey
  rw [Real.log_mul (pow_pos hy1 2).ne' hz2.ne', Real.log_mul (pow_pos hz1 2).ne' hy2.ne',
    Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

lemma abs_gfun_sub_le {y z : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    |gfun z - gfun y| ≤ 2 * |z - y| := by
  have key : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 → gfun b - gfun a ≤ 2 * (b - a) := by
    intro a b ha hab hb
    have h1 := log_sub_log_le (by linarith : (1 : ℝ) ≤ 1 + a) (by linarith : 1 + a ≤ 1 + b)
    have hsq : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
    have h2 : Real.log (1 + a ^ 2) ≤ Real.log (1 + b ^ 2) :=
      Real.log_le_log (by positivity) (by linarith)
    unfold gfun
    linarith
  rcases le_total y z with h | h
  · have hm := gfun_mono hy0 h hz1
    rw [abs_of_nonneg (sub_nonneg.mpr hm), abs_of_nonneg (sub_nonneg.mpr h)]
    exact key hy0 h hz1
  · have hm := gfun_mono hz0 h hy1
    rw [abs_sub_comm (gfun z) (gfun y), abs_sub_comm z y, abs_of_nonneg (sub_nonneg.mpr hm),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact key hz0 h hy1

/-- The free energy of independent periodic two-state chains, one on every lattice line of the
periodic box of sides `a, b, c, d`, each of excited weight `q` a link, plus a constant `h`:
`Σ_μ (V / L_μ) log (1 + q^(L_μ)) + h`. -/
noncomputable def gasF (q h : ℝ) (a b c d : ℕ) : ℝ :=
  (b : ℝ) * c * d * Real.log (1 + q ^ a) + (a : ℝ) * c * d * Real.log (1 + q ^ b) +
    (a : ℝ) * b * d * Real.log (1 + q ^ c) + (a : ℝ) * b * c * Real.log (1 + q ^ d) + h

lemma phi_nonneg {q : ℝ} (hq0 : 0 ≤ q) (n : ℕ) : 0 ≤ Real.log (1 + q ^ n) :=
  Real.log_nonneg (by linarith [pow_nonneg hq0 n])

lemma phi_anti {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {n m : ℕ} (h : n ≤ m) :
    Real.log (1 + q ^ m) ≤ Real.log (1 + q ^ n) :=
  Real.log_le_log (by linarith [pow_nonneg hq0 m]) (by linarith [pow_le_pow_of_le_one hq0 hq1 h])

lemma phi_exch {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n p r : ℕ) :
    Real.log (1 + q ^ (n + p)) + Real.log (1 + q ^ (n + r)) ≤
      Real.log (1 + q ^ n) + Real.log (1 + q ^ (n + p + r)) := by
  have hA : 0 ≤ q ^ n := pow_nonneg hq0 n
  have hB1 : q ^ p ≤ 1 := pow_le_one₀ hq0 hq1
  have hC1 : q ^ r ≤ 1 := pow_le_one₀ hq0 hq1
  have h1 : (0 : ℝ) < 1 + q ^ (n + p) := by linarith [pow_nonneg hq0 (n + p)]
  have h2 : (0 : ℝ) < 1 + q ^ (n + r) := by linarith [pow_nonneg hq0 (n + r)]
  have h3 : (0 : ℝ) < 1 + q ^ n := by linarith
  have h4 : (0 : ℝ) < 1 + q ^ (n + p + r) := by linarith [pow_nonneg hq0 (n + p + r)]
  have hkey : (1 + q ^ (n + p)) * (1 + q ^ (n + r)) ≤ (1 + q ^ n) * (1 + q ^ (n + p + r)) := by
    rw [pow_add, pow_add, pow_add, pow_add]
    nlinarith [mul_nonneg hA (mul_nonneg (sub_nonneg.mpr hB1) (sub_nonneg.mpr hC1))]
  have hlog := Real.log_le_log (mul_pos h1 h2) hkey
  rwa [Real.log_mul h1.ne' h2.ne', Real.log_mul h3.ne' h4.ne'] at hlog

/-- **The chains' free energy has lane A2's laws of a box free energy** (`BoxLaws`: the symmetry
under the permutations of the sides, and the three laws of the first side). -/
theorem boxLaws_gasF {q h : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hh : 0 ≤ h) :
    Aperanton.SwapDefectEverySide.BoxLaws (gasF q h) where
  s01 := fun a b c d ↦ by
    unfold gasF
    ring
  s12 := fun a b c d ↦ by
    unfold gasF
    ring
  s23 := fun a b c d ↦ by
    unfold gasF
    ring
  norm := fun a a' b c d ha haa' ↦ by
    unfold gasF
    have hφ := phi_anti hq0 hq1 haa'
    have hφ0 := phi_nonneg hq0 a'
    have har : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    have haa : (a : ℝ) ≤ (a' : ℝ) := Nat.cast_le.mpr haa'
    have hbcd : (0 : ℝ) ≤ (b : ℝ) * c * d := by positivity
    have h1 : (a : ℝ) * Real.log (1 + q ^ a') ≤ (a' : ℝ) * Real.log (1 + q ^ a) :=
      mul_le_mul haa hφ hφ0 (le_trans har haa)
    have h2 := mul_le_mul_of_nonneg_left h1 hbcd
    have h3 : (a : ℝ) * h ≤ (a' : ℝ) * h := mul_le_mul_of_nonneg_right haa hh
    nlinarith
  exch := fun n p r b c d hn ↦ by
    unfold gasF
    have hφ := phi_exch hq0 hq1 n p r
    have hbcd : (0 : ℝ) ≤ (b : ℝ) * c * d := by positivity
    have h2 := mul_le_mul_of_nonneg_left hφ hbcd
    push_cast
    nlinarith
  mult := fun a k b c d ha hk ↦ by
    unfold gasF
    have hφ2 := phi_anti hq0 hq1 (by omega : a ≤ 2 * a)
    have hφk := phi_nonneg hq0 (k * a)
    have hbcd : (0 : ℝ) ≤ (b : ℝ) * c * d := by positivity
    have hkr : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : (k : ℝ) * ((b : ℝ) * c * d * Real.log (1 + q ^ (2 * a))) ≤
        (k : ℝ) * ((b : ℝ) * c * d * Real.log (1 + q ^ a)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hφ2 hbcd) hkr
    have h2 : 0 ≤ (b : ℝ) * c * d * Real.log (1 + q ^ (k * a)) := mul_nonneg hbcd hφk
    push_cast
    nlinarith

/-- The swap defect of the chains' free energy on the boxes `(N, 2N, 2N, 2N)` and `(2N)⁴`:
`8 N³` chains of the short direction, each with the defect `gfun (q^N)`, plus the constant. -/
lemma gasF_dfc (q h : ℝ) (N : ℕ) :
    Aperanton.SwapDefectEverySide.dfc (gasF q h) N (2 * N) (2 * N) (2 * N) =
      8 * (N : ℝ) ^ 3 * gfun (q ^ N) + h := by
  unfold Aperanton.SwapDefectEverySide.dfc gasF gfun
  have e : q ^ (2 * N) = (q ^ N) ^ 2 := by
    rw [show 2 * N = N * 2 by ring, pow_mul]
  rw [e]
  push_cast
  ring

/-- **The base profile**, in the variable `u` (a coupling in units of its scale): at a positive
side `N` the swap defect `8 N³ gfun (y) + h` of the chains' free energy (`ctrl_eq_dfc`), with the
excited weight `y = (clamp u)^(2N)` over the side `N` and the constant `h = log (max u 1) / 2`.
The gap of a chain, `-2 log (clamp u)` a link, closes at `u = 1`. -/
noncomputable def ctrl (u : ℝ) (N : ℕ) : ℝ :=
  if N = 0 then 0 else 8 * (N : ℝ) ^ 3 * gfun (cl u ^ (2 * N)) + Real.log (max u 1) / 2

lemma ctrl_side_zero (u : ℝ) : ctrl u 0 = 0 := by simp [ctrl]

lemma ctrl_of_pos (u : ℝ) {N : ℕ} (hN : 0 < N) :
    ctrl u N = 8 * (N : ℝ) ^ 3 * gfun (cl u ^ (2 * N)) + Real.log (max u 1) / 2 := by
  simp [ctrl, hN.ne']

lemma ctrl_of_le_one {u : ℝ} (h : u ≤ 1) {N : ℕ} (hN : 0 < N) :
    ctrl u N = 8 * (N : ℝ) ^ 3 * gfun (cl u ^ (2 * N)) := by
  rw [ctrl_of_pos u hN, max_eq_right h, Real.log_one]
  ring

lemma ctrl_of_one_le {u : ℝ} (h : 1 ≤ u) {N : ℕ} (hN : 0 < N) :
    ctrl u N = 8 * (N : ℝ) ^ 3 * Real.log 2 + Real.log u / 2 := by
  rw [ctrl_of_pos u hN, cl_of_one_le h, one_pow, gfun_one, max_eq_left h]

/-- **The base profile is the swap defect of the chains' free energy**, which has lane A2's laws
of a box free energy (`boxLaws_gasF`). -/
theorem ctrl_eq_dfc (u : ℝ) {N : ℕ} (hN : 0 < N) :
    ctrl u N = Aperanton.SwapDefectEverySide.dfc
      (gasF (cl u ^ 2) (Real.log (max u 1) / 2)) N (2 * N) (2 * N) (2 * N) := by
  rw [gasF_dfc, ctrl_of_pos u hN, ← pow_mul]

lemma cube_ge_one {N : ℕ} (hN : 0 < N) : (1 : ℝ) ≤ (N : ℝ) ^ 3 :=
  one_le_pow₀ (by exact_mod_cast hN)

lemma clpow_nonneg (u : ℝ) (n : ℕ) : 0 ≤ cl u ^ n := pow_nonneg (cl_nonneg u) n

lemma clpow_le_one (u : ℝ) (n : ℕ) : cl u ^ n ≤ 1 := pow_le_one₀ (cl_nonneg u) (cl_le_one u)

lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have := Real.log_two_gt_d9
  linarith

lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have := Real.log_two_lt_d9
  linarith

lemma ctrl_nonneg (u : ℝ) (N : ℕ) : 0 ≤ ctrl u N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [ctrl_side_zero]
  · rw [ctrl_of_pos u hN]
    have h1 : 0 ≤ 8 * (N : ℝ) ^ 3 * gfun (cl u ^ (2 * N)) :=
      mul_nonneg (by positivity) (gfun_nonneg (clpow_nonneg u _))
    have h2 : 0 ≤ Real.log (max u 1) / 2 :=
      div_nonneg (Real.log_nonneg (le_max_right u 1)) (by norm_num)
    linarith

/-- At a fixed side the base profile does not decrease with `u`. -/
lemma ctrl_mono {u v : ℝ} (h : u ≤ v) (N : ℕ) : ctrl u N ≤ ctrl v N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [ctrl_side_zero, ctrl_side_zero]
  · rw [ctrl_of_pos u hN, ctrl_of_pos v hN]
    have h1 : cl u ^ (2 * N) ≤ cl v ^ (2 * N) := pow_le_pow_left₀ (cl_nonneg u) (cl_mono h) _
    have h2 : gfun (cl u ^ (2 * N)) ≤ gfun (cl v ^ (2 * N)) :=
      gfun_mono (clpow_nonneg u _) h1 (clpow_le_one v _)
    have h3 : Real.log (max u 1) ≤ Real.log (max v 1) :=
      Real.log_le_log (lt_of_lt_of_le one_pos (le_max_right u 1)) (max_le_max h le_rfl)
    have h4 : 8 * (N : ℝ) ^ 3 * gfun (cl u ^ (2 * N)) ≤
        8 * (N : ℝ) ^ 3 * gfun (cl v ^ (2 * N)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith

/-- From `u = 1` on the base profile is far above the bar at every positive side. -/
lemma ctrl_hot_of_one_le {u : ℝ} (h : 1 ≤ u) {N : ℕ} (hN : 0 < N) : 4 ≤ ctrl u N := by
  rw [ctrl_of_one_le h hN]
  have ha : (1 : ℝ) ≤ (N : ℝ) ^ 3 := cube_ge_one hN
  have hl : 0 ≤ Real.log u := Real.log_nonneg h
  have hL := half_le_log_two
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (by linarith : (0 : ℝ) ≤ Real.log 2)]

/-- A cold box of the base profile has `u < 1`. -/
lemma ctrl_cold_lt_one {u : ℝ} {N : ℕ} (hN : 0 < N) (h : ctrl u N ≤ 1 / 80) : u < 1 := by
  by_contra hge
  have h1 := ctrl_hot_of_one_le (not_lt.mp hge) hN
  linarith

/-- The doubling law of the base profile, at every `u` (no bar is needed). -/
lemma ctrl_doub (u : ℝ) (N : ℕ) : ctrl u (2 * N) ≤ 68 * (ctrl u N) ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [ctrl_side_zero]
  · have h2N : 0 < 2 * N := by omega
    have ha : (1 : ℝ) ≤ (N : ℝ) ^ 3 := cube_ge_one hN
    have ha0 : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by linarith
    have hcast : ((2 * N : ℕ) : ℝ) ^ 3 = 8 * (N : ℝ) ^ 3 := by
      push_cast
      ring
    rcases le_total u 1 with h | h
    · rw [ctrl_of_le_one h hN, ctrl_of_le_one h h2N, hcast]
      have e : cl u ^ (2 * (2 * N)) = (cl u ^ (2 * N)) ^ 2 := by
        rw [show 2 * (2 * N) = 2 * N * 2 by ring, pow_mul]
      rw [e]
      have hy0 := clpow_nonneg u (2 * N)
      have hy1 := clpow_le_one u (2 * N)
      have hG2 := gfun_le (sq_nonneg (cl u ^ (2 * N)))
      have hG := gfun_ge hy0 hy1
      have hG0 := gfun_nonneg hy0
      have hyy : (cl u ^ (2 * N)) ^ 2 ≤ (2 * gfun (cl u ^ (2 * N))) ^ 2 :=
        pow_le_pow_left₀ hy0 (by linarith) 2
      have hstep : gfun ((cl u ^ (2 * N)) ^ 2) ≤ 8 * gfun (cl u ^ (2 * N)) ^ 2 := by
        nlinarith
      have hsq : 0 ≤ gfun (cl u ^ (2 * N)) ^ 2 := sq_nonneg _
      have hfin : 8 * (8 * (N : ℝ) ^ 3) * (8 * gfun (cl u ^ (2 * N)) ^ 2) ≤
          68 * (8 * (N : ℝ) ^ 3 * gfun (cl u ^ (2 * N))) ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg ha0 (sub_nonneg.mpr ha)) hsq, mul_nonneg ha0 hsq]
      calc 8 * (8 * (N : ℝ) ^ 3) * gfun ((cl u ^ (2 * N)) ^ 2)
          ≤ 8 * (8 * (N : ℝ) ^ 3) * (8 * gfun (cl u ^ (2 * N)) ^ 2) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ ≤ 68 * (8 * (N : ℝ) ^ 3 * gfun (cl u ^ (2 * N))) ^ 2 := hfin
    · rw [ctrl_of_one_le h hN, ctrl_of_one_le h h2N, hcast]
      have hl : 0 ≤ Real.log u := Real.log_nonneg h
      have hL := half_le_log_two
      have haL : 1 / 2 ≤ (N : ℝ) ^ 3 * Real.log 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr ha) (by linarith : (0 : ℝ) ≤ Real.log 2)]
      obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = 8 * (N : ℝ) ^ 3 * Real.log 2 + Real.log u / 2 := ⟨_, rfl⟩
      rw [← hXdef]
      have hX4 : 4 ≤ X := by
        rw [hXdef]
        linarith
      have hXX : 4 * X ≤ X ^ 2 := by nlinarith
      have hlin : 8 * (8 * (N : ℝ) ^ 3) * Real.log 2 + Real.log u / 2 ≤ 272 * X := by
        rw [hXdef]
        linarith
      linarith

/-- Below `u = 1` the base profile doubles with the constant eight. -/
lemma ctrl_doub_eight {u : ℝ} (h : u ≤ 1) (N : ℕ) : ctrl u (2 * N) ≤ 8 * (ctrl u N) ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [ctrl_side_zero]
  · have h2N : 0 < 2 * N := by omega
    have ha : (1 : ℝ) ≤ (N : ℝ) ^ 3 := cube_ge_one hN
    have ha0 : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by linarith
    have hcast : ((2 * N : ℕ) : ℝ) ^ 3 = 8 * (N : ℝ) ^ 3 := by
      push_cast
      ring
    rw [ctrl_of_le_one h hN, ctrl_of_le_one h h2N, hcast]
    have e : cl u ^ (2 * (2 * N)) = (cl u ^ (2 * N)) ^ 2 := by
      rw [show 2 * (2 * N) = 2 * N * 2 by ring, pow_mul]
    rw [e]
    have hy0 := clpow_nonneg u (2 * N)
    have hy1 := clpow_le_one u (2 * N)
    have hG2 := gfun_le (sq_nonneg (cl u ^ (2 * N)))
    have hG := gfun_ge hy0 hy1
    have hG0 := gfun_nonneg hy0
    have hyy : (cl u ^ (2 * N)) ^ 2 ≤ (2 * gfun (cl u ^ (2 * N))) ^ 2 :=
      pow_le_pow_left₀ hy0 (by linarith) 2
    have hstep : gfun ((cl u ^ (2 * N)) ^ 2) ≤ 8 * gfun (cl u ^ (2 * N)) ^ 2 := by
      nlinarith
    have hsq : 0 ≤ gfun (cl u ^ (2 * N)) ^ 2 := sq_nonneg _
    have hfin : 8 * (8 * (N : ℝ) ^ 3) * (8 * gfun (cl u ^ (2 * N)) ^ 2) ≤
        8 * (8 * (N : ℝ) ^ 3 * gfun (cl u ^ (2 * N))) ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg ha0 (sub_nonneg.mpr ha)) hsq, mul_nonneg ha0 hsq]
    calc 8 * (8 * (N : ℝ) ^ 3) * gfun ((cl u ^ (2 * N)) ^ 2)
        ≤ 8 * (8 * (N : ℝ) ^ 3) * (8 * gfun (cl u ^ (2 * N)) ^ 2) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ ≤ 8 * (8 * (N : ℝ) ^ 3 * gfun (cl u ^ (2 * N))) ^ 2 := hfin

/-- Between a side and at most its double the base profile grows at most by the factor eight. -/
lemma ctrl_le_eight (u : ℝ) {L M : ℕ} (hL : 0 < L) (hLM : L ≤ M) (hM2 : M ≤ 2 * L) :
    ctrl u M ≤ 8 * ctrl u L := by
  have hM : 0 < M := lt_of_lt_of_le hL hLM
  rw [ctrl_of_pos u hL, ctrl_of_pos u hM]
  have hy : cl u ^ (2 * M) ≤ cl u ^ (2 * L) :=
    pow_le_pow_of_le_one (cl_nonneg u) (cl_le_one u) (by omega)
  have hg : gfun (cl u ^ (2 * M)) ≤ gfun (cl u ^ (2 * L)) :=
    gfun_mono (clpow_nonneg u _) hy (clpow_le_one u _)
  have hg0 : 0 ≤ gfun (cl u ^ (2 * M)) := gfun_nonneg (clpow_nonneg u _)
  have hl : 0 ≤ Real.log (max u 1) := Real.log_nonneg (le_max_right u 1)
  have hMr : (M : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hM2
  have hM3 : (M : ℝ) ^ 3 ≤ (2 * (L : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg M) hMr 3
  have e : (2 * (L : ℝ)) ^ 3 = 8 * (L : ℝ) ^ 3 := by ring
  rw [e] at hM3
  have h1 : (M : ℝ) ^ 3 * gfun (cl u ^ (2 * M)) ≤ 8 * (L : ℝ) ^ 3 * gfun (cl u ^ (2 * L)) :=
    mul_le_mul hM3 hg hg0 (by positivity)
  linarith

/-- The sharp enlargement law of the base profile. -/
lemma ctrl_sharp (u : ℝ) {L M : ℕ} (hL : 0 < L) (h3 : 3 * L ≤ 2 * M) (hM2 : M ≤ 2 * L)
    (hA : ctrl u L ≤ 41 / 10000) : ctrl u M ≤ 21 / 10 * ctrl u L := by
  have hM : 0 < M := by omega
  have hu : u < 1 := by
    by_contra hge
    have h4 := ctrl_hot_of_one_le (not_lt.mp hge) hL
    linarith
  rw [ctrl_of_le_one hu.le hL] at hA ⊢
  rw [ctrl_of_le_one hu.le hM]
  have ha : (1 : ℝ) ≤ (L : ℝ) ^ 3 := cube_ge_one hL
  have ha0 : (0 : ℝ) ≤ (L : ℝ) ^ 3 := by linarith
  have hc0 := cl_nonneg u
  have hc1 := cl_le_one u
  have hy0 := clpow_nonneg u (2 * L)
  have hy1 := clpow_le_one u (2 * L)
  have hG := gfun_ge hy0 hy1
  have hy : cl u ^ (2 * L) ≤ 1 / 900 := by
    nlinarith [mul_nonneg ha0 (sub_nonneg.mpr hG), mul_nonneg (sub_nonneg.mpr ha) hy0]
  have hcL : cl u ^ L ≤ 1 / 30 := by
    have hsq : (cl u ^ L) ^ 2 ≤ (1 / 30 : ℝ) ^ 2 := by
      rw [← pow_mul, show L * 2 = 2 * L by ring, show (1 / 30 : ℝ) ^ 2 = 1 / 900 by norm_num]
      exact hy
    exact (pow_le_pow_iff_left₀ (clpow_nonneg u L) (by norm_num) two_ne_zero).mp hsq
  have hyM : cl u ^ (2 * M) ≤ cl u ^ (2 * L) * cl u ^ L := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one hc0 hc1 (by omega)
  have hyL30 := mul_le_mul_of_nonneg_left hcL hy0
  have hyM' : cl u ^ (2 * M) ≤ cl u ^ (2 * L) / 30 := by linarith
  have hgM := gfun_le (clpow_nonneg u (2 * M))
  have hgM0 := gfun_nonneg (clpow_nonneg u (2 * M))
  have hMr : (M : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hM2
  have hM3 : (M : ℝ) ^ 3 ≤ (2 * (L : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg M) hMr 3
  have e : (2 * (L : ℝ)) ^ 3 = 8 * (L : ℝ) ^ 3 := by ring
  rw [e] at hM3
  have h1 : (M : ℝ) ^ 3 * gfun (cl u ^ (2 * M)) ≤
      8 * (L : ℝ) ^ 3 * (2 * (cl u ^ (2 * L) / 30)) :=
    mul_le_mul hM3 (by linarith) hgM0 (by positivity)
  have h2 : (L : ℝ) ^ 3 * (cl u ^ (2 * L) / 2) ≤ (L : ℝ) ^ 3 * gfun (cl u ^ (2 * L)) :=
    mul_le_mul_of_nonneg_left hG ha0
  have h0 : 0 ≤ (L : ℝ) ^ 3 * cl u ^ (2 * L) := mul_nonneg ha0 hy0
  linarith

/-- The comparison of two sides for the base profile. -/
lemma ctrl_side (u : ℝ) {m N : ℕ} (hm : 0 < m) (hmN : m ≤ N) :
    (m : ℝ) ^ 3 * ctrl u N ≤ 22 * (N : ℝ) ^ 3 * ctrl u m := by
  have hN : 0 < N := lt_of_lt_of_le hm hmN
  rw [ctrl_of_pos u hm, ctrl_of_pos u hN]
  have hy : cl u ^ (2 * N) ≤ cl u ^ (2 * m) :=
    pow_le_pow_of_le_one (cl_nonneg u) (cl_le_one u) (by omega)
  have hg : gfun (cl u ^ (2 * N)) ≤ gfun (cl u ^ (2 * m)) :=
    gfun_mono (clpow_nonneg u _) hy (clpow_le_one u _)
  have hg0 : 0 ≤ gfun (cl u ^ (2 * m)) := gfun_nonneg (clpow_nonneg u _)
  have hl : 0 ≤ Real.log (max u 1) := Real.log_nonneg (le_max_right u 1)
  have hm0 : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
  have hN0 : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by positivity
  have hmN3 : (m : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg m) (Nat.cast_le.mpr hmN) 3
  have h1 : (m : ℝ) ^ 3 * (N : ℝ) ^ 3 * gfun (cl u ^ (2 * N)) ≤
      (m : ℝ) ^ 3 * (N : ℝ) ^ 3 * gfun (cl u ^ (2 * m)) :=
    mul_le_mul_of_nonneg_left hg (mul_nonneg hm0 hN0)
  have h2 : (m : ℝ) ^ 3 * Real.log (max u 1) ≤ (N : ℝ) ^ 3 * Real.log (max u 1) :=
    mul_le_mul_of_nonneg_right hmN3 hl
  have h3 : 0 ≤ (m : ℝ) ^ 3 * (N : ℝ) ^ 3 * gfun (cl u ^ (2 * m)) :=
    mul_nonneg (mul_nonneg hm0 hN0) hg0
  have h4 : 0 ≤ (N : ℝ) ^ 3 * Real.log (max u 1) := mul_nonneg hN0 hl
  nlinarith

lemma ctrl_lip (u v : ℝ) (N : ℕ) :
    |ctrl v N - ctrl u N| ≤ 384 * (N : ℝ) ^ 4 * |v - u| := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [ctrl_side_zero]
  · rw [ctrl_of_pos v hN, ctrl_of_pos u hN]
    have hd : 0 ≤ |v - u| := abs_nonneg _
    have h1 := abs_pow_sub_pow_le_unit (cl_nonneg v) (cl_le_one v) (cl_nonneg u) (cl_le_one u)
      (2 * N)
    have h2 := abs_cl_sub_le u v
    have h3 := abs_log_max_sub_le u v
    have hg := abs_gfun_sub_le (clpow_nonneg u (2 * N)) (clpow_le_one u (2 * N))
      (clpow_nonneg v (2 * N)) (clpow_le_one v (2 * N))
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN3 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := cube_ge_one hN
    have hcast : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by norm_num
    rw [hcast] at h1
    have h1' : |cl v ^ (2 * N) - cl u ^ (2 * N)| ≤ 2 * (N : ℝ) * |v - u| :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hg' : |gfun (cl v ^ (2 * N)) - gfun (cl u ^ (2 * N))| ≤ 4 * (N : ℝ) * |v - u| := by
      linarith
    have key : 8 * (N : ℝ) ^ 3 * gfun (cl v ^ (2 * N)) + Real.log (max v 1) / 2 -
        (8 * (N : ℝ) ^ 3 * gfun (cl u ^ (2 * N)) + Real.log (max u 1) / 2) =
        8 * (N : ℝ) ^ 3 * (gfun (cl v ^ (2 * N)) - gfun (cl u ^ (2 * N))) +
          (Real.log (max v 1) - Real.log (max u 1)) / 2 := by ring
    rw [key]
    have ha : |8 * (N : ℝ) ^ 3 * (gfun (cl v ^ (2 * N)) - gfun (cl u ^ (2 * N)))| =
        8 * (N : ℝ) ^ 3 * |gfun (cl v ^ (2 * N)) - gfun (cl u ^ (2 * N))| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8 * (N : ℝ) ^ 3)]
    have hb : |(Real.log (max v 1) - Real.log (max u 1)) / 2| =
        |Real.log (max v 1) - Real.log (max u 1)| / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri := abs_add_le (8 * (N : ℝ) ^ 3 * (gfun (cl v ^ (2 * N)) - gfun (cl u ^ (2 * N))))
      ((Real.log (max v 1) - Real.log (max u 1)) / 2)
    rw [ha, hb] at htri
    have hmul : 8 * (N : ℝ) ^ 3 * |gfun (cl v ^ (2 * N)) - gfun (cl u ^ (2 * N))| ≤
        8 * (N : ℝ) ^ 3 * (4 * (N : ℝ) * |v - u|) :=
      mul_le_mul_of_nonneg_left hg' (by positivity)
    have hN4 : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ hN1
    have hfin : (32 * (N : ℝ) ^ 4 + 1 / 2) * |v - u| ≤ 384 * (N : ℝ) ^ 4 * |v - u| := by
      refine mul_le_mul_of_nonneg_right ?_ hd
      linarith
    have hpow : 8 * (N : ℝ) ^ 3 * (4 * (N : ℝ) * |v - u|) = 32 * (N : ℝ) ^ 4 * |v - u| := by ring
    rw [hpow] at hmul
    have hexp : (32 * (N : ℝ) ^ 4 + 1 / 2) * |v - u| =
        32 * (N : ℝ) ^ 4 * |v - u| + |v - u| / 2 := by ring
    rw [hexp] at hfin
    linarith

lemma ctrl_lin {u : ℝ} (hu : 0 ≤ u) {N : ℕ} (hN : 0 < N) :
    ctrl u N ≤ 384 * (N : ℝ) ^ 4 * u := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ha : (1 : ℝ) ≤ (N : ℝ) ^ 3 := cube_ge_one hN
  have ha0 : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by linarith
  have hN4 : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 4 := by
    have e : (N : ℝ) ^ 4 = (N : ℝ) ^ 3 * (N : ℝ) := by ring
    rw [e]
    nlinarith [mul_nonneg ha0 (sub_nonneg.mpr hN1)]
  rcases le_total u 1 with h | h
  · rw [ctrl_of_le_one h hN, cl_of_mem hu h]
    have h1 : u ^ (2 * N) ≤ u ^ 1 := pow_le_pow_of_le_one hu h (by omega)
    rw [pow_one] at h1
    have hg := gfun_le (pow_nonneg hu (2 * N))
    have h2 : (N : ℝ) ^ 3 * gfun (u ^ (2 * N)) ≤ (N : ℝ) ^ 3 * (2 * u) :=
      mul_le_mul_of_nonneg_left (by linarith) ha0
    have h3 : (N : ℝ) ^ 3 * u ≤ (N : ℝ) ^ 4 * u := mul_le_mul_of_nonneg_right hN4 hu
    have h0 : 0 ≤ (N : ℝ) ^ 3 * u := mul_nonneg ha0 hu
    linarith
  · rw [ctrl_of_one_le h hN]
    have hu0 : 0 ≤ u := le_trans zero_le_one h
    have hl : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos h)
    have hL := log_two_le_one
    have h6 : (N : ℝ) ^ 3 * Real.log 2 ≤ (N : ℝ) ^ 3 * 1 := mul_le_mul_of_nonneg_left hL ha0
    have h7 : (N : ℝ) ^ 3 * 1 ≤ (N : ℝ) ^ 4 * u := mul_le_mul hN4 h (by norm_num) (by positivity)
    have h9 : (1 : ℝ) ≤ (N : ℝ) ^ 4 := by linarith
    have h5 : u ≤ (N : ℝ) ^ 4 * u := by nlinarith [mul_nonneg (sub_nonneg.mpr h9) hu0]
    linarith

lemma ctrl_sq {u : ℝ} (hu : 0 ≤ u) {N : ℕ} (hN : 0 < N) :
    ctrl u N ≤ 9216 * (N : ℝ) ^ 8 * u ^ 2 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ha : (1 : ℝ) ≤ (N : ℝ) ^ 3 := cube_ge_one hN
  have ha0 : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by linarith
  have h5 : (1 : ℝ) ≤ (N : ℝ) ^ 5 := one_le_pow₀ hN1
  have hN8 : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 8 := by
    have e : (N : ℝ) ^ 8 = (N : ℝ) ^ 3 * (N : ℝ) ^ 5 := by ring
    rw [e]
    nlinarith [mul_nonneg ha0 (sub_nonneg.mpr h5)]
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  rcases le_total u 1 with h | h
  · rw [ctrl_of_le_one h hN, cl_of_mem hu h]
    have h1 : u ^ (2 * N) ≤ u ^ 2 := pow_le_pow_of_le_one hu h (by omega)
    have hg := gfun_le (pow_nonneg hu (2 * N))
    have h2 : (N : ℝ) ^ 3 * gfun (u ^ (2 * N)) ≤ (N : ℝ) ^ 3 * (2 * u ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) ha0
    have h3 : (N : ℝ) ^ 3 * u ^ 2 ≤ (N : ℝ) ^ 8 * u ^ 2 := mul_le_mul_of_nonneg_right hN8 hu2
    have h0 : 0 ≤ (N : ℝ) ^ 3 * u ^ 2 := mul_nonneg ha0 hu2
    linarith
  · rw [ctrl_of_one_le h hN]
    have hl : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos h)
    have hL := log_two_le_one
    have huu : u ≤ u ^ 2 := by nlinarith
    have h1u2 : (1 : ℝ) ≤ u ^ 2 := by nlinarith
    have h6 : (N : ℝ) ^ 3 * Real.log 2 ≤ (N : ℝ) ^ 3 * 1 := mul_le_mul_of_nonneg_left hL ha0
    have h7 : (N : ℝ) ^ 3 * 1 ≤ (N : ℝ) ^ 8 * u ^ 2 :=
      mul_le_mul hN8 h1u2 (by norm_num) (by positivity)
    have h9 : (1 : ℝ) ≤ (N : ℝ) ^ 8 := by linarith
    have h8 : u ^ 2 ≤ (N : ℝ) ^ 8 * u ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h9) hu2]
    linarith

lemma ctrl_zero (N : ℕ) : ctrl 0 N = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [ctrl_side_zero]
  · have h2N : 2 * N ≠ 0 := by omega
    rw [ctrl_of_le_one zero_le_one hN, cl_of_mem le_rfl zero_le_one, zero_pow h2N, gfun_zero,
      mul_zero]

lemma cube_le_eight_pow (N : ℕ) : (N : ℝ) ^ 3 ≤ (8 : ℝ) ^ N := by
  have h0 : N < 2 ^ N := Nat.lt_two_pow_self
  have h1 : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast h0.le
  have h2 : (N : ℝ) ^ 3 ≤ ((2 : ℝ) ^ N) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg N) h1 3
  have h3 : ((2 : ℝ) ^ N) ^ 3 = (8 : ℝ) ^ N := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h3] at h2
  exact h2

/-- Every box of the base profile with `u ≤ 1/102` is cold. -/
lemma ctrl_cold_of_le {u : ℝ} (h : u ≤ 1 / 102) {N : ℕ} (hN : 0 < N) : ctrl u N ≤ 1 / 80 := by
  have hh1 : (1 / 102 : ℝ) ≤ 1 := by norm_num
  have hh0 : (0 : ℝ) ≤ 1 / 102 := by norm_num
  have h1 : ctrl u N ≤ ctrl (1 / 102) N := ctrl_mono h N
  have h2 : ctrl (1 / 102 : ℝ) N = 8 * (N : ℝ) ^ 3 * gfun ((1 / 102 : ℝ) ^ (2 * N)) := by
    rw [ctrl_of_le_one hh1 hN, cl_of_mem hh0 hh1]
  have hy0 : (0 : ℝ) ≤ (1 / 102 : ℝ) ^ (2 * N) := by positivity
  have hg := gfun_le hy0
  have e : (1 / 102 : ℝ) ^ (2 * N) = (1 / 10404 : ℝ) ^ N := by
    rw [pow_mul]
    norm_num
  have hg' : gfun ((1 / 102 : ℝ) ^ (2 * N)) ≤ 2 * (1 / 10404 : ℝ) ^ N := by
    rw [← e]
    exact hg
  have h3 := cube_le_eight_pow N
  have h4 : (8 : ℝ) ^ N * (1 / 10404 : ℝ) ^ N = (8 / 10404 : ℝ) ^ N := by
    rw [← mul_pow]
    norm_num
  have h5 : (8 / 10404 : ℝ) ^ N ≤ (8 / 10404 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hN
  have h6 : (N : ℝ) ^ 3 * (1 / 10404 : ℝ) ^ N ≤ (8 : ℝ) ^ N * (1 / 10404 : ℝ) ^ N :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  have h7 : (N : ℝ) ^ 3 * gfun ((1 / 102 : ℝ) ^ (2 * N)) ≤
      (N : ℝ) ^ 3 * (2 * (1 / 10404 : ℝ) ^ N) :=
    mul_le_mul_of_nonneg_left hg' (by positivity)
  rw [h2] at h1
  rw [h4] at h6
  rw [pow_one] at h5
  linarith

lemma sqrt_le_exp_ctrl {u : ℝ} (hu : 0 ≤ u) {L : ℕ} (hL : 0 < L) :
    Real.sqrt u ≤ Real.exp (ctrl u L) := by
  rcases le_total u 1 with h | h
  · have h1 : Real.sqrt u ≤ 1 := Real.sqrt_le_one.mpr h
    have h2 : 1 ≤ Real.exp (ctrl u L) := Real.one_le_exp (ctrl_nonneg u L)
    linarith
  · have hu0 : 0 < u := lt_of_lt_of_le one_pos h
    rw [ctrl_of_one_le h hL]
    have e : Real.exp (Real.log u / 2) ^ 2 = u := by
      rw [sq, ← Real.exp_add, add_halves, Real.exp_log hu0]
    have h1 : Real.sqrt u ≤ Real.exp (Real.log u / 2) :=
      Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le, e.ge⟩
    have hL2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h3 : 0 ≤ 8 * (L : ℝ) ^ 3 * Real.log 2 := mul_nonneg (by positivity) hL2
    have h2 : Real.exp (Real.log u / 2) ≤
        Real.exp (8 * (L : ℝ) ^ 3 * Real.log 2 + Real.log u / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    exact h1.trans h2

/-- **The profile of scale `σ`**: the base profile read at the coupling in units of `σ N`. -/
noncomputable def profile (σ : ℕ → ℝ) (β : ℝ) (N : ℕ) : ℝ := ctrl (max β 0 / σ N) N

section Profile

variable {σ : ℕ → ℝ}

lemma profile_nonneg (σ : ℕ → ℝ) (β : ℝ) (N : ℕ) : 0 ≤ profile σ β N := ctrl_nonneg _ _

lemma scale_anti (hσ1 : ∀ N, 1 ≤ σ N) (hσm : Monotone σ) (β : ℝ) {L M : ℕ} (hLM : L ≤ M) :
    max β 0 / σ M ≤ max β 0 / σ L :=
  div_le_div_of_nonneg_left (le_max_right β 0) (lt_of_lt_of_le one_pos (hσ1 L)) (hσm hLM)

/-- **Every profile of a nondecreasing scale `σ ≥ 1` has the twelve laws of the bundle.** -/
theorem softLaws_profile (hσ1 : ∀ N, 1 ≤ σ N) (hσm : Monotone σ) : SoftLaws (profile σ) where
  icrit :=
    { hA_nonneg := profile_nonneg σ
      hdoub := fun β N _ ↦
        (ctrl_mono (scale_anti hσ1 hσm β (by omega : N ≤ 2 * N)) (2 * N)).trans (ctrl_doub _ N) }
  enl :=
    { crude := fun β L M hL hLM hM2 _ ↦ by
        have h1 : profile σ β M ≤ ctrl (max β 0 / σ L) M :=
          ctrl_mono (scale_anti hσ1 hσm β hLM) M
        have h2 := ctrl_le_eight (max β 0 / σ L) hL hLM hM2
        have h0 : 0 ≤ ctrl (max β 0 / σ L) L := ctrl_nonneg _ _
        change profile σ β M ≤ 17 * ctrl (max β 0 / σ L) L
        linarith
      sharp := fun β L M hL h3 hM2 hA ↦ by
        have hLM : L ≤ M := by omega
        have h1 : profile σ β M ≤ ctrl (max β 0 / σ L) M :=
          ctrl_mono (scale_anti hσ1 hσm β hLM) M
        have hA' : ctrl (max β 0 / σ L) L ≤ 41 / 10000 := hA
        have h2 := ctrl_sharp (max β 0 / σ L) hL h3 hM2 hA'
        change profile σ β M ≤ 21 / 10 * ctrl (max β 0 / σ L) L
        linarith }
  side := fun β m N hm hmN ↦ by
    have h1 : profile σ β N ≤ ctrl (max β 0 / σ m) N :=
      ctrl_mono (scale_anti hσ1 hσm β hmN) N
    have h2 := ctrl_side (max β 0 / σ m) hm hmN
    have hm0 : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 hm0
    change (m : ℝ) ^ 3 * profile σ β N ≤ 22 * (N : ℝ) ^ 3 * ctrl (max β 0 / σ m) m
    linarith
  lip := fun β β' N ↦ by
    unfold profile
    have hσN : 0 < σ N := lt_of_lt_of_le one_pos (hσ1 N)
    have h1 := ctrl_lip (max β 0 / σ N) (max β' 0 / σ N) N
    have h2 : |max β' 0 / σ N - max β 0 / σ N| ≤ |β' - β| := by
      rw [← sub_div, abs_div, abs_of_pos hσN]
      have h3 := abs_max_sub_max_le_abs β' β 0
      have h4 : |max β' 0 - max β 0| / σ N ≤ |max β' 0 - max β 0| :=
        div_le_self (abs_nonneg _) (hσ1 N)
      linarith
    have hc : (0 : ℝ) ≤ 384 * (N : ℝ) ^ 4 := by positivity
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hc)
  lin := fun β N hβ hN ↦ by
    unfold profile
    rw [max_eq_left hβ]
    have hσN : 0 < σ N := lt_of_lt_of_le one_pos (hσ1 N)
    have hu0 : 0 ≤ β / σ N := div_nonneg hβ hσN.le
    have hu : β / σ N ≤ β := div_le_self hβ (hσ1 N)
    have h1 := ctrl_lin hu0 hN
    have hc : (0 : ℝ) ≤ 384 * (N : ℝ) ^ 4 := by positivity
    exact h1.trans (mul_le_mul_of_nonneg_left hu hc)
  sq := fun β N hβ hN ↦ by
    unfold profile
    rw [max_eq_left hβ]
    have hσN : 0 < σ N := lt_of_lt_of_le one_pos (hσ1 N)
    have hu0 : 0 ≤ β / σ N := div_nonneg hβ hσN.le
    have hu : β / σ N ≤ β := div_le_self hβ (hσ1 N)
    have h1 := ctrl_sq hu0 hN
    have hsq : (β / σ N) ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ hu0 hu 2
    have hc : (0 : ℝ) ≤ 9216 * (N : ℝ) ^ 8 := by positivity
    exact h1.trans (mul_le_mul_of_nonneg_left hsq hc)
  clamp := fun β N ↦ by
    unfold profile
    rw [max_eq_left (le_max_right β 0)]
  zero := fun N ↦ by
    unfold profile
    rw [max_self, zero_div, ctrl_zero]
  side_zero := fun β ↦ ctrl_side_zero _
  hot := fun L hL ↦ by
    have hσL : 0 < σ L := lt_of_lt_of_le one_pos (hσ1 L)
    refine ⟨Real.sqrt (1 / σ L), Real.sqrt_pos.mpr (by positivity), fun β hβ ↦ ?_⟩
    have hβ0 : 0 ≤ β := le_trans zero_le_one hβ
    unfold profile
    rw [max_eq_left hβ0]
    have hu0 : 0 ≤ β / σ L := div_nonneg hβ0 hσL.le
    have hinv0 : (0 : ℝ) ≤ 1 / σ L := by positivity
    have e : Real.sqrt (1 / σ L) * Real.sqrt β = Real.sqrt (β / σ L) := by
      rw [← Real.sqrt_mul hinv0 β, one_div, inv_mul_eq_div]
    rw [e]
    exact sqrt_le_exp_ctrl hu0 hL
  double75 := fun β N h ↦ by
    have h1 : profile σ β (2 * N) ≤ ctrl (max β 0 / σ N) (2 * N) :=
      ctrl_mono (scale_anti hσ1 hσm β (by omega : N ≤ 2 * N)) (2 * N)
    have h2 := ctrl_doub (max β 0 / σ N) N
    have h' : ctrl (max β 0 / σ N) N ≤ 1 / 75 := h
    have h0 : 0 ≤ ctrl (max β 0 / σ N) N := ctrl_nonneg _ _
    have h3 : (ctrl (max β 0 / σ N) N) ^ 2 ≤ 1 / 5625 := by
      nlinarith [mul_nonneg h0 (sub_nonneg.mpr h')]
    change profile σ β (2 * N) ≤ 1 / 80
    linarith
  sharp_doub := fun β N hq ↦ by
    have hq' : SwapDefectChain.q0_4d (ctrl (max β 0 / σ N) N) ≤ Real.log 2 := hq
    have h0 : 0 ≤ ctrl (max β 0 / σ N) N := ctrl_nonneg _ _
    have h8 := q0_ge h0
    have hF := F_sharp_ge_sq h0 hq'
    have hx2 : 0 ≤ (ctrl (max β 0 / σ N) N) ^ 2 := sq_nonneg _
    change profile σ β (2 * N) ≤ SwapDefectSpine.F_4d_sharp (ctrl (max β 0 / σ N) N)
    rcases Nat.eq_zero_or_pos N with hN0 | hN
    · have hz : profile σ β (2 * N) = 0 := by
        simp [hN0, profile, ctrl_side_zero]
      rw [hz]
      linarith
    · have hu : max β 0 / σ N ≤ 1 := by
        by_contra hgt
        have h4 := ctrl_hot_of_one_le (not_le.mp hgt).le hN
        have hl := log_two_le_one
        linarith
      have h1 : profile σ β (2 * N) ≤ ctrl (max β 0 / σ N) (2 * N) :=
        ctrl_mono (scale_anti hσ1 hσm β (by omega : N ≤ 2 * N)) (2 * N)
      have h2 := ctrl_doub_eight hu N
      linarith

/-- A cold box of the profile lies below its scale. -/
theorem profile_cold_lt (hσ1 : ∀ N, 1 ≤ σ N) {β : ℝ} {N : ℕ} (hN : 0 < N)
    (h : profile σ β N ≤ 1 / 80) : β < σ N := by
  have hσN : 0 < σ N := lt_of_lt_of_le one_pos (hσ1 N)
  have h' : ctrl (max β 0 / σ N) N ≤ 1 / 80 := h
  have h1 : max β 0 / σ N < 1 := ctrl_cold_lt_one hN h'
  rw [div_lt_one hσN] at h1
  exact lt_of_le_of_lt (le_max_left β 0) h1

/-- Every box of the profile at a coupling up to `1/102` of its scale is cold. -/
theorem profile_cold_of_le (hσ1 : ∀ N, 1 ≤ σ N) {β : ℝ} {N : ℕ} (hN : 0 < N)
    (h : β ≤ σ N / 102) : profile σ β N ≤ 1 / 80 := by
  have hσN : 0 < σ N := lt_of_lt_of_le one_pos (hσ1 N)
  unfold profile
  refine ctrl_cold_of_le ?_ hN
  rw [div_le_iff₀ hσN]
  have h2 : max β 0 ≤ σ N / 102 := max_le h (by positivity)
  linarith

/-- **A bounded scale has no rate.** -/
theorem profile_no_rate_of_bounded (hσ1 : ∀ N, 1 ≤ σ N) {B : ℝ} (hB : ∀ N, σ N ≤ B) :
    IsEmpty (ColdWithARate (profile σ)) := by
  refine ⟨fun c ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt ((B - c.β_lo) / c.δ)
  have h1 : B - c.β_lo < (m : ℝ) * c.δ := (div_lt_iff₀ c.hδ).mp hm
  have h2 := c.hβ_lin m
  have h3 := profile_cold_lt hσ1 (rungN_pos c.hM m) (c.hcold m)
  have h4 := hB (rungN c.M m)
  linarith

end Profile

/-- **THE CONTROL**: the profile of the constant scale one.  For `0 ≤ β ≤ 1` it is the swap defect
`8 N³ gfun (β^(2N))` of independent two-state chains whose gap `-2 log β` a link closes at
`β = 1`; it is a function, not a lattice gauge theory. -/
noncomputable def control : ℝ → ℕ → ℝ := profile fun _ ↦ 1

/-- the logarithmic scale `1 + log₁₃ N` -/
noncomputable def logScale (N : ℕ) : ℝ := 1 + (Nat.log 13 N : ℝ)

lemma one_le_logScale (N : ℕ) : 1 ≤ logScale N := by
  unfold logScale
  have : (0 : ℝ) ≤ (Nat.log 13 N : ℝ) := Nat.cast_nonneg _
  linarith

lemma logScale_mono : Monotone logScale := by
  intro a b hab
  unfold logScale
  have : (Nat.log 13 a : ℝ) ≤ (Nat.log 13 b : ℝ) := Nat.cast_le.mpr (Nat.log_mono_right hab)
  linarith

/-- **The control has the twelve laws of the bundle.** -/
theorem softLaws_control : SoftLaws control :=
  softLaws_profile (fun _ ↦ le_rfl) monotone_const

/-- **The control has no rate**: every cold box of it has a coupling below one. -/
theorem control_no_rate : IsEmpty (ColdWithARate control) :=
  profile_no_rate_of_bounded (σ := fun _ ↦ (1 : ℝ)) (fun _ ↦ le_rfl) (B := 1) fun _ ↦ le_rfl

/-- The control is cold at every positive side up to the coupling `1/102`. -/
theorem control_cold_of_le {β : ℝ} (h : β ≤ 1 / 102) {N : ℕ} (hN : 0 < N) :
    control β N ≤ 1 / 80 :=
  profile_cold_of_le (σ := fun _ ↦ (1 : ℝ)) (fun _ ↦ le_rfl) hN
    (show β ≤ (1 : ℝ) / 102 from h)

lemma control_eq_ctrl (β : ℝ) (N : ℕ) : control β N = ctrl (max β 0) N := by
  change ctrl (max β 0 / 1) N = ctrl (max β 0) N
  rw [div_one]

lemma control_of_mem {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) {N : ℕ} (hN : 0 < N) :
    control β N = 8 * (N : ℝ) ^ 3 * gfun (β ^ (2 * N)) := by
  rw [control_eq_ctrl, max_eq_left h0, ctrl_of_le_one h1 hN, cl_of_mem h0 h1]

/-- **From the coupling one on the control is hot at every side**, with a defect of at least `4`:
no doubling of the side cools a box there.  (For Wilson's SU(2) theory the expected law is the
opposite one, a defect that falls under the doublings of the side at one coupling whatever its
size; in the kernel a doubling cools only a box whose defect is at most `1/75`,
`SoftLaws.double75`.) -/
theorem control_hot_of_one_le {β : ℝ} (h : 1 ≤ β) {N : ℕ} (hN : 0 < N) : 4 ≤ control β N := by
  rw [control_eq_ctrl, max_eq_left (le_trans zero_le_one h)]
  exact ctrl_hot_of_one_le h hN

/-- **The control is, at every coupling, the swap defect of a box free energy with lane A2's laws
of a box free energy**: the free energy of independent periodic two-state chains on the lattice
lines, plus a constant. -/
theorem control_is_box_defect (β : ℝ) :
    ∃ F : ℕ → ℕ → ℕ → ℕ → ℝ, Aperanton.SwapDefectEverySide.BoxLaws F ∧
      ∀ N : ℕ, 0 < N →
        control β N = Aperanton.SwapDefectEverySide.dfc F N (2 * N) (2 * N) (2 * N) := by
  refine ⟨gasF (cl (max β 0) ^ 2) (Real.log (max (max β 0) 1) / 2), ?_, fun N hN ↦ ?_⟩
  · exact boxLaws_gasF (sq_nonneg _) (pow_le_one₀ (cl_nonneg _) (cl_le_one _))
      (div_nonneg (Real.log_nonneg (le_max_right _ 1)) (by norm_num))
  · rw [control_eq_ctrl]
    exact ctrl_eq_dfc _ hN

/-- **A TERM OF `ColdWithARate` FOR A FUNCTION THAT IS NOT A DEFECT.**  The profile of the
logarithmic scale has a cold schedule with a rate.  This is NOT a term of the cold field of the
bridge: the cold field is `ColdWithARate` of the swap defect of Wilson's SU(2) theory, and no
term of it exists. -/
theorem logProfile_rate : Nonempty (ColdWithARate (profile logScale)) := by
  refine ⟨{
    M := 1
    hM := one_pos
    β_lo := 1 / 102
    δ := 1 / 102
    hδ := by norm_num
    β_cold := fun m ↦ logScale (rungN 1 m) / 102
    hβ_lin := fun m ↦ ?_
    hcold := fun m ↦ profile_cold_of_le one_le_logScale (rungN_pos one_pos m) le_rfl }⟩
  have hlog : Nat.log 13 (rungN 1 m) = m := by
    unfold rungN
    rw [mul_one]
    exact Nat.log_pow (by norm_num) m
  unfold logScale
  rw [hlog]
  linarith

/-- **THE TWELVE LAWS OF THE BUNDLE NEITHER GIVE NOR EXCLUDE A RATE.**  One function has the
twelve laws and no rate (the control); another has the twelve laws and a rate (the profile of
the logarithmic scale).  Neither function is the swap defect of a lattice gauge theory. -/
theorem softLaws_independent_of_rate :
    (∃ A : ℝ → ℕ → ℝ, SoftLaws A ∧ IsEmpty (ColdWithARate A)) ∧
      (∃ A : ℝ → ℕ → ℝ, SoftLaws A ∧ Nonempty (ColdWithARate A)) :=
  ⟨⟨control, softLaws_control, control_no_rate⟩,
    ⟨profile logScale, softLaws_profile one_le_logScale logScale_mono, logProfile_rate⟩⟩

/-- Below the coupling one the control is cold at some side. -/
theorem control_cold_of_lt_one {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) :
    ∃ N : ℕ, 0 < N ∧ control β N ≤ 1 / 80 := by
  have habs : |β ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg β)]
    nlinarith
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one 3 habs
  have hev := (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1280))).and
    (Filter.eventually_gt_atTop 0)
  obtain ⟨N, hN1, hN0⟩ := hev.exists
  refine ⟨N, hN0, ?_⟩
  rw [control_of_mem h0 h1.le hN0]
  have hg := gfun_le (pow_nonneg h0 (2 * N))
  have e : β ^ (2 * N) = (β ^ 2) ^ N := pow_mul β 2 N
  rw [e] at hg ⊢
  have hN3 : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by positivity
  have h2 := mul_le_mul_of_nonneg_left hg hN3
  have hN1' : (N : ℝ) ^ 3 * (β ^ 2) ^ N < 1 / 1280 := hN1
  linarith

/-- **THE CONTROL VIOLATES THE ESTIMATE OF ONE RUNG AT EVERY STEP FREE OF THE SIDE.**  For every
`δ > 0` there are a side `N` and a coupling `β` with the box `(β, N)` cold and the defect of the
side `13 N` rising by more than `163/40000` from `β` to `β + δ` (compare
`lastCold_thirteen_gain_of_rise`). -/
theorem control_rise_unbounded {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ ∃ β : ℝ, control β N ≤ 1 / 80 ∧
      163 / 40000 < control (β + δ) (13 * N) - control β (13 * N) := by
  have hb0 : (0 : ℝ) ≤ max (1 - δ) 0 := le_max_right _ _
  have hb1 : max (1 - δ) 0 < 1 := max_lt (by linarith) one_pos
  obtain ⟨N, hN, hcold⟩ := control_cold_of_lt_one hb0 hb1
  refine ⟨N, hN, max (1 - δ) 0, hcold, ?_⟩
  have h13 : 0 < 13 * N := by omega
  have hhot : 4 ≤ control (max (1 - δ) 0 + δ) (13 * N) :=
    control_hot_of_one_le (by linarith [le_max_left (1 - δ) 0]) h13
  have hcold13 : control (max (1 - δ) 0) (13 * N) ≤ control (max (1 - δ) 0) N :=
    thirteen_of_laws softLaws_control.icrit softLaws_control.enl _ N hcold
  linarith

/-- **THE CONTROL VIOLATES EVERY SIDE-FREE SLOPE BOUND ABOVE A COLD BOX.**  For every `K` there
are a side `N` and couplings `β < β'` with the box `(β, N)` cold and
`control β' N - control β N > K (β' - β)`. -/
theorem control_slope_unbounded (K : ℝ) :
    ∃ N : ℕ, 0 < N ∧ ∃ β β' : ℝ, β < β' ∧ control β N ≤ 1 / 80 ∧
      K * (β' - β) < control β' N - control β N := by
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = 1 / (|K| + 1) := ⟨_, rfl⟩
  have hK1 : 0 < |K| + 1 := by positivity
  have hδ : 0 < δ := by
    rw [hδdef]
    positivity
  have hKδ : K * δ ≤ 1 := by
    rw [hδdef, mul_one_div, div_le_one hK1]
    linarith [le_abs_self K]
  have hb0 : (0 : ℝ) ≤ max (1 - δ) 0 := le_max_right _ _
  have hb1 : max (1 - δ) 0 < 1 := max_lt (by linarith) one_pos
  obtain ⟨N, hN, hcold⟩ := control_cold_of_lt_one hb0 hb1
  refine ⟨N, hN, max (1 - δ) 0, max (1 - δ) 0 + δ, by linarith, hcold, ?_⟩
  have hhot : 4 ≤ control (max (1 - δ) 0 + δ) N :=
    control_hot_of_one_le (by linarith [le_max_left (1 - δ) 0]) hN
  have e : K * (max (1 - δ) 0 + δ - max (1 - δ) 0) = K * δ := by ring
  rw [e]
  linarith

/-- At a fixed side the control does not decrease with the coupling: its cold couplings at a
side form a down-set. -/
theorem control_mono {β β' : ℝ} (h : β ≤ β') (N : ℕ) : control β N ≤ control β' N := by
  rw [control_eq_ctrl, control_eq_ctrl]
  exact ctrl_mono (max_le_max h le_rfl) N

/-- **THE CONTROL VIOLATES THE HYPOTHESIS OF LANE A15'S REDUCTION AT EVERY STEP.**  For every
`δ > 0` there are a side `N` and a cold box `(β, N)` of the control whose side is hot at the
coupling `β + δ`, with a defect of at least `4`.  By `control_mono` the same holds at every
later cold coupling of that side.  (`Klitys.coldWithARate_of_bar_above` asks, of the SU(2)
defect, a defect of at most `1/75` at the coupling `lastCold N + δ`, for one `δ` at every
dyadic side; for SU(2) that hypothesis is neither proved nor refuted.) -/
theorem control_bar_above_fails {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ ∃ β : ℝ, control β N ≤ 1 / 80 ∧ 4 ≤ control (β + δ) N := by
  have hb0 : (0 : ℝ) ≤ max (1 - δ) 0 := le_max_right _ _
  have hb1 : max (1 - δ) 0 < 1 := max_lt (by linarith) one_pos
  obtain ⟨N, hN, hcold⟩ := control_cold_of_lt_one hb0 hb1
  exact ⟨N, hN, max (1 - δ) 0, hcold,
    control_hot_of_one_le (by linarith [le_max_left (1 - δ) 0]) hN⟩

/-- **THE CONTROL IS NOT DIFFERENTIABLE AT THE COUPLING ONE**, at any positive side: its slope is
`0` from below and `1/2` from above.  The SU(2) defect is differentiable at every positive
coupling (`Klitys.su2_swapDefect_differentiableAt`): that is a law of the kernel which the
control does not have, and which is not in the bundle. -/
theorem control_not_differentiableAt_one {N : ℕ} (hN : 0 < N) :
    ¬ DifferentiableAt ℝ (fun b : ℝ ↦ control b N) 1 := by
  intro hd
  have hD := hd.hasDerivAt
  -- from above: `control b N = 8 N³ log 2 + log b / 2` on `[1, ∞)`
  have hR : HasDerivWithinAt (fun b : ℝ ↦ control b N) (1 / 2) (Set.Ici 1) 1 := by
    have h1 : HasDerivAt (fun b : ℝ ↦ 8 * (N : ℝ) ^ 3 * Real.log 2 + Real.log b / 2)
        (1 / 2) 1 := by
      have hlog := Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)
      have h2 := (hlog.div_const 2).const_add (8 * (N : ℝ) ^ 3 * Real.log 2)
      convert h2 using 1
      norm_num
    refine h1.hasDerivWithinAt.congr (fun b hb ↦ ?_) ?_
    · have hb1 : (1 : ℝ) ≤ b := hb
      change control b N = 8 * (N : ℝ) ^ 3 * Real.log 2 + Real.log b / 2
      rw [control_eq_ctrl, max_eq_left (le_trans zero_le_one hb1), ctrl_of_one_le hb1 hN]
    · rw [control_eq_ctrl, max_eq_left zero_le_one, ctrl_of_one_le le_rfl hN]
  -- from below: `control b N = 8 N³ gfun (b^(2N))` on `[0, 1]`
  have hL : HasDerivWithinAt (fun b : ℝ ↦ control b N) 0 (Set.Icc 0 1) 1 := by
    have hp : HasDerivAt (fun b : ℝ ↦ b ^ (2 * N)) (((2 * N : ℕ) : ℝ) * 1 ^ (2 * N - 1)) 1 :=
      hasDerivAt_pow (2 * N) 1
    have hne1 : (1 : ℝ) + 1 ^ (2 * N) ≠ 0 := by norm_num
    have hne2 : (1 : ℝ) + ((1 : ℝ) ^ (2 * N)) ^ 2 ≠ 0 := by norm_num
    have hlog1 := (hp.const_add 1).log hne1
    have hlog2 := ((hp.pow 2).const_add 1).log hne2
    have h := ((hlog1.const_mul 2).sub hlog2).const_mul (8 * (N : ℝ) ^ 3)
    have h1 : HasDerivAt (fun b : ℝ ↦ 8 * (N : ℝ) ^ 3 * gfun (b ^ (2 * N))) 0 1 := by
      unfold gfun
      convert h using 1
      simp only [Pi.pow_apply, one_pow, mul_one]
      push_cast
      ring
    refine h1.hasDerivWithinAt.congr (fun b hb ↦ ?_) ?_
    · exact control_of_mem hb.1 hb.2 hN
    · exact control_of_mem zero_le_one le_rfl hN
  have e1 := (uniqueDiffWithinAt_Ici (1 : ℝ)).eq_deriv _ hD.hasDerivWithinAt hR
  have e2 := ((uniqueDiffOn_Icc (zero_lt_one' ℝ)) 1 ⟨zero_le_one, le_rfl⟩).eq_deriv _
    hD.hasDerivWithinAt hL
  rw [e2] at e1
  norm_num at e1

end Aperanton.LastColdRateControl

#print axioms Aperanton.LastColdRateControl.thirteen_strict_of_laws
#print axioms Aperanton.LastColdRateControl.cold_every_side_of_unit
#print axioms Aperanton.LastColdRateControl.su2_cold_every_side
#print axioms Aperanton.LastColdRateControl.lastCold_ge_every_side
#print axioms Aperanton.LastColdRateControl.lastCold_le_far
#print axioms Aperanton.LastColdRateControl.lastCold_ge_of_thirtyTwo_le
#print axioms Aperanton.LastColdRateControl.lastCold_thirteen_gain_of_rise
#print axioms Aperanton.LastColdRateControl.lastCold_thirteen_gain
#print axioms Aperanton.LastColdRateControl.lastCold_thirteen_rise
#print axioms Aperanton.LastColdRateControl.lastCold_rung_strictMono
#print axioms Aperanton.LastColdRateControl.su2_coldWithARate_iff_log
#print axioms Aperanton.LastColdRateControl.su2_coldWithARate_base_free
#print axioms Aperanton.LastColdRateControl.su2_nonempty_coldWithARate_iff_log
#print axioms Aperanton.LastColdRateControl.softLaws_su2
#print axioms Aperanton.LastColdRateControl.boxLaws_gasF
#print axioms Aperanton.LastColdRateControl.ctrl_eq_dfc
#print axioms Aperanton.LastColdRateControl.softLaws_profile
#print axioms Aperanton.LastColdRateControl.profile_cold_lt
#print axioms Aperanton.LastColdRateControl.profile_cold_of_le
#print axioms Aperanton.LastColdRateControl.profile_no_rate_of_bounded
#print axioms Aperanton.LastColdRateControl.softLaws_control
#print axioms Aperanton.LastColdRateControl.control_no_rate
#print axioms Aperanton.LastColdRateControl.control_cold_of_le
#print axioms Aperanton.LastColdRateControl.control_hot_of_one_le
#print axioms Aperanton.LastColdRateControl.control_is_box_defect
#print axioms Aperanton.LastColdRateControl.logProfile_rate
#print axioms Aperanton.LastColdRateControl.softLaws_independent_of_rate
#print axioms Aperanton.LastColdRateControl.control_cold_of_lt_one
#print axioms Aperanton.LastColdRateControl.control_rise_unbounded
#print axioms Aperanton.LastColdRateControl.control_slope_unbounded
#print axioms Aperanton.LastColdRateControl.control_mono
#print axioms Aperanton.LastColdRateControl.control_bar_above_fails
#print axioms Aperanton.LastColdRateControl.control_not_differentiableAt_one
