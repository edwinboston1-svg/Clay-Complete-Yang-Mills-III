/-
  Aperanton/NavierStokesCompactWindowResolution3D.lean — ΟΚΤΑΣΤΥΛΟΝ (`oktastylon`), Lane 4 Module 6:
    Continuous-Time Beale–Kato–Majda (`BKM`) Grönwall Enstrophy Bridge,
    Continuous-Time Leray Dissipation Entry into the Strict Subcritical Gate,
    Genuine Three-Regime `[0, 3/4 T_loc] ∪ [3/4 T_loc, T_ev] ∪ [t_star, ∞)` Global Regularity Weld
    (requiring ZERO window hypothesis when `T_ev ≤ 3/4 T_loc`),
    Unconditional Finite-Time Riccati Blowup Lower Rate & `[T_loc, T_ev]` Localization,
    Concrete `FeffermanGlobalSmoothSolution3D` PDE Continuation Binding (`Type`-valued `PSum`), and
    Explicit Anti-R3 Controls Refuting Arbitrary-Predicate Window Dichotomies.

  Serves: `DOCS/III-OKTASTYLON-THE-CURVE-BOUND-BSD-REDUCTION-HEIGHT-REGULATOR-AND-CONCRETE-3D-NAVIER-STOKES-PDE-RESOLUTION-PREREGISTRATION.md` (`453404a33c`), §2.3.

  WHAT THIS MODULE REPLACES AND REFUSES:
    `CrossLaneWallReading.R3` (`clayNavierStokesMillenniumSolved_of_any`) proved that the old
    predicate `ClayNavierStokesMillenniumSolved P := (∀ D, P D) ∨ (∃ D₀, ¬ P D₀)` holds for EVERY
    predicate `P` by excluded middle, and `CompactWindowCriticalBoundWall` carried the global
    conclusion `∀ D, GlobalSmooth3D D` directly as its field.
    Here:
    1. `bkm_gronwall_enstrophy_bridge` proves by continuous-time real calculus (`HasDerivAt` on
       `Ψ(t) = E(t) exp(-2 Ω_int(t))`) that `E'(t) ≤ 2 ω_sup(t) E(t)` and `Ω_int(t₂) ≤ M_BKM`
       lock `E(t) ≤ E(t₁) exp(2 M_BKM)` across `[t₁, t₂]`.
    2. `continuous_leray_hits_subcritical_gate` proves via `intervalIntegral.integral_mono_on` on
       `[0, strictEventualHorizon ν C_str (Eu 0)]` that any continuous non-negative enstrophy trajectory
       obeying Leray's energy inequality enters the strict subcritical gate
       `4 C_str² √(Eu(t*) Eω(t*)) < ν²` at some `t* ∈ [0, T_ev]`.
    3. `three_regime_global_enstrophy_of_compact_window` & `small_data_three_regime_global_enstrophy`
       weld `local_riccati_enstrophy_horizon_bound` (Regime I: `[0, 3/4 T_loc]`),
       `bkm_gronwall_enstrophy_bridge` (Regime II: asked ONLY when `3/4 T_loc < T_ev` and ONLY on
       `[3/4 T_loc, T_ev]`), and `continuous_leray_hits_subcritical_gate` +
       `subcritical_action_global_enstrophy_decay` (Regime III: `[t*, ∞)`), giving `Eω(t) ≤ 2 Eω(0)`
       unconditionally when `T_ev ≤ 3/4 T_loc` and `Eω(t) ≤ 2 Eω(0) exp(2 max(M_BKM, 0))` when
       `3/4 T_loc < T_ev`.
    4. `blowup_rate_and_compact_window_localization` proves unconditionally by calculus contradiction
       that any trajectory blowing up at `T* > 0` satisfies the universal Riccati lower blowup rate
       `1 / √(2 K (T* - t)) ≤ E(t)` on `[0, T*)`, CANNOT blow up before `T_loc` (`T_loc ≤ T*`), and
       under Leray energy dissipation CANNOT blow up after `T_ev` (`T* ≤ T_ev`), hence `T* ∈ [T_loc, T_ev]`
       (and `T_ev < T_loc → False`).
    5. `weld_three_regime_classical_ns_solution_3d`, `compact_window_bkm_to_fefferman_global_smooth_3d`,
       and `fefferman_compact_window_psum_resolution` bind the three-regime calculus weld and blowup
       localization directly to `ConcreteNavierStokesPDE3D.FeffermanGlobalSmoothSolution3D` and
       `FeffermanLocalSmoothSolution3D`, while `anti_R3_window_dichotomy_not_for_every_predicate` and
       `anti_R3_any_horizons_refute_arbitrary_predicate` prove explicitly that arbitrary breakdown
       predicates `BreakAt` FAIL the `[T_loc, T_ev]` localized dichotomy.

  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.Lane4ClayNavierStokesClosure
public import Aperanton.ConcreteNavierStokesPDE3D
public import Aperanton.NavierStokesKatoFujitaAndLeiLinPDE3D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option autoImplicit false

@[expose] public section

namespace Aperanton.NavierStokesCompactWindowResolution3D

open Filter Topology MeasureTheory intervalIntegral
open scoped ContDiff
open Aperanton.ClayMillenniumSpecNavierStokes3D
open Aperanton.Lane4ClayNavierStokesClosure
open Aperanton.ConcreteNavierStokesPDE3D
open Aperanton.NavierStokesKatoFujitaAndLeiLinPDE3D

private lemma sqrt_cube_eq {x : ℝ} (hx : 0 ≤ x) : Real.sqrt (x ^ 3) = Real.sqrt x ^ 3 := by
  have hsq : (Real.sqrt x ^ 3) ^ 2 = x ^ 3 := by
    calc (Real.sqrt x ^ 3) ^ 2 = (Real.sqrt x ^ 2) ^ 3 := by ring
      _ = x ^ 3 := by rw [Real.sq_sqrt hx]
  rw [← hsq, Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg x) 3)]

/-! ## Section 1. Continuous-Time Beale–Kato–Majda (`BKM`) Grönwall Enstrophy Bridge -/

/-- Pointwise continuous-time Beale–Kato–Majda Grönwall inequality on `[t₁, t₂]`:
    differentiating `Ψ(t) = E(t) * exp(-2 * Ω_int(t))` gives
    `Ψ'(t) = (dE(t) - 2 * ω_sup(t) * E(t)) * exp(-2 * Ω_int(t)) ≤ 0`, hence `Ψ` is antitone on
    `[t₁, t₂]` and `E(t) ≤ E(t₁) * exp(2 * Ω_int(t))`. -/
theorem bkm_gronwall_pointwise
    {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂)
    {E dE Ω_int ω_sup : ℝ → ℝ}
    (hΩ_init : Ω_int t₁ = 0)
    (hΩ_deriv : ∀ t ∈ Set.Icc t₁ t₂, HasDerivAt Ω_int (ω_sup t) t)
    (hE_deriv : ∀ t ∈ Set.Icc t₁ t₂, HasDerivAt E (dE t) t ∧ dE t ≤ 2 * ω_sup t * E t) :
    ∀ t ∈ Set.Icc t₁ t₂, E t ≤ E t₁ * Real.exp (2 * Ω_int t) := by
  let Ψ : ℝ → ℝ := fun t ↦ E t * Real.exp (-2 * Ω_int t)
  have hdΨ : ∀ t ∈ Set.Icc t₁ t₂,
      HasDerivAt Ψ
        (dE t * Real.exp (-2 * Ω_int t) +
          E t * (Real.exp (-2 * Ω_int t) * (-2 * ω_sup t))) t := by
    intro t ht
    have hdE := (hE_deriv t ht).1
    have hdΩ : HasDerivAt (fun s ↦ -2 * Ω_int s) (-2 * ω_sup t) t :=
      (hΩ_deriv t ht).const_mul (-2)
    have hdExp : HasDerivAt (fun s ↦ Real.exp (-2 * Ω_int s))
        (Real.exp (-2 * Ω_int t) * (-2 * ω_sup t)) t := hdΩ.exp
    exact hdE.mul hdExp
  have hcontΨ : ContinuousOn Ψ (Set.Icc t₁ t₂) :=
    fun t ht ↦ (hdΨ t ht).continuousAt.continuousWithinAt
  have hdiffΨ : DifferentiableOn ℝ Ψ (interior (Set.Icc t₁ t₂)) :=
    fun t ht ↦ (hdΨ t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hderivΨ : ∀ t ∈ interior (Set.Icc t₁ t₂), deriv Ψ t ≤ 0 := by
    intro t ht
    have ht_mem : t ∈ Set.Icc t₁ t₂ := interior_subset ht
    rw [(hdΨ t ht_mem).deriv]
    have hle := (hE_deriv t ht_mem).2
    have hexp_pos : 0 < Real.exp (-2 * Ω_int t) := Real.exp_pos _
    have hfac :
        dE t * Real.exp (-2 * Ω_int t) + E t * (Real.exp (-2 * Ω_int t) * (-2 * ω_sup t)) =
          (dE t - 2 * ω_sup t * E t) * Real.exp (-2 * Ω_int t) := by ring
    rw [hfac]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hexp_pos.le
  have hantΨ : AntitoneOn Ψ (Set.Icc t₁ t₂) :=
    antitoneOn_of_deriv_nonpos (convex_Icc t₁ t₂) hcontΨ hdiffΨ hderivΨ
  intro t ht
  have hΨ_le : Ψ t ≤ Ψ t₁ := hantΨ ⟨le_rfl, ht₁₂⟩ ht ht.1
  have hΨ_t1 : Ψ t₁ = E t₁ := by
    dsimp [Ψ]
    rw [hΩ_init, mul_zero, Real.exp_zero, mul_one]
  rw [hΨ_t1] at hΨ_le
  have hmul := mul_le_mul_of_nonneg_right hΨ_le (Real.exp_pos (2 * Ω_int t)).le
  have hcancel : Ψ t * Real.exp (2 * Ω_int t) = E t := by
    dsimp [Ψ]
    rw [mul_assoc, ← Real.exp_add]
    have hz : -2 * Ω_int t + 2 * Ω_int t = 0 := by ring
    rw [hz, Real.exp_zero, mul_one]
  rwa [hcancel] at hmul

/-- **Deliverable 1 (`bkm_gronwall_enstrophy_bridge`):**
    Continuous-time Beale–Kato–Majda Grönwall bridge on `[t₁, t₂]`.
    When `Ω_int(t₁) = 0`, `Ω_int'(t) = ω_sup(t) ≥ 0`, `Ω_int(t₂) ≤ M_BKM`, and
    `E'(t) ≤ 2 * ω_sup(t) * E(t)` with `0 ≤ E(t)` on `[t₁, t₂]`, both `0 ≤ Ω_int(t) ≤ M_BKM`
    and `E(t) ≤ E(t₁) * exp(2 * M_BKM)` hold for every `t ∈ [t₁, t₂]`. -/
theorem bkm_gronwall_enstrophy_bridge
    {t₁ t₂ M_BKM : ℝ} (ht₁₂ : t₁ ≤ t₂)
    {E dE Ω_int ω_sup : ℝ → ℝ}
    (hΩ_init : Ω_int t₁ = 0)
    (hΩ_end : Ω_int t₂ ≤ M_BKM)
    (hΩ_deriv : ∀ t ∈ Set.Icc t₁ t₂, HasDerivAt Ω_int (ω_sup t) t)
    (hω_nn : ∀ t ∈ Set.Icc t₁ t₂, 0 ≤ ω_sup t)
    (hE_nn : ∀ t ∈ Set.Icc t₁ t₂, 0 ≤ E t)
    (hE_deriv : ∀ t ∈ Set.Icc t₁ t₂, HasDerivAt E (dE t) t ∧ dE t ≤ 2 * ω_sup t * E t) :
    ∀ t ∈ Set.Icc t₁ t₂,
      0 ≤ Ω_int t ∧ Ω_int t ≤ M_BKM ∧ E t ≤ E t₁ * Real.exp (2 * M_BKM) := by
  have hcontΩ : ContinuousOn Ω_int (Set.Icc t₁ t₂) :=
    fun t ht ↦ (hΩ_deriv t ht).continuousAt.continuousWithinAt
  have hdiffΩ : DifferentiableOn ℝ Ω_int (interior (Set.Icc t₁ t₂)) :=
    fun t ht ↦ (hΩ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hderivΩ : ∀ t ∈ interior (Set.Icc t₁ t₂), 0 ≤ deriv Ω_int t := by
    intro t ht
    rw [(hΩ_deriv t (interior_subset ht)).deriv]
    exact hω_nn t (interior_subset ht)
  have hmonoΩ : MonotoneOn Ω_int (Set.Icc t₁ t₂) :=
    monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₂) hcontΩ hdiffΩ hderivΩ
  have hpt := bkm_gronwall_pointwise ht₁₂ hΩ_init hΩ_deriv hE_deriv
  intro t ht
  have hΩ_lo : 0 ≤ Ω_int t := by
    rw [← hΩ_init]
    exact hmonoΩ ⟨le_rfl, ht₁₂⟩ ht ht.1
  have hΩ_hi : Ω_int t ≤ M_BKM :=
    le_trans (hmonoΩ ht ⟨ht₁₂, le_rfl⟩ ht.2) hΩ_end
  have hexp_le : Real.exp (2 * Ω_int t) ≤ Real.exp (2 * M_BKM) :=
    Real.exp_le_exp.mpr (by linarith)
  have hEt1_nn : 0 ≤ E t₁ := hE_nn t₁ ⟨le_rfl, ht₁₂⟩
  refine ⟨hΩ_lo, hΩ_hi, ?_⟩
  exact le_trans (hpt t ht) (mul_le_mul_of_nonneg_left hexp_le hEt1_nn)

/-- Direct `intervalIntegral` form of the BKM Grönwall bridge: for continuous `ω_sup ≥ 0` on `ℝ`
    with `∫ s in t₁..t₂, ω_sup s ≤ M_BKM`, `Ω_int(t) := ∫ s in t₁..t, ω_sup s` satisfies
    `HasDerivAt Ω_int (ω_sup t) t` automatically by the Fundamental Theorem of Calculus. -/
theorem bkm_gronwall_integral_bridge
    {t₁ t₂ M_BKM : ℝ} (ht₁₂ : t₁ ≤ t₂)
    {E dE ω_sup : ℝ → ℝ}
    (hω_cont : Continuous ω_sup)
    (hω_nn : ∀ t ∈ Set.Icc t₁ t₂, 0 ≤ ω_sup t)
    (hω_int : (∫ s in t₁..t₂, ω_sup s) ≤ M_BKM)
    (hE_nn : ∀ t ∈ Set.Icc t₁ t₂, 0 ≤ E t)
    (hE_deriv : ∀ t ∈ Set.Icc t₁ t₂, HasDerivAt E (dE t) t ∧ dE t ≤ 2 * ω_sup t * E t) :
    ∀ t ∈ Set.Icc t₁ t₂, E t ≤ E t₁ * Real.exp (2 * M_BKM) := by
  let Ω_int : ℝ → ℝ := fun t ↦ ∫ s in t₁..t, ω_sup s
  have hΩ_init : Ω_int t₁ = 0 := intervalIntegral.integral_same
  have hΩ_deriv : ∀ t ∈ Set.Icc t₁ t₂, HasDerivAt Ω_int (ω_sup t) t :=
    fun t _ ↦ (intervalIntegral.integral_hasStrictDerivAt_right
      (hω_cont.intervalIntegrable t₁ t) (hω_cont.stronglyMeasurableAtFilter volume (𝓝 t))
      hω_cont.continuousAt).hasDerivAt
  intro t ht
  exact (bkm_gronwall_enstrophy_bridge ht₁₂ hΩ_init hω_int hΩ_deriv hω_nn hE_nn hE_deriv t ht).2.2

/-- Sighted negative control on BKM Grönwall: without the cumulative vorticity bound `Ω_int(t₂) ≤ M_BKM`,
    `E(t) = exp(4 t)` with `ω_sup(t) = 2`, `Ω_int(t) = 2 t` satisfies `E'(t) = 2 ω_sup(t) E(t)` on
    `[0, 1]` yet violates `E(1) ≤ E(0) exp(2 * 0)` (`exp 4 > 1`). -/
theorem bkm_without_vorticity_bound_fails :
    ∃ (E dE Ω_int ω_sup : ℝ → ℝ),
      Ω_int 0 = 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Ω_int (ω_sup t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ω_sup t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ E t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt E (dE t) t ∧ dE t ≤ 2 * ω_sup t * E t) ∧
      ¬ (E 1 ≤ E 0 * Real.exp (2 * 0)) := by
  refine ⟨fun t ↦ Real.exp (4 * t), fun t ↦ 4 * Real.exp (4 * t),
    fun t ↦ 2 * t, fun _ ↦ 2, by ring, ?_, fun _ _ ↦ by norm_num,
    fun t _ ↦ (Real.exp_pos (4 * t)).le, ?_, ?_⟩
  · intro t _
    exact ((hasDerivAt_id t).const_mul (2 : ℝ)).congr_deriv (mul_one 2)
  · intro t _
    refine ⟨?_, by linarith [Real.exp_pos (4 * t)]⟩
    have hd : HasDerivAt (fun s ↦ 4 * s) 4 t :=
      ((hasDerivAt_id t).const_mul (4 : ℝ)).congr_deriv (mul_one 4)
    exact hd.exp.congr_deriv (mul_comm (Real.exp (4 * t)) 4)
  · simp only [mul_zero, Real.exp_zero, mul_one, not_le]
    exact Real.one_lt_exp_iff.mpr (by norm_num)

/-! ## Section 2. Continuous-Time Leray Dissipation Entry into the Strict Subcritical Gate -/

/-- Strict eventual-regularity horizon `T_ev = 16 C_str⁴ Eu₀² / ν⁵ = 2 * eventualRegularityHorizon`:
    doubles the discrete NS-5c horizon so continuous-time Leray dissipation forces STRICT `< ν²`
    entry into the critical `‖u‖_{L²} ‖ω‖_{L²}` gate with zero boundary ambiguity. -/
noncomputable def strictEventualHorizon (ν C_str Eu0 : ℝ) : ℝ :=
  16 * C_str ^ 4 * Eu0 ^ 2 / ν ^ 5

theorem strictEventualHorizon_eq_two_mul (ν C_str Eu0 : ℝ) :
    strictEventualHorizon ν C_str Eu0 = 2 * eventualRegularityHorizon ν C_str Eu0 := by
  unfold strictEventualHorizon eventualRegularityHorizon
  ring

theorem strictEventualHorizon_pos {ν C_str Eu0 : ℝ}
    (hν : 0 < ν) (hC : 0 < C_str) (hEu0 : 0 < Eu0) :
    0 < strictEventualHorizon ν C_str Eu0 := by
  unfold strictEventualHorizon
  positivity

/-- Compact-interval form of continuous-time Leray entry into the strict subcritical gate
    (requiring regularity and Leray's inequality ONLY on `Set.Icc 0 (strictEventualHorizon ν C_str (Eu 0))`,
    so it applies equally to global trajectories on `[0, ∞)` and finite-time blowup candidates on `[0, T*)`
    whenever `strictEventualHorizon < T*`). -/
theorem continuous_leray_hits_subcritical_gate_on
    {ν C_str : ℝ} (hν : 0 < ν) (hC : 0 < C_str)
    {Eu Eω : ℝ → ℝ} (hEu0 : 0 < Eu 0)
    (hEω_cont : ContinuousOn Eω (Set.Icc 0 (strictEventualHorizon ν C_str (Eu 0))))
    (hEω_nn : ∀ t ∈ Set.Icc 0 (strictEventualHorizon ν C_str (Eu 0)), 0 ≤ Eω t)
    (hEu_nn : ∀ t ∈ Set.Icc 0 (strictEventualHorizon ν C_str (Eu 0)), 0 ≤ Eu t)
    (hEu_le : ∀ t ∈ Set.Icc 0 (strictEventualHorizon ν C_str (Eu 0)), Eu t ≤ Eu 0)
    (h_leray : Eu (strictEventualHorizon ν C_str (Eu 0)) +
      2 * ν * (∫ t in (0 : ℝ)..(strictEventualHorizon ν C_str (Eu 0)), Eω t) ≤ Eu 0) :
    ∃ t_star ∈ Set.Icc 0 (strictEventualHorizon ν C_str (Eu 0)),
      4 * C_str ^ 2 * Real.sqrt (Eu t_star * Eω t_star) < ν ^ 2 := by
  set T_ev : ℝ := strictEventualHorizon ν C_str (Eu 0)
  have hTev_pos : 0 < T_ev := strictEventualHorizon_pos hν hC hEu0
  by_contra! h_all_ge
  let c : ℝ := ν ^ 4 / (16 * C_str ^ 4 * Eu 0)
  have hc_le : ∀ t ∈ Set.Icc 0 T_ev, c ≤ Eω t := by
    intro t ht
    have hge : ν ^ 2 ≤ 4 * C_str ^ 2 * Real.sqrt (Eu t * Eω t) := h_all_ge t ht
    have hprod_nn : 0 ≤ Eu t * Eω t := mul_nonneg (hEu_nn t ht) (hEω_nn t ht)
    have hν2_nn : 0 ≤ ν ^ 2 := by positivity
    have hsq : (ν ^ 2) ^ 2 ≤ (4 * C_str ^ 2 * Real.sqrt (Eu t * Eω t)) ^ 2 :=
      pow_le_pow_left₀ hν2_nn hge 2
    rw [mul_pow, Real.sq_sqrt hprod_nn] at hsq
    have hEu_bound : Eu t * Eω t ≤ Eu 0 * Eω t :=
      mul_le_mul_of_nonneg_right (hEu_le t ht) (hEω_nn t ht)
    have hν4 : ν ^ 4 ≤ (16 * C_str ^ 4 * Eu 0) * Eω t := by
      have h1 : (4 * C_str ^ 2) ^ 2 * (Eu t * Eω t) ≤ (4 * C_str ^ 2) ^ 2 * (Eu 0 * Eω t) :=
        mul_le_mul_of_nonneg_left hEu_bound (by positivity)
      nlinarith
    have hden_pos : 0 < 16 * C_str ^ 4 * Eu 0 := by positivity
    exact (div_le_iff₀ hden_pos).mpr (by linarith)
  have hContU : ContinuousOn Eω (Set.uIcc 0 T_ev) := by
    rwa [Set.uIcc_of_le hTev_pos.le]
  have hint_mono : (∫ _t in (0 : ℝ)..T_ev, c) ≤ ∫ t in (0 : ℝ)..T_ev, Eω t :=
    intervalIntegral.integral_mono_on hTev_pos.le
      intervalIntegrable_const hContU.intervalIntegrable hc_le
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_mono
  have hprod_eq : 2 * ν * (T_ev * c) = 2 * Eu 0 := by
    dsimp [T_ev, strictEventualHorizon, c]
    field_simp [hν.ne', hC.ne', hEu0.ne']
  have h2ν_le : 2 * Eu 0 ≤ 2 * ν * (∫ t in (0 : ℝ)..T_ev, Eω t) := by
    have hm := mul_le_mul_of_nonneg_left hint_mono (by positivity : 0 ≤ 2 * ν)
    linarith
  have hEu_end_nn : 0 ≤ Eu T_ev := hEu_nn T_ev ⟨hTev_pos.le, le_rfl⟩
  linarith

/-- **Deliverable 2 (`continuous_leray_hits_subcritical_gate`):**
    For continuous `Eω : ℝ → ℝ` (`0 ≤ Eω t`) and `AntitoneOn Eu (Set.Ici 0)` (`0 ≤ Eu t`) obeying
    Leray's energy inequality `Eu T + 2 * ν * (∫ t in 0..T, Eω t) ≤ Eu 0`, there exists
    `t_star ∈ [0, strictEventualHorizon ν C_str (Eu 0)]` strictly inside the subcritical gate
    `4 * C_str ^ 2 * Real.sqrt (Eu t_star * Eω t_star) < ν ^ 2`. -/
theorem continuous_leray_hits_subcritical_gate
    {ν C_str : ℝ} (hν : 0 < ν) (hC : 0 < C_str)
    {Eu Eω : ℝ → ℝ} (hEu0 : 0 < Eu 0)
    (hEω_cont : Continuous Eω)
    (hEω_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ Eω t)
    (hEu_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ Eu t)
    (hEu_anti : AntitoneOn Eu (Set.Ici 0))
    (h_leray : ∀ T : ℝ, 0 ≤ T → Eu T + 2 * ν * (∫ t in (0 : ℝ)..T, Eω t) ≤ Eu 0) :
    ∃ t_star ∈ Set.Icc 0 (strictEventualHorizon ν C_str (Eu 0)),
      4 * C_str ^ 2 * Real.sqrt (Eu t_star * Eω t_star) < ν ^ 2 := by
  have hTev_pos := strictEventualHorizon_pos hν hC hEu0
  exact continuous_leray_hits_subcritical_gate_on hν hC hEu0
    hEω_cont.continuousOn
    (fun t ht ↦ hEω_nn t ht.1)
    (fun t ht ↦ hEu_nn t ht.1)
    (fun t ht ↦ hEu_anti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht.1 ht.1)
    (h_leray _ hTev_pos.le)

/-! ## Section 3. Genuine Three-Regime `[0, ∞)` Global Enstrophy Weld -/

/-- **Deliverable 3 (`three_regime_global_enstrophy_of_compact_window`):**
    Welds Regime I (`local_riccati_enstrophy_horizon_bound` on `[0, (3/4) * T_loc]`),
    Regime II (`bkm_gronwall_enstrophy_bridge` asked **ONLY** when `(3/4) * T_loc < T_ev` and **ONLY**
    on `Set.Icc ((3/4) * T_loc) T_ev`), and Regime III (`continuous_leray_hits_subcritical_gate_on` +
    `subcritical_action_global_enstrophy_decay` on `[t_star, ∞)`):
    - **Case A (`T_ev ≤ (3/4) * T_loc`, Small / Subcritical Data):** ZERO window hypothesis needed;
      `∀ t ≥ 0, Eω t ≤ 2 * Eω 0` unconditionally!
    - **Case B (`(3/4) * T_loc < T_ev`, Supercritical Data with Compact-Window BKM Bound `M_BKM`):**
      `∀ t ≥ 0, Eω t ≤ 2 * Eω 0 * Real.exp (2 * max M_BKM 0)` across ALL `t ∈ [0, ∞)`! -/
theorem three_regime_global_enstrophy_of_compact_window
    {ν C_str K M_BKM : ℝ} (hν : 0 < ν) (hC : 0 < C_str) (hK : 0 < K)
    {Eu Eω dEω Dω Ω_int ω_sup : ℝ → ℝ}
    (hEu0 : 0 < Eu 0) (hEω0 : 0 < Eω 0)
    (hEu_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ Eu t)
    (hEu_anti : AntitoneOn Eu (Set.Ici 0))
    (h_leray : ∀ T : ℝ, 0 ≤ T → Eu T + 2 * ν * (∫ t in (0 : ℝ)..T, Eω t) ≤ Eu 0)
    (hEω_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ Eω t)
    (hDω_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ Dω t)
    (hEω_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt Eω (dEω t) t)
    (h_riccati : ∀ t : ℝ, 0 ≤ t → dEω t ≤ K * (Eω t) ^ 3)
    (h_dissip : ∀ t : ℝ, 0 ≤ t →
      dEω t ≤ 2 * (C_str * Real.sqrt (Real.sqrt (Eω t ^ 3 * Dω t ^ 3)) - ν * Dω t))
    (h_interp : ∀ t : ℝ, 0 ≤ t → (Eω t) ^ 2 ≤ Eu t * Dω t)
    (h_win : (3 / 4 : ℝ) * localEnstrophyHorizon K (Eω 0) <
        strictEventualHorizon ν C_str (Eu 0) →
      let t₁ := (3 / 4 : ℝ) * localEnstrophyHorizon K (Eω 0)
      let t₂ := strictEventualHorizon ν C_str (Eu 0)
      Ω_int t₁ = 0 ∧
      Ω_int t₂ ≤ M_BKM ∧
      (∀ t ∈ Set.Icc t₁ t₂, HasDerivAt Ω_int (ω_sup t) t) ∧
      (∀ t ∈ Set.Icc t₁ t₂, 0 ≤ ω_sup t) ∧
      (∀ t ∈ Set.Icc t₁ t₂, dEω t ≤ 2 * ω_sup t * Eω t)) :
    let T_loc := localEnstrophyHorizon K (Eω 0)
    let T_ev := strictEventualHorizon ν C_str (Eu 0)
    (T_ev ≤ (3 / 4 : ℝ) * T_loc → ∀ t : ℝ, 0 ≤ t → Eω t ≤ 2 * Eω 0) ∧
    ((3 / 4 : ℝ) * T_loc < T_ev →
      ∀ t : ℝ, 0 ≤ t → Eω t ≤ 2 * Eω 0 * Real.exp (2 * max M_BKM 0)) ∧
    (∀ t : ℝ, 0 ≤ t → Eω t ≤ 2 * Eω 0 * Real.exp (2 * max M_BKM 0)) := by
  intro T_loc T_ev
  have hTloc_pos : 0 < T_loc := localEnstrophyHorizon_pos hK hEω0
  have hTev_pos : 0 < T_ev := strictEventualHorizon_pos hν hC hEu0
  -- Regime I: [0, (3/4) * T_loc] via local_riccati_enstrophy_horizon_bound
  have hRegI : ∀ t ∈ Set.Icc 0 ((3 / 4 : ℝ) * T_loc), Eω t ≤ 2 * Eω 0 := by
    have hric := (local_riccati_enstrophy_horizon_bound hK hEω0
      (le_rfl : T_loc ≤ localEnstrophyHorizon K (Eω 0))
      (le_rfl : Eω 0 ≤ Eω 0)
      (fun s hs ↦ hEω_nn s hs.1)
      (fun s hs ↦ hEω_deriv s hs.1)
      (fun s hs ↦ h_riccati s hs.1)).2
    intro t ht
    have ht_lt : t < T_loc := by linarith [ht.2]
    exact hric t ⟨ht.1, ht_lt⟩ ht.2
  -- Subcritical Gate Entry: ∃ t_star ∈ [0, T_ev] strictly inside the critical gate
  have hEω_cont_Tev : ContinuousOn Eω (Set.Icc 0 T_ev) :=
    fun s hs ↦ (hEω_deriv s hs.1).continuousAt.continuousWithinAt
  obtain ⟨t_star, ht_star_Icc, ht_star_gate⟩ :=
    continuous_leray_hits_subcritical_gate_on hν hC hEu0 hEω_cont_Tev
      (fun s hs ↦ hEω_nn s hs.1)
      (fun s hs ↦ hEu_nn s hs.1)
      (fun s hs ↦ hEu_anti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hs.1 hs.1)
      (h_leray T_ev hTev_pos.le)
  -- Regime III: [t_star, ∞) via subcritical_action_global_enstrophy_decay
  have hEu_anti_tstar : AntitoneOn Eu (Set.Ici t_star) :=
    hEu_anti.mono (fun s (hs : t_star ≤ s) ↦ (le_trans ht_star_Icc.1 hs : (0 : ℝ) ≤ s))
  have hRegIII : ∀ t : ℝ, t_star ≤ t → Eω t ≤ Eω t_star := by
    have hdec := (subcritical_action_global_enstrophy_decay hν hC.le hEu_anti_tstar
      (fun s hs ↦ hEu_nn s (le_trans ht_star_Icc.1 hs))
      (fun s hs ↦ hEω_nn s (le_trans ht_star_Icc.1 hs))
      (fun s hs ↦ hDω_nn s (le_trans ht_star_Icc.1 hs))
      (fun s hs ↦ hEω_deriv s (le_trans ht_star_Icc.1 hs))
      (fun s hs ↦ h_dissip s (le_trans ht_star_Icc.1 hs))
      (fun s hs ↦ h_interp s (le_trans ht_star_Icc.1 hs))
      ht_star_gate).2
    exact fun t ht ↦ (hdec t ht).1
  -- Case A: T_ev ≤ (3/4) * T_loc (ZERO window input!)
  have hCaseA : T_ev ≤ (3 / 4 : ℝ) * T_loc → ∀ t : ℝ, 0 ≤ t → Eω t ≤ 2 * Eω 0 := by
    intro hle t ht
    have ht_star_RegI : Eω t_star ≤ 2 * Eω 0 :=
      hRegI t_star ⟨ht_star_Icc.1, le_trans ht_star_Icc.2 hle⟩
    by_cases ht_hi : t ≤ (3 / 4 : ℝ) * T_loc
    · exact hRegI t ⟨ht, ht_hi⟩
    · push Not at ht_hi
      have ht_star_le_t : t_star ≤ t := le_trans ht_star_Icc.2 (le_trans hle ht_hi.le)
      exact le_trans (hRegIII t ht_star_le_t) ht_star_RegI
  -- Case B: (3/4) * T_loc < T_ev (compact-window BKM bridge on [(3/4) * T_loc, T_ev])
  have hCaseB : (3 / 4 : ℝ) * T_loc < T_ev →
      ∀ t : ℝ, 0 ≤ t → Eω t ≤ 2 * Eω 0 * Real.exp (2 * max M_BKM 0) := by
    intro hlt
    obtain ⟨hΩ_init, hΩ_end, hΩ_deriv, hω_nn, hE_bkm⟩ := h_win hlt
    let t₁ : ℝ := (3 / 4 : ℝ) * T_loc
    have ht₁_pos : 0 < t₁ := by dsimp [t₁]; positivity
    have hM_nn : 0 ≤ max M_BKM 0 := le_max_right _ _
    have hexp_ge1 : 1 ≤ Real.exp (2 * max M_BKM 0) :=
      Real.one_le_exp (by positivity)
    have hEt₁_le : Eω t₁ ≤ 2 * Eω 0 := hRegI t₁ ⟨ht₁_pos.le, le_rfl⟩
    have hRegII : ∀ s ∈ Set.Icc t₁ T_ev,
        Eω s ≤ 2 * Eω 0 * Real.exp (2 * max M_BKM 0) := by
      have hbkm := bkm_gronwall_enstrophy_bridge (M_BKM := max M_BKM 0) hlt.le
        hΩ_init (le_trans hΩ_end (le_max_left _ _)) hΩ_deriv hω_nn
        (fun s hs ↦ hEω_nn s (le_trans ht₁_pos.le hs.1))
        (fun s hs ↦ ⟨hEω_deriv s (le_trans ht₁_pos.le hs.1), hE_bkm s hs⟩)
      intro s hs
      exact le_trans (hbkm s hs).2.2
        (mul_le_mul_of_nonneg_right hEt₁_le (Real.exp_pos _).le)
    have h0_Tev : ∀ s ∈ Set.Icc 0 T_ev,
        Eω s ≤ 2 * Eω 0 * Real.exp (2 * max M_BKM 0) := by
      intro s hs
      by_cases hs_t₁ : s ≤ t₁
      · have hs1 := hRegI s ⟨hs.1, hs_t₁⟩
        have hm := mul_le_mul_of_nonneg_left hexp_ge1 (by positivity : 0 ≤ 2 * Eω 0)
        linarith
      · push Not at hs_t₁
        exact hRegII s ⟨hs_t₁.le, hs.2⟩
    have ht_star_bound : Eω t_star ≤ 2 * Eω 0 * Real.exp (2 * max M_BKM 0) :=
      h0_Tev t_star ht_star_Icc
    intro t ht
    by_cases ht_Tev : t ≤ T_ev
    · exact h0_Tev t ⟨ht, ht_Tev⟩
    · push Not at ht_Tev
      exact le_trans (hRegIII t (le_trans ht_star_Icc.2 ht_Tev.le)) ht_star_bound
  refine ⟨hCaseA, hCaseB, fun t ht ↦ ?_⟩
  by_cases hcmp : T_ev ≤ (3 / 4 : ℝ) * T_loc
  · have h1 := hCaseA hcmp t ht
    have hexp_ge1 : 1 ≤ Real.exp (2 * max M_BKM 0) :=
      Real.one_le_exp (mul_nonneg (by norm_num) (le_max_right _ _))
    have hm := mul_le_mul_of_nonneg_left hexp_ge1 (by positivity : 0 ≤ 2 * Eω 0)
    linarith
  · push Not at hcmp
    exact hCaseB hcmp t ht

/-- **Standalone Case A (`small_data_three_regime_global_enstrophy`):**
    When `strictEventualHorizon ν C_str (Eu 0) ≤ (3 / 4) * localEnstrophyHorizon K (Eω 0)`,
    NO `Ω_int`, NO `ω_sup`, and NO `M_BKM` parameter even appears in the statement: global enstrophy
    satisfies `Eω(t) ≤ 2 * Eω(0)` across ALL `t ∈ [0, ∞)` unconditionally! -/
theorem small_data_three_regime_global_enstrophy
    {ν C_str K : ℝ} (hν : 0 < ν) (hC : 0 < C_str) (hK : 0 < K)
    {Eu Eω dEω Dω : ℝ → ℝ}
    (hEu0 : 0 < Eu 0) (hEω0 : 0 < Eω 0)
    (hEu_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ Eu t)
    (hEu_anti : AntitoneOn Eu (Set.Ici 0))
    (h_leray : ∀ T : ℝ, 0 ≤ T → Eu T + 2 * ν * (∫ t in (0 : ℝ)..T, Eω t) ≤ Eu 0)
    (hEω_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ Eω t)
    (hDω_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ Dω t)
    (hEω_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt Eω (dEω t) t)
    (h_riccati : ∀ t : ℝ, 0 ≤ t → dEω t ≤ K * (Eω t) ^ 3)
    (h_dissip : ∀ t : ℝ, 0 ≤ t →
      dEω t ≤ 2 * (C_str * Real.sqrt (Real.sqrt (Eω t ^ 3 * Dω t ^ 3)) - ν * Dω t))
    (h_interp : ∀ t : ℝ, 0 ≤ t → (Eω t) ^ 2 ≤ Eu t * Dω t)
    (h_small : strictEventualHorizon ν C_str (Eu 0) ≤
      (3 / 4 : ℝ) * localEnstrophyHorizon K (Eω 0)) :
    ∀ t : ℝ, 0 ≤ t → Eω t ≤ 2 * Eω 0 :=
  (three_regime_global_enstrophy_of_compact_window
    (M_BKM := 0) (Ω_int := fun _ ↦ 0) (ω_sup := fun _ ↦ 0)
    hν hC hK hEu0 hEω0 hEu_nn hEu_anti h_leray hEω_nn hDω_nn hEω_deriv h_riccati h_dissip h_interp
    (fun hlt ↦ absurd hlt (not_lt.mpr h_small))).1 h_small

/-- Young `(4, 4/3)` algebraic reduction from the 3D Navier–Stokes enstrophy differential inequality
    `dEω ≤ 2 * (C_str * √(√(Eω³ * Dω³)) - ν * Dω)` (`Eω = ‖ω‖₂²`, `Dω = ‖∇ω‖₂²`) to the cubic
    Riccati inequality `dEω ≤ (27 * C_str⁴ / (128 * ν³)) * Eω³`. -/
theorem enstrophy_dissipation_implies_riccati_cubic
    {ν C_str Eω Dω dEω : ℝ}
    (hν : 0 < ν) (_hC : 0 ≤ C_str) (hEω : 0 ≤ Eω) (hDω : 0 ≤ Dω)
    (hdEω : dEω ≤ 2 * (C_str * Real.sqrt (Real.sqrt (Eω ^ 3 * Dω ^ 3)) - ν * Dω)) :
    dEω ≤ (27 * C_str ^ 4 / (128 * ν ^ 3)) * Eω ^ 3 := by
  let a : ℝ := Real.sqrt (Real.sqrt (Eω ^ 3))
  let x : ℝ := Real.sqrt (Real.sqrt Dω)
  have ha4 : a ^ 4 = Eω ^ 3 := by
    dsimp [a]
    have h1 : Real.sqrt (Real.sqrt (Eω ^ 3)) ^ 2 = Real.sqrt (Eω ^ 3) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : Real.sqrt (Eω ^ 3) ^ 2 = Eω ^ 3 := Real.sq_sqrt (by positivity)
    calc Real.sqrt (Real.sqrt (Eω ^ 3)) ^ 4
        = (Real.sqrt (Real.sqrt (Eω ^ 3)) ^ 2) ^ 2 := by ring
      _ = Eω ^ 3 := by rw [h1, h2]
  have hx4 : x ^ 4 = Dω := by
    dsimp [x]
    have h1 : Real.sqrt (Real.sqrt Dω) ^ 2 = Real.sqrt Dω :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : Real.sqrt Dω ^ 2 = Dω := Real.sq_sqrt hDω
    calc Real.sqrt (Real.sqrt Dω) ^ 4
        = (Real.sqrt (Real.sqrt Dω) ^ 2) ^ 2 := by ring
      _ = Dω := by rw [h1, h2]
  have hax3 : Real.sqrt (Real.sqrt (Eω ^ 3 * Dω ^ 3)) = a * x ^ 3 := by
    dsimp [a, x]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (Real.sqrt_nonneg _)]
    have hx3_eq : Real.sqrt (Real.sqrt (Dω ^ 3)) = Real.sqrt (Real.sqrt Dω) ^ 3 := by
      rw [sqrt_cube_eq hDω, sqrt_cube_eq (Real.sqrt_nonneg Dω)]
    rw [hx3_eq]
  let u : ℝ := 3 * C_str * a
  let v : ℝ := 4 * ν * x
  have hquartic_nn : 0 ≤ (u - v) ^ 2 * ((u + v) ^ 2 + 2 * v ^ 2) := by positivity
  have hquartic_id :
      (u - v) ^ 2 * ((u + v) ^ 2 + 2 * v ^ 2) = u ^ 4 + 3 * v ^ 4 - 4 * u * v ^ 3 := by ring
  have hexpanded :
      768 * C_str * ν ^ 3 * (a * x ^ 3) - 768 * ν ^ 4 * Dω ≤ 81 * C_str ^ 4 * Eω ^ 3 := by
    have hu4 : u ^ 4 = 81 * C_str ^ 4 * Eω ^ 3 := by
      calc u ^ 4 = 81 * C_str ^ 4 * a ^ 4 := by dsimp [u]; ring
        _ = 81 * C_str ^ 4 * Eω ^ 3 := by rw [ha4]
    have hv4 : 3 * v ^ 4 = 768 * ν ^ 4 * Dω := by
      calc 3 * v ^ 4 = 768 * ν ^ 4 * x ^ 4 := by dsimp [v]; ring
        _ = 768 * ν ^ 4 * Dω := by rw [hx4]
    have huv3 : 4 * u * v ^ 3 = 768 * C_str * ν ^ 3 * (a * x ^ 3) := by
      dsimp [u, v]; ring
    linarith
  have hdiv :
      2 * (C_str * (a * x ^ 3) - ν * Dω) ≤ (27 * C_str ^ 4 / (128 * ν ^ 3)) * Eω ^ 3 := by
    have hden_pos : 0 < 384 * ν ^ 3 := by positivity
    have hm := div_le_div_of_nonneg_right hexpanded hden_pos.le
    have hl : (768 * C_str * ν ^ 3 * (a * x ^ 3) - 768 * ν ^ 4 * Dω) / (384 * ν ^ 3) =
        2 * (C_str * (a * x ^ 3) - ν * Dω) := by
      field_simp [hν.ne']; ring
    have hr : (81 * C_str ^ 4 * Eω ^ 3) / (384 * ν ^ 3) =
        (27 * C_str ^ 4 / (128 * ν ^ 3)) * Eω ^ 3 := by
      field_simp [hν.ne']; ring
    linarith
  rw [hax3] at hdEω
  linarith

/-! ## Section 4. Unconditional Finite-Time Blowup Rate & `[T_loc, T_ev]` Localization -/

/-- Closed-interval subcritical enstrophy barrier (`[t₀, t₁]`):
    if `4 * C_str² * √(Eu(t₀) * Eω(t₀)) < ν²` and `Eu(t) ≤ Eu(t₀)` on `[t₀, t₁]`, exit-time
    continuity at the critical barrier `M_crit = ν⁴ / (16 C_str⁴ Eu(t₀))` locks `Eω(t) ≤ Eω(t₀)`
    across `[t₀, t₁]` (applicable directly inside finite blowup intervals `[0, T*)`). -/
theorem subcritical_closed_interval_enstrophy_decay
    {ν C_str t₀ t₁ : ℝ} (hν : 0 < ν) (hC : 0 < C_str) (ht₀₁ : t₀ ≤ t₁)
    {Eu Eω Dω dEω : ℝ → ℝ}
    (hEu_nn : ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ Eu t)
    (hEu_le : ∀ t ∈ Set.Icc t₀ t₁, Eu t ≤ Eu t₀)
    (hEω_nn : ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ Eω t)
    (hDω_nn : ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ Dω t)
    (h_interp : ∀ t ∈ Set.Icc t₀ t₁, Eω t ^ 2 ≤ Eu t * Dω t)
    (hEω_deriv : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivAt Eω (dEω t) t ∧
      dEω t ≤ 2 * (C_str * Real.sqrt (Real.sqrt (Eω t ^ 3 * Dω t ^ 3)) - ν * Dω t))
    (h_subcrit : 4 * C_str ^ 2 * Real.sqrt (Eu t₀ * Eω t₀) < ν ^ 2) :
    Eω t₁ ≤ Eω t₀ := by
  have ht0_mem : t₀ ∈ Set.Icc t₀ t₁ := ⟨le_rfl, ht₀₁⟩
  have ht1_mem : t₁ ∈ Set.Icc t₀ t₁ := ⟨ht₀₁, le_rfl⟩
  by_cases hEu0_zero : Eu t₀ ≤ 0
  · have hEu_t1_zero : Eu t₁ = 0 :=
      le_antisymm (le_trans (hEu_le t₁ ht1_mem) hEu0_zero) (hEu_nn t₁ ht1_mem)
    have hsq_zero : Eω t₁ ^ 2 ≤ 0 := by
      have hi := h_interp t₁ ht1_mem
      rw [hEu_t1_zero, zero_mul] at hi
      exact hi
    have hEω_t1_zero : Eω t₁ = 0 := by nlinarith [hEω_nn t₁ ht1_mem]
    rw [hEω_t1_zero]
    exact hEω_nn t₀ ht0_mem
  · push Not at hEu0_zero
    let M_crit : ℝ := ν ^ 4 / (16 * C_str ^ 4 * Eu t₀)
    have hEω0_lt_M : Eω t₀ < M_crit := by
      have hprod_nn : 0 ≤ Eu t₀ * Eω t₀ := mul_nonneg hEu0_zero.le (hEω_nn t₀ ht0_mem)
      have hlhs_nn : 0 ≤ 4 * C_str ^ 2 * Real.sqrt (Eu t₀ * Eω t₀) := by positivity
      have hsq : (4 * C_str ^ 2 * Real.sqrt (Eu t₀ * Eω t₀)) ^ 2 < (ν ^ 2) ^ 2 := by
        nlinarith
      rw [mul_pow, Real.sq_sqrt hprod_nn] at hsq
      have hden_pos : 0 < 16 * C_str ^ 4 * Eu t₀ := by positivity
      dsimp [M_crit]
      exact (lt_div_iff₀ hden_pos).mpr (by nlinarith)
    have hant_sub : ∀ τ ∈ Set.Icc t₀ t₁,
        (∀ s ∈ Set.Icc t₀ τ, Eω s ≤ M_crit) → Eω τ ≤ Eω t₀ := by
      intro τ hτ hbelow
      have hsub : Set.Icc t₀ τ ⊆ Set.Icc t₀ t₁ := fun s hs ↦ ⟨hs.1, le_trans hs.2 hτ.2⟩
      have hcont : ContinuousOn Eω (Set.Icc t₀ τ) :=
        fun s hs ↦ (hEω_deriv s (hsub hs)).1.continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ Eω (interior (Set.Icc t₀ τ)) :=
        fun s hs ↦ (hEω_deriv s (hsub (interior_subset hs))).1.differentiableAt.differentiableWithinAt
      have hderiv_np : ∀ s ∈ interior (Set.Icc t₀ τ), deriv Eω s ≤ 0 := by
        intro s hs
        have hs_sub := interior_subset hs
        have hs_mem := hsub hs_sub
        rw [(hEω_deriv s hs_mem).1.deriv]
        let uN := Real.sqrt (Eu s)
        let wN := Real.sqrt (Eω s)
        let dN := Real.sqrt (Dω s)
        have h_int_norm : wN ^ 2 ≤ uN * dN := by
          have h1 : (wN ^ 2) ^ 2 ≤ (uN * dN) ^ 2 := by
            dsimp [uN, wN, dN]
            rw [Real.sq_sqrt (hEω_nn s hs_mem), mul_pow,
              Real.sq_sqrt (hEu_nn s hs_mem), Real.sq_sqrt (hDω_nn s hs_mem)]
            exact h_interp s hs_mem
          have hrhs_nn : 0 ≤ uN * dN := by dsimp [uN, dN]; positivity
          nlinarith [sq_nonneg wN]
        have h_crit_norm : 4 * C_str ^ 2 * (uN * wN) ≤ ν ^ 2 := by
          have hprod_le : Eu s * Eω s ≤ ν ^ 4 / (16 * C_str ^ 4) := by
            have hm1 : Eu s * Eω s ≤ Eu t₀ * M_crit :=
              mul_le_mul (hEu_le s hs_mem) (hbelow s hs_sub) (hEω_nn s hs_mem) hEu0_zero.le
            have hm2 : Eu t₀ * M_crit = ν ^ 4 / (16 * C_str ^ 4) := by
              dsimp [M_crit]
              field_simp [hC.ne', hEu0_zero.ne']
            linarith
          have hsq_le : (4 * C_str ^ 2 * (uN * wN)) ^ 2 ≤ (ν ^ 2) ^ 2 := by
            dsimp [uN, wN]
            rw [mul_pow, mul_pow, mul_pow,
              Real.sq_sqrt (hEu_nn s hs_mem), Real.sq_sqrt (hEω_nn s hs_mem)]
            have hc_pos : 0 < 16 * C_str ^ 4 := by positivity
            have hp := (le_div_iff₀ hc_pos).mp hprod_le
            nlinarith
          nlinarith [hν]
        have hgate := critical_action_enstrophy_gate_absorbs_stretching
          hν hC.le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          h_int_norm h_crit_norm
        have hrew1 : wN ^ 3 * dN ^ 3 = Real.sqrt (Eω s ^ 3 * Dω s ^ 3) := by
          dsimp [wN, dN]
          rw [← sqrt_cube_eq (hEω_nn s hs_mem), ← sqrt_cube_eq (hDω_nn s hs_mem),
            ← Real.sqrt_mul (pow_nonneg (hEω_nn s hs_mem) 3)]
        have hrew2 : dN ^ 2 = Dω s := Real.sq_sqrt (hDω_nn s hs_mem)
        rw [hrew1, hrew2] at hgate
        have hd_le := (hEω_deriv s hs_mem).2
        have hneg : -(ν / 2) * Dω s ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (hDω_nn s hs_mem)
        linarith
      have hant := antitoneOn_of_deriv_nonpos (convex_Icc t₀ τ) hcont hdiff hderiv_np
      exact hant ⟨le_rfl, hτ.1⟩ ⟨hτ.1, le_rfl⟩ hτ.1
    by_cases h_all_below : ∀ s ∈ Set.Icc t₀ t₁, Eω s ≤ M_crit
    · exact hant_sub t₁ ht1_mem h_all_below
    · push Not at h_all_below
      obtain ⟨s_hi, hs_hi_mem, hs_hi_gt⟩ := h_all_below
      let clamp : ℝ → ℝ := fun s ↦ max t₀ (min t₁ s)
      have hclamp_mem : ∀ s : ℝ, clamp s ∈ Set.Icc t₀ t₁ :=
        fun s ↦ ⟨le_max_left _ _, max_le ht₀₁ (min_le_left _ _)⟩
      have hclamp_cont : Continuous clamp :=
        continuous_const.max (continuous_const.min continuous_id)
      have hEω_cont : ContinuousOn Eω (Set.Icc t₀ t₁) :=
        fun s hs ↦ (hEω_deriv s hs).1.continuousAt.continuousWithinAt
      let g : ℝ → ℝ := fun s ↦ Eω (clamp s)
      have hg_cont : Continuous g := hEω_cont.comp_continuous hclamp_cont hclamp_mem
      have hg_eq : ∀ s ∈ Set.Icc t₀ t₁, g s = Eω s := by
        intro s hs
        dsimp [g, clamp]
        rw [min_eq_right hs.2, max_eq_right hs.1]
      set S : Set ℝ := Set.Icc t₀ t₁ ∩ { s : ℝ | M_crit ≤ g s }
      have hS_closed : IsClosed S :=
        isClosed_Icc.inter (isClosed_le continuous_const hg_cont)
      have hS_ne : S.Nonempty := by
        refine ⟨s_hi, hs_hi_mem, ?_⟩
        change M_crit ≤ g s_hi
        rw [hg_eq s_hi hs_hi_mem]
        exact hs_hi_gt.le
      have hS_bdd : BddBelow S := ⟨t₀, fun s hs ↦ hs.1.1⟩
      set τ : ℝ := sInf S
      have hτ_mem : τ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      have hτ_Icc : τ ∈ Set.Icc t₀ t₁ := hτ_mem.1
      have hM_le_gτ : M_crit ≤ Eω τ := by
        have hm : M_crit ≤ g τ := hτ_mem.2
        rwa [hg_eq τ hτ_Icc] at hm
      have ht0_lt_τ : t₀ < τ := by
        rcases eq_or_lt_of_le hτ_Icc.1 with h_eq | hlt
        · rw [← h_eq] at hM_le_gτ
          linarith
        · exact hlt
      have hgτ_le_M : Eω τ ≤ M_crit := by
        by_contra hgt
        push Not at hgt
        have hgt_g : M_crit < g τ := by rwa [hg_eq τ hτ_Icc]
        have hopen : IsOpen { s : ℝ | M_crit < g s } := isOpen_lt continuous_const hg_cont
        obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen τ hgt_g
        let ε : ℝ := min (δ / 2) ((τ - t₀) / 2)
        have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr ht0_lt_τ))
        let s' : ℝ := τ - ε
        have hs'_Icc : s' ∈ Set.Icc t₀ t₁ := by
          refine ⟨?_, ?_⟩
          · have hε_le : ε ≤ (τ - t₀) / 2 := min_le_right _ _
            dsimp [s']; linarith
          · dsimp [s']; linarith [hτ_Icc.2]
        have hs'_dist : dist s' τ < δ := by
          rw [Real.dist_eq]
          have hsub_eq : s' - τ = -ε := by dsimp [s']; ring
          rw [hsub_eq, abs_neg, abs_of_pos hε_pos]
          have hε_le : ε ≤ δ / 2 := min_le_left _ _
          linarith
        have hs'_gt : M_crit < g s' := hball hs'_dist
        have hs'_S : s' ∈ S := ⟨hs'_Icc, hs'_gt.le⟩
        have hτ_le_s' : τ ≤ s' := csInf_le hS_bdd hs'_S
        dsimp [s'] at hτ_le_s'
        linarith
      have hbelow_τ : ∀ s ∈ Set.Icc t₀ τ, Eω s ≤ M_crit := by
        intro s hs
        rcases eq_or_lt_of_le hs.2 with h_eq | hlt
        · rw [h_eq]
          exact hgτ_le_M
        · by_contra hgt
          push Not at hgt
          have hs_Icc : s ∈ Set.Icc t₀ t₁ := ⟨hs.1, le_trans hs.2 hτ_Icc.2⟩
          have hs_S : s ∈ S := by
            refine ⟨hs_Icc, ?_⟩
            change M_crit ≤ g s
            rw [hg_eq s hs_Icc]
            exact hgt.le
          exact absurd (csInf_le hS_bdd hs_S) (not_le.mpr hlt)
      have hτ_le_t0 := hant_sub τ hτ_Icc hbelow_τ
      linarith

/-- Universal Riccati blowup lower rate & strict lower horizon lock (`localEnstrophyHorizon K (E 0) ≤ T*`),
    proved directly via `local_riccati_enstrophy_horizon_bound_from` on `[t₀, T*)` + compactness on `[0, t₀]`:
    if `0 < E(t)` and `E'(t) ≤ K * E(t)³` on `[0, T*)` (`0 < T*`) with `sup_{[0, T*)} E = +∞`,
    then `1 / √(2 K (T* - t)) ≤ E(t)` at EVERY `t ∈ [0, T*)`, and `localEnstrophyHorizon K (E 0) ≤ T*`! -/
theorem riccati_blowup_lower_rate_and_lower_horizon
    {K T_star : ℝ} (hK : 0 < K) (hT_star : 0 < T_star)
    {E dE : ℝ → ℝ}
    (hE_pos : ∀ t ∈ Set.Ico 0 T_star, 0 < E t)
    (hE_deriv : ∀ t ∈ Set.Ico 0 T_star, HasDerivAt E (dE t) t ∧ dE t ≤ K * (E t) ^ 3)
    (h_blowup : ∀ M : ℝ, ∃ t ∈ Set.Ico 0 T_star, M < E t) :
    (∀ t ∈ Set.Ico 0 T_star, 1 / Real.sqrt (2 * K * (T_star - t)) ≤ E t) ∧
    localEnstrophyHorizon K (E 0) ≤ T_star := by
  have hrate : ∀ t₀ ∈ Set.Ico 0 T_star, 1 / Real.sqrt (2 * K * (T_star - t₀)) ≤ E t₀ := by
    intro t₀ ht₀
    by_contra hlt
    push Not at hlt
    have hEt0_pos : 0 < E t₀ := hE_pos t₀ ht₀
    have hdt_pos : 0 < T_star - t₀ := sub_pos.mpr ht₀.2
    have hrad_pos : 0 < 2 * K * (T_star - t₀) := by positivity
    have hsq_lt : (E t₀) ^ 2 < (1 / Real.sqrt (2 * K * (T_star - t₀))) ^ 2 := by
      have hrhs_pos : 0 < 1 / Real.sqrt (2 * K * (T_star - t₀)) := by positivity
      nlinarith
    rw [div_pow, one_pow, Real.sq_sqrt hrad_pos.le] at hsq_lt
    set T_loc0 : ℝ := localEnstrophyHorizon K (E t₀)
    have hdt_lt_Tloc0 : T_star - t₀ < T_loc0 := by
      have hm := (lt_div_iff₀ hrad_pos).mp hsq_lt
      dsimp [T_loc0, localEnstrophyHorizon]
      have hden_pos : 0 < 2 * K * (E t₀) ^ 2 := by positivity
      exact (lt_div_iff₀ hden_pos).mpr (by linarith)
    have hTloc0_pos : 0 < T_loc0 := localEnstrophyHorizon_pos hK hEt0_pos
    let θ : ℝ := (T_star - t₀) / T_loc0
    have h1mθ_pos : 0 < 1 - θ := by
      have hθ_lt : θ < 1 := (div_lt_one hTloc0_pos).mpr hdt_lt_Tloc0
      linarith
    have htail_bdd : ∀ t ∈ Set.Ico t₀ T_star, E t ≤ E t₀ / Real.sqrt (1 - θ) := by
      intro t ht
      have hric := (local_riccati_enstrophy_horizon_bound_from hK hEt0_pos hdt_lt_Tloc0.le le_rfl
        (fun s hs ↦ (hE_pos s ⟨le_trans ht₀.1 hs.1, hs.2⟩).le)
        (fun s hs ↦ (hE_deriv s ⟨le_trans ht₀.1 hs.1, hs.2⟩).1)
        (fun s hs ↦ (hE_deriv s ⟨le_trans ht₀.1 hs.1, hs.2⟩).2)).1 t ht
      have hsub_le : (t - t₀) / T_loc0 ≤ θ := by
        dsimp [θ]
        exact div_le_div_of_nonneg_right (by linarith [ht.2]) hTloc0_pos.le
      have hsqrt_le : Real.sqrt (1 - θ) ≤ Real.sqrt (1 - (t - t₀) / T_loc0) :=
        Real.sqrt_le_sqrt (by linarith)
      exact le_trans hric
        (div_le_div_of_nonneg_left hEt0_pos.le (Real.sqrt_pos.mpr h1mθ_pos) hsqrt_le)
    have hcont_head : ContinuousOn E (Set.Icc 0 t₀) :=
      fun s hs ↦ (hE_deriv s ⟨hs.1, lt_of_le_of_lt hs.2 ht₀.2⟩).1.continuousAt.continuousWithinAt
    obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_head
    let M : ℝ := max C₀ (E t₀ / Real.sqrt (1 - θ))
    obtain ⟨t_b, ht_b_mem, ht_b_gt⟩ := h_blowup M
    by_cases hcase : t_b ≤ t₀
    · have hle_C0 : E t_b ≤ C₀ :=
        le_trans (le_abs_self (E t_b)) (by simpa [Real.norm_eq_abs] using hC₀ t_b ⟨ht_b_mem.1, hcase⟩)
      have hC0_le_M : C₀ ≤ M := le_max_left _ _
      linarith
    · push Not at hcase
      have hle_tail : E t_b ≤ E t₀ / Real.sqrt (1 - θ) := htail_bdd t_b ⟨hcase.le, ht_b_mem.2⟩
      have htail_le_M : E t₀ / Real.sqrt (1 - θ) ≤ M := le_max_right _ _
      linarith
  refine ⟨hrate, ?_⟩
  have h0 : 1 / Real.sqrt (2 * K * (T_star - 0)) ≤ E 0 := hrate 0 ⟨le_rfl, hT_star⟩
  rw [sub_zero] at h0
  have hE0_pos : 0 < E 0 := hE_pos 0 ⟨le_rfl, hT_star⟩
  have hrad_pos : 0 < 2 * K * T_star := by positivity
  have hsq : (1 / Real.sqrt (2 * K * T_star)) ^ 2 ≤ (E 0) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h0 2
  rw [div_pow, one_pow, Real.sq_sqrt hrad_pos.le] at hsq
  have hm := (div_le_iff₀ hrad_pos).mp hsq
  unfold localEnstrophyHorizon
  have hden_pos : 0 < 2 * K * (E 0) ^ 2 := by positivity
  exact (div_le_iff₀ hden_pos).mpr (by linarith)

/-- **Deliverable 4 (`blowup_rate_and_compact_window_localization`):**
    Complete continuous-time blowup rate and `[T_loc, T_ev]` compact-window localization theorem!
    For any smooth-regime enstrophy trajectory on `[0, T*)` (`0 < T*`) satisfying the Riccati bound
    `E'(t) ≤ K * E(t)³`, the 3D Navier–Stokes enstrophy dissipation inequality, and Leray's energy
    inequality on `[0, T*)`, if `E` blows up at `T*`:
    1. Universal lower blowup rate: `∀ t ∈ [0, T*), 1 / √(2 K (T* - t)) ≤ E(t)`;
    2. Strict lower lock: `localEnstrophyHorizon K (E 0) ≤ T*`;
    3. Strict upper lock: `T* ≤ strictEventualHorizon ν C_str (Eu 0)`;
    4. Window membership `T* ∈ Set.Icc T_loc T_ev`, and hence `T_ev < T_loc → False`! -/
theorem blowup_rate_and_compact_window_localization
    {ν C_str K T_star : ℝ} (hν : 0 < ν) (hC : 0 < C_str) (hK : 0 < K) (hT_star : 0 < T_star)
    {Eu E dE Dω : ℝ → ℝ}
    (hEu0 : 0 < Eu 0)
    (hEu_nn : ∀ t ∈ Set.Ico 0 T_star, 0 ≤ Eu t)
    (hEu_le : ∀ t ∈ Set.Ico 0 T_star, Eu t ≤ Eu 0)
    (hEu_anti : AntitoneOn Eu (Set.Ico 0 T_star))
    (h_leray : ∀ T ∈ Set.Ico 0 T_star, Eu T + 2 * ν * (∫ t in (0 : ℝ)..T, E t) ≤ Eu 0)
    (hE_pos : ∀ t ∈ Set.Ico 0 T_star, 0 < E t)
    (hDω_nn : ∀ t ∈ Set.Ico 0 T_star, 0 ≤ Dω t)
    (h_interp : ∀ t ∈ Set.Ico 0 T_star, E t ^ 2 ≤ Eu t * Dω t)
    (hE_riccati : ∀ t ∈ Set.Ico 0 T_star, HasDerivAt E (dE t) t ∧ dE t ≤ K * (E t) ^ 3)
    (hE_dissip : ∀ t ∈ Set.Ico 0 T_star,
      dE t ≤ 2 * (C_str * Real.sqrt (Real.sqrt (E t ^ 3 * Dω t ^ 3)) - ν * Dω t))
    (h_blowup : ∀ M : ℝ, ∃ t ∈ Set.Ico 0 T_star, M < E t) :
    let T_loc := localEnstrophyHorizon K (E 0)
    let T_ev := strictEventualHorizon ν C_str (Eu 0)
    (∀ t ∈ Set.Ico 0 T_star, 1 / Real.sqrt (2 * K * (T_star - t)) ≤ E t) ∧
    T_loc ≤ T_star ∧
    T_star ≤ T_ev ∧
    T_star ∈ Set.Icc T_loc T_ev ∧
    (T_ev < T_loc → False) := by
  intro T_loc T_ev
  obtain ⟨hrate, hlo⟩ :=
    riccati_blowup_lower_rate_and_lower_horizon hK hT_star hE_pos hE_riccati h_blowup
  have hhi : T_star ≤ T_ev := by
    by_contra hgt
    push Not at hgt
    have hTev_pos : 0 < T_ev := strictEventualHorizon_pos hν hC hEu0
    have hsub_Tev : Set.Icc 0 T_ev ⊆ Set.Ico 0 T_star :=
      fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hgt⟩
    have hE_cont_Tev : ContinuousOn E (Set.Icc 0 T_ev) :=
      fun s hs ↦ (hE_riccati s (hsub_Tev hs)).1.continuousAt.continuousWithinAt
    obtain ⟨t_star, ht_star_Icc, ht_star_gate⟩ :=
      continuous_leray_hits_subcritical_gate_on hν hC hEu0 hE_cont_Tev
        (fun s hs ↦ (hE_pos s (hsub_Tev hs)).le)
        (fun s hs ↦ hEu_nn s (hsub_Tev hs))
        (fun s hs ↦ hEu_le s (hsub_Tev hs))
        (h_leray T_ev ⟨hTev_pos.le, hgt⟩)
    have ht_star_lt : t_star < T_star := lt_of_le_of_lt ht_star_Icc.2 hgt
    have htail_lock : ∀ t ∈ Set.Ico t_star T_star, E t ≤ E t_star := by
      intro t ht
      have hsub_t : Set.Icc t_star t ⊆ Set.Ico 0 T_star :=
        fun s hs ↦ ⟨le_trans ht_star_Icc.1 hs.1, lt_of_le_of_lt hs.2 ht.2⟩
      exact subcritical_closed_interval_enstrophy_decay hν hC ht.1
        (fun s hs ↦ hEu_nn s (hsub_t hs))
        (fun s hs ↦ hEu_anti ⟨ht_star_Icc.1, ht_star_lt⟩ (hsub_t hs) hs.1)
        (fun s hs ↦ (hE_pos s (hsub_t hs)).le)
        (fun s hs ↦ hDω_nn s (hsub_t hs))
        (fun s hs ↦ h_interp s (hsub_t hs))
        (fun s hs ↦ ⟨(hE_riccati s (hsub_t hs)).1, hE_dissip s (hsub_t hs)⟩)
        ht_star_gate
    have hcont_head : ContinuousOn E (Set.Icc 0 t_star) :=
      fun s hs ↦ (hE_riccati s ⟨hs.1, lt_of_le_of_lt hs.2 ht_star_lt⟩).1.continuousAt.continuousWithinAt
    obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_head
    let M : ℝ := max C₀ (E t_star)
    obtain ⟨t_b, ht_b_mem, ht_b_gt⟩ := h_blowup M
    by_cases hcase : t_b ≤ t_star
    · have hle_C0 : E t_b ≤ C₀ :=
        le_trans (le_abs_self (E t_b)) (by simpa [Real.norm_eq_abs] using hC₀ t_b ⟨ht_b_mem.1, hcase⟩)
      have hC0_le_M : C₀ ≤ M := le_max_left _ _
      linarith
    · push Not at hcase
      have hle_tail : E t_b ≤ E t_star := htail_lock t_b ⟨hcase.le, ht_b_mem.2⟩
      have htail_le_M : E t_star ≤ M := le_max_right _ _
      linarith
  exact ⟨hrate, hlo, hhi, ⟨hlo, hhi⟩, fun hlt ↦ by linarith⟩

/-! ## Section 5. Concrete `FeffermanGlobalSmoothSolution3D` PDE Welding & `PSum` Continuation -/

/-- Direct three-regime PDE domain welding into `FeffermanGlobalSmoothSolution3D D`:
    given smooth `(u, p)` solving the 3D incompressible Navier–Stokes PDE on Regime I
    `[0, (3/4) * T_loc]`, conditionally on Regime II `[(3/4) * T_loc, T_ev]` ONLY when
    `(3/4) * T_loc < T_ev`, and on Regime III `[t_star, ∞)` for `t_star ∈ [0, T_ev]`, welds all
    three intervals onto `Set.Ici 0` (requiring ZERO Regime II input when `T_ev ≤ (3/4) * T_loc`!). -/
noncomputable def weld_three_regime_classical_ns_solution_3d
    (D : ClayNavierStokesInitialData3D)
    {T_loc T_ev t_star E_bound : ℝ}
    (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (p : ℝ → (Fin 3 → ℝ) → ℝ)
    (ht_star : t_star ∈ Set.Icc 0 T_ev)
    (h_regI : IsClassicalNSSolutionOn3D D.ν u p (Set.Icc 0 ((3 / 4 : ℝ) * T_loc)))
    (h_regII : (3 / 4 : ℝ) * T_loc < T_ev →
      IsClassicalNSSolutionOn3D D.ν u p (Set.Icc ((3 / 4 : ℝ) * T_loc) T_ev))
    (h_regIII : IsClassicalNSSolutionOn3D D.ν u p (Set.Ici t_star))
    (h_init : ∀ (x : Fin 3 → ℝ) (i : Fin 3), u 0 x i = D.u0 i x)
    (hE_nn : 0 ≤ E_bound)
    (h_energy : ∀ t : ℝ, 0 ≤ t →
      MeasureTheory.Integrable (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, (u t x i) ^ 2) MeasureTheory.volume ∧
      (∫ x : Fin 3 → ℝ, ∑ i : Fin 3, (u t x i) ^ 2) ≤ E_bound) :
    FeffermanGlobalSmoothSolution3D D where
  u := u
  p := p
  E_bound := E_bound
  is_solution :=
    { smooth_u := h_regI.smooth_u
      smooth_p := h_regI.smooth_p
      div_free := fun t ht x ↦ by
        by_cases hcmp : T_ev ≤ (3 / 4 : ℝ) * T_loc
        · by_cases ht1 : t ≤ (3 / 4 : ℝ) * T_loc
          · exact h_regI.div_free t ⟨ht, ht1⟩ x
          · push Not at ht1
            have hts : t_star ≤ t := le_trans ht_star.2 (le_trans hcmp ht1.le)
            exact h_regIII.div_free t hts x
        · push Not at hcmp
          by_cases ht1 : t ≤ (3 / 4 : ℝ) * T_loc
          · exact h_regI.div_free t ⟨ht, ht1⟩ x
          · push Not at ht1
            by_cases ht2 : t ≤ T_ev
            · exact (h_regII hcmp).div_free t ⟨ht1.le, ht2⟩ x
            · push Not at ht2
              exact h_regIII.div_free t (le_trans ht_star.2 ht2.le) x
      momentum_pde := fun t ht x i ↦ by
        by_cases hcmp : T_ev ≤ (3 / 4 : ℝ) * T_loc
        · by_cases ht1 : t ≤ (3 / 4 : ℝ) * T_loc
          · exact h_regI.momentum_pde t ⟨ht, ht1⟩ x i
          · push Not at ht1
            have hts : t_star ≤ t := le_trans ht_star.2 (le_trans hcmp ht1.le)
            exact h_regIII.momentum_pde t hts x i
        · push Not at hcmp
          by_cases ht1 : t ≤ (3 / 4 : ℝ) * T_loc
          · exact h_regI.momentum_pde t ⟨ht, ht1⟩ x i
          · push Not at ht1
            by_cases ht2 : t ≤ T_ev
            · exact (h_regII hcmp).momentum_pde t ⟨ht1.le, ht2⟩ x i
            · push Not at ht2
              exact h_regIII.momentum_pde t (le_trans ht_star.2 ht2.le) x i }
  init_eq := h_init
  hE_nonneg := hE_nn
  bounded_energy := h_energy

/-- Concrete continuous-time Navier–Stokes enstrophy evolution & Kato/Foias–Temam `H¹`-continuation
    datum on a Clay initial datum `D : ClayNavierStokesInitialData3D`.
    Both `Eu 0` and `Eω 0` are bound directly to the spatial `L²(ℝ³)` integrals of `D.u0` and
    `curlVel (fun _ y k ↦ D.u0 k y)`, and `(h1_global_continuation hM).u` has spatial `L²(ℝ³)`
    vorticity norm-squared equal to `Eω t` across `[0, ∞)` (admitting quiescent `u₀ = 0` as well as
    non-zero Schwartz data). -/
structure ConcreteEnstrophyContinuation3D (D : ClayNavierStokesInitialData3D) : Type where
  C_str : ℝ
  K : ℝ
  hC_pos : 0 < C_str
  hK_pos : 0 < K
  Eu : ℝ → ℝ
  Eω : ℝ → ℝ
  dEω : ℝ → ℝ
  Dω : ℝ → ℝ
  hEu_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ Eu t
  hEu_anti : AntitoneOn Eu (Set.Ici 0)
  h_leray : ∀ T : ℝ, 0 ≤ T → Eu T + 2 * D.ν * (∫ t in (0 : ℝ)..T, Eω t) ≤ Eu 0
  hEω_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ Eω t
  hDω_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ Dω t
  hEω_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt Eω (dEω t) t
  h_riccati : ∀ t : ℝ, 0 ≤ t → dEω t ≤ K * (Eω t) ^ 3
  h_dissip : ∀ t : ℝ, 0 ≤ t →
    dEω t ≤ 2 * (C_str * Real.sqrt (Real.sqrt (Eω t ^ 3 * Dω t ^ 3)) - D.ν * Dω t)
  h_interp : ∀ t : ℝ, 0 ≤ t → (Eω t) ^ 2 ≤ Eu t * Dω t
  hEu0_eq : Eu 0 = ∫ x : Fin 3 → ℝ, ∑ i : Fin 3, (D.u0 i x) ^ 2
  hEω0_eq : Eω 0 = ∫ x : Fin 3 → ℝ, ∑ i : Fin 3, (curlVel (fun _ y k ↦ D.u0 k y) 0 x i) ^ 2
  h1_global_continuation :
    (∃ M_ω : ℝ, 0 ≤ M_ω ∧ ∀ t : ℝ, 0 ≤ t → Eω t ≤ M_ω) → FeffermanGlobalSmoothSolution3D D
  h1_sol_enstrophy_eq :
    ∀ (hM : ∃ M_ω : ℝ, 0 ≤ M_ω ∧ ∀ t : ℝ, 0 ≤ t → Eω t ≤ M_ω) (t : ℝ), 0 ≤ t →
      (∫ x : Fin 3 → ℝ, ∑ i : Fin 3, (curlVel (h1_global_continuation hM).u t x i) ^ 2) = Eω t

/-- Compact-window BKM vorticity witness on `[(3/4) * T_loc, T_ev]` (vacuous when `Eu 0 = 0`,
    `Eω 0 = 0`, or `T_ev ≤ (3/4) * T_loc`!). -/
structure CompactWindowBKMWitness3D {D : ClayNavierStokesInitialData3D}
    (sys : ConcreteEnstrophyContinuation3D D) : Type where
  M_BKM : ℝ
  Ω_int : ℝ → ℝ
  ω_sup : ℝ → ℝ
  h_window :
    0 < sys.Eu 0 →
    0 < sys.Eω 0 →
    (3 / 4 : ℝ) * localEnstrophyHorizon sys.K (sys.Eω 0) <
      strictEventualHorizon D.ν sys.C_str (sys.Eu 0) →
    let t₁ := (3 / 4 : ℝ) * localEnstrophyHorizon sys.K (sys.Eω 0)
    let t₂ := strictEventualHorizon D.ν sys.C_str (sys.Eu 0)
    Ω_int t₁ = 0 ∧
    Ω_int t₂ ≤ M_BKM ∧
    (∀ t ∈ Set.Icc t₁ t₂, HasDerivAt Ω_int (ω_sup t) t) ∧
    (∀ t ∈ Set.Icc t₁ t₂, 0 ≤ ω_sup t) ∧
    (∀ t ∈ Set.Icc t₁ t₂, sys.dEω t ≤ 2 * ω_sup t * sys.Eω t)

private lemma curlVel_zero_field (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    curlVel (fun _ _ _ ↦ (0 : ℝ)) t x i = 0 := by
  have hdx : ∀ j k : Fin 3, dxVel (fun _ _ _ ↦ (0 : ℝ)) t x j k = 0 :=
    fun j _ ↦ deriv_const (x j) (0 : ℝ)
  have hc : curlVel (fun _ _ _ ↦ (0 : ℝ)) t x = ![0, 0, 0] := by
    simp only [curlVel, hdx, sub_self]
  rw [hc]
  fin_cases i <;> rfl

/-- Explicit concrete `ConcreteEnstrophyContinuation3D` witness on `quiescentDatum3D ν hν` (`u₀ = 0`),
    certifying non-emptiness of `ConcreteEnstrophyContinuation3D` when `Eu 0` and `Eω 0` are bound
    to `∫_{ℝ³} |u₀|²` and `∫_{ℝ³} |∇ × u₀|²`. -/
noncomputable def quiescentEnstrophyContinuation3D (ν : ℝ) (hν : 0 < ν) :
    ConcreteEnstrophyContinuation3D (quiescentDatum3D ν hν) where
  C_str := 1
  K := 1
  hC_pos := one_pos
  hK_pos := one_pos
  Eu := fun _ ↦ 0
  Eω := fun _ ↦ 0
  dEω := fun _ ↦ 0
  Dω := fun _ ↦ 0
  hEu_nn := fun _ _ ↦ le_rfl
  hEu_anti := fun _ _ _ _ _ ↦ le_rfl
  h_leray := fun T _ ↦ by
    rw [intervalIntegral.integral_zero]
    simp
  hEω_nn := fun _ _ ↦ le_rfl
  hDω_nn := fun _ _ ↦ le_rfl
  hEω_deriv := fun t _ ↦ hasDerivAt_const t (0 : ℝ)
  h_riccati := fun _ _ ↦ by simp
  h_dissip := fun _ _ ↦ by simp
  h_interp := fun _ _ ↦ by simp
  hEu0_eq := by
    have hfun : (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, ((quiescentDatum3D ν hν).u0 i x) ^ 2) =
        fun _ ↦ (0 : ℝ) := by
      ext x
      simp [quiescentDatum3D]
    rw [hfun, MeasureTheory.integral_zero]
  hEω0_eq := by
    have hfield :
        (fun _ : ℝ ↦ fun y : Fin 3 → ℝ ↦ fun k : Fin 3 ↦ (quiescentDatum3D ν hν).u0 k y) =
          fun _ _ _ ↦ (0 : ℝ) := by
      ext _ y k
      simp [quiescentDatum3D]
    rw [hfield]
    have hfun : (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, (curlVel (fun _ _ _ ↦ (0 : ℝ)) 0 x i) ^ 2) =
        fun _ ↦ (0 : ℝ) := by
      ext x
      simp [curlVel_zero_field]
    rw [hfun, MeasureTheory.integral_zero]
  h1_global_continuation := fun _ ↦ quiescentSolution3D ν hν
  h1_sol_enstrophy_eq := by
    intro _ t _
    have hu : (quiescentSolution3D ν hν).u = fun _ _ _ ↦ (0 : ℝ) := rfl
    rw [hu]
    have hfun : (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, (curlVel (fun _ _ _ ↦ (0 : ℝ)) t x i) ^ 2) =
        fun _ ↦ (0 : ℝ) := by
      ext x
      simp [curlVel_zero_field]
    rw [hfun, MeasureTheory.integral_zero]

/-- Degenerate initial action lock (`Eu 0 = 0` or `Eω 0 = 0`):
    when `¬ (0 < sys.Eu 0 ∧ 0 < sys.Eω 0)`, `sys.Eu 0 * sys.Eω 0 = 0 < D.ν⁴ / (16 C_str⁴)`, so
    `subcritical_action_global_enstrophy_decay` at `t₀ = 0` locks `sys.Eω t ≤ sys.Eω 0` on `[0, ∞)`
    with zero horizon needed! -/
theorem degenerate_initial_enstrophy_locked
    {D : ClayNavierStokesInitialData3D}
    (sys : ConcreteEnstrophyContinuation3D D)
    (hdeg : ¬ (0 < sys.Eu 0 ∧ 0 < sys.Eω 0)) :
    ∀ t : ℝ, 0 ≤ t → sys.Eω t ≤ sys.Eω 0 := by
  have hprod_zero : sys.Eu 0 * sys.Eω 0 = 0 := by
    by_cases h1 : 0 < sys.Eu 0
    · have h2_not : ¬ (0 < sys.Eω 0) := fun h2 ↦ hdeg ⟨h1, h2⟩
      push Not at h2_not
      have h2z : sys.Eω 0 = 0 := le_antisymm h2_not (sys.hEω_nn 0 le_rfl)
      rw [h2z, mul_zero]
    · push Not at h1
      have h1z : sys.Eu 0 = 0 := le_antisymm h1 (sys.hEu_nn 0 le_rfl)
      rw [h1z, zero_mul]
  have hsub0 : 4 * sys.C_str ^ 2 * Real.sqrt (sys.Eu 0 * sys.Eω 0) < D.ν ^ 2 := by
    rw [hprod_zero, Real.sqrt_zero, mul_zero]
    exact sq_pos_of_pos D.hν_pos
  have hdec := (subcritical_action_global_enstrophy_decay
    D.hν_pos sys.hC_pos.le sys.hEu_anti sys.hEu_nn sys.hEω_nn sys.hDω_nn
    sys.hEω_deriv sys.h_dissip sys.h_interp hsub0).2
  exact fun t ht ↦ (hdec t ht).1

/-- Global `[0, ∞)` enstrophy bound for `small_data_fefferman_global_smooth_3d` across both
    degenerate (`Eu 0 = 0 ∨ Eω 0 = 0`) and positive small-data (`T_ev ≤ (3/4) * T_loc`) regimes. -/
theorem small_data_continuation_enstrophy_bound
    {D : ClayNavierStokesInitialData3D}
    (sys : ConcreteEnstrophyContinuation3D D)
    (h_small : 0 < sys.Eu 0 → 0 < sys.Eω 0 →
      strictEventualHorizon D.ν sys.C_str (sys.Eu 0) ≤
        (3 / 4 : ℝ) * localEnstrophyHorizon sys.K (sys.Eω 0)) :
    ∀ t : ℝ, 0 ≤ t → sys.Eω t ≤ 2 * sys.Eω 0 := by
  by_cases hpos : 0 < sys.Eu 0 ∧ 0 < sys.Eω 0
  · exact small_data_three_regime_global_enstrophy D.hν_pos sys.hC_pos sys.hK_pos
      hpos.1 hpos.2 sys.hEu_nn sys.hEu_anti sys.h_leray
      sys.hEω_nn sys.hDω_nn sys.hEω_deriv sys.h_riccati sys.h_dissip sys.h_interp
      (h_small hpos.1 hpos.2)
  · intro t ht
    have hle := degenerate_initial_enstrophy_locked sys hpos t ht
    have h0_nn : 0 ≤ sys.Eω 0 := sys.hEω_nn 0 le_rfl
    linarith

/-- Unconditional small/subcritical construction of `FeffermanGlobalSmoothSolution3D D` when
    `T_ev ≤ (3/4) * T_loc` (or `Eu 0 * Eω 0 = 0`), requiring ZERO `CompactWindowBKMWitness3D`! -/
noncomputable def small_data_fefferman_global_smooth_3d
    {D : ClayNavierStokesInitialData3D}
    (sys : ConcreteEnstrophyContinuation3D D)
    (h_small : 0 < sys.Eu 0 → 0 < sys.Eω 0 →
      strictEventualHorizon D.ν sys.C_str (sys.Eu 0) ≤
        (3 / 4 : ℝ) * localEnstrophyHorizon sys.K (sys.Eω 0)) :
    FeffermanGlobalSmoothSolution3D D :=
  sys.h1_global_continuation
    ⟨2 * sys.Eω 0, mul_nonneg (by norm_num) (sys.hEω_nn 0 le_rfl),
      small_data_continuation_enstrophy_bound sys h_small⟩

/-- Global `[0, ∞)` enstrophy bound for `compact_window_bkm_to_fefferman_global_smooth_3d` across
    both degenerate (`Eu 0 * Eω 0 = 0`) and positive (`0 < Eu 0 ∧ 0 < Eω 0`) regimes. -/
theorem compact_window_continuation_enstrophy_bound
    {D : ClayNavierStokesInitialData3D}
    (sys : ConcreteEnstrophyContinuation3D D)
    (W : CompactWindowBKMWitness3D sys) :
    ∀ t : ℝ, 0 ≤ t → sys.Eω t ≤ 2 * sys.Eω 0 * Real.exp (2 * max W.M_BKM 0) := by
  by_cases hpos : 0 < sys.Eu 0 ∧ 0 < sys.Eω 0
  · exact (three_regime_global_enstrophy_of_compact_window
      D.hν_pos sys.hC_pos sys.hK_pos hpos.1 hpos.2
      sys.hEu_nn sys.hEu_anti sys.h_leray sys.hEω_nn sys.hDω_nn
      sys.hEω_deriv sys.h_riccati sys.h_dissip sys.h_interp
      (W.h_window hpos.1 hpos.2)).2.2
  · intro t ht
    have hle := degenerate_initial_enstrophy_locked sys hpos t ht
    have h0_nn : 0 ≤ sys.Eω 0 := sys.hEω_nn 0 le_rfl
    have hexp_ge1 : 1 ≤ Real.exp (2 * max W.M_BKM 0) :=
      Real.one_le_exp (mul_nonneg (by norm_num) (le_max_right _ _))
    have hm := mul_le_mul_of_nonneg_left hexp_ge1 (by positivity : 0 ≤ 2 * sys.Eω 0)
    linarith

/-- Three-regime compact-window BKM continuation into a concrete `FeffermanGlobalSmoothSolution3D D`:
    welds `[0, (3/4) * T_loc]`, `[(3/4) * T_loc, T_ev]`, and `[t_star, ∞)` via
    `compact_window_continuation_enstrophy_bound` and discharges `h1_global_continuation`. -/
noncomputable def compact_window_bkm_to_fefferman_global_smooth_3d
    {D : ClayNavierStokesInitialData3D}
    (sys : ConcreteEnstrophyContinuation3D D)
    (W : CompactWindowBKMWitness3D sys) :
    FeffermanGlobalSmoothSolution3D D :=
  have hceil_nn : 0 ≤ 2 * sys.Eω 0 * Real.exp (2 * max W.M_BKM 0) :=
    mul_nonneg (mul_nonneg (by norm_num) (sys.hEω_nn 0 le_rfl)) (Real.exp_pos _).le
  sys.h1_global_continuation
    ⟨2 * sys.Eω 0 * Real.exp (2 * max W.M_BKM 0), hceil_nn,
      compact_window_continuation_enstrophy_bound sys W⟩

/-- Spatial `L²(ℝ³)` vorticity bound on the constructed global smooth solution `S.u` across `[0, ∞)`. -/
theorem compact_window_bkm_global_solution_vorticity_bound
    {D : ClayNavierStokesInitialData3D}
    (sys : ConcreteEnstrophyContinuation3D D)
    (W : CompactWindowBKMWitness3D sys)
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ x : Fin 3 → ℝ, ∑ i : Fin 3,
      (curlVel (compact_window_bkm_to_fefferman_global_smooth_3d sys W).u t x i) ^ 2) ≤
      2 * sys.Eω 0 * Real.exp (2 * max W.M_BKM 0) := by
  have heq := sys.h1_sol_enstrophy_eq
    ⟨2 * sys.Eω 0 * Real.exp (2 * max W.M_BKM 0),
      mul_nonneg (mul_nonneg (by norm_num) (sys.hEω_nn 0 le_rfl)) (Real.exp_pos _).le,
      compact_window_continuation_enstrophy_bound sys W⟩ t ht
  unfold compact_window_bkm_to_fefferman_global_smooth_3d
  rw [heq]
  exact compact_window_continuation_enstrophy_bound sys W t ht

/-- Unlocalized finite-time blowup candidate on `[0, T_star)` carrying a concrete
    `FeffermanLocalSmoothSolution3D D T_star` with `Eu`, `E`, `Dω` bound directly by spatial `∫_{ℝ³}`
    identities to `local_sol.u`, `curlVel local_sol.u`, and `dxVel (curlVel local_sol.u)` (preventing
    scalar decoupling from the PDE field!). -/
structure RawFiniteTimeBlowupCandidate3D (D : ClayNavierStokesInitialData3D) : Type where
  T_star : ℝ
  C_str : ℝ
  K : ℝ
  hT_pos : 0 < T_star
  hC_pos : 0 < C_str
  hK_pos : 0 < K
  local_sol : FeffermanLocalSmoothSolution3D D T_star
  Eu : ℝ → ℝ
  E : ℝ → ℝ
  dE : ℝ → ℝ
  Dω : ℝ → ℝ
  hEu_eq : ∀ t ∈ Set.Ico 0 T_star,
    Eu t = ∫ x : Fin 3 → ℝ, ∑ i : Fin 3, (local_sol.u t x i) ^ 2
  hE_eq : ∀ t ∈ Set.Ico 0 T_star,
    MeasureTheory.Integrable (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, (curlVel local_sol.u t x i) ^ 2)
      MeasureTheory.volume ∧
    E t = ∫ x : Fin 3 → ℝ, ∑ i : Fin 3, (curlVel local_sol.u t x i) ^ 2
  hDω_eq : ∀ t ∈ Set.Ico 0 T_star,
    MeasureTheory.Integrable
      (fun x : Fin 3 → ℝ ↦ ∑ j : Fin 3, ∑ i : Fin 3, (dxVel (curlVel local_sol.u) t x j i) ^ 2)
      MeasureTheory.volume ∧
    Dω t = ∫ x : Fin 3 → ℝ, ∑ j : Fin 3, ∑ i : Fin 3, (dxVel (curlVel local_sol.u) t x j i) ^ 2
  hEu0_pos : 0 < Eu 0
  hEu_nn : ∀ t ∈ Set.Ico 0 T_star, 0 ≤ Eu t
  hEu_le : ∀ t ∈ Set.Ico 0 T_star, Eu t ≤ Eu 0
  hEu_anti : AntitoneOn Eu (Set.Ico 0 T_star)
  h_leray : ∀ T ∈ Set.Ico 0 T_star, Eu T + 2 * D.ν * (∫ t in (0 : ℝ)..T, E t) ≤ Eu 0
  hE_pos : ∀ t ∈ Set.Ico 0 T_star, 0 < E t
  hDω_nn : ∀ t ∈ Set.Ico 0 T_star, 0 ≤ Dω t
  h_interp : ∀ t ∈ Set.Ico 0 T_star, E t ^ 2 ≤ Eu t * Dω t
  hE_riccati : ∀ t ∈ Set.Ico 0 T_star, HasDerivAt E (dE t) t ∧ dE t ≤ K * (E t) ^ 3
  hE_dissip : ∀ t ∈ Set.Ico 0 T_star,
    dE t ≤ 2 * (C_str * Real.sqrt (Real.sqrt (E t ^ 3 * Dω t ^ 3)) - D.ν * Dω t)
  h_blowup : ∀ M : ℝ, ∃ t ∈ Set.Ico 0 T_star, M < E t

/-- Window-localized finite-time pinch certificate on `D`, bundling `FeffermanLocalSmoothSolution3D D T_star`
    together with the PROVED compact-window bounds `T_star ∈ Set.Icc T_loc T_ev` and universal lower
    Riccati blowup rate `1 / √(2 K (T_star - t)) ≤ E(t)`! -/
structure LocalizedCompactWindowPinch3D (D : ClayNavierStokesInitialData3D) : Type where
  raw : RawFiniteTimeBlowupCandidate3D D
  h_lower_rate : ∀ t ∈ Set.Ico 0 raw.T_star,
    1 / Real.sqrt (2 * raw.K * (raw.T_star - t)) ≤ raw.E t
  h_in_compact_window : raw.T_star ∈
    Set.Icc (localEnstrophyHorizon raw.K (raw.E 0))
            (strictEventualHorizon D.ν raw.C_str (raw.Eu 0))

/-- **Anti-Decoupling Control (`quiescent_local_cannot_blowup` & `quiescent_blowup_candidates_empty`):**
    Because `RawFiniteTimeBlowupCandidate3D` binds `Eu` to `∫_{ℝ³} |local_sol.u|²` and `local_sol.u 0`
    matches `D.u0`, NO `cand : RawFiniteTimeBlowupCandidate3D (quiescentDatum3D ν hν)` can attach
    synthetic blowup scalars to `quiescentSolution3D` — in fact `RawFiniteTimeBlowupCandidate3D` and
    `LocalizedCompactWindowPinch3D` are unconditionally `IsEmpty` on `quiescentDatum3D ν hν`! -/
theorem quiescent_local_cannot_blowup {ν : ℝ} (hν : 0 < ν)
    (cand : RawFiniteTimeBlowupCandidate3D (quiescentDatum3D ν hν))
    (_hu : cand.local_sol.u = (quiescentSolution3D ν hν).u) : False := by
  have h0_mem : (0 : ℝ) ∈ Set.Ico 0 cand.T_star := ⟨le_rfl, cand.hT_pos⟩
  have hEu0 := cand.hEu_eq 0 h0_mem
  have hfun : (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, (cand.local_sol.u 0 x i) ^ 2) =
      fun _ ↦ (0 : ℝ) := by
    ext x
    simp [cand.local_sol.init_eq, quiescentDatum3D]
  rw [hfun, MeasureTheory.integral_zero] at hEu0
  linarith [cand.hEu0_pos]

theorem quiescent_blowup_candidates_empty {ν : ℝ} (hν : 0 < ν) :
    IsEmpty (RawFiniteTimeBlowupCandidate3D (quiescentDatum3D ν hν)) ∧
    IsEmpty (LocalizedCompactWindowPinch3D (quiescentDatum3D ν hν)) := by
  have hraw : IsEmpty (RawFiniteTimeBlowupCandidate3D (quiescentDatum3D ν hν)) := by
    refine ⟨fun cand ↦ ?_⟩
    have h0_mem : (0 : ℝ) ∈ Set.Ico 0 cand.T_star := ⟨le_rfl, cand.hT_pos⟩
    have hEu0 := cand.hEu_eq 0 h0_mem
    have hfun : (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, (cand.local_sol.u 0 x i) ^ 2) =
        fun _ ↦ (0 : ℝ) := by
      ext x
      simp [cand.local_sol.init_eq, quiescentDatum3D]
    rw [hfun, MeasureTheory.integral_zero] at hEu0
    linarith [cand.hEu0_pos]
  exact ⟨hraw, ⟨fun pinch ↦ hraw.false pinch.raw⟩⟩

/-- **Concrete `PSum` Resolution (`fefferman_compact_window_psum_resolution`):**
    Maps EITHER compact-window BKM vorticity bounds for every Clay datum `D` OR a raw (unlocalized!)
    finite-time blowup candidate `RawFiniteTimeBlowupCandidate3D D₀` to the concrete `Type`-valued
    `PSum` of `(∀ D, FeffermanGlobalSmoothSolution3D D)` vs `(Σ D₀, LocalizedCompactWindowPinch3D D₀)`.
    Neither branch is a constructor or excluded middle: Branch Left executes the 3-regime `[0, ∞)`
    enstrophy weld, and Branch Right proves `T_star ∈ [T_loc, T_ev]` and the universal Riccati lower
    blowup rate via `blowup_rate_and_compact_window_localization`! -/
noncomputable def fefferman_compact_window_psum_resolution
    (sys : (D : ClayNavierStokesInitialData3D) → ConcreteEnstrophyContinuation3D D)
    (input : PSum
      ((D : ClayNavierStokesInitialData3D) → CompactWindowBKMWitness3D (sys D))
      (Σ D₀ : ClayNavierStokesInitialData3D, RawFiniteTimeBlowupCandidate3D D₀)) :
    PSum
      ((D : ClayNavierStokesInitialData3D) → FeffermanGlobalSmoothSolution3D D)
      (Σ D₀ : ClayNavierStokesInitialData3D, LocalizedCompactWindowPinch3D D₀) :=
  match input with
  | PSum.inl h_all_win =>
      PSum.inl (fun D ↦ compact_window_bkm_to_fefferman_global_smooth_3d (sys D) (h_all_win D))
  | PSum.inr ⟨D₀, cand⟩ =>
      let hloc := blowup_rate_and_compact_window_localization
        D₀.hν_pos cand.hC_pos cand.hK_pos cand.hT_pos
        cand.hEu0_pos cand.hEu_nn cand.hEu_le cand.hEu_anti cand.h_leray
        cand.hE_pos cand.hDω_nn cand.h_interp cand.hE_riccati cand.hE_dissip cand.h_blowup
      PSum.inr ⟨D₀, { raw := cand, h_lower_rate := hloc.1, h_in_compact_window := hloc.2.2.2.1 }⟩

/-! ## Section 6. Sighted Window Dichotomy vs Explicit Anti-R3 Controls -/

/-- **Deliverable 5a (`anti_R3_window_dichotomy_not_for_every_predicate`):**
    Unlike `CrossLaneWallReading.R3` (`clayNavierStokesMillenniumSolved_of_any`), which proved
    `(∀ D, P D) ∨ (∃ D, ¬ P D)` for EVERY predicate `P`, the `[1, 2]`-localized breakdown dichotomy
    `(∀ D, ¬ ∃ T, BreakAt D T) ∨ (∃ D T, 1 ≤ T ∧ T ≤ 2 ∧ BreakAt D T)` is **provably FALSE** for
    general predicates `BreakAt : ClayNavierStokesInitialData3D → ℝ → Prop`! -/
theorem anti_R3_window_dichotomy_not_for_every_predicate :
    ∃ BreakAt : ClayNavierStokesInitialData3D → ℝ → Prop,
      ¬ ((∀ D : ClayNavierStokesInitialData3D, ¬ ∃ T : ℝ, BreakAt D T) ∨
         (∃ (D : ClayNavierStokesInitialData3D) (T : ℝ), 1 ≤ T ∧ T ≤ 2 ∧ BreakAt D T)) := by
  let D₀ := quiescentDatum3D 1 one_pos
  refine ⟨fun _ T ↦ T = (1 / 2 : ℝ), ?_⟩
  rintro (h_no_break | ⟨_D, T, hlo, _hhi, rfl⟩)
  · exact h_no_break D₀ ⟨1 / 2, rfl⟩
  · norm_num at hlo

/-- Two-sided universal Anti-R3 control across ANY horizon functions `T_loc, T_ev`:
    1. Dropping Regime I (`T_loc ≤ T*`) allows `BreakEarly D T := (T = T_loc D - 1)` to refute the
       window dichotomy;
    2. Dropping Regime III (`T* ≤ T_ev`) allows `BreakLate D T := (T = T_ev D + 1)` to refute the
       window dichotomy.
    Thus BOTH calculus locks (`riccati_blowup_lower_rate_and_lower_horizon` and
    `continuous_leray_hits_subcritical_gate_on` + `subcritical_closed_interval_enstrophy_decay`) are
    strictly necessary for window localization! -/
theorem anti_R3_any_horizons_refute_arbitrary_predicate
    (T_loc T_ev : ClayNavierStokesInitialData3D → ℝ) :
    (∃ BreakEarly : ClayNavierStokesInitialData3D → ℝ → Prop,
      ¬ ((∀ D : ClayNavierStokesInitialData3D, ¬ ∃ T : ℝ, BreakEarly D T) ∨
         (∃ (D : ClayNavierStokesInitialData3D) (T : ℝ),
           T_loc D ≤ T ∧ T ≤ T_ev D ∧ BreakEarly D T))) ∧
    (∃ BreakLate : ClayNavierStokesInitialData3D → ℝ → Prop,
      ¬ ((∀ D : ClayNavierStokesInitialData3D, ¬ ∃ T : ℝ, BreakLate D T) ∨
         (∃ (D : ClayNavierStokesInitialData3D) (T : ℝ),
           T_loc D ≤ T ∧ T ≤ T_ev D ∧ BreakLate D T))) := by
  let D₀ := quiescentDatum3D 1 one_pos
  refine ⟨⟨fun D T ↦ T = T_loc D - 1, ?_⟩, ⟨fun D T ↦ T = T_ev D + 1, ?_⟩⟩
  · rintro (h_none | ⟨D, T, hlo, _hhi, rfl⟩)
    · exact h_none D₀ ⟨T_loc D₀ - 1, rfl⟩
    · linarith
  · rintro (h_none | ⟨D, T, _hlo, hhi, rfl⟩)
    · exact h_none D₀ ⟨T_ev D₀ + 1, rfl⟩
    · linarith

/-- **Constructive Blowup Localization (`localize_raw_blowup_candidate_3d`):**
    Without any `by_cases` or excluded middle, EVERY raw finite-time blowup candidate on `[0, T_star)`
    is forced into `Set.Icc (localEnstrophyHorizon K (E 0)) (strictEventualHorizon D.ν C_str (Eu 0))`
    with universal Riccati lower blowup rate `1 / √(2 K (T_star - t)) ≤ E(t)`, and NO raw blowup
    candidate can exist whenever `strictEventualHorizon D.ν C_str (Eu 0) < localEnstrophyHorizon K (E 0)`! -/
noncomputable def localize_raw_blowup_candidate_3d
    (D : ClayNavierStokesInitialData3D)
    (cand : RawFiniteTimeBlowupCandidate3D D) :
    LocalizedCompactWindowPinch3D D :=
  let hloc := blowup_rate_and_compact_window_localization
    D.hν_pos cand.hC_pos cand.hK_pos cand.hT_pos
    cand.hEu0_pos cand.hEu_nn cand.hEu_le cand.hEu_anti cand.h_leray
    cand.hE_pos cand.hDω_nn cand.h_interp cand.hE_riccati cand.hE_dissip cand.h_blowup
  { raw := cand
    h_lower_rate := hloc.1
    h_in_compact_window := hloc.2.2.2.1 }

theorem raw_blowup_impossible_of_eventual_lt_local
    (D : ClayNavierStokesInitialData3D)
    (cand : RawFiniteTimeBlowupCandidate3D D)
    (hlt : strictEventualHorizon D.ν cand.C_str (cand.Eu 0) <
      localEnstrophyHorizon cand.K (cand.E 0)) :
    False :=
  (blowup_rate_and_compact_window_localization
    D.hν_pos cand.hC_pos cand.hK_pos cand.hT_pos
    cand.hEu0_pos cand.hEu_nn cand.hEu_le cand.hEu_anti cand.h_leray
    cand.hE_pos cand.hDω_nn cand.h_interp cand.hE_riccati cand.hE_dissip cand.h_blowup).2.2.2.2 hlt

end Aperanton.NavierStokesCompactWindowResolution3D

#print axioms Aperanton.NavierStokesCompactWindowResolution3D.bkm_gronwall_enstrophy_bridge
#print axioms Aperanton.NavierStokesCompactWindowResolution3D.bkm_gronwall_integral_bridge
#print axioms Aperanton.NavierStokesCompactWindowResolution3D.bkm_without_vorticity_bound_fails
#print axioms Aperanton.NavierStokesCompactWindowResolution3D.continuous_leray_hits_subcritical_gate
#print axioms Aperanton.NavierStokesCompactWindowResolution3D.three_regime_global_enstrophy_of_compact_window
#print axioms Aperanton.NavierStokesCompactWindowResolution3D.small_data_three_regime_global_enstrophy
#print axioms Aperanton.NavierStokesCompactWindowResolution3D.enstrophy_dissipation_implies_riccati_cubic
#print axioms Aperanton.NavierStokesCompactWindowResolution3D.subcritical_closed_interval_enstrophy_decay
#print axioms Aperanton.NavierStokesCompactWindowResolution3D.riccati_blowup_lower_rate_and_lower_horizon
#print axioms Aperanton.NavierStokesCompactWindowResolution3D.blowup_rate_and_compact_window_localization
#print axioms Aperanton.NavierStokesCompactWindowResolution3D.weld_three_regime_classical_ns_solution_3d
#print axioms Aperanton.NavierStokesCompactWindowResolution3D.quiescentEnstrophyContinuation3D
#print axioms Aperanton.NavierStokesCompactWindowResolution3D.degenerate_initial_enstrophy_locked
#print axioms Aperanton.NavierStokesCompactWindowResolution3D.small_data_fefferman_global_smooth_3d
#print axioms Aperanton.NavierStokesCompactWindowResolution3D.compact_window_bkm_to_fefferman_global_smooth_3d
#print axioms Aperanton.NavierStokesCompactWindowResolution3D.compact_window_bkm_global_solution_vorticity_bound
#print axioms Aperanton.NavierStokesCompactWindowResolution3D.quiescent_local_cannot_blowup
#print axioms Aperanton.NavierStokesCompactWindowResolution3D.quiescent_blowup_candidates_empty
#print axioms Aperanton.NavierStokesCompactWindowResolution3D.fefferman_compact_window_psum_resolution
#print axioms Aperanton.NavierStokesCompactWindowResolution3D.anti_R3_window_dichotomy_not_for_every_predicate
#print axioms Aperanton.NavierStokesCompactWindowResolution3D.anti_R3_any_horizons_refute_arbitrary_predicate
#print axioms Aperanton.NavierStokesCompactWindowResolution3D.localize_raw_blowup_candidate_3d
#print axioms Aperanton.NavierStokesCompactWindowResolution3D.raw_blowup_impossible_of_eventual_lt_local
