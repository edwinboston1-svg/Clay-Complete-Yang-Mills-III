/-
  Aperanton/SwapDefectLogSlope4D.lean -- THE LOGARITHMIC SLOPE AT A LOW BAR: A BOUND
  `A' ≤ c · A · log (1/A)` OF THE SLOPE OF THE SWAP DEFECT, ASKED ONLY BETWEEN TWO BARS `a ≤ a'`
  ABOVE THE LAST COUPLING OF THE BAR `a`, GIVES THE DOUBLING GAIN
  `(1/c) · log (log (1/a) / log (1/a'))`, THE RATE, A FLOOR FOR THE CONSTANT AND ITS SCORE AGAINST
  THE ONE-LOOP FIGURE, AT EVERY COMPACT CONNECTED SIMPLE GROUP.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 13 (staked before this module, commit 8889c63c2b); predictions D10 to D17.  It is the
  kernel form of item (1) of the W9 bracket of 69.25 of the crossing campaign (a desk proof there).

  D10.  `loglog_stretch_strict`, `loglog_power_of_ge` (`f (b₀ + δ) ≤ a₀^(e^{-c δ})`),
        `loglog_stretch_open_of_ge`, `exp_neg_log_mul_eq_rpow`; the two-function form
        `sSup_sublevel_ge_of_log_slope`.
  D11.  `coldAtBar`, `lastColdAt`, `lastColdAt_bar`, `lastColdAt_pos`, `lastColdAt_le_lastColdOf`,
        `lastColdAt_mono_bar`, `lastColdAt_eighty`.
  D12.  `general_double_of_two_bars`: `A β N ≤ a'`, `a' ≤ 1/80`, `68 a'² ≤ a` give `A β (2N) ≤ a`.
  D13.  `lastColdAt_double_of_log_slope`, `lastColdAt_double_of_log_slope_sqrt`
        (`a' = √(a/68)`, gain `(1/c) log (2L/(L + log 68))`), `lastColdAt_double_of_log_slope_pow`
        (the bar `(1/68)^n`, gain `(1/c) log (2n/(n+1))`).
  D14.  `lastColdAt_dyadic_ge`, `lastColdOf_dyadic_ge_of_log_slope`,
        `lastColdOf_rung_ge_linear_of_dyadic`, `lastColdOf_rung_ge_of_log_slope`,
        `general_coldWithARate_of_log_slope`.
  D15.  `log_slope_constant_floor` (a constant under the logarithm over the lattice's own gain is
        refuted); `gain_antitone`, `log_two_bars_lt_log_two`, `tendsto_log_two_bars`, `kappa_eq`,
        `log_two_div_kappa`, `gain_at_bar_eq_share`, `su2_lastColdAt_double_at_kappa`.
  D16.  `oneScale`, `oneScale_hasDerivAt` (the hypothesis of D10 with equality),
        `oneScale_double_shift`, `oneScale_double_sq`, `oneScale_slope_eq_factor_mul`,
        `forty_three_lt_factor`.
  D17.  `su2OneLoopStep_eq_strip`, `kappa_mul_ceiling`.
  D22.  (section 16 of the page, staked f5d0be8ba2) THE WELD TO THEOREM W:
        `general_power_of_log_slope` (the fixed loss `A (β + δ) N ≤ a₀^(e^{-c δ})`),
        `general_rung_of_log_slope` (the rung `A β N ≤ a₀` gives `A (β + δ) N ≤ 1/80`),
        `general_walk_of_log_slope` (one constant for every side above an anchor: the side
        `(2^k)^J L_star` is cold at `β₀ + J δ`, through
        `W9Walk.interfaceIBase_swapDefect4D_of_fixed_loss_walk`).

  It composes `hasDerivAt_swapDefect4D`, `InterfaceICrit` on the carrier
  (`interfaceICrit_swapDefect4D`), `lastColdOf` with its lemmas, `lastColdOf_dyadic_le_rung`,
  `general_coldWithARate_iff_lastColdOf_linear`, and `su2OneLoopStep` of `TraceAmplitudeWeld4D`.
  The technique is classical: the comparison principle for a differential inequality, through
  the first-exit lemma of Mathlib (`image_le_of_deriv_right_lt_deriv_boundary'`); `W = 0`.

  WHAT THIS IS NOT.  The inequality.  Every theorem on the lattice takes the logarithmic slope
  bound as `hslope`; no slope of any lattice is bounded in this module, at any group.  The profile
  `oneScale` is a function, not a lattice gauge theory.  The four-dimensional continuum gap is not
  proved.  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.SwapDefectSublevelSlopeAll4D
import Aperanton.TraceAmplitudeWeld4D
import Aperanton.W9TheoremW

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Aperanton.Klitys

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClayYangMillsDefs Aperanton.ContinuumRungBridge4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.BalabanUVMultiscale




/-! ## D10. The stretch for a logarithmic slope -/

/-- The barrier of the comparison: `exp (-(L₀ e^{-c (x - b₀)}))`. -/
noncomputable def logBarrier (L₀ c b₀ x : ℝ) : ℝ :=
  Real.exp (-(L₀ * Real.exp (-(c * (x - b₀)))))

lemma logBarrier_pos (L₀ c b₀ x : ℝ) : 0 < logBarrier L₀ c b₀ x := Real.exp_pos _

lemma logBarrier_hasDerivAt (L₀ c b₀ x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ logBarrier L₀ c b₀ y)
      (c * (L₀ * Real.exp (-(c * (x - b₀)))) * logBarrier L₀ c b₀ x) x := by
  unfold logBarrier
  have h1 : HasDerivAt (fun y : ℝ ↦ -(c * (y - b₀))) (-c) x := by
    have h := ((hasDerivAt_id' x).sub_const b₀).const_mul (-c)
    have e : (fun y : ℝ ↦ -(c * (y - b₀))) = fun y : ℝ ↦ -c * (y - b₀) := by
      funext y
      ring
    rw [e]
    simpa using h
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-(c * (y - b₀))))
      (Real.exp (-(c * (x - b₀))) * (-c)) x := h1.exp
  have h3 : HasDerivAt (fun y : ℝ ↦ -(L₀ * Real.exp (-(c * (y - b₀)))))
      (-(L₀ * (Real.exp (-(c * (x - b₀))) * (-c)))) x := (h2.const_mul L₀).neg
  have h4 := h3.exp
  convert h4 using 1
  ring

lemma log_one_div_logBarrier (L₀ c b₀ x : ℝ) :
    Real.log (1 / logBarrier L₀ c b₀ x) = L₀ * Real.exp (-(c * (x - b₀))) := by
  unfold logBarrier
  rw [one_div, Real.log_inv, Real.log_exp, neg_neg]

lemma exp_neg_log_one_div {a : ℝ} (ha : 0 < a) : Real.exp (-(Real.log (1 / a))) = a := by
  rw [one_div, Real.log_inv, neg_neg, Real.exp_log ha]

lemma logBarrier_start {a₀ : ℝ} (ha₀ : 0 < a₀) (c b₀ : ℝ) :
    logBarrier (Real.log (1 / a₀)) c b₀ b₀ = a₀ := by
  unfold logBarrier
  rw [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one]
  exact exp_neg_log_one_div ha₀

/-- Where `t ≤ log (L₀ / L₁)` the barrier value `exp (-(L₀ e^{-t}))` is at most `exp (-L₁)`. -/
lemma exp_neg_mul_exp_le {L₀ L₁ t : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 < L₁)
    (ht : t ≤ Real.log (L₀ / L₁)) :
    Real.exp (-(L₀ * Real.exp (-t))) ≤ Real.exp (-L₁) := by
  have hq : 0 < L₀ / L₁ := div_pos hL₀ hL₁
  have h1 : Real.exp (-(Real.log (L₀ / L₁))) ≤ Real.exp (-t) :=
    Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-(Real.log (L₀ / L₁))) = L₁ / L₀ := by
    rw [← Real.log_inv, Real.exp_log (inv_pos.mpr hq), inv_div]
  rw [h2] at h1
  have h3 : L₁ ≤ L₀ * Real.exp (-t) := by
    have h := mul_le_mul_of_nonneg_left h1 hL₀.le
    have e : L₀ * (L₁ / L₀) = L₁ := by field_simp
    rwa [e] at h
  exact Real.exp_le_exp.mpr (by linarith)

/-- The logarithms of the two bars: `0 < log (1/a₁) ≤ log (1/a₀)`. -/
lemma log_bars {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₀₁ : a₀ ≤ a₁) (ha₁ : a₁ < 1) :
    0 < Real.log (1 / a₁) ∧ Real.log (1 / a₁) ≤ Real.log (1 / a₀) := by
  have ha₁pos : 0 < a₁ := lt_of_lt_of_le ha₀ ha₀₁
  refine ⟨Real.log_pos (one_lt_one_div ha₁pos ha₁), ?_⟩
  exact Real.log_le_log (one_div_pos.mpr ha₁pos) (one_div_le_one_div_of_le ha₀ ha₀₁)

/-- **THE STRETCH, STRICT FORM.**  With a rate `c₂` above the constant `c` of the slope bound, the
function stays under the barrier `a₀^(e^{-c₂ (x - b₀)})` as far as the barrier is at most `a₁`. -/
theorem loglog_stretch_strict {f f' : ℝ → ℝ} {b₀ a₀ a₁ c c₂ : ℝ}
    (ha₀ : 0 < a₀) (ha₀₁ : a₀ ≤ a₁) (ha₁ : a₁ < 1) (hc₂ : 0 < c₂) (hcc : c < c₂)
    (hf : ∀ x, b₀ ≤ x → HasDerivAt f (f' x) x) (h0 : f b₀ ≤ a₀)
    (hslope : ∀ x, b₀ ≤ x → 0 < f x → f x ≤ a₁ → f' x ≤ c * f x * Real.log (1 / f x)) :
    ∀ x ∈ Icc b₀ (b₀ + (1 / c₂) * Real.log (Real.log (1 / a₀) / Real.log (1 / a₁))),
      f x ≤ logBarrier (Real.log (1 / a₀)) c₂ b₀ x := by
  intro x hx
  obtain ⟨hL₁, hL₁₀⟩ := log_bars ha₀ ha₀₁ ha₁
  have hL₀ : 0 < Real.log (1 / a₀) := lt_of_lt_of_le hL₁ hL₁₀
  have ha₁pos : 0 < a₁ := lt_of_lt_of_le ha₀ ha₀₁
  refine image_le_of_deriv_right_lt_deriv_boundary' (f := f) (f' := f')
    (B := fun y ↦ logBarrier (Real.log (1 / a₀)) c₂ b₀ y)
    (B' := fun y ↦ c₂ * (Real.log (1 / a₀) * Real.exp (-(c₂ * (y - b₀)))) *
      logBarrier (Real.log (1 / a₀)) c₂ b₀ y)
    (fun y hy ↦ (hf y hy.1).continuousAt.continuousWithinAt)
    (fun y hy ↦ (hf y hy.1).hasDerivWithinAt) ?_
    (fun y _ ↦ (logBarrier_hasDerivAt _ c₂ b₀ y).continuousAt.continuousWithinAt)
    (fun y _ ↦ (logBarrier_hasDerivAt _ c₂ b₀ y).hasDerivWithinAt) (fun y hy hfy ↦ ?_) hx
  · rw [logBarrier_start ha₀]
    exact h0
  · have hBpos := logBarrier_pos (Real.log (1 / a₀)) c₂ b₀ y
    have hy2 : y - b₀ < (1 / c₂) * Real.log (Real.log (1 / a₀) / Real.log (1 / a₁)) := by
      linarith [hy.2]
    have hmul : c₂ * (y - b₀) ≤ Real.log (Real.log (1 / a₀) / Real.log (1 / a₁)) := by
      have h := mul_lt_mul_of_pos_left hy2 hc₂
      rw [← mul_assoc, mul_one_div_cancel hc₂.ne', one_mul] at h
      exact h.le
    have hBle : logBarrier (Real.log (1 / a₀)) c₂ b₀ y ≤ a₁ := by
      have h := exp_neg_mul_exp_le hL₀ hL₁ hmul
      rw [exp_neg_log_one_div ha₁pos] at h
      exact h
    have hfpos : 0 < f y := by rw [hfy]; exact hBpos
    have hfle : f y ≤ a₁ := by rw [hfy]; exact hBle
    have hs := hslope y hy.1 hfpos hfle
    rw [hfy, log_one_div_logBarrier] at hs
    have hE : 0 < Real.log (1 / a₀) * Real.exp (-(c₂ * (y - b₀))) :=
      mul_pos hL₀ (Real.exp_pos _)
    have hprod : 0 < logBarrier (Real.log (1 / a₀)) c₂ b₀ y *
        (Real.log (1 / a₀) * Real.exp (-(c₂ * (y - b₀)))) := mul_pos hBpos hE
    have hlt := mul_lt_mul_of_pos_right hcc hprod
    calc f' y ≤ c * logBarrier (Real.log (1 / a₀)) c₂ b₀ y *
          (Real.log (1 / a₀) * Real.exp (-(c₂ * (y - b₀)))) := hs
      _ = c * (logBarrier (Real.log (1 / a₀)) c₂ b₀ y *
          (Real.log (1 / a₀) * Real.exp (-(c₂ * (y - b₀))))) := by ring
      _ < c₂ * (logBarrier (Real.log (1 / a₀)) c₂ b₀ y *
          (Real.log (1 / a₀) * Real.exp (-(c₂ * (y - b₀))))) := hlt
      _ = c₂ * (Real.log (1 / a₀) * Real.exp (-(c₂ * (y - b₀)))) *
          logBarrier (Real.log (1 / a₀)) c₂ b₀ y := by ring

/-- **D10, THE POWER LAW.**  Under the logarithmic slope bound with the constant `c` itself, for
`0 ≤ δ < (1/c) log (log (1/a₀) / log (1/a₁))` the function at `b₀ + δ` is at most
`exp (-(log (1/a₀) e^{-c δ})) = a₀^(e^{-c δ})`. -/
theorem loglog_power_of_ge {f f' : ℝ → ℝ} {b₀ a₀ a₁ c : ℝ}
    (ha₀ : 0 < a₀) (ha₀₁ : a₀ ≤ a₁) (ha₁ : a₁ < 1) (hc : 0 < c)
    (hf : ∀ x, b₀ ≤ x → HasDerivAt f (f' x) x) (h0 : f b₀ ≤ a₀)
    (hslope : ∀ x, b₀ ≤ x → 0 < f x → f x ≤ a₁ → f' x ≤ c * f x * Real.log (1 / f x))
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ < (1 / c) * Real.log (Real.log (1 / a₀) / Real.log (1 / a₁))) :
    f (b₀ + δ) ≤ Real.exp (-(Real.log (1 / a₀) * Real.exp (-(c * δ)))) := by
  rcases hδ0.eq_or_lt with h0δ | hδpos
  · rw [← h0δ, add_zero, mul_zero, neg_zero, Real.exp_zero, mul_one, exp_neg_log_one_div ha₀]
    exact h0
  · set T : ℝ := Real.log (Real.log (1 / a₀) / Real.log (1 / a₁)) with hT
    have hcT : c * δ < T := by
      have h := mul_lt_mul_of_pos_left hδ hc
      rwa [← mul_assoc, mul_one_div_cancel hc.ne', one_mul] at h
    have hlt : c < T / δ := (lt_div_iff₀ hδpos).mpr hcT
    have hcont : Continuous fun t : ℝ ↦
        Real.exp (-(Real.log (1 / a₀) * Real.exp (-(t * δ)))) := by fun_prop
    have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-(Real.log (1 / a₀) * Real.exp (-(t * δ)))))
        (𝓝[>] c) (𝓝 (Real.exp (-(Real.log (1 / a₀) * Real.exp (-(c * δ)))))) :=
      (hcont.tendsto c).mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t in 𝓝[>] c,
        f (b₀ + δ) ≤ Real.exp (-(Real.log (1 / a₀) * Real.exp (-(t * δ)))) := by
      have h1 : ∀ᶠ t in 𝓝[>] c, t < T / δ := nhdsWithin_le_nhds (Iio_mem_nhds hlt)
      have h2 : ∀ᶠ t in 𝓝[>] c, c < t := self_mem_nhdsWithin
      filter_upwards [h1, h2] with t ht1 ht2
      have htpos : 0 < t := lt_trans hc ht2
      have htδ : t * δ < T := (lt_div_iff₀ hδpos).mp ht1
      have hmem : b₀ + δ ∈ Icc b₀ (b₀ + (1 / t) * T) := by
        refine ⟨by linarith, ?_⟩
        have h3 : δ ≤ (1 / t) * T := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ htpos]
          linarith
        linarith
      have h := loglog_stretch_strict ha₀ ha₀₁ ha₁ htpos ht2 hf h0 hslope (b₀ + δ) hmem
      unfold logBarrier at h
      rwa [add_sub_cancel_left] at h
    exact ge_of_tendsto hlim hev

/-- **D10, THE STRETCH.**  Under the logarithmic slope bound the function stays at most `a₁` on
`[b₀, b₀ + (1/c) log (log (1/a₀) / log (1/a₁)))`. -/
theorem loglog_stretch_open_of_ge {f f' : ℝ → ℝ} {b₀ a₀ a₁ c : ℝ}
    (ha₀ : 0 < a₀) (ha₀₁ : a₀ ≤ a₁) (ha₁ : a₁ < 1) (hc : 0 < c)
    (hf : ∀ x, b₀ ≤ x → HasDerivAt f (f' x) x) (h0 : f b₀ ≤ a₀)
    (hslope : ∀ x, b₀ ≤ x → 0 < f x → f x ≤ a₁ → f' x ≤ c * f x * Real.log (1 / f x)) :
    ∀ x ∈ Ico b₀ (b₀ + (1 / c) * Real.log (Real.log (1 / a₀) / Real.log (1 / a₁))),
      f x ≤ a₁ := by
  intro x hx
  obtain ⟨hL₁, hL₁₀⟩ := log_bars ha₀ ha₀₁ ha₁
  have hL₀ : 0 < Real.log (1 / a₀) := lt_of_lt_of_le hL₁ hL₁₀
  have ha₁pos : 0 < a₁ := lt_of_lt_of_le ha₀ ha₀₁
  have hδ0 : 0 ≤ x - b₀ := sub_nonneg.mpr hx.1
  have hδ : x - b₀ < (1 / c) * Real.log (Real.log (1 / a₀) / Real.log (1 / a₁)) := by
    linarith [hx.2]
  have h := loglog_power_of_ge ha₀ ha₀₁ ha₁ hc hf h0 hslope hδ0 hδ
  rw [add_sub_cancel] at h
  have hmul : c * (x - b₀) ≤ Real.log (Real.log (1 / a₀) / Real.log (1 / a₁)) := by
    have h' := mul_lt_mul_of_pos_left hδ hc
    rw [← mul_assoc, mul_one_div_cancel hc.ne', one_mul] at h'
    exact h'.le
  have h2 := exp_neg_mul_exp_le hL₀ hL₁ hmul
  rw [exp_neg_log_one_div ha₁pos] at h2
  exact le_trans h h2

/-- The barrier value is the power `a₀^(e^{-c δ})`. -/
lemma exp_neg_log_mul_eq_rpow {a₀ : ℝ} (ha₀ : 0 < a₀) (E : ℝ) :
    Real.exp (-(Real.log (1 / a₀) * E)) = a₀ ^ E := by
  rw [Real.rpow_def_of_pos ha₀, one_div, Real.log_inv]
  congr 1
  ring

/-! ## The two-function form: the gain of a level -/

/-- **THE GAIN OF A LEVEL.**  `f` and `g` are two functions of the coupling (a side and its double).
If `f` starts at most `a` at `b₀`, obeys the logarithmic slope bound where it is at most `a'`, and
`f ≤ a'` gives `g ≤ a`, then the largest coupling with `g ≤ a` is at least
`b₀ + (1/c) log (log (1/a) / log (1/a'))`. -/
theorem sSup_sublevel_ge_of_log_slope {f f' g : ℝ → ℝ} {b₀ a a' c : ℝ}
    (ha : 0 < a) (haa : a ≤ a') (ha' : a' < 1) (hc : 0 < c)
    (hf : ∀ x, b₀ ≤ x → HasDerivAt f (f' x) x) (h0 : f b₀ ≤ a)
    (hslope : ∀ x, b₀ ≤ x → 0 < f x → f x ≤ a' → f' x ≤ c * f x * Real.log (1 / f x))
    (hD : ∀ x, b₀ ≤ x → f x ≤ a' → g x ≤ a)
    (hbdd : BddAbove {β : ℝ | g β ≤ a}) :
    b₀ + (1 / c) * Real.log (Real.log (1 / a) / Real.log (1 / a')) ≤
      sSup {β : ℝ | g β ≤ a} := by
  obtain ⟨hL₁, hL₁₀⟩ := log_bars ha haa ha'
  have hT : 0 ≤ (1 / c) * Real.log (Real.log (1 / a) / Real.log (1 / a')) :=
    mul_nonneg (one_div_pos.mpr hc).le (Real.log_nonneg ((one_le_div hL₁).mpr hL₁₀))
  have hbase : b₀ ≤ sSup {β : ℝ | g β ≤ a} :=
    le_csSup hbdd (hD b₀ le_rfl (le_trans h0 haa))
  have hstep : ∀ δ : ℝ, 0 ≤ δ →
      δ < (1 / c) * Real.log (Real.log (1 / a) / Real.log (1 / a')) →
      b₀ + δ ≤ sSup {β : ℝ | g β ≤ a} := by
    intro δ hδ0 hδ
    have hx : b₀ + δ ∈ Ico b₀ (b₀ + (1 / c) * Real.log (Real.log (1 / a) / Real.log (1 / a'))) :=
      ⟨by linarith, by linarith⟩
    have hfa := loglog_stretch_open_of_ge ha haa ha' hc hf h0 hslope (b₀ + δ) hx
    exact le_csSup hbdd (hD (b₀ + δ) (by linarith) hfa)
  by_contra hcon
  have hcon' := not_le.mp hcon
  have hmid := hstep ((sSup {β : ℝ | g β ≤ a} - b₀ +
      (1 / c) * Real.log (Real.log (1 / a) / Real.log (1 / a'))) / 2) (by linarith) (by linarith)
  linarith

/-! ## D16. The control: the one-scale profile -/

/-- The one-scale profile `exp (-(X e^{-κ β}))`: the defect `e^{-x}` of a box of `x = N/ξ`
correlation lengths, `ξ ∝ e^{κ β}`, `X` the side over the scale at the coupling zero. -/
noncomputable def oneScale (X κ β : ℝ) : ℝ := Real.exp (-(X * Real.exp (-(κ * β))))

lemma oneScale_eq_logBarrier (X κ β : ℝ) : oneScale X κ β = logBarrier X κ 0 β := by
  unfold oneScale logBarrier
  rw [sub_zero]

lemma oneScale_pos (X κ β : ℝ) : 0 < oneScale X κ β := Real.exp_pos _

/-- D16 (i): the profile meets the logarithmic slope bound at `c = κ` with equality. -/
theorem oneScale_hasDerivAt (X κ β : ℝ) :
    HasDerivAt (fun b : ℝ ↦ oneScale X κ b)
      (κ * oneScale X κ β * Real.log (1 / oneScale X κ β)) β := by
  have h := logBarrier_hasDerivAt X κ 0 β
  have e : (fun b : ℝ ↦ oneScale X κ b) = fun b : ℝ ↦ logBarrier X κ 0 b := by
    funext b
    exact oneScale_eq_logBarrier X κ b
  rw [e, oneScale_eq_logBarrier, log_one_div_logBarrier]
  convert h using 1
  ring

/-- D16 (ii): a doubling of the side moves every level of the profile by exactly `(log 2)/κ`. -/
theorem oneScale_double_shift (X : ℝ) {κ : ℝ} (hκ : κ ≠ 0) (β : ℝ) :
    oneScale (2 * X) κ (β + Real.log 2 / κ) = oneScale X κ β := by
  unfold oneScale
  have e : -(κ * (β + Real.log 2 / κ)) = -(κ * β) + -(Real.log 2) := by
    field_simp
    ring
  rw [e, Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-- D16 (iii): the profile has the doubling law with the constant one. -/
theorem oneScale_double_sq (X κ β : ℝ) : oneScale (2 * X) κ β = (oneScale X κ β) ^ 2 := by
  unfold oneScale
  rw [sq, ← Real.exp_add]
  congr 1
  ring

/-- D16 (iv), the identity: at `κ = 6π²/11` the linear slope `κ a log (1/a)` at a level `a` is
`1200 log 2 · a log (1/a)` times `π²/(2200 log 2)`. -/
theorem oneScale_slope_eq_factor_mul (a : ℝ) :
    6 * Real.pi ^ 2 / 11 * (a * Real.log (1 / a)) =
      1200 * Real.log 2 * (a * Real.log (1 / a)) * (Real.pi ^ 2 / (2200 * Real.log 2)) := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp
  ring

/-- D16 (iv), the factor: on the window `[1/80, 1/75]` it is more than forty-three. -/
theorem forty_three_lt_factor {a : ℝ} (h80 : 1 / 80 ≤ a) (h75 : a ≤ 1 / 75) :
    43 < 1200 * Real.log 2 * (a * Real.log (1 / a)) := by
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) h80
  have hl := Real.log_two_gt_d9
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h64 : (64 : ℝ) ≤ 1 / a := by
    rw [le_div_iff₀ ha]
    linarith
  have hlog64 : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
    norm_num
  have hlog : 6 * Real.log 2 ≤ Real.log (1 / a) := by
    rw [← hlog64]
    exact Real.log_le_log (by norm_num) h64
  have hprod : 1 / 80 * (6 * Real.log 2) ≤ a * Real.log (1 / a) :=
    mul_le_mul h80 hlog (by positivity) ha.le
  have hsq : (0.6931 : ℝ) ^ 2 ≤ Real.log 2 ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have hmul : 1200 * Real.log 2 * (1 / 80 * (6 * Real.log 2)) ≤
      1200 * Real.log 2 * (a * Real.log (1 / a)) :=
    mul_le_mul_of_nonneg_left hprod (by positivity)
  have e : 1200 * Real.log 2 * (1 / 80 * (6 * Real.log 2)) = 90 * Real.log 2 ^ 2 := by ring
  have hnum : (43 : ℝ) < 90 * (0.6931 : ℝ) ^ 2 := by norm_num
  linarith

/-! ## D15 (ii). The meter: the gain against the bars and the constant -/

/-- The gain falls as the constant grows. -/
lemma gain_antitone {c c' T : ℝ} (hc : 0 < c) (hcc : c ≤ c') (hT : 0 ≤ T) :
    (1 / c') * T ≤ (1 / c) * T :=
  mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hc hcc) hT

/-- With the doubling constant `68` the two-bar logarithm is below `log 2`. -/
lemma log_two_bars_lt_log_two {L K : ℝ} (hL : 0 < L) (hK : 0 < K) :
    Real.log (2 * L / (L + K)) < Real.log 2 := by
  have hpos : 0 < 2 * L / (L + K) := div_pos (by linarith) (by linarith)
  refine Real.log_lt_log hpos ?_
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- As the logarithm of the bar grows the two-bar logarithm tends to `log 2`. -/
theorem tendsto_log_two_bars (K : ℝ) :
    Tendsto (fun L : ℝ ↦ Real.log (2 * L / (L + K))) atTop (𝓝 (Real.log 2)) := by
  have h1 : Tendsto (fun L : ℝ ↦ L + K) atTop atTop :=
    tendsto_atTop_add_const_right atTop K tendsto_id
  have h2 : Tendsto (fun L : ℝ ↦ 2 * K / (L + K)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h1
  have h3 : Tendsto (fun L : ℝ ↦ 2 - 2 * K / (L + K)) atTop (𝓝 (2 - 0)) :=
    tendsto_const_nhds.sub h2
  have h4 : Tendsto (fun L : ℝ ↦ 2 * L / (L + K)) atTop (𝓝 2) := by
    rw [sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (-K)] with L hL
    have hne : L + K ≠ 0 := by linarith
    field_simp
    ring
  exact (Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp h4

/-- At the bar `68^(-n)` with the second bar `√(a/68)` the ratio of the logarithms is
`2n/(n+1)`. -/
lemma two_bars_pow (n : ℕ) :
    2 * ((n : ℝ) * Real.log 68) / ((n : ℝ) * Real.log 68 + Real.log 68) =
      2 * (n : ℝ) / ((n : ℝ) + 1) := by
  have hK : Real.log 68 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- The logarithm of the bar `(1/68)^n` is `n · log 68`. -/
lemma log_one_div_pow68 (n : ℕ) :
    Real.log (1 / (1 / 68 : ℝ) ^ n) = (n : ℝ) * Real.log 68 := by
  rw [one_div_pow, one_div_one_div, Real.log_pow]

/-! ## D15 (ii), D17. The figures: `κ = 1/(4 b₀) = 6π²/11`, the one-loop step, the welds -/

/-- The one-loop rate of `log ξ` in the coupling of the kernel at `SU(2)`. -/
theorem kappa_eq : 1 / (4 * beta0Coeff 2) = 6 * Real.pi ^ 2 / 11 := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  unfold beta0Coeff
  push_cast
  field_simp
  ring

/-- At the constant `κ` the limit of the gain is the one-loop step. -/
theorem log_two_div_kappa : Real.log 2 / (6 * Real.pi ^ 2 / 11) = su2OneLoopStep := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [su2OneLoopStep_eq]
  field_simp

/-- **THE METER.**  At the constant `x κ` and the bar `(1/68)^n` the gain is the one-loop step
times the share `log₂ (2n/(n+1)) / x`. -/
theorem gain_at_bar_eq_share {x : ℝ} (hx : x ≠ 0) (n : ℕ) :
    (1 / (x * (6 * Real.pi ^ 2 / 11))) * Real.log (2 * (n : ℝ) / ((n : ℝ) + 1)) =
      su2OneLoopStep * (Real.log (2 * (n : ℝ) / ((n : ℝ) + 1)) / Real.log 2) / x := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [su2OneLoopStep_eq]
  field_simp

/-- D17: the one-loop step is the pace `(2h/π) log 2` of a strip of half-width `h = 11/(12π)`. -/
theorem su2OneLoopStep_eq_strip :
    su2OneLoopStep = 2 * Real.log 2 / Real.pi * (11 / (12 * Real.pi)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [su2OneLoopStep_eq]
  field_simp
  ring

/-- D17: the constant `κ` times the half-width `11/(12π)` is `π/2`. -/
theorem kappa_mul_ceiling : 6 * Real.pi ^ 2 / 11 * (11 / (12 * Real.pi)) = Real.pi / 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp
  ring

/-! ## D11. The last cold coupling at a bar -/

section AllGroups

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

/-- The couplings at which the defect of the side `N` is at most the bar `a`. -/
def coldAtBar (a : ℝ) (N : ℕ) : Set ℝ :=
  {β : ℝ | swapDefect4D G L.carrier.wilsonPlaq β N ≤ a}

/-- The last coupling at which the defect of the side `N` is at most the bar `a`. -/
noncomputable def lastColdAt (a : ℝ) (N : ℕ) : ℝ := sSup (coldAtBar G L a N)

lemma isClosed_coldAtBar (a : ℝ) (N : ℕ) : IsClosed (coldAtBar G L a N) :=
  isClosed_le (Aperanton.Ekpyrosis.continuous_swapDefect4D G L.carrier.continuous_wilsonPlaq N)
    continuous_const

lemma zero_mem_coldAtBar {a : ℝ} (ha : 0 ≤ a) (N : ℕ) : (0 : ℝ) ∈ coldAtBar G L a N := by
  change swapDefect4D G L.carrier.wilsonPlaq 0 N ≤ a
  rw [swapDefect4D_beta_zero]
  exact ha

lemma coldAtBar_subset_coldAtOf {a : ℝ} (ha : a ≤ 1 / 80) (N : ℕ) :
    coldAtBar G L a N ⊆ coldAtOf G L N := by
  intro β hβ
  have h : swapDefect4D G L.carrier.wilsonPlaq β N ≤ a := hβ
  change swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 80
  exact le_trans h ha

lemma bddAbove_coldAtBar {a : ℝ} (ha : a ≤ 1 / 80) {N : ℕ} (hN : 0 < N) :
    BddAbove (coldAtBar G L a N) :=
  (bddAbove_coldAtOf G L hN).mono (coldAtBar_subset_coldAtOf G L ha N)

lemma lastColdAt_mem {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 80) {N : ℕ} (hN : 0 < N) :
    lastColdAt G L a N ∈ coldAtBar G L a N :=
  (isClosed_coldAtBar G L a N).csSup_mem ⟨0, zero_mem_coldAtBar G L ha0 N⟩
    (bddAbove_coldAtBar G L ha hN)

lemma le_lastColdAt {a : ℝ} (ha : a ≤ 1 / 80) {N : ℕ} (hN : 0 < N) {β : ℝ}
    (h : swapDefect4D G L.carrier.wilsonPlaq β N ≤ a) : β ≤ lastColdAt G L a N :=
  le_csSup (bddAbove_coldAtBar G L ha hN) h

/-- Above the last coupling of the bar the defect is above the bar. -/
theorem hot_above_lastColdAt {a : ℝ} (ha : a ≤ 1 / 80) {N : ℕ} (hN : 0 < N) {β : ℝ}
    (h : lastColdAt G L a N < β) : a < swapDefect4D G L.carrier.wilsonPlaq β N := by
  by_contra hle
  exact absurd (le_lastColdAt G L ha hN (not_lt.mp hle)) (not_le.mpr h)

/-- **D11.** At the last coupling of the bar `a` the defect is exactly `a`. -/
theorem lastColdAt_bar {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 80) {N : ℕ} (hN : 0 < N) :
    swapDefect4D G L.carrier.wilsonPlaq (lastColdAt G L a N) N = a := by
  refine le_antisymm (lastColdAt_mem G L ha0 ha hN) ?_
  by_contra hlt
  have hlt' : swapDefect4D G L.carrier.wilsonPlaq (lastColdAt G L a N) N < a := not_le.mp hlt
  have hopen : IsOpen {β : ℝ | swapDefect4D G L.carrier.wilsonPlaq β N < a} :=
    isOpen_lt (Aperanton.Ekpyrosis.continuous_swapDefect4D G L.carrier.continuous_wilsonPlaq N)
      continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (lastColdAt G L a N) hlt'
  have hin : lastColdAt G L a N + ε / 2 ∈ Metric.ball (lastColdAt G L a N) ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    have : lastColdAt G L a N + ε / 2 - lastColdAt G L a N = ε / 2 := by ring
    rw [this, abs_of_pos (by positivity)]
    linarith
  have hcold : swapDefect4D G L.carrier.wilsonPlaq (lastColdAt G L a N + ε / 2) N < a :=
    hball hin
  have hhot := hot_above_lastColdAt G L ha hN (β := lastColdAt G L a N + ε / 2) (by linarith)
  linarith

/-- **D11.** The last coupling of a positive bar is positive. -/
theorem lastColdAt_pos {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 80) {N : ℕ} (hN : 0 < N) :
    0 < lastColdAt G L a N := by
  have h0 : swapDefect4D G L.carrier.wilsonPlaq 0 N < a := by
    rw [swapDefect4D_beta_zero]
    exact ha0
  have hopen : IsOpen {β : ℝ | swapDefect4D G L.carrier.wilsonPlaq β N < a} :=
    isOpen_lt (Aperanton.Ekpyrosis.continuous_swapDefect4D G L.carrier.continuous_wilsonPlaq N)
      continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  have hin : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  have hcold : swapDefect4D G L.carrier.wilsonPlaq (ε / 2) N < a := hball hin
  have := le_lastColdAt G L ha hN hcold.le
  linarith

/-- **D11.** The last coupling of a bar `a ≤ 1/80` is at most the last cold coupling. -/
theorem lastColdAt_le_lastColdOf {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 80) {N : ℕ} (hN : 0 < N) :
    lastColdAt G L a N ≤ lastColdOf G L N :=
  csSup_le_csSup (bddAbove_coldAtOf G L hN) ⟨0, zero_mem_coldAtBar G L ha0 N⟩
    (coldAtBar_subset_coldAtOf G L ha N)

/-- **D11.** The last coupling of a bar does not decrease with the bar. -/
theorem lastColdAt_mono_bar {a a' : ℝ} (ha0 : 0 ≤ a) (haa : a ≤ a') (ha' : a' ≤ 1 / 80)
    {N : ℕ} (hN : 0 < N) : lastColdAt G L a N ≤ lastColdAt G L a' N := by
  refine csSup_le_csSup (bddAbove_coldAtBar G L ha' hN) ⟨0, zero_mem_coldAtBar G L ha0 N⟩ ?_
  intro β hβ
  have h : swapDefect4D G L.carrier.wilsonPlaq β N ≤ a := hβ
  change swapDefect4D G L.carrier.wilsonPlaq β N ≤ a'
  exact le_trans h haa

/-- **D11.** At the bar `1/80` it is the last cold coupling of the tree. -/
theorem lastColdAt_eighty (N : ℕ) : lastColdAt G L (1 / 80) N = lastColdOf G L N := rfl

/-! ## D12. The doubling law at two bars -/

/-- **D12.** A defect of at most `a' ≤ 1/80` at the side `N` gives a defect of at most `a` at the
side `2N` whenever `68 a'² ≤ a`. -/
theorem general_double_of_two_bars {a a' : ℝ} (ha' : a' ≤ 1 / 80) (h68 : 68 * a' ^ 2 ≤ a)
    (β : ℝ) (N : ℕ) (h : swapDefect4D G L.carrier.wilsonPlaq β N ≤ a') :
    swapDefect4D G L.carrier.wilsonPlaq β (2 * N) ≤ a := by
  have IC := L.carrier.interfaceICrit_swapDefect4D
  have h0 := IC.hA_nonneg β N
  have hd := IC.hdoub β N (le_trans h ha')
  have hsq : (swapDefect4D G L.carrier.wilsonPlaq β N) ^ 2 ≤ a' ^ 2 := pow_le_pow_left₀ h0 h 2
  linarith

/-! ## D13. The doubling gain from the logarithmic slope -/

/-- **D13, THE GAIN.**  A slope of the defect at most `c · A · log (1/A)`, asked only at the
couplings above the last coupling of the bar `a` where the defect is positive and at most `a'`,
gives `lastColdAt a N + (1/c) log (log (1/a) / log (1/a')) ≤ lastColdAt a (2N)`. -/
theorem lastColdAt_double_of_log_slope {N : ℕ} (hN : 0 < N) {a a' c : ℝ}
    (ha : 0 < a) (haa : a ≤ a') (ha' : a' ≤ 1 / 80) (h68 : 68 * a' ^ 2 ≤ a) (hc : 0 < c)
    (hslope : ∀ β : ℝ, lastColdAt G L a N ≤ β →
      0 < swapDefect4D G L.carrier.wilsonPlaq β N →
      swapDefect4D G L.carrier.wilsonPlaq β N ≤ a' →
      defectSlope L.carrier.wilsonPlaq β N ≤
        c * swapDefect4D G L.carrier.wilsonPlaq β N *
          Real.log (1 / swapDefect4D G L.carrier.wilsonPlaq β N)) :
    lastColdAt G L a N + (1 / c) * Real.log (Real.log (1 / a) / Real.log (1 / a')) ≤
      lastColdAt G L a (2 * N) := by
  have ha80 : a ≤ 1 / 80 := le_trans haa ha'
  have hb := lastColdAt_pos G L ha ha80 hN
  have hder : ∀ x, lastColdAt G L a N ≤ x →
      HasDerivAt (fun b : ℝ ↦ swapDefect4D G L.carrier.wilsonPlaq b N)
        ((fun y : ℝ ↦ defectSlope L.carrier.wilsonPlaq y N) x) x :=
    fun x hx ↦ hasDerivAt_swapDefect4D L.carrier.continuous_wilsonPlaq (lt_of_lt_of_le hb hx) hN
  have h := sSup_sublevel_ge_of_log_slope
    (f := fun b : ℝ ↦ swapDefect4D G L.carrier.wilsonPlaq b N)
    (f' := fun y : ℝ ↦ defectSlope L.carrier.wilsonPlaq y N)
    (g := fun b : ℝ ↦ swapDefect4D G L.carrier.wilsonPlaq b (2 * N))
    ha haa (lt_of_le_of_lt ha' (by norm_num)) hc hder
    (lastColdAt_bar G L ha.le ha80 hN).le hslope
    (fun x _ hx ↦ general_double_of_two_bars G L ha' h68 x N hx)
    (bddAbove_coldAtBar G L ha80 (Nat.mul_pos two_pos hN))
  exact h

/-- **D13 at the second bar `√(a/68)`**: the gain is `(1/c) log (2L/(L + log 68))`,
`L = log (1/a)`, for every bar `a ≤ 17/1600`. -/
theorem lastColdAt_double_of_log_slope_sqrt {N : ℕ} (hN : 0 < N) {a c : ℝ}
    (ha : 0 < a) (ha17 : a ≤ 17 / 1600) (hc : 0 < c)
    (hslope : ∀ β : ℝ, lastColdAt G L a N ≤ β →
      0 < swapDefect4D G L.carrier.wilsonPlaq β N →
      swapDefect4D G L.carrier.wilsonPlaq β N ≤ Real.sqrt (a / 68) →
      defectSlope L.carrier.wilsonPlaq β N ≤
        c * swapDefect4D G L.carrier.wilsonPlaq β N *
          Real.log (1 / swapDefect4D G L.carrier.wilsonPlaq β N)) :
    lastColdAt G L a N +
        (1 / c) * Real.log (2 * Real.log (1 / a) / (Real.log (1 / a) + Real.log 68)) ≤
      lastColdAt G L a (2 * N) := by
  have h68pos : (0 : ℝ) < a / 68 := by positivity
  have hsq : Real.sqrt (a / 68) ^ 2 = a / 68 := Real.sq_sqrt h68pos.le
  have haa : a ≤ Real.sqrt (a / 68) := by
    rw [Real.le_sqrt' ha, le_div_iff₀ (by norm_num : (0 : ℝ) < 68)]
    nlinarith [mul_nonneg ha.le (by linarith : (0 : ℝ) ≤ 1 - 68 * a)]
  have ha' : Real.sqrt (a / 68) ≤ 1 / 80 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 68)]
    norm_num
    linarith
  have h68 : 68 * Real.sqrt (a / 68) ^ 2 ≤ a := by
    rw [hsq]
    linarith
  have h := lastColdAt_double_of_log_slope G L hN ha haa ha' h68 hc hslope
  have hlog : Real.log (1 / Real.sqrt (a / 68)) = (Real.log (1 / a) + Real.log 68) / 2 := by
    have e1 : Real.log (1 / Real.sqrt (a / 68)) = -(Real.log (a / 68) / 2) := by
      rw [one_div, Real.log_inv, Real.log_sqrt h68pos.le]
    have e2 : Real.log (a / 68) = Real.log a - Real.log 68 :=
      Real.log_div ha.ne' (by norm_num)
    have e3 : Real.log (1 / a) = -Real.log a := by
      rw [one_div, Real.log_inv]
    rw [e1, e2, e3]
    ring
  rw [hlog] at h
  have e : Real.log (1 / a) / ((Real.log (1 / a) + Real.log 68) / 2) =
      2 * Real.log (1 / a) / (Real.log (1 / a) + Real.log 68) := by
    rw [div_div_eq_mul_div]
    ring
  rw [e] at h
  exact h

/-- **D13 at the bar `(1/68)^n`, `n ≥ 2`**: the gain is `(1/c) log (2n/(n+1))`. -/
theorem lastColdAt_double_of_log_slope_pow {N : ℕ} (hN : 0 < N) {n : ℕ} (hn : 2 ≤ n) {c : ℝ}
    (hc : 0 < c)
    (hslope : ∀ β : ℝ, lastColdAt G L ((1 / 68 : ℝ) ^ n) N ≤ β →
      0 < swapDefect4D G L.carrier.wilsonPlaq β N →
      swapDefect4D G L.carrier.wilsonPlaq β N ≤ Real.sqrt ((1 / 68 : ℝ) ^ n / 68) →
      defectSlope L.carrier.wilsonPlaq β N ≤
        c * swapDefect4D G L.carrier.wilsonPlaq β N *
          Real.log (1 / swapDefect4D G L.carrier.wilsonPlaq β N)) :
    lastColdAt G L ((1 / 68 : ℝ) ^ n) N + (1 / c) * Real.log (2 * (n : ℝ) / ((n : ℝ) + 1)) ≤
      lastColdAt G L ((1 / 68 : ℝ) ^ n) (2 * N) := by
  have ha : (0 : ℝ) < (1 / 68 : ℝ) ^ n := by positivity
  have h2 : (1 / 68 : ℝ) ^ n ≤ (1 / 68 : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have ha17 : (1 / 68 : ℝ) ^ n ≤ 17 / 1600 := le_trans h2 (by norm_num)
  have h := lastColdAt_double_of_log_slope_sqrt G L hN ha ha17 hc hslope
  rw [log_one_div_pow68, two_bars_pow] at h
  exact h

/-! ## D14. Along the doublings and along the rungs -/

theorem lastColdAt_dyadic_ge {a : ℝ} {M : ℕ} (hM : 0 < M) (g : ℝ)
    (hgain : ∀ k : ℕ, lastColdAt G L a (2 ^ k * M) + g ≤ lastColdAt G L a (2 * (2 ^ k * M)))
    (k : ℕ) : lastColdAt G L a M + (k : ℝ) * g ≤ lastColdAt G L a (2 ^ k * M) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hgain k
    have e : 2 ^ (k + 1) * M = 2 * (2 ^ k * M) := by ring
    rw [e]
    push_cast
    linarith

/-- A linear lower bound of the last cold coupling along the doublings of the base side gives a
linear lower bound along the rungs. -/
theorem lastColdOf_rung_ge_linear_of_dyadic {M : ℕ} (hM : 0 < M) {x₀ g : ℝ} (hg : 0 ≤ g)
    (h : ∀ k : ℕ, x₀ + (k : ℝ) * g ≤ lastColdOf G L (2 ^ k * M)) (m : ℕ) :
    x₀ - 6 * g + (m : ℝ) * (3 * g) ≤ lastColdOf G L (rungN M m) := by
  rcases Nat.lt_or_ge m 2 with hm | hm
  · have h0 : x₀ ≤ lastColdOf G L M := by
      have h00 := h 0
      simpa using h00
    have hmono : lastColdOf G L M ≤ lastColdOf G L (rungN M m) := by
      have hmn := lastColdOf_rung_monotone G L hM (Nat.zero_le m)
      simpa [rungN_zero] using hmn
    have hm1 : m ≤ 1 := by omega
    have hm' : (m : ℝ) ≤ 1 := by exact_mod_cast hm1
    nlinarith [mul_nonneg (sub_nonneg.mpr hm') hg]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h1 := h (3 * j)
    have h2 := lastColdOf_dyadic_le_rung G L hM (k := 3 * j) (m := 2 + j)
      (by rw [add_comm]; exact sixty_four_mul_pow_le j)
    push_cast at h1 ⊢
    linarith

/-- **D14.** With one constant and one pair of bars for the sides `2^k M`, the last cold coupling
of the side `2^k M` is at least `lastColdAt a M + k g`. -/
theorem lastColdOf_dyadic_ge_of_log_slope {M : ℕ} (hM : 0 < M) {a a' c : ℝ}
    (ha : 0 < a) (haa : a ≤ a') (ha' : a' ≤ 1 / 80) (h68 : 68 * a' ^ 2 ≤ a) (hc : 0 < c)
    (hslope : ∀ (k : ℕ) (β : ℝ), lastColdAt G L a (2 ^ k * M) ≤ β →
      0 < swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ a' →
      defectSlope L.carrier.wilsonPlaq β (2 ^ k * M) ≤
        c * swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) *
          Real.log (1 / swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M)))
    (k : ℕ) :
    lastColdAt G L a M +
        (k : ℝ) * ((1 / c) * Real.log (Real.log (1 / a) / Real.log (1 / a'))) ≤
      lastColdOf G L (2 ^ k * M) := by
  have ha80 : a ≤ 1 / 80 := le_trans haa ha'
  have hgain : ∀ j : ℕ, lastColdAt G L a (2 ^ j * M) +
      (1 / c) * Real.log (Real.log (1 / a) / Real.log (1 / a')) ≤
        lastColdAt G L a (2 * (2 ^ j * M)) :=
    fun j ↦ lastColdAt_double_of_log_slope G L (Nat.mul_pos (pow_pos two_pos j) hM)
      ha haa ha' h68 hc (hslope j)
  exact le_trans (lastColdAt_dyadic_ge G L hM _ hgain k)
    (lastColdAt_le_lastColdOf G L ha.le ha80 (Nat.mul_pos (pow_pos two_pos k) hM))

/-- The gain of D13 is positive when the two bars differ. -/
lemma log_slope_gain_pos {a a' c : ℝ} (ha : 0 < a) (haa : a < a') (ha' : a' < 1)
    (hc : 0 < c) : 0 < (1 / c) * Real.log (Real.log (1 / a) / Real.log (1 / a')) := by
  obtain ⟨hL₁, _⟩ := log_bars ha haa.le ha'
  have hlt : Real.log (1 / a') < Real.log (1 / a) :=
    Real.log_lt_log (one_div_pos.mpr (lt_trans ha haa)) (one_div_lt_one_div_of_lt ha haa)
  exact mul_pos (one_div_pos.mpr hc) (Real.log_pos ((one_lt_div hL₁).mpr hlt))

/-- **D14.** The same along the rungs `13^m M`. -/
theorem lastColdOf_rung_ge_of_log_slope {M : ℕ} (hM : 0 < M) {a a' c : ℝ}
    (ha : 0 < a) (haa : a < a') (ha' : a' ≤ 1 / 80) (h68 : 68 * a' ^ 2 ≤ a) (hc : 0 < c)
    (hslope : ∀ (k : ℕ) (β : ℝ), lastColdAt G L a (2 ^ k * M) ≤ β →
      0 < swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ a' →
      defectSlope L.carrier.wilsonPlaq β (2 ^ k * M) ≤
        c * swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) *
          Real.log (1 / swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M)))
    (m : ℕ) :
    lastColdAt G L a M - 6 * ((1 / c) * Real.log (Real.log (1 / a) / Real.log (1 / a'))) +
        (m : ℝ) * (3 * ((1 / c) * Real.log (Real.log (1 / a) / Real.log (1 / a')))) ≤
      lastColdOf G L (rungN M m) :=
  lastColdOf_rung_ge_linear_of_dyadic G L hM
    (log_slope_gain_pos ha haa (lt_of_le_of_lt ha' (by norm_num)) hc).le
    (lastColdOf_dyadic_ge_of_log_slope G L hM ha haa.le ha' h68 hc hslope) m

/-- **D14, THE LOGARITHMIC SLOPE GIVES THE RATE AT EVERY SIMPLE GROUP**: one constant and one
pair of bars for the sides `2^k M` give a term of `ColdWithARate`. -/
theorem general_coldWithARate_of_log_slope {M : ℕ} (hM : 0 < M) {a a' c : ℝ}
    (ha : 0 < a) (haa : a < a') (ha' : a' ≤ 1 / 80) (h68 : 68 * a' ^ 2 ≤ a) (hc : 0 < c)
    (hslope : ∀ (k : ℕ) (β : ℝ), lastColdAt G L a (2 ^ k * M) ≤ β →
      0 < swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ a' →
      defectSlope L.carrier.wilsonPlaq β (2 ^ k * M) ≤
        c * swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) *
          Real.log (1 / swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M))) :
    ∃ r : ColdWithARate (swapDefect4D G L.carrier.wilsonPlaq), r.M = M := by
  have hgpos := log_slope_gain_pos ha haa (lt_of_le_of_lt ha' (by norm_num)) hc
  refine (general_coldWithARate_iff_lastColdOf_linear G L hM).mpr
    ⟨lastColdAt G L a M - 6 * ((1 / c) * Real.log (Real.log (1 / a) / Real.log (1 / a'))),
      3 * ((1 / c) * Real.log (Real.log (1 / a) / Real.log (1 / a'))),
      mul_pos (by norm_num) hgpos, fun m ↦ ?_⟩
  exact lastColdOf_rung_ge_of_log_slope G L hM ha haa ha' h68 hc hslope m

/-! ## D15 (i). The floor of the constant -/

/-- **D15 (i), THE FLOOR.**  A constant that meets the logarithmic slope bound on the window is at
least `log (log (1/a) / log (1/a'))` over the gain the lattice has. -/
theorem log_slope_constant_floor {N : ℕ} (hN : 0 < N) {a a' c : ℝ}
    (ha : 0 < a) (haa : a ≤ a') (ha' : a' ≤ 1 / 80) (h68 : 68 * a' ^ 2 ≤ a) (hc : 0 < c)
    (hslope : ∀ β : ℝ, lastColdAt G L a N ≤ β →
      0 < swapDefect4D G L.carrier.wilsonPlaq β N →
      swapDefect4D G L.carrier.wilsonPlaq β N ≤ a' →
      defectSlope L.carrier.wilsonPlaq β N ≤
        c * swapDefect4D G L.carrier.wilsonPlaq β N *
          Real.log (1 / swapDefect4D G L.carrier.wilsonPlaq β N)) :
    Real.log (Real.log (1 / a) / Real.log (1 / a')) ≤
      c * (lastColdAt G L a (2 * N) - lastColdAt G L a N) := by
  have h := lastColdAt_double_of_log_slope G L hN ha haa ha' h68 hc hslope
  have h2 : (1 / c) * Real.log (Real.log (1 / a) / Real.log (1 / a')) ≤
      lastColdAt G L a (2 * N) - lastColdAt G L a N := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hc.le
  rwa [← mul_assoc, mul_one_div_cancel hc.ne', one_mul] at h3

/-! ## D22. The weld to Theorem W: the logarithmic slope is a rung with a fixed loss -/

/-- **D22, THE FIXED LOSS `F(a) = a^θ`, `θ = e^{-c δ}`.**  From the logarithmic slope bound on the
cold boxes of the side `N` above the coupling `β > 0`: a defect of at most `a₀` at `β` is at most
`a₀^(e^{-c δ})` at `β + δ`, as long as that power is under the bar `1/80`. -/
theorem general_power_of_log_slope {N : ℕ} (hN : 0 < N) {β δ c a₀ : ℝ} (hβ : 0 < β)
    (hc : 0 < c) (ha₀ : 0 < a₀) (ha₀' : a₀ ≤ 1 / 80) (hδ0 : 0 ≤ δ)
    (hδ : δ < (1 / c) * Real.log (Real.log (1 / a₀) / Real.log (1 / (1 / 80))))
    (hslope : ∀ x : ℝ, β ≤ x → 0 < swapDefect4D G L.carrier.wilsonPlaq x N →
      swapDefect4D G L.carrier.wilsonPlaq x N ≤ 1 / 80 →
      defectSlope L.carrier.wilsonPlaq x N ≤
        c * swapDefect4D G L.carrier.wilsonPlaq x N *
          Real.log (1 / swapDefect4D G L.carrier.wilsonPlaq x N))
    (h : swapDefect4D G L.carrier.wilsonPlaq β N ≤ a₀) :
    swapDefect4D G L.carrier.wilsonPlaq (β + δ) N ≤ a₀ ^ Real.exp (-(c * δ)) := by
  have hder : ∀ x, β ≤ x →
      HasDerivAt (fun b : ℝ ↦ swapDefect4D G L.carrier.wilsonPlaq b N)
        ((fun y : ℝ ↦ defectSlope L.carrier.wilsonPlaq y N) x) x :=
    fun x hx ↦ hasDerivAt_swapDefect4D L.carrier.continuous_wilsonPlaq (lt_of_lt_of_le hβ hx) hN
  have hp := loglog_power_of_ge (f := fun b : ℝ ↦ swapDefect4D G L.carrier.wilsonPlaq b N)
    (f' := fun y : ℝ ↦ defectSlope L.carrier.wilsonPlaq y N) ha₀ ha₀' (by norm_num) hc hder h
    hslope hδ0 hδ
  rw [exp_neg_log_mul_eq_rpow ha₀] at hp
  exact hp

/-- **D22, THE RUNG.**  Under the same hypotheses the side `N` is cold at `β + δ`. -/
theorem general_rung_of_log_slope {N : ℕ} (hN : 0 < N) {β δ c a₀ : ℝ} (hβ : 0 < β)
    (hc : 0 < c) (ha₀ : 0 < a₀) (ha₀' : a₀ ≤ 1 / 80) (hδ0 : 0 ≤ δ)
    (hδ : δ < (1 / c) * Real.log (Real.log (1 / a₀) / Real.log (1 / (1 / 80))))
    (hslope : ∀ x : ℝ, β ≤ x → 0 < swapDefect4D G L.carrier.wilsonPlaq x N →
      swapDefect4D G L.carrier.wilsonPlaq x N ≤ 1 / 80 →
      defectSlope L.carrier.wilsonPlaq x N ≤
        c * swapDefect4D G L.carrier.wilsonPlaq x N *
          Real.log (1 / swapDefect4D G L.carrier.wilsonPlaq x N))
    (h : swapDefect4D G L.carrier.wilsonPlaq β N ≤ a₀) :
    swapDefect4D G L.carrier.wilsonPlaq (β + δ) N ≤ 1 / 80 := by
  have hder : ∀ x, β ≤ x →
      HasDerivAt (fun b : ℝ ↦ swapDefect4D G L.carrier.wilsonPlaq b N)
        ((fun y : ℝ ↦ defectSlope L.carrier.wilsonPlaq y N) x) x :=
    fun x hx ↦ hasDerivAt_swapDefect4D L.carrier.continuous_wilsonPlaq (lt_of_lt_of_le hβ hx) hN
  exact loglog_stretch_open_of_ge (f := fun b : ℝ ↦ swapDefect4D G L.carrier.wilsonPlaq b N)
    (f' := fun y : ℝ ↦ defectSlope L.carrier.wilsonPlaq y N) ha₀ ha₀' (by norm_num) hc hder h
    hslope (β + δ) ⟨le_add_of_nonneg_right hδ0, by linarith⟩

/-- The bar `a_k` of Theorem W is positive. -/
lemma aW_pos (k : ℕ) : 0 < W9Walk.aW k := by
  rw [W9Walk.aW_closed]
  positivity

/-- **D22, THE WALK.**  One constant `c` of the logarithmic slope for every side on the cold boxes
above an anchor `β₀ > 0` at which the side `L_star` is cold, and a step
`δ < (1/c) log (log (1/a_k) / log 80)`: for every `J` the side `(2^k)^J L_star` is cold at
`β₀ + J δ`.  It is Theorem W with the side factor one and no floor, its rung supplied by D22. -/
theorem general_walk_of_log_slope (k : ℕ) {β₀ δ c : ℝ} (hβ₀ : 0 < β₀) (hc : 0 < c)
    (hδ0 : 0 ≤ δ)
    (hδ : δ < (1 / c) * Real.log (Real.log (1 / W9Walk.aW k) / Real.log (1 / (1 / 80))))
    {L_star : ℕ} (hL : 0 < L_star) (J : ℕ)
    (hanchor : swapDefect4D G L.carrier.wilsonPlaq β₀ L_star ≤ 1 / 80)
    (hslope : ∀ (N : ℕ) (x : ℝ), 0 < N → β₀ ≤ x →
      0 < swapDefect4D G L.carrier.wilsonPlaq x N →
      swapDefect4D G L.carrier.wilsonPlaq x N ≤ 1 / 80 →
      defectSlope L.carrier.wilsonPlaq x N ≤
        c * swapDefect4D G L.carrier.wilsonPlaq x N *
          Real.log (1 / swapDefect4D G L.carrier.wilsonPlaq x N)) :
    ∃ I : InterfaceIBase (swapDefect4D G L.carrier.wilsonPlaq) (β₀ + (J : ℝ) * δ),
      I.L_ss = (2 ^ k) ^ J * L_star := by
  have hzero : ∀ x : ℝ, swapDefect4D G L.carrier.wilsonPlaq x 0 = 0 := fun x ↦ by
    simp [swapDefect4D]
  have hrung : ∀ j < J, ∀ N : ℕ, (fun _ : ℕ ↦ 0) j ≤ N →
      swapDefect4D G L.carrier.wilsonPlaq ((fun i : ℕ ↦ β₀ + (i : ℝ) * δ) j) N ≤ W9Walk.aW k →
      swapDefect4D G L.carrier.wilsonPlaq ((fun i : ℕ ↦ β₀ + (i : ℝ) * δ) (j + 1))
        ((fun _ : ℕ ↦ 1) j * N) ≤ 1 / 80 := by
    intro j _ N _ hA
    have hA' : swapDefect4D G L.carrier.wilsonPlaq (β₀ + (j : ℝ) * δ) N ≤ W9Walk.aW k := hA
    show swapDefect4D G L.carrier.wilsonPlaq (β₀ + ((j + 1 : ℕ) : ℝ) * δ) (1 * N) ≤ 1 / 80
    have e2 : β₀ + ((j + 1 : ℕ) : ℝ) * δ = β₀ + (j : ℝ) * δ + δ := by
      push_cast
      ring
    rw [one_mul, e2]
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · rw [hN0, hzero]
      norm_num
    · have hj0 : 0 ≤ (j : ℝ) * δ := mul_nonneg (Nat.cast_nonneg j) hδ0
      have hβj : 0 < β₀ + (j : ℝ) * δ := by linarith
      exact general_rung_of_log_slope G L hNpos hβj hc (aW_pos k) (W9Walk.aW_le_bar k) hδ0 hδ
        (fun x hx ↦ hslope N x hNpos (by linarith)) hA'
  obtain ⟨I, hI⟩ := W9Walk.interfaceIBase_swapDefect4D_of_fixed_loss_walk G L.carrier
    (fun i : ℕ ↦ β₀ + (i : ℝ) * δ) k (fun _ ↦ 1) (fun _ ↦ 0) L_star J hL
    (fun _ _ ↦ Nat.one_pos) (by simpa using hanchor) (fun _ _ ↦ Nat.zero_le _) hrung
  refine ⟨I, ?_⟩
  rw [hI, W9Walk.sideW_const, mul_one]

end AllGroups

/-! ## D15 (ii) at `SU(2)`: the share of the one-loop pace -/

/-- **THE COLD LINE OF THE BAR `(1/68)^n` KEEPS THE SHARE `log₂ (2n/(n+1)) / x` OF THE ONE-LOOP
PACE** at Wilson's `SU(2)` theory, from the logarithmic slope bound with the constant `x κ`,
`κ = 6π²/11`. -/
theorem su2_lastColdAt_double_at_kappa {N : ℕ} (hN : 0 < N) {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : 0 < x)
    (hslope : ∀ β : ℝ,
      lastColdAt SU2Group su2IsCompactConnectedSimpleLieGroup ((1 / 68 : ℝ) ^ n) N ≤ β →
      0 < swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N →
      swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N ≤
        Real.sqrt ((1 / 68 : ℝ) ^ n / 68) →
      defectSlope su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N ≤
        x * (6 * Real.pi ^ 2 / 11) *
          swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N *
          Real.log
            (1 / swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N)) :
    lastColdAt SU2Group su2IsCompactConnectedSimpleLieGroup ((1 / 68 : ℝ) ^ n) N +
        su2OneLoopStep * (Real.log (2 * (n : ℝ) / ((n : ℝ) + 1)) / Real.log 2) / x ≤
      lastColdAt SU2Group su2IsCompactConnectedSimpleLieGroup ((1 / 68 : ℝ) ^ n) (2 * N) := by
  have hc : (0 : ℝ) < x * (6 * Real.pi ^ 2 / 11) := mul_pos hx (by positivity)
  have h := lastColdAt_double_of_log_slope_pow SU2Group su2IsCompactConnectedSimpleLieGroup
    hN hn hc hslope
  rwa [gain_at_bar_eq_share hx.ne' n] at h

end Aperanton.Klitys

#print axioms Aperanton.Klitys.loglog_stretch_strict
#print axioms Aperanton.Klitys.loglog_power_of_ge
#print axioms Aperanton.Klitys.loglog_stretch_open_of_ge
#print axioms Aperanton.Klitys.exp_neg_log_mul_eq_rpow
#print axioms Aperanton.Klitys.sSup_sublevel_ge_of_log_slope
#print axioms Aperanton.Klitys.oneScale_hasDerivAt
#print axioms Aperanton.Klitys.oneScale_double_shift
#print axioms Aperanton.Klitys.oneScale_double_sq
#print axioms Aperanton.Klitys.oneScale_slope_eq_factor_mul
#print axioms Aperanton.Klitys.forty_three_lt_factor
#print axioms Aperanton.Klitys.gain_antitone
#print axioms Aperanton.Klitys.log_two_bars_lt_log_two
#print axioms Aperanton.Klitys.tendsto_log_two_bars
#print axioms Aperanton.Klitys.kappa_eq
#print axioms Aperanton.Klitys.log_two_div_kappa
#print axioms Aperanton.Klitys.gain_at_bar_eq_share
#print axioms Aperanton.Klitys.su2OneLoopStep_eq_strip
#print axioms Aperanton.Klitys.kappa_mul_ceiling
#print axioms Aperanton.Klitys.lastColdAt_bar
#print axioms Aperanton.Klitys.lastColdAt_pos
#print axioms Aperanton.Klitys.lastColdAt_le_lastColdOf
#print axioms Aperanton.Klitys.lastColdAt_mono_bar
#print axioms Aperanton.Klitys.lastColdAt_eighty
#print axioms Aperanton.Klitys.general_double_of_two_bars
#print axioms Aperanton.Klitys.lastColdAt_double_of_log_slope
#print axioms Aperanton.Klitys.lastColdAt_double_of_log_slope_sqrt
#print axioms Aperanton.Klitys.lastColdAt_double_of_log_slope_pow
#print axioms Aperanton.Klitys.lastColdOf_dyadic_ge_of_log_slope
#print axioms Aperanton.Klitys.lastColdOf_rung_ge_of_log_slope
#print axioms Aperanton.Klitys.general_coldWithARate_of_log_slope
#print axioms Aperanton.Klitys.log_slope_constant_floor
#print axioms Aperanton.Klitys.su2_lastColdAt_double_at_kappa
#print axioms Aperanton.Klitys.general_power_of_log_slope
#print axioms Aperanton.Klitys.general_rung_of_log_slope
#print axioms Aperanton.Klitys.general_walk_of_log_slope
