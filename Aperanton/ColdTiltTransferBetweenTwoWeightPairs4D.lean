/-
  Aperanton/ColdTiltTransferBetweenTwoWeightPairs4D.lean -- THE TRANSFER AT THE COLD TILTS
  BETWEEN ANY TWO PAIRS OF WEIGHTS ON ONE SIDE, AND THE GAIN FROM TWO BLOCKED THEORIES
  (CT1 TO CT8).

  The page: DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md,
  section 9DV (staked before this module, commit 814881a4a1).  2026-12-05.

  (UNB) IS NOT PROVED.  (A) IS NOT PROVED.  Nothing here proves either.

  Root 802 takes the tilt between Wilson's weight and its one stapled blocking.  Here the tilt
  is between any two pairs of positive continuous weights on the half and the full box of one
  side: the geometric interpolation `P^(1-t) Q^t`.  The slope of its defect is asked to be at
  most `ε` only at the tilts where the tilted pair is under a bar.

    CT1 `le_add_of_slope_le_under_bar`.
    CT2 `expZ`, `expMean`, `integral_pos_linkHaar`, `expZ_pos`, `hasDerivAt_log_expZ_tilt`.
    CT3 `logPairDefect`, `tiltPairDefect`, `tiltPairSlope`, `hasDerivAt_tiltPairDefect`,
        `tiltPairDefect_zero`, `tiltPairDefect_one`.
    CT4 `logPairDefect_le_of_tiltSlope_at_cold`.
    CT5 `expZ_log`, `pairDefect_eq_logPairDefect`, `PairTiltBoundAtCold`,
        `pairDefect_le_of_pairTiltBoundAtCold`.
    CT6 `PosTheory`, `posTheory_wilsonTheory`, `blockPair_pos`, `posTheory_blockTheory`,
        `posTheory_blockAlong`.
    CT7 `coldGain_of_blocked_pair_tilt_steps`.
    CT8 `unboundedCold_of_blocked_pair_tilt_steps_above_strong_window`.

  WHAT THIS IS NOT.  `PairTiltBoundAtCold` is proved for no two blocked theories at any
  coupling above the strong-coupling window.  CT4 to CT8 are welds.  Every row holds for every
  compact group with a carrier.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.GradedBridgeReduction4D
import Aperanton.LevelsHalveAboveAColdCouplingAndOneSideWindow4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UnboundedCold Aperanton.GradedBridgeReduction4D
open Aperanton.ColdGainOneTargetWeakCoupling4D Aperanton.ColdGainWindowFormAndForwardStepJoin4D
open Aperanton.LevelsHalveAboveAColdCouplingAndOneSideWindow4D

noncomputable section

/-- `2 * L` is not zero when `L` is not. -/
local instance instNeZeroTwoMul (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

/-- `2 ^ k * L` is not zero when `L` is not. -/
local instance instNeZeroTwoPowMul (k L : ℕ) [NeZero L] : NeZero (2 ^ k * L) :=
  ⟨Nat.mul_ne_zero (pow_ne_zero k two_ne_zero) (NeZero.ne L)⟩

/-! ## Part 0. CT1: the first-crossing lemma -/

/-- **CT1 (`le_add_of_slope_le_under_bar`).** A function with a derivative at every point, a
    loss `ε ≥ 0` with `f 0 + ε` below a bar, and `f' t ≤ ε` at the points of `[0, 1)` where
    `f t` is at most the bar: then `f 1 ≤ f 0 + ε`. The function cannot cross a line of slope
    `ε + η` from below while it is under the bar. -/
theorem le_add_of_slope_le_under_bar {f f' : ℝ → ℝ} {ε bar : ℝ}
    (hf : ∀ t : ℝ, HasDerivAt f (f' t) t) (hε : 0 ≤ ε) (hgap : f 0 + ε < bar)
    (hbnd : ∀ t ∈ Set.Ico (0 : ℝ) 1, f t ≤ bar → f' t ≤ ε) : f 1 ≤ f 0 + ε := by
  have hgap' : 0 < bar - (f 0 + ε) := by linarith
  have hη : ∀ η : ℝ, 0 < η → η ≤ bar - (f 0 + ε) → f 1 ≤ f 0 + (ε + η) := by
    intro η hη0 hηle
    have hfc : ContinuousOn f (Set.Icc 0 1) := fun t _ ↦
      (hf t).continuousAt.continuousWithinAt
    have hf'' : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Set.Ici x) x :=
      fun x _ ↦ (hf x).hasDerivWithinAt
    have ha : f 0 ≤ f 0 + (ε + η) * 0 := by rw [mul_zero, add_zero]
    have hB : ContinuousOn (fun t : ℝ ↦ f 0 + (ε + η) * t) (Set.Icc 0 1) :=
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
    have hB' : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt
        (fun t : ℝ ↦ f 0 + (ε + η) * t) (ε + η) (Set.Ici x) x := by
      intro x _
      have h := ((hasDerivAt_id' x).const_mul (ε + η)).const_add (f 0)
      rw [mul_one] at h
      exact h.hasDerivWithinAt
    have hbound : ∀ x ∈ Set.Ico (0 : ℝ) 1, f x = f 0 + (ε + η) * x → f' x < ε + η := by
      intro x hx heq
      have hx1 : (ε + η) * x ≤ ε + η := mul_le_of_le_one_right (by linarith) hx.2.le
      have hle : f x ≤ bar := by
        rw [heq]
        linarith
      exact lt_of_le_of_lt (hbnd x hx hle) (by linarith)
    have key := image_le_of_deriv_right_lt_deriv_boundary'
      (f := f) (f' := f') (a := 0) (b := 1) hfc hf''
      (B := fun t : ℝ ↦ f 0 + (ε + η) * t) (B' := fun _ ↦ ε + η) ha hB hB' hbound
    have h1 : f 1 ≤ f 0 + (ε + η) * 1 := key (Set.right_mem_Icc.mpr zero_le_one)
    rwa [mul_one] at h1
  refine le_of_forall_pos_le_add fun η hη0 ↦ ?_
  have h1 := hη (min η (bar - (f 0 + ε))) (lt_min hη0 hgap') (min_le_right _ _)
  have h2 := min_le_left η (bar - (f 0 + ε))
  linarith

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Part 1. CT2: one box -/

/-- The partition function of the log-weight `S` on the configurations of one box. -/
def expZ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (S : (Link4D N → G) → ℝ) : ℝ :=
  ∫ V : Link4D N → G, Real.exp (S V) ∂(linkHaar4D G N)

/-- The mean of `F` under the weight `exp S`. -/
def expMean {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (S F : (Link4D N → G) → ℝ) : ℝ :=
  (∫ V : Link4D N → G, Real.exp (S V) * F V ∂(linkHaar4D G N)) / expZ G S

/-- The integral of a positive continuous function over the configurations of a box is
    positive. -/
theorem integral_pos_linkHaar {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {f : (Link4D N → G) → ℝ} (hf : Continuous f) (hpos : ∀ U, 0 < f U) :
    0 < ∫ U : Link4D N → G, f U ∂(linkHaar4D G N) := by
  obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
  have hle : ∀ U : Link4D N → G, f u₀ ≤ f U := fun U ↦ hu₀ (Set.mem_univ U)
  have hint : Integrable f (linkHaar4D G N) := integrable_continuous_linkHaar4D G hf
  have hint_le := integral_mono (integrable_const _) hint hle
  simp only [integral_const, probReal_univ, one_smul] at hint_le
  exact lt_of_lt_of_le (hpos u₀) hint_le

theorem expZ_pos {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {S : (Link4D N → G) → ℝ}
    (hS : Continuous S) : 0 < expZ G S :=
  integral_pos_linkHaar G (Real.continuous_exp.comp hS) fun _ ↦ Real.exp_pos _

/-- **CT2 (`hasDerivAt_log_expZ_tilt`).** For continuous `S` and `R`, the logarithm of the
    partition function of `S + t R` has the mean of `R` under `exp (S + t R)` as its derivative
    in `t`. -/
theorem hasDerivAt_log_expZ_tilt {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {S R : (Link4D N → G) → ℝ} (hS : Continuous S) (hR : Continuous R) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (expZ G (fun V ↦ S V + t * R V)))
      (expMean G (fun V ↦ S V + t₀ * R V) R) t₀ := by
  have hcu : IsCompact (Set.univ : Set (Link4D N → G)) := isCompact_univ
  obtain ⟨BS, hBS⟩ := hcu.exists_bound_of_continuousOn hS.continuousOn
  obtain ⟨BR, hBR⟩ := hcu.exists_bound_of_continuousOn hR.continuousOn
  set M_exp : ℝ := |BS| + (|t₀| + 1) * BR
  have hcont : ∀ t : ℝ, Continuous fun V : Link4D N → G ↦ Real.exp (S V + t * R V) :=
    fun t ↦ Real.continuous_exp.comp (hS.add (continuous_const.mul hR))
  have h_bound : ∀ᵐ V ∂(linkHaar4D G N), ∀ t ∈ Metric.ball t₀ 1,
      ‖Real.exp (S V + t * R V) * R V‖ ≤ Real.exp M_exp * BR := by
    refine Filter.Eventually.of_forall fun V t ht ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have ht1 : |t| ≤ |t₀| + 1 := by linarith [abs_sub_abs_le_abs_sub t t₀]
    have hSV : |S V| ≤ |BS| := by
      have h1 : |S V| ≤ BS := by simpa [Real.norm_eq_abs] using hBS V (Set.mem_univ V)
      exact h1.trans (le_abs_self BS)
    have hRV : |R V| ≤ BR := by simpa [Real.norm_eq_abs] using hBR V (Set.mem_univ V)
    have hexp : Real.exp (S V + t * R V) ≤ Real.exp M_exp := by
      apply Real.exp_le_exp.mpr
      have h1 : S V ≤ |BS| := (le_abs_self _).trans hSV
      have h2 : t * R V ≤ (|t₀| + 1) * BR :=
        (le_abs_self _).trans (by
          rw [abs_mul]
          exact mul_le_mul ht1 hRV (abs_nonneg _) (by positivity))
      dsimp only [M_exp]
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hexp hRV (abs_nonneg _) (Real.exp_pos _).le
  have h_diff : ∀ᵐ V ∂(linkHaar4D G N), ∀ t ∈ Metric.ball t₀ 1,
      HasDerivAt (fun τ : ℝ ↦ Real.exp (S V + τ * R V))
        (Real.exp (S V + t * R V) * R V) t := by
    refine Filter.Eventually.of_forall fun V t _ ↦ ?_
    have hlin : HasDerivAt (fun τ : ℝ ↦ S V + τ * R V) (R V) t := by
      have hm : HasDerivAt (fun τ : ℝ ↦ τ * R V) (1 * R V) t :=
        (hasDerivAt_id t).mul_const (R V)
      have ha : HasDerivAt (fun τ : ℝ ↦ S V + τ * R V) (0 + 1 * R V) t :=
        (hasDerivAt_const t (S V)).add hm
      simpa only [zero_add, one_mul] using ha
    exact hlin.exp
  have hZ_deriv : HasDerivAt (fun t : ℝ ↦ expZ G (fun V ↦ S V + t * R V))
      (∫ V : Link4D N → G, Real.exp (S V + t₀ * R V) * R V ∂(linkHaar4D G N)) t₀ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := linkHaar4D G N)
      (F := fun (t : ℝ) (V : Link4D N → G) ↦ Real.exp (S V + t * R V))
      (F' := fun (t : ℝ) (V : Link4D N → G) ↦ Real.exp (S V + t * R V) * R V)
      (x₀ := t₀) (bound := fun _ ↦ Real.exp M_exp * BR)
      (Metric.ball_mem_nhds t₀ one_pos)
      (Filter.Eventually.of_forall fun t ↦ (hcont t).aestronglyMeasurable)
      (integrable_continuous_linkHaar4D G (hcont t₀))
      ((hcont t₀).mul hR).aestronglyMeasurable
      h_bound (integrable_const _) h_diff).2
  have hpos : 0 < expZ G (fun V ↦ S V + t₀ * R V) :=
    expZ_pos G (hS.add (continuous_const.mul hR))
  exact hZ_deriv.log hpos.ne'

/-! ## Part 2. CT3, CT4: a pair of log-weights on one side -/

/-- The defect of a pair of log-weights on the half and the full box of the side `L`. -/
def logPairDefect {L : ℕ} [NeZero L] (Sh : (Link4D (boxHalf4D L) → G) → ℝ)
    (Sf : (Link4D (boxFull4D L) → G) → ℝ) : ℝ :=
  2 * Real.log (expZ G Sh) - Real.log (expZ G Sf)

/-- The defect of the pair tilted along the direction `(Rh, Rf)`. -/
def tiltPairDefect {L : ℕ} [NeZero L] (Sh Rh : (Link4D (boxHalf4D L) → G) → ℝ)
    (Sf Rf : (Link4D (boxFull4D L) → G) → ℝ) (t : ℝ) : ℝ :=
  logPairDefect G (fun V ↦ Sh V + t * Rh V) (fun V ↦ Sf V + t * Rf V)

/-- The slope of the tilted defect: twice the tilted mean of `Rh` minus the tilted mean of
    `Rf`. -/
def tiltPairSlope {L : ℕ} [NeZero L] (Sh Rh : (Link4D (boxHalf4D L) → G) → ℝ)
    (Sf Rf : (Link4D (boxFull4D L) → G) → ℝ) (t : ℝ) : ℝ :=
  2 * expMean G (fun V ↦ Sh V + t * Rh V) Rh - expMean G (fun V ↦ Sf V + t * Rf V) Rf

theorem hasDerivAt_tiltPairDefect {L : ℕ} [NeZero L]
    {Sh Rh : (Link4D (boxHalf4D L) → G) → ℝ} {Sf Rf : (Link4D (boxFull4D L) → G) → ℝ}
    (hSh : Continuous Sh) (hRh : Continuous Rh) (hSf : Continuous Sf) (hRf : Continuous Rf)
    (t : ℝ) :
    HasDerivAt (tiltPairDefect G Sh Rh Sf Rf) (tiltPairSlope G Sh Rh Sf Rf t) t := by
  have h2 : HasDerivAt (fun y : ℝ ↦ 2 * Real.log (expZ G (fun V ↦ Sh V + y * Rh V)) -
      Real.log (expZ G (fun V ↦ Sf V + y * Rf V)))
      (2 * expMean G (fun V ↦ Sh V + t * Rh V) Rh -
        expMean G (fun V ↦ Sf V + t * Rf V) Rf) t :=
    ((hasDerivAt_log_expZ_tilt G hSh hRh t).const_mul 2).sub
      (hasDerivAt_log_expZ_tilt G hSf hRf t)
  exact h2

theorem tiltPairDefect_zero {L : ℕ} [NeZero L] (Sh Rh : (Link4D (boxHalf4D L) → G) → ℝ)
    (Sf Rf : (Link4D (boxFull4D L) → G) → ℝ) :
    tiltPairDefect G Sh Rh Sf Rf 0 = logPairDefect G Sh Sf := by
  simp only [tiltPairDefect, zero_mul, add_zero]

theorem tiltPairDefect_one {L : ℕ} [NeZero L] (Sh Rh : (Link4D (boxHalf4D L) → G) → ℝ)
    (Sf Rf : (Link4D (boxFull4D L) → G) → ℝ) :
    tiltPairDefect G Sh Rh Sf Rf 1 =
      logPairDefect G (fun V ↦ Sh V + Rh V) (fun V ↦ Sf V + Rf V) := by
  simp only [tiltPairDefect, one_mul]

/-- **CT4 (`logPairDefect_le_of_tiltSlope_at_cold`).** The transfer for log-weights: with
    `0 ≤ ε` and the defect of the pair plus `ε` below the bar, the bound of the slope at the
    tilts under the bar gives the defect of the pair moved by the whole direction. -/
theorem logPairDefect_le_of_tiltSlope_at_cold {L : ℕ} [NeZero L]
    {Sh Rh : (Link4D (boxHalf4D L) → G) → ℝ} {Sf Rf : (Link4D (boxFull4D L) → G) → ℝ}
    (hSh : Continuous Sh) (hRh : Continuous Rh) (hSf : Continuous Sf) (hRf : Continuous Rf)
    {ε bar : ℝ} (hε : 0 ≤ ε) (hgap : logPairDefect G Sh Sf + ε < bar)
    (hbnd : ∀ t ∈ Set.Ico (0 : ℝ) 1, tiltPairDefect G Sh Rh Sf Rf t ≤ bar →
      tiltPairSlope G Sh Rh Sf Rf t ≤ ε) :
    logPairDefect G (fun V ↦ Sh V + Rh V) (fun V ↦ Sf V + Rf V) ≤
      logPairDefect G Sh Sf + ε := by
  have h := le_add_of_slope_le_under_bar (f := tiltPairDefect G Sh Rh Sf Rf)
    (f' := tiltPairSlope G Sh Rh Sf Rf)
    (fun t ↦ hasDerivAt_tiltPairDefect G hSh hRh hSf hRf t) hε
    (by rw [tiltPairDefect_zero]; exact hgap) hbnd
  rwa [tiltPairDefect_one, tiltPairDefect_zero] at h

/-! ## Part 3. CT5: two pairs of positive weights -/

theorem expZ_log {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {w : (Link4D N → G) → ℝ}
    (hw : ∀ V, 0 < w V) :
    expZ G (fun V ↦ Real.log (w V)) = ∫ V : Link4D N → G, w V ∂(linkHaar4D G N) := by
  unfold expZ
  exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ Real.exp_log (hw V))

/-- The defect of a pair of positive weights is the defect of its pair of logarithms. -/
theorem pairDefect_eq_logPairDefect {L : ℕ} [NeZero L] (P : BoxPair G L)
    (hh : ∀ U, 0 < P.half U) (hf : ∀ V, 0 < P.full V) :
    pairDefect G P =
      logPairDefect G (fun U ↦ Real.log (P.half U)) (fun V ↦ Real.log (P.full V)) := by
  unfold pairDefect logPairDefect
  rw [expZ_log G hh, expZ_log G hf]

/-- **CT5 (`PairTiltBoundAtCold`).** For two pairs of weights on one side: along the geometric
    interpolation `P^(1-t) Q^t`, the slope of the defect is at most `ε` at the tilts of `[0, 1)`
    where the tilted defect is at most `bar`. -/
def PairTiltBoundAtCold {L : ℕ} [NeZero L] (P Q : BoxPair G L) (ε bar : ℝ) : Prop :=
  ∀ t ∈ Set.Ico (0 : ℝ) 1,
    tiltPairDefect G (fun U ↦ Real.log (P.half U))
        (fun U ↦ Real.log (Q.half U) - Real.log (P.half U))
        (fun V ↦ Real.log (P.full V))
        (fun V ↦ Real.log (Q.full V) - Real.log (P.full V)) t ≤ bar →
      tiltPairSlope G (fun U ↦ Real.log (P.half U))
        (fun U ↦ Real.log (Q.half U) - Real.log (P.half U))
        (fun V ↦ Real.log (P.full V))
        (fun V ↦ Real.log (Q.full V) - Real.log (P.full V)) t ≤ ε

/-- **CT5 (`pairDefect_le_of_pairTiltBoundAtCold`).** The transfer between two pairs of
    positive continuous weights on one side, from the bound at the cold tilts alone. -/
theorem pairDefect_le_of_pairTiltBoundAtCold {L : ℕ} [NeZero L] (P Q : BoxPair G L)
    (hPh : ∀ U, 0 < P.half U) (hPf : ∀ V, 0 < P.full V)
    (hQh : ∀ U, 0 < Q.half U) (hQf : ∀ V, 0 < Q.full V)
    {ε bar : ℝ} (hε : 0 ≤ ε) (hgap : pairDefect G P + ε < bar)
    (hbnd : PairTiltBoundAtCold G P Q ε bar) :
    pairDefect G Q ≤ pairDefect G P + ε := by
  have hcPh : Continuous fun U ↦ Real.log (P.half U) :=
    P.half_cont.log fun U ↦ (hPh U).ne'
  have hcPf : Continuous fun V ↦ Real.log (P.full V) :=
    P.full_cont.log fun V ↦ (hPf V).ne'
  have hcQh : Continuous fun U ↦ Real.log (Q.half U) :=
    Q.half_cont.log fun U ↦ (hQh U).ne'
  have hcQf : Continuous fun V ↦ Real.log (Q.full V) :=
    Q.full_cont.log fun V ↦ (hQf V).ne'
  have hgap' : logPairDefect G (fun U ↦ Real.log (P.half U))
      (fun V ↦ Real.log (P.full V)) + ε < bar := by
    rw [← pairDefect_eq_logPairDefect G P hPh hPf]
    exact hgap
  have key : logPairDefect G
      (fun U ↦ Real.log (P.half U) + (Real.log (Q.half U) - Real.log (P.half U)))
      (fun V ↦ Real.log (P.full V) + (Real.log (Q.full V) - Real.log (P.full V))) ≤
      logPairDefect G (fun U ↦ Real.log (P.half U)) (fun V ↦ Real.log (P.full V)) + ε :=
    logPairDefect_le_of_tiltSlope_at_cold G hcPh (hcQh.sub hcPh) hcPf (hcQf.sub hcPf) hε
      hgap' hbnd
  have eh : (fun U ↦ Real.log (P.half U) + (Real.log (Q.half U) - Real.log (P.half U))) =
      fun U ↦ Real.log (Q.half U) := funext fun U ↦ by ring
  have ef : (fun V ↦ Real.log (P.full V) + (Real.log (Q.full V) - Real.log (P.full V))) =
      fun V ↦ Real.log (Q.full V) := funext fun V ↦ by ring
  rw [eh, ef, ← pairDefect_eq_logPairDefect G Q hQh hQf,
    ← pairDefect_eq_logPairDefect G P hPh hPf] at key
  exact key

/-! ## Part 4. CT6: positivity of Wilson's theory and of its blockings -/

/-- A theory whose two weights are positive at every side. -/
def PosTheory (T : SideTheory G) : Prop :=
  ∀ (L : ℕ) [NeZero L], (∀ U, 0 < (T L).half U) ∧ (∀ V, 0 < (T L).full V)

theorem posTheory_wilsonTheory {s : G → ℝ} (hs : Continuous s) (β : ℝ) :
    PosTheory G (wilsonTheory G hs β) :=
  fun _ _ ↦ ⟨fun U ↦ (Real.exp_pos _ : 0 < wilsonBoltzmann4D s β U),
    fun V ↦ (Real.exp_pos _ : 0 < wilsonBoltzmann4D s β V)⟩

/-- The stapled blocking of a pair of positive weights is a pair of positive weights. -/
theorem blockPair_pos {s : G → ℝ} (hs : Continuous s) (a : ℝ) {L : ℕ} [NeZero L]
    {P : BoxPair G (2 * L)} (hh : ∀ U, 0 < P.half U) (hf : ∀ V, 0 < P.full V) :
    (∀ U, 0 < (blockPair G hs a P).half U) ∧ (∀ V, 0 < (blockPair G hs a P).full V) := by
  refine ⟨fun U ↦ ?_, fun V ↦ ?_⟩
  · exact integral_pos_linkHaar G
      ((continuous_stapledBlockKer_left G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L)
        hs a U).mul P.half_cont)
      fun U' ↦ mul_pos (stapledBlockKer_pos G hs a U' U) (hh U')
  · exact integral_pos_linkHaar G
      ((continuous_stapledBlockKer_left G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L)
        hs a V).mul P.full_cont)
      fun V' ↦ mul_pos (stapledBlockKer_pos G hs a V' V) (hf V')

theorem posTheory_blockTheory {s : G → ℝ} (hs : Continuous s) (a : ℝ) {T : SideTheory G}
    (hT : PosTheory G T) : PosTheory G (blockTheory G hs a T) :=
  fun L _ ↦ blockPair_pos G hs a (hT (2 * L)).1 (hT (2 * L)).2

theorem posTheory_blockAlong {s : G → ℝ} (hs : Continuous s) (as : List ℝ)
    {T : SideTheory G} (hT : PosTheory G T) : PosTheory G (blockAlong G hs as T) := by
  induction as generalizing T with
  | nil => exact hT
  | cons a as ih => exact ih (posTheory_blockTheory G hs a hT)

/-! ## Part 5. CT7, CT8: the gain from two blocked theories -/

/-- **CT7 (`coldGain_of_blocked_pair_tilt_steps`). THE WELD FOR THE WEAK STEP.** If every cold
    coupling `b ≥ β₁` has a coarse side `M`, two lists of sharpnesses and a loss `ε ≥ 0` such
    that the box of the side `2 ^ n₀ * M` at `b` plus `ε` is under `1 / 80`, and Wilson's
    theory at `b` blocked along the first list and Wilson's theory at `b + δ` blocked along
    the second satisfy the bound at the cold tilts on the side `M`, then the gain holds. The
    side `M` on which the two blocked weights are compared is free. -/
theorem coldGain_of_blocked_pair_tilt_steps {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    {β₁ δ : ℝ} (hβ₁ : 0 ≤ β₁) (hδ : 0 ≤ δ)
    (hstep : ∀ b : ℝ, β₁ ≤ b → ColdCoupling (swapDefect4D G C.wilsonPlaq) b →
      ∃ M : ℕ, ∃ _ : NeZero M, ∃ as₀ as₁ : List ℝ, ∃ ε : ℝ, 0 ≤ ε ∧
        swapDefect4D G C.wilsonPlaq b (2 ^ as₀.length * M) + ε < 1 / 80 ∧
        PairTiltBoundAtCold G
          (blockAlong G C.continuous_wilsonPlaq as₀
            (wilsonTheory G C.continuous_wilsonPlaq b) M)
          (blockAlong G C.continuous_wilsonPlaq as₁
            (wilsonTheory G C.continuous_wilsonPlaq (b + δ)) M) ε (1 / 80)) :
    ColdGain (swapDefect4D G C.wilsonPlaq) β₁ δ := by
  intro b hb hc
  obtain ⟨M, hM, as₀, as₁, ε, hε, hgap, hbnd⟩ := hstep b hb hc
  have hb0 : 0 ≤ b := le_trans hβ₁ hb
  have hbδ : 0 ≤ b + δ := by linarith
  have hP := posTheory_blockAlong G C.continuous_wilsonPlaq as₀
    (posTheory_wilsonTheory G C.continuous_wilsonPlaq b) M
  have hQ := posTheory_blockAlong G C.continuous_wilsonPlaq as₁
    (posTheory_wilsonTheory G C.continuous_wilsonPlaq (b + δ)) M
  have e0 : pairDefect G (blockAlong G C.continuous_wilsonPlaq as₀
      (wilsonTheory G C.continuous_wilsonPlaq b) M) =
      swapDefect4D G C.wilsonPlaq b (2 ^ as₀.length * M) :=
    (theoryDefect_blockAlong G C.continuous_wilsonPlaq as₀
      (wilsonTheory G C.continuous_wilsonPlaq b) M).trans
      (theoryDefect_wilsonTheory G C.continuous_wilsonPlaq hb0 (2 ^ as₀.length * M))
  have e1 : pairDefect G (blockAlong G C.continuous_wilsonPlaq as₁
      (wilsonTheory G C.continuous_wilsonPlaq (b + δ)) M) =
      swapDefect4D G C.wilsonPlaq (b + δ) (2 ^ as₁.length * M) :=
    (theoryDefect_blockAlong G C.continuous_wilsonPlaq as₁
      (wilsonTheory G C.continuous_wilsonPlaq (b + δ)) M).trans
      (theoryDefect_wilsonTheory G C.continuous_wilsonPlaq hbδ (2 ^ as₁.length * M))
  have h := pairDefect_le_of_pairTiltBoundAtCold G _ _ hP.1 hP.2 hQ.1 hQ.2 hε
    (by rw [e0]; exact hgap) hbnd
  rw [e0, e1] at h
  exact ⟨b + δ, le_rfl, 2 ^ as₁.length * M,
    Nat.mul_pos (pow_pos two_pos _) (Nat.pos_of_ne_zero (NeZero.ne M)), by linarith⟩

/-- **CT8 (`unboundedCold_of_blocked_pair_tilt_steps_above_strong_window`).** With a step
    `δ > 0` and the threshold `1 / (430 d)`: (UNB). -/
theorem unboundedCold_of_blocked_pair_tilt_steps_above_strong_window {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) {δ : ℝ} (hδ : 0 < δ)
    (hstep : ∀ b : ℝ, 1 / (430 * (d : ℝ)) ≤ b →
      ColdCoupling (swapDefect4D G C.wilsonPlaq) b →
      ∃ M : ℕ, ∃ _ : NeZero M, ∃ as₀ as₁ : List ℝ, ∃ ε : ℝ, 0 ≤ ε ∧
        swapDefect4D G C.wilsonPlaq b (2 ^ as₀.length * M) + ε < 1 / 80 ∧
        PairTiltBoundAtCold G
          (blockAlong G C.continuous_wilsonPlaq as₀
            (wilsonTheory G C.continuous_wilsonPlaq b) M)
          (blockAlong G C.continuous_wilsonPlaq as₁
            (wilsonTheory G C.continuous_wilsonPlaq (b + δ)) M) ε (1 / 80)) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) :=
  unboundedCold_of_coldGain hδ
    (coldGain_of_blocked_pair_tilt_steps G C (by positivity) hδ.le hstep) le_rfl
    (coldCoupling_strong_window G C)

end

end Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D
