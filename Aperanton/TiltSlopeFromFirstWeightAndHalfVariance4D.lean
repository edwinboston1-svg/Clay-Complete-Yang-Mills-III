/-
  Aperanton/TiltSlopeFromFirstWeightAndHalfVariance4D.lean -- THE SLOPE ALONG A TILT FROM ITS
  VALUE AT THE FIRST WEIGHT AND ONE VARIANCE ON THE HALF BOX; THE RUNG FROM IT; THE STEP OF AN
  OBSERVABLE AS A COVARIANCE ALONG THE TILT (TV1 TO TV6).

  The page: DOCS/III-CLAY-COMPLETE-YANG-MILLS-PLAN-OF-RECORD-4D-PREREGISTRATION.md, candidate
  C3, "STAKE OF ACT c" (staked before this module, commit 1af9ef130d).  2026-12-06.

  (UNB) IS NOT PROVED.  (A) IS NOT PROVED.  Nothing here proves either.

  On file: the derivative of a tilted free energy is a tilted mean
  (`ColdTiltTransferBetweenTwoWeightPairs4D.hasDerivAt_log_expZ_tilt`), and the open content
  of a block step is a bound of the slope of the defect at the tilts of `[0, 1]`
  (`GradedBridgeReduction4D.StapledStepBound`, `PairTiltBoundAtCold`, `TiltRung`).  Here: the
  derivative of a tilted MEAN is a covariance.  So the slope at the tilt `t` is at most the
  slope at the tilt `0` plus `2 v t`, where `v` bounds ONE variance, that of the half-box
  direction under the tilted half-box weights.  The full box enters with a favourable sign
  (its tilted mean does not fall along the tilt) and nothing is asked of it.  At Wilson's
  weight the slope at the tilt `0` is a difference of two means of the kernel's `ymExpect4D`.

    TV1 `expCov`, `expVar`, `hasDerivAt_integral_exp_tilt_mul`, `hasDerivAt_expMean_tilt`,
        `expMean_const`, `expVar_const`, `expMean_nonneg`, `expMean_le_of_le`,
        `expMean_sub_sq`, `expVar_nonneg`.
    TV2 `sub_le_mul_of_deriv_le`, `tiltPairSlope_le_zero_add`.
    TV3 `le_add_of_deriv_le_affine`, `logPairDefect_tilt_le`, `pairTiltSlopeAt`,
        `pairHalfVarAt`, `pairDefect_le_of_firstWeight`,
        `swapDefect4D_blocked_le_of_firstWeight`, `coldCoupling_of_firstWeight`.
    TV4 `nonneg_of_pairHalfVarAt_le`, `pairTiltBoundAtCold_of_firstWeight`,
        `tiltRung_of_firstWeight`, `expVar_le_sq_of_abs_sub_le`.
    TV5 `expMean_wilsonAction4D`, `expMean_log_wilsonBoltzmann4D`, `tiltPairSlope_zero`,
        `pairTiltSlopeAt_zero_wilsonPair`, `tiltedExpect4D_slope_le_of_firstWeight`,
        `stapledStepBound_of_firstWeight`, `swapDefect4D_stapled_le_of_firstWeight`.
    TV6 `continuous_expMean_tilt`, `continuous_expCov_tilt`, `expMean_tilt_one_sub_zero`,
        `continuous_condFluctExpect`, `ymExpect4D_stapled_eq_expMean_tilt_one`,
        `ymExpect4D_stapled_sub_coarse_eq_integral_expCov`,
        `abs_ymExpect4D_stapled_sub_coarse_le`.

  WHAT THIS IS NOT.  No variance and no slope at a first weight is bounded here, at any
  coupling.  TV3 to TV5 are welds: they move the open content of a block step from the whole
  tilt to its first point and one variance on the half box.  TV6 is an identity: it bounds no
  remainder.  Every row holds for every compact group with a carrier, so the rows separate no
  foil.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.TiltRungLadderCrossoverAndWeakStep4D
import Aperanton.GaugeInvCompositeOpRG4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UnboundedCold Aperanton.GradedBridgeReduction4D
open Aperanton.ColdGainOneTargetWeakCoupling4D Aperanton.ColdGainWindowFormAndForwardStepJoin4D
open Aperanton.LevelsHalveAboveAColdCouplingAndOneSideWindow4D
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D
open Aperanton.TiltRungLadderCrossoverAndWeakStep4D

noncomputable section

/-- `2 * L` is not zero when `L` is not. -/
local instance instNeZeroTwoMul (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

/-- `2 ^ k * L` is not zero when `L` is not. -/
local instance instNeZeroTwoPowMul (k L : ℕ) [NeZero L] : NeZero (2 ^ k * L) :=
  ⟨Nat.mul_ne_zero (pow_ne_zero k two_ne_zero) (NeZero.ne L)⟩

/-! ## Part 0. Four facts on real numbers and on functions of one real variable -/

/-- The quotient rule, rearranged: the derivative of a ratio in the shape of a covariance. -/
theorem quot_deriv_eq (A B C Z : ℝ) (hZ : Z ≠ 0) :
    (A * Z - B * C) / Z ^ 2 = A / Z - B / Z * (C / Z) := by
  rw [div_eq_iff (pow_ne_zero 2 hZ)]
  have h : (A / Z - B / Z * (C / Z)) * Z ^ 2 = A / Z * Z * Z - B / Z * Z * (C / Z * Z) := by
    ring
  rw [h, div_mul_cancel₀ A hZ, div_mul_cancel₀ B hZ, div_mul_cancel₀ C hZ]

/-- The mean of a squared deviation from a constant, as an identity of four real numbers. -/
theorem bias_variance_alg (I1 I2 c Z : ℝ) (hZ : Z ≠ 0) :
    (I1 - 2 * c * I2 + c ^ 2 * Z) / Z = I1 / Z - I2 / Z * (I2 / Z) + (I2 / Z - c) ^ 2 := by
  have h : (I1 - 2 * c * I2 + c ^ 2 * Z) / Z =
      I1 / Z - 2 * c * (I2 / Z) + c ^ 2 * (Z / Z) := by ring
  rw [h, div_self hZ]
  ring

/-- **TV2 (`sub_le_mul_of_deriv_le`).** A function with a derivative at every point, whose
    derivative is at most `v` on `[0, 1]`, grows by at most `v t` from `0` to `t`, for `t` in
    `[0, 1]`. -/
theorem sub_le_mul_of_deriv_le {f f' : ℝ → ℝ} {v t : ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (hv : ∀ x ∈ Set.Icc (0 : ℝ) 1, f' x ≤ v)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : f t - f 0 ≤ v * t := by
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · subst h0
    simp
  · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope f f' h0
      (fun x _ ↦ (hf x).continuousAt.continuousWithinAt) (fun x _ ↦ hf x)
    have hle : f' c ≤ v := hv c ⟨hc.1.le, hc.2.le.trans ht.2⟩
    rw [hceq, sub_zero, div_le_iff₀ h0] at hle
    exact hle

/-- **TV3 (`le_add_of_deriv_le_affine`).** If the derivative is at most `a + 2 v x` at the
    points `x` of `[0, 1]`, then `f 1 ≤ f 0 + a + v`. -/
theorem le_add_of_deriv_le_affine {f f' : ℝ → ℝ} {a v : ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, f' x ≤ a + 2 * v * x) : f 1 ≤ f 0 + a + v := by
  have hg : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ f y - (a * y + v * (y * y)))
      (f' x - (a + 2 * v * x)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ ↦ a * y) (a * 1) x := (hasDerivAt_id' x).const_mul a
    have h2 : HasDerivAt (fun y : ℝ ↦ v * (y * y)) (v * (1 * x + x * 1)) x :=
      ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).const_mul v
    have h3 : HasDerivAt (fun y : ℝ ↦ f y - (a * y + v * (y * y)))
        (f' x - (a * 1 + v * (1 * x + x * 1))) x := (hf x).sub (h1.add h2)
    exact h3.congr_deriv (by ring)
  have h := sub_le_mul_of_deriv_le (v := 0) hg (fun x hx ↦ sub_nonpos.mpr (hb x hx))
    (Set.right_mem_Icc.mpr zero_le_one)
  have h' : f 1 - (a * 1 + v * (1 * 1)) - (f 0 - (a * 0 + v * (0 * 0))) ≤ 0 * 1 := h
  linarith

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Part 1. TV1: the derivative of a tilted mean is a covariance -/

/-- The covariance of `F` and `R` under the weight `exp S`. -/
def expCov {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (S F R : (Link4D N → G) → ℝ) : ℝ :=
  expMean G S (fun V ↦ F V * R V) - expMean G S F * expMean G S R

/-- The variance of `R` under the weight `exp S`. -/
def expVar {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (S R : (Link4D N → G) → ℝ) : ℝ :=
  expCov G S R R

/-- Wilson's action is a continuous function of the configuration. -/
theorem continuous_wilsonAction4D_tilt {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (b : ℝ) : Continuous fun V : Link4D N → G ↦ wilsonAction4D s b V :=
  continuous_const.mul
    (continuous_finsetSum _ fun p _ ↦ hs.comp (continuous_plaquetteHolonomy4D G p))

/-- **TV1 (`hasDerivAt_integral_exp_tilt_mul`).** The integral of `exp (S + t R) F` has the
    integral of `exp (S + t R) (F R)` as its derivative in `t`. -/
theorem hasDerivAt_integral_exp_tilt_mul {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {S R F : (Link4D N → G) → ℝ} (hS : Continuous S) (hR : Continuous R) (hF : Continuous F)
    (t₀ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ V : Link4D N → G, Real.exp (S V + t * R V) * F V ∂(linkHaar4D G N))
      (∫ V : Link4D N → G, Real.exp (S V + t₀ * R V) * (F V * R V) ∂(linkHaar4D G N)) t₀ := by
  have hcu : IsCompact (Set.univ : Set (Link4D N → G)) := isCompact_univ
  obtain ⟨BS, hBS⟩ := hcu.exists_bound_of_continuousOn hS.continuousOn
  obtain ⟨BR, hBR⟩ := hcu.exists_bound_of_continuousOn hR.continuousOn
  obtain ⟨BF, hBF⟩ := hcu.exists_bound_of_continuousOn hF.continuousOn
  set M_exp : ℝ := |BS| + (|t₀| + 1) * BR
  have hcont : ∀ t : ℝ, Continuous fun V : Link4D N → G ↦ Real.exp (S V + t * R V) * F V :=
    fun t ↦ (Real.continuous_exp.comp (hS.add (continuous_const.mul hR))).mul hF
  have hcont' : ∀ t : ℝ, Continuous fun V : Link4D N → G ↦
      Real.exp (S V + t * R V) * (F V * R V) :=
    fun t ↦ (Real.continuous_exp.comp (hS.add (continuous_const.mul hR))).mul (hF.mul hR)
  have h_bound : ∀ᵐ V ∂(linkHaar4D G N), ∀ t ∈ Metric.ball t₀ 1,
      ‖Real.exp (S V + t * R V) * (F V * R V)‖ ≤ Real.exp M_exp * (BF * BR) := by
    refine Filter.Eventually.of_forall fun V t ht ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have ht1 : |t| ≤ |t₀| + 1 := by linarith [abs_sub_abs_le_abs_sub t t₀]
    have hSV : |S V| ≤ |BS| := by
      have h1 : |S V| ≤ BS := by simpa [Real.norm_eq_abs] using hBS V (Set.mem_univ V)
      exact h1.trans (le_abs_self BS)
    have hRV : |R V| ≤ BR := by simpa [Real.norm_eq_abs] using hBR V (Set.mem_univ V)
    have hFV : |F V| ≤ BF := by simpa [Real.norm_eq_abs] using hBF V (Set.mem_univ V)
    have hexp : Real.exp (S V + t * R V) ≤ Real.exp M_exp := by
      apply Real.exp_le_exp.mpr
      have h1 : S V ≤ |BS| := (le_abs_self _).trans hSV
      have h2 : t * R V ≤ (|t₀| + 1) * BR :=
        (le_abs_self _).trans (by
          rw [abs_mul]
          exact mul_le_mul ht1 hRV (abs_nonneg _) (by positivity))
      dsimp only [M_exp]
      linarith
    have hFR : |F V * R V| ≤ BF * BR := by
      rw [abs_mul]
      exact mul_le_mul hFV hRV (abs_nonneg _) ((abs_nonneg _).trans hFV)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hexp hFR (abs_nonneg _) (Real.exp_pos _).le
  have h_diff : ∀ᵐ V ∂(linkHaar4D G N), ∀ t ∈ Metric.ball t₀ 1,
      HasDerivAt (fun τ : ℝ ↦ Real.exp (S V + τ * R V) * F V)
        (Real.exp (S V + t * R V) * (F V * R V)) t := by
    refine Filter.Eventually.of_forall fun V t _ ↦ ?_
    have hlin : HasDerivAt (fun τ : ℝ ↦ S V + τ * R V) (R V) t := by
      have hm : HasDerivAt (fun τ : ℝ ↦ τ * R V) (1 * R V) t :=
        (hasDerivAt_id t).mul_const (R V)
      have ha : HasDerivAt (fun τ : ℝ ↦ S V + τ * R V) (0 + 1 * R V) t :=
        (hasDerivAt_const t (S V)).add hm
      simpa only [zero_add, one_mul] using ha
    have he : HasDerivAt (fun τ : ℝ ↦ Real.exp (S V + τ * R V) * F V)
        (Real.exp (S V + t * R V) * R V * F V) t := hlin.exp.mul_const (F V)
    exact he.congr_deriv (by ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := linkHaar4D G N)
    (F := fun (t : ℝ) (V : Link4D N → G) ↦ Real.exp (S V + t * R V) * F V)
    (F' := fun (t : ℝ) (V : Link4D N → G) ↦ Real.exp (S V + t * R V) * (F V * R V))
    (x₀ := t₀) (bound := fun _ ↦ Real.exp M_exp * (BF * BR))
    (Metric.ball_mem_nhds t₀ one_pos)
    (Filter.Eventually.of_forall fun t ↦ (hcont t).aestronglyMeasurable)
    (integrable_continuous_linkHaar4D G (hcont t₀))
    (hcont' t₀).aestronglyMeasurable
    h_bound (integrable_const _) h_diff).2

/-- **TV1 (`hasDerivAt_expMean_tilt`). THE DERIVATIVE OF A TILTED MEAN IS A COVARIANCE.** For
    continuous `S`, `R` and `F`, the mean of `F` under `exp (S + t R)` has the covariance of `F`
    and `R` under `exp (S + t R)` as its derivative in `t`. -/
theorem hasDerivAt_expMean_tilt {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {S R F : (Link4D N → G) → ℝ} (hS : Continuous S) (hR : Continuous R) (hF : Continuous F)
    (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ expMean G (fun V ↦ S V + t * R V) F)
      (expCov G (fun V ↦ S V + t₀ * R V) F R) t₀ := by
  have hN := hasDerivAt_integral_exp_tilt_mul G hS hR hF t₀
  have hZ1 := hasDerivAt_integral_exp_tilt_mul G hS hR
    (continuous_const : Continuous fun _ : Link4D N → G ↦ (1 : ℝ)) t₀
  have hZ : HasDerivAt (fun t : ℝ ↦ expZ G (fun V ↦ S V + t * R V))
      (∫ V : Link4D N → G, Real.exp (S V + t₀ * R V) * R V ∂(linkHaar4D G N)) t₀ := by
    simpa only [expZ, mul_one, one_mul] using hZ1
  have hZpos : 0 < expZ G (fun V ↦ S V + t₀ * R V) :=
    expZ_pos G (hS.add (continuous_const.mul hR))
  have hq : HasDerivAt
      (fun t : ℝ ↦ (∫ V : Link4D N → G, Real.exp (S V + t * R V) * F V ∂(linkHaar4D G N)) /
        expZ G (fun V ↦ S V + t * R V))
      (((∫ V : Link4D N → G, Real.exp (S V + t₀ * R V) * (F V * R V) ∂(linkHaar4D G N)) *
          expZ G (fun V ↦ S V + t₀ * R V) -
        (∫ V : Link4D N → G, Real.exp (S V + t₀ * R V) * F V ∂(linkHaar4D G N)) *
          (∫ V : Link4D N → G, Real.exp (S V + t₀ * R V) * R V ∂(linkHaar4D G N))) /
        expZ G (fun V ↦ S V + t₀ * R V) ^ 2) t₀ :=
    hN.div hZ hZpos.ne'
  have heq : ((∫ V : Link4D N → G, Real.exp (S V + t₀ * R V) * (F V * R V)
        ∂(linkHaar4D G N)) * expZ G (fun V ↦ S V + t₀ * R V) -
      (∫ V : Link4D N → G, Real.exp (S V + t₀ * R V) * F V ∂(linkHaar4D G N)) *
        (∫ V : Link4D N → G, Real.exp (S V + t₀ * R V) * R V ∂(linkHaar4D G N))) /
      expZ G (fun V ↦ S V + t₀ * R V) ^ 2 = expCov G (fun V ↦ S V + t₀ * R V) F R :=
    quot_deriv_eq _ _ _ _ hZpos.ne'
  exact hq.congr_deriv heq

/-- The mean of a constant is the constant. -/
theorem expMean_const {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {S : (Link4D N → G) → ℝ}
    (hS : Continuous S) (c : ℝ) : expMean G S (fun _ ↦ c) = c := by
  have hZ : 0 < expZ G S := expZ_pos G hS
  have h : (∫ V : Link4D N → G, Real.exp (S V) * c ∂(linkHaar4D G N)) = expZ G S * c :=
    integral_mul_const c _
  have h0 : expMean G S (fun _ ↦ c) =
      (∫ V : Link4D N → G, Real.exp (S V) * c ∂(linkHaar4D G N)) / expZ G S := rfl
  rw [h0, h]
  exact mul_div_cancel_left₀ c hZ.ne'

/-- The variance of a constant is zero. -/
theorem expVar_const {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {S : (Link4D N → G) → ℝ}
    (hS : Continuous S) (c : ℝ) : expVar G S (fun _ ↦ c) = 0 := by
  have h0 : expVar G S (fun _ ↦ c) =
      expMean G S (fun _ ↦ c * c) - expMean G S (fun _ ↦ c) * expMean G S (fun _ ↦ c) := rfl
  rw [h0, expMean_const G hS (c * c), expMean_const G hS c, sub_self]

/-- The mean of a function that is nowhere negative is not negative. -/
theorem expMean_nonneg {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {S F : (Link4D N → G) → ℝ}
    (hS : Continuous S) (hF0 : ∀ V, 0 ≤ F V) : 0 ≤ expMean G S F := by
  have h0 : expMean G S F =
      (∫ V : Link4D N → G, Real.exp (S V) * F V ∂(linkHaar4D G N)) / expZ G S := rfl
  rw [h0]
  exact div_nonneg (integral_nonneg fun V ↦ mul_nonneg (Real.exp_pos _).le (hF0 V))
    (expZ_pos G hS).le

/-- The mean of a function that is at most `K` everywhere is at most `K`. -/
theorem expMean_le_of_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {S F : (Link4D N → G) → ℝ}
    (hS : Continuous S) (hF : Continuous F) {K : ℝ} (hK : ∀ V, F V ≤ K) :
    expMean G S F ≤ K := by
  have hZ : 0 < expZ G S := expZ_pos G hS
  have hexp : Continuous fun V : Link4D N → G ↦ Real.exp (S V) :=
    Real.continuous_exp.comp hS
  have h1 : (∫ V : Link4D N → G, Real.exp (S V) * F V ∂(linkHaar4D G N)) ≤
      ∫ V : Link4D N → G, Real.exp (S V) * K ∂(linkHaar4D G N) :=
    integral_mono (integrable_continuous_linkHaar4D G (hexp.mul hF))
      (integrable_continuous_linkHaar4D G (hexp.mul continuous_const))
      fun V ↦ mul_le_mul_of_nonneg_left (hK V) (Real.exp_pos _).le
  have h2 : (∫ V : Link4D N → G, Real.exp (S V) * K ∂(linkHaar4D G N)) = K * expZ G S := by
    have h3 : (∫ V : Link4D N → G, Real.exp (S V) * K ∂(linkHaar4D G N)) = expZ G S * K :=
      integral_mul_const K _
    rw [h3, mul_comm]
  rw [h2] at h1
  have h0 : expMean G S F =
      (∫ V : Link4D N → G, Real.exp (S V) * F V ∂(linkHaar4D G N)) / expZ G S := rfl
  rw [h0, div_le_iff₀ hZ]
  exact h1

/-- **TV1 (`expMean_sub_sq`).** The mean of the squared deviation of `R` from a constant `c` is
    the variance of `R` plus the square of the distance of its mean from `c`. -/
theorem expMean_sub_sq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {S R : (Link4D N → G) → ℝ}
    (hS : Continuous S) (hR : Continuous R) (c : ℝ) :
    expMean G S (fun V ↦ (R V - c) ^ 2) = expVar G S R + (expMean G S R - c) ^ 2 := by
  have hZ : 0 < expZ G S := expZ_pos G hS
  have hexp : Continuous fun V : Link4D N → G ↦ Real.exp (S V) :=
    Real.continuous_exp.comp hS
  have hI1 : Integrable (fun V : Link4D N → G ↦ Real.exp (S V) * (R V * R V))
      (linkHaar4D G N) := integrable_continuous_linkHaar4D G (hexp.mul (hR.mul hR))
  have hJ1 : Integrable (fun V : Link4D N → G ↦ 2 * c * (Real.exp (S V) * R V))
      (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G (continuous_const.mul (hexp.mul hR))
  have hJ2 : Integrable (fun V : Link4D N → G ↦ c ^ 2 * Real.exp (S V)) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G (continuous_const.mul hexp)
  have hJ3 : Integrable (fun V : Link4D N → G ↦
      Real.exp (S V) * (R V * R V) - 2 * c * (Real.exp (S V) * R V)) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G
      ((hexp.mul (hR.mul hR)).sub (continuous_const.mul (hexp.mul hR)))
  have hpt : (fun V : Link4D N → G ↦ Real.exp (S V) * (R V - c) ^ 2) =
      fun V ↦ Real.exp (S V) * (R V * R V) - 2 * c * (Real.exp (S V) * R V) +
        c ^ 2 * Real.exp (S V) := by
    funext V
    ring
  have hexpand : (∫ V : Link4D N → G, Real.exp (S V) * (R V - c) ^ 2 ∂(linkHaar4D G N)) =
      (∫ V : Link4D N → G, Real.exp (S V) * (R V * R V) ∂(linkHaar4D G N)) -
        2 * c * (∫ V : Link4D N → G, Real.exp (S V) * R V ∂(linkHaar4D G N)) +
        c ^ 2 * (∫ V : Link4D N → G, Real.exp (S V) ∂(linkHaar4D G N)) := by
    rw [hpt, integral_add hJ3 hJ2, integral_sub hI1 hJ1, integral_const_mul,
      integral_const_mul]
  have hA : expMean G S (fun V ↦ (R V - c) ^ 2) =
      ((∫ V : Link4D N → G, Real.exp (S V) * (R V * R V) ∂(linkHaar4D G N)) -
        2 * c * (∫ V : Link4D N → G, Real.exp (S V) * R V ∂(linkHaar4D G N)) +
        c ^ 2 * expZ G S) / expZ G S :=
    congrArg (fun x : ℝ ↦ x / expZ G S) hexpand
  rw [hA]
  exact bias_variance_alg _ _ c _ hZ.ne'

/-- **TV1 (`expVar_nonneg`).** A variance is not negative. -/
theorem expVar_nonneg {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {S R : (Link4D N → G) → ℝ}
    (hS : Continuous S) (hR : Continuous R) : 0 ≤ expVar G S R := by
  have h := expMean_sub_sq G hS hR (expMean G S R)
  have h0 : 0 ≤ expMean G S (fun V ↦ (R V - expMean G S R) ^ 2) :=
    expMean_nonneg G hS fun V ↦ sq_nonneg _
  rw [h, sub_self] at h0
  have h1 : expVar G S R + (0 : ℝ) ^ 2 = expVar G S R := by ring
  rw [h1] at h0
  exact h0

/-- **TV4 (`expVar_le_sq_of_abs_sub_le`).** A function within `ρ` of a constant has a variance
    of at most `ρ ^ 2`, under every weight. -/
theorem expVar_le_sq_of_abs_sub_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {S R : (Link4D N → G) → ℝ} (hS : Continuous S) (hR : Continuous R) {c ρ : ℝ}
    (hρ : ∀ V, |R V - c| ≤ ρ) : expVar G S R ≤ ρ ^ 2 := by
  have h := expMean_sub_sq G hS hR c
  have hle : expMean G S (fun V ↦ (R V - c) ^ 2) ≤ ρ ^ 2 :=
    expMean_le_of_le G hS ((hR.sub continuous_const).pow 2) fun V ↦
      sq_le_sq' (abs_le.mp (hρ V)).1 (abs_le.mp (hρ V)).2
  have hsq : 0 ≤ (expMean G S R - c) ^ 2 := sq_nonneg _
  linarith

/-! ## Part 2. TV2: the slope at a tilt from the slope at the first weight -/

/-- **TV2 (`tiltPairSlope_le_zero_add`). THE SLOPE AT THE TILT `t` FROM THE SLOPE AT THE TILT
    `0` AND ONE VARIANCE ON THE HALF BOX.** If the variance of the half direction `Rh` under
    `exp (Sh + τ Rh)` is at most `v` at the tilts `τ` of `[0, 1]`, then for `t` in `[0, 1]`
    the slope at `t` is at most the slope at `0` plus `2 v t`. Nothing is asked of the full
    box: its tilted mean does not fall along the tilt, and it enters the slope with a minus
    sign. -/
theorem tiltPairSlope_le_zero_add {L : ℕ} [NeZero L]
    {Sh Rh : (Link4D (boxHalf4D L) → G) → ℝ} {Sf Rf : (Link4D (boxFull4D L) → G) → ℝ}
    (hSh : Continuous Sh) (hRh : Continuous Rh) (hSf : Continuous Sf) (hRf : Continuous Rf)
    {v : ℝ} (hv : ∀ τ ∈ Set.Icc (0 : ℝ) 1, expVar G (fun V ↦ Sh V + τ * Rh V) Rh ≤ v)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    tiltPairSlope G Sh Rh Sf Rf t ≤ tiltPairSlope G Sh Rh Sf Rf 0 + 2 * v * t := by
  have hmh : ∀ x : ℝ, HasDerivAt (fun τ : ℝ ↦ expMean G (fun V ↦ Sh V + τ * Rh V) Rh)
      (expVar G (fun V ↦ Sh V + x * Rh V) Rh) x :=
    fun x ↦ hasDerivAt_expMean_tilt G hSh hRh hRh x
  have hmf : ∀ x : ℝ, HasDerivAt (fun τ : ℝ ↦ expMean G (fun V ↦ Sf V + τ * Rf V) Rf)
      (expVar G (fun V ↦ Sf V + x * Rf V) Rf) x :=
    fun x ↦ hasDerivAt_expMean_tilt G hSf hRf hRf x
  have h1 : expMean G (fun V ↦ Sh V + t * Rh V) Rh -
      expMean G (fun V ↦ Sh V + 0 * Rh V) Rh ≤ v * t :=
    sub_le_mul_of_deriv_le hmh hv ht
  have hmono : Monotone fun τ : ℝ ↦ expMean G (fun V ↦ Sf V + τ * Rf V) Rf :=
    monotone_of_hasDerivAt_nonneg hmf
      (Pi.le_def.mpr fun x ↦ expVar_nonneg G (hSf.add (continuous_const.mul hRf)) hRf)
  have h2 : expMean G (fun V ↦ Sf V + 0 * Rf V) Rf ≤
      expMean G (fun V ↦ Sf V + t * Rf V) Rf := hmono ht.1
  have e : ∀ τ : ℝ, tiltPairSlope G Sh Rh Sf Rf τ =
      2 * expMean G (fun V ↦ Sh V + τ * Rh V) Rh -
        expMean G (fun V ↦ Sf V + τ * Rf V) Rf := fun _ ↦ rfl
  rw [e t, e 0]
  linarith

/-! ## Part 3. TV3: the defect after the whole tilt -/

/-- **TV3 (`logPairDefect_tilt_le`).** Under the hypothesis of TV2, the defect of the pair
    moved by the whole direction is at most the defect of the pair, plus the slope at the tilt
    `0`, plus `v`. -/
theorem logPairDefect_tilt_le {L : ℕ} [NeZero L]
    {Sh Rh : (Link4D (boxHalf4D L) → G) → ℝ} {Sf Rf : (Link4D (boxFull4D L) → G) → ℝ}
    (hSh : Continuous Sh) (hRh : Continuous Rh) (hSf : Continuous Sf) (hRf : Continuous Rf)
    {v : ℝ} (hv : ∀ τ ∈ Set.Icc (0 : ℝ) 1, expVar G (fun V ↦ Sh V + τ * Rh V) Rh ≤ v) :
    logPairDefect G (fun V ↦ Sh V + Rh V) (fun V ↦ Sf V + Rf V) ≤
      logPairDefect G Sh Sf + tiltPairSlope G Sh Rh Sf Rf 0 + v := by
  have h := le_add_of_deriv_le_affine (f := tiltPairDefect G Sh Rh Sf Rf)
    (f' := tiltPairSlope G Sh Rh Sf Rf) (a := tiltPairSlope G Sh Rh Sf Rf 0) (v := v)
    (fun x ↦ hasDerivAt_tiltPairDefect G hSh hRh hSf hRf x)
    (fun x hx ↦ tiltPairSlope_le_zero_add G hSh hRh hSf hRf hv hx)
  rw [tiltPairDefect_one, tiltPairDefect_zero] at h
  exact h

/-- The slope of the defect at the tilt `t` of the geometric interpolation `P^(1-t) Q^t`. -/
def pairTiltSlopeAt {L : ℕ} [NeZero L] (P Q : BoxPair G L) (t : ℝ) : ℝ :=
  tiltPairSlope G (fun U ↦ Real.log (P.half U))
    (fun U ↦ Real.log (Q.half U) - Real.log (P.half U))
    (fun V ↦ Real.log (P.full V))
    (fun V ↦ Real.log (Q.full V) - Real.log (P.full V)) t

/-- The variance of the half direction `log Q.half - log P.half` at the tilt `τ` of the
    geometric interpolation of the half weights. -/
def pairHalfVarAt {L : ℕ} [NeZero L] (P Q : BoxPair G L) (τ : ℝ) : ℝ :=
  expVar G (fun U ↦ Real.log (P.half U) + τ * (Real.log (Q.half U) - Real.log (P.half U)))
    (fun U ↦ Real.log (Q.half U) - Real.log (P.half U))

/-- **TV3 (`pairDefect_le_of_firstWeight`).** For two pairs of positive weights on one side:
    the defect of `Q` is at most the defect of `P`, plus the slope at `P`, plus a bound `v` of
    the variance of the half direction along the tilt. -/
theorem pairDefect_le_of_firstWeight {L : ℕ} [NeZero L] (P Q : BoxPair G L)
    (hPh : ∀ U, 0 < P.half U) (hPf : ∀ V, 0 < P.full V)
    (hQh : ∀ U, 0 < Q.half U) (hQf : ∀ V, 0 < Q.full V) {v : ℝ}
    (hv : ∀ τ ∈ Set.Icc (0 : ℝ) 1, pairHalfVarAt G P Q τ ≤ v) :
    pairDefect G Q ≤ pairDefect G P + pairTiltSlopeAt G P Q 0 + v := by
  have hcPh : Continuous fun U ↦ Real.log (P.half U) :=
    P.half_cont.log fun U ↦ (hPh U).ne'
  have hcPf : Continuous fun V ↦ Real.log (P.full V) :=
    P.full_cont.log fun V ↦ (hPf V).ne'
  have hcQh : Continuous fun U ↦ Real.log (Q.half U) :=
    Q.half_cont.log fun U ↦ (hQh U).ne'
  have hcQf : Continuous fun V ↦ Real.log (Q.full V) :=
    Q.full_cont.log fun V ↦ (hQf V).ne'
  have key : logPairDefect G
      (fun U ↦ Real.log (P.half U) + (Real.log (Q.half U) - Real.log (P.half U)))
      (fun V ↦ Real.log (P.full V) + (Real.log (Q.full V) - Real.log (P.full V))) ≤
      logPairDefect G (fun U ↦ Real.log (P.half U)) (fun V ↦ Real.log (P.full V)) +
        pairTiltSlopeAt G P Q 0 + v :=
    logPairDefect_tilt_le G hcPh (hcQh.sub hcPh) hcPf (hcQf.sub hcPf) hv
  have eh : (fun U ↦ Real.log (P.half U) + (Real.log (Q.half U) - Real.log (P.half U))) =
      fun U ↦ Real.log (Q.half U) := funext fun U ↦ by ring
  have ef : (fun V ↦ Real.log (P.full V) + (Real.log (Q.full V) - Real.log (P.full V))) =
      fun V ↦ Real.log (Q.full V) := funext fun V ↦ by ring
  rw [eh, ef, ← pairDefect_eq_logPairDefect G Q hQh hQf,
    ← pairDefect_eq_logPairDefect G P hPh hPf] at key
  exact key

/-- **TV3 (`swapDefect4D_blocked_le_of_firstWeight`). ONE RUNG IN THE KERNEL'S DEFECT.** Wilson's
    theory at `b` blocked along `as₀` and Wilson's theory at `b'` blocked along `as₁`, compared
    on the coarse side `M`: the defect at `b'` on the side `2 ^ n₁ * M` is at most the defect
    at `b` on the side `2 ^ n₀ * M`, plus the slope at the first blocked weight, plus a bound
    of the variance of the half direction along the tilt. -/
theorem swapDefect4D_blocked_le_of_firstWeight {s : G → ℝ} (hs : Continuous s) {b b' : ℝ}
    (hb : 0 ≤ b) (hb' : 0 ≤ b') (M : ℕ) [NeZero M] (as₀ as₁ : List ℝ) {v : ℝ}
    (hv : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      pairHalfVarAt G (blockAlong G hs as₀ (wilsonTheory G hs b) M)
        (blockAlong G hs as₁ (wilsonTheory G hs b') M) τ ≤ v) :
    swapDefect4D G s b' (2 ^ as₁.length * M) ≤
      swapDefect4D G s b (2 ^ as₀.length * M) +
        pairTiltSlopeAt G (blockAlong G hs as₀ (wilsonTheory G hs b) M)
          (blockAlong G hs as₁ (wilsonTheory G hs b') M) 0 + v := by
  have hP := posTheory_blockAlong G hs as₀ (posTheory_wilsonTheory G hs b) M
  have hQ := posTheory_blockAlong G hs as₁ (posTheory_wilsonTheory G hs b') M
  have e0 : pairDefect G (blockAlong G hs as₀ (wilsonTheory G hs b) M) =
      swapDefect4D G s b (2 ^ as₀.length * M) :=
    (theoryDefect_blockAlong G hs as₀ (wilsonTheory G hs b) M).trans
      (theoryDefect_wilsonTheory G hs hb (2 ^ as₀.length * M))
  have e1 : pairDefect G (blockAlong G hs as₁ (wilsonTheory G hs b') M) =
      swapDefect4D G s b' (2 ^ as₁.length * M) :=
    (theoryDefect_blockAlong G hs as₁ (wilsonTheory G hs b') M).trans
      (theoryDefect_wilsonTheory G hs hb' (2 ^ as₁.length * M))
  have h := pairDefect_le_of_firstWeight G _ _ hP.1 hP.2 hQ.1 hQ.2 hv
  rw [e0, e1] at h
  exact h

/-- **TV3 (`coldCoupling_of_firstWeight`).** If the right side of the row before is at most
    `1 / 80`, the coupling `b'` is cold. -/
theorem coldCoupling_of_firstWeight {s : G → ℝ} (hs : Continuous s) {b b' : ℝ}
    (hb : 0 ≤ b) (hb' : 0 ≤ b') (M : ℕ) [NeZero M] (as₀ as₁ : List ℝ) {v : ℝ}
    (hv : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      pairHalfVarAt G (blockAlong G hs as₀ (wilsonTheory G hs b) M)
        (blockAlong G hs as₁ (wilsonTheory G hs b') M) τ ≤ v)
    (hgap : swapDefect4D G s b (2 ^ as₀.length * M) +
        pairTiltSlopeAt G (blockAlong G hs as₀ (wilsonTheory G hs b) M)
          (blockAlong G hs as₁ (wilsonTheory G hs b') M) 0 + v ≤ 1 / 80) :
    ColdCoupling (swapDefect4D G s) b' :=
  ⟨2 ^ as₁.length * M,
    Nat.mul_pos (pow_pos two_pos _) (Nat.pos_of_ne_zero (NeZero.ne M)),
    (swapDefect4D_blocked_le_of_firstWeight G hs hb hb' M as₀ as₁ hv).trans hgap⟩

/-! ## Part 4. TV4: the bound at the cold tilts and the rung -/

/-- A bound of the variances of the half direction is not negative. -/
theorem nonneg_of_pairHalfVarAt_le {L : ℕ} [NeZero L] (P Q : BoxPair G L)
    (hPh : ∀ U, 0 < P.half U) (hQh : ∀ U, 0 < Q.half U) {v : ℝ}
    (hv : ∀ τ ∈ Set.Icc (0 : ℝ) 1, pairHalfVarAt G P Q τ ≤ v) : 0 ≤ v := by
  have hcPh : Continuous fun U ↦ Real.log (P.half U) :=
    P.half_cont.log fun U ↦ (hPh U).ne'
  have hcQh : Continuous fun U ↦ Real.log (Q.half U) :=
    Q.half_cont.log fun U ↦ (hQh U).ne'
  have h0 : 0 ≤ pairHalfVarAt G P Q 0 :=
    expVar_nonneg G (hcPh.add (continuous_const.mul (hcQh.sub hcPh))) (hcQh.sub hcPh)
  exact h0.trans (hv 0 (Set.left_mem_Icc.mpr zero_le_one))

/-- **TV4 (`pairTiltBoundAtCold_of_firstWeight`).** The slope at the first weight at most `ε₀`
    and the variance of the half direction at most `v` along the tilt give the bound of
    `ColdTiltTransferBetweenTwoWeightPairs4D.PairTiltBoundAtCold` with the loss `ε₀ + 2 v`, at
    every tilt of `[0, 1)` and for every bar. -/
theorem pairTiltBoundAtCold_of_firstWeight {L : ℕ} [NeZero L] (P Q : BoxPair G L)
    (hPh : ∀ U, 0 < P.half U) (hPf : ∀ V, 0 < P.full V)
    (hQh : ∀ U, 0 < Q.half U) (hQf : ∀ V, 0 < Q.full V) {ε₀ v : ℝ} (bar : ℝ)
    (hslope : pairTiltSlopeAt G P Q 0 ≤ ε₀)
    (hv : ∀ τ ∈ Set.Icc (0 : ℝ) 1, pairHalfVarAt G P Q τ ≤ v) :
    PairTiltBoundAtCold G P Q (ε₀ + 2 * v) bar := by
  have hcPh : Continuous fun U ↦ Real.log (P.half U) :=
    P.half_cont.log fun U ↦ (hPh U).ne'
  have hcPf : Continuous fun V ↦ Real.log (P.full V) :=
    P.full_cont.log fun V ↦ (hPf V).ne'
  have hcQh : Continuous fun U ↦ Real.log (Q.half U) :=
    Q.half_cont.log fun U ↦ (hQh U).ne'
  have hcQf : Continuous fun V ↦ Real.log (Q.full V) :=
    Q.full_cont.log fun V ↦ (hQf V).ne'
  have hv0 : 0 ≤ v := nonneg_of_pairHalfVarAt_le G P Q hPh hQh hv
  intro t ht _
  have h : tiltPairSlope G (fun U ↦ Real.log (P.half U))
      (fun U ↦ Real.log (Q.half U) - Real.log (P.half U)) (fun V ↦ Real.log (P.full V))
      (fun V ↦ Real.log (Q.full V) - Real.log (P.full V)) t ≤
      pairTiltSlopeAt G P Q 0 + 2 * v * t :=
    tiltPairSlope_le_zero_add G hcPh (hcQh.sub hcPh) hcPf (hcQf.sub hcPf) hv
      ⟨ht.1, ht.2.le⟩
  have ht1 : 2 * v * t ≤ 2 * v := by
    nlinarith [mul_nonneg hv0 (sub_nonneg.mpr ht.2.le)]
  exact h.trans (by linarith)

/-- **TV4 (`tiltRung_of_firstWeight`). THE RUNG FROM ITS FIRST WEIGHT.** A coarse side `M`, two
    lists of sharpnesses, a number `ε₀ ≥ 0` that bounds the slope at the first blocked weight,
    a number `v` that bounds the variance of the half direction along the tilt, and the box of
    the side `2 ^ n₀ * M` at `b` plus `ε₀ + 2 v` under `1 / 80`: a rung from `b` to `b'`. -/
theorem tiltRung_of_firstWeight {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {b b' : ℝ}
    (M : ℕ) [NeZero M] (as₀ as₁ : List ℝ) {ε₀ v : ℝ} (hε₀ : 0 ≤ ε₀)
    (hgap : swapDefect4D G C.wilsonPlaq b (2 ^ as₀.length * M) + (ε₀ + 2 * v) < 1 / 80)
    (hslope : pairTiltSlopeAt G
        (blockAlong G C.continuous_wilsonPlaq as₀
          (wilsonTheory G C.continuous_wilsonPlaq b) M)
        (blockAlong G C.continuous_wilsonPlaq as₁
          (wilsonTheory G C.continuous_wilsonPlaq b') M) 0 ≤ ε₀)
    (hv : ∀ τ ∈ Set.Icc (0 : ℝ) 1, pairHalfVarAt G
        (blockAlong G C.continuous_wilsonPlaq as₀
          (wilsonTheory G C.continuous_wilsonPlaq b) M)
        (blockAlong G C.continuous_wilsonPlaq as₁
          (wilsonTheory G C.continuous_wilsonPlaq b') M) τ ≤ v) :
    TiltRung G C b b' := by
  have hP := posTheory_blockAlong G C.continuous_wilsonPlaq as₀
    (posTheory_wilsonTheory G C.continuous_wilsonPlaq b) M
  have hQ := posTheory_blockAlong G C.continuous_wilsonPlaq as₁
    (posTheory_wilsonTheory G C.continuous_wilsonPlaq b') M
  have hv0 : 0 ≤ v := nonneg_of_pairHalfVarAt_le G _ _ hP.1 hQ.1 hv
  have hbnd := pairTiltBoundAtCold_of_firstWeight G _ _ hP.1 hP.2 hQ.1 hQ.2 (1 / 80)
    hslope hv
  exact ⟨M, inferInstance, as₀, as₁, ε₀ + 2 * v, by linarith, hgap, hbnd⟩

/-! ## Part 5. TV5: the first slope at Wilson's weight is a difference of two means of the
kernel -/

/-- **TV5 (`expMean_wilsonAction4D`).** Under Wilson's action the mean is the kernel's
    `ymExpect4D`. -/
theorem expMean_wilsonAction4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (β : ℝ)
    (F : (Link4D N → G) → ℝ) :
    expMean G (fun V ↦ wilsonAction4D s β V) F = ymExpect4D G s β N F := rfl

/-- **TV5 (`expMean_log_wilsonBoltzmann4D`).** Under the logarithm of Wilson's weight the mean
    is the kernel's `ymExpect4D`. -/
theorem expMean_log_wilsonBoltzmann4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ)
    (β : ℝ) (F : (Link4D N → G) → ℝ) :
    expMean G (fun V ↦ Real.log (wilsonBoltzmann4D s β V)) F = ymExpect4D G s β N F := by
  have h : (fun V : Link4D N → G ↦ Real.log (wilsonBoltzmann4D s β V)) =
      fun V ↦ wilsonAction4D s β V := funext fun V ↦ Real.log_exp _
  rw [h]
  exact expMean_wilsonAction4D G s β F

/-- **TV5 (`tiltPairSlope_zero`).** The slope at the tilt `0` is twice the mean of the half
    direction under the half weight minus the mean of the full direction under the full
    weight. -/
theorem tiltPairSlope_zero {L : ℕ} [NeZero L] (Sh Rh : (Link4D (boxHalf4D L) → G) → ℝ)
    (Sf Rf : (Link4D (boxFull4D L) → G) → ℝ) :
    tiltPairSlope G Sh Rh Sf Rf 0 = 2 * expMean G Sh Rh - expMean G Sf Rf := by
  have eh : (fun V : Link4D (boxHalf4D L) → G ↦ Sh V + 0 * Rh V) = Sh :=
    funext fun V ↦ by rw [zero_mul, add_zero]
  have ef : (fun V : Link4D (boxFull4D L) → G ↦ Sf V + 0 * Rf V) = Sf :=
    funext fun V ↦ by rw [zero_mul, add_zero]
  have h0 : tiltPairSlope G Sh Rh Sf Rf 0 =
      2 * expMean G (fun V ↦ Sh V + 0 * Rh V) Rh -
        expMean G (fun V ↦ Sf V + 0 * Rf V) Rf := rfl
  rw [eh, ef] at h0
  exact h0

/-- The logarithm of the half weight of Wilson's pair is Wilson's action. -/
theorem log_wilsonPair_half {s : G → ℝ} (hs : Continuous s) (β : ℝ) (L : ℕ) [NeZero L]
    (U : Link4D (boxHalf4D L) → G) :
    Real.log ((wilsonPair G hs β L).half U) = wilsonAction4D s β U := Real.log_exp _

/-- The logarithm of the full weight of Wilson's pair is Wilson's action. -/
theorem log_wilsonPair_full {s : G → ℝ} (hs : Continuous s) (β : ℝ) (L : ℕ) [NeZero L]
    (V : Link4D (boxFull4D L) → G) :
    Real.log ((wilsonPair G hs β L).full V) = wilsonAction4D s β V := Real.log_exp _

/-- **TV5 (`pairTiltSlopeAt_zero_wilsonPair`). THE FIRST SLOPE AT WILSON'S WEIGHT.** From
    Wilson's pair at `β` to any pair `Q` on the same side, the slope at the tilt `0` is twice
    the kernel's mean on the half box of `log Q.half` minus Wilson's action, minus the kernel's
    mean on the full box of `log Q.full` minus Wilson's action. -/
theorem pairTiltSlopeAt_zero_wilsonPair {s : G → ℝ} (hs : Continuous s) (β : ℝ) {L : ℕ}
    [NeZero L] (Q : BoxPair G L) :
    pairTiltSlopeAt G (wilsonPair G hs β L) Q 0 =
      2 * ymExpect4D G s β (boxHalf4D L)
          (fun U ↦ Real.log (Q.half U) - wilsonAction4D s β U) -
        ymExpect4D G s β (boxFull4D L)
          (fun V ↦ Real.log (Q.full V) - wilsonAction4D s β V) := by
  have eh : (fun U : Link4D (boxHalf4D L) → G ↦ Real.log ((wilsonPair G hs β L).half U)) =
      fun U ↦ wilsonAction4D s β U := funext fun U ↦ log_wilsonPair_half G hs β L U
  have ef : (fun V : Link4D (boxFull4D L) → G ↦ Real.log ((wilsonPair G hs β L).full V)) =
      fun V ↦ wilsonAction4D s β V := funext fun V ↦ log_wilsonPair_full G hs β L V
  have ehr : (fun U : Link4D (boxHalf4D L) → G ↦
      Real.log (Q.half U) - Real.log ((wilsonPair G hs β L).half U)) =
      fun U ↦ Real.log (Q.half U) - wilsonAction4D s β U :=
    funext fun U ↦ by rw [log_wilsonPair_half G hs β L U]
  have efr : (fun V : Link4D (boxFull4D L) → G ↦
      Real.log (Q.full V) - Real.log ((wilsonPair G hs β L).full V)) =
      fun V ↦ Real.log (Q.full V) - wilsonAction4D s β V :=
    funext fun V ↦ by rw [log_wilsonPair_full G hs β L V]
  have h0 : pairTiltSlopeAt G (wilsonPair G hs β L) Q 0 =
      2 * expMean G
          (fun U : Link4D (boxHalf4D L) → G ↦ Real.log ((wilsonPair G hs β L).half U))
          (fun U ↦ Real.log (Q.half U) - Real.log ((wilsonPair G hs β L).half U)) -
        expMean G
          (fun V : Link4D (boxFull4D L) → G ↦ Real.log ((wilsonPair G hs β L).full V))
          (fun V ↦ Real.log (Q.full V) - Real.log ((wilsonPair G hs β L).full V)) :=
    tiltPairSlope_zero G _ _ _ _
  rw [eh, ef, ehr, efr] at h0
  exact h0

/-- **TV5 (`tiltedExpect4D_slope_le_of_firstWeight`).** Along a tilt of Wilson's weight at `b`,
    in the library's tilted means: if twice the kernel's mean of the half direction minus the
    kernel's mean of the full direction is at most `ε₀` at Wilson's weight, and the variance
    of the half direction is at most `v` along the tilt, then the same combination of tilted
    means is at most `ε₀ + 2 v` at every tilt of `[0, 1]`. -/
theorem tiltedExpect4D_slope_le_of_firstWeight {L : ℕ} [NeZero L] {s : G → ℝ}
    (hs : Continuous s) (b : ℝ)
    {Rh : (Link4D (boxHalf4D L) → G) → ℝ} {Rf : (Link4D (boxFull4D L) → G) → ℝ}
    (hRh : Continuous Rh) (hRf : Continuous Rf) {ε₀ v : ℝ}
    (hslope : 2 * ymExpect4D G s b (boxHalf4D L) Rh - ymExpect4D G s b (boxFull4D L) Rf ≤ ε₀)
    (hv : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      expVar G (fun V ↦ wilsonAction4D s b V + τ * Rh V) Rh ≤ v)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    2 * tiltedExpect4D G s b Rh t Rh - tiltedExpect4D G s b Rf t Rf ≤ ε₀ + 2 * v := by
  have hSh : Continuous fun V : Link4D (boxHalf4D L) → G ↦ wilsonAction4D s b V :=
    continuous_wilsonAction4D_tilt G hs b
  have hSf : Continuous fun V : Link4D (boxFull4D L) → G ↦ wilsonAction4D s b V :=
    continuous_wilsonAction4D_tilt G hs b
  have hv0 : 0 ≤ v :=
    (expVar_nonneg G (hSh.add (continuous_const.mul hRh)) hRh).trans
      (hv 0 (Set.left_mem_Icc.mpr zero_le_one))
  have h := tiltPairSlope_le_zero_add G hSh hRh hSf hRf hv ht
  rw [tiltPairSlope_zero] at h
  have ht1 : 2 * v * t ≤ 2 * v := by
    nlinarith [mul_nonneg hv0 (sub_nonneg.mpr ht.2)]
  have hs0 : 2 * expMean G (fun V : Link4D (boxHalf4D L) → G ↦ wilsonAction4D s b V) Rh -
      expMean G (fun V : Link4D (boxFull4D L) → G ↦ wilsonAction4D s b V) Rf ≤ ε₀ := hslope
  have h2 : tiltPairSlope G (fun V : Link4D (boxHalf4D L) → G ↦ wilsonAction4D s b V) Rh
      (fun V : Link4D (boxFull4D L) → G ↦ wilsonAction4D s b V) Rf t ≤ ε₀ + 2 * v := by
    linarith
  exact h2

/-- **TV5 (`stapledStepBound_of_firstWeight`). THE CERTIFIED STEP FROM ITS FIRST POINT.** The
    library's `GradedBridgeReduction4D.StapledStepBound` (the bound of the tilted means of the
    polymer remainder along the whole tilt) with the loss `ε₀ + 2 v`, from: the same
    combination of means at Wilson's weight at the coarse coupling `b` at most `ε₀`, and the
    variance of the half-box remainder at most `v` along the tilt. -/
theorem stapledStepBound_of_firstWeight {s : G → ℝ} (hs : Continuous s) (a b β : ℝ)
    {L : ℕ} [NeZero L] {ε₀ v : ℝ}
    (hslope : 2 * ymExpect4D G s b (boxHalf4D L)
          (polymerRem G
            (stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) s a) s β b) -
        ymExpect4D G s b (boxFull4D L)
          (polymerRem G
            (stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) s a) s β b) ≤
        ε₀)
    (hv : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      expVar G (fun V ↦ wilsonAction4D s b V + τ *
          polymerRem G
            (stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) s a) s β b V)
        (polymerRem G
          (stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) s a) s β b) ≤ v) :
    StapledStepBound G s a b β (ε₀ + 2 * v) L := fun _ ht ↦
  tiltedExpect4D_slope_le_of_firstWeight G hs b
    (exp_polymerRem_stapled G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) hs a β b).1
    (exp_polymerRem_stapled G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) hs a β b).1
    hslope hv ht

/-- Wilson's weight at `b` times the exponential of the polymer remainder is the blocked
    weight. -/
theorem exp_wilsonAction_add_polymerRem_stapled {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) (a β b : ℝ) (V : Link4D Nc → G) :
    Real.exp (wilsonAction4D s b V +
        polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b V) =
      coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V := by
  rw [Real.exp_add, (exp_polymerRem_stapled G (Nf := Nf) (Nc := Nc) hs a β b).2 V]
  exact wilson_mul_decoration G _ s β b V

/-- The partition function of Wilson's action at `b` plus the polymer remainder is the fine
    partition function at `β`. -/
theorem expZ_wilsonAction_add_polymerRem_stapled {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) (a β b : ℝ) :
    expZ G (fun V : Link4D Nc → G ↦ wilsonAction4D s b V +
        polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b V) =
      wilsonPartition4D G s β Nf := by
  have h1 : expZ G (fun V : Link4D Nc → G ↦ wilsonAction4D s b V +
      polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b V) =
      ∫ V : Link4D Nc → G,
        coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V
          ∂(linkHaar4D G Nc) :=
    integral_congr_ae (Filter.Eventually.of_forall fun V ↦
      exp_wilsonAction_add_polymerRem_stapled G hs a β b V)
  rw [h1]
  exact wilsonPartition4D_stapled_eq G hs a β

/-- **TV5 (`swapDefect4D_stapled_le_of_firstWeight`). ONE STAPLED BLOCK STEP IN THE KERNEL'S
    LETTERS.** The defect at the fine coupling `β` on the side `2 L` is at most the defect at
    the coarse coupling `b` on the side `L`, plus twice the kernel's mean at `b` of the
    half-box polymer remainder minus the kernel's mean at `b` of the full-box polymer
    remainder, plus a bound `v` of the variance of the half-box remainder along the tilt. -/
theorem swapDefect4D_stapled_le_of_firstWeight {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {β b : ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b) {L : ℕ} [NeZero L] {v : ℝ}
    (hv : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      expVar G (fun V ↦ wilsonAction4D s b V + τ *
          polymerRem G
            (stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) s a) s β b V)
        (polymerRem G
          (stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) s a) s β b) ≤ v) :
    swapDefect4D G s β (2 * L) ≤ swapDefect4D G s b L +
      (2 * ymExpect4D G s b (boxHalf4D L)
          (polymerRem G
            (stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) s a) s β b) -
        ymExpect4D G s b (boxFull4D L)
          (polymerRem G
            (stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) s a) s β b)) +
      v := by
  have hRh := (exp_polymerRem_stapled G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L)
    hs a β b).1
  have hRf := (exp_polymerRem_stapled G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L)
    hs a β b).1
  have hSh : Continuous fun V : Link4D (boxHalf4D L) → G ↦ wilsonAction4D s b V :=
    continuous_wilsonAction4D_tilt G hs b
  have hSf : Continuous fun V : Link4D (boxFull4D L) → G ↦ wilsonAction4D s b V :=
    continuous_wilsonAction4D_tilt G hs b
  have key := logPairDefect_tilt_le G hSh hRh hSf hRf hv
  rw [tiltPairSlope_zero] at key
  have e1 : logPairDefect G
      (fun V : Link4D (boxHalf4D L) → G ↦ wilsonAction4D s b V +
        polymerRem G
          (stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) s a) s β b V)
      (fun V : Link4D (boxFull4D L) → G ↦ wilsonAction4D s b V +
        polymerRem G
          (stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) s a) s β b V) =
      swapDefect4D G s β (2 * L) := by
    have h2 : logPairDefect G
        (fun V : Link4D (boxHalf4D L) → G ↦ wilsonAction4D s b V +
          polymerRem G
            (stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) s a) s β b V)
        (fun V : Link4D (boxFull4D L) → G ↦ wilsonAction4D s b V +
          polymerRem G
            (stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) s a) s β b V) =
        2 * Real.log (expZ G
          (fun V : Link4D (boxHalf4D L) → G ↦ wilsonAction4D s b V +
            polymerRem G
              (stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) s a)
              s β b V)) -
          Real.log (expZ G
            (fun V : Link4D (boxFull4D L) → G ↦ wilsonAction4D s b V +
              polymerRem G
                (stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) s a)
                s β b V)) := rfl
    have h3 : pairDefect G (wilsonPair G hs β (2 * L)) =
        2 * Real.log (wilsonPartition4D G s β (boxHalf4D (2 * L))) -
          Real.log (wilsonPartition4D G s β (boxFull4D (2 * L))) := rfl
    rw [h2,
      expZ_wilsonAction_add_polymerRem_stapled G (Nf := boxHalf4D (2 * L))
        (Nc := boxHalf4D L) hs a β b,
      expZ_wilsonAction_add_polymerRem_stapled G (Nf := boxFull4D (2 * L))
        (Nc := boxFull4D L) hs a β b, ← h3]
    exact pairDefect_wilsonPair G hs hβ (2 * L)
  have e0 : logPairDefect G
      (fun V : Link4D (boxHalf4D L) → G ↦ wilsonAction4D s b V)
      (fun V : Link4D (boxFull4D L) → G ↦ wilsonAction4D s b V) = swapDefect4D G s b L :=
    pairDefect_wilsonPair G hs hb L
  rw [e1, e0] at key
  exact key

/-! ## Part 6. TV6: the step of an observable, exact -/

/-- A tilted mean is a continuous function of the tilt. -/
theorem continuous_expMean_tilt {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {S R F : (Link4D N → G) → ℝ} (hS : Continuous S) (hR : Continuous R)
    (hF : Continuous F) : Continuous fun t : ℝ ↦ expMean G (fun V ↦ S V + t * R V) F :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_expMean_tilt G hS hR hF t).continuousAt

/-- A tilted covariance is a continuous function of the tilt. -/
theorem continuous_expCov_tilt {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {S R F : (Link4D N → G) → ℝ} (hS : Continuous S) (hR : Continuous R)
    (hF : Continuous F) : Continuous fun t : ℝ ↦ expCov G (fun V ↦ S V + t * R V) F R := by
  have h : Continuous fun t : ℝ ↦
      expMean G (fun V ↦ S V + t * R V) (fun V ↦ F V * R V) -
        expMean G (fun V ↦ S V + t * R V) F * expMean G (fun V ↦ S V + t * R V) R :=
    (continuous_expMean_tilt G hS hR (hF.mul hR)).sub
      ((continuous_expMean_tilt G hS hR hF).mul (continuous_expMean_tilt G hS hR hR))
  exact h

/-- **TV6 (`expMean_tilt_one_sub_zero`).** The mean of `F` under `exp (S + R)` minus its mean
    under `exp S` is the integral over the tilt of the covariance of `F` and `R`. -/
theorem expMean_tilt_one_sub_zero {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {S R F : (Link4D N → G) → ℝ} (hS : Continuous S) (hR : Continuous R)
    (hF : Continuous F) :
    expMean G (fun V ↦ S V + R V) F - expMean G S F =
      ∫ t in (0 : ℝ)..1, expCov G (fun V ↦ S V + t * R V) F R := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ expMean G (fun V ↦ S V + t * R V) F)
    (f' := fun t : ℝ ↦ expCov G (fun V ↦ S V + t * R V) F R) (a := 0) (b := 1)
    (fun x _ ↦ hasDerivAt_expMean_tilt G hS hR hF x)
    ((continuous_expCov_tilt G hS hR hF).intervalIntegrable 0 1)
  have e1 : (fun V : Link4D N → G ↦ S V + 1 * R V) = fun V ↦ S V + R V :=
    funext fun V ↦ by rw [one_mul]
  have e0 : (fun V : Link4D N → G ↦ S V + 0 * R V) = S :=
    funext fun V ↦ by rw [zero_mul, add_zero]
  have h' : (∫ t in (0 : ℝ)..1, expCov G (fun V ↦ S V + t * R V) F R) =
      expMean G (fun V ↦ S V + 1 * R V) F - expMean G (fun V ↦ S V + 0 * R V) F := h
  rw [e1, e0] at h'
  exact h'.symm

/-- The fibre mean of a continuous observable under the stapled kernel is a continuous function
    of the coarse configuration. -/
theorem continuous_condFluctExpect {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {F : (Link4D Nf → G) → ℝ} (hF : Continuous F) :
    Continuous (condFluctExpect G (Nf := Nf) (Nc := Nc) s a β F) := by
  have hnum : Continuous fun V : Link4D Nc → G ↦
      ∫ U : Link4D Nf → G, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
        (wilsonBoltzmann4D s β U * F U) ∂(linkHaar4D G Nf) :=
    continuous_blockWeight G (continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a)
      ((continuous_wilsonBoltzmann4D G hs β).mul hF)
  have heq : (fun V : Link4D Nc → G ↦
      ∫ U : Link4D Nf → G, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
        wilsonBoltzmann4D s β U * F U ∂(linkHaar4D G Nf)) =
      fun V ↦ ∫ U : Link4D Nf → G, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
        (wilsonBoltzmann4D s β U * F U) ∂(linkHaar4D G Nf) :=
    funext fun V ↦ integral_congr_ae (Filter.Eventually.of_forall fun U ↦ mul_assoc _ _ _)
  have hnum' : Continuous fun V : Link4D Nc → G ↦
      ∫ U : Link4D Nf → G, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
        wilsonBoltzmann4D s β U * F U ∂(linkHaar4D G Nf) := by
    rw [heq]
    exact hnum
  have hden : Continuous fun V : Link4D Nc → G ↦
      coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V :=
    Aperanton.PolymerSoftBlockAndCovariantWalsh4D.continuous_coarseBoltzmann4D G
      (continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a) hs β
  unfold condFluctExpect
  exact hnum'.div hden fun V ↦ (coarseBoltzmann4D_stapled_pos G hs a β V).ne'

/-- **TV6 (`ymExpect4D_stapled_eq_expMean_tilt_one`).** The fine mean of `F` at `β` is the mean
    of its fibre mean under Wilson's weight at `b` tilted by the whole polymer remainder. -/
theorem ymExpect4D_stapled_eq_expMean_tilt_one {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) (a β b : ℝ)
    {F : (Link4D Nf → G) → ℝ} (hF : Continuous F) :
    ymExpect4D G s β Nf F =
      expMean G (fun V : Link4D Nc → G ↦ wilsonAction4D s b V +
          polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b V)
        (condFluctExpect G (Nf := Nf) (Nc := Nc) s a β F) := by
  have hnum : (∫ V : Link4D Nc → G,
      Real.exp (wilsonAction4D s b V +
        polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b V) *
        condFluctExpect G (Nf := Nf) (Nc := Nc) s a β F V ∂(linkHaar4D G Nc)) =
      ∫ V : Link4D Nc → G,
        coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V *
          condFluctExpect G (Nf := Nf) (Nc := Nc) s a β F V ∂(linkHaar4D G Nc) :=
    integral_congr_ae (Filter.Eventually.of_forall fun V ↦
      congrArg (fun x : ℝ ↦ x * condFluctExpect G (Nf := Nf) (Nc := Nc) s a β F V)
        (exp_wilsonAction_add_polymerRem_stapled G hs a β b V))
  have h3 : expMean G (fun V : Link4D Nc → G ↦ wilsonAction4D s b V +
        polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b V)
      (condFluctExpect G (Nf := Nf) (Nc := Nc) s a β F) =
      (∫ V : Link4D Nc → G,
        Real.exp (wilsonAction4D s b V +
          polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b V) *
          condFluctExpect G (Nf := Nf) (Nc := Nc) s a β F V ∂(linkHaar4D G Nc)) /
        expZ G (fun V : Link4D Nc → G ↦ wilsonAction4D s b V +
          polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b V) := rfl
  rw [h3, hnum, expZ_wilsonAction_add_polymerRem_stapled G hs a β b]
  exact Aperanton.GaugeInvCompositeOpRG4D.ymExpect4D_stapled_tower_eq G hs a β hF

/-- **TV6 (`ymExpect4D_stapled_sub_coarse_eq_integral_expCov`). THE BLOCK STEP OF AN
    OBSERVABLE, EXACT.** For a continuous observable `F` on the fine box: its mean at the fine
    coupling `β`, minus the mean at the coarse coupling `b` on the coarse box of its fibre mean
    under the stapled kernel, is the integral over the tilt `t ∈ [0, 1]` of the covariance of
    the fibre mean and the polymer remainder under Wilson's weight at `b` tilted by `t` times
    the remainder. No bound of the right side is proved here. -/
theorem ymExpect4D_stapled_sub_coarse_eq_integral_expCov {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) (a β b : ℝ)
    {F : (Link4D Nf → G) → ℝ} (hF : Continuous F) :
    ymExpect4D G s β Nf F -
        ymExpect4D G s b Nc (condFluctExpect G (Nf := Nf) (Nc := Nc) s a β F) =
      ∫ t in (0 : ℝ)..1,
        expCov G (fun V : Link4D Nc → G ↦ wilsonAction4D s b V + t *
            polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b V)
          (condFluctExpect G (Nf := Nf) (Nc := Nc) s a β F)
          (polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b) := by
  have hR := (exp_polymerRem_stapled G (Nf := Nf) (Nc := Nc) hs a β b).1
  have hFb := continuous_condFluctExpect G (Nf := Nf) (Nc := Nc) hs a β hF
  have hS : Continuous fun V : Link4D Nc → G ↦ wilsonAction4D s b V :=
    continuous_wilsonAction4D_tilt G hs b
  have h := expMean_tilt_one_sub_zero G hS hR hFb
  rw [ymExpect4D_stapled_eq_expMean_tilt_one G (Nc := Nc) hs a β b hF]
  exact h

/-- **TV6 (`abs_ymExpect4D_stapled_sub_coarse_le`).** If the covariance of the row before is at
    most `ε` in absolute value at every tilt of `[0, 1]`, the fine mean of `F` at `β` and the
    coarse mean at `b` of its fibre mean differ by at most `ε`. -/
theorem abs_ymExpect4D_stapled_sub_coarse_le {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) (a β b : ℝ)
    {F : (Link4D Nf → G) → ℝ} (hF : Continuous F) {ε : ℝ}
    (hcov : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |expCov G (fun V : Link4D Nc → G ↦ wilsonAction4D s b V + t *
            polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b V)
          (condFluctExpect G (Nf := Nf) (Nc := Nc) s a β F)
          (polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b)| ≤ ε) :
    |ymExpect4D G s β Nf F -
        ymExpect4D G s b Nc (condFluctExpect G (Nf := Nf) (Nc := Nc) s a β F)| ≤ ε := by
  rw [ymExpect4D_stapled_sub_coarse_eq_integral_expCov G hs a β b hF]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := ε)
    (f := fun t : ℝ ↦ expCov G (fun V : Link4D Nc → G ↦ wilsonAction4D s b V + t *
        polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b V)
      (condFluctExpect G (Nf := Nf) (Nc := Nc) s a β F)
      (polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b))
    (fun t ht ↦ by
      rw [Set.uIoc_of_le zero_le_one] at ht
      exact hcov t ⟨ht.1.le, ht.2⟩)
  rw [sub_zero, abs_one, mul_one] at h
  exact h

end

end Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D
