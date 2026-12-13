/-
  Aperanton/SwapDefectSlope4D.lean -- ΚΛΙΤΥΣ (`klitys`): THE SLOPE OF THE SWAP DEFECT IN THE
    COUPLING, AT THE BAR.  Lane A15 of 2026-11-15.

  Serves: `DOCS/III-KLITYS-THE-SLOPE-OF-THE-SWAP-DEFECT.md`.

  `A(β, N) = swapDefect4D G s β N = 2 log Z(β; N, 2N, 2N, 2N) - log Z(β; 2N, 2N, 2N, 2N)`;
  `S = plaqSum s` is the sum of the plaquette values of a configuration; `E` is the tree's Wilson
  expectation `ymExpect4D`; `lastCold N` is the last cold coupling of `LastColdCoupling.lean`.

  WHAT IT PROVES.
    A. THE SLOPE (every compact group, every continuous plaquette function):
       `hasDerivAt_wilsonPartition4D`, `hasDerivAt_log_wilsonPartition4D` (`d/dβ log Z = E_β[S]`),
       `hasDerivAt_swapDefect4D`: at `β > 0`, `L > 0` the swap defect has the derivative
       `defectSlope s β L = 2 E_half[S] - E_full[S]`.
    B. `log_wilsonPartition4D_tangent` (`log Z(β') ≥ log Z(β) + (β' - β) E_β[S]`),
       `ymExpect4D_plaqSum_mono` (the mean action does not decrease with the coupling),
       `ymExpect4D_plaqSum_nonneg_of_mean_zero`, `abs_ymExpect4D_plaqSum_le`.
    C. BOUNDS OF THE SLOPE.  `carrier_abs_defectSlope_le`: `|A'| ≤ 96 d L⁴` at `β ≥ 0` for a gauge
       carrier.  `defectSlope_le_window`, `defectSlope_ge_window` (every continuous unitary
       representation): for `0 < t ≤ β`
         `A'(β) ≤ A(β)/t + 2 (E_half,β[S] - E_half,β-t[S])`,
       and for `0 ≤ β`, `0 < t`
         `A'(β) ≥ -A(β)/t - 2 (E_half,β+t[S] - E_half,β[S])`.
    D. THE DOUBLING LAW ABOVE THE BAR OF `InterfaceICrit`.  `swapDefect4D_doubling_sharp`: the
       defect of the side `2N` is at most the seven-line map `F_4d_sharp` of the defect of the side
       `N` whenever the envelope `q0_4d` is at most `log 2`; `bar_seventy_five`: for `0 ≤ A ≤ 1/75`
       the envelope is at most `2/5` and `F_4d_sharp A ≤ 1/80`;
       `swapDefect4D_double_of_le_seventy_five`: `A β N ≤ 1/75` gives `A β (2N) ≤ 1/80`.
       (`InterfaceICrit.hdoub` states the consequence at the bar `1/80` only.)
       `defect_ge_of_hot_above_double`, `exists_defectSlope_ge_of_cold_below_hot_above` (every
       compact group): if the side `N` is cold at `b₁ > 0` and the side `2N` is hot at every
       coupling above `b > b₁`, the slope of the side `N` is at least `1/(1200 (b - b₁))`
       somewhere in between.  Where cold and hot couplings pinch, the slope is unbounded.
    E. WILSON'S SU(2) THEORY.  `su2_swapDefect_hasDerivAt_expectations` (the slope identity on
       the crown's carrier); `su2_abs_slope_le` (`|A'| ≤ 192 N⁴`); `su2Slope_le_window`,
       `su2Slope_ge_window`; two CONDITIONAL bounds whose hypotheses are NOT proved:
       `su2Slope_le_of_specific_heat` (a Lipschitz bound `48 χ N⁴` of the half box's mean action
       gives `A' ≤ sqrt(384 χ N⁴ A)`: order `N²`) and `su2Slope_le_of_slope_modulus` (a one-sided
       modulus `K t` of the slope itself gives `A' ≤ A/t + K t`: free of the side when `K` is);
       THE REDUCTION: `lastCold_add_le_double` (`A(lastCold N + δ, N) ≤ 1/75` gives
       `lastCold N + δ ≤ lastCold (2N)`), `lastCold_double_of_slope`, `lastCold_double_of_deriv_le`,
       `lastCold_double_of_slope_side_two` (the form that uses `hdoub` only),
       `lastCold_dyadic_ge`, `lastCold_dyadic_tendsto_of_slopes` (a slope bound `C k` at the side
       `2^k M` with divergent `Σ 1/C k` gives unbounded last cold couplings, no rate),
       `lastCold_dyadic_le_rung`, `lastCold_rung_ge_linear`,
       `coldWithARate_of_dyadic_gain`, `coldWithARate_of_bar_above`,
       `coldWithARate_of_slope_at_bar`, `coldWithARate_of_deriv_at_bar`,
       `coldWithARate_of_slope_side_two`: a term of `ColdWithARate` FROM A HYPOTHESIS.
       THE HYPOTHESIS IS NECESSARY IN THE MEAN: `bar_le_defect_at_lastCold_double`
       (`1/75 ≤ A(lastCold (2N), N)`), `exists_slope_ge_of_gain`; with the proved slope bound,
       `lastCold_double_gain_slope` (`lastCold N + 1/(230400 N⁴) ≤ lastCold (2N)`).
    F. THE SIGN.  `su2Slope_lastCold_nonneg`: the slope is nonnegative at the last cold coupling;
       `su2Slope_nonneg_at_last_crossing`, `su2Slope_nonneg_at_first_crossing`: at the last and at
       the first crossing of every level `a > 0`, at every side;
       `su2Slope_pos_beyond`: beyond every coupling there is a coupling of positive slope.

  WHAT WAS ON THE PAGE BEFORE.  The identity of part A (the derivative as a difference of two mean
  actions, "the action defect"), the lemma that a one-sided bound of it on cold boxes carries
  coldness along the coupling, the count of its trivial bound, and the tests of that hypothesis
  are desk proofs of 69.25 and 69.26 of `DOCS/III-THE-CROSSING-CAMPAIGN-OF-THE-YANG-MILLS-GAP.md`
  (2026-11-11 to 13), not in the kernel there.  The convexity of `log Z` in the coupling was
  used on paper by lane A2 (the defect between two cold couplings), and the bound of the slope
  by a second derivative by lane A1 (its notes).  This module puts the identity, the lemma and
  the count in the kernel on the tree's own definitions.  Built here and not found elsewhere in
  the tree: the doubling law above the bar (part D), the forms in `lastCold` with the term of
  `ColdWithARate`, the necessity of the hypothesis for every group, the window bounds as
  stated, the factor two of the trivial bound (the mean plaquette is nonnegative), and the sign
  at the crossings.  The tools are classical: `W = 0`.

  WHAT IT REFUSES.  THE REDUCTION IS NOT A RESULT ABOUT THE GAP: no term of `ColdWithARate` is
  constructed without a hypothesis, and the hypothesis (a bound of the slope above the last cold
  coupling that does not grow with the side) is NOT proved here or anywhere in the tree.  The only
  unconditional bound of the slope in this module is of the order `N⁴` (`192 N⁴`, against lane
  A1's Lipschitz constant `384 N⁴`: a constant, not a power).  Parts A, B, C, D and the sign hold
  for every compact group or every gauge carrier, in every phase: they cannot distinguish Wilson's
  SU(2) theory from a theory whose last cold coupling stays bounded, so they cannot give the rate.
  A sign of the slope on an interval is not proved.  A bound of the slope is one route to the
  rate and not the sharp one: by 69.25 a pointwise bound through the doubling law gives a rate
  far below the true one, and by 69.26 (the bracket of 2026-11-13) a floor on the levels gives a
  cold side with no bound of a derivative and does not bound the slope at a first cold side.

  Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/
import Aperanton.LastColdAnchors
import Aperanton.WilsonTimeSymmetries4D

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.setOption false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Aperanton.Klitys

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D

noncomputable section

/-! ## Part A. The derivative of the partition function and of the swap defect in the coupling -/

/-- The sum of the plaquette values of a configuration (the action at the coupling one). -/
def plaqSum {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ)
    (U : Link4D N → G) : ℝ :=
  ∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)

lemma wilsonBoltzmann4D_eq_exp_plaqSum {G : Type*} [Group G] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (s : G → ℝ) (β : ℝ) (U : Link4D N → G) :
    wilsonBoltzmann4D s β U = Real.exp (β * plaqSum s U) := rfl

section General

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

lemma continuous_plaqSum {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) :
    Continuous (plaqSum s : (Link4D N → G) → ℝ) :=
  continuous_finsetSum _ fun p _ ↦ hs.comp (continuous_plaquetteHolonomy4D G p)

lemma abs_plaqSum_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} {B : ℝ}
    (hB : ∀ u : G, |s u| ≤ B) (U : Link4D N → G) :
    |plaqSum s U| ≤ (6 * ∏ μ : Fin 4, (N μ : ℝ)) * B := by
  have hcard : (Fintype.card (Plaquette4D N) : ℝ) = 6 * ∏ μ : Fin 4, (N μ : ℝ) := by
    rw [card_plaquette4D]
    push_cast
    rfl
  calc |plaqSum s U| ≤ ∑ p : Plaquette4D N, |s (plaquetteHolonomy4D U p)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : Plaquette4D N, B := Finset.sum_le_sum fun p _ ↦ hB _
    _ = (6 * ∏ μ : Fin 4, (N μ : ℝ)) * B := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]

/-- **The partition function is differentiable in the coupling**, with the derivative
    `∫ e^{β S} S`. -/
theorem hasDerivAt_wilsonPartition4D {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    HasDerivAt (fun b : ℝ ↦ wilsonPartition4D G s b N)
      (∫ U : Link4D N → G, wilsonBoltzmann4D s β U * plaqSum s U ∂(linkHaar4D G N)) β := by
  have hSc : Continuous (plaqSum s : (Link4D N → G) → ℝ) := continuous_plaqSum hs
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ U : Link4D N → G, |plaqSum s U| ≤ B := by
    obtain ⟨C, hC⟩ := (isCompact_univ (X := G)).exists_bound_of_continuousOn hs.continuousOn
    exact ⟨_, abs_plaqSum_le (B := C) fun u ↦ by simpa using hC u (Set.mem_univ u)⟩
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB (fun _ ↦ 1))
  have h_bound : ∀ᵐ U ∂(linkHaar4D G N), ∀ b ∈ Metric.ball β 1,
      ‖wilsonBoltzmann4D s b U * plaqSum s U‖ ≤ Real.exp ((|β| + 1) * B) * B := by
    refine Filter.Eventually.of_forall fun U b hb ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at hb
    have hb1 : |b| ≤ |β| + 1 := by
      have := abs_sub_abs_le_abs_sub b β
      linarith
    have hSU := hB U
    have hexp : wilsonBoltzmann4D s b U ≤ Real.exp ((|β| + 1) * B) := by
      rw [wilsonBoltzmann4D_eq_exp_plaqSum]
      apply Real.exp_le_exp.mpr
      calc b * plaqSum s U ≤ |b * plaqSum s U| := le_abs_self _
        _ = |b| * |plaqSum s U| := abs_mul _ _
        _ ≤ (|β| + 1) * B := mul_le_mul hb1 hSU (abs_nonneg _) (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonBoltzmann4D_pos s b U)]
    exact mul_le_mul hexp hSU (abs_nonneg _) (Real.exp_pos _).le
  have h_diff : ∀ᵐ U ∂(linkHaar4D G N), ∀ b ∈ Metric.ball β 1,
      HasDerivAt (fun b' : ℝ ↦ wilsonBoltzmann4D s b' U)
        (wilsonBoltzmann4D s b U * plaqSum s U) b := by
    refine Filter.Eventually.of_forall fun U b _ ↦ ?_
    have h1 : HasDerivAt (fun b' : ℝ ↦ b' * plaqSum s U) (plaqSum s U) b := by
      simpa using (hasDerivAt_id b).mul_const (plaqSum s U)
    exact h1.exp
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := linkHaar4D G N) (F := fun (b : ℝ) (U : Link4D N → G) ↦ wilsonBoltzmann4D s b U)
    (F' := fun (b : ℝ) (U : Link4D N → G) ↦ wilsonBoltzmann4D s b U * plaqSum s U)
    (x₀ := β) (bound := fun _ ↦ Real.exp ((|β| + 1) * B) * B)
    (Metric.ball_mem_nhds β one_pos)
    (Filter.Eventually.of_forall fun b ↦
      (continuous_wilsonBoltzmann4D G (N := N) hs b).aestronglyMeasurable)
    (integrable_continuous_linkHaar4D G (continuous_wilsonBoltzmann4D G (N := N) hs β))
    ((continuous_wilsonBoltzmann4D G (N := N) hs β).mul hSc).aestronglyMeasurable
    h_bound (integrable_const _) h_diff
  exact key.2

/-- **The logarithm of the partition function is differentiable in the coupling; its derivative
    is the Wilson expectation of the action sum.** -/
theorem hasDerivAt_log_wilsonPartition4D {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    HasDerivAt (fun b : ℝ ↦ Real.log (wilsonPartition4D G s b N))
      (ymExpect4D G s β N (plaqSum s)) β :=
  (hasDerivAt_wilsonPartition4D hs β N).log (wilsonPartition4D_pos G hs β N).ne'

/-- The mean action of the half box `(L, 2L, 2L, 2L)`: `E_half[S]` (`0` at the side `0`). -/
def meanActionHalf (s : G → ℝ) (β : ℝ) (L : ℕ) : ℝ :=
  if hL : 0 < L then
    letI : NeZero L := ⟨hL.ne'⟩
    ymExpect4D G s β (boxHalf4D L) (plaqSum s)
  else 0

/-- The mean action of the full box `(2L, 2L, 2L, 2L)`: `E_full[S]` (`0` at the side `0`). -/
def meanActionFull (s : G → ℝ) (β : ℝ) (L : ℕ) : ℝ :=
  if hL : 0 < L then
    letI : NeZero L := ⟨hL.ne'⟩
    ymExpect4D G s β (boxFull4D L) (plaqSum s)
  else 0

/-- The slope of the swap defect: twice the mean action of the half box minus the mean action
    of the full box. -/
def defectSlope (s : G → ℝ) (β : ℝ) (L : ℕ) : ℝ :=
  2 * meanActionHalf s β L - meanActionFull s β L

lemma meanActionHalf_of_pos (s : G → ℝ) (β : ℝ) {L : ℕ} (hL : 0 < L) :
    letI : NeZero L := ⟨hL.ne'⟩
    meanActionHalf s β L = ymExpect4D G s β (boxHalf4D L) (plaqSum s) := by
  unfold meanActionHalf
  simp [hL]

lemma meanActionFull_of_pos (s : G → ℝ) (β : ℝ) {L : ℕ} (hL : 0 < L) :
    letI : NeZero L := ⟨hL.ne'⟩
    meanActionFull s β L = ymExpect4D G s β (boxFull4D L) (plaqSum s) := by
  unfold meanActionFull
  simp [hL]

lemma meanActionHalf_side_zero (s : G → ℝ) (β : ℝ) : meanActionHalf s β 0 = 0 := by
  simp [meanActionHalf]

lemma meanActionFull_side_zero (s : G → ℝ) (β : ℝ) : meanActionFull s β 0 = 0 := by
  simp [meanActionFull]

/-- **THE SLOPE OF THE SWAP DEFECT.**  At a positive coupling and a positive side the swap defect
    is differentiable in the coupling and its derivative is `2 E_half[S] - E_full[S]`. -/
theorem hasDerivAt_swapDefect4D {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 < β)
    {L : ℕ} (hL : 0 < L) :
    HasDerivAt (fun b : ℝ ↦ swapDefect4D G s b L) (defectSlope s β L) β := by
  have : NeZero L := ⟨hL.ne'⟩
  unfold defectSlope
  rw [meanActionHalf_of_pos s β hL, meanActionFull_of_pos s β hL]
  have h1 := (hasDerivAt_log_wilsonPartition4D hs β (boxHalf4D L)).const_mul 2
  have h2 := hasDerivAt_log_wilsonPartition4D hs β (boxFull4D L)
  refine (h1.sub h2).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hβ] with b hb
  exact swapDefect4D_of_nonneg G s hb.le hL

/-! ## Part B. The tangent line of `log Z`, and the mean action -/

lemma integral_boltzmann_mul_plaqSum {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * plaqSum s U ∂(linkHaar4D G N) =
      ymExpect4D G s β N (plaqSum s) * wilsonPartition4D G s β N := by
  unfold ymExpect4D
  rw [div_mul_cancel₀ _ (wilsonPartition4D_pos G hs β N).ne']

/-- **The tangent line.**  `log Z(β') ≥ log Z(β) + (β' - β) E_β[S]` for all couplings. -/
theorem log_wilsonPartition4D_tangent {s : G → ℝ} (hs : Continuous s) (β β' : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    Real.log (wilsonPartition4D G s β N) + (β' - β) * ymExpect4D G s β N (plaqSum s) ≤
      Real.log (wilsonPartition4D G s β' N) := by
  have hZ := wilsonPartition4D_pos G hs β N
  have hSc : Continuous (plaqSum s : (Link4D N → G) → ℝ) := continuous_plaqSum hs
  have hcB := continuous_wilsonBoltzmann4D G (N := N) hs β
  have hintA : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G hcB
  have hintB : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * plaqSum s U)
      (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G (hcB.mul hSc)
  have hint' : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β' U) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G (continuous_wilsonBoltzmann4D G (N := N) hs β')
  have hI1 : ∫ U : Link4D N → G, wilsonBoltzmann4D s β U ∂(linkHaar4D G N) =
      wilsonPartition4D G s β N := rfl
  have hI' : ∫ U : Link4D N → G, wilsonBoltzmann4D s β' U ∂(linkHaar4D G N) =
      wilsonPartition4D G s β' N := rfl
  have hI2 := integral_boltzmann_mul_plaqSum hs β N
  generalize ymExpect4D G s β N (plaqSum s) = m at hI2 ⊢
  have hcalc : ∫ U : Link4D N → G, ((1 - (β' - β) * m) * wilsonBoltzmann4D s β U +
        (β' - β) * (wilsonBoltzmann4D s β U * plaqSum s U)) ∂(linkHaar4D G N) =
      wilsonPartition4D G s β N := by
    rw [integral_add (hintA.const_mul _) (hintB.const_mul _), integral_const_mul,
      integral_const_mul, hI1, hI2]
    ring
  have hintC : Integrable (fun U : Link4D N → G ↦ (1 - (β' - β) * m) * wilsonBoltzmann4D s β U +
        (β' - β) * (wilsonBoltzmann4D s β U * plaqSum s U)) (linkHaar4D G N) :=
    (hintA.const_mul _).add (hintB.const_mul _)
  have hptwise : ∀ U : Link4D N → G,
      Real.exp ((β' - β) * m) * ((1 - (β' - β) * m) * wilsonBoltzmann4D s β U +
          (β' - β) * (wilsonBoltzmann4D s β U * plaqSum s U)) ≤ wilsonBoltzmann4D s β' U := by
    intro U
    have h1 := Real.add_one_le_exp ((β' - β) * (plaqSum s U - m))
    have h2 : wilsonBoltzmann4D s β' U =
        Real.exp ((β' - β) * m) * (wilsonBoltzmann4D s β U *
          Real.exp ((β' - β) * (plaqSum s U - m))) := by
      rw [wilsonBoltzmann4D_eq_exp_plaqSum, wilsonBoltzmann4D_eq_exp_plaqSum, ← Real.exp_add,
        ← Real.exp_add]
      congr 1
      ring
    rw [h2]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h3 : (1 - (β' - β) * m) * wilsonBoltzmann4D s β U +
          (β' - β) * (wilsonBoltzmann4D s β U * plaqSum s U) =
        wilsonBoltzmann4D s β U * ((β' - β) * (plaqSum s U - m) + 1) := by ring
    rw [h3]
    exact mul_le_mul_of_nonneg_left h1 (wilsonBoltzmann4D_pos s β U).le
  have hmono := integral_mono (hintC.const_mul (Real.exp ((β' - β) * m))) hint' hptwise
  rw [integral_const_mul, hcalc, hI'] at hmono
  have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hZ) hmono
  rw [Real.log_mul (Real.exp_pos _).ne' hZ.ne', Real.log_exp] at hlog
  linarith

/-- **The mean action does not decrease with the coupling.** -/
theorem ymExpect4D_plaqSum_mono {s : G → ℝ} (hs : Continuous s) {β β' : ℝ} (h : β ≤ β')
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    ymExpect4D G s β N (plaqSum s) ≤ ymExpect4D G s β' N (plaqSum s) := by
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  have h1 := log_wilsonPartition4D_tangent hs β β' N
  have h2 := log_wilsonPartition4D_tangent hs β' β N
  have e : (β - β') * ymExpect4D G s β' N (plaqSum s) =
      -((β' - β) * ymExpect4D G s β' N (plaqSum s)) := by ring
  rw [e] at h2
  have h3 : (β' - β) * ymExpect4D G s β N (plaqSum s) ≤
      (β' - β) * ymExpect4D G s β' N (plaqSum s) := by linarith
  exact le_of_mul_le_mul_left h3 (sub_pos.mpr hlt)

lemma ymExpect4D_zero_coupling (s : G → ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (F : (Link4D N → G) → ℝ) :
    ymExpect4D G s 0 N F = ∫ U : Link4D N → G, F U ∂(linkHaar4D G N) := by
  unfold ymExpect4D
  simp

/-- With vanishing plaquette means the mean action is nonnegative at every `β ≥ 0`. -/
theorem ymExpect4D_plaqSum_nonneg_of_mean_zero {s : G → ℝ} (hs : Continuous s)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (hmean : ∀ p : Plaquette4D N,
      ∫ U : Link4D N → G, s (plaquetteHolonomy4D U p) ∂(linkHaar4D G N) = 0)
    {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ ymExpect4D G s β N (plaqSum s) := by
  have h0 : ymExpect4D G s 0 N (plaqSum s) = 0 := by
    rw [ymExpect4D_zero_coupling]
    exact Aperanton.Psychrotes.integral_action_eq_zero_of_mean_zero hs N hmean
  have h := ymExpect4D_plaqSum_mono hs hβ N
  linarith

/-- The mean action is at most `B` times the number of plaquettes in absolute value. -/
theorem abs_ymExpect4D_plaqSum_le {s : G → ℝ} (hs : Continuous s) {B : ℝ}
    (hB : ∀ u : G, |s u| ≤ B) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    |ymExpect4D G s β N (plaqSum s)| ≤ (6 * ∏ μ : Fin 4, (N μ : ℝ)) * B :=
  Aperanton.WilsonTimeSymmetries4D.abs_ymExpect4D_le G hs β N (continuous_plaqSum hs)
    (abs_plaqSum_le hB)

/-- The mean action of the half box does not decrease with the coupling. -/
theorem meanActionHalf_mono {s : G → ℝ} (hs : Continuous s) {β β' : ℝ} (h : β ≤ β') (L : ℕ) :
    meanActionHalf s β L ≤ meanActionHalf s β' L := by
  by_cases hL : 0 < L
  · have : NeZero L := ⟨hL.ne'⟩
    rw [meanActionHalf_of_pos s β hL, meanActionHalf_of_pos s β' hL]
    exact ymExpect4D_plaqSum_mono hs h (boxHalf4D L)
  · have hL0 : L = 0 := by omega
    subst hL0
    simp [meanActionHalf]

/-- The mean action of the full box does not decrease with the coupling. -/
theorem meanActionFull_mono {s : G → ℝ} (hs : Continuous s) {β β' : ℝ} (h : β ≤ β') (L : ℕ) :
    meanActionFull s β L ≤ meanActionFull s β' L := by
  by_cases hL : 0 < L
  · have : NeZero L := ⟨hL.ne'⟩
    rw [meanActionFull_of_pos s β hL, meanActionFull_of_pos s β' hL]
    exact ymExpect4D_plaqSum_mono hs h (boxFull4D L)
  · have hL0 : L = 0 := by omega
    subst hL0
    simp [meanActionFull]

end General

/-! ## Part C. Bounds of the slope -/

/-- The algebra of the upper window bound. -/
lemma window_algebra_upper {t a a' b b' Eh Eh' Ef : ℝ} (ht : 0 < t)
    (h1 : b + (-t) * Ef ≤ b') (h2 : a' + t * Eh' ≤ a) (hA : 0 ≤ 2 * a' - b') :
    2 * Eh - Ef ≤ (2 * a - b) / t + 2 * (Eh - Eh') := by
  have key : t * (2 * Eh' - Ef) ≤ 2 * a - b := by nlinarith
  have hdiv : 2 * Eh' - Ef ≤ (2 * a - b) / t := by
    rw [le_div_iff₀ ht]
    linarith
  linarith

/-- The algebra of the lower window bound. -/
lemma window_algebra_lower {t a a' b b' Eh Eh' Ef : ℝ} (ht : 0 < t)
    (h1 : b + t * Ef ≤ b') (h2 : a' + (-t) * Eh' ≤ a) (hA : 0 ≤ 2 * a' - b') :
    -((2 * a - b) / t) - 2 * (Eh' - Eh) ≤ 2 * Eh - Ef := by
  have key : t * (Ef - 2 * Eh') ≤ 2 * a - b := by nlinarith
  have hdiv : Ef - 2 * Eh' ≤ (2 * a - b) / t := by
    rw [le_div_iff₀ ht]
    linarith
  linarith

section CharRep

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

/-- **THE UPPER WINDOW BOUND OF THE SLOPE.**  For `0 < t ≤ β`:
    `A'(β) ≤ A(β)/t + 2 (E_half,β[S] - E_half,β-t[S])`.  Only the tangent line of `log Z` and
    `A ≥ 0` at the coupling `β - t` are used. -/
theorem defectSlope_le_window (R : ContUnitaryRep G d) {β t : ℝ} (ht : 0 < t) (htβ : t ≤ β)
    (L : ℕ) :
    defectSlope (charPlaq G R) β L ≤ swapDefect4D G (charPlaq G R) β L / t +
      2 * (meanActionHalf (charPlaq G R) β L - meanActionHalf (charPlaq G R) (β - t) L) := by
  by_cases hL : 0 < L
  swap
  · have hL0 : L = 0 := by omega
    subst hL0
    simp [defectSlope, meanActionHalf, meanActionFull, swapDefect4D]
  have : NeZero L := ⟨hL.ne'⟩
  have hs := continuous_charPlaq G R
  have hβ0 : 0 ≤ β := le_trans ht.le htβ
  have hβt : 0 ≤ β - t := sub_nonneg.mpr htβ
  have hA : 0 ≤ swapDefect4D G (charPlaq G R) (β - t) L :=
    (interfaceICrit_swapDefect4D_char G R).hA_nonneg (β - t) L
  rw [swapDefect4D_of_nonneg G (charPlaq G R) hβt hL] at hA
  have h1 := log_wilsonPartition4D_tangent hs β (β - t) (boxFull4D L)
  have h2 := log_wilsonPartition4D_tangent hs (β - t) β (boxHalf4D L)
  have e1 : β - t - β = -t := by ring
  have e2 : β - (β - t) = t := by ring
  rw [e1] at h1
  rw [e2] at h2
  unfold defectSlope
  rw [meanActionHalf_of_pos _ β hL, meanActionHalf_of_pos _ (β - t) hL,
    meanActionFull_of_pos _ β hL, swapDefect4D_of_nonneg G (charPlaq G R) hβ0 hL]
  exact window_algebra_upper ht h1 h2 hA

/-- **THE LOWER WINDOW BOUND OF THE SLOPE.**  For `0 ≤ β` and `0 < t`:
    `A'(β) ≥ -A(β)/t - 2 (E_half,β+t[S] - E_half,β[S])`. -/
theorem defectSlope_ge_window (R : ContUnitaryRep G d) {β t : ℝ} (hβ0 : 0 ≤ β) (ht : 0 < t)
    (L : ℕ) :
    -(swapDefect4D G (charPlaq G R) β L / t) -
        2 * (meanActionHalf (charPlaq G R) (β + t) L - meanActionHalf (charPlaq G R) β L) ≤
      defectSlope (charPlaq G R) β L := by
  by_cases hL : 0 < L
  swap
  · have hL0 : L = 0 := by omega
    subst hL0
    simp [defectSlope, meanActionHalf, meanActionFull, swapDefect4D]
  have : NeZero L := ⟨hL.ne'⟩
  have hs := continuous_charPlaq G R
  have hβt : 0 ≤ β + t := by linarith
  have hA : 0 ≤ swapDefect4D G (charPlaq G R) (β + t) L :=
    (interfaceICrit_swapDefect4D_char G R).hA_nonneg (β + t) L
  rw [swapDefect4D_of_nonneg G (charPlaq G R) hβt hL] at hA
  have h1 := log_wilsonPartition4D_tangent hs β (β + t) (boxFull4D L)
  have h2 := log_wilsonPartition4D_tangent hs (β + t) β (boxHalf4D L)
  have e1 : β + t - β = t := by ring
  have e2 : β - (β + t) = -t := by ring
  rw [e1] at h1
  rw [e2] at h2
  unfold defectSlope
  rw [meanActionHalf_of_pos _ β hL, meanActionHalf_of_pos _ (β + t) hL,
    meanActionFull_of_pos _ β hL, swapDefect4D_of_nonneg G (charPlaq G R) hβ0 hL]
  exact window_algebra_lower ht h1 h2 hA

lemma boxHalf4D_prod (L : ℕ) : (∏ μ : Fin 4, (boxHalf4D L μ : ℝ)) = 8 * (L : ℝ) ^ 4 := by
  simp [Fin.prod_univ_four, boxHalf4D]
  ring

lemma boxFull4D_prod (L : ℕ) : (∏ μ : Fin 4, (boxFull4D L μ : ℝ)) = 16 * (L : ℝ) ^ 4 := by
  simp [Fin.prod_univ_four, boxFull4D]
  ring

/-- For a gauge carrier the mean action of the half box is nonnegative at `β ≥ 0`. -/
theorem carrier_meanActionHalf_nonneg (C : CompactNonAbelianGaugeCarrier G d) {β : ℝ}
    (hβ : 0 ≤ β) (L : ℕ) : 0 ≤ meanActionHalf C.wilsonPlaq β L := by
  by_cases hL : 0 < L
  · have : NeZero L := ⟨hL.ne'⟩
    rw [meanActionHalf_of_pos _ β hL]
    exact ymExpect4D_plaqSum_nonneg_of_mean_zero C.continuous_wilsonPlaq (boxHalf4D L)
      (fun p ↦ Aperanton.Psychrotes.carrier_plaquette_mean_zero C p
        (Aperanton.Psychrotes.boxHalf4D_snd_gt_one hL p.2)) hβ
  · have hL0 : L = 0 := by omega
    subst hL0
    simp [meanActionHalf]

/-- For a gauge carrier the mean action of the full box is nonnegative at `β ≥ 0`. -/
theorem carrier_meanActionFull_nonneg (C : CompactNonAbelianGaugeCarrier G d) {β : ℝ}
    (hβ : 0 ≤ β) (L : ℕ) : 0 ≤ meanActionFull C.wilsonPlaq β L := by
  by_cases hL : 0 < L
  · have : NeZero L := ⟨hL.ne'⟩
    rw [meanActionFull_of_pos _ β hL]
    exact ymExpect4D_plaqSum_nonneg_of_mean_zero C.continuous_wilsonPlaq (boxFull4D L)
      (fun p ↦ Aperanton.Psychrotes.carrier_plaquette_mean_zero C p
        (Aperanton.Psychrotes.boxFull4D_snd_gt_one hL p.2)) hβ
  · have hL0 : L = 0 := by omega
    subst hL0
    simp [meanActionFull]

/-- The mean action of the half box is at most `48 d L⁴`. -/
theorem carrier_meanActionHalf_le (C : CompactNonAbelianGaugeCarrier G d) (β : ℝ) (L : ℕ) :
    meanActionHalf C.wilsonPlaq β L ≤ 48 * (d : ℝ) * (L : ℝ) ^ 4 := by
  by_cases hL : 0 < L
  · have : NeZero L := ⟨hL.ne'⟩
    rw [meanActionHalf_of_pos _ β hL]
    have h := abs_ymExpect4D_plaqSum_le C.continuous_wilsonPlaq (abs_charPlaq_le_dim G C.rep) β
      (boxHalf4D L)
    rw [boxHalf4D_prod] at h
    have h' := (abs_le.mp h).2
    linarith
  · have hL0 : L = 0 := by omega
    subst hL0
    simp [meanActionHalf]

/-- The mean action of the full box is at most `96 d L⁴`. -/
theorem carrier_meanActionFull_le (C : CompactNonAbelianGaugeCarrier G d) (β : ℝ) (L : ℕ) :
    meanActionFull C.wilsonPlaq β L ≤ 96 * (d : ℝ) * (L : ℝ) ^ 4 := by
  by_cases hL : 0 < L
  · have : NeZero L := ⟨hL.ne'⟩
    rw [meanActionFull_of_pos _ β hL]
    have h := abs_ymExpect4D_plaqSum_le C.continuous_wilsonPlaq (abs_charPlaq_le_dim G C.rep) β
      (boxFull4D L)
    rw [boxFull4D_prod] at h
    have h' := (abs_le.mp h).2
    linarith
  · have hL0 : L = 0 := by omega
    subst hL0
    simp [meanActionFull]

/-- **The slope of the defect of a gauge carrier is at most `96 d L⁴` in absolute value** at
    every coupling `β ≥ 0`. -/
theorem carrier_abs_defectSlope_le (C : CompactNonAbelianGaugeCarrier G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) : |defectSlope C.wilsonPlaq β L| ≤ 96 * (d : ℝ) * (L : ℝ) ^ 4 := by
  have h1 := carrier_meanActionHalf_nonneg C hβ L
  have h2 := carrier_meanActionHalf_le C β L
  have h3 := carrier_meanActionFull_nonneg C hβ L
  have h4 := carrier_meanActionFull_le C β L
  unfold defectSlope
  rw [abs_le]
  constructor <;> linarith

end CharRep

/-! ## Part D. The doubling law of the tree above its bar -/

/-- The seven-line doubling map is nonnegative. -/
lemma F_4d_sharp_nonneg (A : ℝ) : 0 ≤ SwapDefectSpine.F_4d_sharp A := by
  rw [← SwapDefectChain.F_4d_sharp_eq_step]
  have h1 := SwapDefectSpine.B_sharp_nonneg A
  have h2 := SwapDefectSpine.B_sharp_nonneg (SwapDefectChain.q2_2d A)
  have h3 := SwapDefectSpine.B_sharp_nonneg (SwapDefectChain.q1_3d A)
  have h4 := SwapDefectSpine.B_sharp_nonneg (SwapDefectChain.q0_4d A)
  unfold SwapDefectChain.F_3d_sharp SwapDefectChain.F_2d_sharp
  linarith

/-- A value of `B♯` from the rational envelope of the tree. -/
lemma B_sharp_le_of_le_rat {x q bhi : ℝ} (hx0 : 0 ≤ x) (hxq : x ≤ q) (hq : q ≤ 2 / 5)
    (hb : SwapDefectChain.B_rat_ub q ≤ bhi) : SwapDefectSpine.B_sharp x ≤ bhi :=
  le_trans
    (SwapDefectSpine.B_sharp_mono hx0 hxq (le_trans hq SwapDefectChain.two_fifths_lt_log_two.le))
    (le_trans (SwapDefectChain.B_sharp_le_B_rat_ub (le_trans hx0 hxq) hq) hb)

/-- **The certificate at the bar `1/75`.**  For every `0 ≤ A ≤ 1/75` the envelope `q₀` of the
    seven-line recursion is at most `2/5 < log 2` and the doubling map is at most `1/80`. -/
theorem bar_seventy_five {A : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 1 / 75) :
    SwapDefectChain.q0_4d A ≤ 2 / 5 ∧ SwapDefectSpine.F_4d_sharp A ≤ 1 / 80 := by
  have hu : SwapDefectSpine.B_sharp A ≤ 9010 / 100000000 :=
    B_sharp_le_of_le_rat hA0 hA (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
  have hu0 := SwapDefectSpine.B_sharp_nonneg A
  have hq2_0 : 0 ≤ SwapDefectChain.q2_2d A := by
    unfold SwapDefectChain.q2_2d
    linarith
  have hq2_le : SwapDefectChain.q2_2d A ≤ 2 * (1 / 75) + 9010 / 100000000 := by
    unfold SwapDefectChain.q2_2d
    linarith
  have hbq2 : SwapDefectSpine.B_sharp (SwapDefectChain.q2_2d A) ≤ 36781 / 100000000 :=
    B_sharp_le_of_le_rat hq2_0 hq2_le (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
  have hbq2_0 := SwapDefectSpine.B_sharp_nonneg (SwapDefectChain.q2_2d A)
  have hc1_0 : 0 ≤ SwapDefectChain.F_2d_sharp A := by
    unfold SwapDefectChain.F_2d_sharp
    linarith
  have hc1_le : SwapDefectChain.F_2d_sharp A ≤ 54801 / 100000000 := by
    unfold SwapDefectChain.F_2d_sharp
    linarith
  have hq1_0 : 0 ≤ SwapDefectChain.q1_3d A := by
    unfold SwapDefectChain.q1_3d
    linarith
  have hq1_le : SwapDefectChain.q1_3d A ≤
      2 * (2 * (1 / 75) + 9010 / 100000000) + 54801 / 100000000 := by
    unfold SwapDefectChain.q1_3d
    linarith
  have hbq1 : SwapDefectSpine.B_sharp (SwapDefectChain.q1_3d A) ≤ 154469 / 100000000 :=
    B_sharp_le_of_le_rat hq1_0 hq1_le (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
  have hbq1_0 := SwapDefectSpine.B_sharp_nonneg (SwapDefectChain.q1_3d A)
  have hc2_0 : 0 ≤ SwapDefectChain.F_3d_sharp A := by
    unfold SwapDefectChain.F_3d_sharp
    linarith
  have hc2_le : SwapDefectChain.F_3d_sharp A ≤ 264071 / 100000000 := by
    unfold SwapDefectChain.F_3d_sharp
    linarith
  have hq0_0 : 0 ≤ SwapDefectChain.q0_4d A := by
    unfold SwapDefectChain.q0_4d
    linarith
  have hq0_le : SwapDefectChain.q0_4d A ≤
      2 * (2 * (2 * (1 / 75) + 9010 / 100000000) + 54801 / 100000000) +
        264071 / 100000000 := by
    unfold SwapDefectChain.q0_4d
    linarith
  have hbq0 : SwapDefectSpine.B_sharp (SwapDefectChain.q0_4d A) ≤ 689565 / 100000000 :=
    B_sharp_le_of_le_rat hq0_0 hq0_le (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
  refine ⟨le_trans hq0_le (by norm_num), ?_⟩
  rw [← SwapDefectChain.F_4d_sharp_eq_step]
  linarith

section SharpDoubling

open Matrix Finset ComplexConjugate MvPolynomial
open scoped RealInnerProductSpace ENNReal

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The doubling law of the tree in its general form.**  Whenever the envelope `q₀` of the
    seven-line recursion at the defect of the side `N` is at most `log 2`, the defect of the side
    `2N` is at most the seven-line map of the defect of the side `N`.  (The plumbing is that of
    `interfaceICrit_swapDefect4D_char`, which states the consequence at the bar `1/80` only.) -/
theorem swapDefect4D_doubling_sharp_clamped {d : ℕ} (R : ContUnitaryRep G d) :
    ∀ (β : ℝ) (N : ℕ),
      SwapDefectChain.q0_4d (swapDefect4DClamped G (charPlaq G R) β N) ≤ Real.log 2 →
      swapDefect4DClamped G (charPlaq G R) β (2 * N) ≤
        SwapDefectSpine.F_4d_sharp (swapDefect4DClamped G (charPlaq G R) β N) := by
  set s := charPlaq G R
  have hs_inv : ∀ u : G, s u⁻¹ = s u := charPlaq_inv G R
  have hβ_nn : ∀ β : ℝ, 0 ≤ max β 0 := fun β ↦ le_max_right β 0
  let sideOf (N : ℕ) (b : SwapDefectSpine.Box 4) (μ : Fin 4) : ℕ := 2 ^ (b μ) * N
  let gBox (β : ℝ) (N : ℕ) [NeZero N] (b : SwapDefectSpine.Box 4) : ℝ :=
    letI : ∀ μ : Fin 4, NeZero (sideOf N b μ) :=
      fun μ ↦ ⟨mul_ne_zero (pow_ne_zero (b μ) two_ne_zero) (NeZero.ne N)⟩
    Real.log (wilsonPartition4D G s (max β 0) (sideOf N b))
  have hg_sym : ∀ (β : ℝ) (N : ℕ) [NeZero N], SwapDefectSpine.SymBox (gBox β N) := by
    intro β N _ σ b
    have : ∀ μ : Fin 4, NeZero (sideOf N b μ) :=
      fun μ ↦ ⟨mul_ne_zero (pow_ne_zero (b μ) two_ne_zero) (NeZero.ne N)⟩
    dsimp only [gBox]
    refine congrArg Real.log ?_
    exact wilsonPartition4D_perm_axes G hs_inv (max β 0) (sideOf N b) σ
  have hbox_eq_axis0 : ∀ (β : ℝ) (N : ℕ) (hN : 0 < N) (i : Fin 4) (b : SwapDefectSpine.Box 4),
      letI : NeZero N := ⟨hN.ne'⟩
      let L := 2 ^ (b i) * N
      let M : Fin 3 → ℕ := fun a ↦ sideOf N (b ∘ Equiv.swap 0 i) (Fin.succ a)
      letI : NeZero L := ⟨mul_ne_zero (pow_ne_zero (b i) two_ne_zero) hN.ne'⟩
      letI : ∀ a, NeZero (M a) := fun a ↦
        ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
      SwapDefectSpine.boxDefect (gBox β N) i b =
        exactAxis0Defect G R (max β 0) L M := by
    intro β N hN i b
    have : NeZero N := ⟨hN.ne'⟩
    set b' := b ∘ Equiv.swap 0 i
    have hb'_0 : b' 0 = b i := by simp [b']
    have hperm_def : SwapDefectSpine.boxDefect (gBox β N) 0 b' =
        SwapDefectSpine.boxDefect (gBox β N) i b := by
      have hp := SwapDefectSpine.boxDefect_perm (hg_sym β N) (Equiv.swap 0 i) 0 b
      simpa [b', Equiv.swap_apply_left] using hp
    rw [← hperm_def]
    unfold SwapDefectSpine.boxDefect exactAxis0Defect
    dsimp only [gBox]
    let L := 2 ^ (b i) * N
    let M : Fin 3 → ℕ := fun a ↦ sideOf N b' (Fin.succ a)
    have : NeZero L := ⟨mul_ne_zero (pow_ne_zero (b i) two_ne_zero) hN.ne'⟩
    have : ∀ a, NeZero (M a) := fun a ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
    have : ∀ μ : Fin 4, NeZero (sideOf N b' μ) :=
      fun μ ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have : ∀ μ : Fin 4, NeZero (sideOf N (SwapDefectSpine.bump b' 0 1) μ) :=
      fun μ ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have hside1 : sideOf N b' = cons4 L M := by
      ext μ
      refine Fin.cases ?_ (fun a ↦ rfl) μ
      simp [sideOf, L, hb'_0]
    have hside2 : sideOf N (SwapDefectSpine.bump b' 0 1) = cons4 (2 * L) M := by
      ext μ
      refine Fin.cases ?_ (fun a ↦ ?_) μ
      · simp only [sideOf, SwapDefectSpine.bump, Function.update_self, cons4_zero, hb'_0,
          pow_add, pow_one, L]
        ring
      · simp [sideOf, SwapDefectSpine.bump, M]
    rw [wilsonPartition4D_congr_sides G hside1, wilsonPartition4D_congr_sides G hside2]
  have hswap_eq_box3 : ∀ (β : ℝ) (N : ℕ) (hN : 0 < N),
      letI : NeZero N := ⟨hN.ne'⟩
      swapDefect4DClamped G s β N =
        SwapDefectSpine.boxDefect (gBox β N) 3 (SwapDefectSpine.box4 1 1 1 0) := by
    intro β N hN
    have : NeZero N := ⟨hN.ne'⟩
    unfold swapDefect4DClamped swapDefect4D
    simp only [hN, ↓reduceDIte]
    unfold SwapDefectSpine.boxDefect
    dsimp only [gBox]
    have : ∀ μ : Fin 4, NeZero (sideOf N (SwapDefectSpine.box4 1 1 1 0) μ) :=
      fun μ ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have : ∀ μ : Fin 4, NeZero (((sideOf N (SwapDefectSpine.box4 1 1 1 0)) ∘ Equiv.swap 0 3) μ) :=
      fun μ ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have : ∀ μ : Fin 4, NeZero (sideOf N (SwapDefectSpine.bump (SwapDefectSpine.box4 1 1 1 0) 3 1) μ) :=
      fun μ ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have hhalf : wilsonPartition4D G s (max β 0) (boxHalf4D N) =
        wilsonPartition4D G s (max β 0) (sideOf N (SwapDefectSpine.box4 1 1 1 0)) := by
      have heq_perm : (sideOf N (SwapDefectSpine.box4 1 1 1 0)) ∘ Equiv.swap 0 3 = boxHalf4D N := by
        ext μ
        fin_cases μ <;>
          simp [Function.comp_apply, sideOf, SwapDefectSpine.box4, boxHalf4D, Equiv.swap_apply_def]
      have hp := wilsonPartition4D_perm_axes G hs_inv (max β 0)
        (sideOf N (SwapDefectSpine.box4 1 1 1 0)) (Equiv.swap 0 3)
      exact (wilsonPartition4D_congr_sides G heq_perm.symm).trans hp
    have hfull_eq : boxFull4D N =
        sideOf N (SwapDefectSpine.bump (SwapDefectSpine.box4 1 1 1 0) 3 1) := by
      ext μ
      fin_cases μ <;>
        simp [sideOf, SwapDefectSpine.bump, SwapDefectSpine.box4, boxFull4D, Function.update]
    rw [hhalf, wilsonPartition4D_congr_sides G hfull_eq]
  have hswap2_eq_box3 : ∀ (β : ℝ) (N : ℕ) (hN : 0 < N),
      letI : NeZero N := ⟨hN.ne'⟩
      swapDefect4DClamped G s β (2 * N) =
        SwapDefectSpine.boxDefect (gBox β N) 3 (SwapDefectSpine.box4 2 2 2 1) := by
    intro β N hN
    have : NeZero N := ⟨hN.ne'⟩
    have h2N : 0 < 2 * N := Nat.mul_pos two_pos hN
    have : NeZero (2 * N) := ⟨h2N.ne'⟩
    unfold swapDefect4DClamped swapDefect4D
    simp only [h2N, ↓reduceDIte]
    unfold SwapDefectSpine.boxDefect
    dsimp only [gBox]
    have : ∀ μ : Fin 4, NeZero (sideOf N (SwapDefectSpine.box4 2 2 2 1) μ) :=
      fun μ ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have : ∀ μ : Fin 4, NeZero (((sideOf N (SwapDefectSpine.box4 2 2 2 1)) ∘ Equiv.swap 0 3) μ) :=
      fun μ ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have : ∀ μ : Fin 4, NeZero (sideOf N (SwapDefectSpine.bump (SwapDefectSpine.box4 2 2 2 1) 3 1) μ) :=
      fun μ ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have hhalf2 : wilsonPartition4D G s (max β 0) (boxHalf4D (2 * N)) =
        wilsonPartition4D G s (max β 0) (sideOf N (SwapDefectSpine.box4 2 2 2 1)) := by
      have heq_perm : (sideOf N (SwapDefectSpine.box4 2 2 2 1)) ∘ Equiv.swap 0 3 =
          boxHalf4D (2 * N) := by
        ext μ
        (fin_cases μ <;>
          simp [Function.comp_apply, sideOf, SwapDefectSpine.box4, boxHalf4D,
            Equiv.swap_apply_def]); all_goals ring
      have hp := wilsonPartition4D_perm_axes G hs_inv (max β 0)
        (sideOf N (SwapDefectSpine.box4 2 2 2 1)) (Equiv.swap 0 3)
      exact (wilsonPartition4D_congr_sides G heq_perm.symm).trans hp
    have hfull2_eq : boxFull4D (2 * N) =
        sideOf N (SwapDefectSpine.bump (SwapDefectSpine.box4 2 2 2 1) 3 1) := by
      ext μ
      fin_cases μ <;>
        (simp only [sideOf, SwapDefectSpine.bump, SwapDefectSpine.box4, boxFull4D,
          Function.update]; simp; ring)
    rw [hhalf2, wilsonPartition4D_congr_sides G hfull2_eq]
  intro β N hq0
  by_cases hN : 0 < N
  · have : NeZero N := ⟨hN.ne'⟩
    have key : swapDefect4DClamped G s β (2 * N) ≤
        SwapDefectSpine.F_4d_sharp (swapDefect4DClamped G s β N) := by
      have hpos : ∀ (i : Fin 4) (b : SwapDefectSpine.Box 4),
          0 ≤ SwapDefectSpine.boxDefect (gBox β N) i b := by
        intro i b
        rw [hbox_eq_axis0 β N hN i b]
        exact (exactAxis0Defect_bounds G R (hβ_nn β) (2 ^ (b i) * N)
          (Nat.mul_pos (pow_pos two_pos _) hN) _).1
      have hdoub : ∀ (i : Fin 4) (b : SwapDefectSpine.Box 4),
          SwapDefectSpine.boxDefect (gBox β N) i b ≤ Real.log 2 →
            SwapDefectSpine.boxDefect (gBox β N) i (SwapDefectSpine.bump b i 1) ≤
              SwapDefectSpine.B_sharp (SwapDefectSpine.boxDefect (gBox β N) i b) := by
        intro i b hle_log
        have hM_eq : (fun a : Fin 3 ↦ sideOf N ((SwapDefectSpine.bump b i 1) ∘ Equiv.swap 0 i) (Fin.succ a)) =
            (fun a : Fin 3 ↦ sideOf N (b ∘ Equiv.swap 0 i) (Fin.succ a)) := by
          ext a
          have hne_i : (Equiv.swap (0 : Fin 4) i) (Fin.succ a) ≠ i := by
            intro heq
            have h0 : Fin.succ a = 0 := (Equiv.swap (0 : Fin 4) i).injective
              (heq.trans (Equiv.swap_apply_left (0 : Fin 4) i).symm)
            exact Fin.succ_ne_zero a h0
          simp [sideOf, SwapDefectSpine.bump, hne_i]
        have hL_eq : 2 ^ (SwapDefectSpine.bump b i 1 i) * N = 2 * (2 ^ (b i) * N) := by
          simp only [SwapDefectSpine.bump, Function.update_self, pow_add, pow_one]
          ring
        have hb1 := hbox_eq_axis0 β N hN i b
        have hb2 := hbox_eq_axis0 β N hN i (SwapDefectSpine.bump b i 1)
        dsimp only at hb1 hb2
        rw [hb1] at hle_log ⊢
        rw [hb2]
        have : NeZero (2 ^ (b i) * N) := ⟨(Nat.mul_pos (pow_pos two_pos _) hN).ne'⟩
        have : NeZero (2 * (2 ^ (b i) * N)) :=
          ⟨(Nat.mul_pos two_pos (Nat.mul_pos (pow_pos two_pos _) hN)).ne'⟩
        have : NeZero (2 ^ (SwapDefectSpine.bump b i 1 i) * N) :=
          ⟨(Nat.mul_pos (pow_pos two_pos _) hN).ne'⟩
        have : ∀ a : Fin 3, NeZero (sideOf N (b ∘ Equiv.swap 0 i) (Fin.succ a)) :=
          fun a ↦ ⟨(Nat.mul_pos (pow_pos two_pos _) hN).ne'⟩
        have : ∀ a : Fin 3, NeZero (sideOf N ((SwapDefectSpine.bump b i 1) ∘ Equiv.swap 0 i) (Fin.succ a)) :=
          fun a ↦ ⟨(Nat.mul_pos (pow_pos two_pos _) hN).ne'⟩
        rw [exactAxis0Defect_congr G R (max β 0) hL_eq hM_eq]
        exact (exactAxis0Defect_bounds G R (hβ_nn β) (2 ^ (b i) * N)
          (Nat.mul_pos (pow_pos two_pos _) hN) _).2 hle_log
      rw [hswap_eq_box3 β N hN] at hq0
      rw [hswap2_eq_box3 β N hN, hswap_eq_box3 β N hN]
      exact SwapDefectSpine.seven_step_4d_bound (gBox β N) (hg_sym β N) 0 hpos hdoub hq0
    exact key
  · have hN0 : N = 0 := by omega
    subst hN0
    have e1 : swapDefect4DClamped G s β (2 * 0) = 0 := by
      simp [swapDefect4DClamped, swapDefect4D]
    calc swapDefect4DClamped G s β (2 * 0) = 0 := e1
      _ ≤ SwapDefectSpine.F_4d_sharp (swapDefect4DClamped G s β 0) := F_4d_sharp_nonneg _

/-- The general doubling law, stated on `swapDefect4D`. -/
theorem swapDefect4D_doubling_sharp {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ)
    (hq0 : SwapDefectChain.q0_4d (swapDefect4D G (charPlaq G R) β N) ≤ Real.log 2) :
    swapDefect4D G (charPlaq G R) β (2 * N) ≤
      SwapDefectSpine.F_4d_sharp (swapDefect4D G (charPlaq G R) β N) :=
  swapDefect4D_doubling_sharp_clamped G R β N hq0

/-- **THE DOUBLING LAW AT THE BAR `1/75`.**  A box with a defect of at most `1/75` has, at twice
    the side and the same coupling, a defect of at most `1/80`.  For every compact group and
    every continuous unitary representation. -/
theorem swapDefect4D_double_of_le_seventy_five {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ)
    (h : swapDefect4D G (charPlaq G R) β N ≤ 1 / 75) :
    swapDefect4D G (charPlaq G R) β (2 * N) ≤ 1 / 80 := by
  have h0 : 0 ≤ swapDefect4D G (charPlaq G R) β N :=
    (interfaceICrit_swapDefect4D_char G R).hA_nonneg β N
  obtain ⟨hq0, hF⟩ := bar_seventy_five h0 h
  exact le_trans (swapDefect4D_doubling_sharp G R β N
    (le_trans hq0 SwapDefectChain.two_fifths_lt_log_two.le)) hF

end SharpDoubling

/-! ## Part D'. A cold side below and a hot doubled side above force a slope (every group) -/

section GeneralNecessity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

/-- **Where the doubled side is hot from a coupling on, the side itself is above `1/75` there.**
    For every compact group and every continuous unitary representation: if the side `2N` is hot
    at every coupling above `b`, the defect of the side `N` at `b` is at least `1/75`. -/
theorem defect_ge_of_hot_above_double (R : ContUnitaryRep G d) {N : ℕ} {b : ℝ}
    (hhot : ∀ β : ℝ, b < β → 1 / 80 < swapDefect4D G (charPlaq G R) β (2 * N)) :
    1 / 75 ≤ swapDefect4D G (charPlaq G R) b N := by
  by_contra hlt
  have hlt' : swapDefect4D G (charPlaq G R) b N < 1 / 75 := not_le.mp hlt
  have hcont := Aperanton.Psychrotes.continuous_swapDefect4D_charPlaq R N
  have hopen : IsOpen {β : ℝ | swapDefect4D G (charPlaq G R) β N < 1 / 75} :=
    isOpen_lt hcont continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen b hlt'
  have hin : b + ε / 2 ∈ Metric.ball b ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    have : b + ε / 2 - b = ε / 2 := by ring
    rw [this, abs_of_pos (by positivity)]
    linarith
  have h1 : swapDefect4D G (charPlaq G R) (b + ε / 2) N < 1 / 75 := hball hin
  have h2 := swapDefect4D_double_of_le_seventy_five G R (b + ε / 2) N h1.le
  have h3 := hhot (b + ε / 2) (by linarith)
  linarith

/-- **A COLD SIDE BELOW AND A HOT DOUBLED SIDE ABOVE FORCE A SLOPE.**  For every compact group and
    every continuous unitary representation: if the side `N` is cold at `b₁ > 0` and the side
    `2N` is hot at every coupling above `b > b₁`, then somewhere between `b₁` and `b` the slope
    of the side `N` is at least `1 / (1200 (b - b₁))`.  Where cold and hot couplings pinch, the
    slope is unbounded: no bound of the slope at the bar can hold for every group. -/
theorem exists_defectSlope_ge_of_cold_below_hot_above (R : ContUnitaryRep G d) {N : ℕ}
    (hN : 0 < N) {b₁ b : ℝ} (hb₁ : 0 < b₁) (hlt : b₁ < b)
    (hcold : swapDefect4D G (charPlaq G R) b₁ N ≤ 1 / 80)
    (hhot : ∀ β : ℝ, b < β → 1 / 80 < swapDefect4D G (charPlaq G R) β (2 * N)) :
    ∃ ξ : ℝ, b₁ < ξ ∧ ξ < b ∧ 1 / 1200 ≤ defectSlope (charPlaq G R) ξ N * (b - b₁) := by
  have hcont := Aperanton.Psychrotes.continuous_swapDefect4D_charPlaq R N
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope
    (fun x : ℝ ↦ swapDefect4D G (charPlaq G R) x N)
    (fun x : ℝ ↦ defectSlope (charPlaq G R) x N) hlt hcont.continuousOn
    (fun x hx ↦ hasDerivAt_swapDefect4D (continuous_charPlaq G R) (lt_trans hb₁ hx.1) hN)
  refine ⟨ξ, hξ.1, hξ.2, ?_⟩
  have hpos : 0 < b - b₁ := sub_pos.mpr hlt
  have hξe2 : defectSlope (charPlaq G R) ξ N =
      (swapDefect4D G (charPlaq G R) b N - swapDefect4D G (charPlaq G R) b₁ N) / (b - b₁) := hξe
  have hξe' : defectSlope (charPlaq G R) ξ N * (b - b₁) =
      swapDefect4D G (charPlaq G R) b N - swapDefect4D G (charPlaq G R) b₁ N := by
    rw [hξe2]
    exact div_mul_cancel₀ _ hpos.ne'
  have h := defect_ge_of_hot_above_double R hhot
  rw [hξe']
  linarith

end GeneralNecessity

/-! ## Part E. Wilson's SU(2) theory: the slope, the reduction, the sign -/

/-- A function that does not fall to the right of a point has a nonnegative derivative there. -/
lemma deriv_nonneg_of_le_right {f : ℝ → ℝ} {f' b : ℝ} (hf : HasDerivAt f f' b)
    (h : ∀ β : ℝ, b < β → f b ≤ f β) : 0 ≤ f' := by
  have ht := (hasDerivAt_iff_tendsto_slope.mp hf).mono_left (nhdsGT_le_nhdsNE b)
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with β hβ
  have hβ' : b < β := hβ
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (h β hβ')) (sub_nonneg.mpr hβ'.le)

/-- A function that stays below its value at a point on an interval to the left of the point has
    a nonnegative derivative there. -/
lemma deriv_nonneg_of_le_left {f : ℝ → ℝ} {f' b c : ℝ} (hf : HasDerivAt f f' b) (hc : c < b)
    (h : ∀ β : ℝ, c < β → β < b → f β ≤ f b) : 0 ≤ f' := by
  have ht := (hasDerivAt_iff_tendsto_slope.mp hf).mono_left (nhdsLT_le_nhdsNE b)
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT hc] with β hβ
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (h β hβ.1 hβ.2)) (sub_nonpos.mpr hβ.2.le)

section SU2

open Aperanton.ClayYangMillsDefs Aperanton.ContinuumRungBridge4D Aperanton.LastColdCoupling

local notation "Asu2" =>
  swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq

/-- The slope of the SU(2) swap defect, `2 E_half[S] - E_full[S]`. -/
def su2Slope (β : ℝ) (N : ℕ) : ℝ :=
  defectSlope (G := SU2Group) su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N

/-- The mean action of the SU(2) half box. -/
def su2MeanHalf (β : ℝ) (N : ℕ) : ℝ :=
  meanActionHalf (G := SU2Group) su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N

/-- The mean action of the SU(2) full box. -/
def su2MeanFull (β : ℝ) (N : ℕ) : ℝ :=
  meanActionFull (G := SU2Group) su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N

lemma su2Slope_eq_means (β : ℝ) (N : ℕ) : su2Slope β N = 2 * su2MeanHalf β N - su2MeanFull β N :=
  rfl

lemma su2_continuous_plaq :
    Continuous su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq :=
  su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq

lemma su2_icrit : InterfaceICrit Asu2 :=
  su2IsCompactConnectedSimpleLieGroup.carrier.interfaceICrit_swapDefect4D

/-! ### E1. The slope identity -/

/-- **THE SLOPE OF THE SU(2) DEFECT.**  For `β > 0` and `N > 0` the defect `A(·, N)` has the
    derivative `su2Slope β N` at `β`. -/
theorem su2_hasDerivAt_swapDefect {β : ℝ} (hβ : 0 < β) {N : ℕ} (hN : 0 < N) :
    HasDerivAt (fun b : ℝ ↦ Asu2 b N) (su2Slope β N) β :=
  hasDerivAt_swapDefect4D su2_continuous_plaq hβ hN

/-- The slope in the tree's expectations: `2 E_half[S] - E_full[S]`. -/
theorem su2Slope_eq_expectations (β : ℝ) {N : ℕ} (hN : 0 < N) :
    letI : NeZero N := ⟨hN.ne'⟩
    su2Slope β N =
      2 * ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
          (boxHalf4D N) (plaqSum su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) -
        ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
          (boxFull4D N) (plaqSum su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) := by
  unfold su2Slope defectSlope
  rw [meanActionHalf_of_pos _ β hN, meanActionFull_of_pos _ β hN]

/-- **ITEM 1, IN THE TREE'S OWN TERMS.**  For `β > 0` and `N > 0` the swap defect of Wilson's
    SU(2) theory is differentiable in the coupling at `β`, with the derivative
    `2 E_half[S] - E_full[S]`: `S = plaqSum` the sum of the plaquette characters over the box,
    `E = ymExpect4D` the Wilson expectation on the half box and on the full box. -/
theorem su2_swapDefect_hasDerivAt_expectations {β : ℝ} (hβ : 0 < β) {N : ℕ} (hN : 0 < N) :
    letI : NeZero N := ⟨hN.ne'⟩
    HasDerivAt
      (fun b : ℝ ↦
        swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq b N)
      (2 * ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
          (boxHalf4D N) (plaqSum su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) -
        ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
          (boxFull4D N) (plaqSum su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq)) β := by
  have h := su2_hasDerivAt_swapDefect hβ hN
  rwa [su2Slope_eq_expectations β hN] at h

theorem su2_swapDefect_differentiableAt {β : ℝ} (hβ : 0 < β) {N : ℕ} (hN : 0 < N) :
    DifferentiableAt ℝ (fun b : ℝ ↦ Asu2 b N) β :=
  (su2_hasDerivAt_swapDefect hβ hN).differentiableAt

theorem su2_deriv_swapDefect {β : ℝ} (hβ : 0 < β) {N : ℕ} (hN : 0 < N) :
    deriv (fun b : ℝ ↦ Asu2 b N) β = su2Slope β N :=
  (su2_hasDerivAt_swapDefect hβ hN).deriv

/-! ### E2. Bounds of the slope -/

theorem su2MeanHalf_nonneg {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) : 0 ≤ su2MeanHalf β N :=
  carrier_meanActionHalf_nonneg su2GaugeCarrier hβ N

theorem su2MeanFull_nonneg {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) : 0 ≤ su2MeanFull β N :=
  carrier_meanActionFull_nonneg su2GaugeCarrier hβ N

theorem su2MeanHalf_le (β : ℝ) (N : ℕ) : su2MeanHalf β N ≤ 96 * (N : ℝ) ^ 4 := by
  have h := carrier_meanActionHalf_le su2GaugeCarrier β N
  have e : 48 * ((2 : ℕ) : ℝ) * (N : ℝ) ^ 4 = 96 * (N : ℝ) ^ 4 := by
    push_cast
    ring
  rw [e] at h
  exact h

theorem su2MeanFull_le (β : ℝ) (N : ℕ) : su2MeanFull β N ≤ 192 * (N : ℝ) ^ 4 := by
  have h := carrier_meanActionFull_le su2GaugeCarrier β N
  have e : 96 * ((2 : ℕ) : ℝ) * (N : ℝ) ^ 4 = 192 * (N : ℝ) ^ 4 := by
    push_cast
    ring
  rw [e] at h
  exact h

theorem su2MeanHalf_mono {β β' : ℝ} (h : β ≤ β') (N : ℕ) : su2MeanHalf β N ≤ su2MeanHalf β' N :=
  meanActionHalf_mono su2_continuous_plaq h N

/-- **The unconditional bound of the slope: `|A'(β, N)| ≤ 192 N⁴`** at `β ≥ 0`.  It is of the
    order of lane A1's Lipschitz constant `384 N⁴`: a constant is gained, no power of the side. -/
theorem su2_abs_slope_le {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) : |su2Slope β N| ≤ 192 * (N : ℝ) ^ 4 := by
  have h1 := su2MeanHalf_nonneg hβ N
  have h2 := su2MeanHalf_le β N
  have h3 := su2MeanFull_nonneg hβ N
  have h4 := su2MeanFull_le β N
  rw [su2Slope_eq_means, abs_le]
  constructor <;> linarith

/-- The upper window bound for SU(2): for `0 < t ≤ β`,
    `A'(β) ≤ A(β)/t + 2 (E_half,β[S] - E_half,β-t[S])`. -/
theorem su2Slope_le_window {β t : ℝ} (ht : 0 < t) (htβ : t ≤ β) (N : ℕ) :
    su2Slope β N ≤ Asu2 β N / t + 2 * (su2MeanHalf β N - su2MeanHalf (β - t) N) :=
  defectSlope_le_window su2FundRep ht htβ N

/-- The lower window bound for SU(2): for `0 ≤ β`, `0 < t`,
    `A'(β) ≥ -A(β)/t - 2 (E_half,β+t[S] - E_half,β[S])`. -/
theorem su2Slope_ge_window {β t : ℝ} (hβ : 0 ≤ β) (ht : 0 < t) (N : ℕ) :
    -(Asu2 β N / t) - 2 * (su2MeanHalf (β + t) N - su2MeanHalf β N) ≤ su2Slope β N :=
  defectSlope_ge_window su2FundRep hβ ht N

/-- **A CONDITIONAL BOUND OF THE ORDER `N²`.**  THE HYPOTHESIS `hLip` IS NOT PROVED: it says that
    below `β` the mean action of the half box is Lipschitz in the coupling with the constant
    `48 χ N⁴` (a specific heat per plaquette of at most `χ`).  Under it the slope at a coupling
    where the defect is `A` is at most `sqrt(384 χ N⁴ A)`: of the order `N²` at the bar. -/
theorem su2Slope_le_of_specific_heat {β χ : ℝ} {N : ℕ} (hN : 0 < N) (hβ : 0 < β) (hχ : 0 < χ)
    (hA : 0 < Asu2 β N) (hAβ : Asu2 β N ≤ 96 * χ * (N : ℝ) ^ 4 * β ^ 2)
    (hLip : ∀ t : ℝ, 0 < t → t ≤ β →
      su2MeanHalf β N - su2MeanHalf (β - t) N ≤ 48 * χ * (N : ℝ) ^ 4 * t) :
    su2Slope β N ≤ Real.sqrt (384 * χ * (N : ℝ) ^ 4 * Asu2 β N) := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 48 * χ * (N : ℝ) ^ 4 := ⟨_, rfl⟩
  have hK : 0 < K := by
    rw [hKdef]
    exact mul_pos (mul_pos (by norm_num) hχ) (pow_pos hNr 4)
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = Asu2 β N := ⟨_, rfl⟩
  rw [← hAdef] at hA hAβ ⊢
  rw [← hKdef] at hLip
  have h2K : 0 < 2 * K := mul_pos (by norm_num) hK
  have hAK : A / (2 * K) ≤ β ^ 2 := by
    rw [div_le_iff₀ h2K, hKdef]
    linarith
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = Real.sqrt (A / (2 * K)) := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [htdef]
    exact Real.sqrt_pos.mpr (div_pos hA h2K)
  have htsq : t ^ 2 = A / (2 * K) := by
    rw [htdef]
    exact Real.sq_sqrt (div_pos hA h2K).le
  have htβ : t ≤ β := by
    rw [htdef]
    calc Real.sqrt (A / (2 * K)) ≤ Real.sqrt (β ^ 2) := Real.sqrt_le_sqrt hAK
      _ = β := Real.sqrt_sq hβ.le
  have hw := su2Slope_le_window ht0 htβ N
  rw [← hAdef] at hw
  have hl := hLip t ht0 htβ
  have hK' : K ≠ 0 := hK.ne'
  have hA2 : 2 * K * t ^ 2 = A := by
    rw [htsq]
    field_simp
  have hAt : A / t = 2 * K * t := by
    rw [div_eq_iff ht0.ne', ← hA2]
    ring
  have hslope : su2Slope β N ≤ 4 * K * t := by
    rw [hAt] at hw
    linarith
  have h4 : 0 ≤ 4 * K * t := mul_nonneg (mul_nonneg (by norm_num) hK.le) ht0.le
  have hsq : (4 * K * t) ^ 2 = 384 * χ * (N : ℝ) ^ 4 * A := by
    calc (4 * K * t) ^ 2 = 8 * K * (2 * K * t ^ 2) := by ring
      _ = 8 * K * A := by rw [hA2]
      _ = 384 * χ * (N : ℝ) ^ 4 * A := by
          rw [hKdef]
          ring
  have hroot : 4 * K * t = Real.sqrt (384 * χ * (N : ℝ) ^ 4 * A) := by
    rw [← hsq, Real.sqrt_sq h4]
  linarith

/-- **THE SLOPE IS CONTROLLED BY ITS OWN MODULUS.**  CONDITIONAL; THE HYPOTHESIS `hmod` IS NOT
    PROVED: it says that on the window of the length `t` below `β` the slope is at most `K t`
    below its value at `β` (a one-sided bound of the second derivative
    `2 Var_half(S) - Var_full(S)`).  Under it `A'(β) ≤ A(β)/t + K t`; only `A ≥ 0` is used.  With
    `t = sqrt(A/K)` this is `2 sqrt(K A)`: a constant `K` free of the side gives a slope at the
    bar free of the side. -/
theorem su2Slope_le_of_slope_modulus {N : ℕ} (hN : 0 < N) {β t K : ℝ} (ht : 0 < t) (htβ : t < β)
    (hmod : ∀ ξ : ℝ, β - t < ξ → ξ < β → su2Slope β N - su2Slope ξ N ≤ K * t) :
    su2Slope β N ≤ Asu2 β N / t + K * t := by
  have hbt : 0 < β - t := sub_pos.mpr htβ
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ Asu2 x N)
    (fun x : ℝ ↦ su2Slope x N) (by linarith : β - t < β) (continuous_Asu2 N).continuousOn
    (fun x hx ↦ su2_hasDerivAt_swapDefect (lt_trans hbt hx.1) hN)
  have hξe2 : su2Slope ξ N = (Asu2 β N - Asu2 (β - t) N) / (β - (β - t)) := hξe
  have e : β - (β - t) = t := by ring
  rw [e] at hξe2
  have hA0 : 0 ≤ Asu2 (β - t) N := su2_icrit.hA_nonneg (β - t) N
  have h1 := hmod ξ hξ.1 hξ.2
  have h2 : su2Slope ξ N ≤ Asu2 β N / t := by
    rw [hξe2]
    exact div_le_div_of_nonneg_right (by linarith) ht.le
  linarith

/-! ### E3. The doubling law at the bar `1/75`, and the reduction -/

/-- The doubling law above the bar, on the crown's carrier: `A(β, N) ≤ 1/75` gives
    `A(β, 2N) ≤ 1/80`. -/
theorem su2_double_of_le_seventy_five (β : ℝ) (N : ℕ) (h : Asu2 β N ≤ 1 / 75) :
    Asu2 β (2 * N) ≤ 1 / 80 :=
  swapDefect4D_double_of_le_seventy_five SU2Group su2FundRep β N h

/-- **THE REDUCTION, IN ITS WEAKEST FORM (one coupling).**  If at the coupling `lastCold N + δ`
    the defect of the side `N` is still at most `1/75`, the last cold coupling of the side `2N`
    is at least `lastCold N + δ`. -/
theorem lastCold_add_le_double {N : ℕ} (hN : 0 < N) {δ : ℝ}
    (h : Asu2 (lastCold N + δ) N ≤ 1 / 75) : lastCold N + δ ≤ lastCold (2 * N) :=
  le_lastCold (Nat.mul_pos two_pos hN) (su2_double_of_le_seventy_five _ N h)

/-- **THE REDUCTION, SLOPE FORM.**  If above the last cold coupling of the side `N`, on a window
    of the length `w`, the defect of the side `N` rises with a slope of at most `C`, then
    `lastCold (2N) ≥ lastCold N + min w (1/(1200 C))`. -/
theorem lastCold_double_of_slope {N : ℕ} (hN : 0 < N) {C w : ℝ} (hC : 0 < C) (hw : 0 < w)
    (hslope : ∀ β : ℝ, lastCold N ≤ β → β ≤ lastCold N + w →
      Asu2 β N ≤ 1 / 80 + C * (β - lastCold N)) :
    lastCold N + min w (1 / (1200 * C)) ≤ lastCold (2 * N) := by
  refine lastCold_add_le_double hN ?_
  have hC' : C ≠ 0 := hC.ne'
  have hpos : 0 < 1 / (1200 * C) := one_div_pos.mpr (mul_pos (by norm_num) hC)
  have hδ0 : 0 ≤ min w (1 / (1200 * C)) := le_min hw.le hpos.le
  have h := hslope (lastCold N + min w (1 / (1200 * C))) (by linarith)
    (by linarith [min_le_left w (1 / (1200 * C))])
  have e : lastCold N + min w (1 / (1200 * C)) - lastCold N = min w (1 / (1200 * C)) := by ring
  rw [e] at h
  have h2 : C * min w (1 / (1200 * C)) ≤ 1 / 1200 := by
    have h3 := mul_le_mul_of_nonneg_left (min_le_right w (1 / (1200 * C))) hC.le
    have e2 : C * (1 / (1200 * C)) = 1 / 1200 := by
      field_simp
    linarith
  linarith

/-- The defect rises by at most `C (β - b)` between `b` and `β` when its slope is at most `C`
    in between. -/
theorem su2_defect_le_of_slope_le {N : ℕ} (hN : 0 < N) {b β C : ℝ} (hb : 0 < b) (hbβ : b ≤ β)
    (h : ∀ ξ : ℝ, b < ξ → ξ < β → su2Slope ξ N ≤ C) :
    Asu2 β N ≤ Asu2 b N + C * (β - b) := by
  rcases hbβ.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ Asu2 x N)
    (fun x : ℝ ↦ su2Slope x N) hlt (continuous_Asu2 N).continuousOn
    (fun x hx ↦ su2_hasDerivAt_swapDefect (lt_trans hb hx.1) hN)
  have h1 := h ξ hξ.1 hξ.2
  have hpos : 0 < β - b := sub_pos.mpr hlt
  have hξe2 : su2Slope ξ N = (Asu2 β N - Asu2 b N) / (β - b) := hξe
  have hξe' : su2Slope ξ N * (β - b) = Asu2 β N - Asu2 b N := by
    rw [hξe2]
    exact div_mul_cancel₀ _ hpos.ne'
  have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
  linarith

/-- **THE REDUCTION, DERIVATIVE FORM.**  If the slope `2 E_half[S] - E_full[S]` of the side `N`
    is at most `C` on the window `(lastCold N, lastCold N + w)`, then
    `lastCold (2N) ≥ lastCold N + min w (1/(1200 C))`. -/
theorem lastCold_double_of_deriv_le {N : ℕ} (hN : 0 < N) {C w : ℝ} (hC : 0 < C) (hw : 0 < w)
    (hderiv : ∀ ξ : ℝ, lastCold N < ξ → ξ < lastCold N + w → su2Slope ξ N ≤ C) :
    lastCold N + min w (1 / (1200 * C)) ≤ lastCold (2 * N) := by
  refine lastCold_double_of_slope hN hC hw fun β h1 h2 ↦ ?_
  have h := su2_defect_le_of_slope_le hN (lastCold_pos hN) h1
    (fun ξ hξ1 hξ2 ↦ hderiv ξ hξ1 (lt_of_lt_of_le hξ2 h2))
  rw [lastCold_bar hN] at h
  exact h

/-- **THE REDUCTION, IN THE FORM THAT USES `InterfaceICrit.hdoub` ONLY.**  At `lastCold N` the
    defect of the side `2N` is at most `17/1600`; if on a window of the length `w` above
    `lastCold N` it rises with a slope of at most `C`, then
    `lastCold (2N) ≥ lastCold N + min w (3/(1600 C))`. -/
theorem lastCold_double_of_slope_side_two {N : ℕ} (hN : 0 < N) {C w : ℝ} (hC : 0 < C)
    (hw : 0 < w)
    (hslope : ∀ β : ℝ, lastCold N ≤ β → β ≤ lastCold N + w →
      Asu2 β (2 * N) ≤ Asu2 (lastCold N) (2 * N) + C * (β - lastCold N)) :
    lastCold N + min w (3 / (1600 * C)) ≤ lastCold (2 * N) := by
  refine le_lastCold (Nat.mul_pos two_pos hN) ?_
  have hbar := lastCold_bar hN
  have hd := su2_icrit.hdoub (lastCold N) N hbar.le
  rw [hbar] at hd
  have hC' : C ≠ 0 := hC.ne'
  have hpos : 0 < 3 / (1600 * C) := div_pos (by norm_num) (mul_pos (by norm_num) hC)
  have hδ0 : 0 ≤ min w (3 / (1600 * C)) := le_min hw.le hpos.le
  have h := hslope (lastCold N + min w (3 / (1600 * C))) (by linarith)
    (by linarith [min_le_left w (3 / (1600 * C))])
  have e : lastCold N + min w (3 / (1600 * C)) - lastCold N = min w (3 / (1600 * C)) := by ring
  rw [e] at h
  have h2 : C * min w (3 / (1600 * C)) ≤ 3 / 1600 := by
    have h3 := mul_le_mul_of_nonneg_left (min_le_right w (3 / (1600 * C))) hC.le
    have e2 : C * (3 / (1600 * C)) = 3 / 1600 := by
      field_simp
    linarith
  have e3 : (68 : ℝ) * (1 / 80) ^ 2 = 17 / 1600 := by norm_num
  rw [e3] at hd
  linarith

/-- Along the doublings of a base side the last cold coupling gains the sum of the gains. -/
theorem lastCold_dyadic_ge {M : ℕ} (hM : 0 < M) (δ : ℕ → ℝ)
    (hgain : ∀ k : ℕ, lastCold (2 ^ k * M) + δ k ≤ lastCold (2 * (2 ^ k * M))) (k : ℕ) :
    lastCold M + ∑ j ∈ Finset.range k, δ j ≤ lastCold (2 ^ k * M) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : 2 ^ (k + 1) * M = 2 * (2 ^ k * M) := by ring
    rw [Finset.sum_range_succ, e]
    linarith [hgain k]

/-- With a gain `δ` at every doubling: `lastCold M + k δ ≤ lastCold (2^k M)`. -/
theorem lastCold_dyadic_ge_const {M : ℕ} (hM : 0 < M) {δ : ℝ}
    (hgain : ∀ k : ℕ, lastCold (2 ^ k * M) + δ ≤ lastCold (2 * (2 ^ k * M))) (k : ℕ) :
    lastCold M + (k : ℝ) * δ ≤ lastCold (2 ^ k * M) := by
  have h := lastCold_dyadic_ge hM (fun _ ↦ δ) hgain k
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  exact h

/-- If the gains have a divergent sum, the last cold couplings of the doublings are unbounded:
    there are cold boxes at arbitrarily large couplings. -/
theorem lastCold_dyadic_tendsto_atTop {M : ℕ} (hM : 0 < M) (δ : ℕ → ℝ)
    (hgain : ∀ k : ℕ, lastCold (2 ^ k * M) + δ k ≤ lastCold (2 * (2 ^ k * M)))
    (hdiv : Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range k, δ j) atTop atTop) :
    Tendsto (fun k : ℕ ↦ lastCold (2 ^ k * M)) atTop atTop :=
  tendsto_atTop_mono (lastCold_dyadic_ge hM δ hgain) (tendsto_atTop_add_const_left _ _ hdiv)

/-- **A SLOPE BOUND THAT GROWS WITH THE SIDE.**  If the slope of the side `2^k M` is at most `C k`
    on the window of the length `w` above its last cold coupling, and the gains
    `min w (1/(1200 C k))` have a divergent sum, then the last cold couplings of the doublings
    are unbounded: there are cold boxes at arbitrarily large couplings.  (No rate follows.) -/
theorem lastCold_dyadic_tendsto_of_slopes {M : ℕ} (hM : 0 < M) (C : ℕ → ℝ) (hC : ∀ k, 0 < C k)
    {w : ℝ} (hw : 0 < w)
    (hderiv : ∀ (k : ℕ) (ξ : ℝ), lastCold (2 ^ k * M) < ξ → ξ < lastCold (2 ^ k * M) + w →
      su2Slope ξ (2 ^ k * M) ≤ C k)
    (hdiv : Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range k, min w (1 / (1200 * C j))) atTop atTop) :
    Tendsto (fun k : ℕ ↦ lastCold (2 ^ k * M)) atTop atTop :=
  lastCold_dyadic_tendsto_atTop hM (fun k ↦ min w (1 / (1200 * C k)))
    (fun k ↦ lastCold_double_of_deriv_le (Nat.mul_pos (pow_pos two_pos k) hM) (hC k) hw
      (hderiv k)) hdiv

lemma sixty_four_mul_pow_le (j : ℕ) : 64 * 2 ^ (3 * j) ≤ 13 ^ (j + 2) := by
  have h1 : 2 ^ (3 * j) = 8 ^ j := by
    rw [pow_mul]
    norm_num
  have h2 : 8 ^ j ≤ 13 ^ j := Nat.pow_le_pow_left (by norm_num) j
  calc 64 * 2 ^ (3 * j) = 64 * 8 ^ j := by rw [h1]
    _ ≤ 169 * 13 ^ j := Nat.mul_le_mul (by norm_num) h2
    _ = 13 ^ (j + 2) := by ring

/-- With lane A2's law at one coupling: the last cold coupling of a dyadic side is at most the
    one of a rung that is at least sixty-four times larger. -/
theorem lastCold_dyadic_le_rung {M : ℕ} (hM : 0 < M) {k m : ℕ} (h : 64 * 2 ^ k ≤ 13 ^ m) :
    lastCold (2 ^ k * M) ≤ lastCold (rungN M m) := by
  have hpos : 0 < 2 ^ k * M := Nat.mul_pos (pow_pos two_pos k) hM
  refine le_lastCold (rungN_pos hM m) ?_
  refine Aperanton.SwapDefectEverySide.su2_cold_all_sides (lastCold (2 ^ k * M)) hpos
    (lastCold_mem hpos) ?_
  unfold rungN
  calc 64 * (2 ^ k * M) = (64 * 2 ^ k) * M := by ring
    _ ≤ 13 ^ m * M := Nat.mul_le_mul_right M h

/-- A gain `δ ≥ 0` at every doubling of the base side `M` gives the linear growth
    `lastCold M - 6 δ + m (3 δ) ≤ lastCold (13^m M)` along the rungs. -/
theorem lastCold_rung_ge_linear {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgain : ∀ k : ℕ, lastCold (2 ^ k * M) + δ ≤ lastCold (2 * (2 ^ k * M))) (m : ℕ) :
    lastCold M - 6 * δ + (m : ℝ) * (3 * δ) ≤ lastCold (rungN M m) := by
  rcases Nat.lt_or_ge m 2 with hm | hm
  · have h0 : lastCold M ≤ lastCold (rungN M m) := by
      have h := lastCold_rung_monotone hM (Nat.zero_le m)
      simpa [rungN_zero] using h
    have hm1 : m ≤ 1 := by omega
    have hm' : (m : ℝ) ≤ 1 := by exact_mod_cast hm1
    nlinarith [mul_nonneg (sub_nonneg.mpr hm') hδ]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h1 := lastCold_dyadic_ge_const hM hgain (3 * j)
    have h2 := lastCold_dyadic_le_rung hM (k := 3 * j) (m := 2 + j)
      (by rw [add_comm]; exact sixty_four_mul_pow_le j)
    push_cast at h1 ⊢
    linarith

/-- **THE REDUCTION: A TERM OF `ColdWithARate` FROM A GAIN AT EVERY DOUBLING.**  This is a
    reduction, not a result about the gap: the gain `hgain` is a hypothesis, and it is not
    proved for any `δ > 0` in the tree. -/
def coldWithARate_of_dyadic_gain {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ : 0 < δ)
    (hgain : ∀ k : ℕ, lastCold (2 ^ k * M) + δ ≤ lastCold (2 * (2 ^ k * M))) :
    ColdWithARate Asu2 where
  M := M
  hM := hM
  β_lo := lastCold M - 6 * δ
  δ := 3 * δ
  hδ := mul_pos (by norm_num) hδ
  β_cold := fun m ↦ lastCold (rungN M m)
  hβ_lin := fun m ↦ lastCold_rung_ge_linear hM hδ.le hgain m
  hcold := fun m ↦ lastCold_mem (rungN_pos hM m)

/-- **THE REDUCTION, WEAKEST HYPOTHESIS.**  One coupling per dyadic side: if for one `δ > 0` and
    every `k` the defect of the side `2^k M` at the coupling `lastCold (2^k M) + δ` is at most
    `1/75`, then a term of `ColdWithARate` of the base side `M` and the rate `3 δ` exists. -/
theorem coldWithARate_of_bar_above {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ k : ℕ, Asu2 (lastCold (2 ^ k * M) + δ) (2 ^ k * M) ≤ 1 / 75) :
    ∃ c : ColdWithARate Asu2, c.M = M ∧ c.δ = 3 * δ ∧ c.β_lo = lastCold M - 6 * δ :=
  ⟨coldWithARate_of_dyadic_gain hM hδ fun k ↦
      lastCold_add_le_double (Nat.mul_pos (pow_pos two_pos k) hM) (h k), rfl, rfl, rfl⟩

/-- **THE REDUCTION AS POSED.**  If there are `C > 0` and `w > 0`, the same at every dyadic side
    `N = 2^k M`, with `A(β, N) ≤ 1/80 + C (β - lastCold N)` for `lastCold N ≤ β ≤ lastCold N + w`,
    then a term of `ColdWithARate` of the base side `M` exists, with the rate
    `3 min w (1/(1200 C))`. -/
theorem coldWithARate_of_slope_at_bar {M : ℕ} (hM : 0 < M) {C w : ℝ} (hC : 0 < C) (hw : 0 < w)
    (hslope : ∀ (k : ℕ) (β : ℝ), lastCold (2 ^ k * M) ≤ β → β ≤ lastCold (2 ^ k * M) + w →
      Asu2 β (2 ^ k * M) ≤ 1 / 80 + C * (β - lastCold (2 ^ k * M))) :
    ∃ c : ColdWithARate Asu2, c.M = M ∧ c.δ = 3 * min w (1 / (1200 * C)) ∧
      c.β_lo = lastCold M - 6 * min w (1 / (1200 * C)) :=
  ⟨coldWithARate_of_dyadic_gain hM
      (lt_min hw (one_div_pos.mpr (mul_pos (by norm_num) hC))) fun k ↦
      lastCold_double_of_slope (Nat.mul_pos (pow_pos two_pos k) hM) hC hw (hslope k),
    rfl, rfl, rfl⟩

/-- **THE REDUCTION, DERIVATIVE FORM.**  If the slope `2 E_half[S] - E_full[S]` of every dyadic
    side `2^k M` is at most `C` on the window of the length `w` above its last cold coupling,
    then a term of `ColdWithARate` of the base side `M` exists. -/
theorem coldWithARate_of_deriv_at_bar {M : ℕ} (hM : 0 < M) {C w : ℝ} (hC : 0 < C) (hw : 0 < w)
    (hderiv : ∀ (k : ℕ) (ξ : ℝ), lastCold (2 ^ k * M) < ξ → ξ < lastCold (2 ^ k * M) + w →
      su2Slope ξ (2 ^ k * M) ≤ C) :
    ∃ c : ColdWithARate Asu2, c.M = M ∧ c.δ = 3 * min w (1 / (1200 * C)) ∧
      c.β_lo = lastCold M - 6 * min w (1 / (1200 * C)) :=
  ⟨coldWithARate_of_dyadic_gain hM
      (lt_min hw (one_div_pos.mpr (mul_pos (by norm_num) hC))) fun k ↦
      lastCold_double_of_deriv_le (Nat.mul_pos (pow_pos two_pos k) hM) hC hw (hderiv k),
    rfl, rfl, rfl⟩

/-- **THE REDUCTION FROM `hdoub` ALONE.**  The same with the slope of the side `2^(k+1) M` read
    on the window above `lastCold (2^k M)`; the rate is `3 min w (3/(1600 C))`. -/
theorem coldWithARate_of_slope_side_two {M : ℕ} (hM : 0 < M) {C w : ℝ} (hC : 0 < C)
    (hw : 0 < w)
    (hslope : ∀ (k : ℕ) (β : ℝ), lastCold (2 ^ k * M) ≤ β → β ≤ lastCold (2 ^ k * M) + w →
      Asu2 β (2 * (2 ^ k * M)) ≤
        Asu2 (lastCold (2 ^ k * M)) (2 * (2 ^ k * M)) + C * (β - lastCold (2 ^ k * M))) :
    ∃ c : ColdWithARate Asu2, c.M = M ∧ c.δ = 3 * min w (3 / (1600 * C)) ∧
      c.β_lo = lastCold M - 6 * min w (3 / (1600 * C)) :=
  ⟨coldWithARate_of_dyadic_gain hM
      (lt_min hw (div_pos (by norm_num) (mul_pos (by norm_num) hC))) fun k ↦
      lastCold_double_of_slope_side_two (Nat.mul_pos (pow_pos two_pos k) hM) hC hw (hslope k),
    rfl, rfl, rfl⟩

/-! ### E4. The hypothesis is necessary in the mean -/

/-- At the last cold coupling of the side `2N` the defect of the side `N` has reached `1/75`. -/
theorem bar_le_defect_at_lastCold_double {N : ℕ} (hN : 0 < N) :
    1 / 75 ≤ Asu2 (lastCold (2 * N)) N :=
  defect_ge_of_hot_above_double su2FundRep fun β hβ ↦
    hot_above_lastCold (Nat.mul_pos two_pos hN) hβ

/-- **The gain of a doubling is bounded below by the slope somewhere in between**: there is a
    coupling `ξ` strictly between `lastCold N` and `lastCold (2N)` with
    `1/1200 ≤ A'(ξ, N) (lastCold (2N) - lastCold N)`.  So a bounded sequence of last cold
    couplings forces slopes of the side `N` that grow without bound. -/
theorem exists_slope_ge_of_gain {N : ℕ} (hN : 0 < N) :
    ∃ ξ : ℝ, lastCold N < ξ ∧ ξ < lastCold (2 * N) ∧
      1 / 1200 ≤ su2Slope ξ N * (lastCold (2 * N) - lastCold N) :=
  exists_defectSlope_ge_of_cold_below_hot_above su2FundRep hN (lastCold_pos hN)
    (Aperanton.LastColdAnchors.lastCold_lt_double hN) (lastCold_mem hN)
    fun β hβ ↦ hot_above_lastCold (Nat.mul_pos two_pos hN) hβ

/-- With the proved bound of the slope: `lastCold N + 1/(230400 N⁴) ≤ lastCold (2N)`.  The gain
    is of the order `N⁻⁴`, summable along the doublings: no rate. -/
theorem lastCold_double_gain_slope {N : ℕ} (hN : 0 < N) :
    lastCold N + 1 / (230400 * (N : ℝ) ^ 4) ≤ lastCold (2 * N) := by
  obtain ⟨ξ, h1, h2, h3⟩ := exists_slope_ge_of_gain hN
  have hξ0 : 0 ≤ ξ := (lt_trans (lastCold_pos hN) h1).le
  have hs := (abs_le.mp (su2_abs_slope_le hξ0 N)).2
  have hgap : 0 < lastCold (2 * N) - lastCold N := by linarith
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h4 : 1 / 1200 ≤ 192 * (N : ℝ) ^ 4 * (lastCold (2 * N) - lastCold N) :=
    le_trans h3 (mul_le_mul_of_nonneg_right hs hgap.le)
  have hpos : (0 : ℝ) < 230400 * (N : ℝ) ^ 4 := by positivity
  have h5 : 1 / (230400 * (N : ℝ) ^ 4) ≤ lastCold (2 * N) - lastCold N := by
    rw [div_le_iff₀ hpos]
    nlinarith
  linarith

/-! ### E5. The sign of the slope -/

/-- **THE SLOPE IS NONNEGATIVE AT THE LAST COLD COUPLING.**
    `2 E_half[S] ≥ E_full[S]` at `β = lastCold N`. -/
theorem su2Slope_lastCold_nonneg {N : ℕ} (hN : 0 < N) : 0 ≤ su2Slope (lastCold N) N := by
  refine deriv_nonneg_of_le_right (su2_hasDerivAt_swapDefect (lastCold_pos hN) hN) fun β hβ ↦ ?_
  have h1 := hot_above_lastCold hN hβ
  have h2 := lastCold_bar hN
  change Asu2 (lastCold N) N ≤ Asu2 β N
  linarith

/-- Past a threshold the defect of the side `N` is above any given level. -/
lemma exists_above_level {N : ℕ} (hN : 0 < N) (a : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ β : ℝ, B < β → a < Asu2 β N := by
  obtain ⟨c, hc, hb⟩ := Aperanton.SU2HotWitness.exp_swapDefect_ge hN
  refine ⟨max 1 ((Real.exp a / c) ^ 2), lt_of_lt_of_le one_pos (le_max_left _ _), fun β hβ ↦ ?_⟩
  have h1 : 1 ≤ β := le_trans (le_max_left _ _) hβ.le
  have ht : (Real.exp a / c) ^ 2 < β := lt_of_le_of_lt (le_max_right _ _) hβ
  have hs : Real.exp a / c < Real.sqrt β := (Real.lt_sqrt (by positivity)).mpr ht
  have hlt : Real.exp a < c * Real.sqrt β := by
    rwa [div_lt_iff₀' hc] at hs
  have hexp : Real.exp a < Real.exp (Asu2 β N) := lt_of_lt_of_le hlt (hb β h1)
  exact Real.exp_lt_exp.mp hexp

/-- The couplings at which the defect of the side `N` is at most the level `a`. -/
def belowLevel (N : ℕ) (a : ℝ) : Set ℝ := {β : ℝ | Asu2 β N ≤ a}

/-- The couplings `β ≥ 0` at which the defect of the side `N` is at least the level `a`. -/
def aboveLevel (N : ℕ) (a : ℝ) : Set ℝ := {β : ℝ | 0 ≤ β ∧ a ≤ Asu2 β N}

/-- **THE SLOPE IS NONNEGATIVE AT THE LAST CROSSING OF EVERY LEVEL.**  For every side `N > 0` and
    every level `a > 0` there is a coupling `b > 0` with `A(b, N) = a`, `A(β, N) > a` for every
    `β > b`, and `2 E_half[S] - E_full[S] ≥ 0` at `b`. -/
theorem su2Slope_nonneg_at_last_crossing {N : ℕ} (hN : 0 < N) {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ Asu2 b N = a ∧ (∀ β : ℝ, b < β → a < Asu2 β N) ∧ 0 ≤ su2Slope b N := by
  obtain ⟨B, hB0, hB⟩ := exists_above_level hN a
  have hclosed : IsClosed (belowLevel N a) := isClosed_le (continuous_Asu2 N) continuous_const
  have h0S : (0 : ℝ) ∈ belowLevel N a := by
    change Asu2 0 N ≤ a
    rw [swapDefect4D_beta_zero]
    exact ha.le
  have hbdd : BddAbove (belowLevel N a) := by
    refine ⟨B, fun β hβ ↦ ?_⟩
    by_contra hlt
    have hβ' : Asu2 β N ≤ a := hβ
    exact absurd hβ' (not_le.mpr (hB β (not_le.mp hlt)))
  have hmem : Asu2 (sSup (belowLevel N a)) N ≤ a := hclosed.csSup_mem ⟨0, h0S⟩ hbdd
  have habove : ∀ β : ℝ, sSup (belowLevel N a) < β → a < Asu2 β N := by
    intro β hβ
    by_contra hle
    have hin : β ∈ belowLevel N a := not_lt.mp hle
    exact absurd (le_csSup hbdd hin) (not_le.mpr hβ)
  have hopen : IsOpen {β : ℝ | Asu2 β N < a} := isOpen_lt (continuous_Asu2 N) continuous_const
  have heq : Asu2 (sSup (belowLevel N a)) N = a := by
    refine le_antisymm hmem ?_
    by_contra hlt
    have hlt' : Asu2 (sSup (belowLevel N a)) N < a := not_le.mp hlt
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (sSup (belowLevel N a)) hlt'
    have hin : sSup (belowLevel N a) + ε / 2 ∈ Metric.ball (sSup (belowLevel N a)) ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      have : sSup (belowLevel N a) + ε / 2 - sSup (belowLevel N a) = ε / 2 := by ring
      rw [this, abs_of_pos (by positivity)]
      linarith
    have hcold : Asu2 (sSup (belowLevel N a) + ε / 2) N < a := hball hin
    have hhot := habove (sSup (belowLevel N a) + ε / 2) (by linarith)
    linarith
  have hpos : 0 < sSup (belowLevel N a) := by
    have h0 : Asu2 0 N < a := by
      rw [swapDefect4D_beta_zero]
      exact ha
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
    have hin : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith
    have hcold : Asu2 (ε / 2) N < a := hball hin
    have hin2 : ε / 2 ∈ belowLevel N a := hcold.le
    have := le_csSup hbdd hin2
    linarith
  refine ⟨sSup (belowLevel N a), hpos, heq, habove, ?_⟩
  refine deriv_nonneg_of_le_right (su2_hasDerivAt_swapDefect hpos hN) fun β hβ ↦ ?_
  have h1 := habove β hβ
  change Asu2 (sSup (belowLevel N a)) N ≤ Asu2 β N
  linarith

/-- **THE SLOPE IS NONNEGATIVE AT THE FIRST CROSSING OF EVERY LEVEL.**  For every side `N > 0` and
    every level `a > 0` there is a coupling `b > 0` with `A(b, N) = a`, `A(β, N) < a` for every
    `0 ≤ β < b`, and `2 E_half[S] - E_full[S] ≥ 0` at `b`. -/
theorem su2Slope_nonneg_at_first_crossing {N : ℕ} (hN : 0 < N) {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ Asu2 b N = a ∧ (∀ β : ℝ, 0 ≤ β → β < b → Asu2 β N < a) ∧
      0 ≤ su2Slope b N := by
  obtain ⟨B, hB0, hB⟩ := exists_above_level hN a
  have hclosed : IsClosed (aboveLevel N a) := by
    have h1 : IsClosed {β : ℝ | (0 : ℝ) ≤ β} := isClosed_Ici
    have h2 : IsClosed {β : ℝ | a ≤ Asu2 β N} :=
      isClosed_le continuous_const (continuous_Asu2 N)
    exact h1.and h2
  have hne : (aboveLevel N a).Nonempty :=
    ⟨B + 1, show (0 : ℝ) ≤ B + 1 ∧ a ≤ Asu2 (B + 1) N from
      ⟨by linarith, (hB (B + 1) (by linarith)).le⟩⟩
  have hbdd : BddBelow (aboveLevel N a) := ⟨0, fun β hβ ↦ hβ.1⟩
  have hmem : sInf (aboveLevel N a) ∈ aboveLevel N a := hclosed.csInf_mem hne hbdd
  have hmem1 : 0 ≤ sInf (aboveLevel N a) := hmem.1
  have hmem2 : a ≤ Asu2 (sInf (aboveLevel N a)) N := hmem.2
  have hbelow : ∀ β : ℝ, 0 ≤ β → β < sInf (aboveLevel N a) → Asu2 β N < a := by
    intro β h0 hβ
    by_contra hle
    have hin : β ∈ aboveLevel N a := ⟨h0, not_lt.mp hle⟩
    exact absurd (csInf_le hbdd hin) (not_le.mpr hβ)
  have hpos : 0 < sInf (aboveLevel N a) := by
    rcases hmem1.eq_or_lt with h0 | hlt
    · have h := hmem2
      rw [← h0, swapDefect4D_beta_zero] at h
      linarith
    · exact hlt
  have hopen : IsOpen {β : ℝ | a < Asu2 β N} := isOpen_lt continuous_const (continuous_Asu2 N)
  have heq : Asu2 (sInf (aboveLevel N a)) N = a := by
    refine le_antisymm ?_ hmem2
    by_contra hlt
    have hlt' : a < Asu2 (sInf (aboveLevel N a)) N := not_le.mp hlt
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (sInf (aboveLevel N a)) hlt'
    obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min (ε / 2) (sInf (aboveLevel N a) / 2) := ⟨_, rfl⟩
    have hη0 : 0 < η := by
      rw [hηdef]
      exact lt_min (by linarith) (by linarith)
    have hη1 : η ≤ ε / 2 := by
      rw [hηdef]
      exact min_le_left _ _
    have hη2 : η ≤ sInf (aboveLevel N a) / 2 := by
      rw [hηdef]
      exact min_le_right _ _
    have hin : sInf (aboveLevel N a) - η ∈ Metric.ball (sInf (aboveLevel N a)) ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      have : sInf (aboveLevel N a) - η - sInf (aboveLevel N a) = -η := by ring
      rw [this, abs_neg, abs_of_pos hη0]
      linarith
    have h1 : a < Asu2 (sInf (aboveLevel N a) - η) N := hball hin
    have h2 := hbelow (sInf (aboveLevel N a) - η) (by linarith) (by linarith)
    linarith
  refine ⟨sInf (aboveLevel N a), hpos, heq, hbelow, ?_⟩
  refine deriv_nonneg_of_le_left (su2_hasDerivAt_swapDefect hpos hN) hpos fun β h0 hβ ↦ ?_
  have h1 := hbelow β h0.le hβ
  change Asu2 β N ≤ Asu2 (sInf (aboveLevel N a)) N
  linarith

/-- **Beyond every coupling there is a coupling at which the slope is positive.** -/
theorem su2Slope_pos_beyond {N : ℕ} (hN : 0 < N) (β₀ : ℝ) :
    ∃ β : ℝ, β₀ < β ∧ 0 < su2Slope β N := by
  obtain ⟨c, hc, hb⟩ := Aperanton.SU2HotWitness.exp_swapDefect_ge hN
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = max β₀ 1 := ⟨_, rfl⟩
  have ha1 : 1 ≤ a := by rw [hadef]; exact le_max_right _ _
  have ha0 : β₀ ≤ a := by rw [hadef]; exact le_max_left _ _
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = (Real.exp (Asu2 a N) / c) ^ 2 := ⟨_, rfl⟩
  obtain ⟨β₂, hβ₂def⟩ : ∃ β₂ : ℝ, β₂ = max (a + 1) (T + 1) := ⟨_, rfl⟩
  have h1 : a < β₂ := by
    rw [hβ₂def]
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hT2 : (Real.exp (Asu2 a N) / c) ^ 2 < β₂ := by
    rw [hβ₂def, ← hTdef]
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hs : Real.exp (Asu2 a N) / c < Real.sqrt β₂ := (Real.lt_sqrt (by positivity)).mpr hT2
  have hlt : Real.exp (Asu2 a N) < c * Real.sqrt β₂ := by
    rwa [div_lt_iff₀' hc] at hs
  have hexp : Real.exp (Asu2 a N) < Real.exp (Asu2 β₂ N) :=
    lt_of_lt_of_le hlt (hb β₂ (by linarith))
  have hA : Asu2 a N < Asu2 β₂ N := Real.exp_lt_exp.mp hexp
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ Asu2 x N)
    (fun x : ℝ ↦ su2Slope x N) h1 (continuous_Asu2 N).continuousOn
    (fun x hx ↦ su2_hasDerivAt_swapDefect (by linarith [hx.1]) hN)
  refine ⟨ξ, by linarith [hξ.1], ?_⟩
  have hξe' : su2Slope ξ N = (Asu2 β₂ N - Asu2 a N) / (β₂ - a) := hξe
  rw [hξe']
  exact div_pos (by linarith) (by linarith)

end SU2

end

end Aperanton.Klitys

#print axioms Aperanton.Klitys.hasDerivAt_wilsonPartition4D
#print axioms Aperanton.Klitys.hasDerivAt_log_wilsonPartition4D
#print axioms Aperanton.Klitys.hasDerivAt_swapDefect4D
#print axioms Aperanton.Klitys.log_wilsonPartition4D_tangent
#print axioms Aperanton.Klitys.ymExpect4D_plaqSum_mono
#print axioms Aperanton.Klitys.ymExpect4D_plaqSum_nonneg_of_mean_zero
#print axioms Aperanton.Klitys.abs_ymExpect4D_plaqSum_le
#print axioms Aperanton.Klitys.defectSlope_le_window
#print axioms Aperanton.Klitys.defectSlope_ge_window
#print axioms Aperanton.Klitys.carrier_abs_defectSlope_le
#print axioms Aperanton.Klitys.bar_seventy_five
#print axioms Aperanton.Klitys.swapDefect4D_doubling_sharp
#print axioms Aperanton.Klitys.swapDefect4D_double_of_le_seventy_five
#print axioms Aperanton.Klitys.defect_ge_of_hot_above_double
#print axioms Aperanton.Klitys.exists_defectSlope_ge_of_cold_below_hot_above
#print axioms Aperanton.Klitys.su2_hasDerivAt_swapDefect
#print axioms Aperanton.Klitys.su2_swapDefect_hasDerivAt_expectations
#print axioms Aperanton.Klitys.su2_deriv_swapDefect
#print axioms Aperanton.Klitys.su2_abs_slope_le
#print axioms Aperanton.Klitys.su2Slope_le_window
#print axioms Aperanton.Klitys.su2Slope_ge_window
#print axioms Aperanton.Klitys.su2Slope_le_of_specific_heat
#print axioms Aperanton.Klitys.su2Slope_le_of_slope_modulus
#print axioms Aperanton.Klitys.su2_double_of_le_seventy_five
#print axioms Aperanton.Klitys.lastCold_add_le_double
#print axioms Aperanton.Klitys.lastCold_double_of_slope
#print axioms Aperanton.Klitys.lastCold_double_of_deriv_le
#print axioms Aperanton.Klitys.lastCold_double_of_slope_side_two
#print axioms Aperanton.Klitys.lastCold_dyadic_ge
#print axioms Aperanton.Klitys.lastCold_dyadic_tendsto_atTop
#print axioms Aperanton.Klitys.lastCold_dyadic_tendsto_of_slopes
#print axioms Aperanton.Klitys.lastCold_dyadic_le_rung
#print axioms Aperanton.Klitys.lastCold_rung_ge_linear
#print axioms Aperanton.Klitys.coldWithARate_of_dyadic_gain
#print axioms Aperanton.Klitys.coldWithARate_of_bar_above
#print axioms Aperanton.Klitys.coldWithARate_of_slope_at_bar
#print axioms Aperanton.Klitys.coldWithARate_of_deriv_at_bar
#print axioms Aperanton.Klitys.coldWithARate_of_slope_side_two
#print axioms Aperanton.Klitys.bar_le_defect_at_lastCold_double
#print axioms Aperanton.Klitys.exists_slope_ge_of_gain
#print axioms Aperanton.Klitys.lastCold_double_gain_slope
#print axioms Aperanton.Klitys.su2Slope_lastCold_nonneg
#print axioms Aperanton.Klitys.su2Slope_nonneg_at_last_crossing
#print axioms Aperanton.Klitys.su2Slope_nonneg_at_first_crossing
#print axioms Aperanton.Klitys.su2Slope_pos_beyond
