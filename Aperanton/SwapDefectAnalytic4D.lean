/-
  Aperanton/SwapDefectAnalytic4D.lean -- ΚΛΙΤΥΣ (`klitys`), ADDENDUM I: THE SWAP DEFECT IS
    REAL-ANALYTIC IN THE COUPLING; THE SIGN OF ITS SLOPE ON INTERVALS; ITS CURVATURE.
    Lane A15 of 2026-11-15, second module (the first is `SwapDefectSlope4D.lean`, commit
    `45bc80a96a`).

  Serves: `DOCS/III-KLITYS-ADDENDUM-I-THE-ANALYTIC-DEFECT.md`.

  `A(β, N) = swapDefect4D G s β N`; `S = plaqSum s`; `E` the tree's `ymExpect4D`;
  `defectSlope = 2 E_half[S] - E_full[S]` is the slope of the first module; `lastCold N` is the
  last cold coupling of `LastColdCoupling.lean`.

  WHAT IT PROVES.
    G. ANALYTICITY (every compact group, every continuous plaquette function).  The partition
       function is the moment generating function of the action sum under the Haar measure of
       the links (`wilsonPartition4D_eq_mgf`, by `rfl`), so Mathlib's theorems on moment
       generating functions apply: `analyticAt_log_wilsonPartition4D` (`log Z` is real-analytic
       at every real coupling), `analyticAt_ymExpect4D_plaqSum` (the mean action is),
       `analyticAt_defectSlope` (the slope is, at every real coupling),
       `analyticAt_swapDefect4D` (the defect is, at every `β > 0`; the tree's defect is constant
       on `β ≤ 0`, so its analyticity is stated at positive couplings only).
    H. THE CURVATURE.  `hasDerivAt_ymExpect4D_plaqSum`: `d/dβ E_β[S] = E_β[S²] - E_β[S]²`
       (`actionVariance`).  `hasDerivAt_defectSlope`: the slope has the derivative
       `defectCurvature = 2 Var_half(S) - Var_full(S)` at every coupling.
    I. ISOLATED ZEROS.  `defectSlope_isolated_zeros`: if the slope is not identically zero, its
       zeros are isolated (every compact group).
    J. THE SIGN ON INTERVALS, Wilson's SU(2) theory, every side `N > 0`:
       `su2Slope_isolated_zeros`;
       `su2Slope_pos_above_lastCold`: there is `ε > 0` with `A' > 0` on
       `(lastCold N, lastCold N + ε)`; `su2_defect_strictMonoOn_above_lastCold`;
       `su2Slope_pos_near_zero`: there is `ε > 0` with `A' > 0` on `(0, ε)`;
       `su2Slope_pos_after_last_crossing`, `su2Slope_pos_before_first_crossing`: the same beside
       the last and the first crossing of every level `a > 0`;
       `su2_level_isolated`: at `b > 0` the defect takes each value at isolated couplings.
       THE LENGTH `ε` DEPENDS ON THE SIDE AND NO LOWER BOUND OF IT IS PROVED; at the endpoint
       the slope is only known to be `≥ 0` (first module).
    K. THE REDUCTION WITH A WEAKER HYPOTHESIS.  `lastCold_double_of_slope_below_bar`: the bound
       `C` of the slope is asked only at the couplings of the window at which the defect of the
       side `N` is still at most `1/75`; then `lastCold (2N) ≥ lastCold N + min w (1/(2400 C))`.
       `coldWithARate_of_slope_below_bar`: the term of `ColdWithARate` FROM THAT HYPOTHESIS.
    L. CONDITIONAL, FROM THE CURVATURE.  `su2Slope_le_of_curvature`: a bound `K ≥ 0` of
       `2 Var_half(S) - Var_full(S)` on the window `(β - t, β)` gives `A'(β) ≤ A(β)/t + K t`;
       `lastCold_double_of_curvature`, `coldWithARate_of_curvature_at_bar`: a bound `K` of the
       curvature, free of the side, on a window around the last cold coupling gives a term of
       `ColdWithARate`.  THE HYPOTHESIS IS NOT PROVED.

  WHAT IT REFUSES.  Part J holds for every gauge carrier that has a last cold coupling and a
  slope that is not identically zero: it passes no control, it gives no rate, and it says
  nothing on the hypothesis of the reduction (a positive slope is the opposite side of a bound
  from above).  Parts K and L are REDUCTIONS, not results about the gap: no term of
  `ColdWithARate` is constructed without a hypothesis, and neither hypothesis is proved here or
  anywhere in the tree.  No bound of the slope below the order `N⁴` is proved.  The tools are
  classical (`W = 0`): a moment generating function of a bounded variable is entire; the zeros of
  a nonzero analytic function are isolated.

  Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/
import Aperanton.SwapDefectSlope4D

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.setOption false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Aperanton.Klitys

open Filter Set Topology MeasureTheory ProbabilityTheory
open Aperanton Aperanton.LatticeGaugeModel4D

noncomputable section

/-! ## Preliminaries. Four lemmas of real analysis -/

/-- A continuous function without zeros on an open interval has one sign on it. -/
lemma const_sign_Ioo {Φ : ℝ → ℝ} (hc : Continuous Φ) {u v : ℝ}
    (hne : ∀ x : ℝ, u < x → x < v → Φ x ≠ 0) {x₀ : ℝ} (hu : u < x₀) (hv : x₀ < v) :
    (0 < Φ x₀ → ∀ x : ℝ, u < x → x < v → 0 < Φ x) ∧
      (Φ x₀ < 0 → ∀ x : ℝ, u < x → x < v → Φ x < 0) := by
  constructor
  · intro h0 x hx1 hx2
    by_contra hnot
    have hlt : Φ x < 0 := lt_of_le_of_ne (not_lt.mp hnot) (hne x hx1 hx2)
    have hmem : (0 : ℝ) ∈ Set.uIcc (Φ x) (Φ x₀) := Set.mem_uIcc.mpr (Or.inl ⟨hlt.le, h0.le⟩)
    obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc hc.continuousOn hmem
    rcases Set.mem_uIcc.mp hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne z (by linarith) (by linarith) hz0
    · exact hne z (by linarith) (by linarith) hz0
  · intro h0 x hx1 hx2
    by_contra hnot
    have hgt : 0 < Φ x := lt_of_le_of_ne (not_lt.mp hnot) (Ne.symm (hne x hx1 hx2))
    have hmem : (0 : ℝ) ∈ Set.uIcc (Φ x₀) (Φ x) := Set.mem_uIcc.mpr (Or.inl ⟨h0.le, hgt.le⟩)
    obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc hc.continuousOn hmem
    rcases Set.mem_uIcc.mp hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne z (by linarith) (by linarith) hz0
    · exact hne z (by linarith) (by linarith) hz0

/-- Isolated zeros at `b`, as a radius. -/
lemma exists_radius_ne_zero {Φ : ℝ → ℝ} {b : ℝ} (hne : ∀ᶠ x in 𝓝[≠] b, Φ x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, x ≠ b → |x - b| < r → Φ x ≠ 0 := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hne)
  refine ⟨r, hr, fun x hxb hx ↦ ?_⟩
  have hd : dist x b < r := by
    rw [Real.dist_eq]
    exact hx
  exact h hd hxb

/-- **To the right of a point where the derivative has isolated zeros and the function does not
    fall, the derivative is positive on an interval.** -/
lemma deriv_pos_right_of_isolated {Ψ Φ : ℝ → ℝ} {b ε₀ : ℝ} (hε₀ : 0 < ε₀) (hΦc : Continuous Φ)
    (hΨc : ContinuousOn Ψ (Set.Icc b (b + ε₀)))
    (hΨd : ∀ x : ℝ, b < x → x < b + ε₀ → HasDerivAt Ψ (Φ x) x)
    (hne : ∀ᶠ x in 𝓝[≠] b, Φ x ≠ 0)
    (hinc : ∀ x : ℝ, b < x → x < b + ε₀ → Ψ b ≤ Ψ x) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ ∀ x : ℝ, b < x → x < b + ε → 0 < Φ x := by
  obtain ⟨r, hr, hr0⟩ := exists_radius_ne_zero hne
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min r ε₀ := ⟨_, rfl⟩
  have hε : 0 < ε := by
    rw [hεdef]
    exact lt_min hr hε₀
  have hεr : ε ≤ r := by
    rw [hεdef]
    exact min_le_left _ _
  have hεε : ε ≤ ε₀ := by
    rw [hεdef]
    exact min_le_right _ _
  have hne' : ∀ x : ℝ, b < x → x < b + ε → Φ x ≠ 0 := fun x h1 h2 ↦ by
    refine hr0 x h1.ne' ?_
    rw [abs_of_pos (by linarith)]
    linarith
  have hsign := const_sign_Ioo hΦc hne' (x₀ := b + ε / 2) (by linarith) (by linarith)
  refine ⟨ε, hε, hεε, ?_⟩
  rcases lt_or_gt_of_ne (hne' (b + ε / 2) (by linarith) (by linarith)) with hneg | hpos
  · exfalso
    have hall := hsign.2 hneg
    obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope Ψ Φ (by linarith : b < b + ε / 2)
      (hΨc.mono (Set.Icc_subset_Icc le_rfl (by linarith)))
      (fun x hx ↦ hΨd x hx.1 (by linarith [hx.2]))
    have h1 := hall ξ hξ.1 (by linarith [hξ.2])
    have h2 := hinc (b + ε / 2) (by linarith) (by linarith)
    have e : b + ε / 2 - b = ε / 2 := by ring
    rw [e] at hξe
    have h3 : Φ ξ * (ε / 2) = Ψ (b + ε / 2) - Ψ b := by
      rw [hξe]
      exact div_mul_cancel₀ _ (half_pos hε).ne'
    have h4 := mul_neg_of_neg_of_pos h1 (half_pos hε)
    linarith
  · exact hsign.1 hpos

/-- **To the left of a point where the derivative has isolated zeros and below whose value the
    function stays, the derivative is positive on an interval.** -/
lemma deriv_pos_left_of_isolated {Ψ Φ : ℝ → ℝ} {b ε₀ : ℝ} (hε₀ : 0 < ε₀) (hΦc : Continuous Φ)
    (hΨc : ContinuousOn Ψ (Set.Icc (b - ε₀) b))
    (hΨd : ∀ x : ℝ, b - ε₀ < x → x < b → HasDerivAt Ψ (Φ x) x)
    (hne : ∀ᶠ x in 𝓝[≠] b, Φ x ≠ 0)
    (hinc : ∀ x : ℝ, b - ε₀ < x → x < b → Ψ x ≤ Ψ b) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ ∀ x : ℝ, b - ε < x → x < b → 0 < Φ x := by
  obtain ⟨r, hr, hr0⟩ := exists_radius_ne_zero hne
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min r ε₀ := ⟨_, rfl⟩
  have hε : 0 < ε := by
    rw [hεdef]
    exact lt_min hr hε₀
  have hεr : ε ≤ r := by
    rw [hεdef]
    exact min_le_left _ _
  have hεε : ε ≤ ε₀ := by
    rw [hεdef]
    exact min_le_right _ _
  have hne' : ∀ x : ℝ, b - ε < x → x < b → Φ x ≠ 0 := fun x h1 h2 ↦ by
    refine hr0 x h2.ne ?_
    rw [abs_of_neg (by linarith)]
    linarith
  have hsign := const_sign_Ioo hΦc hne' (x₀ := b - ε / 2) (by linarith) (by linarith)
  refine ⟨ε, hε, hεε, ?_⟩
  rcases lt_or_gt_of_ne (hne' (b - ε / 2) (by linarith) (by linarith)) with hneg | hpos
  · exfalso
    have hall := hsign.2 hneg
    obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope Ψ Φ (by linarith : b - ε / 2 < b)
      (hΨc.mono (Set.Icc_subset_Icc (by linarith) le_rfl))
      (fun x hx ↦ hΨd x (by linarith [hx.1]) hx.2)
    have h1 := hall ξ (by linarith [hξ.1]) hξ.2
    have h2 := hinc (b - ε / 2) (by linarith) (by linarith)
    have e : b - (b - ε / 2) = ε / 2 := by ring
    rw [e] at hξe
    have h3 : Φ ξ * (ε / 2) = Ψ b - Ψ (b - ε / 2) := by
      rw [hξe]
      exact div_mul_cancel₀ _ (half_pos hε).ne'
    have h4 := mul_neg_of_neg_of_pos h1 (half_pos hε)
    linarith
  · exact hsign.1 hpos

section General

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Part G. Analyticity in the coupling -/

/-- **The partition function is the moment generating function of the action sum** under the
    Haar measure of the links. -/
lemma wilsonPartition4D_eq_mgf (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    wilsonPartition4D G s β N = mgf (plaqSum s) (linkHaar4D G N) β := rfl

lemma integrableExpSet_plaqSum {s : G → ℝ} (hs : Continuous s) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] :
    integrableExpSet (plaqSum s) (linkHaar4D G N) = Set.univ := by
  refine Set.eq_univ_of_forall fun t ↦ ?_
  exact integrable_continuous_linkHaar4D G
    (Real.continuous_exp.comp (continuous_const.mul (continuous_plaqSum hs)))

lemma mem_interior_integrableExpSet_plaqSum {s : G → ℝ} (hs : Continuous s) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (β : ℝ) :
    β ∈ interior (integrableExpSet (plaqSum s) (linkHaar4D G N)) := by
  rw [integrableExpSet_plaqSum hs N, interior_univ]
  exact Set.mem_univ β

/-- **`log Z` is real-analytic in the coupling**, at every real coupling. -/
theorem analyticAt_log_wilsonPartition4D {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    AnalyticAt ℝ (fun b : ℝ ↦ Real.log (wilsonPartition4D G s b N)) β :=
  analyticAt_cgf (X := plaqSum s) (μ := linkHaar4D G N)
    (mem_interior_integrableExpSet_plaqSum hs N β)

/-- The mean action is the derivative of the cumulant generating function. -/
lemma ymExpect4D_plaqSum_eq_deriv_cgf {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    ymExpect4D G s β N (plaqSum s) = deriv (cgf (plaqSum s) (linkHaar4D G N)) β :=
  ((hasDerivAt_log_wilsonPartition4D hs β N).deriv).symm

/-- **The mean action is real-analytic in the coupling.** -/
theorem analyticAt_ymExpect4D_plaqSum {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    AnalyticAt ℝ (fun b : ℝ ↦ ymExpect4D G s b N (plaqSum s)) β := by
  have h := (analyticAt_cgf (X := plaqSum s) (μ := linkHaar4D G N)
    (mem_interior_integrableExpSet_plaqSum hs N β)).deriv
  have e : (fun b : ℝ ↦ ymExpect4D G s b N (plaqSum s)) =
      deriv (cgf (plaqSum s) (linkHaar4D G N)) :=
    funext fun b ↦ ymExpect4D_plaqSum_eq_deriv_cgf hs b N
  rw [e]
  exact h

/-! ## Part H. The variance of the action and the curvature of the defect -/

/-- The variance of the action sum under the Wilson measure: `E_β[S²] - E_β[S]²`. -/
def actionVariance (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : ℝ :=
  ymExpect4D G s β N (fun U ↦ plaqSum s U ^ 2) - ymExpect4D G s β N (plaqSum s) ^ 2

/-- **The derivative of the mean action in the coupling is the variance of the action.** -/
theorem hasDerivAt_ymExpect4D_plaqSum {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    HasDerivAt (fun b : ℝ ↦ ymExpect4D G s b N (plaqSum s)) (actionVariance s β N) β := by
  have hmem := mem_interior_integrableExpSet_plaqSum hs N β
  have han := (analyticAt_cgf (X := plaqSum s) (μ := linkHaar4D G N) hmem).deriv
  have hd := han.differentiableAt.hasDerivAt
  have h2 := iteratedDeriv_two_cgf (X := plaqSum s) (μ := linkHaar4D G N) hmem
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
  have e : (fun b : ℝ ↦ ymExpect4D G s b N (plaqSum s)) =
      deriv (cgf (plaqSum s) (linkHaar4D G N)) :=
    funext fun b ↦ ymExpect4D_plaqSum_eq_deriv_cgf hs b N
  rw [e]
  have hval : deriv (deriv (cgf (plaqSum s) (linkHaar4D G N))) β = actionVariance s β N := by
    rw [h2, ← ymExpect4D_plaqSum_eq_deriv_cgf hs β N]
    unfold actionVariance
    congr 1
    unfold ymExpect4D
    rw [wilsonPartition4D_eq_mgf]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    show plaqSum s U ^ 2 * Real.exp (β * plaqSum s U) =
      wilsonBoltzmann4D s β U * plaqSum s U ^ 2
    rw [wilsonBoltzmann4D_eq_exp_plaqSum]
    ring
  rw [hval] at hd
  exact hd

/-- The variance of the action of the half box `(L, 2L, 2L, 2L)` (`0` at the side `0`). -/
def actionVarianceHalf (s : G → ℝ) (β : ℝ) (L : ℕ) : ℝ :=
  if hL : 0 < L then
    letI : NeZero L := ⟨hL.ne'⟩
    actionVariance (G := G) s β (boxHalf4D L)
  else 0

/-- The variance of the action of the full box `(2L, 2L, 2L, 2L)` (`0` at the side `0`). -/
def actionVarianceFull (s : G → ℝ) (β : ℝ) (L : ℕ) : ℝ :=
  if hL : 0 < L then
    letI : NeZero L := ⟨hL.ne'⟩
    actionVariance (G := G) s β (boxFull4D L)
  else 0

/-- The curvature of the swap defect in the coupling: `2 Var_half(S) - Var_full(S)`. -/
def defectCurvature (s : G → ℝ) (β : ℝ) (L : ℕ) : ℝ :=
  2 * actionVarianceHalf s β L - actionVarianceFull s β L

lemma actionVarianceHalf_of_pos (s : G → ℝ) (β : ℝ) {L : ℕ} (hL : 0 < L) :
    letI : NeZero L := ⟨hL.ne'⟩
    actionVarianceHalf s β L = actionVariance (G := G) s β (boxHalf4D L) := by
  unfold actionVarianceHalf
  simp [hL]

lemma actionVarianceFull_of_pos (s : G → ℝ) (β : ℝ) {L : ℕ} (hL : 0 < L) :
    letI : NeZero L := ⟨hL.ne'⟩
    actionVarianceFull s β L = actionVariance (G := G) s β (boxFull4D L) := by
  unfold actionVarianceFull
  simp [hL]

theorem hasDerivAt_meanActionHalf {s : G → ℝ} (hs : Continuous s) (β : ℝ) (L : ℕ) :
    HasDerivAt (fun b : ℝ ↦ meanActionHalf s b L) (actionVarianceHalf s β L) β := by
  by_cases hL : 0 < L
  · have : NeZero L := ⟨hL.ne'⟩
    have e : (fun b : ℝ ↦ meanActionHalf s b L) =
        fun b ↦ ymExpect4D G s b (boxHalf4D L) (plaqSum s) :=
      funext fun b ↦ meanActionHalf_of_pos s b hL
    rw [e, actionVarianceHalf_of_pos s β hL]
    exact hasDerivAt_ymExpect4D_plaqSum hs β (boxHalf4D L)
  · have e : (fun b : ℝ ↦ meanActionHalf s b L) = fun _ ↦ (0 : ℝ) := by
      funext b
      unfold meanActionHalf
      simp [hL]
    have ev : actionVarianceHalf s β L = 0 := by
      unfold actionVarianceHalf
      simp [hL]
    rw [e, ev]
    exact hasDerivAt_const β 0

theorem hasDerivAt_meanActionFull {s : G → ℝ} (hs : Continuous s) (β : ℝ) (L : ℕ) :
    HasDerivAt (fun b : ℝ ↦ meanActionFull s b L) (actionVarianceFull s β L) β := by
  by_cases hL : 0 < L
  · have : NeZero L := ⟨hL.ne'⟩
    have e : (fun b : ℝ ↦ meanActionFull s b L) =
        fun b ↦ ymExpect4D G s b (boxFull4D L) (plaqSum s) :=
      funext fun b ↦ meanActionFull_of_pos s b hL
    rw [e, actionVarianceFull_of_pos s β hL]
    exact hasDerivAt_ymExpect4D_plaqSum hs β (boxFull4D L)
  · have e : (fun b : ℝ ↦ meanActionFull s b L) = fun _ ↦ (0 : ℝ) := by
      funext b
      unfold meanActionFull
      simp [hL]
    have ev : actionVarianceFull s β L = 0 := by
      unfold actionVarianceFull
      simp [hL]
    rw [e, ev]
    exact hasDerivAt_const β 0

/-- **THE CURVATURE OF THE SWAP DEFECT.**  At every coupling and every side the slope
    `2 E_half[S] - E_full[S]` has the derivative `2 Var_half(S) - Var_full(S)`. -/
theorem hasDerivAt_defectSlope {s : G → ℝ} (hs : Continuous s) (β : ℝ) (L : ℕ) :
    HasDerivAt (fun b : ℝ ↦ defectSlope s b L) (defectCurvature s β L) β := by
  have h1 := (hasDerivAt_meanActionHalf hs β L).const_mul 2
  have h2 := hasDerivAt_meanActionFull hs β L
  exact (h1.sub h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun b ↦ rfl)

theorem analyticAt_meanActionHalf {s : G → ℝ} (hs : Continuous s) (β : ℝ) (L : ℕ) :
    AnalyticAt ℝ (fun b : ℝ ↦ meanActionHalf s b L) β := by
  by_cases hL : 0 < L
  · have : NeZero L := ⟨hL.ne'⟩
    have e : (fun b : ℝ ↦ meanActionHalf s b L) =
        fun b ↦ ymExpect4D G s b (boxHalf4D L) (plaqSum s) :=
      funext fun b ↦ meanActionHalf_of_pos s b hL
    rw [e]
    exact analyticAt_ymExpect4D_plaqSum hs β (boxHalf4D L)
  · have e : (fun b : ℝ ↦ meanActionHalf s b L) = fun _ ↦ (0 : ℝ) := by
      funext b
      unfold meanActionHalf
      simp [hL]
    rw [e]
    exact analyticAt_const

theorem analyticAt_meanActionFull {s : G → ℝ} (hs : Continuous s) (β : ℝ) (L : ℕ) :
    AnalyticAt ℝ (fun b : ℝ ↦ meanActionFull s b L) β := by
  by_cases hL : 0 < L
  · have : NeZero L := ⟨hL.ne'⟩
    have e : (fun b : ℝ ↦ meanActionFull s b L) =
        fun b ↦ ymExpect4D G s b (boxFull4D L) (plaqSum s) :=
      funext fun b ↦ meanActionFull_of_pos s b hL
    rw [e]
    exact analyticAt_ymExpect4D_plaqSum hs β (boxFull4D L)
  · have e : (fun b : ℝ ↦ meanActionFull s b L) = fun _ ↦ (0 : ℝ) := by
      funext b
      unfold meanActionFull
      simp [hL]
    rw [e]
    exact analyticAt_const

/-- **THE SLOPE OF THE SWAP DEFECT IS REAL-ANALYTIC IN THE COUPLING**, at every real coupling. -/
theorem analyticAt_defectSlope {s : G → ℝ} (hs : Continuous s) (β : ℝ) (L : ℕ) :
    AnalyticAt ℝ (fun b : ℝ ↦ defectSlope s b L) β :=
  ((analyticAt_const (v := (2 : ℝ)) (x := β)).fun_mul (analyticAt_meanActionHalf hs β L)).fun_sub
    (analyticAt_meanActionFull hs β L)

theorem continuous_defectSlope {s : G → ℝ} (hs : Continuous s) (L : ℕ) :
    Continuous fun b : ℝ ↦ defectSlope s b L :=
  continuous_iff_continuousAt.mpr fun b ↦ (analyticAt_defectSlope hs b L).continuousAt

/-- **THE SWAP DEFECT IS REAL-ANALYTIC IN THE COUPLING** at every positive coupling and every
    positive side. -/
theorem analyticAt_swapDefect4D {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 < β)
    {L : ℕ} (hL : 0 < L) :
    AnalyticAt ℝ (fun b : ℝ ↦ swapDefect4D G s b L) β := by
  have : NeZero L := ⟨hL.ne'⟩
  have h1 := (analyticAt_const (v := (2 : ℝ)) (x := β)).fun_mul
    (analyticAt_log_wilsonPartition4D hs β (boxHalf4D L))
  have h2 := analyticAt_log_wilsonPartition4D hs β (boxFull4D L)
  refine (h1.fun_sub h2).congr ?_
  filter_upwards [lt_mem_nhds hβ] with b hb
  exact (swapDefect4D_of_nonneg G s hb.le hL).symm

/-! ## Part I. The zeros of the slope are isolated -/

/-- **If the slope of the swap defect is not identically zero, its zeros are isolated**: around
    every real coupling `b` there is a punctured neighbourhood without a zero of the slope. -/
theorem defectSlope_isolated_zeros {s : G → ℝ} (hs : Continuous s) {L : ℕ}
    (hex : ∃ β₁ : ℝ, defectSlope s β₁ L ≠ 0) (b : ℝ) :
    ∀ᶠ x in 𝓝[≠] b, defectSlope s x L ≠ 0 := by
  rcases (analyticAt_defectSlope hs b L).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    obtain ⟨β₁, hβ₁⟩ := hex
    have hU : AnalyticOnNhd ℝ (fun x : ℝ ↦ defectSlope s x L) Set.univ :=
      fun x _ ↦ analyticAt_defectSlope hs x L
    have h0 := hU.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ b) h
    exact hβ₁ (h0 (Set.mem_univ β₁))
  · exact h

end General

/-! ## Part J. Wilson's SU(2) theory: the sign of the slope on intervals -/

section SU2

open Aperanton.ClayYangMillsDefs Aperanton.ContinuumRungBridge4D Aperanton.LastColdCoupling

local notation "Asu2" =>
  swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq

/-- The SU(2) slope is real-analytic in the coupling at every real coupling. -/
theorem su2Slope_analyticAt (β : ℝ) (N : ℕ) : AnalyticAt ℝ (fun b : ℝ ↦ su2Slope b N) β :=
  analyticAt_defectSlope su2_continuous_plaq β N

theorem su2Slope_continuous (N : ℕ) : Continuous fun b : ℝ ↦ su2Slope b N :=
  continuous_defectSlope su2_continuous_plaq N

/-- The SU(2) defect is real-analytic in the coupling at every `β > 0`, `N > 0`. -/
theorem su2_swapDefect_analyticAt {β : ℝ} (hβ : 0 < β) {N : ℕ} (hN : 0 < N) :
    AnalyticAt ℝ (fun b : ℝ ↦ Asu2 b N) β :=
  analyticAt_swapDefect4D su2_continuous_plaq hβ hN

/-- The curvature of the SU(2) swap defect: `2 Var_half(S) - Var_full(S)`. -/
def su2Curvature (β : ℝ) (N : ℕ) : ℝ :=
  defectCurvature (G := SU2Group) su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N

/-- **THE CURVATURE OF THE SU(2) DEFECT**: the slope has the derivative
    `2 Var_half(S) - Var_full(S)` at every coupling. -/
theorem su2_hasDerivAt_slope (β : ℝ) (N : ℕ) :
    HasDerivAt (fun b : ℝ ↦ su2Slope b N) (su2Curvature β N) β :=
  hasDerivAt_defectSlope su2_continuous_plaq β N

/-- The curvature in the tree's expectations. -/
theorem su2Curvature_eq_expectations (β : ℝ) {N : ℕ} (hN : 0 < N) :
    letI : NeZero N := ⟨hN.ne'⟩
    su2Curvature β N =
      2 * (ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
            (boxHalf4D N)
            (fun U ↦ plaqSum su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq U ^ 2) -
          ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
            (boxHalf4D N) (plaqSum su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) ^ 2) -
        (ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
            (boxFull4D N)
            (fun U ↦ plaqSum su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq U ^ 2) -
          ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
            (boxFull4D N) (plaqSum su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) ^ 2) := by
  unfold su2Curvature defectCurvature
  rw [actionVarianceHalf_of_pos _ β hN, actionVarianceFull_of_pos _ β hN]
  rfl

/-- **THE ZEROS OF THE SU(2) SLOPE ARE ISOLATED**, at every side `N > 0`. -/
theorem su2Slope_isolated_zeros {N : ℕ} (hN : 0 < N) (b : ℝ) :
    ∀ᶠ x in 𝓝[≠] b, su2Slope x N ≠ 0 := by
  obtain ⟨β₁, _, hβ₁⟩ := su2Slope_pos_beyond hN 0
  exact defectSlope_isolated_zeros su2_continuous_plaq ⟨β₁, hβ₁.ne'⟩ b

/-- **THE SLOPE IS POSITIVE ON AN INTERVAL ABOVE THE LAST COLD COUPLING.**  For every side
    `N > 0` there is `ε > 0` with `2 E_half[S] - E_full[S] > 0` at every coupling of
    `(lastCold N, lastCold N + ε)`.  The length `ε` depends on the side. -/
theorem su2Slope_pos_above_lastCold {N : ℕ} (hN : 0 < N) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, lastCold N < x → x < lastCold N + ε → 0 < su2Slope x N := by
  obtain ⟨ε, hε, _, h⟩ := deriv_pos_right_of_isolated (Ψ := fun x : ℝ ↦ Asu2 x N)
    (Φ := fun x : ℝ ↦ su2Slope x N) (b := lastCold N) (ε₀ := 1) one_pos (su2Slope_continuous N)
    (continuous_Asu2 N).continuousOn
    (fun x hx _ ↦ su2_hasDerivAt_swapDefect (lt_trans (lastCold_pos hN) hx) hN)
    (su2Slope_isolated_zeros hN (lastCold N))
    (fun x hx _ ↦ by
      have h1 := hot_above_lastCold hN hx
      have h2 := lastCold_bar hN
      show Asu2 (lastCold N) N ≤ Asu2 x N
      linarith)
  exact ⟨ε, hε, h⟩

/-- Above the last cold coupling the defect is strictly increasing on an interval. -/
theorem su2_defect_strictMonoOn_above_lastCold {N : ℕ} (hN : 0 < N) :
    ∃ ε : ℝ, 0 < ε ∧
      StrictMonoOn (fun x : ℝ ↦ Asu2 x N) (Set.Icc (lastCold N) (lastCold N + ε)) := by
  obtain ⟨ε, hε, h⟩ := su2Slope_pos_above_lastCold hN
  refine ⟨ε, hε, strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_Asu2 N).continuousOn
    fun x hx ↦ ?_⟩
  rw [interior_Icc] at hx
  rw [su2_deriv_swapDefect (lt_trans (lastCold_pos hN) hx.1) hN]
  exact h x hx.1 hx.2

/-- **THE SLOPE IS POSITIVE ON AN INTERVAL TO THE RIGHT OF THE COUPLING ZERO.**  For every side
    `N > 0` there is `ε > 0` with `2 E_half[S] - E_full[S] > 0` on `(0, ε)`. -/
theorem su2Slope_pos_near_zero {N : ℕ} (hN : 0 < N) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, 0 < x → x < ε → 0 < su2Slope x N := by
  obtain ⟨ε, hε, _, h⟩ := deriv_pos_right_of_isolated (Ψ := fun x : ℝ ↦ Asu2 x N)
    (Φ := fun x : ℝ ↦ su2Slope x N) (b := 0) (ε₀ := 1) one_pos (su2Slope_continuous N)
    (continuous_Asu2 N).continuousOn
    (fun x hx _ ↦ su2_hasDerivAt_swapDefect hx hN)
    (su2Slope_isolated_zeros hN 0)
    (fun x hx _ ↦ by
      show Asu2 0 N ≤ Asu2 x N
      rw [swapDefect4D_beta_zero]
      exact su2_icrit.hA_nonneg x N)
  exact ⟨ε, hε, fun x h1 h2 ↦ h x h1 (by linarith)⟩

/-- **THE SLOPE IS POSITIVE ON AN INTERVAL AFTER THE LAST CROSSING OF EVERY LEVEL.** -/
theorem su2Slope_pos_after_last_crossing {N : ℕ} (hN : 0 < N) {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ Asu2 b N = a ∧ (∀ β : ℝ, b < β → a < Asu2 β N) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, b < x → x < b + ε → 0 < su2Slope x N := by
  obtain ⟨b, hb, hba, habove, _⟩ := su2Slope_nonneg_at_last_crossing hN ha
  refine ⟨b, hb, hba, habove, ?_⟩
  obtain ⟨ε, hε, _, h⟩ := deriv_pos_right_of_isolated (Ψ := fun x : ℝ ↦ Asu2 x N)
    (Φ := fun x : ℝ ↦ su2Slope x N) (b := b) (ε₀ := 1) one_pos (su2Slope_continuous N)
    (continuous_Asu2 N).continuousOn
    (fun x hx _ ↦ su2_hasDerivAt_swapDefect (lt_trans hb hx) hN)
    (su2Slope_isolated_zeros hN b)
    (fun x hx _ ↦ by
      have h1 := habove x hx
      show Asu2 b N ≤ Asu2 x N
      linarith)
  exact ⟨ε, hε, h⟩

/-- **THE SLOPE IS POSITIVE ON AN INTERVAL BEFORE THE FIRST CROSSING OF EVERY LEVEL.** -/
theorem su2Slope_pos_before_first_crossing {N : ℕ} (hN : 0 < N) {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ Asu2 b N = a ∧ (∀ β : ℝ, 0 ≤ β → β < b → Asu2 β N < a) ∧
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ b ∧ ∀ x : ℝ, b - ε < x → x < b → 0 < su2Slope x N := by
  obtain ⟨b, hb, hba, hbelow, _⟩ := su2Slope_nonneg_at_first_crossing hN ha
  refine ⟨b, hb, hba, hbelow, ?_⟩
  obtain ⟨ε, hε, hεb, h⟩ := deriv_pos_left_of_isolated (Ψ := fun x : ℝ ↦ Asu2 x N)
    (Φ := fun x : ℝ ↦ su2Slope x N) (b := b) (ε₀ := b) hb (su2Slope_continuous N)
    (continuous_Asu2 N).continuousOn
    (fun x hx _ ↦ su2_hasDerivAt_swapDefect (by linarith) hN)
    (su2Slope_isolated_zeros hN b)
    (fun x hx1 hx2 ↦ by
      have h1 := hbelow x (by linarith) hx2
      show Asu2 x N ≤ Asu2 b N
      linarith)
  exact ⟨ε, hε, hεb, h⟩

/-- **THE DEFECT TAKES EACH VALUE AT ISOLATED COUPLINGS**: around every `b > 0` there is a
    punctured neighbourhood on which `A(·, N)` avoids the value `a`.  In particular the defect is
    constant on no interval of positive couplings. -/
theorem su2_level_isolated {N : ℕ} (hN : 0 < N) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x in 𝓝[≠] b, Asu2 x N ≠ a := by
  have han : AnalyticAt ℝ (fun x : ℝ ↦ Asu2 x N - a) b :=
    (su2_swapDefect_analyticAt hb hN).fun_sub analyticAt_const
  rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    have hz : ∀ᶠ y in 𝓝 b, su2Slope y N = 0 := by
      filter_upwards [h.eventually_nhds, lt_mem_nhds hb] with y hy hy0
      have hd := su2_hasDerivAt_swapDefect hy0 hN
      have hc : HasDerivAt (fun x : ℝ ↦ Asu2 x N) 0 y :=
        (hasDerivAt_const y a).congr_of_eventuallyEq (hy.mono fun x hx ↦ by
          show Asu2 x N = a
          have hx' : Asu2 x N - a = 0 := hx
          linarith)
      exact hd.unique hc
    have hne := su2Slope_isolated_zeros hN b
    obtain ⟨x, hx1, hx2⟩ := ((hz.filter_mono nhdsWithin_le_nhds).and hne).exists
    exact hx2 hx1
  · exact h.mono fun x hx hxa ↦ hx (by
      show Asu2 x N - a = 0
      rw [hxa]
      ring)

/-! ## Part K. The reduction with the slope bounded only below the bar `1/75` -/

/-- **THE REDUCTION, WITH THE BOUND OF THE SLOPE ASKED ONLY WHILE THE BOX IS BELOW `1/75`.**  If
    on the window of the length `w` above the last cold coupling of the side `N` the slope is at
    most `C` at every coupling at which the defect of the side `N` is at most `1/75`, then
    `lastCold (2N) ≥ lastCold N + min w (1/(2400 C))`. -/
theorem lastCold_double_of_slope_below_bar {N : ℕ} (hN : 0 < N) {C w : ℝ} (hC : 0 < C)
    (hw : 0 < w)
    (hslope : ∀ ξ : ℝ, lastCold N < ξ → ξ < lastCold N + w → Asu2 ξ N ≤ 1 / 75 →
      su2Slope ξ N ≤ C) :
    lastCold N + min w (1 / (2400 * C)) ≤ lastCold (2 * N) := by
  refine lastCold_add_le_double hN ?_
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min w (1 / (2400 * C)) := ⟨_, rfl⟩
  rw [← hδdef]
  have hpos : 0 < 1 / (2400 * C) := one_div_pos.mpr (mul_pos (by norm_num) hC)
  have hδ0 : 0 < δ := by
    rw [hδdef]
    exact lt_min hw hpos
  have hδw : δ ≤ w := by
    rw [hδdef]
    exact min_le_left _ _
  have hδC : C * δ ≤ 1 / 2400 := by
    have h3 : δ ≤ 1 / (2400 * C) := by
      rw [hδdef]
      exact min_le_right _ _
    have h4 := mul_le_mul_of_nonneg_left h3 hC.le
    have e2 : C * (1 / (2400 * C)) = 1 / 2400 := by
      field_simp
    linarith
  by_contra hcon
  have hcon' : 1 / 75 < Asu2 (lastCold N + δ) N := not_le.mp hcon
  have h1c : IsClosed {x : ℝ | lastCold N ≤ x} := isClosed_Ici
  have h2c : IsClosed {x : ℝ | x ≤ lastCold N + δ} := isClosed_Iic
  have h3c : IsClosed {x : ℝ | 1 / 75 ≤ Asu2 x N} :=
    isClosed_le continuous_const (continuous_Asu2 N)
  have hcl : IsClosed {x : ℝ | (lastCold N ≤ x ∧ x ≤ lastCold N + δ) ∧ 1 / 75 ≤ Asu2 x N} :=
    (h1c.and h2c).and h3c
  have hTc : IsCompact {x : ℝ | (lastCold N ≤ x ∧ x ≤ lastCold N + δ) ∧ 1 / 75 ≤ Asu2 x N} :=
    (isCompact_Icc (a := lastCold N) (b := lastCold N + δ)).of_isClosed_subset hcl
      fun x hx ↦ ⟨hx.1.1, hx.1.2⟩
  have hTne : {x : ℝ | (lastCold N ≤ x ∧ x ≤ lastCold N + δ) ∧ 1 / 75 ≤ Asu2 x N}.Nonempty :=
    ⟨lastCold N + δ, ⟨by linarith, le_refl _⟩, hcon'.le⟩
  obtain ⟨x₂, hx₂mem, hx₂least⟩ := hTc.exists_isLeast hTne
  have hx₂1 : lastCold N ≤ x₂ := hx₂mem.1.1
  have hx₂2 : x₂ ≤ lastCold N + δ := hx₂mem.1.2
  have hx₂A : 1 / 75 ≤ Asu2 x₂ N := hx₂mem.2
  have hbar := lastCold_bar hN
  have hle := su2_defect_le_of_slope_le hN (lastCold_pos hN) hx₂1 (C := C) (fun ξ h1 h2 ↦ by
    refine hslope ξ h1 (by linarith) ?_
    by_contra hnot
    have hξT : ξ ∈ {x : ℝ | (lastCold N ≤ x ∧ x ≤ lastCold N + δ) ∧ 1 / 75 ≤ Asu2 x N} :=
      ⟨⟨h1.le, by linarith⟩, (not_le.mp hnot).le⟩
    exact absurd (hx₂least hξT) (not_le.mpr h2))
  rw [hbar] at hle
  have h5 : C * (x₂ - lastCold N) ≤ C * δ := mul_le_mul_of_nonneg_left (by linarith) hC.le
  linarith

/-- **THE TERM OF `ColdWithARate` FROM A BOUND OF THE SLOPE BELOW THE BAR `1/75`.**  A REDUCTION,
    not a result about the gap: the hypothesis `hslope` is NOT proved. -/
theorem coldWithARate_of_slope_below_bar {M : ℕ} (hM : 0 < M) {C w : ℝ} (hC : 0 < C)
    (hw : 0 < w)
    (hslope : ∀ (k : ℕ) (ξ : ℝ), lastCold (2 ^ k * M) < ξ → ξ < lastCold (2 ^ k * M) + w →
      Asu2 ξ (2 ^ k * M) ≤ 1 / 75 → su2Slope ξ (2 ^ k * M) ≤ C) :
    ∃ c : ColdWithARate Asu2, c.M = M ∧ c.δ = 3 * min w (1 / (2400 * C)) ∧
      c.β_lo = lastCold M - 6 * min w (1 / (2400 * C)) :=
  ⟨coldWithARate_of_dyadic_gain hM
      (lt_min hw (one_div_pos.mpr (mul_pos (by norm_num) hC))) fun k ↦
      lastCold_double_of_slope_below_bar (Nat.mul_pos (pow_pos two_pos k) hM) hC hw (hslope k),
    rfl, rfl, rfl⟩

/-! ## Part L. Conditional: the slope from a bound of the curvature -/

/-- **THE SLOPE FROM A BOUND OF THE CURVATURE.**  CONDITIONAL; THE HYPOTHESIS `hcurv` IS NOT
    PROVED: it says that `2 Var_half(S) - Var_full(S) ≤ K` on the window `(β - t, β)`.  Under it
    `A'(β) ≤ A(β)/t + K t`. -/
theorem su2Slope_le_of_curvature {N : ℕ} (hN : 0 < N) {β t K : ℝ} (ht : 0 < t) (htβ : t < β)
    (hK : 0 ≤ K) (hcurv : ∀ ξ : ℝ, β - t < ξ → ξ < β → su2Curvature ξ N ≤ K) :
    su2Slope β N ≤ Asu2 β N / t + K * t := by
  refine su2Slope_le_of_slope_modulus hN ht htβ fun ξ h1 h2 ↦ ?_
  obtain ⟨ζ, hζ, hζe⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ su2Slope x N)
    (fun x : ℝ ↦ su2Curvature x N) h2 (su2Slope_continuous N).continuousOn
    (fun x _ ↦ su2_hasDerivAt_slope x N)
  have hc := hcurv ζ (by linarith [hζ.1]) hζ.2
  have hpos : 0 < β - ξ := sub_pos.mpr h2
  have hζe2 : su2Curvature ζ N = (su2Slope β N - su2Slope ξ N) / (β - ξ) := hζe
  have hζe' : su2Curvature ζ N * (β - ξ) = su2Slope β N - su2Slope ξ N := by
    rw [hζe2]
    exact div_mul_cancel₀ _ hpos.ne'
  have h3 := mul_le_mul_of_nonneg_right hc hpos.le
  have h4 : K * (β - ξ) ≤ K * t := mul_le_mul_of_nonneg_left (by linarith) hK
  linarith

/-- **THE REDUCTION FROM THE CURVATURE.**  CONDITIONAL; THE HYPOTHESIS `hcurv` IS NOT PROVED.  If
    `2 Var_half(S) - Var_full(S) ≤ K` at the side `N` on the window
    `(lastCold N - t, lastCold N + w)`, `0 < t ≤ lastCold N`, then
    `lastCold (2N) ≥ lastCold N + min w (1/(2400 (1/(75 t) + K t)))`. -/
theorem lastCold_double_of_curvature {N : ℕ} (hN : 0 < N) {K t w : ℝ} (hK : 0 ≤ K) (ht : 0 < t)
    (htb : t ≤ lastCold N) (hw : 0 < w)
    (hcurv : ∀ ξ : ℝ, lastCold N - t < ξ → ξ < lastCold N + w → su2Curvature ξ N ≤ K) :
    lastCold N + min w (1 / (2400 * (1 / (75 * t) + K * t))) ≤ lastCold (2 * N) := by
  have hC : 0 < 1 / (75 * t) + K * t :=
    add_pos_of_pos_of_nonneg (one_div_pos.mpr (mul_pos (by norm_num) ht)) (mul_nonneg hK ht.le)
  refine lastCold_double_of_slope_below_bar hN hC hw fun ξ h1 h2 hA ↦ ?_
  have h := su2Slope_le_of_curvature hN ht (lt_of_le_of_lt htb h1) hK
    (fun ζ hζ1 hζ2 ↦ hcurv ζ (by linarith) (by linarith))
  have h5 : Asu2 ξ N / t ≤ 1 / 75 / t := div_le_div_of_nonneg_right hA ht.le
  have e : (1 : ℝ) / 75 / t = 1 / (75 * t) := div_div 1 75 t
  rw [e] at h5
  linarith

/-- Along the doublings of a base side the last cold coupling does not decrease. -/
theorem lastCold_le_dyadic {M : ℕ} (hM : 0 < M) (k : ℕ) : lastCold M ≤ lastCold (2 ^ k * M) := by
  have h := lastCold_dyadic_ge hM (fun _ ↦ (0 : ℝ))
    (fun j ↦ by
      have h1 := (Aperanton.LastColdAnchors.lastCold_lt_double
        (Nat.mul_pos (pow_pos two_pos j) hM)).le
      linarith) k
  simp only [Finset.sum_const_zero, add_zero] at h
  exact h

/-- **THE TERM OF `ColdWithARate` FROM A BOUND OF THE CURVATURE AT THE BAR.**  A REDUCTION, not a
    result about the gap: the hypothesis `hcurv` (a bound `K`, free of the side, of
    `2 Var_half(S) - Var_full(S)` on the window `(lastCold N - t, lastCold N + w)` of every dyadic
    side `N = 2^k M`) is NOT proved. -/
theorem coldWithARate_of_curvature_at_bar {M : ℕ} (hM : 0 < M) {K t w : ℝ} (hK : 0 ≤ K)
    (ht : 0 < t) (htM : t ≤ lastCold M) (hw : 0 < w)
    (hcurv : ∀ (k : ℕ) (ξ : ℝ), lastCold (2 ^ k * M) - t < ξ → ξ < lastCold (2 ^ k * M) + w →
      su2Curvature ξ (2 ^ k * M) ≤ K) :
    ∃ c : ColdWithARate Asu2, c.M = M ∧
      c.δ = 3 * min w (1 / (2400 * (1 / (75 * t) + K * t))) ∧
      c.β_lo = lastCold M - 6 * min w (1 / (2400 * (1 / (75 * t) + K * t))) :=
  ⟨coldWithARate_of_dyadic_gain hM
      (lt_min hw (one_div_pos.mpr (mul_pos (by norm_num)
        (add_pos_of_pos_of_nonneg (one_div_pos.mpr (mul_pos (by norm_num) ht))
          (mul_nonneg hK ht.le))))) fun k ↦
      lastCold_double_of_curvature (Nat.mul_pos (pow_pos two_pos k) hM) hK ht
        (le_trans htM (lastCold_le_dyadic hM k)) hw (hcurv k),
    rfl, rfl, rfl⟩

end SU2

end

end Aperanton.Klitys

#print axioms Aperanton.Klitys.wilsonPartition4D_eq_mgf
#print axioms Aperanton.Klitys.analyticAt_log_wilsonPartition4D
#print axioms Aperanton.Klitys.analyticAt_ymExpect4D_plaqSum
#print axioms Aperanton.Klitys.hasDerivAt_ymExpect4D_plaqSum
#print axioms Aperanton.Klitys.hasDerivAt_defectSlope
#print axioms Aperanton.Klitys.analyticAt_defectSlope
#print axioms Aperanton.Klitys.analyticAt_swapDefect4D
#print axioms Aperanton.Klitys.defectSlope_isolated_zeros
#print axioms Aperanton.Klitys.deriv_pos_right_of_isolated
#print axioms Aperanton.Klitys.deriv_pos_left_of_isolated
#print axioms Aperanton.Klitys.su2Slope_analyticAt
#print axioms Aperanton.Klitys.su2_swapDefect_analyticAt
#print axioms Aperanton.Klitys.su2_hasDerivAt_slope
#print axioms Aperanton.Klitys.su2Curvature_eq_expectations
#print axioms Aperanton.Klitys.su2Slope_isolated_zeros
#print axioms Aperanton.Klitys.su2Slope_pos_above_lastCold
#print axioms Aperanton.Klitys.su2_defect_strictMonoOn_above_lastCold
#print axioms Aperanton.Klitys.su2Slope_pos_near_zero
#print axioms Aperanton.Klitys.su2Slope_pos_after_last_crossing
#print axioms Aperanton.Klitys.su2Slope_pos_before_first_crossing
#print axioms Aperanton.Klitys.su2_level_isolated
#print axioms Aperanton.Klitys.lastCold_double_of_slope_below_bar
#print axioms Aperanton.Klitys.coldWithARate_of_slope_below_bar
#print axioms Aperanton.Klitys.su2Slope_le_of_curvature
#print axioms Aperanton.Klitys.lastCold_double_of_curvature
#print axioms Aperanton.Klitys.lastCold_le_dyadic
#print axioms Aperanton.Klitys.coldWithARate_of_curvature_at_bar
