/-
  Aperanton/SymmetricJet.lean -- SYMMETRIC JETS WITH FACTORIAL BOUNDS: THE SERIES, THE LAW OF
  ADDITION, THE GRAM KEPT BY A STEP AT AN IMAGINARY ARGUMENT, AND THE FLOW OF A JET.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 48
  (staked alone, `42ff735d86`, before any line of this file), rows J1 to J3 and the flows that
  J4 is built on.  No datum, no family and no field theory in this file.

  `K` is a complete complex inner product space.  A JET is a sequence `y : ℕ → K`; it stands for
  `n ↦ Lⁿ a`.  `JetBd y C ρ` is `‖y n‖ ρⁿ ≤ C n!`.  `jetF y z = Σₙ (zⁿ/n!) • y n`.
  `jetE c y = (n ↦ jetF (k ↦ y (n + k)) c)`, the jet that stands for `n ↦ Lⁿ e^{cL} a`.
  `JetSym y z` is `⟪y (n+1), z m⟫ = ⟪y n, z (m+1)⟫`.

  What is proved.
   J1  `summable_norm_term`, `hasDerivAt_jetF`: under `JetBd y C ρ` the series converges in norm
       on the disc of radius `ρ`, is differentiable there, and its derivative is the series of
       the shifted jet.
   J2  `jetE_add`, `jetE_zero`: `jetE w (jetE c y) = jetE (c + w) y` for `‖c‖ + ‖w‖ < ρ/2`.
       Its proof is the Taylor expansion of `jetF` at the centre `c` (`hasSum_jetE`); no double
       series is rearranged.
   J3  `inner_jetE_jetE`: two jets with a bound at `ρ`, symmetric to each other, and a real `h`
       with `8|h| ≤ ρ`: `⟪jetE (ih) y n, jetE (ih) z m⟫ = ⟪y n, z m⟫`.
       `JetBd.step`, `JetSym.step`: the step keeps the bound, exactly, and the symmetry.
   The flows (the ground of J4).  `jstep h = jetE (ih)`, `jflow t N = (jstep (t/N))^[N]`.
       `jflow_indep`: the flow does not depend on the number of steps;  `jflow_add`: the flows
       add;  `jflow_inner`: the Gram is kept by the flow;  `map_iterate`: a bounded linear map
       carries the iterated step of a jet to the iterated step of the image;  `iterate_shift`.

  Classical (Nelson 1959, analytic vectors).  W = 0; the claim is the build.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

@[expose] public section

open Filter Topology
open scoped ComplexConjugate

namespace Aperanton.SymmetricJet

noncomputable section

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-! ## The bound, the coefficient, the series -/

/-- **THE BOUND OF A JET**: `‖y n‖ ρⁿ ≤ C n!`. -/
def JetBd (y : ℕ → K) (C ρ : ℝ) : Prop := ∀ n : ℕ, ‖y n‖ * ρ ^ n ≤ C * (n.factorial : ℝ)

lemma JetBd.nonneg {y : ℕ → K} {C ρ : ℝ} (h : JetBd y C ρ) : 0 ≤ C := by
  have h0 := h 0
  rw [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, mul_one] at h0
  exact le_trans (norm_nonneg _) h0

lemma JetBd.mono {y : ℕ → K} {C ρ ρ' : ℝ} (h : JetBd y C ρ) (h0 : 0 ≤ ρ') (hle : ρ' ≤ ρ) :
    JetBd y C ρ' := fun n ↦
  le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hle n) (norm_nonneg _)) (h n)

/-- The coefficient `zⁿ / n!`. -/
def jcoef (z : ℂ) (n : ℕ) : ℂ := z ^ n / (n.factorial : ℂ)

lemma norm_jcoef (z : ℂ) (n : ℕ) : ‖jcoef z n‖ = ‖z‖ ^ n / (n.factorial : ℝ) := by
  unfold jcoef
  rw [norm_div, norm_pow, Complex.norm_natCast]

lemma jcoef_zero_zero : jcoef 0 0 = 1 := by
  unfold jcoef
  rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]

lemma jcoef_zero_succ (n : ℕ) : jcoef 0 (n + 1) = 0 := by
  unfold jcoef
  rw [zero_pow (Nat.succ_ne_zero n), zero_div]

/-- **THE SERIES** `F_y(z) = Σₙ (zⁿ/n!) • y n`. -/
def jetF (y : ℕ → K) (z : ℂ) : K := ∑' n : ℕ, jcoef z n • y n

/-- The term of the series is at most the term of a geometric series. -/
lemma norm_term_le {y : ℕ → K} {C ρ : ℝ} (hy : JetBd y C ρ) (hρ : 0 < ρ) (z : ℂ) (n : ℕ) :
    ‖jcoef z n • y n‖ ≤ C * (‖z‖ / ρ) ^ n := by
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have hρn : 0 < ρ ^ n := pow_pos hρ n
  have hf' : (n.factorial : ℝ) ≠ 0 := hf.ne'
  have hρn' : ρ ^ n ≠ 0 := hρn.ne'
  have hz : 0 ≤ ‖z‖ ^ n := pow_nonneg (norm_nonneg z) n
  have h1 := hy n
  rw [norm_smul, norm_jcoef, div_pow]
  have e : ‖z‖ ^ n / (n.factorial : ℝ) * ‖y n‖ =
      ‖z‖ ^ n * (‖y n‖ * ρ ^ n) / ((n.factorial : ℝ) * ρ ^ n) := by
    field_simp
  have e' : C * (‖z‖ ^ n / ρ ^ n) =
      ‖z‖ ^ n * (C * (n.factorial : ℝ)) / ((n.factorial : ℝ) * ρ ^ n) := by
    field_simp
  rw [e, e']
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hz)
    (mul_pos hf hρn).le

/-- **J1: THE SERIES CONVERGES IN NORM** on the disc of radius `ρ`. -/
theorem summable_norm_term {y : ℕ → K} {C ρ : ℝ} (hy : JetBd y C ρ) (hρ : 0 < ρ) {z : ℂ}
    (hz : ‖z‖ < ρ) : Summable fun n : ℕ ↦ ‖jcoef z n • y n‖ := by
  have hq0 : 0 ≤ ‖z‖ / ρ := div_nonneg (norm_nonneg z) hρ.le
  have hq1 : ‖z‖ / ρ < 1 := (div_lt_one hρ).mpr hz
  exact Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ norm_term_le hy hρ z n)
    ((summable_geometric_of_lt_one hq0 hq1).mul_left C)

lemma summable_term {y : ℕ → K} {C ρ : ℝ} (hy : JetBd y C ρ) (hρ : 0 < ρ) {z : ℂ}
    (hz : ‖z‖ < ρ) : Summable fun n : ℕ ↦ jcoef z n • y n :=
  (summable_norm_term hy hρ hz).of_norm

/-- The bound of the sum: `‖F_y(z)‖ ≤ C / (1 − |z|/ρ)`. -/
lemma norm_jetF_le {y : ℕ → K} {C ρ : ℝ} (hy : JetBd y C ρ) (hρ : 0 < ρ) {z : ℂ}
    (hz : ‖z‖ < ρ) : ‖jetF y z‖ ≤ C * (1 - ‖z‖ / ρ)⁻¹ := by
  have hq0 : 0 ≤ ‖z‖ / ρ := div_nonneg (norm_nonneg z) hρ.le
  have hq1 : ‖z‖ / ρ < 1 := (div_lt_one hρ).mpr hz
  have hgeo : Summable fun n : ℕ ↦ (‖z‖ / ρ) ^ n := summable_geometric_of_lt_one hq0 hq1
  have hg : Summable fun n : ℕ ↦ C * (‖z‖ / ρ) ^ n := hgeo.mul_left C
  have h1 : ‖jetF y z‖ ≤ ∑' n : ℕ, ‖jcoef z n • y n‖ :=
    norm_tsum_le_tsum_norm (summable_norm_term hy hρ hz)
  have h2 : ∑' n : ℕ, ‖jcoef z n • y n‖ ≤ ∑' n : ℕ, C * (‖z‖ / ρ) ^ n :=
    (summable_norm_term hy hρ hz).tsum_le_tsum (fun n ↦ norm_term_le hy hρ z n) hg
  have h3 : ∑' n : ℕ, C * (‖z‖ / ρ) ^ n = C * (1 - ‖z‖ / ρ)⁻¹ := by
    rw [hgeo.tsum_mul_left C, tsum_geometric_of_lt_one hq0 hq1]
  exact h1.trans (h2.trans h3.le)

/-- The series at `0` is the first vector. -/
lemma jetF_zero (y : ℕ → K) : jetF y 0 = y 0 := by
  unfold jetF
  rw [tsum_eq_single 0]
  · rw [jcoef_zero_zero, one_smul]
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [jcoef_zero_succ, zero_smul]

/-! ## The shifts of a jet -/

/-- `(n + m)! ≤ 2^{n+m} n! m!`. -/
lemma factorial_add_le (n m : ℕ) :
    ((n + m).factorial : ℝ) ≤ 2 ^ (n + m) * (n.factorial : ℝ) * (m.factorial : ℝ) := by
  have h1 : (n + m).choose m * n.factorial * m.factorial = (n + m).factorial :=
    Nat.add_choose_mul_factorial_mul_factorial n m
  have h2 : (n + m).choose m ≤ 2 ^ (n + m) := Nat.choose_le_two_pow _ _
  have h3 : (n + m).factorial ≤ 2 ^ (n + m) * n.factorial * m.factorial := by
    rw [← h1]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
  exact_mod_cast h3

/-- **THE SHIFTS HAVE A COMMON RADIUS**: `σⁿ y` has the bound `C n! (2/ρ)ⁿ` at the radius `ρ/2`. -/
lemma jetBd_shift {y : ℕ → K} {C ρ : ℝ} (hy : JetBd y C ρ) (hρ : 0 < ρ) (n : ℕ) :
    JetBd (fun j ↦ y (n + j)) (C * (n.factorial : ℝ) * (2 / ρ) ^ n) (ρ / 2) := by
  intro j
  have h1 := hy (n + j)
  have hC := hy.nonneg
  have hρn : 0 < ρ ^ n := pow_pos hρ n
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  have hρn' : ρ ^ n ≠ 0 := hρn.ne'
  have h2j' : (2 : ℝ) ^ j ≠ 0 := h2j.ne'
  have hfac := factorial_add_le n j
  -- ‖y (n+j)‖ (ρ/2)^j = ‖y (n+j)‖ ρ^{n+j} / (ρ^n 2^j) ≤ C (n+j)! / (ρ^n 2^j) ≤ C 2^n n! j! / ρ^n
  have e : ‖y (n + j)‖ * (ρ / 2) ^ j = ‖y (n + j)‖ * ρ ^ (n + j) / (ρ ^ n * 2 ^ j) := by
    rw [div_pow, pow_add]
    field_simp
  have e' : C * (n.factorial : ℝ) * (2 / ρ) ^ n * (j.factorial : ℝ) =
      C * (2 ^ (n + j) * (n.factorial : ℝ) * (j.factorial : ℝ)) / (ρ ^ n * 2 ^ j) := by
    rw [div_pow, pow_add]
    field_simp
  show ‖y (n + j)‖ * (ρ / 2) ^ j ≤ C * (n.factorial : ℝ) * (2 / ρ) ^ n * (j.factorial : ℝ)
  rw [e, e']
  refine div_le_div_of_nonneg_right ?_ (mul_pos hρn h2j).le
  exact h1.trans (mul_le_mul_of_nonneg_left hfac hC)

/-! ## J1. The derivative of the series -/

/-- The term of the series, as a function of `z`. -/
lemma differentiable_term (y : ℕ → K) (n : ℕ) :
    Differentiable ℂ fun w : ℂ ↦ jcoef w n • y n := by
  unfold jcoef
  exact ((differentiable_id.pow n).div_const _).smul_const _

lemma deriv_term_succ (y : ℕ → K) (n : ℕ) (z : ℂ) :
    deriv (fun w : ℂ ↦ jcoef w (n + 1) • y (n + 1)) z = jcoef z n • y (n + 1) := by
  have h1 : HasDerivAt (fun w : ℂ ↦ w ^ (n + 1) / ((n + 1).factorial : ℂ))
      (((n + 1 : ℕ) : ℂ) * z ^ n / ((n + 1).factorial : ℂ)) z := by
    have h := (hasDerivAt_pow (n + 1) z).div_const ((n + 1).factorial : ℂ)
    simpa using h
  have h2 := h1.smul_const (y (n + 1))
  have hfac : (((n + 1 : ℕ) : ℂ) * z ^ n / ((n + 1).factorial : ℂ)) = jcoef z n := by
    unfold jcoef
    rw [Nat.factorial_succ]
    push_cast
    have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hf : ((n.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    field_simp
  rw [hfac] at h2
  exact h2.deriv

lemma deriv_term_zero (y : ℕ → K) (z : ℂ) :
    deriv (fun w : ℂ ↦ jcoef w 0 • y 0) z = 0 := by
  have e : (fun w : ℂ ↦ jcoef w 0 • y 0) = fun _ ↦ y 0 := by
    funext w
    unfold jcoef
    rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
  rw [e]
  exact deriv_const z (y 0)

/-- **J1: THE SERIES IS DIFFERENTIABLE ON THE DISC**, and its derivative is the series of the
shifted jet. -/
theorem hasDerivAt_jetF {y : ℕ → K} {C ρ : ℝ} (hy : JetBd y C ρ) (hρ : 0 < ρ) {z : ℂ}
    (hz : ‖z‖ < ρ) : HasDerivAt (jetF y) (jetF (fun n ↦ y (n + 1)) z) z := by
  obtain ⟨r, hr1, hr2⟩ := exists_between hz
  have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg z) hr1
  have hq0 : 0 ≤ r / ρ := div_nonneg hr0.le hρ.le
  have hq1 : r / ρ < 1 := (div_lt_one hρ).mpr hr2
  have hu : Summable fun n : ℕ ↦ C * (r / ρ) ^ n :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left C
  have hC := hy.nonneg
  have hle : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) r →
      ‖jcoef w n • y n‖ ≤ C * (r / ρ) ^ n := by
    intro n w hw
    have hw' : ‖w‖ ≤ r := by
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact hw.le
    refine (norm_term_le hy hρ w n).trans ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (norm_nonneg w) hρ.le)
        (div_le_div_of_nonneg_right hw' hρ.le) n) hC
  have hzb : z ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hr1
  have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ ∑' n : ℕ, jcoef w n • y n)
      (Metric.ball (0 : ℂ) r) :=
    Complex.differentiableOn_tsum_of_summable_norm hu
      (fun n ↦ (differentiable_term y n).differentiableOn) Metric.isOpen_ball hle
  have hsum : HasSum (fun n : ℕ ↦ deriv (fun w : ℂ ↦ jcoef w n • y n) z)
      (deriv (fun w : ℂ ↦ ∑' n : ℕ, jcoef w n • y n) z) :=
    Complex.hasSum_deriv_of_summable_norm hu
      (fun n ↦ (differentiable_term y n).differentiableOn) Metric.isOpen_ball hle hzb
  have hd : HasDerivAt (jetF y) (deriv (jetF y) z) z :=
    (hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hzb)).hasDerivAt
  have hval : deriv (jetF y) z = jetF (fun n ↦ y (n + 1)) z := by
    have h1 : HasSum (fun n : ℕ ↦ deriv (fun w : ℂ ↦ jcoef w (n + 1) • y (n + 1)) z)
        (deriv (jetF y) z - ∑ i ∈ Finset.range 1,
          deriv (fun w : ℂ ↦ jcoef w i • y i) z) :=
      (hasSum_nat_add_iff' 1).mpr hsum
    rw [Finset.sum_range_one, deriv_term_zero, sub_zero] at h1
    have h2 : (fun n : ℕ ↦ deriv (fun w : ℂ ↦ jcoef w (n + 1) • y (n + 1)) z) =
        fun n : ℕ ↦ jcoef z n • y (n + 1) := funext fun n ↦ deriv_term_succ y n z
    rw [h2] at h1
    exact h1.tsum_eq.symm
  rw [hval] at hd
  exact hd

/-- The series is differentiable on the open disc of radius `ρ`. -/
lemma differentiableOn_jetF {y : ℕ → K} {C ρ : ℝ} (hy : JetBd y C ρ) (hρ : 0 < ρ) :
    DifferentiableOn ℂ (jetF y) (Metric.ball (0 : ℂ) ρ) := fun z hz ↦ by
  rw [Metric.mem_ball, dist_zero_right] at hz
  exact (hasDerivAt_jetF hy hρ hz).differentiableAt.differentiableWithinAt

/-! ## J2. The moved jet and the law of addition -/

/-- **THE MOVED JET** `𝓔_c y = (n ↦ F_{σⁿ y}(c))`. -/
def jetE (c : ℂ) (y : ℕ → K) : ℕ → K := fun n ↦ jetF (fun k ↦ y (n + k)) c

lemma jetE_zero (y : ℕ → K) : jetE 0 y = y := by
  funext n
  unfold jetE
  rw [jetF_zero, add_zero]

/-- The moved jet of a shifted jet is the shifted moved jet. -/
lemma jetE_shift (c : ℂ) (y : ℕ → K) (n : ℕ) :
    jetE c (fun k ↦ y (n + k)) = fun k ↦ jetE c y (n + k) := by
  funext k
  unfold jetE
  have e : (fun j ↦ y (n + (k + j))) = fun j ↦ y (n + k + j) := funext fun j ↦ by
    rw [add_assoc]
  rw [e]

/-- The iterated derivative of the series at a point of the half disc is the series of the
shifted jet. -/
lemma iteratedDeriv_jetF {y : ℕ → K} {C ρ : ℝ} (hy : JetBd y C ρ) (hρ : 0 < ρ) (k : ℕ) :
    ∀ (n : ℕ) (c : ℂ), ‖c‖ < ρ / 2 →
      iteratedDeriv k (jetF (fun j ↦ y (n + j))) c = jetF (fun j ↦ y (n + k + j)) c := by
  induction k with
  | zero =>
    intro n c _
    rw [iteratedDeriv_zero, add_zero]
  | succ k ih =>
    intro n c hc
    have hρ2 : 0 < ρ / 2 := by linarith
    rw [iteratedDeriv_succ]
    have hev : (iteratedDeriv k (jetF (fun j ↦ y (n + j)))) =ᶠ[𝓝 c]
        jetF (fun j ↦ y (n + k + j)) := by
      have hopen : IsOpen {w : ℂ | ‖w‖ < ρ / 2} := isOpen_lt continuous_norm continuous_const
      filter_upwards [hopen.mem_nhds hc] with w hw
      exact ih n w hw
    rw [hev.deriv_eq]
    have hd := hasDerivAt_jetF (jetBd_shift hy hρ (n + k)) hρ2 hc
    have e : (fun j ↦ y (n + (k + 1) + j)) = fun m ↦ y (n + k + (m + 1)) :=
      funext fun j ↦ by
        congr 1
        omega
    rw [e]
    exact hd.deriv

/-- **J2, FOR THE SERIES: THE TAYLOR EXPANSION AT A SHIFTED CENTRE.**  For `|c| + |w| < ρ/2`:
`F_{𝓔_c y}(w) = F_y(c + w)`, and the series on the left converges. -/
theorem hasSum_jetE {y : ℕ → K} {C ρ : ℝ} (hy : JetBd y C ρ) (hρ : 0 < ρ) (n : ℕ) {c w : ℂ}
    (hcw : ‖c‖ + ‖w‖ < ρ / 2) :
    HasSum (fun k : ℕ ↦ jcoef w k • jetE c y (n + k)) (jetF (fun j ↦ y (n + j)) (c + w)) := by
  have hρ2 : 0 < ρ / 2 := by linarith
  have hc : ‖c‖ < ρ / 2 := by linarith [norm_nonneg w]
  have hsub : Metric.ball c (ρ / 2 - ‖c‖) ⊆ Metric.ball (0 : ℂ) (ρ / 2) := by
    intro v hv
    rw [Metric.mem_ball, dist_eq_norm] at hv
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖v‖ ≤ ‖v - c‖ + ‖c‖ := by
      have := norm_add_le (v - c) c
      rwa [sub_add_cancel] at this
    linarith
  have hdiff : DifferentiableOn ℂ (jetF (fun j ↦ y (n + j))) (Metric.ball c (ρ / 2 - ‖c‖)) :=
    (differentiableOn_jetF (jetBd_shift hy hρ n) hρ2).mono hsub
  have hmem : c + w ∈ Metric.ball c (ρ / 2 - ‖c‖) := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    linarith
  have ht := Complex.hasSum_taylorSeries_on_ball hdiff hmem
  have e : (fun k : ℕ ↦ ((k.factorial : ℂ))⁻¹ • (c + w - c) ^ k •
      iteratedDeriv k (jetF (fun j ↦ y (n + j))) c) =
      fun k : ℕ ↦ jcoef w k • jetE c y (n + k) := by
    funext k
    rw [iteratedDeriv_jetF hy hρ k n c hc, add_sub_cancel_left, smul_smul]
    unfold jcoef jetE
    rw [inv_mul_eq_div]
  rw [e] at ht
  exact ht

/-- **J2: THE LAW OF ADDITION.**  For `|c| + |w| < ρ/2`: `𝓔_w(𝓔_c y) = 𝓔_{c+w} y`. -/
theorem jetE_add {y : ℕ → K} {C ρ : ℝ} (hy : JetBd y C ρ) (hρ : 0 < ρ) {c w : ℂ}
    (hcw : ‖c‖ + ‖w‖ < ρ / 2) : jetE w (jetE c y) = jetE (c + w) y := by
  funext n
  show jetF (fun k ↦ jetE c y (n + k)) w = jetF (fun k ↦ y (n + k)) (c + w)
  exact (hasSum_jetE hy hρ n hcw).tsum_eq

/-! ## J3. The inner product through the series; the Gram is kept -/

/-- The inner product passes through a convergent series in its second place. -/
lemma inner_tsum_right {f : ℕ → K} (hf : Summable f) (x : K) :
    inner ℂ x (∑' i, f i) = ∑' i, inner ℂ x (f i) := by
  have h := hf.hasSum.map
    (AddMonoidHom.mk' (fun v : K ↦ inner ℂ x v) (fun a b ↦ inner_add_right x a b))
    (continuous_const.inner continuous_id)
  exact h.tsum_eq.symm

/-- The inner product passes through a convergent series in its first place. -/
lemma inner_tsum_left {f : ℕ → K} (hf : Summable f) (x : K) :
    inner ℂ (∑' i, f i) x = ∑' i, inner ℂ (f i) x := by
  have h := hf.hasSum.map
    (AddMonoidHom.mk' (fun v : K ↦ inner ℂ v x) (fun a b ↦ inner_add_left a b x))
    (continuous_id.inner continuous_const)
  exact h.tsum_eq.symm

/-- **TWO JETS ARE SYMMETRIC TO EACH OTHER**: `⟪y(n+1), z(m)⟫ = ⟪y(n), z(m+1)⟫`. -/
def JetSym (y z : ℕ → K) : Prop :=
  ∀ n m : ℕ, inner ℂ (y (n + 1)) (z m) = inner ℂ (y n) (z (m + 1))

lemma JetSym.add {y z : ℕ → K} (h : JetSym y z) (n k : ℕ) :
    ∀ m : ℕ, inner ℂ (y (n + k)) (z m) = inner ℂ (y n) (z (m + k)) := by
  induction k with
  | zero =>
    intro m
    rfl
  | succ k ih =>
    intro m
    have e1 : n + (k + 1) = n + k + 1 := by omega
    have e2 : m + 1 + k = m + (k + 1) := by omega
    rw [e1, h (n + k) m, ih (m + 1), e2]

/-- The other side of the symmetry: the conjugate. -/
lemma JetSym.symm {y z : ℕ → K} (h : JetSym y z) : JetSym z y := by
  intro n m
  have h1 := h m n
  have h2 := congrArg (starRingEnd ℂ) h1
  rw [inner_conj_symm, inner_conj_symm] at h2
  exact h2.symm

lemma norm_I_mul (h : ℝ) : ‖Complex.I * (h : ℂ)‖ = |h| := by
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

lemma norm_neg_I_mul (h : ℝ) : ‖-(Complex.I * (h : ℂ))‖ = |h| := by
  rw [norm_neg, norm_I_mul]

/-- The conjugate of the coefficient at `ih` is the coefficient at `−ih`. -/
lemma conj_jcoef_I (h : ℝ) (k : ℕ) :
    (starRingEnd ℂ) (jcoef (Complex.I * (h : ℂ)) k) = jcoef (-(Complex.I * (h : ℂ))) k := by
  unfold jcoef
  rw [map_div₀, map_pow, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast, neg_mul]

/-- The moved jet has a bound at half the radius, for `4|c| ≤ ρ`. -/
lemma jetBd_jetE {y : ℕ → K} {C ρ : ℝ} (hy : JetBd y C ρ) (hρ : 0 < ρ) {c : ℂ}
    (hc : 4 * ‖c‖ ≤ ρ) : JetBd (jetE c y) (2 * C) (ρ / 2) := by
  intro n
  have hρ2 : 0 < ρ / 2 := by linarith
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hC := hy.nonneg
  have hcn : ‖c‖ < ρ / 2 := by linarith [norm_nonneg c]
  have hb : ‖jetE c y n‖ ≤ C * (n.factorial : ℝ) * (2 / ρ) ^ n * (1 - ‖c‖ / (ρ / 2))⁻¹ :=
    norm_jetF_le (jetBd_shift hy hρ n) hρ2 hcn
  have hq : ‖c‖ / (ρ / 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ hρ2]
    linarith
  have hinv : (1 - ‖c‖ / (ρ / 2))⁻¹ ≤ 2 := by
    have hpos : (0 : ℝ) < 1 - ‖c‖ / (ρ / 2) := by linarith
    rw [inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hCn : 0 ≤ C * (n.factorial : ℝ) * (2 / ρ) ^ n := by positivity
  have h1 : ‖jetE c y n‖ ≤ C * (n.factorial : ℝ) * (2 / ρ) ^ n * 2 :=
    hb.trans (mul_le_mul_of_nonneg_left hinv hCn)
  have hpow : (2 / ρ) ^ n * (ρ / 2) ^ n = 1 := by
    rw [← mul_pow]
    have : 2 / ρ * (ρ / 2) = 1 := by field_simp
    rw [this, one_pow]
  have hρn : 0 ≤ (ρ / 2) ^ n := pow_nonneg hρ2.le n
  calc ‖jetE c y n‖ * (ρ / 2) ^ n
      ≤ C * (n.factorial : ℝ) * (2 / ρ) ^ n * 2 * (ρ / 2) ^ n :=
        mul_le_mul_of_nonneg_right h1 hρn
    _ = 2 * C * (n.factorial : ℝ) * ((2 / ρ) ^ n * (ρ / 2) ^ n) := by ring
    _ = 2 * C * (n.factorial : ℝ) := by rw [hpow, mul_one]

/-- The series of the shifted jet, as a sum (the form in which the inner product meets it). -/
lemma summable_jetE_term {y : ℕ → K} {C ρ : ℝ} (hy : JetBd y C ρ) (hρ : 0 < ρ) (n : ℕ) {c : ℂ}
    (hc : ‖c‖ < ρ / 2) : Summable fun k : ℕ ↦ jcoef c k • y (n + k) :=
  summable_term (jetBd_shift hy hρ n) (by linarith) hc

/-- A jet symmetric to `z` is symmetric to the moved jet of `z`. -/
lemma JetSym.jetE_right {y z : ℕ → K} {C ρ : ℝ} (hz : JetBd z C ρ) (hρ : 0 < ρ)
    (hsym : JetSym y z) {c : ℂ} (hc : ‖c‖ < ρ / 2) : JetSym y (jetE c z) := by
  intro n m
  show inner ℂ (y (n + 1)) (∑' k : ℕ, jcoef c k • z (m + k)) =
    inner ℂ (y n) (∑' k : ℕ, jcoef c k • z (m + 1 + k))
  rw [inner_tsum_right (summable_jetE_term hz hρ m hc),
    inner_tsum_right (summable_jetE_term hz hρ (m + 1) hc)]
  refine tsum_congr fun k ↦ ?_
  have e : m + 1 + k = m + k + 1 := by omega
  rw [inner_smul_right, inner_smul_right, hsym n (m + k), e]

/-- **THE ADJOINT IDENTITY**: for a jet `v` symmetric to `y`,
`⟪(𝓔_{ih} y)(n), v(m)⟫ = ⟪y(n), (𝓔_{−ih} v)(m)⟫`. -/
lemma inner_jetE_left {y v : ℕ → K} {C ρ C' ρ' : ℝ} (hy : JetBd y C ρ) (hρ : 0 < ρ)
    (hv : JetBd v C' ρ') (hρ' : 0 < ρ') (hsym : JetSym y v) {h : ℝ} (hh : |h| < ρ / 2)
    (hh' : |h| < ρ' / 2) (n m : ℕ) :
    inner ℂ (jetE (Complex.I * (h : ℂ)) y n) (v m) =
      inner ℂ (y n) (jetE (-(Complex.I * (h : ℂ))) v m) := by
  have hc : ‖Complex.I * (h : ℂ)‖ < ρ / 2 := by rw [norm_I_mul]; exact hh
  have hc' : ‖-(Complex.I * (h : ℂ))‖ < ρ' / 2 := by rw [norm_neg_I_mul]; exact hh'
  show inner ℂ (∑' k : ℕ, jcoef (Complex.I * (h : ℂ)) k • y (n + k)) (v m) =
    inner ℂ (y n) (∑' k : ℕ, jcoef (-(Complex.I * (h : ℂ))) k • v (m + k))
  rw [inner_tsum_left (summable_jetE_term hy hρ n hc),
    inner_tsum_right (summable_jetE_term hv hρ' m hc')]
  refine tsum_congr fun k ↦ ?_
  rw [inner_smul_left, inner_smul_right, hsym.add n k m, conj_jcoef_I]

/-- **J3: THE GRAM IS KEPT.**  For two jets with a bound at the radius `ρ`, symmetric to each
other, and a real `h` with `8|h| ≤ ρ`: `⟪(𝓔_{ih} y)(n), (𝓔_{ih} z)(m)⟫ = ⟪y(n), z(m)⟫`. -/
theorem inner_jetE_jetE {y z : ℕ → K} {C C' ρ : ℝ} (hy : JetBd y C ρ) (hz : JetBd z C' ρ)
    (hρ : 0 < ρ) (hsym : JetSym y z) {h : ℝ} (hh : 8 * |h| ≤ ρ) (n m : ℕ) :
    inner ℂ (jetE (Complex.I * (h : ℂ)) y n) (jetE (Complex.I * (h : ℂ)) z m) =
      inner ℂ (y n) (z m) := by
  have hh0 := abs_nonneg h
  have hρ2 : 0 < ρ / 2 := by linarith
  have hc4 : 4 * ‖Complex.I * (h : ℂ)‖ ≤ ρ := by rw [norm_I_mul]; linarith
  have hc2 : ‖Complex.I * (h : ℂ)‖ < ρ / 2 := by rw [norm_I_mul]; linarith
  have hbd' : JetBd (jetE (Complex.I * (h : ℂ)) z) (2 * C') (ρ / 2) := jetBd_jetE hz hρ hc4
  have hsym' : JetSym y (jetE (Complex.I * (h : ℂ)) z) := hsym.jetE_right hz hρ hc2
  have hadd : ‖Complex.I * (h : ℂ)‖ + ‖-(Complex.I * (h : ℂ))‖ < ρ / 2 := by
    rw [norm_I_mul, norm_neg_I_mul]
    linarith
  rw [inner_jetE_left hy hρ hbd' hρ2 hsym' (by linarith) (by linarith) n m,
    jetE_add hz hρ hadd, add_neg_cancel, jetE_zero]

/-- The step `𝓔_{ih}` keeps the symmetry of two jets. -/
lemma JetSym.step {y z : ℕ → K} {C C' ρ : ℝ} (hy : JetBd y C ρ) (hz : JetBd z C' ρ)
    (hρ : 0 < ρ) (hsym : JetSym y z) {h : ℝ} (hh : 8 * |h| ≤ ρ) :
    JetSym (jetE (Complex.I * (h : ℂ)) y) (jetE (Complex.I * (h : ℂ)) z) := by
  intro n m
  rw [inner_jetE_jetE hy hz hρ hsym hh, inner_jetE_jetE hy hz hρ hsym hh, hsym n m]

/-- The step `𝓔_{ih}` keeps the bound of a jet symmetric to itself, exactly. -/
lemma JetBd.step {y : ℕ → K} {C ρ : ℝ} (hy : JetBd y C ρ) (hρ : 0 < ρ) (hsym : JetSym y y)
    {h : ℝ} (hh : 8 * |h| ≤ ρ) : JetBd (jetE (Complex.I * (h : ℂ)) y) C ρ := by
  intro n
  have h1 := inner_jetE_jetE hy hy hρ hsym hh n n
  have h2 : ‖jetE (Complex.I * (h : ℂ)) y n‖ = ‖y n‖ := by
    have e1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (jetE (Complex.I * (h : ℂ)) y n)
    have e2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (y n)
    rw [e1, e2] at h1
    have h3 : ‖jetE (Complex.I * (h : ℂ)) y n‖ ^ 2 = ‖y n‖ ^ 2 := by exact_mod_cast h1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h3
  rw [h2]
  exact hy n

/-! ## The flow of a jet: steps, refinement, addition -/

/-- **ONE STEP**: `𝓔_{ih}`. -/
def jstep (h : ℝ) (y : ℕ → K) : ℕ → K := jetE (Complex.I * (h : ℂ)) y

/-- A jet with a bound at the radius `ρ`, symmetric to itself. -/
def Good (ρ : ℝ) (y : ℕ → K) : Prop := (∃ C : ℝ, JetBd y C ρ) ∧ JetSym y y

lemma jstep_zero (y : ℕ → K) : jstep 0 y = y := by
  unfold jstep
  rw [Complex.ofReal_zero, mul_zero, jetE_zero]

/-- The law of addition for the steps. -/
lemma jstep_add {y : ℕ → K} {C ρ : ℝ} (hy : JetBd y C ρ) (hρ : 0 < ρ) {a b : ℝ}
    (hab : |a| + |b| < ρ / 2) : jstep a (jstep b y) = jstep (a + b) y := by
  unfold jstep
  have hcw : ‖Complex.I * (b : ℂ)‖ + ‖Complex.I * (a : ℂ)‖ < ρ / 2 := by
    rw [norm_I_mul, norm_I_mul]
    linarith
  rw [jetE_add hy hρ hcw]
  have e : Complex.I * (b : ℂ) + Complex.I * (a : ℂ) = Complex.I * ((a + b : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e]

lemma jstep_comm {y : ℕ → K} {C ρ : ℝ} (hy : JetBd y C ρ) (hρ : 0 < ρ) {a b : ℝ}
    (hab : |a| + |b| < ρ / 2) : jstep a (jstep b y) = jstep b (jstep a y) := by
  rw [jstep_add hy hρ hab, jstep_add hy hρ (by linarith : |b| + |a| < ρ / 2), add_comm]

lemma Good.step {ρ : ℝ} (hρ : 0 < ρ) {y : ℕ → K} (hy : Good ρ y) {h : ℝ} (hh : 8 * |h| ≤ ρ) :
    Good ρ (jstep h y) := by
  obtain ⟨⟨C, hC⟩, hs⟩ := hy
  exact ⟨⟨C, hC.step hρ hs hh⟩, hs.step hC hC hρ hh⟩

lemma Good.iterate {ρ : ℝ} (hρ : 0 < ρ) {h : ℝ} (hh : 8 * |h| ≤ ρ) :
    ∀ (j : ℕ) {y : ℕ → K}, Good ρ y → Good ρ ((jstep h)^[j] y)
  | 0, _, hy => hy
  | j + 1, y, hy => by
      rw [Function.iterate_succ_apply]
      exact Good.iterate hρ hh j (hy.step hρ hh)

lemma Good.mono {ρ ρ' : ℝ} {y : ℕ → K} (hy : Good ρ y) (h0 : 0 ≤ ρ') (hle : ρ' ≤ ρ) :
    Good ρ' y := by
  obtain ⟨⟨C, hC⟩, hs⟩ := hy
  exact ⟨⟨C, hC.mono h0 hle⟩, hs⟩

/-- The shifts of a jet with a bound, symmetric to itself, are such jets at half the radius. -/
lemma Good.shift {ρ : ℝ} (hρ : 0 < ρ) {y : ℕ → K} (hy : Good ρ y) (n : ℕ) :
    Good (ρ / 2) (fun k ↦ y (n + k)) := by
  obtain ⟨⟨C, hC⟩, hs⟩ := hy
  exact ⟨⟨_, jetBd_shift hC hρ n⟩, fun a b ↦ hs (n + a) (n + b)⟩

/-- Two maps that agree on an invariant set have the same iterates on it. -/
lemma iterate_eq_of_invariant {X : Type*} {P : X → Prop} {f g : X → X}
    (hinv : ∀ x, P x → P (g x)) (heq : ∀ x, P x → f x = g x) :
    ∀ (n : ℕ) (x : X), P x → f^[n] x = g^[n] x
  | 0, _, _ => rfl
  | n + 1, x, hx => by
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, heq x hx]
      exact iterate_eq_of_invariant hinv heq n (g x) (hinv x hx)

/-- **REFINEMENT OF ONE STEP**: `M` steps of `h/M` are one step of `h`. -/
lemma iterate_jstep_div {y : ℕ → K} {C ρ : ℝ} (hy : JetBd y C ρ) (hρ : 0 < ρ) {h : ℝ}
    (hh : 8 * |h| ≤ ρ) {M : ℕ} (hM : 1 ≤ M) : (jstep (h / M))^[M] y = jstep h y := by
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hM0' : (M : ℝ) ≠ 0 := hM0.ne'
  have hq : 0 ≤ |h| / (M : ℝ) := div_nonneg (abs_nonneg h) hM0.le
  have key : ∀ j : ℕ, j ≤ M → (jstep (h / M))^[j] y = jstep ((j : ℝ) * (h / M)) y := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Function.iterate_zero_apply, Nat.cast_zero, zero_mul, jstep_zero]
    | succ j ih =>
      intro hj
      have hjM : ((j : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast hj
      have hab : |h / (M : ℝ)| + |(j : ℝ) * (h / (M : ℝ))| < ρ / 2 := by
        have e1 : |h / (M : ℝ)| = |h| / (M : ℝ) := by rw [abs_div, abs_of_pos hM0]
        have e2 : |(j : ℝ) * (h / (M : ℝ))| = (j : ℝ) * (|h| / (M : ℝ)) := by
          rw [abs_mul, e1, abs_of_nonneg (Nat.cast_nonneg j)]
        rw [e1, e2]
        have h3 : ((j : ℝ) + 1) * (|h| / (M : ℝ)) ≤ (M : ℝ) * (|h| / (M : ℝ)) :=
          mul_le_mul_of_nonneg_right hjM hq
        have h4 : (M : ℝ) * (|h| / (M : ℝ)) = |h| := by field_simp
        nlinarith [abs_nonneg h]
      rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hj), jstep_add hy hρ hab]
      have e : h / (M : ℝ) + (j : ℝ) * (h / (M : ℝ)) = ((j + 1 : ℕ) : ℝ) * (h / (M : ℝ)) := by
        push_cast
        ring
      rw [e]
  rw [key M le_rfl]
  have e : (M : ℝ) * (h / (M : ℝ)) = h := by field_simp
  rw [e]

/-- **THE FLOW**: `N` steps of `t/N`. -/
def jflow (t : ℝ) (N : ℕ) (y : ℕ → K) : ℕ → K := (jstep (t / N))^[N] y

lemma jflow_zero_time (N : ℕ) (y : ℕ → K) : jflow 0 N y = y := by
  unfold jflow
  rw [zero_div]
  exact Function.iterate_fixed (jstep_zero y) N

/-- One step is the flow in one step. -/
lemma jflow_one (t : ℝ) (y : ℕ → K) : jflow t 1 y = jstep t y := by
  unfold jflow
  rw [Function.iterate_one, Nat.cast_one, div_one]

lemma step_small {ρ t : ℝ} {N : ℕ} (hN : 1 ≤ N) (ht : 8 * |t| ≤ N * ρ) :
    8 * |t / (N : ℝ)| ≤ ρ := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [abs_div, abs_of_pos hN0, ← mul_div_assoc, div_le_iff₀ hN0]
  linarith

/-- **THE FLOW DOES NOT DEPEND ON THE NUMBER OF STEPS**: refining each step. -/
lemma jflow_refine {ρ : ℝ} (hρ : 0 < ρ) {y : ℕ → K} (hy : Good ρ y) {t : ℝ} {N M : ℕ}
    (hN : 1 ≤ N) (hM : 1 ≤ M) (ht : 8 * |t| ≤ N * ρ) : jflow t (M * N) y = jflow t N y := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hN)
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hM)
  have hstep := step_small hN ht
  unfold jflow
  rw [Function.iterate_mul]
  refine iterate_eq_of_invariant (P := Good ρ) (fun x hx ↦ hx.step hρ hstep) (fun x hx ↦ ?_) N y hy
  obtain ⟨⟨C, hC⟩, -⟩ := hx
  have e : t / ((M * N : ℕ) : ℝ) = t / (N : ℝ) / (M : ℝ) := by
    push_cast
    field_simp
  rw [e]
  exact iterate_jstep_div hC hρ hstep hM

/-- The flow of a jet is the same for any two admissible numbers of steps, at any two radii. -/
theorem jflow_indep {ρ₁ ρ₂ : ℝ} (h₁ : 0 < ρ₁) (h₂ : 0 < ρ₂) {y : ℕ → K} (hy₁ : Good ρ₁ y)
    (hy₂ : Good ρ₂ y) {t : ℝ} {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    (ht₁ : 8 * |t| ≤ N₁ * ρ₁) (ht₂ : 8 * |t| ≤ N₂ * ρ₂) : jflow t N₁ y = jflow t N₂ y := by
  rw [← jflow_refine h₁ hy₁ hN₁ hN₂ ht₁, ← jflow_refine h₂ hy₂ hN₂ hN₁ ht₂, Nat.mul_comm]

/-- The Gram of two jets is kept by the iterated step. -/
lemma iterate_inner {ρ : ℝ} (hρ : 0 < ρ) {h : ℝ} (hh : 8 * |h| ≤ ρ) :
    ∀ (j : ℕ) {y z : ℕ → K}, Good ρ y → Good ρ z → JetSym y z → ∀ n m : ℕ,
      inner ℂ ((jstep h)^[j] y n) ((jstep h)^[j] z m) = inner ℂ (y n) (z m)
  | 0, _, _, _, _, _, _, _ => rfl
  | j + 1, y, z, hy, hz, hyz, n, m => by
      obtain ⟨⟨C, hC⟩, hsy⟩ := hy
      obtain ⟨⟨C', hC'⟩, hsz⟩ := hz
      have ih := iterate_inner hρ hh j (Good.step hρ ⟨⟨C, hC⟩, hsy⟩ hh)
        (Good.step hρ ⟨⟨C', hC'⟩, hsz⟩ hh) (hyz.step hC hC' hρ hh) n m
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
      exact inner_jetE_jetE hC hC' hρ hyz hh n m

/-- **THE GRAM IS KEPT BY THE FLOW.** -/
theorem jflow_inner {ρ : ℝ} (hρ : 0 < ρ) {y z : ℕ → K} (hy : Good ρ y) (hz : Good ρ z)
    (hyz : JetSym y z) {t : ℝ} {N : ℕ} (hN : 1 ≤ N) (ht : 8 * |t| ≤ N * ρ) (n m : ℕ) :
    inner ℂ (jflow t N y n) (jflow t N z m) = inner ℂ (y n) (z m) :=
  iterate_inner hρ (step_small hN ht) N hy hz hyz n m

/-- A step passes through the iterates of another step. -/
lemma jstep_iterate_comm {ρ : ℝ} (hρ : 0 < ρ) {a b : ℝ} (ha : 8 * |a| ≤ ρ) (hb : 8 * |b| ≤ ρ) :
    ∀ (j : ℕ) {y : ℕ → K}, Good ρ y → jstep a ((jstep b)^[j] y) = (jstep b)^[j] (jstep a y)
  | 0, _, _ => rfl
  | j + 1, y, hy => by
      obtain ⟨⟨C, hC⟩, hs⟩ := hy
      have hab : |a| + |b| < ρ / 2 := by linarith [abs_nonneg a, abs_nonneg b]
      have ih := jstep_iterate_comm hρ ha hb j (Good.step hρ ⟨⟨C, hC⟩, hs⟩ hb)
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, jstep_comm hC hρ hab]

/-- The iterates of two steps compose to the iterates of their sum. -/
lemma iterate_jstep_add {ρ : ℝ} (hρ : 0 < ρ) {a b : ℝ} (ha : 16 * |a| ≤ ρ) (hb : 16 * |b| ≤ ρ) :
    ∀ (j : ℕ) {y : ℕ → K}, Good ρ y →
      (jstep a)^[j] ((jstep b)^[j] y) = (jstep (a + b))^[j] y
  | 0, _, _ => rfl
  | j + 1, y, hy => by
      obtain ⟨⟨C, hC⟩, hs⟩ := hy
      have ha0 := abs_nonneg a
      have hb0 := abs_nonneg b
      have ha8 : 8 * |a| ≤ ρ := by linarith
      have hb8 : 8 * |b| ≤ ρ := by linarith
      have hab : |a| + |b| < ρ / 2 := by linarith
      have hsum : 8 * |a + b| ≤ ρ := by
        have := abs_add_le a b
        linarith
      have hcomm := jstep_iterate_comm hρ ha8 hb8 j (Good.step hρ ⟨⟨C, hC⟩, hs⟩ hb8)
      have ih := iterate_jstep_add hρ ha hb j (Good.step hρ ⟨⟨C, hC⟩, hs⟩ hsum)
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        Function.iterate_succ_apply, hcomm, jstep_add hC hρ hab, ih]

/-- **THE FLOWS ADD.** -/
theorem jflow_add {ρ : ℝ} (hρ : 0 < ρ) {y : ℕ → K} (hy : Good ρ y) {s t : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hs : 16 * |s| ≤ N * ρ) (ht : 16 * |t| ≤ N * ρ) :
    jflow s N (jflow t N y) = jflow (s + t) N y := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have ha : 16 * |s / (N : ℝ)| ≤ ρ := by
    rw [abs_div, abs_of_pos hN0, ← mul_div_assoc, div_le_iff₀ hN0]
    linarith
  have hb : 16 * |t / (N : ℝ)| ≤ ρ := by
    rw [abs_div, abs_of_pos hN0, ← mul_div_assoc, div_le_iff₀ hN0]
    linarith
  unfold jflow
  rw [iterate_jstep_add hρ ha hb N hy, add_div]

/-! ## Maps and shifts -/

section Maps

variable {K' : Type*} [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']

/-- A bounded linear map passes through the series. -/
lemma map_jetF (T : K →L[ℂ] K') {y : ℕ → K} {C ρ : ℝ} (hy : JetBd y C ρ) (hρ : 0 < ρ) {z : ℂ}
    (hz : ‖z‖ < ρ) : T (jetF y z) = jetF (fun n ↦ T (y n)) z := by
  have h := T.map_tsum (summable_term hy hρ hz)
  have e : (fun n : ℕ ↦ T (jcoef z n • y n)) = fun n : ℕ ↦ jcoef z n • T (y n) :=
    funext fun n ↦ map_smul T _ _
  rw [e] at h
  exact h

/-- A bounded linear map carries the moved jet to the moved jet of the image. -/
lemma map_jetE (T : K →L[ℂ] K') {y : ℕ → K} {C ρ : ℝ} (hy : JetBd y C ρ) (hρ : 0 < ρ) {c : ℂ}
    (hc : ‖c‖ < ρ / 2) : (fun n ↦ T (jetE c y n)) = jetE c (fun n ↦ T (y n)) := by
  funext n
  exact map_jetF T (jetBd_shift hy hρ n) (by linarith) hc

/-- A bounded linear map carries the iterated step to the iterated step of the image. -/
theorem map_iterate {ρ : ℝ} (hρ : 0 < ρ) (T : K →L[ℂ] K') {h : ℝ} (hh : 8 * |h| ≤ ρ) :
    ∀ (j : ℕ) {y : ℕ → K}, Good ρ y →
      (fun n ↦ T ((jstep h)^[j] y n)) = (jstep h)^[j] (fun n ↦ T (y n))
  | 0, _, _ => rfl
  | j + 1, y, hy => by
      obtain ⟨⟨C, hC⟩, hs⟩ := hy
      have hc : ‖Complex.I * (h : ℂ)‖ < ρ / 2 := by
        rw [norm_I_mul]
        linarith [abs_nonneg h]
      have ih := map_iterate hρ T hh j (Good.step hρ ⟨⟨C, hC⟩, hs⟩ hh)
      have e1 : (fun n ↦ T (jstep h y n)) = jstep h (fun n ↦ T (y n)) := map_jetE T hC hρ hc
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact ih.trans (congrArg (fun u ↦ (jstep h)^[j] u) e1)

/-- A bounded linear map carries the flow of a jet to the flow of the image. -/
theorem map_jflow {ρ : ℝ} (hρ : 0 < ρ) (T : K →L[ℂ] K') {y : ℕ → K} (hy : Good ρ y) {t : ℝ}
    {N : ℕ} (hN : 1 ≤ N) (ht : 8 * |t| ≤ N * ρ) :
    (fun n ↦ T (jflow t N y n)) = jflow t N (fun n ↦ T (y n)) :=
  map_iterate hρ T (step_small hN ht) N hy

end Maps

/-- A step of a shifted jet is the shifted step. -/
lemma jstep_shift (h : ℝ) (y : ℕ → K) (n : ℕ) :
    jstep h (fun k ↦ y (n + k)) = fun k ↦ jstep h y (n + k) := jetE_shift _ y n

/-- The iterated step of a shifted jet is the shifted iterated step. -/
theorem iterate_shift (h : ℝ) (n : ℕ) :
    ∀ (j : ℕ) (y : ℕ → K),
      (jstep h)^[j] (fun k ↦ y (n + k)) = fun k ↦ (jstep h)^[j] y (n + k)
  | 0, _ => rfl
  | j + 1, y => by
      have ih := iterate_shift h n j (jstep h y)
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, jstep_shift h y n, ih]

end

end Aperanton.SymmetricJet

#print axioms Aperanton.SymmetricJet.summable_norm_term
#print axioms Aperanton.SymmetricJet.hasDerivAt_jetF
#print axioms Aperanton.SymmetricJet.jetE_add
#print axioms Aperanton.SymmetricJet.inner_jetE_jetE
#print axioms Aperanton.SymmetricJet.JetBd.step
#print axioms Aperanton.SymmetricJet.jflow_indep
#print axioms Aperanton.SymmetricJet.jflow_inner
#print axioms Aperanton.SymmetricJet.jflow_add
#print axioms Aperanton.SymmetricJet.map_jflow
#print axioms Aperanton.SymmetricJet.iterate_shift
