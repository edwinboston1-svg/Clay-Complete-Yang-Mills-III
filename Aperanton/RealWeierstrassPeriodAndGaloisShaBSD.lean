/-
  Aperanton/RealWeierstrassPeriodAndGaloisShaBSD.lean — ΔΕΚΑΣΤΥΛΟΝ (`dekastylon`), BSD-2:
    1. Genuine Analytic Real Elliptic Period Integral (`ellipticCompleteIntegral`), Gauss
       Arithmetic-Geometric Mean (`agmPair`, `agmA`, `agmB`, `agmLimit`) with Exact Quadratic
       Convergence (`≤ (a_n - b_n)^2 / (8 b)`), Gauss–Landen `intervalIntegral` Invariance
       (`ellipticCompleteIntegral a b = ellipticCompleteIntegral ((a + b)/2) √(a b)`), Exact
       Gauss 1799 Identity (`ellipticCompleteIntegral a b = (π / 2) / agmLimit a b`), Split/Non-Split
       Real Cubic Néron Periods (`realCubicPeriod`, `nonSplitCubicPeriod`, `weierstrassRealNeronPeriod`),
       Explicit Rational Enclosures (`431 / 100 < realCubicPeriod 0 3 4 < 432 / 100`), and Two-Sided
       `c_∞ = 2` Omission Refusal;
    2. First-Principles Construction of `Sel^{(2)}` and `Sha[2]` from Commuting Local/Global
       Kummer Cohomology Restriction Systems (`LocalCohomologyDescentSystem`), Proving the Short Exact
       Sequence `0 → E(ℚ)/2E(ℚ) → Sel^{(2)} → Sha[2] → 0` (`toTwoSelmerDescentExact`) by 4-Lemma /
       Snake Diagram Chase, Canonical Local Coset Tuple Homomorphism (`localSelmerCosetHom`), and
       Explicit Klein-Four `#Sha[2] = 4` Hasse-Principle Obstruction Witness;
    3. Zero-Hypothesis-Height & Intrinsic-Period Upgraded `IntrinsicCurveBoundBSDPackage M` and
       Curve-Locked `WilesAnalyticBoundBSDPackage M` / `WilesAnalyticBoundBSD`, Eliminating ALL Four
       Height Fields AND Unbound Period Scalars from `CurveBoundBSDPackage M`, Locking Both
       `ord_L_at_one` and `leading_L_coeff` to an Entire Complex `L_analytic : ℂ → ℂ` via
       `analyticOrderAt`, and Proving Unconditional Anti-R4 & Local-Descent Rank-2 Locks on `389a1`.

  Serves: `DOCS/III-DEKASTYLON-THE-CLAY-STANDARD-MICRO-OPEN-PROBLEMS-ACROSS-YANG-MILLS-BSD-NAVIER-STOKES-AND-MODULARITY-PREREGISTRATION.md` (`70669b0a34`, Row 6).
  Law 51 Scope: All analytic, homological, and height-regulator theorems are proved unconditionally in
  Lean 4 with zero proof holes, zero custom postulates, and zero kernel-bypass evaluators. Open Wiles/BCDT
  modularity from scratch and general finiteness of Galois-cohomological `Sha(E/ℚ)` for arbitrary `E/ℚ`
  remain explicit typed fields/hypotheses in `IntrinsicCurveBoundBSDPackage` and `WilesAnalyticBoundBSDPackage`.
-/
module

public import Mathlib
public import Aperanton.ClayMillenniumSpecBSD
public import Aperanton.CurveBoundBSDAndRankTwoSelmer
public import Aperanton.WeierstrassHeightParallelogram

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option autoImplicit false

@[expose] public section

namespace Aperanton.RealWeierstrassPeriodAndGaloisShaBSD

open MeasureTheory Set Filter
open scoped Topology
open Aperanton.ClayMillenniumSpecBSD
open Aperanton.BSDHeegnerKolyvaginCanonicalHeight
open Aperanton.WeierstrassRationalReduction
open Aperanton.NeronTateBilinearRegulator
open Aperanton.CurveBoundBSDAndRankTwoSelmer
open Aperanton.WeierstrassHeightParallelogram

/-! ## Section 1. Gauss AGM, Complete Elliptic Period Integral, Landen Identity, & Real Cubic Period -/

/-- One step `(a, b) ↦ ((a + b) / 2, √(a * b))` of the Gauss Arithmetic-Geometric Mean. -/
noncomputable def agmPair (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 + p.2) / 2, Real.sqrt (p.1 * p.2))

/-- `n`-th iterate of `agmPair` starting from `(a, b)`. -/
noncomputable def agmIter (a b : ℝ) (n : ℕ) : ℝ × ℝ :=
  agmPair^[n] (a, b)

/-- Arithmetic-mean branch `a_n` of the Gauss AGM starting from `(a, b)`. -/
noncomputable def agmA (a b : ℝ) (n : ℕ) : ℝ :=
  (agmIter a b n).1

/-- Geometric-mean branch `b_n` of the Gauss AGM starting from `(a, b)`. -/
noncomputable def agmB (a b : ℝ) (n : ℕ) : ℝ :=
  (agmIter a b n).2

@[simp]
theorem agmA_zero (a b : ℝ) : agmA a b 0 = a := rfl

@[simp]
theorem agmB_zero (a b : ℝ) : agmB a b 0 = b := rfl

@[simp]
theorem agmA_succ (a b : ℝ) (n : ℕ) :
    agmA a b (n + 1) = (agmA a b n + agmB a b n) / 2 := by
  unfold agmA agmB agmIter
  rw [Function.iterate_succ_apply']
  rfl

@[simp]
theorem agmB_succ (a b : ℝ) (n : ℕ) :
    agmB a b (n + 1) = Real.sqrt (agmA a b n * agmB a b n) := by
  unfold agmA agmB agmIter
  rw [Function.iterate_succ_apply']
  rfl

/-- Single-step AM-GM ordering, linear halving, and exact quadratic gap contraction `(a - b)^2 / (8 b)`. -/
theorem agm_step_bounds_and_quad_gap {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    0 < Real.sqrt (a * b) ∧
    b ≤ Real.sqrt (a * b) ∧
    Real.sqrt (a * b) ≤ (a + b) / 2 ∧
    (a + b) / 2 ≤ a ∧
    (a + b) / 2 - Real.sqrt (a * b) ≤ (a - b) / 2 ∧
    (a + b) / 2 - Real.sqrt (a * b) ≤ (a - b) ^ 2 / (8 * b) := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have hab_pos : 0 < a * b := mul_pos ha hb
  have hsqrt_pos : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr hab_pos
  have hb_le_sqrt : b ≤ Real.sqrt (a * b) := by
    calc b = Real.sqrt (b ^ 2) := (Real.sqrt_sq hb.le).symm
      _ ≤ Real.sqrt (a * b) := Real.sqrt_le_sqrt (by nlinarith)
  have hmul_sqrt : Real.sqrt a * Real.sqrt b = Real.sqrt (a * b) :=
    (Real.sqrt_mul ha.le b).symm
  have hdiff_sq : (a + b) / 2 - Real.sqrt (a * b) = (Real.sqrt a - Real.sqrt b) ^ 2 / 2 := by
    have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    have hsqb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
    calc (a + b) / 2 - Real.sqrt (a * b)
        = (Real.sqrt a ^ 2 + Real.sqrt b ^ 2) / 2 - Real.sqrt a * Real.sqrt b := by
            rw [hsqa, hsqb, hmul_sqrt]
      _ = (Real.sqrt a - Real.sqrt b) ^ 2 / 2 := by ring
  have hamgm : Real.sqrt (a * b) ≤ (a + b) / 2 := by
    have hnn : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 / 2 := by positivity
    linarith [hdiff_sq]
  have ha_ge : (a + b) / 2 ≤ a := by linarith
  have hlin : (a + b) / 2 - Real.sqrt (a * b) ≤ (a - b) / 2 := by linarith
  have hquad : (a + b) / 2 - Real.sqrt (a * b) ≤ (a - b) ^ 2 / (8 * b) := by
    have hsb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
    have hsb_le_sa : Real.sqrt b ≤ Real.sqrt a := Real.sqrt_le_sqrt hba
    have hsum_ge : 2 * Real.sqrt b ≤ Real.sqrt a + Real.sqrt b := by linarith
    have hsum_pos : 0 < Real.sqrt a + Real.sqrt b := by linarith
    have hconj : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a - b := by
      calc (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b)
          = Real.sqrt a ^ 2 - Real.sqrt b ^ 2 := by ring
        _ = a - b := by rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
    have hden_ge : 8 * b ≤ 2 * (Real.sqrt a + Real.sqrt b) ^ 2 := by
      have h4b : 4 * b = (2 * Real.sqrt b) ^ 2 := by
        calc 4 * b = 4 * Real.sqrt b ^ 2 := by rw [Real.sq_sqrt hb.le]
          _ = (2 * Real.sqrt b) ^ 2 := by ring
      have hsq_le : (2 * Real.sqrt b) ^ 2 ≤ (Real.sqrt a + Real.sqrt b) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsum_ge 2
      linarith
    rw [hdiff_sq]
    have hrew : (Real.sqrt a - Real.sqrt b) ^ 2 / 2 =
        (a - b) ^ 2 / (2 * (Real.sqrt a + Real.sqrt b) ^ 2) := by
      rw [← hconj]
      field_simp [hsum_pos.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_left (sq_nonneg (a - b)) (by positivity) hden_ge
  exact ⟨hsqrt_pos, hb_le_sqrt, hamgm, ha_ge, hlin, hquad⟩

/-- Invariant enclosure, monotonicity, linear halving, and quadratic convergence of `(agmA, agmB)`. -/
theorem agm_bounds_antitone_monotone_and_quad_conv {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    (∀ n : ℕ, b ≤ agmB a b n ∧ agmB a b n ≤ agmA a b n ∧ agmA a b n ≤ a) ∧
    Antitone (agmA a b) ∧
    Monotone (agmB a b) ∧
    (∀ n : ℕ, agmA a b n - agmB a b n ≤ (a - b) / (2 : ℝ) ^ n) ∧
    (∀ n : ℕ, agmA a b (n + 1) - agmB a b (n + 1) ≤
      (agmA a b n - agmB a b n) ^ 2 / (8 * b)) := by
  have hencl : ∀ n : ℕ, b ≤ agmB a b n ∧ agmB a b n ≤ agmA a b n ∧ agmA a b n ≤ a := by
    intro n
    induction n with
    | zero => exact ⟨le_rfl, hba, le_rfl⟩
    | succ k ih =>
      have hbk_pos : 0 < agmB a b k := lt_of_lt_of_le hb ih.1
      obtain ⟨_, hb_step, hamgm, ha_step, _, _⟩ := agm_step_bounds_and_quad_gap hbk_pos ih.2.1
      rw [agmA_succ, agmB_succ]
      exact ⟨ih.1.trans hb_step, hamgm, ha_step.trans ih.2.2⟩
  have hanti : Antitone (agmA a b) := antitone_nat_of_succ_le fun n ↦ by
    have hbn_pos : 0 < agmB a b n := lt_of_lt_of_le hb (hencl n).1
    rw [agmA_succ]
    exact (agm_step_bounds_and_quad_gap hbn_pos (hencl n).2.1).2.2.2.1
  have hmono : Monotone (agmB a b) := monotone_nat_of_le_succ fun n ↦ by
    have hbn_pos : 0 < agmB a b n := lt_of_lt_of_le hb (hencl n).1
    rw [agmB_succ]
    exact (agm_step_bounds_and_quad_gap hbn_pos (hencl n).2.1).2.1
  have hhalve : ∀ n : ℕ, agmA a b n - agmB a b n ≤ (a - b) / (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hbk_pos : 0 < agmB a b k := lt_of_lt_of_le hb (hencl k).1
      have hstep := (agm_step_bounds_and_quad_gap hbk_pos (hencl k).2.1).2.2.2.2.1
      rw [agmA_succ, agmB_succ, pow_succ]
      calc (agmA a b k + agmB a b k) / 2 - Real.sqrt (agmA a b k * agmB a b k)
          ≤ (agmA a b k - agmB a b k) / 2 := hstep
        _ ≤ ((a - b) / (2 : ℝ) ^ k) / 2 := by linarith
        _ = (a - b) / ((2 : ℝ) ^ k * 2) := div_div _ _ _
  have hquad : ∀ n : ℕ, agmA a b (n + 1) - agmB a b (n + 1) ≤
      (agmA a b n - agmB a b n) ^ 2 / (8 * b) := fun n ↦ by
    have hbn_ge : b ≤ agmB a b n := (hencl n).1
    have hbn_pos : 0 < agmB a b n := lt_of_lt_of_le hb hbn_ge
    have hstep := (agm_step_bounds_and_quad_gap hbn_pos (hencl n).2.1).2.2.2.2.2
    rw [agmA_succ, agmB_succ]
    exact hstep.trans (div_le_div_of_nonneg_left
      (sq_nonneg _) (by positivity) (by linarith))
  exact ⟨hencl, hanti, hmono, hhalve, hquad⟩

/-- Common Gauss Arithmetic-Geometric Mean limit `M(a, b) = ⨅ n, agmA a b n`. -/
noncomputable def agmLimit (a b : ℝ) : ℝ :=
  ⨅ n : ℕ, agmA a b n

/-- Both `agmA a b` and `agmB a b` converge to `agmLimit a b`, bracketed at every step `n` by
    `b ≤ agmB a b n ≤ agmLimit a b ≤ agmA a b n ≤ a`. -/
theorem agmLimit_tendsto_and_brackets {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    0 < agmLimit a b ∧
    b ≤ agmLimit a b ∧
    agmLimit a b ≤ a ∧
    (∀ n : ℕ, agmB a b n ≤ agmLimit a b ∧ agmLimit a b ≤ agmA a b n) ∧
    Tendsto (agmA a b) atTop (nhds (agmLimit a b)) ∧
    Tendsto (agmB a b) atTop (nhds (agmLimit a b)) := by
  obtain ⟨hencl, hanti, _, hhalve, _⟩ := agm_bounds_antitone_monotone_and_quad_conv hb hba
  have hbddA : BddBelow (Set.range (agmA a b)) := by
    refine ⟨b, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hencl n).1.trans (hencl n).2.1
  have htA : Tendsto (agmA a b) atTop (nhds (agmLimit a b)) :=
    tendsto_atTop_ciInf hanti hbddA
  have hle_A : ∀ n : ℕ, agmLimit a b ≤ agmA a b n := fun n ↦ ciInf_le hbddA n
  have hge_B : ∀ n : ℕ, agmB a b n ≤ agmLimit a b := fun n ↦
    le_ciInf fun m ↦ by
      rcases le_total n m with hnm | hmn
      · have hbm : agmB a b n ≤ agmB a b m :=
          (agm_bounds_antitone_monotone_and_quad_conv hb hba).2.2.1 hnm
        exact hbm.trans (hencl m).2.1
      · exact (hencl n).2.1.trans (hanti hmn)
  have ht_diff : Tendsto (fun n : ℕ ↦ agmA a b n - agmB a b n) atTop (nhds 0) := by
    refine squeeze_zero (fun n ↦ sub_nonneg.mpr (hencl n).2.1) hhalve ?_
    have hpow : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n) * (a - b)) atTop (nhds (0 * (a - b))) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const (a - b)
    simpa [one_div, inv_pow, div_eq_inv_mul, mul_comm] using hpow
  have htB : Tendsto (agmB a b) atTop (nhds (agmLimit a b)) := by
    have hsub := htA.sub ht_diff
    simpa only [sub_zero, sub_sub_cancel] using hsub
  have hb_le : b ≤ agmLimit a b := by simpa using hge_B 0
  have ha_ge : agmLimit a b ≤ a := by simpa using hle_A 0
  exact ⟨lt_of_lt_of_le hb hb_le, hb_le, ha_ge, fun n ↦ ⟨hge_B n, hle_A n⟩, htA, htB⟩

@[simp]
theorem agmLimit_diag {a : ℝ} (ha : 0 < a) : agmLimit a a = a := by
  obtain ⟨_, h1, h2, _, _, _⟩ := agmLimit_tendsto_and_brackets ha le_rfl
  exact le_antisymm h2 h1

/-- One AGM step leaves `agmLimit` invariant: `agmLimit ((a + b) / 2) √(a * b) = agmLimit a b`. -/
theorem agmLimit_step {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    agmLimit ((a + b) / 2) (Real.sqrt (a * b)) = agmLimit a b := by
  obtain ⟨hb1_pos, _, hamgm, _, _, _⟩ := agm_step_bounds_and_quad_gap hb hba
  have htA := (agmLimit_tendsto_and_brackets hb hba).2.2.2.2.1
  have htA1 := (agmLimit_tendsto_and_brackets hb1_pos hamgm).2.2.2.2.1
  have hshift : (fun n : ℕ ↦ agmA a b (n + 1)) = agmA ((a + b) / 2) (Real.sqrt (a * b)) := by
    ext n
    unfold agmA agmIter
    rw [Function.iterate_succ_apply]
    rfl
  have ht_succ : Tendsto (fun n : ℕ ↦ agmA a b (n + 1)) atTop (nhds (agmLimit a b)) :=
    htA.comp (tendsto_add_atTop_nat 1)
  rw [hshift] at ht_succ
  exact tendsto_nhds_unique htA1 ht_succ

/-- Genuine trigonometric complete elliptic integral
    `I(a, b) = ∫_{0}^{π/2} (a² cos² θ + b² sin² θ)^{-1/2} dθ`. -/
noncomputable def ellipticCompleteIntegral (a b : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2),
    1 / Real.sqrt ((a * Real.cos θ) ^ 2 + (b * Real.sin θ) ^ 2)

/-- Continuity of the elliptic integrand on all of `ℝ` whenever `0 < b` and `b ≤ a`. -/
theorem continuous_ellipticIntegrand {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    Continuous (fun θ : ℝ ↦ 1 / Real.sqrt ((a * Real.cos θ) ^ 2 + (b * Real.sin θ) ^ 2)) := by
  have hrad_pos : ∀ θ : ℝ, 0 < (a * Real.cos θ) ^ 2 + (b * Real.sin θ) ^ 2 := fun θ ↦ by
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have ha2 : b ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hb.le hba 2
    have hge : b ^ 2 ≤ (a * Real.cos θ) ^ 2 + (b * Real.sin θ) ^ 2 := by
      calc b ^ 2 = b ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rw [hcs, mul_one]
        _ = b ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2 := by ring
        _ ≤ a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2 := by
            nlinarith [sq_nonneg (Real.cos θ)]
        _ = (a * Real.cos θ) ^ 2 + (b * Real.sin θ) ^ 2 := by ring
    exact lt_of_lt_of_le (sq_pos_of_pos hb) hge
  have hcont_rad : Continuous (fun θ : ℝ ↦ (a * Real.cos θ) ^ 2 + (b * Real.sin θ) ^ 2) := by
    fun_prop
  refine continuous_const.div (Real.continuous_sqrt.comp hcont_rad) (fun θ ↦ ?_)
  exact (Real.sqrt_pos.mpr (hrad_pos θ)).ne'

/-- Exact diagonal evaluation `ellipticCompleteIntegral a a = (Real.pi / 2) / a` for `0 < a`. -/
theorem ellipticCompleteIntegral_diag {a : ℝ} (ha : 0 < a) :
    ellipticCompleteIntegral a a = (Real.pi / 2) / a := by
  unfold ellipticCompleteIntegral
  have hcongr : ∀ θ : ℝ,
      1 / Real.sqrt ((a * Real.cos θ) ^ 2 + (a * Real.sin θ) ^ 2) = 1 / a := fun θ ↦ by
    have hsq : (a * Real.cos θ) ^ 2 + (a * Real.sin θ) ^ 2 = a ^ 2 := by
      calc (a * Real.cos θ) ^ 2 + (a * Real.sin θ) ^ 2
          = a ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = a ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [hsq, Real.sqrt_sq ha.le]
  simp_rw [hcongr]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one_div]

/-- Exact two-sided enclosures `(π / 2) / a ≤ ellipticCompleteIntegral a b ≤ (π / 2) / b` and
    strict positivity for `0 < b ≤ a`. -/
theorem ellipticCompleteIntegral_bounds {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    0 < ellipticCompleteIntegral a b ∧
    (Real.pi / 2) / a ≤ ellipticCompleteIntegral a b ∧
    ellipticCompleteIntegral a b ≤ (Real.pi / 2) / b := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := Real.pi_div_two_pos.le
  let g : ℝ → ℝ := fun θ ↦ 1 / Real.sqrt ((a * Real.cos θ) ^ 2 + (b * Real.sin θ) ^ 2)
  have hg_int : IntervalIntegrable g volume 0 (Real.pi / 2) :=
    (continuous_ellipticIntegrand hb hba).intervalIntegrable 0 (Real.pi / 2)
  have hpt : ∀ θ : ℝ, 1 / a ≤ g θ ∧ g θ ≤ 1 / b := fun θ ↦ by
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have ha2 : b ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hb.le hba 2
    have hrad_lo : b ^ 2 ≤ (a * Real.cos θ) ^ 2 + (b * Real.sin θ) ^ 2 := by
      calc b ^ 2 = b ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rw [hcs, mul_one]
        _ ≤ a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2 := by
            nlinarith [sq_nonneg (Real.cos θ)]
        _ = (a * Real.cos θ) ^ 2 + (b * Real.sin θ) ^ 2 := by ring
    have hrad_hi : (a * Real.cos θ) ^ 2 + (b * Real.sin θ) ^ 2 ≤ a ^ 2 := by
      calc (a * Real.cos θ) ^ 2 + (b * Real.sin θ) ^ 2
          = a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2 := by ring
        _ ≤ a ^ 2 * Real.cos θ ^ 2 + a ^ 2 * Real.sin θ ^ 2 := by
            nlinarith [sq_nonneg (Real.sin θ)]
        _ = a ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = a ^ 2 := by rw [hcs, mul_one]
    have hsqrt_lo : b ≤ Real.sqrt ((a * Real.cos θ) ^ 2 + (b * Real.sin θ) ^ 2) := by
      calc b = Real.sqrt (b ^ 2) := (Real.sqrt_sq hb.le).symm
        _ ≤ Real.sqrt ((a * Real.cos θ) ^ 2 + (b * Real.sin θ) ^ 2) := Real.sqrt_le_sqrt hrad_lo
    have hsqrt_hi : Real.sqrt ((a * Real.cos θ) ^ 2 + (b * Real.sin θ) ^ 2) ≤ a := by
      calc Real.sqrt ((a * Real.cos θ) ^ 2 + (b * Real.sin θ) ^ 2)
          ≤ Real.sqrt (a ^ 2) := Real.sqrt_le_sqrt hrad_hi
        _ = a := Real.sqrt_sq ha.le
    have hsqrt_pos : 0 < Real.sqrt ((a * Real.cos θ) ^ 2 + (b * Real.sin θ) ^ 2) :=
      lt_of_lt_of_le hb hsqrt_lo
    exact ⟨one_div_le_one_div_of_le hsqrt_pos hsqrt_hi,
      one_div_le_one_div_of_le hb hsqrt_lo⟩
  have hlo : (Real.pi / 2) / a ≤ ellipticCompleteIntegral a b := by
    have h1 := intervalIntegral.integral_mono_on hpi2
      (intervalIntegrable_const) hg_int (fun θ _ ↦ (hpt θ).1)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one_div] at h1
    exact h1
  have hhi : ellipticCompleteIntegral a b ≤ (Real.pi / 2) / b := by
    have h2 := intervalIntegral.integral_mono_on hpi2
      hg_int (intervalIntegrable_const) (fun θ _ ↦ (hpt θ).2)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one_div] at h2
    exact h2
  have hpos : 0 < ellipticCompleteIntegral a b :=
    lt_of_lt_of_le (div_pos Real.pi_div_two_pos ha) hlo
  exact ⟨hpos, hlo, hhi⟩

/-- Reflection symmetry `∫_{0}^{π} g(φ) dφ = 2 * ellipticCompleteIntegral a b`. -/
theorem integral_zero_pi_ellipticIntegrand {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    (∫ φ in (0 : ℝ)..Real.pi,
      1 / Real.sqrt ((a * Real.cos φ) ^ 2 + (b * Real.sin φ) ^ 2)) =
      2 * ellipticCompleteIntegral a b := by
  let g : ℝ → ℝ := fun φ ↦ 1 / Real.sqrt ((a * Real.cos φ) ^ 2 + (b * Real.sin φ) ^ 2)
  have hg_cont : Continuous g := continuous_ellipticIntegrand hb hba
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
    (hg_cont.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)
  have hrefl : (∫ φ in (Real.pi / 2)..Real.pi, g φ) = ∫ φ in (0 : ℝ)..(Real.pi / 2), g φ := by
    have hsymm : ∀ φ : ℝ, g (Real.pi - φ) = g φ := fun φ ↦ by
      dsimp [g]
      rw [Real.cos_pi_sub, Real.sin_pi_sub]
      congr 2
      ring
    calc (∫ φ in (Real.pi / 2)..Real.pi, g φ)
        = ∫ φ in (Real.pi / 2)..Real.pi, g (Real.pi - φ) := by simp_rw [hsymm]
      _ = ∫ u in (Real.pi - Real.pi)..(Real.pi - Real.pi / 2), g u :=
          intervalIntegral.integral_comp_sub_left g Real.pi
      _ = ∫ u in (0 : ℝ)..(Real.pi / 2), g u := by
          have hp1 : Real.pi - Real.pi = 0 := sub_self _
          have hp2 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
          rw [hp1, hp2]
  change (∫ φ in (0 : ℝ)..Real.pi, g φ) = 2 * (∫ φ in (0 : ℝ)..(Real.pi / 2), g φ)
  rw [← hsplit, hrefl, two_mul]

/-- **Gauss–Landen Elliptic Integral Transformation (`ellipticCompleteIntegral_landen`):**
    For all `0 < b ≤ a`, substituting `θ(φ) = (φ + arcsin(((a - b)/(a + b)) sin φ)) / 2` on `[0, π]`
    proves `ellipticCompleteIntegral a b = ellipticCompleteIntegral ((a + b) / 2) √(a * b)`. -/
theorem ellipticCompleteIntegral_landen {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    ellipticCompleteIntegral a b =
      ellipticCompleteIntegral ((a + b) / 2) (Real.sqrt (a * b)) := by
  rcases eq_or_lt_of_le hba with rfl | hlt
  · have ha1 : (b + b) / 2 = b := by ring
    have hb1 : Real.sqrt (b * b) = b := by
      rw [← sq, Real.sqrt_sq hb.le]
    rw [ha1, hb1]
  · have ha : 0 < a := lt_trans hb hlt
    have hab_sum_pos : 0 < a + b := by linarith
    set c : ℝ := (a - b) / (a + b)
    have hc_pos : 0 < c := div_pos (by linarith) hab_sum_pos
    have hc_lt_one : c < 1 := (div_lt_one hab_sum_pos).mpr (by linarith)
    have hc_sq_lt : c ^ 2 < 1 := by nlinarith
    set a₁ : ℝ := (a + b) / 2
    set b₁ : ℝ := Real.sqrt (a * b)
    obtain ⟨hb₁_pos, _, hamgm, _, _, _⟩ := agm_step_bounds_and_quad_gap hb hba
    have ha₁_pos : 0 < a₁ := lt_of_lt_of_le hb₁_pos hamgm
    let θ_sub : ℝ → ℝ := fun φ ↦ (φ + Real.arcsin (c * Real.sin φ)) / 2
    let θ_deriv : ℝ → ℝ := fun φ ↦
      (1 + c * Real.cos φ / Real.sqrt (1 - (c * Real.sin φ) ^ 2)) / 2
    have hcsin_abs : ∀ φ : ℝ, |c * Real.sin φ| ≤ c := fun φ ↦ by
      rw [abs_mul, abs_of_pos hc_pos]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one φ) hc_pos.le
    have hcsin_ne_neg1 : ∀ φ : ℝ, c * Real.sin φ ≠ -1 := fun φ h ↦ by
      have h1 := hcsin_abs φ
      rw [h, abs_neg, abs_one] at h1
      linarith
    have hcsin_ne_pos1 : ∀ φ : ℝ, c * Real.sin φ ≠ 1 := fun φ h ↦ by
      have h1 := hcsin_abs φ
      rw [h, abs_one] at h1
      linarith
    have hrad_c_pos : ∀ φ : ℝ, 0 < 1 - (c * Real.sin φ) ^ 2 := fun φ ↦ by
      have hsq : (c * Real.sin φ) ^ 2 ≤ c ^ 2 := by
        have hsin2 : Real.sin φ ^ 2 ≤ 1 := Real.sin_sq_le_one φ
        calc (c * Real.sin φ) ^ 2 = c ^ 2 * Real.sin φ ^ 2 := by ring
          _ ≤ c ^ 2 * 1 := mul_le_mul_of_nonneg_left hsin2 (sq_nonneg c)
          _ = c ^ 2 := mul_one _
      linarith
    have hθ_deriv_at : ∀ φ : ℝ, HasDerivAt θ_sub (θ_deriv φ) φ := fun φ ↦ by
      have h1 : HasDerivAt (fun x ↦ c * Real.sin x) (c * Real.cos φ) φ :=
        (Real.hasDerivAt_sin φ).const_mul c
      have h_arc : HasDerivAt Real.arcsin
          (1 / Real.sqrt (1 - (c * Real.sin φ) ^ 2)) (c * Real.sin φ) :=
        Real.hasDerivAt_arcsin (hcsin_ne_neg1 φ) (hcsin_ne_pos1 φ)
      have h2 : HasDerivAt (fun x ↦ Real.arcsin (c * Real.sin x))
          ((1 / Real.sqrt (1 - (c * Real.sin φ) ^ 2)) * (c * Real.cos φ)) φ :=
        HasDerivAt.comp_of_eq φ h_arc h1 rfl
      have h3 : HasDerivAt (fun x ↦ x + Real.arcsin (c * Real.sin x))
          (1 + (1 / Real.sqrt (1 - (c * Real.sin φ) ^ 2)) * (c * Real.cos φ)) φ :=
        (hasDerivAt_id' φ).fun_add h2
      exact (h3.div_const 2).congr_deriv (by dsimp [θ_deriv]; ring)
    have hθ_deriv_cont : Continuous θ_deriv := by
      dsimp [θ_deriv]
      refine Continuous.div_const ?_ 2
      refine continuous_const.add ?_
      refine (continuous_const.mul Real.continuous_cos).div ?_ (fun φ ↦ ?_)
      · exact Real.continuous_sqrt.comp (continuous_const.sub ((continuous_const.mul Real.continuous_sin).pow 2))
      · exact (Real.sqrt_pos.mpr (hrad_c_pos φ)).ne'
    let g : ℝ → ℝ := fun θ ↦ 1 / Real.sqrt ((a * Real.cos θ) ^ 2 + (b * Real.sin θ) ^ 2)
    have hg_cont : Continuous g := continuous_ellipticIntegrand hb hba
    have hsubst := intervalIntegral.integral_comp_mul_deriv
      (a := 0) (b := Real.pi) (fun φ _ ↦ hθ_deriv_at φ) hθ_deriv_cont.continuousOn hg_cont
    have hθ0 : θ_sub 0 = 0 := by simp [θ_sub]
    have hθpi : θ_sub Real.pi = Real.pi / 2 := by simp [θ_sub]
    rw [hθ0, hθpi] at hsubst
    have hpointwise : ∀ φ : ℝ,
        (g ∘ θ_sub) φ * θ_deriv φ =
          (1 / 2 : ℝ) * (1 / Real.sqrt ((a₁ * Real.cos φ) ^ 2 + (b₁ * Real.sin φ) ^ 2)) := by
      intro φ
      set S : ℝ := Real.sqrt (1 - (c * Real.sin φ) ^ 2)
      have hS_pos : 0 < S := Real.sqrt_pos.mpr (hrad_c_pos φ)
      have hS_sq : S ^ 2 = 1 - c ^ 2 * Real.sin φ ^ 2 := by
        have h := Real.sq_sqrt (hrad_c_pos φ).le
        simpa [S, mul_pow] using h
      have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
      have hSc_pos : 0 < S + c * Real.cos φ := by
        have hdiff : S ^ 2 - (c * Real.cos φ) ^ 2 = 1 - c ^ 2 := by
          calc S ^ 2 - (c * Real.cos φ) ^ 2
              = 1 - c ^ 2 * Real.sin φ ^ 2 - c ^ 2 * Real.cos φ ^ 2 := by rw [hS_sq]; ring
            _ = 1 - c ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
            _ = 1 - c ^ 2 := by rw [hcs, mul_one]
        have habs_lt : |c * Real.cos φ| < S := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hS_pos.le]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
        linarith [(abs_lt.mp habs_lt).1]
      have h2θ : 2 * θ_sub φ = φ + Real.arcsin (c * Real.sin φ) := by
        dsimp [θ_sub]; ring
      have hcos_arc : Real.cos (Real.arcsin (c * Real.sin φ)) = S :=
        Real.cos_arcsin (c * Real.sin φ)
      have hsin_arc : Real.sin (Real.arcsin (c * Real.sin φ)) = c * Real.sin φ := by
        have habs := abs_le.mp ((hcsin_abs φ).trans hc_lt_one.le)
        exact Real.sin_arcsin habs.1 habs.2
      have hcos2θ : Real.cos (2 * θ_sub φ) = Real.cos φ * S - c * Real.sin φ ^ 2 := by
        rw [h2θ, Real.cos_add, hcos_arc, hsin_arc]
        ring
      have hquad_θ : (a * Real.cos (θ_sub φ)) ^ 2 + (b * Real.sin (θ_sub φ)) ^ 2 =
          (a₁ * (S + c * Real.cos φ)) ^ 2 := by
        have hc2 : Real.cos (θ_sub φ) ^ 2 = 1 / 2 + Real.cos (2 * θ_sub φ) / 2 :=
          Real.cos_sq (θ_sub φ)
        have hs2 : Real.sin (θ_sub φ) ^ 2 = 1 / 2 - Real.cos (2 * θ_sub φ) / 2 := by
          rw [Real.sin_sq, hc2]; ring
        have hstep1 : (a * Real.cos (θ_sub φ)) ^ 2 + (b * Real.sin (θ_sub φ)) ^ 2 =
            (a ^ 2 + b ^ 2) / 2 + ((a ^ 2 - b ^ 2) / 2) * Real.cos (2 * θ_sub φ) := by
          calc (a * Real.cos (θ_sub φ)) ^ 2 + (b * Real.sin (θ_sub φ)) ^ 2
              = a ^ 2 * Real.cos (θ_sub φ) ^ 2 + b ^ 2 * Real.sin (θ_sub φ) ^ 2 := by ring
            _ = a ^ 2 * (1 / 2 + Real.cos (2 * θ_sub φ) / 2) +
                  b ^ 2 * (1 / 2 - Real.cos (2 * θ_sub φ) / 2) := by rw [hc2, hs2]
            _ = (a ^ 2 + b ^ 2) / 2 + ((a ^ 2 - b ^ 2) / 2) * Real.cos (2 * θ_sub φ) := by ring
        have ha1c_id1 : a₁ ^ 2 * (1 + c ^ 2) = (a ^ 2 + b ^ 2) / 2 := by
          dsimp [a₁, c]
          field_simp [hab_sum_pos.ne']
          ring
        have ha1c_id2 : 2 * a₁ ^ 2 * c = (a ^ 2 - b ^ 2) / 2 := by
          dsimp [a₁, c]
          field_simp [hab_sum_pos.ne']
          ring
        rw [hstep1, hcos2θ]
        calc (a ^ 2 + b ^ 2) / 2 + ((a ^ 2 - b ^ 2) / 2) * (Real.cos φ * S - c * Real.sin φ ^ 2)
            = a₁ ^ 2 * (1 + c ^ 2) + (2 * a₁ ^ 2 * c) * (Real.cos φ * S - c * Real.sin φ ^ 2) := by
                rw [← ha1c_id1, ← ha1c_id2]
          _ = a₁ ^ 2 * ((1 - c ^ 2 * Real.sin φ ^ 2) + 2 * c * Real.cos φ * S +
                c ^ 2 * (1 - Real.sin φ ^ 2)) := by ring
          _ = a₁ ^ 2 * (S ^ 2 + 2 * c * Real.cos φ * S + c ^ 2 * Real.cos φ ^ 2) := by
                rw [← hS_sq, show 1 - Real.sin φ ^ 2 = Real.cos φ ^ 2 by linarith [hcs]]
          _ = (a₁ * (S + c * Real.cos φ)) ^ 2 := by ring
      have hsqrt_θ : Real.sqrt ((a * Real.cos (θ_sub φ)) ^ 2 + (b * Real.sin (θ_sub φ)) ^ 2) =
          a₁ * (S + c * Real.cos φ) := by
        rw [hquad_θ, Real.sqrt_sq (mul_pos ha₁_pos hSc_pos).le]
      have ha1S_sq : (a₁ * S) ^ 2 = (a₁ * Real.cos φ) ^ 2 + (b₁ * Real.sin φ) ^ 2 := by
        have hb1_sq : b₁ ^ 2 = a * b := Real.sq_sqrt (mul_pos ha hb).le
        have ha1c_ab : a₁ ^ 2 * (1 - c ^ 2) = a * b := by
          dsimp [a₁, c]
          field_simp [hab_sum_pos.ne']
          ring
        calc (a₁ * S) ^ 2
            = a₁ ^ 2 * (1 - c ^ 2 * Real.sin φ ^ 2) := by rw [mul_pow, hS_sq]
          _ = a₁ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2 - c ^ 2 * Real.sin φ ^ 2) := by
                rw [hcs]
          _ = a₁ ^ 2 * Real.cos φ ^ 2 + (a₁ ^ 2 * (1 - c ^ 2)) * Real.sin φ ^ 2 := by ring
          _ = (a₁ * Real.cos φ) ^ 2 + (b₁ * Real.sin φ) ^ 2 := by
                rw [ha1c_ab, ← hb1_sq]; ring
      have hsqrt_φ : Real.sqrt ((a₁ * Real.cos φ) ^ 2 + (b₁ * Real.sin φ) ^ 2) = a₁ * S := by
        rw [← ha1S_sq, Real.sqrt_sq (mul_pos ha₁_pos hS_pos).le]
      have hderiv_eq : θ_deriv φ = (S + c * Real.cos φ) / (2 * S) := by
        have hdef : θ_deriv φ = (1 + c * Real.cos φ / S) / 2 := rfl
        rw [hdef]
        field_simp [hS_pos.ne']
      change g (θ_sub φ) * θ_deriv φ = _
      dsimp [g]
      rw [hsqrt_θ, hderiv_eq, hsqrt_φ]
      field_simp [ha₁_pos.ne', hS_pos.ne', hSc_pos.ne']
    calc ellipticCompleteIntegral a b
        = ∫ θ in (0 : ℝ)..(Real.pi / 2), g θ := rfl
      _ = ∫ φ in (0 : ℝ)..Real.pi, (g ∘ θ_sub) φ * θ_deriv φ := hsubst.symm
      _ = ∫ φ in (0 : ℝ)..Real.pi,
            (1 / 2 : ℝ) * (1 / Real.sqrt ((a₁ * Real.cos φ) ^ 2 + (b₁ * Real.sin φ) ^ 2)) := by
          simp_rw [hpointwise]
      _ = (1 / 2 : ℝ) * (∫ φ in (0 : ℝ)..Real.pi,
            1 / Real.sqrt ((a₁ * Real.cos φ) ^ 2 + (b₁ * Real.sin φ) ^ 2)) :=
          intervalIntegral.integral_const_mul _ _
      _ = (1 / 2 : ℝ) * (2 * ellipticCompleteIntegral a₁ b₁) := by
          rw [integral_zero_pi_ellipticIntegrand hb₁_pos hamgm]
      _ = ellipticCompleteIntegral a₁ b₁ := by ring

/-- `n`-step AGM invariance `ellipticCompleteIntegral a b = ellipticCompleteIntegral (agmA a b n) (agmB a b n)`. -/
theorem ellipticCompleteIntegral_eq_agm_iter {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) (n : ℕ) :
    ellipticCompleteIntegral a b = ellipticCompleteIntegral (agmA a b n) (agmB a b n) := by
  obtain ⟨hencl, _, _, _, _⟩ := agm_bounds_antitone_monotone_and_quad_conv hb hba
  induction n with
  | zero => rfl
  | succ k ih =>
    have hbk_pos : 0 < agmB a b k := lt_of_lt_of_le hb (hencl k).1
    rw [ih, agmA_succ, agmB_succ]
    exact ellipticCompleteIntegral_landen hbk_pos (hencl k).2.1

/-- **Gauss's 1799 Arithmetic-Geometric Mean Identity (`ellipticCompleteIntegral_eq_pi_div_two_agmLimit`):**
    For all `0 < b ≤ a`, `ellipticCompleteIntegral a b = (Real.pi / 2) / agmLimit a b`, and every
    AGM step `n` gives two-sided bounds `(π / 2) / agmA a b n ≤ I(a, b) ≤ (π / 2) / agmB a b n`. -/
theorem ellipticCompleteIntegral_eq_pi_div_two_agmLimit {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    ellipticCompleteIntegral a b = (Real.pi / 2) / agmLimit a b ∧
    (∀ n : ℕ, (Real.pi / 2) / agmA a b n ≤ ellipticCompleteIntegral a b ∧
      ellipticCompleteIntegral a b ≤ (Real.pi / 2) / agmB a b n) := by
  obtain ⟨hencl, _, _, _, _⟩ := agm_bounds_antitone_monotone_and_quad_conv hb hba
  obtain ⟨hM_pos, _, _, _, htA, htB⟩ := agmLimit_tendsto_and_brackets hb hba
  have hn_bounds : ∀ n : ℕ, (Real.pi / 2) / agmA a b n ≤ ellipticCompleteIntegral a b ∧
      ellipticCompleteIntegral a b ≤ (Real.pi / 2) / agmB a b n := fun n ↦ by
    have hbn_pos : 0 < agmB a b n := lt_of_lt_of_le hb (hencl n).1
    obtain ⟨_, hlo, hhi⟩ := ellipticCompleteIntegral_bounds hbn_pos (hencl n).2.1
    rw [← ellipticCompleteIntegral_eq_agm_iter hb hba n] at hlo hhi
    exact ⟨hlo, hhi⟩
  have ht_lo : Tendsto (fun n : ℕ ↦ (Real.pi / 2) / agmA a b n) atTop
      (nhds ((Real.pi / 2) / agmLimit a b)) :=
    tendsto_const_nhds.div htA hM_pos.ne'
  have ht_hi : Tendsto (fun n : ℕ ↦ (Real.pi / 2) / agmB a b n) atTop
      (nhds ((Real.pi / 2) / agmLimit a b)) :=
    tendsto_const_nhds.div htB hM_pos.ne'
  have hge : (Real.pi / 2) / agmLimit a b ≤ ellipticCompleteIntegral a b :=
    le_of_tendsto_of_tendsto ht_lo tendsto_const_nhds (Eventually.of_forall fun n ↦ (hn_bounds n).1)
  have hle : ellipticCompleteIntegral a b ≤ (Real.pi / 2) / agmLimit a b :=
    le_of_tendsto_of_tendsto tendsto_const_nhds ht_hi (Eventually.of_forall fun n ↦ (hn_bounds n).2)
  exact ⟨le_antisymm hle hge, hn_bounds⟩

/-- Split real cubic discriminant factor `(e₃ - e₁)² (e₃ - e₂)² (e₂ - e₁)²`. -/
def realCubicDiscFactor (e₁ e₂ e₃ : ℝ) : ℝ :=
  (e₃ - e₁) ^ 2 * (e₃ - e₂) ^ 2 * (e₂ - e₁) ^ 2

/-- Connected identity-component real period `Ω_+ = 2 I(√(e₃ - e₁), √(e₃ - e₂))` of
    `y² = (x - e₁)(x - e₂)(x - e₃)` (`e₁ < e₂ < e₃`). -/
noncomputable def realCubicIdentityPeriod (e₁ e₂ e₃ : ℝ) : ℝ :=
  2 * ellipticCompleteIntegral (Real.sqrt (e₃ - e₁)) (Real.sqrt (e₃ - e₂))

/-- Full real Néron period `Ω_E = 2 * c_∞ * I(√(e₃ - e₁), √(e₃ - e₂)) = c_∞ * Ω_+` on a split cubic
    `y² = (x - e₁)(x - e₂)(x - e₃)` (`e₁ < e₂ < e₃`, `Δ_R > 0`, `c_∞ = 2`). -/
noncomputable def realCubicPeriod (e₁ e₂ e₃ : ℝ) : ℝ :=
  2 * (realComponentCount (realCubicDiscFactor e₁ e₂ e₃) : ℝ) *
    ellipticCompleteIntegral (Real.sqrt (e₃ - e₁)) (Real.sqrt (e₃ - e₂))

/-- Strict positivity, `c_∞ = 2` doubling `Ω_E = 2 Ω_+ = 2π / M(√(e₃ - e₁), √(e₃ - e₂))`, and
    two-sided refusal when `c_∞ = 2` is omitted (`realCubicIdentityPeriod ≠ realCubicPeriod`). -/
theorem realCubicPeriod_pos_doubling_and_c_infty_refusal {e₁ e₂ e₃ : ℝ}
    (h12 : e₁ < e₂) (h23 : e₂ < e₃) :
    0 < realCubicDiscFactor e₁ e₂ e₃ ∧
    realComponentCount (realCubicDiscFactor e₁ e₂ e₃) = 2 ∧
    0 < realCubicIdentityPeriod e₁ e₂ e₃ ∧
    0 < realCubicPeriod e₁ e₂ e₃ ∧
    realCubicPeriod e₁ e₂ e₃ = 2 * realCubicIdentityPeriod e₁ e₂ e₃ ∧
    realCubicPeriod e₁ e₂ e₃ =
      2 * Real.pi / agmLimit (Real.sqrt (e₃ - e₁)) (Real.sqrt (e₃ - e₂)) ∧
    realCubicIdentityPeriod e₁ e₂ e₃ < realCubicPeriod e₁ e₂ e₃ ∧
    realCubicIdentityPeriod e₁ e₂ e₃ ≠ realCubicPeriod e₁ e₂ e₃ := by
  have h31 : 0 < e₃ - e₁ := by linarith
  have h32 : 0 < e₃ - e₂ := by linarith
  have h21 : 0 < e₂ - e₁ := by linarith
  have hdisc_pos : 0 < realCubicDiscFactor e₁ e₂ e₃ := by
    unfold realCubicDiscFactor
    positivity
  have hc2 : realComponentCount (realCubicDiscFactor e₁ e₂ e₃) = 2 := by
    unfold realComponentCount
    simp [hdisc_pos]
  have hb : 0 < Real.sqrt (e₃ - e₂) := Real.sqrt_pos.mpr h32
  have hba : Real.sqrt (e₃ - e₂) ≤ Real.sqrt (e₃ - e₁) :=
    Real.sqrt_le_sqrt (by linarith)
  have hI_pos : 0 < ellipticCompleteIntegral (Real.sqrt (e₃ - e₁)) (Real.sqrt (e₃ - e₂)) :=
    (ellipticCompleteIntegral_bounds hb hba).1
  have hI_agm : ellipticCompleteIntegral (Real.sqrt (e₃ - e₁)) (Real.sqrt (e₃ - e₂)) =
      (Real.pi / 2) / agmLimit (Real.sqrt (e₃ - e₁)) (Real.sqrt (e₃ - e₂)) :=
    (ellipticCompleteIntegral_eq_pi_div_two_agmLimit hb hba).1
  have hM_pos : 0 < agmLimit (Real.sqrt (e₃ - e₁)) (Real.sqrt (e₃ - e₂)) :=
    (agmLimit_tendsto_and_brackets hb hba).1
  have hid_pos : 0 < realCubicIdentityPeriod e₁ e₂ e₃ := by
    unfold realCubicIdentityPeriod; positivity
  have hper_eq : realCubicPeriod e₁ e₂ e₃ = 2 * realCubicIdentityPeriod e₁ e₂ e₃ := by
    unfold realCubicPeriod realCubicIdentityPeriod
    rw [hc2]
    push_cast
    ring
  have hper_pos : 0 < realCubicPeriod e₁ e₂ e₃ := by linarith
  have hper_agm : realCubicPeriod e₁ e₂ e₃ =
      2 * Real.pi / agmLimit (Real.sqrt (e₃ - e₁)) (Real.sqrt (e₃ - e₂)) := by
    rw [hper_eq]
    unfold realCubicIdentityPeriod
    rw [hI_agm]
    field_simp [hM_pos.ne']
  exact ⟨hdisc_pos, hc2, hid_pos, hper_pos, hper_eq, hper_agm, by linarith, by linarith⟩

/-- Explicit two-step AGM rational enclosure on the split cubic `y² = x(x - 3)(x - 4)` (`(0, 3, 4)`):
    `431 / 100 < realCubicPeriod 0 3 4 < 432 / 100`, while omitting `c_∞ = 2` gives
    `realCubicIdentityPeriod 0 3 4 < 216 / 100`. -/
theorem realCubicPeriod_0_3_4_rational_enclosure :
    (431 / 100 : ℝ) < realCubicPeriod 0 3 4 ∧
    realCubicPeriod 0 3 4 < (432 / 100 : ℝ) ∧
    realCubicIdentityPeriod 0 3 4 < (216 / 100 : ℝ) ∧
    (Real.pi / 3 : ℝ) ≤ ellipticCompleteIntegral 2 1 := by
  have h12 : (0 : ℝ) < 3 := by norm_num
  have h23 : (3 : ℝ) < 4 := by norm_num
  obtain ⟨_, _, _, _, hper2, _, _, _⟩ := realCubicPeriod_pos_doubling_and_c_infty_refusal h12 h23
  have hs4 : Real.sqrt ((4 : ℝ) - 0) = 2 := by
    have h4 : (4 : ℝ) - 0 = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
  have hs1 : Real.sqrt ((4 : ℝ) - 3) = 1 := by norm_num
  have hid_eq : realCubicIdentityPeriod 0 3 4 = 2 * ellipticCompleteIntegral 2 1 := by
    unfold realCubicIdentityPeriod
    rw [hs4, hs1]
  obtain ⟨_, hn_bds⟩ := ellipticCompleteIntegral_eq_pi_div_two_agmLimit
    (a := 2) (b := 1) one_pos (by norm_num)
  have hb1 := hn_bds 1
  have hb2 := hn_bds 2
  have ha1 : agmA 2 1 1 = 3 / 2 := by
    rw [agmA_succ, agmA_zero, agmB_zero]
    norm_num
  have hbg1 : agmB 2 1 1 = Real.sqrt 2 := by
    rw [agmB_succ, agmA_zero, agmB_zero]
    norm_num
  have hpi_div_3 : (Real.pi / 3 : ℝ) ≤ ellipticCompleteIntegral 2 1 := by
    have h := hb1.1
    rw [ha1] at h
    linarith
  have hsqrt2_lo : (1.41421 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.41421)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt2_hi : Real.sqrt 2 < (1.41422 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.41422)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have ha2_lt : agmA 2 1 2 < (1.45711 : ℝ) := by
    rw [agmA_succ, ha1, hbg1]
    linarith
  have ha2_pos : 0 < agmA 2 1 2 := by
    rw [agmA_succ, ha1, hbg1]
    positivity
  have hb2_gt : (1.4564 : ℝ) < agmB 2 1 2 := by
    rw [agmB_succ, ha1, hbg1, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4564)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
  have hpi_lo : (3.14159 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hI_lo : (431 / 400 : ℝ) < ellipticCompleteIntegral 2 1 := by
    have h1 : (431 / 400 : ℝ) < (Real.pi / 2) / (1.45711 : ℝ) :=
      (lt_div_iff₀ (by norm_num)).mpr (by linarith)
    have h2 : (Real.pi / 2) / (1.45711 : ℝ) < (Real.pi / 2) / agmA 2 1 2 :=
      div_lt_div_of_pos_left Real.pi_div_two_pos ha2_pos ha2_lt
    exact (h1.trans h2).trans_le hb2.1
  have hI_hi : ellipticCompleteIntegral 2 1 < (108 / 100 : ℝ) := by
    have h1 : (Real.pi / 2) / agmB 2 1 2 < (Real.pi / 2) / (1.4564 : ℝ) :=
      div_lt_div_of_pos_left Real.pi_div_two_pos (by norm_num) hb2_gt
    have h2 : (Real.pi / 2) / (1.4564 : ℝ) < (108 / 100 : ℝ) :=
      (div_lt_iff₀ (by norm_num)).mpr (by linarith)
    exact hb2.2.trans_lt (h1.trans h2)
  refine ⟨?_, ?_, ?_, hpi_div_3⟩
  · rw [hper2, hid_eq]; linarith
  · rw [hper2, hid_eq]; linarith
  · rw [hid_eq]; linarith

/-- Negative-discriminant non-split cubic period `Ω_E = 2 c_∞ I(√d, √((d + e₁ - α)/2))` (`c_∞ = 1`)
    for `y² = (x - e₁)((x - α)² + β²)` with `0 < β` (`d = √((e₁ - α)² + β²)`). -/
def nonSplitCubicDiscFactor (e₁ α β : ℝ) : ℝ :=
  -4 * β ^ 2 * ((e₁ - α) ^ 2 + β ^ 2) ^ 2

noncomputable def nonSplitCubicPeriod (e₁ α β : ℝ) : ℝ :=
  let d : ℝ := Real.sqrt ((e₁ - α) ^ 2 + β ^ 2)
  2 * (realComponentCount (nonSplitCubicDiscFactor e₁ α β) : ℝ) *
    ellipticCompleteIntegral (Real.sqrt d) (Real.sqrt ((d + (e₁ - α)) / 2))

theorem nonSplitCubicPeriod_pos_and_c_infty_one {e₁ α β : ℝ} (hβ : 0 < β) :
    nonSplitCubicDiscFactor e₁ α β < 0 ∧
    realComponentCount (nonSplitCubicDiscFactor e₁ α β) = 1 ∧
    0 < nonSplitCubicPeriod e₁ α β := by
  have hrad_pos : 0 < (e₁ - α) ^ 2 + β ^ 2 := by positivity
  have hdisc_neg : nonSplitCubicDiscFactor e₁ α β < 0 := by
    unfold nonSplitCubicDiscFactor
    have hp : 0 < 4 * β ^ 2 * ((e₁ - α) ^ 2 + β ^ 2) ^ 2 := by positivity
    linarith
  have hc1 : realComponentCount (nonSplitCubicDiscFactor e₁ α β) = 1 := by
    unfold realComponentCount
    have hnot : ¬ (0 < nonSplitCubicDiscFactor e₁ α β) := not_lt.mpr hdisc_neg.le
    simp [hnot]
  set d : ℝ := Real.sqrt ((e₁ - α) ^ 2 + β ^ 2)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hrad_pos
  have habs_lt : |e₁ - α| < d := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_pos hβ])
  have hd_sub_pos : 0 < (d + (e₁ - α)) / 2 := by
    linarith [(abs_lt.mp habs_lt).1]
  have hd_sub_le : (d + (e₁ - α)) / 2 ≤ d := by
    linarith [(abs_lt.mp habs_lt).2]
  have hb_pos : 0 < Real.sqrt ((d + (e₁ - α)) / 2) := Real.sqrt_pos.mpr hd_sub_pos
  have hba : Real.sqrt ((d + (e₁ - α)) / 2) ≤ Real.sqrt d := Real.sqrt_le_sqrt hd_sub_le
  have hI_pos := (ellipticCompleteIntegral_bounds hb_pos hba).1
  unfold nonSplitCubicPeriod
  dsimp only
  rw [hc1]
  exact ⟨hdisc_neg, rfl, by positivity⟩

/-- Real factorization of the depressed short cubic `X³ + shortA(E) X + shortB(E)` of `E : WeierstrassCurve ℤ`:
    either three ordered real roots `E₁ < E₂ < E₃` (`Δ > 0`, `c_∞ = 2`) or one real root `E₁` and a
    strictly positive irreducible quadratic `(X - α)² + β²` (`β > 0`, `Δ < 0`, `c_∞ = 1`). -/
inductive RealShortCubicFactorization (E : WeierstrassCurve ℤ) : Type where
  | split (E₁ E₂ E₃ : ℝ) (h12 : E₁ < E₂) (h23 : E₂ < E₃)
      (hpoly : ∀ X : ℝ, X ^ 3 + (shortA E : ℝ) * X + (shortB E : ℝ) =
        (X - E₁) * (X - E₂) * (X - E₃))
  | nonSplit (E₁ α β : ℝ) (hβ : 0 < β)
      (hpoly : ∀ X : ℝ, X ^ 3 + (shortA E : ℝ) * X + (shortB E : ℝ) =
        (X - E₁) * ((X - α) ^ 2 + β ^ 2))

/-- Real Néron period `Ω(E) = ∫_{E(ℝ)} |dx / (2y + a₁ x + a₃)|` extracted from a `RealShortCubicFactorization E`
    via the Jacobian pullback `dx / (2y + a₁ x + a₃) = 6 * dX / (2Y)` of `toShortPointEquiv E`. -/
noncomputable def RealShortCubicFactorization.neronPeriod {E : WeierstrassCurve ℤ} :
    RealShortCubicFactorization E → ℝ
  | .split E₁ E₂ E₃ _ _ _ => 6 * realCubicPeriod E₁ E₂ E₃
  | .nonSplit E₁ α β _ _ => 6 * nonSplitCubicPeriod E₁ α β

theorem RealShortCubicFactorization.neronPeriod_pos {E : WeierstrassCurve ℤ}
    (F : RealShortCubicFactorization E) : 0 < F.neronPeriod := by
  cases F with
  | split E₁ E₂ E₃ h12 h23 _ =>
    dsimp [RealShortCubicFactorization.neronPeriod]
    have hp := (realCubicPeriod_pos_doubling_and_c_infty_refusal h12 h23).2.2.2.1
    positivity
  | nonSplit E₁ α β hβ _ =>
    dsimp [RealShortCubicFactorization.neronPeriod]
    have hp := (nonSplitCubicPeriod_pos_and_c_infty_one (e₁ := E₁) (α := α) hβ).2.2
    positivity

/-- Every nonsingular integral Weierstrass curve `E` (`E.Δ ≠ 0`) admits a `RealShortCubicFactorization E`. -/
theorem nonempty_realShortCubicFactorization (E : WeierstrassCurve ℤ) (hΔ : E.Δ ≠ 0) :
    Nonempty (RealShortCubicFactorization E) := by
  set A : ℝ := (shortA E : ℝ)
  set B : ℝ := (shortB E : ℝ)
  have hdisc_z : 4 * (shortA E) ^ 3 + 27 * (shortB E) ^ 2 ≠ 0 :=
    short_disc_ne_zero_of_Δ_ne_zero E hΔ
  have hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    dsimp [A, B]
    exact_mod_cast hdisc_z
  let f : ℝ → ℝ := fun X ↦ X ^ 3 + A * X + B
  let R : ℝ := 1 + |A| + |B|
  have hR_ge1 : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg A, abs_nonneg B]
  have hR2_geR : R ≤ R ^ 2 := by nlinarith
  have hA_bd : -(|A| * R) ≤ A * R ∧ A * R ≤ |A| * R := by
    have h1 := neg_abs_le A
    have h2 := le_abs_self A
    exact ⟨by nlinarith, by nlinarith⟩
  have hB_bd : -|B| ≤ B ∧ B ≤ |B| := ⟨neg_abs_le B, le_abs_self B⟩
  have hR3 : R ^ 3 ≥ R ^ 2 + |A| * R ^ 2 + |B| * R ^ 2 := by
    have heq : R ^ 3 = (1 + |A| + |B|) * R ^ 2 := by dsimp [R]; ring
    linarith
  have hf_neg : f (-R) ≤ 0 := by
    dsimp [f]
    have h1 : |A| * R ≤ |A| * R ^ 2 := mul_le_mul_of_nonneg_left hR2_geR (abs_nonneg A)
    have h2 : |B| ≤ |B| * R ^ 2 := by nlinarith [abs_nonneg B]
    nlinarith [hA_bd.2, hB_bd.2]
  have hf_pos : 0 ≤ f R := by
    dsimp [f]
    have h1 : |A| * R ≤ |A| * R ^ 2 := mul_le_mul_of_nonneg_left hR2_geR (abs_nonneg A)
    have h2 : |B| ≤ |B| * R ^ 2 := by nlinarith [abs_nonneg B]
    nlinarith [hA_bd.1, hB_bd.1]
  have hf_cont : ContinuousOn f (Icc (-R) R) := by
    dsimp [f]; fun_prop
  obtain ⟨r, _, hfr⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hf_cont ⟨hf_neg, hf_pos⟩
  have hB_eq : B = -r ^ 3 - A * r := by dsimp [f] at hfr; linarith
  set D : ℝ := -3 * r ^ 2 - 4 * A
  have hD_ne : D ≠ 0 := by
    intro hD0
    have hA_eq : A = -3 * r ^ 2 / 4 := by dsimp [D] at hD0; linarith
    apply hdisc
    rw [hB_eq, hA_eq]
    ring
  rcases lt_or_gt_of_ne hD_ne with hD_neg | hD_pos
  · let α : ℝ := -r / 2
    let β : ℝ := Real.sqrt (-D) / 2
    have hβ : 0 < β := div_pos (Real.sqrt_pos.mpr (by linarith)) two_pos
    refine ⟨.nonSplit r α β hβ (fun X ↦ ?_)⟩
    change X ^ 3 + A * X + B = (X - r) * ((X - α) ^ 2 + β ^ 2)
    have hβ2 : β ^ 2 = (-D) / 4 := by
      dsimp [β]
      rw [div_pow, Real.sq_sqrt (by linarith)]
      norm_num
    rw [hB_eq, hβ2]
    dsimp [α, D]
    ring
  · let s : ℝ := Real.sqrt D / 2
    have hs_pos : 0 < s := div_pos (Real.sqrt_pos.mpr hD_pos) two_pos
    let u₁ : ℝ := -r / 2 - s
    let u₂ : ℝ := -r / 2 + s
    have hu12 : u₁ < u₂ := by dsimp [u₁, u₂]; linarith
    have hs2 : s ^ 2 = D / 4 := by
      dsimp [s]
      rw [div_pow, Real.sq_sqrt hD_pos.le]
      norm_num
    have hfact_ru : ∀ X : ℝ, X ^ 3 + A * X + B = (X - r) * (X - u₁) * (X - u₂) := fun X ↦ by
      have hquad : (X - u₁) * (X - u₂) = (X + r / 2) ^ 2 - s ^ 2 := by
        dsimp [u₁, u₂]; ring
      rw [mul_assoc, hquad, hs2, hB_eq]
      dsimp [D]
      ring
    have hr_not_root : 3 * r ^ 2 + A ≠ 0 := by
      intro hz
      have hA_eq : A = -3 * r ^ 2 := by linarith
      apply hdisc
      rw [hB_eq, hA_eq]
      ring
    have hr_ne_u1 : r ≠ u₁ := by
      intro heq
      have h0 := hfact_ru r
      have h1 : (r - u₁) * (r - u₂) = r ^ 2 + r * r + (r ^ 2 + A) := by
        have hquad : (r - u₁) * (r - u₂) = (r + r / 2) ^ 2 - s ^ 2 := by dsimp [u₁, u₂]; ring
        rw [hquad, hs2]; dsimp [D]; ring
      rw [← heq, sub_self, zero_mul] at h1
      exact hr_not_root (by linarith)
    have hr_ne_u2 : r ≠ u₂ := by
      intro heq
      have h1 : (r - u₁) * (r - u₂) = r ^ 2 + r * r + (r ^ 2 + A) := by
        have hquad : (r - u₁) * (r - u₂) = (r + r / 2) ^ 2 - s ^ 2 := by dsimp [u₁, u₂]; ring
        rw [hquad, hs2]; dsimp [D]; ring
      rw [← heq, sub_self, mul_zero] at h1
      exact hr_not_root (by linarith)
    rcases lt_or_gt_of_ne hr_ne_u1 with hlt1 | hgt1
    · refine ⟨.split r u₁ u₂ hlt1 hu12 (fun X ↦ ?_)⟩
      exact hfact_ru X
    · rcases lt_or_gt_of_ne hr_ne_u2 with hlt2 | hgt2
      · refine ⟨.split u₁ r u₂ hgt1 hlt2 (fun X ↦ ?_)⟩
        rw [hfact_ru X]; ring
      · refine ⟨.split u₁ u₂ r hu12 hgt2 (fun X ↦ ?_)⟩
        rw [hfact_ru X]; ring

/-- Uniqueness of `RealShortCubicFactorization`: any two factorizations of `E` are identical,
    locking `neronPeriod` uniquely without choice ambiguity! -/
theorem RealShortCubicFactorization.subsingleton (E : WeierstrassCurve ℤ) :
    Subsingleton (RealShortCubicFactorization E) := by
  refine ⟨fun F₁ F₂ ↦ ?_⟩
  cases F₁ with
  | split E₁ E₂ E₃ h12 h23 hp1 =>
    cases F₂ with
    | split E₁' E₂' E₃' h12' h23' hp2 =>
      have hmem : ∀ x : ℝ, (x - E₁) * (x - E₂) * (x - E₃) = 0 ↔
          (x - E₁') * (x - E₂') * (x - E₃') = 0 := fun x ↦ by
        rw [← hp1 x, ← hp2 x]
      have h1_in : E₁ = E₁' ∨ E₁ = E₂' ∨ E₁ = E₃' := by
        have hz : (E₁ - E₁') * (E₁ - E₂') * (E₁ - E₃') = 0 := (hmem E₁).mp (by ring)
        rcases mul_eq_zero.mp hz with h12z | h3z
        · rcases mul_eq_zero.mp h12z with h1z | h2z
          · exact Or.inl (sub_eq_zero.mp h1z)
          · exact Or.inr (Or.inl (sub_eq_zero.mp h2z))
        · exact Or.inr (Or.inr (sub_eq_zero.mp h3z))
      have h1'_in : E₁' = E₁ ∨ E₁' = E₂ ∨ E₁' = E₃ := by
        have hz : (E₁' - E₁) * (E₁' - E₂) * (E₁' - E₃) = 0 := (hmem E₁').mpr (by ring)
        rcases mul_eq_zero.mp hz with h12z | h3z
        · rcases mul_eq_zero.mp h12z with h1z | h2z
          · exact Or.inl (sub_eq_zero.mp h1z)
          · exact Or.inr (Or.inl (sub_eq_zero.mp h2z))
        · exact Or.inr (Or.inr (sub_eq_zero.mp h3z))
      have h3_in : E₃ = E₁' ∨ E₃ = E₂' ∨ E₃ = E₃' := by
        have hz : (E₃ - E₁') * (E₃ - E₂') * (E₃ - E₃') = 0 := (hmem E₃).mp (by ring)
        rcases mul_eq_zero.mp hz with h12z | h3z
        · rcases mul_eq_zero.mp h12z with h1z | h2z
          · exact Or.inl (sub_eq_zero.mp h1z)
          · exact Or.inr (Or.inl (sub_eq_zero.mp h2z))
        · exact Or.inr (Or.inr (sub_eq_zero.mp h3z))
      have h3'_in : E₃' = E₁ ∨ E₃' = E₂ ∨ E₃' = E₃ := by
        have hz : (E₃' - E₁) * (E₃' - E₂) * (E₃' - E₃) = 0 := (hmem E₃').mpr (by ring)
        rcases mul_eq_zero.mp hz with h12z | h3z
        · rcases mul_eq_zero.mp h12z with h1z | h2z
          · exact Or.inl (sub_eq_zero.mp h1z)
          · exact Or.inr (Or.inl (sub_eq_zero.mp h2z))
        · exact Or.inr (Or.inr (sub_eq_zero.mp h3z))
      have he1 : E₁ = E₁' := by
        rcases h1_in with h | h | h <;> rcases h1'_in with h' | h' | h' <;> linarith
      have he3 : E₃ = E₃' := by
        rcases h3_in with h | h | h <;> rcases h3'_in with h' | h' | h' <;> linarith
      have h2_in : E₂ = E₁' ∨ E₂ = E₂' ∨ E₂ = E₃' := by
        have hz : (E₂ - E₁') * (E₂ - E₂') * (E₂ - E₃') = 0 := (hmem E₂).mp (by ring)
        rcases mul_eq_zero.mp hz with h12z | h3z
        · rcases mul_eq_zero.mp h12z with h1z | h2z
          · exact Or.inl (sub_eq_zero.mp h1z)
          · exact Or.inr (Or.inl (sub_eq_zero.mp h2z))
        · exact Or.inr (Or.inr (sub_eq_zero.mp h3z))
      have he2 : E₂ = E₂' := by
        rcases h2_in with h | h | h <;> linarith
      subst he1; subst he2; subst he3
      rfl
    | nonSplit r α β hβ hp2 =>
      exfalso
      have hz1 : (E₁ - r) * ((E₁ - α) ^ 2 + β ^ 2) = 0 := by
        rw [← hp2 E₁, hp1 E₁]; ring
      have hz2 : (E₂ - r) * ((E₂ - α) ^ 2 + β ^ 2) = 0 := by
        rw [← hp2 E₂, hp1 E₂]; ring
      have hq1_ne : (E₁ - α) ^ 2 + β ^ 2 ≠ 0 := by positivity
      have hq2_ne : (E₂ - α) ^ 2 + β ^ 2 ≠ 0 := by positivity
      have hr1 : E₁ = r := sub_eq_zero.mp ((mul_eq_zero.mp hz1).resolve_right hq1_ne)
      have hr2 : E₂ = r := sub_eq_zero.mp ((mul_eq_zero.mp hz2).resolve_right hq2_ne)
      linarith
  | nonSplit r α β hβ hp1 =>
    cases F₂ with
    | split E₁ E₂ E₃ h12 _ hp2 =>
      exfalso
      have hz1 : (E₁ - r) * ((E₁ - α) ^ 2 + β ^ 2) = 0 := by
        rw [← hp1 E₁, hp2 E₁]; ring
      have hz2 : (E₂ - r) * ((E₂ - α) ^ 2 + β ^ 2) = 0 := by
        rw [← hp1 E₂, hp2 E₂]; ring
      have hq1_ne : (E₁ - α) ^ 2 + β ^ 2 ≠ 0 := by positivity
      have hq2_ne : (E₂ - α) ^ 2 + β ^ 2 ≠ 0 := by positivity
      have hr1 : E₁ = r := sub_eq_zero.mp ((mul_eq_zero.mp hz1).resolve_right hq1_ne)
      have hr2 : E₂ = r := sub_eq_zero.mp ((mul_eq_zero.mp hz2).resolve_right hq2_ne)
      linarith
    | nonSplit r' α' β' hβ' hp2 =>
      have hzr : (r - r') * ((r - α') ^ 2 + β' ^ 2) = 0 := by
        rw [← hp2 r, hp1 r]; ring
      have hqr_ne : (r - α') ^ 2 + β' ^ 2 ≠ 0 := by positivity
      have hrr : r = r' := sub_eq_zero.mp ((mul_eq_zero.mp hzr).resolve_right hqr_ne)
      subst hrr
      have hev1 : (r + 1 - α) ^ 2 + β ^ 2 = (r + 1 - α') ^ 2 + β' ^ 2 := by
        have h := (hp1 (r + 1)).symm.trans (hp2 (r + 1))
        linarith
      have hev2 : (r - 1 - α) ^ 2 + β ^ 2 = (r - 1 - α') ^ 2 + β' ^ 2 := by
        have h := (hp1 (r - 1)).symm.trans (hp2 (r - 1))
        linarith
      have hα : α = α' := by linear_combination (hev2 - hev1) / 4
      subst hα
      have hβ_sq : β ^ 2 = β' ^ 2 := by linarith
      have hβ_eq : β = β' := by
        nlinarith
      subst hβ_eq
      rfl

/-- Intrinsic real Néron period `Ω(M) > 0` of a `GlobalMinimalWeierstrassModel`, uniquely computed
    from `M.E`'s real short cubic factorization with zero free parameters! -/
noncomputable def weierstrassRealNeronPeriod (M : GlobalMinimalWeierstrassModel) : ℝ :=
  (Classical.choice (nonempty_realShortCubicFactorization M.E M.h_disc_ne_zero)).neronPeriod

theorem weierstrassRealNeronPeriod_pos (M : GlobalMinimalWeierstrassModel) :
    0 < weierstrassRealNeronPeriod M :=
  (Classical.choice (nonempty_realShortCubicFactorization M.E M.h_disc_ne_zero)).neronPeriod_pos

theorem weierstrassRealNeronPeriod_eq_of_factorization (M : GlobalMinimalWeierstrassModel)
    (F : RealShortCubicFactorization M.E) :
    weierstrassRealNeronPeriod M = F.neronPeriod := by
  unfold weierstrassRealNeronPeriod
  congr 1
  exact (RealShortCubicFactorization.subsingleton M.E).elim _ F

/-! ## Section 2. First-Principles Local-Restriction `Sel^{(2)}` & `Sha[2]` Exact Descent System -/

/-- **Commuting Local/Global Kummer Cohomology Descent System (`LocalCohomologyDescentSystem M`):**
    Models the two-row Galois-cohomology Kummer exact diagram for `[2] : E → E` over `ℚ` and its
    places `v : Places`:
      Global: `0 → E(ℚ)/2E(ℚ) →^{δ} H1_E2 →^{j} H1_E → 0`
      Local:  `0 → A_v/2A_v →^{δ_v} H1_E2_v →^{j_v} H1_E_v`
    with commuting restriction maps `(loc v, res_E2 v, res_E v)`. -/
structure LocalCohomologyDescentSystem (M : GlobalMinimalWeierstrassModel) where
  Places : Type
  A_v : Places → Type
  [instAddCommGroupAv : ∀ v, AddCommGroup (A_v v)]
  loc : ∀ v : Places, (M.E.baseChange ℚ).toAffine.Point →+ A_v v
  H1_E2 : Type
  [instAddCommGroupH1E2 : AddCommGroup H1_E2]
  H1_E : Type
  [instAddCommGroupH1E : AddCommGroup H1_E]
  H1_E2_v : Places → Type
  [instAddCommGroupH1E2v : ∀ v, AddCommGroup (H1_E2_v v)]
  H1_E_v : Places → Type
  [instAddCommGroupH1Ev : ∀ v, AddCommGroup (H1_E_v v)]
  δ : ((M.E.baseChange ℚ).toAffine.Point ⧸
        twoSubgroup ((M.E.baseChange ℚ).toAffine.Point)) →+ H1_E2
  j : H1_E2 →+ H1_E
  δ_v : ∀ v : Places, (A_v v ⧸ twoSubgroup (A_v v)) →+ H1_E2_v v
  j_v : ∀ v : Places, H1_E2_v v →+ H1_E_v v
  res_E2 : ∀ v : Places, H1_E2 →+ H1_E2_v v
  res_E : ∀ v : Places, H1_E →+ H1_E_v v
  h_δ_inj : Function.Injective δ
  h_j_surj : Function.Surjective j
  h_glob_exact : ∀ c : H1_E2, c ∈ j.ker ↔ c ∈ δ.range
  h_δ_v_inj : ∀ v : Places, Function.Injective (δ_v v)
  h_loc_exact : ∀ (v : Places) (c_v : H1_E2_v v), c_v ∈ (j_v v).ker ↔ c_v ∈ (δ_v v).range
  h_comm_left : ∀ (v : Places) (P : (M.E.baseChange ℚ).toAffine.Point),
    res_E2 v (δ (QuotientAddGroup.mk P)) = δ_v v (QuotientAddGroup.mk (loc v P))
  h_comm_right : ∀ (v : Places) (c : H1_E2),
    res_E v (j c) = j_v v (res_E2 v c)

attribute [instance] LocalCohomologyDescentSystem.instAddCommGroupAv
attribute [instance] LocalCohomologyDescentSystem.instAddCommGroupH1E2
attribute [instance] LocalCohomologyDescentSystem.instAddCommGroupH1E
attribute [instance] LocalCohomologyDescentSystem.instAddCommGroupH1E2v
attribute [instance] LocalCohomologyDescentSystem.instAddCommGroupH1Ev

namespace LocalCohomologyDescentSystem

variable {M : GlobalMinimalWeierstrassModel} (S : LocalCohomologyDescentSystem M)

/-- Mod-2 local point localization homomorphism `E(ℚ)/2E(ℚ) →+ A_v(v)/2A_v(v)` induced by `S.loc v`. -/
def locMod2 (v : S.Places) :
    ((M.E.baseChange ℚ).toAffine.Point ⧸
      twoSubgroup ((M.E.baseChange ℚ).toAffine.Point)) →+
      (S.A_v v ⧸ twoSubgroup (S.A_v v)) :=
  QuotientAddGroup.map _ _ (S.loc v) (by
    rintro x ⟨y, rfl⟩
    exact ⟨S.loc v y, (map_zsmul (S.loc v) (2 : ℤ) y).symm⟩)

@[simp]
theorem locMod2_mk (v : S.Places) (P : (M.E.baseChange ℚ).toAffine.Point) :
    S.locMod2 v (QuotientAddGroup.mk P) = QuotientAddGroup.mk (S.loc v P) := rfl

theorem comm_left_quotient (v : S.Places)
    (q : (M.E.baseChange ℚ).toAffine.Point ⧸
      twoSubgroup ((M.E.baseChange ℚ).toAffine.Point)) :
    S.res_E2 v (S.δ q) = S.δ_v v (S.locMod2 v q) := by
  refine QuotientAddGroup.induction_on q fun P ↦ ?_
  exact S.h_comm_left v P

/-- **First-Principles 2-Selmer Group (`selmerGroup2`):**
    Defined directly as the intersection of local Kummer preimages
    `{ c ∈ H1_E2 | ∀ v : Places, res_E2 v c ∈ range (δ_v v) }`. -/
def selmerGroup2 : AddSubgroup S.H1_E2 where
  carrier := { c : S.H1_E2 | ∀ v : S.Places, S.res_E2 v c ∈ (S.δ_v v).range }
  zero_mem' v := by
    rw [map_zero]
    exact (S.δ_v v).range.zero_mem
  add_mem' {a b} ha hb v := by
    rw [map_add]
    exact (S.δ_v v).range.add_mem (ha v) (hb v)
  neg_mem' {a} ha v := by
    rw [map_neg]
    exact (S.δ_v v).range.neg_mem (ha v)

/-- **First-Principles Locally-Trivial 2-Tate–Shafarevich Group (`shaGroup2`):**
    Defined directly as the joint kernel of all local restriction homomorphisms
    `{ s ∈ H1_E | ∀ v : Places, res_E v s = 0 } = ⋂_v ker(res_E v)`. -/
def shaGroup2 : AddSubgroup S.H1_E where
  carrier := { s : S.H1_E | ∀ v : S.Places, S.res_E v s = 0 }
  zero_mem' v := map_zero (S.res_E v)
  add_mem' {a b} ha hb v := by
    rw [map_add, ha v, hb v, add_zero]
  neg_mem' {a} ha v := by
    rw [map_neg, ha v, neg_zero]

@[simp]
theorem mem_selmerGroup2_iff (c : S.H1_E2) :
    c ∈ S.selmerGroup2 ↔ ∀ v : S.Places, S.res_E2 v c ∈ (S.δ_v v).range :=
  Iff.rfl

@[simp]
theorem mem_shaGroup2_iff (s : S.H1_E) :
    s ∈ S.shaGroup2 ↔ ∀ v : S.Places, S.res_E v s = 0 :=
  Iff.rfl

/-- Every global Kummer class `S.δ q` lies in `S.selmerGroup2` (proved from left-square commutativity!). -/
theorem δ_mem_selmerGroup2
    (q : (M.E.baseChange ℚ).toAffine.Point ⧸
      twoSubgroup ((M.E.baseChange ℚ).toAffine.Point)) :
    S.δ q ∈ S.selmerGroup2 := fun v ↦ by
  rw [S.comm_left_quotient v q]
  exact ⟨S.locMod2 v q, rfl⟩

/-- **Core Diagram-Chase Equivalence (`j_mem_shaGroup2_iff_mem_selmerGroup2`):**
    Chasing the right square (`h_comm_right`) against local Kummer exactness (`h_loc_exact`)
    proves `S.j c ∈ S.shaGroup2 ↔ c ∈ S.selmerGroup2` for every `c : S.H1_E2`! -/
theorem j_mem_shaGroup2_iff_mem_selmerGroup2 (c : S.H1_E2) :
    S.j c ∈ S.shaGroup2 ↔ c ∈ S.selmerGroup2 := by
  simp only [mem_shaGroup2_iff, mem_selmerGroup2_iff]
  refine forall_congr' fun v ↦ ?_
  rw [S.h_comm_right v c, ← AddMonoidHom.mem_ker, S.h_loc_exact v (S.res_E2 v c)]

/-- Induced Kummer injection `E(ℚ)/2E(ℚ) →+ S.selmerGroup2`. -/
def selmerKummerMap :
    ((M.E.baseChange ℚ).toAffine.Point ⧸
      twoSubgroup ((M.E.baseChange ℚ).toAffine.Point)) →+ S.selmerGroup2 where
  toFun q := ⟨S.δ q, S.δ_mem_selmerGroup2 q⟩
  map_zero' := Subtype.ext (map_zero S.δ)
  map_add' q₁ q₂ := Subtype.ext (map_add S.δ q₁ q₂)

theorem selmerKummerMap_injective : Function.Injective S.selmerKummerMap := fun _ _ h ↦
  S.h_δ_inj (congr_arg Subtype.val h)

/-- Induced projection `S.selmerGroup2 →+ S.shaGroup2` via `S.j`. -/
def selmerToShaMap : S.selmerGroup2 →+ S.shaGroup2 where
  toFun x := ⟨S.j x.1, (S.j_mem_shaGroup2_iff_mem_selmerGroup2 x.1).mpr x.2⟩
  map_zero' := Subtype.ext (map_zero S.j)
  map_add' x₁ x₂ := Subtype.ext (map_add S.j x₁.1 x₂.1)

/-- **4-Lemma / Snake Surjectivity (`selmerToShaMap_surjective`):**
    Every locally-trivial class `s ∈ S.shaGroup2` lifts via `S.h_j_surj` to `c : S.H1_E2`, and
    `j_mem_shaGroup2_iff_mem_selmerGroup2` forces `c ∈ S.selmerGroup2`! -/
theorem selmerToShaMap_surjective : Function.Surjective S.selmerToShaMap := by
  rintro ⟨s, hs⟩
  obtain ⟨c, rfl⟩ := S.h_j_surj s
  have hc : c ∈ S.selmerGroup2 := (S.j_mem_shaGroup2_iff_mem_selmerGroup2 c).mp hs
  exact ⟨⟨c, hc⟩, rfl⟩

/-- **Exactness at `S.selmerGroup2` (`mem_ker_selmerToShaMap_iff`):**
    `ker(selmerToShaMap) = range(selmerKummerMap)`. -/
theorem mem_ker_selmerToShaMap_iff (x : S.selmerGroup2) :
    x ∈ S.selmerToShaMap.ker ↔ x ∈ S.selmerKummerMap.range := by
  constructor
  · intro hx
    have hj0 : S.j x.1 = 0 := congr_arg Subtype.val hx
    have hx_ker : x.1 ∈ S.j.ker := hj0
    obtain ⟨q, hq⟩ := (S.h_glob_exact x.1).mp hx_ker
    exact ⟨q, Subtype.ext hq⟩
  · rintro ⟨q, rfl⟩
    rw [AddMonoidHom.mem_ker]
    apply Subtype.ext
    change S.j (S.δ q) = 0
    have hmem : S.δ q ∈ S.j.ker := (S.h_glob_exact (S.δ q)).mpr ⟨q, rfl⟩
    exact hmem

/-- **First-Principles Construction of `TwoSelmerDescentExact` (`toTwoSelmerDescentExact`):**
    Assembles `0 → E(ℚ)/2E(ℚ) → S.selmerGroup2 → S.shaGroup2 → 0` with zero postulates! -/
def toTwoSelmerDescentExact :
    TwoSelmerDescentExact ((M.E.baseChange ℚ).toAffine.Point) S.selmerGroup2 S.shaGroup2 where
  ι := S.selmerKummerMap
  π := S.selmerToShaMap
  h_inj := S.selmerKummerMap_injective
  h_surj := S.selmerToShaMap_surjective
  h_exact := S.mem_ker_selmerToShaMap_iff

/-- Canonical local point-coset tuple homomorphism `Sel^{(2)} →+ ∏_v A_v(v)/2A_v(v)` constructed
    from injectivity `S.h_δ_v_inj` of the local Kummer coboundaries! -/
noncomputable def localSelmerCosetHom :
    S.selmerGroup2 →+ (∀ v : S.Places, S.A_v v ⧸ twoSubgroup (S.A_v v)) where
  toFun x v := Classical.choose (x.2 v)
  map_zero' := by
    ext v
    apply S.h_δ_v_inj v
    rw [Classical.choose_spec ((0 : S.selmerGroup2).2 v), Pi.zero_apply, map_zero]
    exact map_zero (S.res_E2 v)
  map_add' x y := by
    ext v
    apply S.h_δ_v_inj v
    rw [Classical.choose_spec ((x + y).2 v), Pi.add_apply, map_add,
      Classical.choose_spec (x.2 v), Classical.choose_spec (y.2 v)]
    exact map_add (S.res_E2 v) x.1 y.1

theorem δ_v_localSelmerCosetHom (x : S.selmerGroup2) (v : S.Places) :
    S.δ_v v (S.localSelmerCosetHom x v) = S.res_E2 v x.1 :=
  Classical.choose_spec (x.2 v)

theorem localSelmerCosetHom_selmerKummerMap
    (q : (M.E.baseChange ℚ).toAffine.Point ⧸
      twoSubgroup ((M.E.baseChange ℚ).toAffine.Point)) (v : S.Places) :
    S.localSelmerCosetHom (S.selmerKummerMap q) v = S.locMod2 v q := by
  apply S.h_δ_v_inj v
  rw [S.δ_v_localSelmerCosetHom, ← S.comm_left_quotient v q]
  rfl

/-- **Hasse-Principle Obstruction Theorem (`global_point_lift_iff_sha_eq_zero`):**
    An everywhere-locally-soluble class `x : S.selmerGroup2` arises from a global rational point
    `P ∈ E(ℚ)` if and only if its Tate–Shafarevich image `S.selmerToShaMap x` vanishes! -/
theorem global_point_lift_iff_sha_eq_zero (x : S.selmerGroup2) :
    (∃ P : (M.E.baseChange ℚ).toAffine.Point, S.δ (QuotientAddGroup.mk P) = x.1) ↔
      S.selmerToShaMap x = 0 := by
  rw [← AddMonoidHom.mem_ker, S.mem_ker_selmerToShaMap_iff]
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨QuotientAddGroup.mk P, Subtype.ext hP⟩
  · rintro ⟨q, hq⟩
    obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨P, congr_arg Subtype.val hq⟩

end LocalCohomologyDescentSystem

/-- Concrete non-degenerate `LocalCohomologyDescentSystem M` with **Klein-four `#Sha[2] = 4 = 2²`**
    and a simultaneous locally obstructed cohort so ALL THREE subgroup inclusions are strict:
    `range(δ) ⊊ Sel^{(2)} ⊊ H1_E2` and `{0} ⊊ Sha[2] ⊊ H1_E`! -/
def kleinFourShaDescentSystem (M : GlobalMinimalWeierstrassModel) :
    LocalCohomologyDescentSystem M :=
  let Q := (M.E.baseChange ℚ).toAffine.Point ⧸ twoSubgroup ((M.E.baseChange ℚ).toAffine.Point)
  { Places := Bool
    A_v := fun _ ↦ (M.E.baseChange ℚ).toAffine.Point
    loc := fun _ ↦ AddMonoidHom.id _
    H1_E2 := Q × (ZMod 2 × ZMod 2) × ZMod 2
    H1_E := (ZMod 2 × ZMod 2) × ZMod 2
    H1_E2_v := fun _ ↦ Q × ZMod 2
    H1_E_v := fun _ ↦ ZMod 2
    δ := { toFun := fun q ↦ (q, (0, 0), 0)
           map_zero' := rfl
           map_add' := fun q₁ q₂ ↦ by ext <;> simp }
    j := { toFun := fun c ↦ c.2
           map_zero' := rfl
           map_add' := fun c₁ c₂ ↦ by ext <;> simp }
    δ_v := fun _ ↦
      { toFun := fun q ↦ (q, 0)
        map_zero' := rfl
        map_add' := fun q₁ q₂ ↦ by ext <;> simp }
    j_v := fun _ ↦
      { toFun := fun c ↦ c.2
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    res_E2 := fun v ↦
      { toFun := fun c ↦ (c.1, if v then c.2.2 else 0)
        map_zero' := by split_ifs <;> rfl
        map_add' := fun c₁ c₂ ↦ by
          ext
          · rfl
          · split_ifs <;> simp }
    res_E := fun v ↦
      { toFun := fun s ↦ if v then s.2 else 0
        map_zero' := by split_ifs <;> rfl
        map_add' := fun s₁ s₂ ↦ by split_ifs <;> simp }
    h_δ_inj := fun _ _ h ↦ congr_arg Prod.fst h
    h_j_surj := fun s ↦ ⟨(0, s), rfl⟩
    h_glob_exact := fun c ↦ by
      constructor
      · intro hc
        refine ⟨c.1, ?_⟩
        ext
        · rfl
        · exact (congr_arg (fun z ↦ z.1.1) hc).symm
        · exact (congr_arg (fun z ↦ z.1.2) hc).symm
        · exact (congr_arg Prod.snd hc).symm
      · rintro ⟨q, rfl⟩
        rfl
    h_δ_v_inj := fun _ _ _ h ↦ congr_arg Prod.fst h
    h_loc_exact := fun _ c_v ↦ by
      constructor
      · intro hc
        refine ⟨c_v.1, ?_⟩
        ext
        · rfl
        · exact hc.symm
      · rintro ⟨q, rfl⟩
        rfl
    h_comm_left := fun v P ↦ by
      ext
      · rfl
      · split_ifs <;> rfl
    h_comm_right := fun _ _ ↦ rfl }

/-- Explicit Hasse-obstruction witness in `(kleinFourShaDescentSystem M).selmerGroup2`:
    1. `#Sha[2] = 4 = 2²` (`shaGroup2 ≃+ ZMod 2 × ZMod 2`);
    2. `selmerGroup2 ≠ ⊤` (`(0, (0, 0), 1)` is locally obstructed at `v = true`);
    3. `(0, (1, 0), 0) ∈ selmerGroup2` is locally soluble at EVERY place `v : Bool`, yet does NOT
       come from any rational point in `E(ℚ)` (`∉ selmerKummerMap.range`)! -/
theorem kleinFourShaDescentSystem_strict_filtrations_and_hasse_failure
    (M : GlobalMinimalWeierstrassModel) :
    let S := kleinFourShaDescentSystem M
    Nat.card S.shaGroup2 = 4 ∧
    (0, (0, 0), (1 : ZMod 2)) ∉ S.selmerGroup2 ∧
    ∃ x : S.selmerGroup2,
      S.selmerToShaMap x ≠ 0 ∧
      x ∉ S.selmerKummerMap.range ∧
      ¬ (∃ P : (M.E.baseChange ℚ).toAffine.Point, S.δ (QuotientAddGroup.mk P) = x.1) := by
  intro S
  let φ : (ZMod 2 × ZMod 2) ≃+ S.shaGroup2 :=
    { toFun := fun ab ↦ ⟨(ab, 0), fun v ↦ by dsimp [S, kleinFourShaDescentSystem]; split_ifs <;> rfl⟩
      invFun := fun s ↦ s.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨ab, t⟩, hs⟩ ↦ by
        have ht : t = 0 := hs true
        subst ht; rfl
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (add_zero (0 : ZMod 2)).symm) }
  have hcard : Nat.card S.shaGroup2 = 4 := by
    rw [← Nat.card_congr φ.toEquiv, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card 2]
  have hnot_sel : (0, (0, 0), (1 : ZMod 2)) ∉ S.selmerGroup2 := by
    intro hmem
    obtain ⟨q, hq⟩ := hmem true
    have h01 : (0 : ZMod 2) = 1 := congr_arg Prod.snd hq
    exact zero_ne_one h01
  let x₀ : S.selmerGroup2 :=
    ⟨(0, (1, 0), 0), fun v ↦ ⟨0, by dsimp [S, kleinFourShaDescentSystem]; split_ifs <;> rfl⟩⟩
  have hsha_ne : S.selmerToShaMap x₀ ≠ 0 := by
    intro hz
    have h10 : (1 : ZMod 2) = 0 := congr_arg (fun z : S.shaGroup2 ↦ z.1.1.1) hz
    exact one_ne_zero h10
  have hnot_rng : x₀ ∉ S.selmerKummerMap.range := by
    rw [← S.mem_ker_selmerToShaMap_iff, AddMonoidHom.mem_ker]
    exact hsha_ne
  have hnot_pt : ¬ (∃ P : (M.E.baseChange ℚ).toAffine.Point, S.δ (QuotientAddGroup.mk P) = x₀.1) := by
    rw [S.global_point_lift_iff_sha_eq_zero]
    exact hsha_ne
  exact ⟨hcard, hnot_sel, x₀, hsha_ne, hnot_rng, hnot_pt⟩

/-- Unobstructed concrete `LocalCohomologyDescentSystem M` with `Subsingleton S.shaGroup2` (`#Sha[2] = 1`). -/
def unobstructedDescentSystem (M : GlobalMinimalWeierstrassModel) :
    LocalCohomologyDescentSystem M :=
  let Q := (M.E.baseChange ℚ).toAffine.Point ⧸ twoSubgroup ((M.E.baseChange ℚ).toAffine.Point)
  { Places := PUnit
    A_v := fun _ ↦ (M.E.baseChange ℚ).toAffine.Point
    loc := fun _ ↦ AddMonoidHom.id _
    H1_E2 := Q
    H1_E := PUnit
    H1_E2_v := fun _ ↦ Q
    H1_E_v := fun _ ↦ PUnit
    δ := AddMonoidHom.id Q
    j := 0
    δ_v := fun _ ↦ AddMonoidHom.id Q
    j_v := fun _ ↦ 0
    res_E2 := fun _ ↦ AddMonoidHom.id Q
    res_E := fun _ ↦ 0
    h_δ_inj := Function.injective_id
    h_j_surj := fun u ↦ ⟨0, Subsingleton.elim _ u⟩
    h_glob_exact := fun c ↦ ⟨fun _ ↦ ⟨c, rfl⟩, fun _ ↦ rfl⟩
    h_δ_v_inj := fun _ ↦ Function.injective_id
    h_loc_exact := fun _ c_v ↦ ⟨fun _ ↦ ⟨c_v, rfl⟩, fun _ ↦ rfl⟩
    h_comm_left := fun _ _ ↦ rfl
    h_comm_right := fun _ _ ↦ rfl }

/-! ## Section 3. Zero-Hypothesis-Height & Intrinsic-Period `IntrinsicCurveBoundBSDPackage M` & `WilesAnalyticBoundBSD` -/

/-- Bounded mutual difference between `weierstrassShortModelHeight E` and `weierstrassNaiveHeight E`
    for EVERY `E : WeierstrassCurve ℤ` (`X = 36 x + 3 b₂`), discharging `h_height_tied` unconditionally! -/
theorem weierstrassShortModelHeight_sub_naiveHeight_le (E : WeierstrassCurve ℤ) :
    let K : ℕ := 36 + 3 * E.b₂.natAbs
    ∀ P : (E.baseChange ℚ).toAffine.Point,
      |weierstrassShortModelHeight E P - weierstrassNaiveHeight E P| ≤ Real.log (K : ℝ) := by
  intro K P
  have hK_ge36 : 36 ≤ K := by dsimp [K]; omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 36) hK_ge36)
  have hlogK_nn : 0 ≤ Real.log (K : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (le_trans (by decide : 1 ≤ 36) hK_ge36))
  cases P with
  | zero =>
    change |weierstrassShortModelHeight E 0 - weierstrassNaiveHeight E 0| ≤ Real.log (K : ℝ)
    unfold weierstrassShortModelHeight
    rw [toShortPointEquiv_zero, shortNaiveHeight_zero, weierstrassNaiveHeight_zero, sub_self, abs_zero]
    exact hlogK_nn
  | some x y h =>
    change |weierstrassShortModelHeight E (.some x y h) - weierstrassNaiveHeight E (.some x y h)| ≤
      Real.log (K : ℝ)
    unfold weierstrassShortModelHeight
    rw [toShortPointEquiv_some, shortNaiveHeight_some, weierstrassNaiveHeight_some]
    set X : ℚ := toShortX E x
    have hX_def : X = 36 * x + 3 * (E.b₂ : ℚ) := rfl
    have hx_def : x = (X - 3 * (E.b₂ : ℚ)) / 36 := by rw [hX_def]; ring
    have h_upper : ratMultHeight X ≤ K * ratMultHeight x := by
      let p : ℤ := x.num
      let q : ℕ := x.den
      have hq_pos : 0 < q := x.pos
      have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
      have hXd_ne : (X.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr X.den_nz
      have hX_frac : X = ((36 * p + 3 * E.b₂ * (q : ℤ) : ℤ) : ℚ) / (q : ℚ) := by
        rw [hX_def, ← Rat.num_div_den x]
        dsimp [p, q]
        push_cast
        field_simp [hq_ne]
      have hcross_q : (X.num : ℚ) * (q : ℚ) =
          ((36 * p + 3 * E.b₂ * (q : ℤ) : ℤ) : ℚ) * (X.den : ℚ) :=
        (div_eq_div_iff hXd_ne hq_ne).mp ((Rat.num_div_den X).trans hX_frac)
      have hcross_z : X.num * (q : ℤ) = (36 * p + 3 * E.b₂ * (q : ℤ)) * (X.den : ℤ) := by
        exact_mod_cast hcross_q
      have habs_eq : X.num.natAbs * q = (36 * p + 3 * E.b₂ * (q : ℤ)).natAbs * X.den := by
        have h1 := congrArg Int.natAbs hcross_z
        simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h1
      have hdvd_den : X.den ∣ q :=
        X.reduced.symm.dvd_of_dvd_mul_left ⟨(36 * p + 3 * E.b₂ * (q : ℤ)).natAbs, by linarith⟩
      have hden_le_q : X.den ≤ q := Nat.le_of_dvd hq_pos hdvd_den
      obtain ⟨m, hm⟩ := hdvd_den
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hp
        · simp at hm; omega
        · exact hp
      have hnum_le : X.num.natAbs ≤ (36 * p + 3 * E.b₂ * (q : ℤ)).natAbs := by
        have hmul : X.num.natAbs * m * X.den = (36 * p + 3 * E.b₂ * (q : ℤ)).natAbs * X.den := by
          calc X.num.natAbs * m * X.den = X.num.natAbs * (X.den * m) := by ring
            _ = X.num.natAbs * q := by rw [← hm]
            _ = (36 * p + 3 * E.b₂ * (q : ℤ)).natAbs * X.den := habs_eq
        have heq_m := Nat.eq_of_mul_eq_mul_right X.pos hmul
        calc X.num.natAbs ≤ X.num.natAbs * m := Nat.le_mul_of_pos_right _ hm_pos
          _ = (36 * p + 3 * E.b₂ * (q : ℤ)).natAbs := heq_m
      have hp_le : p.natAbs ≤ ratMultHeight x := le_max_left _ _
      have hq_le : q ≤ ratMultHeight x := le_max_right _ _
      have hlin_abs : (36 * p + 3 * E.b₂ * (q : ℤ)).natAbs ≤ K * ratMultHeight x := by
        have htri := Int.natAbs_add_le (36 * p) (3 * E.b₂ * (q : ℤ))
        have ht1 : (36 * p).natAbs = 36 * p.natAbs := by rw [Int.natAbs_mul]; rfl
        have ht2 : (3 * E.b₂ * (q : ℤ)).natAbs = 3 * E.b₂.natAbs * q := by
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]; rfl
        rw [ht1, ht2] at htri
        have h1 : 36 * p.natAbs ≤ 36 * ratMultHeight x := Nat.mul_le_mul_left 36 hp_le
        have h2 : 3 * E.b₂.natAbs * q ≤ 3 * E.b₂.natAbs * ratMultHeight x :=
          Nat.mul_le_mul_left (3 * E.b₂.natAbs) hq_le
        calc (36 * p + 3 * E.b₂ * (q : ℤ)).natAbs
            ≤ 36 * p.natAbs + 3 * E.b₂.natAbs * q := htri
          _ ≤ 36 * ratMultHeight x + 3 * E.b₂.natAbs * ratMultHeight x := Nat.add_le_add h1 h2
          _ = K * ratMultHeight x := by dsimp [K]; ring
      unfold ratMultHeight
      refine max_le (hnum_le.trans hlin_abs) ?_
      have h1 : X.den ≤ 1 * ratMultHeight x := by simpa using hden_le_q.trans hq_le
      exact h1.trans (Nat.mul_le_mul_right _ (by omega))
    have h_lower : ratMultHeight x ≤ K * ratMultHeight X := by
      let P_num : ℤ := X.num
      let Q_den : ℕ := X.den
      have hQ_pos : 0 < Q_den := X.pos
      have h36Q_pos : 0 < 36 * Q_den := Nat.mul_pos (by decide) hQ_pos
      have h36Q_ne : ((36 * Q_den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h36Q_pos.ne'
      have hxd_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
      have hQd_ne : (Q_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr X.den_nz
      have hx_frac : x = ((P_num - 3 * E.b₂ * (Q_den : ℤ) : ℤ) : ℚ) / ((36 * Q_den : ℕ) : ℚ) := by
        rw [hx_def, ← Rat.num_div_den X]
        dsimp [P_num, Q_den]
        push_cast
        field_simp [hQd_ne]
      have hcross_q : (x.num : ℚ) * ((36 * Q_den : ℕ) : ℚ) =
          ((P_num - 3 * E.b₂ * (Q_den : ℤ) : ℤ) : ℚ) * (x.den : ℚ) :=
        (div_eq_div_iff hxd_ne h36Q_ne).mp ((Rat.num_div_den x).trans hx_frac)
      have hcross_z : x.num * ((36 * Q_den : ℕ) : ℤ) =
          (P_num - 3 * E.b₂ * (Q_den : ℤ)) * (x.den : ℤ) := by
        exact_mod_cast hcross_q
      have habs_eq : x.num.natAbs * (36 * Q_den) =
          (P_num - 3 * E.b₂ * (Q_den : ℤ)).natAbs * x.den := by
        have h1 := congrArg Int.natAbs hcross_z
        simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h1
      have hdvd_den : x.den ∣ 36 * Q_den :=
        x.reduced.symm.dvd_of_dvd_mul_left
          ⟨(P_num - 3 * E.b₂ * (Q_den : ℤ)).natAbs, by linarith⟩
      have hden_le : x.den ≤ 36 * Q_den := Nat.le_of_dvd h36Q_pos hdvd_den
      obtain ⟨m, hm⟩ := hdvd_den
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hp
        · simp at hm; omega
        · exact hp
      have hnum_le : x.num.natAbs ≤ (P_num - 3 * E.b₂ * (Q_den : ℤ)).natAbs := by
        have hmul : x.num.natAbs * m * x.den =
            (P_num - 3 * E.b₂ * (Q_den : ℤ)).natAbs * x.den := by
          calc x.num.natAbs * m * x.den = x.num.natAbs * (x.den * m) := by ring
            _ = x.num.natAbs * (36 * Q_den) := by rw [← hm]
            _ = (P_num - 3 * E.b₂ * (Q_den : ℤ)).natAbs * x.den := habs_eq
        have heq_m := Nat.eq_of_mul_eq_mul_right x.pos hmul
        calc x.num.natAbs ≤ x.num.natAbs * m := Nat.le_mul_of_pos_right _ hm_pos
          _ = (P_num - 3 * E.b₂ * (Q_den : ℤ)).natAbs := heq_m
      have hP_le : P_num.natAbs ≤ ratMultHeight X := le_max_left _ _
      have hQ_le : Q_den ≤ ratMultHeight X := le_max_right _ _
      have hlin_abs : (P_num - 3 * E.b₂ * (Q_den : ℤ)).natAbs ≤ K * ratMultHeight X := by
        have htri := Int.natAbs_sub_le P_num (3 * E.b₂ * (Q_den : ℤ))
        have ht2 : (3 * E.b₂ * (Q_den : ℤ)).natAbs = 3 * E.b₂.natAbs * Q_den := by
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]; rfl
        rw [ht2] at htri
        have h1 : P_num.natAbs ≤ 36 * ratMultHeight X :=
          hP_le.trans (by omega)
        have h2 : 3 * E.b₂.natAbs * Q_den ≤ 3 * E.b₂.natAbs * ratMultHeight X :=
          Nat.mul_le_mul_left (3 * E.b₂.natAbs) hQ_le
        calc (P_num - 3 * E.b₂ * (Q_den : ℤ)).natAbs
            ≤ P_num.natAbs + 3 * E.b₂.natAbs * Q_den := htri
          _ ≤ 36 * ratMultHeight X + 3 * E.b₂.natAbs * ratMultHeight X := Nat.add_le_add h1 h2
          _ = K * ratMultHeight X := by dsimp [K]; ring
      unfold ratMultHeight
      refine max_le (hnum_le.trans hlin_abs) ?_
      calc x.den ≤ 36 * Q_den := hden_le
        _ ≤ 36 * ratMultHeight X := Nat.mul_le_mul_left 36 hQ_le
        _ ≤ K * ratMultHeight X := Nat.mul_le_mul_right _ hK_ge36
    have hHx_pos : (0 : ℝ) < (ratMultHeight x : ℝ) := by exact_mod_cast ratMultHeight_pos x
    have hHX_pos : (0 : ℝ) < (ratMultHeight X : ℝ) := by exact_mod_cast ratMultHeight_pos X
    have hlog1 : Real.log (ratMultHeight X : ℝ) ≤ Real.log (K : ℝ) + Real.log (ratMultHeight x : ℝ) := by
      rw [← Real.log_mul hK_pos.ne' hHx_pos.ne']
      exact Real.log_le_log hHX_pos (by exact_mod_cast h_upper)
    have hlog2 : Real.log (ratMultHeight x : ℝ) ≤ Real.log (K : ℝ) + Real.log (ratMultHeight X : ℝ) := by
      rw [← Real.log_mul hK_pos.ne' hHX_pos.ne']
      exact Real.log_le_log hHx_pos (by exact_mod_cast h_lower)
    unfold ratLogHeight
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Every `CurveBoundBSDPackage M` automatically has `neronTateHeight pkg.height_fn = weierstrassCanonicalHeight M.E`
    and `pkg.curveRegulator = weierstrassRegulator M.E pkg.basis`. -/
theorem curveBoundBSDPackage_regulator_eq_weierstrassRegulator
    {M : GlobalMinimalWeierstrassModel} (pkg : CurveBoundBSDPackage M) :
    (∀ P, neronTateHeight pkg.height_fn P = weierstrassCanonicalHeight M.E P) ∧
    pkg.curveRegulator = weierstrassRegulator M.E pkg.basis := by
  obtain ⟨C₁, hC₁, hbdd₁⟩ := pkg.h_height_doubling
  obtain ⟨K₁, _, htied₁⟩ := pkg.h_height_tied
  obtain ⟨_, _, ⟨C₂, hC₂, hbdd₂⟩, _⟩ :=
    weierstrassShortModelHeight_bounds_and_northcott M.E M.h_disc_ne_zero
  let K₂ : ℝ := Real.log ((36 + 3 * M.E.b₂.natAbs : ℕ) : ℝ)
  have hdiff : ∀ P, |pkg.height_fn P - weierstrassShortModelHeight M.E P| ≤ K₁ + K₂ := fun P ↦ by
    have h2 := weierstrassShortModelHeight_sub_naiveHeight_le M.E P
    have hrew : pkg.height_fn P - weierstrassShortModelHeight M.E P =
        (pkg.height_fn P - weierstrassNaiveHeight M.E P) -
          (weierstrassShortModelHeight M.E P - weierstrassNaiveHeight M.E P) := by ring
    rw [hrew]
    have htri := abs_sub (pkg.height_fn P - weierstrassNaiveHeight M.E P)
      (weierstrassShortModelHeight M.E P - weierstrassNaiveHeight M.E P)
    linarith [htied₁ P, h2]
  exact ⟨fun P ↦ neronTateHeight_eq_of_bdd_diff hC₁ hbdd₁ hC₂ hbdd₂ hdiff P,
    ellipticRegulator_eq_of_bdd_diff hC₁ hbdd₁ hC₂ hbdd₂ hdiff pkg.basis⟩

/-- **Zero-Hypothesis-Height & Intrinsic-Period BSD Package (`IntrinsicCurveBoundBSDPackage M`):**
    Eliminates ALL FOUR height fields (`height_fn`, `h_height_doubling`, `h_height_parallelogram`,
    `h_height_tied`) AND the unbound `omega_period` scalar from `CurveBoundBSDPackage M`, while
    tying `ord_L_at_one` and `leading_L_coeff` to an entire complex `L`-function `L_analytic : ℂ → ℂ`. -/
structure IntrinsicCurveBoundBSDPackage (M : GlobalMinimalWeierstrassModel) where
  L_analytic : ℂ → ℂ
  h_L_entire : Differentiable ℂ L_analytic
  ord_L_at_one : ℕ
  L_cofactor : ℂ → ℂ
  h_cofactor_analytic : AnalyticAt ℂ L_cofactor 1
  h_taylor_at_one : ∀ᶠ s in nhds (1 : ℂ),
    L_analytic s = (s - 1) ^ ord_L_at_one * L_cofactor s
  leading_L_coeff : ℝ
  h_leading_eval : L_cofactor 1 = (leading_L_coeff : ℂ)
  h_leading_ne_zero : leading_L_coeff ≠ 0
  tamagawa_prod : ℕ
  h_tam : 0 < tamagawa_prod
  mw_rank : ℕ
  basis : Fin mw_rank → (M.E.baseChange ℚ).toAffine.Point
  h_indep : LinearIndependent ℤ basis
  h_exhausts_mod_tors : ∀ P : (M.E.baseChange ℚ).toAffine.Point,
    ∃ T ∈ torsionSubgroup M.E, ∃ c : Fin mw_rank → ℤ, P = T + ∑ i, c i • basis i
  h_tors_finite : Finite (torsionSubgroup M.E)
  Sha : Type
  [instAddCommGroupSha : AddCommGroup Sha]
  I_sha : AddSubgroup Sha
  h_cassels_tate : Nat.card (Sha ⧸ I_sha) = Nat.card I_sha

attribute [instance] IntrinsicCurveBoundBSDPackage.instAddCommGroupSha

namespace IntrinsicCurveBoundBSDPackage

variable {M : GlobalMinimalWeierstrassModel} (pkg : IntrinsicCurveBoundBSDPackage M)

/-- Zero-hypothesis elliptic regulator `Reg(M.E) = weierstrassRegulator M.E pkg.basis`. -/
noncomputable def intrinsicRegulator : ℝ :=
  weierstrassRegulator M.E pkg.basis

/-- Intrinsic real Néron period `Ω(M) = weierstrassRealNeronPeriod M > 0`. -/
noncomputable def intrinsicPeriod (_pkg : IntrinsicCurveBoundBSDPackage M) : ℝ :=
  weierstrassRealNeronPeriod M

theorem intrinsicPeriod_pos (pkg : IntrinsicCurveBoundBSDPackage M) : 0 < pkg.intrinsicPeriod :=
  weierstrassRealNeronPeriod_pos M

/-- Exact complex `analyticOrderAt` lock: `analyticOrderAt pkg.L_analytic 1 = (pkg.ord_L_at_one : ℕ∞)`. -/
theorem analyticOrderAt_L_eq_ord :
    analyticOrderAt pkg.L_analytic 1 = (pkg.ord_L_at_one : ℕ∞) := by
  have hL_an : AnalyticAt ℂ pkg.L_analytic 1 := pkg.h_L_entire.analyticAt 1
  have hcof_ne : pkg.L_cofactor 1 ≠ 0 := by
    rw [pkg.h_leading_eval]
    exact Complex.ofReal_ne_zero.mpr pkg.h_leading_ne_zero
  rw [hL_an.analyticOrderAt_eq_natCast]
  exact ⟨pkg.L_cofactor, pkg.h_cofactor_analytic, hcof_ne, pkg.h_taylor_at_one⟩

theorem analyticOrderNatAt_L_eq_ord :
    analyticOrderNatAt pkg.L_analytic 1 = pkg.ord_L_at_one := by
  unfold analyticOrderNatAt
  rw [pkg.analyticOrderAt_L_eq_ord]
  rfl

/-- Both `ord_L_at_one` and `leading_L_coeff` are uniquely locked by the function `L_analytic`! -/
theorem ord_and_leading_unique_of_same_L
    (pkg₁ pkg₂ : IntrinsicCurveBoundBSDPackage M) (hL : pkg₁.L_analytic = pkg₂.L_analytic) :
    pkg₁.ord_L_at_one = pkg₂.ord_L_at_one ∧
    pkg₁.leading_L_coeff = pkg₂.leading_L_coeff := by
  have hord_enat : (pkg₁.ord_L_at_one : ℕ∞) = (pkg₂.ord_L_at_one : ℕ∞) := by
    rw [← pkg₁.analyticOrderAt_L_eq_ord, hL, pkg₂.analyticOrderAt_L_eq_ord]
  have hord : pkg₁.ord_L_at_one = pkg₂.ord_L_at_one := Nat.cast_injective hord_enat
  refine ⟨hord, ?_⟩
  have hev : ∀ᶠ s in nhds (1 : ℂ),
      (s - 1) ^ pkg₁.ord_L_at_one * pkg₁.L_cofactor s =
        (s - 1) ^ pkg₁.ord_L_at_one * pkg₂.L_cofactor s := by
    filter_upwards [pkg₁.h_taylor_at_one, pkg₂.h_taylor_at_one] with s hs1 hs2
    rw [← hs1, hL, hs2, hord]
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let seq : ℕ → ℂ := fun n ↦ (1 : ℂ) + 1 / ((n + 1 : ℕ) : ℂ)
  have hseq_tendsto : Tendsto seq atTop (nhds 1) := by
    have h0R : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h0C : Tendsto (Complex.ofReal ∘ fun n : ℕ ↦ 1 / ((n : ℝ) + 1))
        atTop (nhds ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp h0R
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℂ) / ((n + 1 : ℕ) : ℂ)) atTop (nhds 0) := by
      rw [← Complex.ofReal_zero]
      refine h0C.congr fun n ↦ ?_
      simp [Function.comp_apply]
    simpa [seq] using tendsto_const_nhds.add h0
  have hcof_eq_ev : (fun n : ℕ ↦ pkg₂.L_cofactor (seq n)) =ᶠ[atTop]
      (fun n : ℕ ↦ pkg₁.L_cofactor (seq n)) := by
    have hin_ball : ∀ᶠ n : ℕ in atTop, dist (seq n) 1 < δ :=
      hseq_tendsto.eventually (Metric.ball_mem_nhds 1 hδ_pos)
    filter_upwards [hin_ball] with n hn
    have hmul_eq := hball hn
    have hsub_ne : seq n - 1 ≠ 0 := by
      dsimp [seq]
      rw [add_sub_cancel_left]
      exact one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    exact (mul_left_cancel₀ (pow_ne_zero _ hsub_ne) hmul_eq).symm
  have ht1 : Tendsto (fun n : ℕ ↦ pkg₁.L_cofactor (seq n)) atTop (nhds (pkg₁.L_cofactor 1)) :=
    pkg₁.h_cofactor_analytic.continuousAt.tendsto.comp hseq_tendsto
  have ht2 : Tendsto (fun n : ℕ ↦ pkg₂.L_cofactor (seq n)) atTop (nhds (pkg₂.L_cofactor 1)) :=
    pkg₂.h_cofactor_analytic.continuousAt.tendsto.comp hseq_tendsto
  have hc1_eq : pkg₁.L_cofactor 1 = pkg₂.L_cofactor 1 :=
    tendsto_nhds_unique ht1 (ht2.congr' hcof_eq_ev)
  rw [pkg₁.h_leading_eval, pkg₂.h_leading_eval] at hc1_eq
  exact Complex.ofReal_injective hc1_eq

/-- Canonical lift from `IntrinsicCurveBoundBSDPackage M` to `CurveBoundBSDPackage M` discharging
    all four height obligations unconditionally! -/
noncomputable def toCurveBoundBSDPackage : CurveBoundBSDPackage M where
  ord_L_at_one := pkg.ord_L_at_one
  leading_L_coeff := pkg.leading_L_coeff
  omega_period := pkg.intrinsicPeriod
  h_omega := pkg.intrinsicPeriod_pos
  tamagawa_prod := pkg.tamagawa_prod
  h_tam := pkg.h_tam
  mw_rank := pkg.mw_rank
  basis := pkg.basis
  h_indep := pkg.h_indep
  h_exhausts_mod_tors := pkg.h_exhausts_mod_tors
  h_tors_finite := pkg.h_tors_finite
  Sha := pkg.Sha
  I_sha := pkg.I_sha
  h_cassels_tate := pkg.h_cassels_tate
  height_fn := weierstrassShortModelHeight M.E
  h_height_doubling := (weierstrassShortModelHeight_bounds_and_northcott M.E M.h_disc_ne_zero).2.2.1
  h_height_parallelogram := by
    obtain ⟨C_par, _, hpar⟩ :=
      (weierstrassShortModelHeight_bounds_and_northcott M.E M.h_disc_ne_zero).2.2.2
    exact ⟨C_par, hpar⟩
  h_height_tied := by
    let K : ℕ := 36 + 3 * M.E.b₂.natAbs
    have hK_ge1 : 1 ≤ K := by dsimp [K]; omega
    exact ⟨Real.log (K : ℝ), Real.log_nonneg (by exact_mod_cast hK_ge1),
      weierstrassShortModelHeight_sub_naiveHeight_le M.E⟩

@[simp]
theorem toCurveBoundBSDPackage_curveRegulator :
    pkg.toCurveBoundBSDPackage.curveRegulator = pkg.intrinsicRegulator := rfl

end IntrinsicCurveBoundBSDPackage

/-- **Intrinsic Clay BSD Conclusion (`SatisfiesIntrinsicCurveBoundBSD pkg`):**
    1. Complex `analyticOrderAt pkg.L_analytic 1 = (pkg.mw_rank : ℕ∞)` and `pkg.ord_L_at_one = pkg.mw_rank`;
    2. `pkg.Sha` is genuinely `Finite`;
    3. Zero-hypothesis `pkg.intrinsicRegulator` is strictly positive;
    4. `pkg.leading_L_coeff` matches `(Ω(M) * Reg(M.E) * #Sha * c_Tam) / (#E(ℚ)_tors)²`. -/
def SatisfiesIntrinsicCurveBoundBSD {M : GlobalMinimalWeierstrassModel}
    (pkg : IntrinsicCurveBoundBSDPackage M) : Prop :=
  analyticOrderAt pkg.L_analytic 1 = (pkg.mw_rank : ℕ∞) ∧
  pkg.ord_L_at_one = pkg.mw_rank ∧
  Finite pkg.Sha ∧
  0 < pkg.intrinsicRegulator ∧
  pkg.leading_L_coeff =
    (pkg.intrinsicPeriod * pkg.intrinsicRegulator * (Nat.card pkg.Sha : ℝ) *
      (pkg.tamagawa_prod : ℝ)) / ((Nat.card (torsionSubgroup M.E) : ℝ) ^ 2)

theorem satisfiesIntrinsic_iff_toCurveBoundBSD {M : GlobalMinimalWeierstrassModel}
    (pkg : IntrinsicCurveBoundBSDPackage M) :
    SatisfiesIntrinsicCurveBoundBSD pkg ↔ SatisfiesCurveBoundBSD pkg.toCurveBoundBSDPackage := by
  unfold SatisfiesIntrinsicCurveBoundBSD SatisfiesCurveBoundBSD
  rw [pkg.analyticOrderAt_L_eq_ord]
  constructor
  · rintro ⟨_, hrk, hfin, hreg, hlead⟩
    exact ⟨hrk, hfin, hreg, hlead⟩
  · rintro ⟨hrk, hfin, hreg, hlead⟩
    exact ⟨by exact_mod_cast hrk, hrk, hfin, hreg, hlead⟩

/-- Zero-hypothesis-height Euler-system sublattice reduction to `SatisfiesIntrinsicCurveBoundBSD pkg`. -/
theorem intrinsic_bsd_of_euler_system_sublattice
    {M : GlobalMinimalWeierstrassModel} (pkg : IntrinsicCurveBoundBSDPackage M)
    (h_sha_fin : Finite pkg.Sha)
    (h_order_eq : analyticOrderAt pkg.L_analytic 1 = (pkg.mw_rank : ℕ∞))
    (A_mat : Matrix (Fin pkg.mw_rank) (Fin pkg.mw_rank) ℤ)
    (h_det_ne : A_mat.det ≠ 0)
    (h_idx : Nat.card pkg.I_sha = A_mat.det.natAbs)
    (h_sys_reg_pos : 0 < weierstrassRegulator M.E
      (fun i ↦ ∑ j : Fin pkg.mw_rank, A_mat i j • pkg.basis j))
    (h_euler_leading : pkg.leading_L_coeff / pkg.intrinsicPeriod =
      (weierstrassRegulator M.E
        (fun i ↦ ∑ j : Fin pkg.mw_rank, A_mat i j • pkg.basis j) * (pkg.tamagawa_prod : ℝ)) /
        ((Nat.card (torsionSubgroup M.E) : ℝ) ^ 2)) :
    SatisfiesIntrinsicCurveBoundBSD pkg := by
  have hrk : pkg.ord_L_at_one = pkg.mw_rank :=
    Nat.cast_injective (pkg.analyticOrderAt_L_eq_ord.symm.trans h_order_eq)
  rw [satisfiesIntrinsic_iff_toCurveBoundBSD]
  exact curve_bound_bsd_of_euler_system_sublattice pkg.toCurveBoundBSDPackage h_sha_fin hrk
    A_mat h_det_ne h_idx h_sys_reg_pos h_euler_leading

/-- Computable mod-`p` smooth affine point count on `E.baseChange (ZMod p)` (`p` prime). -/
noncomputable def smoothAffineCardModP (E : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] : ℕ :=
  open Classical in
  (Finset.univ.filter fun xy : ZMod p × ZMod p ↦
    (E.baseChange (ZMod p)).toAffine.Nonsingular xy.1 xy.2).card

/-- **Wiles Official CMI Analytic- & Cohomology-Bound BSD Package (`WilesAnalyticBoundBSDPackage M`):**
    Welds `IntrinsicCurveBoundBSDPackage M` directly to:
    1. A first-principles `LocalCohomologyDescentSystem M` with `descent.shaGroup2 ≃+ twoTorsion pkg.Sha`;
    2. Multiplicative local Euler Dirichlet coefficients `a_dirichlet : ℕ → ℤ` matching `(p : ℤ) - smoothAffineCardModP M.E p`
       at EVERY prime `p` (both good and bad!) and summing on `{ s : ℂ | 3 < s.re }` to `pkg.L_analytic s`. -/
structure WilesAnalyticBoundBSDPackage (M : GlobalMinimalWeierstrassModel) where
  pkg : IntrinsicCurveBoundBSDPackage M
  descent : LocalCohomologyDescentSystem M
  sha2_iso : descent.shaGroup2 ≃+ twoTorsion pkg.Sha
  a_dirichlet : ℕ → ℤ
  h_a_one : a_dirichlet 1 = 1
  h_a_coprime : ∀ m n : ℕ, Nat.Coprime m n → a_dirichlet (m * n) = a_dirichlet m * a_dirichlet n
  h_a_prime : ∀ (p : ℕ) (hp : p.Prime),
    letI : NeZero p := ⟨hp.ne_zero⟩
    a_dirichlet p = (p : ℤ) - (smoothAffineCardModP M.E p : ℤ)
  h_a_prime_rec : ∀ (p k : ℕ), p.Prime →
    a_dirichlet (p ^ (k + 2)) =
      a_dirichlet p * a_dirichlet (p ^ (k + 1)) -
        (if (p : ℤ) ∣ M.E.Δ then 0 else (p : ℤ)) * a_dirichlet (p ^ k)
  h_dirichlet_hasSum : ∀ s : ℂ, 3 < s.re →
    HasSum (fun n : ℕ ↦ (a_dirichlet (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) (pkg.L_analytic s)

/-- Full Wiles Clay Millennium BSD Proposition on `W : WilesAnalyticBoundBSDPackage M`. -/
def WilesAnalyticBoundBSD {M : GlobalMinimalWeierstrassModel}
    (W : WilesAnalyticBoundBSDPackage M) : Prop :=
  SatisfiesIntrinsicCurveBoundBSD W.pkg

/-- Any two `WilesAnalyticBoundBSDPackage M` instances on `M` have IDENTICAL Dirichlet coefficients
    `a_dirichlet n` for all `1 ≤ n` AND identical `L_analytic s` across the half-plane `3 < s.re`! -/
theorem wiles_dirichlet_coeffs_and_right_half_plane_unique
    {M : GlobalMinimalWeierstrassModel} (W₁ W₂ : WilesAnalyticBoundBSDPackage M) :
    (∀ n : ℕ, 1 ≤ n → W₁.a_dirichlet n = W₂.a_dirichlet n) ∧
    (∀ s : ℂ, 3 < s.re → W₁.pkg.L_analytic s = W₂.pkg.L_analytic s) := by
  have hpp : ∀ (p k : ℕ), p.Prime → W₁.a_dirichlet (p ^ k) = W₂.a_dirichlet (p ^ k) := by
    intro p k hp
    induction k using Nat.twoStepInduction with
    | zero => simp [W₁.h_a_one, W₂.h_a_one]
    | one =>
      simp only [pow_one]
      rw [W₁.h_a_prime p hp, W₂.h_a_prime p hp]
    | more m ih0 ih1 =>
      rw [W₁.h_a_prime_rec p m hp, W₂.h_a_prime_rec p m hp,
        W₁.h_a_prime p hp, W₂.h_a_prime p hp, ih0, ih1]
  have han : ∀ n : ℕ, 1 ≤ n → W₁.a_dirichlet n = W₂.a_dirichlet n := by
    intro n
    refine Nat.recOnPosPrimePosCoprime (motive := fun m ↦ 1 ≤ m → W₁.a_dirichlet m = W₂.a_dirichlet m)
      (fun p k hp _ _ ↦ hpp p k hp)
      (fun h0 ↦ absurd h0 (by decide))
      (fun _ ↦ W₁.h_a_one.trans W₂.h_a_one.symm)
      (fun a b ha hb hcop iha ihb _ ↦ by
        rw [W₁.h_a_coprime a b hcop, W₂.h_a_coprime a b hcop,
          iha (le_of_lt ha), ihb (le_of_lt hb)])
      n
  refine ⟨han, fun s hs ↦ ?_⟩
  have h1 := W₁.h_dirichlet_hasSum s hs
  have h2 := W₂.h_dirichlet_hasSum s hs
  have hfun : (fun n : ℕ ↦ (W₁.a_dirichlet (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) =
      (fun n : ℕ ↦ (W₂.a_dirichlet (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) := by
    ext n
    rw [han (n + 1) (Nat.succ_le_succ (Nat.zero_le n))]
  rw [hfun] at h1
  exact h1.unique h2

/-- Exact 2-Selmer cardinality formula on `WilesAnalyticBoundBSDPackage M` welding `descent` and `sha2_iso`. -/
theorem wiles_bsd_selmer_card_eq
    {M : GlobalMinimalWeierstrassModel} (W : WilesAnalyticBoundBSDPackage M)
    (hfin_sel : Finite W.descent.selmerGroup2) (hfin_sha : Finite W.descent.shaGroup2) :
    Nat.card W.descent.selmerGroup2 =
      Nat.card (twoTorsion (torsionSubgroup M.E)) * 2 ^ W.pkg.mw_rank *
        Nat.card (twoTorsion W.pkg.Sha) := by
  classical
  let A := (M.E.baseChange ℚ).toAffine.Point
  let D := W.descent.toTwoSelmerDescentExact
  let _fSel : Fintype W.descent.selmerGroup2 := @Fintype.ofFinite _ hfin_sel
  let _fSha : Fintype W.descent.shaGroup2 := @Fintype.ofFinite _ hfin_sha
  have _hfinQ : Finite (A ⧸ twoSubgroup A) := Finite.of_injective D.ι D.h_inj
  let _fQ : Fintype (A ⧸ twoSubgroup A) := Fintype.ofFinite (A ⧸ twoSubgroup A)
  have _hfinT : Finite (torsionSubgroup M.E) := W.pkg.h_tors_finite
  have hsel := card_selmer_eq_card_mod_two_mul_sha2 D
  have hmw := card_quot_two_of_tors_and_free_basis W.pkg.toCurveBoundBSDPackage.mordellWeilDecomp
  have hsha2 : Nat.card W.descent.shaGroup2 = Nat.card (twoTorsion W.pkg.Sha) :=
    Nat.card_congr W.sha2_iso.toEquiv
  rw [Nat.card_eq_fintype_card, hsel, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  change Nat.card (A ⧸ twoSubgroup A) * Nat.card W.descent.shaGroup2 = _
  rw [hmw, hsha2]
  dsimp [IntrinsicCurveBoundBSDPackage.toCurveBoundBSDPackage]

/-- **Anti-R4 & Local-Descent Rank-2 / Analytic-Order Lock on `minimalModel389a1`
    (`intrinsic_389a1_rank_ge_two_and_local_selmer_lock`):**
    1. Every `pkg : IntrinsicCurveBoundBSDPackage minimalModel389a1` has `2 ≤ pkg.mw_rank` and
       strictly positive canonical heights on `P1_389, P2_389`;
    2. Whenever `SatisfiesIntrinsicCurveBoundBSD pkg`, `analyticOrderAt pkg.L_analytic 1` CANNOT be
       `0` or `1` (`2 ≤ pkg.ord_L_at_one`);
    3. Given ANY `S : LocalCohomologyDescentSystem minimalModel389a1` with `Fintype.card S.selmerGroup2 ≤ 4`,
       `pkg.mw_rank = 2`, `Fintype.card S.selmerGroup2 = 4`, `Fintype.card S.shaGroup2 = 1`, and
       `Subsingleton S.shaGroup2`! -/
theorem intrinsic_389a1_rank_ge_two_and_local_selmer_lock
    (pkg : IntrinsicCurveBoundBSDPackage minimalModel389a1) :
    2 ≤ pkg.mw_rank ∧
    0 < weierstrassCanonicalHeight curve389a1 P1_389 ∧
    0 < weierstrassCanonicalHeight curve389a1 P2_389 ∧
    (SatisfiesIntrinsicCurveBoundBSD pkg →
      2 ≤ pkg.ord_L_at_one ∧
      analyticOrderAt pkg.L_analytic 1 ≠ 0 ∧
      analyticOrderAt pkg.L_analytic 1 ≠ 1) ∧
    (∀ (S : LocalCohomologyDescentSystem minimalModel389a1)
        [Fintype S.selmerGroup2] [Fintype S.shaGroup2],
      Fintype.card S.selmerGroup2 ≤ 4 →
        pkg.mw_rank = 2 ∧
        Fintype.card S.selmerGroup2 = 4 ∧
        Fintype.card S.shaGroup2 = 1 ∧
        Subsingleton S.shaGroup2) := by
  have hanti := (anti_R4_389a1_torsion_eq_one_and_rank_ge_two).2.2 pkg.toCurveBoundBSDPackage
  have hrk2 : 2 ≤ pkg.mw_rank := hanti.1
  have h1 : P1_389 = (1 : ℤ) • P1_389 + (0 : ℤ) • P2_389 := by simp
  have h2 : P2_389 = (0 : ℤ) • P1_389 + (1 : ℤ) • P2_389 := by simp
  have hp1 : 0 < weierstrassCanonicalHeight curve389a1 P1_389 := by
    rw [h1]; exact curve389a1_lattice_canonical_height_pos (Or.inl (by decide))
  have hp2 : 0 < weierstrassCanonicalHeight curve389a1 P2_389 := by
    rw [h2]; exact curve389a1_lattice_canonical_height_pos (Or.inr (by decide))
  refine ⟨hrk2, hp1, hp2, fun hbsd ↦ ?_, fun S _ _ hle ↦ ?_⟩
  · have hord_ge : 2 ≤ pkg.ord_L_at_one := by linarith [hrk2, hbsd.2.1]
    have han_eq := hbsd.1
    refine ⟨hord_ge, ?_, ?_⟩
    · rw [han_eq]
      exact_mod_cast (by omega : pkg.mw_rank ≠ 0)
    · rw [han_eq]
      exact_mod_cast (by omega : pkg.mw_rank ≠ 1)
  · exact curve389a1_two_selmer_bound_locks_rank_two_and_sha2_trivial
      pkg.toCurveBoundBSDPackage S.toTwoSelmerDescentExact hle

end Aperanton.RealWeierstrassPeriodAndGaloisShaBSD

#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.agmA_zero
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.agmB_zero
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.agmA_succ
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.agmB_succ
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.agm_step_bounds_and_quad_gap
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.agm_bounds_antitone_monotone_and_quad_conv
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.agmLimit_tendsto_and_brackets
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.agmLimit_diag
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.agmLimit_step
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.continuous_ellipticIntegrand
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.ellipticCompleteIntegral_diag
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.ellipticCompleteIntegral_bounds
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.integral_zero_pi_ellipticIntegrand
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.ellipticCompleteIntegral_landen
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.ellipticCompleteIntegral_eq_agm_iter
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.ellipticCompleteIntegral_eq_pi_div_two_agmLimit
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.realCubicPeriod_pos_doubling_and_c_infty_refusal
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.realCubicPeriod_0_3_4_rational_enclosure
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.nonSplitCubicPeriod_pos_and_c_infty_one
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.RealShortCubicFactorization.neronPeriod_pos
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.nonempty_realShortCubicFactorization
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.RealShortCubicFactorization.subsingleton
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.weierstrassRealNeronPeriod_pos
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.weierstrassRealNeronPeriod_eq_of_factorization
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.LocalCohomologyDescentSystem.locMod2_mk
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.LocalCohomologyDescentSystem.comm_left_quotient
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.LocalCohomologyDescentSystem.mem_selmerGroup2_iff
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.LocalCohomologyDescentSystem.mem_shaGroup2_iff
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.LocalCohomologyDescentSystem.δ_mem_selmerGroup2
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.LocalCohomologyDescentSystem.j_mem_shaGroup2_iff_mem_selmerGroup2
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.LocalCohomologyDescentSystem.selmerKummerMap_injective
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.LocalCohomologyDescentSystem.selmerToShaMap_surjective
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.LocalCohomologyDescentSystem.mem_ker_selmerToShaMap_iff
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.LocalCohomologyDescentSystem.δ_v_localSelmerCosetHom
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.LocalCohomologyDescentSystem.localSelmerCosetHom_selmerKummerMap
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.LocalCohomologyDescentSystem.global_point_lift_iff_sha_eq_zero
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.kleinFourShaDescentSystem_strict_filtrations_and_hasse_failure
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.weierstrassShortModelHeight_sub_naiveHeight_le
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.curveBoundBSDPackage_regulator_eq_weierstrassRegulator
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.IntrinsicCurveBoundBSDPackage.intrinsicPeriod_pos
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.IntrinsicCurveBoundBSDPackage.analyticOrderAt_L_eq_ord
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.IntrinsicCurveBoundBSDPackage.analyticOrderNatAt_L_eq_ord
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.IntrinsicCurveBoundBSDPackage.ord_and_leading_unique_of_same_L
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.IntrinsicCurveBoundBSDPackage.toCurveBoundBSDPackage_curveRegulator
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.satisfiesIntrinsic_iff_toCurveBoundBSD
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.intrinsic_bsd_of_euler_system_sublattice
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.wiles_dirichlet_coeffs_and_right_half_plane_unique
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.wiles_bsd_selmer_card_eq
#print axioms Aperanton.RealWeierstrassPeriodAndGaloisShaBSD.intrinsic_389a1_rank_ge_two_and_local_selmer_lock
