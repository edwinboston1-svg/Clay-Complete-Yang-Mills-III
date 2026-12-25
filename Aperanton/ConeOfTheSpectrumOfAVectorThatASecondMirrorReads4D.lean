/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SecondMirrorOfTheCrossedBoxAndTheEndlessWorld4D
import Aperanton.EvolutionsAlongTheTwoLightRaysOfADatumWithItsSpectrumInTheCone4D

/-!
# The cone of the spectrum of a vector that a second mirror reads

Namespace `Aperanton.ConeFromAReading4D`.

* `momentum_le_energy_of_reading`: let `ρ` be a finite measure in the energy `ω ≥ 0` and a momentum
  `k`, and let the integrals of `exp (-(c + (u + v) / 2) ω + (u - v) / 2 k i)` over `ρ` be, for all
  `u, v > 0`, a finite combination with complex coefficients of the integrals of
  `exp (-(u / √2) ω - (v / √2) k i)` over finite measures with `ω ≥ 0`. Then `k ≤ ω` almost
  everywhere for `ρ`.
* `cone_of_matrix_element`: THE STATEMENT for the vectors of two data with the laws of the
  translations: if the matrix element of a vector `v` of the first datum in the time and in the
  first axis of the space is, after a turn by an eighth of the circle, a matrix element between two
  vectors `a, b` of the second datum, then `σ q 1 ≤ q 0` almost everywhere for the measure of `v`,
  with the sign `σ` of the turn.

FROM WHICH HYPOTHESES: no mass of the energy measures at the point `0` in either datum, and the
equality of the two matrix elements at the times from a constant `c` on.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: the constant `c > 0` is any number and does not
enter the conclusion; neither do the sizes of `a` and `b`.

THE ROW: root 2485 (`momentum_le_energy`) proves the cone for a function of two points whose second
reading is again a sum over levels with positive weights; here the second reading is between two
different vectors, so its weights are complex, and the test fields of that proof need of it only the
total mass.

THE CONTROLS: with no second reading a level with `k > ω` is possible (one point mass); for the
combination with one coefficient `1` and one measure the statement is that of root 2485 for finite
measures.

THE FIELD IT WORKS TOWARDS: the light systems of the module
`TurnsOfThePlaneFromTwoMirrorsAndFewerThanFourPowersForEachInsertion4D`: the spectrum of the vector
of every word in the cone, from the two mirrors.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ComplexConjugate

namespace Aperanton.ConeFromAReading4D

open Aperanton.SecondMirror4D

noncomputable section

/-! ## 1. The test field and the second reading -/

/-- the test field on the quarter of the plane -/
def test (F ε : ℝ) (p : ℝ × ℝ) : ℂ :=
  ((p.1 : ℂ) ^ (-(F : ℂ) * Complex.I) * Complex.exp (-((ε : ℂ) * p.1)))
    * ((p.2 : ℂ) ^ (-((-F : ℝ) : ℂ) * Complex.I) * Complex.exp (-((ε : ℂ) * p.2)))

lemma integrable_side (F : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun u : ℝ ↦ (u : ℂ) ^ (-(F : ℂ) * Complex.I) * Complex.exp (-((ε : ℂ) * u)))
      halfLine := by
  have m : Measurable fun u : ℝ ↦
      (u : ℂ) ^ (-(F : ℂ) * Complex.I) * Complex.exp (-((ε : ℂ) * u)) :=
    (measurable_unit_power F).mul (by fun_prop)
  refine (integrable_fade hε).mono' m.aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ ?_
  rw [norm_mul, norm_unit_power F hu, one_mul, norm_fade, Complex.ofReal_re]

lemma integrable_test (F : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (test F ε) (halfLine.prod halfLine) :=
  (integrable_side F hε).mul_prod (integrable_side (-F) hε)

lemma ae_quarter : ∀ᵐ p ∂(halfLine.prod halfLine), 0 < p.1 ∧ 0 < p.2 := by
  have h1 : ∀ᵐ u ∂halfLine, 0 < u := (ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ hu
  exact (Measure.quasiMeasurePreserving_fst.ae h1).and (Measure.quasiMeasurePreserving_snd.ae h1)

/-- the integrand of the second reading at the point `p` of the quarter -/
def readE (p w : ℝ × ℝ) : ℂ :=
  1 * Complex.exp (-(((w.1 / Real.sqrt 2 : ℝ) : ℂ) * p.1))
    * Complex.exp (-(((w.2 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I * p.2))

lemma measurable_readE : Measurable fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ readE x.1 x.2 := by
  unfold readE
  fun_prop

lemma norm_readE_le {p w : ℝ × ℝ} (hp : 0 < p.1) (hw : 0 ≤ w.1) : ‖readE p w‖ ≤ 1 := by
  unfold readE
  rw [one_mul, norm_mul, norm_fade, norm_fade, Complex.ofReal_re]
  have e : (((w.2 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I).re = 0 := by simp
  rw [e, zero_mul, neg_zero, Real.exp_zero, mul_one]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) hp.le))

lemma integrable_test_mul_reading (F : ℝ) {ε : ℝ} (hε : 0 < ε) {ν : Measure (ℝ × ℝ)}
    [IsFiniteMeasure ν] (up : ∀ᵐ w ∂ν, 0 ≤ w.1) :
    Integrable (fun p ↦ test F ε p * ∫ w, readE p w ∂ν) (halfLine.prod halfLine) := by
  have m0 : AEStronglyMeasurable (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ readE x.1 x.2)
      ((halfLine.prod halfLine).prod ν) := measurable_readE.aestronglyMeasurable
  have m1 : AEStronglyMeasurable (fun p ↦ ∫ w, readE p w ∂ν) (halfLine.prod halfLine) :=
    m0.integral_prod_right'
  refine ((integrable_test F hε).norm.mul_const (ν.real Set.univ)).mono'
    ((integrable_test F hε).aestronglyMeasurable.mul m1) ?_
  filter_upwards [ae_quarter] with p hp
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h1 := norm_integral_le_of_norm_le_const (μ := ν) (f := readE p) (C := 1)
    (up.mono fun w hw ↦ norm_readE_le hp.1 hw)
  rwa [one_mul] at h1

/-- The second reading of a test field is not large: only the total mass enters. -/
lemma norm_second_reading_le {F : ℝ} (hF0 : 0 ≤ F) {ε : ℝ} (hε : 0 < ε) {ν : Measure (ℝ × ℝ)}
    [IsFiniteMeasure ν] (up : ∀ᵐ w ∂ν, 0 ≤ w.1) :
    ‖∫ p, test F ε p * ∫ w, readE p w ∂ν ∂(halfLine.prod halfLine)‖
      ≤ ‖Complex.Gamma (1 - F * Complex.I)‖ ^ 2 * Real.exp (F * (Real.pi / 2)) * (ε⁻¹ * ε⁻¹)
        * ν.real Set.univ := by
  let z₂ : ℝ × ℝ → ℂ := fun w ↦ ((w.1 / Real.sqrt 2 : ℝ) : ℂ)
  let z₂' : ℝ × ℝ → ℂ := fun w ↦ ((w.2 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I
  have p2 := pairing (ρ := ν) (E := fun _ ↦ 1) (z := z₂) (z' := z₂') (integrable_const 1)
    (by simp only [z₂]; fun_prop) (by simp only [z₂']; fun_prop)
    (up.mono fun w hw ↦ by simp only [z₂, Complex.ofReal_re]; positivity)
    (up.mono fun w hw ↦ by simp [z₂']) F hε
  change ∫ p, test F ε p * ∫ w, readE p w ∂ν ∂(halfLine.prod halfLine) = _ at p2
  rw [p2]
  set γ := ‖Complex.Gamma (1 - F * Complex.I)‖ with hγ
  have hγ' : ‖Complex.Gamma (1 - ((-F : ℝ) : ℂ) * Complex.I)‖ = γ := by
    have : (1 - ((-F : ℝ) : ℂ) * Complex.I) = conj (1 - (F : ℂ) * Complex.I) := by simp
    rw [this, Complex.Gamma_conj, Complex.norm_conj]
  refine norm_integral_le_of_norm_le_const ?_
  filter_upwards [up] with w hw
  have hw2 : 0 ≤ w.1 / Real.sqrt 2 := by positivity
  have q1 : (ε : ℂ) + z₂ w = ((ε + w.1 / Real.sqrt 2 : ℝ) : ℂ) := by simp [z₂]
  have n1 : ‖powerSum F (ε + z₂ w)‖ ≤ ε⁻¹ * γ := by
    rw [q1, norm_powerSum F (by rw [Complex.ofReal_re]; linarith),
      Complex.arg_ofReal_of_nonneg (by linarith), mul_zero, neg_zero, Real.exp_zero, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    gcongr
    linarith
  have n2 : ‖powerSum (-F) (ε + z₂' w)‖ ≤ ε⁻¹ * Real.exp (F * (Real.pi / 2)) * γ := by
    have hre : ((ε : ℂ) + z₂' w).re = ε := by simp [z₂']
    rw [norm_powerSum (-F) (by rw [hre]; exact hε), hγ']
    have b1 : ε ≤ ‖(ε : ℂ) + z₂' w‖ := by
      calc ε = ((ε : ℂ) + z₂' w).re := hre.symm
        _ ≤ _ := Complex.re_le_norm _
    have b2 : -(-F * ((ε : ℂ) + z₂' w).arg) ≤ F * (Real.pi / 2) := by
      have := (abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr
        (show 0 ≤ ((ε : ℂ) + z₂' w).re by rw [hre]; exact hε.le))).2
      nlinarith
    have b3 := Real.exp_le_exp.mpr b2
    have b4 : ‖(ε : ℂ) + z₂' w‖⁻¹ ≤ ε⁻¹ := inv_anti₀ hε b1
    gcongr
  rw [norm_mul, norm_mul, norm_one, one_mul]
  calc _ ≤ (ε⁻¹ * γ) * (ε⁻¹ * Real.exp (F * (Real.pi / 2)) * γ) := by gcongr
    _ = _ := by ring

/-! ## 2. One side of the cone from a reading with complex weights -/

set_option maxHeartbeats 800000 in
-- one test field read twice, kept in one piece: more steps than the default allows
/-- **ONE SIDE OF THE CONE FROM A SECOND READING**: if the integrals of
    `exp (-(c + (u + v) / 2) ω + (u - v) / 2 k i)` over a finite measure `ρ` of levels `(ω, k)` with
    `ω ≥ 0` are, for all `u, v > 0`, a finite combination of the integrals of
    `exp (-(u / √2) ω - (v / √2) k i)` over finite measures with `ω ≥ 0`, then no level of `ρ` has
    more momentum than energy. -/
theorem momentum_le_energy_of_reading {ρ : Measure (ℝ × ℝ)} [IsFiniteMeasure ρ]
    (up : ∀ᵐ w ∂ρ, 0 ≤ w.1) {c : ℝ} (hc : 0 ≤ c) {κ : Type*} [Fintype κ] (a : κ → ℂ)
    (ν : κ → Measure (ℝ × ℝ)) [∀ k, IsFiniteMeasure (ν k)] (upν : ∀ k, ∀ᵐ w ∂(ν k), 0 ≤ w.1)
    (same : ∀ u v : ℝ, 0 < u → 0 < v →
      ∫ w : ℝ × ℝ, Complex.exp (((-((c + (u + v) / 2) * w.1) : ℝ) : ℂ)
          + (((u - v) / 2 * w.2 : ℝ) : ℂ) * Complex.I) ∂ρ
        = ∑ k, a k * ∫ w : ℝ × ℝ, Complex.exp (((-(u / Real.sqrt 2 * w.1) : ℝ) : ℂ)
          + ((-(v / Real.sqrt 2 * w.2) : ℝ) : ℂ) * Complex.I) ∂(ν k)) :
    ∀ᵐ w ∂ρ, w.2 ≤ w.1 := by
  have main : ∀ ε : ℝ, 0 < ε → ∀ᵐ w ∂ρ, w.2 ≤ w.1 + 2 * ε := by
    intro ε hε
    let r : ℝ × ℝ → ℂ := fun w ↦ (ε : ℂ) + ((w.1 : ℂ) - w.2 * Complex.I) / 2
    have hr : ∀ w : ℝ × ℝ, r w = ((ε + w.1 / 2 : ℝ) : ℂ) - ((w.2 / 2 : ℝ) : ℂ) * Complex.I := by
      intro w; simp only [r]; push_cast; ring
    have hrre : ∀ w : ℝ × ℝ, (r w).re = ε + w.1 / 2 := by intro w; rw [hr]; simp
    have mr : Measurable r := by simp only [r]; fun_prop
    let g : ℝ × ℝ → ℝ := fun w ↦ Real.exp (-(c * w.1)) * (‖r w‖⁻¹ * ‖r w‖⁻¹)
    let φ : ℝ × ℝ → ℝ := fun w ↦ -(r w).arg - Real.pi / 4
    have mφ : Measurable φ := (Complex.measurable_arg.comp mr).neg.sub_const _
    have mg : Measurable g := by
      refine Measurable.mul (by fun_prop) ?_
      exact (mr.norm.inv).mul mr.norm.inv
    have hrn : ∀ᵐ w ∂ρ, ε ≤ ‖r w‖ := by
      filter_upwards [up] with w hw
      calc ε ≤ (r w).re := by rw [hrre]; linarith
        _ ≤ ‖r w‖ := Complex.re_le_norm _
    have hg : ∀ᵐ w ∂ρ, 0 < g w := by
      filter_upwards [hrn] with w hw
      have : 0 < ‖r w‖ := hε.trans_le hw
      simp only [g]; positivity
    set M := ε⁻¹ * ε⁻¹ * ∑ k, ‖a k‖ * (ν k).real Set.univ with hM
    have hb : ∀ n : ℕ, Integrable (fun w ↦ g w * Real.exp (2 * n * φ w)) ρ ∧
        ∫ w, g w * Real.exp (2 * n * φ w) ∂ρ ≤ M := by
      intro n
      obtain ⟨F, hF⟩ : ∃ F : ℝ, F = n := ⟨_, rfl⟩
      have hF0 : 0 ≤ F := by rw [hF]; exact Nat.cast_nonneg n
      rw [← hF]
      let z₁ : ℝ × ℝ → ℂ := fun w ↦ ((w.1 : ℂ) - w.2 * Complex.I) / 2
      let z₁' : ℝ × ℝ → ℂ := fun w ↦ ((w.1 : ℂ) + w.2 * Complex.I) / 2
      let E₁ : ℝ × ℝ → ℂ := fun w ↦ ((Real.exp (-(c * w.1)) : ℝ) : ℂ)
      have iE₁ : Integrable E₁ ρ := by
        have m : Measurable E₁ := by simp only [E₁]; fun_prop
        refine (integrable_const (1 : ℝ)).mono' m.aestronglyMeasurable ?_
        filter_upwards [up] with w hw
        simp only [E₁]
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc hw))
      have p1 := pairing (z := z₁) (z' := z₁') iE₁ (by simp only [z₁]; fun_prop)
        (by simp only [z₁']; fun_prop) (up.mono fun w hw ↦ by simp [z₁]; linarith)
        (up.mono fun w hw ↦ by simp [z₁']; linarith) F hε
      change ∫ p, test F ε p * (∫ w, E₁ w * Complex.exp (-(z₁ w * p.1))
        * Complex.exp (-(z₁' w * p.2)) ∂ρ) ∂(halfLine.prod halfLine) = _ at p1
      -- the two readings of one test field
      have both : ∀ᵐ p ∂(halfLine.prod halfLine),
          test F ε p * (∫ w, E₁ w * Complex.exp (-(z₁ w * p.1))
            * Complex.exp (-(z₁' w * p.2)) ∂ρ)
            = ∑ k, a k * (test F ε p * ∫ w, readE p w ∂(ν k)) := by
        filter_upwards [ae_quarter] with p hp
        have e1 : (∫ w, E₁ w * Complex.exp (-(z₁ w * p.1)) * Complex.exp (-(z₁' w * p.2)) ∂ρ)
            = ∑ k, a k * ∫ w, readE p w ∂(ν k) := by
          refine Eq.trans ?_ ((same p.1 p.2 hp.1 hp.2).trans ?_)
          · refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
            simp only [E₁, z₁, z₁']
            rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
            congr 1; push_cast; ring
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            congr 1
            refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
            simp only [readE]
            rw [one_mul, ← Complex.exp_add]
            congr 1; push_cast; ring
        rw [e1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hI : ∫ w, E₁ w * (powerSum F (ε + z₁ w) * powerSum (-F) (ε + z₁' w)) ∂ρ
          = ∑ k, a k * ∫ p, test F ε p * ∫ w, readE p w ∂(ν k) ∂(halfLine.prod halfLine) := by
        rw [← p1, integral_congr_ae both, integral_finsetSum _ fun k _ ↦
          (integrable_test_mul_reading F hε (upν k)).const_mul (a k)]
        exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
      -- the first reading is a square
      set γ := ‖Complex.Gamma (1 - F * Complex.I)‖ with hγ
      have hγ0 : 0 < γ := by
        rw [hγ, norm_pos_iff]
        refine Complex.Gamma_ne_zero_of_re_pos ?_
        simp
      have left : ∀ᵐ w ∂ρ, E₁ w * (powerSum F (ε + z₁ w) * powerSum (-F) (ε + z₁' w))
          = ((γ ^ 2 * Real.exp (F * (Real.pi / 2)) * (g w * Real.exp (2 * F * φ w)) : ℝ) : ℂ) := by
        filter_upwards [up] with w hw
        have e1 : (ε : ℂ) + z₁' w = conj (r w) := by
          rw [hr, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
          simp only [z₁']; push_cast; ring
        have e2 : (ε : ℂ) + z₁ w = r w := rfl
        rw [e1, e2, powerSum_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          norm_powerSum F (by rw [hrre]; linarith)]
        simp only [E₁, g, φ]
        rw [← Complex.ofReal_mul]
        congr 1
        have e3 : Real.exp (2 * F * (-(r w).arg - Real.pi / 4))
            = Real.exp (-(F * (r w).arg)) * Real.exp (-(F * (r w).arg))
              * Real.exp (-(F * (Real.pi / 2))) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have e4 : Real.exp (F * (Real.pi / 2)) * Real.exp (-(F * (Real.pi / 2))) = 1 := by
          rw [← Real.exp_add]; simp
        rw [e3]
        linear_combination (-(γ ^ 2 * Real.exp (-(c * w.1)) * (‖r w‖⁻¹ * ‖r w‖⁻¹)
          * Real.exp (-(F * (r w).arg)) * Real.exp (-(F * (r w).arg)))) * e4
      have iK : Integrable (fun w ↦ g w * Real.exp (2 * F * φ w)) ρ := by
        refine (integrable_const (ε⁻¹ * ε⁻¹ * Real.exp (2 * F))).mono'
          (mg.mul (by fun_prop)).aestronglyMeasurable ?_
        filter_upwards [hrn, up, hg] with w hw hw1 hgw
        rw [Real.norm_of_nonneg (mul_nonneg hgw.le (Real.exp_pos _).le)]
        have b1 : ‖r w‖⁻¹ ≤ ε⁻¹ := inv_anti₀ hε hw
        have b2 : φ w ≤ 1 := by
          have := (abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr
            (show 0 ≤ (r w).re by rw [hrre]; linarith))).1
          simp only [φ]; linarith [Real.pi_le_four]
        have b3 : Real.exp (2 * F * φ w) ≤ Real.exp (2 * F) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have b4 : Real.exp (-(c * w.1)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc hw1))
        simp only [g]
        calc _ ≤ 1 * (ε⁻¹ * ε⁻¹) * Real.exp (2 * F) := by gcongr
          _ = _ := by rw [one_mul]
      refine ⟨iK, ?_⟩
      have h3 : γ ^ 2 * Real.exp (F * (Real.pi / 2)) * ∫ w, g w * Real.exp (2 * F * φ w) ∂ρ
          ≤ γ ^ 2 * Real.exp (F * (Real.pi / 2)) * M := by
        have a1 : ((γ ^ 2 * Real.exp (F * (Real.pi / 2))
            * ∫ w, g w * Real.exp (2 * F * φ w) ∂ρ : ℝ) : ℂ)
            = ∫ w, E₁ w * (powerSum F (ε + z₁ w) * powerSum (-F) (ε + z₁' w)) ∂ρ := by
          rw [integral_congr_ae left, integral_complex_ofReal, integral_const_mul]
        have a2 : ‖((γ ^ 2 * Real.exp (F * (Real.pi / 2))
            * ∫ w, g w * Real.exp (2 * F * φ w) ∂ρ : ℝ) : ℂ)‖
            ≤ ∑ k, ‖a k‖ * (γ ^ 2 * Real.exp (F * (Real.pi / 2)) * (ε⁻¹ * ε⁻¹)
              * (ν k).real Set.univ) := by
          rw [a1, hI]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_second_reading_le hF0 hε (upν k)) (norm_nonneg _)
        rw [Complex.norm_real] at a2
        refine (le_abs_self _).trans (a2.trans (le_of_eq ?_))
        rw [hM, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      exact le_of_mul_le_mul_left h3 (by positivity)
    filter_upwards [null_of_growth mφ hg hb, up] with w hw hw1
    by_contra hneg
    push Not at hneg
    have h3 := arg_of_fast (a := ε + w.1 / 2) (b := w.2 / 2) (by linarith) (by linarith)
    rw [← hr] at h3
    simp only [φ] at hw
    linarith
  have h7 : ∀ᵐ w ∂ρ, ∀ k : ℕ, w.2 ≤ w.1 + 2 * (1 / ((k : ℝ) + 1)) := by
    rw [ae_all_iff]
    intro k
    exact main _ (by positivity)
  filter_upwards [h7] with w hw
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < δ / 2 by linarith)
  linarith [hw k]

/-! ## 3. The cone of a vector from a matrix element of a second datum -/

section Vectors

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime Aperanton.LightRayEvolutions4D

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
  {D : OSData E} {U : ℝ → (Fin 3 → ℝ) → (OSHilbertC D →L[ℂ] OSHilbertC D)}
  {D' : OSData E'} {U' : ℝ → (Fin 3 → ℝ) → (OSHilbertC D' →L[ℂ] OSHilbertC D')}

/-- the energy and the momentum along the first axis, with the sign `σ` -/
def level (σ : ℝ) (q : Spacetime4) : ℝ × ℝ := (q 0, σ * q 1)

lemma measurable_level (σ : ℝ) : Measurable (level σ) := by
  have h0 : Measurable fun q : Spacetime4 ↦ q 0 := measurable_pi_apply 0
  have h1 : Measurable fun q : Spacetime4 ↦ q 1 := measurable_pi_apply 1
  exact h0.prodMk (h1.const_mul σ)

lemma ae_energy_nonneg (hL : OSSpaceTimeLaws D U)
    (h0 : ∀ w : OSHilbertC D, energyMeasure D w {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0} = 0)
    (v : OSHilbertC D) : ∀ᵐ q ∂(momentumMeasure hL v), 0 ≤ q 0 := by
  have h := momentumMeasure_nonneg hL v (h0 v)
  rw [ae_iff]
  have e : {q : Spacetime4 | ¬ 0 ≤ q 0} = {q : Spacetime4 | q 0 < 0} := by
    ext q
    exact not_le
  rw [e, h]

lemma ae_level_nonneg (hL : OSSpaceTimeLaws D U)
    (h0 : ∀ w : OSHilbertC D, energyMeasure D w {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0} = 0)
    (v : OSHilbertC D) (σ : ℝ) : ∀ᵐ w ∂((momentumMeasure hL v).map (level σ)), 0 ≤ w.1 := by
  have hs : MeasurableSet {w : ℝ × ℝ | 0 ≤ w.1} := measurableSet_le measurable_const measurable_fst
  rw [ae_map_iff (measurable_level σ).aemeasurable hs]
  exact ae_energy_nonneg hL h0 v

/-- The matrix element of a vector in the time and along the first axis of the space, as an integral
    over its levels. -/
lemma inner_time_axis (hL : OSSpaceTimeLaws D U)
    (h0 : ∀ w : OSHilbertC D, energyMeasure D w {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0} = 0)
    (v : OSHilbertC D) {t : ℝ} (ht : 0 < t) (σ y : ℝ) :
    inner ℂ v (Cx.map (osSemigroup D t) (stOp U (alongAxis (-(σ * y))) v))
      = ∫ w : ℝ × ℝ, Complex.exp (((-(t * w.1) : ℝ) : ℂ) + ((y * w.2 : ℝ) : ℂ) * Complex.I)
        ∂((momentumMeasure hL v).map (level σ)) := by
  have m : Measurable fun w : ℝ × ℝ ↦
      Complex.exp (((-(t * w.1) : ℝ) : ℂ) + ((y * w.2 : ℝ) : ℂ) * Complex.I) := by fun_prop
  rw [integral_map (measurable_level σ).aemeasurable m.aestronglyMeasurable,
    inner_semigroup_stOp_eq_integral hL h0 v ht]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  change ((Real.exp (-(t * q 0)) : ℝ) : ℂ)
      * Complex.exp (Complex.I * (minkowskiInner4 q (alongAxis (-(σ * y))) : ℂ))
    = Complex.exp (((-(t * q 0) : ℝ) : ℂ) + ((y * (σ * q 1) : ℝ) : ℂ) * Complex.I)
  rw [form_alongAxis, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **THE CONE OF A VECTOR THAT A SECOND MIRROR READS**: if the matrix element of a vector `v` at
    the time `c + (u + s) / 2` and the place `-σ (u - s) / 2` of the first axis is, for all
    `u, s > 0`, the matrix element between two vectors `a, b` of a second datum at the time
    `u / √2` and the place `σ s / √2`, then no level of `v` has more momentum `σ q 1` than
    energy. -/
theorem cone_of_matrix_element (hL : OSSpaceTimeLaws D U)
    (h0 : ∀ w : OSHilbertC D, energyMeasure D w {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0} = 0)
    (hL' : OSSpaceTimeLaws D' U')
    (h0' : ∀ w : OSHilbertC D', energyMeasure D' w {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0} = 0)
    (v : OSHilbertC D) (a b : OSHilbertC D') {c : ℝ} (hc : 0 ≤ c) (σ : ℝ)
    (same : ∀ u s : ℝ, 0 < u → 0 < s →
      inner ℂ v (Cx.map (osSemigroup D (c + (u + s) / 2))
          (stOp U (alongAxis (-(σ * ((u - s) / 2)))) v))
        = inner ℂ a (Cx.map (osSemigroup D' (u / Real.sqrt 2))
          (stOp U' (alongAxis (-(σ * -(s / Real.sqrt 2)))) b))) :
    ∀ᵐ q ∂(momentumMeasure hL v), σ * q 1 ≤ q 0 := by
  have s20 : 0 < Real.sqrt 2 := by positivity
  have key : ∀ᵐ w ∂((momentumMeasure hL v).map (level σ)), w.2 ≤ w.1 := by
    refine momentum_le_energy_of_reading (ae_level_nonneg hL h0 v σ) hc
      (![1 / 4, -(1 / 4), -(Complex.I / 4), Complex.I / 4] : Fin 4 → ℂ)
      (fun k ↦ (momentumMeasure hL' ((![a + b, a - b, a + Complex.I • b, a - Complex.I • b] :
        Fin 4 → OSHilbertC D') k)).map (level σ))
      (fun k ↦ ae_level_nonneg hL' h0' _ σ) fun u s hu hs ↦ ?_
    have e1 := inner_time_axis hL h0 v (t := c + (u + s) / 2) (by linarith) σ ((u - s) / 2)
    have e2 : ∀ x : OSHilbertC D', inner ℂ x ((Cx.map (osSemigroup D' (u / Real.sqrt 2))
          * stOp U' (alongAxis (-(σ * -(s / Real.sqrt 2))))) x)
        = ∫ w : ℝ × ℝ, Complex.exp (((-(u / Real.sqrt 2 * w.1) : ℝ) : ℂ)
          + ((-(s / Real.sqrt 2 * w.2) : ℝ) : ℂ) * Complex.I)
          ∂((momentumMeasure hL' x).map (level σ)) := by
      intro x
      refine (inner_time_axis hL' h0' x (div_pos hu s20) σ (-(s / Real.sqrt 2))).trans ?_
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      change Complex.exp (((-(u / Real.sqrt 2 * w.1) : ℝ) : ℂ)
          + ((-(s / Real.sqrt 2) * w.2 : ℝ) : ℂ) * Complex.I) = _
      rw [neg_mul]
    rw [← e1, same u s hu hs, Fin.sum_univ_four]
    change inner ℂ a ((Cx.map (osSemigroup D' (u / Real.sqrt 2))
      * stOp U' (alongAxis (-(σ * -(s / Real.sqrt 2))))) b) = _
    rw [inner_polarization, e2, e2, e2, e2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hs : MeasurableSet {w : ℝ × ℝ | w.2 ≤ w.1} := measurableSet_le measurable_snd measurable_fst
  rw [ae_map_iff (measurable_level σ).aemeasurable hs] at key
  exact key

lemma continuous_cxOfReal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Continuous (Cx.ofReal : H → Cx H) := by
  have h : Isometry (Cx.ofReal : H → Cx H) := Isometry.of_dist_eq fun x y ↦ by
    have e : Cx.ofReal x - Cx.ofReal y = Cx.ofReal (x - y) := by ext <;> simp
    rw [dist_eq_norm, dist_eq_norm, e, Cx.norm_ofReal]
  exact h.continuous

/-- **Every vector has its levels in the cone when the vectors of a total set have.** -/
theorem cone_of_dense (hL : OSSpaceTimeLaws D U) (N : Set Spacetime4)
    (h : ∀ x : E, momentumMeasure hL (Cx.ofReal (osEmbed D x)) N = 0) (v : OSHilbertC D) :
    momentumMeasure hL v N = 0 := by
  have h1 : ∀ ψ : OSHilbert D, Cx.ofReal ψ ∈ nullSub hL N := by
    intro ψ
    have hc : IsClosed {ψ : OSHilbert D | Cx.ofReal ψ ∈ nullSub hL N} :=
      (isClosed_nullSub hL N).preimage continuous_cxOfReal
    refine UniformSpace.Completion.induction_on ψ hc fun y ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact h x
  have e : v = Cx.ofReal v.re + Complex.I • Cx.ofReal v.im := by ext <;> simp
  rw [← mem_nullSub hL N, e]
  exact (nullSub hL N).add_mem (h1 _) ((nullSub hL N).smul_mem _ (h1 _))

end Vectors

end

end Aperanton.ConeFromAReading4D
