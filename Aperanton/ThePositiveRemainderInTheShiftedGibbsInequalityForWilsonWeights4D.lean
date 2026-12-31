import Aperanton.SecondDifferencesOnSU2AndGibbsInequalityWithAShift4D
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The positive remainder in the middle-law inequality for shifted Gibbs weights

All three weight integrals are kept. For shifted endpoints the additional
term is the mean of twice log cosh of half the normalized log contrast.
In the opposite-tilt case the balanced exponential moment bounds the
variance of the actual sum with every signed product retained. A common
observation can be charged after subtracting the hidden square once.
No bound on the cost of a Wilson extension is assumed or obtained.
-/

namespace Aperanton.GibbsContrast4D

open MeasureTheory
open Aperanton.SecondDifferencesOnSU2AndGibbsInequalityWithAShift4D
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
  (integrable_cont)

noncomputable section
set_option autoImplicit false

theorem cosh_floor (x : ℝ) : 1 + x^2/2 ≤ Real.cosh x := by
  have pos (t : ℝ) (ht : 0 ≤ t) : 1 + (2*t)^2/2 ≤ Real.cosh (2*t) := by
    rw [Real.cosh_two_mul]
    have h := pow_le_pow_left₀ ht (Real.self_le_sinh_iff.mpr ht) 2
    linarith only [Real.cosh_sq_sub_sinh_sq t, h]
  rcases le_total 0 x with hx | hx
  · simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using
      pos (x/2) (by linarith)
  · simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.cosh_neg, neg_sq] using
      pos (-x/2) (by linarith)

theorem balance (x y : ℝ) :
    Real.exp ((x+y)/2) * Real.cosh ((x-y)/2) = (Real.exp x + Real.exp y)/2 := by
  rw [Real.cosh_eq, ← mul_div_assoc, mul_add, ← Real.exp_add, ← Real.exp_add,
    show (x+y)/2+(x-y)/2=x by ring, show (x+y)/2 + -((x-y)/2) = y by ring]

theorem tangent (x y : ℝ) :
    (x+y)/2 + Real.log (Real.cosh ((x-y)/2)) + 1 ≤ (Real.exp x + Real.exp y)/2 := by
  have h := Real.add_one_le_exp ((x+y)/2 + Real.log (Real.cosh ((x-y)/2)))
  rwa [Real.exp_add, Real.exp_log (Real.cosh_pos _), balance] at h

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
  [OpensMeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]

def pressure (ν : Measure S) (E : S → ℝ) : ℝ :=
  Real.log (∫ x, Real.exp (- E x) ∂ν)

def ratio (ν : Measure S) (E F : S → ℝ) (σ : S → S) (x : S) : ℝ :=
  E x - F (σ x) + (pressure ν E - pressure ν F)

variable {E F G X M : S → ℝ} {σ τ : S → S}

theorem normalized (hE : Continuous E) (hF : Continuous F)
    (hσ : Continuous σ) (hm : MeasurePreserving σ ν ν) :
    gibbsMean ν E (fun x ↦ Real.exp (ratio ν E F σ x)) = 1 := by
  have hs : ∫ x, Real.exp (- F (σ x)) ∂ν = ∫ x, Real.exp (- F x) ∂ν := by
    have hi := integral_map (μ := ν) hm.measurable.aemeasurable
      (f := fun x ↦ Real.exp (- F x)) (continuous_weight hF).aestronglyMeasurable
    rw [hm.map_eq] at hi
    exact hi.symm
  have he (x : S) : Real.exp (ratio ν E F σ x) * Real.exp (-E x) =
      Real.exp (pressure ν E - pressure ν F) * Real.exp (- F (σ x)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold ratio
    ring
  have _hf : Continuous (F ∘ σ) := hF.comp hσ
  unfold gibbsMean
  simp_rw [he]
  rw [integral_const_mul, hs, Real.exp_sub, pressure, pressure,
    Real.exp_log (weight_pos hE), Real.exp_log (weight_pos hF),
    div_mul_cancel₀ _ (weight_pos hF).ne', div_self (weight_pos hE).ne']

theorem gm_sub (hE : Continuous E) (hF : Continuous F) (hG : Continuous G) :
    gibbsMean ν E (fun x ↦ F x - G x) = gibbsMean ν E F - gibbsMean ν E G := by
  have he : (fun x ↦ F x - G x) = fun x ↦ F x + (-1) * G x := by
    ext x
    ring
  rw [he, gibbsMean_add hE hF (show Continuous (fun x ↦ -1 * G x) from continuous_const.mul hG),
    gibbsMean_const_mul]
  ring

theorem sum_ratio (hE : Continuous E) (hF : Continuous F) (hG : Continuous G)
    (hσ : Continuous σ) (hτ : Continuous τ)
    (hs : MeasurePreserving σ ν ν) (ht : MeasurePreserving τ ν ν) :
    gibbsMean ν E (fun x ↦ (1/2 : ℝ) *
      (Real.exp (ratio ν E F σ x) + Real.exp (ratio ν E G τ x))) = 1 := by
  have ha : Continuous (ratio ν E F σ) :=
    (hE.sub (hF.comp hσ)).add continuous_const
  have hb : Continuous (ratio ν E G τ) :=
    (hE.sub (hG.comp hτ)).add continuous_const
  rw [gibbsMean_const_mul, gibbsMean_add hE ha.rexp hb.rexp,
    normalized hE hF hσ hs, normalized hE hG hτ ht]
  norm_num

/-- A quantitative strengthening of the shifted comparison. The middle
energy E is not shifted. The endpoint constants occur inside the contrast. -/
theorem shifted (hE : Continuous E) (hF : Continuous F) (hG : Continuous G)
    (hσ : Continuous σ) (hτ : Continuous τ)
    (hs : MeasurePreserving σ ν ν) (ht : MeasurePreserving τ ν ν) :
    -gibbsMean ν E (fun x ↦ F (σ x) + G (τ x) - (E x + E x)) +
      2 * gibbsMean ν E (fun x ↦ Real.log (Real.cosh
        ((ratio ν E F σ x - ratio ν E G τ x)/2))) ≤
      pressure ν F + pressure ν G - (pressure ν E + pressure ν E) := by
  let D := pressure ν F + pressure ν G - (pressure ν E + pressure ν E)
  let T := fun x ↦ F (σ x) + G (τ x) - (E x + E x)
  let a := ratio ν E F σ
  let b := ratio ν E G τ
  let L := fun x ↦ Real.log (Real.cosh ((a x - b x)/2))
  have hT : Continuous T := ((hF.comp hσ).add (hG.comp hτ)).sub (hE.add hE)
  have ha : Continuous a := (hE.sub (hF.comp hσ)).add continuous_const
  have hb : Continuous b := (hE.sub (hG.comp hτ)).add continuous_const
  have hL : Continuous L := (Real.continuous_cosh.comp
    ((ha.sub hb).div_const 2)).log (fun _ ↦ (Real.cosh_pos _).ne')
  have h1 : gibbsMean ν E (fun x ↦ (-1/2)*T x + (L x + (1-D/2))) ≤
      gibbsMean ν E (fun x ↦ (1/2 : ℝ) * (Real.exp (a x) + Real.exp (b x))) := by
    refine gibbsMean_mono hE ((continuous_const.mul hT).add (hL.add continuous_const))
      (continuous_const.mul (ha.rexp.add hb.rexp)) fun x ↦ ?_
    have h2 := tangent (a x) (b x)
    have h3 : a x + b x = -T x - D := by
      unfold a b ratio T D
      ring
    rw [h3] at h2
    change (-1/2)*T x + (Real.log (Real.cosh ((a x - b x)/2)) + (1-D/2)) ≤ _
    linarith only [h2]
  have c1 : Continuous fun x ↦ (-1/2)*T x := continuous_const.mul hT
  have c2 : Continuous fun x ↦ L x + (1-D/2) := hL.add continuous_const
  rw [gibbsMean_add hE c1 c2,
    gibbsMean_const_mul, gibbsMean_add hE hL continuous_const, gibbsMean_const hE,
    sum_ratio hE hF hG hσ hτ hs ht] at h1
  change -gibbsMean ν E T + 2 * gibbsMean ν E L ≤ D
  linarith only [h1]

def diff (ν : Measure S) (E X : S → ℝ) : ℝ :=
  pressure ν (fun x ↦ E x - X x) + pressure ν (fun x ↦ E x + X x) -
    (pressure ν E + pressure ν E)

def center (ν : Measure S) (E X : S → ℝ) : ℝ :=
  (pressure ν (fun x ↦ E x - X x) - pressure ν (fun x ↦ E x + X x))/2

/-- Opposite tilts. Balance the two *normalized* endpoints at their
partition center before taking a square. -/
theorem balanced (hE : Continuous E) (hX : Continuous X) (ν : Measure S)
    [IsProbabilityMeasure ν] :
    gibbsMean ν E (fun x ↦ Real.cosh (X x - center ν E X)) =
      Real.exp (diff ν E X / 2) := by
  let A := fun x ↦ E x - X x
  let B := fun x ↦ E x + X x
  have he (x : S) : Real.cosh (X x - center ν E X) = Real.exp (diff ν E X/2) *
      ((1/2 : ℝ) * (Real.exp (ratio ν E A id x) + Real.exp (ratio ν E B id x))) := by
    have h1 : (ratio ν E A id x + ratio ν E B id x)/2 = -(diff ν E X / 2) := by
      simp only [ratio, A, B, diff, id_eq]
      ring
    have h2 : (ratio ν E A id x - ratio ν E B id x)/2 = X x - center ν E X := by
      simp only [ratio, A, B, center, id_eq]
      ring
    have h3 := balance (ratio ν E A id x) (ratio ν E B id x)
    rw [h1,h2] at h3
    rw [one_div, inv_mul_eq_div, ← h3, ← mul_assoc, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, one_mul]
  simp_rw [he]
  rw [gibbsMean_const_mul, sum_ratio (F := A) (G := B) (σ := id) (τ := id) hE (hE.sub hX)
    (hE.add hX) continuous_id continuous_id (MeasurePreserving.id ν)
    (MeasurePreserving.id ν), mul_one]

theorem centered_square (ν : Measure S) [IsProbabilityMeasure ν]
    (hE : Continuous E) (hf : Continuous X) (a : ℝ) :
    gibbsMean ν E (fun x ↦ (X x - a)^2) =
    gibbsMean ν E (fun x ↦ X x ^ 2) - 2*a*gibbsMean ν E X + a^2 := by
  have he : (fun x ↦ (X x - a)^2) = fun x ↦ X x^2 + ((-(2*a))*X x + a^2) := by
    ext x
    ring
  have c1 : Continuous fun x ↦ X x^2 := hf.pow 2
  have c2 : Continuous fun x ↦ (-(2*a))*X x := continuous_const.mul hf
  have c3 : Continuous fun x ↦ (-(2*a))*X x + a^2 := c2.add continuous_const
  rw [he, gibbsMean_add hE c1 c3,
    gibbsMean_add hE c2 continuous_const, gibbsMean_const_mul,
    gibbsMean_const hE]
  ring

theorem balanced_square (ν : Measure S) [IsProbabilityMeasure ν]
    (hE : Continuous E) (hX : Continuous X) :
    1 + (1/2 : ℝ) * gibbsMean ν E (fun x ↦ (X x - center ν E X)^2) ≤
      Real.exp (diff ν E X/2) := by
  have hc : Continuous fun x ↦ X x - center ν E X := hX.sub continuous_const
  have hi : gibbsMean ν E (fun x ↦ 1 + (1/2 : ℝ) * (X x - center ν E X)^2) ≤
      gibbsMean ν E (fun x ↦ Real.cosh (X x - center ν E X)) := by
    refine gibbsMean_mono hE (continuous_const.add (continuous_const.mul (hc.pow 2)))
      (Real.continuous_cosh.comp hc) fun x ↦ ?_
    linarith only [cosh_floor (X x - center ν E X)]
  have c1 : Continuous fun x ↦ (1/2 : ℝ) * (X x - center ν E X)^2 :=
    continuous_const.mul (hc.pow 2)
  rwa [gibbsMean_add hE continuous_const c1,
    gibbsMean_const hE, gibbsMean_const_mul, balanced hE hX] at hi

/-- The initial global center and the asymmetric partition center are
distinct. Keep both, even when the first has been set to zero. -/
theorem opposite (ν : Measure S) [IsProbabilityMeasure ν]
    (hE : Continuous E) (hX : Continuous X) :
    gibbsMean ν E (fun x ↦ (X x - gibbsMean ν E X)^2) +
      (gibbsMean ν E X - center ν E X)^2 ≤
    2 * (Real.exp (diff ν E X/2) - 1) := by
  have hi := balanced_square ν hE hX
  rw [centered_square ν hE hX] at hi
  rw [centered_square ν hE hX]
  linarith only [hi]

/-- A single conditional prediction, or any least-squares fit for
which the displayed test against the residual is valid. -/
theorem observed (hE : Continuous E) (hX : Continuous X) (hM : Continuous M)
    (orth : gibbsMean ν E (fun x ↦ (X x - M x) * (M x - gibbsMean ν E X)) = 0) :
    gibbsMean ν E (fun x ↦ (M x - gibbsMean ν E X)^2) ≤
      2 * (Real.exp (diff ν E X/2) - 1) -
      (gibbsMean ν E X - center ν E X)^2 - gibbsMean ν E (fun x ↦ (X x - M x)^2) := by
  let a := gibbsMean ν E X
  have hi := opposite ν hE hX
  have he : (fun x ↦ (X x - a)^2) = fun x ↦
      (X x - M x)^2 + ((M x - a)^2 + 2*((X x - M x)*(M x - a))) := by
    ext x
    ring
  have hx := hX.sub hM
  have hm : Continuous fun x ↦ M x - a := hM.sub continuous_const
  have ht : Continuous fun x ↦ 2*((X x - M x)*(M x - a)) :=
    continuous_const.mul (hx.mul hm)
  change gibbsMean ν E (fun x ↦ (X x - a)^2) + (a - center ν E X)^2 ≤ _ at hi
  have c1 : Continuous fun x ↦ (X x - M x)^2 := hx.pow 2
  have c2 : Continuous fun x ↦ (M x - a)^2 := hm.pow 2
  have c3 : Continuous fun x ↦ (M x - a)^2 + 2*((X x - M x)*(M x - a)) := c2.add ht
  rw [he, gibbsMean_add hE c1 c3,
    gibbsMean_add hE c2 ht, gibbsMean_const_mul] at hi
  change gibbsMean ν E (fun x ↦ (X x - M x)*(M x - a)) = 0 at orth
  rw [orth] at hi
  change gibbsMean ν E (fun x ↦ (M x - a)^2) ≤
    2 * (Real.exp (diff ν E X/2) - 1) - (a - center ν E X)^2 - _
  linarith only [hi]

end
end Aperanton.GibbsContrast4D
