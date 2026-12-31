import Aperanton.FirstAndSecondCharacterResponseOfConditionalWilsonTransports4D
import Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite test above and below the flagged single-link prediction

At a fixed prefix k is the original normalized row and h is a relative
polynomial approximation. A common scalar on a small cell and a finite
geometric sum give a polynomial test of the quotient. Test the centered
numerator against the original predictive law throughout. The scalar
flagged mean need not vanish. All statements allow arbitrary latent
probability measures. No estimate of the retained moments is asserted.
-/

namespace Aperanton.PredictiveAngular4D

open MeasureTheory
noncomputable section
set_option autoImplicit false

def scale (t y : ℝ) (n : ℕ) : ℝ := t * ∑ i ∈ Finset.range n, (1 - t*y)^i

theorem scale_error {t y : ℝ} (ht : |1 - t * y| ≤ 1 / 2) (n : ℕ) :
    |1 - scale t y n * y| ≤ (1/2 : ℝ)^n := by
  have h := geom_sum_mul_neg (1 - t*y) n
  rw [sub_sub_cancel] at h
  rw [show 1 - scale t y n * y = (1 - t*y)^n by
    unfold scale
    linear_combination -h, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ht _

/-- Control the entire mismatch before integrating signed coefficients.
The same original predictive divisor is used for every latent value. -/
theorem joint_error {x y k h b ε δ : ℝ}
    (hx : 0 < x) (hk : 0 ≤ k) (he : 0 ≤ ε) (he' : ε ≤ 1 / 4)
    (_hd : 0 ≤ δ) (hd' : δ ≤ 1 / 2) (hy : |y - x| ≤ ε * x)
    (hh : |h - k| ≤ ε * k) (hb : |1 - b * y| ≤ δ) :
    |k - x*b*h| ≤ (δ + 4*ε)*k := by
  have hl : 3/4*x ≤ y := by
    linarith only [(abs_le.mp hy).1, mul_le_mul_of_nonneg_right he' hx.le]
  have hp : 0 < y := lt_of_lt_of_le (by positivity) hl
  have hb' : 0 ≤ b := nonneg_of_mul_nonneg_left
    (by linarith only [(abs_le.mp hb).2, hd'] : 0 ≤ b*y) hp
  have hu : b*x ≤ 2 := by
    linarith only [mul_le_mul_of_nonneg_left hl hb', (abs_le.mp hb).1, hd']
  have hux : b*(ε*x)*k ≤ 2*ε*k :=
    (show b*(ε*x)*k = b*x*(ε*k) by ring).le.trans
      ((mul_le_mul_of_nonneg_right hu (mul_nonneg he hk)).trans_eq (by ring))
  calc
    _ = |(1-b*y)*k + b*(y-x)*k - x*b*(h-k)| := by congr 1; ring
    _ ≤ |(1-b*y)*k| + |b*(y-x)*k| + |x*b*(h-k)| :=
      (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ δ*k + b*(ε*x)*k + x*b*(ε*k) := by
      simp only [abs_mul, abs_of_nonneg hk, abs_of_nonneg hb', abs_of_pos hx]
      gcongr
    _ ≤ _ := by linarith only [hux]

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
  {k h a : Z → ℝ}

/-- Young's inequality with one shared signed test. No maximum likelihood
ratio enters the estimate. -/
theorem posterior_square {x b d : ℝ} (hx : 0 < x)
    (hm : ∫ z, k z ∂ν = x) (hk : ∀ z, 0 ≤ k z)
    (ik : Integrable k ν) (ia : Integrable (fun z ↦ a z * k z) ν)
    (ih : Integrable (fun z ↦ a z * h z) ν)
    (isq : Integrable (fun z ↦ a z ^ 2 * k z) ν)
    (he : ∀ z, |k z - x * b * h z| ≤ d * k z) :
    x * ((∫ z, a z * k z ∂ν)/x - b * ∫ z, a z * h z ∂ν)^2 ≤
      d^2 * ∫ z, a z ^ 2 * k z ∂ν := by
  let w := (∫ z, a z * k z ∂ν)/x - b * ∫ z, a z * h z ∂ν
  have hw : w*x = (∫ z, a z * k z ∂ν) - x*b * ∫ z, a z * h z ∂ν := by
    unfold w
    rw [sub_mul, div_mul_cancel₀ _ hx.ne']
    ring
  have hpt (z : Z) :
      2*w*(a z*k z - x*b*(a z*h z)) ≤ d^2*(a z^2*k z) + w^2*k z := by
    calc
      _ = 2*(w*a z)*(k z - x*b*h z) := by ring
      _ ≤ 2 * |w*a z| * (d*k z) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left (he z) (by positivity)
      _ ≤ _ := by
        rw [abs_mul]
        have h0 := mul_nonneg (sq_nonneg (|w| - d*|a z|)) (hk z)
        rw [sub_sq, mul_pow, sq_abs, sq_abs] at h0
        linarith only [h0]
  have hi := integral_mono
    ((ia.sub (ih.const_mul (x*b))).const_mul (2*w))
    ((isq.const_mul (d^2)).add (ik.const_mul (w^2))) hpt
  change (∫ z, 2*w*(a z*k z - x*b*(a z*h z)) ∂ν) ≤
    ∫ z, d^2*(a z^2*k z) + w^2*k z ∂ν at hi
  simp only [integral_const_mul, integral_sub ia (ih.const_mul (x*b)),
    integral_add (isq.const_mul (d^2)) (ik.const_mul (w^2)), hm, ← hw] at hi
  change x*w^2 ≤ _
  linarith only [hi]

def localRow (w v Z : ℝ) (m : ℕ) : ℝ :=
  Real.exp v * (∑ i ∈ Finset.range m, (w - v) ^ i / (i.factorial : ℝ)) / Z

theorem local_error {m : ℕ} (hm : 0 < m) {w v Z : ℝ} (hz : 0 < Z)
    (hw : |w - v| ≤ 1 / 4) :
    |localRow w v Z m - Real.exp w / Z| ≤ 3 * (1 / 4 : ℝ) ^ m * (Real.exp w / Z) := by
  have h := Real.exp_bound (hw.trans (by norm_num : (1:ℝ)/4 ≤ 1)) hm
  have hf : (1:ℝ) ≤ m.factorial := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.factorial_pos m))
  have hn : (1:ℝ) ≤ m := by exact_mod_cast (Nat.succ_le_of_lt hm)
  have hc : (m.succ:ℝ) / (m.factorial * (m:ℝ)) ≤ 2 := by
    rw [div_le_iff₀ (by positivity), Nat.cast_succ]
    linarith only [hn, mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg (α := ℝ) m)]
  have h₁ := h.trans (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hw m) hc
    (by positivity) (by positivity))
  have h₂ : 2 ≤ 3 * Real.exp (w-v) := by
    linarith only [(abs_le.mp hw).1, Real.add_one_le_exp (w-v)]
  have hs : Real.exp w = Real.exp v * Real.exp (w-v) := by
    rw [← Real.exp_add, show v + (w-v) = w by ring]
  unfold localRow
  rw [hs, ← sub_div, abs_div, abs_of_pos hz, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos v),
    abs_sub_comm, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hz.le
  refine (mul_le_mul_of_nonneg_left (h₁.trans
    (mul_le_mul_of_nonneg_left h₂ (by positivity))) (Real.exp_pos v).le).trans_eq ?_
  ring

theorem three_terms {m : ℕ} (hm : 3 ≤ m) : 3 * (1 / 4 : ℝ) ^ m ≤ 1 / 16 := by
  have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) hm
  linarith only [h]

section Wilson

open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Su2OneLinkSharpRow4D (stapleEnergy class_comm chi_conj_all)
open Aperanton.FirstAndSecondCharacterResponseOfConditionalWilsonTransports4D (staple_pole)
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D
  (quat norm_quat)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D
  (charPlaq_mul_inv)

/-- The coefficient on the original full trace. All six incident
staples are incorporated before the displacement is measured. -/
theorem star_lipschitz {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, 2 ≤ N i)
    (U : Link4D N → SU2Group) (e : Link4D N) (β : ℝ) (q q₀ : SU2Group) :
    |β * stapleEnergy (charPlaq SU2Group su2FundRep) U e q -
      β * stapleEnergy (charPlaq SU2Group su2FundRep) U e q₀| ≤
      12 * |β| * ‖quat q - quat q₀‖ := by
  obtain ⟨r,v,hr,hu,hv⟩ := staple_pole hN U e
  have hh (g : SU2Group) : stapleEnergy (charPlaq SU2Group su2FundRep) U e g =
      r * (2 * inner ℝ (quat g) (quat v⁻¹)) := by
    rw [hv, class_comm chi_conj_all v g, ← charPlaq_mul_inv, inv_inv]
  rw [hh, hh, ← mul_sub, ← mul_sub, ← mul_sub, ← inner_sub_left, abs_mul, abs_mul,
    abs_mul, abs_of_nonneg hr, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h := abs_real_inner_le_norm (quat q - quat q₀) (quat v⁻¹)
  rw [norm_quat, mul_one] at h
  calc
    _ ≤ |β| * (6 * (2 * ‖quat q - quat q₀‖)) := by gcongr
    _ = _ := by ring

end Wilson

/-- A positive common latent mixture preserves the row comparison,
including the separately normalized approximation. -/
theorem cell_scale {w w₀ Z₀ : Z → ℝ} {ε : ℝ}
    (he : ε ≤ 1 / 16) (hz : ∀ z, 0 < Z₀ z)
    (hw : ∀ z, |w z - w₀ z| ≤ 1 / 4)
    (hrel : ∀ z, |h z - Real.exp (w z) / Z₀ z| ≤ ε * (Real.exp (w z) / Z₀ z))
    (ih : Integrable h ν)
    (ik : Integrable (fun z ↦ Real.exp (w₀ z) / Z₀ z) ν)
    (hp : 0 < ∫ z, Real.exp (w₀ z) / Z₀ z ∂ν) :
    |1 - (∫ z, Real.exp (w₀ z) / Z₀ z ∂ν)⁻¹ * (∫ z, h z ∂ν)| ≤ 5 / 12 := by
  have lo (x y : ℝ) (hd : y - x ≤ 1/4) : 3/4 * Real.exp y ≤ Real.exp x := by
    have he' : 3/4 ≤ Real.exp (x-y) :=
      le_trans (by linarith only [hd]) (Real.add_one_le_exp _)
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at he'
    exact he'
  let g := fun z ↦ Real.exp (w₀ z) / Z₀ z
  have hx (z : Z) : 7/12 * g z ≤ h z ∧ h z ≤ 17/12 * g z := by
    have hl := div_le_div_of_nonneg_right (lo (w z) (w₀ z)
      (by linarith only [(abs_le.mp (hw z)).1])) (hz z).le
    have hu := div_le_div_of_nonneg_right (lo _ _ (abs_le.mp (hw z)).2) (hz z).le
    rw [mul_div_assoc] at hl hu
    have ht := mul_le_mul_of_nonneg_right he (div_pos (Real.exp_pos (w z)) (hz z)).le
    have h0 := (div_pos (Real.exp_pos (w₀ z)) (hz z)).le
    unfold g
    obtain ⟨hl', hu'⟩ := abs_le.mp (hrel z)
    constructor <;> linarith only [hl, hu, ht, h0, hl', hu']
  have h1 := integral_mono (ik.const_mul (7/12)) ih fun z ↦ (hx z).1
  have h2 := integral_mono ih (ik.const_mul (17/12)) fun z ↦ (hx z).2
  rw [integral_const_mul] at h1 h2
  rw [mul_comm _ (∫ z, h z ∂ν), ← div_eq_mul_inv]
  exact abs_le.mpr ⟨by linarith only [(div_le_iff₀ hp).mpr h2],
    by linarith only [(le_div_iff₀ hp).mpr h1]⟩

theorem finite_quotient {t ε : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (he : 0 ≤ ε) (he' : ε ≤ 1 / 4) (hk : ∀ z, 0 ≤ k z)
    (hp : 0 < ∫ z, k z ∂ν)
    (ik : Integrable k ν) (ij : Integrable h ν)
    (ia : Integrable (fun z ↦ a z * k z) ν)
    (ih : Integrable (fun z ↦ a z * h z) ν)
    (isq : Integrable (fun z ↦ a z ^ 2 * k z) ν)
    (hr : ∀ z, |h z - k z| ≤ ε * k z)
    (hc : |1 - t * (∫ z, h z ∂ν)| ≤ 1 / 2) :
    let p := ∫ z, k z ∂ν
    let u := (∫ z, a z*k z ∂ν) / p
    let v := scale t (∫ z, h z ∂ν) n * ∫ z, a z*h z ∂ν
    p * (u - v)^2 ≤ ((1/2 : ℝ)^n + 4*ε)^2 * ∫ z, a z^2*k z ∂ν := by
  have hy : |(∫ z, h z ∂ν) - ∫ z, k z ∂ν| ≤ ε*(∫ z, k z ∂ν) := by
    rw [← integral_sub ij ik, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono (ij.sub ik).abs
      (ik.const_mul ε) hr)
  have hd : (1/2 : ℝ)^n ≤ 1/2 := by
    simpa only [pow_one] using pow_le_pow_of_le_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hn
  exact posterior_square hp rfl hk ik ia ih isq fun z ↦
    joint_error hp (hk z) he he' (by positivity) hd hy (hr z) (scale_error hc n)

variable {Q : Type*} [MeasurableSpace Q] {μ : Measure Q} {p u v : Q → ℝ}

/-- The flag mean is a separate scalar before taking the innovation. -/
theorem flagged_mean {m : ℝ} (hn : ∫ q, p q ∂μ = 1)
    (hm : ∫ q, p q * u q ∂μ = m) (ip : Integrable p μ)
    (iu : Integrable (fun q ↦ p q * u q) μ)
    (iv : Integrable (fun q ↦ p q * u q ^ 2) μ) :
    (∫ q, p q * u q ^ 2 ∂μ) = m^2 + ∫ q, p q * (u q - m)^2 ∂μ := by
  have h : (fun q ↦ p q * (u q - m)^2) =
      fun q ↦ p q * u q ^ 2 - 2*m*(p q * u q) + m^2*p q := by
    ext q
    ring
  have hs : Integrable (fun q ↦ p q * u q ^ 2 - 2*m*(p q * u q)) μ :=
    iv.sub (iu.const_mul (2*m))
  rw [h, integral_add hs (ip.const_mul (m^2)),
    integral_sub iv (iu.const_mul (2*m)), integral_const_mul, integral_const_mul, hn, hm]
  ring

/-- Test the original quotient against any approximant. The gap above
the resulting signed test is exactly its weighted residual. -/
theorem dual_test
    (iu : Integrable (fun q ↦ p q * u q ^ 2) μ)
    (iv : Integrable (fun q ↦ p q * v q ^ 2) μ)
    (ic : Integrable (fun q ↦ p q * u q * v q) μ) :
    (∫ q, p q * u q ^ 2 ∂μ) =
      (2*(∫ q, p q * u q * v q ∂μ) - ∫ q, p q * v q ^ 2 ∂μ) +
        ∫ q, p q * (u q - v q)^2 ∂μ := by
  have h : (fun q ↦ p q * (u q - v q)^2) =
      fun q ↦ p q * u q ^ 2 - 2*(p q * u q * v q) + p q * v q ^ 2 := by
    ext q
    ring
  have hs : Integrable (fun q ↦ p q * u q ^ 2 - 2*(p q * u q * v q)) μ :=
    iu.sub (ic.const_mul 2)
  rw [h, integral_add hs iv, integral_sub iu (ic.const_mul 2),
    integral_const_mul]
  ring

def readout (ν : Measure Z) (a k : Z → ℝ) := (∫ z, a z * k z ∂ν) / (∫ z, k z ∂ν)

def finiteTest (ν : Measure Z) (a h : Z → ℝ) (t : ℝ) (n : ℕ) :=
  scale t (∫ z, h z ∂ν) n * ∫ z, a z * h z ∂ν

/-- The original denominator is retained all the way through integration.
The integrability assumptions allow discontinuous flags and cells. -/
theorem retained {K J A : Q → Z → ℝ} {t : Q → ℝ}
    {ε : ℝ} {n : ℕ} (hn : 1 ≤ n) (he : 0 ≤ ε) (he' : ε ≤ 1 / 4)
    (hk : ∀ q z, 0 ≤ K q z) (hp : ∀ q, 0 < ∫ z, K q z ∂ν)
    (ik : ∀ q, Integrable (K q) ν) (ij : ∀ q, Integrable (J q) ν)
    (ia : ∀ q, Integrable (fun z ↦ A q z * K q z) ν)
    (ih : ∀ q, Integrable (fun z ↦ A q z * J q z) ν)
    (isq : ∀ q, Integrable (fun z ↦ A q z ^ 2 * K q z) ν)
    (hr : ∀ q z, |J q z - K q z| ≤ ε * K q z)
    (hc : ∀ q, |1 - t q * (∫ z, J q z ∂ν)| ≤ 1 / 2)
    (ep : ∀ q, p q = ∫ z, K q z ∂ν) (eu : ∀ q, u q = readout ν (A q) (K q))
    (ev : ∀ q, v q = finiteTest ν (A q) (J q) (t q) n)
    (iu : Integrable (fun q ↦ p q * u q ^ 2) μ)
    (iv : Integrable (fun q ↦ p q * v q ^ 2) μ)
    (ic : Integrable (fun q ↦ p q * u q * v q) μ)
    (it : Integrable (fun q ↦ ∫ z, A q z ^ 2 * K q z ∂ν) μ) :
    let price := ∫ q, p q * u q ^ 2 ∂μ
    let test := 2*(∫ q, p q * u q * v q ∂μ) - ∫ q, p q * v q ^ 2 ∂μ
    test ≤ price ∧ price ≤ test +
      ((1/2 : ℝ)^n + 4*ε)^2 * ∫ q, ∫ z, A q z^2*K q z ∂ν ∂μ := by
  dsimp only
  rw [dual_test iu iv ic]
  constructor
  · exact le_add_of_nonneg_right (integral_nonneg fun q ↦
      mul_nonneg (by rw [ep]; exact (hp q).le) (sq_nonneg _))
  refine add_le_add le_rfl ?_
  have hi : Integrable (fun q ↦ p q * (u q - v q)^2) μ := by
    convert (iu.sub (ic.const_mul 2)).add iv using 1
    ext q
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [← integral_const_mul]
  refine integral_mono hi (it.const_mul _) fun q ↦ ?_
  rw [ep, eu, ev]
  exact finite_quotient hn he he' (hk q) (hp q) (ik q) (ij q) (ia q) (ih q)
    (isq q) (hr q) (hc q)

end
end Aperanton.PredictiveAngular4D
