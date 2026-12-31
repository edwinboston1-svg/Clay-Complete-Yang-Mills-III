import Aperanton.WilsonAngularCurrentsAtOnePinnedTrial4D

/-!
# A signed correction on one layer of the pinned Wilson law

In CG418 (10)-(11), retain one separating layer in the uncut trial conditional.
Write p and q for its normalized densities. The same exterior score f works
in both laws. The signed density is p - q for minus the likelihood, and
p + s - q for the outer current, where s is the ordinary centered site mass.
The correction has zero integral separately at each end, so only the two
within-law fluctuations of the exterior conditional score occur. The layer
need not be finite or discrete. All integrals below use a single base law.
-/

namespace Aperanton.WilsonSignedCurrentComparisonThroughOneLayer4D

open MeasureTheory
open Aperanton.WilsonAngularCurrentsAtOnePinnedTrial4D

set_option autoImplicit false
noncomputable section

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
variable {μ : Measure Y} [IsProbabilityMeasure μ]
variable {p q r f : Y → ℝ}

theorem intC {g : Y → ℝ} (hg : Continuous g) : Integrable g μ :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def overlap (p q : Y → ℝ) (y : Y) := p y * q y / (p y + q y)

def portion (p q r : Y → ℝ) (y : Y) := p y * r y / (p y + q y)

def shift (μ : Measure Y) (p q r : Y → ℝ) :=
  (∫ y, portion p q r y ∂μ) / ∫ y, overlap p q y ∂μ

def correction (μ : Measure Y) (p q r : Y → ℝ) (y : Y) :=
  portion p q r y - overlap p q y * shift μ p q r

def charge (μ : Measure Y) (p q r : Y → ℝ) :=
  ∫ y, r y ^ 2 / (p y + q y) + overlap p q y * shift μ p q r ^ 2 ∂μ

def spread (μ : Measure Y) (p q f : Y → ℝ) (c d : ℝ) :=
  ∫ y, p y * (f y - c) ^ 2 + q y * (f y - d) ^ 2 ∂μ

def response (μ : Measure Y) (r f : Y → ℝ) := ∫ y, r y * f y ∂μ

/-- Exact excess of a candidate split u over the corrected split.
The multiple of u minus the correction integrates to zero for centered splits. -/
theorem excess {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r t u : ℝ) :
    let w := a*b/(a+b)
    let k := a*r/(a+b) - w*t
    u^2/a + (r-u)^2/b =
      r^2/(a+b) + w*t^2 + (u-k)^2/w - 2*t*(u-k) := by
  dsimp only
  have hab := add_pos ha hb
  field_simp
  ring

theorem correction_zero (μ : Measure Y) [IsProbabilityMeasure μ]
    (hp : Continuous p) (hq : Continuous q) (hr : Continuous r)
    (pa : ∀ y, 0 < p y) (pb : ∀ y, 0 < q y) :
    (∫ y, correction μ p q r y ∂μ) = 0 := by
  have hsum := fun y ↦ (add_pos (pa y) (pb y)).ne'
  have hw : Continuous (overlap p q) := (hp.mul hq).div (hp.add hq) hsum
  have hk : Continuous (portion p q r) := (hp.mul hr).div (hp.add hq) hsum
  have hwpos (y : Y) : 0 < overlap p q y :=
    div_pos (mul_pos (pa y) (pb y)) (add_pos (pa y) (pb y))
  have hw0 : 0 < ∫ y, overlap p q y ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun y ↦ (hwpos y).le) (intC hw)]
    rw [show Function.support (overlap p q) = Set.univ from
      Set.eq_univ_of_forall fun y ↦ (hwpos y).ne', measure_univ]
    exact one_pos
  unfold correction
  erw [integral_sub (intC hk) (intC (hw.mul continuous_const)), integral_mul_const]
  unfold shift
  rw [mul_div_cancel₀ _ hw0.ne', sub_self]

omit [TopologicalSpace Y] [CompactSpace Y] [BorelSpace Y] in
theorem charge_nonneg (μ : Measure Y) (pa : ∀ y, 0 < p y)
    (pb : ∀ y, 0 < q y) (r : Y → ℝ) : 0 ≤ charge μ p q r :=
  integral_nonneg fun y ↦ add_nonneg (div_nonneg (sq_nonneg _) (add_pos (pa y) (pb y)).le)
    (mul_nonneg (div_pos (mul_pos (pa y) (pb y)) (add_pos (pa y) (pb y))).le (sq_nonneg _))

/-- Both terms are centered before using Cauchy. The between-law difference
does not enter the variance on the right. -/
theorem comparison (hp : Continuous p) (hq : Continuous q) (hr : Continuous r)
    (hf : Continuous f) (pa : ∀ y, 0 < p y) (pb : ∀ y, 0 < q y)
    (hz : (∫ y, r y ∂μ) = 0) (c d : ℝ) :
    response μ r f ^ 2 ≤ charge μ p q r * spread μ p q f c d := by
  let t := shift μ p q r
  let k := correction μ p q r
  let A := fun y ↦ r y ^ 2 / (p y + q y) + overlap p q y * t ^ 2
  let B := fun y ↦ r y * f y - r y * d - k y * (c-d)
  let C := fun y ↦ p y * (f y - c) ^ 2 + q y * (f y - d) ^ 2
  have hs := fun y ↦ (add_pos (pa y) (pb y)).ne'
  have hw : Continuous (overlap p q) := (hp.mul hq).div (hp.add hq) hs
  have hk : Continuous k := ((hp.mul hr).div (hp.add hq) hs).sub (hw.mul continuous_const)
  have hA : Continuous A := ((hr.pow 2).div (hp.add hq) hs).add (hw.mul continuous_const)
  have hB : Continuous B :=
    ((hr.mul hf).sub (hr.mul continuous_const)).sub (hk.mul continuous_const)
  have hC : Continuous C := (hp.mul ((hf.sub continuous_const).pow 2)).add
    (hq.mul ((hf.sub continuous_const).pow 2))
  have eqB : (∫ y, B y ∂μ) = response μ r f := by
    have hkz : (∫ y, k y ∂μ) = 0 := correction_zero μ hp hq hr pa pb
    unfold B
    erw [integral_sub (intC ((hr.mul hf).sub (hr.mul continuous_const)))
      (intC (hk.mul continuous_const)),
      integral_sub (intC (hr.mul hf)) (intC (hr.mul continuous_const)),
      integral_mul_const, integral_mul_const, hz, hkz]
    simp only [zero_mul, sub_zero, response]
    rfl
  have pos (s : ℝ) (y : Y) : 0 ≤ A y * (s*s) + B y * (2*s) + C y := by
    have hcost : k y ^ 2 / p y + (r y - k y) ^ 2 / q y = A y := by
      have he := excess (pa y) (pb y) (r y) t (k y)
      change _ = A y + (k y - k y)^2 / overlap p q y - 2*t*(k y-k y) at he
      simpa using he
    rw [← hcost]
    unfold B C
    have aux (a u g : ℝ) (ha : 0 < a) :
        0 ≤ u^2/a*(s*s) + (u*g)*(2*s) + a*g^2 := by
      rw [show u^2/a*(s*s) + (u*g)*(2*s) + a*g^2 = (u*s+a*g)^2/a by
        field_simp
        ring]
      exact div_nonneg (sq_nonneg _) ha.le
    linarith only [aux _ (k y) (f y - c) (pa y), aux _ (r y - k y) (f y - d) (pb y)]
  have hquad (s : ℝ) : 0 ≤ charge μ p q r * (s*s) +
      2 * response μ r f * s + spread μ p q f c d := by
    have hi : 0 ≤ ∫ y, A y * (s*s) + B y * (2*s) + C y ∂μ := integral_nonneg (pos s)
    erw [integral_add (intC ((hA.mul continuous_const).add (hB.mul continuous_const))) (intC hC),
      integral_add (intC (hA.mul continuous_const)) (intC (hB.mul continuous_const)),
      integral_mul_const, integral_mul_const, eqB] at hi
    rw [show 2 * response μ r f * s = response μ r f * (2*s) by ring]
    exact hi
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  linarith only [hd]

/-- The numerator identity for the likelihood and the *subtracted* site.
Inputs to this equality are ordinary and tilted layer integrals.
Here s is centered under the ordinary trial conditional. -/
theorem project {a b x da db dx : ℝ} {s : Y → ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : Continuous p) (hq : Continuous q) (hs : Continuous s) (hf : Continuous f)
    (h₀ : response μ p f = da / a) (h₁ : response μ q f = db / b)
    (hX : response μ s f = dx / a - x / a * (da / a)) :
    response μ (fun y ↦ p y - q y) f = -(likeCurrent a b da db / (a^2*b)) ∧
    response μ (fun y ↦ p y + s y - q y) f = signedCurrent a b x da db dx / (a^2*b) := by
  unfold response at *
  constructor
  · simp only [sub_mul]
    erw [integral_sub (intC (hp.mul hf)) (intC (hq.mul hf)), h₀, h₁]
    unfold likeCurrent
    field_simp
    ring
  simp only [sub_mul, add_mul]
  erw [integral_sub (intC ((hp.mul hf).add (hs.mul hf))) (intC (hq.mul hf)),
    integral_add (intC (hp.mul hf)) (intC (hs.mul hf)), h₀, h₁, hX]
  unfold signedCurrent likeCurrent
  field_simp
  ring

/-- The same three projected force coordinates are used for both currents.
The charge for the second current contains the signed cross term already. -/
theorem both_currents {a b x : ℝ} {da db dx : Fin 3 → ℝ} {s : Y → ℝ}
    {F : Fin 3 → Y → ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : Continuous p) (hq : Continuous q) (hs : Continuous s) (hf : ∀ i, Continuous (F i))
    (pa : ∀ y, 0 < p y) (pb : ∀ y, 0 < q y)
    (np : (∫ y, p y ∂μ) = 1) (nq : (∫ y, q y ∂μ) = 1) (ns : (∫ y, s y ∂μ) = 0)
    (h₀ : ∀ i, response μ p (F i) = da i / a) (h₁ : ∀ i, response μ q (F i) = db i / b)
    (hX : ∀ i, response μ s (F i) = dx i / a - x / a * (da i / a)) :
    let V := ∑ i, spread μ p q (F i) (da i / a) (db i / b)
    (∑ i, (likeCurrent a b (da i) (db i) / (a^2*b))^2) ≤
      charge μ p q (fun y ↦ p y - q y) * V ∧
    (∑ i, (signedCurrent a b x (da i) (db i) (dx i) / (a^2*b))^2) ≤
      charge μ p q (fun y ↦ p y + s y - q y) * V := by
  intro V
  have he (i) := project ha hb hp hq hs (hf i) (h₀ i) (h₁ i) (hX i)
  constructor
  · unfold V
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hz : (∫ y, p y - q y ∂μ) = 0 := by
      erw [integral_sub (intC hp) (intC hq), np, nq, sub_self]
    have hu := comparison (r := fun y ↦ p y - q y) hp hq (hp.sub hq)
      (hf i) pa pb hz (da i / a) (db i / b)
    erw [(he i).1, neg_sq] at hu
    exact hu
  unfold V
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hz : (∫ y, p y + s y - q y ∂μ) = 0 := by
    erw [integral_sub (intC (hp.add hs)) (intC hq), integral_add (intC hp) (intC hs),
      np, nq, ns, add_zero, sub_self]
  rw [← (he i).2]
  exact comparison hp hq ((hp.add hs).sub hq) (hf i) pa pb hz (da i / a) (db i / b)

/-- CG418 (11) at one and the same trial in one invariant frame. -/
theorem signed_square (a b x : ℝ) (da db dx : Fin 3 → ℝ) :
    (∑ i, signedCurrent a b x (da i) (db i) (dx i) ^ 2) =
      (∑ i, (b * (a * dx i - x * da i)) ^ 2) +
      (∑ i, likeCurrent a b (da i) (db i) ^ 2) -
      2 * ∑ i, b * (a * dx i - x * da i) * likeCurrent a b (da i) (db i) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by unfold signedCurrent; ring

end
end Aperanton.WilsonSignedCurrentComparisonThroughOneLayer4D
