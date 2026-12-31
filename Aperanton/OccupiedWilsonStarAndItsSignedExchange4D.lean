/-
  The occupation of one SU(2) Wilson star. The Haar measure of ALL links, including
  the marked link, is kept. The Boltzmann factor of the six faces is removed once.
  Their joint even coefficients are divided by the original box partition function.
  A central link flip computes both complete sums. The discarded two-law determinant
  is bounded after its signs are combined. No hypothesis on exterior independence.
-/
import Aperanton.DefectSlopeLocalShift4D
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

set_option linter.style.header false
set_option linter.style.setOption false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.WilsonTimeSymmetries4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.Psychrotes Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LinkForceSchwingerDyson4D
open MeasureTheory Finset

namespace Aperanton.OccupiedWilsonStar4D
noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "hχ" => continuous_charPlaq SU2Group su2FundRep
local notation "E" => ymExpect4D SU2Group χ

/-- The argument includes the raw action coupling, with no division of the trace by two. -/
def coeff (j : ℕ) (x : ℝ) : ℝ := x ^ (2 * j) / (Nat.factorial (2 * j) : ℝ)

lemma coeff_nn (j : ℕ) (x : ℝ) : 0 ≤ coeff j x := by
  unfold coeff
  rw [pow_mul]
  positivity

lemma coeff_four (j : ℕ) (x : ℝ) : coeff j (4 * x) = 16 ^ j * coeff j x := by
  unfold coeff
  rw [mul_pow, pow_mul (4 : ℝ), mul_div_assoc]
  norm_num

lemma sum_first (x : ℝ) :
    HasSum (fun j : ℕ ↦ (j : ℝ) * coeff j x) (x / 2 * Real.sinh x) := by
  rw [← hasSum_nat_add_iff' 1, sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  refine ((Real.hasSum_sinh x).mul_left (x / 2)).congr_fun fun j ↦ ?_
  unfold coeff
  rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega,
    Nat.factorial_succ (2 * j + 1), pow_succ x (2 * j + 1)]
  push_cast
  have h : (0 : ℝ) < (Nat.factorial (2 * j + 1) : ℝ) := by positivity
  field_simp
  ring

/-- A tail estimate for both the occupation and its size bias. -/
lemma scaled_tail {f : ℕ → ℝ} {a b : ℝ} (hf : ∀ j, 0 ≤ f j)
    (ha : HasSum f a) (hb : HasSum (fun j ↦ 16 ^ j * f j) b) (k : ℕ) :
    0 ≤ a - ∑ j ∈ range k, f j ∧
    16 ^ k * (a - ∑ j ∈ range k, f j) ≤ b := by
  have ht := (hasSum_nat_add_iff' k).mpr ha
  have hu := (hasSum_nat_add_iff' k).mpr hb
  refine ⟨hasSum_le (fun i ↦ hf (i + k)) hasSum_zero ht, ?_⟩
  refine le_trans (hasSum_le ?_ (ht.mul_left (16 ^ k)) hu) (sub_le_self _ ?_)
  · intro i
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 16) (Nat.le_add_left k i)) (hf _)
  · exact sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (hf j)

private lemma cosh_four {x t : ℝ} (hx : |x| ≤ 12 * t) :
    Real.cosh (4 * x) ≤ Real.exp (36 * t) * Real.cosh x := by
  obtain ⟨hl, hr⟩ := abs_le.mp hx
  rw [Real.cosh_eq, Real.cosh_eq, ← mul_div_assoc, mul_add, ← Real.exp_add, ← Real.exp_add]
  exact div_le_div_of_nonneg_right
    (add_le_add (Real.exp_le_exp.mpr (by linarith)) (Real.exp_le_exp.mpr (by linarith)))
    (by norm_num)

private lemma first_four {x t : ℝ} (hx : |x| ≤ 12 * t) :
    4 * x / 2 * Real.sinh (4 * x) ≤ (24 * t * Real.exp (36 * t)) * Real.cosh x := by
  have hs : |Real.sinh (4 * x)| ≤ Real.cosh (4 * x) := by
    rw [Real.sinh_eq, Real.cosh_eq, abs_le]
    constructor <;> linarith [Real.exp_pos (4 * x), Real.exp_pos (-(4 * x))]
  have hm : |4 * x / 2| ≤ 24 * t := by
    rw [abs_div, abs_mul]
    norm_num
    linarith
  refine (le_abs_self _).trans ?_
  rw [abs_mul, mul_assoc (24 * t)]
  exact mul_le_mul hm (hs.trans (cosh_four hx)) (abs_nonneg _) ((abs_nonneg _).trans hm)

section Box

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

def arg (t : ℝ) (e : Link4D N) (U : Link4D N → SU2Group) : ℝ := t * stapleSum e U

lemma cont_arg (t : ℝ) (e : Link4D N) : Continuous (arg t e) :=
  continuous_const.mul (continuous_stapleSum e)

/-- A linear functional of the *deleted* action, retaining the original denominator. -/
def deleted (t : ℝ) (e : Link4D N) (f : ℝ → ℝ) : ℝ :=
  E t N (fun U ↦ Real.exp (-(arg t e U)) * f (arg t e U))

def occupied (t : ℝ) (e : Link4D N) (j : ℕ) : ℝ := deleted t e (coeff j)

theorem occupied_raw (t : ℝ) (e : Link4D N) (j : ℕ) :
    occupied t e j =
      (∫ U : Link4D N → SU2Group,
        Real.exp (wilsonAction4D χ t U - t * stapleSum e U) *
          coeff j (t * stapleSum e U) ∂linkHaar4D SU2Group N) /
        wilsonPartition4D SU2Group χ t N := by
  unfold occupied deleted ymExpect4D wilsonBoltzmann4D arg
  simp only [sub_eq_add_neg, Real.exp_add, mul_assoc]

lemma occupied_nn (t : ℝ) (e : Link4D N) (j : ℕ) : 0 ≤ occupied t e j :=
  ymExpect4D_nonneg SU2Group hχ t N fun _ ↦
    mul_nonneg (Real.exp_pos _).le (coeff_nn _ _)

lemma deleted_add (t : ℝ) (e : Link4D N) {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) :
    deleted t e (fun x ↦ f x + g x) = deleted t e f + deleted t e g := by
  unfold deleted
  simp only [mul_add]
  exact ymExpect4D_add SU2Group hχ t N
    ((Real.continuous_exp.comp (cont_arg t e).neg).mul (hf.comp (cont_arg t e)))
    ((Real.continuous_exp.comp (cont_arg t e).neg).mul (hg.comp (cont_arg t e)))

lemma deleted_scale (t : ℝ) (e : Link4D N) (c : ℝ) (f : ℝ → ℝ) :
    deleted t e (fun x ↦ c * f x) = c * deleted t e f := by
  unfold deleted
  rw [← ymExpect4D_const_mul]
  simp only [mul_left_comm (Real.exp _) c]

/-- Reflection of just the marked link, with the exact Wilson change of weight. -/
theorem deleted_flip (hN : ∀ μ, 2 ≤ N μ) (t : ℝ) (e : Link4D N)
    {f : ℝ → ℝ} (hf : Continuous f) :
    deleted t e (fun x ↦ f (-x)) = deleted t e f := by
  have hF : Continuous (fun U ↦ Real.exp (-(arg t e U)) * f (arg t e U)) :=
    (Real.continuous_exp.comp (cont_arg t e).neg).mul (hf.comp (cont_arg t e))
  unfold deleted
  refine Eq.trans ?_
    (ymExpect4D_linkMul_schwingerDyson SU2Group hχ t e (su2DiagRot Real.pi) hF).1
  congr 1
  funext U
  have hrot : stapleSum e (linkMul e (su2DiagRot Real.pi) U) = -stapleSum e U := by
    simp [stapleSum_rot hN, Real.cos_pi, Real.sin_pi]
  have hdelta : linkMulDeltaAction χ t e (su2DiagRot Real.pi) U = -2 * arg t e U := by
    unfold linkMulDeltaAction
    rw [sum_sub_distrib]
    change t * (stapleSum e (linkMul e (su2DiagRot Real.pi) U) - stapleSum e U) = _
    rw [hrot, arg]
    ring
  have hx : arg t e (linkMul e (su2DiagRot Real.pi) U) = -arg t e U := by
    simp [arg, hrot]
  dsimp only
  rw [hx, hdelta, mul_right_comm (Real.exp _), ← Real.exp_add]
  ring_nf

/-- Even projection inside the deleted functional. -/
lemma even_projection (hN : ∀ μ, 2 ≤ N μ) (t : ℝ) (e : Link4D N)
    {g : ℝ → ℝ} (hg : Continuous g) :
    deleted t e (fun x ↦ (1 / 2) * (g x + g (-x))) = deleted t e g := by
  have hn : Continuous (fun x ↦ g (-x)) := hg.comp continuous_id.neg
  rw [deleted_scale, deleted_add t e hg hn, deleted_flip hN t e hg]
  ring

theorem mass_complete (hN : ∀ μ, 2 ≤ N μ) (t : ℝ) (e : Link4D N) :
    deleted t e Real.cosh = 1 := by
  rw [show Real.cosh = fun x ↦ (1 / 2 : ℝ) * (Real.exp x + Real.exp (-x)) by
    funext x; rw [Real.cosh_eq]; ring, even_projection hN t e Real.continuous_exp]
  unfold deleted
  simp only [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  exact ymExpect4D_one SU2Group hχ t N

def mean (t : ℝ) (e : Link4D N) : ℝ := t / 2 * E t N (stapleSum e)

theorem first_complete (hN : ∀ μ, 2 ≤ N μ) (t : ℝ) (e : Link4D N) :
    deleted t e (fun x ↦ x / 2 * Real.sinh x) = mean t e := by
  let g : ℝ → ℝ := fun x ↦ Real.exp x * (x / 2)
  have hg : Continuous g := by unfold g; fun_prop
  rw [show (fun x : ℝ ↦ x / 2 * Real.sinh x) = fun x ↦ (1 / 2) * (g x + g (-x)) by
    funext x; unfold g; rw [Real.sinh_eq]; ring, even_projection hN t e hg]
  unfold deleted g mean
  simp only [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [← ymExpect4D_const_mul]
  congr 1
  funext U
  unfold arg
  ring

lemma deleted_sum (t : ℝ) (e : Link4D N) (k : ℕ) (w : ℕ → ℝ) :
    deleted t e (fun x ↦ ∑ j ∈ range k, w j * coeff j x) =
      ∑ j ∈ range k, w j * occupied t e j := by
  have hj (j : ℕ) : Continuous (fun x ↦ w j * coeff j x) := by unfold coeff; fun_prop
  unfold deleted
  simp only [mul_sum]
  rw [Aperanton.Peristrophe.ymExpect4D_sum hχ t (range k)
    (fun j U ↦ Real.exp (-(arg t e U)) * (w j * coeff j (arg t e U)))
    (fun j _ ↦ (Real.continuous_exp.comp (cont_arg t e).neg).mul ((hj j).comp (cont_arg t e)))]
  exact sum_congr rfl fun j _ ↦ deleted_scale t e (w j) (coeff j)

/-- No interchange of an infinite sum and a Gibbs integral is needed. -/
lemma deleted_tail (hN : ∀ μ, 2 ≤ N μ) {t : ℝ} (ht : 0 ≤ t) (e : Link4D N)
    (k : ℕ) (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) {g : ℝ → ℝ} (hg : Continuous g)
    (hs : ∀ x, HasSum (fun j ↦ w j * coeff j x) (g x))
    {C : ℝ} (hc : ∀ x, |x| ≤ 12 * t → g (4 * x) ≤ C * Real.cosh x) :
    0 ≤ deleted t e g - ∑ j ∈ range k, w j * occupied t e j ∧
    16 ^ k * (deleted t e g - ∑ j ∈ range k, w j * occupied t e j) ≤ C := by
  let p : ℝ → ℝ := fun x ↦ ∑ j ∈ range k, w j * coeff j x
  have hj (j : ℕ) : Continuous (fun x ↦ w j * coeff j x) := by unfold coeff; fun_prop
  have hp : Continuous p := continuous_finsetSum _ fun j _ ↦ hj j
  have hq : deleted t e p = ∑ j ∈ range k, w j * occupied t e j := deleted_sum t e k w
  have htail (x : ℝ) : 0 ≤ g x - p x ∧ 16 ^ k * (g x - p x) ≤ g (4 * x) := by
    refine scaled_tail (fun j ↦ mul_nonneg (hw j) (coeff_nn _ x)) (hs x) ?_ k
    simpa only [coeff_four, mul_left_comm (w _) ((16 : ℝ) ^ _)] using hs (4 * x)
  let d : ℝ → ℝ := fun x ↦ g x - p x
  have hd : Continuous d := hg.sub hp
  have he : deleted t e g - deleted t e p = deleted t e d := by
    unfold deleted d
    simp only [mul_sub]
    exact (ymExpect4D_sub SU2Group hχ t N
      ((Real.continuous_exp.comp (cont_arg t e).neg).mul (hg.comp (cont_arg t e)))
      ((Real.continuous_exp.comp (cont_arg t e).neg).mul (hp.comp (cont_arg t e)))).symm
  rw [← hq, he]
  refine ⟨ymExpect4D_nonneg SU2Group hχ t N
    (fun U ↦ mul_nonneg (Real.exp_pos _).le (htail _).1), ?_⟩
  calc
    _ = deleted t e (fun x ↦ 16 ^ k * d x) := (deleted_scale ..).symm
    _ ≤ deleted t e (fun x ↦ C * Real.cosh x) := by
      refine ymExpect4D_mono SU2Group hχ t N
        ((Real.continuous_exp.comp (cont_arg t e).neg).mul
          (continuous_const.mul (hd.comp (cont_arg t e))))
        ((Real.continuous_exp.comp (cont_arg t e).neg).mul
          (continuous_const.mul (Real.continuous_cosh.comp (cont_arg t e)))) ?_
      intro U
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      refine (htail (arg t e U)).2.trans (hc _ ?_)
      rw [arg, abs_mul, abs_of_nonneg ht, mul_comm (12 : ℝ)]
      exact mul_le_mul_of_nonneg_left (abs_stapleSum_le hN e U) ht
    _ = C := by rw [deleted_scale, mass_complete hN, mul_one]

def mass (k : ℕ) (p : ℕ → ℝ) := ∑ j ∈ range k, p j
def first (k : ℕ) (p : ℕ → ℝ) := ∑ j ∈ range k, (j : ℝ) * p j

theorem mass_tail (hN : ∀ μ, 2 ≤ N μ) {t : ℝ} (ht : 0 ≤ t) (e : Link4D N) (k : ℕ) :
    0 ≤ 1 - mass k (occupied t e) ∧
    16 ^ k * (1 - mass k (occupied t e)) ≤ Real.exp (36 * t) := by
  have h := deleted_tail hN ht e k (fun _ ↦ 1) (fun _ ↦ zero_le_one) Real.continuous_cosh
    (fun x ↦ by simpa [coeff] using Real.hasSum_cosh x) (fun _ hx ↦ cosh_four hx)
  simpa only [one_mul, mass_complete hN, mass] using h

theorem first_tail (hN : ∀ μ, 2 ≤ N μ) {t : ℝ} (ht : 0 ≤ t) (e : Link4D N) (k : ℕ) :
    0 ≤ mean t e - first k (occupied t e) ∧
    16 ^ k * (mean t e - first k (occupied t e)) ≤ 24 * t * Real.exp (36 * t) := by
  have h := deleted_tail hN ht e k (fun j ↦ j) (fun _ ↦ Nat.cast_nonneg _)
    (g := fun x ↦ x / 2 * Real.sinh x) (by fun_prop) sum_first (fun _ hx ↦ first_four hx)
  rw [first_complete hN] at h
  exact h

end Box

/-- The upper endpoint k is exclusive. In the strip use k = ceil(5 log N) + 1. -/
def exchange (k : ℕ) (p q : ℕ → ℝ) : ℝ :=
  ∑ a ∈ range k, ∑ b ∈ range a, ((a : ℝ) - b) * (p a * q b - q a * p b)

theorem exchange_eq (k : ℕ) (p q : ℕ → ℝ) :
    exchange k p q = first k p * mass k q - first k q * mass k p := by
  unfold exchange first mass
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    have row : (∑ b ∈ range k, ((k : ℝ) - b) * (p k * q b - q k * p b)) =
        (k : ℝ) * p k * (∑ b ∈ range k, q b) - (k : ℝ) * q k * (∑ b ∈ range k, p b) -
        p k * (∑ b ∈ range k, (b : ℝ) * q b) + q k * (∑ b ∈ range k, (b : ℝ) * p b) := by
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun b _ ↦ by ring
    rw [row]
    simp only [sum_range_succ]
    ring

variable {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)]

theorem rectangle_loss (hN : ∀ μ, 2 ≤ N μ) (hM : ∀ μ, 2 ≤ M μ)
    {t : ℝ} (ht : 0 ≤ t) (e : Link4D N) (f : Link4D M) (k : ℕ) :
    0 ≤ mean t e - first k (occupied t e) * mass k (occupied t f) ∧
    16 ^ k * (mean t e - first k (occupied t e) * mass k (occupied t f)) ≤
      30 * t * Real.exp (36 * t) := by
  obtain ⟨ha, hb⟩ := first_tail hN ht e k
  obtain ⟨hc, hd⟩ := mass_tail hM ht f k
  have hp : 0 ≤ first k (occupied t e) :=
    sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (occupied_nn _ _ _)
  have hmax : first k (occupied t e) ≤ 6 * t := by
    have hm := ymExpect4D_mono SU2Group hχ t N (continuous_stapleSum e)
      (continuous_const (y := (12 : ℝ))) (fun U ↦ (le_abs_self _).trans (abs_stapleSum_le hN e U))
    rw [ymExpect4D_const SU2Group hχ] at hm
    unfold mean at ha
    nlinarith only [ha, mul_le_mul_of_nonneg_left hm ht]
  constructor
  · nlinarith only [ha, mul_nonneg hp hc]
  · have hj := mul_le_mul hmax hd (mul_nonneg (by positivity) hc) (by positivity)
    linarith only [hb, hj]

/-- Both omitted rectangles lie in the SAME interval. There is no extra factor two. -/
theorem signed_loss (hN : ∀ μ, 2 ≤ N μ) (hM : ∀ μ, 2 ≤ M μ)
    {t : ℝ} (ht : 0 ≤ t) (e : Link4D N) (f : Link4D M) (k : ℕ) :
    |exchange k (occupied t e) (occupied t f) - (mean t e - mean t f)| ≤
      30 * t * Real.exp (36 * t) / 16 ^ k := by
  obtain ⟨ha, hb⟩ := rectangle_loss hN hM ht e f k
  obtain ⟨hc, hd⟩ := rectangle_loss hM hN ht f e k
  rw [exchange_eq, le_div_iff₀ (by positivity : (0 : ℝ) < 16 ^ k)]
  rw [show ∀ x : ℝ, |x| * 16 ^ k = |x * 16 ^ k| from fun x ↦ by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 16 ^ k)], abs_le]
  constructor
  · linarith only [hb, mul_nonneg (by positivity : (0 : ℝ) ≤ 16 ^ k) hc]
  · linarith only [hd, mul_nonneg (by positivity : (0 : ℝ) ≤ 16 ^ k) ha]

end
end Aperanton.OccupiedWilsonStar4D
