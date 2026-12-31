import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

/-! Marginalization and independence for the exact subset weights of root 2914.
The comparison below uses a density of observations, so point pins are allowed. -/
set_option autoImplicit false
namespace Aperanton.IndependentMarksAndConditionalComparison
open Finset MeasureTheory
noncomputable section
section Bits
variable {I : Type*} [DecidableEq I]

def draw (p : I → ℝ) (S : Finset I) (F : Finset I → ℝ) : ℝ :=
  ∑ t ∈ S.powerset, ((∏ i ∈ t, p i) * ∏ i ∈ S \ t, (1 - p i)) * F t

theorem draw_insert (p : I → ℝ) (F : Finset I → ℝ) {S : Finset I} {i : I} (hi : i ∉ S) :
    draw p (insert i S) F = (1 - p i) * draw p S F +
      p i * draw p S (fun t ↦ F (insert i t)) := by
  unfold draw
  rw [sum_powerset_insert hi, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun t ht ↦ ?_
    have hn : i ∉ t := fun h ↦ hi (mem_powerset.1 ht h)
    have he : insert i S \ t = insert i (S \ t) := by
      ext a
      by_cases h : a = i
      · subst a
        simp [hn]
      · simp [h]
    rw [he, prod_insert (show i ∉ S \ t from fun h ↦ hi (mem_sdiff.1 h).1)]
    ring
  · refine sum_congr rfl fun t ht ↦ ?_
    have hn : i ∉ t := fun h ↦ hi (mem_powerset.1 ht h)
    rw [insert_sdiff_insert, sdiff_insert, erase_eq_of_notMem
      (show i ∉ S \ t from fun h ↦ hi (mem_sdiff.1 h).1), prod_insert hn]
    ring

def Reads (D : I → Prop) (F : Finset I → ℝ) : Prop :=
  ∀ u v : Finset I, (∀ i, D i → (i ∈ u ↔ i ∈ v)) → F u = F v

variable {D E : I → Prop} {F H : Finset I → ℝ}
theorem Reads.fix (hf : Reads D F) (a : I) : Reads D (fun u ↦ F (insert a u)) :=
  fun u v h ↦ hf _ _ fun i hi ↦ by simp only [mem_insert, h i hi]

theorem Reads.skip (hf : Reads D F) {a : I} (ha : ¬D a) (u : Finset I) :
    F (insert a u) = F u := hf _ _ fun i hi ↦ by
  have e : i ≠ a := fun he ↦ ha (he ▸ hi)
  simp [e]

theorem draw_local {p p' : I → ℝ} (S : Finset I) (hf : Reads D F)
    (hp : ∀ i, D i → p i = p' i) : draw p S F = draw p' S F := by
  induction S using Finset.induction_on generalizing F with
  | empty => simp [draw]
  | @insert a S ha ih =>
    rw [draw_insert p F ha, draw_insert p' F ha, ih hf, ih (hf.fix a)]
    by_cases h : D a
    · rw [hp a h]
    · rw [show (fun u ↦ F (insert a u)) = F from funext (hf.skip h)]
      ring

theorem draw_split (p : I → ℝ) (S : Finset I) (hf : Reads D F) (hh : Reads E H)
    (sep : ∀ i, D i → ¬ E i) :
    draw p S (fun t ↦ F t * H t) = draw p S F * draw p S H := by
  induction S using Finset.induction_on generalizing F H with
  | empty => simp [draw]
  | @insert a S ha ih =>
    rw [draw_insert _ _ ha, draw_insert _ F ha, draw_insert _ H ha, ih hf hh,
      ih (hf.fix a) (hh.fix a)]
    by_cases h : D a
    · rw [show (fun u ↦ H (insert a u)) = H from funext (hh.skip (sep a h))]
      ring
    · rw [show (fun u ↦ F (insert a u)) = F from funext (hf.skip h)]
      ring
end Bits

/-- Unrolled central support and the free fine radius. -/
def reach (R a : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => 2 * reach R a n + R

def free (R d : ℕ) : ℕ → ℕ
  | 0 => d
  | n+1 => 2 * free R d n - R

theorem reach_eq (R a n : ℕ) : reach R a n + R = 2^n * (a+R) := by
  induction n with
  | zero => simp [reach]
  | succ n ih => rw [reach, pow_succ, mul_right_comm, ← ih]; omega

theorem free_eq {R d : ℕ} (hd : R ≤ d) (n : ℕ) :
    free R d n = 2^n * (d-R) + R := by
  induction n with
  | zero => simp [free, Nat.sub_add_cancel hd]
  | succ n ih => rw [free, ih, pow_succ, mul_right_comm]; omega

theorem separated {R a d : ℕ} (hd : a+2*R ≤ d) (n : ℕ) :
    reach R a n + 2*R ≤ free R d n := by
  rw [free_eq (by omega : R ≤ d)]
  have h := Nat.mul_le_mul_left (2^n) (by omega : a+R ≤ d-R)
  have := reach_eq R a n
  omega

/- For continuous cylinder tests, In and Out mean support in the two moving regions
   (plus regularity). Including regularity avoids asking for Fubini on arbitrary functions. -/
section Tower
variable {X : ℕ → Type*}
def pull (T : (i : ℕ) → (X i → ℝ) → X (i+1) → ℝ) (f : X 0 → ℝ) :
    (n : ℕ) → X n → ℝ
  | 0 => f
  | n+1 => T n (pull T f n)

theorem pull_separated (T : (i : ℕ) → (X i → ℝ) → X (i+1) → ℝ)
    (In Out : (i : ℕ) → (X i → ℝ) → Prop) {f g : X 0 → ℝ}
    (hf : In 0 f) (hg : Out 0 g) (m : ℕ)
    (step : ∀ i < m, ∀ u v, In i u → Out i v →
      In (i+1) (T i u) ∧ Out (i+1) (T i v) ∧
      T i (fun x ↦ u x * v x) = fun y ↦ T i u y * T i v y) :
    In m (pull T f m) ∧ Out m (pull T g m) ∧
    pull T (fun x ↦ f x * g x) m = fun y ↦ pull T f m y * pull T g m y := by
  induction m with
  | zero => exact ⟨hf,hg,rfl⟩
  | succ n ih =>
    obtain ⟨ha,hb,h⟩ := ih fun i hi ↦ step i (by omega)
    simp only [pull,h]
    exact step n (by omega) _ _ ha hb

/-- The last integration after disintegration over the fine exterior.
    B is any uniform bound on the *unweighted conditional* central mean. -/
theorem compare_density {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure Y) (ν : Measure Z) (W F J : Y → Z → ℝ) (L : Y → ℝ) (B : ℝ)
    (split : ∀ y z, J y z = F y z * L y)
    (nonneg : ∀ y, 0 ≤ L y)
    (mass : 0 < ∫ y, L y * (∫ z, W y z ∂ν) ∂μ)
    (num : Integrable (fun y ↦ ∫ z, W y z * J y z ∂ν) μ)
    (den : Integrable (fun y ↦ L y * (∫ z, W y z ∂ν)) μ)
    (bound : ∀ y, (∫ z, W y z * F y z ∂ν) ≤ B * ∫ z, W y z ∂ν) :
    (∫ y, ∫ z, W y z * J y z ∂ν ∂μ) / (∫ y, L y * (∫ z, W y z ∂ν) ∂μ) ≤ B := by
  apply (div_le_iff₀ mass).2
  rw [← integral_const_mul]
  refine integral_mono num (den.const_mul B) fun y ↦ ?_
  dsimp only
  simp_rw [split, ← mul_assoc, integral_mul_const]
  exact (mul_le_mul_of_nonneg_right (bound y) (nonneg y)).trans_eq (by ring)

/-- Conditional comparison on a finite tower, after the first pin integration.
    'join y z' reassembles the last field. 'last' requires every function of
    exterior support to be constant in the free variables. -/
theorem tower_comparison {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (T : (i : ℕ) → (X i → ℝ) → X (i+1) → ℝ)
    (In Out : (i : ℕ) → (X i → ℝ) → Prop) {f g : X 0 → ℝ}
    (hf : In 0 f) (hg : Out 0 g) (m : ℕ)
    (step : ∀ i < m, ∀ u v, In i u → Out i v →
      In (i+1) (T i u) ∧ Out (i+1) (T i v) ∧
      T i (fun x ↦ u x * v x) = fun y ↦ T i u y * T i v y)
    (join : Y → Z → X m) (z₀ : Z)
    (last : ∀ h, Out m h → ∀ y z, h (join y z) = h (join y z₀))
    (μ : Measure Y) (ν : Measure Z) (W : Y → Z → ℝ) (B : ℝ)
    (nonneg : ∀ y, 0 ≤ pull T g m (join y z₀))
    (mass : 0 < ∫ y, pull T g m (join y z₀) * (∫ z, W y z ∂ν) ∂μ)
    (num : Integrable (fun y ↦ ∫ z, W y z *
      pull T (fun x ↦ f x * g x) m (join y z) ∂ν) μ)
    (den : Integrable (fun y ↦ pull T g m (join y z₀) * (∫ z, W y z ∂ν)) μ)
    (bound : ∀ y, (∫ z, W y z * pull T f m (join y z) ∂ν) ≤ B * ∫ z, W y z ∂ν) :
    (∫ y, ∫ z, W y z * pull T (fun x ↦ f x * g x) m (join y z) ∂ν ∂μ) /
      (∫ y, pull T g m (join y z₀) * (∫ z, W y z ∂ν) ∂μ) ≤ B := by
  obtain ⟨_,out,eq⟩ := pull_separated T In Out hf hg m step
  refine compare_density μ ν W (fun y z ↦ pull T f m (join y z))
    (fun y z ↦ pull T (fun x ↦ f x * g x) m (join y z))
    (fun y ↦ pull T g m (join y z₀)) B ?_ nonneg mass num den bound
  intro y z
  rw [eq]
  exact congrArg (pull T f m (join y z) * ·) (last _ out y z)

end Tower
end
end Aperanton.IndependentMarksAndConditionalComparison
