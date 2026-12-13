import Aperanton.WeightedGramBlocks

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.unusedSectionVars false

/-!
# The Gram bound of a two-slice kernel, with the sup of the kernel as its constant
  (`Aperanton.TwoSliceKernelGramBound`, `KG1`–`KG4`)

Staked before the first line of this file in
`DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md`, section 9T
(commit `471a0b6e74`), module 1 of six. 2026-11-29.

A compact space with a finite measure and a finite family of continuous features `a Γ`, as in
`Aperanton.WeightedGramBlocks`; no lattice is in this file.

## What this file proves

- `KG1` (`Kit_sum_smul`, `abs_Kit_le`): the layer operator `Kop h := comb a (pr μ a h)` and its
  iterates `Kit n` are linear on continuous functions, and if the kernel `kerD a 1` is
  non-negative at every pair of points then `|h| ≤ m` gives `|Kit n h| ≤ Kit n m`.
- `KG2` (`integral_Kit_sq_le`): at a Rayleigh bound `l` of the Gram matrix,
  `∫ (Kit n h)² ≤ l^(2n) ∫ h²`.
- `KG3` (`dot_twoSliceBlock_mulVec`): `u ⬝ᵥ (insG f * gram ^ n * insG g) *ᵥ v` is
  `∫ comb u · (f · Kit (n+1) (g · comb v))`.
- `KG4` (`twoSlice_GBound`): for a finite family of continuous `f i`, `g i` with
  `|∑ i, f i S * g i S'| ≤ C` at every pair of points, the matrix
  `∑ i, insG (f i) * gram ^ n * insG (g i)` has `GBound gram · (C * l ^ (n + 1))`. The constant
  is THE SUP OF THE SUM, not the sum of the sups; it is the hypothesis `hB` of
  `Aperanton.WeightedGramBlocks.variance_cluster_block` at the width `w = n + 1`.

## What this file does not prove

Nothing here is a statement about a lattice or about a Wilson measure. The non-negativity of
the kernel is a hypothesis (`hpos`); for the gauge-averaged slice features it is derived in
`TwoSliceVarianceCluster4D`. No cluster inequality is in this file.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. The
four-dimensional continuum Yang-Mills mass gap is not proved.
No proof holes, no added postulates, no kernel-bypass evaluators.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Matrix

namespace Aperanton.TwoSliceKernelGramBound

open Aperanton.TransferClusterBound Aperanton.WeightedGramBlocks

noncomputable section

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ] {I : Type*} [Fintype I] (a : I → X → ℝ)

/-! ## Section 1 (`KG1`). The layer operator, its linearity and its positivity -/

/-- The layer operator: the combination of the features with the pairing vector of a function.
    For a continuous `h` it is the integral operator of the kernel `kerD a 1`. -/
def Kop (h : X → ℝ) : X → ℝ := comb a (pr μ a h)

/-- The iterates of the layer operator. -/
def Kit : ℕ → (X → ℝ) → X → ℝ
  | 0, h => h
  | n + 1, h => Kop μ a (Kit n h)

lemma Kit_zero (h : X → ℝ) : Kit μ a 0 h = h := rfl

lemma Kit_succ (n : ℕ) (h : X → ℝ) : Kit μ a (n + 1) h = Kop μ a (Kit μ a n h) := rfl

lemma continuous_Kop (ha : ∀ Γ, Continuous (a Γ)) (h : X → ℝ) : Continuous (Kop μ a h) :=
  continuous_comb a ha _

lemma continuous_Kit (ha : ∀ Γ, Continuous (a Γ)) {h : X → ℝ} (hh : Continuous h) :
    ∀ n : ℕ, Continuous (Kit μ a n h)
  | 0 => hh
  | _ + 1 => continuous_Kop μ a ha _

/-- The layer operator of a continuous function is the integral against the kernel `kerD a 1`. -/
lemma Kop_eq_integral (ha : ∀ Γ, Continuous (a Γ)) {h : X → ℝ} (hh : Continuous h) (S : X) :
    Kop μ a h S = ∫ S', kerD a (fun _ ↦ 1) S S' * h S' ∂μ := by
  have h1 := comb_weight_pr μ a ha hh (fun _ ↦ 1) S
  have h2 : (fun Λ : I ↦ (1 : ℝ) * pr μ a h Λ) = pr μ a h := funext fun Λ ↦ one_mul _
  rw [h2] at h1
  exact h1

omit [Fintype I] in
/-- The pairing vector is linear on finite combinations of continuous functions. -/
lemma pr_sum_smul (ha : ∀ Γ, Continuous (a Γ)) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (k : ι → X → ℝ) (hk : ∀ i, Continuous (k i)) :
    pr μ a (fun S ↦ ∑ i ∈ s, c i * k i S) = fun Γ ↦ ∑ i ∈ s, c i * pr μ a (k i) Γ := by
  funext Γ
  have hpt : (fun S ↦ a Γ S * ∑ i ∈ s, c i * k i S) =
      fun S ↦ ∑ i ∈ s, c i * (a Γ S * k i S) := by
    funext S
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hint : ∀ i ∈ s, Integrable (fun S ↦ c i * (a Γ S * k i S)) μ := fun i _ ↦
    integrable_of_continuous μ (continuous_const.mul ((ha Γ).mul (hk i)))
  change ∫ S, a Γ S * ∑ i ∈ s, c i * k i S ∂μ = ∑ i ∈ s, c i * ∫ S, a Γ S * k i S ∂μ
  rw [hpt, integral_finsetSum s hint]
  exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _

/-- The combination is linear in its coefficients. -/
lemma comb_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℝ) (q : ι → I → ℝ) (S : X) :
    comb a (fun Γ ↦ ∑ i ∈ s, c i * q i Γ) S = ∑ i ∈ s, c i * comb a (q i) S := by
  unfold comb
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun Γ _ ↦ by ring

/-- The layer operator is linear on finite combinations of continuous functions. -/
lemma Kop_sum_smul (ha : ∀ Γ, Continuous (a Γ)) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (k : ι → X → ℝ) (hk : ∀ i, Continuous (k i)) :
    Kop μ a (fun S ↦ ∑ i ∈ s, c i * k i S) = fun S ↦ ∑ i ∈ s, c i * Kop μ a (k i) S := by
  funext S
  unfold Kop
  rw [pr_sum_smul μ a ha s c k hk]
  exact comb_sum_smul a s c (fun i ↦ pr μ a (k i)) S

/-- **`KG1`, linearity.** The iterates are linear on finite combinations of continuous
    functions. -/
theorem Kit_sum_smul (ha : ∀ Γ, Continuous (a Γ)) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (k : ι → X → ℝ) (hk : ∀ i, Continuous (k i)) :
    ∀ n : ℕ, Kit μ a n (fun S ↦ ∑ i ∈ s, c i * k i S) =
      fun S ↦ ∑ i ∈ s, c i * Kit μ a n (k i) S
  | 0 => rfl
  | n + 1 => by
      rw [Kit_succ, Kit_sum_smul ha s c k hk n,
        Kop_sum_smul μ a ha s c (fun i ↦ Kit μ a n (k i))
          fun i ↦ continuous_Kit μ a ha (hk i) n]
      rfl

/-- The iterates commute with a constant factor. -/
lemma Kit_const_mul (ha : ∀ Γ, Continuous (a Γ)) (c : ℝ) {k : X → ℝ} (hk : Continuous k)
    (n : ℕ) : Kit μ a n (fun S ↦ c * k S) = fun S ↦ c * Kit μ a n k S := by
  have h := Kit_sum_smul μ a ha ({()} : Finset Unit) (fun _ ↦ c) (fun _ ↦ k) (fun _ ↦ hk) n
  simpa only [Finset.sum_singleton] using h

/-- With a non-negative kernel the layer operator is monotone in absolute value. -/
lemma abs_Kop_le (ha : ∀ Γ, Continuous (a Γ))
    (hpos : ∀ S S' : X, 0 ≤ kerD a (fun _ ↦ 1) S S') {h m : X → ℝ}
    (hh : Continuous h) (hm : Continuous m) (hle : ∀ S, |h S| ≤ m S) (S : X) :
    |Kop μ a h S| ≤ Kop μ a m S := by
  rw [Kop_eq_integral μ a ha hh S, Kop_eq_integral μ a ha hm S]
  have hc1 : Continuous (fun S' ↦ kerD a (fun _ ↦ 1) S S' * h S') :=
    (continuous_kerD a ha _ S).mul hh
  have hc2 : Continuous (fun S' ↦ kerD a (fun _ ↦ 1) S S' * m S') :=
    (continuous_kerD a ha _ S).mul hm
  calc |∫ S', kerD a (fun _ ↦ 1) S S' * h S' ∂μ|
      ≤ ∫ S', |kerD a (fun _ ↦ 1) S S' * h S'| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ S', kerD a (fun _ ↦ 1) S S' * m S' ∂μ := by
        refine integral_mono (integrable_of_continuous μ hc1.abs)
          (integrable_of_continuous μ hc2) fun S' ↦ ?_
        change |kerD a (fun _ ↦ 1) S S' * h S'| ≤ kerD a (fun _ ↦ 1) S S' * m S'
        rw [abs_mul, abs_of_nonneg (hpos S S')]
        exact mul_le_mul_of_nonneg_left (hle S') (hpos S S')

/-- **`KG1`, positivity.** With a non-negative kernel, `|h| ≤ m` gives `|Kit n h| ≤ Kit n m`. -/
theorem abs_Kit_le (ha : ∀ Γ, Continuous (a Γ))
    (hpos : ∀ S S' : X, 0 ≤ kerD a (fun _ ↦ 1) S S') (n : ℕ) {h m : X → ℝ}
    (hh : Continuous h) (hm : Continuous m) (hle : ∀ S, |h S| ≤ m S) (S : X) :
    |Kit μ a n h S| ≤ Kit μ a n m S := by
  induction n generalizing S with
  | zero => exact hle S
  | succ n ih =>
      exact abs_Kop_le μ a ha hpos (continuous_Kit μ a ha hh n) (continuous_Kit μ a ha hm n)
        (fun S' ↦ ih S') S

/-! ## Section 2 (`KG2`). The square integral of the iterates -/

/-- The square integral of the layer operator, at a Rayleigh bound of the Gram matrix. -/
lemma integral_Kop_sq_le (ha : ∀ Γ, Continuous (a Γ)) {l : ℝ} (hl0 : 0 ≤ l)
    (hl : ∀ p : I → ℝ, p ⬝ᵥ gram μ a *ᵥ p ≤ l * (p ⬝ᵥ p)) {h : X → ℝ} (hh : Continuous h) :
    ∫ S, Kop μ a h S * Kop μ a h S ∂μ ≤ l ^ 2 * ∫ S, h S * h S ∂μ := by
  have h1 : ∫ S, Kop μ a h S * Kop μ a h S ∂μ = pr μ a h ⬝ᵥ gram μ a *ᵥ pr μ a h :=
    (gram_dot μ a ha (pr μ a h) (pr μ a h)).symm
  have h2 := hl (pr μ a h)
  have h3 := bessel μ a ha hl0 hl hh
  calc ∫ S, Kop μ a h S * Kop μ a h S ∂μ = pr μ a h ⬝ᵥ gram μ a *ᵥ pr μ a h := h1
    _ ≤ l * (pr μ a h ⬝ᵥ pr μ a h) := h2
    _ ≤ l * (l * ∫ S, h S * h S ∂μ) := mul_le_mul_of_nonneg_left h3 hl0
    _ = l ^ 2 * ∫ S, h S * h S ∂μ := by ring

/-- **`KG2`.** `∫ (Kit n h)² ≤ l^(2n) ∫ h²` at a Rayleigh bound `l` of the Gram matrix. -/
theorem integral_Kit_sq_le (ha : ∀ Γ, Continuous (a Γ)) {l : ℝ} (hl0 : 0 ≤ l)
    (hl : ∀ p : I → ℝ, p ⬝ᵥ gram μ a *ᵥ p ≤ l * (p ⬝ᵥ p)) {h : X → ℝ} (hh : Continuous h) :
    ∀ n : ℕ, ∫ S, Kit μ a n h S * Kit μ a n h S ∂μ ≤ l ^ (2 * n) * ∫ S, h S * h S ∂μ
  | 0 => by
      rw [Nat.mul_zero, pow_zero, one_mul]
      exact le_of_eq rfl
  | n + 1 => by
      have h1 := integral_Kop_sq_le μ a ha hl0 hl (continuous_Kit μ a ha hh n)
      have h2 := integral_Kit_sq_le ha hl0 hl hh n
      have hl2 : (0 : ℝ) ≤ l ^ 2 := sq_nonneg l
      calc ∫ S, Kit μ a (n + 1) h S * Kit μ a (n + 1) h S ∂μ
          ≤ l ^ 2 * ∫ S, Kit μ a n h S * Kit μ a n h S ∂μ := h1
        _ ≤ l ^ 2 * (l ^ (2 * n) * ∫ S, h S * h S ∂μ) := mul_le_mul_of_nonneg_left h2 hl2
        _ = l ^ (2 * (n + 1)) * ∫ S, h S * h S ∂μ := by ring

/-! ## Section 3 (`KG3`). The form of a two-slice block -/

/-- A power of the Gram matrix applied to a pairing vector is the pairing vector of the
    iterate. -/
lemma gram_pow_mulVec_pr [DecidableEq I] (ha : ∀ Γ, Continuous (a Γ)) {k : X → ℝ}
    (hk : Continuous k) :
    ∀ n : ℕ, gram μ a ^ n *ᵥ pr μ a k = pr μ a (Kit μ a n k)
  | 0 => by
      rw [pow_zero, Matrix.one_mulVec]
      rfl
  | n + 1 => by
      have hstep : gram μ a *ᵥ pr μ a (Kit μ a n k) = pr μ a (Kit μ a (n + 1) k) := by
        rw [← insG_one, insG_mulVec μ a ha continuous_const (pr μ a (Kit μ a n k))]
        congr 1
        funext S
        rw [one_mul]
        rfl
      rw [pow_succ', ← Matrix.mulVec_mulVec, gram_pow_mulVec_pr ha hk n, hstep]

/-- **`KG3`.** The bilinear form of the block `insG f * gram ^ n * insG g`. -/
theorem dot_twoSliceBlock_mulVec [DecidableEq I] (ha : ∀ Γ, Continuous (a Γ)) {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (n : ℕ) (u v : I → ℝ) :
    u ⬝ᵥ (insG μ a f * gram μ a ^ n * insG μ a g) *ᵥ v =
      ∫ S, comb a u S * (f S * Kit μ a (n + 1) (fun S' ↦ g S' * comb a v S') S) ∂μ := by
  have hk : Continuous (fun S' ↦ g S' * comb a v S') := hg.mul (continuous_comb a ha v)
  have h1 : insG μ a g *ᵥ v = pr μ a (fun S' ↦ g S' * comb a v S') := insG_mulVec μ a ha hg v
  have h2 : insG μ a f *ᵥ pr μ a (Kit μ a n (fun S' ↦ g S' * comb a v S')) =
      pr μ a (fun S ↦ f S * Kit μ a (n + 1) (fun S' ↦ g S' * comb a v S') S) :=
    insG_mulVec μ a ha hf _
  have hc : Continuous (fun S ↦ f S * Kit μ a (n + 1) (fun S' ↦ g S' * comb a v S') S) :=
    hf.mul (continuous_Kit μ a ha hk (n + 1))
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, gram_pow_mulVec_pr μ a ha hk n, h2,
    dot_pr μ a ha hc u]

/-! ## Section 4 (`KG4`). The Gram bound with the sup of the kernel -/

/-- **`KG4` (`twoSlice_GBound`).** A finite family of continuous `f i`, `g i` whose kernel
    `∑ i, f i S * g i S'` is at most `C` in absolute value at every pair of points: with a
    non-negative layer kernel, the matrix `∑ i, insG (f i) * gram ^ n * insG (g i)` is bounded
    relative to the Gram matrix with the constant `C * l ^ (n + 1)` at every Rayleigh bound `l`. -/
theorem twoSlice_GBound [DecidableEq I] (ha : ∀ Γ, Continuous (a Γ))
    (hpos : ∀ S S' : X, 0 ≤ kerD a (fun _ ↦ 1) S S')
    {ι : Type*} [Fintype ι] (f g : ι → X → ℝ)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ S S' : X, |∑ i, f i S * g i S'| ≤ C) (n : ℕ)
    {l : ℝ} (hl0 : 0 ≤ l) (hl : ∀ p : I → ℝ, p ⬝ᵥ gram μ a *ᵥ p ≤ l * (p ⬝ᵥ p)) :
    GBound (gram μ a) (∑ i, insG μ a (f i) * gram μ a ^ n * insG μ a (g i))
      (C * l ^ (n + 1)) := by
  refine ⟨mul_nonneg hC0 (pow_nonneg hl0 _), fun u v ↦ ?_⟩
  have hcu : Continuous (comb a u) := continuous_comb a ha u
  have hcv : Continuous (comb a v) := continuous_comb a ha v
  have hk : ∀ i, Continuous (fun S' ↦ g i S' * comb a v S') := fun i ↦ (hg i).mul hcv
  have hm : Continuous (fun S' ↦ |comb a v S'|) := hcv.abs
  -- the combined function of the first slice
  set Ψ : X → ℝ := fun S ↦
    ∑ i, f i S * Kit μ a (n + 1) (fun S' ↦ g i S' * comb a v S') S with hΨ
  have hΨc : Continuous Ψ :=
    continuous_finsetSum _ fun i _ ↦ (hf i).mul (continuous_Kit μ a ha (hk i) (n + 1))
  have hMc : Continuous (Kit μ a (n + 1) (fun S' ↦ |comb a v S'|)) :=
    continuous_Kit μ a ha hm (n + 1)
  -- the form as one integral
  have hform : u ⬝ᵥ (∑ i, insG μ a (f i) * gram μ a ^ n * insG μ a (g i)) *ᵥ v =
      ∫ S, comb a u S * Ψ S ∂μ := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
    have hterm : ∀ i ∈ (Finset.univ : Finset ι),
        u ⬝ᵥ (insG μ a (f i) * gram μ a ^ n * insG μ a (g i)) *ᵥ v =
          ∫ S, comb a u S * (f i S * Kit μ a (n + 1) (fun S' ↦ g i S' * comb a v S') S) ∂μ :=
      fun i _ ↦ dot_twoSliceBlock_mulVec μ a ha (hf i) (hg i) n u v
    have hint : ∀ i ∈ (Finset.univ : Finset ι), Integrable (fun S ↦
        comb a u S * (f i S * Kit μ a (n + 1) (fun S' ↦ g i S' * comb a v S') S)) μ :=
      fun i _ ↦ integrable_of_continuous μ
        (hcu.mul ((hf i).mul (continuous_Kit μ a ha (hk i) (n + 1))))
    rw [Finset.sum_congr rfl hterm, ← integral_finsetSum Finset.univ hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun S ↦ ?_)
    change ∑ i, comb a u S * (f i S * Kit μ a (n + 1) (fun S' ↦ g i S' * comb a v S') S) =
      comb a u S * Ψ S
    rw [hΨ, Finset.mul_sum]
  -- the pointwise bound by the positivity of the kernel
  have hpt : ∀ S, |Ψ S| ≤ C * Kit μ a (n + 1) (fun S' ↦ |comb a v S'|) S := by
    intro S
    have hlin := Kit_sum_smul μ a ha (Finset.univ : Finset ι) (fun i ↦ f i S)
      (fun i S' ↦ g i S' * comb a v S') hk (n + 1)
    have hΨS : Ψ S = Kit μ a (n + 1)
        (fun S' ↦ ∑ i, f i S * (g i S' * comb a v S')) S := (congrFun hlin S).symm
    have hcomb : Continuous (fun S' ↦ ∑ i, f i S * (g i S' * comb a v S')) :=
      continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hk i)
    have hCm : Continuous (fun S' ↦ C * |comb a v S'|) := continuous_const.mul hm
    have hle : ∀ S', |∑ i, f i S * (g i S' * comb a v S')| ≤ C * |comb a v S'| := by
      intro S'
      have e : (∑ i, f i S * (g i S' * comb a v S')) = (∑ i, f i S * g i S') * comb a v S' := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [e, abs_mul]
      exact mul_le_mul_of_nonneg_right (hC S S') (abs_nonneg _)
    have habs := abs_Kit_le μ a ha hpos (n + 1) hcomb hCm hle S
    rw [Kit_const_mul μ a ha C hm (n + 1)] at habs
    rw [hΨS]
    exact habs
  -- Cauchy–Schwarz and the square integrals
  have hcs := integral_mul_sq_le μ hcu hΨc
  have hΨsq : ∫ S, Ψ S * Ψ S ∂μ ≤
      C ^ 2 * ∫ S, Kit μ a (n + 1) (fun S' ↦ |comb a v S'|) S *
        Kit μ a (n + 1) (fun S' ↦ |comb a v S'|) S ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_of_continuous μ (hΨc.mul hΨc))
      ((integrable_of_continuous μ (hMc.mul hMc)).const_mul _) fun S ↦ ?_
    have h1 := hpt S
    have h0 : 0 ≤ |Ψ S| := abs_nonneg _
    have h2 : |Ψ S| ^ 2 ≤ (C * Kit μ a (n + 1) (fun S' ↦ |comb a v S'|) S) ^ 2 :=
      pow_le_pow_left₀ h0 h1 2
    rw [sq_abs] at h2
    have h3 : Ψ S * Ψ S = Ψ S ^ 2 := by ring
    have h4 : (C * Kit μ a (n + 1) (fun S' ↦ |comb a v S'|) S) ^ 2 =
        C ^ 2 * (Kit μ a (n + 1) (fun S' ↦ |comb a v S'|) S *
          Kit μ a (n + 1) (fun S' ↦ |comb a v S'|) S) := by ring
    change Ψ S * Ψ S ≤ C ^ 2 * (Kit μ a (n + 1) (fun S' ↦ |comb a v S'|) S *
      Kit μ a (n + 1) (fun S' ↦ |comb a v S'|) S)
    rw [h3, ← h4]
    exact h2
  have hMsq := integral_Kit_sq_le μ a ha hl0 hl hm (n + 1)
  have habs2 : ∫ S, |comb a v S| * |comb a v S| ∂μ = v ⬝ᵥ gram μ a *ᵥ v := by
    rw [gram_dot μ a ha v v]
    exact integral_congr_ae (Filter.Eventually.of_forall fun S ↦ abs_mul_abs_self _)
  have hu : ∫ S, comb a u S * comb a u S ∂μ = u ⬝ᵥ gram μ a *ᵥ u := (gram_dot μ a ha u u).symm
  have hu0 : 0 ≤ u ⬝ᵥ gram μ a *ᵥ u := by
    rw [← hu]
    exact integral_nonneg fun S ↦ mul_self_nonneg _
  have hC2 : (0 : ℝ) ≤ C ^ 2 := sq_nonneg C
  rw [hform]
  calc (∫ S, comb a u S * Ψ S ∂μ) ^ 2
      ≤ (∫ S, comb a u S * comb a u S ∂μ) * ∫ S, Ψ S * Ψ S ∂μ := hcs
    _ = (u ⬝ᵥ gram μ a *ᵥ u) * ∫ S, Ψ S * Ψ S ∂μ := by rw [hu]
    _ ≤ (u ⬝ᵥ gram μ a *ᵥ u) *
          (C ^ 2 * (l ^ (2 * (n + 1)) * (v ⬝ᵥ gram μ a *ᵥ v))) := by
        refine mul_le_mul_of_nonneg_left (hΨsq.trans ?_) hu0
        refine mul_le_mul_of_nonneg_left ?_ hC2
        rw [← habs2]
        exact hMsq
    _ = (C * l ^ (n + 1)) ^ 2 * (u ⬝ᵥ gram μ a *ᵥ u) * (v ⬝ᵥ gram μ a *ᵥ v) := by ring

end

#print axioms Kit_sum_smul
#print axioms abs_Kit_le
#print axioms integral_Kit_sq_le
#print axioms dot_twoSliceBlock_mulVec
#print axioms twoSlice_GBound

end Aperanton.TwoSliceKernelGramBound
