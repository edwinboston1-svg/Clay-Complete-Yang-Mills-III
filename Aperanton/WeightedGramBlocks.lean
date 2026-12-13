/-
  Aperanton/WeightedGramBlocks.lean -- A SLAB OF SLICE FUNCTIONS AND DIAGONAL LAYER WEIGHTS IS ONE
  BLOCK WITH A BOUND RELATIVE TO THE GRAM MATRIX, AND THE CYCLIC TRACE OF A REFLECTED PAIR OF BLOCKS
  CLUSTERS IN THE VARIANCE FORM WITH AN ADDED TERM FOR THE WAY ROUND.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 37 (staked before this module, commit 19c30c9750).  Seat iii-6f, 2026-11-17.

  A compact space with a finite measure and a finite family of continuous features `a Γ`; no
  lattice is in this file.
    K-A1 `insG_one`: the Gram matrix with the function `1` inserted is the Gram matrix.
    WG1 `bessel`: if `pᵀ G p ≤ lam · pᵀ p` for every `p`, then `Σ_Γ (∫ a_Γ f)² ≤ lam ∫ f²`.
    WG2 `block_GBound`: slice functions with `|o_t| ≤ b_t` and layer weights whose kernels
        `κ_D(S, S′) = Σ_Λ D Λ a_Λ(S) a_Λ(S′)` have `|κ_{D_t}| ≤ c_t κ_1` pointwise; the block
        `insG o_0 · diag D_0 · insG o_1 ⋯ diag D_{w−1} · insG o_w` has
        `GBound G B (b_0 Π (c_t b_{t+1}) · lam^w)` at every `lam ≥ 0` with the Rayleigh bound.
    WG3 `core_variance`, `core_variance_eta`: in the eigenframe, for a matrix `P` with `WB x P K`,
        `|cv (g + h) g′| ≤ θ · cv g (g′ + h) + 2 K² (r(n) + 2 r(g′+1) + 2 r(s+1) + r(s+1)²)` for
        `xb^h ≤ θ ≤ 1`, and with the rate `≤ η^{h/N} · cv g (g′ + h) + 12 K² η^⌊(g′+1)/N⌋`.
    WG4 `variance_cluster_of_frame`, `variance_cluster_block`: for `G` real symmetric with
        nonnegative eigenvalues and positive trace and a block `B` of `w` layers,
        `|c(g + h, g′)| ≤ η^{h/N} · c(g, g′ + h) + 12 C² η^⌊(g′+1)/N⌋`,
        `c(a, b) = tr(Bᵀ G^a B G^b)/tr G^n − (tr(B G^s)/tr G^n)²`.

  WHAT THIS IS NOT.  A statement about a lattice.  The trace formula of the cube field with degree
  weights on the layers, and the passage of the truncation degree to infinity, are not here.  The
  four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.SliceInsertionTrace4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false

open Filter Topology MeasureTheory Matrix

namespace Aperanton.WeightedGramBlocks

open Aperanton.TransferClusterBound

noncomputable section

/-! ## Part 1. Features, their Gram matrix, and the pairing vector -/

section Features

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ] {I : Type*} [Fintype I] (a : I → X → ℝ)

/-- The Gram matrix of the features. -/
def gram : Matrix I I ℝ := fun Γ Δ ↦ ∫ S, a Γ S * a Δ S ∂μ

/-- The Gram matrix with a function of the slice inserted. -/
def insG (o : X → ℝ) : Matrix I I ℝ := fun Γ Δ ↦ ∫ S, a Γ S * a Δ S * o S ∂μ

/-- The combination of the features with the coefficients `u`. -/
def comb (u : I → ℝ) (S : X) : ℝ := ∑ Γ, u Γ * a Γ S

/-- The vector of the pairings of a function with the features. -/
def pr (f : X → ℝ) : I → ℝ := fun Γ ↦ ∫ S, a Γ S * f S ∂μ

/-- The kernel of a diagonal weight on the labels. -/
def kerD (D : I → ℝ) (S S' : X) : ℝ := ∑ Λ, D Λ * a Λ S * a Λ S'

lemma integrable_of_continuous {h : X → ℝ} (hh : Continuous h) : Integrable h μ :=
  hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The integral of a finite sum of continuous functions. -/
lemma integral_sum_cont {F : I → X → ℝ} (hF : ∀ Γ, Continuous (F Γ)) :
    ∫ S, ∑ Γ, F Γ S ∂μ = ∑ Γ, ∫ S, F Γ S ∂μ :=
  integral_finsetSum Finset.univ fun Γ _ ↦ integrable_of_continuous μ (hF Γ)

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
lemma continuous_comb (ha : ∀ Γ, Continuous (a Γ)) (u : I → ℝ) : Continuous (comb a u) := by
  unfold comb
  exact continuous_finsetSum _ fun Γ _ ↦ continuous_const.mul (ha Γ)

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] [Fintype I] in
/-- **K-A1.** With the function `1` inserted, the Gram matrix. -/
theorem insG_one : insG μ a (fun _ ↦ 1) = gram μ a := by
  funext Γ Δ
  simp [insG, gram]

/-- The pairing of a combination with a function. -/
lemma dot_pr (ha : ∀ Γ, Continuous (a Γ)) {f : X → ℝ} (hf : Continuous f) (u : I → ℝ) :
    u ⬝ᵥ pr μ a f = ∫ S, comb a u S * f S ∂μ := by
  have hpt : (fun S ↦ comb a u S * f S) = fun S ↦ ∑ Γ, u Γ * (a Γ S * f S) := by
    funext S
    unfold comb
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun Γ _ ↦ by ring
  calc u ⬝ᵥ pr μ a f = ∑ Γ, u Γ * ∫ S, a Γ S * f S ∂μ := rfl
    _ = ∑ Γ, ∫ S, u Γ * (a Γ S * f S) ∂μ :=
        Finset.sum_congr rfl fun Γ _ ↦ (integral_const_mul _ _).symm
    _ = ∫ S, ∑ Γ, u Γ * (a Γ S * f S) ∂μ :=
        (integral_sum_cont μ (F := fun Γ S ↦ u Γ * (a Γ S * f S))
          fun Γ ↦ continuous_const.mul ((ha Γ).mul hf)).symm
    _ = ∫ S, comb a u S * f S ∂μ := by rw [hpt]

/-- The Gram matrix with an insertion, applied to a vector, is a pairing vector. -/
lemma insG_mulVec (ha : ∀ Γ, Continuous (a Γ)) {o : X → ℝ} (ho : Continuous o) (q : I → ℝ) :
    insG μ a o *ᵥ q = pr μ a (fun S ↦ o S * comb a q S) := by
  funext Γ
  have hpt : (fun S ↦ a Γ S * (o S * comb a q S)) =
      fun S ↦ ∑ Δ, a Γ S * a Δ S * o S * q Δ := by
    funext S
    unfold comb
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun Δ _ ↦ by ring
  calc (insG μ a o *ᵥ q) Γ = ∑ Δ, (∫ S, a Γ S * a Δ S * o S ∂μ) * q Δ := rfl
    _ = ∑ Δ, ∫ S, a Γ S * a Δ S * o S * q Δ ∂μ :=
        Finset.sum_congr rfl fun Δ _ ↦ (integral_mul_const _ _).symm
    _ = ∫ S, ∑ Δ, a Γ S * a Δ S * o S * q Δ ∂μ :=
        (integral_sum_cont μ (F := fun Δ S ↦ a Γ S * a Δ S * o S * q Δ)
          fun Δ ↦ (((ha Γ).mul (ha Δ)).mul ho).mul continuous_const).symm
    _ = ∫ S, a Γ S * (o S * comb a q S) ∂μ := by rw [hpt]

/-- The form of the Gram matrix is the integral of the product of the combinations. -/
lemma gram_dot (ha : ∀ Γ, Continuous (a Γ)) (u v : I → ℝ) :
    u ⬝ᵥ gram μ a *ᵥ v = ∫ S, comb a u S * comb a v S ∂μ := by
  have hc : Continuous (fun S ↦ (1 : ℝ) * comb a v S) :=
    continuous_const.mul (continuous_comb a ha v)
  rw [← insG_one, insG_mulVec μ a ha continuous_const, dot_pr μ a ha hc]
  simp only [one_mul]

/-- A weight on the labels, applied to a pairing vector and recombined, is the integral operator
of its kernel. -/
lemma comb_weight_pr (ha : ∀ Γ, Continuous (a Γ)) {f : X → ℝ} (hf : Continuous f) (D : I → ℝ)
    (S : X) : comb a (fun Λ ↦ D Λ * pr μ a f Λ) S = ∫ S', kerD a D S S' * f S' ∂μ := by
  have hpt : (fun S' ↦ kerD a D S S' * f S') =
      fun S' ↦ ∑ Λ, D Λ * a Λ S * (a Λ S' * f S') := by
    funext S'
    unfold kerD
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun Λ _ ↦ by ring
  calc comb a (fun Λ ↦ D Λ * pr μ a f Λ) S
      = ∑ Λ, D Λ * (∫ S', a Λ S' * f S' ∂μ) * a Λ S := rfl
    _ = ∑ Λ, ∫ S', D Λ * a Λ S * (a Λ S' * f S') ∂μ := by
        refine Finset.sum_congr rfl fun Λ _ ↦ ?_
        rw [integral_const_mul]
        ring
    _ = ∫ S', ∑ Λ, D Λ * a Λ S * (a Λ S' * f S') ∂μ :=
        (integral_sum_cont μ (F := fun Λ S' ↦ D Λ * a Λ S * (a Λ S' * f S'))
          fun Λ ↦ continuous_const.mul ((ha Λ).mul hf)).symm
    _ = ∫ S', kerD a D S S' * f S' ∂μ := by rw [hpt]

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
lemma continuous_kerD (ha : ∀ Γ, Continuous (a Γ)) (D : I → ℝ) (S : X) :
    Continuous (fun S' ↦ kerD a D S S') := by
  unfold kerD
  exact continuous_finsetSum _ fun Λ _ ↦ continuous_const.mul (ha Λ)

/-- The Cauchy–Schwarz inequality for two continuous functions. -/
lemma integral_mul_sq_le {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ S, f S * g S ∂μ) ^ 2 ≤ (∫ S, f S * f S ∂μ) * (∫ S, g S * g S ∂μ) := by
  have h := Aperanton.SliceInsertionTrace4D.integral_mul_mul_sq_le μ hf hg
    (o := fun _ ↦ (1 : ℝ)) continuous_const (B := 1) (fun _ ↦ by simp) zero_le_one
  simp only [mul_one, one_pow, one_mul] at h
  exact h

/-- A bounded factor comes out of the square integral with the square of its bound. -/
lemma integral_mul_sq_le_of_bound {o f : X → ℝ} (ho : Continuous o) (hf : Continuous f) {b : ℝ}
    (hb : ∀ S, |o S| ≤ b) :
    ∫ S, (o S * f S) * (o S * f S) ∂μ ≤ b ^ 2 * ∫ S, f S * f S ∂μ := by
  rw [← integral_const_mul]
  refine integral_mono (integrable_of_continuous μ ((ho.mul hf).mul (ho.mul hf)))
    ((integrable_of_continuous μ (hf.mul hf)).const_mul _) fun S ↦ ?_
  have h1 : o S ^ 2 ≤ b ^ 2 := by
    rw [← sq_abs (o S)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb S) 2
  show o S * f S * (o S * f S) ≤ b ^ 2 * (f S * f S)
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (mul_self_nonneg (f S))]

/-- **WG1 (BESSEL).** If the Gram form is at most `lam` times the square norm of the coefficients,
the square norm of the pairing vector of a function is at most `lam` times its square integral. -/
theorem bessel (ha : ∀ Γ, Continuous (a Γ)) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : ∀ p : I → ℝ, p ⬝ᵥ gram μ a *ᵥ p ≤ lam * (p ⬝ᵥ p)) {f : X → ℝ} (hf : Continuous f) :
    pr μ a f ⬝ᵥ pr μ a f ≤ lam * ∫ S, f S * f S ∂μ := by
  set q := pr μ a f with hq
  have hS0 : 0 ≤ q ⬝ᵥ q := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (q i)
  have hN0 : 0 ≤ ∫ S, f S * f S ∂μ := integral_nonneg fun S ↦ mul_self_nonneg (f S)
  have h1 : q ⬝ᵥ q = ∫ S, comb a q S * f S ∂μ := dot_pr μ a ha hf q
  have hcs := integral_mul_sq_le μ (continuous_comb a ha q) hf
  rw [← h1, ← gram_dot μ a ha q q] at hcs
  have h2 : (q ⬝ᵥ q) ^ 2 ≤ (lam * ∫ S, f S * f S ∂μ) * (q ⬝ᵥ q) := by
    calc (q ⬝ᵥ q) ^ 2 ≤ (q ⬝ᵥ gram μ a *ᵥ q) * ∫ S, f S * f S ∂μ := hcs
      _ ≤ (lam * (q ⬝ᵥ q)) * ∫ S, f S * f S ∂μ := mul_le_mul_of_nonneg_right (hlam q) hN0
      _ = (lam * ∫ S, f S * f S ∂μ) * (q ⬝ᵥ q) := by ring
  exact le_of_sq_le_mul hS0 (mul_nonneg hlam0 hN0) h2

end Features

/-! ## Part 2. The block of a slab -/

section Blocks

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ] {I : Type*} [Fintype I] [DecidableEq I] (a : I → X → ℝ)

/-- **THE BLOCK OF A SLAB**: the first slice function `o`, then for every layer its weight on the
labels and the function of the next slice. -/
def block : List ((I → ℝ) × (X → ℝ)) → (X → ℝ) → Matrix I I ℝ
  | [], o => insG μ a o
  | p :: l, o => insG μ a o * Matrix.diagonal p.1 * block l p.2

/-- The function whose pairing vector is the block applied to `v`. -/
def blockFn : List ((I → ℝ) × (X → ℝ)) → (X → ℝ) → (I → ℝ) → X → ℝ
  | [], o, v => fun S ↦ o S * comb a v S
  | p :: l, o, v => fun S ↦ o S * comb a (fun Λ ↦ p.1 Λ * pr μ a (blockFn l p.2 v) Λ) S

/-- **A SLAB WITH ITS CONSTANT**: the slice functions are continuous and bounded, the kernel of
every layer weight is dominated by the kernel of the weight `1`, and the constant is the product of
the bounds. -/
inductive SlabBound : List ((I → ℝ) × (X → ℝ)) → (X → ℝ) → ℝ → Prop
  | nil {o : X → ℝ} {b : ℝ} (ho : Continuous o) (hb0 : 0 ≤ b) (hb : ∀ S, |o S| ≤ b) :
      SlabBound [] o b
  | cons {D : I → ℝ} {o' : X → ℝ} {l : List ((I → ℝ) × (X → ℝ))} {C : ℝ} {o : X → ℝ} {b c : ℝ}
      (ho : Continuous o) (hb0 : 0 ≤ b) (hb : ∀ S, |o S| ≤ b) (hc : 0 ≤ c)
      (hdom : ∀ S S', |kerD a D S S'| ≤ c * kerD a (fun _ ↦ 1) S S')
      (h : SlabBound l o' C) : SlabBound ((D, o') :: l) o (b * c * C)

/-- The block applied to a vector is the pairing vector of `blockFn`, a continuous function. -/
theorem block_mulVec (ha : ∀ Γ, Continuous (a Γ)) (v : I → ℝ)
    {l : List ((I → ℝ) × (X → ℝ))} {o : X → ℝ} {C : ℝ} (h : SlabBound a l o C) :
    block μ a l o *ᵥ v = pr μ a (blockFn μ a l o v) ∧ Continuous (blockFn μ a l o v) := by
  induction h with
  | @nil o b ho hb0 hb =>
    exact ⟨insG_mulVec μ a ha ho v, ho.mul (continuous_comb a ha v)⟩
  | @cons D o' l C o b c ho hb0 hb hc hdom h ih =>
    obtain ⟨ih1, -⟩ := ih
    refine ⟨?_, ho.mul (continuous_comb a ha _)⟩
    show (insG μ a o * Matrix.diagonal D * block μ a l o') *ᵥ v = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih1, insG_mulVec μ a ha ho]
    have e : Matrix.diagonal D *ᵥ pr μ a (blockFn μ a l o' v) =
        fun Λ ↦ D Λ * pr μ a (blockFn μ a l o' v) Λ :=
      funext fun Λ ↦ Matrix.mulVec_diagonal _ _ Λ
    rw [e]
    rfl

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] [DecidableEq I] in
/-- `blockFn` is continuous. -/
lemma continuous_blockFn (ha : ∀ Γ, Continuous (a Γ)) (v : I → ℝ)
    {l : List ((I → ℝ) × (X → ℝ))} {o : X → ℝ} {C : ℝ} (h : SlabBound a l o C) :
    Continuous (blockFn μ a l o v) := by
  cases h with
  | nil ho hb0 hb => exact ho.mul (continuous_comb a ha v)
  | cons ho hb0 hb hc hdom h => exact ho.mul (continuous_comb a ha _)

omit [DecidableEq I] in
/-- The square integral of `blockFn` is at most the square of the constant times `lam` to the
number of layers, times the Gram form of `v`. -/
theorem blockFn_sq_le (ha : ∀ Γ, Continuous (a Γ)) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : ∀ p : I → ℝ, p ⬝ᵥ gram μ a *ᵥ p ≤ lam * (p ⬝ᵥ p)) (v : I → ℝ)
    {l : List ((I → ℝ) × (X → ℝ))} {o : X → ℝ} {C : ℝ} (h : SlabBound a l o C) :
    0 ≤ C ∧ ∫ S, blockFn μ a l o v S * blockFn μ a l o v S ∂μ ≤
        (C * lam ^ l.length) ^ 2 * (v ⬝ᵥ gram μ a *ᵥ v) := by
  induction h with
  | @nil o b ho hb0 hb =>
    refine ⟨hb0, ?_⟩
    have h1 := integral_mul_sq_le_of_bound μ ho (continuous_comb a ha v) hb
    have e : (b * lam ^ ([] : List ((I → ℝ) × (X → ℝ))).length) ^ 2 = b ^ 2 := by
      rw [List.length_nil, pow_zero, mul_one]
    rw [e, gram_dot μ a ha v v]
    exact h1
  | @cons D o' l C o b c ho hb0 hb hc hdom h ih =>
    obtain ⟨hC0, ihN⟩ := ih
    have hψc : Continuous (blockFn μ a l o' v) := continuous_blockFn μ a ha v h
    refine ⟨mul_nonneg (mul_nonneg hb0 hc) hC0, ?_⟩
    set ψ : X → ℝ := blockFn μ a l o' v with hψ
    set φ : X → ℝ := fun S ↦ comb a (fun Λ ↦ D Λ * pr μ a ψ Λ) S with hφ
    set q : I → ℝ := pr μ a (fun S ↦ |ψ S|) with hq
    have hφc : Continuous φ := continuous_comb a ha _
    have hχc : Continuous (comb a q) := continuous_comb a ha q
    have hpt : ∀ S, φ S * φ S ≤ (c * comb a q S) * (c * comb a q S) := by
      intro S
      have e1 : φ S = ∫ S', kerD a D S S' * ψ S' ∂μ := comb_weight_pr μ a ha hψc D S
      have e2 : comb a q S = ∫ S', kerD a (fun _ ↦ 1) S S' * |ψ S'| ∂μ := by
        have h2 := comb_weight_pr μ a ha hψc.abs (fun _ ↦ 1) S
        simp only [one_mul] at h2
        exact h2
      have hle : |φ S| ≤ c * comb a q S := by
        rw [e1, e2, ← integral_const_mul]
        refine le_trans abs_integral_le_integral_abs ?_
        refine integral_mono
          (integrable_of_continuous μ ((continuous_kerD a ha D S).mul hψc).abs)
          ((integrable_of_continuous μ
            ((continuous_kerD a ha (fun _ ↦ 1) S).mul hψc.abs)).const_mul c) fun S' ↦ ?_
        show |kerD a D S S' * ψ S'| ≤ c * (kerD a (fun _ ↦ 1) S S' * |ψ S'|)
        rw [abs_mul]
        calc |kerD a D S S'| * |ψ S'| ≤ (c * kerD a (fun _ ↦ 1) S S') * |ψ S'| :=
              mul_le_mul_of_nonneg_right (hdom S S') (abs_nonneg _)
          _ = c * (kerD a (fun _ ↦ 1) S S' * |ψ S'|) := by ring
      calc φ S * φ S = |φ S| * |φ S| := (abs_mul_abs_self _).symm
        _ ≤ (c * comb a q S) * (c * comb a q S) :=
            mul_self_le_mul_self (abs_nonneg _) hle
    have hI1 : ∫ S, φ S * φ S ∂μ ≤ c ^ 2 * ∫ S, comb a q S * comb a q S ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono (integrable_of_continuous μ (hφc.mul hφc))
        ((integrable_of_continuous μ (hχc.mul hχc)).const_mul _) fun S ↦ ?_
      calc φ S * φ S ≤ (c * comb a q S) * (c * comb a q S) := hpt S
        _ = c ^ 2 * (comb a q S * comb a q S) := by ring
    have hI4 : q ⬝ᵥ q ≤ lam * ∫ S, |ψ S| * |ψ S| ∂μ := bessel μ a ha hlam0 hlam hψc.abs
    have hI5 : ∫ S, |ψ S| * |ψ S| ∂μ = ∫ S, ψ S * ψ S ∂μ := by
      simp only [abs_mul_abs_self]
    have hφN : ∫ S, φ S * φ S ∂μ ≤ c ^ 2 * lam ^ 2 * ∫ S, ψ S * ψ S ∂μ := by
      calc ∫ S, φ S * φ S ∂μ ≤ c ^ 2 * (q ⬝ᵥ gram μ a *ᵥ q) := by
            rw [gram_dot μ a ha q q]
            exact hI1
        _ ≤ c ^ 2 * (lam * (lam * ∫ S, ψ S * ψ S ∂μ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
            calc q ⬝ᵥ gram μ a *ᵥ q ≤ lam * (q ⬝ᵥ q) := hlam q
              _ ≤ lam * (lam * ∫ S, ψ S * ψ S ∂μ) :=
                  mul_le_mul_of_nonneg_left (by rw [← hI5]; exact hI4) hlam0
        _ = c ^ 2 * lam ^ 2 * ∫ S, ψ S * ψ S ∂μ := by ring
    have h1 := integral_mul_sq_le_of_bound μ ho hφc hb
    have hlen : ((D, o') :: l).length = l.length + 1 := List.length_cons
    calc ∫ S, blockFn μ a ((D, o') :: l) o v S * blockFn μ a ((D, o') :: l) o v S ∂μ
        = ∫ S, (o S * φ S) * (o S * φ S) ∂μ := rfl
      _ ≤ b ^ 2 * ∫ S, φ S * φ S ∂μ := h1
      _ ≤ b ^ 2 * (c ^ 2 * lam ^ 2 * ∫ S, ψ S * ψ S ∂μ) :=
          mul_le_mul_of_nonneg_left hφN (sq_nonneg b)
      _ ≤ b ^ 2 * (c ^ 2 * lam ^ 2 * ((C * lam ^ l.length) ^ 2 * (v ⬝ᵥ gram μ a *ᵥ v))) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg b)
          exact mul_le_mul_of_nonneg_left ihN (by positivity)
      _ = (b * c * C * lam ^ ((D, o') :: l).length) ^ 2 * (v ⬝ᵥ gram μ a *ᵥ v) := by
          rw [hlen, pow_succ]
          ring

/-- **WG2 (THE BLOCK).** A slab of `w` layers is one matrix with a bound relative to the Gram
matrix: the product of the constants times `lam ^ w`, at every `lam ≥ 0` with the Rayleigh bound. -/
theorem block_GBound (ha : ∀ Γ, Continuous (a Γ)) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : ∀ p : I → ℝ, p ⬝ᵥ gram μ a *ᵥ p ≤ lam * (p ⬝ᵥ p))
    {l : List ((I → ℝ) × (X → ℝ))} {o : X → ℝ} {C : ℝ} (h : SlabBound a l o C) :
    GBound (gram μ a) (block μ a l o) (C * lam ^ l.length) := by
  have hC0 := (blockFn_sq_le μ a ha hlam0 hlam 0 h).1
  refine ⟨mul_nonneg hC0 (pow_nonneg hlam0 _), fun u v ↦ ?_⟩
  obtain ⟨hmv, hcont⟩ := block_mulVec μ a ha v h
  obtain ⟨-, hN⟩ := blockFn_sq_le μ a ha hlam0 hlam v h
  rw [hmv, dot_pr μ a ha hcont u]
  have hcs := integral_mul_sq_le μ (continuous_comb a ha u) hcont
  rw [← gram_dot μ a ha u u] at hcs
  have hu0 : 0 ≤ u ⬝ᵥ gram μ a *ᵥ u := by
    rw [gram_dot μ a ha u u]
    exact integral_nonneg fun S ↦ mul_self_nonneg _
  calc (∫ S, comb a u S * blockFn μ a l o v S ∂μ) ^ 2
      ≤ (u ⬝ᵥ gram μ a *ᵥ u) * ∫ S, blockFn μ a l o v S * blockFn μ a l o v S ∂μ := hcs
    _ ≤ (u ⬝ᵥ gram μ a *ᵥ u) * ((C * lam ^ l.length) ^ 2 * (v ⬝ᵥ gram μ a *ᵥ v)) :=
        mul_le_mul_of_nonneg_left hN hu0
    _ = (C * lam ^ l.length) ^ 2 * (u ⬝ᵥ gram μ a *ᵥ u) * (v ⬝ᵥ gram μ a *ᵥ v) := by ring

end Blocks

/-! ## Part 3. The variance form in the eigenframe -/

section Frame

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- The sum of the squares of a column is at most `c² x_j`. -/
lemma WB_colsum {x : I → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) {Q : Matrix I I ℝ} {c : ℝ}
    (h : WB x Q c) (j : I) : ∑ i, Q i j ^ 2 ≤ c ^ 2 * x j := by
  classical
  set S := ∑ i, Q i j ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h1 := h.2 (fun i ↦ Q i j) (Pi.single j 1)
  have e1 : (fun i ↦ Q i j) ⬝ᵥ Q *ᵥ Pi.single j (1 : ℝ) = S := by
    rw [dot_single_right]
    exact Finset.sum_congr rfl fun i _ ↦ (sq (Q i j)).symm
  have e2 : wnorm x (fun i ↦ Q i j) ≤ S := by
    unfold wnorm
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h3 := mul_le_mul_of_nonneg_right (hx1 i) (sq_nonneg (Q i j))
    rw [one_mul] at h3
    exact h3
  rw [e1, wnorm_single] at h1
  have h2 : S ^ 2 ≤ c ^ 2 * x j * S := by
    calc S ^ 2 ≤ c ^ 2 * wnorm x (fun i ↦ Q i j) * x j := h1
      _ ≤ c ^ 2 * S * x j :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 (sq_nonneg c)) (hx0 j)
      _ = c ^ 2 * x j * S := by ring
  exact le_of_sq_le_mul hS0 (mul_nonneg (sq_nonneg c) (hx0 j)) h2

/-- **THE CONNECTED REFLECTED CORRELATION IN THE EIGENFRAME**: the numerator is the trace of
`Pᵀ x^g P x^g'`, the mean is the trace of `P x^s`, both over the trace of `x^n`. -/
def cv (x : I → ℝ) (P : Matrix I I ℝ) (g g' s n : ℕ) : ℝ :=
  (∑ j, ∑ i, P i j * x i ^ g * (P i j * x j ^ g')) / (∑ i, x i ^ n) -
    ((∑ i, P i i * x i ^ s) / (∑ i, x i ^ n)) ^ 2

/-- The part of the numerator that passes through the top level on the long side. -/
def vacPart (x : I → ℝ) (P : Matrix I I ℝ) (i₀ : I) (g : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.erase i₀, P i i₀ ^ 2 * x i ^ g

lemma vacPart_nonneg {x : I → ℝ} (hx0 : ∀ i, 0 ≤ x i) (P : Matrix I I ℝ) (i₀ : I) (g : ℕ) :
    0 ≤ vacPart x P i₀ g :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg (hx0 i) g)

/-- The top-level part decays at the rate of the excited weights. -/
lemma vacPart_add_le {x : I → ℝ} (hx0 : ∀ i, 0 ≤ x i) {xb : ℝ}
    (hxb : ∀ i, i ≠ i₀ → x i ≤ xb) (P : Matrix I I ℝ) (g h : ℕ) :
    vacPart x P i₀ (g + h) ≤ xb ^ h * vacPart x P i₀ g := by
  unfold vacPart
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
  have h1 : x i ^ h ≤ xb ^ h := pow_le_pow_left₀ (hx0 i) (hxb i hne) h
  have h2 : 0 ≤ P i i₀ ^ 2 * x i ^ g := mul_nonneg (sq_nonneg _) (pow_nonneg (hx0 i) g)
  calc P i i₀ ^ 2 * x i ^ (g + h) = (P i i₀ ^ 2 * x i ^ g) * x i ^ h := by rw [pow_add]; ring
    _ ≤ (P i i₀ ^ 2 * x i ^ g) * xb ^ h := mul_le_mul_of_nonneg_left h1 h2
    _ = xb ^ h * (P i i₀ ^ 2 * x i ^ g) := by ring

/-- The real inequality behind `cv_sub_vac`. -/
lemma cv_arith (α m W E ρ K r₁ r₂ : ℝ) (hK : 0 ≤ K) (hα : |α| ≤ K) (hm : |m| ≤ K * r₂)
    (hW0 : 0 ≤ W) (hE0 : 0 ≤ E) (hWE : W + E ≤ 2 * K ^ 2 * r₁) (hρ : 0 ≤ ρ) (hr₁ : 0 ≤ r₁)
    (hr₂ : 0 ≤ r₂) :
    |(α ^ 2 + W + E) / (1 + ρ) - ((α + m) / (1 + ρ)) ^ 2| ≤
      K ^ 2 * (ρ + 2 * r₁ + 2 * r₂ + r₂ ^ 2) := by
  set Z := 1 + ρ with hZ
  have hZ1 : 1 ≤ Z := by linarith
  have hZpos : 0 < Z := by linarith
  have hZ2 : 1 ≤ Z ^ 2 := by nlinarith
  have hZZ : Z ≤ Z ^ 2 := by nlinarith
  have hα2 : α ^ 2 ≤ K ^ 2 := by
    rw [← sq_abs α]
    exact pow_le_pow_left₀ (abs_nonneg _) hα 2
  have hKr : 0 ≤ K * r₂ := mul_nonneg hK hr₂
  have hm2 : m ^ 2 ≤ (K * r₂) ^ 2 := by
    rw [← sq_abs m]
    exact pow_le_pow_left₀ (abs_nonneg _) hm 2
  have hαm : |α * m| ≤ K * (K * r₂) := by
    rw [abs_mul]
    exact mul_le_mul hα hm (abs_nonneg _) hK
  obtain ⟨hαm1, hαm2⟩ := abs_le.mp hαm
  have e : (α ^ 2 + W + E) / Z - ((α + m) / Z) ^ 2 =
      ((α ^ 2 + W + E) * Z - (α + m) ^ 2) / Z ^ 2 := by
    field_simp
  rw [e]
  have hB0 : 0 ≤ K ^ 2 * (ρ + 2 * r₁ + 2 * r₂ + r₂ ^ 2) := by positivity
  have hnum : (α ^ 2 + W + E) * Z - (α + m) ^ 2 =
      α ^ 2 * ρ + (W + E) * Z - 2 * (α * m) - m ^ 2 := by
    rw [hZ]
    ring
  have hWEZ : (W + E) * Z ≤ 2 * K ^ 2 * r₁ * Z := mul_le_mul_of_nonneg_right hWE hZpos.le
  have hWEZ0 : 0 ≤ (W + E) * Z := mul_nonneg (add_nonneg hW0 hE0) hZpos.le
  have hαρ : α ^ 2 * ρ ≤ K ^ 2 * ρ := mul_le_mul_of_nonneg_right hα2 hρ
  have hαρ0 : 0 ≤ α ^ 2 * ρ := mul_nonneg (sq_nonneg _) hρ
  have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
  -- the three pieces of the bound, each multiplied by `Z ^ 2 ≥ 1`
  have t1 : K ^ 2 * ρ ≤ K ^ 2 * ρ * Z ^ 2 := by
    have := mul_le_mul_of_nonneg_left hZ2 (mul_nonneg hK2 hρ)
    linarith
  have t2 : 2 * K ^ 2 * r₁ * Z ≤ 2 * K ^ 2 * r₁ * Z ^ 2 :=
    mul_le_mul_of_nonneg_left hZZ (by positivity)
  have t3 : 2 * K ^ 2 * r₂ ≤ 2 * K ^ 2 * r₂ * Z ^ 2 := by
    have := mul_le_mul_of_nonneg_left hZ2 (show 0 ≤ 2 * K ^ 2 * r₂ by positivity)
    linarith
  have t4 : K ^ 2 * r₂ ^ 2 ≤ K ^ 2 * r₂ ^ 2 * Z ^ 2 := by
    have := mul_le_mul_of_nonneg_left hZ2 (show 0 ≤ K ^ 2 * r₂ ^ 2 by positivity)
    linarith
  have hexp : K ^ 2 * (ρ + 2 * r₁ + 2 * r₂ + r₂ ^ 2) * Z ^ 2 =
      K ^ 2 * ρ * Z ^ 2 + 2 * K ^ 2 * r₁ * Z ^ 2 + 2 * K ^ 2 * r₂ * Z ^ 2 +
        K ^ 2 * r₂ ^ 2 * Z ^ 2 := by ring
  have hm2' : m ^ 2 ≤ K ^ 2 * r₂ ^ 2 := by
    have : (K * r₂) ^ 2 = K ^ 2 * r₂ ^ 2 := by ring
    linarith
  have hKK : K * (K * r₂) = K ^ 2 * r₂ := by ring
  rw [abs_le]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    rw [hnum]
    nlinarith [sq_nonneg m]
  · rw [div_le_iff₀ (by positivity)]
    rw [hnum]
    nlinarith [sq_nonneg m]

/-- **THE NUMERATOR SPLITS** by the top index: the top entry, the part through the top level on
the long side, the part through it on the short side, and the part off it. -/
lemma num_split {x : I → ℝ} (i₀ : I) (hi₀ : x i₀ = 1) (P : Matrix I I ℝ) (g g' : ℕ) :
    ∑ j, ∑ i, P i j * x i ^ g * (P i j * x j ^ g') =
      P i₀ i₀ ^ 2 + vacPart x P i₀ g +
        ∑ j ∈ Finset.univ.erase i₀, P i₀ j ^ 2 * x j ^ g' +
        ∑ j ∈ Finset.univ.erase i₀, ∑ i ∈ Finset.univ.erase i₀,
          P i j ^ 2 * x i ^ g * x j ^ g' := by
  have hin : ∀ j, ∑ i, P i j * x i ^ g * (P i j * x j ^ g') =
      P i₀ j ^ 2 * x j ^ g' +
        ∑ i ∈ Finset.univ.erase i₀, P i j ^ 2 * x i ^ g * x j ^ g' := by
    intro j
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hi₀, one_pow]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hout : ∑ j, ∑ i, P i j * x i ^ g * (P i j * x j ^ g') =
      ∑ j, (P i₀ j ^ 2 * x j ^ g' +
        ∑ i ∈ Finset.univ.erase i₀, P i j ^ 2 * x i ^ g * x j ^ g') :=
    Finset.sum_congr rfl fun j _ ↦ hin j
  rw [hout, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hi₀, one_pow,
    Finset.sum_add_distrib]
  have hv : ∑ i ∈ Finset.univ.erase i₀, P i i₀ ^ 2 * x i ^ g * 1 = vacPart x P i₀ g := by
    unfold vacPart
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hv]
  ring

/-- **THE CORRELATION IS THE TOP-LEVEL PART UP TO THE WEIGHT OF THE EXCITED LEVELS.** -/
lemma cv_sub_vac {x : I → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (i₀ : I)
    (hi₀ : x i₀ = 1) {P : Matrix I I ℝ} {K : ℝ} (hP : WB x P K) (g g' s n : ℕ) :
    |cv x P g g' s n - vacPart x P i₀ g / (∑ i, x i ^ n)| ≤
      K ^ 2 * (rsum x i₀ n + 2 * rsum x i₀ (g' + 1) + 2 * rsum x i₀ (s + 1) +
        rsum x i₀ (s + 1) ^ 2) := by
  have hK := hP.1
  set α := P i₀ i₀ with hα
  set V := vacPart x P i₀ g with hV
  set W := ∑ j ∈ Finset.univ.erase i₀, P i₀ j ^ 2 * x j ^ g' with hW
  set E := ∑ j ∈ Finset.univ.erase i₀, ∑ i ∈ Finset.univ.erase i₀,
    P i j ^ 2 * x i ^ g * x j ^ g' with hE
  set m := ∑ i ∈ Finset.univ.erase i₀, P i i * x i ^ s with hm
  have hZ := sum_pow_eq_one_add_rsum i₀ hi₀ n
  have hρ := rsum_nonneg hx0 i₀ n
  have hr₁ := rsum_nonneg hx0 i₀ (g' + 1)
  have hr₂ := rsum_nonneg hx0 i₀ (s + 1)
  have hnum := num_split i₀ hi₀ P g g'
  have hmean : ∑ i, P i i * x i ^ s = α + m := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hi₀, one_pow, mul_one]
  have hαK : |α| ≤ K := by
    apply abs_le_of_sq_le hK
    have h1 := hP.entry i₀ i₀
    rw [hi₀] at h1
    linarith
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (sq_nonneg _) (pow_nonneg (hx0 j) g')
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (hx0 i) g)) (pow_nonneg (hx0 j) g')
  have hWle : W ≤ K ^ 2 * rsum x i₀ (g' + 1) := by
    unfold rsum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h1 := hP.entry i₀ j
    rw [hi₀, mul_one] at h1
    calc P i₀ j ^ 2 * x j ^ g' ≤ (K ^ 2 * x j) * x j ^ g' :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg (hx0 j) g')
      _ = K ^ 2 * x j ^ (g' + 1) := by rw [pow_succ]; ring
  have hEle : E ≤ K ^ 2 * rsum x i₀ (g' + 1) := by
    unfold rsum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hcol := WB_colsum hx0 hx1 hP j
    have h1 : ∑ i ∈ Finset.univ.erase i₀, P i j ^ 2 * x i ^ g * x j ^ g' ≤
        (∑ i, P i j ^ 2) * x j ^ g' := by
      rw [Finset.sum_mul]
      refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun i _ _ ↦
          mul_nonneg (sq_nonneg _) (pow_nonneg (hx0 j) g'))
      have hxg : x i ^ g ≤ 1 := pow_le_one₀ (hx0 i) (hx1 i)
      have h2 : P i j ^ 2 * x i ^ g ≤ P i j ^ 2 := by
        have := mul_le_mul_of_nonneg_left hxg (sq_nonneg (P i j))
        rw [mul_one] at this
        exact this
      exact mul_le_mul_of_nonneg_right h2 (pow_nonneg (hx0 j) g')
    calc ∑ i ∈ Finset.univ.erase i₀, P i j ^ 2 * x i ^ g * x j ^ g'
        ≤ (∑ i, P i j ^ 2) * x j ^ g' := h1
      _ ≤ (K ^ 2 * x j) * x j ^ g' := mul_le_mul_of_nonneg_right hcol (pow_nonneg (hx0 j) g')
      _ = K ^ 2 * x j ^ (g' + 1) := by rw [pow_succ]; ring
  have hmle : |m| ≤ K * rsum x i₀ (s + 1) := by
    unfold rsum
    rw [Finset.mul_sum]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ ↦ ?_)
    have h1 := hP.entry i i
    have h2 : |P i i| ≤ K * x i := by
      apply abs_le_of_sq_le (mul_nonneg hK (hx0 i))
      have : (K * x i) ^ 2 = K ^ 2 * x i * x i := by ring
      rw [this]
      exact h1
    rw [abs_mul, abs_of_nonneg (pow_nonneg (hx0 i) s)]
    calc |P i i| * x i ^ s ≤ (K * x i) * x i ^ s :=
          mul_le_mul_of_nonneg_right h2 (pow_nonneg (hx0 i) s)
      _ = K * x i ^ (s + 1) := by rw [pow_succ]; ring
  have harith := cv_arith α m W E (rsum x i₀ n) K (rsum x i₀ (g' + 1)) (rsum x i₀ (s + 1))
    hK hαK hmle hW0 hE0 (by linarith) hρ hr₁ hr₂
  have e : cv x P g g' s n - V / (∑ i, x i ^ n) =
      (α ^ 2 + W + E) / (1 + rsum x i₀ n) - ((α + m) / (1 + rsum x i₀ n)) ^ 2 := by
    unfold cv
    rw [hnum, hmean, hZ]
    have hZpos : (1 + rsum x i₀ n) ≠ 0 := by linarith
    field_simp
    ring
  rw [e]
  exact harith

/-- **WG3 (THE VARIANCE FORM IN THE EIGENFRAME).** A shift by `h` steps on the short side
multiplies the correlation by at most `θ ≥ xb ^ h`, up to twice the weight of the excited levels
on the long side. -/
theorem core_variance {x : I → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (i₀ : I)
    (hi₀ : x i₀ = 1) {xb : ℝ} (hxb0 : 0 ≤ xb) (hxb : ∀ i, i ≠ i₀ → x i ≤ xb)
    {P : Matrix I I ℝ} {K : ℝ} (hP : WB x P K) (g h g' s n : ℕ) {θ : ℝ} (hθ : xb ^ h ≤ θ)
    (hθ1 : θ ≤ 1) :
    |cv x P (g + h) g' s n| ≤ θ * cv x P g (g' + h) s n +
      2 * (K ^ 2 * (rsum x i₀ n + 2 * rsum x i₀ (g' + 1) + 2 * rsum x i₀ (s + 1) +
        rsum x i₀ (s + 1) ^ 2)) := by
  set ε := K ^ 2 * (rsum x i₀ n + 2 * rsum x i₀ (g' + 1) + 2 * rsum x i₀ (s + 1) +
    rsum x i₀ (s + 1) ^ 2) with hε
  have hZ := sum_pow_eq_one_add_rsum i₀ hi₀ n
  have hρ := rsum_nonneg hx0 i₀ n
  have hZpos : 0 < ∑ i, x i ^ n := by rw [hZ]; linarith
  have hθ0 : 0 ≤ θ := le_trans (pow_nonneg hxb0 h) hθ
  have hA := cv_sub_vac hx0 hx1 i₀ hi₀ hP (g + h) g' s n
  have hB := cv_sub_vac hx0 hx1 i₀ hi₀ hP g (g' + h) s n
  have hanti : rsum x i₀ (g' + h + 1) ≤ rsum x i₀ (g' + 1) :=
    rsum_anti hx0 hx1 i₀ (by omega)
  have hε0 : 0 ≤ ε := by
    have h1 := rsum_nonneg hx0 i₀ (g' + 1)
    have h2 := rsum_nonneg hx0 i₀ (s + 1)
    positivity
  have hB' : |cv x P g (g' + h) s n - vacPart x P i₀ g / (∑ i, x i ^ n)| ≤ ε := by
    refine le_trans hB ?_
    rw [hε]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg K)
    linarith
  set w₁ := vacPart x P i₀ (g + h) / (∑ i, x i ^ n) with hw₁
  set w₀ := vacPart x P i₀ g / (∑ i, x i ^ n) with hw₀
  have hw₁0 : 0 ≤ w₁ := div_nonneg (vacPart_nonneg hx0 P i₀ _) hZpos.le
  have hw₀0 : 0 ≤ w₀ := div_nonneg (vacPart_nonneg hx0 P i₀ _) hZpos.le
  have hw : w₁ ≤ θ * w₀ := by
    have h1 : vacPart x P i₀ (g + h) ≤ θ * vacPart x P i₀ g :=
      le_trans (vacPart_add_le hx0 hxb P g h)
        (mul_le_mul_of_nonneg_right hθ (vacPart_nonneg hx0 P i₀ g))
    rw [hw₁, hw₀, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 hZpos.le
  obtain ⟨hA1, hA2⟩ := abs_le.mp hA
  obtain ⟨hB1, hB2⟩ := abs_le.mp hB'
  have hθB : θ * (w₀ - ε) ≤ θ * cv x P g (g' + h) s n :=
    mul_le_mul_of_nonneg_left (by linarith) hθ0
  have hθε : θ * ε ≤ ε := by
    have := mul_le_mul_of_nonneg_right hθ1 hε0
    linarith
  have hθw : 0 ≤ θ * w₀ := mul_nonneg hθ0 hw₀0
  rw [abs_le]
  constructor <;> nlinarith

/-- **WG3 WITH A RATE.** If the sum of the `N`-th powers of the excited weights is at most
`η ≤ 1`: the shift by `h` multiplies the correlation by at most `η ^ (h / N)`, up to
`12 K² η ^ ⌊(g' + 1) / N⌋`. -/
theorem core_variance_eta {x : I → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (i₀ : I)
    (hi₀ : x i₀ = 1) {xb : ℝ} (hxb0 : 0 ≤ xb) (hxb : ∀ i, i ≠ i₀ → x i ≤ xb)
    {P : Matrix I I ℝ} {K : ℝ} (hP : WB x P K) {N : ℕ} (hN : 0 < N) {η : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) (hrN : rsum x i₀ N ≤ η) (hxbN : xb ^ N ≤ η) (g h g' s n : ℕ)
    (hg' : N ≤ g' + 1) (hn : g' + 1 ≤ n) (hs : g' ≤ s) :
    |cv x P (g + h) g' s n| ≤ η ^ ((h : ℝ) / (N : ℝ)) * cv x P g (g' + h) s n +
      12 * K ^ 2 * η ^ ((g' + 1) / N) := by
  have hθ : xb ^ h ≤ η ^ ((h : ℝ) / (N : ℝ)) := pow_le_rpow_of_pow_le hxb0 hη0 hN hxbN h
  have hθ1 : η ^ ((h : ℝ) / (N : ℝ)) ≤ 1 := Real.rpow_le_one hη0 hη1 (by positivity)
  have hcore := core_variance hx0 hx1 i₀ hi₀ hxb0 hxb hP g h g' s n hθ hθ1
  refine le_trans hcore ?_
  set J := (g' + 1) / N with hJ
  have hJ1 : 1 ≤ J := (Nat.one_le_div_iff hN).mpr hg'
  have hNJ : N * J ≤ g' + 1 := Nat.mul_div_le (g' + 1) N
  have hηJ0 : 0 ≤ η ^ J := pow_nonneg hη0 J
  have hηJ1 : η ^ J ≤ 1 := pow_le_one₀ hη0 hη1
  have hr : ∀ k, g' + 1 ≤ k → rsum x i₀ k ≤ η ^ J := by
    intro k hk
    calc rsum x i₀ k ≤ rsum x i₀ (N * J) := rsum_anti hx0 hx1 i₀ (le_trans hNJ hk)
      _ ≤ rsum x i₀ N ^ J := rsum_mul_le hx0 i₀ N J hJ1
      _ ≤ η ^ J := pow_le_pow_left₀ (rsum_nonneg hx0 i₀ N) hrN J
  have hr0 : ∀ k, 0 ≤ rsum x i₀ k := fun k ↦ rsum_nonneg hx0 i₀ k
  have t1 := hr (g' + 1) le_rfl
  have t2 := hr n hn
  have t3 := hr (s + 1) (by omega)
  have t4 : rsum x i₀ (s + 1) ^ 2 ≤ η ^ J := by
    calc rsum x i₀ (s + 1) ^ 2 = rsum x i₀ (s + 1) * rsum x i₀ (s + 1) := sq _
      _ ≤ η ^ J * 1 := mul_le_mul t3 (le_trans t3 hηJ1) (hr0 _) hηJ0
      _ = η ^ J := mul_one _
  have hsum : rsum x i₀ n + 2 * rsum x i₀ (g' + 1) + 2 * rsum x i₀ (s + 1) +
      rsum x i₀ (s + 1) ^ 2 ≤ 6 * η ^ J := by linarith
  have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
  have := mul_le_mul_of_nonneg_left hsum hK2
  linarith

/-! ## Part 4. The cyclic trace of a reflected pair of blocks -/

/-- The powers of the top eigenvalue cancel between the traces of the blocks and of `G ^ n`. -/
lemma frame_arith (A E X M Z : ℝ) (hA : A ≠ 0) (hE : E ≠ 0) (hZ : Z ≠ 0) :
    E * X / (A * A * E * Z) - (A * E * M / (A * A * E * Z)) ^ 2 =
      (A * A)⁻¹ * (X / Z - (M / Z) ^ 2) := by
  field_simp

/-- **WG4 IN A GIVEN EIGENFRAME.** -/
theorem variance_cluster_of_frame {G U : Matrix I I ℝ} {lam : I → ℝ}
    (hspec : G = U * Matrix.diagonal lam * Uᵀ) (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1)
    (hlam : ∀ i, 0 ≤ lam i) (i₀ : I) (hmax : ∀ i, lam i ≤ lam i₀) (hpos : 0 < lam i₀)
    {N : ℕ} (hN : 0 < N) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hdef : (G ^ N).trace ^ 2 ≤ (1 + η) * (G ^ (2 * N)).trace)
    (B : Matrix I I ℝ) {C : ℝ} (w : ℕ)
    (hB : ∀ l : ℝ, 0 ≤ l → (∀ p : I → ℝ, p ⬝ᵥ G *ᵥ p ≤ l * (p ⬝ᵥ p)) → GBound G B (C * l ^ w))
    (g h g' : ℕ) (hg' : N ≤ g' + 1) :
    |(Bᵀ * G ^ (g + h) * B * G ^ g').trace / (G ^ (2 * (w + 1) + g + h + g')).trace -
        ((B * G ^ (w + 1 + g + h + g')).trace / (G ^ (2 * (w + 1) + g + h + g')).trace) ^ 2| ≤
      η ^ ((h : ℝ) / (N : ℝ)) *
          ((Bᵀ * G ^ g * B * G ^ (g' + h)).trace / (G ^ (2 * (w + 1) + g + h + g')).trace -
            ((B * G ^ (w + 1 + g + h + g')).trace /
              (G ^ (2 * (w + 1) + g + h + g')).trace) ^ 2) +
        12 * C ^ 2 * η ^ ((g' + 1) / N) := by
  set lam0 := lam i₀ with hlam0def
  have hlam0ne : lam0 ≠ 0 := hpos.ne'
  set x : I → ℝ := fun i ↦ lam i / lam0 with hxdef
  have hx0 : ∀ i, 0 ≤ x i := fun i ↦ div_nonneg (hlam i) hpos.le
  have hx1 : ∀ i, x i ≤ 1 := fun i ↦ (div_le_one hpos).mpr (hmax i)
  have hxi₀ : x i₀ = 1 := div_self hlam0ne
  set D : Matrix I I ℝ := Matrix.diagonal x with hDdef
  have hD : hatn U lam0 G = D := hatn_gram hspec hUtU lam0
  have hDpow : ∀ k : ℕ, D ^ k = Matrix.diagonal (fun i ↦ x i ^ k) := by
    intro k
    rw [hDdef, Matrix.diagonal_pow]
    rfl
  -- the Rayleigh bound at the top eigenvalue
  have hRay : ∀ p : I → ℝ, p ⬝ᵥ G *ᵥ p ≤ lam0 * (p ⬝ᵥ p) := by
    intro p
    set q : I → ℝ := Uᵀ *ᵥ p with hq
    have hUq : U *ᵥ q = p := by
      rw [hq, Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
    have h1 := dot_gram hspec hUtU q
    rw [hUq] at h1
    have h2 : q ⬝ᵥ q = p ⬝ᵥ p := by
      have e : p ᵥ* U = q := by
        rw [hq, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]
      calc q ⬝ᵥ q = p ᵥ* U ⬝ᵥ Uᵀ *ᵥ p := by rw [e]
        _ = p ⬝ᵥ U *ᵥ (Uᵀ *ᵥ p) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = p ⬝ᵥ p := by rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
    rw [h1, ← h2]
    show ∑ i, lam i * q i ^ 2 ≤ lam0 * ∑ i, q i * q i
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have := mul_le_mul_of_nonneg_right (hmax i) (sq_nonneg (q i))
    calc lam i * q i ^ 2 ≤ lam i₀ * q i ^ 2 := this
      _ = lam0 * (q i * q i) := by rw [hlam0def]; ring
  -- the hatted block
  set H : Matrix I I ℝ := hatn U lam0 B with hH
  have hWH : WB x H (C * lam0 ^ w) := WB_hatn hspec hUtU hpos (hB lam0 hpos.le hRay)
  have hHT : hatn U lam0 Bᵀ = Hᵀ := by
    rw [hH]
    unfold hatn
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  -- traces of powers of `G`
  have hGpow : ∀ k : ℕ, (G ^ k).trace = lam0 ^ k * ∑ i, x i ^ k := by
    intro k
    have h := trace_listProd hUUt hUtU hlam0ne (List.replicate k G)
    rw [List.prod_replicate, List.length_replicate, List.map_replicate, List.prod_replicate,
      hD, hDpow, Matrix.trace_diagonal] at h
    exact h
  -- the excited sum at `N` is at most `η`
  have hrN : rsum x i₀ N ≤ η := by
    have h1 := hGpow N
    have h2 := hGpow (2 * N)
    rw [sum_pow_eq_one_add_rsum i₀ hxi₀] at h1 h2
    rw [h1, h2] at hdef
    have hr1 := rsum_nonneg hx0 i₀ N
    have hr2 := rsum_nonneg hx0 i₀ (2 * N)
    have hanti : rsum x i₀ (2 * N) ≤ rsum x i₀ N := rsum_anti hx0 hx1 i₀ (by omega)
    have hpowpos : 0 < lam0 ^ (2 * N) := pow_pos hpos _
    have e : (lam0 ^ N * (1 + rsum x i₀ N)) ^ 2 = lam0 ^ (2 * N) * (1 + rsum x i₀ N) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm N 2]
    rw [e] at hdef
    have h3 : lam0 ^ (2 * N) * (1 + rsum x i₀ N) ^ 2 ≤
        lam0 ^ (2 * N) * ((1 + η) * (1 + rsum x i₀ (2 * N))) := by linarith
    have h4 : (1 + rsum x i₀ N) ^ 2 ≤ (1 + η) * (1 + rsum x i₀ (2 * N)) :=
      le_of_mul_le_mul_left h3 hpowpos
    have h5 : (1 + η) * (1 + rsum x i₀ (2 * N)) ≤ (1 + η) * (1 + rsum x i₀ N) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h6 : (1 + rsum x i₀ N) * (1 + rsum x i₀ N) ≤ (1 + η) * (1 + rsum x i₀ N) := by
      nlinarith
    have h7 : 1 + rsum x i₀ N ≤ 1 + η := le_of_mul_le_mul_right h6 (by linarith)
    linarith
  -- the bound `xb` on the excited weights
  obtain ⟨xb, hxb0, hxb1, hxb, hxbN⟩ : ∃ xb : ℝ, 0 ≤ xb ∧ xb ≤ 1 ∧ (∀ i, i ≠ i₀ → x i ≤ xb) ∧
      xb ^ N ≤ η := by
    rcases (Finset.univ.erase i₀).eq_empty_or_nonempty with hempty | hnonempty
    · refine ⟨0, le_rfl, zero_le_one, fun i hi ↦ ?_, ?_⟩
      · have : i ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
        rw [hempty] at this
        exact absurd this (Finset.notMem_empty i)
      · rw [zero_pow hN.ne']
        exact hη0
    · obtain ⟨i₁, hi₁, hmax₁⟩ := Finset.exists_max_image (Finset.univ.erase i₀) x hnonempty
      refine ⟨x i₁, hx0 i₁, hx1 i₁,
        fun i hi ↦ hmax₁ i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩), ?_⟩
      have h1 : x i₁ ^ N ≤ rsum x i₀ N :=
        Finset.single_le_sum (f := fun i ↦ x i ^ N) (fun i _ ↦ pow_nonneg (hx0 i) N) hi₁
      linarith
  set n := 2 * (w + 1) + g + h + g' with hn
  set s := w + 1 + g + h + g' with hs
  have hZ := hGpow n
  have hZsum := sum_pow_eq_one_add_rsum i₀ hxi₀ n
  have hZpos : 0 < ∑ i, x i ^ n := by
    rw [hZsum]
    linarith [rsum_nonneg hx0 i₀ n]
  have hlw : 0 < lam0 ^ (2 * w) := pow_pos hpos _
  -- the two-block trace and the one-block trace, in the frame
  have key : ∀ a b : ℕ, a + b = g + h + g' →
      (Bᵀ * G ^ a * B * G ^ b).trace / (G ^ n).trace -
          ((B * G ^ s).trace / (G ^ n).trace) ^ 2 =
        (lam0 ^ (2 * w))⁻¹ * cv x H a b s n := by
    intro a b hab
    have hT12 : (Bᵀ * G ^ a * B * G ^ b).trace =
        lam0 ^ (a + b + 2) * ∑ j, ∑ i, H i j * x i ^ a * (H i j * x j ^ b) := by
      have h1 := trace_listProd hUUt hUtU hlam0ne
        ([Bᵀ] ++ List.replicate a G ++ [B] ++ List.replicate b G)
      simp only [List.prod_append, List.prod_replicate, List.map_append, List.map_replicate,
        List.length_append, List.length_replicate, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, List.length_cons, List.length_nil, hD, hDpow, hHT] at h1
      rw [h1, trace_two_diag]
      have hexp : 0 + 1 + a + (0 + 1) + b = a + b + 2 := by omega
      rw [hexp]
      rfl
    have hT1 : (B * G ^ s).trace = lam0 ^ (s + 1) * ∑ i, H i i * x i ^ s := by
      have h1 := trace_listProd hUUt hUtU hlam0ne ([B] ++ List.replicate s G)
      simp only [List.prod_append, List.prod_replicate, List.map_append, List.map_replicate,
        List.length_append, List.length_replicate, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, List.length_cons, List.length_nil, hD, hDpow] at h1
      rw [h1, trace_one_diag]
      have hexp : 0 + 1 + s = s + 1 := by omega
      rw [hexp]
    have hw2 : lam0 ^ (2 * w) = lam0 ^ w * lam0 ^ w := by rw [two_mul, pow_add]
    have hpn : lam0 ^ n = lam0 ^ w * lam0 ^ w * lam0 ^ (a + b + 2) := by
      have hn2 : n = w + w + (a + b + 2) := by omega
      rw [hn2, pow_add, pow_add]
    have hps : lam0 ^ (s + 1) = lam0 ^ w * lam0 ^ (a + b + 2) := by
      have hs2 : s + 1 = w + (a + b + 2) := by omega
      rw [hs2, pow_add]
    have hlw' : lam0 ^ w ≠ 0 := pow_ne_zero w hlam0ne
    have hle : lam0 ^ (a + b + 2) ≠ 0 := pow_ne_zero _ hlam0ne
    have hZne : (∑ i, x i ^ n) ≠ 0 := hZpos.ne'
    rw [hT12, hT1, hZ, hpn, hps, hw2]
    exact frame_arith _ _ _ _ _ hlw' hle hZne
  have hcore := core_variance_eta hx0 hx1 i₀ hxi₀ hxb0 hxb hWH hN hη0 hη1 hrN hxbN
    g h g' s n hg' (by omega) (by omega)
  rw [key (g + h) g' (by omega), key g (g' + h) (by omega)]
  have ht : 0 < (lam0 ^ (2 * w))⁻¹ := inv_pos.mpr hlw
  rw [abs_mul, abs_of_pos ht]
  have hCl : (lam0 ^ (2 * w))⁻¹ * (12 * (C * lam0 ^ w) ^ 2 * η ^ ((g' + 1) / N)) =
      12 * C ^ 2 * η ^ ((g' + 1) / N) := by
    have e : (C * lam0 ^ w) ^ 2 = C ^ 2 * lam0 ^ (2 * w) := by
      rw [mul_pow, ← pow_mul, mul_comm w 2]
    rw [e]
    field_simp
  calc (lam0 ^ (2 * w))⁻¹ * |cv x H (g + h) g' s n|
      ≤ (lam0 ^ (2 * w))⁻¹ * (η ^ ((h : ℝ) / (N : ℝ)) * cv x H g (g' + h) s n +
          12 * (C * lam0 ^ w) ^ 2 * η ^ ((g' + 1) / N)) :=
        mul_le_mul_of_nonneg_left hcore ht.le
    _ = η ^ ((h : ℝ) / (N : ℝ)) * ((lam0 ^ (2 * w))⁻¹ * cv x H g (g' + h) s n) +
          (lam0 ^ (2 * w))⁻¹ * (12 * (C * lam0 ^ w) ^ 2 * η ^ ((g' + 1) / N)) := by ring
    _ = η ^ ((h : ℝ) / (N : ℝ)) * ((lam0 ^ (2 * w))⁻¹ * cv x H g (g' + h) s n) +
          12 * C ^ 2 * η ^ ((g' + 1) / N) := by rw [hCl]

/-- **WG4 (THE CYCLIC TRACE OF A REFLECTED PAIR OF BLOCKS)**: `G` real symmetric with nonnegative
eigenvalues and positive trace. -/
theorem variance_cluster_block (G : Matrix I I ℝ) (hG : G.IsHermitian)
    (hpsd : ∀ i, 0 ≤ hG.eigenvalues i) (htr : 0 < G.trace)
    {N : ℕ} (hN : 0 < N) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hdef : (G ^ N).trace ^ 2 ≤ (1 + η) * (G ^ (2 * N)).trace)
    (B : Matrix I I ℝ) {C : ℝ} (w : ℕ)
    (hB : ∀ l : ℝ, 0 ≤ l → (∀ p : I → ℝ, p ⬝ᵥ G *ᵥ p ≤ l * (p ⬝ᵥ p)) → GBound G B (C * l ^ w))
    (g h g' : ℕ) (hg' : N ≤ g' + 1) :
    |(Bᵀ * G ^ (g + h) * B * G ^ g').trace / (G ^ (2 * (w + 1) + g + h + g')).trace -
        ((B * G ^ (w + 1 + g + h + g')).trace / (G ^ (2 * (w + 1) + g + h + g')).trace) ^ 2| ≤
      η ^ ((h : ℝ) / (N : ℝ)) *
          ((Bᵀ * G ^ g * B * G ^ (g' + h)).trace / (G ^ (2 * (w + 1) + g + h + g')).trace -
            ((B * G ^ (w + 1 + g + h + g')).trace /
              (G ^ (2 * (w + 1) + g + h + g')).trace) ^ 2) +
        12 * C ^ 2 * η ^ ((g' + 1) / N) := by
  set U : Matrix I I ℝ := hG.eigenvectorUnitary.1 with hUdef
  have hspecH : G = U * Matrix.diagonal hG.eigenvalues * Uᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp] using
      hG.spectral_theorem
  have hUUH : Uᴴ * U = 1 := (Unitary.mem_iff.mp hG.eigenvectorUnitary.2).1
  have hUUH' : U * Uᴴ = 1 := (Unitary.mem_iff.mp hG.eigenvectorUnitary.2).2
  have hT : Uᴴ = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
  rw [hT] at hspecH hUUH hUUH'
  have htrace : G.trace = ∑ i, hG.eigenvalues i := by
    have h2 : (Uᵀ * G * U).trace = G.trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUUH', Matrix.one_mul]
    have e0 : Uᵀ * G * U = Matrix.diagonal hG.eigenvalues := by
      conv_lhs => rw [hspecH]
      calc Uᵀ * (U * Matrix.diagonal hG.eigenvalues * Uᵀ) * U
          = (Uᵀ * U) * Matrix.diagonal hG.eigenvalues * (Uᵀ * U) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal hG.eigenvalues := by rw [hUUH, Matrix.one_mul, Matrix.mul_one]
    rw [← h2, e0, Matrix.trace_diagonal]
  have hne : Nonempty I := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    rw [htrace] at htr
    simp at htr
  obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image Finset.univ hG.eigenvalues
    (Finset.univ_nonempty)
  have hpos : 0 < hG.eigenvalues i₀ := by
    by_contra hle
    rw [not_lt] at hle
    have : ∑ i, hG.eigenvalues i ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ le_trans (hmax i (Finset.mem_univ i)) hle
    rw [htrace] at htr
    linarith
  exact variance_cluster_of_frame hspecH hUUH hUUH' hpsd i₀
    (fun i ↦ hmax i (Finset.mem_univ i)) hpos hN hη0 hη1 hdef B w hB g h g' hg'

end Frame

end

end Aperanton.WeightedGramBlocks

#print axioms Aperanton.WeightedGramBlocks.insG_one
#print axioms Aperanton.WeightedGramBlocks.bessel
#print axioms Aperanton.WeightedGramBlocks.block_GBound
#print axioms Aperanton.WeightedGramBlocks.core_variance
#print axioms Aperanton.WeightedGramBlocks.core_variance_eta
#print axioms Aperanton.WeightedGramBlocks.variance_cluster_of_frame
#print axioms Aperanton.WeightedGramBlocks.variance_cluster_block
