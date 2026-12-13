/-
  Aperanton/OneStepHaarConv.lean -- THE CONVOLUTION POWERS OF A SYMMETRIC CENTRAL FUNCTION ON A
  COMPACT GROUP, AND THE POSITIVITY OF THE TUBE CONSTANT WITH NO REPRESENTATION THEORY.

  The page: DOCS/III-ONE-STEP-INEQUALITY-4D-THE-CONNECTED-CORRELATION-OF-THE-CELL-FIELD-IS-NOT-ZERO.md
  (staked before this module, commit 41482cbadb), item 7 of its route, prediction S1.

  Part 1.  `IsCentralSym f`: continuous, `f (g u g⁻¹) = f u`, `f u⁻¹ = f u`.
  Part 2.  `cv f h g = ∫ f(k) h(k⁻¹ g) dk`, the convolution for the Haar probability measure.
    `continuous_cv`, `cv_conj`, `cv_inv`: the convolution of two such functions is one.
    `integral_cv`: `∫ f⋆h = ∫ f · ∫ h`.
    `integral_cv_mul`: `∫ (f⋆h) k = ∫ h (f⋆k)` for a symmetric `f` (the convolution by `f` is
       symmetric for the pairing `∫ u v`).
    `integral_two_factor`: `∫ h(c X) f(Y c⁻¹) dc = (f⋆h)(Y X)`, the average of one link over two
       factors (used by `OneStepLinkAverage4D`).
  Part 3.  `cvPow s j`, the powers `s, s⋆s, …`.
    `integral_cvPow_add`: `∫ s^{⋆(i+j+1)} s = ∫ s^{⋆(i+1)} s^{⋆(j+1)}`.
    `integral_mul_sq_le`: the Cauchy–Schwarz inequality of the pairing.
    `cvPow_eight_pairing_pos`: **`0 < ∫ s^{⋆9} s`** for a symmetric central `s` with `s 1 ≠ 0`:
       `∫ s² > 0`; `(s⋆s)(1) = ∫ s²`, so `∫ (s⋆s)² > 0`; then the Cauchy–Schwarz inequality twice.
    `layer s h = s⋆s⋆s⋆s⋆h`, `layer_layer_eq`: `layer s (layer s s) = cvPow s 8`.

  What is NOT in this module.  No character, no irreducibility, no orthogonality relation: the
  constant is positive for every continuous symmetric central function that is not `0` at `1`.
  Nothing about a lattice.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.LatticeGaugeModel4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory

namespace Aperanton.OneStep4D

open Aperanton Aperanton.LatticeGaugeModel4D

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Part 1. Symmetric central functions -/

/-- A continuous class function that is invariant under the inverse. -/
structure IsCentralSym (f : G → ℝ) : Prop where
  cont : Continuous f
  conj : ∀ g u : G, f (g * u * g⁻¹) = f u
  inv : ∀ u : G, f u⁻¹ = f u

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma IsCentralSym.comm {f : G → ℝ} (hf : IsCentralSym f) (a b : G) : f (a * b) = f (b * a) := by
  have h := hf.conj b (a * b)
  have e : b * (a * b) * b⁻¹ = b * a := by group
  rw [e] at h
  exact h.symm

/-! ## Part 2. The convolution -/

/-- The convolution `(f ⋆ h)(g) = ∫ f(k) h(k⁻¹ g) dk` for the Haar probability measure. -/
def cv (f h : G → ℝ) (g : G) : ℝ := ∫ k : G, f k * h (k⁻¹ * g) ∂(probHaar G)

lemma continuous_cv {f h : G → ℝ} (hf : Continuous f) (hh : Continuous h) :
    Continuous (cv f h) := by
  have hj : Continuous (fun p : G × G ↦ f p.2 * h (p.2⁻¹ * p.1)) :=
    (hf.comp continuous_snd).mul (hh.comp ((continuous_snd.inv).mul continuous_fst))
  show Continuous (fun g : G ↦ ∫ k : G, f k * h (k⁻¹ * g) ∂(probHaar G))
  exact continuous_integral_compact (probHaar G) (fun g k ↦ f k * h (k⁻¹ * g)) hj

/-- The Haar integral is invariant under a conjugation. -/
lemma integral_conj (φ : G → ℝ) (a : G) :
    ∫ k : G, φ (a * k * a⁻¹) ∂(probHaar G) = ∫ k : G, φ k ∂(probHaar G) := by
  calc ∫ k : G, φ (a * k * a⁻¹) ∂(probHaar G)
      = ∫ k : G, φ (a * (k * a⁻¹)) ∂(probHaar G) := by simp only [mul_assoc]
    _ = ∫ k : G, φ (a * k) ∂(probHaar G) :=
        integral_mul_right_eq_self (fun k : G ↦ φ (a * k)) a⁻¹
    _ = ∫ k : G, φ k ∂(probHaar G) := integral_mul_left_eq_self φ a

lemma cv_conj {f h : G → ℝ} (hf : IsCentralSym f) (hh : IsCentralSym h) (a g : G) :
    cv f h (a * g * a⁻¹) = cv f h g := by
  show ∫ k : G, f k * h (k⁻¹ * (a * g * a⁻¹)) ∂(probHaar G) =
    ∫ k : G, f k * h (k⁻¹ * g) ∂(probHaar G)
  calc ∫ k : G, f k * h (k⁻¹ * (a * g * a⁻¹)) ∂(probHaar G)
      = ∫ k : G, f (a * k * a⁻¹) * h ((a * k * a⁻¹)⁻¹ * (a * g * a⁻¹)) ∂(probHaar G) :=
        (integral_conj (fun k : G ↦ f k * h (k⁻¹ * (a * g * a⁻¹))) a).symm
    _ = ∫ k : G, f k * h (k⁻¹ * g) ∂(probHaar G) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
        show f (a * k * a⁻¹) * h ((a * k * a⁻¹)⁻¹ * (a * g * a⁻¹)) = f k * h (k⁻¹ * g)
        have e : (a * k * a⁻¹)⁻¹ * (a * g * a⁻¹) = a * (k⁻¹ * g) * a⁻¹ := by group
        rw [hf.conj, e, hh.conj]

lemma cv_inv {f h : G → ℝ} (hf : IsCentralSym f) (hh : IsCentralSym h) (g : G) :
    cv f h g⁻¹ = cv f h g := by
  show ∫ k : G, f k * h (k⁻¹ * g⁻¹) ∂(probHaar G) = ∫ k : G, f k * h (k⁻¹ * g) ∂(probHaar G)
  calc ∫ k : G, f k * h (k⁻¹ * g⁻¹) ∂(probHaar G)
      = ∫ k : G, f k * h (k * g) ∂(probHaar G) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
        show f k * h (k⁻¹ * g⁻¹) = f k * h (k * g)
        have e : k⁻¹ * g⁻¹ = (g * k)⁻¹ := by group
        rw [e, hh.inv, hh.comm]
    _ = ∫ k : G, f k⁻¹ * h (k⁻¹ * g) ∂(probHaar G) :=
        (integral_inv_eq_self (fun k : G ↦ f k * h (k * g)) (probHaar G)).symm
    _ = ∫ k : G, f k * h (k⁻¹ * g) ∂(probHaar G) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
        show f k⁻¹ * h (k⁻¹ * g) = f k * h (k⁻¹ * g)
        rw [hf.inv]

lemma isCentralSym_cv {f h : G → ℝ} (hf : IsCentralSym f) (hh : IsCentralSym h) :
    IsCentralSym (cv f h) :=
  ⟨continuous_cv hf.cont hh.cont, fun a g ↦ cv_conj hf hh a g, fun g ↦ cv_inv hf hh g⟩

/-- `∫ f⋆h = ∫ f · ∫ h`. -/
lemma integral_cv {f h : G → ℝ} (hf : Continuous f) (hh : Continuous h) :
    ∫ g : G, cv f h g ∂(probHaar G) =
      (∫ k : G, f k ∂(probHaar G)) * ∫ g : G, h g ∂(probHaar G) := by
  have hF : Continuous (fun p : G × G ↦ f p.2 * h (p.2⁻¹ * p.1)) :=
    (hf.comp continuous_snd).mul (hh.comp ((continuous_snd.inv).mul continuous_fst))
  have hint : Integrable (Function.uncurry fun (g k : G) ↦ f k * h (k⁻¹ * g))
      ((probHaar G).prod (probHaar G)) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hswap := integral_integral_swap hint
  have h2 : ∀ k : G, ∫ g : G, f k * h (k⁻¹ * g) ∂(probHaar G) =
      f k * ∫ g : G, h g ∂(probHaar G) := fun k ↦ by
    rw [integral_const_mul]
    congr 1
    exact integral_mul_left_eq_self h k⁻¹
  calc ∫ g : G, cv f h g ∂(probHaar G)
      = ∫ k : G, (∫ g : G, f k * h (k⁻¹ * g) ∂(probHaar G)) ∂(probHaar G) := hswap
    _ = ∫ k : G, f k * ∫ g : G, h g ∂(probHaar G) ∂(probHaar G) :=
        integral_congr_ae (Filter.Eventually.of_forall h2)
    _ = (∫ k : G, f k ∂(probHaar G)) * ∫ g : G, h g ∂(probHaar G) := integral_mul_const _ _

/-- **THE CONVOLUTION BY A SYMMETRIC FUNCTION IS SYMMETRIC FOR THE PAIRING `∫ u v`.** -/
lemma integral_cv_mul {f h k : G → ℝ} (hf : Continuous f) (hfi : ∀ u : G, f u⁻¹ = f u)
    (hh : Continuous h) (hk : Continuous k) :
    ∫ g : G, cv f h g * k g ∂(probHaar G) = ∫ g : G, h g * cv f k g ∂(probHaar G) := by
  have h1 : ∀ g : G, cv f h g * k g = ∫ y : G, f y * h (y⁻¹ * g) * k g ∂(probHaar G) :=
    fun g ↦ by
      show (∫ y : G, f y * h (y⁻¹ * g) ∂(probHaar G)) * k g = _
      rw [integral_mul_const]
  have h2 : ∀ g : G, h g * cv f k g = ∫ y : G, f y * h g * k (y * g) ∂(probHaar G) :=
    fun g ↦ by
      show h g * (∫ y : G, f y * k (y⁻¹ * g) ∂(probHaar G)) = _
      rw [← integral_const_mul]
      calc ∫ y : G, h g * (f y * k (y⁻¹ * g)) ∂(probHaar G)
          = ∫ y : G, f y⁻¹ * h g * k (y⁻¹ * g) ∂(probHaar G) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
            show h g * (f y * k (y⁻¹ * g)) = f y⁻¹ * h g * k (y⁻¹ * g)
            rw [hfi]
            ring
        _ = ∫ y : G, f y * h g * k (y * g) ∂(probHaar G) :=
            integral_inv_eq_self (fun y : G ↦ f y * h g * k (y * g)) (probHaar G)
  have hF1 : Continuous (fun p : G × G ↦ f p.2 * h (p.2⁻¹ * p.1) * k p.1) :=
    ((hf.comp continuous_snd).mul (hh.comp ((continuous_snd.inv).mul continuous_fst))).mul
      (hk.comp continuous_fst)
  have hF2 : Continuous (fun p : G × G ↦ f p.2 * h p.1 * k (p.2 * p.1)) :=
    ((hf.comp continuous_snd).mul (hh.comp continuous_fst)).mul
      (hk.comp (continuous_snd.mul continuous_fst))
  have hi1 : Integrable (Function.uncurry fun (g y : G) ↦ f y * h (y⁻¹ * g) * k g)
      ((probHaar G).prod (probHaar G)) :=
    hF1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (Function.uncurry fun (g y : G) ↦ f y * h g * k (y * g))
      ((probHaar G).prod (probHaar G)) :=
    hF2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e1 := integral_integral_swap hi1
  have e2 := integral_integral_swap hi2
  calc ∫ g : G, cv f h g * k g ∂(probHaar G)
      = ∫ g : G, (∫ y : G, f y * h (y⁻¹ * g) * k g ∂(probHaar G)) ∂(probHaar G) :=
        integral_congr_ae (Filter.Eventually.of_forall h1)
    _ = ∫ y : G, (∫ g : G, f y * h (y⁻¹ * g) * k g ∂(probHaar G)) ∂(probHaar G) := e1
    _ = ∫ y : G, (∫ g : G, f y * h g * k (y * g) ∂(probHaar G)) ∂(probHaar G) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        show ∫ g : G, f y * h (y⁻¹ * g) * k g ∂(probHaar G) =
          ∫ g : G, f y * h g * k (y * g) ∂(probHaar G)
        calc ∫ g : G, f y * h (y⁻¹ * g) * k g ∂(probHaar G)
            = ∫ g : G, f y * h (y⁻¹ * (y * g)) * k (y * g) ∂(probHaar G) :=
              (integral_mul_left_eq_self (fun g : G ↦ f y * h (y⁻¹ * g) * k g) y).symm
          _ = ∫ g : G, f y * h g * k (y * g) ∂(probHaar G) := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
              show f y * h (y⁻¹ * (y * g)) * k (y * g) = f y * h g * k (y * g)
              rw [inv_mul_cancel_left]
    _ = ∫ g : G, (∫ y : G, f y * h g * k (y * g) ∂(probHaar G)) ∂(probHaar G) := e2.symm
    _ = ∫ g : G, h g * cv f k g ∂(probHaar G) :=
        integral_congr_ae (Filter.Eventually.of_forall fun g ↦ (h2 g).symm)

/-- **THE AVERAGE OF ONE LINK OVER TWO FACTORS IS A CONVOLUTION:**
`∫ h(c X) f(Y c⁻¹) dc = (f ⋆ h)(Y X)`. -/
lemma integral_two_factor (f h : G → ℝ) (X Y : G) :
    ∫ c : G, h (c * X) * f (Y * c⁻¹) ∂(probHaar G) = cv f h (Y * X) := by
  show _ = ∫ k : G, f k * h (k⁻¹ * (Y * X)) ∂(probHaar G)
  calc ∫ c : G, h (c * X) * f (Y * c⁻¹) ∂(probHaar G)
      = ∫ c : G, f (Y * c⁻¹) * h ((Y * c⁻¹)⁻¹ * (Y * X)) ∂(probHaar G) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun c ↦ ?_)
        show h (c * X) * f (Y * c⁻¹) = f (Y * c⁻¹) * h ((Y * c⁻¹)⁻¹ * (Y * X))
        have e : (Y * c⁻¹)⁻¹ * (Y * X) = c * X := by group
        rw [e, mul_comm]
    _ = ∫ k : G, f (Y * k) * h ((Y * k)⁻¹ * (Y * X)) ∂(probHaar G) :=
        integral_inv_eq_self (fun k : G ↦ f (Y * k) * h ((Y * k)⁻¹ * (Y * X))) (probHaar G)
    _ = ∫ k : G, f k * h (k⁻¹ * (Y * X)) ∂(probHaar G) :=
        integral_mul_left_eq_self (fun k : G ↦ f k * h (k⁻¹ * (Y * X))) Y

/-! ## Part 3. The powers and the constant of the tube -/

/-- The convolution powers: `cvPow s 0 = s`, `cvPow s (j + 1) = s ⋆ cvPow s j`. -/
def cvPow (s : G → ℝ) : ℕ → G → ℝ
  | 0 => s
  | j + 1 => cv s (cvPow s j)

lemma isCentralSym_cvPow {s : G → ℝ} (hs : IsCentralSym s) (j : ℕ) :
    IsCentralSym (cvPow s j) := by
  induction j with
  | zero => exact hs
  | succ j ih => exact isCentralSym_cv hs ih

lemma integral_cvPow_eq_zero {s : G → ℝ} (hs : IsCentralSym s)
    (h0 : ∫ g : G, s g ∂(probHaar G) = 0) (j : ℕ) :
    ∫ g : G, cvPow s j g ∂(probHaar G) = 0 := by
  cases j with
  | zero => exact h0
  | succ j =>
    show ∫ g : G, cv s (cvPow s j) g ∂(probHaar G) = 0
    rw [integral_cv hs.cont (isCentralSym_cvPow hs j).cont, h0, zero_mul]

lemma integral_cvPow_shift {s : G → ℝ} (hs : IsCentralSym s) (i j : ℕ) :
    ∫ g : G, cvPow s (i + 1) g * cvPow s j g ∂(probHaar G) =
      ∫ g : G, cvPow s i g * cvPow s (j + 1) g ∂(probHaar G) :=
  integral_cv_mul hs.cont hs.inv (isCentralSym_cvPow hs i).cont (isCentralSym_cvPow hs j).cont

/-- `∫ s^{⋆(i+j+1)} s = ∫ s^{⋆(i+1)} s^{⋆(j+1)}`. -/
lemma integral_cvPow_add {s : G → ℝ} (hs : IsCentralSym s) (i j : ℕ) :
    ∫ g : G, cvPow s (i + j) g * s g ∂(probHaar G) =
      ∫ g : G, cvPow s i g * cvPow s j g ∂(probHaar G) := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    have h1 := ih (i + 1)
    have h2 := integral_cvPow_shift hs i j
    have e : i + (j + 1) = i + 1 + j := by omega
    rw [e, h1, h2]

/-- The Cauchy–Schwarz inequality of the pairing. -/
lemma integral_mul_sq_le {u v : G → ℝ} (hu : Continuous u) (hv : Continuous v) :
    (∫ g : G, u g * v g ∂(probHaar G)) ^ 2 ≤
      (∫ g : G, u g * u g ∂(probHaar G)) * ∫ g : G, v g * v g ∂(probHaar G) := by
  have i1 : Integrable (fun g : G ↦ u g * u g) (probHaar G) :=
    continuous_integrable_probHaar (hu.mul hu)
  have i2 : Integrable (fun g : G ↦ u g * v g) (probHaar G) :=
    continuous_integrable_probHaar (hu.mul hv)
  have i3 : Integrable (fun g : G ↦ v g * v g) (probHaar G) :=
    continuous_integrable_probHaar (hv.mul hv)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, ∫ g : G, u g * u g ∂(probHaar G) = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∫ g : G, u g * v g ∂(probHaar G) = B := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∫ g : G, v g * v g ∂(probHaar G) = C := ⟨_, rfl⟩
  rw [hA, hB, hC]
  have hq : ∀ t : ℝ, 0 ≤ C * (t * t) + 2 * B * t + A := by
    intro t
    have hexp : ∫ g : G, (u g + t * v g) * (u g + t * v g) ∂(probHaar G) =
        C * (t * t) + 2 * B * t + A := by
      have s1 : ∫ g : G, (u g * u g + (2 * t) * (u g * v g)) + (t * t) * (v g * v g)
            ∂(probHaar G) =
          (∫ g : G, u g * u g + (2 * t) * (u g * v g) ∂(probHaar G)) +
            ∫ g : G, (t * t) * (v g * v g) ∂(probHaar G) :=
        integral_add (i1.add (i2.const_mul (2 * t))) (i3.const_mul (t * t))
      have s2 : ∫ g : G, u g * u g + (2 * t) * (u g * v g) ∂(probHaar G) =
          (∫ g : G, u g * u g ∂(probHaar G)) + ∫ g : G, (2 * t) * (u g * v g) ∂(probHaar G) :=
        integral_add i1 (i2.const_mul (2 * t))
      have s3 : ∫ g : G, (2 * t) * (u g * v g) ∂(probHaar G) = (2 * t) * B := by
        rw [integral_const_mul, hB]
      have s4 : ∫ g : G, (t * t) * (v g * v g) ∂(probHaar G) = (t * t) * C := by
        rw [integral_const_mul, hC]
      have s0 : ∫ g : G, (u g + t * v g) * (u g + t * v g) ∂(probHaar G) =
          ∫ g : G, (u g * u g + (2 * t) * (u g * v g)) + (t * t) * (v g * v g)
            ∂(probHaar G) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
        show (u g + t * v g) * (u g + t * v g) =
          (u g * u g + (2 * t) * (u g * v g)) + (t * t) * (v g * v g)
        ring
      rw [s0, s1, s2, s3, s4, hA]
      ring
    rw [← hexp]
    exact integral_nonneg fun g ↦ mul_self_nonneg _
  have hd := discrim_le_zero hq
  unfold discrim at hd
  nlinarith [hd]

/-- A continuous function that is not `0` somewhere has a positive square integral. -/
lemma integral_mul_self_pos {u : G → ℝ} (hu : Continuous u) {x : G} (hx : u x ≠ 0) :
    0 < ∫ g : G, u g * u g ∂(probHaar G) := by
  have hc : Continuous (fun g : G ↦ u g * u g) := hu.mul hu
  exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun g ↦ mul_self_nonneg (u g))
    (mul_self_ne_zero.mpr hx)

/-- **THE CONSTANT OF THE TUBE IS POSITIVE.**  For a continuous symmetric central `s` with
`s 1 ≠ 0`: `0 < ∫ s^{⋆9} s`, and it is `∫ (s^{⋆5})²`. -/
theorem cvPow_eight_pairing_pos {s : G → ℝ} (hs : IsCentralSym s) (h1 : s 1 ≠ 0) :
    0 < ∫ g : G, cvPow s 8 g * s g ∂(probHaar G) := by
  have a0 : 0 < ∫ g : G, s g * s g ∂(probHaar G) := integral_mul_self_pos hs.cont h1
  have hv : cvPow s 1 1 = ∫ g : G, s g * s g ∂(probHaar G) := by
    show ∫ k : G, s k * s (k⁻¹ * 1) ∂(probHaar G) = _
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    show s k * s (k⁻¹ * 1) = s k * s k
    rw [mul_one, hs.inv]
  have c1 := (isCentralSym_cvPow hs 1).cont
  have c2 := (isCentralSym_cvPow hs 2).cont
  have c4 := (isCentralSym_cvPow hs 4).cont
  have a2 : 0 < ∫ g : G, cvPow s 1 g * cvPow s 1 g ∂(probHaar G) :=
    integral_mul_self_pos c1 (x := 1) (by rw [hv]; exact a0.ne')
  have e2 : ∫ g : G, cvPow s 2 g * s g ∂(probHaar G) =
      ∫ g : G, cvPow s 1 g * cvPow s 1 g ∂(probHaar G) := integral_cvPow_add hs 1 1
  have e4 : ∫ g : G, cvPow s 4 g * s g ∂(probHaar G) =
      ∫ g : G, cvPow s 2 g * cvPow s 2 g ∂(probHaar G) := integral_cvPow_add hs 2 2
  have e8 : ∫ g : G, cvPow s 8 g * s g ∂(probHaar G) =
      ∫ g : G, cvPow s 4 g * cvPow s 4 g ∂(probHaar G) := integral_cvPow_add hs 4 4
  have cs2 := integral_mul_sq_le c2 hs.cont
  have cs4 := integral_mul_sq_le c4 hs.cont
  rw [e2] at cs2
  rw [e4] at cs4
  have n2 : 0 ≤ ∫ g : G, cvPow s 2 g * cvPow s 2 g ∂(probHaar G) :=
    integral_nonneg fun g ↦ mul_self_nonneg _
  have n4 : 0 ≤ ∫ g : G, cvPow s 4 g * cvPow s 4 g ∂(probHaar G) :=
    integral_nonneg fun g ↦ mul_self_nonneg _
  have a4 : 0 < ∫ g : G, cvPow s 2 g * cvPow s 2 g ∂(probHaar G) := by
    rcases eq_or_lt_of_le n2 with h0 | hlt
    · rw [← h0, zero_mul] at cs2
      nlinarith [a2]
    · exact hlt
  rw [e8]
  rcases eq_or_lt_of_le n4 with h0 | hlt
  · rw [← h0, zero_mul] at cs4
    nlinarith [a4]
  · exact hlt

/-- One layer of the tube on the cap function: `layer s h = s ⋆ s ⋆ s ⋆ s ⋆ h`. -/
def layer (s h : G → ℝ) : G → ℝ := cv s (cv s (cv s (cv s h)))

lemma isCentralSym_layer {s h : G → ℝ} (hs : IsCentralSym s) (hh : IsCentralSym h) :
    IsCentralSym (layer s h) :=
  isCentralSym_cv hs (isCentralSym_cv hs (isCentralSym_cv hs (isCentralSym_cv hs hh)))

lemma layer_layer_eq (s : G → ℝ) : layer s (layer s s) = cvPow s 8 := rfl

end

end Aperanton.OneStep4D

#print axioms Aperanton.OneStep4D.integral_cv_mul
#print axioms Aperanton.OneStep4D.integral_two_factor
#print axioms Aperanton.OneStep4D.cvPow_eight_pairing_pos
#print axioms Aperanton.OneStep4D.layer_layer_eq
