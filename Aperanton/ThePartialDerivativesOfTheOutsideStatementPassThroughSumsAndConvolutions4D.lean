/-
  Aperanton.ThePartialDerivativesOfTheOutsideStatementPassThroughSumsAndConvolutions4D
  The partial derivatives of the outside statement of the continuum limit, on smooth tests: they
  are additive, and they pass under a convolution onto the smooth factor of compact support.
  The convolution with a product of one bump over the points of a configuration turns a product
  of functions of the single points into the product of their convolutions.
-/
import Aperanton.TheOsterwalderSchraderDatumOfTheOutsideLimitIsNotTheVacuumAlone4D

set_option linter.style.header false
set_option autoImplicit false

/-!
# The partial derivatives of the outside statement pass through sums and convolutions

## What it proves
* `PD1` (`partialDeriv_family`): a property of a family of tests that every line derivative keeps
  is kept by every partial derivative `WilsonOS.partialDeriv α` of the outside statement.
* `PD2` (`partialDeriv_zero`, `partialDeriv_add`, `partialDeriv_sub`): on smooth tests the partial
  derivatives are additive.
* `PD3` (`seminorm_le_of_forall`, `seminorm_add_le`): the seminorm of the outside statement is at
  most a bound that holds at every point and every index, and is subadditive on smooth tests.
* `PD4` (`lineDeriv_cv`, `partialDeriv_cv`): for a continuous `u` and a smooth `k` of compact
  support, `∂^α (u ⋆ k) = u ⋆ ∂^α k`.
* `PD5` (`cv_comm`, `cv_sub`, `norm_cv_le`, `norm_sub_cv_le`): the convolution is symmetric,
  additive in a continuous first factor, bounded by `sup ‖u‖ · ∫ ‖k‖`, and close to `g` when the
  second factor is a nonnegative function of integral one carried by a small ball.
* `PD6` (`prodBump` with its smoothness, support, sign and integral; `cv_prod`): the product of
  one function of a point over the points of a configuration; the convolution of a product of
  functions of the single points with it is the product of the convolutions at the single points.

## Its use
The approximation of a test carried by configurations of distinct points by sums of tensors of
separated families, in the seminorms of the outside statement.

## From which hypotheses
The ones each statement names. No object of the lattice theory enters.
-/

namespace Aperanton.OutsideDerivatives

open Filter Topology Set MeasureTheory
open scoped ContDiff ENNReal Convolution
open YangMills YangMills.Wilson
open Aperanton.OutsideFlat Aperanton.OutsidePairing Aperanton.OutsideGrowth

noncomputable section

variable {n : ℕ}

/-! ## Part 1. The transfer through the partial derivatives -/

/-- **`PD1`.** A property of a family of tests that every line derivative keeps is kept by every
partial derivative of the outside statement. -/
theorem partialDeriv_family {ι : Type*} {R : (ι → WilsonOS.Test n) → Prop}
    (hR : ∀ (v : WilsonOS.Config n) (a : ι → WilsonOS.Test n), R a →
      R fun i x => lineDeriv ℝ (a i) x v)
    (α : WilsonOS.Index n) {a : ι → WilsonOS.Test n} (h : R a) :
    R fun i => WilsonOS.partialDeriv α (a i) := by
  have hiter : ∀ (v : WilsonOS.Config n) (k : ℕ) (a : ι → WilsonOS.Test n), R a →
      R fun i => (fun (u : WilsonOS.Test n) x => lineDeriv ℝ u x v)^[k] (a i) := by
    intro v k
    induction k with
    | zero =>
      intro a ha
      exact ha
    | succ k ih =>
      intro a ha
      have h2 : (fun i => (fun (u : WilsonOS.Test n) x => lineDeriv ℝ u x v)^[k + 1] (a i)) =
          fun i x => lineDeriv ℝ
            ((fun (u : WilsonOS.Test n) x => lineDeriv ℝ u x v)^[k] (a i)) x v := by
        funext i
        exact Function.iterate_succ_apply' _ _ _
      rw [h2]
      exact hR v _ (ih a ha)
  have hfold : ∀ {β : Type} (l : List β) (op : β → WilsonOS.Test n → WilsonOS.Test n),
      (∀ b (a : ι → WilsonOS.Test n), R a → R fun i => op b (a i)) →
      ∀ a : ι → WilsonOS.Test n, R a → R fun i => l.foldr op (a i) := by
    intro β l op hop a ha
    induction l with
    | nil => exact ha
    | cons b l ih => exact hop b _ ih
  unfold WilsonOS.partialDeriv
  exact hfold _ _ (fun i a ha => hfold _ _ (fun μ a ha => hiter _ _ a ha) a ha) a h

/-- A relation between two tests that every line derivative keeps is kept by every partial
derivative. -/
theorem partialDeriv_rel₂ {R : WilsonOS.Test n → WilsonOS.Test n → Prop}
    (hR : ∀ (v : WilsonOS.Config n) (a b : WilsonOS.Test n), R a b →
      R (fun x => lineDeriv ℝ a x v) (fun x => lineDeriv ℝ b x v))
    (α : WilsonOS.Index n) {a b : WilsonOS.Test n} (h : R a b) :
    R (WilsonOS.partialDeriv α a) (WilsonOS.partialDeriv α b) :=
  partialDeriv_family (ι := Fin 2) (R := fun c => R (c 0) (c 1))
    (fun v _ hc => hR v _ _ hc) α (a := ![a, b]) h

/-- A relation between three tests that every line derivative keeps is kept by every partial
derivative. -/
theorem partialDeriv_rel₃
    {R : WilsonOS.Test n → WilsonOS.Test n → WilsonOS.Test n → Prop}
    (hR : ∀ (v : WilsonOS.Config n) (a b c : WilsonOS.Test n), R a b c →
      R (fun x => lineDeriv ℝ a x v) (fun x => lineDeriv ℝ b x v) (fun x => lineDeriv ℝ c x v))
    (α : WilsonOS.Index n) {a b c : WilsonOS.Test n} (h : R a b c) :
    R (WilsonOS.partialDeriv α a) (WilsonOS.partialDeriv α b) (WilsonOS.partialDeriv α c) :=
  partialDeriv_family (ι := Fin 3) (R := fun d => R (d 0) (d 1) (d 2))
    (fun v _ hd => hR v _ _ _ hd) α (a := ![a, b, c]) h

/-- A line derivative of a smooth test is smooth. -/
theorem smooth_lineDeriv {u : WilsonOS.Test n} (v : WilsonOS.Config n) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun x => lineDeriv ℝ u x v) :=
  (good_lineDeriv isClosed_univ v ⟨hu, subset_univ _⟩).1

/-- A partial derivative of a smooth test is smooth. -/
theorem contDiff_partialDeriv (α : WilsonOS.Index n) {f : WilsonOS.Test n}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (WilsonOS.partialDeriv α f) :=
  (good_partialDeriv isClosed_univ α ⟨hf, subset_univ _⟩).1

/-- A partial derivative of a smooth test is carried by the support of the test. -/
theorem tsupport_partialDeriv_subset (α : WilsonOS.Index n) {f : WilsonOS.Test n}
    (hf : ContDiff ℝ ∞ f) : tsupport (WilsonOS.partialDeriv α f) ⊆ tsupport f :=
  (good_partialDeriv (isClosed_tsupport f) α ⟨hf, subset_rfl⟩).2

/-- A function that vanishes where a function of compact support vanishes has compact
support. -/
theorem hasCompactSupport_of_zero {X M N : Type*} [TopologicalSpace X] [Zero M] [Zero N]
    {f : X → M} {g : X → N} (hf : HasCompactSupport f) (h : ∀ x, f x = 0 → g x = 0) :
    HasCompactSupport g :=
  IsCompact.of_isClosed_subset hf.isCompact (isClosed_tsupport g)
    (closure_mono fun x hx h0 => hx (h x h0))

theorem lineDeriv_add_smooth {a b : WilsonOS.Test n} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (x v : WilsonOS.Config n) :
    lineDeriv ℝ (a + b) x v = lineDeriv ℝ a x v + lineDeriv ℝ b x v := by
  have ha' : DifferentiableAt ℝ a x := (ha.differentiable (by simp)) x
  have hb' : DifferentiableAt ℝ b x := (hb.differentiable (by simp)) x
  have h := (ha'.hasFDerivAt.add hb'.hasFDerivAt).fderiv
  rw [(ha'.add hb').lineDeriv_eq_fderiv, ha'.lineDeriv_eq_fderiv, hb'.lineDeriv_eq_fderiv]
  exact congrArg (fun L : WilsonOS.Config n →L[ℝ] ℂ => L v) h

theorem lineDeriv_sub_smooth {a b : WilsonOS.Test n} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (x v : WilsonOS.Config n) :
    lineDeriv ℝ (a - b) x v = lineDeriv ℝ a x v - lineDeriv ℝ b x v := by
  have ha' : DifferentiableAt ℝ a x := (ha.differentiable (by simp)) x
  have hb' : DifferentiableAt ℝ b x := (hb.differentiable (by simp)) x
  have h := (ha'.hasFDerivAt.sub hb'.hasFDerivAt).fderiv
  rw [(ha'.sub hb').lineDeriv_eq_fderiv, ha'.lineDeriv_eq_fderiv, hb'.lineDeriv_eq_fderiv]
  exact congrArg (fun L : WilsonOS.Config n →L[ℝ] ℂ => L v) h

/-- **`PD2`.** Every partial derivative of the zero test is zero. -/
theorem partialDeriv_zero (α : WilsonOS.Index n) :
    WilsonOS.partialDeriv α (0 : WilsonOS.Test n) = 0 :=
  partialDeriv_family (ι := Unit) (R := fun c => c () = 0)
    (fun v c hc => by
      funext x
      change lineDeriv ℝ (c ()) x v = 0
      rw [hc]
      simp [lineDeriv]) α (a := fun _ => (0 : WilsonOS.Test n)) rfl

/-- **`PD2`.** On smooth tests every partial derivative is additive. -/
theorem partialDeriv_add (α : WilsonOS.Index n) {a b : WilsonOS.Test n}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    WilsonOS.partialDeriv α (a + b) =
      WilsonOS.partialDeriv α a + WilsonOS.partialDeriv α b :=
  (partialDeriv_rel₃
    (R := fun a b c => ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧ c = a + b)
    (fun v a b c h => ⟨smooth_lineDeriv v h.1, smooth_lineDeriv v h.2.1, by
      funext x
      change lineDeriv ℝ c x v = lineDeriv ℝ a x v + lineDeriv ℝ b x v
      rw [h.2.2]
      exact lineDeriv_add_smooth h.1 h.2.1 x v⟩) α ⟨ha, hb, rfl⟩).2.2

/-- **`PD2`.** On smooth tests every partial derivative passes through a difference. -/
theorem partialDeriv_sub (α : WilsonOS.Index n) {a b : WilsonOS.Test n}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    WilsonOS.partialDeriv α (a - b) =
      WilsonOS.partialDeriv α a - WilsonOS.partialDeriv α b :=
  (partialDeriv_rel₃
    (R := fun a b c => ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧ c = a - b)
    (fun v a b c h => ⟨smooth_lineDeriv v h.1, smooth_lineDeriv v h.2.1, by
      funext x
      change lineDeriv ℝ c x v = lineDeriv ℝ a x v - lineDeriv ℝ b x v
      rw [h.2.2]
      exact lineDeriv_sub_smooth h.1 h.2.1 x v⟩) α ⟨ha, hb, rfl⟩).2.2

/-! ## Part 2. The seminorm -/

/-- **`PD3`.** The seminorm is at most a bound that holds at every point and every index. -/
theorem seminorm_le_of_forall {k : ℕ} {A : WilsonOS.Test n} {B : ℝ}
    (h : ∀ (x : WilsonOS.Config n) (α : WilsonOS.Index n), (∑ i, ∑ μ, α i μ) ≤ k →
      (1 + ∑ i, ∑ μ, x i μ ^ 2) ^ ((k : ℝ) / 2) * ‖WilsonOS.partialDeriv α A x‖ ≤ B) :
    WilsonOS.seminorm k A ≤ ENNReal.ofReal B := by
  unfold WilsonOS.seminorm
  exact iSup_le fun x => iSup_le fun α => iSup_le fun hα => ENNReal.ofReal_le_ofReal (h x α hα)

/-- **`PD3`.** The seminorm is subadditive on smooth tests. -/
theorem seminorm_add_le {k : ℕ} {A B : WilsonOS.Test n} (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) :
    WilsonOS.seminorm k (A + B) ≤ WilsonOS.seminorm k A + WilsonOS.seminorm k B := by
  have key : ∀ (x : WilsonOS.Config n) (α : WilsonOS.Index n), (∑ i, ∑ μ, α i μ) ≤ k →
      ENNReal.ofReal ((1 + ∑ i, ∑ μ, x i μ ^ 2) ^ ((k : ℝ) / 2) *
        ‖WilsonOS.partialDeriv α (A + B) x‖) ≤
        WilsonOS.seminorm k A + WilsonOS.seminorm k B := by
    intro x α hα
    rw [partialDeriv_add α hA hB]
    have hw : 0 ≤ (1 + ∑ i, ∑ μ, x i μ ^ 2) ^ ((k : ℝ) / 2) := by positivity
    have h1 : (1 + ∑ i, ∑ μ, x i μ ^ 2) ^ ((k : ℝ) / 2) *
        ‖(WilsonOS.partialDeriv α A + WilsonOS.partialDeriv α B) x‖ ≤
        (1 + ∑ i, ∑ μ, x i μ ^ 2) ^ ((k : ℝ) / 2) * ‖WilsonOS.partialDeriv α A x‖ +
          (1 + ∑ i, ∑ μ, x i μ ^ 2) ^ ((k : ℝ) / 2) * ‖WilsonOS.partialDeriv α B x‖ := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hw
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_add (mul_nonneg hw (norm_nonneg _)) (mul_nonneg hw (norm_nonneg _))]
    exact add_le_add (le_seminorm k A x α hα) (le_seminorm k B x α hα)
  have hdef : WilsonOS.seminorm k (A + B) =
      ⨆ (x : WilsonOS.Config n) (α : WilsonOS.Index n) (_ : (∑ i, ∑ μ, α i μ) ≤ k),
        ENNReal.ofReal ((1 + ∑ i, ∑ μ, x i μ ^ 2) ^ ((k : ℝ) / 2) *
          ‖WilsonOS.partialDeriv α (A + B) x‖) := rfl
  rw [hdef]
  exact iSup_le fun x => iSup_le fun α => iSup_le fun hα => key x α hα

/-! ## Part 3. The convolution -/

/-- The convolution of two complex functions of a configuration. -/
def cv (u k : WilsonOS.Test n) : WilsonOS.Test n :=
  u ⋆[ContinuousLinearMap.mul ℝ ℂ, (volume : Measure (WilsonOS.Config n))] k

theorem cv_apply (u k : WilsonOS.Test n) (x : WilsonOS.Config n) :
    cv u k x = ∫ t, u t * k (x - t) := rfl

theorem integrable_cv_term {u k : WilsonOS.Test n} (hu : Continuous u) (hk : Continuous k)
    (hck : HasCompactSupport k) (x : WilsonOS.Config n) :
    Integrable fun t => u t * k (x - t) :=
  hck.convolutionExists_right (ContinuousLinearMap.mul ℝ ℂ) hu.locallyIntegrable hk x

/-- **`PD4`.** A line derivative of a convolution falls on the smooth factor of compact
support. -/
theorem lineDeriv_cv {u k : WilsonOS.Test n} (hu : Continuous u) (hk : ContDiff ℝ ∞ k)
    (hck : HasCompactSupport k) (v x : WilsonOS.Config n) :
    lineDeriv ℝ (cv u k) x v = cv u (fun y => lineDeriv ℝ k y v) x := by
  have hk1 : ContDiff ℝ 1 k := hk.of_le (by simp)
  have hloc : LocallyIntegrable u (volume : Measure (WilsonOS.Config n)) := hu.locallyIntegrable
  have h := hck.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℂ) hloc hk1 x
  have hd : DifferentiableAt ℝ (cv u k) x := h.differentiableAt
  have hfd : fderiv ℝ (cv u k) x =
      (u ⋆[(ContinuousLinearMap.mul ℝ ℂ).precompR (WilsonOS.Config n), volume] fderiv ℝ k) x :=
    h.fderiv
  rw [hd.lineDeriv_eq_fderiv, hfd,
    convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℂ) hloc (hck.fderiv ℝ)
      (hk1.continuous_fderiv one_ne_zero) x v]
  have heq : (fun a => fderiv ℝ k a v) = fun y => lineDeriv ℝ k y v := by
    funext y
    exact ((hk.differentiable (by simp)) y).lineDeriv_eq_fderiv.symm
  rw [heq]
  rfl

/-- **`PD4`.** A partial derivative of a convolution falls on the smooth factor of compact
support. -/
theorem partialDeriv_cv {u k : WilsonOS.Test n} (hu : Continuous u) (hk : ContDiff ℝ ∞ k)
    (hck : HasCompactSupport k) (α : WilsonOS.Index n) :
    WilsonOS.partialDeriv α (cv u k) = cv u (WilsonOS.partialDeriv α k) :=
  (partialDeriv_rel₂
    (R := fun a b => (ContDiff ℝ ∞ b ∧ HasCompactSupport b) ∧ a = cv u b)
    (fun v a b h => ⟨⟨smooth_lineDeriv v h.1.1,
        IsCompact.of_isClosed_subset h.1.2.isCompact (isClosed_tsupport _)
          (good_lineDeriv (isClosed_tsupport b) v ⟨h.1.1, subset_rfl⟩).2⟩, by
      funext x
      change lineDeriv ℝ a x v = cv u (fun y => lineDeriv ℝ b y v) x
      rw [h.2]
      exact lineDeriv_cv hu h.1.1 h.1.2 v x⟩) α ⟨⟨hk, hck⟩, rfl⟩).2

/-- **`PD5`.** The convolution is symmetric. -/
theorem cv_comm (u k : WilsonOS.Test n) : cv u k = cv k u := by
  funext x
  rw [cv_apply, cv_apply, ← integral_sub_left_eq_self (fun t => k t * u (x - t)) volume x]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change u t * k (x - t) = k (x - t) * u (x - (x - t))
  rw [sub_sub_cancel, mul_comm]

/-- **`PD5`.** The convolution is additive in a continuous first factor. -/
theorem cv_sub {u₁ u₂ k : WilsonOS.Test n} (h₁ : Continuous u₁) (h₂ : Continuous u₂)
    (hk : Continuous k) (hck : HasCompactSupport k) : cv (u₁ - u₂) k = cv u₁ k - cv u₂ k := by
  funext x
  rw [Pi.sub_apply, cv_apply, cv_apply, cv_apply,
    ← integral_sub (integrable_cv_term h₁ hk hck x) (integrable_cv_term h₂ hk hck x)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change (u₁ t - u₂ t) * k (x - t) = u₁ t * k (x - t) - u₂ t * k (x - t)
  ring

/-- **`PD5`.** The convolution is at most the bound of the first factor times the integral of
the norm of the second. -/
theorem norm_cv_le {u k : WilsonOS.Test n} {η : ℝ} (hη : ∀ t, ‖u t‖ ≤ η) (hk : Continuous k)
    (hck : HasCompactSupport k) (x : WilsonOS.Config n) :
    ‖cv u k x‖ ≤ η * ∫ t, ‖k t‖ := by
  have hcn : HasCompactSupport fun t : WilsonOS.Config n => ‖k t‖ :=
    hasCompactSupport_of_zero hck fun t ht => by rw [ht, norm_zero]
  have hint : Integrable fun t : WilsonOS.Config n => ‖k t‖ :=
    hk.norm.integrable_of_hasCompactSupport hcn
  rw [cv_apply]
  calc ‖∫ t, u t * k (x - t)‖ ≤ ∫ t, ‖u t * k (x - t)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, η * ‖k (x - t)‖ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _)
          ((hint.comp_sub_left x).const_mul η) (Eventually.of_forall fun t => ?_)
        change ‖u t * k (x - t)‖ ≤ η * ‖k (x - t)‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hη t) (norm_nonneg _)
    _ = η * ∫ t, ‖k t‖ := by
        rw [integral_const_mul, integral_sub_left_eq_self (fun t => ‖k t‖) volume x]

/-- **`PD5`.** The convolution with a nonnegative function of integral one carried by the ball of
radius `δ` moves a continuous function by at most its oscillation over that ball. -/
theorem norm_sub_cv_le {g : WilsonOS.Test n} (hg : Continuous g)
    {Ψ : WilsonOS.Config n → ℝ} (hΨc : Continuous Ψ) (hΨs : HasCompactSupport Ψ)
    (hΨ0 : ∀ z, 0 ≤ Ψ z) (hΨ1 : ∫ z, Ψ z = 1) {δ osc : ℝ} (hsupp : ∀ z, Ψ z ≠ 0 → ‖z‖ < δ)
    (x : WilsonOS.Config n) (hx : ∀ t, ‖x - t‖ < δ → ‖g x - g t‖ ≤ osc) :
    ‖g x - cv g (fun z => (Ψ z : ℂ)) x‖ ≤ osc := by
  have hΨcc : Continuous fun z : WilsonOS.Config n => (Ψ z : ℂ) :=
    Complex.continuous_ofReal.comp hΨc
  have hΨcs : HasCompactSupport fun z : WilsonOS.Config n => (Ψ z : ℂ) :=
    hasCompactSupport_of_zero hΨs fun z hz => by rw [hz, Complex.ofReal_zero]
  have hΨi : Integrable Ψ := hΨc.integrable_of_hasCompactSupport hΨs
  have hone : ∫ t, (Ψ (x - t) : ℂ) = 1 := by
    rw [integral_sub_left_eq_self (fun z => (Ψ z : ℂ)) volume x, integral_complex_ofReal, hΨ1,
      Complex.ofReal_one]
  have i1 : Integrable fun t => g x * (Ψ (x - t) : ℂ) :=
    ((hΨcc.integrable_of_hasCompactSupport hΨcs).comp_sub_left x).const_mul (g x)
  have i2 : Integrable fun t => g t * (Ψ (x - t) : ℂ) := integrable_cv_term hg hΨcc hΨcs x
  have h1 : ∫ t, g x * (Ψ (x - t) : ℂ) = g x := by
    rw [integral_const_mul, hone, mul_one]
  have hrew : g x - cv g (fun z => (Ψ z : ℂ)) x = ∫ t, (g x - g t) * (Ψ (x - t) : ℂ) := by
    calc g x - cv g (fun z => (Ψ z : ℂ)) x
        = (∫ t, g x * (Ψ (x - t) : ℂ)) - ∫ t, g t * (Ψ (x - t) : ℂ) := by
          rw [h1]
          rfl
      _ = ∫ t, (g x * (Ψ (x - t) : ℂ) - g t * (Ψ (x - t) : ℂ)) := (integral_sub i1 i2).symm
      _ = ∫ t, (g x - g t) * (Ψ (x - t) : ℂ) := by
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          change g x * (Ψ (x - t) : ℂ) - g t * (Ψ (x - t) : ℂ) = (g x - g t) * (Ψ (x - t) : ℂ)
          ring
  have hosc : 0 ≤ osc := by
    have h := hx x
    simp only [sub_self, norm_zero] at h
    by_contra hneg
    rw [not_le] at hneg
    by_cases hδ : (0 : ℝ) < δ
    · exact absurd (h hδ) (not_le.mpr hneg)
    · have hzero : ∀ z, Ψ z = 0 := fun z => by
        by_contra hz
        exact hδ ((norm_nonneg z).trans_lt (hsupp z hz))
      have : ∫ z, Ψ z = 0 := by
        simp only [hzero, integral_zero]
      rw [this] at hΨ1
      exact zero_ne_one hΨ1
  rw [hrew]
  calc ‖∫ t, (g x - g t) * (Ψ (x - t) : ℂ)‖
      ≤ ∫ t, ‖(g x - g t) * (Ψ (x - t) : ℂ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, osc * Ψ (x - t) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _)
          ((hΨi.comp_sub_left x).const_mul osc) (Eventually.of_forall fun t => ?_)
        change ‖(g x - g t) * (Ψ (x - t) : ℂ)‖ ≤ osc * Ψ (x - t)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hΨ0 _)]
        by_cases h0 : Ψ (x - t) = 0
        · rw [h0, mul_zero, mul_zero]
        · exact mul_le_mul_of_nonneg_right (hx t (hsupp _ h0)) (hΨ0 _)
    _ = osc := by
        rw [integral_const_mul, integral_sub_left_eq_self (fun z => Ψ z) volume x, hΨ1, mul_one]

/-! ## Part 4. The product of one bump over the points of a configuration -/

/-- The product of one function of a point over the points of a configuration. -/
def prodBump (ψ : Point → ℝ) (z : WilsonOS.Config n) : ℝ := ∏ i, ψ (z i)

theorem contDiff_prodBump {ψ : Point → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (prodBump (n := n) ψ) := by
  change ContDiff ℝ ∞ fun z : WilsonOS.Config n => ∏ i, ψ (z i)
  exact contDiff_prod fun i _ => hψ.comp (contDiff_apply ℝ (fun _ : Fin n => Point) i)

theorem prodBump_nonneg {ψ : Point → ℝ} (hψ : ∀ p, 0 ≤ ψ p) (z : WilsonOS.Config n) :
    0 ≤ prodBump ψ z :=
  Finset.prod_nonneg fun i _ => hψ (z i)

theorem norm_lt_of_prodBump_ne_zero {ψ : Point → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hψ : ∀ p, ψ p ≠ 0 → ‖p‖ < δ) {z : WilsonOS.Config n} (hz : prodBump ψ z ≠ 0) :
    ‖z‖ < δ := by
  rw [pi_norm_lt_iff hδ]
  intro i
  refine hψ _ fun h0 => hz ?_
  exact Finset.prod_eq_zero (Finset.mem_univ i) h0

theorem hasCompactSupport_prodBump {ψ : Point → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hψ : ∀ p, ψ p ≠ 0 → ‖p‖ < δ) : HasCompactSupport (prodBump (n := n) ψ) := by
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : WilsonOS.Config n) δ)
    (isClosed_tsupport _) (closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall)
  exact mem_closedBall_zero_iff.mpr (norm_lt_of_prodBump_ne_zero hδ hψ hz).le

theorem integral_prodBump {ψ : Point → ℝ} (h1 : ∫ p, ψ p = 1) :
    ∫ z : WilsonOS.Config n, prodBump ψ z = 1 := by
  have h := integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) (fun _ : Fin n => ψ)
  have h2 : (∫ z : WilsonOS.Config n, prodBump ψ z) = ∏ _i : Fin n, ∫ p, ψ p := h
  rw [h2, h1, Finset.prod_const_one]

/-- **`PD6`.** The convolution of a product of functions of the single points with the product
of one bump is the product of the convolutions at the single points. -/
theorem cv_prod (a : Fin n → Point → ℝ) (ψ : Point → ℝ) (x : WilsonOS.Config n) :
    cv (fun t => ((∏ i, a i (t i) : ℝ) : ℂ)) (fun z => ((prodBump ψ z : ℝ) : ℂ)) x =
      ((∏ i, ∫ s, a i s * ψ (x i - s) : ℝ) : ℂ) := by
  have h := integral_fintype_prod_volume_eq_prod (𝕜 := ℝ)
    (fun (i : Fin n) (s : Point) => a i s * ψ (x i - s))
  have h2 : (∏ i, ∫ s, a i s * ψ (x i - s)) =
      ∫ t : WilsonOS.Config n, ∏ i, a i (t i) * ψ (x i - t i) := h.symm
  rw [cv_apply, h2, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change ((∏ i, a i (t i) : ℝ) : ℂ) * ((prodBump ψ (x - t) : ℝ) : ℂ) =
    ((∏ i, a i (t i) * ψ (x i - t i) : ℝ) : ℂ)
  rw [← Complex.ofReal_mul, Finset.prod_mul_distrib]
  rfl

end

end Aperanton.OutsideDerivatives
