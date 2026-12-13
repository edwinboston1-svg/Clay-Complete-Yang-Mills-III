/-
  Aperanton/PositiveFormShift.lean

  THE SHIFT INEQUALITY OF A POSITIVE FORM, FOR `k` LINKS, WITH A SPECTATOR AND A NONNEGATIVE
  WEIGHT.

  The Clay spec page, section 98 (staked alone, `3a49cbdf5c`, 2026-11-18 22:37 EST, before any
  line of this file).  Rows PF1 to PF9.  It is the abstract half of input 4 of Claim F of the
  slope page (its sections 69.4, 73, 74.3 to 74.5, 76.6), which is for the record's 5.1 (ii).
  The module has no lattice in it and uses no statement of the kernel: `Aperanton.Transfer` is
  imported only as the door to Mathlib.

  THE SETTING.  `X` a compact space with a second-countable topology and its Borel sets, `μ` a
  finite measure.  For a kernel `Q : X → X → ℝ` continuous on `X × X` and continuous `u`, `v`:
      `form μ Q u v = ∫ u(x) Q(x, y) v(y) d(μ ⊗ μ)`.
  `Q` is positive as a form (`IsPosForm`) when `0 ≤ form μ Q u u` for every continuous `u`.
  A feature kernel is `featK φ x y = Σ_i φ_i(x) φ_i(y)`.

  WHAT IS PROVED.
    PF1  `form_sq_le`: the Schwarz inequality of a symmetric kernel that is positive as a form.
    PF2  `form_featK_mul`, `isPosForm_featK_mul`: a feature kernel times a positive form is the
         sum of the forms of the functions multiplied by the features; it is positive.
    PF3  `shift_step_feat`, `shift_step`: for `m = Σ_a λ_a ∏_e φf e (ι a e)` with `ι` injective,
         `(form Q (u m) ξ)² ≤ (Σ λ²) · form ((∏_e S_e) · Q) u u · form Q ξ ξ`.
    PF4  `prod_le_pow_sum`: `k! · form ((∏_e S_e) Q) u u ≤ form ((Σ_e S_e)^k Q) u u`.
    PF5  `hasSum_form_exp`: the form of `e^{βS} R` is the sum of the series of the forms of
         `S^N R` with the weights `β^N / N!`.
    PF6  `isPosForm_exp_mul`, `isPosForm_exp_sumK_mul`: the exponential of a feature kernel
         times a positive form is positive as a form.
    PF7  `sum_shift_le`: the partial sums of `β⁻ᵏ C(N+k, k) (βy)^N / N!` are at most
         `shiftConst k β y = β⁻ᵏ e^{βy} Σ_{i ≤ k} C(k, i) (βy)^i / i!`.
         `shift_seq_k`: the same inequality on sequences, with no measure (at `k = 1` it is the
         row ES0 of the slope page's section 74, seat `iii-6f`'s).
    PF8  `shift_exp`: `(form K (u m) ξ)² ≤ (Σ λ²) · shiftConst k β y · form K u u · form R ξ ξ`
         for `K = e^{β Σ_e S_e} R`, `ξ ≥ 0` and `R ≥ 0` at every point.
    PF9  `shift_exp_weight`: with a lower bound `lo` of `Σ_e S_e`, the same with
         `e^{−β·lo} · form K ξ ξ` on the right.
    Beside the rows of the stake: `isPosForm_one` (the constant kernel `1` is positive as a
    form), which is what a spectator `R = e^{βS}` is built on, and `sum_comp_le_of_injective`.

  WHAT IS REFUSED.  PF8 is false for a signed `ξ` (the hypothesis `0 ≤ ξ` is used where the
  kernel `S^N R` is compared with `y^N R` at every point).  Nothing here is about Wilson's
  measure: the torus expectation through a layer is another module.  No statement of the
  record's 5.1 is shortened by this file.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.Transfer

set_option linter.style.header false
set_option linter.style.setOption false

open MeasureTheory Filter Topology

namespace Aperanton.PositiveFormShift

noncomputable section

/-! ## 1. Feature kernels -/

section Algebra

variable {X : Type*}

/-- The kernel of a finite family of features. -/
def featK {ι : Type*} [Fintype ι] (φ : ι → X → ℝ) (x y : X) : ℝ := ∑ i, φ i x * φ i y

/-- The sum of the kernels of `k` families of features (the `k` links). -/
def sumK {k : ℕ} {J : Type*} [Fintype J] (φf : Fin k → J → X → ℝ) (x y : X) : ℝ :=
  ∑ e, featK (φf e) x y

/-- The product of the kernels of `k` families of features. -/
def prodK {k : ℕ} {J : Type*} [Fintype J] (φf : Fin k → J → X → ℝ) (x y : X) : ℝ :=
  ∏ e, featK (φf e) x y

lemma featK_symm {ι : Type*} [Fintype ι] (φ : ι → X → ℝ) (x y : X) :
    featK φ x y = featK φ y x := by
  unfold featK
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (φ i x) (φ i y)

lemma sumK_symm {k : ℕ} {J : Type*} [Fintype J] (φf : Fin k → J → X → ℝ) (x y : X) :
    sumK φf x y = sumK φf y x := by
  unfold sumK
  exact Finset.sum_congr rfl fun e _ ↦ featK_symm (φf e) x y

/-- The sum of the kernels of the `k` links is the kernel of all their features together. -/
lemma sumK_eq_featK {k : ℕ} {J : Type*} [Fintype J] (φf : Fin k → J → X → ℝ) (x y : X) :
    sumK φf x y = featK (fun p : Fin k × J ↦ φf p.1 p.2) x y := by
  simp only [sumK, featK, Fintype.sum_prod_type]

/-- The product of the kernels of the `k` links is the kernel of the products of one feature
of each link. -/
lemma prodK_eq_featK {k : ℕ} {J : Type*} [Fintype J] (φf : Fin k → J → X → ℝ) (x y : X) :
    prodK φf x y = featK (fun (j : Fin k → J) (z : X) ↦ ∏ e, φf e (j e) z) x y := by
  change (∏ e, ∑ i, φf e i x * φf e i y) =
    ∑ j : Fin k → J, (∏ e, φf e (j e) x) * ∏ e, φf e (j e) y
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.prod_mul_distrib

/-- A sum of nonnegative terms along an injective map is at most the whole sum. -/
lemma sum_comp_le_of_injective {A B : Type*} [Fintype A] [Fintype B] {ι : A → B}
    (hι : Function.Injective ι) {G : B → ℝ} (hG : ∀ b, 0 ≤ G b) :
    ∑ a, G (ι a) ≤ ∑ b, G b := by
  classical
  have hinj : Set.InjOn ι (↑(Finset.univ : Finset A) : Set A) := fun a _ a' _ h ↦ hι h
  rw [← Finset.sum_image hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ ↦ hG b

end Algebra

/-! ## 2. Continuity of the kernels -/

section Kernels

variable {X : Type*} [TopologicalSpace X]

/-- A kernel on `X` that is continuous on `X × X`. -/
abbrev KCont (Q : X → X → ℝ) : Prop := Continuous fun p : X × X ↦ Q p.1 p.2

lemma kcont_featK {ι : Type*} [Fintype ι] {φ : ι → X → ℝ} (hφ : ∀ i, Continuous (φ i)) :
    KCont (featK φ) := by
  change Continuous fun p : X × X ↦ ∑ i, φ i p.1 * φ i p.2
  exact continuous_finsetSum _ fun i _ ↦
    ((hφ i).comp continuous_fst).mul ((hφ i).comp continuous_snd)

lemma kcont_mul {Q₁ Q₂ : X → X → ℝ} (h₁ : KCont Q₁) (h₂ : KCont Q₂) :
    KCont (fun x y ↦ Q₁ x y * Q₂ x y) :=
  Continuous.mul h₁ h₂

lemma kcont_pow {Q : X → X → ℝ} (h : KCont Q) (N : ℕ) : KCont (fun x y ↦ Q x y ^ N) :=
  Continuous.pow h N

lemma kcont_prod {A : Type*} [Fintype A] {Q : A → X → X → ℝ} (h : ∀ a, KCont (Q a)) :
    KCont (fun x y ↦ ∏ a, Q a x y) :=
  continuous_finsetProd _ fun a _ ↦ h a

lemma kcont_exp {Q : X → X → ℝ} (h : KCont Q) (β : ℝ) :
    KCont (fun x y ↦ Real.exp (β * Q x y)) :=
  Real.continuous_exp.comp (Continuous.mul continuous_const h)

lemma kcont_sumK {k : ℕ} {J : Type*} [Fintype J] {φf : Fin k → J → X → ℝ}
    (hφ : ∀ e j, Continuous (φf e j)) : KCont (sumK φf) := by
  change Continuous fun p : X × X ↦ ∑ e, featK (φf e) p.1 p.2
  exact continuous_finsetSum _ fun e _ ↦ kcont_featK (hφ e)

end Kernels

/-! ## 3. The form of a kernel -/

section FormDef

variable {X : Type*} [MeasurableSpace X]

/-- The bilinear form of the kernel `Q` on the functions `u`, `v`, for the measure `μ ⊗ μ`. -/
def form (μ : Measure X) (Q : X → X → ℝ) (u v : X → ℝ) : ℝ :=
  ∫ p : X × X, u p.1 * Q p.1 p.2 * v p.2 ∂(μ.prod μ)

lemma form_congr (μ : Measure X) {Q Q' : X → X → ℝ} (h : ∀ x y, Q x y = Q' x y)
    (u v : X → ℝ) : form μ Q u v = form μ Q' u v := by
  have hQ : Q = Q' := funext fun x ↦ funext fun y ↦ h x y
  rw [hQ]

lemma form_const_mul_left (μ : Measure X) (Q : X → X → ℝ) (c : ℝ) (u v : X → ℝ) :
    form μ Q (fun x ↦ c * u x) v = c * form μ Q u v :=
  calc form μ Q (fun x ↦ c * u x) v
      = ∫ p : X × X, c * (u p.1 * Q p.1 p.2 * v p.2) ∂(μ.prod μ) :=
        integral_congr_ae (Eventually.of_forall fun p ↦
          (by ring : c * u p.1 * Q p.1 p.2 * v p.2 = c * (u p.1 * Q p.1 p.2 * v p.2)))
    _ = c * form μ Q u v := integral_const_mul c _

lemma form_symm (μ : Measure X) [SFinite μ] {Q : X → X → ℝ} (hsym : ∀ x y, Q x y = Q y x)
    (u v : X → ℝ) : form μ Q u v = form μ Q v u :=
  calc form μ Q u v
      = ∫ p : X × X, (fun q : X × X ↦ v q.1 * Q q.1 q.2 * u q.2) p.swap ∂(μ.prod μ) :=
        integral_congr_ae (Eventually.of_forall fun p ↦
          (by rw [hsym p.1 p.2]; ring :
            u p.1 * Q p.1 p.2 * v p.2 = v p.2 * Q p.2 p.1 * u p.1))
    _ = form μ Q v u := integral_prod_swap (fun q : X × X ↦ v q.1 * Q q.1 q.2 * u q.2)

end FormDef

/-- `Q` is positive as a form on the continuous functions. -/
def IsPosForm {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X)
    (Q : X → X → ℝ) : Prop :=
  ∀ u : X → ℝ, Continuous u → 0 ≤ form μ Q u u

/-- The constant kernel `1` is positive as a form: its form is the square of the integral. -/
theorem isPosForm_one {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X)
    [SFinite μ] : IsPosForm μ (fun _ _ ↦ (1 : ℝ)) := by
  intro u _
  have h : form μ (fun _ _ ↦ (1 : ℝ)) u u = (∫ x, u x ∂μ) * ∫ x, u x ∂μ :=
    calc form μ (fun _ _ ↦ (1 : ℝ)) u u
        = ∫ p : X × X, u p.1 * u p.2 ∂(μ.prod μ) :=
          integral_congr_ae (Eventually.of_forall fun p ↦
            (by ring : u p.1 * 1 * u p.2 = u p.1 * u p.2))
      _ = (∫ x, u x ∂μ) * ∫ x, u x ∂μ := integral_prod_mul u u
  rw [h]
  exact mul_self_nonneg _

/-! ## 4. Linearity, the Schwarz inequality (PF1), feature kernels (PF2) -/

section Forms

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

lemma integrable_integrand {Q : X → X → ℝ} (hQ : KCont Q) {u v : X → ℝ}
    (hu : Continuous u) (hv : Continuous v) :
    Integrable (fun p : X × X ↦ u p.1 * Q p.1 p.2 * v p.2) (μ.prod μ) :=
  (((hu.comp continuous_fst).mul hQ).mul (hv.comp continuous_snd)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma form_add_left {Q : X → X → ℝ} (hQ : KCont Q) {u₁ u₂ v : X → ℝ}
    (h1 : Continuous u₁) (h2 : Continuous u₂) (hv : Continuous v) :
    form μ Q (fun x ↦ u₁ x + u₂ x) v = form μ Q u₁ v + form μ Q u₂ v :=
  calc form μ Q (fun x ↦ u₁ x + u₂ x) v
      = ∫ p : X × X, (u₁ p.1 * Q p.1 p.2 * v p.2 + u₂ p.1 * Q p.1 p.2 * v p.2)
          ∂(μ.prod μ) :=
        integral_congr_ae (Eventually.of_forall fun p ↦
          (by ring : (u₁ p.1 + u₂ p.1) * Q p.1 p.2 * v p.2 =
            u₁ p.1 * Q p.1 p.2 * v p.2 + u₂ p.1 * Q p.1 p.2 * v p.2))
    _ = form μ Q u₁ v + form μ Q u₂ v :=
        integral_add (integrable_integrand μ hQ h1 hv) (integrable_integrand μ hQ h2 hv)

/-- The form is additive in the kernel over a finite sum. -/
lemma form_kernel_sum {A : Type*} [Fintype A] {Q : A → X → X → ℝ} (hQ : ∀ a, KCont (Q a))
    {u v : X → ℝ} (hu : Continuous u) (hv : Continuous v) :
    form μ (fun x y ↦ ∑ a, Q a x y) u v = ∑ a, form μ (Q a) u v :=
  calc form μ (fun x y ↦ ∑ a, Q a x y) u v
      = ∫ p : X × X, ∑ a, u p.1 * Q a p.1 p.2 * v p.2 ∂(μ.prod μ) :=
        integral_congr_ae (Eventually.of_forall fun p ↦
          (by rw [Finset.mul_sum, Finset.sum_mul] :
            u p.1 * (∑ a, Q a p.1 p.2) * v p.2 = ∑ a, u p.1 * Q a p.1 p.2 * v p.2))
    _ = ∑ a, form μ (Q a) u v :=
        integral_finsetSum _ fun a _ ↦ integrable_integrand μ (hQ a) hu hv

/-- **PF1.** The Schwarz inequality of a symmetric kernel that is positive as a form. -/
theorem form_sq_le {Q : X → X → ℝ} (hQ : KCont Q) (hsym : ∀ x y, Q x y = Q y x)
    (hpos : IsPosForm μ Q) {u v : X → ℝ} (hu : Continuous u) (hv : Continuous v) :
    form μ Q u v ^ 2 ≤ form μ Q u u * form μ Q v v := by
  have hquad : ∀ t : ℝ,
      0 ≤ form μ Q v v * (t * t) + 2 * form μ Q u v * t + form μ Q u u := by
    intro t
    have htv : Continuous fun x ↦ t * v x := continuous_const.mul hv
    have hw : Continuous fun x ↦ u x + t * v x := hu.add htv
    have hL : ∀ w : X → ℝ, Continuous w →
        form μ Q (fun x ↦ u x + t * v x) w = form μ Q u w + t * form μ Q v w := by
      intro w hw'
      rw [form_add_left μ hQ hu htv hw', form_const_mul_left]
    have h0 : 0 ≤ form μ Q (fun x ↦ u x + t * v x) (fun x ↦ u x + t * v x) := hpos _ hw
    have h1 : form μ Q (fun x ↦ u x + t * v x) (fun x ↦ u x + t * v x) =
        form μ Q u u + t * form μ Q u v + t * (form μ Q u v + t * form μ Q v v) := by
      rw [hL _ hw, form_symm μ hsym u (fun x ↦ u x + t * v x),
        form_symm μ hsym v (fun x ↦ u x + t * v x), hL u hu, hL v hv, form_symm μ hsym v u]
    rw [h1] at h0
    linarith
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  nlinarith [hd]

/-- **PF2.** A feature kernel times `Q`: the sum over the features of the forms of `Q`. -/
theorem form_featK_mul {ι : Type*} [Fintype ι] {φ : ι → X → ℝ} (hφ : ∀ i, Continuous (φ i))
    {Q : X → X → ℝ} (hQ : KCont Q) {u v : X → ℝ} (hu : Continuous u) (hv : Continuous v) :
    form μ (fun x y ↦ featK φ x y * Q x y) u v =
      ∑ i, form μ Q (fun x ↦ u x * φ i x) (fun x ↦ v x * φ i x) :=
  calc form μ (fun x y ↦ featK φ x y * Q x y) u v
      = ∫ p : X × X, ∑ i, u p.1 * φ i p.1 * Q p.1 p.2 * (v p.2 * φ i p.2) ∂(μ.prod μ) :=
        integral_congr_ae (Eventually.of_forall fun p ↦
          (by
            rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by ring :
            u p.1 * ((∑ i, φ i p.1 * φ i p.2) * Q p.1 p.2) * v p.2 =
              ∑ i, u p.1 * φ i p.1 * Q p.1 p.2 * (v p.2 * φ i p.2)))
    _ = ∑ i, form μ Q (fun x ↦ u x * φ i x) (fun x ↦ v x * φ i x) :=
        integral_finsetSum _ fun i _ ↦
          integrable_integrand μ hQ (hu.mul (hφ i)) (hv.mul (hφ i))

/-- A feature kernel times a positive form is positive as a form. -/
theorem isPosForm_featK_mul {ι : Type*} [Fintype ι] {φ : ι → X → ℝ}
    (hφ : ∀ i, Continuous (φ i)) {Q : X → X → ℝ} (hQ : KCont Q) (hpos : IsPosForm μ Q) :
    IsPosForm μ (fun x y ↦ featK φ x y * Q x y) := by
  intro u hu
  rw [form_featK_mul μ hφ hQ hu hu]
  exact Finset.sum_nonneg fun i _ ↦ hpos _ (hu.mul (hφ i))

/-- The powers of a feature kernel times a positive form are positive as forms. -/
theorem isPosForm_pow_mul {ι : Type*} [Fintype ι] {φ : ι → X → ℝ}
    (hφ : ∀ i, Continuous (φ i)) {Q : X → X → ℝ} (hQ : KCont Q) (hpos : IsPosForm μ Q)
    (N : ℕ) : IsPosForm μ (fun x y ↦ featK φ x y ^ N * Q x y) := by
  induction N with
  | zero =>
    intro u hu
    rw [form_congr μ (fun x y ↦ (by ring : featK φ x y ^ 0 * Q x y = Q x y))]
    exact hpos u hu
  | succ N ih =>
    intro u hu
    rw [form_congr μ (fun x y ↦ (by ring :
      featK φ x y ^ (N + 1) * Q x y = featK φ x y * (featK φ x y ^ N * Q x y)))]
    exact isPosForm_featK_mul μ hφ (kcont_mul (kcont_pow (kcont_featK hφ) N) hQ) ih u hu

/-- The powers of the sum of the kernels of `k` links times a positive form. -/
theorem isPosForm_sumK_pow_mul {k : ℕ} {J : Type*} [Fintype J] {φf : Fin k → J → X → ℝ}
    (hφ : ∀ e j, Continuous (φf e j)) {Q : X → X → ℝ} (hQ : KCont Q) (hpos : IsPosForm μ Q)
    (N : ℕ) : IsPosForm μ (fun x y ↦ sumK φf x y ^ N * Q x y) := by
  intro u hu
  rw [form_congr μ (fun x y ↦ (by rw [sumK_eq_featK] :
    sumK φf x y ^ N * Q x y = featK (fun p : Fin k × J ↦ φf p.1 p.2) x y ^ N * Q x y))]
  exact isPosForm_pow_mul μ (fun p : Fin k × J ↦ hφ p.1 p.2) hQ hpos N u hu

/-- A product of kernels of links, chosen by any map into the links, times a positive form. -/
theorem isPosForm_prod_mul {k : ℕ} {J : Type*} [Fintype J] {φf : Fin k → J → X → ℝ}
    (hφ : ∀ e j, Continuous (φf e j)) {Q : X → X → ℝ} (hQ : KCont Q) (hpos : IsPosForm μ Q) :
    ∀ (n : ℕ) (g : Fin n → Fin k),
      IsPosForm μ (fun x y ↦ (∏ i, featK (φf (g i)) x y) * Q x y) := by
  intro n
  induction n with
  | zero =>
    intro g u hu
    rw [form_congr μ (fun x y ↦ (by simp :
      (∏ i : Fin 0, featK (φf (g i)) x y) * Q x y = Q x y))]
    exact hpos u hu
  | succ n ih =>
    intro g u hu
    rw [form_congr μ (fun x y ↦ (by rw [Fin.prod_univ_succ, mul_assoc] :
      (∏ i : Fin (n + 1), featK (φf (g i)) x y) * Q x y =
        featK (φf (g 0)) x y * ((∏ i : Fin n, featK (φf (g i.succ)) x y) * Q x y)))]
    exact isPosForm_featK_mul μ (hφ (g 0))
      (kcont_mul (kcont_prod fun i : Fin n ↦ kcont_featK (hφ (g i.succ))) hQ)
      (ih fun i ↦ g i.succ) u hu

/-! ## 5. The shift step (PF3) -/

/-- **PF3, for any features.** `m` is a combination of features chosen by an injective map. -/
theorem shift_step_feat {A B : Type*} [Fintype A] [Fintype B] {ψ : B → X → ℝ}
    (hψ : ∀ b, Continuous (ψ b)) {ι : A → B} (hι : Function.Injective ι) (lam : A → ℝ)
    {Q : X → X → ℝ} (hQ : KCont Q) (hsym : ∀ x y, Q x y = Q y x) (hpos : IsPosForm μ Q)
    {u ξ : X → ℝ} (hu : Continuous u) (hξ : Continuous ξ) :
    form μ Q (fun x ↦ u x * ∑ a, lam a * ψ (ι a) x) ξ ^ 2 ≤
      (∑ a, lam a ^ 2) * form μ (fun x y ↦ featK ψ x y * Q x y) u u * form μ Q ξ ξ := by
  have h1 : form μ Q (fun x ↦ u x * ∑ a, lam a * ψ (ι a) x) ξ =
      ∑ a, lam a * form μ Q (fun x ↦ u x * ψ (ι a) x) ξ :=
    calc form μ Q (fun x ↦ u x * ∑ a, lam a * ψ (ι a) x) ξ
        = ∫ p : X × X, ∑ a, lam a * (u p.1 * ψ (ι a) p.1 * Q p.1 p.2 * ξ p.2) ∂(μ.prod μ) :=
          integral_congr_ae (Eventually.of_forall fun p ↦
            (by
              rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
              exact Finset.sum_congr rfl fun a _ ↦ by ring :
              u p.1 * (∑ a, lam a * ψ (ι a) p.1) * Q p.1 p.2 * ξ p.2 =
                ∑ a, lam a * (u p.1 * ψ (ι a) p.1 * Q p.1 p.2 * ξ p.2)))
      _ = ∑ a, ∫ p : X × X, lam a * (u p.1 * ψ (ι a) p.1 * Q p.1 p.2 * ξ p.2) ∂(μ.prod μ) :=
          integral_finsetSum _ fun a _ ↦
            (integrable_integrand μ hQ (hu.mul (hψ (ι a))) hξ).const_mul (lam a)
      _ = ∑ a, lam a * form μ Q (fun x ↦ u x * ψ (ι a) x) ξ :=
          Finset.sum_congr rfl fun a _ ↦ integral_const_mul (lam a) _
  have hC : 0 ≤ form μ Q ξ ξ := hpos ξ hξ
  have hG : ∀ b : B, 0 ≤ form μ Q (fun x ↦ u x * ψ b x) (fun x ↦ u x * ψ b x) := fun b ↦
    hpos _ (hu.mul (hψ b))
  have h2 : ∀ a : A, form μ Q (fun x ↦ u x * ψ (ι a) x) ξ ^ 2 ≤
      form μ Q (fun x ↦ u x * ψ (ι a) x) (fun x ↦ u x * ψ (ι a) x) * form μ Q ξ ξ := fun a ↦
    form_sq_le μ hQ hsym hpos (hu.mul (hψ (ι a))) hξ
  have h3 : ∑ a, form μ Q (fun x ↦ u x * ψ (ι a) x) (fun x ↦ u x * ψ (ι a) x) ≤
      form μ (fun x y ↦ featK ψ x y * Q x y) u u := by
    rw [form_featK_mul μ hψ hQ hu hu]
    exact sum_comp_le_of_injective hι hG
  have hΛ : 0 ≤ ∑ a, lam a ^ 2 := Finset.sum_nonneg fun a _ ↦ sq_nonneg (lam a)
  rw [h1]
  calc (∑ a, lam a * form μ Q (fun x ↦ u x * ψ (ι a) x) ξ) ^ 2
      ≤ (∑ a, lam a ^ 2) * ∑ a, form μ Q (fun x ↦ u x * ψ (ι a) x) ξ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (∑ a, lam a ^ 2) * ∑ a, form μ Q (fun x ↦ u x * ψ (ι a) x)
          (fun x ↦ u x * ψ (ι a) x) * form μ Q ξ ξ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ h2 a) hΛ
    _ = (∑ a, lam a ^ 2) * (∑ a, form μ Q (fun x ↦ u x * ψ (ι a) x)
          (fun x ↦ u x * ψ (ι a) x)) * form μ Q ξ ξ := by
        rw [← Finset.sum_mul]
        ring
    _ ≤ (∑ a, lam a ^ 2) * form μ (fun x y ↦ featK ψ x y * Q x y) u u * form μ Q ξ ξ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hΛ) hC

/-- **PF3.** `m` is a combination of products of one feature of each of the `k` links, the
products chosen by an injective map. -/
theorem shift_step {k : ℕ} {J A : Type*} [Fintype J] [Fintype A]
    {φf : Fin k → J → X → ℝ} (hφ : ∀ e j, Continuous (φf e j))
    {ι : A → Fin k → J} (hι : Function.Injective ι) (lam : A → ℝ)
    {Q : X → X → ℝ} (hQ : KCont Q) (hsym : ∀ x y, Q x y = Q y x) (hpos : IsPosForm μ Q)
    {u ξ : X → ℝ} (hu : Continuous u) (hξ : Continuous ξ) :
    form μ Q (fun x ↦ u x * ∑ a, lam a * ∏ e, φf e (ι a e) x) ξ ^ 2 ≤
      (∑ a, lam a ^ 2) * form μ (fun x y ↦ prodK φf x y * Q x y) u u * form μ Q ξ ξ := by
  have h := shift_step_feat μ (ψ := fun (j : Fin k → J) (z : X) ↦ ∏ e, φf e (j e) z)
    (fun j ↦ continuous_finsetProd _ fun e _ ↦ hφ e (j e)) hι lam hQ hsym hpos hu hξ
  rw [form_congr μ (fun x y ↦ (by rw [prodK_eq_featK] :
    prodK φf x y * Q x y =
      featK (fun (j : Fin k → J) (z : X) ↦ ∏ e, φf e (j e) z) x y * Q x y))]
  exact h

/-! ## 6. The product of the `k` kernels under the `k`-th power of their sum (PF4) -/

/-- **PF4.** Among the `k^k` maps `Fin k → Fin k` the `k!` bijections each give the product of
the `k` kernels; every other monomial is a positive form. -/
theorem prod_le_pow_sum {k : ℕ} {J : Type*} [Fintype J] {φf : Fin k → J → X → ℝ}
    (hφ : ∀ e j, Continuous (φf e j)) {Q : X → X → ℝ} (hQ : KCont Q) (hpos : IsPosForm μ Q)
    {u : X → ℝ} (hu : Continuous u) :
    (k.factorial : ℝ) * form μ (fun x y ↦ prodK φf x y * Q x y) u u ≤
      form μ (fun x y ↦ sumK φf x y ^ k * Q x y) u u := by
  have hpow : ∀ x y : X, sumK φf x y ^ k * Q x y =
      ∑ g : Fin k → Fin k, (∏ i, featK (φf (g i)) x y) * Q x y := by
    intro x y
    have h1 : (∏ _i : Fin k, ∑ e, featK (φf e) x y) = sumK φf x y ^ k := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rfl
    have h2 : (∏ _i : Fin k, ∑ e, featK (φf e) x y) =
        ∑ g : Fin k → Fin k, ∏ i, featK (φf (g i)) x y :=
      Fintype.prod_sum fun (_ : Fin k) (e : Fin k) ↦ featK (φf e) x y
    rw [← h1, h2, Finset.sum_mul]
  have hsum : form μ (fun x y ↦ sumK φf x y ^ k * Q x y) u u =
      ∑ g : Fin k → Fin k, form μ (fun x y ↦ (∏ i, featK (φf (g i)) x y) * Q x y) u u := by
    rw [form_congr μ hpow]
    exact form_kernel_sum μ
      (fun g : Fin k → Fin k ↦ kcont_mul (kcont_prod fun i ↦ kcont_featK (hφ (g i))) hQ) hu hu
  have hT : ∀ g : Fin k → Fin k,
      0 ≤ form μ (fun x y ↦ (∏ i, featK (φf (g i)) x y) * Q x y) u u := fun g ↦
    isPosForm_prod_mul μ hφ hQ hpos k g u hu
  have hperm : ∀ σ : Equiv.Perm (Fin k),
      form μ (fun x y ↦ (∏ i, featK (φf (σ i)) x y) * Q x y) u u =
        form μ (fun x y ↦ prodK φf x y * Q x y) u u := fun σ ↦
    form_congr μ (fun x y ↦ by
      rw [Equiv.prod_comp σ (fun e ↦ featK (φf e) x y)]
      rfl) u u
  have hcount : ∑ σ : Equiv.Perm (Fin k),
      form μ (fun x y ↦ (∏ i, featK (φf (σ i)) x y) * Q x y) u u =
        (k.factorial : ℝ) * form μ (fun x y ↦ prodK φf x y * Q x y) u u := by
    rw [Finset.sum_congr rfl fun σ _ ↦ hperm σ, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum, ← hcount]
  exact sum_comp_le_of_injective (ι := fun σ : Equiv.Perm (Fin k) ↦ (σ : Fin k → Fin k))
    DFunLike.coe_injective hT

/-! ## 7. The series of the exponential (PF5) and the exponential of a feature kernel (PF6) -/

/-- **PF5.** The form of `e^{βS} R` is the sum of the forms of `S^N R` with the weights of the
exponential series. -/
theorem hasSum_form_exp {S R : X → X → ℝ} (hS : KCont S) (hR : KCont R) {y : ℝ}
    (hy : ∀ x x' : X, |S x x'| ≤ y) (β : ℝ) {u v : X → ℝ} (hu : Continuous u)
    (hv : Continuous v) :
    HasSum (fun N : ℕ ↦ β ^ N / (N.factorial : ℝ) *
        form μ (fun x x' ↦ S x x' ^ N * R x x') u v)
      (form μ (fun x x' ↦ Real.exp (β * S x x') * R x x') u v) := by
  have hw : Continuous fun p : X × X ↦ u p.1 * R p.1 p.2 * v p.2 :=
    ((hu.comp continuous_fst).mul hR).mul (hv.comp continuous_snd)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  have hterm : ∀ (N : ℕ) (p : X × X),
      β ^ N / (N.factorial : ℝ) * (u p.1 * (S p.1 p.2 ^ N * R p.1 p.2) * v p.2) =
        (β * S p.1 p.2) ^ N / (N.factorial : ℝ) * (u p.1 * R p.1 p.2 * v p.2) := by
    intro N p
    rw [mul_pow]
    ring
  have hlim : ∀ p : X × X, HasSum
      (fun N : ℕ ↦ β ^ N / (N.factorial : ℝ) * (u p.1 * (S p.1 p.2 ^ N * R p.1 p.2) * v p.2))
      (u p.1 * (Real.exp (β * S p.1 p.2) * R p.1 p.2) * v p.2) := by
    intro p
    have h1 : HasSum (fun N : ℕ ↦ (β * S p.1 p.2) ^ N / (N.factorial : ℝ))
        (Real.exp (β * S p.1 p.2)) := by
      have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (β * S p.1 p.2)
      rwa [← Real.exp_eq_exp_ℝ] at h
    have h2 := h1.mul_right (u p.1 * R p.1 p.2 * v p.2)
    have h3 : (fun N : ℕ ↦ β ^ N / (N.factorial : ℝ) *
        (u p.1 * (S p.1 p.2 ^ N * R p.1 p.2) * v p.2)) =
        fun N : ℕ ↦ (β * S p.1 p.2) ^ N / (N.factorial : ℝ) * (u p.1 * R p.1 p.2 * v p.2) :=
      funext fun N ↦ hterm N p
    have h4 : u p.1 * (Real.exp (β * S p.1 p.2) * R p.1 p.2) * v p.2 =
        Real.exp (β * S p.1 p.2) * (u p.1 * R p.1 p.2 * v p.2) := by ring
    exact (congrArg₂ (fun (g : ℕ → ℝ) (a : ℝ) ↦ HasSum g a) h3 h4).mpr h2
  have hbound : ∀ (N : ℕ) (p : X × X),
      ‖β ^ N / (N.factorial : ℝ) * (u p.1 * (S p.1 p.2 ^ N * R p.1 p.2) * v p.2)‖ ≤
        (|β| * y) ^ N / (N.factorial : ℝ) * C := by
    intro N p
    have hfac : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast N.factorial_pos
    have hy0 : 0 ≤ y := (abs_nonneg _).trans (hy p.1 p.2)
    have hb1 : (|β| * |S p.1 p.2|) ^ N ≤ (|β| * y) ^ N :=
      pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hy p.1 p.2) (abs_nonneg _)) N
    have hb2 : ‖u p.1 * R p.1 p.2 * v p.2‖ ≤ C := hC p (Set.mem_univ p)
    have hb3 : 0 ≤ (|β| * y) ^ N / (N.factorial : ℝ) :=
      div_nonneg (pow_nonneg (mul_nonneg (abs_nonneg _) hy0) N) hfac.le
    rw [hterm N p, norm_mul, Real.norm_eq_abs ((β * S p.1 p.2) ^ N / (N.factorial : ℝ)),
      abs_div, abs_pow, abs_mul, abs_of_pos hfac]
    exact mul_le_mul (div_le_div_of_nonneg_right hb1 hfac.le) hb2 (norm_nonneg _) hb3
  have hmeas : ∀ N : ℕ, AEStronglyMeasurable
      (fun p : X × X ↦
        β ^ N / (N.factorial : ℝ) * (u p.1 * (S p.1 p.2 ^ N * R p.1 p.2) * v p.2))
      (μ.prod μ) := fun N ↦
    (continuous_const.mul (((hu.comp continuous_fst).mul
      ((Continuous.pow hS N).mul hR)).mul (hv.comp continuous_snd))).aestronglyMeasurable
  have hmain := hasSum_integral_of_dominated_convergence (μ := μ.prod μ)
    (F := fun (N : ℕ) (p : X × X) ↦
      β ^ N / (N.factorial : ℝ) * (u p.1 * (S p.1 p.2 ^ N * R p.1 p.2) * v p.2))
    (f := fun p : X × X ↦ u p.1 * (Real.exp (β * S p.1 p.2) * R p.1 p.2) * v p.2)
    (fun (N : ℕ) (_ : X × X) ↦ (|β| * y) ^ N / (N.factorial : ℝ) * C)
    hmeas (fun N ↦ Eventually.of_forall fun p ↦ hbound N p)
    (Eventually.of_forall fun _ ↦ (Real.summable_pow_div_factorial (|β| * y)).mul_right C)
    (integrable_const _) (Eventually.of_forall hlim)
  have hfun : (fun N : ℕ ↦ β ^ N / (N.factorial : ℝ) *
      form μ (fun x x' ↦ S x x' ^ N * R x x') u v) =
      fun N : ℕ ↦ ∫ p : X × X,
        β ^ N / (N.factorial : ℝ) * (u p.1 * (S p.1 p.2 ^ N * R p.1 p.2) * v p.2)
        ∂(μ.prod μ) :=
    funext fun N ↦ (integral_const_mul _ _).symm
  exact (congrArg (fun g : ℕ → ℝ ↦
    HasSum g (form μ (fun x x' ↦ Real.exp (β * S x x') * R x x') u v)) hfun).mpr hmain

/-- **PF6.** The exponential of a feature kernel times a positive form is positive. -/
theorem isPosForm_exp_mul {ι : Type*} [Fintype ι] {φ : ι → X → ℝ}
    (hφ : ∀ i, Continuous (φ i)) {β : ℝ} (hβ : 0 ≤ β) {Q : X → X → ℝ} (hQ : KCont Q)
    (hpos : IsPosForm μ Q) : IsPosForm μ (fun x y ↦ Real.exp (β * featK φ x y) * Q x y) := by
  intro u hu
  obtain ⟨y, hy⟩ := isCompact_univ.exists_bound_of_continuousOn
    (Continuous.continuousOn (kcont_featK hφ))
  have hy' : ∀ x x' : X, |featK φ x x'| ≤ y := fun x x' ↦ by
    have h := hy (x, x') (Set.mem_univ _)
    rwa [Real.norm_eq_abs] at h
  have hs := hasSum_form_exp μ (kcont_featK hφ) hQ hy' β hu hu
  refine ge_of_tendsto' hs.tendsto_sum_nat fun n ↦ Finset.sum_nonneg fun N _ ↦ ?_
  exact mul_nonneg (div_nonneg (pow_nonneg hβ N) (Nat.cast_nonneg _))
    (isPosForm_pow_mul μ hφ hQ hpos N u hu)

/-- **PF6, for the `k` links.** -/
theorem isPosForm_exp_sumK_mul {k : ℕ} {J : Type*} [Fintype J] {φf : Fin k → J → X → ℝ}
    (hφ : ∀ e j, Continuous (φf e j)) {β : ℝ} (hβ : 0 ≤ β) {Q : X → X → ℝ} (hQ : KCont Q)
    (hpos : IsPosForm μ Q) : IsPosForm μ (fun x y ↦ Real.exp (β * sumK φf x y) * Q x y) := by
  intro u hu
  rw [form_congr μ (fun x y ↦ (by rw [sumK_eq_featK] :
    Real.exp (β * sumK φf x y) * Q x y =
      Real.exp (β * featK (fun p : Fin k × J ↦ φf p.1 p.2) x y) * Q x y))]
  exact isPosForm_exp_mul μ (fun p : Fin k × J ↦ hφ p.1 p.2) hβ hQ hpos u hu

end Forms

/-! ## 8. The arithmetic of the shift by `k` powers (PF7) -/

/-- Vandermonde: `C(N + k, k) = Σ_{i ≤ k} C(N, i) C(k, i)`. -/
lemma choose_add_eq_sum (N k : ℕ) :
    (N + k).choose k = ∑ i ∈ Finset.range (k + 1), N.choose i * k.choose i := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [Nat.choose_symm hik]

/-- The partial sums of `C(N, i) z^N / N!` are at most `z^i e^z / i!`. -/
lemma sum_choose_pow_le {z : ℝ} (hz : 0 ≤ z) (i M : ℕ) :
    ∑ N ∈ Finset.range M, (N.choose i : ℝ) * z ^ N / (N.factorial : ℝ) ≤
      z ^ i / (i.factorial : ℝ) * Real.exp z := by
  have hterm : ∀ N : ℕ, 0 ≤ (N.choose i : ℝ) * z ^ N / (N.factorial : ℝ) := fun N ↦
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz N)) (Nat.cast_nonneg _)
  have hshift : ∀ j : ℕ, ((i + j).choose i : ℝ) * z ^ (i + j) / ((i + j).factorial : ℝ) =
      z ^ i / (i.factorial : ℝ) * (z ^ j / (j.factorial : ℝ)) := by
    intro j
    have hnat : (i + j).choose i * j.factorial * i.factorial = (i + j).factorial := by
      have h := Nat.add_choose_mul_factorial_mul_factorial j i
      rwa [Nat.add_comm j i] at h
    have hfac : ((i + j).factorial : ℝ) =
        ((i + j).choose i : ℝ) * ((j.factorial : ℝ) * (i.factorial : ℝ)) := by
      rw [← mul_assoc]
      exact_mod_cast hnat.symm
    have hC : ((i + j).choose i : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right i j)).ne'
    rw [hfac, pow_add, mul_div_mul_left _ _ hC, div_mul_div_comm, mul_comm (j.factorial : ℝ)]
  have h0 : ∑ N ∈ Finset.range i, (N.choose i : ℝ) * z ^ N / (N.factorial : ℝ) = 0 :=
    Finset.sum_eq_zero fun N hN ↦ by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hN), Nat.cast_zero, zero_mul, zero_div]
  calc ∑ N ∈ Finset.range M, (N.choose i : ℝ) * z ^ N / (N.factorial : ℝ)
      ≤ ∑ N ∈ Finset.range (i + M), (N.choose i : ℝ) * z ^ N / (N.factorial : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.le_add_left M i)) fun N _ _ ↦ hterm N
    _ = ∑ j ∈ Finset.range M,
          ((i + j).choose i : ℝ) * z ^ (i + j) / ((i + j).factorial : ℝ) := by
        rw [Finset.sum_range_add, h0, zero_add]
    _ = ∑ j ∈ Finset.range M, z ^ i / (i.factorial : ℝ) * (z ^ j / (j.factorial : ℝ)) :=
        Finset.sum_congr rfl fun j _ ↦ hshift j
    _ = z ^ i / (i.factorial : ℝ) * ∑ j ∈ Finset.range M, z ^ j / (j.factorial : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ z ^ i / (i.factorial : ℝ) * Real.exp z :=
        mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hz M)
          (div_nonneg (pow_nonneg hz i) (Nat.cast_nonneg _))

/-- The constant of the shift by `k` powers:
`β⁻ᵏ e^{βy} Σ_{i ≤ k} C(k, i) (βy)^i / i!`. -/
def shiftConst (k : ℕ) (β y : ℝ) : ℝ :=
  (β ^ k)⁻¹ * (Real.exp (β * y) *
    ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (β * y) ^ i / (i.factorial : ℝ))

lemma shiftConst_nonneg (k : ℕ) {β y : ℝ} (hβ : 0 < β) (hy : 0 ≤ y) : 0 ≤ shiftConst k β y :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg hβ.le k))
    (mul_nonneg (Real.exp_pos _).le
      (Finset.sum_nonneg fun i _ ↦
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_nonneg hβ.le hy) i))
          (Nat.cast_nonneg _)))

/-- **PF7.** The partial sums of the series of the shift are at most `shiftConst`. -/
theorem sum_shift_le (k : ℕ) {β y : ℝ} (hβ : 0 < β) (hy : 0 ≤ y) (M : ℕ) :
    ∑ N ∈ Finset.range M,
        (β ^ k)⁻¹ * (((N + k).choose k : ℝ) * (β * y) ^ N / (N.factorial : ℝ)) ≤
      shiftConst k β y := by
  have hz : 0 ≤ β * y := mul_nonneg hβ.le hy
  have hinv : 0 ≤ (β ^ k)⁻¹ := inv_nonneg.mpr (pow_nonneg hβ.le k)
  have hmain : ∑ N ∈ Finset.range M,
      ((N + k).choose k : ℝ) * (β * y) ^ N / (N.factorial : ℝ) ≤
      Real.exp (β * y) *
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (β * y) ^ i / (i.factorial : ℝ) :=
    calc ∑ N ∈ Finset.range M, ((N + k).choose k : ℝ) * (β * y) ^ N / (N.factorial : ℝ)
        = ∑ N ∈ Finset.range M, ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * ((N.choose i : ℝ) * (β * y) ^ N / (N.factorial : ℝ)) :=
          Finset.sum_congr rfl fun N _ ↦ by
            have hcast : ((N + k).choose k : ℝ) =
                ∑ i ∈ Finset.range (k + 1), (N.choose i : ℝ) * (k.choose i : ℝ) := by
              exact_mod_cast choose_add_eq_sum N k
            rw [hcast, Finset.sum_mul, Finset.sum_div]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            ∑ N ∈ Finset.range M, (N.choose i : ℝ) * (β * y) ^ N / (N.factorial : ℝ) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            ((β * y) ^ i / (i.factorial : ℝ) * Real.exp (β * y)) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (sum_choose_pow_le hz i M) (Nat.cast_nonneg _)
      _ = Real.exp (β * y) *
            ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (β * y) ^ i / (i.factorial : ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  calc ∑ N ∈ Finset.range M,
        (β ^ k)⁻¹ * (((N + k).choose k : ℝ) * (β * y) ^ N / (N.factorial : ℝ))
      = (β ^ k)⁻¹ * ∑ N ∈ Finset.range M,
          ((N + k).choose k : ℝ) * (β * y) ^ N / (N.factorial : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ shiftConst k β y := mul_le_mul_of_nonneg_left hmain hinv

/-- **PF7, on sequences.** The shift by `k` powers with no measure: if
`k! · p_N² ≤ Λ · a_{N+k} · c_N` and `c_N ≤ y^N X`, the sum of `β^N p_N / N!` is controlled by
the sum of `β^N a_N / N!`.  At `k = 1` it is the row ES0 of the slope page's section 74. -/
theorem shift_seq_k (k : ℕ) {β y Λ X P Atot : ℝ} (hβ : 0 < β) (hy : 0 ≤ y) (hΛ : 0 ≤ Λ)
    (hX : 0 ≤ X) {a c p : ℕ → ℝ} (ha : ∀ N, 0 ≤ a N) (hc : ∀ N, c N ≤ y ^ N * X)
    (hp : ∀ N, (k.factorial : ℝ) * p N ^ 2 ≤ Λ * a (N + k) * c N)
    (hP : HasSum (fun N : ℕ ↦ β ^ N / (N.factorial : ℝ) * p N) P)
    (hA : HasSum (fun N : ℕ ↦ β ^ N / (N.factorial : ℝ) * a N) Atot) :
    P ^ 2 ≤ Λ * shiftConst k β y * Atot * X := by
  have hw : ∀ n : ℕ, 0 < β ^ n / (n.factorial : ℝ) := fun n ↦
    div_pos (pow_pos hβ n) (by exact_mod_cast n.factorial_pos)
  have hkf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  have hbk : β ^ k ≠ 0 := (pow_pos hβ k).ne'
  have hf : ∀ N : ℕ, 0 ≤ Λ * X *
      ((β ^ k)⁻¹ * (((N + k).choose k : ℝ) * (β * y) ^ N / (N.factorial : ℝ))) := fun N ↦
    mul_nonneg (mul_nonneg hΛ hX)
      (mul_nonneg (inv_nonneg.mpr (pow_nonneg hβ.le k))
        (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_nonneg hβ.le hy) N))
          (Nat.cast_nonneg _)))
  have hg : ∀ N : ℕ, 0 ≤ β ^ (N + k) / ((N + k).factorial : ℝ) * a (N + k) := fun N ↦
    mul_nonneg (hw (N + k)).le (ha (N + k))
  have ht : ∀ N : ℕ, (β ^ N / (N.factorial : ℝ) * p N) ^ 2 ≤
      Λ * X * ((β ^ k)⁻¹ * (((N + k).choose k : ℝ) * (β * y) ^ N / (N.factorial : ℝ))) *
        (β ^ (N + k) / ((N + k).factorial : ℝ) * a (N + k)) := by
    intro N
    have hnf : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
    have hC : ((N + k).choose k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left k N)).ne'
    have hfac : ((N + k).factorial : ℝ) =
        ((N + k).choose k : ℝ) * (N.factorial : ℝ) * (k.factorial : ℝ) := by
      exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial N k).symm
    have hden : ((N + k).choose k : ℝ) * (N.factorial : ℝ) * (k.factorial : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hC hnf) hkf.ne'
    -- the weight `k` steps up, in terms of the weight at `N`
    have hI1 : β ^ (N + k) / ((N + k).factorial : ℝ) *
        (((N + k).choose k : ℝ) * (k.factorial : ℝ)) =
        β ^ N / (N.factorial : ℝ) * β ^ k := by
      rw [hfac, pow_add, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hden hnf]
      ring
    have hw2 : (β * y) ^ N / (N.factorial : ℝ) = β ^ N / (N.factorial : ℝ) * y ^ N := by
      rw [mul_pow]
      ring
    have hJ : (k.factorial : ℝ) *
        (Λ * X * ((β ^ k)⁻¹ * (((N + k).choose k : ℝ) * (β * y) ^ N / (N.factorial : ℝ))) *
          (β ^ (N + k) / ((N + k).factorial : ℝ) * a (N + k))) =
        (β ^ N / (N.factorial : ℝ)) ^ 2 * (Λ * a (N + k) * (y ^ N * X)) :=
      calc (k.factorial : ℝ) *
            (Λ * X * ((β ^ k)⁻¹ * (((N + k).choose k : ℝ) * (β * y) ^ N / (N.factorial : ℝ))) *
              (β ^ (N + k) / ((N + k).factorial : ℝ) * a (N + k)))
          = Λ * X * a (N + k) * (β ^ k)⁻¹ * ((β * y) ^ N / (N.factorial : ℝ)) *
              (β ^ (N + k) / ((N + k).factorial : ℝ) *
                (((N + k).choose k : ℝ) * (k.factorial : ℝ))) := by ring
        _ = Λ * X * a (N + k) * (β ^ k)⁻¹ * (β ^ N / (N.factorial : ℝ) * y ^ N) *
              (β ^ N / (N.factorial : ℝ) * β ^ k) := by rw [hI1, hw2]
        _ = (β ^ N / (N.factorial : ℝ)) ^ 2 * (Λ * a (N + k) * (y ^ N * X)) *
              ((β ^ k)⁻¹ * β ^ k) := by ring
        _ = (β ^ N / (N.factorial : ℝ)) ^ 2 * (Λ * a (N + k) * (y ^ N * X)) := by
            rw [inv_mul_cancel₀ hbk, mul_one]
    have hpN : (k.factorial : ℝ) * p N ^ 2 ≤ Λ * a (N + k) * (y ^ N * X) :=
      (hp N).trans (mul_le_mul_of_nonneg_left (hc N) (mul_nonneg hΛ (ha (N + k))))
    have hmul : (k.factorial : ℝ) * (β ^ N / (N.factorial : ℝ) * p N) ^ 2 ≤
        (k.factorial : ℝ) *
          (Λ * X * ((β ^ k)⁻¹ * (((N + k).choose k : ℝ) * (β * y) ^ N / (N.factorial : ℝ))) *
            (β ^ (N + k) / ((N + k).factorial : ℝ) * a (N + k))) := by
      rw [hJ]
      calc (k.factorial : ℝ) * (β ^ N / (N.factorial : ℝ) * p N) ^ 2
          = (β ^ N / (N.factorial : ℝ)) ^ 2 * ((k.factorial : ℝ) * p N ^ 2) := by ring
        _ ≤ (β ^ N / (N.factorial : ℝ)) ^ 2 * (Λ * a (N + k) * (y ^ N * X)) :=
            mul_le_mul_of_nonneg_left hpN (sq_nonneg _)
    exact le_of_mul_le_mul_left hmul hkf
  -- every partial sum
  have hpart : ∀ M : ℕ, (∑ N ∈ Finset.range M, β ^ N / (N.factorial : ℝ) * p N) ^ 2 ≤
      Λ * X * shiftConst k β y * Atot := by
    intro M
    have h1 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range M)
      (fun N _ ↦ hf N) (fun N _ ↦ hg N) (fun N _ ↦ ht N)
    have h2 : ∑ N ∈ Finset.range M, Λ * X *
        ((β ^ k)⁻¹ * (((N + k).choose k : ℝ) * (β * y) ^ N / (N.factorial : ℝ))) ≤
        Λ * X * shiftConst k β y := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_shift_le k hβ hy M) (mul_nonneg hΛ hX)
    have h3 : ∑ N ∈ Finset.range M, β ^ (N + k) / ((N + k).factorial : ℝ) * a (N + k) ≤
        Atot := by
      have hinj : Set.InjOn (fun N : ℕ ↦ N + k) (↑(Finset.range M) : Set ℕ) :=
        fun N _ N' _ h ↦ Nat.add_right_cancel h
      have hmap : ∑ n ∈ (Finset.range M).image (fun N : ℕ ↦ N + k),
          β ^ n / (n.factorial : ℝ) * a n =
          ∑ N ∈ Finset.range M, β ^ (N + k) / ((N + k).factorial : ℝ) * a (N + k) :=
        Finset.sum_image hinj
      rw [← hmap]
      exact sum_le_hasSum _ (fun n _ ↦ mul_nonneg (hw n).le (ha n)) hA
    have h4 : 0 ≤ ∑ N ∈ Finset.range M,
        β ^ (N + k) / ((N + k).factorial : ℝ) * a (N + k) :=
      Finset.sum_nonneg fun N _ ↦ hg N
    have h5 : 0 ≤ Λ * X * shiftConst k β y :=
      mul_nonneg (mul_nonneg hΛ hX) (shiftConst_nonneg k hβ hy)
    exact h1.trans (mul_le_mul h2 h3 h4 h5)
  have hlim : Tendsto (fun M : ℕ ↦ (∑ N ∈ Finset.range M, β ^ N / (N.factorial : ℝ) * p N) ^ 2)
      atTop (𝓝 (P ^ 2)) := hP.tendsto_sum_nat.pow 2
  have hfin : P ^ 2 ≤ Λ * X * shiftConst k β y * Atot := le_of_tendsto' hlim hpart
  calc P ^ 2 ≤ Λ * X * shiftConst k β y * Atot := hfin
    _ = Λ * shiftConst k β y * Atot * X := by ring

/-! ## 9. The shift inequality with a spectator and a nonnegative weight (PF8, PF9) -/

section Main

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- **PF8.** `K = e^{β Σ_e S_e} R` with `R` symmetric, positive as a form and nonnegative at
every point; `ξ ≥ 0` at every point; `m` a combination of products of one feature of each of
the `k` links, chosen by an injective map. -/
theorem shift_exp {k : ℕ} {J A : Type*} [Fintype J] [Fintype A]
    {φf : Fin k → J → X → ℝ} (hφ : ∀ e j, Continuous (φf e j))
    {ι : A → Fin k → J} (hι : Function.Injective ι) (lam : A → ℝ)
    {R : X → X → ℝ} (hR : KCont R) (hRsym : ∀ x x', R x x' = R x' x)
    (hRpos : IsPosForm μ R) (hR0 : ∀ x x', 0 ≤ R x x')
    {β y : ℝ} (hβ : 0 < β) (hy0 : 0 ≤ y) (hy : ∀ x x', |sumK φf x x'| ≤ y)
    {u ξ : X → ℝ} (hu : Continuous u) (hξ : Continuous ξ) (hξ0 : ∀ x, 0 ≤ ξ x) :
    form μ (fun x x' ↦ Real.exp (β * sumK φf x x') * R x x')
        (fun x ↦ u x * ∑ a, lam a * ∏ e, φf e (ι a e) x) ξ ^ 2 ≤
      (∑ a, lam a ^ 2) * shiftConst k β y *
        form μ (fun x x' ↦ Real.exp (β * sumK φf x x') * R x x') u u * form μ R ξ ξ := by
  have hSc : KCont (sumK φf) := kcont_sumK hφ
  have hQc : ∀ N : ℕ, KCont (fun x x' ↦ sumK φf x x' ^ N * R x x') := fun N ↦
    kcont_mul (kcont_pow hSc N) hR
  have hQsym : ∀ (N : ℕ) (x x' : X),
      sumK φf x x' ^ N * R x x' = sumK φf x' x ^ N * R x' x := fun N x x' ↦ by
    rw [sumK_symm φf x x', hRsym x x']
  have hQpos : ∀ N : ℕ, IsPosForm μ (fun x x' ↦ sumK φf x x' ^ N * R x x') := fun N ↦
    isPosForm_sumK_pow_mul μ hφ hR hRpos N
  have hm : Continuous fun x ↦ u x * ∑ a, lam a * ∏ e, φf e (ι a e) x :=
    hu.mul (continuous_finsetSum _ fun a _ ↦
      continuous_const.mul (continuous_finsetProd _ fun e _ ↦ hφ e (ι a e)))
  have hΛ : 0 ≤ ∑ a, lam a ^ 2 := Finset.sum_nonneg fun a _ ↦ sq_nonneg (lam a)
  have hc : ∀ N : ℕ,
      form μ (fun x x' ↦ sumK φf x x' ^ N * R x x') ξ ξ ≤ y ^ N * form μ R ξ ξ := by
    intro N
    calc form μ (fun x x' ↦ sumK φf x x' ^ N * R x x') ξ ξ
        ≤ ∫ p : X × X, y ^ N * (ξ p.1 * R p.1 p.2 * ξ p.2) ∂(μ.prod μ) :=
          integral_mono (integrable_integrand μ (hQc N) hξ hξ)
            ((integrable_integrand μ hR hξ hξ).const_mul (y ^ N)) fun p ↦ by
              have hs : sumK φf p.1 p.2 ^ N ≤ y ^ N :=
                (le_abs_self _).trans (by
                  rw [abs_pow]
                  exact pow_le_pow_left₀ (abs_nonneg _) (hy p.1 p.2) N)
              have h0 : 0 ≤ ξ p.1 * R p.1 p.2 * ξ p.2 :=
                mul_nonneg (mul_nonneg (hξ0 p.1) (hR0 p.1 p.2)) (hξ0 p.2)
              calc ξ p.1 * (sumK φf p.1 p.2 ^ N * R p.1 p.2) * ξ p.2
                  = sumK φf p.1 p.2 ^ N * (ξ p.1 * R p.1 p.2 * ξ p.2) := by ring
                _ ≤ y ^ N * (ξ p.1 * R p.1 p.2 * ξ p.2) := mul_le_mul_of_nonneg_right hs h0
      _ = y ^ N * form μ R ξ ξ := integral_const_mul _ _
  have hp : ∀ N : ℕ, (k.factorial : ℝ) *
      form μ (fun x x' ↦ sumK φf x x' ^ N * R x x')
        (fun x ↦ u x * ∑ a, lam a * ∏ e, φf e (ι a e) x) ξ ^ 2 ≤
      (∑ a, lam a ^ 2) * form μ (fun x x' ↦ sumK φf x x' ^ (N + k) * R x x') u u *
        form μ (fun x x' ↦ sumK φf x x' ^ N * R x x') ξ ξ := by
    intro N
    have h3 := shift_step μ hφ hι lam (hQc N) (hQsym N) (hQpos N) hu hξ
    have h4 := prod_le_pow_sum μ hφ (hQc N) (hQpos N) hu
    have h5 : form μ (fun x x' ↦ sumK φf x x' ^ k * (sumK φf x x' ^ N * R x x')) u u =
        form μ (fun x x' ↦ sumK φf x x' ^ (N + k) * R x x') u u :=
      form_congr μ (fun x x' ↦ by rw [pow_add]; ring) u u
    rw [h5] at h4
    have hcN : 0 ≤ form μ (fun x x' ↦ sumK φf x x' ^ N * R x x') ξ ξ := hQpos N ξ hξ
    calc (k.factorial : ℝ) *
          form μ (fun x x' ↦ sumK φf x x' ^ N * R x x')
            (fun x ↦ u x * ∑ a, lam a * ∏ e, φf e (ι a e) x) ξ ^ 2
        ≤ (k.factorial : ℝ) * ((∑ a, lam a ^ 2) *
            form μ (fun x x' ↦ prodK φf x x' * (sumK φf x x' ^ N * R x x')) u u *
            form μ (fun x x' ↦ sumK φf x x' ^ N * R x x') ξ ξ) :=
          mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
      _ = (∑ a, lam a ^ 2) * ((k.factorial : ℝ) *
            form μ (fun x x' ↦ prodK φf x x' * (sumK φf x x' ^ N * R x x')) u u) *
            form μ (fun x x' ↦ sumK φf x x' ^ N * R x x') ξ ξ := by ring
      _ ≤ (∑ a, lam a ^ 2) * form μ (fun x x' ↦ sumK φf x x' ^ (N + k) * R x x') u u *
            form μ (fun x x' ↦ sumK φf x x' ^ N * R x x') ξ ξ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hΛ) hcN
  exact shift_seq_k k hβ hy0 hΛ (hRpos ξ hξ)
    (a := fun N ↦ form μ (fun x x' ↦ sumK φf x x' ^ N * R x x') u u)
    (c := fun N ↦ form μ (fun x x' ↦ sumK φf x x' ^ N * R x x') ξ ξ)
    (p := fun N ↦ form μ (fun x x' ↦ sumK φf x x' ^ N * R x x')
      (fun x ↦ u x * ∑ a, lam a * ∏ e, φf e (ι a e) x) ξ)
    (fun N ↦ hQpos N u hu) hc hp
    (hasSum_form_exp μ hSc hR hy β hm hξ) (hasSum_form_exp μ hSc hR hy β hu hu)

/-- **PF9.** With a lower bound `lo` of the summed kernel of the `k` links, the weight `ξ`
stands on the right in the form of `K` itself. -/
theorem shift_exp_weight {k : ℕ} {J A : Type*} [Fintype J] [Fintype A]
    {φf : Fin k → J → X → ℝ} (hφ : ∀ e j, Continuous (φf e j))
    {ι : A → Fin k → J} (hι : Function.Injective ι) (lam : A → ℝ)
    {R : X → X → ℝ} (hR : KCont R) (hRsym : ∀ x x', R x x' = R x' x)
    (hRpos : IsPosForm μ R) (hR0 : ∀ x x', 0 ≤ R x x')
    {β y lo : ℝ} (hβ : 0 < β) (hy0 : 0 ≤ y) (hy : ∀ x x', |sumK φf x x'| ≤ y)
    (hlo : ∀ x x', lo ≤ sumK φf x x')
    {u ξ : X → ℝ} (hu : Continuous u) (hξ : Continuous ξ) (hξ0 : ∀ x, 0 ≤ ξ x) :
    form μ (fun x x' ↦ Real.exp (β * sumK φf x x') * R x x')
        (fun x ↦ u x * ∑ a, lam a * ∏ e, φf e (ι a e) x) ξ ^ 2 ≤
      (∑ a, lam a ^ 2) * shiftConst k β y * Real.exp (-(β * lo)) *
        form μ (fun x x' ↦ Real.exp (β * sumK φf x x') * R x x') u u *
        form μ (fun x x' ↦ Real.exp (β * sumK φf x x') * R x x') ξ ξ := by
  have h8 := shift_exp μ hφ hι lam hR hRsym hRpos hR0 hβ hy0 hy hu hξ hξ0
  have hKc : KCont (fun x x' ↦ Real.exp (β * sumK φf x x') * R x x') :=
    kcont_mul (kcont_exp (kcont_sumK hφ) β) hR
  have hX : form μ R ξ ξ ≤ Real.exp (-(β * lo)) *
      form μ (fun x x' ↦ Real.exp (β * sumK φf x x') * R x x') ξ ξ :=
    calc form μ R ξ ξ
        ≤ ∫ p : X × X, Real.exp (-(β * lo)) *
            (ξ p.1 * (Real.exp (β * sumK φf p.1 p.2) * R p.1 p.2) * ξ p.2) ∂(μ.prod μ) :=
          integral_mono (integrable_integrand μ hR hξ hξ)
            ((integrable_integrand μ hKc hξ hξ).const_mul (Real.exp (-(β * lo)))) fun p ↦ by
              have hprod : 0 ≤ β * (sumK φf p.1 p.2 - lo) :=
                mul_nonneg hβ.le (sub_nonneg.mpr (hlo p.1 p.2))
              have he : 1 ≤ Real.exp (-(β * lo)) * Real.exp (β * sumK φf p.1 p.2) := by
                rw [← Real.exp_add]
                exact Real.one_le_exp (by linarith)
              have h0 : 0 ≤ ξ p.1 * R p.1 p.2 * ξ p.2 :=
                mul_nonneg (mul_nonneg (hξ0 p.1) (hR0 p.1 p.2)) (hξ0 p.2)
              calc ξ p.1 * R p.1 p.2 * ξ p.2
                  = 1 * (ξ p.1 * R p.1 p.2 * ξ p.2) := (one_mul _).symm
                _ ≤ Real.exp (-(β * lo)) * Real.exp (β * sumK φf p.1 p.2) *
                      (ξ p.1 * R p.1 p.2 * ξ p.2) := mul_le_mul_of_nonneg_right he h0
                _ = Real.exp (-(β * lo)) *
                      (ξ p.1 * (Real.exp (β * sumK φf p.1 p.2) * R p.1 p.2) * ξ p.2) := by ring
      _ = Real.exp (-(β * lo)) *
            form μ (fun x x' ↦ Real.exp (β * sumK φf x x') * R x x') ξ ξ :=
          integral_const_mul _ _
  have hA : 0 ≤ (∑ a, lam a ^ 2) * shiftConst k β y *
      form μ (fun x x' ↦ Real.exp (β * sumK φf x x') * R x x') u u :=
    mul_nonneg (mul_nonneg (Finset.sum_nonneg fun a _ ↦ sq_nonneg (lam a))
      (shiftConst_nonneg k hβ hy0)) (isPosForm_exp_sumK_mul μ hφ hβ.le hR hRpos u hu)
  calc form μ (fun x x' ↦ Real.exp (β * sumK φf x x') * R x x')
        (fun x ↦ u x * ∑ a, lam a * ∏ e, φf e (ι a e) x) ξ ^ 2
      ≤ (∑ a, lam a ^ 2) * shiftConst k β y *
          form μ (fun x x' ↦ Real.exp (β * sumK φf x x') * R x x') u u * form μ R ξ ξ := h8
    _ ≤ (∑ a, lam a ^ 2) * shiftConst k β y *
          form μ (fun x x' ↦ Real.exp (β * sumK φf x x') * R x x') u u *
          (Real.exp (-(β * lo)) *
            form μ (fun x x' ↦ Real.exp (β * sumK φf x x') * R x x') ξ ξ) :=
        mul_le_mul_of_nonneg_left hX hA
    _ = (∑ a, lam a ^ 2) * shiftConst k β y * Real.exp (-(β * lo)) *
          form μ (fun x x' ↦ Real.exp (β * sumK φf x x') * R x x') u u *
          form μ (fun x x' ↦ Real.exp (β * sumK φf x x') * R x x') ξ ξ := by ring

end Main

end

end Aperanton.PositiveFormShift

#print axioms Aperanton.PositiveFormShift.isPosForm_one
#print axioms Aperanton.PositiveFormShift.form_sq_le
#print axioms Aperanton.PositiveFormShift.form_featK_mul
#print axioms Aperanton.PositiveFormShift.isPosForm_featK_mul
#print axioms Aperanton.PositiveFormShift.shift_step_feat
#print axioms Aperanton.PositiveFormShift.shift_step
#print axioms Aperanton.PositiveFormShift.prod_le_pow_sum
#print axioms Aperanton.PositiveFormShift.hasSum_form_exp
#print axioms Aperanton.PositiveFormShift.isPosForm_exp_mul
#print axioms Aperanton.PositiveFormShift.isPosForm_exp_sumK_mul
#print axioms Aperanton.PositiveFormShift.sum_shift_le
#print axioms Aperanton.PositiveFormShift.shift_seq_k
#print axioms Aperanton.PositiveFormShift.shift_exp
#print axioms Aperanton.PositiveFormShift.shift_exp_weight
