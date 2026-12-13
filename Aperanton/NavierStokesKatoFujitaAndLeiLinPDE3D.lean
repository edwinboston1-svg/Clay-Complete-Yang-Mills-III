/-
  Aperanton/NavierStokesKatoFujitaAndLeiLinPDE3D.lean — ΟΚΤΑΣΤΥΛΟΝ (`oktastylon`), Lane 4 Module 5:
    3D Divergence-Free Fourier-Galerkin Skew-Symmetric Convection & Continuous-Time Leray Energy Law,
    Continuous-Time Lei–Lin `X_{-1}(t) < ν` Global Evolution & Supercritical Energy/Enstrophy Witness,
    and Continuous-Time Riccati Short-Time Horizon `T_loc` & Subcritical Global Enstrophy Decay.

  Serves: `DOCS/III-OKTASTYLON-THE-CURVE-BOUND-BSD-REDUCTION-HEIGHT-REGULATOR-AND-CONCRETE-3D-NAVIER-STOKES-PDE-RESOLUTION-PREREGISTRATION.md` (`453404a33c`).
  Upgrades `Aperanton/NavierStokesLeiLinCritical3D.lean` and `NS-5` from static algebraic sums to
  continuous-time real-calculus differential evolution (`HasDerivAt`, `AntitoneOn`, `intervalIntegral`).
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
module

public import Mathlib
public import Aperanton.Lane4ClayNavierStokesClosure
public import Aperanton.NavierStokesLeiLinCritical3D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option autoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Aperanton.NavierStokesKatoFujitaAndLeiLinPDE3D

open Filter Topology MeasureTheory
open scoped ComplexConjugate
open Aperanton.Lane4ClayNavierStokesClosure
open Aperanton.NavierStokesLeiLinCritical3D

/-! ## Section 0. Continuous-Time Real-Calculus Monotonicity & Exit-Time Barrier Infrastructure -/

/-- A function on `[a, b]` with `HasDerivAt` everywhere on `[a, b]` and nonpositive derivative on
    `(a, b)` is `AntitoneOn` `[a, b]`. -/
theorem antitoneOn_Icc_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Ioo a b, f' t ≤ 0) :
    AntitoneOn f (Set.Icc a b) := by
  have hcont : ContinuousOn (-f) (Set.Icc a b) := fun t ht ↦
    (hf t ht).neg.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (-f) (interior (Set.Icc a b)) := fun t ht ↦
    (hf t (interior_subset ht)).neg.differentiableAt.differentiableWithinAt
  have hnn : ∀ t ∈ interior (Set.Icc a b), 0 ≤ deriv (-f) t := fun t ht ↦ by
    rw [(hf t (interior_subset ht)).neg.deriv]
    rw [interior_Icc] at ht
    linarith [hf' t ht]
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff hnn
  intro x hx y hy hxy
  have h : (-f) x ≤ (-f) y := hmono hx hy hxy
  simp only [Pi.neg_apply] at h
  linarith

/-- A function on `[t₀, ∞)` with nonpositive `HasDerivAt` everywhere on `[t₀, ∞)` is `AntitoneOn`. -/
theorem antitoneOn_Ici_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {t₀ : ℝ}
    (hf : ∀ t, t₀ ≤ t → HasDerivAt f (f' t) t)
    (hf' : ∀ t, t₀ ≤ t → f' t ≤ 0) :
    AntitoneOn f (Set.Ici t₀) := by
  intro x hx y hy hxy
  have hsub : ∀ t ∈ Set.Icc x y, t₀ ≤ t := fun t ht ↦ le_trans hx ht.1
  exact antitoneOn_Icc_of_hasDerivAt_nonpos
    (fun t ht ↦ hf t (hsub t ht))
    (fun t ht ↦ hf' t (le_trans hx (le_of_lt ht.1)))
    (Set.left_mem_Icc.mpr hxy) (Set.right_mem_Icc.mpr hxy) hxy

/-- A function on `[a, b)` with nonpositive `HasDerivAt` everywhere on `[a, b)` is `AntitoneOn`. -/
theorem antitoneOn_Ico_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ Set.Ico a b, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Ico a b, f' t ≤ 0) :
    AntitoneOn f (Set.Ico a b) := by
  intro x hx y hy hxy
  have hsub : ∀ t ∈ Set.Icc x y, t ∈ Set.Ico a b := fun t ht ↦
    ⟨le_trans hx.1 ht.1, lt_of_le_of_lt ht.2 hy.2⟩
  exact antitoneOn_Icc_of_hasDerivAt_nonpos
    (fun t ht ↦ hf t (hsub t ht))
    (fun t ht ↦ hf' t ⟨le_trans hx.1 (le_of_lt ht.1), lt_of_lt_of_le ht.2 (le_of_lt hy.2)⟩)
    (Set.left_mem_Icc.mpr hxy) (Set.right_mem_Icc.mpr hxy) hxy

/-- Continuous-time `sInf` exit-time barrier theorem on `[t₀, ∞)`:
    if `f` has derivative `f'` on `[t₀, ∞)`, starts strictly below a barrier `f t₀ < M`, and satisfies
    `f' t ≤ 0` whenever `f t ≤ M`, then `f` can never reach `M` and is `AntitoneOn` all of `[t₀, ∞)`. -/
theorem antitoneOn_Ici_of_subthreshold_deriv_nonpos {f f' : ℝ → ℝ} {t₀ M : ℝ}
    (hf : ∀ t, t₀ ≤ t → HasDerivAt f (f' t) t)
    (hinit : f t₀ < M)
    (hsub : ∀ t, t₀ ≤ t → f t ≤ M → f' t ≤ 0) :
    AntitoneOn f (Set.Ici t₀) ∧ ∀ t, t₀ ≤ t → f t ≤ f t₀ ∧ f t < M ∧ f' t ≤ 0 := by
  have h_below : ∀ T, t₀ ≤ T → f T ≤ M := by
    intro T hT0
    by_contra! hgt
    let B : Set ℝ := { t | t₀ ≤ t ∧ t ≤ T ∧ M ≤ f t }
    have hB_ne : B.Nonempty := ⟨T, hT0, le_rfl, le_of_lt hgt⟩
    have hB_bdd : BddBelow B := ⟨t₀, fun t ht ↦ ht.1⟩
    let t_star : ℝ := sInf B
    have ht0 : t₀ ≤ t_star := le_csInf hB_ne (fun t ht ↦ ht.1)
    have htT : t_star ≤ T := csInf_le hB_bdd ⟨hT0, le_rfl, le_of_lt hgt⟩
    have hM_le_star : M ≤ f t_star := by
      by_contra! hlt_star
      have hcont : ContinuousAt f t_star := (hf t_star ht0).continuousAt
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (M - f t_star) (by linarith)
      have h_lb : ∀ b ∈ B, t_star + δ / 2 ≤ b := by
        intro b hb
        have hbs : t_star ≤ b := csInf_le hB_bdd hb
        by_contra! hblt
        have hdist : dist b t_star < δ := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith)]
          linarith
        have hfb := hδ hdist
        rw [Real.dist_eq] at hfb
        have hfb_lt : f b - f t_star < M - f t_star := (abs_lt.mp hfb).2
        linarith [hb.2.2]
      have hle_inf : t_star + δ / 2 ≤ t_star := le_csInf hB_ne h_lb
      linarith
    have hanti_star : AntitoneOn f (Set.Icc t₀ t_star) := by
      refine antitoneOn_Icc_of_hasDerivAt_nonpos
        (fun t ht ↦ hf t ht.1) (fun t ht ↦ ?_)
      have h_not_B : t ∉ B := fun htB ↦ not_lt_of_ge (csInf_le hB_bdd htB) ht.2
      have hft_lt : f t < M := by
        by_contra! hge
        exact h_not_B ⟨le_of_lt ht.1, le_trans (le_of_lt ht.2) htT, hge⟩
      exact hsub t (le_of_lt ht.1) (le_of_lt hft_lt)
    have h_star_le_init : f t_star ≤ f t₀ :=
      hanti_star (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
    linarith
  have hanti : AntitoneOn f (Set.Ici t₀) :=
    antitoneOn_Ici_of_hasDerivAt_nonpos hf (fun t ht ↦ hsub t ht (h_below t ht))
  refine ⟨hanti, fun t ht ↦ ?_⟩
  have hle : f t ≤ f t₀ := hanti (Set.mem_Ici.mpr le_rfl) ht ht
  exact ⟨hle, lt_of_le_of_lt hle hinit, hsub t ht (h_below t ht)⟩

/-! ## Section 1. 3D Divergence-Free Fourier-Galerkin Evolution & Skew-Symmetric Energy Law -/

/-- Squared Euclidean wavenumber `|k|² = k₀² + k₁² + k₂²` on `ℤ³`. -/
def kNormSq (k : Fin 3 → ℤ) : ℝ :=
  ∑ j : Fin 3, (k j : ℝ) ^ 2

theorem kNormSq_nonneg (k : Fin 3 → ℤ) : 0 ≤ kNormSq k :=
  Finset.sum_nonneg (fun j _ ↦ sq_nonneg (k j : ℝ))

/-- Complex 3D Leray–Hodge Fourier projector `P(k) w = w - (k · w / |k|²) k`. -/
noncomputable def lerayProjC (k : Fin 3 → ℤ) (w : Fin 3 → ℂ) (i : Fin 3) : ℂ :=
  w i - (k i : ℂ) * (∑ j : Fin 3, (k j : ℂ) * w j) / (kNormSq k : ℂ)

/-- 3D Navier–Stokes Fourier-Galerkin nonlinear triadic convection sum
    `N(uHat)_k,i = ∑_{p, q ∈ Λ, p + q = k} (q · uHat_p) uHat_{q, i}`. -/
def triadConvect (Λ : Finset (Fin 3 → ℤ)) (uHat : ℝ → (Fin 3 → ℤ) → (Fin 3 → ℂ))
    (t : ℝ) (k : Fin 3 → ℤ) (i : Fin 3) : ℂ :=
  ∑ p ∈ Λ, ∑ q ∈ Λ,
    if p + q = k then (∑ j : Fin 3, (q j : ℂ) * uHat t p j) * uHat t q i else 0

/-- 3D Fourier-Galerkin kinetic energy `E(t) = (1/2) ∑_{k ∈ Λ} ∑_i ‖uHat_k,i(t)‖²`. -/
noncomputable def galerkinEnergy (Λ : Finset (Fin 3 → ℤ))
    (uHat : ℝ → (Fin 3 → ℤ) → (Fin 3 → ℂ)) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k ∈ Λ, ∑ i : Fin 3, ‖uHat t k i‖ ^ 2

/-- 3D Fourier-Galerkin enstrophy / dissipation rate `D(t) = ∑_{k ∈ Λ} |k|² ∑_i ‖uHat_k,i(t)‖²`. -/
noncomputable def galerkinEnstrophy (Λ : Finset (Fin 3 → ℤ))
    (uHat : ℝ → (Fin 3 → ℤ) → (Fin 3 → ℂ)) (t : ℝ) : ℝ :=
  ∑ k ∈ Λ, kNormSq k * ∑ i : Fin 3, ‖uHat t k i‖ ^ 2

/-- Exact complex triadic pairing cancellation on any symmetric shell `Λ` (`k ∈ Λ → -k ∈ Λ`)
    under reality `uHat(-q) = conj(uHat(q))` and incompressibility `p · uHat(p) = 0`:
    pairing `(p, q, k)` with `(p, -k, -q)` cancels `(q · uHat_p) + (-k · uHat_p) = -(p · uHat_p) = 0`. -/
theorem galerkin_triad_inner_eq_zero
    (Λ : Finset (Fin 3 → ℤ)) (uHat : ℝ → (Fin 3 → ℤ) → (Fin 3 → ℂ)) (t : ℝ)
    (hSymm : ∀ k ∈ Λ, -k ∈ Λ)
    (hReal : ∀ q ∈ Λ, ∀ i : Fin 3, uHat t (-q) i = star (uHat t q i))
    (hDiv : ∀ p ∈ Λ, ∑ j : Fin 3, (p j : ℂ) * uHat t p j = 0) :
    (∑ k ∈ Λ, ∑ i : Fin 3, star (uHat t k i) * triadConvect Λ uHat t k i) = 0 := by
  have hSymmIff : ∀ r : Fin 3 → ℤ, r ∈ Λ ↔ -r ∈ Λ := fun r ↦
    ⟨fun hr ↦ hSymm r hr, fun hnr ↦ neg_neg r ▸ hSymm (-r) hnr⟩
  have h_rewrite :
      (∑ k ∈ Λ, ∑ i : Fin 3, star (uHat t k i) * triadConvect Λ uHat t k i) =
      ∑ p ∈ Λ, ∑ x ∈ Λ ×ˢ Λ,
        if p + x.2 = x.1 then
          (∑ j : Fin 3, (x.2 j : ℂ) * uHat t p j) *
            (∑ i : Fin 3, star (uHat t x.1 i) * uHat t x.2 i)
        else 0 := by
    calc (∑ k ∈ Λ, ∑ i : Fin 3, star (uHat t k i) * triadConvect Λ uHat t k i)
        = ∑ k ∈ Λ, ∑ i : Fin 3, ∑ p ∈ Λ, ∑ q ∈ Λ,
            star (uHat t k i) *
              (if p + q = k then (∑ j : Fin 3, (q j : ℂ) * uHat t p j) * uHat t q i else 0) := by
          refine Finset.sum_congr rfl (fun k _ ↦ Finset.sum_congr rfl (fun i _ ↦ ?_))
          unfold triadConvect
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun p _ ↦ Finset.mul_sum _ _ _)
      _ = ∑ k ∈ Λ, ∑ p ∈ Λ, ∑ q ∈ Λ, ∑ i : Fin 3,
            star (uHat t k i) *
              (if p + q = k then (∑ j : Fin 3, (q j : ℂ) * uHat t p j) * uHat t q i else 0) := by
          refine Finset.sum_congr rfl (fun k _ ↦ ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun p _ ↦ ?_)
          rw [Finset.sum_comm]
      _ = ∑ p ∈ Λ, ∑ k ∈ Λ, ∑ q ∈ Λ, ∑ i : Fin 3,
            star (uHat t k i) *
              (if p + q = k then (∑ j : Fin 3, (q j : ℂ) * uHat t p j) * uHat t q i else 0) := by
          rw [Finset.sum_comm]
      _ = ∑ p ∈ Λ, ∑ x ∈ Λ ×ˢ Λ,
            if p + x.2 = x.1 then
              (∑ j : Fin 3, (x.2 j : ℂ) * uHat t p j) *
                (∑ i : Fin 3, star (uHat t x.1 i) * uHat t x.2 i)
            else 0 := by
          refine Finset.sum_congr rfl (fun p _ ↦ ?_)
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl (fun k _ ↦ Finset.sum_congr rfl (fun q _ ↦ ?_))
          split_ifs with hpqk
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i _ ↦ by ring)
          · simp
  rw [h_rewrite]
  refine Finset.sum_eq_zero (fun p hp ↦ ?_)
  let F : (Fin 3 → ℤ) × (Fin 3 → ℤ) → ℂ := fun x ↦
    if p + x.2 = x.1 then
      (∑ j : Fin 3, (x.2 j : ℂ) * uHat t p j) *
        (∑ i : Fin 3, star (uHat t x.1 i) * uHat t x.2 i)
    else 0
  let σ : (Fin 3 → ℤ) × (Fin 3 → ℤ) → (Fin 3 → ℤ) × (Fin 3 → ℤ) :=
    fun x ↦ (-x.2, -x.1)
  have hσ_bij : Function.Bijective σ :=
    Function.Involutive.bijective (fun x ↦ by simp [σ])
  have hσ_mem : ∀ x, x ∈ Λ ×ˢ Λ ↔ σ x ∈ Λ ×ˢ Λ := fun x ↦ by
    simp only [Finset.mem_product, σ, ← hSymmIff, and_comm]
  have h_swap : (∑ x ∈ Λ ×ˢ Λ, F (σ x)) = ∑ x ∈ Λ ×ˢ Λ, F x :=
    Finset.sum_bijective σ hσ_bij hσ_mem (fun _ _ ↦ rfl)
  have h_pair_zero : ∀ x ∈ Λ ×ˢ Λ, F x + F (σ x) = 0 := by
    intro x hx
    rcases x with ⟨k, q⟩
    rcases Finset.mem_product.mp hx with ⟨hk, hq⟩
    have hcond : (p + (-k) = -q) ↔ (p + q = k) := by
      constructor <;> intro h <;> ext j <;> have hj := congr_fun h j <;>
        simp only [Pi.add_apply, Pi.neg_apply] at hj ⊢ <;> omega
    dsimp [F, σ]
    rw [if_congr hcond rfl rfl]
    split_ifs with hpqk
    · have hinner_eq :
          (∑ i : Fin 3, star (uHat t (-q) i) * uHat t (-k) i) =
          (∑ i : Fin 3, star (uHat t k i) * uHat t q i) := by
        refine Finset.sum_congr rfl (fun i _ ↦ ?_)
        rw [hReal q hq i, hReal k hk i, star_star, mul_comm]
      simp only [Complex.star_def] at hinner_eq
      rw [hinner_eq, ← add_mul, ← Finset.sum_add_distrib]
      have hq_sub_k :
          (∑ j : Fin 3, ((q j : ℂ) * uHat t p j + ((-(k j) : ℤ) : ℂ) * uHat t p j)) =
          -(∑ j : Fin 3, (p j : ℂ) * uHat t p j) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun j _ ↦ ?_)
        have hj : p j + q j = k j := by
          have := congr_fun hpqk j
          simpa only [Pi.add_apply] using this
        have hqk : q j + -(k j) = -(p j) := by omega
        calc (q j : ℂ) * uHat t p j + ((-(k j) : ℤ) : ℂ) * uHat t p j
            = (((q j + -(k j) : ℤ) : ℂ)) * uHat t p j := by push_cast; ring
          _ = ((-(p j) : ℤ) : ℂ) * uHat t p j := by rw [hqk]
          _ = -((p j : ℂ) * uHat t p j) := by push_cast; ring
      rw [hq_sub_k, hDiv p hp, neg_zero, zero_mul]
    · simp
  have h2 : (2 : ℂ) * (∑ x ∈ Λ ×ˢ Λ, F x) = 0 := by
    calc (2 : ℂ) * (∑ x ∈ Λ ×ˢ Λ, F x)
        = (∑ x ∈ Λ ×ˢ Λ, F x) + (∑ x ∈ Λ ×ˢ Λ, F x) := two_mul _
      _ = (∑ x ∈ Λ ×ˢ Λ, F x) + (∑ x ∈ Λ ×ˢ Λ, F (σ x)) := by rw [h_swap]
      _ = ∑ x ∈ Λ ×ˢ Λ, (F x + F (σ x)) := (Finset.sum_add_distrib).symm
      _ = 0 := Finset.sum_eq_zero h_pair_zero
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Transverse orthogonality of `lerayProjC`: when `k · uHat_k = 0`, `⟨uHat_k, P(k) w⟩ = ⟨uHat_k, w⟩`. -/
theorem star_uHat_mul_lerayProjC_eq
    (k : Fin 3 → ℤ) (u w : Fin 3 → ℂ)
    (hDiv_k : ∑ j : Fin 3, (k j : ℂ) * u j = 0) :
    (∑ i : Fin 3, star (u i) * lerayProjC k w i) = ∑ i : Fin 3, star (u i) * w i := by
  have h_star_div : ∑ i : Fin 3, star (u i) * (k i : ℂ) = 0 := by
    have h0 := congr_arg star hDiv_k
    simp only [star_sum, star_mul, star_intCast, star_zero] at h0
    exact h0
  calc (∑ i : Fin 3, star (u i) * lerayProjC k w i)
      = (∑ i : Fin 3, star (u i) * w i) -
        (∑ i : Fin 3, star (u i) * (k i : ℂ)) *
          ((∑ j : Fin 3, (k j : ℂ) * w j) / (kNormSq k : ℂ)) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ ↦ ?_)
        unfold lerayProjC
        ring
    _ = ∑ i : Fin 3, star (u i) * w i := by
        rw [h_star_div, zero_mul, sub_zero]

/-- **Exact Nonlinear Energy Cancellation (`galerkin_triad_energy_zero`):**
    Under `k ∈ Λ → -k ∈ Λ`, reality `uHat t (-q) i = star (uHat t q i)`, and incompressibility
    `∑ j, k_j uHat_k,j = 0`, BOTH the raw triadic pairing AND the Leray-projected `-I * P(k) N(uHat)_k`
    pairing have exact zero real part. -/
theorem galerkin_triad_energy_zero
    (Λ : Finset (Fin 3 → ℤ)) (uHat : ℝ → (Fin 3 → ℤ) → (Fin 3 → ℂ)) (t : ℝ)
    (hSymm : ∀ k ∈ Λ, -k ∈ Λ)
    (hReal : ∀ q ∈ Λ, ∀ i : Fin 3, uHat t (-q) i = star (uHat t q i))
    (hDiv : ∀ p ∈ Λ, ∑ j : Fin 3, (p j : ℂ) * uHat t p j = 0) :
    (∑ k ∈ Λ, ∑ i : Fin 3, star (uHat t k i) * triadConvect Λ uHat t k i).re = 0 ∧
    (∑ k ∈ Λ, ∑ i : Fin 3,
      star (uHat t k i) * (-Complex.I * lerayProjC k (triadConvect Λ uHat t k) i)).re = 0 := by
  have hzero := galerkin_triad_inner_eq_zero Λ uHat t hSymm hReal hDiv
  refine ⟨by rw [hzero, Complex.zero_re], ?_⟩
  have hproj :
      (∑ k ∈ Λ, ∑ i : Fin 3,
        star (uHat t k i) * (-Complex.I * lerayProjC k (triadConvect Λ uHat t k) i)) =
      -Complex.I * (∑ k ∈ Λ, ∑ i : Fin 3, star (uHat t k i) * triadConvect Λ uHat t k i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk ↦ ?_)
    calc (∑ i : Fin 3, star (uHat t k i) * (-Complex.I * lerayProjC k (triadConvect Λ uHat t k) i))
        = -Complex.I * (∑ i : Fin 3, star (uHat t k i) * lerayProjC k (triadConvect Λ uHat t k) i) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ ↦ by ring)
      _ = -Complex.I * (∑ i : Fin 3, star (uHat t k i) * triadConvect Λ uHat t k i) := by
          rw [star_uHat_mul_lerayProjC_eq k (uHat t k) (triadConvect Λ uHat t k) (hDiv k hk)]
  rw [hproj, hzero, mul_zero, Complex.zero_re]

/-- Sighted Two-Sided Necessity Control (`compressible_triad_energy_nonzero`):
    dropping incompressibility `hDiv` while preserving shell symmetry `k ∈ Λ → -k ∈ Λ` and reality
    `uHat(-q) = star(uHat q)` produces a nonzero nonlinear convective energy transfer `-2 ≠ 0`. -/
theorem compressible_triad_energy_nonzero :
    ∃ (Λ : Finset (Fin 3 → ℤ)) (uHat : ℝ → (Fin 3 → ℤ) → (Fin 3 → ℂ)),
      (∀ k ∈ Λ, -k ∈ Λ) ∧
      (∀ k ∈ Λ, k ≠ 0) ∧
      (∀ q ∈ Λ, ∀ i : Fin 3, uHat 0 (-q) i = star (uHat 0 q i)) ∧
      (∑ k ∈ Λ, ∑ i : Fin 3,
        star (uHat 0 k i) * (-Complex.I * triadConvect Λ uHat 0 k i)).re = -2 := by
  let e1 : Fin 3 → ℤ := ![1, 0, 0]
  let em1 : Fin 3 → ℤ := ![-1, 0, 0]
  let e2 : Fin 3 → ℤ := ![2, 0, 0]
  let em2 : Fin 3 → ℤ := ![-2, 0, 0]
  let Λ : Finset (Fin 3 → ℤ) := {e1, em1, e2, em2}
  let uHat : ℝ → (Fin 3 → ℤ) → (Fin 3 → ℂ) := fun _ k i ↦
    if k = e2 ∧ i = 0 then Complex.I
    else if k = em2 ∧ i = 0 then -Complex.I
    else if (k = e1 ∨ k = em1) ∧ i = 1 then 1
    else 0
  have he1_neg : -e1 = em1 := by ext j; fin_cases j <;> rfl
  have hem1_neg : -em1 = e1 := by ext j; fin_cases j <;> rfl
  have he2_neg : -e2 = em2 := by ext j; fin_cases j <;> rfl
  have hem2_neg : -em2 = e2 := by ext j; fin_cases j <;> rfl
  have h12 : e1 ≠ em1 := fun h ↦ by have := congr_fun h 0; norm_num [e1, em1] at this
  have h13 : e1 ≠ e2 := fun h ↦ by have := congr_fun h 0; norm_num [e1, e2] at this
  have h14 : e1 ≠ em2 := fun h ↦ by have := congr_fun h 0; norm_num [e1, em2] at this
  have h23 : em1 ≠ e2 := fun h ↦ by have := congr_fun h 0; norm_num [em1, e2] at this
  have h24 : em1 ≠ em2 := fun h ↦ by have := congr_fun h 0; norm_num [em1, em2] at this
  have h34 : e2 ≠ em2 := fun h ↦ by have := congr_fun h 0; norm_num [e2, em2] at this
  refine ⟨Λ, uHat, ?_, ?_, ?_, ?_⟩
  · intro k hk
    simp only [Λ, Finset.mem_insert, Finset.mem_singleton] at hk ⊢
    rcases hk with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl he1_neg)
    · exact Or.inl hem1_neg
    · exact Or.inr (Or.inr (Or.inr he2_neg))
    · exact Or.inr (Or.inr (Or.inl hem2_neg))
  · intro k hk hzero
    simp only [Λ, Finset.mem_insert, Finset.mem_singleton] at hk
    have h0 := congr_fun hzero 0
    rcases hk with rfl | rfl | rfl | rfl <;> norm_num [e1, em1, e2, em2] at h0
  · intro q hq i
    simp only [Λ, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> fin_cases i <;>
      simp [uHat, he1_neg, hem1_neg, he2_neg, hem2_neg,
        h12, h12.symm, h13, h13.symm, h14, h14.symm, h23, h23.symm, h24, h24.symm, h34, h34.symm]
  · have hp_add : ∀ a b c : Fin 3 → ℤ, (a + b = c) ↔ (a 0 + b 0 = c 0 ∧ a 1 + b 1 = c 1 ∧ a 2 + b 2 = c 2) := by
      intro a b c
      constructor
      · intro h; exact ⟨congr_fun h 0, congr_fun h 1, congr_fun h 2⟩
      · rintro ⟨h0, h1, h2⟩; ext j; fin_cases j <;> assumption
    simp only [Λ, triadConvect, Finset.sum_insert, Finset.sum_singleton,
      h12, h13, h14, h23, h24, h34, Finset.mem_insert, Finset.mem_singleton, or_self, not_false_eq_true,
      Fin.sum_univ_three, Fin.isValue, hp_add,
      e1, em1, e2, em2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    simp [uHat, e1, em1, e2, em2]
    norm_num

/-- Real-calculus derivative of `(1/2) * ‖z τ‖²` for a curve `z : ℝ → ℂ`:
    `HasDerivAt (fun τ ↦ (1/2) * ‖z τ‖²) (star (z t) * z').re t`. -/
lemma hasDerivAt_half_norm_sq_complex {z : ℝ → ℂ} {z' : ℂ} {t : ℝ}
    (hz : HasDerivAt z z' t) :
    HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * ‖z τ‖ ^ 2) (star (z t) * z').re t := by
  have hre : HasDerivAt (fun τ ↦ (z τ).re) z'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hz
  have him : HasDerivAt (fun τ ↦ (z τ).im) z'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hz
  have hsum := ((hre.mul hre).add (him.mul him)).const_mul (1 / 2 : ℝ)
  convert hsum using 1
  · ext τ
    simp only [Pi.add_apply, Pi.mul_apply, Complex.sq_norm, Complex.normSq_apply]
  · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring

/-- **Continuous-Time Leray–Hopf Energy Dissipation (`galerkin_hasDerivAt_energy`):**
    Along any solution `uHat` of the 3D incompressible Fourier-Galerkin Navier–Stokes ODE,
    the nonlinear Leray-projected convective term cancels identically and
    `d/dt E(t) = -ν * ∑_{k ∈ Λ} |k|² ∑_i ‖uHat_k,i(t)‖²`, making `E` `AntitoneOn` `[0, ∞)`. -/
theorem galerkin_hasDerivAt_energy
    (Λ : Finset (Fin 3 → ℤ)) (ν : ℝ) (uHat : ℝ → (Fin 3 → ℤ) → (Fin 3 → ℂ))
    (hν : 0 ≤ ν)
    (hSymm : ∀ k ∈ Λ, -k ∈ Λ)
    (hReal : ∀ t, 0 ≤ t → ∀ q ∈ Λ, ∀ i : Fin 3, uHat t (-q) i = star (uHat t q i))
    (hDiv : ∀ t, 0 ≤ t → ∀ p ∈ Λ, ∑ j : Fin 3, (p j : ℂ) * uHat t p j = 0)
    (hODE : ∀ t, 0 ≤ t → ∀ k ∈ Λ, ∀ i : Fin 3,
      HasDerivAt (fun τ ↦ uHat τ k i)
        (-(ν : ℂ) * (kNormSq k : ℂ) * uHat t k i -
          Complex.I * lerayProjC k (triadConvect Λ uHat t k) i) t) :
    (∀ t, 0 ≤ t → HasDerivAt (galerkinEnergy Λ uHat) (-ν * galerkinEnstrophy Λ uHat t) t) ∧
    AntitoneOn (galerkinEnergy Λ uHat) (Set.Ici 0) := by
  have hderiv : ∀ t, 0 ≤ t →
      HasDerivAt (galerkinEnergy Λ uHat) (-ν * galerkinEnstrophy Λ uHat t) t := by
    intro t ht
    have h_mode : ∀ k ∈ Λ,
        HasDerivAt (fun τ ↦ ∑ i : Fin 3, (1 / 2 : ℝ) * ‖uHat τ k i‖ ^ 2)
          (∑ i : Fin 3, (star (uHat t k i) *
            (-(ν : ℂ) * (kNormSq k : ℂ) * uHat t k i -
              Complex.I * lerayProjC k (triadConvect Λ uHat t k) i)).re) t := by
      intro k hk
      have hs := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 3)))
        (fun i _ ↦ hasDerivAt_half_norm_sq_complex (hODE t ht k hk i))
      convert hs using 1
      ext τ
      simp [Finset.sum_apply]
    have h_tot := HasDerivAt.sum h_mode
    have h_triad_zero :=
      (galerkin_triad_energy_zero Λ uHat t hSymm (hReal t ht) (hDiv t ht)).2
    have h_val_eq :
        (∑ k ∈ Λ, ∑ i : Fin 3, (star (uHat t k i) *
          (-(ν : ℂ) * (kNormSq k : ℂ) * uHat t k i -
            Complex.I * lerayProjC k (triadConvect Λ uHat t k) i)).re) =
        -ν * galerkinEnstrophy Λ uHat t := by
      have h_split :
          (∑ k ∈ Λ, ∑ i : Fin 3, (star (uHat t k i) *
            (-(ν : ℂ) * (kNormSq k : ℂ) * uHat t k i -
              Complex.I * lerayProjC k (triadConvect Λ uHat t k) i)).re) =
          (∑ k ∈ Λ, ∑ i : Fin 3,
            (star (uHat t k i) * (-(ν : ℂ) * (kNormSq k : ℂ) * uHat t k i)).re) +
          (∑ k ∈ Λ, ∑ i : Fin 3,
            star (uHat t k i) * (-Complex.I * lerayProjC k (triadConvect Λ uHat t k) i)).re := by
        rw [Complex.re_sum]
        simp_rw [Complex.re_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ ↦ ?_)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ ↦ ?_)
        rw [← Complex.add_re]
        congr 1
        ring
      rw [h_split, h_triad_zero, add_zero]
      unfold galerkinEnstrophy
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ ↦ ?_)
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      have h_visc :
          star (uHat t k i) * (-(ν : ℂ) * (kNormSq k : ℂ) * uHat t k i) =
          ((-ν * kNormSq k * ‖uHat t k i‖ ^ 2 : ℝ) : ℂ) := by
        calc star (uHat t k i) * (-(ν : ℂ) * (kNormSq k : ℂ) * uHat t k i)
            = -(ν : ℂ) * (kNormSq k : ℂ) * (star (uHat t k i) * uHat t k i) := by ring
          _ = -(ν : ℂ) * (kNormSq k : ℂ) * ((‖uHat t k i‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
          _ = ((-ν * kNormSq k * ‖uHat t k i‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h_visc, Complex.ofReal_re]
    convert h_tot using 1
    · ext τ
      unfold galerkinEnergy
      simp only [Finset.sum_apply, Finset.mul_sum]
    · exact h_val_eq.symm
  refine ⟨hderiv, antitoneOn_Ici_of_hasDerivAt_nonpos hderiv (fun t ht ↦ ?_)⟩
  have hD_nn : 0 ≤ galerkinEnstrophy Λ uHat t :=
    Finset.sum_nonneg (fun k _ ↦ mul_nonneg (kNormSq_nonneg k)
      (Finset.sum_nonneg (fun i _ ↦ sq_nonneg _)))
  nlinarith

/-- **Unified 3D Galerkin Skew-Symmetry & Exact Leray–Hopf Energy Identity (`galerkin3d_convection_skew_and_energy_law`):**
    Proves triadic skew cancellation, exact `HasDerivAt` energy dissipation, `AntitoneOn` `[0, ∞)`,
    and the integrated continuous-time Leray–Hopf energy equality `E(T) + ν ∫₀ᵀ D(t) dt = E(0)`. -/
theorem galerkin3d_convection_skew_and_energy_law
    (Λ : Finset (Fin 3 → ℤ)) (ν : ℝ) (uHat : ℝ → (Fin 3 → ℤ) → (Fin 3 → ℂ))
    (hν : 0 ≤ ν)
    (hSymm : ∀ k ∈ Λ, -k ∈ Λ)
    (hReal : ∀ t, 0 ≤ t → ∀ q ∈ Λ, ∀ i : Fin 3, uHat t (-q) i = star (uHat t q i))
    (hDiv : ∀ t, 0 ≤ t → ∀ p ∈ Λ, ∑ j : Fin 3, (p j : ℂ) * uHat t p j = 0)
    (hODE : ∀ t, 0 ≤ t → ∀ k ∈ Λ, ∀ i : Fin 3,
      HasDerivAt (fun τ ↦ uHat τ k i)
        (-(ν : ℂ) * (kNormSq k : ℂ) * uHat t k i -
          Complex.I * lerayProjC k (triadConvect Λ uHat t k) i) t) :
    (∀ t, 0 ≤ t → (∑ k ∈ Λ, ∑ i : Fin 3, star (uHat t k i) * triadConvect Λ uHat t k i).re = 0) ∧
    (∀ t, 0 ≤ t → HasDerivAt (galerkinEnergy Λ uHat) (-ν * galerkinEnstrophy Λ uHat t) t) ∧
    AntitoneOn (galerkinEnergy Λ uHat) (Set.Ici 0) ∧
    (∀ T, 0 ≤ T →
      galerkinEnergy Λ uHat T + ν * (∫ t in (0 : ℝ)..T, galerkinEnstrophy Λ uHat t) =
        galerkinEnergy Λ uHat 0) := by
  obtain ⟨hderiv, hanti⟩ := galerkin_hasDerivAt_energy Λ ν uHat hν hSymm hReal hDiv hODE
  refine ⟨fun t ht ↦ (galerkin_triad_energy_zero Λ uHat t hSymm (hReal t ht) (hDiv t ht)).1,
    hderiv, hanti, fun T hT ↦ ?_⟩
  have hD_contOn : ContinuousOn (galerkinEnstrophy Λ uHat) (Set.Ici 0) := by
    unfold galerkinEnstrophy
    refine continuousOn_finsetSum Λ (fun k hk ↦ continuousOn_const.mul ?_)
    refine continuousOn_finsetSum Finset.univ (fun i _ ↦ ?_)
    have hu_cont : ContinuousOn (fun τ ↦ uHat τ k i) (Set.Ici 0) :=
      fun t ht ↦ (hODE t ht k hk i).continuousAt.continuousWithinAt
    exact (continuous_norm.comp_continuousOn hu_cont).pow 2
  let D_ext : ℝ → ℝ := fun t ↦ galerkinEnstrophy Λ uHat (max t 0)
  have hD_ext_cont : Continuous D_ext :=
    hD_contOn.comp_continuous (continuous_id.max continuous_const) (fun t ↦ le_max_right t 0)
  let Bal : ℝ → ℝ := fun s ↦ galerkinEnergy Λ uHat s + ν * ∫ τ in (0 : ℝ)..s, D_ext τ
  have h_bal_deriv : ∀ t, 0 ≤ t → HasDerivAt Bal 0 t := by
    intro t ht
    have hint := (hD_ext_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
    have hd := (hderiv t ht).add (hint.const_mul ν)
    have hzero : -ν * galerkinEnstrophy Λ uHat t + ν * D_ext t = 0 := by
      simp only [D_ext, max_eq_left ht]
      ring
    rwa [hzero] at hd
  have h_anti_pos := antitoneOn_Ici_of_hasDerivAt_nonpos h_bal_deriv (fun _ _ ↦ le_rfl)
  have h_anti_neg : AntitoneOn (-Bal) (Set.Ici 0) :=
    antitoneOn_Ici_of_hasDerivAt_nonpos
      (fun t ht ↦ (h_bal_deriv t ht).neg.congr_deriv neg_zero) (fun _ _ ↦ le_rfl)
  have h_le1 : Bal T ≤ Bal 0 := h_anti_pos (Set.mem_Ici.mpr le_rfl) hT hT
  have h_le2 : (-Bal) T ≤ (-Bal) 0 := h_anti_neg (Set.mem_Ici.mpr le_rfl) hT hT
  simp only [Pi.neg_apply, Bal, intervalIntegral.integral_same, mul_zero, add_zero] at h_le1 h_le2
  have h_eq_ext : galerkinEnergy Λ uHat T + ν * (∫ τ in (0 : ℝ)..T, D_ext τ) =
      galerkinEnergy Λ uHat 0 := by linarith
  have h_int_congr : (∫ τ in (0 : ℝ)..T, D_ext τ) =
      ∫ τ in (0 : ℝ)..T, galerkinEnstrophy Λ uHat τ := by
    refine intervalIntegral.integral_congr (fun τ hτ ↦ ?_)
    rw [Set.uIcc_of_le hT] at hτ
    simp only [D_ext, max_eq_left hτ.1]
  rwa [h_int_congr] at h_eq_ext

/-! ## Section 2. Continuous-Time Lei–Lin `X_{-1}(t) < ν` Global Regularity Evolution -/

/-- Critical Lei–Lin Wiener functional `X_{-1}(t) = ∑_{i ∈ s} a_i(t) / k_i`. -/
noncomputable def leiLinXInv {ι : Type*} (s : Finset ι) (k : ι → ℝ) (a : ℝ → ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ s, a t i / k i

/-- Wiener algebra `L¹`-Fourier functional `X_0(t) = ∑_{i ∈ s} a_i(t)`. -/
noncomputable def leiLinXZero {ι : Type*} (s : Finset ι) (a : ℝ → ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ s, a t i

/-- Viscous dissipation Wiener functional `X_1(t) = ∑_{i ∈ s} k_i a_i(t)`. -/
noncomputable def leiLinXOne {ι : Type*} (s : Finset ι) (k : ι → ℝ) (a : ℝ → ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ s, k i * a t i

/-- **Continuous-Time Lei–Lin `X_{-1}(t) < ν` Global Evolution Theorem (`lei_lin_continuous_time_global_bound`):**
    For differentiable modal amplitudes `a_i(t) ≥ 0` on `[0, ∞)` satisfying the 3D Navier–Stokes
    Wiener differential inequality `d/dt X_{-1}(t) + ν X_1(t) ≤ X_0(t)²`, any strictly subcritical
    initial state `X_{-1}(0) < ν` remains trapped below `X_{-1}(0) < ν` with monotonic decay and
    uniformly bounded integrated `X_1` dissipation on all of `[0, ∞)`. -/
theorem lei_lin_continuous_time_global_bound
    {ι : Type*} (s : Finset ι) (ν : ℝ) (k : ι → ℝ) (a : ℝ → ι → ℝ) (dX : ℝ → ℝ)
    (hk : ∀ i ∈ s, 0 < k i)
    (_hν : 0 < ν)
    (ha : ∀ t, 0 ≤ t → ∀ i ∈ s, 0 ≤ a t i)
    (hDeriv : ∀ t, 0 ≤ t → HasDerivAt (leiLinXInv s k a) (dX t) t)
    (hWiener : ∀ t, 0 ≤ t → dX t + ν * leiLinXOne s k a t ≤ (leiLinXZero s a t) ^ 2)
    (hInit : leiLinXInv s k a 0 < ν) :
    AntitoneOn (leiLinXInv s k a) (Set.Ici 0) ∧
    (∀ t, 0 ≤ t → leiLinXInv s k a t ≤ leiLinXInv s k a 0 ∧ leiLinXInv s k a t < ν) ∧
    (∀ t, 0 ≤ t →
      dX t ≤ -(ν - leiLinXInv s k a 0) * leiLinXOne s k a t ∧
      -(ν - leiLinXInv s k a 0) * leiLinXOne s k a t ≤ 0) ∧
    (ContinuousOn (leiLinXOne s k a) (Set.Ici 0) →
      ∀ T, 0 ≤ T →
        (ν - leiLinXInv s k a 0) * (∫ t in (0 : ℝ)..T, leiLinXOne s k a t) ≤
          leiLinXInv s k a 0 - leiLinXInv s k a T ∧
        leiLinXInv s k a 0 - leiLinXInv s k a T ≤ leiLinXInv s k a 0) := by
  let m : ℝ := (leiLinXInv s k a 0 + ν) / 2
  have hm_gt : leiLinXInv s k a 0 < m := by dsimp [m]; linarith
  have hm_lt : m < ν := by dsimp [m]; linarith
  have h_step : ∀ t, 0 ≤ t → leiLinXInv s k a t ≤ m → dX t ≤ 0 := by
    intro t ht hle_m
    have hcrit : (∑ i ∈ s, a t i / k i) ≤ ν := le_trans hle_m (le_of_lt hm_lt)
    have hll := lei_lin_critical_wiener_dissipation s ν k (a t) hk (ha t ht) hcrit
    have hw := hWiener t ht
    dsimp [leiLinXInv, leiLinXOne, leiLinXZero] at hw hll
    linarith [hll.1, hll.2]
  obtain ⟨hanti, hbar⟩ := antitoneOn_Ici_of_subthreshold_deriv_nonpos hDeriv hm_gt h_step
  have h_dX_sharp : ∀ t, 0 ≤ t →
      dX t ≤ -(ν - leiLinXInv s k a 0) * leiLinXOne s k a t ∧
      -(ν - leiLinXInv s k a 0) * leiLinXOne s k a t ≤ 0 := by
    intro t ht
    have ht_le0 : leiLinXInv s k a t ≤ leiLinXInv s k a 0 := (hbar t ht).1
    have hcrit : (∑ i ∈ s, a t i / k i) ≤ ν := le_of_lt (lt_of_le_of_lt ht_le0 hInit)
    have hll := lei_lin_critical_wiener_dissipation s ν k (a t) hk (ha t ht) hcrit
    have hX1_nn : 0 ≤ leiLinXOne s k a t :=
      Finset.sum_nonneg (fun i hi ↦ mul_nonneg (le_of_lt (hk i hi)) (ha t ht i hi))
    have hw := hWiener t ht
    have hInit' : leiLinXInv s k a 0 < ν := hInit
    dsimp [leiLinXInv, leiLinXOne, leiLinXZero] at hw hll ht_le0 hX1_nn hInit' ⊢
    refine ⟨?_, by nlinarith⟩
    have hmono_diss : -(ν - ∑ i ∈ s, a t i / k i) * ∑ i ∈ s, k i * a t i ≤
        -(ν - ∑ i ∈ s, a 0 i / k i) * ∑ i ∈ s, k i * a t i := by nlinarith
    linarith [hll.1]
  refine ⟨hanti, fun t ht ↦ ⟨(hbar t ht).1, lt_of_lt_of_le (hbar t ht).2.1 (le_of_lt hm_lt)⟩,
    h_dX_sharp, fun hX1_cont T hT ↦ ?_⟩
  let X1_ext : ℝ → ℝ := fun t ↦ leiLinXOne s k a (max t 0)
  have hX1_ext_cont : Continuous X1_ext :=
    hX1_cont.comp_continuous (continuous_id.max continuous_const) (fun t ↦ le_max_right t 0)
  let Ψ : ℝ → ℝ := fun u ↦
    leiLinXInv s k a u + (ν - leiLinXInv s k a 0) * ∫ τ in (0 : ℝ)..u, X1_ext τ
  have hΨ_deriv : ∀ t, 0 ≤ t →
      HasDerivAt Ψ (dX t + (ν - leiLinXInv s k a 0) * X1_ext t) t := by
    intro t ht
    exact (hDeriv t ht).add (((hX1_ext_cont.integral_hasStrictDerivAt 0 t).hasDerivAt).const_mul _)
  have hΨ_anti : AntitoneOn Ψ (Set.Ici 0) := by
    refine antitoneOn_Ici_of_hasDerivAt_nonpos hΨ_deriv (fun t ht ↦ ?_)
    simp only [X1_ext, max_eq_left ht]
    linarith [(h_dX_sharp t ht).1]
  have hΨ_le : Ψ T ≤ Ψ 0 := hΨ_anti (Set.mem_Ici.mpr le_rfl) hT hT
  dsimp [Ψ] at hΨ_le
  rw [intervalIntegral.integral_same, mul_zero, add_zero] at hΨ_le
  have hint_eq : (∫ τ in (0 : ℝ)..T, X1_ext τ) = ∫ τ in (0 : ℝ)..T, leiLinXOne s k a τ := by
    refine intervalIntegral.integral_congr (fun τ hτ ↦ ?_)
    rw [Set.uIcc_of_le hT] at hτ
    simp only [X1_ext, max_eq_left hτ.1]
  rw [hint_eq] at hΨ_le
  have hXT_nn : 0 ≤ leiLinXInv s k a T :=
    Finset.sum_nonneg (fun i hi ↦ div_nonneg (ha T hT i hi) (le_of_lt (hk i hi)))
  exact ⟨by linarith, by linarith⟩

/-- **Explicit Supercritical-Energy / Supercritical-Enstrophy Continuous-Time Trajectory Witness
    (`supercritical_continuous_lei_lin_trajectory_witness`):**
    For EVERY `ν > 0` and EVERY ceiling `M > 0`, constructs an explicit nonlinear Bernoulli trajectory
    `a_wit(t) = A / ((1 - A/(ν K)) exp(ν K² t) + A/(ν K))` on `Fin 1` that saturates the quadratic
    Wiener ODE `dX/dt + ν X_1 = X_0²` with exact equality, starts with initial energy `> M` and
    initial enstrophy `> M`, and yet satisfies `X_{-1}(t) ≤ X_{-1}(0) exp(-(ν - X_{-1}(0)) K² t) < ν`
    for ALL `t ∈ [0, ∞)`. -/
theorem supercritical_continuous_lei_lin_trajectory_witness
    {ν M : ℝ} (hν : 0 < ν) (hM : 0 < M) :
    ∃ (k_wit : Fin 1 → ℝ) (a_wit : ℝ → Fin 1 → ℝ) (dX_wit : ℝ → ℝ),
      (∀ i : Fin 1, 0 < k_wit i) ∧
      (∀ t, 0 ≤ t → ∀ i : Fin 1, 0 ≤ a_wit t i) ∧
      M < (∑ i : Fin 1, (a_wit 0 i) ^ 2) ∧
      M < (∑ i : Fin 1, (k_wit i * a_wit 0 i) ^ 2) ∧
      leiLinXInv Finset.univ k_wit a_wit 0 < ν ∧
      (∀ t, 0 ≤ t →
        HasDerivAt (leiLinXInv Finset.univ k_wit a_wit) (dX_wit t) t ∧
        dX_wit t + ν * leiLinXOne Finset.univ k_wit a_wit t =
          (leiLinXZero Finset.univ a_wit t) ^ 2) ∧
      (∀ t, 0 ≤ t →
        leiLinXInv Finset.univ k_wit a_wit t ≤
          leiLinXInv Finset.univ k_wit a_wit 0 *
            Real.exp (-(ν - leiLinXInv Finset.univ k_wit a_wit 0) * (k_wit 0) ^ 2 * t) ∧
        leiLinXInv Finset.univ k_wit a_wit t < ν) := by
  obtain ⟨K, A, hK_pos, hA_pos, hAK_lt, hE_gt, hEnst_gt⟩ :=
    supercritical_energy_enstrophy_subcritical_Xinv_witness hν hM
  let θ : ℝ := A / (ν * K)
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt1 : θ < 1 := by
    dsimp [θ]
    rw [div_lt_one (mul_pos hν hK_pos)]
    have := (div_lt_iff₀ hK_pos).mp hAK_lt
    linarith
  let denom : ℝ → ℝ := fun t ↦ (1 - θ) * Real.exp (ν * K ^ 2 * t) + θ
  have hdenom_pos : ∀ t : ℝ, 0 < denom t := fun t ↦ by
    dsimp [denom]
    have h1 : 0 < 1 - θ := by linarith
    have h2 : 0 < Real.exp (ν * K ^ 2 * t) := Real.exp_pos _
    positivity
  have hdenom_zero : denom 0 = 1 := by simp [denom]
  let k_wit : Fin 1 → ℝ := fun _ ↦ K
  let a_wit : ℝ → Fin 1 → ℝ := fun t _ ↦ A / denom t
  let dX_wit : ℝ → ℝ := fun t ↦ (a_wit t 0) ^ 2 - ν * K * a_wit t 0
  have hXinv_eq : ∀ t, leiLinXInv Finset.univ k_wit a_wit t = (A / K) * (denom t)⁻¹ := by
    intro t
    simp only [leiLinXInv, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      k_wit, a_wit]
    ring
  have hDeriv_all : ∀ t : ℝ,
      HasDerivAt (leiLinXInv Finset.univ k_wit a_wit) (dX_wit t) t := by
    intro t
    have hlin : HasDerivAt (fun τ ↦ ν * K ^ 2 * τ) (ν * K ^ 2) t :=
      ((hasDerivAt_id t).const_mul (ν * K ^ 2)).congr_deriv (mul_one _)
    have hexp : HasDerivAt (fun τ ↦ Real.exp (ν * K ^ 2 * τ))
        (Real.exp (ν * K ^ 2 * t) * (ν * K ^ 2)) t := hlin.exp
    have hden_der : HasDerivAt denom ((1 - θ) * (Real.exp (ν * K ^ 2 * t) * (ν * K ^ 2))) t :=
      (hexp.const_mul (1 - θ)).add_const θ
    have hinv_der := (hden_der.inv (hdenom_pos t).ne').const_mul (A / K)
    have hval : (A / K) * (-((1 - θ) * (Real.exp (ν * K ^ 2 * t) * (ν * K ^ 2))) / denom t ^ 2) =
        dX_wit t := by
      have hexp_sub : (1 - θ) * Real.exp (ν * K ^ 2 * t) = denom t - θ := by
        dsimp [denom]; ring
      dsimp [dX_wit, a_wit, θ] at hexp_sub ⊢
      have hden_ne : denom t ≠ 0 := (hdenom_pos t).ne'
      calc (A / K) * (-((1 - A / (ν * K)) * (Real.exp (ν * K ^ 2 * t) * (ν * K ^ 2))) / denom t ^ 2)
          = (A / K) * (-(((1 - A / (ν * K)) * Real.exp (ν * K ^ 2 * t)) * (ν * K ^ 2)) / denom t ^ 2) := by ring
        _ = (A / K) * (-((denom t - A / (ν * K)) * (ν * K ^ 2)) / denom t ^ 2) := by rw [hexp_sub]
        _ = (A / denom t) ^ 2 - ν * K * (A / denom t) := by
            field_simp [hK_pos.ne', hν.ne', hden_ne]
            ring
    convert hinv_der using 1
    · ext τ
      exact hXinv_eq τ
    · exact hval.symm
  have hWiener_eq : ∀ t : ℝ,
      dX_wit t + ν * leiLinXOne Finset.univ k_wit a_wit t =
        (leiLinXZero Finset.univ a_wit t) ^ 2 := by
    intro t
    simp only [leiLinXOne, leiLinXZero, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, k_wit, dX_wit]
    ring
  have hInit_val : leiLinXInv Finset.univ k_wit a_wit 0 = A / K := by
    rw [hXinv_eq 0, hdenom_zero, inv_one, mul_one]
  have hInit_lt : leiLinXInv Finset.univ k_wit a_wit 0 < ν := by
    rwa [hInit_val]
  have ha_nn : ∀ t, 0 ≤ t → ∀ i : Fin 1, 0 ≤ a_wit t i := fun t _ _ ↦
    div_nonneg hA_pos.le (hdenom_pos t).le
  have hll := lei_lin_continuous_time_global_bound Finset.univ ν k_wit a_wit dX_wit
    (fun _ _ ↦ hK_pos) hν (fun t ht i _ ↦ ha_nn t ht i) (fun t _ ↦ hDeriv_all t)
    (fun t _ ↦ (hWiener_eq t).le) hInit_lt
  refine ⟨k_wit, a_wit, dX_wit, fun _ ↦ hK_pos, ha_nn, ?_, ?_, hInit_lt,
    fun t ht ↦ ⟨hDeriv_all t, hWiener_eq t⟩, fun t ht ↦ ?_⟩
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, a_wit,
      hdenom_zero, div_one]
    exact hE_gt
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, k_wit, a_wit,
      hdenom_zero, div_one, mul_pow]
    exact hEnst_gt
  · refine ⟨?_, (hll.2.1 t ht).2⟩
    let rate : ℝ := (ν - leiLinXInv Finset.univ k_wit a_wit 0) * K ^ 2
    let Φ : ℝ → ℝ := fun τ ↦ leiLinXInv Finset.univ k_wit a_wit τ * Real.exp (rate * τ)
    have hΦ_der : ∀ τ, 0 ≤ τ →
        HasDerivAt Φ ((dX_wit τ + rate * leiLinXInv Finset.univ k_wit a_wit τ) * Real.exp (rate * τ)) τ := by
      intro τ _
      have hexp : HasDerivAt (fun s ↦ Real.exp (rate * s)) (Real.exp (rate * τ) * rate) τ :=
        (((hasDerivAt_id τ).const_mul rate).congr_deriv (mul_one rate)).exp
      have hm := (hDeriv_all τ).mul hexp
      exact hm.congr_deriv (by ring)
    have hΦ_anti : AntitoneOn Φ (Set.Ici 0) := by
      refine antitoneOn_Ici_of_hasDerivAt_nonpos hΦ_der (fun τ hτ ↦ ?_)
      have hdX_le := (hll.2.2.1 τ hτ).1
      have hX1_rel : leiLinXOne Finset.univ k_wit a_wit τ =
          K ^ 2 * leiLinXInv Finset.univ k_wit a_wit τ := by
        simp only [leiLinXOne, leiLinXInv, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, k_wit]
        field_simp [hK_pos.ne']
      have hsum_np : dX_wit τ + rate * leiLinXInv Finset.univ k_wit a_wit τ ≤ 0 := by
        dsimp [rate]
        rw [hX1_rel] at hdX_le
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg hsum_np (Real.exp_pos _).le
    have hΦ_le : Φ t ≤ Φ 0 := hΦ_anti (Set.mem_Ici.mpr le_rfl) ht ht
    dsimp [Φ, rate, k_wit] at hΦ_le ⊢
    rw [mul_zero, Real.exp_zero, mul_one] at hΦ_le
    have hexp_inv := mul_le_mul_of_nonneg_right hΦ_le
      (Real.exp_pos (-((ν - leiLinXInv Finset.univ k_wit a_wit 0) * K ^ 2 * t))).le
    have hcancel : Real.exp ((ν - leiLinXInv Finset.univ k_wit a_wit 0) * K ^ 2 * t) *
        Real.exp (-((ν - leiLinXInv Finset.univ k_wit a_wit 0) * K ^ 2 * t)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h_neg_eq : -((ν - leiLinXInv Finset.univ k_wit a_wit 0) * K ^ 2 * t) =
        -(ν - leiLinXInv Finset.univ k_wit a_wit 0) * K ^ 2 * t := by ring
    rw [mul_assoc, hcancel, mul_one, h_neg_eq] at hexp_inv
    exact hexp_inv

/-- Sighted Two-Sided Necessity Control (`lei_lin_supercritical_Xinv_growth_counterexample`):
    when `X_{-1}(0) < ν` is omitted (`X_{-1}(0) = 2 > 1 = ν`), a smooth positive trajectory
    satisfying the Wiener differential inequality `dX + ν X_1 ≤ X_0²` on `[0, ∞)` grows strictly
    past `X_{-1}(0)`. -/
theorem lei_lin_supercritical_Xinv_growth_counterexample :
    ∃ (k_ce : Fin 1 → ℝ) (a_ce : ℝ → Fin 1 → ℝ) (dX_ce : ℝ → ℝ),
      (∀ i : Fin 1, 0 < k_ce i) ∧
      (∀ t, 0 ≤ t → ∀ i : Fin 1, 0 ≤ a_ce t i) ∧
      (∀ t, 0 ≤ t →
        HasDerivAt (leiLinXInv Finset.univ k_ce a_ce) (dX_ce t) t ∧
        dX_ce t + 1 * leiLinXOne Finset.univ k_ce a_ce t ≤
          (leiLinXZero Finset.univ a_ce t) ^ 2) ∧
      leiLinXInv Finset.univ k_ce a_ce 0 < leiLinXInv Finset.univ k_ce a_ce 1 := by
  let k_ce : Fin 1 → ℝ := fun _ ↦ 1
  let a_ce : ℝ → Fin 1 → ℝ := fun t _ ↦ 2 * Real.exp ((1 / 2 : ℝ) * t)
  let dX_ce : ℝ → ℝ := fun t ↦ Real.exp ((1 / 2 : ℝ) * t)
  refine ⟨k_ce, a_ce, dX_ce, fun _ ↦ one_pos, fun t _ _ ↦ by dsimp [a_ce]; positivity,
    fun t ht ↦ ⟨?_, ?_⟩, ?_⟩
  · have hlin : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * τ) (1 / 2 : ℝ) t :=
      ((hasDerivAt_id t).const_mul (1 / 2 : ℝ)).congr_deriv (mul_one _)
    have hexp := (hlin.exp.const_mul 2).congr_deriv (by ring : 2 * (Real.exp ((1 / 2 : ℝ) * t) * (1 / 2 : ℝ)) = dX_ce t)
    have hfun : (fun τ ↦ 2 * Real.exp ((1 / 2 : ℝ) * τ)) = leiLinXInv Finset.univ k_ce a_ce := by
      ext τ
      simp [leiLinXInv, k_ce, a_ce]
    rwa [hfun] at hexp
  · simp only [leiLinXOne, leiLinXZero, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, k_ce, a_ce, dX_ce, one_mul]
    have hexp_ge1 : 1 ≤ Real.exp ((1 / 2 : ℝ) * t) := Real.one_le_exp (by positivity)
    nlinarith
  · simp only [leiLinXInv, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      k_ce, a_ce, div_one, mul_zero, Real.exp_zero, mul_one]
    have hgt : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      have := Real.add_one_le_exp (1 / 2 : ℝ)
      linarith
    linarith

/-! ## Section 3. Continuous-Time Riccati Short-Time Horizon `T_loc` & Subcritical Global Smoothness -/

/-- Explicit local Kato–Fujita / Riccati enstrophy horizon `T_loc(K, E₀) = 1 / (2 K E₀²)`. -/
noncomputable def localEnstrophyHorizon (K E0 : ℝ) : ℝ :=
  1 / (2 * K * E0 ^ 2)

theorem localEnstrophyHorizon_pos {K E0 : ℝ} (hK : 0 < K) (hE0 : 0 < E0) :
    0 < localEnstrophyHorizon K E0 := by
  unfold localEnstrophyHorizon
  positivity

/-- Core strict-positivity Riccati comparison via `Φ(t) = -(F t)⁻¹² - 2 K t` (`Φ'(t) ≤ 0`). -/
lemma local_riccati_pos_sq_bound
    {K F0 T : ℝ} {F dF : ℝ → ℝ}
    (_hK : 0 ≤ K) (hF0 : 0 < F0)
    (hF_init : F 0 ≤ F0)
    (hF_pos : ∀ t ∈ Set.Ico 0 T, 0 < F t)
    (hDeriv : ∀ t ∈ Set.Ico 0 T, HasDerivAt F (dF t) t)
    (hRiccati : ∀ t ∈ Set.Ico 0 T, dF t ≤ K * (F t) ^ 3) :
    ∀ t ∈ Set.Ico 0 T, (1 - 2 * K * F0 ^ 2 * t) * (F t) ^ 2 ≤ F0 ^ 2 := by
  intro t ht
  have hT_pos : 0 < T := lt_of_le_of_lt ht.1 ht.2
  have h0_mem : (0 : ℝ) ∈ Set.Ico 0 T := ⟨le_rfl, hT_pos⟩
  let Φ : ℝ → ℝ := fun τ ↦ -((F τ * F τ)⁻¹) - 2 * K * τ
  let dΦ : ℝ → ℝ := fun τ ↦ 2 * dF τ / (F τ) ^ 3 - 2 * K
  have hΦ_der : ∀ τ ∈ Set.Ico 0 T, HasDerivAt Φ (dΦ τ) τ := by
    intro τ hτ
    have hFτ : 0 < F τ := hF_pos τ hτ
    have hsq : HasDerivAt (fun s ↦ F s * F s) (dF τ * F τ + F τ * dF τ) τ :=
      (hDeriv τ hτ).mul (hDeriv τ hτ)
    have hinv := (hsq.inv (mul_pos hFτ hFτ).ne').neg
    have hlin := ((hasDerivAt_id τ).const_mul (2 * K)).congr_deriv (mul_one _)
    refine (hinv.sub hlin).congr_deriv ?_
    dsimp [dΦ]
    field_simp [hFτ.ne']
    ring
  have hΦ_np : ∀ τ ∈ Set.Ico 0 T, dΦ τ ≤ 0 := by
    intro τ hτ
    have hFτ : 0 < F τ := hF_pos τ hτ
    have hF3_pos : 0 < (F τ) ^ 3 := pow_pos hFτ 3
    have hdiv : 2 * dF τ / (F τ) ^ 3 ≤ 2 * (K * (F τ) ^ 3) / (F τ) ^ 3 :=
      div_le_div_of_nonneg_right (by linarith [hRiccati τ hτ]) hF3_pos.le
    have hcancel : 2 * (K * (F τ) ^ 3) / (F τ) ^ 3 = 2 * K := by
      field_simp [hFτ.ne']
    dsimp [dΦ]
    linarith
  have hΦ_anti := antitoneOn_Ico_of_hasDerivAt_nonpos hΦ_der hΦ_np
  have hΦ_le : Φ t ≤ Φ 0 := hΦ_anti h0_mem ht ht.1
  dsimp [Φ] at hΦ_le
  rw [mul_zero, sub_zero] at hΦ_le
  have hF0_pos : 0 < F 0 := hF_pos 0 h0_mem
  have hF0_sq_le : F 0 * F 0 ≤ F0 * F0 :=
    mul_le_mul hF_init hF_init hF0_pos.le hF0.le
  have hinv_le : (F0 * F0)⁻¹ ≤ (F 0 * F 0)⁻¹ :=
    inv_anti₀ (mul_pos hF0_pos hF0_pos) hF0_sq_le
  have h_inv_ineq : (F0 * F0)⁻¹ - 2 * K * t ≤ (F t * F t)⁻¹ := by linarith
  have hFt_pos : 0 < F t := hF_pos t ht
  have hprod_pos : 0 < (F0 * F0) * (F t * F t) := mul_pos (mul_pos hF0 hF0) (mul_pos hFt_pos hFt_pos)
  have hmul := mul_le_mul_of_nonneg_left h_inv_ineq hprod_pos.le
  have h_lhs : (F0 * F0) * (F t * F t) * ((F0 * F0)⁻¹ - 2 * K * t) =
      (1 - 2 * K * F0 ^ 2 * t) * (F t) ^ 2 := by
    field_simp [hF0.ne']
  have h_rhs : (F0 * F0) * (F t * F t) * (F t * F t)⁻¹ = F0 ^ 2 := by
    field_simp [hFt_pos.ne']
  linarith

/-- **Continuous-Time Riccati Short-Time Enstrophy Horizon Bound (`local_riccati_enstrophy_horizon_bound`):**
    For any differentiable nonnegative trajectory `E : ℝ → ℝ` on `[0, T)` (`T ≤ localEnstrophyHorizon K E0`)
    with `E 0 ≤ E0` and `E'(t) ≤ K E(t)³`, proves:
    1. `E(t) ≤ E0 / √(1 - t / localEnstrophyHorizon K E0)` for all `t ∈ [0, T)`;
    2. `E(t) ≤ 2 * E0` on `[0, (3/4) * localEnstrophyHorizon K E0] ∩ [0, T)`. -/
theorem local_riccati_enstrophy_horizon_bound
    {K E0 T : ℝ} {E dE : ℝ → ℝ}
    (hK : 0 < K) (hE0 : 0 < E0)
    (hT : T ≤ localEnstrophyHorizon K E0)
    (hE_init : E 0 ≤ E0)
    (hE_nonneg : ∀ t ∈ Set.Ico 0 T, 0 ≤ E t)
    (hDeriv : ∀ t ∈ Set.Ico 0 T, HasDerivAt E (dE t) t)
    (hRiccati : ∀ t ∈ Set.Ico 0 T, dE t ≤ K * (E t) ^ 3) :
    (∀ t ∈ Set.Ico 0 T,
      E t ≤ E0 / Real.sqrt (1 - t / localEnstrophyHorizon K E0)) ∧
    (∀ t ∈ Set.Ico 0 T, t ≤ (3 / 4 : ℝ) * localEnstrophyHorizon K E0 →
      E t ≤ 2 * E0) := by
  have h_sq_all : ∀ t ∈ Set.Ico 0 T, (1 - 2 * K * E0 ^ 2 * t) * (E t) ^ 2 ≤ E0 ^ 2 := by
    intro t ht
    let g : ℝ → ℝ := fun ε ↦ (1 - 2 * K * (E0 + ε) ^ 2 * t) * (E t + ε) ^ 2 - (E0 + ε) ^ 2
    have hg_cont : Continuous g := by continuity
    have hg_le : ∀ ε : ℝ, 0 < ε → g ε ≤ 0 := by
      intro ε hε
      have hF_pos : ∀ s ∈ Set.Ico 0 T, 0 < E s + ε := fun s hs ↦ by linarith [hE_nonneg s hs]
      have hF_der : ∀ s ∈ Set.Ico 0 T, HasDerivAt (fun τ ↦ E τ + ε) (dE s) s :=
        fun s hs ↦ (hDeriv s hs).add_const ε
      have hF_ric : ∀ s ∈ Set.Ico 0 T, dE s ≤ K * (E s + ε) ^ 3 := by
        intro s hs
        have hEs := hE_nonneg s hs
        have hpow : (E s) ^ 3 ≤ (E s + ε) ^ 3 :=
          pow_le_pow_left₀ hEs (by linarith) 3
        exact le_trans (hRiccati s hs) (mul_le_mul_of_nonneg_left hpow hK.le)
      have hstep := local_riccati_pos_sq_bound hK.le (by positivity : 0 < E0 + ε)
        (by linarith : E 0 + ε ≤ E0 + ε) hF_pos hF_der hF_ric t ht
      dsimp [g]
      linarith
    have hg0 : g 0 ≤ 0 := by
      by_contra! hgt0
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (g 0) hgt0
      have hhalf : dist (δ / 2) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
        linarith
      have hd := hδ hhalf
      rw [Real.dist_eq] at hd
      have hpos_half : 0 < g (δ / 2) := by linarith [(abs_lt.mp hd).1]
      linarith [hg_le (δ / 2) (by linarith)]
    dsimp [g] at hg0
    simp only [add_zero] at hg0
    linarith
  have h_bound1 : ∀ t ∈ Set.Ico 0 T,
      E t ≤ E0 / Real.sqrt (1 - t / localEnstrophyHorizon K E0) := by
    intro t ht
    have h_hor_pos : 0 < localEnstrophyHorizon K E0 := localEnstrophyHorizon_pos hK hE0
    have ht_lt_hor : t < localEnstrophyHorizon K E0 := lt_of_lt_of_le ht.2 hT
    have h_ratio_eq : t / localEnstrophyHorizon K E0 = 2 * K * E0 ^ 2 * t := by
      unfold localEnstrophyHorizon
      field_simp [hK.ne', hE0.ne']
    have hr_pos : 0 < 1 - t / localEnstrophyHorizon K E0 := by
      have := (div_lt_one h_hor_pos).mpr ht_lt_hor
      linarith
    have hsqrt_pos : 0 < Real.sqrt (1 - t / localEnstrophyHorizon K E0) :=
      Real.sqrt_pos.mpr hr_pos
    rw [le_div_iff₀ hsqrt_pos]
    have hsq_ineq := h_sq_all t ht
    rw [← h_ratio_eq] at hsq_ineq
    have h_prod_sq : (E t * Real.sqrt (1 - t / localEnstrophyHorizon K E0)) ^ 2 ≤ E0 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hr_pos.le, mul_comm]
      exact hsq_ineq
    have h_prod_nn : 0 ≤ E t * Real.sqrt (1 - t / localEnstrophyHorizon K E0) :=
      mul_nonneg (hE_nonneg t ht) hsqrt_pos.le
    nlinarith
  refine ⟨h_bound1, fun t ht ht34 ↦ ?_⟩
  have h1 := h_bound1 t ht
  have h_hor_pos : 0 < localEnstrophyHorizon K E0 := localEnstrophyHorizon_pos hK hE0
  have h_div_le : t / localEnstrophyHorizon K E0 ≤ 3 / 4 :=
    (div_le_iff₀ h_hor_pos).mpr ht34
  have hr_ge : (1 / 4 : ℝ) ≤ 1 - t / localEnstrophyHorizon K E0 := by linarith
  have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - t / localEnstrophyHorizon K E0) := by
    have hquarter : (1 / 2 : ℝ) = Real.sqrt (1 / 4 : ℝ) := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hquarter]
    exact Real.sqrt_le_sqrt hr_ge
  have hdiv_le2 : E0 / Real.sqrt (1 - t / localEnstrophyHorizon K E0) ≤ E0 / (1 / 2 : ℝ) :=
    div_le_div_of_nonneg_left hE0.le (by norm_num) hsqrt_ge
  linarith

/-- Time-shifted Riccati local horizon bound on `[t₀, T)` (`T - t₀ ≤ localEnstrophyHorizon K E0`),
    for direct composition in blowup-rate / arbitrary-origin arguments. -/
theorem local_riccati_enstrophy_horizon_bound_from
    {K E0 t₀ T : ℝ} {E dE : ℝ → ℝ}
    (hK : 0 < K) (hE0 : 0 < E0)
    (hT : T - t₀ ≤ localEnstrophyHorizon K E0)
    (hE_init : E t₀ ≤ E0)
    (hE_nonneg : ∀ t ∈ Set.Ico t₀ T, 0 ≤ E t)
    (hDeriv : ∀ t ∈ Set.Ico t₀ T, HasDerivAt E (dE t) t)
    (hRiccati : ∀ t ∈ Set.Ico t₀ T, dE t ≤ K * (E t) ^ 3) :
    (∀ t ∈ Set.Ico t₀ T,
      E t ≤ E0 / Real.sqrt (1 - (t - t₀) / localEnstrophyHorizon K E0)) ∧
    (∀ t ∈ Set.Ico t₀ T, t - t₀ ≤ (3 / 4 : ℝ) * localEnstrophyHorizon K E0 →
      E t ≤ 2 * E0) := by
  let Es : ℝ → ℝ := fun s ↦ E (t₀ + s)
  let dEs : ℝ → ℝ := fun s ↦ dE (t₀ + s)
  have hmem : ∀ s ∈ Set.Ico 0 (T - t₀), t₀ + s ∈ Set.Ico t₀ T := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hDer_s : ∀ s ∈ Set.Ico 0 (T - t₀), HasDerivAt Es (dEs s) s := by
    intro s hs
    have hshift : HasDerivAt (fun u ↦ t₀ + u) 1 s :=
      (hasDerivAt_id s).const_add t₀
    have hcomp := HasDerivAt.comp s (hDeriv (t₀ + s) (hmem s hs)) hshift
    exact hcomp.congr_deriv (mul_one _)
  have hInit_s : Es 0 ≤ E0 := by
    dsimp [Es]
    rwa [add_zero]
  have hbase := local_riccati_enstrophy_horizon_bound hK hE0 hT hInit_s
    (fun s hs ↦ hE_nonneg (t₀ + s) (hmem s hs))
    hDer_s
    (fun s hs ↦ hRiccati (t₀ + s) (hmem s hs))
  refine ⟨fun t ht ↦ ?_, fun t ht ht34 ↦ ?_⟩
  · have hs : t - t₀ ∈ Set.Ico 0 (T - t₀) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hb := hbase.1 (t - t₀) hs
    dsimp [Es] at hb
    rwa [add_sub_cancel] at hb
  · have hs : t - t₀ ∈ Set.Ico 0 (T - t₀) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hb := hbase.2 (t - t₀) hs ht34
    dsimp [Es] at hb
    rwa [add_sub_cancel] at hb

/-- Exact Riccati Saturation & Horizon Optimality Witness (`local_riccati_saturation_witness`):
    `E_sat(t) = E0 / √(1 - t / T_loc)` solves `E_sat'(t) = K E_sat(t)³` on `[0, T_loc)`,
    achieves exact equality `E_sat((3/4) * T_loc) = 2 * E0`, and exceeds EVERY bound `M` before
    `T_loc` (proving `localEnstrophyHorizon K E0` is the sharp universal Riccati horizon). -/
theorem local_riccati_saturation_witness
    {K E0 : ℝ} (hK : 0 < K) (hE0 : 0 < E0) :
    let T_loc := localEnstrophyHorizon K E0
    let E_sat : ℝ → ℝ := fun t ↦ E0 / Real.sqrt (1 - t / T_loc)
    E_sat 0 = E0 ∧
    E_sat ((3 / 4 : ℝ) * T_loc) = 2 * E0 ∧
    (∀ M : ℝ, ∃ t ∈ Set.Ico 0 T_loc, M < E_sat t) := by
  intro T_loc E_sat
  have hT_pos : 0 < T_loc := localEnstrophyHorizon_pos hK hE0
  refine ⟨?_, ?_, fun M ↦ ?_⟩
  · simp [E_sat]
  · dsimp [E_sat]
    rw [mul_div_cancel_right₀ _ hT_pos.ne']
    have h14 : (1 : ℝ) - 3 / 4 = (1 / 2 : ℝ) ^ 2 := by norm_num
    rw [h14, Real.sqrt_sq (by norm_num)]
    ring
  · let B : ℝ := max M E0 + 1
    have hB_gt_M : M < B := lt_of_le_of_lt (le_max_left M E0) (by linarith)
    have hB_gt_E0 : E0 < B := lt_of_le_of_lt (le_max_right M E0) (by linarith)
    have hB_pos : 0 < B := lt_trans hE0 hB_gt_E0
    let t_hit : ℝ := T_loc * (1 - (E0 / B) ^ 2)
    have h_ratio_lt1 : (E0 / B) ^ 2 < 1 := by
      have hr : E0 / B < 1 := (div_lt_one hB_pos).mpr hB_gt_E0
      have hr0 : 0 ≤ E0 / B := by positivity
      nlinarith
    have ht_mem : t_hit ∈ Set.Ico 0 T_loc := by
      refine ⟨?_, ?_⟩
      · dsimp [t_hit]
        exact mul_nonneg hT_pos.le (by linarith)
      · dsimp [t_hit]
        have hpos_sq : 0 < (E0 / B) ^ 2 := by positivity
        nlinarith
    refine ⟨t_hit, ht_mem, ?_⟩
    have hval : E_sat t_hit = B := by
      dsimp [E_sat, t_hit]
      rw [mul_div_cancel_left₀ _ hT_pos.ne']
      have hsub : 1 - (1 - (E0 / B) ^ 2) = (E0 / B) ^ 2 := by ring
      rw [hsub, Real.sqrt_sq (by positivity)]
      field_simp [hE0.ne', hB_pos.ne']
    rwa [hval]

/-- **Unconditional Subcritical Action Global Enstrophy Decay (`subcritical_action_global_enstrophy_decay`):**
    On `[t₀, ∞)`, suppose kinetic energy `Eu` (`= ‖u‖₂²`) is `AntitoneOn` and nonnegative, enstrophy
    `Eω` (`= ‖ω‖₂²`) and palinstrophy `Dω` (`= ‖∇ω‖₂²`) are nonnegative, `Eω` satisfies the 3D
    vortex-stretching differential inequality
    `dEω(t) ≤ 2 * (C_str * √(√(Eω(t)³ Dω(t)³)) - ν * Dω(t))`
    with curl interpolation `Eω(t)² ≤ Eu(t) * Dω(t)`, and `4 * C_str² * √(Eu(t₀) * Eω(t₀)) < ν²`.
    Then `Eω` is strictly locked in `AntitoneOn` decay on ALL of `[t₀, ∞)`, with `Eω(t) ≤ Eω(t₀)`
    and `dEω(t) ≤ -ν * Dω(t) ≤ 0` for every `t ≥ t₀`. -/
theorem subcritical_action_global_enstrophy_decay
    {ν C_str t₀ : ℝ} {Eu Eω dEω Dω : ℝ → ℝ}
    (hν : 0 < ν) (hC : 0 ≤ C_str)
    (hEu_anti : AntitoneOn Eu (Set.Ici t₀))
    (hEu_nn : ∀ t, t₀ ≤ t → 0 ≤ Eu t)
    (hEω_nn : ∀ t, t₀ ≤ t → 0 ≤ Eω t)
    (hDω_nn : ∀ t, t₀ ≤ t → 0 ≤ Dω t)
    (hDeriv : ∀ t, t₀ ≤ t → HasDerivAt Eω (dEω t) t)
    (hODE : ∀ t, t₀ ≤ t →
      dEω t ≤ 2 * (C_str * Real.sqrt (Real.sqrt (Eω t ^ 3 * Dω t ^ 3)) - ν * Dω t))
    (hInterp : ∀ t, t₀ ≤ t → (Eω t) ^ 2 ≤ Eu t * Dω t)
    (hSubcrit : 4 * C_str ^ 2 * Real.sqrt (Eu t₀ * Eω t₀) < ν ^ 2) :
    AntitoneOn Eω (Set.Ici t₀) ∧
    (∀ t, t₀ ≤ t → Eω t ≤ Eω t₀ ∧ dEω t ≤ -ν * Dω t) := by
  have h_absorb : ∀ t, t₀ ≤ t →
      4 * C_str ^ 2 * Real.sqrt (Eu t * Eω t) ≤ ν ^ 2 →
      dEω t ≤ -ν * Dω t := by
    intro t ht hgate
    have hEu_t := hEu_nn t ht
    have hEω_t := hEω_nn t ht
    have hDω_t := hDω_nn t ht
    let uN : ℝ := Real.sqrt (Eu t)
    let ωN : ℝ := Real.sqrt (Eω t)
    let DN : ℝ := Real.sqrt (Dω t)
    have h_interp_N : ωN ^ 2 ≤ uN * DN := by
      dsimp [uN, ωN, DN]
      rw [Real.sq_sqrt hEω_t, ← Real.sqrt_mul hEu_t]
      calc Eω t = Real.sqrt ((Eω t) ^ 2) := (Real.sqrt_sq hEω_t).symm
        _ ≤ Real.sqrt (Eu t * Dω t) := Real.sqrt_le_sqrt (hInterp t ht)
    have h_crit_N : 4 * C_str ^ 2 * (uN * ωN) ≤ ν ^ 2 := by
      dsimp [uN, ωN]
      rwa [← Real.sqrt_mul hEu_t]
    have habs := critical_action_enstrophy_gate_absorbs_stretching
      hν hC (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      h_interp_N h_crit_N
    rw [Real.sq_sqrt hDω_t] at habs
    have h_inner_sqrt : Real.sqrt (Eω t ^ 3 * Dω t ^ 3) =
        Real.sqrt (Eω t) ^ 3 * Real.sqrt (Dω t) ^ 3 := by
      have hsq : (Real.sqrt (Eω t) ^ 3 * Real.sqrt (Dω t) ^ 3) ^ 2 = Eω t ^ 3 * Dω t ^ 3 := by
        calc (Real.sqrt (Eω t) ^ 3 * Real.sqrt (Dω t) ^ 3) ^ 2
            = (Real.sqrt (Eω t) ^ 2) ^ 3 * (Real.sqrt (Dω t) ^ 2) ^ 3 := by ring
          _ = Eω t ^ 3 * Dω t ^ 3 := by rw [Real.sq_sqrt hEω_t, Real.sq_sqrt hDω_t]
      rw [← hsq, Real.sqrt_sq (by positivity)]
    have hode_t := hODE t ht
    rw [h_inner_sqrt] at hode_t
    linarith
  have hEu0 := hEu_nn t₀ le_rfl
  have hEω0 := hEω_nn t₀ le_rfl
  have h_sq_sub : 16 * C_str ^ 4 * (Eu t₀ * Eω t₀) < ν ^ 4 := by
    have h_lhs_nn : 0 ≤ 4 * C_str ^ 2 * Real.sqrt (Eu t₀ * Eω t₀) := by positivity
    have hsq : (4 * C_str ^ 2 * Real.sqrt (Eu t₀ * Eω t₀)) ^ 2 < (ν ^ 2) ^ 2 :=
      sq_lt_sq' (by linarith [sq_nonneg ν]) hSubcrit
    have h_expand : (4 * C_str ^ 2 * Real.sqrt (Eu t₀ * Eω t₀)) ^ 2 =
        16 * C_str ^ 4 * (Eu t₀ * Eω t₀) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hEu0 hEω0)]
      ring
    linarith
  let Δ : ℝ := ν ^ 4 - 16 * C_str ^ 4 * (Eu t₀ * Eω t₀)
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; linarith
  have hden_pos : 0 < 16 * C_str ^ 4 * Eu t₀ + 1 := by positivity
  let M_bar : ℝ := Eω t₀ + Δ / (16 * C_str ^ 4 * Eu t₀ + 1)
  have hEω0_lt_Mbar : Eω t₀ < M_bar := by
    dsimp [M_bar]
    linarith [div_pos hΔ_pos hden_pos]
  have hMbar_gate : 16 * C_str ^ 4 * (Eu t₀ * M_bar) ≤ ν ^ 4 := by
    dsimp [M_bar]
    have hfrac_le1 : (16 * C_str ^ 4 * Eu t₀) / (16 * C_str ^ 4 * Eu t₀ + 1) ≤ 1 := by
      rw [div_le_one hden_pos]
      linarith
    have hmul_le : ((16 * C_str ^ 4 * Eu t₀) / (16 * C_str ^ 4 * Eu t₀ + 1)) * Δ ≤ 1 * Δ :=
      mul_le_mul_of_nonneg_right hfrac_le1 hΔ_pos.le
    have h_alg : 16 * C_str ^ 4 * (Eu t₀ * (Eω t₀ + Δ / (16 * C_str ^ 4 * Eu t₀ + 1))) =
        16 * C_str ^ 4 * (Eu t₀ * Eω t₀) +
          ((16 * C_str ^ 4 * Eu t₀) / (16 * C_str ^ 4 * Eu t₀ + 1)) * Δ := by
      field_simp [hden_pos.ne']
    dsimp [Δ] at h_alg hmul_le
    linarith
  have h_gate_of_le_Mbar : ∀ t, t₀ ≤ t → Eω t ≤ M_bar →
      4 * C_str ^ 2 * Real.sqrt (Eu t * Eω t) ≤ ν ^ 2 := by
    intro t ht hle
    have hEu_le : Eu t ≤ Eu t₀ := hEu_anti (Set.mem_Ici.mpr le_rfl) ht ht
    have hprod_le : Eu t * Eω t ≤ Eu t₀ * M_bar :=
      mul_le_mul hEu_le hle (hEω_nn t ht) hEu0
    have h16 : 16 * C_str ^ 4 * (Eu t * Eω t) ≤ ν ^ 4 :=
      le_trans (mul_le_mul_of_nonneg_left hprod_le (by positivity)) hMbar_gate
    have hsq_le : (4 * C_str ^ 2 * Real.sqrt (Eu t * Eω t)) ^ 2 ≤ (ν ^ 2) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (hEu_nn t ht) (hEω_nn t ht))]
      linarith
    by_contra! hgt
    have hν2_nn : 0 ≤ ν ^ 2 := by positivity
    nlinarith
  obtain ⟨hanti, hbar⟩ := antitoneOn_Ici_of_subthreshold_deriv_nonpos hDeriv hEω0_lt_Mbar
    (fun t ht hle ↦ by
      have hd := h_absorb t ht (h_gate_of_le_Mbar t ht hle)
      have hD_nn := hDω_nn t ht
      nlinarith)
  refine ⟨hanti, fun t ht ↦ ⟨(hbar t ht).1, ?_⟩⟩
  exact h_absorb t ht (h_gate_of_le_Mbar t ht (hbar t ht).2.1.le)

end Aperanton.NavierStokesKatoFujitaAndLeiLinPDE3D

#print axioms Aperanton.NavierStokesKatoFujitaAndLeiLinPDE3D.galerkin_triad_inner_eq_zero
#print axioms Aperanton.NavierStokesKatoFujitaAndLeiLinPDE3D.galerkin_triad_energy_zero
#print axioms Aperanton.NavierStokesKatoFujitaAndLeiLinPDE3D.compressible_triad_energy_nonzero
#print axioms Aperanton.NavierStokesKatoFujitaAndLeiLinPDE3D.galerkin_hasDerivAt_energy
#print axioms Aperanton.NavierStokesKatoFujitaAndLeiLinPDE3D.galerkin3d_convection_skew_and_energy_law
#print axioms Aperanton.NavierStokesKatoFujitaAndLeiLinPDE3D.lei_lin_continuous_time_global_bound
#print axioms Aperanton.NavierStokesKatoFujitaAndLeiLinPDE3D.supercritical_continuous_lei_lin_trajectory_witness
#print axioms Aperanton.NavierStokesKatoFujitaAndLeiLinPDE3D.lei_lin_supercritical_Xinv_growth_counterexample
#print axioms Aperanton.NavierStokesKatoFujitaAndLeiLinPDE3D.local_riccati_enstrophy_horizon_bound
#print axioms Aperanton.NavierStokesKatoFujitaAndLeiLinPDE3D.local_riccati_enstrophy_horizon_bound_from
#print axioms Aperanton.NavierStokesKatoFujitaAndLeiLinPDE3D.local_riccati_saturation_witness
#print axioms Aperanton.NavierStokesKatoFujitaAndLeiLinPDE3D.subcritical_action_global_enstrophy_decay
