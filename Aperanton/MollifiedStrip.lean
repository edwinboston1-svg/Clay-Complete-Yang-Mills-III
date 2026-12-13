/-
  Aperanton/MollifiedStrip.lean -- THE STRIP: THE MOLLIFIED CURVE OF A FAMILY `SumCurves`
  CONTINUES TO A STRIP OF THE COMPLEX PLANE, AND THE GROUP OF THE FAMILY MOVES IT ALONG THE
  IMAGINARY DIRECTION.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 51.4,
  row C2 (staked 2026-11-17 05:42 EST, before any line of this file).  Seat bb5b99c7, 2026-11-18.
  No datum, no family of a field theory and no lattice in this file.

  `v`, `δ` a family `SumCurves`; `G = jetGroup (molFamily_jetFamily hS)` its group; `w = wc v δ x`
  the curve of `x` cut to its interval; `k` a kernel of radius `r < δ x`.
  `stripF hS x k θ = G (Im θ) (mol w k (Re θ))`.

  What is proved.
   C2a `IsKer.shift`: a translated kernel is a kernel of the radius plus the translation;
       `mol_shift`: `mol w (k(· − a)) s = mol w k (a + s)`.
   C2b `stripF_ofReal`: on the real axis the function is the mollified curve;
       `stripF_add_I`: `stripF (θ + iχ) = G χ (stripF θ)`;  `norm_stripF`.
   C2c `stripF_eq_series`: near a point `θ₀` with `r + |Re θ₀| < δ x` the function is
       `G (Im θ₀)` applied to the series of the jet of the kernel translated by `Re θ₀`, at
       `θ − θ₀`.
   C2  `differentiableOn_stripF`: the function is differentiable over `ℂ` on
       `{θ : |Re θ| < δ x − r}`;  `exists_strip`: the row as staked.

  Classical (Fröhlich 1980; Klein and Landau 1981).  W = 0; the claim is the build.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Aperanton.SymmetricCurves

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option maxSynthPendingDepth 3

@[expose] public section

open Filter Topology MeasureTheory
open scoped ContDiff

namespace Aperanton.SymmetricJet

noncomputable section

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {X : Type*}

/-! ## C2a. The translation of a kernel -/

/-- **C2a.** A translated kernel is a kernel of the radius plus the size of the translation. -/
lemma IsKer.shift {r : ℝ} {k : ℝ → ℝ} (h : IsKer r k) (a : ℝ) :
    IsKer (r + |a|) (fun u ↦ k (u - a)) where
  smooth := h.smooth.comp (contDiff_id.sub contDiff_const)
  supp := fun u hu ↦ by
    have h1 : |u - a| ≤ r := h.supp (u - a) hu
    have h2 : |u| ≤ |u - a| + |a| := by
      rw [abs_le]
      constructor <;>
        linarith [le_abs_self (u - a), neg_abs_le (u - a), le_abs_self a, neg_abs_le a]
    linarith

omit [CompleteSpace K] in
/-- **C2a.** The mollified curve with a translated kernel is the mollified curve at the
translated point. -/
lemma mol_shift (w : ℝ → K) (k : ℝ → ℝ) (a s : ℝ) :
    mol w (fun u ↦ k (u - a)) s = mol w k (a + s) := by
  unfold mol
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  show k (θ - s - a) • w θ = k (θ - (a + s)) • w θ
  rw [sub_sub, add_comm s a]

/-! ## C2b. The function of the strip -/

/-- **THE FUNCTION OF THE STRIP**: the group at the imaginary part, on the mollified curve at the
real part. -/
def stripF {v : X → ℝ → K} {δ : X → ℝ} (hS : SumCurves v δ) (x : X) (k : ℝ → ℝ) (θ : ℂ) : K :=
  jetGroup (molFamily_jetFamily hS) θ.im (mol (wc v δ x) k θ.re)

/-- **C2b.** On the real axis the function of the strip is the mollified curve. -/
theorem stripF_ofReal {v : X → ℝ → K} {δ : X → ℝ} (hS : SumCurves v δ) (x : X) (k : ℝ → ℝ)
    (σ : ℝ) : stripF hS x k (σ : ℂ) = mol (wc v δ x) k σ := by
  unfold stripF
  rw [Complex.ofReal_im, Complex.ofReal_re, jetGroup_zero]
  rfl

/-- **C2b.** A step along the imaginary direction is the group of the family. -/
theorem stripF_add_I {v : X → ℝ → K} {δ : X → ℝ} (hS : SumCurves v δ) (x : X) (k : ℝ → ℝ)
    (θ : ℂ) (χ : ℝ) :
    stripF hS x k (θ + Complex.I * (χ : ℂ)) =
      jetGroup (molFamily_jetFamily hS) χ (stripF hS x k θ) := by
  have hre : (θ + Complex.I * (χ : ℂ)).re = θ.re := by
    rw [Complex.add_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero, add_zero]
  have him : (θ + Complex.I * (χ : ℂ)).im = χ + θ.im := by
    rw [Complex.add_im, Complex.I_mul_im, Complex.ofReal_re]
    ring
  unfold stripF
  rw [hre, him, jetGroup_add]
  rfl

/-- **C2b.** The norm of the function of the strip is the norm of the mollified curve at the
real part. -/
theorem norm_stripF {v : X → ℝ → K} {δ : X → ℝ} (hS : SumCurves v δ) (x : X) (k : ℝ → ℝ)
    (θ : ℂ) : ‖stripF hS x k θ‖ = ‖mol (wc v δ x) k θ.re‖ :=
  jetGroup_norm _ _ _

/-! ## C2c. The series near a point of the strip -/

/-- **C2c.** Near a point `θ₀` with `r + |Re θ₀| < δ x`, the function of the strip is the group at
`Im θ₀` applied to the series of one jet at `θ − θ₀`: the jet of the kernel translated by
`Re θ₀`. -/
theorem stripF_eq_series {v : X → ℝ → K} {δ : X → ℝ} (hS : SumCurves v δ) (x : X) {r : ℝ}
    {k : ℝ → ℝ} (hk : IsKer r k) {θ₀ : ℂ} (hθ₀ : r + |θ₀.re| < δ x) :
    ∃ (y : ℕ → K) (C ρ ε : ℝ), 0 < ρ ∧ 0 < ε ∧ JetBd y C ρ ∧
      ∀ θ : ℂ, ‖θ - θ₀‖ < ε →
        stripF hS x k θ = jetGroup (molFamily_jetFamily hS) θ₀.im (jetF y (θ - θ₀)) := by
  have hk₀ : IsKer (r + |θ₀.re|) (fun u ↦ k (u - θ₀.re)) := hk.shift θ₀.re
  have hy : molJet (wc v δ x) (fun u ↦ k (u - θ₀.re)) ∈ molFamily v δ :=
    ⟨x, r + |θ₀.re|, _, hθ₀, hk₀, rfl⟩
  obtain ⟨ρ, hρ, hgood⟩ := (molFamily_jetFamily hS).good hy
  obtain ⟨C, hC⟩ := hgood.1
  have hgap : 0 < δ x - (r + |θ₀.re|) := by linarith
  refine ⟨molJet (wc v δ x) (fun u ↦ k (u - θ₀.re)), C, ρ,
    min (ρ / 8) ((δ x - (r + |θ₀.re|)) / 4), hρ, lt_min (by linarith) (by linarith), hC,
    fun θ hθ ↦ ?_⟩
  have hθ1 : ‖θ - θ₀‖ < ρ / 8 := lt_of_lt_of_le hθ (min_le_left _ _)
  have hθ2 : ‖θ - θ₀‖ < (δ x - (r + |θ₀.re|)) / 4 := lt_of_lt_of_le hθ (min_le_right _ _)
  have hs : |θ.re - θ₀.re| ≤ ‖θ - θ₀‖ := by
    have h := Complex.abs_re_le_norm (θ - θ₀)
    rwa [Complex.sub_re] at h
  have ht : |θ.im - θ₀.im| ≤ ‖θ - θ₀‖ := by
    have h := Complex.abs_im_le_norm (θ - θ₀)
    rwa [Complex.sub_im] at h
  -- the mollified curve at the real part, through the translated kernel and its series
  have hA : mol (wc v δ x) k θ.re =
      mol (wc v δ x) (fun u ↦ k (u - θ₀.re)) (θ.re - θ₀.re) := by
    rw [mol_shift]
    congr 1
    ring
  have hu : 0 < (δ x - (r + |θ₀.re|)) / 2 := by linarith
  have hB : jetF (molJet (wc v δ x) (fun u ↦ k (u - θ₀.re))) ((θ.re - θ₀.re : ℝ) : ℂ) =
      mol (wc v δ x) (fun u ↦ k (u - θ₀.re)) (θ.re - θ₀.re) :=
    jetF_molJet hS hk₀ hu (by linarith) (by linarith)
  -- the group at a small time, through the series
  have hns : ‖((θ.re - θ₀.re : ℝ) : ℂ)‖ = |θ.re - θ₀.re| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have ht8 : 8 * |θ.im - θ₀.im| ≤ ρ := by linarith
  have hfun : (fun n ↦ jetGroup (molFamily_jetFamily hS) (θ.im - θ₀.im)
      (molJet (wc v δ x) (fun u ↦ k (u - θ₀.re)) n)) =
      jetE (Complex.I * ((θ.im - θ₀.im : ℝ) : ℂ))
        (molJet (wc v δ x) (fun u ↦ k (u - θ₀.re))) := by
    funext n
    rw [jetGroup_apply (molFamily_jetFamily hS) _ hy n, jflowOf_small hρ hgood ht8]
    rfl
  have hsum := hasSum_jetE hC hρ 0
    (c := Complex.I * ((θ.im - θ₀.im : ℝ) : ℂ)) (w := ((θ.re - θ₀.re : ℝ) : ℂ))
    (by rw [norm_I_mul, hns]; linarith)
  simp only [zero_add] at hsum
  have hC' : jetGroup (molFamily_jetFamily hS) (θ.im - θ₀.im)
      (jetF (molJet (wc v δ x) (fun u ↦ k (u - θ₀.re))) ((θ.re - θ₀.re : ℝ) : ℂ)) =
      jetF (molJet (wc v δ x) (fun u ↦ k (u - θ₀.re)))
        (Complex.I * ((θ.im - θ₀.im : ℝ) : ℂ) + ((θ.re - θ₀.re : ℝ) : ℂ)) := by
    rw [map_jetF _ hC hρ (by rw [hns]; linarith), hfun]
    exact hsum.tsum_eq
  have hD : Complex.I * ((θ.im - θ₀.im : ℝ) : ℂ) + ((θ.re - θ₀.re : ℝ) : ℂ) = θ - θ₀ := by
    apply Complex.ext
    · rw [Complex.add_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero, zero_add,
        Complex.ofReal_re, Complex.sub_re]
    · rw [Complex.add_im, Complex.I_mul_im, Complex.ofReal_re, Complex.ofReal_im, add_zero,
        Complex.sub_im]
  have him : θ.im = θ₀.im + (θ.im - θ₀.im) := by ring
  unfold stripF
  rw [hA, ← hB, him, jetGroup_add]
  show jetGroup (molFamily_jetFamily hS) θ₀.im
      (jetGroup (molFamily_jetFamily hS) (θ.im - θ₀.im) _) = _
  rw [hC', hD]

/-! ## C2. The strip -/

/-- **C2.** The function of the strip is differentiable over `ℂ` on `{θ : |Re θ| < δ x − r}`. -/
theorem differentiableOn_stripF {v : X → ℝ → K} {δ : X → ℝ} (hS : SumCurves v δ) (x : X)
    {r : ℝ} {k : ℝ → ℝ} (hk : IsKer r k) :
    DifferentiableOn ℂ (stripF hS x k) {θ : ℂ | |θ.re| < δ x - r} := by
  intro θ₀ hθ₀
  have h0 : r + |θ₀.re| < δ x := by
    have h : |θ₀.re| < δ x - r := hθ₀
    linarith
  obtain ⟨y, C, ρ, ε, hρ, hε, hC, heq⟩ := stripF_eq_series hS x hk h0
  have h1 : DifferentiableAt ℂ (jetF y) (θ₀ - θ₀) := by
    rw [sub_self]
    exact (differentiableOn_jetF hC hρ).differentiableAt (Metric.ball_mem_nhds 0 hρ)
  have h2 : DifferentiableAt ℂ (fun θ : ℂ ↦ θ - θ₀) θ₀ := differentiableAt_id.sub_const θ₀
  have h3 : DifferentiableAt ℂ (jetF y ∘ fun θ : ℂ ↦ θ - θ₀) θ₀ := DifferentiableAt.comp θ₀ h1 h2
  have h4 : DifferentiableAt ℂ
      (⇑(jetGroup (molFamily_jetFamily hS) θ₀.im) ∘ (jetF y ∘ fun θ : ℂ ↦ θ - θ₀)) θ₀ :=
    DifferentiableAt.comp θ₀ (jetGroup (molFamily_jetFamily hS) θ₀.im).differentiableAt h3
  have hev : stripF hS x k =ᶠ[𝓝 θ₀]
      (⇑(jetGroup (molFamily_jetFamily hS) θ₀.im) ∘ (jetF y ∘ fun θ : ℂ ↦ θ - θ₀)) := by
    filter_upwards [Metric.ball_mem_nhds θ₀ hε] with θ hθ
    rw [Metric.mem_ball, dist_eq_norm] at hθ
    exact heq θ hθ
  exact (h4.congr_of_eventuallyEq hev).differentiableWithinAt

/-- **C2: THE STRIP, WITH NO DATUM.**  For a family `SumCurves v δ`, its group `G`, `x`, and a
kernel `k` of radius `r < δ x`: there is `Φ : ℂ → K`, differentiable over `ℂ` on
`{θ : |Re θ| < δ x − r}`, with `Φ σ = mol (wc v δ x) k σ` at real `σ` and
`Φ (θ + iχ) = G χ (Φ θ)` for real `χ`; so `‖Φ θ‖ = ‖mol (wc v δ x) k (Re θ)‖`. -/
theorem exists_strip {v : X → ℝ → K} {δ : X → ℝ} (hS : SumCurves v δ) (x : X) {r : ℝ}
    {k : ℝ → ℝ} (hk : IsKer r k) :
    ∃ Φ : ℂ → K,
      DifferentiableOn ℂ Φ {θ : ℂ | |θ.re| < δ x - r} ∧
      (∀ σ : ℝ, Φ (σ : ℂ) = mol (wc v δ x) k σ) ∧
      (∀ (θ : ℂ) (χ : ℝ),
        Φ (θ + Complex.I * (χ : ℂ)) = jetGroup (molFamily_jetFamily hS) χ (Φ θ)) ∧
      ∀ θ : ℂ, ‖Φ θ‖ = ‖mol (wc v δ x) k θ.re‖ :=
  ⟨stripF hS x k, differentiableOn_stripF hS x hk, stripF_ofReal hS x k, stripF_add_I hS x k,
    norm_stripF hS x k⟩

end

end Aperanton.SymmetricJet
