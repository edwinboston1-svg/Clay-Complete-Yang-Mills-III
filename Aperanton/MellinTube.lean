/-
  Aperanton/MellinTube.lean -- THE TUBE: THE INTEGRAL, OVER THE MOMENTA, OF THE AVERAGES OF A WORD
  AGAINST WINDOWS IS DIFFERENTIABLE OVER `ℂ` IN THE GAPS AND THE COMPLEX TRANSLATIONS TOGETHER, ON
  `Re ζ_j > ‖Im w_j‖`, AND BOUNDED ON EVERY BOX.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 51
  (staked alone, `d370e269ee`, before any line of this file was run), row T9 of 51.3, its first
  and third clauses.  It is the seventh step of the node T of the wall W0.  No datum, no family of
  a field theory and no lattice in this file.

  THE WINDOW AT A COMPLEX POINT.  `gwc1 q w y = (4π)^(-1/2) exp(-(y - w)²/4 - i q (y - w))`, an
  entire function of `w`; at `w = u + i b` it is the window `gw1 q u b y` of T7.  `gwc` is the
  product over the coordinates.

  THE TUBE FUNCTION.  `cwq r a ζ w q` is the average of the word against the windows at the
  momenta `q` and the complex points `w`; `cwTube r a ζ w = π^(-(r d)/2) ∫ cwq r a ζ w q dq`.

  What is proved.
   G    `differentiableOn_integral_findim`: an integral is differentiable over `ℂ` in a parameter
        of a finite-dimensional complex space if the integrand is, and is dominated near every
        point by an integrable function (the statement of `MellinContinuation` for `ℂ^r`, carried
        through a linear equivalence).
   T9-i `TubeHyp.differentiableOn_cwq`: for fixed momenta the average is differentiable in
        `(ζ, w)` on `Re ζ_j > 0`, all `w`.  The domination is a Gaussian in the translations.
   T9-a `TubeHyp.differentiableOn_cwTube`: under (O1) to (O5) the tube function is differentiable
        in `(ζ, w)` on the tube `tubeSet r d`.  The domination in the momenta is T8's decay.
   T9-c `TubeHyp.norm_cwTube_le`: on every box of T8, `‖cwTube r a ζ w‖ ≤ C' (Σ ord) · ∏ ν`.

  Classical in its parts.  `W = 0`; the claim is the build.  NOT proved here: the value of the
  tube function at the real points (the second clause of T9, the next file), T10, any statement
  about a family.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.MellinDecay

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

@[expose] public section

open Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace Aperanton.MellinGap

noncomputable section

/-! ## An integral in a parameter of a finite-dimensional complex space -/

/-- **AN INTEGRAL IS DIFFERENTIABLE OVER `ℂ` IN A PARAMETER OF A FINITE-DIMENSIONAL SPACE** if
the integrand is, and is dominated near every point by an integrable function. -/
theorem differentiableOn_integral_findim {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [FiniteDimensional ℂ H] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {α : Type*} [MeasurableSpace α] {μ : Measure α} {U : Set H}
    (hU : IsOpen U) {F : H → α → E}
    (hmeas : ∀ x ∈ U, AEStronglyMeasurable (F x) μ)
    (hdiff : ∀ a, DifferentiableOn ℂ (fun x ↦ F x a) U)
    (hbound : ∀ x₀ ∈ U, ∃ s ∈ 𝓝 x₀, ∃ bound : α → ℝ, Integrable bound μ ∧
      ∀ x ∈ s, ∀ a, ‖F x a‖ ≤ bound a) :
    DifferentiableOn ℂ (fun x ↦ ∫ a, F x a ∂μ) U := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Module.finrank ℂ H := ⟨_, rfl⟩
  have hfr : Module.finrank ℂ H = Module.finrank ℂ (Fin n → ℂ) := by
    rw [Module.finrank_fin_fun]
    exact hn.symm
  obtain ⟨e⟩ : Nonempty (H ≃L[ℂ] (Fin n → ℂ)) := ⟨ContinuousLinearEquiv.ofFinrankEq hfr⟩
  have hU' : IsOpen (e.symm ⁻¹' U) := hU.preimage e.symm.continuous
  have h1 : DifferentiableOn ℂ (fun z : Fin n → ℂ ↦ ∫ a, F (e.symm z) a ∂μ) (e.symm ⁻¹' U) := by
    refine differentiableOn_integral_pi hU' (fun z hz ↦ hmeas _ hz) (fun a ↦ ?_)
      (fun z₀ hz₀ ↦ ?_)
    · exact (hdiff a).comp e.symm.differentiable.differentiableOn (fun z hz ↦ hz)
    · obtain ⟨s, hs, bound, hbi, hb⟩ := hbound (e.symm z₀) hz₀
      have hpre : e.symm ⁻¹' (s ∩ U) ∈ 𝓝 z₀ :=
        e.symm.continuous.continuousAt.preimage_mem_nhds
          (Filter.inter_mem hs (hU.mem_nhds hz₀))
      obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hpre
      exact ⟨ε, hε, fun z hz ↦ (hball hz).2, bound, hbi, fun z hz a ↦ hb _ (hball hz).1 a⟩
  have h2 : (fun x : H ↦ ∫ a, F x a ∂μ) =
      (fun z : Fin n → ℂ ↦ ∫ a, F (e.symm z) a ∂μ) ∘ e := by
    funext x
    show ∫ a, F x a ∂μ = ∫ a, F (e.symm (e x)) a ∂μ
    rw [e.symm_apply_apply]
  rw [h2]
  refine h1.comp e.differentiable.differentiableOn (fun x hx ↦ ?_)
  show e.symm (e x) ∈ U
  rw [e.symm_apply_apply]
  exact hx

/-- A finite product of differentiable functions with values in `ℂ` is differentiable. -/
lemma differentiable_fun_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {κ : Type*}
    (u : Finset κ) {g : κ → E → ℂ} (hg : ∀ i ∈ u, Differentiable ℂ (g i)) :
    Differentiable ℂ (fun x ↦ ∏ i ∈ u, g i x) := by
  classical
  intro x
  exact (HasFDerivAt.finsetProd fun i hi ↦ (hg i hi x).hasFDerivAt).differentiableAt

/-! ## The Euclidean length against the coordinates -/

lemma abs_le_eucl {d : ℕ} (p : Fin d → ℝ) (k : Fin d) : |p k| ≤ eucl p :=
  Real.abs_le_sqrt (Finset.single_le_sum (fun i _ ↦ sq_nonneg (p i)) (Finset.mem_univ k))

lemma eucl_le_sum_abs {d : ℕ} (p : Fin d → ℝ) : eucl p ≤ ∑ k, |p k| := by
  have hS : 0 ≤ ∑ k, |p k| := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  show Real.sqrt (∑ k, p k ^ 2) ≤ ∑ k, |p k|
  refine Real.sqrt_le_iff.mpr ⟨hS, ?_⟩
  have h1 : ∀ k ∈ Finset.univ, p k ^ 2 ≤ |p k| * ∑ i, |p i| := by
    intro k _
    have h2 : |p k| ≤ ∑ i, |p i| :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (p i)) (Finset.mem_univ k)
    calc p k ^ 2 = |p k| * |p k| := by rw [← sq, sq_abs]
      _ ≤ |p k| * ∑ i, |p i| := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  calc ∑ k, p k ^ 2 ≤ ∑ k, |p k| * ∑ i, |p i| := Finset.sum_le_sum h1
    _ = (∑ k, |p k|) ^ 2 := by rw [← Finset.sum_mul, sq]

lemma eucl_le_card_mul {d : ℕ} (p : Fin d → ℝ) {δ : ℝ} (h : ∀ k, |p k| ≤ δ) :
    eucl p ≤ (d : ℝ) * δ := by
  refine (eucl_le_sum_abs p).trans ?_
  calc ∑ k, |p k| ≤ ∑ _k : Fin d, δ := Finset.sum_le_sum fun k _ ↦ h k
    _ = (d : ℝ) * δ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ## The window at a complex point -/

/-- The window in one coordinate at the complex point `w`. -/
def gwc1 (q : ℝ) (w : ℂ) (y : ℝ) : ℂ :=
  (((Real.sqrt (4 * Real.pi))⁻¹ : ℝ) : ℂ) *
    Complex.exp (-((y : ℂ) - w) ^ 2 / 4 - Complex.I * (q : ℂ) * ((y : ℂ) - w))

lemma gwc1_ofReal_add (q u b y : ℝ) :
    gwc1 q ((u : ℂ) + (b : ℂ) * Complex.I) y = gw1 q u b y := by
  unfold gwc1 gw1
  congr 2
  push_cast
  linear_combination (-(b : ℂ) ^ 2 / 4 + (q : ℂ) * (b : ℂ)) * Complex.I_sq

/-- At `w = u + i b` the window at a complex point is the window of T7. -/
lemma gwc1_eq_gw1 (q : ℝ) (w : ℂ) (y : ℝ) : gwc1 q w y = gw1 q w.re w.im y := by
  have h := gwc1_ofReal_add q w.re w.im y
  rwa [Complex.re_add_im] at h

lemma differentiable_gwc1 (q y : ℝ) : Differentiable ℂ (fun w : ℂ ↦ gwc1 q w y) := by
  unfold gwc1
  fun_prop

/-- The constant of the Gaussian majorant of the window near `w₀`. -/
def gwA (q : ℝ) (w₀ : ℂ) : ℝ :=
  (Real.sqrt (4 * Real.pi))⁻¹ *
    Real.exp (1 / 4 + (|w₀.im| + 1) ^ 2 / 4 + |q| * (|w₀.im| + 1))

lemma gwA_nonneg (q : ℝ) (w₀ : ℂ) : 0 ≤ gwA q w₀ := by
  unfold gwA
  positivity

/-- Near `w₀` the window is under one Gaussian in `y`. -/
lemma norm_gwc1_le (q : ℝ) {w w₀ : ℂ} (hw : ‖w - w₀‖ ≤ 1) (y : ℝ) :
    ‖gwc1 q w y‖ ≤ gwA q w₀ * Real.exp (-((y - w₀.re) ^ 2 / 8)) := by
  have hu : |w.re - w₀.re| ≤ 1 := by
    have h := (Complex.abs_re_le_norm (w - w₀)).trans hw
    rwa [Complex.sub_re] at h
  have hb : |w.im - w₀.im| ≤ 1 := by
    have h := (Complex.abs_im_le_norm (w - w₀)).trans hw
    rwa [Complex.sub_im] at h
  have hb' : |w.im| ≤ |w₀.im| + 1 := by
    have h := abs_sub_abs_le_abs_sub w.im w₀.im
    linarith
  have h1 : -(y - w.re) ^ 2 / 4 ≤ -((y - w₀.re) ^ 2 / 8) + 1 / 4 := by
    have h2 : (w.re - w₀.re) ^ 2 ≤ 1 := by
      have h3 := abs_le.mp hu
      nlinarith
    nlinarith [sq_nonneg (y - w.re - (w.re - w₀.re))]
  have h3 : w.im ^ 2 / 4 ≤ (|w₀.im| + 1) ^ 2 / 4 := by
    have h4 : w.im ^ 2 ≤ (|w₀.im| + 1) ^ 2 := by
      rw [← sq_abs w.im]
      exact pow_le_pow_left₀ (abs_nonneg _) hb' 2
    linarith
  have h4 : -(q * w.im) ≤ |q| * (|w₀.im| + 1) := by
    have h5 : -(q * w.im) ≤ |q * w.im| := neg_le_abs _
    rw [abs_mul] at h5
    exact h5.trans (mul_le_mul_of_nonneg_left hb' (abs_nonneg _))
  rw [gwc1_eq_gw1, norm_gw1]
  unfold gwA
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (inv_nonneg.mpr sqrt_four_pi_pos.le)
  linarith

/-- The window at the momentum `q` and the complex point `w`. -/
def gwc {d : ℕ} (q : Fin d → ℝ) (w : Fin d → ℂ) (y : Fin d → ℝ) : ℂ :=
  ∏ k, gwc1 (q k) (w k) (y k)

lemma gwc_eq_gw {d : ℕ} (q : Fin d → ℝ) (w : Fin d → ℂ) :
    gwc q w = gw q (fun k ↦ (w k).re) (fun k ↦ (w k).im) := by
  funext y
  unfold gwc gw
  exact Finset.prod_congr rfl fun k _ ↦ gwc1_eq_gw1 _ _ _

/-- The product of the windows over the gaps is continuous in the momenta and the translations
together. -/
lemma continuous_gwc_prod {d r : ℕ} (w : Fin r → Fin d → ℂ) :
    Continuous (fun z : (Fin r → Fin d → ℝ) × (Fin r → Fin d → ℝ) ↦
      ∏ j, gwc (z.1 j) (w j) (z.2 j)) := by
  unfold gwc gwc1
  fun_prop

lemma continuous_gwc_y {d r : ℕ} (q : Fin r → Fin d → ℝ) (w : Fin r → Fin d → ℂ) :
    Continuous (fun y : Fin r → Fin d → ℝ ↦ ∏ j, gwc (q j) (w j) (y j)) := by
  unfold gwc gwc1
  fun_prop

/-- The product of the windows over the gaps is differentiable in the complex points. -/
lemma differentiable_gwc_prod {d r : ℕ} (q y : Fin r → Fin d → ℝ) :
    Differentiable ℂ (fun w : Fin r → Fin d → ℂ ↦ ∏ j, gwc (q j) (w j) (y j)) := by
  refine differentiable_fun_prod _ fun j _ ↦ ?_
  unfold gwc
  refine differentiable_fun_prod _ fun k _ ↦ ?_
  have h1 : Differentiable ℂ (fun w : Fin r → Fin d → ℂ ↦ w j k) := by fun_prop
  exact (differentiable_gwc1 (q j k) (y j k)).comp h1

/-- Near `w₀` the product of the windows is under a product of Gaussians in the translations. -/
lemma norm_gwc_prod_le {d r : ℕ} (q : Fin r → Fin d → ℝ) {w w₀ : Fin r → Fin d → ℂ}
    (hw : ‖w - w₀‖ ≤ 1) (y : Fin r → Fin d → ℝ) :
    ‖∏ j, gwc (q j) (w j) (y j)‖ ≤
      ∏ j, ∏ k, (gwA (q j k) (w₀ j k) * Real.exp (-((y j k - (w₀ j k).re) ^ 2 / 8))) := by
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ ?_
  unfold gwc
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun k _ ↦ norm_nonneg _) fun k _ ↦ ?_
  refine norm_gwc1_le (q j k) ?_ (y j k)
  have h1 : ‖(w - w₀) j k‖ ≤ ‖(w - w₀) j‖ := norm_le_pi_norm ((w - w₀) j) k
  have h2 : ‖(w - w₀) j‖ ≤ ‖w - w₀‖ := norm_le_pi_norm (w - w₀) j
  have h3 : (w - w₀) j k = w j k - w₀ j k := rfl
  rw [← h3]
  exact (h1.trans h2).trans hw

/-! ## Two integrable majorants -/

/-- A product, over the gaps and the coordinates, of integrable functions of one variable. -/
lemma integrable_prod_prod {d r : ℕ} {f : Fin r → Fin d → ℝ → ℝ}
    (hf : ∀ j k, Integrable (f j k)) :
    Integrable (fun y : Fin r → Fin d → ℝ ↦ ∏ j, ∏ k, f j k (y j k)) :=
  Integrable.fintype_prod (f := fun (j : Fin r) (x : Fin d → ℝ) ↦ ∏ k, f j k (x k))
    (μ := fun _ ↦ volume)
    (fun j ↦ Integrable.fintype_prod (f := fun (k : Fin d) (t : ℝ) ↦ f j k t)
      (μ := fun _ ↦ volume) (hf j))

lemma integrable_gauss8 (A u₀ : ℝ) :
    Integrable (fun t : ℝ ↦ A * Real.exp (-((t - u₀) ^ 2 / 8))) := by
  have h := ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).comp_sub_right
    u₀).const_mul A
  refine h.congr (Eventually.of_forall fun t ↦ ?_)
  show A * Real.exp (-(1 / 8) * (t - u₀) ^ 2) = A * Real.exp (-((t - u₀) ^ 2 / 8))
  congr 2
  ring

/-- The bound of T8 is integrable in the momenta. -/
lemma integrable_exp_neg_sum_eucl {d r : ℕ} {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (fun q : Fin r → Fin d → ℝ ↦ Real.exp (-(ρ * ∑ j, eucl (q j)))) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = ρ / ((d : ℝ) + 1) := ⟨_, rfl⟩
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hκ0 : 0 < κ := by
    rw [hκ]
    exact div_pos hρ hd1
  have hκd : (d : ℝ) * κ ≤ ρ := by
    have h1 : (d : ℝ) * κ = ρ * ((d : ℝ) / ((d : ℝ) + 1)) := by
      rw [hκ]
      ring
    have h2 : (d : ℝ) / ((d : ℝ) + 1) ≤ 1 := (div_le_one hd1).mpr (by linarith)
    rw [h1]
    exact mul_le_of_le_one_right hρ.le h2
  have hdom : Integrable (fun q : Fin r → Fin d → ℝ ↦
      ∏ j, ∏ k, Real.exp (-(κ * |q j k|))) :=
    integrable_prod_prod fun j k ↦ integrable_exp_neg_mul_abs hκ0
  have hcont : Continuous (fun q : Fin r → Fin d → ℝ ↦
      Real.exp (-(ρ * ∑ j, eucl (q j)))) := by
    unfold eucl
    fun_prop
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h1 : ∏ j, ∏ k, Real.exp (-(κ * |q j k|)) = Real.exp (∑ j, ∑ k, -(κ * |q j k|)) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun j _ ↦ (Real.exp_sum _ _).symm
  rw [h1]
  refine Real.exp_le_exp.mpr ?_
  have h2 : ∀ j, ∑ k, κ * |q j k| ≤ ρ * eucl (q j) := by
    intro j
    have h3 : ∑ k, κ * |q j k| ≤ ∑ _k : Fin d, κ * eucl (q j) :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (abs_le_eucl (q j) k) hκ0.le
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    have h4 : (d : ℝ) * (κ * eucl (q j)) ≤ ρ * eucl (q j) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hκd (eucl_nonneg _)
    exact h3.trans h4
  have h5 : ∑ j, ∑ k, -(κ * |q j k|) = -(∑ j, ∑ k, κ * |q j k|) := by
    simp only [Finset.sum_neg_distrib]
  rw [h5, Finset.mul_sum]
  exact neg_le_neg (Finset.sum_le_sum fun j _ ↦ h2 j)

/-! ## The tube -/

/-- The tube: the gaps `ζ` and the complex translations `w` with `Re ζ_j > ‖Im w_j‖` in every
gap. -/
def tubeSet (r d : ℕ) : Set ((Fin r → ℂ) × (Fin r → Fin d → ℂ)) :=
  {p | ∀ j, eucl (fun k ↦ (p.2 j k).im) < (p.1 j).re}

lemma isOpen_tubeSet (r d : ℕ) : IsOpen (tubeSet r d) := by
  have h : tubeSet r d = ⋂ j : Fin r, {p : (Fin r → ℂ) × (Fin r → Fin d → ℂ) |
      eucl (fun k ↦ (p.2 j k).im) < (p.1 j).re} := by
    ext p
    simp only [tubeSet, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [h]
  refine isOpen_iInter_of_finite fun j ↦ isOpen_lt ?_ ?_
  · unfold eucl
    fun_prop
  · fun_prop

lemma tubeSet_subset (r d : ℕ) : tubeSet r d ⊆ {p | p.1 ∈ halfN r} :=
  fun p hp j ↦ lt_of_le_of_lt (eucl_nonneg _) (hp j)

/-- Near a point of the tube: one box of T8. -/
lemma tube_box {r d : ℕ} {p₀ p : (Fin r → ℂ) × (Fin r → Fin d → ℂ)} {g₀ δ : ℝ}
    (hg₀ : ∀ j, eucl (fun k ↦ (p₀.2 j k).im) + g₀ ≤ (p₀.1 j).re)
    (hδ1 : δ ≤ 1) (hδg : δ * ((d : ℝ) + 1) ≤ g₀ / 4) (hδ0 : 0 ≤ δ) (hp : dist p p₀ < δ) :
    ∀ j, ‖p.1 j‖ ≤ ‖p₀.1‖ + 1 ∧ eucl (fun k ↦ (p.2 j k).im) + g₀ / 2 ≤ (p.1 j).re := by
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hp
  obtain ⟨hp1, hp2⟩ := hp
  intro j
  have h1 : ‖(p.1 - p₀.1) j‖ ≤ ‖p.1 - p₀.1‖ := norm_le_pi_norm (p.1 - p₀.1) j
  have h2 : |((p.1 - p₀.1) j).re| ≤ ‖(p.1 - p₀.1) j‖ := Complex.abs_re_le_norm _
  have h3 : ((p.1 - p₀.1) j).re = (p.1 j).re - (p₀.1 j).re := by
    rw [Pi.sub_apply, Complex.sub_re]
  rw [h3] at h2
  have h4 := (abs_le.mp h2).1
  have h5 : ‖p.1 j‖ ≤ ‖p.1‖ := norm_le_pi_norm p.1 j
  have h6 : ‖p.1‖ ≤ ‖p₀.1‖ + ‖p.1 - p₀.1‖ := norm_le_insert' _ _
  have him : ∀ k, |(p₀.2 j k).im - (p.2 j k).im| ≤ δ := by
    intro k
    have a1 : ‖(p.2 - p₀.2) j k‖ ≤ ‖(p.2 - p₀.2) j‖ := norm_le_pi_norm ((p.2 - p₀.2) j) k
    have a2 : ‖(p.2 - p₀.2) j‖ ≤ ‖p.2 - p₀.2‖ := norm_le_pi_norm (p.2 - p₀.2) j
    have a3 : |((p.2 - p₀.2) j k).im| ≤ ‖(p.2 - p₀.2) j k‖ := Complex.abs_im_le_norm _
    have a4 : ((p.2 - p₀.2) j k).im = (p.2 j k).im - (p₀.2 j k).im := by
      show ((p.2 j k) - (p₀.2 j k)).im = _
      rw [Complex.sub_im]
    rw [a4] at a3
    rw [abs_sub_comm]
    linarith
  have htri : eucl (fun k ↦ (p.2 j k).im) ≤ eucl (fun k ↦ (p₀.2 j k).im) +
      eucl (fun k ↦ (p₀.2 j k).im - (p.2 j k).im) := eucl_le_add _ _
  have hsm : eucl (fun k ↦ (p₀.2 j k).im - (p.2 j k).im) ≤ (d : ℝ) * δ :=
    eucl_le_card_mul _ him
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hdδ : (d : ℝ) * δ ≤ g₀ / 4 := by nlinarith
  have hδ4 : δ ≤ g₀ / 4 := by nlinarith [mul_nonneg hδ0 hd0]
  have h7 := hg₀ j
  refine ⟨by linarith, ?_⟩
  linarith

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {Gen ι : Type*}

namespace WordSystem

variable {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} {β : ℕ} {d : ℕ} {V : (Fin d → ℝ) → K →L[ℂ] K}
  {τ : (Fin d → ℝ) → ι → ι} {e : ι}

/-! ## The average against the windows at complex points -/

/-- The average of the word against the windows at the momenta `q` and the complex points
`w`. -/
def cwq (S : WordSystem K Gen ι) (τ : (Fin d → ℝ) → ι → ι) (r : ℕ) (a : Fin (r + 1) → ι)
    (ζ : Fin r → ℂ) (w : Fin r → Fin d → ℂ) (q : Fin r → Fin d → ℝ) : K :=
  S.cwf τ r a ζ (fun j ↦ gwc (q j) (w j))

lemma cwq_eq (S : WordSystem K Gen ι) (τ : (Fin d → ℝ) → ι → ι) (r : ℕ) (a : Fin (r + 1) → ι)
    (ζ : Fin r → ℂ) (w : Fin r → Fin d → ℂ) (q : Fin r → Fin d → ℝ) :
    S.cwq τ r a ζ w q =
      S.cwf τ r a ζ (fun j ↦ gw (q j) (fun k ↦ (w j k).re) (fun k ↦ (w j k).im)) := by
  unfold cwq
  congr 1
  funext j
  exact gwc_eq_gw _ _

/-- **T9, the inner integral.** For fixed momenta the average against the windows is
differentiable over `ℂ` in the gaps and the complex points together, on `Re ζ_j > 0`. -/
theorem TubeHyp.differentiableOn_cwq (S : WordSystem K Gen ι) (H : S.TubeHyp ord nu c β V τ e)
    (r : ℕ) (a : Fin (r + 1) → ι) (q : Fin r → Fin d → ℝ) :
    DifferentiableOn ℂ
      (fun p : (Fin r → ℂ) × (Fin r → Fin d → ℂ) ↦ S.cwq τ r a p.1 p.2 q)
      {p | p.1 ∈ halfN r} := by
  have hc0 : 0 ≤ c := by linarith [H.growth.one_le]
  have hopen : IsOpen {p : (Fin r → ℂ) × (Fin r → Fin d → ℂ) | p.1 ∈ halfN r} :=
    (isOpen_halfN r).preimage continuous_fst
  show DifferentiableOn ℂ (fun p : (Fin r → ℂ) × (Fin r → Fin d → ℂ) ↦
    ∫ y : Fin r → Fin d → ℝ, (∏ j, gwc (q j) (p.2 j) (y j)) • S.cw r (trl τ r a y) p.1) _
  refine differentiableOn_integral_findim hopen (fun p hp ↦ ?_) (fun y ↦ ?_) (fun p₀ hp₀ ↦ ?_)
  · exact ((continuous_gwc_y q p.2).smul (H.continuous_cw S r a hp)).aestronglyMeasurable
  · have h1 : Differentiable ℂ (fun p : (Fin r → ℂ) × (Fin r → Fin d → ℂ) ↦
        ∏ j, gwc (q j) (p.2 j) (y j)) := (differentiable_gwc_prod q y).comp differentiable_snd
    have h2 : DifferentiableOn ℂ (fun p : (Fin r → ℂ) × (Fin r → Fin d → ℂ) ↦
        S.cw r (trl τ r a y) p.1) {p | p.1 ∈ halfN r} :=
      (S.differentiableOn_cw H.laws H.adj H.symm H.growth r (trl τ r a y)).comp
        differentiable_fst.differentiableOn (fun p hp ↦ hp)
    exact h1.differentiableOn.smul h2
  · obtain ⟨ρ₀, hρ₀, hρ₀le⟩ := exists_pos_le_of_forall_pos r (fun j ↦ (p₀.1 j).re) hp₀
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min 1 (ρ₀ / 2) := ⟨_, rfl⟩
    have hδ0 : 0 < δ := by
      rw [hδ]
      exact lt_min one_pos (half_pos hρ₀)
    have hδ1 : δ ≤ 1 := by
      rw [hδ]
      exact min_le_left _ _
    have hδρ : δ ≤ ρ₀ / 2 := by
      rw [hδ]
      exact min_le_right _ _
    obtain ⟨B, hB⟩ : ∃ B : ℝ, B =
        boxBd c β (‖p₀.1‖ + 1) (ρ₀ / 2) r (∑ j, ord (a j)) * ∏ j, nu (a j) := ⟨_, rfl⟩
    refine ⟨Metric.ball p₀ δ, Metric.ball_mem_nhds _ hδ0,
      fun y ↦ (∏ j, ∏ k, (gwA (q j k) (p₀.2 j k) *
        Real.exp (-((y j k - (p₀.2 j k).re) ^ 2 / 8)))) * B,
      (integrable_prod_prod fun j k ↦ integrable_gauss8 _ _).mul_const B, fun p hp y ↦ ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hp
    obtain ⟨hp1, hp2⟩ := hp
    have hbox : ∀ j, ‖p.1 j‖ ≤ ‖p₀.1‖ + 1 ∧ ρ₀ / 2 ≤ (p.1 j).re := by
      intro j
      have h1 : ‖(p.1 - p₀.1) j‖ ≤ ‖p.1 - p₀.1‖ := norm_le_pi_norm (p.1 - p₀.1) j
      have h2 : |((p.1 - p₀.1) j).re| ≤ ‖(p.1 - p₀.1) j‖ := Complex.abs_re_le_norm _
      have h3 : ((p.1 - p₀.1) j).re = (p.1 j).re - (p₀.1 j).re := by
        rw [Pi.sub_apply, Complex.sub_re]
      rw [h3] at h2
      have h4 := (abs_le.mp h2).1
      have h5 : ‖p.1 j‖ ≤ ‖p.1‖ := norm_le_pi_norm p.1 j
      have h6 : ‖p.1‖ ≤ ‖p₀.1‖ + ‖p.1 - p₀.1‖ := norm_le_insert' _ _
      have h7 : ρ₀ ≤ (p₀.1 j).re := hρ₀le j
      refine ⟨by linarith, by linarith⟩
    have hmem : p.1 ∈ halfN r := fun j ↦ lt_of_lt_of_le (half_pos hρ₀) (hbox j).2
    have hcw : ‖S.cw r (trl τ r a y) p.1‖ ≤ B := by
      rw [hB]
      exact (H.norm_cw_le S r a y hmem).trans
        (cwBd_le_boxBd β hc0 H.growth.nu_nonneg (half_pos hρ₀) r a hbox)
    have hwin := norm_gwc_prod_le q (w := p.2) (w₀ := p₀.2) (hp2.le.trans hδ1) y
    rw [norm_smul]
    exact mul_le_mul hwin hcw (norm_nonneg _)
      (Finset.prod_nonneg fun j _ ↦ Finset.prod_nonneg fun k _ ↦
        mul_nonneg (gwA_nonneg _ _) (Real.exp_pos _).le)

/-- The average against the windows is measurable in the momenta. -/
lemma TubeHyp.stronglyMeasurable_cwq (S : WordSystem K Gen ι) (H : S.TubeHyp ord nu c β V τ e)
    (r : ℕ) (a : Fin (r + 1) → ι) {ζ : Fin r → ℂ} (hζ : ζ ∈ halfN r)
    (w : Fin r → Fin d → ℂ) :
    StronglyMeasurable (fun q : Fin r → Fin d → ℝ ↦ S.cwq τ r a ζ w q) := by
  have hc : Continuous (fun z : (Fin r → Fin d → ℝ) × (Fin r → Fin d → ℝ) ↦
      (∏ j, gwc (z.1 j) (w j) (z.2 j)) • S.cw r (trl τ r a z.2) ζ) :=
    (continuous_gwc_prod w).smul ((H.continuous_cw S r a hζ).comp continuous_snd)
  exact hc.stronglyMeasurable.integral_prod_right'

/-! ## The tube function -/

/-- The constant of the tube, `π^(-(r d)/2)`. -/
def tubeC (r d : ℕ) : ℝ := ((Real.sqrt Real.pi)⁻¹) ^ (r * d)

lemma tubeC_nonneg (r d : ℕ) : 0 ≤ tubeC r d := by
  unfold tubeC
  positivity

/-- **THE TUBE FUNCTION**: the integral over the momenta of the averages against the windows at
the complex points `w`. -/
def cwTube (S : WordSystem K Gen ι) (τ : (Fin d → ℝ) → ι → ι) (r : ℕ) (a : Fin (r + 1) → ι)
    (ζ : Fin r → ℂ) (w : Fin r → Fin d → ℂ) : K :=
  ((tubeC r d : ℝ) : ℂ) • ∫ q : Fin r → Fin d → ℝ, S.cwq τ r a ζ w q

/-- **T9, FIRST CLAUSE.** The tube function is differentiable over `ℂ` in the gaps and the
complex translations together, on the tube. -/
theorem TubeHyp.differentiableOn_cwTube (S : WordSystem K Gen ι)
    (H : S.TubeHyp ord nu c β V τ e) (hcone : ConeDecay S.T V) (r : ℕ)
    (a : Fin (r + 1) → ι) :
    DifferentiableOn ℂ
      (fun p : (Fin r → ℂ) × (Fin r → Fin d → ℂ) ↦ S.cwTube τ r a p.1 p.2) (tubeSet r d) := by
  have hint : DifferentiableOn ℂ (fun p : (Fin r → ℂ) × (Fin r → Fin d → ℂ) ↦
      ∫ q : Fin r → Fin d → ℝ, S.cwq τ r a p.1 p.2 q) (tubeSet r d) := by
    refine differentiableOn_integral_findim (isOpen_tubeSet r d) (fun p hp ↦ ?_) (fun q ↦ ?_)
      (fun p₀ hp₀ ↦ ?_)
    · exact (H.stronglyMeasurable_cwq S r a (tubeSet_subset r d hp) p.2).aestronglyMeasurable
    · exact (H.differentiableOn_cwq S r a q).mono (tubeSet_subset r d)
    · obtain ⟨g₀, hg₀, hg₀le⟩ := exists_pos_le_of_forall_pos r
        (fun j ↦ (p₀.1 j).re - eucl (fun k ↦ (p₀.2 j k).im)) (fun j ↦ sub_pos.mpr (hp₀ j))
      have hg₀' : ∀ j, eucl (fun k ↦ (p₀.2 j k).im) + g₀ ≤ (p₀.1 j).re := by
        intro j
        have h : g₀ ≤ (p₀.1 j).re - eucl (fun k ↦ (p₀.2 j k).im) := hg₀le j
        linarith
      obtain ⟨ρ, hρ, C, hCm, hC1, hdec⟩ := H.cwf_decay S hcone (half_pos hg₀)
        (Z := ‖p₀.1‖ + 1) (by positivity) r
      have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min 1 (g₀ / (4 * ((d : ℝ) + 1))) := ⟨_, rfl⟩
      have hδ0 : 0 < δ := by
        rw [hδ]
        exact lt_min one_pos (by positivity)
      have hδ1 : δ ≤ 1 := by
        rw [hδ]
        exact min_le_left _ _
      have hδg : δ * ((d : ℝ) + 1) ≤ g₀ / 4 := by
        have h1 : δ ≤ g₀ / (4 * ((d : ℝ) + 1)) := by
          rw [hδ]
          exact min_le_right _ _
        calc δ * ((d : ℝ) + 1) ≤ g₀ / (4 * ((d : ℝ) + 1)) * ((d : ℝ) + 1) :=
              mul_le_mul_of_nonneg_right h1 hd1.le
          _ = g₀ / 4 := by field_simp
      refine ⟨Metric.ball p₀ δ, Metric.ball_mem_nhds _ hδ0,
        fun q ↦ C (∑ j, ord (a j)) * (∏ j, nu (a j)) * Real.exp (-(ρ * ∑ j, eucl (q j))),
        (integrable_exp_neg_sum_eucl hρ).const_mul _, fun p hp q ↦ ?_⟩
      have hbox := tube_box hg₀' hδ1 hδg hδ0.le (Metric.mem_ball.mp hp)
      exact (congrArg norm (S.cwq_eq τ r a p.1 p.2 q)).trans_le
        (hdec a p.1 q (fun j k ↦ (p.2 j k).re) (fun j k ↦ (p.2 j k).im) hbox)
  exact hint.const_smul _

/-- **T9, THIRD CLAUSE.** The bound of the tube function on a box. -/
theorem TubeHyp.norm_cwTube_le (S : WordSystem K Gen ι) (H : S.TubeHyp ord nu c β V τ e)
    (hcone : ConeDecay S.T V) {g Z : ℝ} (hg : 0 < g) (hZ : 0 ≤ Z) (r : ℕ) :
    ∃ C' : ℕ → ℝ, Monotone C' ∧ ∀ (a : Fin (r + 1) → ι) (ζ : Fin r → ℂ)
      (w : Fin r → Fin d → ℂ),
        (∀ j, ‖ζ j‖ ≤ Z ∧ eucl (fun k ↦ (w j k).im) + g ≤ (ζ j).re) →
          ‖S.cwTube τ r a ζ w‖ ≤ C' (∑ j, ord (a j)) * ∏ j, nu (a j) := by
  obtain ⟨ρ, hρ, C, hCm, hC1, hdec⟩ := H.cwf_decay S hcone hg hZ r
  obtain ⟨I, hI⟩ : ∃ I : ℝ,
      I = ∫ q : Fin r → Fin d → ℝ, Real.exp (-(ρ * ∑ j, eucl (q j))) := ⟨_, rfl⟩
  have hI0 : 0 ≤ I := by
    rw [hI]
    exact integral_nonneg fun q ↦ (Real.exp_pos _).le
  refine ⟨fun o ↦ tubeC r d * (C o * I), fun o o' h ↦ ?_, fun a ζ w hbox ↦ ?_⟩
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hCm h) hI0) (tubeC_nonneg r d)
  · have hb : ∀ q : Fin r → Fin d → ℝ, ‖S.cwq τ r a ζ w q‖ ≤
        C (∑ j, ord (a j)) * (∏ j, nu (a j)) * Real.exp (-(ρ * ∑ j, eucl (q j))) := fun q ↦
      (congrArg norm (S.cwq_eq τ r a ζ w q)).trans_le
        (hdec a ζ q (fun j k ↦ (w j k).re) (fun j k ↦ (w j k).im) hbox)
    have h1 : ‖∫ q : Fin r → Fin d → ℝ, S.cwq τ r a ζ w q‖ ≤
        ∫ q : Fin r → Fin d → ℝ, C (∑ j, ord (a j)) * (∏ j, nu (a j)) *
          Real.exp (-(ρ * ∑ j, eucl (q j))) :=
      norm_integral_le_of_norm_le ((integrable_exp_neg_sum_eucl hρ).const_mul _)
        (Eventually.of_forall hb)
    rw [integral_const_mul, ← hI] at h1
    unfold cwTube
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tubeC_nonneg r d)]
    calc tubeC r d * ‖∫ q : Fin r → Fin d → ℝ, S.cwq τ r a ζ w q‖
        ≤ tubeC r d * (C (∑ j, ord (a j)) * (∏ j, nu (a j)) * I) :=
          mul_le_mul_of_nonneg_left h1 (tubeC_nonneg r d)
      _ = tubeC r d * (C (∑ j, ord (a j)) * I) * ∏ j, nu (a j) := by ring

end WordSystem

end

end Aperanton.MellinGap
