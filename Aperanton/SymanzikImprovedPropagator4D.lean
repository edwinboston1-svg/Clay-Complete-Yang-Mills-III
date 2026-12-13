module

public import Aperanton.Hurwitz24CellSphericalDesign
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# 4D Lattice Propagator Coercivity, Harmonic Defect, and Symanzik `O(a^4)` Improvement

Serves Pillar I.2 of `DOCS/III-TETRASTYLON-...-PREREGISTRATION.md` (commit `bb5988087a`).
Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.flexible false
set_option linter.unusedSimpArgs false

open Finset Matrix Set Aperanton.Hurwitz24CellSphericalDesign

namespace Aperanton.SymanzikImprovedPropagator4D

@[expose] public noncomputable section
/-! ## Section 1. Non-Asymptotic Enclosures for `sin^2 θ` and `sin^2 θ + (1/3) sin^4 θ` -/

lemma cos_le_quartic_nonneg {u : ℝ} (hu : 0 ≤ u) :
    Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hdf : ∀ t : ℝ, HasDerivAt f (-t + t ^ 3 / 6 + Real.sin t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s ^ 2 / 2) (0 - 2 * t ^ 1 / 2) t :=
      (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 24) (4 * t ^ 3 / 24) t :=
      (hasDerivAt_pow 4 t).div_const 24
    have h3 : HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos t
    convert (h1.add h2).sub h3 using 1
    ring
  have hcont : ContinuousOn f (Ici 0) :=
    (fun t _ ↦ (hdf t).continuousAt.continuousWithinAt)
  have hdiff : DifferentiableOn ℝ f (interior (Ici 0)) :=
    fun t _ ↦ (hdf t).differentiableAt.differentiableWithinAt
  have hd_nn : ∀ t ∈ interior (Ici 0), 0 ≤ deriv f t := by
    intro t ht
    rw [interior_Ici] at ht
    rw [(hdf t).deriv]
    linarith [Real.sin_gt_sub_cube ht]
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff hd_nn
  have h0 : f 0 ≤ f u := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  simp only [f, Real.cos_zero] at h0
  linarith

lemma sin_le_quintic_nonneg {u : ℝ} (hu : 0 ≤ u) :
    Real.sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 := by
  let f : ℝ → ℝ := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t
  have hdf : ∀ t : ℝ, HasDerivAt f (1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 6) (1 - 3 * t ^ 2 / 6) t :=
      (hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 5 / 120) (5 * t ^ 4 / 120) t :=
      (hasDerivAt_pow 5 t).div_const 120
    have h3 : HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin t
    convert (h1.add h2).sub h3 using 1
    ring
  have hcont : ContinuousOn f (Ici 0) :=
    (fun t _ ↦ (hdf t).continuousAt.continuousWithinAt)
  have hdiff : DifferentiableOn ℝ f (interior (Ici 0)) :=
    fun t _ ↦ (hdf t).differentiableAt.differentiableWithinAt
  have hd_nn : ∀ t ∈ interior (Ici 0), 0 ≤ deriv f t := by
    intro t ht
    rw [interior_Ici] at ht
    rw [(hdf t).deriv]
    linarith [cos_le_quartic_nonneg (le_of_lt ht)]
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff hd_nn
  have h0 : f 0 ≤ f u := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  simp only [f, Real.sin_zero] at h0
  linarith

lemma sextic_le_cos_nonneg {u : ℝ} (hu : 0 ≤ u) :
    1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 ≤ Real.cos u := by
  let f : ℝ → ℝ := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
  have hdf : ∀ t : ℝ, HasDerivAt f (t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t) t := by
    intro t
    have h0 : HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos t
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s ^ 2 / 2) (0 - 2 * t ^ 1 / 2) t :=
      (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 24 - s ^ 6 / 720)
        (4 * t ^ 3 / 24 - 6 * t ^ 5 / 720) t :=
      ((hasDerivAt_pow 4 t).div_const 24).sub ((hasDerivAt_pow 6 t).div_const 720)
    have hpoly : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)
        ((0 - 2 * t ^ 1 / 2) + (4 * t ^ 3 / 24 - 6 * t ^ 5 / 720)) t := by
      convert h1.add h2 using 1
      ext s
      simp only [Pi.add_apply]
      ring
    convert h0.sub hpoly using 1
    ring
  have hcont : ContinuousOn f (Ici 0) :=
    (fun t _ ↦ (hdf t).continuousAt.continuousWithinAt)
  have hdiff : DifferentiableOn ℝ f (interior (Ici 0)) :=
    fun t _ ↦ (hdf t).differentiableAt.differentiableWithinAt
  have hd_nn : ∀ t ∈ interior (Ici 0), 0 ≤ deriv f t := by
    intro t ht
    rw [interior_Ici] at ht
    rw [(hdf t).deriv]
    linarith [sin_le_quintic_nonneg (le_of_lt ht)]
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff hd_nn
  have h0 : f 0 ≤ f u := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  simp only [f, Real.cos_zero] at h0
  linarith

/-- **Global Quartic-Sextic Enclosure for `sin^2 θ` (`sin_sq_quartic_sextic_enclosure`):**
    For EVERY `θ : ℝ`,
    `θ^2 - (1 / 3) * θ^4 ≤ sin^2 θ ≤ θ^2 - (1 / 3) * θ^4 + (2 / 45) * θ^6`. -/
theorem sin_sq_quartic_sextic_enclosure (θ : ℝ) :
    θ ^ 2 - (1 / 3 : ℝ) * θ ^ 4 ≤ Real.sin θ ^ 2 ∧
    Real.sin θ ^ 2 ≤ θ ^ 2 - (1 / 3 : ℝ) * θ ^ 4 + (2 / 45 : ℝ) * θ ^ 6 := by
  have hu : 0 ≤ 2 * |θ| := by positivity
  have hcos_hi := cos_le_quartic_nonneg hu
  have hcos_lo := sextic_le_cos_nonneg hu
  have hsin_abs : Real.sin θ ^ 2 = Real.sin |θ| ^ 2 := by
    rcases le_total 0 θ with hθ | hθ
    · rw [abs_of_nonneg hθ]
    · rw [abs_of_nonpos hθ, Real.sin_neg, neg_sq]
  have hhalf : Real.sin |θ| ^ 2 = 1 / 2 - Real.cos (2 * |θ|) / 2 :=
    Real.sin_sq_eq_half_sub |θ|
  have habs2 : |θ| ^ 2 = θ ^ 2 := sq_abs θ
  have habs4 : |θ| ^ 4 = θ ^ 4 := by
    calc |θ| ^ 4 = (|θ| ^ 2) ^ 2 := by ring
      _ = (θ ^ 2) ^ 2 := by rw [habs2]
      _ = θ ^ 4 := by ring
  have habs6 : |θ| ^ 6 = θ ^ 6 := by
    calc |θ| ^ 6 = (|θ| ^ 2) ^ 3 := by ring
      _ = (θ ^ 2) ^ 3 := by rw [habs2]
      _ = θ ^ 6 := by ring
  have hp2 : (2 * |θ|) ^ 2 = 4 * θ ^ 2 := by rw [mul_pow, habs2]; ring
  have hp4 : (2 * |θ|) ^ 4 = 16 * θ ^ 4 := by rw [mul_pow, habs4]; ring
  have hp6 : (2 * |θ|) ^ 6 = 64 * θ ^ 6 := by rw [mul_pow, habs6]; ring
  rw [hp2, hp4] at hcos_hi
  rw [hp2, hp4, hp6] at hcos_lo
  rw [hsin_abs, hhalf]
  constructor <;> linarith

/-- **Symanzik `sin^4` Quartic Cancellation (`sin_sq_symanzik_quartic_cancel`):**
    Adding `(1 / 3) * sin^4 θ` cancels the `O(θ^4)` term identically for EVERY `θ : ℝ`:
    `θ^2 - (2 / 9) * θ^6 ≤ sin^2 θ + (1 / 3) * sin^4 θ ≤ θ^2 + (2 / 45) * θ^6`. -/
theorem sin_sq_symanzik_quartic_cancel (θ : ℝ) :
    θ ^ 2 - (2 / 9 : ℝ) * θ ^ 6 ≤ Real.sin θ ^ 2 + (1 / 3 : ℝ) * Real.sin θ ^ 4 ∧
    Real.sin θ ^ 2 + (1 / 3 : ℝ) * Real.sin θ ^ 4 ≤ θ ^ 2 + (2 / 45 : ℝ) * θ ^ 6 ∧
    |Real.sin θ ^ 2 + (1 / 3 : ℝ) * Real.sin θ ^ 4 - θ ^ 2| ≤ (2 / 9 : ℝ) * θ ^ 6 := by
  obtain ⟨hlo, hhi⟩ := sin_sq_quartic_sextic_enclosure θ
  have hsq_le : Real.sin θ ^ 2 ≤ θ ^ 2 := Real.sin_sq_le_sq
  have hsin4_le : Real.sin θ ^ 4 ≤ θ ^ 4 := by
    calc Real.sin θ ^ 4 = (Real.sin θ ^ 2) ^ 2 := by ring
      _ ≤ (θ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsq_le 2
      _ = θ ^ 4 := by ring
  have hupper : Real.sin θ ^ 2 + (1 / 3 : ℝ) * Real.sin θ ^ 4 ≤
      θ ^ 2 + (2 / 45 : ℝ) * θ ^ 6 := by
    linarith
  have hlower : θ ^ 2 - (2 / 9 : ℝ) * θ ^ 6 ≤
      Real.sin θ ^ 2 + (1 / 3 : ℝ) * Real.sin θ ^ 4 := by
    rcases le_or_gt (θ ^ 2) 3 with hsmall | hbig
    · have hq_nn : 0 ≤ θ ^ 2 - (1 / 3 : ℝ) * θ ^ 4 := by
        have hid : θ ^ 2 - (1 / 3 : ℝ) * θ ^ 4 = (θ ^ 2 / 3) * (3 - θ ^ 2) := by ring
        rw [hid]
        exact mul_nonneg (by positivity) (by linarith)
      have hsin4_ge : (θ ^ 2 - (1 / 3 : ℝ) * θ ^ 4) ^ 2 ≤ Real.sin θ ^ 4 := by
        calc (θ ^ 2 - (1 / 3 : ℝ) * θ ^ 4) ^ 2
            ≤ (Real.sin θ ^ 2) ^ 2 := pow_le_pow_left₀ hq_nn hlo 2
          _ = Real.sin θ ^ 4 := by ring
      have hexp : (θ ^ 2 - (1 / 3 : ℝ) * θ ^ 4) ^ 2 =
          θ ^ 4 - (2 / 3 : ℝ) * θ ^ 6 + (1 / 9 : ℝ) * θ ^ 8 := by ring
      have h8_nn : 0 ≤ θ ^ 8 := by positivity
      linarith [hlo, hsin4_ge, hexp, h8_nn]
    · have h6 : (9 : ℝ) * θ ^ 2 ≤ θ ^ 6 := by
        have h4 : (9 : ℝ) ≤ θ ^ 4 := by
          calc (9 : ℝ) = 3 ^ 2 := by norm_num
            _ ≤ (θ ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hbig.le 2
            _ = θ ^ 4 := by ring
        calc (9 : ℝ) * θ ^ 2 ≤ θ ^ 4 * θ ^ 2 :=
              mul_le_mul_of_nonneg_right h4 (sq_nonneg θ)
          _ = θ ^ 6 := by ring
      have hnn_rhs : 0 ≤ Real.sin θ ^ 2 + (1 / 3 : ℝ) * Real.sin θ ^ 4 := by positivity
      have hθ2_nn : 0 ≤ θ ^ 2 := sq_nonneg θ
      linarith [h6, hnn_rhs, hθ2_nn]
  have h6_nn : 0 ≤ θ ^ 6 := by positivity
  refine ⟨hlower, hupper,
    abs_le.mpr ⟨by linarith [hlower, h6_nn], by linarith [hupper, h6_nn]⟩⟩

/-! ## Section 2. 4D Wilson Lattice Laplacian Coercivity and Harmonic Decomposition -/

/-- Standard 4D Wilson lattice Laplacian symbol
    `Δ̂_a(p) = ∑_{μ=0}^3 (4 / a^2) sin^2(a p_μ / 2)`. -/
def latLaplacian4 (a : ℝ) (p : Euclid4) : ℝ :=
  ∑ μ : Fin 4, (4 / a ^ 2) * Real.sin (a * p μ / 2) ^ 2

/-- Symanzik tree-level `sin^4`-improved 4D lattice Laplacian symbol:
    `Δ̂_{a,imp}(p) = ∑_{μ=0}^3 ((4 / a^2) sin^2(a p_μ / 2) +`
    `(4 / (3 a^2)) sin^4(a p_μ / 2))`. -/
def latLaplacian4Imp (a : ℝ) (p : Euclid4) : ℝ :=
  ∑ μ : Fin 4,
    ((4 / a ^ 2) * Real.sin (a * p μ / 2) ^ 2 +
      (4 / (3 * a ^ 2)) * Real.sin (a * p μ / 2) ^ 4)

/-- **4D Brillouin-Zone Propagator Coercivity (`latLaplacian4_brillouin_coercive`):**
    Across the entire 4D Brillouin zone `[-π / a, π / a]^4` (`a > 0`),
    `(4 / π^2) * ‖p‖^2 ≤ Δ̂_a(p) ≤ ‖p‖^2`. -/
theorem latLaplacian4_brillouin_coercive {a : ℝ} (ha : 0 < a) (p : Euclid4)
    (hbz : ∀ μ : Fin 4, |p μ| ≤ Real.pi / a) :
    (4 / Real.pi ^ 2) * normSq4 p ≤ latLaplacian4 a p ∧
    latLaplacian4 a p ≤ normSq4 p := by
  unfold latLaplacian4 normSq4
  rw [Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun μ _ ↦ ?_
    have hθ_le : |a * p μ / 2| ≤ Real.pi / 2 := by
      have habs : |a * p μ / 2| = a * |p μ| / 2 := by
        rw [abs_div, abs_mul, abs_of_pos ha, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [habs]
      have hm := mul_le_mul_of_nonneg_left (hbz μ) ha.le
      have hap : a * (Real.pi / a) = Real.pi := mul_div_cancel₀ Real.pi ha.ne'
      rw [hap] at hm
      linarith
    have hjord := Real.mul_abs_le_abs_sin hθ_le
    have hnn_lhs : 0 ≤ 2 / Real.pi * |a * p μ / 2| :=
      mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le) (abs_nonneg _)
    have hsq := pow_le_pow_left₀ hnn_lhs hjord 2
    rw [sq_abs] at hsq
    have hlhs_eq : (4 / a ^ 2) * (2 / Real.pi * |a * p μ / 2|) ^ 2 =
        (4 / Real.pi ^ 2) * (p μ) ^ 2 := by
      rw [mul_pow, sq_abs]
      field_simp [ha.ne', Real.pi_pos.ne']
    rw [← hlhs_eq]
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  · refine Finset.sum_le_sum fun μ _ ↦ ?_
    have hsq : Real.sin (a * p μ / 2) ^ 2 ≤ (a * p μ / 2) ^ 2 := Real.sin_sq_le_sq
    have hrhs_eq : (4 / a ^ 2) * (a * p μ / 2) ^ 2 = (p μ) ^ 2 := by
      field_simp [ha.ne']
      ring
    rw [← hrhs_eq]
    exact mul_le_mul_of_nonneg_left hsq (by positivity)

/-- **Global Sharpness of the Brillouin-Zone Coercivity Constant
    (`latLaplacian4_brillouin_corner_sharp`):**
    At the 4D Brillouin-zone corner `p_BZ = (π / a, π / a, π / a, π / a)` (`a > 0`), both
    `Δ̂_a(p_BZ)` and `(4 / π^2) ‖p_BZ‖^2` equal `16 / a^2`, and
    `3 * Δ̂_{a,imp}(p_BZ) = 64 / a^2`. -/
theorem latLaplacian4_brillouin_corner_sharp {a : ℝ} (ha : 0 < a) :
    let p_bz : Euclid4 := fun _ ↦ Real.pi / a
    (∀ μ : Fin 4, |p_bz μ| ≤ Real.pi / a) ∧
    latLaplacian4 a p_bz = 16 / a ^ 2 ∧
    (4 / Real.pi ^ 2) * normSq4 p_bz = 16 / a ^ 2 ∧
    3 * latLaplacian4Imp a p_bz = 64 / a ^ 2 := by
  intro p_bz
  have harg : a * (Real.pi / a) / 2 = Real.pi / 2 := by
    rw [mul_div_cancel₀ Real.pi ha.ne']
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro μ
    dsimp only [p_bz]
    rw [abs_of_pos (div_pos Real.pi_pos ha)]
  · simp only [latLaplacian4, p_bz, Fin.sum_univ_four, harg, Real.sin_pi_div_two]
    ring
  · simp only [normSq4, p_bz, Fin.sum_univ_four]
    field_simp [ha.ne', Real.pi_pos.ne']
    ring
  · simp only [latLaplacian4Imp, p_bz, Fin.sum_univ_four, harg, Real.sin_pi_div_two]
    field_simp [ha.ne']
    ring

/-- **Exact Harmonic-Anisotropy Decomposition (`latLaplacian4_harmonic_decomposition`):**
    Connects Pillar I (`quarticHarmonic4`) and Pillar II (`latLaplacian4`):
    `0 ≤ Δ̂_a(p) - (‖p‖^2 - (a^2 / 24) ‖p‖^4 - (a^2 / 12) Q_4(p))`
    `≤ (a^4 / 360) ∑_μ p_μ^6`,
    proving `-(a^2 / 12) * Q_4(p)` is the exact leading `O(a^2)` rotational-breaking artifact. -/
theorem latLaplacian4_harmonic_decomposition {a : ℝ} (ha : a ≠ 0) (p : Euclid4) :
    0 ≤ latLaplacian4 a p -
      (normSq4 p - (a ^ 2 / 24) * (normSq4 p) ^ 2 - (a ^ 2 / 12) * quarticHarmonic4 p) ∧
    latLaplacian4 a p -
      (normSq4 p - (a ^ 2 / 24) * (normSq4 p) ^ 2 - (a ^ 2 / 12) * quarticHarmonic4 p) ≤
      (a ^ 4 / 360) * (∑ μ : Fin 4, (p μ) ^ 6) := by
  have hjet : normSq4 p - (a ^ 2 / 24) * (normSq4 p) ^ 2 - (a ^ 2 / 12) * quarticHarmonic4 p =
      ∑ μ : Fin 4, ((p μ) ^ 2 - (a ^ 2 / 12) * (p μ) ^ 4) := by
    unfold quarticHarmonic4 normSq4
    simp only [Fin.sum_univ_four]
    ring
  rw [hjet]
  unfold latLaplacian4
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ μ : Fin 4,
      0 ≤ (4 / a ^ 2) * Real.sin (a * p μ / 2) ^ 2 -
        ((p μ) ^ 2 - (a ^ 2 / 12) * (p μ) ^ 4) ∧
      (4 / a ^ 2) * Real.sin (a * p μ / 2) ^ 2 -
        ((p μ) ^ 2 - (a ^ 2 / 12) * (p μ) ^ 4) ≤
        (a ^ 4 / 360) * (p μ) ^ 6 := by
    intro μ
    obtain ⟨hlo, hhi⟩ := sin_sq_quartic_sextic_enclosure (a * p μ / 2)
    have hc_pos : 0 < 4 / a ^ 2 := div_pos (by norm_num) (sq_pos_of_ne_zero ha)
    have hm_lo := mul_le_mul_of_nonneg_left hlo hc_pos.le
    have hm_hi := mul_le_mul_of_nonneg_left hhi hc_pos.le
    have hid_lo : (4 / a ^ 2) * ((a * p μ / 2) ^ 2 - (1 / 3 : ℝ) * (a * p μ / 2) ^ 4) =
        (p μ) ^ 2 - (a ^ 2 / 12) * (p μ) ^ 4 := by
      field_simp [ha]
      ring
    have hid_hi : (4 / a ^ 2) *
        ((a * p μ / 2) ^ 2 - (1 / 3 : ℝ) * (a * p μ / 2) ^ 4 +
          (2 / 45 : ℝ) * (a * p μ / 2) ^ 6) =
        ((p μ) ^ 2 - (a ^ 2 / 12) * (p μ) ^ 4) + (a ^ 4 / 360) * (p μ) ^ 6 := by
      field_simp [ha]
      ring
    rw [hid_lo] at hm_lo
    rw [hid_hi] at hm_hi
    exact ⟨by linarith, by linarith⟩
  refine ⟨Finset.sum_nonneg fun μ _ ↦ (hterm μ).1, ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun μ _ ↦ (hterm μ).2

lemma sum_fourth_le_normSq4_sq (p : Euclid4) :
    (∑ μ : Fin 4, (p μ) ^ 4) ≤ (normSq4 p) ^ 2 := by
  simp only [normSq4, Fin.sum_univ_four]
  have h01 : 0 ≤ (p 0) ^ 2 * (p 1) ^ 2 := by positivity
  have h02 : 0 ≤ (p 0) ^ 2 * (p 2) ^ 2 := by positivity
  have h03 : 0 ≤ (p 0) ^ 2 * (p 3) ^ 2 := by positivity
  have h12 : 0 ≤ (p 1) ^ 2 * (p 2) ^ 2 := by positivity
  have h13 : 0 ≤ (p 1) ^ 2 * (p 3) ^ 2 := by positivity
  have h23 : 0 ≤ (p 2) ^ 2 * (p 3) ^ 2 := by positivity
  linarith [h01, h02, h03, h12, h13, h23]

lemma sum_sixth_le_normSq4_cube (p : Euclid4) :
    (∑ μ : Fin 4, (p μ) ^ 6) ≤ (normSq4 p) ^ 3 := by
  have hle : ∀ μ : Fin 4, (p μ) ^ 2 ≤ normSq4 p := by
    intro μ
    unfold normSq4
    exact Finset.single_le_sum (fun ν _ ↦ sq_nonneg (p ν)) (Finset.mem_univ μ)
  calc ∑ μ : Fin 4, (p μ) ^ 6
      = ∑ μ : Fin 4, (p μ) ^ 4 * (p μ) ^ 2 := by
          refine Finset.sum_congr rfl fun μ _ ↦ by ring
    _ ≤ ∑ μ : Fin 4, (p μ) ^ 4 * normSq4 p := by
          refine Finset.sum_le_sum fun μ _ ↦
            mul_le_mul_of_nonneg_left (hle μ) (by positivity)
    _ = (∑ μ : Fin 4, (p μ) ^ 4) * normSq4 p := (Finset.sum_mul _ _ _).symm
    _ ≤ (normSq4 p) ^ 2 * normSq4 p :=
          mul_le_mul_of_nonneg_right (sum_fourth_le_normSq4_sq p)
            (Finset.sum_nonneg fun ν _ ↦ sq_nonneg (p ν))
    _ = (normSq4 p) ^ 3 := by ring

/-- **Global Continuum Defect Bound (`latLaplacian4_continuum_defect`):**
    For every `a ≠ 0` and `p ∈ ℝ^4`,
    `0 ≤ ‖p‖^2 - Δ̂_a(p) ≤ (a^2 / 12) * ‖p‖^4`. -/
theorem latLaplacian4_continuum_defect {a : ℝ} (ha : a ≠ 0) (p : Euclid4) :
    0 ≤ normSq4 p - latLaplacian4 a p ∧
    normSq4 p - latLaplacian4 a p ≤ (a ^ 2 / 12) * (∑ μ : Fin 4, (p μ) ^ 4) ∧
    |latLaplacian4 a p - normSq4 p| ≤ (a ^ 2 / 12) * (normSq4 p) ^ 2 := by
  have hupper_le : latLaplacian4 a p ≤ normSq4 p := by
    unfold latLaplacian4 normSq4
    refine Finset.sum_le_sum fun μ _ ↦ ?_
    have hsq : Real.sin (a * p μ / 2) ^ 2 ≤ (a * p μ / 2) ^ 2 := Real.sin_sq_le_sq
    have heq : (4 / a ^ 2) * (a * p μ / 2) ^ 2 = (p μ) ^ 2 := by field_simp [ha]; ring
    rw [← heq]
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have hdecomp := (latLaplacian4_harmonic_decomposition ha p).1
  have hjet : normSq4 p - (a ^ 2 / 24) * (normSq4 p) ^ 2 - (a ^ 2 / 12) * quarticHarmonic4 p =
      normSq4 p - (a ^ 2 / 12) * (∑ μ : Fin 4, (p μ) ^ 4) := by
    unfold quarticHarmonic4 normSq4
    simp only [Fin.sum_univ_four]
    ring
  rw [hjet] at hdecomp
  have hdiff_le :
      normSq4 p - latLaplacian4 a p ≤ (a ^ 2 / 12) * (∑ μ : Fin 4, (p μ) ^ 4) := by
    linarith
  have hdiff_norm : normSq4 p - latLaplacian4 a p ≤ (a ^ 2 / 12) * (normSq4 p) ^ 2 :=
    le_trans hdiff_le (mul_le_mul_of_nonneg_left (sum_fourth_le_normSq4_sq p) (by positivity))
  refine ⟨by linarith, hdiff_le, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- **`O(4)` Rotational Anisotropy Bound (`latLaplacian4_o4_anisotropy_bound`):**
    For every `a ≠ 0`, orthogonal `4 × 4` matrix `R` (`Rᵀ * R = 1`), and `p ∈ ℝ^4`,
    `|Δ̂_a(R *ᵥ p) - Δ̂_a(p)| ≤ (a^2 / 12) * ‖p‖^4`. -/
theorem latLaplacian4_o4_anisotropy_bound {a : ℝ} (ha : a ≠ 0)
    {R : Matrix (Fin 4) (Fin 4) ℝ} (hR : Rᵀ * R = 1) (p : Euclid4) :
    |latLaplacian4 a (R.mulVec p) - latLaplacian4 a p| ≤ (a ^ 2 / 12) * (normSq4 p) ^ 2 := by
  have hd1 := latLaplacian4_continuum_defect ha p
  have hd2 := latLaplacian4_continuum_defect ha (R.mulVec p)
  rw [normSq4_orthogonal_invariant hR p] at hd2
  have h1 := abs_le.mp hd1.2.2
  have h2 := abs_le.mp hd2.2.2
  exact abs_le.mpr ⟨by linarith [hd1.1, h2.1], by linarith [hd2.1, h1.1]⟩

/-- **Finite-Spacing Non-Invariance Control (`latLaplacian4_hurwitz_genuine_anisotropy`):**
    At finite spacing `a = 1`, `p_ax = (π, 0, 0, 0)` and `hurwitzRot24 *ᵥ p_ax = (π/2)^4`
    satisfy `Δ̂_1(p_ax) = 4` vs `Δ̂_1(hurwitzRot24 *ᵥ p_ax) = 8` (`4 ≠ 8`),
    proving `Δ̂_a` is genuinely `SO(4)`-anisotropic at finite lattice spacing. -/
theorem latLaplacian4_hurwitz_genuine_anisotropy :
    let p_ax : Euclid4 := fun μ ↦ Real.pi * axisVec4 0 μ
    latLaplacian4 1 p_ax = 4 ∧
    latLaplacian4 1 (hurwitzRot24.mulVec p_ax) = 8 ∧
    latLaplacian4 1 (hurwitzRot24.mulVec p_ax) ≠ latLaplacian4 1 p_ax := by
  intro p_ax
  have h1 : latLaplacian4 1 p_ax = 4 := by
    simp [latLaplacian4, p_ax, axisVec4, Fin.sum_univ_four, Real.sin_pi_div_two]
  have hmul : hurwitzRot24.mulVec p_ax = fun _ ↦ Real.pi / 2 := by
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hurwitzRot24, p_ax, axisVec4] <;>
      ring
  have hsin_pi4 : Real.sin (1 * (Real.pi / 2) / 2) ^ 2 = (1 : ℝ) / 2 := by
    have harg : 1 * (Real.pi / 2) / 2 = Real.pi / 4 := by ring
    rw [harg, Real.sin_pi_div_four]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [div_pow, hsq2]
    norm_num
  have h2 : latLaplacian4 1 (hurwitzRot24.mulVec p_ax) = 8 := by
    rw [hmul]
    simp only [latLaplacian4, Fin.sum_univ_four, hsin_pi4]
    norm_num
  exact ⟨h1, h2, by linarith⟩

/-! ## Section 3. Symanzik 5-Point Stencil Equivalence & Complete `O(a^4)` Quartic Cancellation -/

/-- **Equivalence With the 5-Point Stencil Symbol (`latLaplacian4Imp_eq_fivePointStencil`):**
    The momentum-space `sin^4` Symanzik counterterm equals the Fourier symbol of the 4th-order
    5-point position-space stencil `[1, -16, 30, -16, 1] / (12 a^2)` along all 4 axes. -/
theorem latLaplacian4Imp_eq_fivePointStencil {a : ℝ} (ha : a ≠ 0) (p : Euclid4) :
    latLaplacian4Imp a p =
      ∑ μ : Fin 4,
        (2 * Real.cos (2 * a * p μ) - 32 * Real.cos (a * p μ) + 30) / (12 * a ^ 2) := by
  unfold latLaplacian4Imp
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  set θ : ℝ := a * p μ / 2
  have h1 : a * p μ = 2 * θ := by dsimp only [θ]; ring
  have h2 : 2 * a * p μ = 2 * (2 * θ) := by dsimp only [θ]; ring
  rw [h1, h2]
  have hc1 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
    rw [Real.cos_two_mul', Real.cos_sq']; ring
  have hc2 : Real.cos (2 * (2 * θ)) = 1 - 2 * Real.sin (2 * θ) ^ 2 := by
    rw [Real.cos_two_mul', Real.cos_sq']; ring
  have hs2 : Real.sin (2 * θ) ^ 2 = 4 * Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2) := by
    rw [Real.sin_two_mul]
    have hcs : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := Real.cos_sq' θ
    calc (2 * Real.sin θ * Real.cos θ) ^ 2
        = 4 * Real.sin θ ^ 2 * Real.cos θ ^ 2 := by ring
      _ = 4 * Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2) := by rw [hcs]
  rw [hc2, hs2, hc1]
  field_simp [ha]
  ring

/-- **Symanzik `O(a^4)` Quartic Cancellation (`latLaplacian4Imp_o4_quartic_cancel`):**
    For every `a ≠ 0`, orthogonal `4 × 4` matrix `R` (`Rᵀ * R = 1`), and `p ∈ ℝ^4`,
    the `O(a^2)` quartic anisotropy vanishes completely:
    `|Δ̂_{a,imp}(p) - ‖p‖^2| ≤ (a^4 / 72) * ‖p‖^6` and
    `|Δ̂_{a,imp}(R *ᵥ p) - Δ̂_{a,imp}(p)| ≤ (a^4 / 36) * ‖p‖^6`. -/
theorem latLaplacian4Imp_o4_quartic_cancel {a : ℝ} (ha : a ≠ 0)
    {R : Matrix (Fin 4) (Fin 4) ℝ} (hR : Rᵀ * R = 1) (p : Euclid4) :
    |latLaplacian4Imp a p - normSq4 p| ≤ (a ^ 4 / 72) * (normSq4 p) ^ 3 ∧
    |latLaplacian4Imp a (R.mulVec p) - latLaplacian4Imp a p| ≤
      (a ^ 4 / 36) * (normSq4 p) ^ 3 := by
  have hpoint : ∀ q : Euclid4,
      |latLaplacian4Imp a q - normSq4 q| ≤ (a ^ 4 / 72) * (normSq4 q) ^ 3 := by
    intro q
    unfold latLaplacian4Imp normSq4
    rw [← Finset.sum_sub_distrib]
    have htri : |∑ μ : Fin 4,
        (((4 / a ^ 2) * Real.sin (a * q μ / 2) ^ 2 +
          (4 / (3 * a ^ 2)) * Real.sin (a * q μ / 2) ^ 4) - (q μ) ^ 2)| ≤
        ∑ μ : Fin 4,
          |((4 / a ^ 2) * Real.sin (a * q μ / 2) ^ 2 +
            (4 / (3 * a ^ 2)) * Real.sin (a * q μ / 2) ^ 4) - (q μ) ^ 2| :=
      Finset.abs_sum_le_sum_abs _ _
    have hterm : ∀ μ : Fin 4,
        |((4 / a ^ 2) * Real.sin (a * q μ / 2) ^ 2 +
          (4 / (3 * a ^ 2)) * Real.sin (a * q μ / 2) ^ 4) - (q μ) ^ 2| ≤
          (a ^ 4 / 72) * (q μ) ^ 6 := by
      intro μ
      have hb := (sin_sq_symanzik_quartic_cancel (a * q μ / 2)).2.2
      have hrew : ((4 / a ^ 2) * Real.sin (a * q μ / 2) ^ 2 +
            (4 / (3 * a ^ 2)) * Real.sin (a * q μ / 2) ^ 4) - (q μ) ^ 2 =
          (4 / a ^ 2) *
            (Real.sin (a * q μ / 2) ^ 2 + (1 / 3 : ℝ) * Real.sin (a * q μ / 2) ^ 4 -
              (a * q μ / 2) ^ 2) := by
        field_simp [ha]
        ring
      have hc_pos : 0 < 4 / a ^ 2 := div_pos (by norm_num) (sq_pos_of_ne_zero ha)
      rw [hrew, abs_mul, abs_of_pos hc_pos]
      have hm := mul_le_mul_of_nonneg_left hb hc_pos.le
      have hrhs : (4 / a ^ 2) * ((2 / 9 : ℝ) * (a * q μ / 2) ^ 6) =
          (a ^ 4 / 72) * (q μ) ^ 6 := by
        field_simp [ha]
        ring
      rwa [hrhs] at hm
    calc |∑ μ : Fin 4,
            (((4 / a ^ 2) * Real.sin (a * q μ / 2) ^ 2 +
              (4 / (3 * a ^ 2)) * Real.sin (a * q μ / 2) ^ 4) - (q μ) ^ 2)|
        ≤ ∑ μ : Fin 4, (a ^ 4 / 72) * (q μ) ^ 6 :=
            le_trans htri (Finset.sum_le_sum fun μ _ ↦ hterm μ)
      _ = (a ^ 4 / 72) * (∑ μ : Fin 4, (q μ) ^ 6) := (Finset.mul_sum _ _ _).symm
      _ ≤ (a ^ 4 / 72) * (normSq4 q) ^ 3 :=
            mul_le_mul_of_nonneg_left (sum_sixth_le_normSq4_cube q) (by positivity)
  have hp := hpoint p
  have hrp := hpoint (R.mulVec p)
  rw [normSq4_orthogonal_invariant hR p] at hrp
  refine ⟨hp, ?_⟩
  have hdiff : latLaplacian4Imp a (R.mulVec p) - latLaplacian4Imp a p =
      (latLaplacian4Imp a (R.mulVec p) - normSq4 p) -
        (latLaplacian4Imp a p - normSq4 p) := by ring
  rw [hdiff]
  calc |(latLaplacian4Imp a (R.mulVec p) - normSq4 p) -
          (latLaplacian4Imp a p - normSq4 p)|
      ≤ |latLaplacian4Imp a (R.mulVec p) - normSq4 p| +
          |latLaplacian4Imp a p - normSq4 p| := abs_sub _ _
    _ ≤ (a ^ 4 / 72) * (normSq4 p) ^ 3 + (a ^ 4 / 72) * (normSq4 p) ^ 3 := add_le_add hrp hp
    _ = (a ^ 4 / 36) * (normSq4 p) ^ 3 := by ring


/-- **Symanzik-Improved Massive Propagator `O(a^4)` Convergence (`latPropagatorImp_sub_cont_le`):**
    For every lattice spacing `a ≠ 0`, positive squared mass `mSq > 0`, and momentum `p ∈ ℝ^4`,
    the massive Symanzik-improved propagator `(Δ̂_{a,imp}(p) + mSq)⁻¹` approximates the isotropic
    continuum propagator `(‖p‖^2 + mSq)⁻¹` to fourth order `O(a^4)`:
    `|(latLaplacian4Imp a p + mSq)⁻¹ - (normSq4 p + mSq)⁻¹| ≤ (a^4 / (72 * mSq^2)) * (normSq4 p)^3`. -/
theorem latPropagatorImp_sub_cont_le {a mSq : ℝ} (ha : a ≠ 0) (hm : 0 < mSq) (p : Euclid4) :
    |(latLaplacian4Imp a p + mSq)⁻¹ - (normSq4 p + mSq)⁻¹| ≤
      (a ^ 4 / (72 * mSq ^ 2)) * (normSq4 p) ^ 3 := by
  have hlap_nn : 0 ≤ latLaplacian4Imp a p := by
    unfold latLaplacian4Imp
    refine Finset.sum_nonneg fun μ _ ↦ ?_
    positivity
  have hnorm_nn : 0 ≤ normSq4 p := by
    unfold normSq4
    exact Finset.sum_nonneg fun μ _ ↦ sq_nonneg (p μ)
  have hd1 : 0 < latLaplacian4Imp a p + mSq := by linarith
  have hd2 : 0 < normSq4 p + mSq := by linarith
  have hprod_ge : mSq ^ 2 ≤ (latLaplacian4Imp a p + mSq) * (normSq4 p + mSq) := by
    nlinarith
  have hdiff_eq : (latLaplacian4Imp a p + mSq)⁻¹ - (normSq4 p + mSq)⁻¹ =
      (normSq4 p - latLaplacian4Imp a p) /
        ((latLaplacian4Imp a p + mSq) * (normSq4 p + mSq)) := by
    field_simp [hd1.ne', hd2.ne']
    ring
  have hq := (latLaplacian4Imp_o4_quartic_cancel ha (R := (1 : Matrix (Fin 4) (Fin 4) ℝ))
    (by simp) p).1
  rw [hdiff_eq, abs_div, abs_sub_comm, abs_of_pos (mul_pos hd1 hd2)]
  calc |latLaplacian4Imp a p - normSq4 p| / ((latLaplacian4Imp a p + mSq) * (normSq4 p + mSq))
      ≤ |latLaplacian4Imp a p - normSq4 p| / mSq ^ 2 :=
          div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hm) hprod_ge
    _ ≤ ((a ^ 4 / 72) * (normSq4 p) ^ 3) / mSq ^ 2 :=
          div_le_div_of_nonneg_right hq (sq_nonneg mSq)
    _ = (a ^ 4 / (72 * mSq ^ 2)) * (normSq4 p) ^ 3 := by ring

end

end Aperanton.SymanzikImprovedPropagator4D
