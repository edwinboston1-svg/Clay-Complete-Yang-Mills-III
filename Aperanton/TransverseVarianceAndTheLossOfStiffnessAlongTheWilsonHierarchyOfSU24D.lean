/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.WeightedMoveCurvatureOnEverySideAtTheEndOfTheWilsonHierarchy4D
import Aperanton.HotOrbitAndSoftBlock4D

/-!
# Transverse variance and the loss of stiffness along the SU(2) Wilson hierarchy

At each zoom the bound on angular stiffness drops from `b` to at most
`b - b / (6144 (1 + 4 b))`. In particular the bound drops by at least `1/30720` whenever
`b ≥ 1`. The all-side curvature estimate of root 2711 therefore starts by level `k+1`
whenever `30720 β + 73728 ≤ k`, uniformly for the whole interval of couplings up to `β`.

The squared modulus of the off-diagonal entry measures displacement from the diagonal
circle. Translating in a transverse direction forces a positive second moment for this
entry under the intermediate Haar law of the convolution. The scale of this bound is
the reciprocal stiffness. A diagonal subgroup by itself has no such displacement.

This concerns the actual convolutions of the hierarchy. Transporting the cold estimate
back through its initial levels to the original lattice remains a separate question.
-/

set_option autoImplicit false

open MeasureTheory Real Set Filter
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SU2HotWitness (charPlaq_eq Dmat Dmat_entry00 Dmat_entry10 su2_mul_entry00
  su2_mul_entry10 continuous_entry)
open Aperanton.HotOrbitAndSoftBlock4D (su2_conj_Dmat_arccos)
open Aperanton.BondMoveDecimation4D
open Aperanton.EndOfTheHierarchyOfACompactConnectedGroup4D

namespace Aperanton.WilsonZoomStiffness

noncomputable section

local notation "G" => SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μ₀" => probHaar SU2Group

private lemma integr {f : G → ℝ} (hf : Continuous f) : Integrable f μ₀ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Squared size of the two components perpendicular to the diagonal circle. -/
def transverse (y : G) := Complex.normSq (y.1.1 1 0)

lemma transverse_nonneg (y : G) : 0 ≤ transverse y := Complex.normSq_nonneg _

lemma continuous_transverse : Continuous transverse :=
  Complex.continuous_normSq.comp (continuous_entry 1 0)

/-- Rotation in a real plane transverse to the diagonal circle. -/
def side (a : ℝ) : G := su2OfPair (cos a) (sin a) (by
  simp only [Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero]
  simpa only [sq] using cos_sq_add_sin_sq a)

private lemma side_inv (a : ℝ) : (side a)⁻¹ = side (-a) := by
  unfold side
  rw [su2OfPair_inv]
  rw [su2_eq_iff_col0]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

private lemma transverse_pair (a : ℝ) (y : G) :
    transverse (side a * y) + transverse (side (-a) * y) =
      2 * sin a ^ 2 + 2 * (1 - 2 * sin a ^ 2) * transverse y := by
  have ha := su2_col0_normSq_sum y
  have hb := cos_sq_add_sin_sq a
  have hc (t : ℝ) : (side t * y).1.1 1 0 =
      ↑(sin t) * y.1.1 0 0 + ↑(cos t) * y.1.1 1 0 := by
    rw [su2_mul_entry10]
    simp [side, -Complex.ofReal_cos, -Complex.ofReal_sin]
  unfold transverse
  rw [hc, hc, sin_neg, cos_neg]
  have he := congrArg (fun z : ℝ ↦ 2 * sin a ^ 2 * z) ha
  have hf := congrArg (fun z : ℝ ↦ 2 * Complex.normSq (y.1.1 1 0) * z) hb
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at he hf ⊢
  linarith only [he, hf]

private lemma pay_pair {r p q u v z : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 2 * r ≤ u + v) (hz : z ^ 2 ≤ 2 * p * q) :
    4 * r * z ≤ 8 * (u * p + v * q) + r * (p + q) := by
  have hm {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : z ^ 2 ≤ 2 * x * y) :
      4 * z ≤ 8 * x + y := by
    by_contra! hn
    have he := pow_lt_pow_left₀ hn (show 0 ≤ 8 * x + y by positivity) (by decide : 2 ≠ 0)
    linarith only [h, sq_nonneg (8 * x - y), he]
  by_cases h : r ≤ u
  · linarith only [mul_le_mul_of_nonneg_left (hm hp hq hz) hr,
      mul_le_mul_of_nonneg_right h hp, mul_nonneg hv hq, mul_nonneg hr hp]
  · linarith only [mul_le_mul_of_nonneg_left (hm hq hp (by linarith)) hr,
      mul_le_mul_of_nonneg_right (show r ≤ v by linarith) hq, mul_nonneg hu hp, mul_nonneg hr hq]

set_option maxHeartbeats 800000 in
-- The estimate expands the angular second difference at both ends of the diagonal.
/-- Transverse second moment in a law whose log has a lower second difference
in the real rotation direction. The normalising integral stays on the left. -/
theorem transverse_variance {W : G → ℝ} (hW : Continuous W) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ a y, -(4 * b * a ^ 2) ≤ W (side a * y) + W (side (-a) * y) - 2 * W y) :
    (∫ y, exp (W y) ∂μ₀) / (256 * (1 + b)) ≤
      ∫ y, transverse y * exp (W y) ∂μ₀ := by
  let a := √(1 / (8 * (1 + b)))
  have ha : 0 ≤ a := sqrt_nonneg _
  have ha2 : a ^ 2 = 1 / (8 * (1 + b)) := sq_sqrt (by positivity)
  have hb2 : 8 * (1 + b) * a ^ 2 = 1 := by rw [ha2]; field_simp
  have ha' : a ^ 2 ≤ 1 / 8 := by nlinarith only [hb2, mul_nonneg hb (sq_nonneg a)]
  have hs : a ^ 2 / 4 ≤ sin a ^ 2 := by
    have h₁ : a / 2 ≤ sin a := by
      nlinarith only [ha, sin_ge_sub_cube ha, mul_le_mul_of_nonneg_right ha' ha]
    nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ a / 2) h₁ 2]
  let p (y : G) := exp (W y)
  let f (y : G) := transverse y * p y
  let r := sin a ^ 2
  have hp : Continuous p := continuous_exp.comp hW
  have hf : Continuous f := continuous_transverse.mul hp
  have hr : 0 ≤ r := sq_nonneg _
  have he (y : G) : 4 * r * p y ≤ 8 * (f (side a * y) + f (side (-a) * y)) +
      r * (p (side a * y) + p (side (-a) * y)) := by
    apply pay_pair hr (exp_pos _).le (exp_pos _).le
      (transverse_nonneg _) (transverse_nonneg _)
    · rw [transverse_pair]
      exact le_add_of_nonneg_right (mul_nonneg
        (by linarith only [ha', sin_sq_le_sq (x := a)]) (transverse_nonneg _))
    · unfold p
      rw [mul_assoc, ← Real.exp_add, sq, ← Real.exp_add]
      have hd := h a y
      have hl : W y + W y ≤ W (side a * y) + W (side (-a) * y) + 1 / 2 := by
        linarith only [hd, hb2, sq_nonneg a]
      refine (Real.exp_le_exp.mpr hl).trans ?_
      rw [Real.exp_add, mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((Real.exp_le_exp.mpr (by linarith [Real.log_two_gt_d9] : (1 : ℝ) / 2 ≤ log 2)).trans_eq
          (Real.exp_log (by norm_num))) (Real.exp_pos _).le
  have hi (g : G) {q : G → ℝ} (hq : Continuous q) : Integrable (fun y ↦ q (g * y)) μ₀ :=
    integr (hq.comp (continuous_const.mul continuous_id'))
  have hi₁ := ((hi (side a) hf).add (hi (side (-a)) hf)).const_mul 8
  have hi₂ := ((hi (side a) hp).add (hi (side (-a)) hp)).const_mul r
  have hu := integral_mono ((integr hp).const_mul (4 * r)) (hi₁.add hi₂) he
  simp only [Pi.add_apply] at hi₁ hi₂ hu
  rw [integral_add hi₁ hi₂, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_add (hi _ hf) (hi _ hf), integral_add (hi _ hp) (hi _ hp)] at hu
  simp only [integral_mul_left_eq_self] at hu
  have hr' : 1 / (256 * (1 + b)) ≤ r / 8 := by
    rw [ha2] at hs
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hs (by norm_num : (0 : ℝ) ≤ 8))
    simp only [div_div]
    congr 1
    ring
  rw [div_eq_mul_one_div]
  refine (mul_le_mul_of_nonneg_left hr' (integral_nonneg (fun y ↦ (exp_pos (W y)).le))).trans ?_
  change (∫ y, p y ∂μ₀) * (r / 8) ≤ ∫ y, f y ∂μ₀
  linarith only [hu]

/-! ## Angular inequality on the three-sphere -/

private lemma sin_ratio (x : ℝ) (h₀ : 0 < x) (h₁ : x < π) :
    sin x ^ 3 / 3 ≤ sin x - x * cos x := by
  let f (t : ℝ) := sin t - t * cos t - sin t ^ 3 / 3
  have hm : MonotoneOn f (Icc 0 π) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (f' := fun t ↦ sin t * (t - sin t * cos t)) (by unfold f; fun_prop)
    · intro t _
      have h := ((hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (hasDerivAt_cos t))).sub
        (((hasDerivAt_sin t).pow 3).div_const 3)
      exact (h.congr_deriv (by norm_num; ring)).hasDerivWithinAt
    · rw [interior_Icc]
      intro t ht
      have hp := (sin_pos_of_pos_of_lt_pi ht.1 ht.2).le
      exact mul_nonneg hp (sub_nonneg.mpr
        ((mul_le_of_le_one_right hp (cos_le_one t)).trans (sin_le ht.1.le)))
  have h := hm (left_mem_Icc.mpr pi_pos.le) ⟨h₀.le, h₁.le⟩ h₀.le
  simpa [f, sub_nonneg] using h

private lemma angular_deriv_mono :
    MonotoneOn (fun a : ℝ ↦ a / sin a + cos a / 3) (Ioo 0 π) := by
  have hp (x : ℝ) (h : x ∈ Ioo 0 π) := sin_pos_of_pos_of_lt_pi h.1 h.2
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo _ _)
    (f' := fun t ↦ (sin t - t * cos t) / sin t ^ 2 - sin t / 3)
  · exact (continuousOn_id.div continuous_sin.continuousOn (fun x hx ↦ (hp x hx).ne')).add
      (continuous_cos.continuousOn.div_const 3)
  · rw [isOpen_Ioo.interior_eq]
    intro t ht
    have h := ((hasDerivAt_id' t).div (hasDerivAt_sin t) (hp t ht).ne').add
      ((hasDerivAt_cos t).div_const 3)
    exact (h.congr_deriv (by ring)).hasDerivWithinAt
  · rw [isOpen_Ioo.interior_eq]
    intro t ht
    rw [sub_nonneg, le_div_iff₀ (sq_pos_of_pos (hp t ht))]
    linarith only [sin_ratio t ht.1 ht.2]

/-- The square of arccos has a quadratic convexity gain even at the endpoints. -/
theorem convex_arccos_sq_sub :
    ConvexOn ℝ (Icc (-1) 1) (fun x : ℝ ↦ arccos x ^ 2 - x ^ 2 / 3) := by
  have hd (x : ℝ) (h : x ∈ Ioo (-1 : ℝ) 1) : HasDerivAt
      (fun x : ℝ ↦ arccos x ^ 2 - x ^ 2 / 3)
      (-2 * (arccos x / sin (arccos x) + cos (arccos x) / 3)) x := by
    rw [sin_arccos, cos_arccos h.1.le h.2.le]
    exact (((hasDerivAt_arccos h.1.ne' h.2.ne).pow 2).sub
      (((hasDerivAt_id' x).pow 2).div_const 3)).congr_deriv (by norm_num; ring)
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _) (by fun_prop)
  · rw [interior_Icc]
    exact fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hd x hx).deriv, (hd y hy).deriv]
    exact mul_le_mul_of_nonpos_left (angular_deriv_mono
      ⟨arccos_pos.mpr hy.2, arccos_lt_pi.mpr hy.1⟩
      ⟨arccos_pos.mpr hx.2, arccos_lt_pi.mpr hx.1⟩ (arccos_le_arccos hxy)) (by norm_num)

private lemma arc_sq (x : ℝ) : arccos (cos x) ^ 2 ≤ x ^ 2 := by
  rw [← sq_abs x]
  apply pow_le_pow_left₀ (arccos_nonneg _)
  rcases le_total |x| π with h | h
  · rw [← cos_abs x, arccos_cos (abs_nonneg _) h]
  · exact (arccos_le_pi _).trans h

private lemma sum_convex {f : ℝ → ℝ} (hf : ConvexOn ℝ (Icc (-1) 1) f)
    {c a d : ℝ} (hp : c + a ∈ Icc (-1 : ℝ) 1) (hm : c - a ∈ Icc (-1 : ℝ) 1)
    (h : d ^ 2 ≤ a ^ 2) :
    f (c - d) + f (c + d) ≤ f (c - a) + f (c + a) := by
  by_cases ha : a = 0
  · have hd : d = 0 := by nlinarith
    rw [ha, hd]
  let p := (1 + d / a) / 2
  have hb : |d / a| ≤ 1 := by
    rw [abs_div, div_le_one (abs_pos.mpr ha)]
    exact sq_le_sq.mp h
  have h₁ : 0 ≤ p := by unfold p; linarith only [(abs_le.mp hb).1]
  have h₂ : 0 ≤ 1 - p := by unfold p; linarith only [(abs_le.mp hb).2]
  have h₃ : p + (1 - p) = 1 := by ring
  have hu := hf.2 hm hp h₁ h₂ h₃
  have hv := hf.2 hp hm h₁ h₂ h₃
  simp only [smul_eq_mul] at hu hv
  rw [show p * (c - a) + (1 - p) * (c + a) = c - d by unfold p; field_simp; ring] at hu
  rw [show p * (c + a) + (1 - p) * (c - a) = c + d by unfold p; field_simp; ring] at hv
  linarith only [hu, hv]

private lemma angular_pair (θ t d : ℝ) (hd : d ^ 2 ≤ sin θ ^ 2) :
    arccos (cos θ * cos t - d * sin t) ^ 2 +
      arccos (cos θ * cos t + d * sin t) ^ 2 ≤
    2 * θ ^ 2 + 2 * t ^ 2 - 2 / 3 * (sin θ ^ 2 - d ^ 2) * sin t ^ 2 := by
  have hh (x : ℝ) : cos x ∈ Icc (-1 : ℝ) 1 := ⟨neg_one_le_cos x, cos_le_one x⟩
  have hm := hh (θ + t)
  have hp := hh (θ - t)
  rw [cos_add] at hm
  rw [cos_sub] at hp
  have hle : (d * sin t) ^ 2 ≤ (sin θ * sin t) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)
  have h := sum_convex convex_arccos_sq_sub hp hm hle
  have h₁ := arc_sq (θ + t)
  have h₂ := arc_sq (θ - t)
  rw [cos_add] at h₁
  rw [cos_sub] at h₂
  linarith only [h, h₁, h₂]

private lemma D_add (a t : ℝ) : Dmat (a + t) = Dmat a * Dmat t := by
  rw [su2_eq_iff_col0]
  simp only [su2_mul_entry00, Dmat_entry00, Dmat_entry10, su2_mul_entry10, Complex.ofReal_add,
    add_mul, Complex.exp_add, mul_zero, zero_mul, add_zero, sub_zero, and_self]

private lemma D_neg (a : ℝ) : (Dmat a)⁻¹ = Dmat (-a) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← D_add, add_neg_cancel, su2_eq_iff_col0]
  simp [Dmat_entry00, Dmat_entry10]

private lemma D_cont : Continuous Dmat := by
  unfold Dmat su2OfPair
  refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _) _
  fin_cases i <;> fin_cases j <;>
    dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;>
    fun_prop

private lemma D_real (a : ℝ) : ((Dmat a).1.1 0 0).re = cos a := by
  rw [Dmat_entry00, Complex.exp_ofReal_mul_I_re]

/-- The angular lower second difference, in the convention where the initial Wilson
log weight has stiffness at most its coupling. -/
def Stiff (V : G → ℝ) (b : ℝ) : Prop :=
  ∀ t x, -(2 * b * t ^ 2) ≤ secondDiff V (Dmat t) x

variable {V : G → ℝ} {b : ℝ}

private lemma diagonal (hvc : ∀ g u, V (g * u * g⁻¹) = V u) (u : G) :
    V u = V (Dmat (arccos (u.1.1 0 0).re)) := by
  obtain ⟨v, hv⟩ := su2_conj_Dmat_arccos u
  rw [charPlaq_eq, mul_div_cancel_left₀ _ two_ne_zero] at hv
  rw [← hv]
  simpa using (hvc v⁻¹ u).symm

private lemma diagonal_eq (hvc : ∀ g u, V (g * u * g⁻¹) = V u)
    {x y : G} (h : (x.1.1 0 0).re = (y.1.1 0 0).re) : V x = V y :=
  (diagonal hvc x).trans (by rw [h]; exact (diagonal hvc y).symm)

private lemma radial (hs : Stiff V b) (r a : ℝ) :
    2 * V (Dmat r) - 2 * b * a ^ 2 ≤ V (Dmat (r + a)) + V (Dmat (r - a)) := by
  have h := hs a (Dmat r)
  rw [secondDiff, D_neg, ← D_add, ← D_add] at h
  rw [sub_eq_add_neg r a]
  linarith only [h]

private lemma radial_max (hv : Continuous V) (hs : Stiff V b)
    (c : ℝ) (hc : ∀ t, V (Dmat (c - t)) = V (Dmat (c + t)))
    {a m : ℝ} (ha : 0 ≤ a) (ham : a ≤ m) :
    V (Dmat (c + a)) + b * a ^ 2 ≤ V (Dmat (c + m)) + b * m ^ 2 := by
  let F (x : ℝ) := V (Dmat (c + x)) + b * x ^ 2
  have hF : Continuous F :=
    (hv.comp (D_cont.comp (continuous_const.add continuous_id'))).add
      (continuous_const.mul (continuous_id'.pow 2))
  have hmid (x t : ℝ) : 2 * F x ≤ F (x + t) + F (x - t) := by
    unfold F
    rw [← add_assoc c x t, ← add_sub_assoc c x t]
    linarith only [radial hs (c + x) t]
  have he (x : ℝ) : F (-x) = F x := by unfold F; rw [← sub_eq_add_neg, hc, neg_sq]
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (ha.trans ham))
    hF.continuousOn
  have h₁ : F a ≤ F x := hmax (show a ∈ Icc 0 m from ⟨ha, ham⟩)
  have h₂ := hmid x (m - x)
  rw [show x + (m - x) = m by ring] at h₂
  have h₃ : F (x - (m - x)) ≤ F x := by
    rcases le_total 0 (x - (m - x)) with h | h
    · exact hmax ⟨h, by linarith only [hx.2]⟩
    · rw [← he]
      exact hmax ⟨by linarith only [h], by linarith only [hx.1]⟩
  change F a ≤ F m
  linarith only [h₁, h₂, h₃]

private lemma radial_pair (hv : Continuous V) (hs : Stiff V b)
    (c : ℝ) (hc : ∀ t, V (Dmat (c - t)) = V (Dmat (c + t)))
    {a p q : ℝ} (ha : 0 ≤ a) (ham : a ≤ (p + q) / 2) :
    2 * V (Dmat (c + a)) + 2 * b * a ^ 2 ≤
      V (Dmat (c + p)) + V (Dmat (c + q)) + b * (p ^ 2 + q ^ 2) := by
  have h := radial hs (c + (p + q) / 2) ((p - q) / 2)
  rw [show c + (p + q) / 2 + (p - q) / 2 = c + p by ring,
    show c + (p + q) / 2 - (p - q) / 2 = c + q by ring] at h
  linarith only [h, radial_max hv hs c hc ha ham]

private lemma D_step (x : G) (t : ℝ) :
    ((x * Dmat t).1.1 0 0).re =
      (x.1.1 0 0).re * cos t - (x.1.1 0 0).im * sin t := by
  rw [su2_mul_entry00, Dmat_entry10, mul_zero, sub_zero, Dmat_entry00,
    Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

set_option maxHeartbeats 800000 in
-- The integral comparison normalizes a pair of translated exponentials.
/-- Transverse displacement gives strict improvement to the lower second difference.
Both ends of the diagonal interval enter, including the neighbourhood of minus one. -/
theorem transverse_gain (hv : Continuous V) (hvc : ∀ g u, V (g * u * g⁻¹) = V u)
    (hs : Stiff V b) (hb : 0 ≤ b) (t : ℝ) (y : G) :
    -(2 * b * t ^ 2) + (2 / 3 * b * sin t ^ 2) * transverse y ≤
      secondDiff V (Dmat t) y := by
  let θ := arccos (y.1.1 0 0).re
  let d := (y.1.1 0 0).im
  let p := arccos (cos θ * cos t - d * sin t)
  let q := arccos (cos θ * cos t + d * sin t)
  have hc : cos θ = (y.1.1 0 0).re := by
    have h := su2HalfTrace_sq_le_one y
    change (y.1.1 0 0).re ^ 2 ≤ 1 at h
    exact cos_arccos (by nlinarith) (by nlinarith)
  have ht : sin θ ^ 2 - d ^ 2 = transverse y := by
    have h := su2_col0_normSq_sum y
    rw [Complex.normSq_apply] at h
    have hh := sin_sq_add_cos_sq θ
    rw [hc] at hh
    unfold d transverse
    linarith only [h, hh]
  have hd : d ^ 2 ≤ sin θ ^ 2 := by linarith only [ht, transverse_nonneg y]
  have hp : V (y * Dmat t) = V (Dmat p) := by
    rw [diagonal hvc (y * Dmat t), D_step]
    unfold p d
    rw [hc]
  have hq : V (y * (Dmat t)⁻¹) = V (Dmat q) := by
    rw [D_neg, diagonal hvc (y * Dmat (-t)), D_step, cos_neg, sin_neg, mul_neg, sub_neg_eq_add]
    unfold q d
    rw [hc]
  rw [secondDiff, hp, hq, diagonal hvc y]
  change _ ≤ V (Dmat p) + V (Dmat q) - 2 * V (Dmat θ)
  rcases le_total θ ((p + q) / 2) with h | h
  · have hsym (a : ℝ) : V (Dmat (0 - a)) = V (Dmat (0 + a)) :=
      diagonal_eq hvc (by rw [D_real, D_real, zero_sub, zero_add, cos_neg])
    have hr := radial_pair hv hs 0 hsym (arccos_nonneg _) h
    simp only [zero_add] at hr
    have he := angular_pair θ t d hd
    rw [ht] at he
    change p ^ 2 + q ^ 2 ≤ _ at he
    linarith only [hr, mul_le_mul_of_nonneg_left he hb]
  · have hsym (a : ℝ) : V (Dmat (π - a)) = V (Dmat (π + a)) :=
      diagonal_eq hvc (by rw [D_real, D_real, cos_pi_sub, add_comm π, cos_add_pi])
    have hh (x : ℝ) : V (Dmat (π + (π - x))) = V (Dmat x) := by
      rw [← hsym, sub_sub_cancel]
    have hr := radial_pair hv hs π hsym (sub_nonneg.mpr (arccos_le_pi (y.1.1 0 0).re))
      (show π - θ ≤ ((π - p) + (π - q)) / 2 by linarith only [h])
    rw [hh, hh, hh] at hr
    have he := angular_pair (π - θ) t (-d) (by rw [neg_sq, sin_pi_sub]; exact hd)
    rw [sin_pi_sub, neg_sq, ht, cos_pi_sub, neg_mul, neg_mul,
      show -(cos θ * cos t) - -(d * sin t) = -(cos θ * cos t - d * sin t) by ring,
      show -(cos θ * cos t) + -(d * sin t) = -(cos θ * cos t + d * sin t) by ring,
      arccos_neg, arccos_neg] at he
    change (π - p) ^ 2 + (π - q) ^ 2 ≤ _ at he
    linarith only [hr, mul_le_mul_of_nonneg_left he hb]

/-! ## Strict contraction for a convolution -/

private lemma bound_of_trace (hvc : ∀ g u, V (g * u * g⁻¹) = V u)
    {a c : ℝ} (k : G) (he : (k.1.1 0 0).re = cos a)
    (h : ∀ x, c ≤ secondDiff V (Dmat (arccos (cos a))) x) (x : G) :
    c ≤ secondDiff V k x := by
  obtain ⟨v, hv⟩ := su2_conj_Dmat_arccos k
  rw [charPlaq_eq, mul_div_cancel_left₀ _ two_ne_zero, he] at hv
  have hc (g : G) : V (v⁻¹ * g * v) = V g := by simpa using hvc v⁻¹ g
  have hh := h (v⁻¹ * x * v)
  rw [secondDiff, ← hv,
    show v⁻¹ * x * v * (v⁻¹ * k * v) = v⁻¹ * (x * k) * v by group,
    show v⁻¹ * x * v * (v⁻¹ * k * v)⁻¹ = v⁻¹ * (x * k⁻¹) * v by group,
    hc, hc, hc] at hh
  exact hh

private lemma bound_side (hvc : ∀ g u, V (g * u * g⁻¹) = V u)
    (hs : Stiff V b) (hb : 0 ≤ b) (a : ℝ) (x : G) :
    -(2 * b * a ^ 2) ≤ secondDiff V (side a) x := by
  refine bound_of_trace hvc (a := a) _ (by rfl) ?_ x
  intro y
  exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_left (arc_sq a) (by positivity))) (hs _ y)

/-- In the conditional Haar integral of a genuine convolution, uniformly over its endpoint. -/
theorem intermediate_variance (hv : Continuous V) (hvc : ∀ g u, V (g * u * g⁻¹) = V u)
    (hs : Stiff V b) (hb : 0 ≤ b) (x : G) :
    (∫ y, exp (V (y⁻¹ * x) + V y) ∂μ₀) / (256 * (1 + b)) ≤
      ∫ y, transverse y * exp (V (y⁻¹ * x) + V y) ∂μ₀ := by
  have hinv : Continuous (fun y : G ↦ y⁻¹) := continuous_id.inv
  apply transverse_variance ((hv.comp (hinv.mul continuous_const)).add hv) hb
  intro a y
  have hcomm (g u : G) : V (g * u) = V (u * g) := by
    simpa [mul_assoc] using hvc g (u * g)
  have h₁ := bound_side hvc hs hb a (x * y⁻¹)
  have h₂ := bound_side hvc hs hb a y
  rw [secondDiff, side_inv] at h₁ h₂
  change -(4 * b * a ^ 2) ≤ V ((side a * y)⁻¹ * x) + V (side a * y) +
    (V ((side (-a) * y)⁻¹ * x) + V (side (-a) * y)) - 2 * (V (y⁻¹ * x) + V y)
  rw [mul_inv_rev, mul_inv_rev, side_inv, show (side (-a))⁻¹ = side a by rw [side_inv, neg_neg],
    hcomm _ x, hcomm _ x, hcomm y⁻¹ x, ← mul_assoc x y⁻¹ (side a),
    ← mul_assoc x y⁻¹ (side (-a)), hcomm (side a) y, hcomm (side (-a)) y]
  linarith only [h₁, h₂]

set_option maxHeartbeats 800000 in
-- The two convolution estimates require a second angular subdivision.
private lemma log_pair {P Q W : G → ℝ} (hP : Continuous P) (hQ : Continuous Q) (hW : Continuous W)
    {g r d : ℝ} (hg : 0 ≤ g)
    (h : ∀ y, 2 * d + 2 * g * transverse y ≤ P y + Q y - 2 * W y)
    (hr : (∫ y, exp (W y) ∂μ₀) * r ≤ ∫ y, transverse y * exp (W y) ∂μ₀) :
    2 * (d + g * r) ≤ log (∫ y, exp (P y) ∂μ₀) + log (∫ y, exp (Q y) ∂μ₀) -
      2 * log (∫ y, exp (W y) ∂μ₀) := by
  let c := d + g * r
  have hp : Continuous (fun y ↦ exp (P y / 2)) := continuous_exp.comp (hP.div_const _)
  have hq : Continuous (fun y ↦ exp (Q y / 2)) := continuous_exp.comp (hQ.div_const _)
  have hw : Continuous (fun y ↦ exp (W y)) := continuous_exp.comp hW
  have hle (y : G) : (exp c * (1 - g * r)) * exp (W y) +
      (exp c * g) * (transverse y * exp (W y)) ≤ exp (P y / 2) * exp (Q y / 2) := by
    have ht := (mul_le_mul_of_nonneg_left (add_one_le_exp (g * (transverse y - r)))
      (exp_pos (c + W y)).le)
    rw [← exp_add] at ht
    have hu := exp_le_exp.mpr
      (show c + W y + g * (transverse y - r) ≤ P y / 2 + Q y / 2 by
        unfold c; linarith only [h y])
    have he := ht.trans hu
    rw [exp_add c, exp_add (P y / 2)] at he
    linarith only [he]
  have hi := integral_mono
    (((integr hw).const_mul (exp c * (1 - g * r))).add
      ((integr (continuous_transverse.mul hw)).const_mul (exp c * g))) (integr (hp.mul hq)) hle
  simp only [Pi.add_apply] at hi
  rw [integral_add ((integr hw).const_mul (exp c * (1 - g * r)))
    ((integr (continuous_transverse.mul hw)).const_mul (exp c * g)), integral_const_mul,
    integral_const_mul] at hi
  simp only [Pi.mul_apply] at hi
  have hw₀ := integral_exp_pos (integr hw)
  have hp₀ : 0 < ∫ y, exp (P y) ∂μ₀ := integral_exp_pos (integr (continuous_exp.comp hP))
  have hq₀ : 0 < ∫ y, exp (Q y) ∂μ₀ := integral_exp_pos (integr (continuous_exp.comp hQ))
  have hsq := Aperanton.OneStep4D.integral_mul_sq_le hp hq
  have hx (a : ℝ) : exp (a / 2) * exp (a / 2) = exp a := by rw [← exp_add, add_halves]
  simp only [hx] at hsq
  have hz : exp c * (∫ y, exp (W y) ∂μ₀) ≤
      ∫ y, exp (P y / 2) * exp (Q y / 2) ∂μ₀ := by
    linarith only [hi, mul_le_mul_of_nonneg_left hr (mul_nonneg (exp_pos c).le hg)]
  have hu := Real.log_le_log (pow_pos (mul_pos (exp_pos c) hw₀) 2)
    ((pow_le_pow_left₀ (mul_pos (exp_pos c) hw₀).le hz 2).trans hsq)
  rw [Real.log_pow, Real.log_mul (exp_pos _).ne' hw₀.ne', Real.log_exp,
    Real.log_mul hp₀.ne' hq₀.ne'] at hu
  push_cast at hu
  change 2 * c ≤ _
  linarith only [hu]

set_option maxHeartbeats 800000 in
-- undefined
/-- Improved curvature for one convolution. Each argument is rotated by half of
the final angle. It suffices to use the transverse gain on the second argument. -/
theorem convolution_gain (hv : Continuous V) (hvc : ∀ g u, V (g * u * g⁻¹) = V u)
    (hs : Stiff V b) (hb : 0 ≤ b) (t : ℝ) (x : G) :
    -(4 * b * t ^ 2) + (2 / 3 * b * sin t ^ 2) / (256 * (1 + b)) ≤
      secondDiff (fun z ↦ log (hconv G (fun y ↦ exp (V y)) (fun y ↦ exp (V y)) z))
        (Dmat t ^ 2) x := by
  let A (k y : G) := V (y⁻¹ * x * k) + V (y * k)
  let W (y : G) := V (y⁻¹ * x) + V y
  have hinv : Continuous (fun y : G ↦ y⁻¹) := continuous_id.inv
  have hc (k : G) : Continuous (A k) :=
    (hv.comp ((hinv.mul continuous_const).mul continuous_const)).add
      (hv.comp (continuous_id'.mul continuous_const))
  have hw : Continuous W := (hv.comp (hinv.mul continuous_const)).add hv
  have hr := intermediate_variance hv hvc hs hb x
  rw [div_eq_mul_one_div] at hr
  have h := log_pair (hc (Dmat t)) (hc (Dmat t)⁻¹) hw
    (d := -(2 * b * t ^ 2)) (g := 1 / 3 * b * sin t ^ 2) (by positivity)
    (fun y ↦ by
      have h₁ := hs t (y⁻¹ * x)
      have h₂ := transverse_gain hv hvc hs hb t y
      rw [secondDiff] at h₁ h₂
      unfold A W
      linarith only [h₁, h₂]) hr
  rw [secondDiff, ← inv_pow, hconv_exp_mul_sq hvc, hconv_exp_mul_sq hvc, hconv_exp_eq hvc]
  refine le_trans (le_of_eq ?_) h
  ring

open Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D
  (convLog conv4 convLog_conj continuous_convLog)

/-- Upper bound on the stiffness remaining after one fourfold zoom. -/
def remaining (b : ℝ) := b - b / (6144 * (1 + 4 * b))

theorem remaining_nonneg (hb : 0 ≤ b) : 0 ≤ remaining b := by
  rw [remaining, sub_nonneg, div_le_iff₀ (by positivity)]
  nlinarith

theorem remaining_le (hb : 0 ≤ b) : remaining b ≤ b :=
  sub_le_self _ (div_nonneg hb (by positivity))

/-- At stiffness at least one the decrement is at least 1/30720. -/
theorem remaining_le_sub (hb : 1 ≤ b) : remaining b ≤ b - 1 / 30720 := by
  have h₀ : 0 < b := by linarith
  refine sub_le_sub_left ?_ _
  rw [le_div_iff₀ (by positivity)]
  linarith

private lemma first_convolution (hv : Continuous V) (hvc : ∀ g u, V (g * u * g⁻¹) = V u)
    (hs : Stiff V b) (hb : 0 ≤ b) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ π / 2) (x : G) :
    -(16 * remaining b * t ^ 2) ≤
      secondDiff (fun z ↦ log (hconv G (fun y ↦ exp (4 * V y)) (fun y ↦ exp (4 * V y)) z))
        (Dmat t ^ 2) x := by
  have hv' : Continuous (fun u ↦ 4 * V u) := continuous_const.mul hv
  have hs' : Stiff (fun u ↦ 4 * V u) (4 * b) := by
    intro a y
    have h := hs a y
    unfold secondDiff at h ⊢
    linarith only [h]
  have hsin : t / 2 ≤ sin t := by
    refine le_trans ?_ (mul_le_sin ht₀ ht₁)
    have h : 1 / 2 ≤ 2 / π := by
      rw [le_div_iff₀ pi_pos]; linarith only [pi_le_four]
    linarith only [mul_le_mul_of_nonneg_right h ht₀]
  have hsq := pow_le_pow_left₀ (show 0 ≤ t / 2 by positivity) hsin 2
  refine le_trans ?_ (convolution_gain hv' (fun g u ↦ by rw [hvc]) hs' (by positivity) t x)
  unfold remaining
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hsq hb]

set_option maxHeartbeats 800000 in
-- undefined
/-- Strict loss along the actual zoom, for every continuous central log weight on SU(2). -/
theorem zoom_loss (hv : Continuous V) (hvc : ∀ g u, V (g * u * g⁻¹) = V u)
    (hs : Stiff V b) (hb : 0 ≤ b) : Stiff (convLog V 4 0) (remaining b) := by
  let f (y : G) := exp (4 * V y)
  let F := hconv G f f
  have hf : Continuous f := continuous_exp.comp (continuous_const.mul hv)
  have hf₀ : ∀ y, 0 < f y := fun y ↦ exp_pos _
  have hF : Continuous F := continuous_hconv G hf hf
  have hF₀ : ∀ z, 0 < F z := Aperanton.EachZoom4D.hconv_pos_of hf hf hf₀ hf₀
  have hfc (g u : G) : f (g * u * g⁻¹) = f u := by unfold f; rw [hvc]
  have hFc : ∀ g u, F (g * u * g⁻¹) = F u := hconv_conj G hfc hfc
  have hl : Continuous (fun z ↦ log (F z)) := hF.log (fun z ↦ (hF₀ z).ne')
  obtain ⟨O, hO⟩ := isCompact_univ.exists_bound_of_continuousOn hl.continuousOn
  have hO' (y z : G) : log (F y) - log (F z) ≤ 2 * O := by
    have h₁ := hO y (mem_univ y)
    have h₂ := hO z (mem_univ z)
    rw [Real.norm_eq_abs] at h₁ h₂
    linarith only [(abs_le.mp h₁).2, (abs_le.mp h₂).1]
  have he : (fun y ↦ exp (log (F y))) = F := funext fun y ↦ exp_log (hF₀ _)
  have he' : (fun z ↦ log (hconv G F F z)) = convLog V 4 0 := by
    funext z
    simp only [convLog, conv4, F, f, zero_mul, add_zero]
  have hp := remaining_nonneg hb
  intro a x
  refine bound_of_trace (convLog_conj hvc 4 0) (Dmat a) (D_real a) (fun y ↦ ?_) x
  let t := arccos (cos a) / 4
  have ht₀ : 0 ≤ t := by unfold t; exact div_nonneg (arccos_nonneg _) (by norm_num)
  have ht₁ : t ≤ π / 2 := by
    unfold t; linarith only [arccos_le_pi (cos a), pi_pos]
  have hstep : ∀ z, -(16 * remaining b * t ^ 2) ≤
      secondDiff (fun z ↦ log (F z)) (Dmat t ^ 2) z := first_convolution hv hvc hs hb ht₀ ht₁
  have h := neg_le_secondDiff_log_hconv hl (fun g u ↦ by rw [hFc]) hstep hO' y
  have he₄ : (Dmat t ^ 2) ^ 2 = Dmat (arccos (cos a)) := by
    rw [sq, sq, ← D_add, ← D_add]
    congr 1
    unfold t
    ring
  rw [he, he', he₄] at h
  refine le_trans ?_ h
  have hh : 16 * t ^ 2 ≤ a ^ 2 := by unfold t; linarith only [arc_sq a]
  linarith only [mul_le_mul_of_nonneg_left hh hp,
    mul_nonneg (mul_nonneg hp (sq_nonneg t)) (exp_pos (-(2 * (2 * O)))).le]

/-! ## The number of zooms -/

/-- On the initial segment above the cluster threshold, this function decreases
by at least one at every step. -/
def clock (b : ℝ) := 24576 * b + 6144 * Real.log (110592 * b)

theorem clock_drop (hp : 0 < remaining b) (hb : 0 < b) :
    clock (remaining b) + 1 ≤ clock b := by
  have h := Real.log_le_sub_one_of_pos (div_pos hp hb)
  rw [Real.log_div hp.ne' hb.ne'] at h
  have he : remaining b / b = 1 - 1 / (6144 * (1 + 4 * b)) := by
    unfold remaining
    field_simp
  rw [he] at h
  have he' : 24576 * (b - remaining b) + 6144 * (1 / (6144 * (1 + 4 * b))) = 1 := by
    unfold remaining
    field_simp
    ring
  rw [clock, clock, Real.log_mul (by norm_num) hp.ne', Real.log_mul (by norm_num) hb.ne']
  linarith only [h, he']

theorem clock_linear (hb : 0 < b) : clock b ≤ 30720 * b + 73728 := by
  have h₀ : Real.log 110592 ≤ 13 := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 110592)
      (show (110592 : ℝ) ≤ 2 ^ 17 by norm_num)
    rw [Real.log_pow] at hh
    push_cast at hh
    linarith only [hh, Real.log_two_lt_d9]
  rw [clock, Real.log_mul (by norm_num) hb.ne']
  linarith only [h₀, Real.log_le_sub_one_of_pos hb]

private lemma stiff_flat (hv : Continuous V) (hvc : ∀ g u, V (g * u * g⁻¹) = V u)
    (hs : Stiff V b) (hb : 0 ≤ b) (x y : G) : V x - V y ≤ 32 * b := by
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hv.continuousOn
  let a := arccos ((z⁻¹ * y).1.1 0 0).re
  have h₁ : a ^ 2 ≤ 16 := by
    have h : a ≤ 4 := (arccos_le_pi _).trans pi_le_four
    nlinarith only [h, show 0 ≤ a from arccos_nonneg _]
  have hh : ((z⁻¹ * y).1.1 0 0).re = cos a := by
    have h := su2HalfTrace_sq_le_one (z⁻¹ * y)
    change ((z⁻¹ * y).1.1 0 0).re ^ 2 ≤ 1 at h
    exact (cos_arccos (by nlinarith) (by nlinarith)).symm
  have h₂ := bound_of_trace hvc (z⁻¹ * y) hh (hs (arccos (cos a))) z
  rw [secondDiff, mul_inv_cancel_left, arccos_cos (arccos_nonneg _) (arccos_le_pi _)] at h₂
  have hm (w : G) : V w ≤ V z := hz (mem_univ w)
  linarith only [h₂, hm x, hm (z * (z⁻¹ * y)⁻¹), mul_le_mul_of_nonneg_left h₁ hb]

private lemma flat_of_clock (hv : Continuous V) (hvc : ∀ g u, V (g * u * g⁻¹) = V u)
    (hs : Stiff V b) (hb : 0 ≤ b) (k : ℕ) (hk : clock b ≤ k) (x y : G) :
    zoomLog V k x - zoomLog V k y ≤ 1 / 3456 := by
  induction k generalizing V b with
  | zero =>
    have hb' : b ≤ 1 / 110592 := by
      by_contra! h
      have hl := Real.log_nonneg (show 1 ≤ 110592 * b by linarith)
      rw [clock, Nat.cast_zero] at hk
      linarith only [h, hk, hl]
    rw [zoomLog]
    linarith only [stiff_flat hv hvc hs hb x y, hb']
  | succ k ih =>
    have hk' : clock (remaining b) ≤ k := by
      rcases (remaining_nonneg hb).eq_or_lt with h | h
      · rw [← h, clock, mul_zero, mul_zero, Real.log_zero, mul_zero, zero_add]
        exact Nat.cast_nonneg _
      · have hp := h.trans_le (remaining_le hb)
        rw [Nat.cast_succ] at hk
        linarith only [hk, clock_drop h hp]
    have he : zoomLog V (k + 1) = zoomLog (convLog V 4 0) k :=
      eq_zoomLog_of_step (V := fun j ↦ zoomLog V (j + 1)) (fun _ ↦ rfl) k
    rw [he]
    exact ih (continuous_convLog hv 4 0)
      (convLog_conj hvc 4 0) (zoom_loss hv hvc hs hb) (remaining_nonneg hb) hk'

theorem wilson_stiff {β : ℝ} (hβ : 0 ≤ β) : Stiff (fun y ↦ β * χ y) β := by
  intro t y
  have hu : (y.1.1 0 0).re ≤ 1 := by
    have h := su2HalfTrace_sq_le_one y
    change (y.1.1 0 0).re ^ 2 ≤ 1 at h
    nlinarith
  have h := mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr (cos_le_one t))
  rw [secondDiff, charPlaq_eq, charPlaq_eq, charPlaq_eq, D_neg,
    D_step, D_step, cos_neg, sin_neg]
  linarith only [mul_le_mul_of_nonneg_left h hβ,
    mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x := t)) hβ]

/-- The linear decrease holds on the initial segment itself, before any smallness
assumption on a Wilson box or its zooms. -/
theorem wilson_stiff_along {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) :
    Stiff (zoomLog (fun y ↦ β * χ y) k) (max 1 (β - (k : ℝ) / 30720)) := by
  have weaken {v : G → ℝ} {a d : ℝ} (h : Stiff v a) (had : a ≤ d) : Stiff v d := by
    intro t x
    refine le_trans ?_ (h t x)
    linarith only [mul_le_mul_of_nonneg_right had (sq_nonneg t)]
  induction k with
  | zero =>
    rw [zoomLog, Nat.cast_zero, zero_div, sub_zero]
    exact weaken (wilson_stiff hβ) (le_max_right _ _)
  | succ k ih =>
    have hv : Continuous (fun y ↦ β * χ y) :=
      continuous_const.mul (continuous_charPlaq G su2FundRep)
    have hc : ∀ g u : G, β * χ (g * u * g⁻¹) = β * χ u :=
      fun g u ↦ by rw [charPlaq_conj G su2FundRep]
    have hp : 1 ≤ max 1 (β - (k : ℝ) / 30720) := le_max_left _ _
    rw [zoomLog, Nat.cast_succ]
    refine weaken (zoom_loss (continuous_zoomLog hv k) (zoomLog_conj hc k) ih
      (zero_le_one.trans hp)) ((remaining_le_sub hp).trans ?_)
    rcases le_total 1 (β - (k : ℝ) / 30720) with h | h
    · rw [max_eq_right h]
      refine le_trans (le_of_eq ?_) (le_max_right _ _)
      ring
    · rw [max_eq_left h]
      exact le_trans (by norm_num : (1 : ℝ) - 1 / 30720 ≤ 1) (le_max_left _ _)

open Aperanton.WeightedMoveCurvature4D (PaidTail paidTail_of_osc)

/-- Explicit cutoff for the integrated move curvatures at arbitrary SU(2) coupling. -/
theorem wilson_paid_of_clock {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) (hk : clock β ≤ k) :
    PaidTail χ β (k + 1) := by
  have hc := continuous_charPlaq G su2FundRep
  have hvc := charPlaq_conj G su2FundRep
  exact paidTail_of_osc hc hvc hβ
    (flat_of_clock (V := fun y ↦ β * χ y) (continuous_const.mul hc)
      (fun g u ↦ by rw [hvc]) (wilson_stiff hβ) hβ k hk)

/-- A single linear cutoff works on the whole interval, independently of the side
and the number of subsequent weighted curvature integrals. -/
theorem wilson_paid_linear {B β : ℝ} (hβ : 0 ≤ β) (hB : β ≤ B)
    (k : ℕ) (hk : 30720 * B + 73728 ≤ k) : PaidTail χ β (k + 1) := by
  apply wilson_paid_of_clock hβ
  rcases hβ.eq_or_lt with h | h
  · rw [← h, clock, mul_zero, mul_zero, Real.log_zero, mul_zero, zero_add]
    exact Nat.cast_nonneg _
  · linarith only [clock_linear h, hB, hk]

end

end Aperanton.WilsonZoomStiffness
