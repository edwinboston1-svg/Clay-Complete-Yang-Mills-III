/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.EndOfTheHierarchyFromALevelOfSquareMeanAtMostOneEighth4D
import Aperanton.TransverseVarianceAndTheLossOfStiffnessAlongTheWilsonHierarchyOfSU24D

/-!
# The cold boundary of the SU(2) Wilson hierarchy

At a fixed convolution endpoint, two rotations transverse to the diagonal circle
give an integrated squared displacement at least `1/(2 b + 4)` in the normalized
intermediate law. The proof uses Haar invariance and the lower second difference
of the log weight. It requires no differentiability of that weight.

Both factors in the convolution contribute this displacement. Subdividing the
angular increment removes the fourth-order remainder from the sine. A log weight
of stiffness at most `b > 0` therefore has convolution square of stiffness at most
`b/2 - b/(12*(b+2))`. The two convolutions of its fourth power give a decrease
of at least `b/(8*(b+1))` in the upper bound at each level.

For the Wilson weight at coupling β this puts all sides below the cold threshold
by level `k+4` for every natural k with `8 β + 8 log(512 β) ≤ k`. The conclusion
bounds the actual periodic-box comparison at every subsequent level. The earlier
levels are where a reversal of the two thresholds would have to occur.
-/

set_option autoImplicit false

open Real Filter Topology MeasureTheory Set
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SU2HotWitness (Dmat su2_mul_entry00 su2_mul_entry10 continuous_entry)
open Aperanton.BondMoveDecimation4D
open Aperanton.EndOfTheHierarchyOfACompactConnectedGroup4D
open Aperanton.WilsonZoomStiffness
open private bound_of_trace arc_sq D_add stiff_flat D_neg from
  Aperanton.TransverseVarianceAndTheLossOfStiffnessAlongTheWilsonHierarchyOfSU24D

namespace Aperanton.WilsonTransverseBoundary

noncomputable section
local notation "G" => SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μ₀" => probHaar SU2Group

private def turn (u : ℂ) (hu : Complex.normSq u = 1) (t : ℝ) : G :=
  su2OfPair (cos t) (u * sin t) (by
    rw [map_mul, hu, one_mul]
    simp only [Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero]
    simpa only [sq] using cos_sq_add_sin_sq t)

private lemma inv_turn (u : ℂ) (hu : Complex.normSq u = 1) (t : ℝ) :
    (turn u hu t)⁻¹ = turn u hu (-t) := by
  unfold turn
  rw [su2OfPair_inv, su2_eq_iff_col0]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

private def test (u : ℂ) (y : G) : ℝ :=
  (u * y.1.1 0 0 * star (y.1.1 1 0)).re

private lemma test_ct (u : ℂ) : Continuous (test u) :=
  Complex.continuous_re.comp
    ((continuous_const.mul (continuous_entry 0 0)).mul (continuous_entry 1 0).star)

private lemma test_norm (y : G) : test 1 y ^ 2 + test Complex.I y ^ 2 ≤ transverse y := by
  have h := su2_col0_normSq_sum y
  have h0 := Complex.normSq_nonneg (y.1.1 1 0)
  have ht := mul_le_mul_of_nonneg_right
    (show Complex.normSq (y.1.1 0 0) ≤ 1 by linarith) h0
  simp only [test, transverse, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im] at ht ⊢
  linarith only [ht]

private lemma test_eq (u : ℂ) (hu : Complex.normSq u = 1) (t : ℝ) (y : G) :
    test u (turn u hu t * y) = (cos t ^ 2 - sin t ^ 2) * test u y +
      sin t * cos t * (1 - 2 * transverse y) := by
  have h0 : (turn u hu t).1.1 0 0 = ↑(cos t) := rfl
  have h1 : (turn u hu t).1.1 1 0 = u * ↑(sin t) := rfl
  have h11 : (turn u hu t).1.1 1 1 = ↑(cos t) := by simp [turn, -Complex.ofReal_cos]
  have ha := su2_col0_normSq_sum y
  rw [test, su2_mul_entry00, su2_mul_entry10, h0, h1, h11]
  have he : u * ((↑(cos t) : ℂ) * y.1.1 0 0 - star (u * ↑(sin t)) * y.1.1 1 0) =
      ↑(cos t) * (u * y.1.1 0 0) - ↑(sin t) * y.1.1 1 0 := by
    have h : u * star u = 1 := by rw [Complex.star_def, Complex.mul_conj, hu]; simp
    rw [star_mul', show star (↑(sin t) : ℂ) = ↑(sin t) by simp [-Complex.ofReal_sin]]
    linear_combination -(↑(sin t) * y.1.1 1 0) * h
  rw [he]
  have hh : Complex.normSq (u * y.1.1 0 0) + transverse y = 1 := by
    rw [map_mul, hu, one_mul]; exact ha
  unfold test
  rw [show u * (↑(sin t) : ℂ) * y.1.1 0 0 = ↑(sin t) * (u * y.1.1 0 0) by ring]
  generalize u * y.1.1 0 0 = a at hh ⊢
  simp only [transverse, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im] at hh ⊢
  linear_combination sin t * cos t * hh

private lemma on_compact {f : G → ℝ} (hf : Continuous f) : Integrable f μ₀ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def gain (z : ℝ) := 2 * z - 2 * z ^ 2

private lemma two_shifts (r s p q d : ℝ) (h : (1 - d) * exp q ≤ exp (r / 2) * exp (s / 2)) :
    gain p * exp r + gain (-p) * exp s ≤ exp r + exp s - 2 * (1 - d) * exp q := by
  have h1 : exp r = exp (r / 2) ^ 2 := by rw [sq, ← exp_add, add_halves]
  have h2 : exp s = exp (s / 2) ^ 2 := by rw [sq, ← exp_add, add_halves]
  unfold gain
  rw [h1, h2]
  linarith only [h, sq_nonneg (exp (r / 2) - exp (s / 2) - p * (exp (r / 2) + exp (s / 2))),
    sq_nonneg (p * (exp (r / 2) - exp (s / 2)))]

private lemma haar_diff {f W : G → ℝ} (hf : Continuous f) (hW : Continuous W)
    (g : G) (d : ℝ) (hd : ∀ x, -2 * d ≤ W (g⁻¹ * x) + W (g * x) - 2 * W x) :
    (∫ x, (gain (f (g * x)) + gain (-f (g⁻¹ * x))) * exp (W x) ∂μ₀) ≤
      2 * d * ∫ x, exp (W x) ∂μ₀ := by
  let p (x : G) := exp (W x)
  let a (x : G) := gain (f x) * p (g⁻¹ * x)
  let b (x : G) := gain (-f x) * p (g * x)
  have hp : Continuous p := continuous_exp.comp hW
  have ha : Continuous a := by unfold a gain; fun_prop
  have hb : Continuous b := by unfold b gain; fun_prop
  have ht : (∫ x, a x + b x ∂μ₀) ≤
      ∫ x, p (g⁻¹ * x) + p (g * x) - 2 * (1 - d) * p x ∂μ₀ := by
    apply integral_mono (on_compact (ha.add hb)) (on_compact (by fun_prop))
    intro x
    apply two_shifts
    have hm := mul_le_mul_of_nonneg_right (add_one_le_exp (-d)) (exp_pos (W x)).le
    rw [← exp_add] at hm
    rw [← exp_add, show 1 - d = -d + 1 by ring]
    exact hm.trans (exp_le_exp.mpr (by linarith only [hd x]))
  have hi (z : G) : Integrable (fun x ↦ p (z * x)) μ₀ := on_compact (by fun_prop)
  rw [integral_add (on_compact ha) (on_compact hb),
    integral_sub (by exact (hi g⁻¹).add (hi g)) (by exact (on_compact hp).const_mul _),
    integral_add (hi g⁻¹) (hi g), integral_const_mul,
    integral_mul_left_eq_self, integral_mul_left_eq_self] at ht
  have e : (∫ x, (gain (f (g * x)) + gain (-f (g⁻¹ * x))) * exp (W x) ∂μ₀) =
      (∫ x, a x ∂μ₀) + (∫ x, b x ∂μ₀) := by
    rw [← integral_mul_left_eq_self a g, ← integral_mul_left_eq_self b g⁻¹,
        ← integral_add (f := fun x ↦ a (g * x)) (g := fun x ↦ b (g⁻¹ * x))
          (on_compact (by fun_prop)) (on_compact (by fun_prop))]
    simp only [a, b, p, inv_mul_cancel_left, mul_inv_cancel_left, add_mul]
  rw [e]
  change _ ≤ 2 * d * (∫ x, p x ∂μ₀)
  linarith only [ht]

private lemma finite_difference (u : ℂ) (hu : Complex.normSq u = 1) {W : G → ℝ}
    (hw : Continuous W) {b : ℝ} (hb : 0 < b)
    (hd : ∀ t y, -(4 * b * t ^ 2) ≤ W (turn u hu t * y) + W (turn u hu (-t) * y) - 2 * W y)
    (t : ℝ) (ht : t ≠ 0) :
    2 * (sin t / t) * cos t * (∫ y, (1 - 2 * transverse y) * exp (W y) ∂μ₀) -
      4 * b * ((cos t ^ 2 - sin t ^ 2) ^ 2 * (∫ y, test u y ^ 2 * exp (W y) ∂μ₀) +
        (sin t * cos t) ^ 2 * (∫ y, (1 - 2 * transverse y) ^ 2 * exp (W y) ∂μ₀)) ≤
      ∫ y, exp (W y) ∂μ₀ := by
  let f (x : G) := (2 * b * t) * test u x
  have h := haar_diff (f := f) (continuous_const.mul (test_ct u)) hw (turn u hu t)
    (2 * b * t ^ 2) (fun x ↦ by rw [inv_turn]; linarith only [hd t x])
  rw [inv_turn] at h
  let A (y : G) := (1 - 2 * transverse y) * exp (W y)
  let B (y : G) := test u y ^ 2 * exp (W y)
  let C (y : G) := (1 - 2 * transverse y) ^ 2 * exp (W y)
  have hx := continuous_transverse
  have hy := test_ct u
  have ha : Integrable A μ₀ := on_compact (by unfold A; fun_prop)
  have hb' : Integrable B μ₀ := on_compact (by unfold B; fun_prop)
  have hc : Integrable C μ₀ := on_compact (by unfold C; fun_prop)
  let m := 8 * b * t * sin t * cos t
  let l := 16 * b ^ 2 * t ^ 2
  let r := (cos t ^ 2 - sin t ^ 2) ^ 2
  let q := (sin t * cos t) ^ 2
  have he (x : G) : (gain (f (turn u hu t * x)) + gain (-f (turn u hu (-t) * x))) * exp (W x) =
      m * A x - l * (r * B x + q * C x) := by
    unfold gain f m l r q A B C
    rw [test_eq, test_eq, sin_neg, cos_neg]
    ring
  simp_rw [he] at h
  rw [integral_sub (ha.const_mul m) (by exact ((hb'.const_mul r).add (hc.const_mul q)).const_mul l),
    integral_const_mul, integral_const_mul, integral_add (hb'.const_mul r) (hc.const_mul q),
    integral_const_mul, integral_const_mul] at h
  change 2 * (sin t / t) * cos t * (∫ y, A y ∂μ₀) -
    4 * b * (r * (∫ y, B y ∂μ₀) + q * (∫ y, C y ∂μ₀)) ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < 4 * b * t ^ 2 by positivity)
  refine le_trans (le_of_eq ?_) (le_trans h (le_of_eq ?_))
  · unfold m l
    field_simp
    ring
  · ring

private lemma one_plane (u : ℂ) (hu : Complex.normSq u = 1) {W : G → ℝ}
    (hw : Continuous W) {b : ℝ} (hb : 0 < b)
    (hd : ∀ t y, -(4 * b * t ^ 2) ≤ W (turn u hu t * y) + W (turn u hu (-t) * y) - 2 * W y) :
    (∫ y, exp (W y) ∂μ₀) ≤ 4 * (∫ y, transverse y * exp (W y) ∂μ₀) +
      4 * b * (∫ y, test u y ^ 2 * exp (W y) ∂μ₀) := by
  let A := ∫ y, (1 - 2 * transverse y) * exp (W y) ∂μ₀
  let B := ∫ y, test u y ^ 2 * exp (W y) ∂μ₀
  let C := ∫ y, (1 - 2 * transverse y) ^ 2 * exp (W y) ∂μ₀
  have h : 2 * A - 4 * b * B ≤ ∫ y, exp (W y) ∂μ₀ := by
    have hc : Tendsto cos (𝓝[≠] (0:ℝ)) (𝓝 1) := by
      simpa using continuous_cos.continuousWithinAt (s := {0}ᶜ) (x := (0:ℝ)) |>.tendsto
    have hs : Tendsto sin (𝓝[≠] (0:ℝ)) (𝓝 0) := by
      simpa using continuous_sin.continuousWithinAt (s := {0}ᶜ) (x := (0:ℝ)) |>.tendsto
    have hl := (((Real.tendsto_sin_div_nhdsNE_zero.const_mul 2).mul hc).mul_const A).sub
      (((((hc.pow 2).sub (hs.pow 2)).pow 2).mul_const B).add
        (((hs.mul hc).pow 2).mul_const C) |>.const_mul (4 * b))
    have hj := le_of_tendsto hl (eventually_mem_nhdsWithin.mono
      (fun t ht ↦ finite_difference u hu hw hb hd t ht))
    simpa using hj
  have hp : Continuous (fun y ↦ exp (W y)) := continuous_exp.comp hw
  unfold A at h
  simp_rw [show ∀ y, (1 - 2 * transverse y) * exp (W y) =
      exp (W y) - 2 * (transverse y * exp (W y)) from fun _ ↦ by ring] at h
  rw [integral_sub (on_compact hp)
    (by exact (on_compact (continuous_transverse.mul hp)).const_mul 2), integral_const_mul] at h
  unfold B at h
  linarith only [h]

variable {V : G → ℝ} {b : ℝ}

/-- Both transverse rotations enter the convolution, also at a nonidentity endpoint. -/
theorem transverse_mass (hv : Continuous V) (hvc : ∀ g u, V (g * u * g⁻¹) = V u)
    (hs : Stiff V b) (hb : 0 < b) (x : G) :
    (∫ y, exp (V (y⁻¹ * x) + V y) ∂μ₀) / (2 * b + 4) ≤
      ∫ y, transverse y * exp (V (y⁻¹ * x) + V y) ∂μ₀ := by
  let W (y : G) := V (y⁻¹ * x) + V y
  have hw : Continuous W := (hv.comp (continuous_inv.mul continuous_const)).add hv
  have hh (u : ℂ) (hu : Complex.normSq u = 1) (t : ℝ) (y : G) :
      -(4 * b * t ^ 2) ≤ W (turn u hu t * y) + W (turn u hu (-t) * y) - 2 * W y := by
    have hc (g z : G) : V (g * z) = V (z * g) := by simpa [mul_assoc] using hvc g (z * g)
    have ht (z : G) : -(2 * b * t ^ 2) ≤ secondDiff V (turn u hu t) z :=
      bound_of_trace hvc (a := t) _ (by rfl)
        (fun w ↦ (neg_le_neg (mul_le_mul_of_nonneg_left (arc_sq t) (by positivity))).trans
          (hs _ w)) z
    have ha := ht (x * y⁻¹)
    have hd := ht y
    rw [secondDiff, inv_turn] at ha hd
    unfold W
    rw [mul_inv_rev, mul_inv_rev, inv_turn, inv_turn, neg_neg, hc _ x, hc _ x, hc y⁻¹ x,
      ← mul_assoc x y⁻¹ (turn u hu (-t)), ← mul_assoc x y⁻¹ (turn u hu t),
      hc (turn u hu t) y, hc (turn u hu (-t)) y]
    linarith only [ha, hd]
  have h₁ := one_plane 1 (by simp) hw hb (hh 1 _)
  have h₂ := one_plane Complex.I (by simp) hw hb (hh Complex.I _)
  have hct : Continuous (fun y ↦ exp (W y)) := continuous_exp.comp hw
  have hfi (u : ℂ) : Integrable (fun y ↦ test u y ^ 2 * exp (W y)) μ₀ :=
    on_compact (((test_ct u).pow 2).mul hct)
  have hi := integral_mono ((hfi 1).add (hfi Complex.I))
    (on_compact (continuous_transverse.mul hct)) (fun y ↦ by
      simp only [Pi.add_apply, Pi.mul_apply, ← add_mul]
      exact mul_le_mul_of_nonneg_right (test_norm y) (exp_pos _).le)
  simp only [Pi.add_apply, Pi.mul_apply] at hi
  rw [integral_add (hfi 1) (hfi Complex.I)] at hi
  rw [div_le_iff₀ (by positivity)]
  unfold W at h₁ h₂ hi
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left hi hb.le]

private lemma gibbs_tangent {W P : G → ℝ} (hw : Continuous W) (hp : Continuous P) :
    (∫ y, (P y - W y) * exp (W y) ∂μ₀) ≤
      (log (∫ y, exp (P y) ∂μ₀) - log (∫ y, exp (W y) ∂μ₀)) *
        ∫ y, exp (W y) ∂μ₀ := by
  let c := log (∫ y, exp (P y) ∂μ₀) - log (∫ y, exp (W y) ∂μ₀)
  have hW : Integrable (fun y ↦ exp (W y)) μ₀ := on_compact (continuous_exp.comp hw)
  have hP : Integrable (fun y ↦ exp (P y)) μ₀ := on_compact (continuous_exp.comp hp)
  have hi : Integrable (fun y ↦ (P y - W y) * exp (W y)) μ₀ :=
    on_compact ((hp.sub hw).mul (continuous_exp.comp hw))
  have hv : (∫ y, (P y - W y) * exp (W y) + (1 - c) * exp (W y) ∂μ₀) ≤
      ∫ y, exp (-c) * exp (P y) ∂μ₀ := by
    apply integral_mono (hi.add (hW.const_mul _)) (hP.const_mul _)
    intro y
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (P y - W y - c)) (exp_pos (W y)).le
    rw [← exp_add, show P y - W y - c + W y = -c + P y by ring, exp_add] at h
    simp only [Pi.add_apply]
    linarith only [h]
  rw [integral_add hi (hW.const_mul _), integral_const_mul, integral_const_mul] at hv
  have he : exp (-c) * (∫ y, exp (P y) ∂μ₀) = ∫ y, exp (W y) ∂μ₀ := by
    rw [show -c = log (∫ y, exp (W y) ∂μ₀) - log (∫ y, exp (P y) ∂μ₀) by unfold c; ring,
      Real.exp_sub, Real.exp_log (integral_exp_pos hW), Real.exp_log (integral_exp_pos hP),
      div_mul_cancel₀ _ (integral_exp_pos hP).ne']
  rw [he] at hv
  unfold c at hv
  linarith only [hv]

/-- Logarithm of the Haar convolution square of the Boltzmann weight. -/
def halfLog (V : G → ℝ) (x : G) :=
  log (hconv G (fun y ↦ exp (V y)) (fun y ↦ exp (V y)) x)

open Aperanton.SwapDefectOfTheWilsonLatticeFromTheSixthPowerMeanOfTheNormalizedWeight4D
  (integral_mul_inv_mul)

private lemma symmetry (hvc : ∀ g u, V (g * u * g⁻¹) = V u) (x : G) :
    (∫ y, transverse (y⁻¹ * x) * exp (V (y⁻¹ * x) + V y) ∂μ₀) =
      ∫ y, transverse y * exp (V (y⁻¹ * x) + V y) ∂μ₀ := by
  let F (y : G) := transverse y * exp (V (y⁻¹ * x) + V y)
  have he : ∀ y : G, F (y⁻¹ * x) = transverse (y⁻¹ * x) * exp (V (y⁻¹ * x) + V y) := by
    intro y
    unfold F
    rw [show (y⁻¹ * x)⁻¹ * x = x⁻¹ * y * (x⁻¹)⁻¹ by group, hvc, add_comm (V y)]
  have h := integral_mul_inv_mul
    G F 1 x
  simp only [one_mul, he] at h
  exact h

set_option maxHeartbeats 900000 in
-- The two pointwise gains and their integrated versions use the same translated Haar law.
private lemma half_gain (hv : Continuous V) (hvc : ∀ g u, V (g * u * g⁻¹) = V u)
    (hs : Stiff V b) (hb : 0 < b) (t : ℝ) (x : G) :
    -(4 * b * t ^ 2) + 2 * (2 / 3 * b * sin t ^ 2) / (2 * b + 4) ≤
      secondDiff (halfLog V) (Dmat t ^ 2) x := by
  let A (k y : G) := V (y⁻¹ * x * k) + V (y * k)
  let W (y : G) := V (y⁻¹ * x) + V y
  let p (y : G) := exp (W y)
  let Z := ∫ y, p y ∂μ₀
  let H (k y : G) := (A k y - W y) * p y
  let d := 2 / 3 * b * sin t ^ 2
  have hd : 0 ≤ d := by unfold d; positivity
  have hvx : Continuous (fun y : G ↦ y⁻¹ * x) := continuous_inv.mul continuous_const
  have hc (k : G) : Continuous (A k) :=
    (hv.comp (hvx.mul continuous_const)).add (hv.comp (continuous_id'.mul continuous_const))
  have hw : Continuous W := (hv.comp hvx).add hv
  have hp : Continuous p := continuous_exp.comp hw
  have hi (k : G) : Integrable (H k) μ₀ := on_compact (((hc k).sub hw).mul hp)
  have hX : Integrable (fun y ↦ transverse (y⁻¹ * x) * p y) μ₀ :=
    on_compact ((continuous_transverse.comp (continuous_inv.mul continuous_const)).mul hp)
  have hY : Integrable (fun y ↦ transverse y * p y) μ₀ := on_compact (continuous_transverse.mul hp)
  have hz : 0 < Z := integral_exp_pos (on_compact hp)
  have hm :
      (∫ y, -(4 * b * t ^ 2) * p y +
          d * (transverse (y⁻¹ * x) * p y + transverse y * p y) ∂μ₀) ≤
      ∫ y, H (Dmat t) y + H (Dmat t)⁻¹ y ∂μ₀ := by
    apply integral_mono (by exact ((on_compact hp).const_mul _).add ((hX.add hY).const_mul _))
      ((hi _).add (hi _))
    intro y
    have h₁ := transverse_gain hv hvc hs hb.le t (y⁻¹ * x)
    have h₂ := transverse_gain hv hvc hs hb.le t y
    rw [secondDiff] at h₁ h₂
    have hy : 0 ≤ p y := (exp_pos _).le
    simp only [Pi.add_apply]
    unfold H A W d
    linarith only [mul_le_mul_of_nonneg_right h₁ hy, mul_le_mul_of_nonneg_right h₂ hy]
  have hxy : Integrable (fun y ↦ transverse (y⁻¹ * x) * p y + transverse y * p y) μ₀ := hX.add hY
  rw [integral_add ((on_compact hp).const_mul _) (hxy.const_mul _),
    integral_const_mul, integral_const_mul, integral_add hX hY, integral_add (hi _) (hi _)] at hm
  have he : (∫ y, transverse (y⁻¹ * x) * p y ∂μ₀) = ∫ y, transverse y * p y ∂μ₀ := symmetry hvc x
  rw [he] at hm
  have hr : Z / (2 * b + 4) ≤ ∫ y, transverse y * p y ∂μ₀ := transverse_mass hv hvc hs hb x
  have hk (k : G) : (∫ y, H k y ∂μ₀) ≤ (halfLog V (x * k ^ 2) - halfLog V x) * Z := by
    unfold halfLog
    rw [hconv_exp_mul_sq hvc, hconv_exp_eq hvc]
    exact gibbs_tangent hw (hc k)
  rw [secondDiff, ← inv_pow]
  apply le_of_mul_le_mul_right _ hz
  have htr := mul_le_mul_of_nonneg_left hr hd
  rw [add_mul, div_mul_eq_mul_div, mul_div_assoc (2 * (2 / 3 * b * sin t ^ 2))]
  have h1 := hk (Dmat t)
  have h2 := hk (Dmat t)⁻¹
  unfold Z at h1 h2 htr ⊢
  unfold d at hm htr
  linarith only [hm, h1, h2, htr]

/-- An angular displacement can be subdivided without changing its quadratic cost. -/
private lemma subdivide {F : G → ℝ} {c r : ℝ}
    (h : ∀ t x, -(2 * c * t ^ 2) - r * t ^ 4 ≤ secondDiff F (Dmat t) x) (t : ℝ) (x : G) :
    -(2 * c * t ^ 2) - (r / 4) * t ^ 4 ≤ secondDiff F (Dmat t) x := by
  let u := t / 2
  let a := Dmat u
  have ht : Dmat t = a * a := by unfold a u; rw [← D_add, add_halves]
  have eq : secondDiff F (Dmat t) x = secondDiff F a (x * a) +
      secondDiff F a (x * a⁻¹) + 2 * secondDiff F a x := by
    rw [ht]
    simp only [secondDiff, mul_inv_rev, mul_assoc, mul_inv_cancel, inv_mul_cancel, mul_one]
    ring
  rw [eq]
  have h0 : -(2 * c * t ^ 2) - r / 4 * t ^ 4 = 4 * (-(2 * c * u ^ 2) - r * u ^ 4) := by
    unfold u; ring
  rw [h0]
  unfold a
  linarith only [h u (x * Dmat u), h u (x * (Dmat u)⁻¹), h u x]

private lemma quadratize {F : G → ℝ} {c r : ℝ}
    (h : ∀ t x, -(2 * c * t ^ 2) - r * t ^ 4 ≤ secondDiff F (Dmat t) x) : Stiff F c := by
  have hh (n : ℕ) : ∀ t x, -(2 * c * t ^ 2) - r * (1 / 4) ^ n * t ^ 4 ≤
      secondDiff F (Dmat t) x := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [pow_succ, ← mul_assoc r, ← div_eq_mul_one_div]
      exact subdivide ih
  intro t x
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 4)
    (by norm_num)
  have hh' := le_of_tendsto (tendsto_const_nhds (x := -(2 * c * t ^ 2)) |>.sub
    ((ht.const_mul r).mul_const (t ^ 4))) (Eventually.of_forall fun n ↦ hh n t x)
  simpa using hh'

private lemma sin_fourth (t : ℝ) : t ^ 2 - t ^ 4 ≤ sin t ^ 2 := by
  have key (s : ℝ) (h : 0 ≤ s) : s ^ 2 - s ^ 4 ≤ sin s ^ 2 := by
    linarith only [sq_nonneg (sin s - s), mul_le_mul_of_nonneg_left (sin_ge_sub_cube h) h,
      sq_nonneg (s ^ 2)]
  rcases le_total 0 t with h|h
  · exact key t h
  · simpa only [neg_sq, sin_neg, show (-t) ^ 4=t ^ 4 by ring] using key (-t) (by linarith)

/-- Stiffness after the convolution of two copies of the same central weight. -/
def halfStep (b : ℝ) : ℝ := b / 2 - b / (12 * (b + 2))

private lemma half_pos (hb : 0 < b) : 0 < halfStep b := by
  unfold halfStep
  rw [sub_pos, div_lt_iff₀ (by positivity)]
  nlinarith

theorem half_stiff (hv : Continuous V) (hvc : ∀ g u, V (g * u * g⁻¹) = V u)
    (hs : Stiff V b) (hb : 0 < b) : Stiff (halfLog V) (halfStep b) := by
  apply quadratize (r := b / (12 * (2 * b + 4)))
  intro t x
  have e : Dmat t = Dmat (t / 2) ^ 2 := by rw [sq, ← D_add, add_halves]
  rw [e]
  refine le_trans ?_ (half_gain hv hvc hs hb (t / 2) x)
  have h := mul_le_mul_of_nonneg_left (sin_fourth (t / 2))
    (show 0 ≤ 2 * (2 / 3 * b) / (2 * b + 4) by positivity)
  unfold halfStep
  rw [show 2 * b + 4 = 2 * (b + 2) by ring] at h ⊢
  field_simp at h ⊢
  linarith only [h]

open Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D
  (convLog conv4 convLog_conj continuous_convLog)

/-- One upper bound for the two successive convolutions of the fourth power. -/
def nextBound (b : ℝ) : ℝ := b - b / (8 * (b + 1))

private lemma half_twice (hb : 0 < b) : halfStep (halfStep (4 * b)) ≤ nextBound b := by
  have h : 11 * b / 6 ≤ halfStep (4 * b) := by
    unfold halfStep
    field_simp
    nlinarith
  have h₀ := half_pos (show 0 < 4 * b by positivity)
  have h₁ : (11 * b / 6) / (12 * (11 * b / 6 + 2)) ≤
      halfStep (4 * b) / (12 * (halfStep (4 * b) + 2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h]
  rw [halfStep, nextBound]
  refine le_trans (sub_le_sub_left h₁ _) ?_
  unfold halfStep
  field_simp
  nlinarith [sq_nonneg b, pow_pos hb 3]

theorem zoom_stiff (hv : Continuous V) (hvc : ∀ g u, V (g * u * g⁻¹) = V u)
    (hs : Stiff V b) (hb : 0 < b) : Stiff (convLog V 4 0) (nextBound b) := by
  let U := fun y ↦ 4 * V y
  let F := fun y ↦ exp (U y)
  have hu : Continuous U := continuous_const.mul hv
  have huc : ∀ g u, U (g * u * g⁻¹) = U u := fun g u ↦ by unfold U; rw [hvc]
  have hs' : Stiff U (4 * b) := by
    intro a y
    have h := hs a y
    unfold U secondDiff
    unfold secondDiff at h
    linarith only [h]
  have hf : Continuous F := continuous_exp.comp hu
  have hfc : ∀ g u, F (g * u * g⁻¹) = F u := fun g u ↦ by unfold F; rw [huc]
  have hp (z : G) := Aperanton.EachZoom4D.hconv_pos_of hf hf
    (fun _ ↦ exp_pos _) (fun _ ↦ exp_pos _) z
  have hl : Continuous (halfLog U) := (continuous_hconv G hf hf).log (fun z ↦ (hp z).ne')
  have hlc : ∀ g u, halfLog U (g * u * g⁻¹) = halfLog U u :=
    fun g u ↦ congrArg log (hconv_conj G hfc hfc g u)
  have he : (fun y ↦ exp (halfLog U y)) = hconv G F F := funext fun y ↦ exp_log (hp y)
  have h2 : halfLog (halfLog U) = convLog V 4 0 := by
    change (fun x ↦ log (hconv G (fun y ↦ exp (halfLog U y)) (fun y ↦ exp (halfLog U y)) x)) = _
    rw [he]
    funext x
    simp only [convLog, conv4, F, U, zero_mul, add_zero]
  have ht := half_stiff hl hlc (half_stiff hu huc hs' (by positivity)) (half_pos (by positivity))
  rw [h2] at ht
  intro t x
  exact (neg_le_neg (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (half_twice hb) (by norm_num)) (sq_nonneg t))).trans (ht t x)

/-- The number of steps charged before the small-oscillation estimates apply. -/
def depth (b : ℝ) := 8 * b + 8 * log (512 * b)

private lemma next_pos (hb : 0 < b) : 0 < nextBound b := by
  unfold nextBound
  rw [sub_pos, div_lt_iff₀ (by positivity)]
  nlinarith

private lemma depth_drop (hb : 0 < b) : depth (nextBound b) + 1 ≤ depth b := by
  have hp := next_pos hb
  have h := Real.log_le_sub_one_of_pos (div_pos hp hb)
  rw [Real.log_div hp.ne' hb.ne'] at h
  have he : nextBound b / b = 1 - 1 / (8 * (b + 1)) := by unfold nextBound; field_simp
  rw [he] at h
  have hi : 8 * (b - nextBound b) + 8 * (1 / (8 * (b + 1))) = 1 := by
    unfold nextBound
    field_simp
    ring
  rw [depth, depth, Real.log_mul (by norm_num) hp.ne', Real.log_mul (by norm_num) hb.ne']
  linarith only [h, hi]

private lemma oscillation (hv : Continuous V) (hvc : ∀ g u, V (g * u * g⁻¹) = V u)
    (hs : Stiff V b) (hb : 0 ≤ b) (k : ℕ) (hk : depth b ≤ k) (x y : G) :
    zoomLog V k x - zoomLog V k y ≤ 1 / 16 := by
  induction k generalizing V b with
  | zero =>
    have h : b ≤ 1 / 512 := by
      by_contra! hn
      have ht := Real.log_nonneg (show 1 ≤ 512 * b by linarith)
      rw [depth, Nat.cast_zero] at hk
      linarith
    rw [zoomLog]
    linarith only [stiff_flat hv hvc hs hb x y, h]
  | succ k ih =>
    have he : zoomLog V (k + 1) = zoomLog (convLog V 4 0) k :=
      eq_zoomLog_of_step (V := fun j ↦ zoomLog V (j + 1)) (fun _ ↦ rfl) k
    rw [he]
    have hc := continuous_convLog hv 4 0
    have hh := convLog_conj hvc 4 0
    rcases hb.eq_or_lt with h|h
    · subst b
      refine ih hc hh (zoom_loss hv hvc hs le_rfl) (remaining_nonneg le_rfl) ?_
      simp [remaining, depth]
    · refine ih hc hh (zoom_stiff hv hvc hs h) (next_pos h).le ?_
      rw [Nat.cast_succ] at hk
      linarith only [hk, depth_drop h]

open Aperanton.OneZoomOfTheHierarchyInTheSquareMeanAndTheColdEndOfAChainOnEverySide4D
  (zoomSq zoomSq_nonneg abs_convLog_sub_le neg_log_one_sub_le_two_mul)
open Aperanton.EndOfTheHierarchyFromALevelOfSquareMeanAtMostOneEighth4D
  (zoomSq_le_one_eighth_of_abs_sub_le zoomSq_levelFun_add_le)
open Aperanton.ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D
  (levelFun levelDefect levelSet levelSet_succ)
open Aperanton.WeightedMoveCurvature4D (PaidTail paidTail_of_osc)
open Aperanton.EachZoom4D (levelFun_succ_eq_zoomLog)

private lemma from_sixteenth (hv : Continuous V) (k : ℕ)
    (h : ∀ x y, zoomLog V k x - zoomLog V k y ≤ 1 / 16) (x y : G) :
    zoomLog V (k + 3) x - zoomLog V (k + 3) y ≤ 1 / 3456 := by
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (continuous_zoomLog hv k).continuousOn
  have eq (j : ℕ) : levelFun V 1 j = zoomLog V j := by
    cases j with
    | zero => rfl
    | succ j => simpa only [one_mul] using levelFun_succ_eq_zoomLog V 1 j
  have hc (u : G) : |levelFun V 1 k u - (zoomLog V k z - 1 / 32)| ≤ 1 / 32 := by
    rw [eq, abs_le]
    have hm : zoomLog V k u ≤ zoomLog V k z := hz (mem_univ u)
    constructor <;> linarith only [hm, h z u]
  have h1 : levelSet 1 k = 1 := by simp [levelSet]
  have he := zoomSq_le_one_eighth_of_abs_sub_le hv zero_le_one k hc (by
    rw [h1]
    have ht := Real.exp_bound_div_one_sub_of_interval
      (x := 2 * (4 * 1 * (1 / 32))) (by norm_num) (by norm_num)
    linarith only [ht])
  have hm := zoomSq_levelFun_add_le hv 1 k he 2
  rw [eq, levelSet_succ, mul_one] at hm
  have hb : zoomSq G (zoomLog V (k + 2)) 4 ^ 2 ≤ 1 / 40000 := by
    exact (pow_le_pow_left₀ (zoomSq_nonneg _ _ _) hm 2).trans (by norm_num)
  have ht (u : G) := abs_convLog_sub_le (continuous_zoomLog hv (k + 2)) 4
    (show zoomSq G (zoomLog V (k + 2)) 4 < 1 by linarith only [hm]) u
  have hn := neg_log_one_sub_le_two_mul (sq_nonneg (zoomSq G (zoomLog V (k + 2)) 4))
    (by linarith only [hb])
  rw [show k + 3 = (k + 2) + 1 by omega, zoomLog]
  linarith only [(abs_le.mp (ht x)).2, (abs_le.mp (ht y)).1, hn, hb]

/-- All sides at once for the SU(2) Wilson hierarchy starting at the original coupling. -/
theorem paid_after_depth {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) (hk : depth β ≤ k) :
    PaidTail χ β (k + 4) := by
  have hc := continuous_charPlaq G su2FundRep
  have hh := charPlaq_conj G su2FundRep
  have hv : Continuous (fun y ↦ β * χ y) := continuous_const.mul hc
  exact paidTail_of_osc hc hh hβ (k := k + 3) (from_sixteenth hv k
    (oscillation hv (fun g u ↦ by rw [hh]) (wilson_stiff hβ) hβ k hk))

/-- Uniform comparison at every later level, with no side restriction. -/
theorem all_sides_after_depth {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) (hk : depth β ≤ k)
    (j N : ℕ) : |levelDefect χ β (k + 4 + j) N| ≤ 21 / 2048 := by
  have h := (paid_after_depth hβ k hk).2.2 j N
  have h0 := Finset.sum_nonneg (s := Finset.range j)
    (fun i _ ↦ Aperanton.WeightedMoveCurvature4D.tailWeight_nonneg i)
  linarith only [h, h0]

/-- The matched-box implication on the full range above the depth bound. -/
theorem cold_boundary_after_depth {β : ℝ} (hβ : 0 ≤ β) {k : ℕ}
    (hk : depth β + 4 ≤ k) (N : ℕ) :
    levelDefect χ β (k + 1) N ≤ 1 / 80 → levelDefect χ β k (2 * N) ≤ 1 / 10 := by
  intro _
  by_cases hn : 4 ≤ k
  · have e : depth β ≤ ((k - 4 : ℕ) : ℝ) := by rw [Nat.cast_sub hn]; push_cast; linarith
    have h := all_sides_after_depth hβ (k - 4) e 0 (2 * N)
    rw [Nat.sub_add_cancel hn] at h
    exact (le_abs_self _).trans (h.trans (by norm_num))
  · have hh : β ≤ 1 / 512 := by
      by_contra! he
      have hp := log_nonneg (show 1 ≤ 512 * β by linarith)
      have ht : (k : ℝ) < 4 := by exact_mod_cast Nat.lt_of_not_ge hn
      unfold depth at hk
      linarith
    exact ((Aperanton.WeightedMoveCurvature4D.levelDefect_small_setting
      su2GaugeCarrier hβ (by norm_num; linarith) k (2 * N)).2.trans
        (by linarith only [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := k)]))

end
end Aperanton.WilsonTransverseBoundary
