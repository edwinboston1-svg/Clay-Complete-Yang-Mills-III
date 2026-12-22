/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ComplexWilsonBoxesDominatedAfterOneCommonBulkDivision4D

/-!
# The relative complex tilt of two retained Wilson fields

Use the radial Wronskian at two arbitrary complex couplings. The
comparison with a third, real, ray bounds its norm by the real flux.
This controls the difference of logarithmic derivatives in the
staple length, uniformly in both the field and the size of the torus.
Pair the stars in any order before estimating a relative tilt.

Minimize the sum of the absolute differences of radii over all
permutations of a reference profile. Integrate the resulting
cosine bound against the modulus of the decimated weight. This
gives a lower bound on the full Wilson partition function, and
a nonvanishing estimate for arbitrary positive mixtures inside
a ball for the matching distance.
-/

namespace Aperanton.TheRelativePhaseBetweenTwoRetainedWilsonFieldsAtComplexCoupling4D

open MeasureTheory Filter Set Topology
open scoped ComplexConjugate
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.PerfectCoverDecimation4D
open Aperanton.ComplexCouplingStripTwoConstants4D
open Aperanton.TheRightHalfPlaneForEveryDecimatedWilsonWeightOfSU24D
open Aperanton.LinkForceSchwingerDyson4D

open Aperanton.ComplexWilsonBoxesDominatedAfterOneCommonBulkDivision4D

set_option autoImplicit false
noncomputable section

local notation "haarMoment" =>
  Aperanton.TheRightHalfPlaneForEveryDecimatedWilsonWeightOfSU24D.moment
local notation "G" => SU2Group
local notation "μH" => probHaar SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep

def cross (z w s : ℂ) :=
  s ^ 3 * (velocity z s * field w s - field z s * velocity w s)

theorem cross_deriv (z w s : ℂ) :
    HasDerivAt (cross z w) (4 * s ^ 3 * (z ^ 2 - w ^ 2) * field z s * field w s) s := by
  have hd := (hasDerivAt_pow 3 s).mul (((velocity_deriv z s).mul (field_deriv w s)).sub
    ((field_deriv z s).mul (velocity_deriv w s)))
  refine hd.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply]
  push_cast
  linear_combination s ^ 2 * field w s * equation z s - s ^ 2 * field z s * equation w s

theorem flux_upper {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    flux x s ≤ s ^ 3 * (2 * ‖field x s‖ ^ 2) := by
  have h := rate_bound (mul_pos hs hx)
  rw [rate, Complex.ofReal_mul, norm_div] at h
  have hf := (div_le_iff₀ (norm_pos_iff.mpr (field_ne x s))).mp h
  have he : flux x s = s ^ 3 * (conj (field x s) * haarMoment 1 (s * (x : ℂ))).re := by
    simp [flux, field, ray, Complex.mul_re]
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj]
  exact (mul_le_mul_of_nonneg_left hf (norm_nonneg (field x s))).trans_eq (by ring)

def scaleCost (z w : ℂ) (x : ℝ) := ‖z ^ 2 - w ^ 2‖ / x

def amplification (z w : ℂ) (x s : ℝ) :=
  ‖field z s‖ * ‖field w s‖ / ‖field x s‖ ^ 2

theorem scaleCost_nn (z w : ℂ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ scaleCost z w x :=
  div_nonneg (norm_nonneg _) hx

theorem amplification_nn (z w : ℂ) (x s : ℝ) : 0 ≤ amplification z w x s := by
  unfold amplification
  positivity

variable {z w : ℂ} {x : ℝ}

theorem magnitudes (hz : x ^ 2 ≤ (z ^ 2).re) (hw : x ^ 2 ≤ (w ^ 2).re)
    {t s : ℝ} (ht : 0 ≤ t) (hs : t ≤ s) :
    ‖field z t‖ * ‖field w t‖ ≤ ‖field x t‖ ^ 2 * amplification z w x s := by
  unfold amplification
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos (norm_pos_iff.mpr (field_ne x s)) _)]
  have ha := mul_le_mul (magnitude hz ht hs) (magnitude hw ht hs)
    (by positivity) (by positivity)
  convert ha using 1 <;> ring

theorem cross_speed (hx : 0 < x) (hz : x ^ 2 ≤ (z ^ 2).re)
    (hw : x ^ 2 ≤ (w ^ 2).re) {t s : ℝ} (ht : 0 ≤ t) (hs : t ≤ s) :
    ‖4 * (t : ℂ) ^ 3 * (z ^ 2 - w ^ 2) * field z t * field w t‖ ≤
      t ^ 3 * (x : ℂ).re * density x t * (scaleCost z w x * amplification z w x s) := by
  have hd : 4 * ‖field x t‖ ^ 2 ≤ density x t := by
    unfold density field ray
    rw [Complex.normSq_eq_norm_sq]
    exact le_add_of_nonneg_right (Complex.normSq_nonneg _)
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht,
    Complex.ofReal_re, show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]
  calc
    _ = t ^ 3 * ‖z ^ 2 - w ^ 2‖ * (4 * (‖field z t‖ * ‖field w t‖)) := by ring
    _ ≤ t ^ 3 * ‖z ^ 2 - w ^ 2‖ * (density x t * amplification z w x s) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (mul_le_mul_of_nonneg_left (magnitudes hz hw ht hs) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hd (amplification_nn _ _ _ _)
    _ = _ := by
      unfold scaleCost
      field_simp

theorem cross_flux (hx : 0 < x) (hz : x ^ 2 ≤ (z ^ 2).re)
    (hw : x ^ 2 ≤ (w ^ 2).re) {s : ℝ} (hs : 0 ≤ s) :
    ‖cross z w s‖ ≤ flux x s * (scaleCost z w x * amplification z w x s) := by
  let A := scaleCost z w x * amplification z w x s
  have hc : ContinuousOn (fun t : ℝ ↦ cross z w t) (Icc 0 s) :=
    fun t _ ↦ (cross_deriv z w t).comp_ofReal.continuousAt.continuousWithinAt
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary hc
    (fun t _ ↦ (cross_deriv z w t).comp_ofReal.hasDerivWithinAt)
    (by simp [cross,flux] : ‖cross z w ((0 : ℝ) : ℂ)‖ ≤ flux x 0 * A)
    (fun t ↦ (flux_deriv x t).mul_const A)
    (fun _ ht ↦ cross_speed hx hz hw ht.1 ht.2.le) (right_mem_Icc.mpr hs)

theorem cross_bound (hx : 0 < x) (hz : x ^ 2 ≤ (z ^ 2).re)
    (hw : x ^ 2 ≤ (w ^ 2).re) {s : ℝ} (hs : 0 < s) :
    ‖velocity z s * field w s - field z s * velocity w s‖ ≤
      2 * scaleCost z w x * (‖field z s‖ * ‖field w s‖) := by
  have h := (cross_flux hx hz hw hs.le).trans
    (mul_le_mul_of_nonneg_right (flux_upper hx hs)
      (mul_nonneg (scaleCost_nn z w hx.le) (amplification_nn _ _ _ _)))
  rw [cross, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] at h
  refine le_of_mul_le_mul_left (h.trans_eq ?_) (pow_pos hs 3)
  have hn := norm_pos_iff.mpr (field_ne x s)
  unfold amplification
  field_simp

theorem ray_ne (hp : 0 < z.re) {s : ℝ} (hs : 0 ≤ s) : field z s ≠ 0 := by
  rcases hs.eq_or_lt with h | h
  · simp [← h, field, ray, TheRightHalfPlaneForEveryDecimatedWilsonWeightOfSU24D.moment_zero]
  exact moment_ne_zero (by simpa using mul_pos h hp)

def drift (z w : ℂ) (s : ℝ) :=
  velocity z (max s 0 : ℝ) / field z (max s 0 : ℝ) -
    velocity w (max s 0 : ℝ) / field w (max s 0 : ℝ)

theorem drift_cont (hp : 0 < z.re) (hq : 0 < w.re) : Continuous (drift z w) := by
  have hc : Continuous (fun t : ℝ ↦ ((max t 0 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_id.max continuous_const)
  have hv (v : ℂ) : Continuous (velocity v) :=
    continuous_iff_continuousAt.mpr fun t ↦ (velocity_deriv v t).continuousAt
  have hf (v : ℂ) : Continuous (field v) :=
    continuous_iff_continuousAt.mpr fun t ↦ (field_deriv v t).continuousAt
  exact (((hv z).comp hc).div ((hf z).comp hc) (fun t ↦ ray_ne hp (le_max_right t 0))).sub
    (((hv w).comp hc).div ((hf w).comp hc) (fun t ↦ ray_ne hq (le_max_right t 0)))

theorem drift_bound (hx : 0 < x) (hp : 0 < z.re) (hq : 0 < w.re)
    (hz : x ^ 2 ≤ (z ^ 2).re) (hw : x ^ 2 ≤ (w ^ 2).re) (s : ℝ) :
    ‖drift z w s‖ ≤ 2 * scaleCost z w x := by
  have hs := le_max_right s 0
  rcases hs.eq_or_lt with h | h
  · have h0 : haarMoment 1 0 = 0 := by
      have ha := radial 0
      norm_num at ha
      exact ha
    simp [drift, ← h, velocity, h0, scaleCost_nn z w hx.le]
  rw [drift, div_sub_div _ _ (ray_ne hp hs) (ray_ne hq hs), norm_div, norm_mul,
    div_le_iff₀ (mul_pos (norm_pos_iff.mpr (ray_ne hp hs)) (norm_pos_iff.mpr (ray_ne hq hs)))]
  simpa only [mul_comm (field z _)] using cross_bound hx hz hw h

def cumulative (z w : ℂ) (t : ℝ) := ∫ s in (0 : ℝ)..t, drift z w s

theorem cumulative_deriv (hp : 0 < z.re) (hq : 0 < w.re) (s : ℝ) :
    HasDerivAt (cumulative z w) (drift z w s) s := by
  have hc := drift_cont hp hq
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem cumulative_distance (hx : 0 < x) (hp : 0 < z.re) (hq : 0 < w.re)
    (hz : x ^ 2 ≤ (z ^ 2).re) (hw : x ^ 2 ≤ (w ^ 2).re) (a b : ℝ) :
    ‖cumulative z w a - cumulative z w b‖ ≤ 2 * scaleCost z w x * |a - b| := by
  have hc := drift_cont hp hq
  unfold cumulative
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 b)
    (hc.intervalIntegrable b a), add_sub_cancel_left]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ drift_bound hx hp hq hz hw t

theorem cumulative_ratio (hp : 0 < z.re) (hq : 0 < w.re) {a : ℝ} (ha : 0 ≤ a) :
    field z a / field w a = Complex.exp (cumulative z w a) := by
  let f := fun s : ℝ ↦ field z s / field w s * Complex.exp (-cumulative z w s)
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivAt f 0 s := by
    have hz := ray_ne hp hs
    have hw := ray_ne hq hs
    have h := ((field_deriv z s).comp_ofReal.div (field_deriv w s).comp_ofReal hw).mul
      (cumulative_deriv hp hq s).neg.cexp
    refine h.congr_deriv ?_
    simp only [Pi.div_apply, Pi.neg_apply, drift, max_eq_left hs]
    field_simp
    ring
  have h0 : f 0 = 1 := by
    simp [f, cumulative, field, ray,
      TheRightHalfPlaneForEveryDecimatedWilsonWeightOfSU24D.moment_zero]
  have ht := norm_image_sub_le_of_norm_deriv_le_segment' (f := f)
    (f' := fun _ ↦ 0) (C := 0) (a := 0) (b := a)
    (fun t ht ↦ (hd t ht.1).hasDerivWithinAt) (fun _ _ ↦ by simp)
    a (right_mem_Icc.mpr ha)
  rw [h0, zero_mul, norm_le_zero_iff, sub_eq_zero] at ht
  change field z a / field w a * Complex.exp (-cumulative z w a) = 1 at ht
  rw [Complex.exp_neg, ← div_eq_mul_inv, div_eq_one_iff_eq (Complex.exp_ne_zero _)] at ht
  exact ht

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
local notation "Y" => (KeptLink N → G)
local notation "X" => (CoverLink N → G)
local notation "ν" => Measure.pi (fun _ : CoverLink N ↦ μH)
local notation "σ" => Measure.pi (fun _ : KeptLink N ↦ μH)
local notation "linkWeight" => Aperanton.TheRightHalfPlaneForEveryDecimatedWilsonWeightOfSU24D.star

theorem radius_exists (hN : ∀ i, 2 ≤ N i) (U : Y) (a : CoverLink N) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 6 ∧
      (∃ v : G, ∀ g : G, starEnergy χ a U g = r * χ (v * g)) ∧
      ∀ u : ℂ, linkWeight a U u = field u r := by
  obtain ⟨r,v,hr,h6,he⟩ :=
    FirstAndSecondCharacterResponseOfConditionalWilsonTransports4D.staple_pole hN
      (merge (fun _ ↦ 1) U) a.val
  have hw (g : G) : starEnergy χ a U g = r * χ (v * g) := he g
  refine ⟨r,hr,h6,⟨v,hw⟩,fun u ↦ ?_⟩
  rw [TheRightHalfPlaneForEveryDecimatedWilsonWeightOfSU24D.star,field,ray,
    TheRightHalfPlaneForEveryDecimatedWilsonWeightOfSU24D.moment,
    ← integral_mul_left_eq_self (μ := μH)
    (fun g ↦ (χ g : ℂ) ^ 0 * Complex.exp (r * u * χ g)) v]
  simp only [hw, Complex.ofReal_mul, pow_zero, one_mul, mul_comm (r : ℂ) u, mul_assoc]

def radius (hN : ∀ i, 2 ≤ N i) (U : Y) (a : CoverLink N) :=
  (radius_exists hN U a).choose

theorem radius_range (hN : ∀ i, 2 ≤ N i) (U : Y) (a : CoverLink N) :
    radius hN U a ∈ Icc (0 : ℝ) 6 :=
  ⟨(radius_exists hN U a).choose_spec.1, (radius_exists hN U a).choose_spec.2.1⟩

theorem radius_pole (hN : ∀ i, 2 ≤ N i) (U : Y) (a : CoverLink N) :
    ∃ v : G, ∀ g : G, starEnergy χ a U g = radius hN U a * χ (v * g) :=
  (radius_exists hN U a).choose_spec.2.2.1

theorem radius_field (hN : ∀ i, 2 ≤ N i) (U : Y) (a : CoverLink N) (u : ℂ) :
    linkWeight a U u = field u (radius hN U a) :=
  (radius_exists hN U a).choose_spec.2.2.2 u

def charge {ι : Type} [Fintype ι] (z w : ℂ) (r : ι → ℝ) :=
  ∑ i, cumulative z w (r i)

theorem tilt_eq (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) (U : Y)
    (hp : 0 < z.re) (hq : 0 < w.re) :
    decimated U z / decimated U w = Complex.exp (charge z w (radius hN U)) := by
  rw [decimated_eq hN hE U, decimated_eq hN hE U, ← Finset.prod_div_distrib,
    charge, Complex.exp_sum]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [radius_field hN, radius_field hN]
  exact cumulative_ratio hp hq (radius_range hN U a).1

def cost {ι κ : Type} [Fintype ι] (r : ι → ℝ) (u : κ → ℝ) (p : ι ≃ κ) :=
  ∑ i, |r i - u (p i)|

theorem charge_distance (hx : 0 < x) (hp : 0 < z.re) (hq : 0 < w.re)
    (hz : x ^ 2 ≤ (z ^ 2).re) (hw : x ^ 2 ≤ (w ^ 2).re)
    {ι κ : Type} [Fintype ι] [Fintype κ] (r : ι → ℝ) (u : κ → ℝ) (p : ι ≃ κ) :
    ‖charge z w r - charge z w u‖ ≤ 2 * scaleCost z w x * cost r u p := by
  unfold charge cost
  rw [← Equiv.sum_comp p (fun j ↦ cumulative z w (u j)), ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ ↦ cumulative_distance hx hp hq hz hw _ _)

theorem relative_tilt (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i))
    (hx : 0 < x) (hp : 0 < z.re) (hq : 0 < w.re)
    (hz : x ^ 2 ≤ (z ^ 2).re) (hw : x ^ 2 ≤ (w ^ 2).re)
    (U V : Y) (p : Equiv.Perm (CoverLink N)) :
    ∃ a : ℂ, ‖a‖ ≤ 2 * scaleCost z w x * cost (radius hN U) (radius hN V) p ∧
      (decimated U z / decimated U w) / (decimated V z / decimated V w) = Complex.exp a := by
  refine ⟨_, charge_distance hx hp hq hz hw (radius hN U) (radius hN V) p, ?_⟩
  rw [tilt_eq hN hE U hp hq, tilt_eq hN hE V hp hq, Complex.exp_sub]

theorem at_real (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) (U : Y) (x : ℝ) :
    0 < decimatedWeight χ x U := by
  rw [decimatedWeight_eq_prod hN hE χ x U]
  exact Finset.prod_pos fun a _ ↦ factor_pos hN x (merge (fun _ ↦ 1) U) a.1

/-- The modulus of a decimated star product and its phase relative to a
    fixed angular reference. No choice of a complex logarithm is needed. -/
theorem rotating (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i))
    (U : Y) (hx : 0 < x) (hp : 0 < z.re) (b : ℝ) :
    (Complex.exp (-(b : ℂ) * Complex.I) * decimated U z).re =
      ‖decimated U z‖ * Real.cos ((charge z x (radius hN U)).im - b) := by
  have he := (div_eq_iff (decimated_ne_zero hN hE U (by exact hx : 0 < (x : ℂ).re))).mp
    (tilt_eq hN hE U hp (by exact hx : 0 < (x : ℂ).re))
  rw [decimated_real] at he
  rw [he, ← mul_assoc, ← Complex.exp_add, norm_mul, Complex.norm_exp, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (at_real hN hE U x)]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.exp_re, Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im,
    Complex.neg_im, Complex.neg_re, Complex.ofReal_im, Complex.ofReal_re, neg_zero,
    neg_zero, zero_add, neg_add_eq_sub]
  ring

theorem radius_sup (hN : ∀ i, 2 ≤ N i) (U : Y) (a : CoverLink N) :
    radius hN U a = sSup (starEnergy χ a U '' univ) / 2 := by
  obtain ⟨v,hv⟩ := radius_pole hN U a
  have hh : χ 1 = 2 := by
    unfold charPlaq ContUnitaryRep.char
    rw [su2FundRep.ρ_one]
    simp
  have h : IsGreatest (starEnergy χ a U '' univ) (radius hN U a * 2) := by
    refine ⟨⟨v⁻¹, mem_univ _, by rw [hv, mul_inv_cancel, hh]⟩, ?_⟩
    rintro _ ⟨g,_,rfl⟩
    rw [hv]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (su2_abs_charPlaq_le_two _))
      (radius_range hN U a).1
  rw [h.csSup_eq]
  ring

theorem radius_cont (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) (a : CoverLink N) :
    Continuous (fun U : Y ↦ radius hN U a) := by
  have hc : Continuous (fun p : Y × G ↦ starEnergy χ a p.1 p.2) := by
    have he (p : Y × G) :
        starEnergy χ a p.1 p.2 =
        ∑ q ∈ Finset.univ.filter (fun q : Plaquette4D N ↦ a.val ∈ plaqBoundary q),
          χ (plaquetteHolonomy4D (merge (fun _ ↦ p.2) p.1) q) :=
      (star_merge_eq hN hE χ a (fun _ ↦ p.2) p.1).symm
    simp_rw [he]
    have hh : Continuous (fun p : Y × G ↦ ((fun _ : CoverLink N ↦ p.2), p.1)) :=
      (continuous_pi fun _ ↦ continuous_snd).prodMk continuous_fst
    exact continuous_finsetSum _ fun q _ ↦ continuous_chi.comp
      ((continuous_plaquetteHolonomy4D G q).comp (continuous_merge.comp hh))
  simp_rw [radius_sup hN]
  exact (isCompact_univ.continuous_sSup (f := starEnergy χ a) hc).div_const 2

def matching (hN : ∀ i, 2 ≤ N i) (u : CoverLink N → ℝ) (U : Y) :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun p : Equiv.Perm (CoverLink N) ↦ cost (radius hN U) u p)

theorem match_cont (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) (u : CoverLink N → ℝ) :
    Continuous (matching hN u) := by
  unfold matching
  refine Continuous.finset_inf'_apply
    (f := fun p : Equiv.Perm (CoverLink N) ↦ fun U : Y ↦ cost (radius hN U) u p)
    Finset.univ_nonempty fun p _ ↦ ?_
  exact continuous_finsetSum _ fun i _ ↦ ((radius_cont hN hE i).sub continuous_const).abs

theorem projection_lower (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i))
    (hx : 0 < x) (hp : 0 < z.re) (hz : x ^ 2 ≤ (z ^ 2).re)
    (u : CoverLink N → ℝ) (U : Y) :
    ‖decimated U z‖ - 2 * scaleCost z x x ^ 2 * (matching hN u U ^ 2 * ‖decimated U z‖) ≤
    (Complex.exp (-((charge z x u).im : ℂ) * Complex.I) * decimated U z).re := by
  rw [rotating hN hE U hx hp]
  obtain ⟨p, _, he⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty
    (fun p : Equiv.Perm (CoverLink N) ↦ cost (radius hN U) u p)
  have ht := charge_distance hx hp (w := x) hx hz (by simp [← Complex.ofReal_pow])
    (radius hN U) u p
  rw [← show matching hN u U = _ from he] at ht
  have hi := (Complex.abs_im_le_norm _).trans ht
  rw [Complex.sub_im] at hi
  have hb := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at hb
  have hc : 1 - 2 * scaleCost z x x ^ 2 * matching hN u U ^ 2 ≤
      Real.cos ((charge z x (radius hN U)).im - (charge z x u).im) := by
    refine le_trans ?_ Real.one_sub_sq_div_two_le_cos
    linarith only [hb]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hc (norm_nonneg (decimated U z)))
  ring

theorem decimated_cont (z : ℂ) : Continuous (fun U : Y ↦ decimated U z) := by
  have hc : Continuous fun p : Y × X ↦
      Complex.exp (z * Klitys.plaqSum χ (merge p.2 p.1)) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        ((Klitys.continuous_plaqSum continuous_chi).comp
          (continuous_merge.comp continuous_swap))))
  have h := continuous_parametric_integral_of_continuous (μ := ν)
    (f := fun U : Y ↦ fun V : X ↦ Complex.exp (z * Klitys.plaqSum χ (merge V U))) hc
    isCompact_univ
  simp only [Measure.restrict_univ] at h
  exact h

def mass (μ : Measure Y) (z : ℂ) :=
  ∫ U, ‖decimated U z‖ ∂μ

def spread (hN : ∀ i, 2 ≤ N i) (u : CoverLink N → ℝ) (μ : Measure Y) (z : ℂ) :=
  ∫ U, matching hN u U ^ 2 * ‖decimated U z‖ ∂μ

theorem mass_pos (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i))
    (μ : Measure Y) [IsFiniteMeasure μ] [NeZero μ] (hp : 0 < z.re) :
    0 < mass μ z := by
  have hi : Integrable (fun U : Y ↦ ‖decimated U z‖) μ :=
    (decimated_cont z).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : Function.support (fun U : Y ↦ ‖decimated U z‖) = univ :=
    eq_univ_of_forall fun U ↦ (norm_pos_iff.mpr (decimated_ne_zero hN hE U hp)).ne'
  exact (integral_pos_iff_support_of_nonneg (fun _ ↦ norm_nonneg _) hi).mpr
    (by rw [he]; exact Measure.measure_univ_pos.mpr (NeZero.ne μ))

theorem integral_lower (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i))
    (μ : Measure Y) [IsFiniteMeasure μ] (hx : 0 < x) (hp : 0 < z.re)
    (hz : x ^ 2 ≤ (z ^ 2).re) (u : CoverLink N → ℝ) :
    mass μ z - 2 * scaleCost z x x ^ 2 * spread hN u μ z ≤ ‖∫ U, decimated U z ∂μ‖ := by
  let a := Complex.exp (-((charge z x u).im : ℂ) * Complex.I)
  have hn : ‖a‖ = 1 := by simp [a, Complex.norm_exp]
  have hi : Integrable (fun U : Y ↦ decimated U z) μ :=
    (decimated_cont z).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun U : Y ↦ matching hN u U ^ 2 * ‖decimated U z‖) μ :=
    (((match_cont hN hE u).pow 2).mul (decimated_cont z).norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h := integral_mono (hi.norm.sub (hj.const_mul (2 * scaleCost z x x ^ 2)))
    (hi.const_mul a).re (projection_lower hN hE hx hp hz u)
  simp only [Pi.sub_apply, integral_sub hi.norm (hj.const_mul _), integral_const_mul,
    integral_re (hi.const_mul a)] at h
  refine h.trans ((Complex.re_le_norm _).trans_eq ?_)
  rw [norm_mul, hn, one_mul]

/-- A lower bound on the full periodic Wilson partition function. -/
theorem wilson_lower (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i))
    (hx : 0 < x) (hp : 0 < z.re) (hz : x ^ 2 ≤ (z ^ 2).re) (u : CoverLink N → ℝ) :
    mass σ z - 2 * scaleCost z x x ^ 2 * spread hN u σ z ≤
      ‖wilsonPartition4DComplex G χ z N‖ := by
  rw [partition]
  exact integral_lower hN hE σ hx hp hz u

/-- With an arbitrary positive finite mixing law the same sector is
    available for every family whose radii have a common matching cost bound.
    The permutation may depend on the sampled configuration. -/
theorem integral_ne_of_matchings (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i))
    (μ : Measure Y) [IsFiniteMeasure μ] [NeZero μ] (hx : 0 < x) (hp : 0 < z.re)
    (hz : x ^ 2 ≤ (z ^ 2).re) (u : CoverLink N → ℝ) {B : ℝ}
    (hB : ∀ᵐ U ∂μ, ∃ p : Equiv.Perm (CoverLink N), cost (radius hN U) u p ≤ B)
    (hsmall : 2 * scaleCost z x x ^ 2 * B ^ 2 < 1) :
    (∫ U, decimated U z ∂μ) ≠ 0 := by
  have hs : spread hN u μ z ≤ B ^ 2 * mass μ z := by
    have hi : Integrable (fun U : Y ↦ ‖decimated U z‖) μ :=
      (decimated_cont z).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hj : Integrable (fun U : Y ↦ matching hN u U ^ 2 * ‖decimated U z‖) μ :=
      (((match_cont hN hE u).pow 2).mul (decimated_cont z).norm).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [spread, mass, ← integral_const_mul]
    refine integral_mono_ae hj (hi.const_mul _) ?_
    filter_upwards [hB] with U h
    obtain ⟨p,hp'⟩ := h
    have hm : 0 ≤ matching hN u U :=
      Finset.le_inf' _ _ fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hk : matching hN u U ≤ B :=
      le_trans (Finset.inf'_le _ (Finset.mem_univ p)) hp'
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm hk 2) (norm_nonneg _)
  refine norm_pos_iff.mp (lt_of_lt_of_le (sub_pos.mpr ?_) (integral_lower hN hE μ hx hp hz u))
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs (by positivity)) ?_
  rw [← mul_assoc]
  exact mul_lt_of_lt_one_left (mass_pos hN hE μ hp) hsmall

end
end Aperanton.TheRelativePhaseBetweenTwoRetainedWilsonFieldsAtComplexCoupling4D
