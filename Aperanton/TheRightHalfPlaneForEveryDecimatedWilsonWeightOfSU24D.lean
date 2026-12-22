/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FirstAndSecondCharacterResponseOfConditionalWilsonTransports4D
import Aperanton.ComplexCouplingStripTwoConstants4D
import Aperanton.RhombusExpMoment

/-!
# The right half-plane for the Wilson weight of a perfect cover

Write M for the moment generating function of the SU(2) trace with
respect to probability Haar measure. Along every complex ray z the
radial derivative of s³ Re(conj(M(sz)) M'(sz)) is
s³ Re(z) (4 |M(sz)|² + |M'(sz)|²). Thus M has no zero in the open
right half-plane. Apply the result simultaneously to the six-staple
factors of every cover link. The entire decimated weight at fixed
kept links is nonzero there, with a radius independent of the box.

Keep the remaining Haar integral explicit in the complex partition
function of either periodic box.
-/

namespace Aperanton.TheRightHalfPlaneForEveryDecimatedWilsonWeightOfSU24D

open MeasureTheory Filter Set Topology ProbabilityTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.PerfectCoverDecimation4D
open Aperanton.ComplexCouplingStripTwoConstants4D
open Aperanton.FirstAndSecondCharacterResponseOfConditionalWilsonTransports4D (staple_pole)
open Aperanton.LinkForceSchwingerDyson4D

set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group
local notation "μH" => probHaar SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep

def moment (p : ℕ) (z : ℂ) := ∫ g, (χ g : ℂ) ^ p * Complex.exp (z * χ g) ∂μH

theorem moment_deriv (p : ℕ) (z : ℂ) :
    HasDerivAt (moment p) (moment (p + 1) z) z := by
  have hu : integrableExpSet χ μH = Set.univ := by
    refine eq_univ_of_forall fun t ↦ ?_
    exact integrable_haar (Real.continuous_exp.comp (continuous_const.mul continuous_chi))
  have hz : z.re ∈ interior (integrableExpSet χ μH) := by rw [hu, interior_univ]; trivial
  exact hasDerivAt_integral_pow_mul_exp hz p

theorem moment_analytic (p : ℕ) : AnalyticOnNhd ℂ (moment p) Set.univ := by
  exact DifferentiableOn.analyticOnNhd
    (fun z _ ↦ (moment_deriv p z).differentiableAt.differentiableWithinAt) isOpen_univ

theorem moment_zero : moment 0 0 = 1 := by simp [moment]

theorem moment_real (p : ℕ) (t : ℝ) :
    moment p (t : ℂ) = ((∫ g, χ g ^ p * Real.exp (t * χ g) ∂μH : ℝ) : ℂ) := by
  unfold moment
  simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  exact integral_ofReal

theorem radial_real (t : ℝ) :
    (t : ℂ) * moment 2 t + 3 * moment 1 t = 4 * t * moment 0 t := by
  have ht := ibp_a 2 (2 * t)
  norm_num at ht
  have he : t * (∫ g, χ g ^ 2 * Real.exp (t * χ g) ∂μH) +
      3 * (∫ g, χ g ^ 1 * Real.exp (t * χ g) ∂μH) =
      4 * t * (∫ g, χ g ^ 0 * Real.exp (t * χ g) ∂μH) := by
    simp only [pow_one, pow_zero, one_mul, weyl_m0, weyl_m1, weyl_m2]
    linear_combination (4 / Real.pi) * ht
  rw [moment_real, moment_real, moment_real]
  exact_mod_cast he

theorem radial (z : ℂ) : z * moment 2 z + 3 * moment 1 z = 4 * z * moment 0 z := by
  have hf : AnalyticOnNhd ℂ (fun u ↦ u * moment 2 u + 3 * moment 1 u) Set.univ :=
    (analyticOnNhd_id.mul (moment_analytic 2)).add
      (analyticOnNhd_const.mul (moment_analytic 1))
  have hg : AnalyticOnNhd ℂ (fun u ↦ 4 * u * moment 0 u) Set.univ :=
    (analyticOnNhd_const.mul analyticOnNhd_id).mul (moment_analytic 0)
  have he : ∃ᶠ u in 𝓝[≠] (0 : ℂ), u * moment 2 u + 3 * moment 1 u = 4 * u * moment 0 u := by
    refine (Aperanton.StripMoment.tendsto_small_seq (by norm_num : (0:ℝ) < 1)).frequently ?_
    exact (Eventually.of_forall fun n ↦ radial_real _).frequently
  exact hf.eqOn_of_preconnected_of_frequently_eq hg isPreconnected_univ
    (mem_univ _) he (mem_univ z)

def ray (p : ℕ) (z w : ℂ) := moment p (w * z)

theorem ray_deriv (p : ℕ) (z w : ℂ) :
    HasDerivAt (ray p z) (moment (p + 1) (w * z) * z) w := by
  have hm := (hasDerivAt_id' w).mul_const z
  rw [one_mul] at hm
  exact (moment_deriv _ _).comp w hm

theorem ray_re (p : ℕ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (moment p (s * z)).re)
      (moment (p + 1) (t * z) * z).re t :=
  (ray_deriv p z (t : ℂ)).real_of_complex

theorem ray_im (p : ℕ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (moment p (s * z)).im)
      (moment (p + 1) (t * z) * z).im t := by
  have hh := ((ray_deriv p z (t : ℂ)).const_mul (-Complex.I)).real_of_complex
  simpa only [ray, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg] using hh

def flux (z : ℂ) (t : ℝ) : ℝ :=
  t ^ 3 * ((moment 0 (t * z)).re * (moment 1 (t * z)).re +
    (moment 0 (t * z)).im * (moment 1 (t * z)).im)

def density (z : ℂ) (t : ℝ) : ℝ :=
  4 * Complex.normSq (moment 0 (t * z)) + Complex.normSq (moment 1 (t * z))

theorem density_nonneg (z : ℂ) (t : ℝ) : 0 ≤ density z t :=
  add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)

theorem flux_deriv (z : ℂ) (t : ℝ) :
    HasDerivAt (flux z) (t ^ 3 * z.re * density z t) t := by
  have hd := (hasDerivAt_pow 3 t).mul (((ray_re 0 z t).mul (ray_re 1 z t)).add
    ((ray_im 0 z t).mul (ray_im 1 z t)))
  refine hd.congr_deriv ?_
  have hr := congrArg Complex.re (radial (t * z))
  have hi := congrArg Complex.im (radial (t * z))
  unfold density
  simp only [Pi.add_apply, Pi.mul_apply]
  generalize moment 0 (t * z) = a, moment 1 (t * z) = b, moment 2 (t * z) = c at *
  simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply] at hr hi ⊢
  linear_combination t ^ 2 * a.re * hr + t ^ 2 * a.im * hi

theorem flux_pos {z : ℂ} (hz : 0 < z.re) : 0 < flux z 1 := by
  have h0 : flux z 0 = 0 := by simp [flux]
  have hm : MonotoneOn (flux z) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun x _ ↦ (flux_deriv z x).continuousAt.continuousWithinAt
    · exact fun x _ ↦ (flux_deriv z x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(flux_deriv z x).deriv]
      exact mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hx) _) hz.le) (density_nonneg _ _)
  by_contra! hh
  have hc : ContinuousAt (fun s : ℝ ↦ moment 0 (s * z)) 0 :=
    (moment_deriv 0 _).continuousAt.comp
      (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
  have ha : ∀ᶠ s : ℝ in 𝓝[>] 0, moment 0 (s * z) ≠ 0 :=
    (hc.eventually_ne (show moment 0 ((0 : ℝ) * z) ≠ 0 by simp [moment_zero])).filter_mono
      nhdsWithin_le_nhds
  have hb : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have hd1 : ∀ᶠ s : ℝ in 𝓝[>] 0, s < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨s,hs0,hs1,he⟩ := (hb.and (hd1.and ha)).exists
  have hp : 0 < density z s := add_pos_of_pos_of_nonneg
    (mul_pos (by norm_num) (Complex.normSq_pos.mpr he)) (Complex.normSq_nonneg _)
  have hf : flux z =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds hs0 hs1] with u hu
    exact le_antisymm ((hm hu.1.le (show (0:ℝ) ≤ 1 from zero_le_one) hu.2.le).trans hh)
      (h0.ge.trans (hm (self_mem_Ici) hu.1.le hu.1.le))
  have hd := ((flux_deriv z s).congr_of_eventuallyEq hf.symm).unique
    (hasDerivAt_const s (0 : ℝ))
  exact (ne_of_gt (mul_pos (mul_pos (pow_pos hs0 3) hz) hp)) hd

theorem moment_ne_zero {z : ℂ} (hz : 0 < z.re) : moment 0 z ≠ 0 := by
  intro h
  have hi := flux_pos hz
  simp [flux,h] at hi

theorem log_deriv_re_pos {z : ℂ} (hz : 0 < z.re) :
    0 < (deriv (moment 0) z / moment 0 z).re := by
  rw [(moment_deriv 0 z).deriv, Complex.div_re, ← add_div]
  apply div_pos _ (Complex.normSq_pos.mpr (moment_ne_zero hz))
  have h := flux_pos hz
  simpa [flux, mul_comm] using h

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
local notation "Y" => (KeptLink N → G)
local notation "X" => (CoverLink N → G)
local notation "ν" => Measure.pi (fun _ : CoverLink N ↦ μH)
local notation "σ" => Measure.pi (fun _ : KeptLink N ↦ μH)

def star (a : CoverLink N) (U : Y) (z : ℂ) :=
  ∫ g, Complex.exp (z * starEnergy χ a U g) ∂μH

theorem star_radius (hN : ∀ i, 2 ≤ N i) (a : CoverLink N) (U : Y) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 6 ∧ ∀ z : ℂ, star a U z = moment 0 (z * r) := by
  obtain ⟨r,v,hr,hr',hp⟩ := staple_pole hN (merge (fun _ ↦ 1) U) a.val
  have hw (g : G) : starEnergy χ a U g = r * χ (v * g) := hp g
  refine ⟨r,hr,hr',fun z ↦ ?_⟩
  rw [star,moment,← integral_mul_left_eq_self (μ := μH)
    (fun g ↦ (χ g : ℂ) ^ 0 * Complex.exp (z * r * χ g)) v]
  simp only [hw, Complex.ofReal_mul, pow_zero, one_mul, mul_assoc]

theorem star_ne_zero (hN : ∀ i, 2 ≤ N i) (a : CoverLink N) (U : Y)
    {z : ℂ} (hz : 0 < z.re) : star a U z ≠ 0 := by
  obtain ⟨r,hr,_,he⟩ := star_radius hN a U
  rw [he]
  rcases hr.eq_or_lt with h | h
  · simp [← h, moment_zero]
  exact moment_ne_zero (by simpa using mul_pos hz h)

theorem star_diff (hN : ∀ i, 2 ≤ N i) (a : CoverLink N) (U : Y) :
    Differentiable ℂ (star a U) := by
  obtain ⟨r,_,_,he⟩ := star_radius hN a U
  rw [show star a U = fun z ↦ moment 0 (z * r) from funext he]
  intro z
  have hh := (hasDerivAt_id' z).mul_const (r : ℂ)
  exact ((moment_deriv 0 (z * r)).comp z hh).differentiableAt

def decimated (U : Y) (z : ℂ) :=
  ∫ V : X, Complex.exp (z * Klitys.plaqSum χ (merge V U)) ∂ν

theorem sum_stars (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) (U : Y) (V : X) :
    Klitys.plaqSum χ (merge V U) = ∑ a : CoverLink N, starEnergy χ a U (V a) := by
  rw [plaqSum_eq_sum_cover hN hE]
  have hh := Finset.sum_subtype (F := inferInstanceAs (Fintype (CoverLink N)))
    (Finset.univ.filter (fun a : Link4D N ↦ IsCover a))
    (fun x ↦ by simp : ∀ x : Link4D N, x ∈ Finset.univ.filter
      (fun a : Link4D N ↦ IsCover a) ↔ IsCover x)
    (fun a ↦ ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ a ∈ plaqBoundary p),
      χ (plaquetteHolonomy4D (merge V U) p))
  rw [hh]
  exact Finset.sum_congr rfl fun a _ ↦ star_merge_eq hN hE χ a V U

theorem decimated_eq (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) (U : Y) (z : ℂ) :
    decimated U z = ∏ a : CoverLink N, star a U z := by
  have hw (V : X) : Complex.exp (z * Klitys.plaqSum χ (merge V U)) =
      ∏ a : CoverLink N, Complex.exp (z * starEnergy χ a U (V a)) := by
    rw [sum_stars hN hE, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  unfold decimated star
  simp_rw [hw]
  exact integral_fintype_prod_eq_prod
    (fun a : CoverLink N ↦ fun g ↦ Complex.exp (z * starEnergy χ a U g))

theorem decimated_ne_zero (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) (U : Y)
    {z : ℂ} (hz : 0 < z.re) : decimated U z ≠ 0 := by
  rw [decimated_eq hN hE]
  exact Finset.prod_ne_zero_iff.mpr fun a _ ↦ star_ne_zero hN a U hz

theorem decimated_diff (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) (U : Y) :
    Differentiable ℂ (decimated U) := by
  rw [show decimated U = fun z ↦ ∏ a : CoverLink N, star a U z from
    funext (decimated_eq hN hE U)]
  exact Differentiable.fun_finsetProd fun a _ ↦ star_diff hN a U

theorem decimated_real (U : Y) (t : ℝ) :
    decimated U (t : ℂ) = (decimatedWeight χ t U : ℂ) := by
  unfold decimated decimatedWeight
  simp_rw [Klitys.wilsonBoltzmann4D_eq_exp_plaqSum, ← Complex.ofReal_mul,
    ← Complex.ofReal_exp]
  exact integral_ofReal

/-- Reassemble the actual complex Wilson partition function. -/
theorem partition (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (z : ℂ) :
    wilsonPartition4DComplex G χ z N =
      ∫ U : KeptLink N → G, decimated U z ∂(Measure.pi fun _ : KeptLink N ↦ μH) := by
  let F (V : Link4D N → G) := Complex.exp (z * Klitys.plaqSum χ V)
  have hf : Continuous F := Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (Klitys.continuous_plaqSum continuous_chi)))
  have hp := measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D N ↦ μH)
    (fun e : Link4D N ↦ IsCover e)
  have hd : ∀ W : Link4D N → G,
      merge (fun a : CoverLink N ↦ W a.1) (fun k : KeptLink N ↦ W k.1) = W := by
    intro W
    funext e
    by_cases h : IsCover e
    · exact merge_cover _ _ h
    exact merge_kept _ _ h
  let f (p : (CoverLink N → G) × (KeptLink N → G)) := F (merge p.1 p.2)
  have hc : Continuous f := hf.comp continuous_merge
  have hh := hp.integral_comp' f
  refine Eq.trans ?_ (hh.trans (integral_prod_symm _
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))))
  exact integral_congr_ae (Eventually.of_forall fun W ↦ congrArg F (hd W).symm)

/-- Real-axis size and the sign in the right half-plane will be used on
    the same logarithmic derivative. -/
def rate (z : ℂ) := moment 1 z / moment 0 z

theorem rate_diff {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ rate z :=
  (moment_deriv 1 z).differentiableAt.div (moment_deriv 0 z).differentiableAt
    (moment_ne_zero hz)

theorem rate_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < (rate z).re := by
  have h := log_deriv_re_pos hz
  rwa [(moment_deriv 0 z).deriv] at h

theorem rate_bound {x : ℝ} (hx : 0 < x) : ‖rate x‖ ≤ 2 := by
  have he : ‖moment 1 x‖ ≤ 2 * ‖moment 0 x‖ := by
    rw [moment_real, moment_real]
    simp only [pow_zero, one_mul, pow_one, Complex.norm_real, Real.norm_eq_abs]
    have hm : Continuous (fun g : G ↦ Real.exp (x * χ g)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_chi)
    have hp : 0 ≤ ∫ g, Real.exp (x * χ g) ∂μH := integral_nonneg fun _ ↦ (Real.exp_pos _).le
    rw [abs_of_nonneg hp, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono
      (integrable_haar (continuous_chi.mul hm)).abs ((integrable_haar hm).const_mul 2) ?_)
    intro g
    dsimp only
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (su2_abs_charPlaq_le_two _) (Real.exp_pos _).le
  rw [rate, norm_div]
  exact (div_le_iff₀ (norm_pos_iff.mpr (moment_ne_zero hx))).mpr he

theorem half_plane {c : ℝ} {z : ℂ} (hz : ‖z‖ < c) : 0 < ((c : ℂ) + z).re := by
  rw [Complex.add_re, Complex.ofReal_re]
  linarith only [(abs_le.mp (Complex.abs_re_le_norm z)).1, hz]

theorem rate_sphere {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : ‖z - c‖ = c / 2) :
    ‖rate z‖ ≤ 6 := by
  let A : ℂ → ℂ := fun w ↦ rate c - rate (c + w)
  have hd : DifferentiableOn ℂ A (Metric.ball 0 c) := by
    intro w hw
    have hp := half_plane (c := c) (z := w) (mem_ball_zero_iff.mp hw)
    exact (differentiableAt_const (rate c) |>.sub
      ((rate_diff hp).comp w (differentiableAt_const (c : ℂ) |>.add differentiableAt_id)))
      |>.differentiableWithinAt
  have hn := rate_bound hc
  have hm : MapsTo A (Metric.ball 0 c) {v | v.re ≤ 2} := by
    intro w hw
    have hp := rate_re_pos (half_plane (c := c) (z := w) (mem_ball_zero_iff.mp hw))
    change (rate c - rate (c + w)).re ≤ 2
    rw [Complex.sub_re]
    linarith only [hp, (Complex.re_le_norm _).trans hn]
  have hw : z - (c : ℂ) ∈ Metric.ball 0 c :=
    mem_ball_zero_iff.mpr (by linarith)
  have hh := Complex.borelCaratheodory_zero (by norm_num : (0:ℝ) < 2) hd hm hc hw (by simp [A])
  have he : 2 * (2 : ℝ) * (c / 2) / (c - c / 2) = 4 := by
    apply (div_eq_iff (by linarith : c - c / 2 ≠ 0)).mpr
    ring
  rw [hz, he, show A (z - c) = rate c - rate z by simp [A]] at hh
  have ht := norm_sub_le (rate c) (rate c - rate z)
  rw [sub_sub_cancel] at ht
  linarith only [ht, hn, hh]

theorem star_log_deriv (hN : ∀ i, 2 ≤ N i) (a : CoverLink N) (U : Y) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 6 ∧
      ∀ z : ℂ, logDeriv (star a U) z = rate (z * r) * r := by
  obtain ⟨r,hr,hr',he⟩ := star_radius hN a U
  refine ⟨r,hr,hr',fun z ↦ ?_⟩
  have hd : HasDerivAt (star a U) (moment 1 (z * r) * r) z := by
    rw [show star a U = fun w ↦ moment 0 (w * r) from funext he]
    have hh := (hasDerivAt_id' z).mul_const (r : ℂ)
    rw [one_mul] at hh
    exact (moment_deriv 0 _).comp z hh
  rw [logDeriv_apply, hd.deriv, he, rate, div_mul_eq_mul_div]

theorem star_bound (hN : ∀ i, 2 ≤ N i) (a : CoverLink N) (U : Y)
    {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : ‖z - c‖ = c / 2) :
    ‖logDeriv (star a U) z‖ ≤ 36 := by
  obtain ⟨r,hr,hr',he⟩ := star_log_deriv hN a U
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  rcases hr.eq_or_lt with hr0 | hr0
  · rw [← hr0, mul_zero]
    norm_num
  have hs : ‖z * (r : ℂ) - ↑(c * r)‖ = c * r / 2 := by
    rw [Complex.ofReal_mul, ← sub_mul, norm_mul, hz, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr]
    ring
  exact (mul_le_mul (rate_sphere (mul_pos hc hr0) hs) hr' hr (by norm_num)).trans
    (by norm_num)

theorem decimated_rate (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) (U : Y)
    {z : ℂ} (hz : 0 < z.re) :
    logDeriv (decimated U) z = ∑ a : CoverLink N, logDeriv (star a U) z := by
  rw [show decimated U = fun w ↦ ∏ a : CoverLink N, star a U w from
    funext (decimated_eq hN hE U)]
  exact logDeriv_fun_prod (s := Finset.univ) (f := fun a : CoverLink N ↦ star a U)
    (fun a _ ↦ star_ne_zero hN a U hz) (fun a _ ↦ star_diff hN a U z)

theorem decimated_rate_nonneg (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) (U : Y)
    {z : ℂ} (hz : 0 < z.re) :
    0 ≤ (logDeriv (decimated U) z).re := by
  rw [decimated_rate hN hE U hz, Complex.re_sum]
  refine Finset.sum_nonneg fun a _ ↦ ?_
  obtain ⟨r,hr,_,he⟩ := star_log_deriv hN a U
  rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rcases hr.eq_or_lt with h | h
  · rw [← h, mul_zero]
  exact (mul_pos (rate_re_pos (by simpa using mul_pos hz h : 0 < (z * (r : ℂ)).re)) h).le

theorem decimated_rate_diff (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) (U : Y)
    {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ (logDeriv (decimated U)) z := by
  have hd := decimated_diff hN hE U
  exact (hd.analyticAt z).deriv.differentiableAt.div (hd z) (decimated_ne_zero hN hE U hz)

theorem right_of_ball {c : ℝ} {z : ℂ} (hz : z ∈ Metric.ball (c : ℂ) c) : 0 < z.re := by
  have h := half_plane (c := c) (z := z - c) (mem_ball_iff_norm.mp hz)
  simpa only [add_sub_cancel] using h

/-- At each positive coupling and for every kept field, one radius works
    simultaneously for the Taylor coefficients at all orders and all sides. -/
theorem decimated_coefficients (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) (U : Y)
    {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ‖iteratedDeriv n (logDeriv (decimated U)) (c : ℂ)‖ ≤
      n.factorial * (Fintype.card (CoverLink N) * (36 : ℝ)) / (c / 2) ^ n := by
  have hd : DifferentiableOn ℂ (logDeriv (decimated U)) (Metric.ball (c : ℂ) c) :=
    fun _ h ↦ (decimated_rate_diff hN hE U (right_of_ball h)).differentiableWithinAt
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (half_pos hc)
    (hd.diffContOnCl_ball (Metric.closedBall_subset_ball (by linarith))) ?_
  intro z hz
  have he := mem_sphere_iff_norm.mp hz
  have hp := right_of_ball (c := c) (z := z) (mem_ball_iff_norm.mpr (by linarith))
  rw [decimated_rate hN hE U hp]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun a _ ↦ star_bound hN a U hc he)).trans ?_)
  simp

end
end Aperanton.TheRightHalfPlaneForEveryDecimatedWilsonWeightOfSU24D
