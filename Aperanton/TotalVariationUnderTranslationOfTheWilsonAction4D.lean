import Aperanton.UnweightedEnergyCountsForTheTwoLoopWilsonComparison4D

/-!
# Translation estimates for the action under the SU(2) Wilson law

The infinitesimal rotation of a single link gives a centered function
of the incident plaquettes. Multiplication by a differentiable test
of the full action yields an identity for its derivative. Multiplication
by the centered function itself controls its second moment. For links
with no common plaquette the mixed expectation vanishes exactly.

After summing this identity, a bounded primitive suffices to control
the expectation of an oscillating test of the scaled action. Apply it
to differences under translation. The estimate has no derivative norm
of the translated test on the right hand side.
-/

noncomputable section

open MeasureTheory Filter Topology Set Finset
open Aperanton.LatticeGaugeModel4D Aperanton.Klitys Aperanton.Psychrotes
open Aperanton.MonopoleFreeOpenCylinder4D (su2DiagRot su2DiagRot_zero)
open Aperanton.LinkForceSchwingerDyson4D Aperanton.SU2RotationVariance
open Aperanton.ExcludingTheNearFlatTailOfTheWilsonComparison4D
open Aperanton.ACommonEnergyWindowForTheTwoWilsonBoxes4D (volume_pos)
open Aperanton.AntiConcentrationOfTheWilsonActionByDirectedLinkRotations4D
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band band_floor)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D (speed)
open Aperanton.UnweightedEnergyCountsForTheTwoLoopWilsonComparison4D (score_abs)

namespace Aperanton.TotalVariationUnderTranslationOfTheWilsonAction4D

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
local notation "Ξ" => field N
local notation "E" => Link4D N
local notation "G" => SU2Group
local notation "Ω" => linkHaar4D G N

section Orbit

omit [∀ i, NeZero (N i)] in
theorem turn_zero (e : E) (U : Ξ) : turn e 0 U = U := by
  funext l
  simp [turn, linkMul, su2DiagRot_zero]

/-- An integral of an orbit derivative against product Haar measure. -/
theorem orbit_zero (e : E) {f f' : Ξ → ℝ} (hc : Continuous f) (hc' : Continuous f')
    (hd : ∀ U r, HasDerivAt (fun u : ℝ ↦ f (turn e u U)) (f' (turn e r U)) r) :
    (∫ U, f' U ∂Ω) = 0 := by
  obtain ⟨C, hC⟩ := (isCompact_univ : IsCompact (Set.univ : Set Ξ)).exists_bound_of_continuousOn
    hc'.continuousOn
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := Ω)
    (F := fun (u : ℝ) (U : Ξ) ↦ f (turn e u U)) (F' := fun u U ↦ f' (turn e u U))
    (x₀ := (0 : ℝ)) (bound := fun _ ↦ C) (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun u ↦ (hc.comp (ct e u)).aestronglyMeasurable)
    ((hc.comp (ct e 0)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hc'.comp (ct e 0)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun U u _ ↦ hC (turn e u U) (Set.mem_univ _))
    (integrable_const _) (Filter.Eventually.of_forall fun U r _ ↦ hd U r)).2
  have hcst : (fun u : ℝ ↦ ∫ U, f (turn e u U) ∂Ω) = fun _ ↦ ∫ U, f U ∂Ω := by
    funext u
    have hp := measurePreserving_linkMul e (su2DiagRot u)
    have h := integral_map (μ := Ω) hp.measurable.aemeasurable
      (f := f) (by rw [hp.map_eq]; exact hc.aestronglyMeasurable)
    rw [hp.map_eq] at h
    exact h.symm
  rw [hcst] at key
  simp only [turn_zero] at key
  exact key.unique (hasDerivAt_const _ _)

theorem d_staple (hn : ∀ i, 2 ≤ N i) (e : E) (U : Ξ) (r : ℝ) :
    HasDerivAt (fun u : ℝ ↦ stapleSum e (turn e u U)) (-linkForce e (turn e r U)) r := by
  have h := ((Real.hasDerivAt_cos r).mul_const (stapleSum e U)).sub
    ((Real.hasDerivAt_sin r).mul_const (linkForce e U))
  simp only [turn, stapleSum_rot hn, linkForce_rot hn]
  convert h using 1
  ring

theorem d_force (hn : ∀ i, 2 ≤ N i) (e : E) (U : Ξ) (r : ℝ) :
    HasDerivAt (fun u : ℝ ↦ linkForce e (turn e u U)) (stapleSum e (turn e r U)) r := by
  have h := ((Real.hasDerivAt_sin r).mul_const (stapleSum e U)).add
    ((Real.hasDerivAt_cos r).mul_const (linkForce e U))
  simp only [turn, stapleSum_rot hn, linkForce_rot hn]
  convert h using 1
  ring

theorem d_score (hn : ∀ i, 2 ≤ N i) (e : E) (U : Ξ) (r : ℝ) :
    HasDerivAt (fun u : ℝ ↦ score (turn e u U)) (-linkForce e (turn e r U)) r := by
  have he : (fun u : ℝ ↦ score (turn e u U)) =
      fun u ↦ stapleSum e (turn e u U) + (score U - stapleSum e U) := by
    funext u
    have h := action_turn hn e u U
    unfold score
    change plaqSum s (turn e u U) = _
    rw [show stapleSum e (turn e u U) = _ from stapleSum_rot hn e U u]
    change _ = _ + (plaqSum s U - _)
    linarith only [h]
  rw [he]
  exact (d_staple hn e U r).add_const _

def residual (t : ℝ) (e : E) (U : Ξ) := stapleSum e U - t * linkForce e U ^ 2

theorem residual_cont (t : ℝ) (e : E) : Continuous (residual t e) :=
  (continuous_stapleSum e).sub (continuous_const.mul ((continuous_linkForce e).pow 2))

/-- The multiplier may depend on every link in the box. -/
theorem multiplier (hn : ∀ i, 2 ≤ N i) (t : ℝ) (e : E)
    {f g : Ξ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ U r, HasDerivAt (fun u : ℝ ↦ f (turn e u U)) (-g (turn e r U)) r) :
    av t N (fun U ↦ residual t e U * f U) = av t N (fun U ↦ linkForce e U * g U) := by
  have hc := continuous_linkForce e
  let w := fun U : Ξ ↦ Real.exp (t * score U)
  have hw : Continuous w := Real.continuous_exp.comp (continuous_const.mul score_cont)
  have ha : Continuous (fun U ↦ residual t e U * f U) := (residual_cont _ _).mul hf
  have hb : Continuous (fun U ↦ linkForce e U * g U) := hc.mul hg
  have h : (∫ U, w U * (residual t e U * f U - linkForce e U * g U) ∂Ω) = 0 := by
    refine orbit_zero e (hw.mul (hc.mul hf)) (hw.mul (ha.sub hb)) ?_
    intro U r
    have hw' := ((d_score hn e U r).const_mul t).exp
    have h' := hw'.mul ((d_force hn e U r).mul (hd U r))
    convert h' using 1
    unfold w residual
    simp only [Pi.mul_apply]
    ring
  have hz : av t N (fun U ↦ residual t e U * f U - linkForce e U * g U) = 0 := by
    unfold av ymExpect4D
    simp_rw [wilsonBoltzmann4D_eq_exp_plaqSum]
    change (∫ U, w U * (residual t e U * f U - linkForce e U * g U) ∂Ω) / _ = 0
    rw [h, zero_div]
  rw [av_sub t ha hb] at hz
  exact sub_eq_zero.mp hz

end Orbit

section Residual

def reaction (t : ℝ) (e : E) (U : Ξ) :=
  linkForce e U + 2 * t * linkForce e U * stapleSum e U

theorem reaction_cont (t : ℝ) (e : E) : Continuous (reaction t e) :=
  (continuous_linkForce e).add ((continuous_const.mul (continuous_linkForce e)).mul
    (continuous_stapleSum e))

theorem d_residual (hn : ∀ i, 2 ≤ N i) (t : ℝ) (e : E) (U : Ξ) (r : ℝ) :
    HasDerivAt (fun u : ℝ ↦ residual t e (turn e u U)) (-reaction t e (turn e r U)) r := by
  have h := (d_staple hn e U r).sub (((d_force hn e U r).pow 2).const_mul t)
  convert h using 1
  · funext u; rfl
  · simp only [reaction, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring

theorem residual_second (hn : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 ≤ t) (e : E) :
    av t N (fun U ↦ residual t e U ^ 2) ≤ 432 := by
  have hf : Continuous (fun U ↦ linkForce e U ^ 2) := (continuous_linkForce e).pow 2
  have hs : t * av t N (fun U ↦ linkForce e U ^ 2) = av t N (stapleSum e) :=
    su2_force_identity hn e t
  have h₁ : av t N (stapleSum e) ≤ 12 := by
    refine (av_mono t (continuous_stapleSum e) (continuous_const (y := (12 : ℝ)))
      (fun U ↦ (abs_le.mp (abs_stapleSum_le hn e U)).2)).trans_eq (av_const _ _)
  have h₂ : av t N (fun U ↦ linkForce e U ^ 2) ≤ 144 := by
    refine (av_mono t hf (continuous_const (y := (144 : ℝ))) ?_).trans_eq (av_const _ _)
    intro U
    have h := abs_le.mp (abs_linkForce_le hn e U)
    nlinarith only [h.1, h.2]
  simp only [sq (residual t e _)]
  rw [multiplier hn t e (residual_cont t e) (reaction_cont t e) (d_residual hn t e)]
  refine (av_mono t ((continuous_linkForce e).mul (reaction_cont t e))
    (Y := fun U ↦ (1 + 24 * t) * linkForce e U ^ 2) (continuous_const.mul hf) ?_).trans ?_
  · intro U
    have h := (abs_le.mp (abs_stapleSum_le hn e U)).2
    simp only [Pi.mul_apply, reaction]
    linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg ht (sq_nonneg (linkForce e U)))]
  · rw [av_mul]
    linarith only [hs, h₁, h₂]

theorem residual_far (hn : ∀ i, 2 ≤ N i) {e f : E} (hf : f ∉ nearby e)
    (t r : ℝ) (U : Ξ) : residual t f (turn e r U) = residual t f U := by
  have h (u : ℝ) := ratio_far hf 1 u r U
  simp only [ratio_formula, Real.exp_eq_exp, one_mul, action_turn hn] at h
  have ha := h Real.pi
  have hb := h (Real.pi / 2)
  rw [Real.sin_pi, Real.cos_pi] at ha
  rw [Real.sin_pi_div_two, Real.cos_pi_div_two] at hb
  have h₁ : stapleSum f (turn e r U) = stapleSum f U := by linarith only [ha]
  have h₂ : linkForce f (turn e r U) = linkForce f U := by linarith only [hb, h₁]
  rw [residual, residual, h₁, h₂]

theorem residual_orthogonal (hn : ∀ i, 2 ≤ N i) {e f : E} (hf : f ∉ nearby e) (t : ℝ) :
    av t N (fun U ↦ residual t e U * residual t f U) = 0 := by
  have hd (U : Ξ) (r : ℝ) : HasDerivAt (fun u : ℝ ↦ residual t f (turn e u U)) (-0) r := by
    simp only [residual_far hn hf, neg_zero]
    exact hasDerivAt_const _ _
  rw [multiplier hn t e (residual_cont t f) (g := fun _ ↦ 0) continuous_const hd]
  simp_rw [mul_zero]
  exact av_const _ _

def total (t : ℝ) (U : Ξ) := ∑ e, residual t e U

theorem total_cont (t : ℝ) : Continuous (total (N := N) t) :=
  continuous_finsetSum _ fun e _ ↦ residual_cont t e

theorem total_second (hn : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 ≤ t) :
    av t N (fun U ↦ total t U ^ 2) ≤ 41472 * sites N := by
  have hrow (e : E) : av t N (fun U ↦ residual t e U * total t U) ≤ 10368 := by
    simp_rw [total, Finset.mul_sum]
    rw [av_sum t (fun (f : E) U ↦ residual t e U * residual t f U)
      (fun f ↦ (residual_cont t e).mul (residual_cont t f))]
    rw [← Finset.sum_subset (Finset.subset_univ (nearby e))
      (fun f _ hf ↦ residual_orthogonal hn hf t)]
    calc
      _ ≤ ∑ _f ∈ nearby e, (432 : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro f _
        have hs := square_test t 1 (residual_cont t e) (residual_cont t f)
        linarith only [hs, residual_second hn ht e, residual_second hn ht f]
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        have h : ((nearby e).card : ℝ) ≤ 24 := by exact_mod_cast nearby_card hn e
        linarith only [h]
  have he (U : Ξ) : total t U ^ 2 = ∑ e, residual t e U * total t U := by
    rw [sq, ← Finset.sum_mul]; rfl
  simp_rw [he]
  rw [av_sum t (fun (e : E) U ↦ residual t e U * total t U)
    (fun e ↦ (residual_cont t e).mul (total_cont t))]
  calc
    _ ≤ ∑ _e : E, (10368 : ℝ) := sum_le_sum fun e _ ↦ hrow e
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, card_link4D, ← card_site4D, sites]
      push_cast
      ring

end Residual

section Testing

def read (t : ℝ) (f : ℝ → ℝ) (U : Ξ) := f (t * score U)

theorem read_cont (t : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (read (N := N) t f) := hf.comp (continuous_const.mul score_cont)

theorem test_row (hn : ∀ i, 2 ≤ N i) (t : ℝ) (e : E)
    {f g : ℝ → ℝ} (hg : Continuous g) (hd : ∀ x, HasDerivAt f (g x) x) :
    av t N (fun U ↦ residual t e U * (read t f U + read t g U)) =
      av t N (fun U ↦ stapleSum e U * read t g U) := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt
  have h := read_cont (N := N) t hg
  have hm : av t N (fun U ↦ residual t e U * read t f U) =
      av t N (fun U ↦ linkForce e U * (t * linkForce e U * read t g U)) := by
    refine multiplier hn t e (read_cont t hf)
      ((continuous_const.mul (continuous_linkForce e)).mul h) ?_
    intro U r
    have he := (hd (t * score (turn e r U))).comp r ((d_score hn e U r).const_mul t)
    convert he using 1
    · rfl
    · unfold read; ring
  have he : (fun U ↦ residual t e U * (read t f U + read t g U)) =
      fun U ↦ residual t e U * read t f U + residual t e U * read t g U := by
    funext U; ring
  have ha : Continuous (fun U ↦ residual t e U * read t f U) :=
    (residual_cont t e).mul (read_cont t hf)
  have hb : Continuous (fun U ↦ residual t e U * read t g U) := (residual_cont t e).mul h
  have hc : Continuous (fun U ↦ linkForce e U * (t * linkForce e U * read t g U)) :=
    (continuous_linkForce e).mul ((continuous_const.mul (continuous_linkForce e)).mul h)
  rw [he, av_add t ha hb, hm, ← av_add t hc hb]
  congr 1
  funext U
  unfold residual
  ring

/-- Exact identity for every continuously differentiable test on the real line. -/
theorem test_action (hn : ∀ i, 2 ≤ N i) (t : ℝ)
    {f g : ℝ → ℝ} (hg : Continuous g) (hd : ∀ x, HasDerivAt f (g x) x) :
    av t N (fun U ↦ total t U * (read t f U + read t g U)) =
      4 * av t N (fun U ↦ score U * read t g U) := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt
  have h := read_cont (N := N) t hg
  have he (U : Ξ) : (∑ e : E, stapleSum e U) = 4 * score U :=
    sum_staple_eq_four_mul hn (fun p ↦ s (plaquetteHolonomy4D U p))
  simp_rw [total, Finset.sum_mul]
  rw [av_sum t (fun (e : E) U ↦ residual t e U * (read t f U + read t g U))
    (fun e ↦ (residual_cont t e).mul ((read_cont t hf).add h))]
  simp_rw [test_row hn t _ hg hd]
  rw [← av_sum t (fun (e : E) U ↦ stapleSum e U * read t g U)
    (fun e ↦ (continuous_stapleSum e).mul h)]
  simp_rw [← Finset.sum_mul, he, mul_assoc]
  exact av_mul _ _ _

theorem abs_av (t : ℝ) (F : Ξ → ℝ) :
    |av t N F| ≤ av t N (fun U ↦ |F U|) := by
  unfold av ymExpect4D
  rw [abs_div, abs_of_pos (wilsonPartition4D_pos G cs t N)]
  apply div_le_div_of_nonneg_right _ (wilsonPartition4D_pos G cs t N).le
  refine abs_integral_le_integral_abs.trans_eq ?_
  exact integral_congr_ae <| Eventually.of_forall fun U ↦
    (abs_mul _ _).trans (by rw [abs_of_pos (wilsonBoltzmann4D_pos s t U)])

theorem total_first (hn : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 ≤ t) :
    av t N (fun U ↦ |total t U|) ≤ 204 * Real.sqrt (sites N) := by
  let a := 204 * Real.sqrt (sites N)
  have ha : 0 < a := by have := volume_pos N; unfold a; positivity
  have hs := square_test t a (continuous_const (y := (1 : ℝ))) (total_cont (N := N) t).abs
  simp only [one_mul, one_pow, sq_abs, av_const] at hs
  have he : a ^ 2 = 41616 * sites N := by
    unfold a
    rw [mul_pow, Real.sq_sqrt (volume_pos _).le]
    ring
  apply le_of_mul_le_mul_left _ ha
  change _ ≤ a * a
  linarith only [he, total_second hn ht, hs, volume_pos N]

theorem bounded_primitive (hn : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 ≤ t)
    {f g : ℝ → ℝ} (hg : Continuous g) (hd : ∀ x, HasDerivAt f (g x) x)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, |f x + g x| ≤ c) :
    |av t N (fun U ↦ score U * g (t * score U))| ≤ 51 * c * Real.sqrt (sites N) := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt
  have hm : Continuous (fun U : Ξ ↦ total t U * (read t f U + read t g U)) :=
    (total_cont (N := N) t).mul ((read_cont t hf).add (read_cont t hg))
  have ha := abs_av t (fun U : Ξ ↦ total t U * (read t f U + read t g U))
  have hb := av_mono t hm.abs (Y := fun U ↦ c * |total t U|)
    (continuous_const.mul (total_cont t).abs) (fun U ↦ by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (h _) (abs_nonneg _))
  rw [av_mul] at hb
  rw [test_action hn t hg hd, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at ha
  change |av t N (fun U ↦ score U * read t g U)| ≤ _
  linarith only [ha, hb, mul_le_mul_of_nonneg_left (total_first hn ht) hc]

end Testing

section Shift

def delta (a : ℝ) (f : ℝ → ℝ) (x : ℝ) := f (x + a) - f x

theorem delta_cont (a : ℝ) {f : ℝ → ℝ} (hf : Continuous f) : Continuous (delta a f) :=
  (hf.comp (continuous_id'.add continuous_const)).sub hf

theorem shift_primitive (a : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1) :
    ∃ p : ℝ → ℝ, (∀ x, HasDerivAt p (delta a f x) x) ∧
      ∀ x, |p x + delta a f x| ≤ |a| + 2 := by
  let P := fun x : ℝ ↦ ∫ y in (0 : ℝ)..x, f y
  have hd (x : ℝ) : HasDerivAt P (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  refine ⟨fun x ↦ P (x + a) - P x, ?_, ?_⟩
  · intro x
    have h := (hd (x + a)).comp x ((hasDerivAt_id' x).add_const a)
    rw [mul_one] at h
    exact h.sub (hd x)
  intro x
  have he : P (x + a) - P x = ∫ y in x..(x + a), f y := by
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm _ (P x)]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 x) (hf.intervalIntegrable x (x + a))).symm
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := f) (a := x) (b := x + a) (C := 1) (fun y _ ↦ by simpa using hb y)
  rw [Real.norm_eq_abs, add_sub_cancel_left, one_mul] at h
  change |P (x + a) - P x + delta a f x| ≤ _
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add h ((abs_sub _ _).trans
    (by linarith only [hb x, hb (x + a)])))

theorem weighted_shift (hn : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 ≤ t)
    (a : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1) :
    |av t N (fun U ↦ score U * delta a f (t * score U))| ≤
      51 * (|a| + 2) * Real.sqrt (sites N) := by
  obtain ⟨p, hd, hh⟩ := shift_primitive a hf hb
  exact bounded_primitive hn ht (delta_cont a hf) hd (by positivity) hh

def attenuate (m : ℝ) (f : ℝ → ℝ) (x : ℝ) := f x / max 1 (x / m)

theorem attenuate_cont (m : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (attenuate m f) :=
  hf.div (continuous_const.max (continuous_id'.div_const m))
    (fun _ ↦ (zero_lt_one.trans_le (le_max_left _ _)).ne')

theorem attenuation_le (m : ℝ) {f : ℝ → ℝ} (hb : ∀ x, |f x| ≤ 1) (x : ℝ) :
    |attenuate m f x| ≤ 1 := by
  have hp := zero_lt_one.trans_le (le_max_left (1 : ℝ) (x / m))
  rw [attenuate, abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
  exact (hb _).trans (le_max_left _ _)

theorem attenuation_price {f : ℝ → ℝ} (hb : ∀ x, |f x| ≤ 1) {x m : ℝ}
    (hm : 0 < m) (hx : |x / m| ≤ 12) (a : ℝ) :
    |delta a f x - x / m * delta a (attenuate m f) x| ≤
      |a| / m + 26 * clip (2 - x / m) := by
  by_cases h : x / m < 1
  · rw [clip_one (by linarith only [h])]
    have hu := (abs_sub (f (x + a)) (f x)).trans (add_le_add (hb _) (hb _))
    have hv := (abs_sub (attenuate m f (x + a)) (attenuate m f x)).trans
      (add_le_add (attenuation_le m hb _) (attenuation_le m hb _))
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    unfold delta
    linarith only [hu, mul_le_mul hx hv (abs_nonneg _) (by norm_num),
      div_nonneg (abs_nonneg a) hm.le]
  push Not at h
  let d := max 1 ((x + a) / m)
  have hd : 1 ≤ d := le_max_left _ _
  have hr : |d - x / m| ≤ |a| / m := by
    have ha : |a / m| = |a| / m := by rw [abs_div, abs_of_pos hm]
    unfold d
    rw [add_div, ← ha, abs_le]
    constructor
    · linarith only [neg_abs_le (a / m), le_max_right (1 : ℝ) (x / m + a / m)]
    · rw [sub_le_iff_le_add]
      exact max_le (by linarith only [h, abs_nonneg (a / m)])
        (by linarith only [le_abs_self (a / m)])
  have he : delta a f x - x / m * delta a (attenuate m f) x =
      (d - x / m) * attenuate m f (x + a) := by
    have h₁ : x / m * attenuate m f x = f x := by
      rw [attenuate, max_eq_right h, mul_div_cancel₀ _ (zero_lt_one.trans_le h).ne']
    have h₂ : d * attenuate m f (x + a) = f (x + a) :=
      mul_div_cancel₀ _ (zero_lt_one.trans_le hd).ne'
    unfold delta
    linarith only [h₁, h₂]
  rw [he, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (attenuation_le m hb _)).trans
    (hr.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (clip_mem _).1)))

theorem clip_mean {t : ℝ} (ht : 65 ≤ t) :
    av t N (fun U ↦ clip (2 - score U / sites N)) ≤ chance t (highCost (N := N) score t) := by
  let f := fun U : Ξ ↦ clip (2 - score U / sites N)
  have hf : Continuous f := clip_cont.comp
    (continuous_const.sub (score_cont.div_const _))
  have hw := continuous_wilsonBoltzmann4D G (N := N) cs t
  have hi := integrable_continuous_linkHaar4D G (hw.mul hf)
  have hd := highCost_measurable (N := N) score_cont t
  unfold av ymExpect4D chance part
  apply div_le_div_of_nonneg_right _ (wilsonPartition4D_pos G cs t N).le
  rw [← integral_indicator hd]
  apply integral_mono hi ((exp_int score_cont t).indicator hd)
  intro U
  change wilsonBoltzmann4D s t U * f U ≤ (highCost (N := N) score t).indicator
    (fun V ↦ Real.exp (t * score V)) U
  have hpos := (wilsonBoltzmann4D_pos s t U).le
  by_cases hu : U ∈ highCost (N := N) score t
  · rw [Set.indicator_of_mem hu]
    exact mul_le_of_le_one_right hpos (clip_mem _).2
  · rw [Set.indicator_of_notMem hu]
    have he : 2 * sites N ≤ score U := by
      by_contra! h
      apply hu
      change 384 * sites N ≤ t * (ceiling N - score U)
      rw [ACommonEnergyWindowForTheTwoWilsonBoxes4D.volume_ceiling]
      have hv := volume_pos N
      nlinarith only [mul_lt_mul_of_pos_left h (by linarith : 0 < t),
        mul_le_mul_of_nonneg_right ht hv.le, hv]
    have hz : f U = 0 := clip_zero (sub_nonpos.mpr ((le_div_iff₀ (volume_pos N)).mpr he))
    rw [hz, mul_zero]

theorem shift_estimate (hn : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 65 ≤ t)
    (he : chance t (highCost (N := N) score t) ≤ 1 / Real.sqrt (sites N))
    (a : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1) :
    |av t N (fun U ↦ delta a f (t * score U))| ≤ (52 * |a| + 128) / Real.sqrt (sites N) := by
  have hp : 0 < t := by linarith
  have hv := volume_pos N
  have hr := Real.sqrt_pos.mpr hv
  have hv' : 1 ≤ sites N := by
    unfold sites
    exact_mod_cast (show 1 ≤ Fintype.card (Site4D N) from Fintype.card_pos)
  let F := attenuate (t * sites N) f
  let u := fun U : Ξ ↦ delta a f (t * score U)
  let v := fun U : Ξ ↦ score U * delta a F (t * score U)
  let r := fun U : Ξ ↦ clip (2 - score U / sites N)
  have hc : Continuous u := read_cont _ (delta_cont _ hf)
  have hd : Continuous v :=
    score_cont.mul (read_cont _ (delta_cont _ (attenuate_cont _ hf)))
  have ha : Continuous r := clip_cont.comp (continuous_const.sub (score_cont.div_const _))
  have h₀ (U : Ξ) : |u U - (1 / sites N) * v U| ≤ |a| / (t * sites N) + 26 * r U := by
    have hx : |t * score U / (t * sites N)| ≤ 12 := by
      rw [mul_div_mul_left _ _ hp.ne', abs_div, abs_of_pos hv, div_le_iff₀ hv]
      exact score_abs U
    have h := attenuation_price hb (mul_pos hp hv) hx a
    rw [mul_div_mul_left _ _ hp.ne'] at h
    unfold u v F r
    simpa only [div_eq_inv_mul, mul_assoc, one_mul] using h
  have hs := (abs_av t (fun U ↦ u U - 1 / sites N * v U)).trans
    (av_mono t (hc.sub (continuous_const.mul hd)).abs
      (Y := fun U ↦ |a| / (t * sites N) + 26 * r U)
      (continuous_const.add (continuous_const.mul ha)) h₀)
  have hc₁ : Continuous (fun U ↦ 1 / sites N * v U) := continuous_const.mul hd
  have hc₂ : Continuous (fun U ↦ 26 * r U) := continuous_const.mul ha
  rw [av_sub t hc hc₁, av_mul, av_add t continuous_const hc₂, av_const, av_mul] at hs
  have hm : av t N r ≤ 1 / Real.sqrt (sites N) := (clip_mean ht).trans he
  have h₁ : |av t N v| ≤ 51 * (|a| + 2) * Real.sqrt (sites N) :=
    weighted_shift hn hp.le a (attenuate_cont _ hf) (attenuation_le _ hb)
  have h₂ : |1 / sites N * av t N v| ≤ 51 * (|a| + 2) / Real.sqrt (sites N) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / sites N), one_div, ← div_eq_inv_mul,
      div_le_div_iff₀ hv hr]
    have h := mul_le_mul_of_nonneg_right h₁ hr.le
    rwa [mul_assoc (51 * _), ← sq, Real.sq_sqrt hv.le] at h
  have h₃ : |a| / (t * sites N) ≤ |a| / Real.sqrt (sites N) := by
    apply div_le_div_of_nonneg_left (abs_nonneg _) hr
    nlinarith only [Real.sq_sqrt hv.le, sq_nonneg (Real.sqrt (sites N) - 1), hv',
      mul_le_mul_of_nonneg_right ht hv.le]
  change |av t N u| ≤ _
  have h₄ := abs_sub_abs_le_abs_sub (av t N u) (1 / sites N * av t N v)
  simp only [div_eq_mul_inv] at hs hm h₂ h₃ h₄ ⊢
  linarith only [hs, hm, h₂, h₃, h₄]

/-- A uniform bound on the dual action of translations, for all continuous tests. -/
theorem translations :
    ∀ᶠ j : ℕ in atTop, ∀ t ∈ band j, ∀ (N : Fin 4 → ℕ) [∀ i, NeZero (N i)],
      (∀ i, 8192 * (6 * j) ^ 2 ≤ N i) → ∀ (a : ℝ) (f : ℝ → ℝ), Continuous f →
      (∀ x, |f x| ≤ 1) → |av t N (fun U ↦ f (t * score U + a)) -
        av t N (fun U ↦ f (t * score U))| ≤ (52 * |a| + 128) / Real.sqrt (sites N) := by
  have hg : Tendsto (fun j : ℕ ↦ speed * j) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop rates.1
  filter_upwards [high_small, eventually_ge_atTop 120, hg.eventually (eventually_ge_atTop 65)]
    with j h hj hb
  intro t ht N _ hn a f hf hh
  have hn' (i : Fin 4) : 2 ≤ N i := le_trans (by nlinarith) (hn i)
  have he := shift_estimate hn' (hb.trans (band_floor ht)) (h t ht N hn) a hf hh
  unfold delta at he
  have hc : Continuous (fun U : field N ↦ f (t * score U + a)) :=
    hf.comp ((continuous_const.mul score_cont).add continuous_const)
  have hd : Continuous (fun U : field N ↦ f (t * score U)) :=
    hf.comp (continuous_const.mul score_cont)
  rwa [av_sub t hc hd] at he

end Shift

section Law

def ensemble (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (t : ℝ) :=
  (linkHaar4D G N).withDensity fun U ↦ ENNReal.ofReal
    (wilsonBoltzmann4D s t U / wilsonPartition4D G s t N)

theorem integrate (t : ℝ) (f : Ξ → ℝ) : ∫ U, f U ∂ensemble N t = av t N f := by
  have hp := wilsonPartition4D_pos G cs t N
  have hm : Measurable (fun U : Ξ ↦ ENNReal.ofReal
      (wilsonBoltzmann4D s t U / wilsonPartition4D G s t N)) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_wilsonBoltzmann4D G cs t).measurable.div_const _)
  rw [ensemble, integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  unfold av ymExpect4D
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards with U
  rw [ENNReal.toReal_ofReal (div_nonneg (wilsonBoltzmann4D_pos s t U).le hp.le), smul_eq_mul]
  ring

theorem probability (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (t : ℝ) :
    IsProbabilityMeasure (ensemble N t) := by
  have h := integrate (N := N) t (fun _ ↦ 1)
  rw [integral_const, smul_eq_mul, mul_one, av_const, measureReal_def] at h
  have hn : ensemble N t Set.univ ≠ ⊤ := by
    intro he
    rw [he, ENNReal.toReal_top] at h
    norm_num at h
  exact ⟨by rw [← ENNReal.ofReal_toReal hn, h, ENNReal.ofReal_one]⟩

def law (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (t a : ℝ) :=
  (ensemble N t).map (fun U ↦ t * score U + a)

theorem law_probability (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (t a : ℝ) :
    IsProbabilityMeasure (law N t a) := by
  have hc : Continuous (fun U : field N ↦ t * score U + a) :=
    (continuous_const.mul score_cont).add continuous_const
  exact (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr (probability N t)

theorem integral_law (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (t a : ℝ)
    {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂law N t a = av t N (fun U ↦ f (t * score U + a)) := by
  rw [law, integral_map _ hf.aestronglyMeasurable, integrate]
  exact ((continuous_const.mul score_cont).add continuous_const).aemeasurable

theorem probability_law (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (t a : ℝ)
    {D : Set ℝ} (hd : MeasurableSet D) :
    (law N t a).real D = MonopoleFreeOpenCylinder4D.wilsonProb4D G s t N
      {U | t * score U + a ∈ D} := by
  have hc : Continuous (fun U : field N ↦ t * score U + a) :=
    (continuous_const.mul score_cont).add continuous_const
  rw [law, measureReal_def, Measure.map_apply hc.measurable hd]
  let B := (fun U : field N ↦ t * score U + a) ⁻¹' D
  have he : MeasurableSet B := hd.preimage hc.measurable
  change (ensemble N t).real B = _
  rw [← mul_one ((ensemble N t).real B), ← smul_eq_mul, ← setIntegral_const,
    ← integral_indicator he, integrate]
  unfold av ymExpect4D MonopoleFreeOpenCylinder4D.wilsonProb4D
  congr 1
  apply integral_congr_ae
  filter_upwards with U
  change wilsonBoltzmann4D s t U * B.indicator (fun _ ↦ (1 : ℝ)) U =
    B.indicator (wilsonBoltzmann4D s t) U
  by_cases hU : U ∈ B <;> simp [hU]

end Law

section Events

theorem regular_compare {P Q : Measure ℝ} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {c : ℝ} (h : ∀ f : ℝ → ℝ, Continuous f → (∀ x, |f x| ≤ 1) →
      (∫ x, f x ∂P) - ∫ x, f x ∂Q ≤ c)
    {D : Set ℝ} (hd : MeasurableSet D) : P.real D - Q.real D ≤ c := by
  by_contra! hh
  let ε := (P.real D - Q.real D - c) / 4
  have hp : 0 < ε := by unfold ε; linarith only [hh]
  have he : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  obtain ⟨K, hk, hK, hk'⟩ := hd.exists_isCompact_sdiff_lt (measure_ne_top P D) he
  obtain ⟨U, hu, hU, -, hu'⟩ := hd.exists_isOpen_sdiff_lt (measure_ne_top Q D) he
  have hr {z : ENNReal} (hz : z < ENNReal.ofReal ε) : z.toReal ≤ ε := by
    simpa only [ENNReal.toReal_ofReal hp.le] using ENNReal.toReal_mono
      ENNReal.ofReal_ne_top hz.le
  have h₁ : P.real (D \ K) ≤ ε := hr hk'
  have h₂ : Q.real (U \ D) ≤ ε := hr hu'
  rw [measureReal_sdiff hk hK.measurableSet] at h₁
  rw [measureReal_sdiff hu hd] at h₂
  have hdis : Disjoint Uᶜ K := Set.disjoint_left.mpr fun _ hx hy ↦ hx (hu (hk hy))
  obtain ⟨f, h₀, h₃, hf⟩ :=
    exists_continuous_zero_one_of_isClosed hU.isClosed_compl hK.isClosed hdis
  have hb (x : ℝ) : |f x| ≤ 1 := by rw [abs_of_nonneg (hf x).1]; exact (hf x).2
  have hi (M : Measure ℝ) [IsFiniteMeasure M] : Integrable f M :=
    (integrable_const (1 : ℝ)).mono' f.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hb x)
  have h₄ : P.real K ≤ ∫ x, f x ∂P := by
    rw [← integral_indicator_one hK.measurableSet]
    apply integral_mono ((integrable_const (1 : ℝ)).indicator hK.measurableSet) (hi P)
    intro x
    by_cases hx : x ∈ K
    · simp only [Set.indicator_of_mem hx, h₃ hx, Pi.one_apply, le_refl]
    · simp only [Set.indicator_of_notMem hx]
      exact (hf x).1
  have h₅ : (∫ x, f x ∂Q) ≤ Q.real U := by
    rw [← integral_indicator_one hU.measurableSet]
    apply integral_mono (hi Q) ((integrable_const (1 : ℝ)).indicator hU.measurableSet)
    intro x
    by_cases hx : x ∈ U
    · simp only [Set.indicator_of_mem hx]
      exact (hf x).2
    · simp only [Set.indicator_of_notMem hx, h₀ (show x ∈ Uᶜ from hx), Pi.zero_apply, le_refl]
  unfold ε at h₁ h₂
  linarith only [hh, h₁, h₂, h₄, h₅, h f f.continuous hb]

/-- All Borel events, with no connectedness or regularity requirement on their boundary. -/
theorem event_shift :
    ∀ᶠ j : ℕ in atTop, ∀ t ∈ band j, ∀ (N : Fin 4 → ℕ) [∀ i, NeZero (N i)],
      (∀ i, 8192 * (6 * j) ^ 2 ≤ N i) → ∀ (a : ℝ) (D : Set ℝ), MeasurableSet D →
      |(law N t a).real D - (law N t 0).real D| ≤ (52 * |a| + 128) / Real.sqrt (sites N) := by
  filter_upwards [translations] with j h
  intro t ht N _ hn a D hd
  let _ := law_probability N t a
  let _ := law_probability N t 0
  have he (f : ℝ → ℝ) (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1) :
      |(∫ x, f x ∂law N t a) - ∫ x, f x ∂law N t 0| ≤
        (52 * |a| + 128) / Real.sqrt (sites N) := by
    rw [integral_law N _ _ hf, integral_law N _ _ hf]
    simp only [add_zero]
    exact h t ht N hn a f hf hb
  rw [abs_sub_le_iff]
  exact ⟨regular_compare (fun f hf hb ↦ (le_abs_self _).trans (he f hf hb)) hd,
    regular_compare (fun f hf hb ↦ (le_abs_self _).trans
      (by rw [abs_sub_comm]; exact he f hf hb)) hd⟩

end Events

section Pair

open Aperanton.UnweightedEnergyCountsForTheTwoLoopWilsonComparison4D
  (together together_cont together_partition)

local notation "Ω₂" => Measure.prod (linkHaar4D G N) (linkHaar4D G N)

def shifted {Y : Type} [MeasurableSpace Y] (M : Measure Y) (f : Y → ℝ) (t a : ℝ) (D : Set ℝ) :=
  part M f t {x | t * f x + a ∈ D} / partition M f t

theorem shifted_law (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (t a : ℝ) {D : Set ℝ}
    (hd : MeasurableSet D) :
    shifted (linkHaar4D G N) score t a D = (law N t a).real D := by
  rw [probability_law N t a hd]
  exact chance_wilson t (hd.preimage ((continuous_const.mul score_cont).add
    continuous_const).measurable)

theorem integrate_pair (t a : ℝ) {D : Set ℝ} (hd : MeasurableSet D) :
    shifted Ω₂ together t a D =
      ∫ U, (law N t a).real {x | t * score U + x ∈ D} ∂ensemble N t := by
  let B := {p : Ξ × Ξ | t * together p + a ∈ D}
  let w := fun U : Ξ ↦ Real.exp (t * score U)
  have hm : MeasurableSet B :=
    hd.preimage ((continuous_const.mul together_cont).add continuous_const).measurable
  let F := fun p : Ξ × Ξ ↦ Real.exp (t * together p)
  have hi : Integrable (B.indicator F) Ω₂ := (exp_int together_cont t).indicator hm
  have he (U : Ξ) : (∫ V, B.indicator F (U,V) ∂Ω) / partition Ω score t =
      w U * (law N t a).real {x | t * score U + x ∈ D} := by
    let C := {x : ℝ | t * score U + x ∈ D}
    let R := {V : Ξ | t * score V + a ∈ C}
    have hc : MeasurableSet C := hd.preimage (continuous_const.add continuous_id').measurable
    have hr : MeasurableSet R :=
      hc.preimage ((continuous_const.mul score_cont).add continuous_const).measurable
    have hV (V : Ξ) : B.indicator F (U,V) = w U * R.indicator w V := by
      have hh : (U,V) ∈ B ↔ V ∈ R := by
        simp only [B, R, C, Set.mem_ofPred_eq, together, mul_add, add_assoc]
      by_cases hx : V ∈ R
      · rw [Set.indicator_of_mem (hh.mpr hx), Set.indicator_of_mem hx]
        simp only [F, w, together, mul_add, Real.exp_add]
      · rw [Set.indicator_of_notMem (mt hh.mp hx), Set.indicator_of_notMem hx, mul_zero]
    change _ = w U * (law N t a).real C
    rw [← shifted_law N t a hc]
    simp_rw [hV]
    rw [integral_const_mul, integral_indicator hr, mul_div_assoc]
    rfl
  rw [shifted, together_partition, sq, part, ← integral_indicator hm, integral_prod _ hi,
    ← div_div, ← integral_div, integrate, av, ymExpect4D]
  congr 1
  refine integral_congr_ae (Eventually.of_forall ?_)
  exact he

theorem pair_shift :
    ∀ᶠ j : ℕ in atTop, ∀ t ∈ band j, ∀ (N : Fin 4 → ℕ) [∀ i, NeZero (N i)],
      (∀ i, 8192 * (6 * j) ^ 2 ≤ N i) → ∀ (a : ℝ) (D : Set ℝ), MeasurableSet D →
      let B := Measure.prod (linkHaar4D G N) (linkHaar4D G N)
      |shifted B together t a D - shifted B together t 0 D| ≤
        (52 * |a| + 128) / Real.sqrt (sites N) := by
  filter_upwards [event_shift] with j h
  intro t ht N _ hn a D hd B
  let _ := probability N t
  let C := fun U : field N ↦ {x : ℝ | t * score U + x ∈ D}
  have hm (U : field N) : MeasurableSet (C U) :=
    hd.preimage (continuous_const.add continuous_id').measurable
  have hi (b : ℝ) : Integrable (fun U ↦ (law N t b).real (C U)) (ensemble N t) := by
    let _ := law_probability N t b
    have hmeas : Measurable (fun U ↦ (law N t b).real (C U)) := by
      have hr : MeasurableSet {p : field N × ℝ | t * score p.1 + p.2 ∈ D} :=
        hd.preimage ((continuous_const.mul (score_cont.comp continuous_fst)).add
          continuous_snd).measurable
      exact (measurable_measure_prodMk_left (ν := law N t b) hr).ennreal_toReal
    refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards with U
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  unfold B
  rw [integrate_pair t a hd, integrate_pair t 0 hd, ← integral_sub (hi a) (hi 0)]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono ((hi a).sub (hi 0)).abs (integrable_const _)
    (fun U ↦ h t ht N hn a (C U) (hm U))).trans_eq ?_
  simp

end Pair

end Aperanton.TotalVariationUnderTranslationOfTheWilsonAction4D
