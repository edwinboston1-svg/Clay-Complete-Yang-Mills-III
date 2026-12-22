import Aperanton.ShiftingAllSixStapleLengthsOffZeroInTheSignedWilsonSlope4D

/-!
# A common staple threshold for the signed Wilson crossing sum

In the radial representation of a single signed slope let u = t a.
The weight becomes independent of the side and coupling. Above 6t
both periodic profiles vanish exactly. Thus one finite integral gives
the entire signed sum, with all subtractions made before averaging.

The mass and first moment on [0,R] have elementary endpoint formulas.
They bound the price of a common affine upper estimate independently
of the number of dyadic sides. The 3/4 pivot allows a different slope
at every horizon.

For the auxiliary Haar lengths, double the strength parameter every
step. The full sequence of errors is absolutely summable with a
uniform bound of 96/b² on the cumulative error. The tests of the
signed main term and the simultaneous obstruction use both formulas.
-/

noncomputable section

open MeasureTheory Filter Set
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)
open Aperanton.PerfectCoverDecimation4D (CoverLink KeptLink)
open Aperanton.TheRelativePhaseBetweenTwoRetainedWilsonFieldsAtComplexCoupling4D
  (radius radius_range)
open Aperanton.TheSignedWilsonResponseAndTheDerivativeOfItsRadialCorrection4D
  (shift shift_cont signed_slope kernel kernel_cont kernel_nn kernel_mass
   kernel_deriv kernel_value value value_deriv value_cont loss loss_zero loss_nonneg
   loss_sq response profile marked residual_eq)
open Aperanton.WilsonStapleRadialResponse4D (residual residual_range)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D (target)
open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase dyadicConfBase_pos)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (cap cap_lt tangent excess samples starting_sides first_pos dyadic_start
   ascent can_sample ordered action_test)
open Aperanton.LocalizingWilsonPatchDependenceToTheRetainedCollars4D (criterion)

namespace Aperanton.OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D

local notation "A" => swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
local notation "Goal₁" => Aperanton.TwoWallsToClayMillennium4D.Wall1ColdRoute4D
  (swapDefect4D SU2Group su2F.wilsonPlaq) (faithfulOneLoopSlope su2F)
local notation "δ" => ((1 : ℝ) / 80 - cap)
local notation "base" => ((187 : ℝ) / 1000)

theorem profile_top {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
    (hN : ∀ i, 2 ≤ N i) (t a : ℝ) (ha : 6 ≤ a) : profile hN t a = 0 := by
  have h (U : KeptLink N → SU2Group) : marked hN t a U = 0 := by
    have he (i : CoverLink N) :
        Aperanton.TheSignedWilsonResponseAndTheDerivativeOfItsRadialCorrection4D.excess
          a (radius hN U i) = 0 :=
      max_eq_right (sub_nonpos.mpr ((radius_range hN U i).2.trans ha))
    simp only [marked,he,Finset.sum_const_zero,mul_zero]
  simp [profile,h]

theorem shift_top (L : ℕ) [NeZero L] (t a : ℝ) (ha : 6 ≤ a) :
    shift L t a = 0 := by
  simp only [shift,profile_top _ t a ha,mul_zero,sub_zero]

/-- The same weight applies at every side. -/
def weight : ℝ → ℝ := kernel 1

theorem weight_cont : Continuous weight := kernel_cont _

theorem weight_nn {u : ℝ} (hu : 0 ≤ u) : 0 ≤ weight u := kernel_nn one_pos.le hu

theorem rescale (t a : ℝ) : kernel t a = t * weight (t * a) := by
  simp only [kernel,weight,one_mul,mul_one]
  ring

theorem mass (R : ℝ) : (∫ u in (0 : ℝ)..R, weight u) = 2 - loss R := by
  simp only [weight,kernel_mass,one_mul,loss_zero]

theorem first_moment (R : ℝ) :
    (∫ u in (0 : ℝ)..R, u * weight u) = 3 / 2 - residual R - R * loss R := by
  let f (x : ℝ) := x * (2 - loss (1 * x)) - value 1 x
  have hd (x : ℝ) : HasDerivAt f (x * weight x) x := by
    have he := ((hasDerivAt_id' x).mul (kernel_deriv 1 x)).sub (value_deriv 1 x)
    refine he.congr_deriv ?_
    unfold weight
    ring
  have hc : Continuous (fun x ↦ x * weight x) := continuous_id.mul weight_cont
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hd x) (hc.intervalIntegrable 0 R),residual_eq]
  simp only [f,value,one_mul,zero_mul]
  ring

theorem weight_price {R : ℝ} (hR : 0 ≤ R) :
    (∫ u in (0 : ℝ)..R, (1 + u) * weight u) ≤ 7 / 2 := by
  have hc : Continuous (fun x ↦ x * weight x) := continuous_id.mul weight_cont
  simp_rw [add_mul,one_mul]
  rw [intervalIntegral.integral_add (weight_cont.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _),mass,first_moment]
  linarith only [(residual_range hR).1,loss_nonneg hR,mul_nonneg hR (loss_nonneg hR)]

def scaled (L : ℕ) [NeZero L] (t u : ℝ) :=
  (target t - t) * shift L t (u / t)

theorem scaled_cont (L : ℕ) [NeZero L] (t : ℝ) : Continuous (scaled L t) :=
  continuous_const.mul ((shift_cont L t).comp (continuous_id.div_const t))

theorem scaled_top (L : ℕ) [NeZero L] {t u : ℝ} (ht : 0 < t) (hu : 6 * t ≤ u) :
    scaled L t u = 0 := by
  rw [scaled,shift_top _ _ _ ((le_div_iff₀ ht).mpr hu),mul_zero]

theorem exact_one (L : ℕ) [NeZero L] {t : ℝ} (ht : 0 < t) :
    tangent L t = ∫ u in (0 : ℝ)..6 * t, scaled L t u * weight u := by
  let f := fun u ↦ scaled L t u * weight u
  have hi := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 6) f t
  rw [mul_zero,mul_comm t 6,smul_eq_mul] at hi
  change (target t - t) *
    Aperanton.Klitys.defectSlope (charPlaq SU2Group su2FundRep) t (2 * L) = _
  rw [signed_slope,← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 6),← hi,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [f,scaled,mul_div_cancel_left₀ _ ht.ne',rescale]
  ring

theorem extended (L : ℕ) [NeZero L] {t R : ℝ} (ht : 0 < t) (hr : 6 * t ≤ R) :
    tangent L t = ∫ u in (0 : ℝ)..R, scaled L t u * weight u := by
  have hc : Continuous (fun u ↦ scaled L t u * weight u) := (scaled_cont L t).mul weight_cont
  have h : (∫ u in 6 * t..R, scaled L t u * weight u) = 0 := by
    have hz : EqOn (fun u ↦ scaled L t u * weight u) (fun _ ↦ (0 : ℝ)) (uIcc (6 * t) R) := by
      rw [uIcc_of_le hr]
      exact fun u hu ↦ by simp only [scaled_top L ht hu.1,zero_mul]
    rw [intervalIntegral.integral_congr hz]
    simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (6 * t))
    (hc.intervalIntegrable (6 * t) R),h,add_zero,exact_one L ht]

local instance nonzero_side (N : ℕ) [NeZero N] (k : ℕ) :
    NeZero (dyadicConfBase N k) := ⟨(dyadicConfBase_pos (NeZero.pos N) k).ne'⟩

/-- Every summand sees the same u. The staple cutoff at side k is u / z k. -/
def total (N : ℕ) [NeZero N] (z : ℕ → ℝ) (n : ℕ) (u : ℝ) :=
  ∑ k ∈ Finset.range n, scaled (dyadicConfBase N k) (z k) u

def centered (N : ℕ) [NeZero N] (z : ℕ → ℝ) (n : ℕ) (u : ℝ) :=
  total N z n u - n * δ / 2

variable (N : ℕ) [NeZero N] (z : ℕ → ℝ) (n : ℕ)

theorem total_cont : Continuous (total N z n) :=
  continuous_finsetSum _ fun _ _ ↦ scaled_cont _ _

theorem centered_cont : Continuous (centered N z n) :=
  (total_cont N z n).sub continuous_const

def fits (z : ℕ → ℝ) (n : ℕ) (R : ℝ) : Prop :=
  ∀ k < n, 6 * z k ≤ R

theorem total_zero {u : ℝ} (hz : ∀ k, 0 < z k) (hu : fits z n u) :
    total N z n u = 0 :=
  Finset.sum_eq_zero fun k hk ↦ scaled_top _ (hz k) (hu k (Finset.mem_range.mp hk))

theorem exact_sum {R : ℝ} (hz : ∀ k, 0 < z k) (hr : fits z n R) :
    excess N z n = (∫ u in (0 : ℝ)..R, total N z n u * weight u) - n * δ := by
  have hi (k : ℕ) (_ : k ∈ Finset.range n) :
      IntervalIntegrable (fun u ↦ scaled (dyadicConfBase N k) (z k) u * weight u)
        volume 0 R :=
    ((scaled_cont _ _).mul weight_cont).intervalIntegrable 0 R
  unfold excess total
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum hi,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦ extended _ (hz k) (hr k (Finset.mem_range.mp hk))

theorem exact_centered {R : ℝ} (hz : ∀ k, 0 < z k) (hr : fits z n R) :
    (∫ u in (0 : ℝ)..R, centered N z n u * weight u) =
      excess N z n + n * δ / 2 * loss R := by
  have ha : IntervalIntegrable (fun u ↦ total N z n u * weight u) volume 0 R :=
    ((total_cont N z n).mul weight_cont).intervalIntegrable 0 R
  have hb : IntervalIntegrable (fun u ↦ (n : ℝ) * δ / 2 * weight u) volume 0 R :=
    (continuous_const.mul weight_cont).intervalIntegrable 0 R
  simp_rw [centered,sub_mul (total N z n _)]
  rw [intervalIntegral.integral_sub ha hb,intervalIntegral.integral_const_mul,mass,
    exact_sum N z n hz hr]
  ring

theorem error_sign {R : ℝ} (hR : 0 ≤ R) : 0 ≤ n * δ / 2 * loss R :=
  mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg n)
    (sub_nonneg.mpr cap_lt.le)) (by norm_num)) (loss_nonneg hR)

theorem cutoff_error {R : ℝ} (hR : 1 ≤ R) (hn : (n : ℝ) ≤ R) :
    0 ≤ n * δ / 2 * loss R ∧ n * δ / 2 * loss R ≤ δ / (2 * R) := by
  have hp : 0 < R := by linarith
  have hd := sub_pos.mpr cap_lt
  refine ⟨error_sign n hp.le,(le_div_iff₀ (by positivity)).mpr ?_⟩
  calc
    _ = δ * ((n : ℝ) * R * loss R) := by ring
    _ ≤ δ * (R ^ 2 * loss R) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
        (loss_nonneg hp.le)) hd.le
      rw [sq]
      exact mul_le_mul_of_nonneg_right hn hp.le
    _ ≤ δ := mul_le_of_le_one_right hd.le (loss_sq hR)

def price (R : ℝ) := ∫ u in (0 : ℝ)..R, (1 + u) * weight u

theorem price_nonneg {R : ℝ} (hr : 0 ≤ R) : 0 ≤ price R :=
  intervalIntegral.integral_nonneg hr fun _ hu ↦
    mul_nonneg (add_nonneg zero_le_one hu.1) (weight_nn hu.1)

theorem price_eq (R : ℝ) :
    price R = 7 / 2 - (residual R + (1 + R) * loss R) := by
  have hc : Continuous (fun x ↦ x * weight x) := continuous_id.mul weight_cont
  unfold price
  simp_rw [add_mul,one_mul]
  rw [intervalIntegral.integral_add (weight_cont.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _),mass,first_moment]
  ring

/-- A single dimensionless threshold for all the first n couplings.
The last term on the right corrects for the omitted tail of the constant. -/
theorem witness {R : ℝ} (hz : ∀ k, 0 < z k) (hr : fits z n R) (hR : 0 < R) :
    ∃ u ∈ Ioc (0 : ℝ) R, excess N z n + n * δ / 2 * loss R =
        centered N z n u / (1 + u) * price R := by
  let f (u : ℝ) := centered N z n u / (1 + u)
  let g (u : ℝ) := (1 + u) * weight u
  have hf : ContinuousOn f (Ioc (0 : ℝ) R) :=
    (centered_cont N z n).continuousOn.div (continuous_const.add continuous_id).continuousOn
      fun u hu ↦ (add_pos one_pos hu.1).ne'
  have hg : Continuous g := (continuous_const.add continuous_id).mul weight_cont
  have he : EqOn (fun u ↦ f u * g u) (fun u ↦ centered N z n u * weight u) (Ioc 0 R) := by
    intro u hu
    dsimp only [f,g]
    rw [← mul_assoc,div_mul_cancel₀ _ (add_pos one_pos hu.1).ne']
  have hi : IntegrableOn (fun u ↦ centered N z n u * weight u) (Ioc 0 R) volume :=
    (((centered_cont N z n).mul weight_cont).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have he' : (fun u ↦ f u * g u) =ᵐ[volume.restrict (Ioc 0 R)]
      (fun u ↦ centered N z n u * weight u) :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun _ hu ↦ he hu
  obtain ⟨u,hu,h⟩ := exists_eq_const_mul_setIntegral_of_nonneg
    (isConnected_Ioc hR) measurableSet_Ioc hf
    ((hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
    ((integrable_congr he').mpr hi) (fun v hv ↦
      mul_nonneg (add_pos one_pos hv.1).le (weight_nn hv.1.le))
  refine ⟨u,hu,?_⟩
  rw [← exact_centered N z n hz hr,price,intervalIntegral.integral_of_le hR.le,
    intervalIntegral.integral_of_le hR.le,← integral_congr_ae he']
  exact h

/-- All affine tilts about 3/4 integrate to a nonpositive correction on
the finite prefix once the right endpoint is past all the staples.
The slope may grow with the prefix. -/
theorem pivot_upper {R B b : ℝ} (hz : ∀ k, 0 < z k) (hr : fits z n R)
    (hR : 0 ≤ R) (hb : 0 ≤ b)
    (h : ∀ u ∈ Icc (0 : ℝ) R, centered N z n u ≤ B + b * (u - 3 / 4)) :
    excess N z n ≤ 2 * B := by
  let c := B - b * (3 / 4)
  have hi : IntervalIntegrable (fun u ↦ centered N z n u * weight u) volume 0 R :=
    ((centered_cont N z n).mul weight_cont).intervalIntegrable 0 R
  have hj : IntervalIntegrable (fun u ↦ c * weight u) volume 0 R :=
    (continuous_const.mul weight_cont).intervalIntegrable 0 R
  have hk : IntervalIntegrable (fun u ↦ b * (u * weight u)) volume 0 R :=
    (continuous_const.mul (continuous_id.mul weight_cont)).intervalIntegrable 0 R
  have he : (∫ u in (0 : ℝ)..R, centered N z n u * weight u) ≤
      ∫ u in (0 : ℝ)..R, c * weight u + b * (u * weight u) := by
    refine intervalIntegral.integral_mono_on hR hi (hj.add hk) fun u hu ↦ ?_
    rw [← mul_assoc,← add_mul]
    apply mul_le_mul_of_nonneg_right _ (weight_nn hu.1)
    unfold c
    linarith only [h u hu]
  rw [exact_centered N z n hz hr,intervalIntegral.integral_add hj hk,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    mass,first_moment] at he
  have hx := h R ⟨hR,le_rfl⟩
  rw [centered,total_zero N z n hz hr] at hx
  unfold c at he
  linarith only [he,mul_le_mul_of_nonneg_right hx (loss_nonneg hR),
    mul_nonneg hb (residual_range hR).1]

theorem affine {R B C : ℝ} (hz : ∀ k, 0 < z k) (hr : fits z n R) (hR : 0 ≤ R)
    (hC : 0 ≤ C)
    (h : ∀ u ∈ Icc (0 : ℝ) R, centered N z n u ≤ B + C * u) :
    excess N z n ≤ 2 * B + 3 / 2 * C := by
  rw [show 2 * B + 3 / 2 * C = 2 * (B + C * (3 / 4)) by ring]
  refine pivot_upper N z n hz hr hR hC fun u hu ↦ ?_
  linarith only [h u hu]

/-- The threshold giving a positive excess must lie inside the support.
Taking R arbitrarily large cannot shift this witness into the tail. -/
theorem positive_witness {R : ℝ} (hz : ∀ k, 0 < z k) (hr : fits z n R)
    (hR : 0 < R) (he : 0 < excess N z n) :
    ∃ u > 0, (∃ k < n, u < 6 * z k) ∧
      (1 + u) * excess N z n ≤ 7 / 2 * centered N z n u := by
  obtain ⟨u,hu,hm⟩ := witness N z n hz hr hR
  have h₀ := error_sign n hR.le
  have hh := add_pos_of_pos_of_nonneg he h₀
  rw [hm] at hh
  have hd := pos_of_mul_pos_left hh (price_nonneg hR.le)
  have hu₀ := add_pos one_pos hu.1
  have hc : 0 < centered N z n u := by
    simpa only [zero_mul] using (lt_div_iff₀ hu₀).mp hd
  refine ⟨u,hu.1,?_,?_⟩
  · by_contra! hf
    rw [centered,total_zero N z n hz hf] at hc
    have hv := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr cap_lt.le)
    linarith only [hc,hv]
  · have h₁ := mul_le_mul_of_nonneg_left (show price R ≤ 7 / 2 from weight_price hR.le) hd.le
    have h₂ : excess N z n ≤ centered N z n u / (1 + u) * (7 / 2) := by
      linarith only [h₀,hm,h₁]
    rw [div_mul_eq_mul_div] at h₂
    rw [mul_comm (1 + u),mul_comm (7 / 2)]
    exact (le_div_iff₀ hu₀).mp h₂

theorem positive_samples (hb : A base N ≤ 1 / 80) (hs : samples N z) (k : ℕ) :
    0 < z k := by
  have hp := dyadicConfBase_pos (NeZero.pos N) k
  exact (first_pos hp).trans ((ascent hp (dyadic_start hb k)).1.trans_lt (hs k).1.1)

theorem last_fits (hm : StrictMono z) : fits z n (6 * z n) :=
  fun _ hk ↦ mul_le_mul_of_nonneg_left (hm hk).le (by norm_num)

theorem uniform_upper (hb : A base N ≤ 1 / 80) (hs : samples N z)
    {B C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m, ∀ u ∈ Icc (0 : ℝ) (6 * z m), centered N z m u ≤ B + C * u) :
    ∀ m, excess N z m ≤ 2 * B + 3 / 2 * C := by
  have hp := positive_samples N z hb hs
  have hm := ordered (NeZero.pos N) hb hs
  exact fun m ↦ affine N z m hp (last_fits z m hm) (mul_nonneg (by norm_num) (hp m).le)
    hC (h m)

theorem wall1_of_affine (hb : A base N ≤ 1 / 80) (hs : samples N z)
    {B C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m, ∀ u ∈ Icc (0 : ℝ) (6 * z m), centered N z m u ≤ B + C * u) :
    (∃ M : ℕ, ∃ _hM : NeZero M, criterion M) ∧ Goal₁ :=
  action_test (NeZero.pos N) hb hs (uniform_upper N z hb hs hC h)

/-- Unbounded excess forces an arbitrarily high normalized profile
at one common threshold on arbitrarily late prefixes. -/
def large (N : ℕ) [NeZero N] (z : ℕ → ℝ) : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∀ K : ℕ, ∃ m ≥ K, ∃ u > 0, (∃ k < m, u < 6 * z k) ∧
    B * (1 + u) < centered N z m u

theorem large_of_unbounded (hb : A base N ≤ 1 / 80) (hs : samples N z)
    (hu : ∀ B : ℝ, ∃ m, B < excess N z m) : large N z := by
  intro B hB K
  obtain ⟨D,hD⟩ := ((Finset.finite_toSet (Finset.range K)).image (excess N z)).bddAbove
  obtain ⟨m,hm⟩ := hu (max D (7 / 2 * B))
  have he := (le_max_right _ _).trans_lt hm
  have hmk : K ≤ m := by
    by_contra! h
    have hd : excess N z m ≤ D := hD ⟨m,Finset.mem_range.mpr h,rfl⟩
    exact hm.not_ge (hd.trans (le_max_left _ _))
  have hp := positive_samples N z hb hs
  have ht := ordered (NeZero.pos N) hb hs
  obtain ⟨u,hu',hk,hc⟩ := positive_witness N z m hp (last_fits z m ht)
    (mul_pos (by norm_num) (hp _)) (lt_of_le_of_lt (by positivity) he)
  refine ⟨m,hmk,u,hu',hk,?_⟩
  linarith only [hc,mul_lt_mul_of_pos_left he (add_pos one_pos hu')]

theorem obstruction (hw : ¬ Goal₁) :
    ∀ᶠ L : ℕ in atTop, ∃ _hL : NeZero L, (∃ y, samples L y) ∧
      ∀ y, samples L y → StrictMono y ∧ large L y := by
  filter_upwards [starting_sides] with L hL
  let _ : NeZero L := ⟨hL.1.ne'⟩
  refine ⟨inferInstance,can_sample hL.1 hL.2,fun y hy ↦ ⟨ordered hL.1 hL.2 hy,?_⟩⟩
  apply large_of_unbounded L y hL.2 hy
  intro B
  by_contra! h
  exact hw (action_test hL.1 hL.2 hy h).2

/-- Consider two *common* thresholds bracketing 3/4, with the barycentric
weights that give exactly 3/4. A constant observation on the left may
also be used, corresponding to a second threshold at infinity. -/
def chords (f : ℝ → ℝ) (R B : ℝ) : Prop :=
  (∀ u ∈ Icc (0 : ℝ) (3 / 4), f u ≤ B) ∧
  ∀ u ∈ Ico (0 : ℝ) (3 / 4), ∀ v ∈ Ioc (3 / 4 : ℝ) R,
    (v - 3 / 4) * (f u - B) + (3 / 4 - u) * (f v - B) ≤ 0

theorem line_of_chords {f : ℝ → ℝ} {R B : ℝ} (h : chords f R B) (hR : 3 / 4 < R) :
    ∃ b ≥ 0, ∀ u ∈ Icc (0 : ℝ) R, f u ≤ B + b * (u - 3 / 4) := by
  let S := (fun v ↦ (f v - B) / (v - 3 / 4)) '' Ioc (3 / 4 : ℝ) R
  have hn : S.Nonempty := ⟨_,R,⟨hR,le_rfl⟩,rfl⟩
  have hu (u : ℝ) (hu : u ∈ Ico (0 : ℝ) (3 / 4)) :
      ∀ s ∈ S, s ≤ (B - f u) / (3 / 4 - u) := by
    rintro _ ⟨v,hv,rfl⟩
    apply (div_le_div_iff₀ (sub_pos.mpr hv.1) (sub_pos.mpr hu.2)).mpr
    linarith only [h.2 u hu v hv]
  have hS : BddAbove S := ⟨_,hu 0 ⟨le_rfl,by norm_num⟩⟩
  refine ⟨max 0 (sSup S),le_max_left _ _,fun u hx ↦ ?_⟩
  rcases lt_trichotomy u (3 / 4) with hl|he|hr
  · have hk : max 0 (sSup S) ≤ (B - f u) / (3 / 4 - u) :=
      max_le (div_nonneg (sub_nonneg.mpr (h.1 u ⟨hx.1,hl.le⟩)) (sub_nonneg.mpr hl.le))
        (csSup_le hn (hu u ⟨hx.1,hl⟩))
    linarith only [(le_div_iff₀ (sub_pos.mpr hl)).mp hk]
  · rw [he,sub_self,mul_zero,add_zero]
    exact h.1 _ ⟨by norm_num,le_rfl⟩
  · have hk : (f u - B) / (u - 3 / 4) ≤ max 0 (sSup S) :=
      (le_csSup hS ⟨u,⟨hr,hx.2⟩,rfl⟩).trans (le_max_right _ _)
    linarith only [(div_le_iff₀ (sub_pos.mpr hr)).mp hk]

theorem pivot_chords {R B : ℝ} (hz : ∀ k, 0 < z k) (hr : fits z n R)
    (hR : 3 / 4 < R) (h : chords (centered N z n) R B) :
    excess N z n ≤ 2 * B := by
  obtain ⟨_,hb,hh⟩ := line_of_chords h hR
  exact pivot_upper N z n hz hr (by linarith) hb hh

theorem sample_floor (hb : A base N ≤ 1 / 80) (hs : samples N z) (k : ℕ) :
    base ≤ z k := by
  have hp := dyadicConfBase_pos (NeZero.pos N) k
  have h₀ : base ≤ Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D.first
      (dyadicConfBase N k) :=
    (Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D.least hp).1.1
  exact h₀.trans ((ascent hp (dyadic_start hb k)).1.trans (hs k).1.1.le)

theorem wall1_of_chords (hb : A base N ≤ 1 / 80) (hs : samples N z) {B : ℝ}
    (hc : ∀ m, chords (centered N z m) (6 * z m) B) :
    (∀ m, excess N z m ≤ 2 * B) ∧ (∃ M : ℕ, ∃ _hM : NeZero M, criterion M) ∧ Goal₁ := by
  have he (m : ℕ) : excess N z m ≤ 2 * B :=
    pivot_chords N z m (positive_samples N z hb hs)
      (last_fits z m (ordered (NeZero.pos N) hb hs))
      (by linarith only [sample_floor N z hb hs m]) (hc m)
  exact ⟨he,action_test (NeZero.pos N) hb hs he⟩

open Aperanton.ShiftingAllSixStapleLengthsOffZeroInTheSignedWilsonSlope4D
  (signedLength strength tangent_error)
open Aperanton.ColdWindowOfSU2UpTo187ThousandthsInAFixedGaugeOfTheKeptLinks4D
  (faithfulOneLoopSlope_le_window)
open Aperanton.ColdOrbitOfTheWilsonComparison4D (faithfulOneLoopSlope_pos)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
  (speed logWeight target_eq)

/-- The auxiliary length parameter doubles at each scale. -/
def lifted (L : ℕ) [NeZero L] (b t : ℝ) :=
  2 * (target t - t) * signedLength L (strength L b) t

def shiftedSum (N : ℕ) [NeZero N] (z : ℕ → ℝ) (n : ℕ) (b : ℝ) :=
  ∑ k ∈ Finset.range n, (lifted (dyadicConfBase N k) (b * 2 ^ k) (z k) - δ)

theorem increment {t : ℝ} (ht : base ≤ t) : target t - t ≤ 6 * t ^ 2 := by
  have hu := faithfulOneLoopSlope_le_window su2F rfl
  have hp := faithfulOneLoopSlope_pos su2F
  have hs : speed ≤ 13 / 100 := by
    unfold speed
    linarith only [hu,mul_lt_mul_of_pos_left Real.log_two_lt_d9 hp]
  have hr : logWeight ≤ 8 / 100 := by
    unfold logWeight
    linarith only [hu]
  have hc := Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D.coefficients
  have he : speed * logWeight / t ≤ 6 / 100 := by
    apply (div_le_iff₀ (by linarith only [ht] : 0 < t)).mpr
    linarith only [ht,mul_le_mul hs hr hc.1.le (by norm_num)]
  rw [target_eq]
  nlinarith only [hs,he,ht]

theorem step_error (L : ℕ) [NeZero L] {b t : ℝ} (hb : 1 ≤ b) (ht : base ≤ t) :
    |tangent L t - lifted L b t| ≤ 72 / b ^ 2 := by
  refine (tangent_error L hb (show 1 / 16 ≤ t by linarith only [ht])).trans ?_
  have hp : 0 < b := by linarith
  have hq : 0 < t := by linarith
  rw [← mul_div_assoc,mul_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  have hx := mul_le_mul_of_nonneg_right (increment ht) (sq_nonneg b)
  linarith only [hx]

theorem geometric_error (L : ℕ) [NeZero L] {b t : ℝ} (hb : 1 ≤ b) (ht : base ≤ t) (k : ℕ) :
    |tangent L t - lifted L (b * 2 ^ k) t| ≤ 72 / b ^ 2 * (1 / 4 : ℝ) ^ k := by
  have hp := one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := k)
  refine (step_error L (one_le_mul_of_one_le_of_one_le hb hp) ht).trans_eq ?_
  rw [mul_pow,← pow_mul,mul_comm k 2,pow_mul,div_pow,one_pow]
  norm_num
  ring

/-- Uniform error on the entire signed two-loop sum, including the first
scale. No growth estimate for the crossing couplings enters the bound. -/
theorem cumulative_error (hz : ∀ k, base ≤ z k) {b : ℝ} (hb : 1 ≤ b) :
    |excess N z n - shiftedSum N z n b| ≤
      96 / b ^ 2 * (1 - (1 / 4 : ℝ) ^ n) := by
  induction n with
  | zero => simp [excess,shiftedSum]
  | succ n ih =>
    have he : excess N z (n + 1) - shiftedSum N z (n + 1) b =
        (excess N z n - shiftedSum N z n b) +
          (tangent (dyadicConfBase N n) (z n) -
            lifted (dyadicConfBase N n) (b * 2 ^ n) (z n)) := by
      unfold excess shiftedSum
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      ring
    rw [he,pow_succ]
    refine (abs_add_le _ _).trans ((add_le_add ih
      (geometric_error _ hb (hz n) n)).trans_eq ?_)
    ring

theorem uniform_error (hz : ∀ k, base ≤ z k) {b : ℝ} (hb : 1 ≤ b) :
    |excess N z n - shiftedSum N z n b| ≤ 96 / b ^ 2 :=
  (cumulative_error N z n hz hb).trans (mul_le_of_le_one_right (by positivity)
    (sub_le_self _ (by positivity)))

theorem uniform_on_crossings :
    ∀ᶠ L : ℕ in atTop, ∃ _hL : NeZero L, (∃ y, samples L y) ∧
      ∀ y, samples L y → ∀ m b, 1 ≤ b →
        |excess L y m - shiftedSum L y m b| ≤ 96 / b ^ 2 := by
  filter_upwards [starting_sides] with L hL
  let _ : NeZero L := ⟨hL.1.ne'⟩
  exact ⟨inferInstance,can_sample hL.1 hL.2,fun y hy m _ hb ↦
    uniform_error L y m (sample_floor L y hL.2 hy) hb⟩

theorem bounded_iff (hz : ∀ k, base ≤ z k) {b : ℝ} (hb : 1 ≤ b) :
    (∃ B : ℝ, ∀ m, excess N z m ≤ B) ↔ ∃ B : ℝ, ∀ m, shiftedSum N z m b ≤ B := by
  constructor
  · rintro ⟨B,hB⟩
    exact ⟨B + 96 / b ^ 2,fun m ↦ by
      linarith only [hB m,(abs_le.mp (uniform_error N z m hz hb)).1]⟩
  · rintro ⟨B,hB⟩
    exact ⟨B + 96 / b ^ 2,fun m ↦ by
      linarith only [hB m,(abs_le.mp (uniform_error N z m hz hb)).2]⟩

/-- The complete series of absolute errors is summable, including the
strong-coupling range. The linear growth of the samples is unnecessary. -/
theorem summable_error (hz : ∀ k, base ≤ z k) {b : ℝ} (hb : 1 ≤ b) :
    Summable fun k ↦ |tangent (dyadicConfBase N k) (z k) -
      lifted (dyadicConfBase N k) (b * 2 ^ k) (z k)| := by
  have hg := summable_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    (by norm_num)
  exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun k ↦ geometric_error _ hb (hz k) k) (hg.mul_left (72 / b ^ 2))

theorem wall1_of_lengths (hb : A base N ≤ 1 / 80) (hs : samples N z)
    {b B : ℝ} (hp : 1 ≤ b) (hB : ∀ m, shiftedSum N z m b ≤ B) :
    (∃ M : ℕ, ∃ _hM : NeZero M, criterion M) ∧ Goal₁ := by
  obtain ⟨_,he⟩ := (bounded_iff N z (sample_floor N z hb hs) hp).mpr ⟨B,hB⟩
  exact action_test (NeZero.pos N) hb hs he

/-- On each bad prefix the same threshold detects a large stop-loss
difference and all auxiliary strengths give a large signed length sum. -/
theorem simultaneous (hw : ¬ Goal₁) (hb : A base N ≤ 1 / 80) (hs : samples N z)
    (D : ℝ) (hD : 0 ≤ D) (K : ℕ) :
    ∃ m ≥ K, (∀ b ≥ (1 : ℝ), D < shiftedSum N z m b) ∧
      ∃ u > 0, (∃ k < m, u < 6 * z k) ∧ D * (1 + u) < centered N z m u := by
  obtain ⟨B,hB⟩ := ((Finset.finite_toSet (Finset.range K)).image (excess N z)).bddAbove
  have hh : ∃ m, max B (7 / 2 * D + 96) < excess N z m := by
    by_contra! h
    exact hw (action_test (NeZero.pos N) hb hs h).2
  obtain ⟨m,hm⟩ := hh
  have he := (le_max_right _ _).trans_lt hm
  have hmk : K ≤ m := by
    by_contra! h
    have hd : excess N z m ≤ B := hB ⟨m,Finset.mem_range.mpr h,rfl⟩
    exact hm.not_ge (hd.trans (le_max_left _ _))
  refine ⟨m,hmk,fun b h ↦ ?_,?_⟩
  · have ht := (abs_le.mp (uniform_error N z m (sample_floor N z hb hs) h)).2
    have hc : 96 / b ^ 2 ≤ 96 := div_le_self (by norm_num) (one_le_pow₀ h)
    linarith only [ht,hc,he,hD]
  · have hp := positive_samples N z hb hs
    have ht := ordered (NeZero.pos N) hb hs
    obtain ⟨u,hu,hk,hc⟩ := positive_witness N z m hp (last_fits z m ht)
      (mul_pos (by norm_num) (hp _)) (by linarith only [he,hD])
    refine ⟨u,hu,hk,?_⟩
    have hx : 7 / 2 * D < excess N z m := by linarith only [he]
    linarith only [hc,mul_lt_mul_of_pos_left hx (add_pos one_pos hu)]

end Aperanton.OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D
