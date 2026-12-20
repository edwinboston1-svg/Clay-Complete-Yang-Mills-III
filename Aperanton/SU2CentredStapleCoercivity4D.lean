/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SU2StapledNormalizer4D
import Aperanton.HaarIdentityOfTheCentredStapledKernel4D
import Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D

/-!
# A signed cost for the centred SU(2) step

Separate the trace deficit of the 192 paths into their mean loss of radius
and the angular deficit from the preferred link. The angular term retains
the entire sharpness a, while the radial term has a uniform lower bound.
-/
namespace Aperanton.SU2CentredStapleCoercivity4D
open MeasureTheory Set Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SU2HaarBesselEnclosure4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SU2StapledNormalizer4D Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.HaarIdentityOfTheCentredStapledKernel4D
open Aperanton.BlockCentreOfSU2FromTheTransportsOfACell4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.GaugeAveragedBlockKernelAndInvariantFibre4D
open Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D

set_option autoImplicit false
noncomputable section
variable {Nf Nc : Fin 4 → ℕ}

private lemma zero_action (U : Link4D Nf → SU2Group) (ℓ : Link4D Nc)
    (v : SU2Group) (h₁ : pathColumn U ℓ 0 = 0) (h₂ : pathColumn U ℓ 1 = 0) :
    stapledLinkAct chi 1 U ℓ v = 0 := by
  have he (p : SU2Group) :
      chi (p⁻¹ * v) = 2 * (star (p.1.1 0 0) * v.1.1 0 0 + star (p.1.1 1 0) * v.1.1 1 0).re := by
    change (Matrix.trace (p⁻¹ * v).1.1).re = _
    rw [su2_trace_re_eq_two_halfTrace]
    change 2 * (su2FundRep.ρ (p⁻¹ * v) 0 0).re = _
    rw [su2FundRep.ρ_mul, ρ_inv_eq_conjTranspose SU2Group su2FundRep p,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
    rfl
  rw [stapledLinkAct_def]
  simp only [he, ← Finset.mul_sum, ← Complex.re_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← star_sum]
  unfold pathColumn at h₁ h₂
  simp [h₁,h₂]

private lemma zero_radius_action (U : Link4D Nf → SU2Group) (ℓ : Link4D Nc)
    (v : SU2Group) (h₀ : pathRadius U ℓ = 0) : stapledLinkAct chi 1 U ℓ v = 0 := by
  unfold pathRadius at h₀
  have he' := (div_eq_zero_iff.mp h₀).resolve_right (by norm_num)
  have hs := (Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg (pathColumn U ℓ 0))
    (Complex.normSq_nonneg (pathColumn U ℓ 1)))).symm
  rw [he', zero_pow (by decide : 2 ≠ 0)] at hs
  obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg _)
    (Complex.normSq_nonneg _)).mp hs
  rw [Complex.normSq_eq_zero] at h₁ h₂
  exact zero_action U ℓ v h₁ h₂

/-- The mean trace deficit dominates twice the loss of path radius, uniformly
over the selected coarse link. -/
theorem radial_deficit (U : Link4D Nf → SU2Group) (ℓ : Link4D Nc) (v : SU2Group) :
    2 * (1 - pathRadius U ℓ) ≤ stapledPathDeficit su2FundRep U ℓ v := by
  have he : stapledLinkAct chi 1 U ℓ v = 2 - stapledPathDeficit su2FundRep U ℓ v := by
    simpa using stapledLinkAct_eq_mul_sub_deficit su2FundRep 1 U ℓ v
  rcases (radius_nonneg U ℓ).eq_or_lt with h|h
  · rw [zero_radius_action U ℓ v h.symm] at he
    linarith
  · obtain ⟨g,hg⟩ := align U ℓ h
    rw [hg] at he
    have hb : chi (g⁻¹ * v) ≤ 2 := by
      simpa using (abs_le.mp (abs_charPlaq_le_dim SU2Group su2FundRep (g⁻¹ * v))).2
    linarith [mul_le_mul_of_nonneg_left hb h.le]

/-- Uniform control of the two distinct costs, angular misalignment with
coefficient a and loss of radius with coefficient at least one. -/
theorem log_kernel_coercive (U : Link4D Nf → SU2Group) (ℓ : Link4D Nc)
    {a : ℝ} (ha : 1 ≤ a) (v : SU2Group) :
    let δ := stapledPathDeficit su2FundRep U ℓ v
    let d := 1 - pathRadius U ℓ
    δ/2 ≤ a * (δ - 2*d) + d ∧
    a * (δ - 2*d) + d ≤ peak a - Real.log (stapledLinkKer SU2Group chi a U ℓ v) := by
  intro δ d
  have hp : 0 < a := by linarith
  let u := su2CharRatio1 (2*a)
  have hu : 0 < u := lt_trans (by positivity)
    (su2CharRatio1_two_sided_bounds (show 0 < 2*a by positivity)).1
  have hr : 2*a*u^2 + 3*u < 2*a :=
    (su2CharRatio1_two_sided_bounds (show 0 < 2*a by positivity)).2.2
  have hhalf : 2*a*u ≤ 2*a-1 := by
    by_contra! hn
    have hsq := mul_self_lt_mul_self (by linarith : 0 ≤ 2*a-1) hn
    nlinarith [mul_lt_mul_of_pos_left hr hp]
  have hdr : 2*d ≤ δ := radial_deficit U ℓ v
  have hd : 0 ≤ d := sub_nonneg.mpr (radius_le_one U ℓ)
  constructor
  · linarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hdr)]
  · have hh := (log_kernel_dispersion U ℓ hp v).2.1
    have hD : dispersion U ℓ = 2*d - d^2 := by rw [dispersion_eq]; unfold d; ring
    rw [hD] at hh
    dsimp only [δ, d, u] at hhalf hd ⊢
    linarith [mul_le_mul_of_nonneg_right hhalf hd]

/-- The derivative of the displayed barrier simplifies to exp(x)(I₀-I₁).
This yields the leading radial derivative bound down to x = 0. -/
theorem ratio_global {x : ℝ} (hx : 0 ≤ x) :
    x * (1 - su2CharRatio1 x) ≤ 3/2 := by
  let f := fun t ↦ Real.exp t * (2*t*su2WeylI1 t - (2*t-3)*su2WeylI0 t)
  have hd (t : ℝ) : HasDerivAt f (Real.exp t * (su2WeylI0 t - su2WeylI1 t)) t := by
    have h := (hasDerivAt_id' t).const_mul (2:ℝ)
    refine ((Real.hasDerivAt_exp t).mul ((h.mul (hasDerivAt_su2WeylI1 t)).sub
      ((h.sub_const 3).mul (hasDerivAt_su2WeylI0 t)))).congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply]
    linear_combination 2 * Real.exp t * (su2Weyl_three_I1_eq_beta_sin4 t).2
  have hm : Monotone f := by
    apply monotone_of_deriv_nonneg fun y ↦ (hd y).differentiableAt
    intro y
    rw [(hd y).deriv]
    exact mul_nonneg (Real.exp_pos _).le (su2WeylI0_pos_and_ratio_lt_one _).2.1.le
  have h₀ : 0 ≤ f 0 := by
    have := (su2WeylI0_pos_and_ratio_lt_one 0).1
    simp [f]
    linarith
  have h₁ := h₀.trans (hm hx)
  dsimp only [f] at h₁
  have h₂ := nonneg_of_mul_nonneg_right h₁ (Real.exp_pos x)
  have hp := (su2WeylI0_pos_and_ratio_lt_one x).1
  unfold su2CharRatio1
  field_simp
  linarith

/-- Scaling all sharpnesses by the same factor costs at most the Gaussian
power 3/2 per selected link. There is no lower bound on the effective radius. -/
theorem peak_ratio {r a b : ℝ} (hr : 0 ≤ r) (hb : 0 < b) (hba : b ≤ a) :
    peak (a*r) - peak (b*r) ≤ 3/2 * (Real.log a - Real.log b) := by
  let f := fun t ↦ peak (t*r) - 3/2 * Real.log t
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt f ((2-2*su2CharRatio1 (2*(t*r)))*r - 3/2 * t⁻¹) t := by
    have hh := ((peak_deriv (t*r)).comp t ((hasDerivAt_id' t).mul_const r)).sub
      ((Real.hasDerivAt_log ht.ne').const_mul (3/2))
    simp only [one_mul] at hh
    exact hh
  have hm : AntitoneOn f (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · exact fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 0 < t := interior_subset ht
      rw [(hd t ht').deriv]
      have h := ratio_global (show 0 ≤ 2*(t*r) by positivity)
      rw [← mul_assoc] at h
      field_simp
      linarith
  have h := hm (mem_Ioi.mpr hb) (mem_Ioi.mpr (hb.trans_le hba)) hba
  unfold f at h
  linarith

def angular (U : Link4D Nf → SU2Group) (ℓ : Link4D Nc) (v : SU2Group) :=
  stapledPathDeficit su2FundRep U ℓ v - 2 * (1 - pathRadius U ℓ)

theorem angular_nonneg (U : Link4D Nf → SU2Group) (ℓ : Link4D Nc) (v : SU2Group) :
    0 ≤ angular U ℓ v := sub_nonneg.mpr (radial_deficit U ℓ v)

theorem log_exact (U : Link4D Nf → SU2Group) (ℓ : Link4D Nc) (a : ℝ) (v : SU2Group) :
    Real.log (stapledLinkKer SU2Group chi a U ℓ v) =
      peak (a*pathRadius U ℓ) - a * angular U ℓ v := by
  have hact (w : SU2Group) :
      stapledLinkAct chi a U ℓ w = a * (2 - stapledPathDeficit su2FundRep U ℓ w) := by
    simpa only [Nat.cast_ofNat] using stapledLinkAct_eq_mul_sub_deficit su2FundRep a U ℓ w
  have hn : stapledLinkNorm SU2Group chi a U ℓ =
      ∫ w : SU2Group, Real.exp ((a * pathRadius U ℓ) * chi w) ∂(probHaar SU2Group) := by
    rcases (radius_nonneg U ℓ).eq_or_lt with h|h
    · have he (w : SU2Group) : stapledLinkAct chi a U ℓ w = 0 := by
        have hz := zero_radius_action U ℓ w h.symm
        rw [show stapledLinkAct chi 1 U ℓ w = 2 - stapledPathDeficit su2FundRep U ℓ w by
          simpa using stapledLinkAct_eq_mul_sub_deficit su2FundRep 1 U ℓ w] at hz
        rw [hact, hz, mul_zero]
      unfold stapledLinkNorm
      simp only [he, ← h, mul_zero, zero_mul]
    · exact normalizer_eq U ℓ h a
  have hp := stapledLinkNorm_pos SU2Group (continuous_charPlaq SU2Group su2FundRep) a U ℓ
  unfold stapledLinkKer peak angular
  rw [Real.log_div (Real.exp_pos _).ne' hp.ne', Real.log_exp, hact, hn]
  ring

/-- Integration of an angular exponential just changes the sharpness.
The common normalizing factor is controlled before summing over links. -/
theorem link_mgf (U : Link4D Nf → SU2Group) (ℓ : Link4D Nc)
    {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    (∫ v, stapledLinkKer SU2Group chi a U ℓ v * Real.exp ((a-b)*angular U ℓ v)
      ∂(probHaar SU2Group)) ≤ Real.exp (3/2 * (Real.log a - Real.log b)) := by
  let c := peak (a*pathRadius U ℓ) - peak (b*pathRadius U ℓ)
  have hs := continuous_charPlaq SU2Group su2FundRep
  have he (v : SU2Group) : stapledLinkKer SU2Group chi a U ℓ v *
      Real.exp ((a-b)*angular U ℓ v) = Real.exp c * stapledLinkKer SU2Group chi b U ℓ v := by
    have hn (t : ℝ) := stapledLinkKer_pos SU2Group hs t U ℓ v
    apply Real.log_injOn_pos (mul_pos (hn a) (Real.exp_pos _)) (mul_pos (Real.exp_pos _) (hn b))
    rw [Real.log_mul (hn a).ne' (Real.exp_pos _).ne',
      Real.log_mul (Real.exp_pos _).ne' (hn b).ne', Real.log_exp, Real.log_exp,
      log_exact, log_exact]
    unfold c
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_stapledLinkKer SU2Group hs, mul_one, Real.exp_le_exp]
  exact peak_ratio (radius_nonneg U ℓ) hb hba

/-- The upper cost uses the quadratic dispersion term. The lower cost
bounds the radial part from below uniformly, even for incoherent paths. -/
def upperCost (a : ℝ) (U : Link4D Nf → SU2Group) (ℓ : Link4D Nc) (v : SU2Group) :=
  a * stapledPathDeficit su2FundRep U ℓ v - a * su2CharRatio1 (2*a) * dispersion U ℓ

def lowerCost (a : ℝ) (U : Link4D Nf → SU2Group) (ℓ : Link4D Nc) (v : SU2Group) :=
  a * (stapledPathDeficit su2FundRep U ℓ v - 2 * (1 - pathRadius U ℓ)) + (1 - pathRadius U ℓ)

theorem link_sandwich (U : Link4D Nf → SU2Group) (ℓ : Link4D Nc)
    {a : ℝ} (ha : 1 ≤ a) (v : SU2Group) :
    Real.exp (peak a - upperCost a U ℓ v) ≤ stapledLinkKer SU2Group chi a U ℓ v ∧
    stapledLinkKer SU2Group chi a U ℓ v ≤ Real.exp (peak a - lowerCost a U ℓ v) := by
  have h := (log_kernel_dispersion U ℓ (zero_lt_one.trans_le ha) v).1
  have h' := (log_kernel_coercive U ℓ ha v).2
  have hp := stapledLinkKer_pos SU2Group (continuous_charPlaq SU2Group su2FundRep) a U ℓ v
  rw [← Real.le_log_iff_exp_le hp, ← Real.log_le_iff_le_exp hp]
  unfold lowerCost upperCost
  constructor <;> linarith

private lemma cont_deficit (ℓ : Link4D Nc) {v : (Link4D Nf → SU2Group) → SU2Group}
    (hv : Continuous v) :
    Continuous fun U ↦ stapledPathDeficit su2FundRep U ℓ (v U) := by
  unfold stapledPathDeficit
  exact continuous_const.sub (continuous_const.mul
    (continuous_finsetSum _ fun η _ ↦ continuous_finsetSum _ fun σ _ ↦
      (continuous_charPlaq SU2Group su2FundRep).comp
        ((continuous_stapledPathHolonomy SU2Group ℓ η σ).inv.mul hv)))

theorem cont_dispersion (ℓ : Link4D Nc) :
    Continuous fun U : Link4D Nf → SU2Group ↦ dispersion U ℓ := by
  unfold dispersion
  exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
    continuous_finsetSum _ fun σ _ ↦ cont_deficit ℓ (continuous_stapledPathHolonomy _ ℓ η σ))

theorem cont_radius (ℓ : Link4D Nc) :
    Continuous fun U : Link4D Nf → SU2Group ↦ pathRadius U ℓ := by
  have he (U : Link4D Nf → SU2Group) :
      pathRadius U ℓ = Real.sqrt (1 - dispersion U ℓ) := by
    rw [dispersion_eq, sub_sub_cancel, Real.sqrt_sq (radius_nonneg U ℓ)]
  simp_rw [he]
  exact (continuous_const.sub (cont_dispersion ℓ)).sqrt

variable [∀ μ, NeZero (Nc μ)]

def envelope (a : ℝ)
    (C : (Link4D Nf → SU2Group) → Link4D Nc → SU2Group → ℝ)
    (U : Link4D Nf → SU2Group) (V : Link4D Nc → SU2Group) :=
  ∏ ℓ : Link4D Nc, Real.exp (peak a - C U ℓ (V ℓ))

theorem block_sandwich (U : Link4D Nf → SU2Group)
    {a : ℝ} (ha : 1 ≤ a) (V : Link4D Nc → SU2Group) :
    envelope a (upperCost a) U V ≤ stapledBlockKer SU2Group chi a U V ∧
    stapledBlockKer SU2Group chi a U V ≤ envelope a (lowerCost a) U V := by
  have hs : Continuous chi := continuous_charPlaq SU2Group su2FundRep
  constructor
  · exact Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le)
      (fun ℓ _ ↦ (link_sandwich U ℓ ha (V ℓ)).1)
  · exact Finset.prod_le_prod₀ (fun ℓ _ ↦ (stapledLinkKer_pos SU2Group hs a U ℓ (V ℓ)).le)
      (fun ℓ _ ↦ (link_sandwich U ℓ ha (V ℓ)).2)

/-- Independent tilts at the coarse bonds. At unselected bonds b = a, so
there is no contribution from the rest of the volume. -/
theorem block_mgf (U : Link4D Nf → SU2Group) {a : ℝ} (b : Link4D Nc → ℝ)
    (hb : ∀ ℓ, 0 < b ℓ) (hba : ∀ ℓ, b ℓ ≤ a) :
    (∫ V, stapledBlockKer SU2Group chi a U V *
      Real.exp (∑ ℓ, (a - b ℓ) * angular U ℓ (V ℓ)) ∂(linkHaar4D SU2Group Nc)) ≤
      Real.exp (∑ ℓ, 3/2 * (Real.log a - Real.log (b ℓ))) := by
  let f := fun (ℓ : Link4D Nc) (v : SU2Group) ↦
    stapledLinkKer SU2Group chi a U ℓ v * Real.exp ((a - b ℓ) * angular U ℓ v)
  have hs : Continuous chi := continuous_charPlaq SU2Group su2FundRep
  have hf (ℓ : Link4D Nc) : Continuous (f ℓ) := by
    have hd : Continuous (stapledPathDeficit su2FundRep U ℓ) := by
      unfold stapledPathDeficit
      exact continuous_const.sub (continuous_const.mul (continuous_finsetSum _ fun η _ ↦
        continuous_finsetSum _ fun σ _ ↦ hs.comp (continuous_const.mul continuous_id)))
    have he : Continuous (stapledLinkAct chi a U ℓ) := by
      unfold chi
      simp_rw [show stapledLinkAct (charPlaq SU2Group su2FundRep) a U ℓ =
          fun v ↦ a * ((2:ℝ) - stapledPathDeficit su2FundRep U ℓ v) from
        funext fun v ↦ by simpa using stapledLinkAct_eq_mul_sub_deficit su2FundRep a U ℓ v]
      exact continuous_const.mul (continuous_const.sub hd)
    exact ((Real.continuous_exp.comp he).div_const _).mul
      (Real.continuous_exp.comp (continuous_const.mul (hd.sub continuous_const)))
  unfold stapledBlockKer linkHaar4D
  simp_rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  rw [integral_fintype_pi_prod (probHaar SU2Group) f hf]
  refine Finset.prod_le_prod₀ (fun ℓ _ ↦ integral_nonneg fun v ↦ ?_) (fun ℓ _ ↦
    link_mgf U ℓ (hb ℓ) (hba ℓ))
  exact mul_nonneg (stapledLinkKer_pos SU2Group hs a U ℓ v).le (Real.exp_pos _).le

variable [∀ μ, NeZero (Nf μ)]

def centredField (U : Link4D Nf → SU2Group) (V : Link4D Nc → SU2Group) :=
  gaugeTransform4D (fun y ↦ blockCentre U y) V

/-- The two integrals use the same centre, fine weight and coarse field. -/
def costIntegral (a : ℝ)
    (C : (Link4D Nf → SU2Group) → Link4D Nc → SU2Group → ℝ)
    (W : (Link4D Nf → SU2Group) → ℝ) (V : Link4D Nc → SU2Group) :=
  ∫ U, envelope a C U (centredField U V) * W U ∂(linkHaar4D SU2Group Nf)

set_option maxHeartbeats 1000000 in
-- The product of continuous link functions is over the two dependent lattice sizes.
/-- The two-sided estimate passes through the SU(2) centred Haar identity for
every positive continuous gauge-invariant insertion. -/
theorem centred_step (hN : ∀ μ, Nf μ = 2 * Nc μ)
    {a : ℝ} (ha : 1 ≤ a) {W : (Link4D Nf → SU2Group) → ℝ} (hc : Continuous W)
    (hn : ∀ U, 0 ≤ W U) (hg : ∀ g U, W (gaugeTransform4D g U) = W U)
    (V : Link4D Nc → SU2Group) :
    costIntegral a (upperCost a) W V ≤ stepStapledWeight SU2Group chi a W V ∧
    stepStapledWeight SU2Group chi a W V ≤ costIntegral a (lowerCost a) W V := by
  have hs : Continuous chi := continuous_charPlaq SU2Group su2FundRep
  have hV : Continuous fun U : Link4D Nf → SU2Group ↦ centredField U V := by
    have hC (y : Site4D Nc) : Continuous fun U : Link4D Nf → SU2Group ↦ blockCentre U y :=
      (continuous_apply y).comp (continuous_blockCentre (Nf := Nf) (Nc := Nc))
    refine continuous_pi fun ℓ ↦ ?_
    change Continuous fun U : Link4D Nf → SU2Group ↦ blockCentre U ℓ.1 * V ℓ *
      (blockCentre U (shiftSite4D ℓ.1 ℓ.2))⁻¹
    exact ((hC _).mul continuous_const).mul (hC _).inv
  have hk : Continuous fun U : Link4D Nf → SU2Group ↦
      stapledBlockKer SU2Group chi a U (centredField U V) * W U :=
    ((continuous_stapledBlockKer SU2Group (Nc := Nc) (Nf := Nf) hs a).comp
      (continuous_id.prodMk hV)).mul hc
  have hi := hk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := linkHaar4D SU2Group Nf)
  have hl : Continuous fun U ↦ envelope a (upperCost a) U (centredField U V) * W U := by
    refine Continuous.mul ?_ hc
    apply continuous_finsetProd
    intro ℓ _
    apply Real.continuous_exp.comp
    exact continuous_const.sub ((continuous_const.mul
      (cont_deficit ℓ ((continuous_apply ℓ).comp hV))).sub
      (continuous_const.mul (cont_dispersion ℓ)))
  have hu : Continuous fun U ↦ envelope a (lowerCost a) U (centredField U V) * W U := by
    refine Continuous.mul ?_ hc
    apply continuous_finsetProd
    intro ℓ _
    apply Real.continuous_exp.comp
    have hd : Continuous fun U : Link4D Nf → SU2Group ↦ 1 - pathRadius U ℓ :=
      continuous_const.sub (cont_radius ℓ)
    exact continuous_const.sub ((continuous_const.mul
      ((cont_deficit ℓ ((continuous_apply ℓ).comp hV)).sub (continuous_const.mul hd))).add hd)
  rw [← integral_centred_stapledBlockKer_su2 hN hs (charPlaq_conj SU2Group su2FundRep) a hc hg V]
  constructor
  · exact integral_mono (hl.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      hi fun U ↦ mul_le_mul_of_nonneg_right (block_sandwich U ha (centredField U V)).1 (hn U)
  · exact integral_mono hi
      (hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun U ↦ mul_le_mul_of_nonneg_right (block_sandwich U ha (centredField U V)).2 (hn U)

/-- Unrestricted Wilson weight at any coupling on the fine torus. -/
theorem wilson_step (hN : ∀ μ, Nf μ = 2 * Nc μ) {a : ℝ} (ha : 1 ≤ a)
    (β : ℝ) (V : Link4D Nc → SU2Group) :
    let W := wilsonBoltzmann4D chi β (N := Nf)
    costIntegral a (upperCost a) W V ≤ stepStapledWeight SU2Group chi a W V ∧
    stepStapledWeight SU2Group chi a W V ≤ costIntegral a (lowerCost a) W V :=
  centred_step hN ha
    (continuous_wilsonBoltzmann4D SU2Group (continuous_charPlaq SU2Group su2FundRep) β)
    (fun U ↦ (wilsonBoltzmann4D_pos chi β U).le)
    (wilsonBoltzmann4D_gauge_invariant chi (charPlaq_conj SU2Group su2FundRep) β) V

end
end Aperanton.SU2CentredStapleCoercivity4D
