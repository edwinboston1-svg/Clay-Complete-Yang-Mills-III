/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.UniformWeightedContractionWithGrowingVisitCountsUnderTheTiltedSU2WilsonLaw4D
import Aperanton.FirstAndSecondCharacterResponseOfConditionalWilsonTransports4D
import Aperanton.ClosedClustersOfLocalWeightsWithConditionalMeanOne4D
import Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D
import Aperanton.SU2StapledNormalizer4D
import Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D
import Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D
import Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D
import Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D
import Aperanton.AnyFieldInABallIsForgottenByAChainOfStepsThatRepairFirst4D

/-!
# The square noise of a normalized SU(2) row

The field in the exponential is any quaternion, including zero. The scalar product
is multiplied by two (the full trace). A row at sharpness a pays at most 2√2 for
the exponential of a/2 times its square noise. The other rows may have different
means. Conditioning here is before drawing a row. There is no uniform conditional
law assertion for a row already pinned by a disclosure.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024


namespace Aperanton.HealingNoise4D

open MeasureTheory Set Filter Topology
open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SU2HaarBesselEnclosure4D Aperanton.SU2StapledNormalizer4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D
  (quat norm_quat)
open Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D (exists_quat_eq)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D
  (quatHom)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
  (integrable_cont integral_pos_cont)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D
  (noise noise_nonneg charPlaq_mul_inv)
open Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D
  (continuous_noise continuous_quat)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D
  (FramedAverage spread)
open Aperanton.AnyFieldInABallIsForgottenByAChainOfStepsThatRepairFirst4D (NoiseWhereClean)

noncomputable section

/-- The logarithmic cost of lowering sharpness. The derivative of the auxiliary
function has the sign of the integral of one minus the half character. -/
theorem character_cost {x : ℝ} (hx : 0 ≤ x) : x * (1 - su2CharRatio1 x) ≤ 3 / 2 := by
  let D := fun t : ℝ ↦ Real.exp t *
    (t * su2WeylI1 t - (t - 3 / 2) * su2WeylI0 t)
  have hd (t : ℝ) : HasDerivAt D
      (Real.exp t * (su2WeylI0 t - su2WeylI1 t) / 2) t := by
    have h1 := (hasDerivAt_id' t).mul (hasDerivAt_su2WeylI1 t)
    have h0 := ((hasDerivAt_id' t).sub_const (3 / 2)).mul (hasDerivAt_su2WeylI0 t)
    refine ((Real.hasDerivAt_exp t).mul (h1.sub h0)).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.sub_apply]
    linear_combination Real.exp t * (su2Weyl_three_I1_eq_beta_sin4 t).2
  have hm : StrictMonoOn D (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun t _ ↦ (hd t).continuousAt.continuousWithinAt
    · intro t _
      rw [(hd t).deriv]
      exact div_pos (mul_pos (Real.exp_pos _) (su2WeylI0_pos_and_ratio_lt_one _).2.1)
        zero_lt_two
  have h0 : 0 ≤ D 0 := by
    dsimp [D]
    rw [Real.exp_zero]
    linarith [(su2WeylI0_pos_and_ratio_lt_one 0).1]
  have h := h0.trans (hm.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx)
  have hx0 := (su2WeylI0_pos_and_ratio_lt_one x).1
  have h1 : 0 ≤ x * su2WeylI1 x - (x - 3 / 2) * su2WeylI0 x :=
    nonneg_of_mul_nonneg_right h (Real.exp_pos x)
  unfold su2CharRatio1
  field_simp
  linarith only [h1]

/-- For every sharpness, including the weak and degenerate regimes. -/
theorem peak_half {x : ℝ} (hx : 0 ≤ x) :
    peak x - peak (x / 2) ≤ 3 / 2 * Real.log 2 := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, zero_div, sub_self]
    exact mul_nonneg (by norm_num) (Real.log_pos one_lt_two).le
  let f := fun t : ℝ ↦ peak t - 3 / 2 * Real.log t
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt f
      (2 - 2 * su2CharRatio1 (2 * t) - 3 / 2 * t⁻¹) t :=
    (peak_deriv t).sub ((Real.hasDerivAt_log ht.ne').const_mul (3 / 2))
  have ha : AntitoneOn f (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · exact fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 0 < t := interior_subset ht
      rw [(hd t ht').deriv, sub_nonpos, ← div_eq_mul_inv, le_div_iff₀ ht']
      linarith only [character_cost (by positivity : 0 ≤ 2 * t)]
  have he := ha (show x / 2 ∈ Ioi (0 : ℝ) from half_pos h) (mem_Ioi.mpr h) (half_le_self hx)
  dsimp only [f] at he
  rw [Real.log_div h.ne' two_ne_zero] at he
  linarith

local notation "μ₂" => probHaar SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep

/-- This normalizer has the height of the unnormalized weight divided out. -/
def Z (a : ℝ) (m : ℍ) := ∫ v, Real.exp (-(2 * a * noise m (quat v))) ∂μ₂

theorem Z_pos (a : ℝ) (m : ℍ) : 0 < Z a m :=
  integral_exp_pos (integrable_cont
    (Real.continuous_exp.comp (continuous_const.mul (continuous_noise m)).neg))

theorem log_Z (a : ℝ) (m : ℍ) : Real.log (Z a m) = -peak (a * ‖m‖) := by
  obtain ⟨g, hg⟩ : ∃ g : SU2Group, m = ‖m‖ • quat g := by
    by_cases hm : m = 0
    · exact ⟨1, by rw [hm, norm_zero, zero_smul]⟩
    have hn : ‖‖m‖⁻¹ • m‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hm)]
    obtain ⟨g, hq⟩ := exists_quat_eq hn
    exact ⟨g, by rw [hq, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hm), one_smul]⟩
  let f := fun v : SU2Group ↦ Real.exp (a * ‖m‖ * χ v)
  have h (v : SU2Group) :
      Real.exp (-(2 * a * noise m (quat v))) =
        Real.exp (-(2 * (a * ‖m‖))) * f (v * g⁻¹) := by
    have hi : inner ℝ m (quat v) = ‖m‖ * inner ℝ (quat v) (quat g) := by
      calc
        _ = inner ℝ (‖m‖ • quat g) (quat v) := by rw [← hg]
        _ = _ := by rw [real_inner_smul_left, real_inner_comm]
    dsimp only [f, noise]
    rw [charPlaq_mul_inv, hi, ← Real.exp_add]
    congr 1
    ring
  have hp : 0 < ∫ v, f v ∂μ₂ := integral_pos_cont
    (Real.continuous_exp.comp (continuous_const.mul (continuous_charPlaq SU2Group su2FundRep)))
    (fun _ ↦ Real.exp_pos _)
  unfold Z peak
  simp_rw [h]
  rw [integral_const_mul, integral_mul_right_eq_self f, Real.log_mul (Real.exp_pos _).ne' hp.ne',
    Real.log_exp]
  unfold f
  ring

/-- The normalizer ratio at half sharpness, with zero allowed. -/
theorem half_mass {a : ℝ} (ha : 0 ≤ a) (m : ℍ) : Z (a / 2) m / Z a m ≤ 2 * Real.sqrt 2 := by
  have hh := peak_half (mul_nonneg ha (norm_nonneg m))
  apply (Real.log_le_log_iff (div_pos (Z_pos _ _) (Z_pos _ _)) (by positivity)).mp
  rw [Real.log_div (Z_pos _ _).ne' (Z_pos _ _).ne', log_Z, log_Z,
    Real.log_mul two_ne_zero (by positivity), Real.log_sqrt (by norm_num),
    show a / 2 * ‖m‖ = a * ‖m‖ / 2 by ring]
  linarith

/-- The exact normalized Haar density. No smallness or nonzero assumption on m. -/
def row (a : ℝ) (m : ℍ) (v : SU2Group) : ℝ :=
  Real.exp (-(2 * a * noise m (quat v))) / Z a m

theorem row_pos (a : ℝ) (m : ℍ) (v : SU2Group) : 0 < row a m v :=
  div_pos (Real.exp_pos _) (Z_pos _ _)

theorem row_mass (a : ℝ) (m : ℍ) : ∫ v, row a m v ∂μ₂ = 1 := by
  unfold row
  rw [integral_div]
  exact div_self (Z_pos a m).ne'

theorem row_formula (a : ℝ) (m : ℍ) (v : SU2Group) :
    row a m v = Real.exp (2 * a * inner ℝ m (quat v)) /
      ∫ u, Real.exp (2 * a * inner ℝ m (quat u)) ∂μ₂ := by
  have he (u : SU2Group) : Real.exp (2 * a * inner ℝ m (quat u)) =
      Real.exp (2 * a * ‖m‖) * Real.exp (-(2 * a * noise m (quat u))) := by
    rw [← Real.exp_add]
    unfold noise
    congr 1
    ring
  simp_rw [he]
  rw [integral_const_mul, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rfl

open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (linkLaw)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D
  (stepMean linePull_eq)

/-- The actual conditional row with fine links and frames fixed, before this draw. -/
theorem linkLaw_eq {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] (L : ℕ)
    (w : Link4D Nc → Site4D Nf → ℝ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (a : ℝ) (ℓ : Link4D Nc) (v : SU2Group) :
    linkLaw χ a L w U r ℓ v = row a (stepMean L w U r ℓ) v := by
  have he (u : SU2Group) :
      a * (2 * ‖stepMean L w U r ℓ‖ - 2 * noise (stepMean L w U r ℓ) (quat u)) =
        2 * a * inner ℝ (stepMean L w U r ℓ) (quat u) := by unfold noise; ring
  unfold linkLaw
  simp_rw [linePull_eq, he]
  exact (row_formula _ _ _).symm

/-- Square noise charged at a row. -/
def charge (m : ℍ) (v : SU2Group) : ℝ := 2 * noise m (quat v)

theorem charge_nonneg (m : ℍ) (v : SU2Group) : 0 ≤ charge m v :=
  mul_nonneg zero_le_two (noise_nonneg (norm_quat v))

theorem continuous_charge (m : ℍ) : Continuous (charge m) :=
  continuous_const.mul (continuous_noise m)

theorem continuous_row (a : ℝ) (m : ℍ) : Continuous (row a m) :=
  (Real.continuous_exp.comp (continuous_const.mul (continuous_noise m)).neg).div_const _

/-- Exponential moment, retaining the exact quotient of row normalizers. -/
theorem row_moment (a : ℝ) (m : ℍ) :
    ∫ v, Real.exp (a / 2 * charge m v) * row a m v ∂μ₂ = Z (a / 2) m / Z a m := by
  have h (v : SU2Group) : Real.exp (a / 2 * charge m v) * row a m v =
      Real.exp (-(2 * (a / 2) * noise m (quat v))) / Z a m := by
    unfold row charge
    rw [← mul_div_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [h]
  rw [integral_div]
  rfl

section Block

variable {ι : Type} [Fintype ι]

/-- Integrate the product over the actual free rows. The means can be arbitrarily
correlated before conditioning on the finer field. -/
theorem block_moment {a : ℝ} (ha : 0 ≤ a) (m : ι → ℍ) :
    (∫ v : ι → SU2Group, Real.exp (a / 2 * ∑ i, charge (m i) (v i)) *
      ∏ i, row a (m i) (v i) ∂(Measure.pi fun _ : ι ↦ μ₂)) ≤
        (2 * Real.sqrt 2) ^ Fintype.card ι := by
  have hi := integral_fintype_prod_eq_prod (μ := fun _ : ι ↦ μ₂)
    (fun (i : ι) (v : SU2Group) ↦ Real.exp (a / 2 * charge (m i) v) * row a (m i) v)
  simp only [Finset.prod_mul_distrib, row_moment, ← Real.exp_sum, ← Finset.mul_sum] at hi
  rw [hi]
  calc
    _ ≤ ∏ _i : ι, (2 * Real.sqrt 2) :=
      Finset.prod_le_prod₀ (fun i _ ↦ (div_pos (Z_pos _ _) (Z_pos _ _)).le)
        fun i _ ↦ half_mass ha (m i)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ]

/-- Uniform in the means, at every finite number of rows and every positive
threshold. The same statement applies to a selected subtype held before the draw. -/
theorem block_tail {a : ℝ} (ha : 0 ≤ a) (m : ι → ℍ) (ε : ℝ) :
    (∫ v : ι → SU2Group, {u : ι → SU2Group | ε ≤ ∑ i, charge (m i) (u i)}.indicator
      (fun u ↦ ∏ i, row a (m i) (u i)) v ∂(Measure.pi fun _ : ι ↦ μ₂)) ≤
        Real.exp (-(a / 2 * ε)) * (2 * Real.sqrt 2) ^ Fintype.card ι := by
  let S (v : ι → SU2Group) := ∑ i, charge (m i) (v i)
  let W (v : ι → SU2Group) := ∏ i, row a (m i) (v i)
  have hS : Continuous S := continuous_finsetSum _ fun i _ ↦
    (continuous_charge _).comp (continuous_apply i)
  have hW : Continuous W := continuous_finsetProd _ fun i _ ↦
    (continuous_row _ _).comp (continuous_apply i)
  have hW0 (v : ι → SU2Group) : 0 ≤ W v := Finset.prod_nonneg fun i _ ↦ (row_pos _ _ _).le
  have hk : Continuous (fun v ↦ Real.exp (a / 2 * S v) * W v) :=
    (Real.continuous_exp.comp (continuous_const.mul hS)).mul hW
  apply le_trans _ (mul_le_mul_of_nonneg_left (block_moment ha m) (Real.exp_pos _).le)
  rw [← integral_const_mul]
  refine integral_mono ((integrable_cont hW).indicator
    (measurableSet_le measurable_const hS.measurable))
    (integrable_cont (continuous_const.mul hk)) fun v ↦ ?_
  change {u | ε ≤ S u}.indicator W v ≤ Real.exp _ * (Real.exp (a / 2 * S v) * W v)
  rw [← mul_assoc, ← Real.exp_add]
  by_cases hv : ε ≤ S v
  · rw [Set.indicator_of_mem (show v ∈ {u | ε ≤ S u} from hv)]
    exact le_mul_of_one_le_left (hW0 _) (Real.one_le_exp_iff.mpr
      (by linarith [mul_le_mul_of_nonneg_left hv (div_nonneg ha (by norm_num : (0 : ℝ) ≤ 2))]))
  · rw [Set.indicator_of_notMem (show v ∉ {u | ε ≤ S u} from hv)]
    exact mul_nonneg (Real.exp_pos _).le (hW0 _)

end Block

section Spread

variable {Nc Nf : Fin 4 → ℕ} (A : FramedAverage SU2Group Nc Nf)
  (U : Link4D Nf → SU2Group) (e : Link4D Nc)

/-- The row of a framed average is the law with the weighted path characters in the
exponential. This includes means of repaired fine fields at fixed marks. -/
theorem framed_row (a : ℝ) (v : SU2Group) :
    row a (A.mean quatHom U e) v =
      Real.exp (a * ∑ t, A.wt t * χ (A.path t U e * v⁻¹)) /
        ∫ u, Real.exp (a * ∑ t, A.wt t * χ (A.path t U e * u⁻¹)) ∂μ₂ := by
  have he (u : SU2Group) : 2 * a * inner ℝ (A.mean quatHom U e) (quat u) =
      a * ∑ t, A.wt t * χ (A.path t U e * u⁻¹) := by
    unfold FramedAverage.mean
    rw [sum_inner, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [real_inner_smul_left, charPlaq_mul_inv]
    change 2 * a * (A.wt t * inner ℝ (quat (A.path t U e)) (quat u)) = _
    ring
  rw [row_formula]
  simp_rw [he]

/-- The radial identity includes the orientations, weights and repetitions in the given
framed average. Each path is unitary and the weights add to one. -/
theorem radial_identity :
    ∑ t, A.wt t * ‖quatHom (A.path t U e) - A.mean quatHom U e‖ ^ 2 =
      1 - ‖A.mean quatHom U e‖ ^ 2 := by
  let m := A.mean quatHom U e
  have h (t : A.Term) :
      A.wt t * ‖quatHom (A.path t U e) - m‖ ^ 2 =
        A.wt t * (1 + ‖m‖ ^ 2) - 2 * inner ℝ (A.wt t • quatHom (A.path t U e)) m := by
    have hn : ‖quatHom (A.path t U e)‖ = 1 := norm_quat _
    rw [norm_sub_sq_real, hn, real_inner_smul_left]
    ring
  change ∑ t, A.wt t * ‖quatHom (A.path t U e) - m‖ ^ 2 = 1 - ‖m‖ ^ 2
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, A.wt_sum, ← Finset.mul_sum, ← sum_inner]
  change 1 * (1 + ‖m‖ ^ 2) - 2 * inner ℝ m m = _
  rw [real_inner_self_eq_norm_sq]
  ring

theorem radial_cost (hA : A.Near quatHom) :
    0 ≤ 1 - ‖A.mean quatHom U e‖ ∧
      1 - ‖A.mean quatHom U e‖ ≤ spread quatHom U e ^ 2 := by
  have hu : ‖A.mean quatHom U e‖ ≤ 1 := by
    unfold FramedAverage.mean
    apply (norm_sum_le _ _).trans
    apply le_trans _ A.wt_sum.le
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (A.wt_nonneg t),
      show ‖quatHom (A.path t U e)‖ = 1 from norm_quat _, mul_one]
  refine ⟨sub_nonneg.mpr hu, ?_⟩
  calc
    _ ≤ 1 - ‖A.mean quatHom U e‖ ^ 2 := by
      nlinarith [norm_nonneg (A.mean quatHom U e)]
    _ = _ := (radial_identity A U e).symm
    _ ≤ ∑ t, A.wt t * spread quatHom U e ^ 2 := by
      refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left ?_ (A.wt_nonneg t)
      exact pow_le_pow_left₀ (norm_nonneg _) (FramedAverage.norm_path_sub_mean_le hA U e t) 2
    _ = _ := by rw [← Finset.sum_mul, A.wt_sum, one_mul]

/-- No division by the norm of the mean and no lower bound on the sharpness. -/
theorem draw_distance (hA : A.Near quatHom) (v : SU2Group) :
    ‖quatHom v - A.mean quatHom U e‖ ≤
      Real.sqrt (charge (A.mean quatHom U e) v) + spread quatHom U e ^ 2 := by
  let m := A.mean quatHom U e
  have hd : ‖quatHom v - m‖ ^ 2 = (1 - ‖m‖) ^ 2 + charge m v := by
    rw [norm_sub_rev, norm_sub_sq_real, show ‖quatHom v‖ = 1 from norm_quat v]
    change ‖m‖ ^ 2 - 2 * inner ℝ m (quat v) + 1 ^ 2 = _
    unfold charge noise
    ring
  obtain ⟨h0, h1⟩ := radial_cost A U e hA
  apply le_trans _ (add_le_add_right h1 (Real.sqrt (charge m v)))
  apply le_of_sq_le_sq _ (add_nonneg (Real.sqrt_nonneg _) h0)
  rw [hd, add_sq, Real.sq_sqrt (charge_nonneg m v)]
  linarith only [mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg (charge m v))) h0]

end Spread

open Aperanton.CovariantSoftBlockStep4D (dblSite4D)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D (siteInfDist)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (cell)

section History

variable {N : ℕ → Fin 4 → ℕ} [∀ k μ, NeZero (N k μ)]
  (Av : (j : ℕ) → FramedAverage SU2Group (N j) (N (j + 1)))
  (W X : (j : ℕ) → Link4D (N j) → SU2Group)
  (c : (j : ℕ) → Site4D (N j)) (A β w₀ m : ℕ) (r : ℝ)
  (Q : (j : ℕ) → Site4D (N j) → Prop)

/-- Selection before the draw, provided Q is known on the finer history. -/
def wanted (j : ℕ) (e : Link4D (N j)) : Prop :=
  siteInfDist e.1 (c j) + β ≤ A * 2 ^ j + 1 ∧ Q j e.1 ∧
    ∀ z : Site4D (N (j + 1)), siteInfDist z (dblSite4D (Nf := N (j + 1)) e.1) ≤ w₀ →
      ∀ κ κ', cell quatHom (X (j + 1)) z κ κ' ≤ r

open scoped Classical in
def cost (j : ℕ) (e : Link4D (N j)) : ℝ :=
  if wanted X c A β w₀ r Q j e then
    Real.sqrt (charge ((Av j).mean quatHom (X (j + 1)) e) (W j e)) else 0

omit [∀ k μ, NeZero (N k μ)] in
theorem noise_for_healing (hAv : ∀ j, (Av j).Near quatHom) :
    NoiseWhereClean Av quatHom W X (cost Av W X c A β w₀ r Q) c A β w₀ m r Q := by
  intro j _ e h1 h2 h3
  have hw : wanted X c A β w₀ r Q j e := ⟨h1, h2, h3⟩
  rw [cost, ite_eq_left hw]
  exact draw_distance _ _ _ (hAv j) _

open scoped Classical in
theorem cost_sq (j : ℕ) :
    ∑ e, cost Av W X c A β w₀ r Q j e ^ 2 =
      ∑ e : Subtype (wanted X c A β w₀ r Q j),
        charge ((Av j).mean quatHom (X (j + 1)) e) (W j e) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (wanted X c A β w₀ r Q j)]
  have h0 : ∑ e : {e // ¬ wanted X c A β w₀ r Q j e},
      cost Av W X c A β w₀ r Q j e ^ 2 = 0 :=
    Finset.sum_eq_zero fun e _ ↦ by rw [cost, ite_eq_right e.2, zero_pow (by decide : 2 ≠ 0)]
  rw [h0, add_zero]
  exact Finset.sum_congr rfl fun e _ ↦ by
    rw [cost, ite_eq_left e.2, Real.sq_sqrt (charge_nonneg _ _)]

end History

/-! ## Stopping after any draw

The remaining threshold is s. A path earns a/2 times the sum of the charges, less
log(2√2) per sampled row. The next block, its means, the mark law and stopping may
depend on all previous outcomes. The constructors specify probabilities by actual
finite sums and integrals, with no assumption on the size of a future probability.
-/

section Stops

def bill (k : ℕ) : ℝ := (k : ℝ) * Real.log (2 * Real.sqrt 2)

def earn {ι : Type} [Fintype ι] (a : ℝ) (m : ι → ℍ) (v : ι → SU2Group) : ℝ :=
  a / 2 * (∑ i, charge (m i) (v i)) - bill (Fintype.card ι)

/-- Finite sequential experiments at remaining threshold s with success probability p.
At a stopping leaf the event is that the accumulated earnings reached the threshold.
The random choices between blocks can depend on the preceding draws. -/
inductive Run : ℝ → ℝ → Prop where
  | stop (s : ℝ) : Run s (if s ≤ 0 then 1 else 0)
  | mark {ι : Type} [Fintype ι] {s : ℝ} (w p : ι → ℝ)
      (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (next : ∀ i, Run s (p i)) :
      Run s (∑ i, w i * p i)
  | draw {ι : Type} [Fintype ι] {s a : ℝ} (ha : 0 ≤ a) (m : ι → ℍ)
      (p : (ι → SU2Group) → ℝ)
      (hi : Integrable (fun v ↦ p v * ∏ i, row a (m i) (v i))
        (Measure.pi fun _ : ι ↦ μ₂))
      (next : ∀ v, Run (s - earn a m v) (p v)) :
      Run s (∫ v, p v * ∏ i, row a (m i) (v i) ∂(Measure.pi fun _ : ι ↦ μ₂))

theorem continue_draw {ι : Type} [Fintype ι] {s a : ℝ} (ha : 0 ≤ a) (m : ι → ℍ)
    (p : (ι → SU2Group) → ℝ)
    (hi : Integrable (fun v ↦ p v * ∏ i, row a (m i) (v i))
      (Measure.pi fun _ : ι ↦ μ₂))
    (hp : ∀ v, p v ≤ Real.exp (-(s - earn a m v))) :
    (∫ v, p v * ∏ i, row a (m i) (v i) ∂(Measure.pi fun _ : ι ↦ μ₂)) ≤
      Real.exp (-s) := by
  let C := Real.exp (-s - bill (Fintype.card ι))
  have hC : 0 ≤ C := (Real.exp_pos _).le
  have hc : C * (2 * Real.sqrt 2) ^ Fintype.card ι = Real.exp (-s) := by
    dsimp only [C, bill]
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by positivity)]
    exact div_mul_cancel₀ _ (by positivity)
  apply le_trans _ ((mul_le_mul_of_nonneg_left (block_moment ha m) hC).trans_eq hc)
  rw [← integral_const_mul]
  have hS : Continuous (fun v : ι → SU2Group ↦ ∑ i, charge (m i) (v i)) :=
    continuous_finsetSum _ fun i _ ↦ (continuous_charge _).comp (continuous_apply i)
  have hW : Continuous (fun v : ι → SU2Group ↦ ∏ i, row a (m i) (v i)) :=
    continuous_finsetProd _ fun i _ ↦ (continuous_row _ _).comp (continuous_apply i)
  refine integral_mono hi (integrable_cont (continuous_const.mul
    ((Real.continuous_exp.comp (continuous_const.mul hS)).mul hW))) fun v ↦ ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun i _ ↦ (row_pos _ _ _).le)
  apply (hp v).trans
  unfold C earn
  rw [← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

/-- One exponential price for the whole adaptive record, without counting stopping times. -/
theorem stopped {s p : ℝ} (h : Run s p) : p ≤ Real.exp (-s) := by
  induction h with
  | stop t =>
    split
    · exact Real.one_le_exp_iff.mpr (by linarith)
    · exact (Real.exp_pos _).le
  | mark w p hw hs _ ih =>
    calc
      _ ≤ ∑ i, w i * Real.exp _ :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (ih i) (hw i)
      _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
  | draw ha m p hi _ ih => exact continue_draw ha m p hi ih

/-- The physical cost for N rows with common sharpness a and total charge at least ε. -/
theorem stopped_cost {p a ε : ℝ} {N : ℕ} (h : Run (a / 2 * ε - bill N) p) :
    p ≤ Real.exp (-(a / 2 * ε)) * (2 * Real.sqrt 2) ^ N := by
  apply (stopped h).trans
  rw [show -(a / 2 * ε - bill N) = -(a / 2 * ε) + bill N by ring, Real.exp_add, bill,
    Real.exp_nat_mul, Real.exp_log (by positivity)]

open Aperanton.KernelThatRepairsSmallClustersFirstHasTheLawsOfABlockStep4D
  (markWeight markWeight_nonneg sum_markWeight)

/-- The marking stage can read the whole fine field. The subsequent draws and
their stopping rules may use the entire set of marks. -/
theorem marked {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {κ : Type} [Fintype κ] [DecidableEq κ]
    (χ₀ : κ → ℝ → ℝ) (f : SU2Group → ℝ) (U : Link4D N → SU2Group)
    (h0 : ∀ k x, 0 ≤ χ₀ k x) (h1 : ∀ k x, χ₀ k x ≤ 1)
    {s : ℝ} (p : Finset (κ × Plaquette4D N) → ℝ) (hp : ∀ t, Run s (p t)) :
    Run s (∑ t, markWeight χ₀ f t U * p t) :=
  Run.mark _ p (fun t ↦ markWeight_nonneg h0 h1 f t U) (sum_markWeight χ₀ f U) hp

end Stops

open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (cornerAverage cornerAverage_near)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D (fineBlock4D)
open Aperanton.ConesThatMeetNoRepairAndTheDecayOfSquaresAroundASmallRegion4D (cellEnergyAt)
open Aperanton.AnyFieldInABallIsForgottenByAChainOfStepsThatRepairFirst4D
  (healed NoiseNeeded HealingNumbers RepairRule offBall)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  (UnitaryHom)
open Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D
  (quat_inv_star)

theorem quaternion_unitary : UnitaryHom quatHom where
  cont := continuous_quat
  inv := quat_inv_star
  contr g x := by
    change ‖quat g * x‖ ≤ ‖x‖
    rw [norm_mul, norm_quat, one_mul]

open scoped Classical in
/-- A failure of healing at the actual corner average forces excess square noise
on precisely the needed rows. No auxiliary noise function occurs in this test. -/
theorem forced_charge {N : ℕ → Fin 4 → ℕ} [∀ k μ, NeZero (N k μ)]
    (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) {c : (j : ℕ) → Site4D (N j)}
    (hc : ∀ j, fineBlock4D (hN j) (c (j + 1)) = c j)
    {W X : (j : ℕ) → Link4D (N j) → SU2Group}
    {s q w₀ A β n₀ n₁ k₁ m : ℕ} {r r' rc ε : ℝ} (hs : 2 * w₀ + 18 ≤ s)
    (hq : 2 * (s + w₀ + 10) ≤ q) (hβ : s + w₀ + 10 ≤ β)
    (hA : β + (s + w₀ + 10) + q ≤ 2 * A) (hn₁ : s + w₀ + 10 ≤ 2 ^ n₁)
    (hk₁ : k₁ ≠ 0) (hm : n₀ + n₁ + k₁ ≤ m)
    (hnum : HealingNumbers ‖(1 : ℍ)‖ s w₀ k₁ r r' rc ε)
    (hR : ∀ j, j ≠ 0 → j ≤ m → RepairRule quatHom s q r r' rc (W j) (X j))
    (hE : ∑ z ∈ offBall c A β (2 ^ n₀) m, cellEnergyAt quatHom (W m) z ≤ ε)
    {P : Site4D (N 0)} (hP : siteInfDist P (c 0) + β ≤ A) {μ ν : Fin 4}
    (hbad : r / 2 < cell quatHom (W 0) P μ ν) :
    ε < ∑ j ∈ Finset.range m,
      ∑ e : Subtype (wanted X c A β w₀ r
        (NoiseNeeded quatHom X c A β n₀ m (s + w₀ + 9) (n₁ + k₁) rc) j),
        charge ((cornerAverage SU2Group (N j) (N (j + 1))).mean quatHom (X (j + 1)) e)
          (W j e) := by
  let Av (j : ℕ) := cornerAverage SU2Group (N j) (N (j + 1))
  let Q := NoiseNeeded quatHom X c A β n₀ m (s + w₀ + 9) (n₁ + k₁) rc
  have hav : ∀ j, (Av j).Near quatHom := fun j ↦ cornerAverage_near (hN j) quaternion_unitary
  apply lt_of_not_ge
  intro h
  have ht : ∑ j ∈ Finset.range m, ∑ e, cost Av W X c A β w₀ r Q j e ^ 2 ≤ ε := by
    simp_rw [cost_sq]
    exact h
  have hn := noise_for_healing Av W X c A β w₀ m r Q hav
  let : StarModule ℝ ℍ := ⟨fun r q ↦ by rw [Quaternion.star_smul,star_trivial r]⟩
  exact (not_lt_of_ge (healed hN quaternion_unitary hc hav hs hq hβ hA hn₁ hk₁ hm
    hnum hR hn ht hE hP μ ν)) hbad

end

end Aperanton.HealingNoise4D

/-!
# The probability of a failed healing from a fixed fine field

The kernel first draws the marks at the given field, applies the actual list of
repairs, then draws all links from the product of the normalized full-trace
rows of the 384-path average. We integrate the whole chain. At a new draw
only links needed by the deterministic estimate incur an exponential cost.
The result concerns the forward law, before any pinning on the output.
-/

set_option autoImplicit false

namespace Aperanton.MarkedHealing4D

open MeasureTheory Set Filter Topology
open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HealingNoise4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D
  (quat norm_quat)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D
  (quatHom)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
  (integrable_cont)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D
  (FramedAverage cell squareHol squareHol_one offOne cornerAverage)
open Aperanton.AnyFieldInABallIsForgottenByAChainOfStepsThatRepairFirst4D
  (HealingNumbers RepairRule NoiseNeeded offBall repairRule_of_draw exists_healingNumbers)
open Aperanton.KernelThatRepairsSmallClustersFirstHasTheLawsOfABlockStep4D
  (markWeight continuous_markWeight markWeight_nonneg sum_markWeight
    repairList continuous_repairList)
open Aperanton.RepairsAtIsolatedPlacesLeaveARegionCleanOrUntouched4D
  (Thresholds cubesOf)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D (fineBlock4D)
open Aperanton.ConesThatMeetNoRepairAndTheDecayOfSquaresAroundASmallRegion4D (cellEnergyAt)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
  (siteInfDist siteInfDist_symm)
open Aperanton.SecondVariationAtACoarseLinkOfTheDeficitsOfThePlaquettesFarFromTheLink4D
  (card_ball_siteInfDist_le)
open Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D
  (continuous_stapledPathHolonomy)

noncomputable section

local notation "μ₂" => probHaar SU2Group

section Draw
variable {ι : Type} [Fintype ι]

def weight (a : ℝ) (u : ι → ℍ) (v : ι → SU2Group) : ℝ :=
  ∏ i, row a (u i) (v i)

theorem weight_pos (a : ℝ) (u : ι → ℍ) (v : ι → SU2Group) :
    0 < weight a u v := Finset.prod_pos fun _ _ ↦ row_pos _ _ _

theorem weight_cont (a : ℝ) (u : ι → ℍ) : Continuous (weight a u) :=
  continuous_finsetProd _ fun i _ ↦ (continuous_row _ _).comp (continuous_apply i)

theorem weight_mass (a : ℝ) (u : ι → ℍ) :
    ∫ v, weight a u v ∂(Measure.pi fun _ : ι ↦ μ₂) = 1 := by
  have h := integral_fintype_prod_eq_prod (μ := fun _ : ι ↦ μ₂) (fun i ↦ row a (u i))
  simpa only [weight, row_mass, Finset.prod_const_one] using h

structure Test {Ω : Type} [MeasurableSpace Ω] (p : Ω → ℝ) : Prop where
  meas : Measurable p
  nn : ∀ v, 0 ≤ p v
  one : ∀ v, p v ≤ 1

theorem weighted {p : (ι → SU2Group) → ℝ} (hp : Test p) (a : ℝ) (u : ι → ℍ) :
    Integrable (fun v ↦ p v * weight a u v) (Measure.pi fun _ : ι ↦ μ₂) := by
  apply (integrable_cont (weight_cont a u)).mono'
    (hp.meas.mul (weight_cont a u).measurable).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun v ↦ by
    rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (hp.nn v) (weight_pos _ _ _).le)]
    exact mul_le_of_le_one_left (weight_pos _ _ _).le (hp.one v)

def spent (S : Finset ι) (u : ι → ℍ) (v : ι → SU2Group) : ℝ :=
  ∑ i ∈ S, charge (u i) (v i)

/-- Only the selected rows are charged. All other rows integrate to one, even
if their means are zero. -/
theorem selected {a : ℝ} (ha : 0 ≤ a) (S : Finset ι) (u : ι → ℍ) :
    (∫ v, Real.exp (a / 2 * spent S u v) * weight a u v ∂(Measure.pi fun _ : ι ↦ μ₂))
      ≤ (2 * Real.sqrt 2) ^ S.card := by
  classical
  let z (i : ι) (v : SU2Group) := if i ∈ S then charge (u i) v else 0
  let g (i : ι) (v : SU2Group) := Real.exp (a / 2 * z i v) * row a (u i) v
  have h (i : ι) : (∫ v, g i v ∂μ₂) =
      if i ∈ S then Z (a / 2) (u i) / Z a (u i) else 1 := by
    by_cases hi : i ∈ S
    · simpa only [g, z, ite_eq_left hi] using row_moment a (u i)
    · simp only [g, z, ite_eq_right hi, mul_zero, Real.exp_zero, one_mul, row_mass]
  have e (v : ι → SU2Group) : ∏ i, g i (v i) =
      Real.exp (a / 2 * spent S u v) * weight a u v := by
    simp only [g, weight, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum,
      z, Finset.sum_ite_mem_eq, spent]
  simp_rw [← e]
  rw [integral_fintype_prod_eq_prod (μ := fun _ : ι ↦ μ₂) g]
  simp_rw [h]
  rw [Finset.prod_ite_mem_eq]
  calc
    _ ≤ ∏ _i ∈ S, (2 * Real.sqrt 2) :=
      Finset.prod_le_prod₀ (fun i _ ↦ (div_pos (Z_pos _ _) (Z_pos _ _)).le)
        fun i _ ↦ half_mass ha (u i)
    _ = _ := by rw [Finset.prod_const]

theorem next_draw {a b t : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (S : Finset ι) (u : ι → ℍ) {p : (ι → SU2Group) → ℝ} (hp : Test p)
    (h : ∀ v, p v ≤ Real.exp (t + b / 2 * spent S u v)) :
    (∫ v, p v * weight a u v ∂(Measure.pi fun _ : ι ↦ μ₂)) ≤
      Real.exp (t + bill S.card) := by
  have hc : Continuous (spent S u) :=
    continuous_finsetSum _ fun i _ ↦ (continuous_charge _).comp (continuous_apply i)
  have he : Real.exp t * (2 * Real.sqrt 2) ^ S.card = Real.exp (t + bill S.card) := by
    rw [Real.exp_add, bill, Real.exp_nat_mul, Real.exp_log (by positivity)]
  apply le_trans _ ((mul_le_mul_of_nonneg_left (selected (hb.trans hba) S u)
    (Real.exp_pos t).le).trans_eq he)
  rw [← integral_const_mul]
  refine integral_mono (weighted hp _ _) (integrable_cont (continuous_const.mul
    ((Real.continuous_exp.comp (continuous_const.mul hc)).mul (weight_cont a u)))) fun v ↦ ?_
  rw [← mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (weight_pos _ _ _).le
  exact (h v).trans (Real.exp_le_exp.mpr (add_le_add_right
    (mul_le_mul_of_nonneg_right (by linarith : b / 2 ≤ a / 2)
      (Finset.sum_nonneg fun _ _ ↦ charge_nonneg _ _)) t))

/-- On 72 links whose reference values are antipodal to the unit means,
the proposed bound with twice the noise and a budget of 48 can only
hold on an exponentially small part of the normalized draw at high
sharpness. Unselected links and their means are unrestricted. -/
theorem opposite_reference (S : Finset ι) (hs : S.card = 72)
    (u v : ι → ℍ) (hu : ∀ i ∈ S, ‖u i‖ = 1) (hv : ∀ i ∈ S, v i = -u i)
    {a : ℝ} (ha : 0 ≤ a) {p : (ι → SU2Group) → ℝ} (hp : Test p)
    (ht : ∀ q, p q ≠ 0 → ∑ i ∈ S, ‖quat (q i) - v i‖ ^ 2 ≤ 2 * spent S u q + 48) :
    (∫ q, p q * weight a u q ∂(Measure.pi fun _ : ι ↦ μ₂)) ≤
      Real.exp (-40 * a + bill 72) := by
  rw [← hs]
  refine next_draw ha le_rfl S u hp (fun q ↦ ?_)
  by_cases hz : p q = 0
  · rw [hz]
    exact (Real.exp_pos _).le
  refine (hp.one q).trans (Real.one_le_exp_iff.mpr ?_)
  have he : ∑ i ∈ S, ‖quat (q i) - v i‖ ^ 2 = 288 - spent S u q := by
    have eq : ∀ i ∈ S, ‖quat (q i) - v i‖ ^ 2 = 4 - charge (u i) (q i) := by
      intro i hi
      rw [hv i hi, sub_neg_eq_add, add_comm, norm_add_sq_real, norm_quat]
      unfold charge ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D.noise
      rw [hu i hi]
      ring
    rw [Finset.sum_congr rfl eq, Finset.sum_sub_distrib, Finset.sum_const, hs, nsmul_eq_mul]
    unfold spent
    norm_num
  have hh := ht q hz
  rw [he] at hh
  linarith only [mul_le_mul_of_nonneg_left (show 80 ≤ spent S u q by linarith only [hh]) ha]

end Draw

section Step

abbrev Field (B : Fin 4 → ℕ) := Link4D B → SU2Group
abbrev Marks (B : Fin 4 → ℕ) := Finset (Bool × Plaquette4D B)

variable {B C : Fin 4 → ℕ} [∀ μ, NeZero (B μ)] [∀ μ, NeZero (C μ)]

/-- The probability of a specified set of joint marks, before repairing. -/
def odds (χ : Bool → ℝ → ℝ) (t : Marks B) (w : Field B) :=
  markWeight χ (offOne quatHom) t w

def repair (s q : ℕ) (t : Marks B) (w : Field B) : Field B :=
  repairList (cubesOf s q t) w

def means (C : Fin 4 → ℕ) (w : Field B) : Link4D C → ℍ :=
  (cornerAverage SU2Group C B).mean quatHom w

omit [∀ μ, NeZero (B μ)] [∀ μ, NeZero (C μ)] in
theorem means_cont (i : Link4D C) : Continuous (fun w : Field B ↦ means C w i) := by
  unfold means FramedAverage.mean
  exact continuous_finsetSum _ fun t _ ↦
    (continuous_const (y := (cornerAverage SU2Group C B).wt t)).smul
    (quaternion_unitary.cont.comp (continuous_stapledPathHolonomy SU2Group i t.1 t.2))

def pass (χ : Bool → ℝ → ℝ) (s q : ℕ) (a : ℝ) (p : Field C → ℝ) (w : Field B) : ℝ :=
  ∑ t : Marks B, odds χ t w * ∫ v : Field C, p v *
    weight a (means C (repair s q t w)) v ∂(Measure.pi fun _ : Link4D C ↦ μ₂)

/-- Regularity and normalization for the mark rule. -/
structure MarkLaw (χ : Bool → ℝ → ℝ) : Prop where
  cont : ∀ i, Continuous (χ i)
  nn : ∀ i x, 0 ≤ χ i x
  one : ∀ i x, χ i x ≤ 1

variable {χ : Bool → ℝ → ℝ}

theorem odds_nonneg (hχ : MarkLaw χ) (t : Marks B) (w : Field B) :
    0 ≤ odds χ t w := markWeight_nonneg hχ.nn hχ.one _ _ _

theorem odds_sum (χ : Bool → ℝ → ℝ) (w : Field B) :
    ∑ t : Marks B, odds χ t w = 1 := sum_markWeight χ _ w

theorem transition_cont (s q : ℕ) (t : Marks B) (a : ℝ) :
    Continuous (fun x : Field B × Field C ↦
    weight a (means C (repair s q t x.1)) x.2) := by
  unfold weight
  apply continuous_finsetProd
  intro i _
  have hu := ((means_cont (B := B) i).comp
    (continuous_repairList (G := SU2Group) (cubesOf s q t))).comp
      (continuous_fst (Y := Field C))
  have hv := quaternion_unitary.cont.comp ((continuous_apply i).comp
    (continuous_snd (X := Field B) (Y := Field C)))
  have hZ : Continuous (fun x : Field B × Field C ↦
      Z a (means C (repair s q t x.1) i)) := by
    have ep : ∀ z : ℍ, Z a z =
        Real.exp (-SU2StapledNormalizer4D.peak (a * ‖z‖)) :=
      fun z ↦ by rw [← log_Z, Real.exp_log (Z_pos _ _)]
    have cp : Continuous SU2StapledNormalizer4D.peak :=
      continuous_iff_continuousAt.mpr fun x ↦
        (SU2StapledNormalizer4D.peak_deriv x).continuousAt
    simp_rw [ep]
    exact Real.continuous_exp.comp ((cp.comp (continuous_const.mul hu.norm)).neg)
  exact (Real.continuous_exp.comp (continuous_const.mul
    (hu.norm.sub (hu.inner (𝕜 := ℝ) hv))).neg).div hZ (fun _ ↦ (Z_pos _ _).ne')

theorem pass_test (hχ : MarkLaw χ) (s q : ℕ) (a : ℝ) {p : Field C → ℝ} (hp : Test p) :
    Test (pass χ s q a p : Field B → ℝ) := by
  constructor
  · unfold pass
    apply Finset.measurable_sum
    intro t _
    apply Measurable.mul (continuous_markWeight hχ.cont
      ((quaternion_unitary.cont.sub continuous_const).norm) t).measurable
    have hc := transition_cont (C := C) s q t a
    exact (((hp.meas.comp measurable_snd).mul hc.measurable).stronglyMeasurable.integral_prod_right'
      (ν := Measure.pi fun _ : Link4D C ↦ μ₂)).measurable
  · intro w
    exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (odds_nonneg hχ t w)
      (integral_nonneg fun v ↦ mul_nonneg (hp.nn v) (weight_pos _ _ _).le)
  · intro w
    apply le_trans _ (odds_sum χ w).le
    refine Finset.sum_le_sum fun t _ ↦ mul_le_of_le_one_right (odds_nonneg hχ t w) ?_
    apply le_trans _ (weight_mass a (means C (repair s q t w))).le
    exact integral_mono (weighted hp _ _) (integrable_cont (weight_cont _ _))
      fun v ↦ mul_le_of_le_one_left (weight_pos _ _ _).le (hp.one v)

theorem pass_one (χ : Bool → ℝ → ℝ) (s q : ℕ) (a : ℝ) (w : Field B) :
    pass χ s q a (fun _ : Field C ↦ 1) w = 1 := by
  simp only [pass, one_mul, weight_mass, mul_one, odds_sum]

end Step

section Ladder

variable {N : ℕ → Fin 4 → ℕ} [∀ j μ, NeZero (N j μ)]

/-- Iterate the marked normalized draw, starting at the finer end. -/
def down (χ : Bool → ℝ → ℝ) (s q : ℕ) (a : ℕ → ℝ) (p : Field (N 0) → ℝ) :
    (j : ℕ) → Field (N j) → ℝ
  | 0 => p
  | j + 1 => pass χ s q (a j) (down χ s q a p j)

theorem down_test {χ : Bool → ℝ → ℝ} (hχ : MarkLaw χ) (s q : ℕ)
    (a : ℕ → ℝ) {p : Field (N 0) → ℝ} (hp : Test p) (j : ℕ) :
    Test (down (N := N) χ s q a p j) := by
  induction j with
  | zero => exact hp
  | succ j ih => exact pass_test hχ s q _ ih

theorem down_one (χ : Bool → ℝ → ℝ) (s q : ℕ) (a : ℕ → ℝ)
    (j : ℕ) (w : Field (N j)) :
    down (N := N) χ s q a (fun _ ↦ 1) j w = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [down, funext ih, pass_one]

/-- S is a predetermined list of permitted link bases, at all levels. -/
def loss (S : (j : ℕ) → Finset (Link4D (N j)))
    (W X : (j : ℕ) → Field (N j)) (j : ℕ) :=
  spent (S j) (means (N j) (X (j + 1))) (W j)

def Supported (s q : ℕ) (χ : Bool → ℝ → ℝ)
    (W X : (j : ℕ) → Field (N j)) (j m : ℕ) : Prop :=
  ∀ i : ℕ, j ≤ i → i < m → ∃ t : Marks (N (i + 1)),
    odds χ t (W (i + 1)) ≠ 0 ∧ X (i + 1) = repair s q t (W (i + 1))

/-- The induction starts at a complete history and removes the coarsest
remaining draw. The bound on the leaf event is purely deterministic. -/
theorem chain_cost {χ : Bool → ℝ → ℝ} (hχ : MarkLaw χ) (s q : ℕ)
    {a : ℕ → ℝ} {m : ℕ} {b ε : ℝ} (hb : 0 ≤ b) (ha : ∀ j, j < m → b ≤ a j)
    (S : (j : ℕ) → Finset (Link4D (N j))) {p : Field (N 0) → ℝ} (hp : Test p)
    (w : Field (N m))
    (hleaf : ∀ W X : (i : ℕ) → Field (N i), W m = w →
      Supported s q χ W X 0 m → 0 < p (W 0) → ε ≤ ∑ i ∈ Finset.range m, loss S W X i) :
    down (N := N) χ s q a p m w ≤
      Real.exp ((∑ i ∈ Finset.range m, bill (S i).card) - b / 2 * ε) := by
  classical
  have aux (j : ℕ) (hj : j ≤ m) (W X : (i : ℕ) → Field (N i))
      (hw : W m = w) (h : Supported s q χ W X j m) :
      down (N := N) χ s q a p j (W j) ≤
      Real.exp ((∑ i ∈ Finset.range j, bill (S i).card) +
        b / 2 * ((∑ i ∈ Finset.Ico j m, loss S W X i) - ε)) := by
    induction j generalizing W X with
    | zero =>
      rw [down, Finset.range_zero, Finset.sum_empty, zero_add, ← Finset.range_eq_Ico]
      rcases le_or_gt (p (W 0)) 0 with hn | hn
      · exact hn.trans (Real.exp_pos _).le
      exact (hp.one _).trans (Real.one_le_exp_iff.mpr (mul_nonneg
        (div_nonneg hb zero_le_two) (sub_nonneg.mpr (hleaf W X hw h hn))))
    | succ j ih =>
      let t₀ := (∑ i ∈ Finset.range j, bill (S i).card) +
        b / 2 * ((∑ i ∈ Finset.Ico (j + 1) m, loss S W X i) - ε)
      rw [down, pass, Finset.sum_range_succ, add_right_comm _ (bill (S j).card)]
      change _ ≤ Real.exp (t₀ + bill (S j).card)
      let D := Real.exp (t₀ + bill (S j).card)
      apply le_trans _ (show ∑ t : Marks (N (j + 1)), odds χ t (W (j + 1)) * D ≤ D by
        rw [← Finset.sum_mul, odds_sum, one_mul])
      refine Finset.sum_le_sum fun t _ ↦ ?_
      by_cases ht : odds χ t (W (j + 1)) = 0
      · rw [ht, zero_mul, zero_mul]
      apply mul_le_mul_of_nonneg_left _ (odds_nonneg hχ _ _)
      apply next_draw (t := t₀) hb (ha j hj) (S j) _ (down_test (N := N) hχ s q a hp j)
      intro v
      let W' := Function.update W j v
      let X' := Function.update X (j + 1) (repair s q t (W (j + 1)))
      have ew (i : ℕ) (hi : j < i) : W' i = W i := Function.update_of_ne hi.ne' _ _
      have ex (i : ℕ) (hi : j < i) : X' (i + 1) = X (i + 1) :=
        Function.update_of_ne (by omega : i + 1 ≠ j + 1) _ _
      have hs : Supported s q χ W' X' j m := by
        intro i hi hi'
        rw [ew (i + 1) (by omega)]
        rcases hi.eq_or_lt with rfl | hi
        · exact ⟨t, ht, Function.update_self _ _ _⟩
        rw [ex i hi]
        exact h i hi hi'
      have he : ∑ i ∈ Finset.Ico (j + 1) m, loss S W' X' i =
          ∑ i ∈ Finset.Ico (j + 1) m, loss S W X i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hji : j < i := (Finset.mem_Ico.mp hi).1
        rw [loss, loss, ew i hji, ex i hji]
      have hh := ih (by omega) W' X' ((ew m hj).trans hw) hs
      rw [Finset.sum_eq_sum_Ico_succ_bot (show j < m from hj), he,
        show W' j = v from Function.update_self _ _ _] at hh
      refine hh.trans (le_of_eq (congrArg Real.exp ?_))
      unfold t₀
      rw [loss, show W' j = v from Function.update_self _ _ _,
        show X' (j + 1) = repair s q t (W (j + 1)) from Function.update_self _ _ _]
      ring
  let V : (j : ℕ) → Field (N j) := fun _ _ ↦ 1
  have htop := aux m le_rfl (Function.update V m w) V (Function.update_self _ _ _)
    (fun i h1 h2 ↦ False.elim ((not_lt_of_ge h1) h2))
  simpa only [Function.update_self, Finset.Ico_self, Finset.sum_empty, zero_sub, zero_add, mul_neg,
    sub_eq_add_neg] using htop

end Ladder

section Application

variable {N : ℕ → Fin 4 → ℕ} [∀ j μ, NeZero (N j μ)]

def cone (c : (j : ℕ) → Site4D (N j)) (A : ℕ) (j : ℕ) : Finset (Link4D (N j)) :=
  (Finset.univ.filter fun y ↦ siteInfDist (c j) y ≤ A * 2 ^ j + 1 - 37) ×ˢ Finset.univ

/-- A bound in links independent of the periodic sides. -/
def size (A m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, (2 * (A * 2 ^ j + 1 - 37) + 1) ^ 4 * 4

theorem cone_size (c : (j : ℕ) → Site4D (N j)) (A m : ℕ) :
    ∑ j ∈ Finset.range m, bill (cone c A j).card ≤ bill (size A m) := by
  have h : ∑ j ∈ Finset.range m, (cone c A j).card ≤ size A m := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [cone, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (card_ball_siteInfDist_le _ _)
  unfold bill
  rw [← Finset.sum_mul, ← Nat.cast_sum]
  apply mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h)
  exact Real.log_nonneg (by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])

open scoped Classical in
theorem pays_wanted (c : (j : ℕ) → Site4D (N j)) (A : ℕ) (r : ℝ)
    (Q : (j : ℕ) → Site4D (N j) → Prop)
    (W X : (i : ℕ) → Field (N i)) (j : ℕ) :
    ∑ e : Subtype (wanted X c A 37 3 r Q j),
      charge (means (N j) (X (j + 1)) e) (W j e) ≤ loss (cone c A) W X j := by
  let H := wanted X c A 37 3 r Q j
  let D (e : Link4D (N j)) := charge (means (N j) (X (j + 1)) e) (W j e)
  have hx : ∑ e ∈ Finset.univ.filter H, D e = ∑ e : Subtype H, D e :=
    Finset.sum_subtype _ (fun x ↦ by simp only [Finset.mem_filter, Finset.mem_univ,
      true_and, H]) D
  apply le_trans hx.symm.le
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ charge_nonneg _ _)
  intro e he
  have hd := ((Finset.mem_filter.mp he).2 : H e).1
  rw [cone, Finset.mem_product, Finset.mem_filter, siteInfDist_symm]
  exact ⟨⟨Finset.mem_univ _, by omega⟩, Finset.mem_univ _⟩

def rough {B : Fin 4 → ℕ} (z : Site4D B) (μ ν : Fin 4) (r : ℝ) (w : Field B) : ℝ :=
  if r / 2 < cell quatHom w z μ ν then 1 else 0

theorem rough_test {B : Fin 4 → ℕ} [∀ i, NeZero (B i)] (z : Site4D B) (μ ν : Fin 4) (r : ℝ) :
    Test (rough z μ ν r) := by
  have hc : Continuous (fun w : Field B ↦ cell quatHom w z μ ν) := by
    simp only [cell, offOne, squareHol_one]
    apply Continuous.norm
    apply Continuous.sub _ continuous_const
    apply quaternion_unitary.cont.comp
    fun_prop
  refine ⟨Measurable.ite (measurableSet_lt measurable_const hc.measurable)
    measurable_const measurable_const, fun v ↦ ?_, fun v ↦ ?_⟩ <;> unfold rough <;>
      split <;> norm_num

/-- Uniform over all starting fields with the prescribed energy OUTSIDE the
ball. No requirement on energy inside it. No conditions on any noise, on
the realized marks, or on the occurrence of a clean intermediate level. -/
theorem probability_of_failed_healing
    (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) {c : (j : ℕ) → Site4D (N j)}
    (hc : ∀ j, fineBlock4D (hN j) (c (j + 1)) = c j)
    {A n₀ k m : ℕ} {r r' ε b : ℝ} (hA : 74 ≤ A) (hk : k ≠ 0) (hm : n₀ + 6 + k ≤ m)
    (hnum : HealingNumbers ‖(1 : ℍ)‖ 24 3 k r r' (42501 * r') ε)
    (hsize : ∀ j, j ≠ 0 → j ≤ m → ∀ i, 51 < N j i)
    {χ : Bool → ℝ → ℝ} (hχ : MarkLaw χ) (ht : Thresholds χ r r')
    {a : ℕ → ℝ} (hb : 0 ≤ b) (ha : ∀ j, j < m → b ≤ a j)
    {w : Field (N m)} (hE : ∑ z ∈ offBall c A 37 (2 ^ n₀) m, cellEnergyAt quatHom w z ≤ ε)
    {P : Site4D (N 0)} (hP : siteInfDist P (c 0) + 37 ≤ A) (μ ν : Fin 4) :
    down (N := N) χ 24 74 a (rough P μ ν r) m w ≤
      (2 * Real.sqrt 2) ^ size A m * Real.exp (-(b / 2 * ε)) := by
  have he : (2 * Real.sqrt 2) ^ size A m * Real.exp (-(b / 2 * ε)) =
      Real.exp (bill (size A m) - b / 2 * ε) := by
    rw [sub_eq_add_neg, Real.exp_add, bill, Real.exp_nat_mul, Real.exp_log (by positivity)]
  rw [he]
  apply le_trans _ (Real.exp_le_exp.mpr (sub_le_sub (cone_size c A m) (le_refl (b / 2 * ε))))
  apply chain_cost hχ 24 74 hb ha (cone c A) (rough_test P μ ν r) w
  intro W X hw hsup hp
  have hR : ∀ j, j ≠ 0 → j ≤ m → RepairRule quatHom 24 74 r r' (42501 * r') (W j) (X j) := by
    rintro (_ | j) hj hjm
    · exact False.elim (hj rfl)
    obtain ⟨t, ht', hx⟩ := hsup j (Nat.zero_le _) hjm
    rw [hx]
    have h := repairRule_of_draw (s := 24) (q := 74) quaternion_unitary
      (hsize (j + 1) hj hjm) (by decide) hnum.low hnum.low_le ht ht'
    rw [show (1 + 17 * ((2 * (24 + 1) : ℕ) : ℝ) ^ 2) = 42501 by norm_num] at h
    exact h
  have hbad : r / 2 < cell quatHom (W 0) P μ ν := by
    by_contra h
    rw [rough, ite_eq_right h] at hp
    exact (lt_irrefl _) hp
  have hE' : ∑ z ∈ offBall c A 37 (2 ^ n₀) m, cellEnergyAt quatHom (W m) z ≤ ε :=
    by rw [hw]; exact hE
  have h := forced_charge (s := 24) (q := 74) (w₀ := 3) (β := 37) (n₁ := 6)
    hN hc (by decide) (by decide) (by decide) (by omega) (by decide)
    hk hm hnum hR hE' hP hbad
  exact h.le.trans (Finset.sum_le_sum fun j _ ↦ pays_wanted c A r
    (NoiseNeeded quatHom X c A 37 n₀ m 36 (6 + k) (42501 * r')) W X j)

end Application

/-- One admissible continuous joint mark rule. -/
def rule (r r' : ℝ) (i : Bool) (x : ℝ) : ℝ :=
  let t := if i then r else r'
  (min 1 (max 0 ((2 * x - t) / t))) ^ 2

theorem rule_laws {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    MarkLaw (rule r r') ∧ Thresholds (rule r r') r r' := by
  have top {t x : ℝ} (ht : 0 < t) (hx : t ≤ x) :
      (min 1 (max 0 ((2*x-t)/t))) ^ 2 = 1 := by
    have h : 1 ≤ (2*x-t)/t := (le_div_iff₀ ht).mpr (by linarith)
    rw [min_eq_left (h.trans (le_max_right _ _)), one_pow]
  have bot {t x : ℝ} (ht : 0 < t) (hx : x ≤ t/2) :
      (min 1 (max 0 ((2*x-t)/t))) ^ 2 = 0 := by
    have h : (2*x-t)/t ≤ 0 := (div_le_iff₀ ht).mpr (by linarith)
    rw [max_eq_left h, min_eq_right zero_le_one, zero_pow (by decide : 2 ≠ 0)]
  refine ⟨⟨?_, fun i x ↦ sq_nonneg _, ?_⟩,
    ⟨fun x h ↦ top hr h, fun x h ↦ bot hr h, fun x h ↦ top hr' h, fun x h ↦ bot hr' h⟩⟩
  · intro i
    exact (continuous_const.min (continuous_const.max
      (((continuous_const.mul continuous_id).sub continuous_const).div_const _))).pow 2
  · intro i x
    exact pow_le_one₀ (le_min zero_le_one (le_max_left _ _)) (min_le_left _ _)

/-- Parameters in their physical order. Fix r, then choose the lower
threshold, energy budget and healing delay. For any hole and A, one explicit
sharpness threshold pays the entire count, uniformly in the volume. -/
theorem uniform_healing :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∃ (r' ε : ℝ) (k : ℕ), 0 < r' ∧ 0 < ε ∧ k ≠ 0 ∧
        ∀ {A n₀ m : ℕ}, 74 ≤ A → n₀ + 6 + k ≤ m →
        ∀ {b : ℝ}, 0 ≤ b → 4 * bill (size A m) / ε ≤ b →
        ∀ {a : ℕ → ℝ}, (∀ j, j < m → b ≤ a j) →
        ∀ {B : ℕ → Fin 4 → ℕ} [∀ j μ, NeZero (B j μ)]
          (hB : ∀ j μ, B (j + 1) μ = 2 * B j μ) {c : (j : ℕ) → Site4D (B j)},
        (∀ j, fineBlock4D (hB j) (c (j + 1)) = c j) →
        (∀ j, j ≠ 0 → j ≤ m → ∀ i, 51 < B j i) →
        ∀ w : Field (B m),
        (∑ z ∈ offBall c A 37 (2 ^ n₀) m, cellEnergyAt quatHom w z ≤ ε) →
        ∀ P : Site4D (B 0), siteInfDist P (c 0) + 37 ≤ A → ∀ μ ν : Fin 4,
          down (N := B) (rule r r') 24 74 a (rough P μ ν r) m w ≤ Real.exp (-(b * ε / 4)) := by
  obtain ⟨r₀, h0, h⟩ := exists_healingNumbers (norm_nonneg (1 : ℍ))
    (by norm_num : (1 : ℝ) ≤ 42501) 24 3
  refine ⟨r₀, h0, ?_⟩
  intro r hr hr₀
  obtain ⟨r', ε, k, hr', hε, hk, hnum⟩ := h r hr hr₀
  obtain ⟨hχ, ht⟩ := rule_laws hr hr'
  refine ⟨r', ε, k, hr', hε, hk, ?_⟩
  intro A n₀ m hA hm b hb hbill a ha B inst hB c hc hs w hw P hp μ ν
  apply (probability_of_failed_healing hB hc hA hk hm hnum hs hχ ht hb ha hw hp μ ν).trans
  have hpay := (div_le_iff₀ hε).mp hbill
  have he : (2 * Real.sqrt 2) ^ size A m = Real.exp (bill (size A m)) := by
    rw [bill, Real.exp_nat_mul, Real.exp_log (by positivity)]
  rw [he, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [hpay])

open Aperanton.SU2StapledNormalizer4D Aperanton.SU2HaarBesselEnclosure4D
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D (noise)

/-- Free-row transform, vector parameter h. The reference v is fixed
before the row is drawn. The partition function here includes the peak. -/
def partition (h : ℍ) := ∫ q, Real.exp (inner ℝ h (quat q)) ∂μ₂

theorem shifted (a t : ℝ) (u v : ℍ) :
    (∫ q, Real.exp (t * ‖quat q - v‖ ^ 2) * row a u q ∂μ₂) =
      Real.exp (t * (1 + ‖v‖ ^ 2)) *
        partition ((2 * a) • u - (2 * t) • v) / partition ((2 * a) • u) := by
  have hp : partition ((2 * a) • u) = ∫ q, Real.exp (2 * a * inner ℝ u (quat q)) ∂μ₂ := by
    simp only [partition, real_inner_smul_left]
  have h (q : SU2Group) :
      Real.exp (t * ‖quat q - v‖ ^ 2) * row a u q =
        Real.exp (t * (1 + ‖v‖ ^ 2)) *
          Real.exp (inner ℝ ((2 * a) • u - (2 * t) • v) (quat q)) /
          partition ((2 * a) • u) := by
    rw [row_formula, hp, ← mul_div_assoc, ← Real.exp_add, ← Real.exp_add]
    rw [norm_sub_sq_real, norm_quat, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_comm (quat q) v]
    congr 2
    ring
  simp_rw [h]
  rw [integral_div, integral_const_mul]
  rfl

/-- Exact square distance to the path mean. No tilt by a random reference. -/
theorem radial_transform (a t : ℝ) (u : ℍ) :
    (∫ q, Real.exp (t * ‖quat q - u‖ ^ 2) * row a u q ∂μ₂) =
      Real.exp (t * (1 - ‖u‖) ^ 2) * Z (a - t) u / Z a u := by
  have h (q : SU2Group) :
      Real.exp (t * ‖quat q - u‖ ^ 2) * row a u q =
      Real.exp (t * (1 - ‖u‖) ^ 2) * Real.exp (-(2 * (a - t) * noise u (quat q))) / Z a u := by
    rw [row, ← mul_div_assoc, ← Real.exp_add, ← Real.exp_add]
    rw [norm_sub_rev, norm_sub_sq_real, norm_quat]
    unfold noise
    congr 2
    ring
  simp_rw [h]
  rw [integral_div, integral_const_mul]
  rfl

theorem radial_log {a t : ℝ} (ht : 0 ≤ t) (hta : t < a) (u : ℍ) :
    Real.log (∫ q, Real.exp (t * ‖quat q - u‖ ^ 2) * row a u q ∂μ₂) ≤
      t * (1 - ‖u‖) ^ 2 + 3 / 2 * Real.log (a / (a - t)) := by
  have ha := ht.trans_lt hta
  have hst := sub_pos.mpr hta
  rw [radial_transform, Real.log_div (mul_pos (Real.exp_pos _) (Z_pos _ _)).ne' (Z_pos _ _).ne',
    Real.log_mul (Real.exp_pos _).ne' (Z_pos _ _).ne', Real.log_exp, log_Z, log_Z]
  by_cases hu : u = 0
  · rw [hu, norm_zero, mul_zero, mul_zero]
    have hh := Real.log_nonneg ((le_div_iff₀ hst).mpr (by linarith : 1 * (a - t) ≤ a))
    linarith
  have hn := norm_pos_iff.mpr hu
  let f := fun t : ℝ ↦ peak t - 3 / 2 * Real.log t
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt f
      (2 - 2 * su2CharRatio1 (2 * t) - 3 / 2 * t⁻¹) t :=
    (peak_deriv t).sub ((Real.hasDerivAt_log ht.ne').const_mul (3 / 2))
  have hanti : AntitoneOn f (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · exact fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 0 < t := interior_subset ht
      rw [(hd t ht').deriv, sub_nonpos, ← div_eq_mul_inv, le_div_iff₀ ht']
      linarith only [character_cost (by positivity : 0 ≤ 2 * t)]
  have he := hanti (mem_Ioi.mpr (mul_pos hst hn)) (mem_Ioi.mpr (mul_pos ha hn))
    (mul_le_mul_of_nonneg_right (sub_le_self a ht) hn.le)
  dsimp only [f] at he
  rw [Real.log_mul hst.ne' hn.ne', Real.log_mul ha.ne' hn.ne'] at he
  rw [Real.log_div ha.ne' hst.ne']
  linarith

/-- For t up to a/2, a bound uniform even at complete cancellation of the paths. -/
theorem radial_budget {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hta : t ≤ a / 2)
    {u : ℍ} (hu : ‖u‖ ≤ 1) :
    Real.log (∫ q, Real.exp (t * ‖quat q - u‖ ^ 2) * row a u q ∂μ₂) ≤
      t * (3 / a + (1 - ‖u‖ ^ 2) ^ 2) := by
  have hs : 0 < a - t := by linarith
  have hd : 1 - ‖u‖ ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have hd' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hu) hd 2) ht
  have h : a / (a - t) - 1 ≤ 2 * t / a := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hta ht]
  have hl := (Real.log_le_sub_one_of_pos (div_pos ha hs)).trans h
  refine (radial_log ht (by linarith : t < a) u).trans ?_
  calc
    _ ≤ t * (1 - ‖u‖ ^ 2) ^ 2 + 3 / 2 * (2 * t / a) :=
      add_le_add hd' (mul_le_mul_of_nonneg_left hl (by norm_num))
    _ = _ := by ring

section References

variable {ι : Type} [Fintype ι]

/-- The two averages use the same paths. This bound uses the unit sums
of both sets of weights and includes K = 1. -/
theorem dominated_reference (p : ι → ℍ) (hp : ∀ i, ‖p i‖ = 1)
    (α δ : ι → ℝ) (hα : ∀ i, 0 ≤ α i) (hδ : ∀ i, 0 ≤ δ i)
    (ha : ∑ i, α i = 1) (hd : ∑ i, δ i = 1)
    {K : ℝ} (hk : 1 ≤ K) (hdom : ∀ i, δ i ≤ K * α i) :
    let u := ∑ i, α i • p i
    let v := ∑ i, δ i • p i
    ‖u‖ ≤ 1 ∧ ‖v - u‖ ^ 2 ≤ (K - 1) * (1 - ‖u‖ ^ 2) := by
  intro u v
  have hsum (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) :
      ‖∑ i, b i • p i‖ ≤ ∑ i, b i := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (hb i), hp, mul_one]
  have hv : ‖v‖ ≤ 1 := (hsum δ hδ).trans hd.le
  have h : ‖K • u - v‖ ≤ K - 1 := by
    have h1 := hsum (fun i ↦ K * α i - δ i) (fun i ↦ sub_nonneg.mpr (hdom i))
    simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
      ← Finset.mul_sum, ha, hd, mul_one] at h1
    exact h1
  have he : K * ‖v - u‖ ^ 2 = (K - 1) * ‖v‖ ^ 2 +
      ‖K • u - v‖ ^ 2 - K * (K - 1) * ‖u‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ K),
      real_inner_smul_left, real_inner_comm v u]
    ring
  refine ⟨(hsum α hα).trans ha.le, ?_⟩
  apply le_of_mul_le_mul_left _ (by linarith : 0 < K)
  rw [he]
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v) hv 2)
    (sub_nonneg.mpr hk)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  linarith only [h1,h2]

/-- The two costs are compared before integration. The parameter z can
be chosen independently of the path family. -/
theorem other_path {u v : ℍ} {K z : ℝ}
    (hu : ‖u‖ ≤ 1) (hv : ‖v - u‖ ^ 2 ≤ (K - 1) * (1 - ‖u‖ ^ 2))
    (hz : 0 < z) (hk : K - 1 ≤ z ^ 2) (q : SU2Group) :
    ‖quat q - v‖ ^ 2 ≤ (1 + z) * charge u q + (1 + z) ^ 2 * (1 - ‖u‖ ^ 2) := by
  let x := ‖quat q - u‖
  let y := ‖v - u‖
  have hxy : z * ‖quat q - v‖ ^ 2 ≤ z * (x + y) ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ hz.le
    have h := dist_triangle (quat q) u v
    simp only [dist_eq_norm] at h
    rw [norm_sub_rev u v] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h _
  have hx : x ^ 2 = (1 - ‖u‖) ^ 2 + charge u q := by
    unfold x charge noise
    rw [norm_sub_rev, norm_sub_sq_real, norm_quat]
    ring
  have hx' : x ^ 2 ≤ 1 - ‖u‖ ^ 2 + charge u q := by
    rw [hx]
    nlinarith [norm_nonneg u]
  have hy : y ^ 2 ≤ z ^ 2 * (1 - ‖u‖ ^ 2) :=
    hv.trans (mul_le_mul_of_nonneg_right hk (by nlinarith [norm_nonneg u]))
  apply le_of_mul_le_mul_left _ hz
  linarith only [hxy, sq_nonneg (z*x-y),
    mul_le_mul_of_nonneg_left hx' (by positivity : 0 ≤ z*(1+z)),
    mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 1+z)]


/-- A deterministic comparison with the exact noise at a fixed complement.
The coefficient on the noise may differ from the one on the reference cost. -/
theorem row_comparison {u v : ℍ} {a t s b : ℝ} (hs : 0 ≤ s) (ha : s < a)
    (h : ∀ q : SU2Group, t * ‖quat q - v‖ ^ 2 ≤ b + s * charge u q) :
    Real.log (∫ q, Real.exp (t * ‖quat q - v‖ ^ 2) * row a u q ∂μ₂) ≤
      b + 3 / 2 * Real.log (a / (a - s)) := by
  let C := b - s * (1 - ‖u‖) ^ 2
  let F (x : ℍ) (b : ℝ) (q : SU2Group) :=
    Real.exp (b * ‖quat q - x‖ ^ 2) * row a u q
  have cf (x : ℍ) (b : ℝ) : Continuous (F x b) :=
    (Real.continuous_exp.comp (continuous_const.mul
      ((quaternion_unitary.cont.sub continuous_const).norm.pow 2))).mul (continuous_row a u)
  have pf (x : ℍ) (b : ℝ) : 0 < ∫ q, F x b q ∂μ₂ :=
    Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D.integral_pos_cont
      (cf x b) (fun q ↦ mul_pos (Real.exp_pos _) (row_pos _ _ _))
  have cmp : (∫ q, F v t q ∂μ₂) ≤ Real.exp C * ∫ q, F u s q ∂μ₂ := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_cont (cf v t)) (integrable_cont
      (continuous_const.mul (cf u s))) fun q ↦ ?_
    unfold F
    rw [← mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ (row_pos _ _ _).le
    apply Real.exp_le_exp.mpr
    have he : ‖quat q - u‖ ^ 2 = (1 - ‖u‖) ^ 2 + charge u q := by
      unfold charge noise
      rw [norm_sub_rev, norm_sub_sq_real, norm_quat]
      ring
    rw [he]
    unfold C
    linarith only [h q]
  apply (Real.log_le_log (pf v t) cmp).trans
  rw [Real.log_mul (Real.exp_pos _).ne' (pf u s).ne', Real.log_exp]
  have hl : Real.log (∫ q, F u s q ∂μ₂) ≤ s * (1 - ‖u‖) ^ 2 +
      3 / 2 * Real.log (a / (a - s)) := radial_log hs ha u
  unfold C
  linarith only [hl]
/-- The explicit compensator on the actual normalized row for a different
reference. Only the mismatch at fixed complement is used. -/
theorem other_budget {u v : ℍ} {K z a t : ℝ}
    (hu : ‖u‖ ≤ 1) (hv : ‖v - u‖ ^ 2 ≤ (K - 1) * (1 - ‖u‖ ^ 2))
    (hz : 0 < z) (hk : K - 1 ≤ z ^ 2)
    (ht : 0 ≤ t) (ha : t * (1 + z) < a) :
    Real.log (∫ q, Real.exp (t * ‖quat q - v‖ ^ 2) * row a u q ∂μ₂) ≤
      t * (1 + z) ^ 2 * (1 - ‖u‖ ^ 2) +
      3 / 2 * Real.log (a / (a - t * (1 + z))) := by
  refine row_comparison (mul_nonneg ht (by positivity)) ha (fun q ↦ ?_)
  linarith only [mul_le_mul_of_nonneg_left (other_path hu hv hz hk q) ht]

end References

section Repairs

open Aperanton.AnyFieldInABallIsForgottenByAChainOfStepsThatRepairFirst4D
  (cellEnergyAt_congr cell_le_of_energy conjLength_offOne coneNum)
open Aperanton.ConesThatMeetNoRepairAndTheDecayOfSquaresAroundASmallRegion4D
  (cellEnergyAt_nonneg)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D
  (cell_nonneg offOne_inv nearCost norm_stapled_sub_le linkSum_nearCost_le
    linkSum wide plaqs)
open Aperanton.RepairsAtIsolatedPlacesLeaveARegionCleanOrUntouched4D
  (repairedField_le askPlaces_subset le_of_notMem_allPlaces)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D (siteInfDist_triangle)
open Aperanton.CovariantSoftBlockStep4D (dblSite4D)
open Aperanton.CovariantStapledBlockGauge4D (longTwoStep)

variable {B : Fin 4 → ℕ} [∀ μ, NeZero (B μ)] {k : ℕ}
  {r r' ε : ℝ} {χ : Bool → ℝ → ℝ} {w : Field B} {t : Marks B}

/-- Sites that can cause a change to a plaquette based at z. -/
def closeSites (z : Site4D B) :=
  Finset.univ.filter fun y : Site4D B ↦ siteInfDist z y ≤ 26

def buffer (S : Finset (Site4D B)) := S.biUnion closeSites

theorem local_sum (S : Finset (Site4D B)) (w : Field B) :
    ∑ z ∈ S, ∑ y ∈ closeSites z, cellEnergyAt quatHom w y ≤
      (53 : ℝ) ^ 4 * ∑ y ∈ buffer S, cellEnergyAt quatHom w y := by
  have h (z : Site4D B) (hz : z ∈ S) :
      closeSites z = (buffer S).filter (fun y ↦ z ∈ closeSites y) := by
    ext y
    rw [Finset.mem_filter]
    have he : y ∈ closeSites z ↔ z ∈ closeSites y := by
      simp only [closeSites, Finset.mem_filter, Finset.mem_univ, true_and, siteInfDist_symm z y]
    exact ⟨fun hy ↦ ⟨Finset.mem_biUnion.mpr ⟨z,hz,hy⟩, he.mp hy⟩, fun hh ↦ he.mpr hh.2⟩
  calc
    _ = ∑ z ∈ S, ∑ y ∈ buffer S, if z ∈ closeSites y then cellEnergyAt quatHom w y else 0 := by
      exact Finset.sum_congr rfl fun z hz ↦ by rw [h z hz, Finset.sum_filter]
    _ ≤ _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc : (S.filter fun z ↦ z ∈ closeSites y).card ≤ 53 ^ 4 :=
        (Finset.card_le_card (show S.filter (fun z ↦ z ∈ closeSites y) ⊆ closeSites y from
          fun _ hz ↦ (Finset.mem_filter.mp hz).2)).trans (card_ball_siteInfDist_le y 26)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (cellEnergyAt_nonneg _ _ _)

/-- The additive change bound for an ordered face. Reverse orientation is
handled by inversion. An equal pair of axes gives the identity. -/
theorem repaired_cell (hs : ∀ i, 51 < B i) (hr : 0 ≤ r') (ht : Thresholds χ r r')
    (hm : odds χ t w ≠ 0) (z : Site4D B) (i j : Fin 4) :
    cell quatHom (repair 24 74 t w) z i j ≤ cell quatHom w z i j + 42501 * r' := by
  have h (p : Plaquette4D B) :
      offOne quatHom (plaquetteHolonomy4D (repair 24 74 t w) p) ≤
        offOne quatHom (plaquetteHolonomy4D w p) + 42501 * r' := by
    have h' := repairedField_le (s := 24) (q := 74) hs (by decide) (askPlaces_subset t)
      (conjLength_offOne quaternion_unitary) hr (U := w)
      (fun _ hp ↦ le_of_notMem_allPlaces ht hm hp) p
    change offOne quatHom (plaquetteHolonomy4D (repair 24 74 t w) p) ≤ _ at h'
    norm_num at h'
    linarith
  have hj (W : Field B) : cell quatHom W z j i = cell quatHom W z i j := by
    unfold cell
    rw [← offOne_inv quaternion_unitary (squareHol W z j i 1), squareHol_one, squareHol_one]
    refine congrArg (offOne quatHom) ?_
    group
  have hg (W : Field B) (a b : Fin 4) (h₀ : a < b) :
      cell quatHom W z a b = offOne quatHom (plaquetteHolonomy4D W (z, ⟨(a,b),h₀⟩)) := by
    unfold cell
    rw [squareHol_one]
    rfl
  rcases lt_trichotomy i j with hij | hij | hij
  · rw [hg _ _ _ hij, hg w _ _ hij]
    exact h _
  · subst j
    have h0 (W : Field B) : cell quatHom W z i i = 0 := by
      unfold cell offOne
      rw [squareHol_one, mul_inv_cancel_right, mul_inv_cancel, map_one, sub_self, norm_zero]
    rw [h0, h0]
    positivity
  · rw [← hj, ← hj w, hg _ _ _ hij, hg w _ _ hij]
    exact h _

/-- At a changed site the bound on the perturbation is paid by the input
energy in the 26-neighbourhood. Only the clean inequality is used here. -/
theorem repair_site (hs : ∀ i, 51 < B i)
    (hn : HealingNumbers ‖(1 : ℍ)‖ 24 3 k r r' (42501 * r') ε)
    (he : 0 ≤ ε) (ht : Thresholds χ r r') (hm : odds χ t w ≠ 0) (z : Site4D B) :
    cellEnergyAt quatHom (repair 24 74 t w) z ≤
      (1 + 1 / 2 ^ 33) * cellEnergyAt quatHom w z +
      ((1 + 2 ^ 33) / (2 ^ 66 * 127 ^ 4)) *
        ∑ y ∈ closeSites z, cellEnergyAt quatHom w y := by
  let L := ∑ y ∈ closeSites z, cellEnergyAt quatHom w y
  have hp : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ cellEnergyAt_nonneg _ _ _
  by_cases h : L ≤ (r / 2) ^ 2
  · have hf := repairRule_of_draw (s := 24) (q := 74) quaternion_unitary hs
      (by decide) hn.low hn.low_le ht hm
    have eq : cellEnergyAt quatHom (repair 24 74 t w) z = cellEnergyAt quatHom w z := by
      refine cellEnergyAt_congr fun e he' ↦ hf.far e ?_
      intro y hy
      have hy' : y ∈ closeSites z := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [siteInfDist_symm]
        exact (siteInfDist_triangle y e.1 z).trans (by omega)
      exact cell_le_of_energy (half_pos hn.pos).le
        ((Finset.single_le_sum (f := cellEnergyAt quatHom w)
          (fun _ _ ↦ cellEnergyAt_nonneg _ _ _) hy').trans h)
    rw [eq]
    exact le_add_of_le_of_nonneg (le_mul_of_one_le_left (cellEnergyAt_nonneg _ _ _) (by norm_num))
      (mul_nonneg (by positivity) hp)
  have hsmall : 2 ^ 66 * (127 : ℝ) ^ 4 * (16 * (42501 * r') ^ 2) ≤ L := by
    have hc := hn.clean
    norm_num [coneNum] at hc
    linarith only [hc, he, not_le.mp h, sq_nonneg r']
  have h1 (i j : Fin 4) : cell quatHom (repair 24 74 t w) z i j ^ 2 ≤
      (1 + 1 / 2 ^ 33) * cell quatHom w z i j ^ 2 + (1 + 2 ^ 33) * (42501 * r') ^ 2 := by
    have h0 := pow_le_pow_left₀ (cell_nonneg _ _ _ _ _) (repaired_cell hs hn.low ht hm z i j) 2
    linarith only [h0, sq_nonneg (cell quatHom w z i j - 2 ^ 33 * (42501 * r'))]
  have h2 := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ h1 i j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h2
  change cellEnergyAt quatHom (repair 24 74 t w) z ≤
    (1 + 1 / 2 ^ 33) * cellEnergyAt quatHom w z +
    (1 + 2 ^ 33) * (4 * (4 * (42501 * r') ^ 2)) at h2
  apply h2.trans
  apply add_le_add le_rfl
  change _ ≤ _ * L
  linarith only [hsmall]

/-- At every mark in the support the repair costs less than a factor
(1 + 2^(-33))^2 on a set enlarged by 26 sites. Periodic boxes may
wrap around the buffer. The original field is counted just once there. -/
theorem repair_region (hs : ∀ i, 51 < B i)
    (hn : HealingNumbers ‖(1 : ℍ)‖ 24 3 k r r' (42501 * r') ε)
    (he : 0 ≤ ε) (ht : Thresholds χ r r') (hm : odds χ t w ≠ 0)
    (S : Finset (Site4D B)) :
    ∑ z ∈ S, cellEnergyAt quatHom (repair 24 74 t w) z ≤
      (1 + 1 / 2 ^ 33) ^ 2 * ∑ y ∈ buffer S, cellEnergyAt quatHom w y := by
  have h := Finset.sum_le_sum (s := S) fun z _ ↦ repair_site hs hn he ht hm z
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  have hin : S ⊆ buffer S := by
    intro z hz
    exact Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [UVCurvedFibreAndCoarseCumulant4D.siteInfDist_self]; decide⟩⟩
  have hu := Finset.sum_le_sum_of_subset_of_nonneg (f := cellEnergyAt quatHom w)
    hin (fun _ _ _ ↦ cellEnergyAt_nonneg _ _ _)
  have hv : 0 ≤ ∑ y ∈ buffer S, cellEnergyAt quatHom w y :=
    Finset.sum_nonneg fun _ _ ↦ cellEnergyAt_nonneg _ _ _
  linarith only [h, hu, local_sum S w, hv]

omit [∀ μ, NeZero (B μ)] in
/-- The variance plus the mismatch with an arbitrary reference is a
single weighted sum, including the zero mean. -/
theorem radial_with_reference {C : Fin 4 → ℕ} (w : Field B) (e : Link4D C)
    (v : ℍ) :
    let A := cornerAverage SU2Group C B
    1 - ‖means C w e‖ ^ 2 + ‖means C w e - v‖ ^ 2 =
      ∑ t, A.wt t * ‖quatHom (A.path t w e) - v‖ ^ 2 := by
  intro A
  have h (i : A.Term) :
      A.wt i * ‖quatHom (A.path i w e) - v‖ ^ 2 =
        A.wt i * (1 + ‖v‖ ^ 2) - 2 * inner ℝ (A.wt i • quatHom (A.path i w e)) v := by
    rw [norm_sub_sq_real, show ‖quatHom (A.path i w e)‖ = 1 from norm_quat _,
      real_inner_smul_left]
    ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, A.wt_sum, ← Finset.mul_sum, ← sum_inner]
  change _ = 1 * (1 + ‖v‖ ^ 2) - 2 * inner ℝ (means C w e) v
  rw [norm_sub_sq_real]
  ring

omit [∀ μ, NeZero (B μ)] in
theorem reference_estimate {C : Fin 4 → ℕ} (w : Field B) (e : Link4D C)
    (v : ℍ) (q : SU2Group) :
    ‖quat q - v‖ ^ 2 ≤ 2 * charge (means C w e) q +
      2 * (1 - ‖means C w e‖ ^ 2 + ‖means C w e - v‖ ^ 2) := by
  let u := means C w e
  have hu : ‖u‖ ≤ 1 := by
    let A := cornerAverage SU2Group C B
    change ‖∑ i, A.wt i • quatHom (A.path i w e)‖ ≤ 1
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans A.wt_sum.le)
    intro i _
    rw [norm_smul, Real.norm_of_nonneg (A.wt_nonneg i),
      show ‖quatHom (A.path i w e)‖ = 1 from norm_quat _, mul_one]
  have hx : ‖quat q - u‖ ^ 2 ≤ charge u q + (1 - ‖u‖ ^ 2) := by
    rw [norm_sub_rev, norm_sub_sq_real, norm_quat]
    unfold charge ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D.noise
    nlinarith [norm_nonneg u]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub (quat q) u v) 2
  change _ ≤ 2 * charge u q + 2 * (1 - ‖u‖ ^ 2 + ‖u - v‖ ^ 2)
  linarith only [hx, h, sq_nonneg (‖quat q - u‖ - ‖u - v‖)]

omit [∀ μ, NeZero (B μ)] in
/-- The full range of exponents for the actual corner kernel. Any fixed
reference, whether it occurs among the 384 terms or not. -/
theorem corner_transform {C : Fin 4 → ℕ} (w : Field B) (e : Link4D C)
    (v : ℍ) {a t : ℝ} (ht : 0 ≤ t) (ha : 2 * t < a) :
    let A := cornerAverage SU2Group C B
    Real.log (∫ q, Real.exp (t * ‖quat q - v‖ ^ 2) * row a (means C w e) q ∂μ₂) ≤
      2 * t * (∑ i, A.wt i * ‖quatHom (A.path i w e) - v‖ ^ 2) +
      3 / 2 * Real.log (a / (a - 2 * t)) := by
  intro A
  have h := radial_with_reference w e v
  dsimp only at h
  refine row_comparison (mul_nonneg zero_le_two ht) ha (fun q ↦ ?_)
  have he := reference_estimate w e v q
  rw [h] at he
  exact (mul_le_mul_of_nonneg_left he ht).trans_eq (by dsimp only [A]; ring)

variable {N : ℕ → Fin 4 → ℕ} [∀ j μ, NeZero (N j μ)]

/-- The straight row uses the *repaired* links at the doubled site. -/
def straight {C : Fin 4 → ℕ} (w : Field B) (e : Link4D C) :=
  quatHom (longTwoStep w (dblSite4D e.1) e.2)

section StraightMass

open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.HalfDifferenceOfTheMeansOfThePathsOfACoarseLinkAgainstItsLinearForm4D
  (stepSite1 stepSite2 stepSite3)
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
  (condStepSite_shift2)
open private condStepSite_four_eq_add_fineOffset shiftSite4D_shiftSite4D_dblSite4D
  from Aperanton.CovariantStapledBlockGauge4D
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D
  (sum_corner_fst)
variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]

/-- The pullback through any permutation of an offset supported on the
longitudinal axis is the straight two-link word, including at a seam. -/
theorem pure_word (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (U : Field Nf) (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4))
    (hp : ∀ i, η i = true → i = ℓ.2) :
    stapledPathHolonomy U ℓ η σ = longTwoStep U (dblSite4D ℓ.1) ℓ.2 := by
  have step (z : Site4D Nf) (i : Fin 4) {k : SU2Group}
      (hk : k = longTwoStep U (condStepSite z i (η i)) ℓ.2) :
      condStepHol U z i (η i) * k *
        (condStepHol U (shiftSite4D (shiftSite4D z ℓ.2) ℓ.2) i (η i))⁻¹ =
          longTwoStep U z ℓ.2 := by
    rw [hk]
    cases hi : η i with
    | false => simp [condStepHol, condStepSite]
    | true =>
      rw [hp i hi]
      simp only [condStepHol, condStepSite, Bool.cond_true, longTwoStep]
      group
  have k3 := step (stepSite3 (Nf := Nf) ℓ.1 η σ) (σ 3) rfl
  have k2 := step (stepSite2 (Nf := Nf) ℓ.1 η σ) (σ 2) k3
  have k1 := step (stepSite1 (Nf := Nf) ℓ.1 η σ) (σ 1) k2
  have k0 := step (dblSite4D (Nf := Nf) ℓ.1) (σ 0) k1
  have e0 := (shiftSite4D_shiftSite4D_dblSite4D hNf ℓ.1 ℓ.2).symm
  have e4 : condStepSite (stepSite3 (Nf := Nf) ℓ.1 η σ) (σ 3) (η (σ 3)) = blockSite4D ℓ.1 η :=
    condStepSite_four_eq_add_fineOffset (dblSite4D (Nf := Nf) ℓ.1) η σ
  have key : stapledPathHolonomy U ℓ η σ =
      condStepHol U (dblSite4D (Nf := Nf) ℓ.1) (σ 0) (η (σ 0)) *
        (condStepHol U (stepSite1 (Nf := Nf) ℓ.1 η σ) (σ 1) (η (σ 1)) *
          (condStepHol U (stepSite2 (Nf := Nf) ℓ.1 η σ) (σ 2) (η (σ 2)) *
            (condStepHol U (stepSite3 (Nf := Nf) ℓ.1 η σ) (σ 3) (η (σ 3)) *
              longTwoStep U (condStepSite (stepSite3 (Nf := Nf) ℓ.1 η σ) (σ 3) (η (σ 3))) ℓ.2 *
              (condStepHol U (shiftSite4D (shiftSite4D (stepSite3 (Nf := Nf) ℓ.1 η σ) ℓ.2) ℓ.2)
                (σ 3) (η (σ 3)))⁻¹) *
            (condStepHol U (shiftSite4D (shiftSite4D (stepSite2 (Nf := Nf) ℓ.1 η σ) ℓ.2) ℓ.2)
              (σ 2) (η (σ 2)))⁻¹) *
          (condStepHol U (shiftSite4D (shiftSite4D (stepSite1 (Nf := Nf) ℓ.1 η σ) ℓ.2) ℓ.2)
            (σ 1) (η (σ 1)))⁻¹) *
        (condStepHol U (shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) ℓ.2)
          (σ 0) (η (σ 0)))⁻¹ := by
    rw [e4]
    unfold stapledPathHolonomy
    rw [e0]
    unfold fwdTransPath
    simp only [condStepSite_shift2]
    unfold stepSite3 stepSite2 stepSite1
    simp only [mul_inv_rev, mul_assoc]
  exact key.trans k0

def axial (μ : Fin 4) : Finset (Fin 4 → Bool) :=
  {fun _ ↦ false, fun i ↦ decide (i = μ)}

theorem axial_card (μ : Fin 4) : (axial μ).card = 2 := by
  have hd : (fun _ : Fin 4 ↦ false) ≠ (fun i ↦ decide (i = μ)) := by
    intro h
    simpa using congrFun h μ
  simp [axial, hd]

/-- The two literal offsets place mass 1/8 on the straight word.
Any accidental coincidences with other paths can only increase it. -/
theorem straight_atom (hN : ∀ μ, Nf μ = 2 * Nc μ)
    (w : Field Nf) (e : Link4D Nc) (z : ℍ) :
    1 / 8 * ‖straight w e - z‖ ^ 2 ≤
      1 - ‖means Nc w e‖ ^ 2 + ‖means Nc w e - z‖ ^ 2 := by
  classical
  let F : (Fin 4 → Bool) → ℝ := fun η ↦
    if η ∈ axial e.2 then ‖straight w e - z‖ ^ 2 else 0
  have ht : ∑ η, F η = 2 * ‖straight w e - z‖ ^ 2 := by
    unfold F
    rw [← Finset.sum_filter, show Finset.univ.filter (· ∈ axial e.2) = axial e.2 by ext; simp,
      Finset.sum_const, axial_card, nsmul_eq_mul]
    norm_num
  rw [radial_with_reference]
  calc
    _ = ∑ i : (Fin 4 → Bool) × Equiv.Perm (Fin 4), (1 / 384 : ℝ) * F i.1 := by
      rw [sum_corner_fst, ht]
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      rintro ⟨η, σ⟩ _
      change 1 / 384 * F η ≤ 1 / 384 * ‖quatHom (stapledPathHolonomy w e η σ) - z‖ ^ 2
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      unfold F
      split_ifs with hm
      · have hp : ∀ i, η i = true → i = e.2 := by
          intro i
          simp only [axial, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl <;> simp
        rw [pure_word hN w e η σ hp]
        exact le_rfl
      · exact sq_nonneg _

theorem straight_spread (hN : ∀ μ, Nf μ = 2 * Nc μ) (w : Field Nf) (e : Link4D Nc) :
    ‖means Nc w e - straight w e‖ ^ 2 ≤ 7 * (1 - ‖means Nc w e‖ ^ 2) := by
  let u := means Nc w e
  let v := straight w e
  let z := u + (1 / 7 : ℝ) • (u - v)
  have h : 1 / 8 * ‖v - z‖ ^ 2 ≤ 1 - ‖u‖ ^ 2 + ‖u - z‖ ^ 2 :=
    straight_atom hN w e z
  have hu : u - z = (-1 / 7 : ℝ) • (u - v) := by unfold z; module
  have hv : v - z = (-8 / 7 : ℝ) • (u - v) := by unfold z; module
  rw [hu, hv, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_neg (by norm_num : (-1/7 : ℝ) < 0), abs_of_neg (by norm_num : (-8/7 : ℝ) < 0)] at h
  change ‖u - v‖ ^ 2 ≤ 7 * (1 - ‖u‖ ^ 2)
  linarith only [h]

private theorem radial_allowance {x A : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1)
    (ha : A ≤ 8 * (1 - x ^ 2)) (hb : 2 - A ≤ 2 * x) :
    2 * A - 4 * x * (1 - x) ≤ 126 / 71 * (A + 4 / 63 * A ^ 2) := by
  suffices h : 8 * A * (2 - A) ≤ 284 * x * (1 - x) by linarith only [h]
  rcases le_total 2 A with hs | hs
  · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)).trans
      (mul_nonneg (by positivity) (by linarith))
  rcases le_total x (63 / 71) with h | h
  · linarith only [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hs), hb,
      mul_le_mul_of_nonneg_right h hx]
  · linarith only [sq_nonneg A, ha, mul_le_mul_of_nonneg_right
      (show 32 / 39 ≤ x by linarith) (sub_nonneg.mpr hu)]

def offsetPrice (w : Field Nf) (e : Link4D Nc) : ℝ :=
  let A := 1 - ‖means Nc w e‖ ^ 2 + ‖means Nc w e - straight w e‖ ^ 2
  A + 4 / 63 * A ^ 2

/-- All radii of the actual 384-path mean, no charge for a separate
low-radius event. The straight word here uses the same field. -/
theorem all_radii (hN : ∀ μ, Nf μ = 2 * Nc μ) (w : Field Nf) (e : Link4D Nc)
    (q : SU2Group) :
    ‖quat q - straight w e‖ ^ 2 ≤ 2 * charge (means Nc w e) q +
      126 / 71 * offsetPrice w e := by
  let u := means Nc w e
  let v := straight w e
  let A := 1 - ‖u‖ ^ 2 + ‖u - v‖ ^ 2
  have hn : ‖v‖ = 1 := norm_quat _
  have hs : ‖u - v‖ ^ 2 ≤ 7 * (1 - ‖u‖ ^ 2) := straight_spread hN w e
  have hu : ‖u‖ ≤ 1 := by nlinarith [sq_nonneg ‖u - v‖]
  have ha : A ≤ 8 * (1 - ‖u‖ ^ 2) := by unfold A; linarith only [hs]
  have hb : 2 - A ≤ 2 * ‖u‖ := by
    have h := real_inner_le_norm u v
    rw [hn] at h
    unfold A
    rw [norm_sub_sq_real, hn]
    linarith only [h]
  have h0 := radial_allowance (norm_nonneg u) hu ha hb
  have hv : ‖quat q - u‖ ^ 2 = charge u q + (1 - ‖u‖) ^ 2 := by
    rw [norm_sub_rev, norm_sub_sq_real, norm_quat]
    unfold charge ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D.noise
    ring
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub (quat q) u v) 2
  change ‖quat q - v‖ ^ 2 ≤ 2 * charge u q + 126 / 71 * (A + 4 / 63 * A ^ 2)
  unfold A at h0 ⊢
  linarith only [hh, hv, h0, sq_nonneg (‖quat q - u‖ - ‖u - v‖)]

theorem offset_transform (hN : ∀ μ, Nf μ = 2 * Nc μ) (w : Field Nf) (e : Link4D Nc)
    {a τ : ℝ} (ht : 0 ≤ τ) (ha : 2 * τ < a) :
    Real.log (∫ q, Real.exp (τ * ‖quat q - straight w e‖ ^ 2) * row a (means Nc w e) q ∂μ₂) ≤
      τ * (126 / 71 * offsetPrice w e) + 3 / 2 * Real.log (a / (a - 2 * τ)) := by
  refine row_comparison (mul_nonneg zero_le_two ht) ha (fun q ↦ ?_)
  linarith only [mul_le_mul_of_nonneg_left (all_radii hN w e q) ht]

end StraightMass

/-- Exact round-up including the enlargement cost. -/
theorem buffered_fraction :
    (126 / 71 : ℝ) * (53 / 100) = 6678 / 7100 ∧
    (6678 / 7100 : ℝ) * (1 + 1 / 2 ^ 33) ^ 2 =
      246374713905828354592011 / 261943765846675632947200 ∧
    (6678 / 7100 : ℝ) * (1 + 1 / 2 ^ 33) ^ 2 < 940563381 / 1000000000 := by
  norm_num

/-- Transfer for the specific action term only. Bounding the sum of
offsetPrice by 53/100 of the ordered action is a separate geometric step. -/
theorem buffered_action (hs : ∀ i, 51 < B i)
    (hn : HealingNumbers ‖(1 : ℍ)‖ 24 3 k r r' (42501 * r') ε)
    (he : 0 ≤ ε) (ht : Thresholds χ r r') (hm : odds χ t w ≠ 0)
    (S : Finset (Site4D B)) :
    6678 / 7100 * ∑ z ∈ S, cellEnergyAt quatHom (repair 24 74 t w) z ≤
      940563381 / 1000000000 * ∑ y ∈ buffer S, cellEnergyAt quatHom w y := by
  refine (mul_le_mul_of_nonneg_left (repair_region hs hn he ht hm S) (by norm_num :
    (0 : ℝ) ≤ 6678 / 7100)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right buffered_fraction.2.2.le
    (Finset.sum_nonneg fun _ _ ↦ cellEnergyAt_nonneg _ _ _)

/-- All offsets, all permutations, including coincident paths. The fill
compares to the straight row. No cost for inverting its sampling mass. -/
theorem path_sum (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ)
    (W : (i : ℕ) → Field (N i)) (j : ℕ) (P : Site4D (N 0)) :
    linkSum (wide N P j) (fun e ↦
      1 - ‖means (N j) (W (j + 1)) e‖ ^ 2 +
        ‖means (N j) (W (j + 1)) e - straight (W (j + 1)) e‖ ^ 2) ≤
      256 * plaqs N quatHom W P (j + 1) := by
  have hh (e : Link4D (N j)) :
      4 * (1 - ‖means (N j) (W (j + 1)) e‖ ^ 2 +
        ‖means (N j) (W (j + 1)) e - straight (W (j + 1)) e‖ ^ 2) ≤
        (2 * nearCost quatHom (W (j + 1)) e) ^ 2 := by
    let A := cornerAverage SU2Group (N j) (N (j + 1))
    have hf (i : A.Term) :
        ‖quatHom (A.path i (W (j + 1)) e) - straight (W (j + 1)) e‖ ≤
          nearCost quatHom (W (j + 1)) e :=
      norm_stapled_sub_le (hN j) quaternion_unitary (W (j + 1)) e i.1 i.2
    rw [radial_with_reference]
    have hv : (∑ i, A.wt i * ‖quatHom (A.path i (W (j + 1)) e) - straight (W (j + 1)) e‖ ^ 2) ≤
        nearCost quatHom (W (j + 1)) e ^ 2 := by
      calc
        _ ≤ ∑ i, A.wt i * nearCost quatHom (W (j + 1)) e ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hf i) 2) (A.wt_nonneg i)
        _ = _ := by rw [← Finset.sum_mul, A.wt_sum, one_mul]
    exact (mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)
  have h := linkSum_nearCost_le hN quatHom W P j
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 4)
  unfold linkSum
  rw [Finset.mul_sum]
  refine le_trans ?_ (h.trans_eq (by ring : (1024 : ℝ) * plaqs N quatHom W P (j + 1) =
    4 * (256 * plaqs N quatHom W P (j + 1))))
  refine Finset.sum_le_sum fun z _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ hh (z,i)

/-- All links in the actual wide cone. -/
def rows (P : Site4D (N 0)) (j : ℕ) : Finset (Link4D (N j)) :=
  wide N P j ×ˢ Finset.univ

def inputCost (P : Site4D (N 0)) (j : ℕ) (w : Field (N (j + 1))) : ℝ :=
  512 * (1 + 1 / 2 ^ 33) ^ 2 *
    ∑ y ∈ buffer (EnergyOfAChainOfBlockAveragesOverAllOffsets4D.cone N P (j + 1) 0),
      cellEnergyAt quatHom w y

def deviation (P : Site4D (N 0)) (j : ℕ) (u : Field (N (j + 1))) (v : Field (N j)) :=
  ∑ e ∈ rows (N := N) P j, ‖quat (v e) - straight u e‖ ^ 2

theorem straight_cost (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ)
    (P : Site4D (N 0)) (j : ℕ) {w : Field (N (j + 1))} {t : Marks (N (j + 1))}
    (hs : ∀ i, 51 < N (j + 1) i)
    (hn : HealingNumbers ‖(1 : ℍ)‖ 24 3 k r r' (42501 * r') ε)
    (he : 0 ≤ ε) (ht : Thresholds χ r r') (hm : odds χ t w ≠ 0)
    (v : Field (N j)) :
    deviation (N := N) P j (repair 24 74 t w) v - inputCost (N := N) P j w ≤
      2 * spent (rows (N := N) P j) (means (N j) (repair 24 74 t w)) v := by
  let u := repair 24 74 t w
  let W := Function.update (fun i ↦ (fun _ : Link4D (N i) ↦ (1 : SU2Group))) (j + 1) u
  have h := path_sum hN W j P
  unfold plaqs at h
  simp only [W, Function.update_self] at h
  let f (e : Link4D (N j)) := 1 - ‖means (N j) u e‖ ^ 2 +
    ‖means (N j) u e - straight u e‖ ^ 2
  have hv : 2 * ∑ e ∈ rows (N := N) P j, f e ≤ inputCost (N := N) P j w := by
    have hh := repair_region hs hn he ht hm
      (EnergyOfAChainOfBlockAveragesOverAllOffsets4D.cone N P (j + 1) 0)
    unfold rows inputCost
    rw [Finset.sum_product]
    unfold linkSum at h
    unfold f u
    unfold u at h
    unfold cellEnergyAt at *
    linarith only [h, hh]
  have h' := Finset.sum_le_sum (s := rows (N := N) P j)
    fun e _ ↦ reference_estimate u e (straight u e) (v e)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h'
  change deviation (N := N) P j u v ≤
    2 * spent (rows (N := N) P j) (means (N j) u) v +
      2 * ∑ e ∈ rows (N := N) P j, f e at h'
  exact sub_le_iff_le_add.mpr (h'.trans (add_le_add le_rfl hv))

/-- The cost of a transition can use the observed mark and both draws.
The budget is based solely on the original input before drawing the mark. -/
def gain (P : Site4D (N 0)) (j : ℕ) (a : ℝ)
    (w : Field (N (j + 1))) (t : Marks (N (j + 1))) (v : Field (N j)) :=
  a / 4 * (deviation (N := N) P j (repair 24 74 t w) v - inputCost (N := N) P j w) -
    bill (rows (N := N) P j).card

set_option maxHeartbeats 450000 in
-- Products across repaired fields and consecutive side lengths need extra reduction.
theorem gain_cont (P : Site4D (N 0)) (j : ℕ) (a : ℝ) (t : Marks (N (j + 1))) :
    Continuous (fun wv : Field (N (j + 1)) × Field (N j) ↦ gain (N := N) P j a wv.1 t wv.2) := by
  have hc (z : Site4D (N (j + 1))) (μ ν : Fin 4) :
      Continuous (fun w : Field (N (j + 1)) ↦ cell quatHom w z μ ν) := by
    simp only [cell, offOne, squareHol_one]
    apply Continuous.norm
    apply Continuous.sub _ continuous_const
    apply quaternion_unitary.cont.comp
    fun_prop
  have hw : Continuous (inputCost (N := N) P j) := by
    unfold inputCost cellEnergyAt
    apply Continuous.mul continuous_const
    refine continuous_finsetSum _ fun z _ ↦ ?_
    refine continuous_finsetSum _ fun i _ ↦ ?_
    exact continuous_finsetSum _ fun l _ ↦ (hc z i l).pow 2
  have hr : Continuous (repair 24 74 t) :=
    continuous_repairList (G := SU2Group) (cubesOf 24 74 t)
  have hv (e : Link4D (N j)) : Continuous (fun w : Field (N (j + 1)) ↦ straight w e) :=
    by
      unfold straight longTwoStep
      apply quaternion_unitary.cont.comp
      fun_prop
  unfold gain
  refine Continuous.sub (continuous_const.mul (Continuous.sub ?_ (hw.comp continuous_fst)))
    continuous_const
  unfold deviation
  refine continuous_finsetSum _ fun e _ ↦ ?_
  apply Continuous.pow
  apply Continuous.norm
  apply Continuous.sub
  · apply quaternion_unitary.cont.comp
    exact (continuous_apply e).comp continuous_snd
  exact ((hv e).comp hr).comp continuous_fst

/-- Remaining probability of crossing a running gain x, with j levels
still to draw. A crossing at the current history absorbs immediately. -/
def firstHit (P : Site4D (N 0)) (χ : Bool → ℝ → ℝ) (a : ℕ → ℝ) :
    (j : ℕ) → ℝ → Field (N j) → ℝ
  | 0, x, _ => if x ≤ 0 then 1 else 0
  | j + 1, x, w => if x ≤ 0 then 1 else
      ∑ t : Marks (N (j + 1)), odds χ t w *
        ∫ v : Field (N j), firstHit P χ a j (x - gain (N := N) P j (a j) w t v) v *
          weight (a j) (means (N j) (repair 24 74 t w)) v ∂(Measure.pi fun _ : Link4D (N j) ↦ μ₂)

theorem firstHit_test (P : Site4D (N 0)) (hχ : MarkLaw χ) (a : ℕ → ℝ) (j : ℕ) :
    Test (fun xw : ℝ × Field (N j) ↦ firstHit (N := N) P χ a j xw.1 xw.2) := by
  induction j with
  | zero =>
    simp only [firstHit]
    exact ⟨Measurable.ite (measurableSet_le measurable_fst measurable_const)
        measurable_const measurable_const, fun _ ↦ by split <;> norm_num,
        fun _ ↦ by split <;> norm_num⟩
  | succ j ih =>
    have test (x : ℝ) (w : Field (N (j + 1))) (t : Marks (N (j + 1))) :
        Test (fun v : Field (N j) ↦ firstHit (N := N) P χ a j
          (x - gain (N := N) P j (a j) w t v) v) :=
      ⟨ih.meas.comp ((continuous_const.sub ((gain_cont (N := N) P j (a j) t).comp
        (continuous_const.prodMk continuous_id))).prodMk continuous_id).measurable,
        fun v ↦ ih.nn (x - gain (N := N) P j (a j) w t v, v),
        fun v ↦ ih.one (x - gain (N := N) P j (a j) w t v, v)⟩
    simp only [firstHit]
    constructor
    · apply Measurable.ite (measurableSet_le measurable_fst measurable_const) measurable_const
      apply Finset.measurable_sum
      intro t _
      apply Measurable.mul ((continuous_markWeight hχ.cont
        ((quaternion_unitary.cont.sub continuous_const).norm) t).comp continuous_snd).measurable
      let adj := fun y : (ℝ × Field (N (j + 1))) × Field (N j) ↦ (y.1.2, y.2)
      have hadj : Continuous adj := continuous_fst.snd.prodMk continuous_snd
      have hq := ((continuous_fst.fst.sub ((gain_cont (N := N) P j (a j) t).comp hadj)).prodMk
        continuous_snd).measurable
      have hm := ((transition_cont (C := N j) 24 74 t (a j)).comp hadj).measurable
      exact (((ih.meas.comp hq).mul hm).stronglyMeasurable.integral_prod_right'
        (ν := Measure.pi fun _ : Link4D (N j) ↦ μ₂)).measurable
    · rintro ⟨x,w⟩
      split
      · exact zero_le_one
      exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (odds_nonneg hχ t w)
        (integral_nonneg fun v ↦ mul_nonneg ((test x w t).nn v) (weight_pos _ _ _).le)
    · rintro ⟨x,w⟩
      split
      · exact le_rfl
      apply le_trans _ (odds_sum χ w).le
      refine Finset.sum_le_sum fun t _ ↦ mul_le_of_le_one_right (odds_nonneg hχ t w) ?_
      apply le_trans _ (weight_mass (a j) (means (N j) (repair 24 74 t w))).le
      exact integral_mono (weighted (test x w t) _ _) (integrable_cont (weight_cont _ _))
        fun v ↦ mul_le_of_le_one_left (weight_pos _ _ _).le ((test x w t).one v)

/-- First passage at ANY prefix read from fine to coarse. At step j
the observed penalty per link is a j / 4 times its squared distance
from the repaired straight path. Charge the unrepaired inputCost
with the same coefficient and bill the actual number of rows.
This is uniform in the finest field, including inside the cone. -/
theorem firstHit_bound (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ)
    (P : Site4D (N 0)) (hχ : MarkLaw χ)
    (hn : HealingNumbers ‖(1 : ℍ)‖ 24 3 k r r' (42501 * r') ε)
    (he : 0 ≤ ε) (ht : Thresholds χ r r')
    {a : ℕ → ℝ} {m : ℕ} (ha : ∀ j, j < m → 0 ≤ a j)
    (hs : ∀ j, j < m → ∀ i, 51 < N (j + 1) i)
    (x : ℝ) (w : Field (N m)) :
    firstHit (N := N) P χ a m x w ≤ Real.exp (-x) := by
  induction m generalizing x with
  | zero =>
    rw [firstHit]
    split
    · exact Real.one_le_exp_iff.mpr (by linarith)
    exact (Real.exp_pos _).le
  | succ j ih =>
    rw [firstHit]
    split
    · exact Real.one_le_exp_iff.mpr (by linarith)
    have hu : ∑ t : Marks (N (j + 1)), odds χ t w * Real.exp (-x) = Real.exp (-x) := by
      rw [← Finset.sum_mul, odds_sum, one_mul]
    apply le_trans _ hu.le
    refine Finset.sum_le_sum fun t _ ↦ ?_
    by_cases hm : odds χ t w = 0
    · rw [hm, zero_mul, zero_mul]
    apply mul_le_mul_of_nonneg_left _ (odds_nonneg hχ t w)
    let S := rows (N := N) P j
    let p := fun v : Field (N j) ↦ firstHit (N := N) P χ a j
      (x - gain (N := N) P j (a j) w t v) v
    have hp : Test p := by
      have ht' := firstHit_test (N := N) P hχ a j
      exact ⟨ht'.meas.comp ((continuous_const.sub ((gain_cont (N := N) P j (a j) t).comp
        (continuous_const.prodMk continuous_id))).prodMk continuous_id).measurable,
        fun v ↦ ht'.nn (x - gain (N := N) P j (a j) w t v, v),
        fun v ↦ ht'.one (x - gain (N := N) P j (a j) w t v, v)⟩
    have hj := ha j (Nat.lt_succ_self j)
    apply le_trans _ (congrArg Real.exp (sub_add_cancel (-x) (bill S.card))).le
    apply next_draw hj le_rfl S (means (N j) (repair 24 74 t w)) hp
    intro v
    apply le_trans (ih (fun i hi ↦ ha i (by omega)) (fun i hi ↦ hs i (by omega)) _ v)
    apply Real.exp_le_exp.mpr
    have hd := straight_cost hN P j (hs j (by omega)) hn he ht hm v
    unfold gain S
    linarith only [mul_le_mul_of_nonneg_left hd hj]

end Repairs

section Finest

open Aperanton.AnEventWhoseFieldsCanAllSaveEnergyIsRareAtEveryOutside4D (BallLink)
open Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D
  (su2_rough_chance_le charPlaq_eq_two_sub)
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
  (stepSetCondExpectW)
open Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D
  (stepSetCondExpectW_add stepSetCondExpectW_const stepSetCondExpectW_mono)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (offOne_inv)

local notation "G" => SU2Group
local notation "tr₂" => charPlaq SU2Group su2FundRep
local notation "Pl" => { pq : Fin 4 × Fin 4 // Prod.fst pq < Prod.snd pq }

variable {B : Fin 4 → ℕ} [∀ μ, NeZero (B μ)]

/-- Fine Wilson conditional average of the actual continuation. The
auxiliary coarse field is constant and the auxiliary action vanishes. -/
def held (W : Field B → ℝ) (T : Link4D B → Prop) [DecidablePred T]
    (f : Field B → ℝ) (V : Field B) : ℝ :=
  stepSetCondExpectW G (Nc := B) (fun _ ↦ (0 : ℝ)) 0 W T f 1 V

theorem held_cover {ι : Type} (s : Finset ι) {W : Field B → ℝ}
    (hW : Continuous W) (hpos : ∀ U, 0 < W U) (T : Link4D B → Prop) [DecidablePred T]
    (V : Field B) (f : ι → Field B → ℝ) (hf : ∀ i, Test (f i)) {g : Field B → ℝ}
    (hg : Test g) (d : ℝ) (h : ∀ U, g U ≤ d + ∑ i ∈ s, f i U) :
    held W T g V ≤ d + ∑ i ∈ s, held W T (f i) V := by
  classical
  have hs (r : Finset ι) : Measurable (fun U ↦ ∑ i ∈ r, f i U) :=
    Finset.measurable_sum r fun i _ ↦ (hf i).meas
  have hb (r : Finset ι) (U : Field B) : |∑ i ∈ r, f i U| ≤ (r.card : ℝ) := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ (hf i).nn U)]
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
      (Finset.sum_le_sum (s := r) fun i _ ↦ (hf i).one U)
  have he (r : Finset ι) :
      held W T (fun U ↦ ∑ i ∈ r, f i U) V = ∑ i ∈ r, held W T (f i) V := by
    induction r using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact stepSetCondExpectW_const G continuous_const _ hW hpos T _ _ _
    | @insert i r hi ih =>
      simp only [Finset.sum_insert hi]
      rw [← ih]
      exact stepSetCondExpectW_add G continuous_const _ hW hpos T (hf i).meas (hs r)
        (fun U ↦ by rw [abs_of_nonneg ((hf i).nn U)]; exact (hf i).one U) (hb r) _ _
  have ha : held W T (fun U ↦ d + ∑ i ∈ s, f i U) V =
      held W T (fun _ ↦ d) V + held W T (fun U ↦ ∑ i ∈ s, f i U) V :=
    stepSetCondExpectW_add G continuous_const _ hW hpos T measurable_const (hs s)
      (fun _ ↦ le_refl |d|) (hb s) _ _
  have hc : held W T (fun _ ↦ d) V = d :=
    stepSetCondExpectW_const G continuous_const _ hW hpos T _ _ _
  rw [← he s, ← hc, ← ha]
  exact stepSetCondExpectW_mono G continuous_const _ hW hpos T hg.meas
    (measurable_const.add (hs s)) (fun U ↦ (abs_of_nonneg (hg.nn U)).le.trans (hg.one U))
    (fun U ↦ (abs_add_le _ _).trans (add_le_add le_rfl (hb s U))) h _ _

def high (δ : ℝ) (p : Plaquette4D B) (U : Field B) : ℝ :=
  {g : G | δ ≤ 2 - tr₂ g}.indicator (fun _ ↦ (1 : ℝ)) (plaquetteHolonomy4D U p)


theorem high_test (δ : ℝ) (p : Plaquette4D B) : Test (high δ p) := by
  have h : MeasurableSet {g : G | δ ≤ 2 - tr₂ g} :=
    measurableSet_le measurable_const (measurable_const.sub
      (continuous_charPlaq G su2FundRep).measurable)
  refine ⟨(measurable_const.indicator h).comp (continuous_plaquetteHolonomy4D G p).measurable,
    fun U ↦ ?_, fun U ↦ ?_⟩ <;>
    by_cases hu : δ ≤ 2 - tr₂ (plaquetteHolonomy4D U p) <;> simp [high, hu]

omit [∀ μ, NeZero (B μ)] in
theorem input_small (S : Finset (Site4D B)) {δ : ℝ} (hd : 0 < δ) (U : Field B)
    (h : ∀ p ∈ S ×ˢ (Finset.univ : Finset Pl), high δ p U ≠ 1) :
    ∑ z ∈ S, cellEnergyAt quatHom U z ≤ (S.card : ℝ) * (16 * δ) := by
  have hp (z : Site4D B) (hz : z ∈ S) (i j : Fin 4) (hij : i < j) :
      cell quatHom U z i j ^ 2 ≤ δ := by
    let p : Plaquette4D B := (z, ⟨(i,j),hij⟩)
    have hn := h p (Finset.mem_product.mpr ⟨hz, Finset.mem_univ _⟩)
    have hu : 2 - tr₂ (plaquetteHolonomy4D U p) < δ := by
      by_contra! he
      apply hn
      exact Set.indicator_of_mem (s := {g : G | δ ≤ 2 - tr₂ g}) he _
    rw [charPlaq_eq_two_sub, sub_sub_cancel] at hu
    unfold cell offOne
    rw [squareHol_one]
    exact hu.le
  have hh (z : Site4D B) (hz : z ∈ S) (i j : Fin 4) : cell quatHom U z i j ^ 2 ≤ δ := by
    rcases lt_trichotomy i j with hij|hij|hij
    · exact hp z hz i j hij
    · subst j
      unfold cell offOne
      rw [squareHol_one, mul_inv_cancel_right, mul_inv_cancel, map_one, sub_self, norm_zero,
        zero_pow (by decide : 2 ≠ 0)]
      exact hd.le
    · have eq : cell quatHom U z i j = cell quatHom U z j i := by
        unfold cell
        rw [← offOne_inv quaternion_unitary (squareHol U z i j 1), squareHol_one, squareHol_one]
        refine congrArg (offOne quatHom) ?_
        group
      rw [eq]
      exact hp z hz j i hij
  have hsum := Finset.sum_le_sum (s := S) fun z hz ↦
    Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
      Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hh z hz i j
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    Nat.cast_ofNat] at hsum
  unfold cellEnergyAt
  exact hsum.trans_eq (by ring)

def siteCount (A m : ℕ) := (2 * (A * 2 ^ m) + 1) ^ 4

/-- Every held complement at the finest level. The multiplier may contain
an arbitrary signed source outside the tested balls. Nothing about the
other levels is disclosed. The exponent on the fine coupling here is for
fixed depth and region, and can decrease as their sizes increase. -/
theorem at_finest_outside {r r' ε : ℝ} {k A n₀ m : ℕ}
    (hA : 74 ≤ A) (hk : k ≠ 0) (hm : n₀ + 6 + k ≤ m)
    (hnum : HealingNumbers ‖(1 : ℍ)‖ 24 3 k r r' (42501 * r') ε)
    (he : 0 < ε) :
    let δ := ε / (16 * (siteCount A m : ℝ))
    ∃ (l : ℕ) (C : ℝ), 0 < C ∧
    ∀ {N : ℕ → Fin 4 → ℕ} [∀ j i, NeZero (N j i)]
      (hN : ∀ j i, N (j + 1) i = 2 * N j i) {c : (j : ℕ) → Site4D (N j)},
    (∀ j, fineBlock4D (hN j) (c (j + 1)) = c j) →
    (∀ j, j ≠ 0 → j ≤ m → ∀ i, 51 < N j i) → (∀ i, 2*l < N m i) →
    ∀ (T : Link4D (N m) → Prop) [DecidablePred T],
    (∀ z ∈ offBall c A 37 (2 ^ n₀) m, ∀ e, BallLink z l e → T e) →
    ∀ {β b d : ℝ}, 0 ≤ β → 0 ≤ b →
    ∀ {a : ℕ → ℝ}, (∀ j, j < m → b ≤ a j) →
    ∀ {χ : Bool → ℝ → ℝ}, MarkLaw χ → Thresholds χ r r' →
    ∀ {h : Field (N m) → ℝ}, Continuous h → (∀ U, 0 < h U) →
    (∀ z ∈ offBall c A 37 (2 ^ n₀) m, ∀ U V : Field (N m),
      (∀ e, ¬ BallLink z l e → U e = V e) → h U ≤ Real.exp d * h V) →
    ∀ V : Field (N m), ∀ P : Site4D (N 0), siteInfDist P (c 0) + 37 ≤ A →
    ∀ μ ν : Fin 4,
      held (fun U ↦ wilsonBoltzmann4D tr₂ β U * h U) T
        (down (N := N) χ 24 74 a (rough P μ ν r) m) V ≤
        (2 * Real.sqrt 2) ^ size A m * Real.exp (-(b / 2 * ε)) +
          6 * siteCount A m * (C * Real.exp (d - β * (δ / 4))) := by
  intro δ
  have hp : 0 < (siteCount A m : ℝ) := by unfold siteCount; positivity
  have hd : 0 < δ := div_pos he (by positivity)
  obtain ⟨l, C, hC, hcond⟩ := su2_rough_chance_le hd
  refine ⟨l,C,hC,?_⟩
  intro N inst hN c hc hs hl T instT hT β b d hβ hb a ha χ hχ ht h hh hh₀ ho V P hP μ ν
  let S := offBall c A 37 (2 ^ n₀) m
  let J := S ×ˢ (Finset.univ : Finset Pl)
  have hcard : S.card ≤ siteCount A m := by
    refine (Finset.card_le_card ?_).trans (card_ball_siteInfDist_le (c m) (A * 2 ^ m))
    intro z hz
    have h1 := (Finset.mem_filter.mp hz).2.2
    rw [Finset.mem_filter, siteInfDist_symm]
    exact ⟨Finset.mem_univ _, by omega⟩
  let W := fun U : Field (N m) ↦ wilsonBoltzmann4D tr₂ β U * h U
  let L := (2 * Real.sqrt 2) ^ size A m * Real.exp (-(b / 2 * ε))
  let g := down (N := N) χ 24 74 a (rough P μ ν r) m
  have hW : Continuous W :=
    (continuous_wilsonBoltzmann4D G (continuous_charPlaq G su2FundRep) β).mul hh
  have hw (U) : 0 < W U := mul_pos (wilsonBoltzmann4D_pos _ _ _) (hh₀ U)
  have hg : Test g := down_test hχ 24 74 a (rough_test P μ ν r) m
  have hpt (U : Field (N m)) : g U ≤ L + ∑ p ∈ J, high δ p U := by
    by_cases hu : ∃ p ∈ J, high δ p U = 1
    · obtain ⟨p,hp',hu⟩ := hu
      have h1 := Finset.single_le_sum (f := fun p ↦ high δ p U)
        (fun i _ ↦ (high_test δ i).nn U) hp'
      rw [hu] at h1
      exact (hg.one U).trans (h1.trans (le_add_of_nonneg_left (by unfold L; positivity)))
    push Not at hu
    have hE := input_small S hd U hu
    have h₀ : (S.card : ℝ) * (16 * δ) ≤ ε := by
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
        (by positivity : 0 ≤ 16 * δ)).trans_eq ?_
      unfold δ
      field_simp
    exact (probability_of_failed_healing hN hc hA hk hm hnum hs hχ ht hb ha
      (hE.trans h₀) hP μ ν).trans (le_add_of_nonneg_right
        (Finset.sum_nonneg fun i _ ↦ (high_test δ i).nn U))
  apply (held_cover J hW hw T V (high δ) (high_test δ) hg L hpt).trans
  apply add_le_add le_rfl
  have hbd (p : Plaquette4D (N m)) (hmem : p ∈ J) :
      held W T (high δ p) V ≤ C * Real.exp (d - β * (δ / 4)) := by
    have hz := (Finset.mem_product.mp hmem).1
    exact hcond (N m) (N m) p T h β d 1 V hl (hT p.1 hz) hh hh₀ hβ (ho p.1 hz)
  refine (Finset.sum_le_sum hbd).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold J
  rw [Finset.card_product, Finset.card_univ, card_orientedPlanes4D, mul_comm S.card]
  exact_mod_cast Nat.mul_le_mul_left 6 hcard

end Finest

end

end Aperanton.MarkedHealing4D
