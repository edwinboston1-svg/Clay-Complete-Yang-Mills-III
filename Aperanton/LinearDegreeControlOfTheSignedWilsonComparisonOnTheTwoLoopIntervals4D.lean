import Aperanton.TemporalConvolutionAndTheSignedCostOfMovingWilsonBonds4D

/-!
# An explicit degree for the signed SU(2) comparison on growing boxes

The positive Taylor expansion of the shifted character gives finite Gram
matrices. Tilting the omitted powers by four controls the relative error
before integration. The signed estimate uses the larger of the two
one-sided errors, since the half and full volumes match after doubling.

Use the one-layer axial Haar estimate to bound the first normalized
moment of the Gram spectrum. This controls the sum over small eigenvalues
with multiplicity. The remaining finite trace condition is equivalent
to the fixed-box interval test.
-/

noncomputable section

open MeasureTheory Filter Topology Finset
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)
open Aperanton.ColdCubeVarianceRate4D (swapDefect4D_eq_exactAxis0Defect_cubeRep)
open Aperanton.ColdOrbitOfTheWilsonComparison4D
open Aperanton.ColdWindowOfSU2UpTo187ThousandthsInAFixedGaugeOfTheKeptLinks4D
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
open Aperanton.LowerBoundForTheAdaptiveCouplingFromWilsonBoxesOnExplicitIntervals4D
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D
open Aperanton.TemporalConvolutionAndTheSignedCostOfMovingWilsonBonds4D

namespace Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D

local notation "G" => SU2Group
local notation "R" => su2FundRep
local notation "A" => swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq

theorem band_bound {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j) :
    0 < t ∧ t ≤ 3 / 20 * j := by
  have hc := faithfulOneLoopSlope_pos su2F
  have hu := faithfulOneLoopSlope_le_window su2F rfl
  have ha : 0 < speed := mul_pos hc (Real.log_pos (by norm_num))
  have ha' : speed ≤ 13 / 100 := by
    unfold speed
    linarith only [hu, mul_lt_mul_of_pos_left Real.log_two_lt_d9 hc]
  have hr : logWeight ≤ 8 / 100 := by unfold logWeight; linarith only [hu]
  have step (i : ℕ) : target (reference i) ≤ reference i + 22 / 100 := by
    have h : speed * logWeight / reference i ≤ 9 / 100 := by
      rw [div_le_iff₀ (reference_pos i)]
      linarith only [mul_le_mul_of_nonneg_left hr ha.le, ha', reference_linear i,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) i) ha.le]
    rw [target_eq]
    linarith only [ha', h]
  have small (i : ℕ) : reference i ≤ 187 / 1000 + 22 / 100 * i := by
    induction i with
    | zero => simp [reference]
    | succ i ih =>
      rw [Nat.cast_succ]
      linarith only [ih, step i, interval_strict i]
  have fine (i : ℕ) (hi : 8 ≤ i) : target (reference i) ≤ reference i + 14 / 100 := by
    have he : (8 : ℝ) ≤ i := by exact_mod_cast hi
    have h : speed * logWeight / reference i ≤ 1 / 100 := by
      rw [div_le_iff₀ (reference_pos i)]
      linarith only [mul_le_mul_of_nonneg_left hr ha.le,
        mul_le_mul_of_nonneg_right he ha.le, reference_linear i]
    rw [target_eq]
    linarith only [ha', h]
  have big (i : ℕ) : reference i ≤ 1 + 14 / 100 * i := by
    induction i with
    | zero => norm_num [reference]
    | succ i ih =>
      by_cases h : 8 ≤ i
      · rw [Nat.cast_succ]
        linarith only [ih, fine i h, interval_strict i]
      · have he : ((i + 1 : ℕ) : ℝ) ≤ 8 := by exact_mod_cast show i + 1 ≤ 8 by omega
        linarith only [he, small (i + 1)]
  have hj' : (120 : ℝ) ≤ j := by exact_mod_cast hj
  exact ⟨(reference_pos _).trans_le ht.1, ht.2.trans
    (by linarith only [hj', fine j (by omega), big j])⟩

/-- Tilt the tail at an arbitrary truncation. This applies before taking
a Haar integral or a product over plaquettes. -/
theorem wPoly_chernoff {t : ℝ} (ht : 0 ≤ t) (k : ℕ) (g : G) :
    let x := t * shiftedChar G R g
    Real.exp x - wPoly G R t k g ≤ Real.exp (4 * x - (k + 1 : ℝ) * Real.log 4) := by
  intro x
  have hx : 0 ≤ x := mul_nonneg ht (zero_le_one.trans (shiftedChar_bounds G R g).1)
  have he : Real.exp (4 * x - (k + 1 : ℝ) * Real.log 4) =
      Real.exp (4 * x) / 4 ^ (k + 1) := by
    rw [Real.exp_sub, ← Nat.cast_succ, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [he, le_div_iff₀ (by positivity)]
  refine le_of_tendsto (((tendsto_wPoly G R t g).sub_const (wPoly G R t k g)).mul_const
    (4 ^ (k + 1))) ?_
  filter_upwards [eventually_ge_atTop k] with l hl
  let f := fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)
  let h := fun n : ℕ ↦ (4 * x) ^ n / (n.factorial : ℝ)
  change ((∑ n ∈ range (l + 1), f n) - ∑ n ∈ range (k + 1), f n) * 4 ^ (k + 1) ≤ _
  rw [← sum_range_add_sum_Ico f (Nat.succ_le_succ hl), add_sub_cancel_left, sum_mul]
  calc
    _ ≤ ∑ n ∈ Ico (k + 1) (l + 1), h n := by
      refine sum_le_sum fun n hn ↦ ?_
      have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (mem_Ico.mp hn).1
      calc
        _ ≤ f n * 4 ^ n := mul_le_mul_of_nonneg_left hp (by unfold f; positivity)
        _ = h n := by unfold h f; rw [mul_pow]; ring
    _ ≤ ∑ n ∈ range (l + 1), h n := sum_le_sum_of_subset_of_nonneg
      (fun _ hn ↦ mem_range.mpr (mem_Ico.mp hn).2) (fun _ _ _ ↦ by unfold h; positivity)
    _ ≤ _ := Real.sum_le_exp_of_nonneg (by positivity) _

def localError (j : ℕ) := Real.exp (j * (-1 / 2 : ℝ) - j * (4 * Real.log 2)) / 2

theorem local_bounds {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j)
    {l : ℕ} (hl : 4 * j ≤ l) (g : G) :
    wPoly G R t (4 * j) g ≤ wPoly G R t l g ∧
    wPoly G R t l g ≤ Real.exp (localError j) * wPoly G R t (4 * j) g := by
  obtain ⟨ht₀, ht₁⟩ := band_bound hj ht
  let x := t * shiftedChar G R g
  obtain ⟨hg, hg'⟩ := shiftedChar_bounds G R g
  have hx : 0 ≤ x := mul_nonneg ht₀.le (zero_le_one.trans hg)
  have hx' : x ≤ 3 / 4 * j := by
    norm_num at hg'
    unfold x
    linarith only [ht₁, mul_le_mul_of_nonneg_left hg' ht₀.le]
  constructor
  · exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hl))
      (fun n _ _ ↦ div_nonneg (pow_nonneg hx n) (Nat.cast_nonneg _))
  let ε := localError j / 2
  have hε : 0 ≤ ε := by unfold ε localError; positivity
  have hu : ε ≤ 1 / 2 := by
    have h : Real.exp (j * (-1 / 2 : ℝ) - j * (4 * Real.log 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (sub_nonpos.mpr (le_trans
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by norm_num))
        (mul_nonneg (by positivity) (by linarith only [Real.log_two_gt_d9]))))
    unfold ε localError
    linarith only [h]
  have he : Real.exp (4 * x - (↑(4 * j : ℕ) + 1) * Real.log 4) ≤ ε * Real.exp x := by
    have he' : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    unfold ε localError
    rw [show ∀ a : ℝ, a / 2 / 2 = a / 4 by intro a; ring]
    rw [show ∀ a b : ℝ, a / 4 * b = a * b / 4 by intros; ring,
      le_div_iff₀ (by norm_num), ← Real.exp_add]
    conv_lhs => rhs; rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    rw [← Real.exp_add, Real.exp_le_exp, he']
    push_cast
    linarith only [hx', mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (Nat.cast_nonneg (α := ℝ) j), Nat.cast_nonneg (α := ℝ) j]
  have h := (wPoly_chernoff ht₀.le (4 * j) g).trans he
  have hb := NormalizationOfTwoPositiveDensitiesOnACommonSet4D.neg_two_mul_le_log_one_sub hε hu
  rw [Real.le_log_iff_exp_le (by linarith only [hu])] at hb
  refine (Real.sum_le_exp_of_nonneg hx (l + 1)).trans ?_
  rw [← div_le_iff₀' (Real.exp_pos _), div_eq_inv_mul, ← Real.exp_neg]
  have eq : localError j = 2 * ε := by unfold ε; ring
  rw [eq]
  refine (mul_le_mul_of_nonneg_right hb (Real.exp_pos x).le).trans ?_
  linarith only [h]

/-- The log error is nonnegative and has one uniform bound for all
higher degrees. The constant shift of the character stays inside both
polynomials. -/
theorem log_bounds {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j)
    {l : ℕ} (hl : 4 * j ≤ l) (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] :
    let d := Real.log (polyPartition4D G R t l N) -
      Real.log (polyPartition4D G R t (4 * j) N)
    0 ≤ d ∧ d ≤ Fintype.card (Plaquette4D N) * localError j := by
  intro d
  have ht₀ := (band_bound hj ht).1.le
  have pos (k : ℕ) : 0 < polyPartition4D G R t k N :=
    zero_lt_one.trans_le (one_le_polyPartition4D G R ht₀ N)
  have hi (k : ℕ) :
      Integrable (polyBoltzmann4D G R t k) (linkHaar4D G N) :=
    (continuous_polyBoltzmann4D G R t k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnn (k : ℕ) (g : G) : 0 ≤ wPoly G R t k g :=
    zero_le_one.trans (wPoly_bounds G R ht₀ k g).1
  have ha : polyPartition4D G R t (4 * j) N ≤ polyPartition4D G R t l N := by
    refine integral_mono (hi _) (hi _) (fun U ↦ ?_)
    unfold polyBoltzmann4D
    refine prod_le_prod_real univ _ _ (fun p _ ↦ hnn _ (plaquetteHolonomy4D U p))
      (fun p _ ↦ (local_bounds hj ht hl (plaquetteHolonomy4D U p)).1)
  let c := (Fintype.card (Plaquette4D N) : ℝ) * localError j
  have hb : polyPartition4D G R t l N ≤
      Real.exp c * polyPartition4D G R t (4 * j) N := by
    unfold polyPartition4D
    rw [← integral_const_mul]
    refine integral_mono (hi _) ((hi _).const_mul _) (fun U ↦ ?_)
    unfold c polyBoltzmann4D
    rw [Real.exp_nat_mul, ← card_univ, ← prod_const, ← prod_mul_distrib]
    refine prod_le_prod_real univ _ _ (fun p _ ↦ hnn _ (plaquetteHolonomy4D U p))
      (fun p _ ↦ (local_bounds hj ht hl (plaquetteHolonomy4D U p)).2)
  have hu := Real.log_le_log (pos _) hb
  rw [Real.log_mul (Real.exp_pos _).ne' (pos _).ne', Real.log_exp] at hu
  exact ⟨sub_nonneg.mpr (Real.log_le_log (pos _) ha), sub_le_iff_le_add.mpr hu⟩

/-- Relative truncation error on the original Wilson comparison, valid at
every side. The scalar shift cancels from the axis defect. -/
theorem axis_cut {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j)
    (m L : ℕ) [NeZero m] [NeZero L] :
    |exactAxis0Defect G R t m (fun _ ↦ 2 * L) -
      polyAxis0Defect G R t (4 * j) m (fun _ ↦ 2 * L)| ≤
      96 * (m : ℝ) * (L : ℝ) ^ 3 * localError j := by
  have ht₀ := (band_bound hj ht).1.le
  let S := fun _ : Fin 3 ↦ 2 * L
  refine le_of_tendsto (((tendsto_polyAxis0Defect G R ht₀ m S).sub_const
    (polyAxis0Defect G R t (4 * j) m S)).abs) ?_
  filter_upwards [eventually_ge_atTop (4 * j)] with l hl
  have hh := log_bounds hj ht hl (cons4 m S)
  have hf := log_bounds hj ht hl (cons4 (2 * m) S)
  simp only [card_plaquette4D, Fin.prod_univ_succ, cons4_zero, cons4_succ,
    S, prod_const, card_univ, Fintype.card_fin] at hh hf
  push_cast at hh hf
  simp only [polyAxis0Defect, abs_le]
  constructor <;> linarith only [hh.1, hh.2, hf.1, hf.2]

theorem signed_cut {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j) (L : ℕ) [NeZero L] :
    |A t L - polyAxis0Defect G R t (4 * j) L (fun _ ↦ 2 * L)| ≤
      96 * (L : ℝ) ^ 4 * localError j := by
  have ht₀ := (band_bound hj ht).1.le
  change |swapDefect4D G (charPlaq G R) t L - _| ≤ _
  rw [swapDefect4D_eq_exactAxis0Defect_cubeRep G R ht₀]
  refine (axis_cut hj ht L L).trans (le_of_eq ?_)
  ring

def matrixError (M j : ℕ) := 48 * (M : ℝ) ^ 4 * Real.exp (j * (-1 / 2 : ℝ))

theorem matrixError_summable (M : ℕ) : Summable (matrixError M) :=
  (Real.summable_exp_nat_mul_iff.mpr (by norm_num : (-1 / 2 : ℝ) < 0)).mul_left _

variable (M : ℕ) [NeZero M]

def readout (j : ℕ) (t : ℝ) :=
  polyAxis0Defect G R t (4 * j) (2 ^ j * M) (fun _ ↦ 2 * (2 ^ j * M))

theorem wilson_matrix {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j) :
    |A t (2 ^ j * M) - readout M j t| ≤ matrixError M j := by
  refine (signed_cut hj ht (2 ^ j * M)).trans (le_of_eq ?_)
  unfold matrixError localError
  push_cast
  have e : Real.exp (j * (4 * Real.log 2)) = ((2 : ℝ) ^ j) ^ 4 := by
    rw [show (j : ℝ) * (4 * Real.log 2) = 4 * (j * Real.log 2) by ring,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
      Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [Real.exp_sub, e]
  field_simp
  ring

theorem retained_matrix (p : ℕ) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ j in atTop, ∀ t ∈ band j,
      |retained p q j (2 ^ j * M) t - readout M j t| ≤
        4 * tailCost M q j + matrixError M j := by
  filter_upwards [uniform_signed_error p M hq, eventually_ge_atTop 120] with j he hj
  intro t ht
  have hv : Even (2 ^ j * M) := by
    cases j with
    | zero => omega
    | succ i => exact ⟨2 ^ i * M, by ring⟩
  have h := (he t ht (2 ^ j * M) hv le_rfl).2.2
  rw [abs_sub_comm] at h
  exact (abs_sub_le _ _ _).trans (add_le_add h (wilson_matrix M hj ht))

open Aperanton.TraceRung
open Aperanton.BalabanSeamCancellation4D (normTrace_sub_one_le_exp polyAxis0Defect_le_two_mul)
open Aperanton.AxialHaarCancellationInTheSignedWilsonComparison4D
open Aperanton.SU2StapledNormalizer4D (peak chi)

private lemma peak_upper {t : ℝ} (ht : 0 ≤ t) : peak t ≤ 4 * t := by
  have hc : Continuous (linkWeight t) :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub (continuous_charPlaq G R)))
  have hl : ∀ g, Real.exp (-(4 * t)) ≤ linkWeight t g := by
    intro g
    have hb : |chi g| ≤ 2 := by simpa using abs_charPlaq_le_dim G R g
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hb).1 ht])
  have h := integral_mono (integrable_const _)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      (μ := probHaar G)) hl
  rwa [integral_const, probReal_univ, one_smul, link_integral,
    Real.exp_le_exp, neg_le_neg_iff] at h

private lemma local_half (j : ℕ) : localError j ≤ 1 / 2 := by
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr
    (sub_nonpos.mpr (le_trans
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by norm_num)) (by positivity))))
    (by norm_num)

/-- A bound on the first normalized moment of the finite transfer matrix.
The exponent is independent of the coupling and degree for j ≤ L. -/
theorem first_trace {j L : ℕ} [NeZero L] (hj : 120 ≤ j) (hL : j ≤ L)
    {t : ℝ} (ht : t ∈ band j) :
    normTrace G (fun _ ↦ 2 * L) R t (4 * j) 1 ≤ Real.exp (410 * (L : ℝ) ^ 3) := by
  let S := fun _ : Fin 3 ↦ 2 * L
  obtain ⟨ht₀, ht₁⟩ := band_bound hj ht
  have hax : exactAxis0Defect G R t 1 S ≤
      12 * Real.log 25 * (↑(2 * L) : ℝ) ^ 3 + 8 * peak t * (↑(2 * L) : ℝ) ^ 2 := by
    change exactAxis0Defect G su2F.rep t 1 S ≤ _
    rw [Aperanton.SignedWilson.axis_loss]
    simpa only [S, mul_one] using axial_difference (2 * L) ht₀
  have hlog : Real.log 25 ≤ 7 / 2 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 25) (by norm_num : (25 : ℝ) ≤ 2 ^ 5)
    rw [Real.log_pow] at h
    push_cast at h
    linarith only [h, Real.log_two_lt_d9]
  have ht' : peak t ≤ 3 / 5 * L := by
    have hle : (j : ℝ) ≤ L := by exact_mod_cast hL
    linarith only [peak_upper ht₀.le, ht₁, hle]
  have hcut := (abs_le.mp (axis_cut hj ht 1 L)).1
  have hpoly : polyAxis0Defect G R t (4 * j) 1 S ≤ 410 * (L : ℝ) ^ 3 := by
    push_cast at hax hcut
    unfold S at hax ⊢
    have hl : 0 ≤ (L : ℝ) ^ 3 := by positivity
    linarith only [hax, hcut, hl, mul_le_mul_of_nonneg_right hlog hl,
      mul_le_mul_of_nonneg_right ht' (sq_nonneg (L : ℝ)),
      mul_le_mul_of_nonneg_right (local_half j) hl]
  have h := normTrace_sub_one_le_exp G R ht₀.le S (4 * j) 1 one_pos
  change normTrace G S R t (4 * j) 1 ≤ _
  linarith only [h, Real.exp_le_exp.mpr hpoly]

/-- Suppress the entire tail below the indicated relative eigenvalue,
with no cardinality factor from the polynomial mode alphabet. -/
theorem trace_tail {j L : ℕ} [NeZero L] (hj : 120 ≤ j) (hL : j ≤ L)
    {t : ℝ} (ht : t ∈ band j) :
    let S := fun _ : Fin 3 ↦ 2 * L
    let r := fun i ↦ gramEig G S R t (4 * j) i / gramTopEig G S R t (4 * j)
    ∑ i ∈ univ.filter (fun i ↦ r i ≤ Real.exp (-512 * (L : ℝ) ^ 2)), r i ^ L ≤
      Real.exp (-40 * (L : ℝ) ^ 3) := by
  intro S r
  have hn : 0 < L := NeZero.pos L
  have hnn (i) : 0 ≤ r i := div_nonneg (gramEig_nonneg G S R t _ i)
    (gramTopEig_pos G R (band_bound hj ht).1.le S _).le
  have hf : ∑ i, r i ≤ Real.exp (410 * (L : ℝ) ^ 3) := by
    have h := first_trace hj hL ht
    rw [normTrace_eq_sum] at h
    simpa only [pow_one] using h
  let c := Real.exp (-512 * (L : ℝ) ^ 2)
  have hc : 0 ≤ c := (Real.exp_pos _).le
  calc
    _ ≤ ∑ i ∈ univ.filter (fun i ↦ r i ≤ c), r i * c ^ (L - 1) := by
      refine sum_le_sum fun i hi ↦ ?_
      have hp : r i ≤ c := (mem_filter.mp hi).2
      rw [show r i ^ L = r i * r i ^ (L - 1) by rw [← pow_succ', Nat.sub_add_cancel hn]]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hnn i) hp _) (hnn i)
    _ ≤ Real.exp (410 * (L : ℝ) ^ 3) * c ^ (L - 1) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) (fun i _ _ ↦ hnn i)).trans hf) (pow_nonneg hc _)
    _ ≤ _ := by
      unfold c
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, Nat.cast_sub hn, Nat.cast_one]
      have hl : (120 : ℝ) ≤ L := by exact_mod_cast hj.trans hL
      linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (L : ℝ)), sq_nonneg (L : ℝ)]

/-- The normalized trace with the tail in trace_tail omitted.
Keep every eigenvalue in the interval, with its multiplicity. -/
def lowTrace (j : ℕ) (t : ℝ) :=
  let L := 2 ^ j * M
  let S := fun _ : Fin 3 ↦ 2 * L
  let r := fun i ↦ gramEig G S R t (4 * j) i / gramTopEig G S R t (4 * j)
  ∑ i ∈ univ.filter (fun i ↦ ¬ r i ≤ Real.exp (-512 * (L : ℝ) ^ 2)), r i ^ L

theorem trace_window {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j) :
    lowTrace M j t ≤ Real.exp (readout M j t) ∧
    readout M j t ≤ 2 * (lowTrace M j t - 1) + 2 * Real.exp (j * (-1 : ℝ)) := by
  let L := 2 ^ j * M
  let S := fun _ : Fin 3 ↦ 2 * L
  let r := fun i ↦ gramEig G S R t (4 * j) i / gramTopEig G S R t (4 * j)
  let T := normTrace G S R t (4 * j)
  have ht₀ := (band_bound hj ht).1.le
  have hL : j ≤ L := Nat.lt_two_pow_self.le.trans
    (Nat.le_mul_of_pos_right _ (NeZero.pos M))
  let P := fun i ↦ r i ≤ Real.exp (-512 * (L : ℝ) ^ 2)
  have hsplit : T L = (∑ i ∈ univ.filter P, r i ^ L) + lowTrace M j t := by
    unfold T
    rw [normTrace_eq_sum]
    exact (sum_filter_add_sum_filter_not univ P (fun i ↦ r i ^ L)).symm
  have hsmall : ∑ i ∈ univ.filter P, r i ^ L ≤ Real.exp (j * (-1 : ℝ)) := by
    refine (trace_tail hj hL ht).trans (Real.exp_le_exp.mpr ?_)
    have hl : (j : ℝ) ≤ L := by exact_mod_cast hL
    have hb : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
    have hc : (L : ℝ) ≤ (L : ℝ) ^ 3 := le_self_pow₀ hb (by decide)
    linarith only [hl, hc, hb]
  have hpos : 0 ≤ ∑ i ∈ univ.filter P, r i ^ L :=
    sum_nonneg fun i _ ↦ pow_nonneg (div_nonneg (gramEig_nonneg G S R t _ i)
      (gramTopEig_pos G R ht₀ S _).le) _
  have hi : T L - 1 ≤ Real.exp (readout M j t) - 1 :=
    normTrace_sub_one_le_exp G R ht₀ S (4 * j) L (NeZero.pos L)
  have hu : readout M j t ≤ 2 * (T L - 1) :=
    polyAxis0Defect_le_two_mul G R ht₀ S (4 * j) L (NeZero.pos L)
  constructor
  · linarith only [hi, hsplit, hpos]
  · linarith only [hu, hsplit, hsmall]

/-- Uniform one-sided estimate for the actual retained comparison.
The error is summable for every fixed base side M and q > 0. -/
theorem retained_low (p : ℕ) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ j in atTop, ∀ t ∈ band j,
      retained p q j (2 ^ j * M) t ≤ 2 * (lowTrace M j t - 1) +
        (4 * tailCost M q j + matrixError M j + 2 * Real.exp (j * (-1 : ℝ))) := by
  filter_upwards [retained_matrix M p hq, eventually_ge_atTop 120] with j he hj
  intro t ht
  linarith only [(abs_le.mp (he t ht)).2, (trace_window M hj ht).2]

theorem retained_of_low (p : ℕ) {q : ℝ} (hq : 0 < q)
    (h : ∀ᶠ j in atTop, ∃ t ∈ band j, lowTrace M j t ≤ 1 + 1 / 94) :
    ∀ᶠ j in atTop, ∃ t ∈ band j, retained p q j (2 ^ j * M) t ≤ 1 / 46 := by
  have hs : Summable (fun j : ℕ ↦ 4 * tailCost M q j + matrixError M j +
      2 * Real.exp (j * (-1 : ℝ))) :=
    (((tailCost_summable M hq).mul_left 4).add (matrixError_summable M)).add
      ((Real.summable_exp_nat_mul_iff.mpr (by norm_num : (-1 : ℝ) < 0)).mul_left _)
  filter_upwards [h, retained_low M p hq, hs.tendsto_atTop_zero.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2162))] with j hj he hδ
  obtain ⟨t, ht, hl⟩ := hj
  exact ⟨t, ht, by linarith only [he t ht, hl, hδ]⟩

theorem wall1_of_low
    (h : ∀ᶠ j in atTop, ∃ t ∈ band j, lowTrace M j t ≤ 1 + 1 / 94) :
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D (swapDefect4D G su2F.wilsonPlaq)
      (faithfulOneLoopSlope su2F) :=
  wall1_of_retained 0 (show (0 : ℝ) < 1 by norm_num) M (retained_of_low M 0 one_pos h)

/-- The finite trace condition is equivalent to the fixed-box interval
criterion, allowing the base multiplier to be chosen once. -/
theorem fixedBoxes_iff_low :
    fixedBoxes ↔ ∃ B : ℕ, ∃ _hB : NeZero B,
      ∀ᶠ j in atTop, ∃ t ∈ band j, lowTrace B j t ≤ 1 + 1 / 94 := by
  constructor
  · intro hf
    obtain ⟨B, hB, hb⟩ := (retained_small 0 one_pos hf
      (show (0 : ℝ) < 1 / 400 by norm_num)).exists
    refine ⟨B, hB, ?_⟩
    have hs := ((tailCost_summable B one_pos).mul_left 4).add (matrixError_summable B)
    filter_upwards [hb, retained_matrix B 0 one_pos, eventually_ge_atTop 120,
      hs.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 400))]
      with j hj he hj₀ hδ
    obtain ⟨t, ht, hr⟩ := hj
    have h : readout B j t ≤ 1 / 200 := by
      linarith only [(abs_le.mp hr).2, (abs_le.mp (he t ht)).1, hδ]
    refine ⟨t, ht, (trace_window B hj₀ ht).1.trans
      ((Real.exp_le_exp.mpr h).trans ?_)⟩
    have hx := Real.add_one_le_exp (-(1 / 200 : ℝ))
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at hx
    linarith only [hx]
  · rintro ⟨B, hB, hb⟩
    exact fixedBoxes_of_retained 0 one_pos B (retained_of_low B 0 one_pos hb)

end Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
