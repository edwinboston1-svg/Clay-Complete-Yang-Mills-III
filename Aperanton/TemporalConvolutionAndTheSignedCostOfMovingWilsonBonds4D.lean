import Aperanton.AxialHaarCancellationInTheSignedWilsonComparison4D
import Aperanton.BondMoveDecimation4D
import Aperanton.OneStepHaarConv
import Aperanton.HotOrbitAndSoftBlock4D
import Aperanton.NormalizationOfTwoPositiveDensitiesOnACommonSet4D

/-!
# The temporal convolution and the cost of moving spatial Wilson bonds

Start from all six normalized Wilson weights. Each time step convolves
the three temporal weights with themselves and squares the three spatial
weights. Track the increase of each log partition function separately.
The comparison after the moves and the signed difference of their costs
add up to the original Wilson comparison.
-/

noncomputable section

open MeasureTheory Filter Finset
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SU2StapledNormalizer4D (chi peak)
open Aperanton.BondMoveDecimation4D
open Aperanton.AxialHaarCancellationInTheSignedWilsonComparison4D (linkWeight link_integral)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
open Aperanton.LowerBoundForTheAdaptiveCouplingFromWilsonBoxesOnExplicitIntervals4D

namespace Aperanton.TemporalConvolutionAndTheSignedCostOfMovingWilsonBonds4D

local notation "G" => SU2Group
local notation "μ₀" => probHaar SU2Group

private lemma compact_int {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma hconv_one {f : G → ℝ} (hf : Continuous f) (hm : ∫ g, f g ∂μ₀ = 1) :
    ∫ g, hconv G f f g ∂μ₀ = 1 := by
  have hc : Continuous (Function.uncurry (fun x y : G ↦ f (x * y⁻¹) * f y)) :=
    (hf.comp (continuous_fst.mul continuous_snd.inv)).mul (hf.comp continuous_snd)
  unfold hconv
  rw [integral_integral_swap (compact_int hc)]
  simp_rw [integral_mul_const, integral_mul_right_eq_self, hm, one_mul]
  exact hm

/-- A lower bound on a normalized one-link density squares its missing
mass on convolution, with the same gain on the upper deviation. -/
theorem haar_gain {f : G → ℝ} (hf : Continuous f) (hm : ∫ g, f g ∂μ₀ = 1)
    {a b : ℝ} (hlo : ∀ g, 1 - a ≤ f g) (hhi : ∀ g, f g ≤ 1 + b) (x : G) :
    1 - a ^ 2 ≤ hconv G f f x ∧ hconv G f f x ≤ 1 + a * b := by
  let h := fun g ↦ f (x * g⁻¹)
  have hc : Continuous h := hf.comp (continuous_const.mul continuous_inv)
  have hh : ∫ g, h g ∂μ₀ = 1 := by
    unfold h
    rw [integral_inv_eq_self (fun y ↦ f (x * y)) μ₀, integral_mul_left_eq_self, hm]
  have he : ∫ g, (h g - 1) * (f g - (1 - a)) ∂μ₀ = hconv G f f x - 1 := by
    have he' (g : G) : (h g - 1) * (f g - (1 - a)) =
        h g * f g - h g * (1 - a) - f g + (1 - a) := by ring
    have hi : Integrable (fun g ↦ h g * f g - h g * (1 - a)) μ₀ :=
      compact_int ((hc.mul hf).sub (hc.mul continuous_const))
    have hi' : Integrable (fun g ↦ h g * f g - h g * (1 - a) - f g) μ₀ :=
      hi.sub (compact_int hf)
    have hi₁ : Integrable (fun g ↦ h g * f g) μ₀ := compact_int (hc.mul hf)
    have hi₂ : Integrable (fun g ↦ h g * (1 - a)) μ₀ :=
      compact_int (hc.mul continuous_const)
    simp_rw [he']
    rw [integral_add hi' (integrable_const _),
      integral_sub hi (compact_int hf),
      integral_sub hi₁ hi₂,
      integral_mul_const, hh, hm, integral_const, probReal_univ, one_smul]
    change hconv G f f x - _ - _ + _ = _
    ring
  have hbound (c : ℝ) :
      ∫ g, c * (f g - (1 - a)) ∂μ₀ = c * a := by
    rw [integral_const_mul, integral_sub (compact_int hf) (integrable_const _), hm,
      integral_const, probReal_univ, one_smul]
    ring
  have hi (c : ℝ) : Integrable (fun g ↦ c * (f g - (1 - a))) μ₀ :=
    compact_int (continuous_const.mul (hf.sub continuous_const))
  have hj : Integrable (fun g ↦ (h g - 1) * (f g - (1 - a))) μ₀ :=
    compact_int ((hc.sub continuous_const).mul (hf.sub continuous_const))
  have hl := integral_mono (hi (-a)) hj fun g ↦ mul_le_mul_of_nonneg_right
    (show -a ≤ h g - 1 by unfold h; linarith only [hlo (x * g⁻¹)]) (sub_nonneg.mpr (hlo g))
  have hu := integral_mono hj (hi b) fun g ↦ mul_le_mul_of_nonneg_right
    (show h g - 1 ≤ b by unfold h; linarith only [hhi (x * g⁻¹)]) (sub_nonneg.mpr (hlo g))
  rw [he, hbound] at hl hu
  constructor <;> linarith only [hl, hu]

def moved (t : ℝ) : ℕ → Plane4 → G → ℝ
  | 0 => fun _ g ↦ Real.exp (peak t) * linkWeight t g
  | k + 1 => step0 G (moved t k)

private lemma cchi : Continuous chi := continuous_charPlaq G su2FundRep

theorem moved_cont (t : ℝ) (k : ℕ) : ∀ p, Continuous (moved t k p) := by
  induction k with
  | zero =>
    intro p
    exact continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub cchi)))
  | succ k ih => exact continuous_step0 G ih

theorem moved_nn (t : ℝ) (k : ℕ) : ∀ p g, 0 ≤ moved t k p g := by
  induction k with
  | zero => intro p g; unfold moved linkWeight; positivity
  | succ k ih => exact step0_nonneg G ih

theorem moved_class (t : ℝ) (k : ℕ) :
    ∀ p g u, moved t k p (g * u * g⁻¹) = moved t k p u := by
  induction k with
  | zero =>
    intro p g u
    simp only [moved, linkWeight, chi, charPlaq_conj G su2FundRep]
  | succ k ih => exact step0_conj G ih

theorem temporal_one (t : ℝ) (k : ℕ) (i : Fin 3) :
    ∫ g, moved t k (tempPlane i) g ∂μ₀ = 1 := by
  induction k with
  | zero => rw [moved, integral_const_mul, link_integral, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero]
  | succ k ih =>
    rw [moved, step0_tempPlane]
    exact hconv_one (moved_cont _ _ _) ih


open Aperanton.SU2HotWitness (Dmat Dmat_entry00 Dmat_entry10 su2_mul_entry00
  su2_mul_entry10 rho rho_mul_Dmat_inv rho_eq rho_nonneg)
open Aperanton.HotOrbitAndSoftBlock4D (su2_conj_Dmat_arccos)

private lemma diag_add (a b : ℝ) : Dmat (a + b) = Dmat a * Dmat b := by
  rw [su2_eq_iff_col0]
  simp only [su2_mul_entry00, Dmat_entry00, Dmat_entry10, su2_mul_entry10, Complex.ofReal_add,
    add_mul, Complex.exp_add, mul_zero, zero_mul, add_zero, sub_zero, and_self]

private lemma diag_neg (a : ℝ) : Dmat (-a) = (Dmat a)⁻¹ := by
  rw [su2_eq_iff_col0, Dmat_entry10, Aperanton.SU2HotWitness.Dmat_inv_entry10,
    Dmat_entry00, Aperanton.SU2HotWitness.Dmat_inv_entry00]
  simp [← Complex.exp_conj]

private lemma rho_shift (a : ℝ) (x : G) :
    rho (Dmat a * x) + rho (Dmat (-a) * x) ≤ 2 * rho x + 2 * a ^ 2 := by
  have hc (b : ℝ) : rho (Dmat b * x) = rho (x * (Dmat (-b))⁻¹) := by
    rw [diag_neg, inv_inv]
    have h := charPlaq_conj G su2FundRep (Dmat b) (x * Dmat b)
    rw [← mul_assoc, mul_assoc (_ * _), mul_inv_cancel, mul_one] at h
    exact congrArg (fun r : ℝ ↦ 2 - r) h
  rw [hc, hc, rho_mul_Dmat_inv, rho_mul_Dmat_inv, neg_neg, Real.sin_neg, Real.cos_neg, rho_eq]
  have h := rho_nonneg x
  rw [rho_eq] at h
  linarith only [Real.one_sub_sq_div_two_le_cos (x := a),
    mul_nonneg h (sub_nonneg.mpr (Real.cos_le_one a))]

private lemma integral_middle {f h b : G → ℝ}
    (hf : Continuous f) (hh : Continuous h) (hb : Continuous b)
    (h₁ : ∀ x, 0 ≤ f x) (h₂ : ∀ x, 0 ≤ h x) (h₃ : ∀ x, 0 ≤ b x)
    (he : ∀ x, b x ^ 2 ≤ f x * h x) :
    (∫ x, b x ∂μ₀) ^ 2 ≤ (∫ x, f x ∂μ₀) * ∫ x, h x ∂μ₀ := by
  have ha : ∀ x, b x ≤ Real.sqrt (f x) * Real.sqrt (h x) := by
    intro x
    rw [← Real.sqrt_mul (h₁ x)]
    exact (Real.le_sqrt (h₃ x) (mul_nonneg (h₁ x) (h₂ x))).mpr (he x)
  have hi := integral_mono (μ := μ₀) (compact_int hb)
    (compact_int (hf.sqrt.mul hh.sqrt)) ha
  refine (pow_le_pow_left₀ (integral_nonneg h₃) hi 2).trans ?_
  have hc := Aperanton.OneStep4D.integral_mul_sq_le hf.sqrt hh.sqrt
  simpa only [Pi.mul_apply, Function.comp_apply, Real.mul_self_sqrt (h₁ _),
    Real.mul_self_sqrt (h₂ _)]
    using hc

private def shifted (f : G → ℝ) (x : G) (b : ℝ) (y : G) :=
  f (Dmat b * (x * y⁻¹)) * f (Dmat b * y)

private lemma shift_conv {f : G → ℝ} (hc : ∀ a u, f (a * u * a⁻¹) = f u)
    (x : G) (b : ℝ) :
    hconv G f f (Dmat (b + b) * x) = ∫ y, shifted f x b y ∂μ₀ := by
  unfold hconv
  rw [← integral_mul_left_eq_self (μ := μ₀)
    (fun y ↦ f (Dmat (b + b) * x * y⁻¹) * f y) (Dmat b)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  have he : Dmat (b + b) * x * (Dmat b * y)⁻¹ =
      Dmat b * (Dmat b * (x * y⁻¹)) * (Dmat b)⁻¹ := by rw [diag_add]; group
  simp only [he, hc, shifted]

/-- The logarithmic midpoint inequality divides its quadratic cost by two
at every temporal convolution. It is uniform in the group element x. -/
theorem midpoint {t : ℝ} (ht : 0 ≤ t) (i : Fin 3) (k : ℕ) (x : G) (a : ℝ) :
    let f := moved t k (tempPlane i)
    (Real.exp (-(t * a ^ 2 / 2 ^ k)) * f x) ^ 2 ≤
      f (Dmat a * x) * f (Dmat (-a) * x) := by
  induction k generalizing x a with
  | zero =>
    simp only [moved, linkWeight, pow_zero, div_one, sq, ← Real.exp_add,
      Real.exp_le_exp]
    have he := mul_le_mul_of_nonneg_left (rho_shift a x) ht
    unfold rho at he
    unfold chi
    linarith only [he]
  | succ k ih =>
    let f := moved t k (tempPlane i)
    let u := Real.exp (-(t * (a / 2) ^ 2 / 2 ^ k))
    have he : Real.exp (-(t * a ^ 2 / 2 ^ (k + 1))) = u * u := by
      unfold u
      rw [← Real.exp_add, pow_succ]
      congr 1
      ring
    have hc : Continuous f := moved_cont _ _ _
    have hp : ∀ y, 0 ≤ f y := moved_nn _ _ _
    have hs (b : ℝ) : Continuous (shifted f x b) :=
      (hc.comp (continuous_const.mul (continuous_const.mul continuous_inv))).mul
        (hc.comp (continuous_const.mul continuous_id'))
    have pos (b : ℝ) (y : G) : 0 ≤ shifted f x b y := mul_nonneg (hp _) (hp _)
    have heq (b : ℝ) : hconv G f f (Dmat b * x) = ∫ y, shifted f x (b / 2) y ∂μ₀ := by
      simpa only [add_halves] using shift_conv (moved_class t k (tempPlane i)) x (b / 2)
    change (Real.exp _ * hconv G f f x) ^ 2 ≤ hconv G f f _ * hconv G f f _
    rw [heq, heq, he]
    unfold hconv
    rw [← integral_const_mul]
    refine integral_middle (hs _) (hs _)
      (continuous_const.mul ((hc.comp (continuous_const.mul continuous_inv)).mul hc))
      (pos _) (pos _) (fun y ↦ mul_nonneg (mul_self_nonneg u) (mul_nonneg (hp _) (hp _))) ?_
    intro y
    dsimp only [shifted]
    rw [neg_div]
    calc
      _ = (u * f (x * y⁻¹)) ^ 2 * (u * f y) ^ 2 := by ring
      _ ≤ _ := by
        have h := mul_le_mul (ih (x * y⁻¹) (a / 2)) (ih y (a / 2)) (sq_nonneg _)
          (mul_nonneg (hp _) (hp _))
        refine h.trans_eq ?_
        change (f _ * f _) * (f _ * f _) = _
        ring

theorem temporal_half {t : ℝ} (ht : 0 ≤ t) (i : Fin 3) {k : ℕ}
    (hk : 128 * t ≤ (2 : ℝ) ^ k) (z : G) :
    1 / 2 ≤ moved t k (tempPlane i) z ∧ moved t k (tempPlane i) z ≤ 2 := by
  let f := moved t k (tempPlane i)
  have hc : Continuous f := moved_cont _ _ _
  have hp : ∀ y, 0 ≤ f y := moved_nn _ _ _
  have hm : ∫ x, f x ∂μ₀ = 1 := temporal_one _ _ _
  obtain ⟨x, -, hm₁⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  have hmax : ∀ y, f y ≤ f x := fun y ↦ hm₁ (Set.mem_univ y)
  have h₁ := integral_mono (μ := μ₀) (compact_int hc) (integrable_const _) hmax
  rw [hm, integral_const, probReal_univ, one_smul] at h₁
  have hlow (y : G) : f x / 2 ≤ f y := by
    let a := Real.arccos (chi (y * x⁻¹) / 2)
    obtain ⟨v, hv⟩ := su2_conj_Dmat_arccos (y * x⁻¹)
    change v⁻¹ * (y * x⁻¹) * v = Dmat a at hv
    have hvf (u : G) : f (v⁻¹ * u * v) = f u := by
      simpa only [inv_inv] using moved_class t k (tempPlane i) v⁻¹ u
    have hm' := midpoint ht i k (v⁻¹ * x * v) a
    have he : Dmat a * (v⁻¹ * x * v) = v⁻¹ * y * v := by rw [← hv]; group
    change (Real.exp _ * f _) ^ 2 ≤ f _ * f _ at hm'
    rw [he, hvf, hvf] at hm'
    have ha : a ^ 2 ≤ 16 := by
      have hx : a ≤ 4 := (Real.arccos_le_pi _).trans Real.pi_le_four
      nlinarith only [hx, show 0 ≤ a from Real.arccos_nonneg _]
    have h₀ : t * a ^ 2 / 2 ^ k ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)]
      linarith only [mul_le_mul_of_nonneg_left ha ht, hk]
    have hex : 7 / 8 ≤ Real.exp (-(t * a ^ 2 / 2 ^ k)) := by
      linarith only [h₀, Real.add_one_le_exp (-(t * a ^ 2 / 2 ^ k))]
    have h₃ := (pow_le_pow_left₀ (by have := hp x; positivity : 0 ≤ 7 / 8 * f x)
      (mul_le_mul_of_nonneg_right hex (hp x)) 2).trans
        (hm'.trans (mul_le_mul_of_nonneg_left (hmax _) (hp y)))
    apply le_of_mul_le_mul_right _ (show 0 < f x by linarith)
    linarith only [h₃, sq_nonneg (f x)]
  have h₂ := integral_mono (μ := μ₀) (integrable_const _) (compact_int hc) hlow
  rw [hm, integral_const, probReal_univ, one_smul] at h₂
  change 1 / 2 ≤ f z ∧ f z ≤ 2
  constructor <;> linarith only [hlow z, hmax z, h₁, h₂]

theorem temporal_decay {t : ℝ} (ht : 0 ≤ t) (i : Fin 3) {a : ℕ}
    (ha : 128 * t ≤ (2 : ℝ) ^ a) (b : ℕ) (x : G) :
    let d := (1 / 2 : ℝ) ^ (2 ^ b)
    1 - d ≤ moved t (a + b) (tempPlane i) x ∧
      moved t (a + b) (tempPlane i) x ≤ 1 + d * 2 := by
  induction b generalizing x with
  | zero =>
    norm_num
    simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using temporal_half ht i ha x
  | succ b ih =>
    have h := haar_gain (moved_cont t (a + b) (tempPlane i)) (temporal_one t _ i)
      (fun g ↦ (ih g).1) (fun g ↦ (ih g).2) x
    dsimp only
    rw [← Nat.add_assoc, moved, step0_tempPlane, pow_succ, pow_mul]
    rw [← mul_assoc ((1 / 2 : ℝ) ^ (2 ^ b)), ← sq] at h
    exact h

open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)
open Aperanton.ColdOrbitOfTheWilsonComparison4D
open Aperanton.ColdWindowOfSU2UpTo187ThousandthsInAFixedGaugeOfTheKeptLinks4D

private lemma band_top {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : t ∈ band j) :
    t ≤ 2 * (j : ℝ) := by
  have hc := faithfulOneLoopSlope_pos su2F
  have hs := faithfulOneLoopSlope_le_window su2F rfl
  have ha : 0 < speed := mul_pos hc (Real.log_pos (by norm_num))
  have hu : speed ≤ 13 / 100 := by
    unfold speed
    linarith only [hc, hs, mul_lt_mul_of_pos_left Real.log_two_lt_d9 hc]
  have step (i : ℕ) : target (reference i) ≤ reference i + 1 / 2 := by
    have hr : logWeight ≤ reference i := by
      unfold logWeight
      linarith only [hc, reference_floor i]
    have h : speed * logWeight / reference i ≤ speed :=
      (div_le_iff₀ (reference_pos i)).mpr (mul_le_mul_of_nonneg_left hr ha.le)
    rw [target_eq]
    linarith only [h, hu]
  have h (i : ℕ) : reference i ≤ 1 + 1 / 2 * (i : ℝ) := by
    induction i with
    | zero => norm_num [reference]
    | succ i ih =>
      rw [Nat.cast_succ]
      linarith only [ih, step i, interval_strict i]
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  linarith only [hj', ht.2, step j, h j]

def tol (j : ℕ) := Real.exp (-6 * j)

/-- Once a temporal bond spans at least 8192 j² original slices, the bound
is uniform in the group element, the time direction plane and the coupling. -/
theorem temporal_flat {j k : ℕ} (hj : 1 ≤ j) (hk : 8192 * j ^ 2 ≤ 2 ^ k)
    {t : ℝ} (ht : t ∈ band j) (i : Fin 3) (x : G) :
    |moved t k (tempPlane i) x - 1| ≤ tol j := by
  let a := Nat.log 2 (512 * j)
  have ha : 2 ^ a ≤ 512 * j := Nat.pow_log_le_self _ (by omega)
  have ha' : 512 * j < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at ha'
  have h₁ : 128 * t ≤ (2 : ℝ) ^ a := by
    have hh : 256 * (j : ℝ) ≤ 2 ^ a := by
      exact_mod_cast (show 256 * j ≤ 2 ^ a by omega)
    linarith only [hh, band_top hj ht]
  have h₂ : 2 ^ a * (16 * j) ≤ 2 ^ k := by
    calc
      _ ≤ 512 * j * (16 * j) := Nat.mul_le_mul_right _ ha
      _ = 8192 * j ^ 2 := by ring
      _ ≤ _ := hk
  have hak : a ≤ k := by
    have hl : 2 ^ a ≤ 2 ^ k :=
      (Nat.le_mul_of_pos_right _ (by omega : 0 < 16 * j)).trans h₂
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hl
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hak
  rw [pow_add] at h₂
  have hb : 16 * (j : ℝ) ≤ 2 ^ b := by
    exact_mod_cast le_of_mul_le_mul_left h₂ (by positivity : (0 : ℕ) < 2 ^ a)
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have he : (1 / 2 : ℝ) ^ (2 ^ b) * 2 ≤ tol j := by
    have e : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    have e' : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    rw [e, ← Real.exp_nat_mul]
    conv_lhs => rhs; rw [e']
    rw [← Real.exp_add, tol, Real.exp_le_exp]
    push_cast
    linarith only [hb, hj', Real.log_two_lt_d9, mul_le_mul_of_nonneg_left
      Real.log_two_gt_d9.le (by positivity : (0 : ℝ) ≤ 2 ^ b)]
  have h := temporal_decay ((reference_pos _).trans_le ht.1).le i h₁ b x
  dsimp only at h
  rw [abs_le]
  constructor <;> linarith only [he, h.1, h.2,
    show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 ^ b) by positivity]

variable (S : Fin 3 → ℕ) [∀ i, NeZero (S i)]

def total (t : ℝ) (k m : ℕ) [NeZero m] :=
  planePartition4D G (moved t k) (cons4 m S)

theorem total_mono (t : ℝ) (k m : ℕ) [NeZero m] :
    total S t k (2 * m) ≤ total S t (k + 1) m :=
  planePartition4D_axis0_step G m (moved_cont t k)
    (fun i ↦ moved_nn t k (tempPlane i)) (fun i ↦ moved_class t k (tempPlane i))

theorem start (t : ℝ) (m : ℕ) [NeZero m] :
    total S t 0 m =
      Real.exp (peak t - 2 * t) ^ Fintype.card (Plaquette4D (cons4 m S)) *
        wilsonPartition4D G chi t (cons4 m S) := by
  have he (g : G) : moved t 0 (tempPlane 0) g =
      Real.exp (peak t - 2 * t) * Real.exp (t * chi g) := by
    simp only [moved, linkWeight, ← Real.exp_add]
    congr 1
    ring
  have ha (p : Plane4) (g : G) : moved t 0 p g =
      Real.exp (peak t - 2 * t) * Real.exp (t * chi g) := he g
  rw [total, wilsonPartition4D_eq_planePartition4D, planePartition4D, planePartition4D,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
  simp only [planeBoltzmann4D, ha, prod_mul_distrib, prod_const, card_univ]

theorem total_pos (t : ℝ) (k m : ℕ) [NeZero m] :
    0 < total S t k m := by
  induction k generalizing m with
  | zero =>
    rw [start]
    exact mul_pos (pow_pos (Real.exp_pos _) _) (wilsonPartition4D_pos G cchi _ _)
  | succ k ih => exact (ih (2 * m)).trans_le (total_mono S t k m)

def toll (t : ℝ) (k m : ℕ) [NeZero m] :=
  Real.log (total S t (k + 1) m) - Real.log (total S t k (2 * m))

theorem toll_nn (t : ℝ) (k m : ℕ) [NeZero m] : 0 ≤ toll S t k m :=
  sub_nonneg.mpr (Real.log_le_log (total_pos S t k _) (total_mono S t k m))

def costs (t : ℝ) : ℕ → (m : ℕ) → [NeZero m] → ℝ
  | 0, _, _ => 0
  | k + 1, m, _ => costs t k (2 * m) + toll S t k m

theorem costs_nn (t : ℝ) (k m : ℕ) [NeZero m] : 0 ≤ costs S t k m := by
  induction k generalizing m with
  | zero => exact le_rfl
  | succ k ih => exact add_nonneg (ih _) (toll_nn S t k m)

theorem telescope (t : ℝ) (k m : ℕ) [NeZero m] :
    Real.log (total S t k m) = Real.log (total S t 0 (2 ^ k * m)) + costs S t k m := by
  induction k generalizing m with
  | zero => simp [costs]
  | succ k ih =>
    have hi := ih (2 * m)
    simp only [costs, toll, pow_succ, mul_assoc]
    linarith only [hi]

def signedCost (t : ℝ) (k m : ℕ) [NeZero m] :=
  costs S t k (2 * m) - 2 * costs S t k m

def endComparison (t : ℝ) (k m : ℕ) [NeZero m] :=
  2 * Real.log (total S t k m) - Real.log (total S t k (2 * m))

private lemma start_log (t : ℝ) (m : ℕ) [NeZero m] :
    Real.log (total S t 0 m) =
      6 * (m : ℝ) * (∏ i, (S i : ℝ)) * (peak t - 2 * t) +
        Real.log (wilsonPartition4D G chi t (cons4 m S)) := by
  rw [start, Real.log_mul (by positivity) (wilsonPartition4D_pos G cchi _ _).ne',
    Real.log_pow, Real.log_exp, card_plaquette4D, Fin.prod_univ_succ]
  simp only [cons4_zero, cons4_succ]
  push_cast
  ring

theorem signed_identity {t : ℝ} (ht : 0 ≤ t) (k m : ℕ) [NeZero m] :
    let L := 2 ^ k * m
    let P := fun _ : Fin 3 ↦ 2 * L
    swapDefect4D G chi t L = endComparison P t k m + signedCost P t k m := by
  intro L P
  have he : 2 ^ k * (2 * m) = 2 * L := by unfold L; ring
  have hh := telescope P t k m
  have hf := telescope P t k (2 * m)
  simp only [he] at hf
  rw [start_log] at hh hf
  change Real.log (total P t k m) =
    6 * (L : ℝ) * (∏ i, (P i : ℝ)) * (peak t - 2 * t) +
      Real.log (wilsonPartition4D G chi t (cons4 L P)) + costs P t k m at hh
  rw [swapDefect4D_of_nonneg G _ ht (NeZero.pos L)]
  simp only [boxHalf4D_eq_cons4, boxFull4D_eq_cons4]
  unfold endComparison signedCost
  push_cast at hf
  linarith only [hh, hf]

private def eraseTime (w : Plane4 → G → ℝ) : Plane4 → G → ℝ :=
  fun p ↦ if p.1.1 = 0 then fun _ ↦ 1 else w p

private lemma erased_mass (w : Plane4 → G → ℝ) (m : ℕ) [NeZero m] :
    planePartition4D G (eraseTime w) (cons4 m S) =
      (∫ U, spatW G w U ∂sliceHaar3D G S) ^ m := by
  have ht (i : Fin 3) : eraseTime w (tempPlane i) = fun _ ↦ 1 := by
    have h : (tempPlane i).1.1 = 0 := rfl
    simp [eraseTime, h]
  have hs (i : Plane3) : eraseTime w (spatPlane i) = w (spatPlane i) := by
    have hi : (spatPlane i).1.1 ≠ 0 := Fin.succ_ne_zero _
    simp [eraseTime, hi]
  have hw : spatW G (Ms := S) (eraseTime w) = spatW G w := by
    funext U
    simp only [spatW, hs]
  rw [planePartition4D_slice]
  simp only [tempW, ht, prod_const_one, one_mul, hw]
  rw [integral_fun_snd (fun U : ZMod m → Link3D S → G ↦ ∏ i, spatW G w (U i)),
    probReal_univ, one_smul, integral_fintype_prod_eq_prod
      (fun (_ : ZMod m) ↦ spatW G (Ms := S) w), prod_const, card_univ, ZMod.card]

private lemma compare {u v : Plane4 → G → ℝ} {c : ℝ}
    (hu : ∀ p, Continuous (u p)) (hv : ∀ p, Continuous (v p))
    (hp : ∀ p g, 0 ≤ u p g) (h : ∀ p g, u p g ≤ Real.exp c * v p g)
    (m : ℕ) [NeZero m] (hz : 0 < planePartition4D G u (cons4 m S)) :
    0 < planePartition4D G v (cons4 m S) ∧
    Real.log (planePartition4D G u (cons4 m S)) ≤
      6 * (m : ℝ) * (∏ i, (S i : ℝ)) * c + Real.log (planePartition4D G v (cons4 m S)) := by
  have hh := planePartition4D_mono G hu
    (fun p ↦ show Continuous (fun g ↦ Real.exp c * v p g) from continuous_const.mul (hv p))
    hp h (cons4 m S)
  have he : planePartition4D G (fun p g ↦ Real.exp c * v p g) (cons4 m S) =
      Real.exp c ^ Fintype.card (Plaquette4D (cons4 m S)) *
        planePartition4D G v (cons4 m S) := by
    rw [planePartition4D, planePartition4D, ← integral_const_mul]
    simp only [planeBoltzmann4D, prod_mul_distrib, prod_const, card_univ]
  rw [he] at hh
  have hz' := pos_of_mul_pos_right (hz.trans_le hh) (by positivity)
  refine ⟨hz', ?_⟩
  have hl := Real.log_le_log hz hh
  rw [Real.log_mul (by positivity) hz'.ne', Real.log_pow, Real.log_exp,
    card_plaquette4D, Fin.prod_univ_succ] at hl
  simp only [cons4_zero, cons4_succ] at hl
  push_cast at hl
  linarith only [hl]

private lemma tol_small {j : ℕ} (hj : 1 ≤ j) : tol j ≤ 1 / 2 := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h := Real.add_one_le_exp (6 * j)
  rw [tol, neg_mul, Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hj', h])

private lemma erase_compare {j k : ℕ} (hj : 1 ≤ j) (hk : 8192 * j ^ 2 ≤ 2 ^ k)
    {t : ℝ} (ht : t ∈ band j) (p : Plane4) (g : G) :
    moved t k p g ≤ Real.exp (2 * tol j) * eraseTime (moved t k) p g ∧
    eraseTime (moved t k) p g ≤ Real.exp (2 * tol j) * moved t k p g := by
  have hd : 0 < tol j := Real.exp_pos _
  obtain ⟨i | i, rfl⟩ := planeSplitEquiv.surjective p
  · have hh : (tempPlane i).1.1 = 0 := rfl
    change moved t k (tempPlane i) g ≤ Real.exp (2 * tol j) *
        eraseTime (moved t k) (tempPlane i) g ∧
      eraseTime (moved t k) (tempPlane i) g ≤ Real.exp (2 * tol j) * moved t k (tempPlane i) g
    simp only [eraseTime, hh, ↓reduceIte, mul_one]
    have ha := abs_le.mp (temporal_flat hj hk ht i g)
    constructor
    · linarith only [ha.2, hd, Real.add_one_le_exp (2 * tol j)]
    · rw [← div_le_iff₀' (Real.exp_pos _), one_div, ← Real.exp_neg]
      have h :=
        Aperanton.NormalizationOfTwoPositiveDensitiesOnACommonSet4D.neg_two_mul_le_log_one_sub
          hd.le (tol_small hj)
      have hx := (Real.le_log_iff_exp_le (by linarith only [tol_small hj] :
        0 < 1 - tol j)).mp h
      linarith only [hx, ha.1]
  · change moved t k (spatPlane i) g ≤ Real.exp (2 * tol j) *
        eraseTime (moved t k) (spatPlane i) g ∧
      eraseTime (moved t k) (spatPlane i) g ≤ Real.exp (2 * tol j) * moved t k (spatPlane i) g
    have h : (spatPlane i).1.1 ≠ 0 := Fin.succ_ne_zero _
    simp only [eraseTime, h, ↓reduceIte, and_self]
    exact le_mul_of_one_le_left (moved_nn _ _ _ _) (Real.one_le_exp_iff.mpr (by positivity))

theorem end_small {j k : ℕ} (hj : 1 ≤ j) (hk : 8192 * j ^ 2 ≤ 2 ^ k)
    {t : ℝ} (ht : t ∈ band j) (m : ℕ) [NeZero m] :
    |endComparison S t k m| ≤ 48 * (m : ℝ) * (∏ i, (S i : ℝ)) * tol j := by
  have hc : ∀ p, Continuous (eraseTime (moved t k) p) := by
    intro p
    unfold eraseTime
    split
    · exact continuous_const
    · exact moved_cont _ _ _
  have hp : ∀ p g, 0 ≤ eraseTime (moved t k) p g := by
    intro p g
    unfold eraseTime
    split
    · exact zero_le_one
    · exact moved_nn _ _ _ _
  have h (n : ℕ) [NeZero n] :
      |Real.log (total S t k n) - n * Real.log (∫ U, spatW G (moved t k) U ∂sliceHaar3D G S)| ≤
        6 * (n : ℝ) * (∏ i, (S i : ℝ)) * (2 * tol j) := by
    have hu := compare S (moved_cont t k) hc (moved_nn t k)
      (fun p g ↦ (erase_compare hj hk ht p g).1) n (total_pos S t k n)
    have hl := (compare S hc (moved_cont t k) hp
      (fun p g ↦ (erase_compare hj hk ht p g).2) n hu.1).2
    have hu' := hu.2
    rw [erased_mass, Real.log_pow] at hu' hl
    rw [total, abs_le]
    constructor <;> linarith only [hu', hl]
  have h₁ := abs_le.mp (h m)
  have h₂ := abs_le.mp (h (2 * m))
  push_cast at h₂
  rw [endComparison, abs_le]
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]

/-- On the original Wilson boxes the remainder after k moves is exponentially
small once the temporal length of a blocked link reaches 8192 j². This includes the spatial factors
at their full moved strength, however large they have become. -/
theorem wilson_cost_error {j k m M : ℕ} [NeZero m] (hj : 1 ≤ j)
    (hk : 8192 * j ^ 2 ≤ 2 ^ k) (hm : 2 ^ k * m = 2 ^ j * M) {t : ℝ} (ht : t ∈ band j) :
    let L := 2 ^ k * m
    |swapDefect4D G chi t L - signedCost (fun _ ↦ 2 * L) t k m| ≤
      384 * (M : ℝ) ^ 4 * Real.exp (j * (-2 : ℝ)) := by
  intro L
  let P := fun _ : Fin 3 ↦ 2 * L
  have hh := signed_identity ((reference_pos _).trans_le ht.1).le k m
  change swapDefect4D G chi t L = endComparison P t k m + signedCost P t k m at hh
  rw [hh, add_sub_cancel_right]
  refine (end_small P hj hk ht m).trans ?_
  have hml : m ≤ L := Nat.le_mul_of_pos_left m (by positivity)
  have he : (2 : ℝ) ^ (j * 4) * tol j ≤ Real.exp (j * (-2 : ℝ)) := by
    have hl := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) j)
    rw [tol, ← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul,
      ← Real.exp_add, Real.exp_le_exp]
    push_cast
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    linarith only [hl, Nat.cast_nonneg (α := ℝ) j]
  simp only [P, prod_const, card_univ, Fintype.card_fin]
  have hle : (m : ℝ) ≤ L := by exact_mod_cast hml
  have hd : 0 ≤ tol j := (Real.exp_pos _).le
  calc
    _ ≤ 48 * (L : ℝ) * (↑(2 * L) : ℝ) ^ 3 * tol j := by gcongr
    _ = 384 * (M : ℝ) ^ 4 * (2 ^ (j * 4) * tol j) := by
      unfold L
      rw [hm]
      push_cast
      rw [pow_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

def budget (M : ℕ) (q : ℝ) (j : ℕ) :=
  4 * tailCost M q j + 384 * (M : ℝ) ^ 4 * Real.exp (j * (-2 : ℝ))

theorem budget_summable (M : ℕ) {q : ℝ} (hq : 0 < q) : Summable (budget M q) :=
  ((tailCost_summable M hq).mul_left 4).add
    ((Real.summable_exp_nat_mul_iff.mpr (by norm_num : (-2 : ℝ) < 0)).mul_left _)

/-- The signed sum of the costs approximates the retained Wilson comparison
at the same coupling, with summable error uniform over the late time moves. -/
theorem retained_cost_error (p M : ℕ) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ j in atTop, ∀ t ∈ band j, ∀ k m : ℕ, ∀ [NeZero m], 8192 * j ^ 2 ≤ 2 ^ k →
      2 ^ k * m = 2 ^ j * M →
      |retained p q j (2 ^ k * m) t - signedCost (fun _ ↦ 2 * (2 ^ k * m)) t k m| ≤
        budget M q j := by
  filter_upwards [uniform_signed_error p M hq, eventually_ge_atTop 1] with j he hj
  intro t ht k m _ hk hm
  have hv : Even (2 ^ k * m) := by
    rw [hm]
    cases j with
    | zero => omega
    | succ i => exact ⟨2 ^ i * M, by ring⟩
  have h := (he t ht _ hv hm.le).2.2
  change |swapDefect4D G chi t (2 ^ k * m) - retained p q j (2 ^ k * m) t| ≤ _ at h
  rw [abs_sub_comm] at h
  exact (abs_sub_le _ _ _).trans (add_le_add h (wilson_cost_error hj hk hm ht))

/-- The whole signed cost accumulated between any two late stopping
depths is small, even though the two positive costs need not be small. -/
theorem late_moves {j k l m n M : ℕ} [NeZero m] [NeZero n] [NeZero M] (hj : 1 ≤ j)
    (hk : 8192 * j ^ 2 ≤ 2 ^ k) (hl : 8192 * j ^ 2 ≤ 2 ^ l)
    (hm : 2 ^ k * m = 2 ^ j * M) (hn : 2 ^ l * n = 2 ^ j * M) {t : ℝ} (ht : t ∈ band j) :
    let P := fun _ : Fin 3 ↦ 2 * (2 ^ j * M)
    |(costs P t l (2 * n) - costs P t k (2 * m)) -
      2 * (costs P t l n - costs P t k m)| ≤
      768 * (M : ℝ) ^ 4 * Real.exp (j * (-2 : ℝ)) := by
  intro P
  have h₁ := wilson_cost_error hj hk hm ht
  have h₂ := wilson_cost_error hj hl hn ht
  simp only [hm, signedCost, abs_le] at h₁
  simp only [hn, signedCost, abs_le] at h₂
  unfold P
  rw [abs_le]
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]

/-- A deterministic stopping depth, independent of the coupling, the side
multiplier and both parameters of the retained event. -/
def depth (j : ℕ) := Nat.log 2 (8192 * j ^ 2) + 1

theorem depth_bounds : ∀ᶠ j in atTop,
    depth j ≤ j ∧ 8192 * j ^ 2 ≤ 2 ^ depth j ∧ 2 ^ depth j ≤ 16384 * j ^ 2 := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)
  filter_upwards [eventually_ge_atTop 1, ht.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8192))] with j hj he
  have h : (j : ℝ) ^ 2 / 2 ^ j < 1 / 8192 := he
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)] at h
  have hl : 8192 * j ^ 2 < 2 ^ j := by
    rw [mul_comm, one_mul] at h
    exact_mod_cast h
  have hp : 8192 * j ^ 2 ≠ 0 := by positivity
  refine ⟨Nat.log_lt_of_lt_pow hp hl, (Nat.lt_pow_succ_log_self (by decide) _).le, ?_⟩
  rw [depth, pow_succ]
  linarith only [Nat.pow_log_le_self 2 hp]

def earlyCost (M : ℕ) [NeZero M] (j : ℕ) (t : ℝ) :=
  signedCost (fun _ ↦ 2 * (2 ^ j * M)) t (depth j) (2 ^ (j - depth j) * M)

/-- The comparison in the question, on the actual retained events, differs
from the signed cost of the first logarithmically many moves by a summable
amount. No derivative bound, assumed cold box or choice of β is needed. -/
theorem retained_early (p M : ℕ) [NeZero M] {q : ℝ} (hq : 0 < q) :
    ∀ᶠ j in atTop, ∀ t ∈ band j,
      |retained p q j (2 ^ j * M) t - earlyCost M j t| ≤ budget M q j := by
  filter_upwards [depth_bounds, retained_cost_error p M hq] with j hj he
  intro t ht
  have hm : 2 ^ depth j * (2 ^ (j - depth j) * M) = 2 ^ j * M := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hj.1]
  have h := he t ht _ _ hj.2.1 hm
  simpa only [hm, earlyCost] using h

theorem late_moves_at_depth (M : ℕ) [NeZero M] :
    ∀ᶠ j in atTop, ∀ t ∈ band j,
      |signedCost (fun _ ↦ 2 * (2 ^ j * M)) t j M - earlyCost M j t| ≤
        768 * (M : ℝ) ^ 4 * Real.exp (j * (-2 : ℝ)) := by
  filter_upwards [depth_bounds, eventually_ge_atTop 1] with j hj hj₀
  intro t ht
  have hm : 2 ^ depth j * (2 ^ (j - depth j) * M) = 2 ^ j * M := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hj.1]
  have hl := hj.2.1.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hj.1)
  have h := late_moves hj₀ hj.2.1 hl hm rfl ht
  dsimp only at h
  unfold earlyCost signedCost
  convert h using 2
  ring

end Aperanton.TemporalConvolutionAndTheSignedCostOfMovingWilsonBonds4D
