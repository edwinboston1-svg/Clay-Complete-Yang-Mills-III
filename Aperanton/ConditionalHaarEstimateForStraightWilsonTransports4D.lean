import Aperanton.TemporalConvolutionAndTheSignedCostOfMovingWilsonBonds4D
import Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
import Aperanton.WilsonTimeSymmetries4D
import Aperanton.PerfectDecimation
import Aperanton.Su2OneLinkSharpRow4D
import Aperanton.AntipodalBasedPolyakovCombAndTwistedSheetAnnihilation4D

/-!
# Conditional distributions of straight SU(2) Wilson transports

The six staples of a link need not point in the same direction. Move a rotation
through a noncommutative product using the conjugated rotation at the next link.
The quadratic cost halves when two equal lengths are joined. Once the conditional
density is within one half of Haar, subsequent doublings square the error.

All links off the chosen straight segment can be observed in the same signed
test. For a collection of disjoint segments the joint comparison holds for
every nonnegative continuous test of their ordered transports and the
exterior. Distinct segments are allowed to meet in plaquettes.
-/

noncomputable section

open MeasureTheory Filter Finset
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SU2StapledNormalizer4D (chi)
open Aperanton.SU2HotWitness (Dmat Dmat_entry00 Dmat_entry10 su2_mul_entry00 su2_mul_entry10)
open Aperanton.HotOrbitAndSoftBlock4D (su2_conj_Dmat_arccos)
open Aperanton.BondMoveDecimation4D
open Aperanton.TemporalConvolutionAndTheSignedCostOfMovingWilsonBonds4D (moved midpoint)
open Aperanton.AxialHaarCancellationInTheSignedWilsonComparison4D (linkWeight)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D (band_bound)

namespace Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D

local notation "G" => SU2Group
local notation "μ₀" => probHaar SU2Group

private lemma cInt {X : Type} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X]
    [BorelSpace X] {ν : Measure X} [IsFiniteMeasure ν] {f : X → ℝ}
    (hf : Continuous f) : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def rot (v : G) (a : ℝ) := v * Dmat a * v⁻¹

private lemma rot_half (v : G) (a : ℝ) : rot v a = rot v (a / 2) * rot v (a / 2) := by
  have h (b c : ℝ) : Dmat (b + c) = Dmat b * Dmat c := by
    rw [su2_eq_iff_col0]
    simp only [su2_mul_entry00, Dmat_entry00, Dmat_entry10, su2_mul_entry10, Complex.ofReal_add,
      add_mul, Complex.exp_add, mul_zero, zero_mul, add_zero, sub_zero, and_self]
  unfold rot
  rw [show Dmat a = Dmat (a / 2) * Dmat (a / 2) by rw [← h, add_halves]]
  group

structure Density (f : G → ℝ) : Prop where
  cont : Continuous f
  nn : ∀ x, 0 ≤ f x
  one : ∫ x, f x ∂μ₀ = 1

variable {f g : G → ℝ}

theorem mass_conv (hf : Density f) (hg : Density g) : Density (hconv G f g) := by
  refine ⟨continuous_hconv G hf.cont hg.cont, hconv_nonneg G hf.nn hg.nn, ?_⟩
  have hc : Continuous (Function.uncurry (fun x y : G ↦ f (x * y⁻¹) * g y)) :=
    (hf.cont.comp (continuous_fst.mul continuous_snd.inv)).mul (hg.cont.comp continuous_snd)
  unfold hconv
  rw [integral_integral_swap (cInt hc)]
  simp_rw [integral_mul_const, integral_mul_right_eq_self, hf.one, one_mul]
  exact hg.one

/-- The constant in the midpoint estimate includes the six plaquettes through each link. -/
def Curvature (t : ℝ) (k : ℕ) (w : G → ℝ) : Prop :=
  ∀ v x : G, ∀ a : ℝ, (Real.exp (-(6 * t * a ^ 2 / 2 ^ k)) * w x) ^ 2 ≤
    w (rot v a * x) * w (rot v (-a) * x)

private lemma mean_pair {h b : G → ℝ} (hf : Continuous f) (hh : Continuous h)
    (hb : Continuous b) (h₁ : ∀ x, 0 ≤ f x) (h₂ : ∀ x, 0 ≤ h x)
    (h₃ : ∀ x, 0 ≤ b x) (he : ∀ x, b x ^ 2 ≤ f x * h x) :
    (∫ x, b x ∂μ₀) ^ 2 ≤ (∫ x, f x ∂μ₀) * ∫ x, h x ∂μ₀ := by
  have ha : ∀ x, b x ≤ Real.sqrt (f x) * Real.sqrt (h x) := by
    intro x
    rw [← Real.sqrt_mul (h₁ x)]
    exact (Real.le_sqrt (h₃ x) (mul_nonneg (h₁ x) (h₂ x))).mpr (he x)
  have hi := integral_mono (μ := μ₀) (cInt hb) (cInt (hf.sqrt.mul hh.sqrt)) ha
  refine (pow_le_pow_left₀ (integral_nonneg h₃) hi 2).trans ?_
  simpa only [Pi.mul_apply, Function.comp_apply, Real.mul_self_sqrt (h₁ _),
    Real.mul_self_sqrt (h₂ _)] using Aperanton.OneStep4D.integral_mul_sq_le hf.sqrt hh.sqrt

private def turn (f g : G → ℝ) (v x : G) (a : ℝ) (y : G) :=
  f (rot v a * (x * y⁻¹)) * g (y * (x⁻¹ * rot v a * x))

private lemma turn_integral (f g : G → ℝ) (v x : G) (a : ℝ) :
    hconv G f g (rot v a * x) = ∫ y, turn f g v x (a / 2) y ∂μ₀ := by
  unfold hconv
  rw [← integral_mul_right_eq_self (μ := μ₀)
    (fun y ↦ f (rot v a * x * y⁻¹) * g y) (x⁻¹ * rot v (a / 2) * x)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only [turn]
  have hp (z : G) : (z * z * x) * (y * (x⁻¹ * z * x))⁻¹ = z * (x * y⁻¹) := by group
  rw [rot_half v a, hp]

/-- Doubling works with two different noncentral densities. -/
theorem curvature_conv {t : ℝ} {k : ℕ} (hf : Density f) (hg : Density g)
    (h₁ : Curvature t k f) (h₂ : Curvature t k g) :
    Curvature t (k + 1) (hconv G f g) := by
  intro v x a
  let u := Real.exp (-(6 * t * (a / 2) ^ 2 / 2 ^ k))
  have he : Real.exp (-(6 * t * a ^ 2 / 2 ^ (k + 1))) = u * u := by
    unfold u
    rw [← Real.exp_add, pow_succ]
    congr 1
    ring
  have hs (b : ℝ) : Continuous (turn f g v x b) :=
    (hf.cont.comp (continuous_const.mul (continuous_const.mul continuous_inv))).mul
      (hg.cont.comp (continuous_id'.mul continuous_const))
  have hp (b : ℝ) (y : G) : 0 ≤ turn f g v x b y := mul_nonneg (hf.nn _) (hg.nn _)
  rw [turn_integral, turn_integral, he]
  unfold hconv
  rw [← integral_const_mul]
  refine mean_pair (hs _) (hs _)
    (continuous_const.mul ((hf.cont.comp (continuous_const.mul continuous_inv)).mul hg.cont))
    (hp _) (hp _) (fun y ↦ mul_nonneg (mul_self_nonneg u)
      (mul_nonneg (hf.nn _) (hg.nn _))) ?_
  intro y
  have hy (b : ℝ) : y * (x⁻¹ * rot v b * x) = rot (y * x⁻¹ * v) b * y := by
    unfold rot
    group
  dsimp only [turn]
  rw [neg_div, hy, hy]
  calc
    _ = (u * f (x * y⁻¹)) ^ 2 * (u * g y) ^ 2 := by ring
    _ ≤ _ := by
      have h := mul_le_mul (h₁ v (x * y⁻¹) (a / 2)) (h₂ (y * x⁻¹ * v) y (a / 2))
        (sq_nonneg _) (mul_nonneg (hf.nn _) (hf.nn _))
      refine h.trans_eq ?_
      ring

theorem curvature_flat {k : ℕ} {t : ℝ} (ht : 0 ≤ t) (hf : Density f)
    (hk : 768 * t ≤ (2 : ℝ) ^ k) (h : Curvature t k f) (z : G) :
    |f z - 1| ≤ 1 / 2 := by
  obtain ⟨x, -, hm⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.cont.continuousOn
  have hmax : ∀ y, f y ≤ f x := fun y ↦ hm (Set.mem_univ y)
  have h₁ := integral_mono (μ := μ₀) (cInt hf.cont) (integrable_const _) hmax
  rw [hf.one, integral_const, probReal_univ, one_smul] at h₁
  have hlow (y : G) : 2 / 3 * f x ≤ f y := by
    let a := Real.arccos (chi (y * x⁻¹) / 2)
    obtain ⟨v, hv⟩ := su2_conj_Dmat_arccos (y * x⁻¹)
    change v⁻¹ * (y * x⁻¹) * v = Dmat a at hv
    have hm' := h v x a
    rw [show rot v a * x = y by unfold rot; rw [← hv]; group] at hm'
    have ha : a ^ 2 ≤ 16 := by
      have hx : a ≤ 4 := (Real.arccos_le_pi _).trans Real.pi_le_four
      nlinarith only [hx, show 0 ≤ a from Real.arccos_nonneg _]
    have h₀ : 6 * t * a ^ 2 / 2 ^ k ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)]
      linarith only [mul_le_mul_of_nonneg_left ha ht, hk]
    have hex : 7 / 8 ≤ Real.exp (-(6 * t * a ^ 2 / 2 ^ k)) := by
      linarith only [h₀, Real.add_one_le_exp (-(6 * t * a ^ 2 / 2 ^ k))]
    have h₃ := (pow_le_pow_left₀ (by have := hf.nn x; positivity : 0 ≤ 7 / 8 * f x)
      (mul_le_mul_of_nonneg_right hex (hf.nn x)) 2).trans
        (hm'.trans (mul_le_mul_of_nonneg_left (hmax _) (hf.nn y)))
    apply le_of_mul_le_mul_right _ (show 0 < f x by linarith)
    linarith only [h₃, sq_nonneg (f x)]
  have h₂ := integral_mono (μ := μ₀) (integrable_const _) (cInt hf.cont) hlow
  rw [hf.one, integral_const, probReal_univ, one_smul] at h₂
  rw [abs_le]
  constructor <;> linarith only [hlow z, hmax z, h₁, h₂]

theorem conv_gain (hf : Density f) (hg : Density g) {δ : ℝ}
    (h₁ : ∀ x, |f x - 1| ≤ δ) (h₂ : ∀ x, |g x - 1| ≤ δ) (x : G) :
    |hconv G f g x - 1| ≤ δ ^ 2 := by
  let w := fun y ↦ f (x * y⁻¹)
  have hc : Continuous w := hf.cont.comp (continuous_const.mul continuous_inv)
  have ho : ∫ y, w y ∂μ₀ = 1 := by
    unfold w
    rw [integral_inv_eq_self (fun y ↦ f (x * y)) μ₀, integral_mul_left_eq_self, hf.one]
  have he : ∫ y, (w y - 1) * (g y - 1) ∂μ₀ = hconv G f g x - 1 := by
    simp_rw [show ∀ y, (w y - 1) * (g y - 1) = w y * g y - w y - (g y - 1) from
      fun y ↦ by ring]
    have h₀ : Integrable (fun y ↦ w y * g y) μ₀ := cInt (hc.mul hg.cont)
    have h₃ : Integrable (fun y ↦ w y * g y - w y) μ₀ := h₀.sub (cInt hc)
    have h₄ : Integrable (fun y ↦ g y - 1) μ₀ := (cInt hg.cont).sub (integrable_const _)
    rw [integral_sub h₃ h₄, integral_sub h₀ (cInt hc), integral_sub (cInt hg.cont)
        (integrable_const _), integral_const, ho, hg.one, probReal_univ, one_smul, sub_self,
      sub_zero]
    rfl
  rw [← he]
  refine (abs_integral_le_integral_abs).trans ?_
  have ha := (hc.sub (continuous_const (y := (1 : ℝ)))).mul
    (hg.cont.sub (continuous_const (y := (1 : ℝ))))
  have hi := integral_mono (μ := μ₀) (cInt ha.abs) (integrable_const (δ ^ 2)) fun y ↦ by
    change |(w y - 1) * (g y - 1)| ≤ δ ^ 2
    rw [abs_mul, sq]
    exact mul_le_mul (h₁ _) (h₂ _) (abs_nonneg _) ((abs_nonneg _).trans (h₁ x))
  rwa [integral_const, probReal_univ, one_smul] at hi

open Aperanton.Su2OneLinkSharpRow4D (cond_eq stapleEnergy exists_stapleEnergy_eq)
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.LatticeStressSliceAndWard4D
open Aperanton.OneLinkDobrushinColdWindow4D (wilson_weight)
open Aperanton.PerfectCoverDecimation4D (mem_plaqBoundary_coords)
open Aperanton.AntipodalBasedPolyakovCombAndTwistedSheetAnnihilation4D

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
local notation "X" => (Link4D N → G)
local notation "W" => (wilsonBoltzmann4D chi : ℝ → X → ℝ)
local notation "Ω" => linkHaar4D G N

private lemma chi_cont : Continuous chi := continuous_charPlaq G su2FundRep

def bond (t : ℝ) (e : Link4D N) (U : X) := Aperanton.Measure.cond μ₀ (W t) e U

theorem bond_cont (t : ℝ) (e : Link4D N) :
    Continuous (Function.uncurry (bond t e)) := by
  have hc := continuous_wilsonBoltzmann4D G (N := N) chi_cont t
  have hu : Continuous (fun p : X × G ↦ W t (Function.update p.1 e p.2)) :=
    hc.comp (continuous_fst.update e continuous_snd)
  have hv : Continuous (Aperanton.Measure.zsite μ₀ (W t) e) :=
    continuous_integral_compact μ₀ _ hu
  have hW := wilson_weight (N := N) chi_cont su2_abs_charPlaq_le_two t
  exact hu.div (hv.comp continuous_fst)
    fun p ↦ (Aperanton.Measure.zsite_pos (μ := μ₀) hW e p.1).ne'

private lemma fiber_cont {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {u : Y → Z → ℝ} (hu : Continuous (Function.uncurry u)) (y : Y) : Continuous (u y) := by
  have h : Continuous (fun z : Z ↦ (y, z)) := continuous_const.prodMk continuous_id'
  exact hu.comp h

theorem bond_density (t : ℝ) (e : Link4D N) (U : X) : Density (bond t e U) := by
  have hW := wilson_weight (N := N) chi_cont su2_abs_charPlaq_le_two t
  exact ⟨fiber_cont (bond_cont t e) U,
    Aperanton.Measure.cond_nonneg hW e U, Aperanton.Measure.cond_integral hW e U⟩

private lemma edge_pair {t : ℝ} (ht : 0 ≤ t) (u v x : G) (a : ℝ) :
    2 * (t * chi (u * x) - t * a ^ 2) ≤
      t * chi (u * (rot v a * x)) + t * chi (u * (rot v (-a) * x)) := by
  let z := v⁻¹ * x * u * v
  have he (b : ℝ) : chi (u * (rot v b * x)) = chi (Dmat b * z) := by
    rw [show u * (rot v b * x) = u * v * (Dmat b * z) * (u * v)⁻¹ by
      unfold z rot; group]
    exact charPlaq_conj G su2FundRep _ _
  have h₀ : chi (u * x) = chi z := by
    rw [show u * x = u * v * z * (u * v)⁻¹ by unfold z; group]
    exact charPlaq_conj G su2FundRep _ _
  rw [he, he, h₀]
  have h := midpoint ht 0 0 z a
  simp only [moved, linkWeight, pow_zero, div_one, sq, ← Real.exp_add, Real.exp_le_exp] at h
  linarith only [h]

theorem bond_curvature (hN : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 ≤ t) (e : Link4D N) (U : X) :
    Curvature t 0 (bond t e U) := by
  intro v x a
  obtain ⟨u, hu⟩ := exists_stapleEnergy_eq hN (charPlaq_conj G su2FundRep)
    (charPlaq_inv G su2FundRep) U e
  let P := Finset.univ.filter (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p)
  have hc : P.card = 6 := by
    rw [show P = linkStaplePlaquettes N e by
      ext p
      simp only [P, mem_filter, mem_univ, true_and, mem_linkStaplePlaquettes_iff]]
    exact card_linkStaplePlaquettes hN e
  have hs := Finset.sum_le_sum (s := P) fun p _ ↦ edge_pair ht (u p) v x a
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, hc, nsmul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  unfold bond
  simp only [cond_eq, pow_zero, div_one]
  rw [div_mul_div_comm, ← mul_div_assoc, div_pow, ← sq (∫ y, _ ∂μ₀)]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, hu, hu, hu]
  norm_num only [Nat.cast_ofNat] at hs
  linarith only [hs]

variable (t : ℝ) (i : Fin 4) (x : Site4D N)

/-- The conditional density of the product of 2^k links. -/
def lineDensity (t : ℝ) (i : Fin 4) (x : Site4D N) : ℕ → X → G → ℝ
  | 0, U => bond t (x, i) U
  | k + 1, U => hconv G (lineDensity t i x k U)
      (lineDensity t i (iterShiftSite i (2 ^ k) x) k U)

theorem line_cont (k : ℕ) : Continuous (Function.uncurry (lineDensity t i x k)) := by
  induction k generalizing x with
  | zero => exact bond_cont _ _
  | succ k ih =>
    let y := iterShiftSite i (2 ^ k) x
    refine continuous_integral_compact μ₀ (fun p : X × G ↦ fun u ↦
      lineDensity t i x k p.1 (p.2 * u⁻¹) * lineDensity t i y k p.1 u) ?_
    exact ((ih x).comp
      ((continuous_fst.fst).prodMk (continuous_fst.snd.mul continuous_snd.inv))).mul
      ((ih y).comp (continuous_fst.fst.prodMk continuous_snd))

theorem line_density (k : ℕ) (U : X) : Density (lineDensity t i x k U) := by
  induction k generalizing x with
  | zero => exact bond_density _ _ _
  | succ k ih => exact mass_conv (ih _) (ih _)

theorem line_curvature (hN : ∀ a, 2 ≤ N a) (ht : 0 ≤ t) (k : ℕ) (U : X) :
    Curvature t k (lineDensity t i x k U) := by
  induction k generalizing x with
  | zero => exact bond_curvature hN ht _ _
  | succ k ih =>
    exact curvature_conv (line_density t i x k U) (line_density t i _ k U) (ih _) (ih _)

theorem line_decay (hN : ∀ a, 2 ≤ N a) (ht : 0 ≤ t) {k : ℕ}
    (hk : 768 * t ≤ (2 : ℝ) ^ k) (b : ℕ) (U : X) (z : G) :
    |lineDensity t i x (k + b) U z - 1| ≤ (1 / 2 : ℝ) ^ (2 ^ b) := by
  induction b generalizing x z with
  | zero =>
    rw [Nat.add_zero, pow_zero, pow_one]
    exact curvature_flat ht (line_density t i x _ U) hk (line_curvature t i x hN ht _ U) z
  | succ b ih =>
    rw [← Nat.add_assoc, lineDensity, pow_succ, pow_mul]
    exact conv_gain (line_density t i x _ U) (line_density t i _ _ U) (ih _) (ih _) z

/-- Uniform in the exterior configuration and the group element, including the full line. -/
theorem line_flat (hN : ∀ a, 2 ≤ N a) {j d : ℕ} (hj : 120 ≤ j)
    (ht : t ∈ band j) (hd : 4096 * j ^ 2 ≤ 2 ^ d) (U : X) (z : G) :
    |lineDensity t i x d U z - 1| ≤ Real.exp (-10 * j) := by
  let a := Nat.log 2 (256 * j)
  have ha : 2 ^ a ≤ 256 * j := Nat.pow_log_le_self _ (by omega)
  have ha' : 256 * j < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at ha'
  have h₁ : 768 * t ≤ (2 : ℝ) ^ a := by
    have hh : 128 * (j : ℝ) ≤ 2 ^ a := by
      exact_mod_cast (show 128 * j ≤ 2 ^ a by omega)
    linarith only [hh, (band_bound hj ht).2, Nat.cast_nonneg (α := ℝ) j]
  have h₂ : 2 ^ a * (16 * j) ≤ 2 ^ d := by
    calc
      _ ≤ 256 * j * (16 * j) := Nat.mul_le_mul_right _ ha
      _ = 4096 * j ^ 2 := by ring
      _ ≤ _ := hd
  have ha₀ : a ≤ d := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < 16 * j)).trans h₂)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha₀
  rw [pow_add] at h₂
  have hb : 16 * (j : ℝ) ≤ 2 ^ b := by
    exact_mod_cast le_of_mul_le_mul_left h₂ (by positivity : (0 : ℕ) < 2 ^ a)
  refine (line_decay t i x hN (band_bound hj ht).1.le h₁ b U z).trans ?_
  have hc : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  rw [hc, ← Real.exp_nat_mul, Real.exp_le_exp]
  push_cast
  linarith only [hb, Nat.cast_nonneg (α := ℝ) j, mul_le_mul_of_nonneg_left
    Real.log_two_gt_d9.le (by positivity : (0 : ℝ) ≤ 2 ^ b)]

def wire (r : ℕ) : Link4D N := (iterShiftSite i r x, i)

omit [∀ i, NeZero (N i)] in
theorem shift_add (m n : ℕ) :
    iterShiftSite i (m + n) x = iterShiftSite i n (iterShiftSite i m x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun z ↦ shiftSite4D z i) ih

omit [∀ i, NeZero (N i)] in
theorem wire_add (m n : ℕ) :
    wire i x (m + n) = wire i (iterShiftSite i m x) n := by
  unfold wire
  rw [shift_add]

omit [∀ i, NeZero (N i)] in
theorem path_add (U : X) (m n : ℕ) :
    axisPathHolonomy U i (m + n) x = axisPathHolonomy U i m x *
      axisPathHolonomy U i n (iterShiftSite i m x) := by
  induction n with
  | zero => simp [axisPathHolonomy]
  | succ n ih =>
    change axisPathHolonomy U i (m + n) x * U (iterShiftSite i (m + n) x, i) =
      axisPathHolonomy U i m x *
        (axisPathHolonomy U i n (iterShiftSite i m x) *
          U (iterShiftSite i n (iterShiftSite i m x), i))
    rw [ih, shift_add, mul_assoc]

omit [∀ i, NeZero (N i)] in
theorem path_cont (m : ℕ) : Continuous (fun U : X ↦ axisPathHolonomy U i m x) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih => exact ih.mul (continuous_apply _)

omit [∀ i, NeZero (N i)] in
theorem wire_separate {r s : ℕ} (hr : r < N i) (hs : s < N i) (hne : r ≠ s) :
    (wire i x r).1 i ≠ (wire i x s).1 i := by
  simp only [wire, iterShiftSite_self]
  intro h
  have hu := congrArg ZMod.val (add_left_cancel h)
  rw [ZMod.val_natCast_of_lt hr, ZMod.val_natCast_of_lt hs] at hu
  exact hne hu

omit [∀ i, NeZero (N i)] in
private lemma parallel (p : Plaquette4D N) (e : Link4D N) (he : e ∈ plaqBoundary p) :
    e.1 e.2 = p.1 e.2 := by
  obtain ⟨y, ⟨a, b⟩, h⟩ := p
  obtain ⟨z, c⟩ := e
  obtain ⟨o, ho, -, heq, -⟩ := mem_plaqBoundary_coords he
  exact heq c ho.symm

theorem bond_unchanged {r s : ℕ} (hr : r < N i) (hs : s < N i) (hne : r ≠ s)
    (U : X) (z : G) :
    bond t (wire i x r) (Function.update U (wire i x s) z) = bond t (wire i x r) U := by
  have hn := wire_separate i x hr hs hne
  have hé : wire i x r ≠ wire i x s := fun h ↦ hn (congrArg (fun e ↦ e.1 i) h)
  have h (g : G) : stapleEnergy chi (Function.update U (wire i x s) z) (wire i x r) g =
      stapleEnergy chi U (wire i x r) g := by
    unfold stapleEnergy
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have h₁ := parallel p _ (Finset.mem_filter.mp hp).2
    have h₂ : wire i x s ∉ plaqBoundary p := fun h' ↦ hn (h₁.trans (parallel p _ h').symm)
    rw [Function.update_comm hé.symm,
      Aperanton.OneLinkDobrushinColdWindow4D.plaquetteHolonomy4D_update_of_not_mem _ h₂]
  funext g
  simp only [bond, cond_eq, h]

theorem line_congr {U V : X} (k : ℕ)
    (h : ∀ r < 2 ^ k, bond t (wire i x r) U = bond t (wire i x r) V) :
    lineDensity t i x k U = lineDensity t i x k V := by
  induction k generalizing x with
  | zero => exact h 0 (by decide)
  | succ k ih =>
    rw [pow_succ] at h
    simp only [lineDensity]
    refine congrArg₂ (hconv G) (ih x fun r hr ↦ h r (by omega)) (ih _ ?_)
    intro r hr
    rw [← wire_add]
    exact h _ (by omega)

omit [∀ i, NeZero (N i)] in
theorem path_congr {U V : X} (n : ℕ) (h : ∀ r < n, U (wire i x r) = V (wire i x r)) :
    axisPathHolonomy U i n x = axisPathHolonomy V i n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [axisPathHolonomy]
    exact congrArg₂ (· * ·) (ih fun r hr ↦ h r (by omega)) (h n (by omega))

theorem conv_test {f g F : G → ℝ} (hf : Continuous f) (hg : Continuous g) (hF : Continuous F) :
    ∫ z, hconv G f g z * F z ∂μ₀ =
      ∫ y, g y * (∫ u, f u * F (u * y) ∂μ₀) ∂μ₀ := by
  have hc : Continuous (Function.uncurry
      (fun z y : G ↦ f (z * y⁻¹) * g y * F z)) :=
    ((hf.comp (continuous_fst.mul continuous_snd.inv)).mul (hg.comp continuous_snd)).mul
      (hF.comp continuous_fst)
  unfold hconv
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap (cInt hc)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [← integral_mul_right_eq_self (μ := μ₀) (fun z ↦ f (z * y⁻¹) * g y * F z) y,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [mul_inv_cancel_right]
  ring

/-- The second argument is the ordered transport. The first argument can see
all links outside the segment. -/
def Outside (n : ℕ) (F : X → G → ℝ) : Prop :=
  ∀ r < n, ∀ U : X, ∀ z : G, F (Function.update U (wire i x r) z) = F U

local notation "E" => ymExpect4D G chi t N

theorem line_invariant {k : ℕ} (hk : 2 ^ k ≤ N i) :
    Outside i x (2 ^ k) (lineDensity t i x k) := by
  intro s hs U z
  refine line_congr t i x k fun r hr ↦ ?_
  by_cases he : r = s
  · subst r
    exact Aperanton.Measure.cond_update (μ := μ₀) (W t) _ U z
  · exact bond_unchanged t i x (hr.trans_le hk) (hs.trans_le hk) he U z

private lemma one_link (e : Link4D N) {F : X → ℝ} (hF : Continuous F) :
    E F = E (fun U ↦ ∫ z, bond t e U z * F (Function.update U e z) ∂μ₀) := by
  obtain ⟨C, hc⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  have ho : Aperanton.Measure.Obs F C :=
    ⟨hF.measurable, fun U ↦ by simpa only [Real.norm_eq_abs] using hc U (Set.mem_univ U)⟩
  have hW := wilson_weight (N := N) chi_cont su2_abs_charPlaq_le_two t
  exact (Aperanton.Measure.gibbs_condExp (μ := μ₀) hW e ho).symm

omit [∀ i, NeZero (N i)] in
private lemma first_half {k : ℕ} (hk : 2 ^ (k + 1) ≤ N i)
    {F : X → G → ℝ} (hF : Outside i x (2 ^ (k + 1)) F) :
    Outside i x (2 ^ k) (fun U z ↦ F U
      (z * axisPathHolonomy U i (2 ^ k) (iterShiftSite i (2 ^ k) x))) := by
  rw [pow_succ] at hF hk
  intro r hr U z
  have he : axisPathHolonomy (Function.update U (wire i x r) z) i (2 ^ k)
      (iterShiftSite i (2 ^ k) x) =
      axisPathHolonomy U i (2 ^ k) (iterShiftSite i (2 ^ k) x) := by
    refine path_congr i _ _ fun s hs ↦ ?_
    rw [← wire_add]
    refine Function.update_of_ne ?_ _ _
    exact fun h ↦ wire_separate i x (r := 2 ^ k + s) (s := r) (by omega) (by omega)
      (by omega) (congrArg (fun e ↦ e.1 i) h)
  dsimp only
  rw [he, hF r (by omega)]

private lemma second_half {k : ℕ} (hk : 2 ^ (k + 1) ≤ N i)
    {F : X → G → ℝ} (hF : Outside i x (2 ^ (k + 1)) F) :
    Outside i (iterShiftSite i (2 ^ k) x) (2 ^ k)
      (fun U y ↦ ∫ z, lineDensity t i x k U z * F U (z * y) ∂μ₀) := by
  rw [pow_succ] at hF hk
  intro r hr U z
  rw [← wire_add]
  have he : lineDensity t i x k (Function.update U (wire i x (2 ^ k + r)) z) =
      lineDensity t i x k U := by
    refine line_congr t i x k fun s hs ↦ ?_
    exact bond_unchanged t i x (by omega) (by omega) (by omega) U z
  dsimp only
  rw [he, hF _ (by omega)]

/-- Exact identity under the original four-dimensional Wilson expectation. -/
theorem line_identity {k : ℕ} (hk : 2 ^ k ≤ N i) {F : X → G → ℝ}
    (hc : Continuous (Function.uncurry F)) (hF : Outside i x (2 ^ k) F) :
    E (fun U ↦ F U (axisPathHolonomy U i (2 ^ k) x)) =
      E (fun U ↦ ∫ z, lineDensity t i x k U z * F U z ∂μ₀) := by
  induction k generalizing F x with
  | zero =>
    have he (U : X) : axisPathHolonomy U i (2 ^ 0) x = U (wire i x 0) := by
      simp [axisPathHolonomy, wire]
    simp_rw [he]
    rw [one_link t (wire i x 0) (F := fun U ↦ F U (U (wire i x 0)))
      (hc.comp (continuous_id'.prodMk (continuous_apply _)))]
    simp only [hF 0 (by decide), Function.update_self]
    rfl
  | succ k ih =>
    let y := iterShiftSite i (2 ^ k) x
    let R := fun U : X ↦ axisPathHolonomy U i (2 ^ k) y
    let A := fun U z ↦ F U (z * R U)
    let B := fun U w ↦ ∫ z, lineDensity t i x k U z * F U (z * w) ∂μ₀
    have ha : Continuous (Function.uncurry A) :=
      hc.comp (continuous_fst.prodMk
        (continuous_snd.mul ((path_cont i y _).comp continuous_fst)))
    have hb : Continuous (Function.uncurry B) := by
      refine continuous_integral_compact μ₀ (fun p : X × G ↦ fun z ↦
        lineDensity t i x k p.1 z * F p.1 (z * p.2)) ?_
      exact ((line_cont t i x k).comp (continuous_fst.fst.prodMk continuous_snd)).mul
        (hc.comp (continuous_fst.fst.prodMk (continuous_snd.mul continuous_fst.snd)))
    have hl : 2 ^ k ≤ N i := by rw [pow_succ] at hk; omega
    have h₁ := ih x hl (F := A) ha (first_half i x hk hF)
    have h₂ := ih y hl (F := B) hb (second_half t i x hk hF)
    have hu (U : X) : axisPathHolonomy U i (2 ^ (k + 1)) x =
        axisPathHolonomy U i (2 ^ k) x * R U := by
      rw [pow_succ, mul_two, path_add]
    simp_rw [hu]
    refine h₁.trans (h₂.trans ?_)
    apply congrArg E
    funext U
    exact (conv_test (line_density t i x k U).cont (line_density t i y k U).cont
      (F := F U) (fiber_cont hc U)).symm

open Aperanton.WilsonTimeSymmetries4D (ymExpect4D_neg ymExpect4D_mono ymExpect4D_sub
  ymExpect4D_const_mul ymExpect4D_nonneg ymExpect4D_const)

private theorem abs_expect_le {P Q : X → ℝ} (hc : Continuous P) (hq : Continuous Q)
    (h : ∀ U, |P U| ≤ Q U) : |E P| ≤ E Q := by
  rw [abs_le, neg_le, ← ymExpect4D_neg]
  exact ⟨ymExpect4D_mono G chi_cont t N hc.neg hq
      (fun U ↦ neg_le.mp (abs_le.mp (h U)).1),
    ymExpect4D_mono G chi_cont t N hc hq (fun U ↦ (abs_le.mp (h U)).2)⟩

private lemma integral_error {a b : G → ℝ} (ha : Continuous a) (hb : Continuous b)
    {δ : ℝ} (he : ∀ z, |a z - 1| ≤ δ) :
    |(∫ z, a z * b z ∂μ₀) - ∫ z, b z ∂μ₀| ≤ δ * ∫ z, |b z| ∂μ₀ := by
  have hi : Integrable (fun z ↦ a z * b z) μ₀ := cInt (ha.mul hb)
  rw [← integral_sub hi (cInt hb), ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (hi.sub (cInt hb)).abs ((cInt hb.abs).const_mul δ) fun z ↦ ?_)
  change |a z * b z - b z| ≤ δ * |b z|
  rw [← sub_one_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (he z) (abs_nonneg _)

/-- Signed tests can inspect the entire exterior and the ordered product simultaneously.
The error scales with the absolute Haar integral, including for sharply localized tests. -/
theorem line_estimate (hN : ∀ a, 2 ≤ N a) {j k : ℕ} (hj : 120 ≤ j) (ht : t ∈ band j)
    (hd : 4096 * j ^ 2 ≤ 2 ^ k) (hk : 2 ^ k ≤ N i) {F : X → G → ℝ}
    (hc : Continuous (Function.uncurry F)) (hF : Outside i x (2 ^ k) F) :
    |E (fun U ↦ F U (axisPathHolonomy U i (2 ^ k) x)) -
      E (fun U ↦ ∫ z, F U z ∂μ₀)| ≤
      Real.exp (-10 * j) * E (fun U ↦ ∫ z, |F U z| ∂μ₀) := by
  have ha : Continuous (fun U ↦ ∫ z, lineDensity t i x k U z * F U z ∂μ₀) :=
    continuous_integral_compact μ₀ _ ((line_cont t i x k).mul hc)
  have hb := continuous_integral_compact μ₀ F hc
  have he := continuous_integral_compact μ₀ (fun U z ↦ |F U z|) hc.abs
  rw [line_identity t i x hk hc hF, ← ymExpect4D_sub G chi_cont t N ha hb,
    ← ymExpect4D_const_mul]
  exact abs_expect_le t (ha.sub hb) (continuous_const.mul he) fun U ↦
    integral_error (line_density t i x k U).cont
      (b := F U) (fiber_cont hc U)
      (line_flat t i x hN hj ht hd U)

/-- Includes nondyadic lengths up to a full periodic winding. -/
theorem path_estimate (hN : ∀ a, 2 ≤ N a) {j n : ℕ} (hj : 120 ≤ j) (ht : t ∈ band j)
    (hn : 8192 * j ^ 2 ≤ n) (hn' : n ≤ N i) {F : X → G → ℝ}
    (hc : Continuous (Function.uncurry F)) (hF : Outside i x n F) :
    |E (fun U ↦ F U (axisPathHolonomy U i n x)) - E (fun U ↦ ∫ z, F U z ∂μ₀)| ≤
      Real.exp (-10 * j) * E (fun U ↦ ∫ z, |F U z| ∂μ₀) := by
  let k := Nat.log 2 n
  have h₁ : 2 ^ k ≤ n := Nat.pow_log_le_self _ (by nlinarith)
  have h₂ : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at h₂
  have hd : 4096 * j ^ 2 ≤ 2 ^ k := by omega
  let m := n - 2 ^ k
  have hem : 2 ^ k + m = n := Nat.add_sub_of_le h₁
  let y := iterShiftSite i (2 ^ k) x
  let R := fun U : X ↦ axisPathHolonomy U i m y
  let A := fun U z ↦ F U (z * R U)
  have ha : Continuous (Function.uncurry A) :=
    hc.comp (continuous_fst.prodMk
      (continuous_snd.mul ((path_cont i y _).comp continuous_fst)))
  have ho : Outside i x (2 ^ k) A := by
    intro r hr U z
    have he : R (Function.update U (wire i x r) z) = R U := by
      refine path_congr i y _ fun s hs ↦ ?_
      unfold y
      rw [← wire_add]
      refine Function.update_of_ne ?_ _ _
      exact fun h ↦ wire_separate i x (r := 2 ^ k + s) (s := r) (by omega) (by omega)
        (by omega) (congrArg (fun e ↦ e.1 i) h)
    unfold A
    rw [he, hF r (hr.trans_le h₁)]
  have he := line_estimate t i x hN hj ht hd (h₁.trans hn') ha ho
  have ht' (U : X) : axisPathHolonomy U i (2 ^ k) x * R U = axisPathHolonomy U i n x := by
    exact (path_add i x U _ m).symm.trans
      (congrArg (fun r ↦ axisPathHolonomy U i r x) hem)
  have hb (U : X) : ∫ z, |F U (z * R U)| ∂μ₀ = ∫ z, |F U z| ∂μ₀ :=
    integral_mul_right_eq_self (μ := μ₀) (fun z ↦ |F U z|) (R U)
  unfold A at he
  simp_rw [ht', hb, integral_mul_right_eq_self] at he
  exact he

section Bundle

variable {P : Type} [Fintype P] [DecidableEq P]
local notation "Y" => (P → G)
local notation "λP" => Measure.pi (fun _ : P ↦ μ₀)

/-- The lengths need not agree. A segment can end at its own starting site. -/
structure Bundle (N : Fin 4 → ℕ) (P : Type) where
  dir : P → Fin 4
  base : P → Site4D N
  len : P → ℕ
  short : ∀ p, len p ≤ N (dir p)
  separate : ∀ p q, p ≠ q → ∀ r < len p, ∀ s < len q,
    wire (dir p) (base p) r ≠ wire (dir q) (base q) s

variable (D : Bundle N P)

def read (U : X) (p : P) := axisPathHolonomy U (D.dir p) (D.len p) (D.base p)

omit [∀ i, NeZero (N i)] [Fintype P] [DecidableEq P] in
theorem read_cont : Continuous (read D) :=
  continuous_pi fun p ↦ path_cont (D.dir p) (D.base p) (D.len p)

omit [∀ i, NeZero (N i)] [Fintype P] in
theorem read_update (p : P) {r : ℕ} (hr : r < D.len p) (U : X) (a z : G) :
    Function.update (read D (Function.update U (wire (D.dir p) (D.base p) r) a)) p z =
      Function.update (read D U) p z := by
  funext q
  by_cases hq : q = p
  · subst q
    rw [Function.update_self, Function.update_self]
  rw [Function.update_of_ne hq, Function.update_of_ne hq]
  refine path_congr (D.dir q) (D.base q) _ fun s hs ↦ ?_
  exact Function.update_of_ne (D.separate q p hq s hs r hr) _ _

private lemma fill_haar (p : P) {F : Y → ℝ} (hc : Continuous F) :
    (∫ V, ∫ z, F (Function.update V p z) ∂μ₀ ∂λP) = ∫ V, F V ∂λP := by
  obtain ⟨C, hb⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have ho : Aperanton.Measure.Obs F C :=
    ⟨hc.measurable, fun V ↦ by simpa only [Real.norm_eq_abs] using hb V (Set.mem_univ V)⟩
  have hw : Aperanton.Measure.Weight (fun _ : Y ↦ (1 : ℝ)) 1 1 :=
    ⟨measurable_const, one_pos, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  have he := Aperanton.Measure.gibbs_condExp (μ := μ₀) hw p ho
  simpa only [Aperanton.Measure.gibbs, Aperanton.Measure.condExp, Aperanton.Measure.cond,
    Aperanton.Measure.zsite, Aperanton.Measure.conf, integral_const, probReal_univ, one_smul,
    div_one, one_mul] using he

def averageAt (p : P) (F : X → Y → ℝ) (U : X) (V : Y) :=
  ∫ z, F U (Function.update V p z) ∂μ₀

omit [Fintype P] in
theorem averageAt_cont [Finite P] (p : P) {F : X → Y → ℝ} (hc : Continuous (Function.uncurry F)) :
    Continuous (Function.uncurry (averageAt p F)) := by
  refine continuous_integral_compact μ₀ (fun q : X × Y ↦ fun z ↦
    F q.1 (Function.update q.2 p z)) ?_
  exact hc.comp (continuous_fst.fst.prodMk (continuous_fst.snd.update p continuous_snd))

def Exterior (F : X → Y → ℝ) : Prop :=
  ∀ p, ∀ r < D.len p, ∀ U : X, ∀ z : G,
    F (Function.update U (wire (D.dir p) (D.base p) r) z) = F U

omit [Fintype P] in
theorem single_replacement (hN : ∀ a, 2 ≤ N a) {j : ℕ} (hj : 120 ≤ j) (ht : t ∈ band j)
    (p : P) (hL : 8192 * j ^ 2 ≤ D.len p) {F : X → Y → ℝ}
    (hc : Continuous (Function.uncurry F)) (hn : ∀ U V, 0 ≤ F U V) (hf : Exterior D F) :
    |E (fun U ↦ F U (read D U)) - E (fun U ↦ averageAt p F U (read D U))| ≤
      Real.exp (-10 * j) * E (fun U ↦ averageAt p F U (read D U)) := by
  let H := fun U z ↦ F U (Function.update (read D U) p z)
  have hh : Continuous (Function.uncurry H) :=
    hc.comp (continuous_fst.prodMk (((read_cont D).comp continuous_fst).update p continuous_snd))
  have ho : Outside (D.dir p) (D.base p) (D.len p) H := by
    intro r hr U a
    funext z
    unfold H
    rw [hf p r hr, read_update D p hr]
  have he := path_estimate t _ _ hN hj ht hL (D.short p) hh ho
  have hU (U : X) : H U (axisPathHolonomy U (D.dir p) (D.len p) (D.base p)) =
      F U (read D U) := by
    change F U (Function.update (read D U) p (read D U p)) = _
    rw [Function.update_eq_self]
  simp_rw [hU, show ∀ U z, |H U z| = H U z from fun U z ↦ abs_of_nonneg (hn U _)] at he
  exact he

def loss (j : ℕ) := 2 * Real.exp (-10 * j)

theorem loss_pos (j : ℕ) : 0 < loss j := by unfold loss; positivity

private lemma sandwich {j : ℕ} (hj : 120 ≤ j) {a b : ℝ} (hb : 0 ≤ b)
    (h : |a - b| ≤ Real.exp (-10 * j) * b) :
    Real.exp (-loss j) * b ≤ a ∧ a ≤ Real.exp (loss j) * b := by
  let δ := Real.exp (-10 * j)
  have hp : 0 < δ := Real.exp_pos _
  have hs : δ ≤ 1 / 2 := by
    have hu : (120 : ℝ) ≤ j := by exact_mod_cast hj
    unfold δ
    rw [neg_mul, Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith only [hu, Real.add_one_le_exp (10 * j)]
  have hl : Real.exp (-loss j) ≤ 1 - δ := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    have hr : 1 + 2 * δ ≤ Real.exp (loss j) := by
      rw [add_comm]
      exact Real.add_one_le_exp _
    exact le_trans (by nlinarith only [hp, hs] : (1 : ℝ) ≤ (1 - δ) * (1 + 2 * δ))
      (mul_le_mul_of_nonneg_left hr (by linarith only [hs]))
  have hh : 1 + δ ≤ Real.exp (loss j) := by
    unfold loss
    linarith only [hp, Real.add_one_le_exp (2 * δ)]
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  change -(δ * b) ≤ _ at h₁
  change _ ≤ δ * b at h₂
  exact ⟨(mul_le_mul_of_nonneg_right hl hb).trans (by linarith only [h₁]),
    (show a ≤ (1 + δ) * b by linarith only [h₂]).trans (mul_le_mul_of_nonneg_right hh hb)⟩

omit [DecidableEq P] in
private lemma joint (hN : ∀ a, 2 ≤ N a) {j : ℕ} (hj : 120 ≤ j) (ht : t ∈ band j)
    (hL : ∀ p, 8192 * j ^ 2 ≤ D.len p) (s : Finset P) {F : X → Y → ℝ}
    (hc : Continuous (Function.uncurry F)) (hn : ∀ U V, 0 ≤ F U V) (hf : Exterior D F)
    (hs : ∀ U V V', (∀ p ∈ s, V p = V' p) → F U V = F U V') :
    Real.exp (-(s.card * loss j)) * E (fun U ↦ ∫ V, F U V ∂λP) ≤ E (fun U ↦ F U (read D U)) ∧
    E (fun U ↦ F U (read D U)) ≤ Real.exp (s.card * loss j) * E (fun U ↦ ∫ V, F U V ∂λP) := by
  classical
  induction s using Finset.induction_on generalizing F with
  | empty =>
    have h (U : X) : (∫ V, F U V ∂λP) = F U (read D U) := by
      rw [show F U = fun _ ↦ F U (read D U) from
        funext fun V ↦ hs U V _ (by simp), integral_const, probReal_univ, one_smul]
    simp only [h, card_empty, Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero, one_mul,
      le_refl, and_self]
  | @insert p s hp ih =>
    have ha := averageAt_cont p hc
    have ha₀ (U : X) (V : Y) : 0 ≤ averageAt p F U V := integral_nonneg fun z ↦ hn U _
    have hao : Exterior D (averageAt p F) := by
      intro q r hr U z
      funext V
      unfold averageAt
      rw [hf q r hr]
    have has (U : X) (V V' : Y) (h : ∀ q ∈ s, V q = V' q) :
        averageAt p F U V = averageAt p F U V' := by
      refine integral_congr_ae (Eventually.of_forall fun z ↦ hs _ _ _ ?_)
      intro q hq
      by_cases he : q = p
      · subst q
        rw [Function.update_self, Function.update_self]
      rw [Function.update_of_ne he, Function.update_of_ne he]
      exact h q ((mem_insert.mp hq).resolve_left he)
    have hh := ih ha ha₀ hao has
    have he (U : X) : (∫ V, averageAt p F U V ∂λP) = ∫ V, F U V ∂λP :=
      fill_haar p (F := F U) (fiber_cont hc U)
    simp_rw [he] at hh
    have hb := ymExpect4D_nonneg G chi_cont t N (F := fun U ↦ averageAt p F U (read D U))
      (fun U ↦ ha₀ U _)
    have hm := sandwich hj hb (single_replacement t D hN hj ht p (hL p) hc hn hf)
    rw [card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one, add_mul, one_mul, neg_add,
      Real.exp_add, Real.exp_add]
    constructor
    · rw [mul_comm (Real.exp (-(s.card * loss j))), mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_left hh.1 (Real.exp_pos _).le) hm.1
    · rw [mul_comm (Real.exp (s.card * loss j)), mul_assoc]
      exact hm.2.trans (mul_le_mul_of_nonneg_left hh.2 (Real.exp_pos _).le)

omit [DecidableEq P] in
/-- Simultaneous relative estimate on the full interacting Wilson measure. -/
theorem joint_estimate (hN : ∀ a, 2 ≤ N a) {j : ℕ} (hj : 120 ≤ j) (ht : t ∈ band j)
    (hL : ∀ p, 8192 * j ^ 2 ≤ D.len p) {F : X → Y → ℝ}
    (hc : Continuous (Function.uncurry F)) (hn : ∀ U V, 0 ≤ F U V) (hf : Exterior D F) :
    Real.exp (-(Fintype.card P * loss j)) * E (fun U ↦ ∫ V, F U V ∂λP) ≤
      E (fun U ↦ F U (read D U)) ∧
    E (fun U ↦ F U (read D U)) ≤
      Real.exp (Fintype.card P * loss j) * E (fun U ↦ ∫ V, F U V ∂λP) := by
  refine joint t D hN hj ht hL univ hc hn hf fun U V V' hs ↦ ?_
  exact congrArg (F U) (funext fun p ↦ hs p (mem_univ p))

end Bundle

end Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D
