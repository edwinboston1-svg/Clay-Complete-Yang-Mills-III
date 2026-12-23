/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.PartOfTheTraceOfOneStepOfSU2WithASpinFromOneCutAtTheSpinThree4D
import Aperanton.CharactersOfClosedWalksAreOrthonormalAndTheLayerLessTheirTermsIsOfPositiveType4D

/-!
# The layer of SU(2) with its weight cut at a spin, and its distance from the layer

WHAT IT BINDS. `layerOf`, the layer between two slices; `vacLevel`, its level at the constant
one; `tempW`, the product of the weights of the time-like plaquettes; Wilson's weight
`wilsonP χ κ = exp (κ χ)`; `spinChar m`, `spinLevel m κ`; `tiltB m κ = ∫ exp (κ χ) χ_m`,
`tiltPoly`, `abs_tiltB_sub_le`, `abs_exp_sub_taylor_le` of the module of the ballot moments;
`taylor_eq_sum_spinChar` of the module of the cut at the spin three.

WHAT IT PROVES.
* `linkArg τ V W e`: the member of the group on the time-like plaquette over the link `e`
  between the slices `V` and `W` under the gauge members `τ`.
* `cutCoef m κ = (m + 1) spinLevel m κ`, the coefficient of `χ_m` in Wilson's weight over its
  mean; `cutW N κ = ∑_{m ≤ N} cutCoef m κ χ_m`, the weight over its mean cut at the spin `N / 2`.
* `abs_exp_sub_sum_tiltB_le`: for `2 |κ| ≤ (K + 1) / 2` and every member `g`,
  `|exp (κ χ g) - ∑_{m < K} tiltB m κ χ_m(g)| ≤ cutErr K κ`, with
  `cutErr K κ = 2 (2 |κ|)^K / K! (1 + K²)`; `tendsto_cutErr`: it tends to zero.
* `abs_cutW_sub_le`: `|cutW N κ g - exp (κ χ g) / tiltZ χ κ| ≤ cutErr (N + 1) κ`.
* `layerOf_div_vacLevel`: the layer over its level is the mean over the gauge members of the
  product over the links of the weight over its mean.
* `cutL N κ V W`: the same mean with the cut weight; `continuous_cutL`.
* `abs_layer_sub_cutL_le`, `tendsto_layerErr`, `eventually_cut`: THE DISTANCE. For
  `2 |κ| ≤ (N + 2) / 2` and all slices `V`, `W`, the layer over its level is within
  `(exp (2 |κ|) + cutErr (N + 1) κ)^n - exp (2 |κ|)^n` of `cutL N κ V W`, `n` the number of the
  links of the slice; the bound tends to zero as `N` grows.

THE FIELD IT WORKS TOWARDS. The second rung of the cold schedule of SU(2) on the route of the
raised time coupling: the layers at two time couplings are compared through their cut forms,
which are finite sums over the choices of a spin on every link.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Aperanton.LayerOfSU2WithItsWeightCutAtASpin4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D
open Aperanton.VacuumOfTheWilsonLayerAndTheFirstRungInTheUnitsOfTheLawOfTheSlice4D
open Aperanton.BondMoveDecimation4D (Plane4 tempW spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.LevelOfSU2Rises4D (tiltZ tiltZ_pos)
open Aperanton.BallotMomentsOfSU2
open Aperanton.CutOfTheSpinsAboveThree4D (taylor_eq_sum_spinChar)
open Aperanton.LinkForceSchwingerDyson4D (su2_abs_charPlaq_le_two)
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D
  (vacLevel_wilsonP)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The weight cut at a spin -/

/-- The coefficient of the character of the spin `m / 2` in Wilson's weight over its mean. -/
def cutCoef (m : ℕ) (κ : ℝ) : ℝ := ((m : ℝ) + 1) * spinLevel m κ

theorem cutCoef_zero (κ : ℝ) : cutCoef 0 κ = 1 := by
  unfold cutCoef
  rw [spinLevel_zero, Nat.cast_zero, zero_add, one_mul]

theorem cutCoef_eq (m : ℕ) (κ : ℝ) : cutCoef m κ = tiltB m κ / tiltZ χ κ := by
  have h1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  unfold cutCoef
  rw [spinLevel_eq, mul_div_assoc', mul_div_mul_left _ _ h1]

/-- Wilson's weight over its mean, cut at the spin `N / 2`. -/
def cutW (N : ℕ) (κ : ℝ) (g : SU2Group) : ℝ :=
  ∑ m : Fin (N + 1), cutCoef m κ * spinChar m g

theorem continuous_cutW (N : ℕ) (κ : ℝ) : Continuous (cutW N κ) := by
  have h : Continuous fun g : SU2Group ↦ ∑ m : Fin (N + 1), cutCoef m κ * spinChar m g :=
    continuous_finsetSum _ fun m _ ↦ continuous_const.mul (continuous_spinChar m)
  exact h

theorem cutW_eq (N : ℕ) (κ : ℝ) (g : SU2Group) :
    cutW N κ g = (∑ m ∈ Finset.range (N + 1), tiltB m κ * spinChar m g) / tiltZ χ κ := by
  unfold cutW
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ cutCoef m κ * spinChar m g) (N + 1), Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [cutCoef_eq]
  ring

/-- The bound of the distance of the sum of the characters below the spin `K / 2` from the
weight. -/
def cutErr (K : ℕ) (κ : ℝ) : ℝ :=
  2 * (2 * |κ|) ^ K / (K.factorial : ℝ) * (1 + (K : ℝ) ^ 2)

theorem cutErr_nonneg (K : ℕ) (κ : ℝ) : 0 ≤ cutErr K κ := by
  unfold cutErr
  positivity

/-- **The sum of the characters with the exact coefficients is close to the weight.** -/
theorem abs_exp_sub_sum_tiltB_le {K : ℕ} {κ : ℝ} (hK : 2 * |κ| ≤ ((K : ℝ) + 1) / 2)
    (g : SU2Group) :
    |Real.exp (κ * χ g) - ∑ m ∈ Finset.range K, tiltB m κ * spinChar m g| ≤ cutErr K κ := by
  have hε0 : 0 ≤ 2 * (2 * |κ|) ^ K / (K.factorial : ℝ) := by positivity
  have hx : |κ * χ g| ≤ 2 * |κ| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (su2_abs_charPlaq_le_two g) (abs_nonneg κ)
  -- the Taylor polynomial
  have h1 : |Real.exp (κ * χ g) - ∑ n ∈ Finset.range K, (κ * χ g) ^ n / (n.factorial : ℝ)| ≤
      2 * (2 * |κ|) ^ K / (K.factorial : ℝ) :=
    (abs_exp_sub_taylor_le (hx.trans hK)).trans (div_factorial_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx K) zero_le_two) K)
  -- the coefficients
  have h2 : |∑ m ∈ Finset.range K, tiltPoly K m κ * spinChar m g -
      ∑ m ∈ Finset.range K, tiltB m κ * spinChar m g| ≤
      2 * (2 * |κ|) ^ K / (K.factorial : ℝ) * (K : ℝ) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ m ∈ Finset.range K,
        |tiltPoly K m κ * spinChar m g - tiltB m κ * spinChar m g| ≤
          2 * (2 * |κ|) ^ K / (K.factorial : ℝ) * (K : ℝ) := by
      intro m hm
      have hmK : (m : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast Finset.mem_range.mp hm
      have e : tiltPoly K m κ * spinChar m g - tiltB m κ * spinChar m g =
          -((tiltB m κ - tiltPoly K m κ) * spinChar m g) := by ring
      rw [e, abs_neg, abs_mul]
      exact mul_le_mul (abs_tiltB_sub_le m hK) ((abs_spinChar_le m g).trans hmK)
        (abs_nonneg _) hε0
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [taylor_eq_sum_spinChar K κ g] at h1
  have h3 : Real.exp (κ * χ g) - ∑ m ∈ Finset.range K, tiltB m κ * spinChar m g =
      (Real.exp (κ * χ g) - ∑ m ∈ Finset.range K, tiltPoly K m κ * spinChar m g) +
        (∑ m ∈ Finset.range K, tiltPoly K m κ * spinChar m g -
          ∑ m ∈ Finset.range K, tiltB m κ * spinChar m g) := by ring
  rw [h3]
  refine (abs_add_le _ _).trans ?_
  have e : cutErr K κ = 2 * (2 * |κ|) ^ K / (K.factorial : ℝ) +
      2 * (2 * |κ|) ^ K / (K.factorial : ℝ) * (K : ℝ) ^ 2 := by
    unfold cutErr
    ring
  rw [e]
  exact add_le_add h1 h2

/-- The bound tends to zero. -/
theorem tendsto_cutErr (κ : ℝ) : Tendsto (fun K : ℕ ↦ cutErr K κ) atTop (𝓝 0) := by
  have h4 : Tendsto (fun K : ℕ ↦ 4 * ((4 * (2 * |κ|)) ^ K / (K.factorial : ℝ))) atTop
      (𝓝 (4 * 0)) :=
    (FloorSemiring.tendsto_pow_div_factorial_atTop (4 * (2 * |κ|))).const_mul 4
  rw [mul_zero] at h4
  refine squeeze_zero (fun K ↦ cutErr_nonneg K κ) (fun K ↦ ?_) h4
  have hK : (K : ℝ) ≤ 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self.le
  have h1 : 1 + (K : ℝ) ^ 2 ≤ 2 * 4 ^ K := by
    have h2 : (K : ℝ) ^ 2 ≤ ((2 : ℝ) ^ K) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg K) hK 2
    have h3 : ((2 : ℝ) ^ K) ^ 2 = 4 ^ K := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have h5 : (1 : ℝ) ≤ 4 ^ K := one_le_pow₀ (by norm_num)
    linarith
  have hc0 : 0 ≤ 2 * (2 * |κ|) ^ K / (K.factorial : ℝ) := by positivity
  unfold cutErr
  calc 2 * (2 * |κ|) ^ K / (K.factorial : ℝ) * (1 + (K : ℝ) ^ 2)
      ≤ 2 * (2 * |κ|) ^ K / (K.factorial : ℝ) * (2 * 4 ^ K) :=
        mul_le_mul_of_nonneg_left h1 hc0
    _ = 4 * ((4 * (2 * |κ|)) ^ K / (K.factorial : ℝ)) := by
        simp only [mul_pow]
        ring

/-- **The cut weight is close to the weight over its mean.** -/
theorem abs_cutW_sub_le {N : ℕ} {κ : ℝ} (hN : 2 * |κ| ≤ ((N : ℝ) + 2) / 2) (g : SU2Group) :
    |cutW N κ g - Real.exp (κ * χ g) / tiltZ χ κ| ≤ cutErr (N + 1) κ := by
  have hZ1 : 1 ≤ tiltZ χ κ := one_le_tiltZ κ
  have hZ0 : 0 < tiltZ χ κ := lt_of_lt_of_le one_pos hZ1
  have hK : 2 * |κ| ≤ (((N + 1 : ℕ) : ℝ) + 1) / 2 := by
    push_cast
    linarith
  have h := abs_exp_sub_sum_tiltB_le hK g
  rw [cutW_eq, ← sub_div, abs_div, abs_of_pos hZ0, abs_sub_comm]
  exact (div_le_iff₀ hZ0).mpr (h.trans (le_mul_of_one_le_right (cutErr_nonneg _ _) hZ1))

/-- The weight over its mean is at most `exp (2 |κ|)`. -/
theorem abs_weight_div_le (κ : ℝ) (g : SU2Group) :
    |Real.exp (κ * χ g) / tiltZ χ κ| ≤ Real.exp (2 * |κ|) := by
  have hZ1 : 1 ≤ tiltZ χ κ := one_le_tiltZ κ
  have hZ0 : 0 < tiltZ χ κ := lt_of_lt_of_le one_pos hZ1
  rw [abs_div, abs_of_pos hZ0, abs_of_pos (Real.exp_pos _)]
  have hx : κ * χ g ≤ 2 * |κ| := by
    calc κ * χ g ≤ |κ * χ g| := le_abs_self _
      _ = |κ| * |χ g| := abs_mul _ _
      _ ≤ |κ| * 2 := mul_le_mul_of_nonneg_left (su2_abs_charPlaq_le_two g) (abs_nonneg κ)
      _ = 2 * |κ| := mul_comm _ _
  exact (div_le_iff₀ hZ0).mpr ((Real.exp_le_exp.mpr hx).trans
    (le_mul_of_one_le_right (Real.exp_pos _).le hZ1))

/-! ## Section 2. Two products with close factors -/

/-- Two products over a finite set whose factors are within `η`, the second with factors of
size at most `B`: the products are within `(B + η)^n - B^n`. -/
theorem abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) {B η : ℝ} (hB : 0 ≤ B)
    (hη : 0 ≤ η) (hb : ∀ i ∈ s, |b i| ≤ B) (hab : ∀ i ∈ s, |a i - b i| ≤ η) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ (B + η) ^ s.card - B ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    have ih' := ih (fun j hj ↦ hb j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hab j (Finset.mem_insert_of_mem hj))
    have hbi := hb i (Finset.mem_insert_self i s)
    have habi := hab i (Finset.mem_insert_self i s)
    have hai : |a i| ≤ B + η := by
      have e : a i = b i + (a i - b i) := by ring
      rw [e]
      exact (abs_add_le _ _).trans (add_le_add hbi habi)
    have hpb : |∏ j ∈ s, b j| ≤ B ^ s.card := by
      rw [Finset.abs_prod]
      calc ∏ j ∈ s, |b j| ≤ ∏ _j ∈ s, B :=
            Finset.prod_le_prod₀ (fun j _ ↦ abs_nonneg _)
              fun j hj ↦ hb j (Finset.mem_insert_of_mem hj)
        _ = B ^ s.card := Finset.prod_const B
    have e : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
        a i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) + (a i - b i) * ∏ j ∈ s, b j := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : |a i| * |∏ j ∈ s, a j - ∏ j ∈ s, b j| ≤
        (B + η) * ((B + η) ^ s.card - B ^ s.card) :=
      mul_le_mul hai ih' (abs_nonneg _) (add_nonneg hB hη)
    have h2 : |a i - b i| * |∏ j ∈ s, b j| ≤ η * B ^ s.card :=
      mul_le_mul habi hpb (abs_nonneg _) hη
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    ring

/-! ## Section 3. The layer over its level and the layer of the cut weight -/

section Slice

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- The member of the group on the time-like plaquette over the link `e` between the slices
`V` and `W`, under the gauge members `τ` of the sites. -/
def linkArg (τ : Site3D M → SU2Group) (V W : Link3D M → SU2Group) (e : Link3D M) : SU2Group :=
  τ e.1 * W e * (τ (shiftSite3D e.1 e.2))⁻¹ * (V e)⁻¹

omit [∀ a, NeZero (M a)] in
theorem continuous_linkArg (e : Link3D M) :
    Continuous fun p : ((Link3D M → SU2Group) × (Link3D M → SU2Group)) ×
        (Site3D M → SU2Group) ↦ linkArg p.2 p.1.1 p.1.2 e := by
  unfold linkArg
  exact ((((continuous_apply e.1).comp continuous_snd).mul
    ((continuous_apply e).comp (continuous_snd.comp continuous_fst))).mul
    ((continuous_apply (shiftSite3D e.1 e.2)).comp continuous_snd).inv).mul
    ((continuous_apply e).comp (continuous_fst.comp continuous_fst)).inv

omit [∀ a, NeZero (M a)] in
theorem continuous_linkArg_gauge (V W : Link3D M → SU2Group) (e : Link3D M) :
    Continuous fun τ : Site3D M → SU2Group ↦ linkArg τ V W e := by
  unfold linkArg
  exact (((continuous_apply e.1).mul continuous_const).mul
    (continuous_apply (shiftSite3D e.1 e.2)).inv).mul continuous_const

/-- **The layer over its level** is the mean over the gauge members of the product over the
links of the weight over its mean. -/
theorem layerOf_div_vacLevel (κ : ℝ) (V W : Link3D M → SU2Group) :
    layerOf SU2Group M (wilsonP χ κ) V W / vacLevel SU2Group M (wilsonP χ κ) =
      ∫ τ, ∏ e : Link3D M, (Real.exp (κ * χ (linkArg τ V W e)) / tiltZ χ κ)
        ∂(siteHaar3D SU2Group M) := by
  have e1 : ∀ τ : Site3D M → SU2Group,
      ∏ e : Link3D M, (Real.exp (κ * χ (linkArg τ V W e)) / tiltZ χ κ) =
        tempW SU2Group (wilsonP χ κ) τ V W / vacLevel SU2Group M (wilsonP χ κ) := fun τ ↦ by
    have e0 : ∏ e : Link3D M, Real.exp (κ * χ (linkArg τ V W e)) =
        tempW SU2Group (wilsonP χ κ) τ V W := rfl
    rw [Finset.prod_div_distrib, Finset.prod_const, vacLevel_wilsonP, e0]
  simp only [e1]
  rw [integral_div]
  rfl

/-- The layer of the weight cut at the spin `N / 2`, over the mean of the weight. -/
def cutL (N : ℕ) (κ : ℝ) (V W : Link3D M → SU2Group) : ℝ :=
  ∫ τ, ∏ e : Link3D M, cutW N κ (linkArg τ V W e) ∂(siteHaar3D SU2Group M)

theorem continuous_cutL (N : ℕ) (κ : ℝ) :
    Continuous fun q : (Link3D M → SU2Group) × (Link3D M → SU2Group) ↦ cutL N κ q.1 q.2 :=
  continuous_integral_compact (siteHaar3D SU2Group M)
    (fun (q : (Link3D M → SU2Group) × (Link3D M → SU2Group)) (τ : Site3D M → SU2Group) ↦
      ∏ e : Link3D M, cutW N κ (linkArg τ q.1 q.2 e))
    (continuous_finsetProd _ fun e _ ↦ (continuous_cutW N κ).comp (continuous_linkArg e))

/-- **The distance of the layer of the cut weight from the layer over its level.** -/
theorem abs_layer_sub_cutL_le {N : ℕ} {κ : ℝ} (hN : 2 * |κ| ≤ ((N : ℝ) + 2) / 2)
    (V W : Link3D M → SU2Group) :
    |layerOf SU2Group M (wilsonP χ κ) V W / vacLevel SU2Group M (wilsonP χ κ) -
        cutL N κ V W| ≤
      (Real.exp (2 * |κ|) + cutErr (N + 1) κ) ^ (Finset.univ : Finset (Link3D M)).card -
        Real.exp (2 * |κ|) ^ (Finset.univ : Finset (Link3D M)).card := by
  have hc1 : Continuous fun τ : Site3D M → SU2Group ↦
      ∏ e : Link3D M, (Real.exp (κ * χ (linkArg τ V W e)) / tiltZ χ κ) :=
    continuous_finsetProd _ fun e _ ↦ (Real.continuous_exp.comp (continuous_const.mul
      ((continuous_charPlaq SU2Group su2FundRep).comp
        (continuous_linkArg_gauge V W e)))).div_const _
  have hc2 : Continuous fun τ : Site3D M → SU2Group ↦
      ∏ e : Link3D M, cutW N κ (linkArg τ V W e) :=
    continuous_finsetProd _ fun e _ ↦ (continuous_cutW N κ).comp
      (continuous_linkArg_gauge V W e)
  have hi1 := hc1.integrable_of_hasCompactSupport (μ := siteHaar3D SU2Group M)
    (HasCompactSupport.of_compactSpace _)
  have hi2 := hc2.integrable_of_hasCompactSupport (μ := siteHaar3D SU2Group M)
    (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ τ : Site3D M → SU2Group,
      ‖∏ e : Link3D M, (Real.exp (κ * χ (linkArg τ V W e)) / tiltZ χ κ) -
        ∏ e : Link3D M, cutW N κ (linkArg τ V W e)‖ ≤
      (Real.exp (2 * |κ|) + cutErr (N + 1) κ) ^ (Finset.univ : Finset (Link3D M)).card -
        Real.exp (2 * |κ|) ^ (Finset.univ : Finset (Link3D M)).card := fun τ ↦ by
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact abs_prod_sub_prod_le Finset.univ _ _ (Real.exp_pos _).le (cutErr_nonneg _ _)
      (fun e _ ↦ abs_weight_div_le κ _) fun e _ ↦ abs_cutW_sub_le hN _
  rw [layerOf_div_vacLevel]
  unfold cutL
  rw [← integral_sub hi1 hi2, ← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const (μ := siteHaar3D SU2Group M)
    (Filter.Eventually.of_forall hpt)
  rw [probReal_univ, mul_one] at h
  exact h

/-- The bound of the distance tends to zero. -/
theorem tendsto_layerErr (κ : ℝ) (n : ℕ) :
    Tendsto (fun N : ℕ ↦ (Real.exp (2 * |κ|) + cutErr (N + 1) κ) ^ n -
      Real.exp (2 * |κ|) ^ n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ ↦ cutErr (N + 1) κ) atTop (𝓝 0) :=
    (tendsto_cutErr κ).comp (tendsto_add_atTop_nat 1)
  have h2 := ((h1.const_add (Real.exp (2 * |κ|))).pow n).sub_const (Real.exp (2 * |κ|) ^ n)
  rw [add_zero, sub_self] at h2
  exact h2

/-- The cut is above the coupling from some spin on. -/
theorem eventually_cut (κ : ℝ) : ∀ᶠ N : ℕ in atTop, 2 * |κ| ≤ ((N : ℝ) + 2) / 2 := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (4 * |κ|)
  filter_upwards [h] with N hN
  linarith

end Slice

end

end Aperanton.LayerOfSU2WithItsWeightCutAtASpin4D
