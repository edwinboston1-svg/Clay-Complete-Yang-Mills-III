/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CompactHaarPeterWeyl
import Aperanton.IntraBlockFibreWeld4D

/-!
# The integral over a torus of the wave of an integer matrix, at small charge

Namespace `Aperanton.TorusIntegralOfAnIntegerMatrix4D`.

An integer matrix `D` with rows `F` and columns `E` is a homomorphism of tori: it takes a circle
number at every column to a circle number at every row (`torusHom`). The weight
`exp (- r² ∑ f, (1 - Re (torusHom D U f)))` is the weight of the wave of light when `E` is the set
of the links of a box, `F` the set of its squares and `D` the curl.

## What it proves

1. `exists_energy_ge`: an integer matrix `B` whose angles are all whole only at whole points
   (`Whole B`) has on the cube of one turn an energy of at least a constant times the square of the
   distance from the centre.
2. `tendsto_cube_integral`: for such a `B` with `m` columns, `(√(2 π) r) ^ m` times the integral of
   the weight over the cube goes to `1 / √(det (Bᵀ B))` as `r` grows (Laplace's method: the variable
   is stretched by `2 π r`, the stretched weights stay under one Gaussian by 1, and go to
   `exp (- |B y|² / 2)` at every point).
3. `map_turnOnce`, `integral_torus`: Haar's measure on the circle, and on a torus, is the image of
   the length of one turn.
4. `map_torusHom`: a homomorphism of tori whose integer matrix has a right inverse takes Haar's
   measure to Haar's measure.
5. `tendsto_torus_integral`: if `D = B P` with `P S = 1` and `Whole B`, the integral over the torus
   of the columns of `D` obeys the limit of 2 with the matrix `B`: the directions along which the
   weight does not change are integrated out, at the price `1`.

## The controls

For one row, one column and the entry `1` the limit is that of the total of one square,
`√(2 π) r ∫ exp (- r² (1 - cos (2 π u))) du → 1`. For the entry `2` there are two minima in the cube
and `Whole` is false (at `u = 1/2` the angle is `1`).

## The field it works towards

The total of light on a box at small charge, the statement of Section 10.6 of the preprint on the
crossing number of light.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Finset Matrix
open Aperanton.BalabanMultiscaleDescent4D Aperanton.DressedBlockedTheory4D

namespace Aperanton.TorusIntegralOfAnIntegerMatrix4D

noncomputable section

variable {κ F E : Type*} [Fintype κ] [Fintype F] [Fintype E]

/-! ## The angles of an integer matrix -/

/-- The angle at the row `f`, in full turns. -/
def ang (B : Matrix F κ ℤ) (u : κ → ℝ) (f : F) : ℝ := ∑ i, (B f i : ℝ) * u i

/-- The energy of the wave: the sum of `1 - cos` of the angles over the rows. -/
def energy (B : Matrix F κ ℤ) (u : κ → ℝ) : ℝ :=
  ∑ f, (1 - Real.cos (2 * Real.pi * ang B u f))

/-- The angles of `B` are all whole only at whole points. -/
def Whole (B : Matrix F κ ℤ) : Prop :=
  ∀ u : κ → ℝ, (∀ f, ∃ k : ℤ, ang B u f = k) → ∀ i, ∃ k : ℤ, u i = k

/-- The matrix of the scalar products of the columns of `B`. -/
def gram (B : Matrix F κ ℤ) : Matrix κ κ ℝ :=
  (B.map (Int.cast : ℤ → ℝ))ᵀ * B.map (Int.cast : ℤ → ℝ)

omit [Fintype F] in
lemma ang_smul (B : Matrix F κ ℤ) (t : ℝ) (u : κ → ℝ) (f : F) :
    ang B (t • u) f = t * ang B u f := by
  unfold ang
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

omit [Fintype F] in
lemma ang_add (B : Matrix F κ ℤ) (u v : κ → ℝ) (f : F) :
    ang B (u + v) f = ang B u f + ang B v f := by
  unfold ang
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.add_apply, mul_add]

lemma continuous_energy (B : Matrix F κ ℤ) : Continuous (energy B) := by
  unfold energy ang
  fun_prop

lemma energy_nonneg (B : Matrix F κ ℤ) (u : κ → ℝ) : 0 ≤ energy B u :=
  Finset.sum_nonneg fun _ _ ↦ sub_nonneg.mpr (Real.cos_le_one _)

omit [Fintype F] in
lemma eq_zero_of_ang_eq_zero {B : Matrix F κ ℤ} (hB : Whole B) {u : κ → ℝ}
    (hu : ∀ f, ang B u f = 0) : u = 0 := by
  funext i
  by_contra hi
  have hi' : u i ≠ 0 := hi
  obtain ⟨k, hk⟩ := hB ((1 / (2 * u i)) • u)
    (fun f ↦ ⟨0, by rw [ang_smul, hu f, mul_zero, Int.cast_zero]⟩) i
  have h1 : (1 / (2 * u i)) * u i = 1 / 2 := by field_simp
  rw [Pi.smul_apply, smul_eq_mul, h1] at hk
  have h2 : (2 * k : ℤ) = 1 := by
    have h3 : (2 : ℝ) * (k : ℝ) = 1 := by rw [← hk]; norm_num
    exact_mod_cast h3
  omega

omit [Fintype κ] in
lemma gram_isHermitian (B : Matrix F κ ℤ) : (gram B).IsHermitian := by
  unfold gram Matrix.IsHermitian
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_transpose]

lemma quadFormMat_gram (B : Matrix F κ ℤ) (v : κ → ℝ) :
    quadFormMat (gram B) v = ∑ f, ang B v f ^ 2 := by
  have h1 : ∀ i j, v i * gram B i j * v j = ∑ f, ((B f i : ℝ) * v i) * ((B f j : ℝ) * v j) := by
    intro i j
    unfold gram
    rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.map_apply]
    ring
  unfold quadFormMat ang
  simp_rw [h1]
  have h2 : ∀ f : F, (∑ i, (B f i : ℝ) * v i) ^ 2 =
      ∑ i, ∑ j, ((B f i : ℝ) * v i) * ((B f j : ℝ) * v j) := fun f ↦ by
    rw [sq, Finset.sum_mul_sum]
  simp_rw [h2]
  exact (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans Finset.sum_comm

lemma exists_coercive {B : Matrix F κ ℤ} (hB : Whole B) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : κ → ℝ, c * ∑ i, u i ^ 2 ≤ ∑ f, ang B u f ^ 2 := by
  let ℓ : (κ → ℝ) →ₗ[ℝ] (F → ℝ) :=
    { toFun := fun u f ↦ ang B u f
      map_add' := fun u v ↦ by funext f; exact ang_add B u v f
      map_smul' := fun t u ↦ by
        funext f
        simp only [ang_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul] }
  have hℓ : ∀ u f, ℓ u f = ang B u f := fun _ _ ↦ rfl
  have hker : LinearMap.ker ℓ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u hu
    exact eq_zero_of_ang_eq_zero hB fun f ↦ (hℓ u f).symm.trans (congrFun hu f)
  obtain ⟨K, hK, hanti⟩ := ℓ.exists_antilipschitzWith hker
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hb : ∀ u : κ → ℝ, ‖u‖ ≤ K * ‖ℓ u‖ := fun u ↦ by
    have h := hanti.le_mul_dist u 0
    rwa [map_zero, dist_zero_right, dist_zero_right] at h
  have h1 : ∀ u : κ → ℝ, ‖ℓ u‖ ^ 2 ≤ ∑ f, ang B u f ^ 2 := fun u ↦ by
    have h : ‖ℓ u‖ ≤ Real.sqrt (∑ f, ang B u f ^ 2) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun f ↦ ?_
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, hℓ]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun f ↦ ang B u f ^ 2)
        (fun f _ ↦ sq_nonneg _) (Finset.mem_univ f))
    calc ‖ℓ u‖ ^ 2 ≤ Real.sqrt (∑ f, ang B u f ^ 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = _ := Real.sq_sqrt (Finset.sum_nonneg fun f _ ↦ sq_nonneg _)
  have h2 : ∀ u : κ → ℝ, ∑ i, u i ^ 2 ≤ ((Fintype.card κ : ℝ) + 1) * ‖u‖ ^ 2 := fun u ↦ by
    calc ∑ i, u i ^ 2 ≤ ∑ _i : κ, ‖u‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs, ← Real.norm_eq_abs]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u i) 2
      _ = (Fintype.card κ : ℝ) * ‖u‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := by nlinarith [sq_nonneg ‖u‖]
  have hcard : (0 : ℝ) < (Fintype.card κ : ℝ) + 1 := by positivity
  refine ⟨1 / (((Fintype.card κ : ℝ) + 1) * (K : ℝ) ^ 2), by positivity, fun u ↦ ?_⟩
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  have h3 : ‖u‖ ^ 2 ≤ (K * ‖ℓ u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hb u) 2
  calc ∑ i, u i ^ 2 ≤ ((Fintype.card κ : ℝ) + 1) * ‖u‖ ^ 2 := h2 u
    _ ≤ ((Fintype.card κ : ℝ) + 1) * (K * ‖ℓ u‖) ^ 2 := mul_le_mul_of_nonneg_left h3 hcard.le
    _ = ‖ℓ u‖ ^ 2 * (((Fintype.card κ : ℝ) + 1) * (K : ℝ) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h1 u) (by positivity)

/-! ## The energy on the cube of one turn -/

lemma abs_ang_le (B : Matrix F κ ℤ) (u : κ → ℝ) (f : F) :
    |ang B u f| ≤ (∑ g, ∑ i, |(B g i : ℝ)| + 1) * ‖u‖ := by
  have h1 : |ang B u f| ≤ (∑ i, |(B f i : ℝ)|) * ‖u‖ := by
    unfold ang
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm u i
  have h2 : ∑ i, |(B f i : ℝ)| ≤ ∑ g, ∑ i, |(B g i : ℝ)| :=
    Finset.single_le_sum (f := fun g ↦ ∑ i, |(B g i : ℝ)|)
      (fun g _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg _) (Finset.mem_univ f)
  exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- **THE ENERGY ON THE CUBE OF ONE TURN.** If the angles of `B` are all whole only at whole points,
the energy on the cube of one turn is at least a constant times the square of the distance from
its centre. -/
theorem exists_energy_ge {B : Matrix F κ ℤ} (hB : Whole B) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : κ → ℝ, (∀ i, |u i| ≤ 1 / 2) → c * ∑ i, u i ^ 2 ≤ energy B u := by
  obtain ⟨c₁, hc₁, h₁⟩ := exists_coercive hB
  set b : ℝ := ∑ g, ∑ i, |(B g i : ℝ)| + 1 with hb
  have hb0 : 0 < b := by
    have : 0 ≤ ∑ g, ∑ i, |(B g i : ℝ)| :=
      Finset.sum_nonneg fun g _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    linarith
  have hang : ∀ (u : κ → ℝ) f, |ang B u f| ≤ b * ‖u‖ := fun u f ↦ abs_ang_le B u f
  set C : Set (κ → ℝ) := (Set.univ.pi fun _ ↦ Set.Icc (-(1 / 2) : ℝ) (1 / 2)) ∩
    {u | 1 / (2 * b) ≤ ‖u‖} with hC
  have hCc : IsCompact C := (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hpos : ∀ u ∈ C, 0 < energy B u := by
    rintro u ⟨hu, hun⟩
    refine lt_of_le_of_ne (energy_nonneg B u) fun h0 ↦ ?_
    have h1 : ∀ f, Real.cos (2 * Real.pi * ang B u f) = 1 := fun f ↦ by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun f _ ↦
        sub_nonneg.mpr (Real.cos_le_one (2 * Real.pi * ang B u f)))).mp h0.symm f
          (Finset.mem_univ f)
      linarith
    have h2 : ∀ f, ∃ k : ℤ, ang B u f = k := fun f ↦ by
      obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp (h1 f)
      refine ⟨k, ?_⟩
      have h3 : (2 * Real.pi) * ang B u f = (2 * Real.pi) * k := by rw [← hk]; ring
      exact mul_left_cancel₀ Real.two_pi_pos.ne' h3
    have h3 : u = 0 := by
      funext i
      obtain ⟨k, hk⟩ := hB u h2 i
      have hi := hu i (Set.mem_univ i)
      have a1 : (-1 : ℝ) < (k : ℝ) := by rw [← hk]; linarith [hi.1]
      have a2 : (k : ℝ) < 1 := by rw [← hk]; linarith [hi.2]
      have a1' : (-1 : ℤ) < k := by exact_mod_cast a1
      have a2' : k < (1 : ℤ) := by exact_mod_cast a2
      have hk0 : k = 0 := by omega
      have h5 : (k : ℝ) = 0 := by rw [hk0, Int.cast_zero]
      exact hk.trans h5
    have h4 : 1 / (2 * b) ≤ ‖u‖ := hun
    rw [h3, norm_zero] at h4
    exact absurd h4 (not_le.mpr (by positivity))
  obtain ⟨s, hs, hsC⟩ : ∃ s : ℝ, 0 < s ∧ ∀ u ∈ C, s ≤ energy B u := by
    rcases C.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun u hu ↦ by rw [he] at hu; exact absurd hu (Set.notMem_empty u)⟩
    · obtain ⟨u₀, hu₀, hmin⟩ := hCc.exists_isMinOn hne (continuous_energy B).continuousOn
      exact ⟨energy B u₀, hpos u₀ hu₀, fun u hu ↦ isMinOn_iff.mp hmin u hu⟩
  have hcard : (0 : ℝ) < (Fintype.card κ : ℝ) + 1 := by positivity
  refine ⟨min (8 * c₁) (s / ((Fintype.card κ : ℝ) + 1)),
    lt_min (by positivity) (by positivity), fun u hu ↦ ?_⟩
  have hsum0 : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  by_cases hsm : ‖u‖ ≤ 1 / (2 * b)
  · have h2 : ∀ f, 8 * ang B u f ^ 2 ≤ 1 - Real.cos (2 * Real.pi * ang B u f) := fun f ↦ by
      have h3 : |ang B u f| ≤ 1 / 2 := by
        refine (hang u f).trans ?_
        calc b * ‖u‖ ≤ b * (1 / (2 * b)) := mul_le_mul_of_nonneg_left hsm hb0.le
          _ = 1 / 2 := by field_simp
      have h4 : |2 * Real.pi * ang B u f| ≤ Real.pi := by
        rw [abs_mul, abs_of_pos Real.two_pi_pos]
        nlinarith [Real.pi_pos]
      have h5 := Real.cos_le_one_sub_mul_cos_sq h4
      have h6 : 2 / Real.pi ^ 2 * (2 * Real.pi * ang B u f) ^ 2 = 8 * ang B u f ^ 2 := by
        have := Real.pi_ne_zero
        field_simp
        ring
      linarith
    calc min (8 * c₁) (s / ((Fintype.card κ : ℝ) + 1)) * ∑ i, u i ^ 2
        ≤ 8 * c₁ * ∑ i, u i ^ 2 := mul_le_mul_of_nonneg_right (min_le_left _ _) hsum0
      _ = 8 * (c₁ * ∑ i, u i ^ 2) := by ring
      _ ≤ 8 * ∑ f, ang B u f ^ 2 := mul_le_mul_of_nonneg_left (h₁ u) (by norm_num)
      _ = ∑ f, 8 * ang B u f ^ 2 := Finset.mul_sum _ _ _
      _ ≤ energy B u := Finset.sum_le_sum fun f _ ↦ h2 f
  · have hmem : u ∈ C := ⟨fun i _ ↦ abs_le.mp (hu i), (not_le.mp hsm).le⟩
    have hsq : ∑ i, u i ^ 2 ≤ (Fintype.card κ : ℝ) + 1 := by
      calc ∑ i, u i ^ 2 ≤ ∑ _i : κ, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have h := hu i
            rw [← sq_abs]
            nlinarith [abs_nonneg (u i)]
        _ = (Fintype.card κ : ℝ) := by simp
        _ ≤ _ := by linarith
    calc min (8 * c₁) (s / ((Fintype.card κ : ℝ) + 1)) * ∑ i, u i ^ 2
        ≤ s / ((Fintype.card κ : ℝ) + 1) * ((Fintype.card κ : ℝ) + 1) :=
          mul_le_mul (min_le_right _ _) hsq hsum0 (by positivity)
      _ = s := by field_simp
      _ ≤ _ := hsC u hmem

/-! ## Laplace's method on the cube -/

/-- The cube of one turn in every direction. -/
def cube (κ : Type*) : Set (κ → ℝ) := Set.univ.pi fun _ ↦ Set.Ioc (-(1 / 2) : ℝ) (1 / 2)

omit [Fintype κ] in
lemma measurableSet_cube [Finite κ] : MeasurableSet (cube κ) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc

lemma tendsto_mul_one_sub_cos (a : ℝ) :
    Tendsto (fun r : ℝ ↦ r ^ 2 * (1 - Real.cos (a / r))) atTop (𝓝 (a ^ 2 / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun r : ℝ ↦ a ^ 4 * (5 / 96) * (r ^ 2)⁻¹) atTop (𝓝 0) := by
    have h : Tendsto (fun r : ℝ ↦ (r ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
    simpa using h.const_mul (a ^ 4 * (5 / 96))
  refine squeeze_zero' (Eventually.of_forall fun r ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (max 1 |a|)] with r hr
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hra : |a| ≤ r := (le_max_right _ _).trans hr
  have hr0 : 0 < r := one_pos.trans_le hr1
  have hx : |a / r| ≤ 1 := by rw [abs_div, abs_of_pos hr0, div_le_one hr0]; exact hra
  have h := Real.cos_bound hx
  have hr2 : (0 : ℝ) < r ^ 2 := by positivity
  have e0 : r ^ 2 * (a / r) ^ 2 = a ^ 2 := by
    rw [div_pow]; exact mul_div_cancel₀ _ hr2.ne'
  have e1 : r ^ 2 * (1 - Real.cos (a / r)) - a ^ 2 / 2 =
      -(r ^ 2 * (Real.cos (a / r) - (1 - (a / r) ^ 2 / 2))) := by
    linear_combination (1 / 2 : ℝ) * e0
  rw [Real.norm_eq_abs, e1, abs_neg, abs_mul, abs_of_pos hr2]
  calc r ^ 2 * |Real.cos (a / r) - (1 - (a / r) ^ 2 / 2)|
      ≤ r ^ 2 * (|a / r| ^ 4 * (5 / 96)) := mul_le_mul_of_nonneg_left h hr2.le
    _ = a ^ 4 * (5 / 96) * (r ^ 2)⁻¹ := by
      have h4 : |a / r| ^ 4 = (a / r) ^ 4 := Even.pow_abs (by decide) _
      have h5 : r ^ 2 * (r ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hr2.ne'
      rw [h4]
      linear_combination (a ^ 4 * (5 / 96) * (r ^ 2)⁻¹) * h5

lemma integrable_exp_neg_mul_sum_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun y : κ → ℝ ↦ Real.exp (-(a * ∑ i, y i ^ 2))) := by
  classical
  have hq : ∀ v : κ → ℝ, quadFormMat ((2 * a) • (1 : Matrix κ κ ℝ)) v = 2 * a * ∑ i, v i ^ 2 := by
    intro v
    unfold quadFormMat
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]; ring
    · intro j _ hj
      rw [Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hj), smul_zero, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hherm : ((2 * a) • (1 : Matrix κ κ ℝ)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul, Matrix.transpose_one]
  obtain ⟨_, hint, _⟩ := gaussian_multidim_integral_eq_det ((2 * a) • (1 : Matrix κ κ ℝ)) hherm
    (c_min := 2 * a) (by positivity) (fun v ↦ (hq v).ge)
  refine hint.congr (Eventually.of_forall fun v ↦ ?_)
  simp only [hq]
  congr 1
  ring

/-- **LAPLACE'S METHOD ON THE CUBE OF ONE TURN.** If the angles of the integer matrix `B` with `m`
columns are all whole only at whole points, `det (Bᵀ B)` is positive, and `(√(2 π) r) ^ m` times
the integral of `exp (- r² E)` over the cube, `E` the energy of `B`, goes to `1 / √(det (Bᵀ B))`. -/
theorem tendsto_cube_integral [DecidableEq κ] {B : Matrix F κ ℤ} (hB : Whole B) :
    0 < (gram B).det ∧
      Tendsto (fun r : ℝ ↦ (Real.sqrt (2 * Real.pi) * r) ^ Fintype.card κ *
        ∫ u in cube κ, Real.exp (-(r ^ 2 * energy B u))) atTop
        (𝓝 (1 / Real.sqrt (gram B).det)) := by
  obtain ⟨c₁, hc₁, h₁⟩ := exists_coercive hB
  obtain ⟨c, hc, hcube⟩ := exists_energy_ge hB
  obtain ⟨hdet, _, hZ⟩ := gaussian_multidim_integral_eq_det (gram B) (gram_isHermitian B) hc₁
    (fun v ↦ by rw [quadFormMat_gram]; exact h₁ v)
  refine ⟨hdet, ?_⟩
  have hpi := Real.pi_pos
  have habs : ∀ {v : κ → ℝ}, v ∈ cube κ → ∀ i, |v i| ≤ 1 / 2 := fun {v} hv i ↦ by
    have h := hv i (Set.mem_univ i)
    exact abs_le.mpr ⟨h.1.le, h.2⟩
  let g : ℝ → (κ → ℝ) → ℝ := fun r y ↦
    (cube κ).indicator (fun u ↦ Real.exp (-(r ^ 2 * energy B u))) ((2 * Real.pi * r)⁻¹ • y)
  have hlim : Tendsto (fun r ↦ ∫ y, g r y) atTop (𝓝 (multidimGaussZ (gram B))) := by
    unfold multidimGaussZ
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ Real.exp (-(c / (2 * Real.pi) ^ 2 * ∑ i, y i ^ 2))) ?_ ?_
      (integrable_exp_neg_mul_sum_sq (by positivity)) ?_
    · refine Eventually.of_forall fun r ↦ ?_
      have h1 : Measurable ((cube κ).indicator fun u ↦ Real.exp (-(r ^ 2 * energy B u))) :=
        ((Real.continuous_exp.comp ((continuous_const.mul
          (continuous_energy B)).neg)).measurable).indicator measurableSet_cube
      exact (h1.comp (continuous_const_smul ((2 * Real.pi * r)⁻¹)).measurable).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      refine Eventually.of_forall fun y ↦ ?_
      by_cases hy : (2 * Real.pi * r)⁻¹ • y ∈ cube κ
      · have h0 : g r y = Real.exp (-(r ^ 2 * energy B ((2 * Real.pi * r)⁻¹ • y))) :=
          Set.indicator_of_mem hy _
        rw [h0, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.mpr (neg_le_neg ?_)
        have h2 := hcube _ (habs hy)
        have h3 : ∑ i, ((2 * Real.pi * r)⁻¹ • y) i ^ 2 =
            ((2 * Real.pi * r)⁻¹) ^ 2 * ∑ i, y i ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [Pi.smul_apply, smul_eq_mul, mul_pow]
        rw [h3] at h2
        calc c / (2 * Real.pi) ^ 2 * ∑ i, y i ^ 2
            = r ^ 2 * (c * (((2 * Real.pi * r)⁻¹) ^ 2 * ∑ i, y i ^ 2)) := by
              have hr2 : r ^ 2 * (r ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
              linear_combination (-(c / (2 * Real.pi) ^ 2 * ∑ i, y i ^ 2)) * hr2
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
      · have h0 : g r y = 0 := Set.indicator_of_notMem hy _
        rw [h0, norm_zero]
        exact (Real.exp_pos _).le
    · refine Eventually.of_forall fun y ↦ ?_
      have hin : ∀ᶠ r : ℝ in atTop, (2 * Real.pi * r)⁻¹ • y ∈ cube κ := by
        have h1 : ∀ i, ∀ᶠ r : ℝ in atTop, (2 * Real.pi * r)⁻¹ * y i ∈
            Set.Ioc (-(1 / 2) : ℝ) (1 / 2) := fun i ↦ by
          have h2 : Tendsto (fun r : ℝ ↦ (2 * Real.pi * r)⁻¹ * y i) atTop (𝓝 0) := by
            have h3 : Tendsto (fun r : ℝ ↦ (2 * Real.pi * r)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop Real.two_pi_pos)
            simpa using h3.mul_const (y i)
          exact h2.eventually_mem (Ioc_mem_nhds (by norm_num) (by norm_num))
        filter_upwards [Filter.eventually_all.mpr h1] with r hr i _
        exact hr i
      have hE : Tendsto (fun r : ℝ ↦ r ^ 2 * energy B ((2 * Real.pi * r)⁻¹ • y)) atTop
          (𝓝 (∑ f, ang B y f ^ 2 / 2)) := by
        have h1 : Tendsto (fun r : ℝ ↦ ∑ f, r ^ 2 * (1 - Real.cos (ang B y f / r))) atTop
            (𝓝 (∑ f, ang B y f ^ 2 / 2)) :=
          tendsto_finsetSum _ fun f _ ↦ tendsto_mul_one_sub_cos (ang B y f)
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        unfold energy
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        have h2 : 2 * Real.pi * ang B ((2 * Real.pi * r)⁻¹ • y) f = ang B y f / r := by
          rw [ang_smul]; field_simp
        rw [h2]
      have h4 : -(1 / 2 : ℝ) * quadFormMat (gram B) y = -∑ f, ang B y f ^ 2 / 2 := by
        rw [quadFormMat_gram, ← Finset.sum_div]; ring
      rw [h4]
      refine ((Real.continuous_exp.tendsto _).comp hE.neg).congr' ?_
      filter_upwards [hin] with r hr
      have h5 : g r y = Real.exp (-(r ^ 2 * energy B ((2 * Real.pi * r)⁻¹ • y))) :=
        Set.indicator_of_mem hr _
      exact h5.symm
  have hs2 : (0 : ℝ) < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr Real.two_pi_pos
  have hfinal : Tendsto (fun r ↦ (Real.sqrt (2 * Real.pi) ^ Fintype.card κ)⁻¹ * ∫ y, g r y) atTop
      (𝓝 (1 / Real.sqrt (gram B).det)) := by
    have h := hlim.const_mul ((Real.sqrt (2 * Real.pi) ^ Fintype.card κ)⁻¹)
    rw [hZ] at h
    have h5 : (Real.sqrt (2 * Real.pi) ^ Fintype.card κ)⁻¹ *
        (Real.sqrt (2 * Real.pi) ^ Fintype.card κ / Real.sqrt (gram B).det) =
        1 / Real.sqrt (gram B).det := by
      have h6 : Real.sqrt (2 * Real.pi) ^ Fintype.card κ ≠ 0 := (pow_pos hs2 _).ne'
      field_simp
    rwa [h5] at h
  refine hfinal.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have h1 : ∫ y, g r y = (2 * Real.pi * r) ^ Fintype.card κ *
      ∫ u in cube κ, Real.exp (-(r ^ 2 * energy B u)) := by
    have h2 := Measure.integral_comp_inv_smul (volume : Measure (κ → ℝ))
      ((cube κ).indicator fun u ↦ Real.exp (-(r ^ 2 * energy B u))) (2 * Real.pi * r)
    rw [integral_indicator measurableSet_cube, Module.finrank_fintype_fun_eq_card,
      abs_of_pos (by positivity), smul_eq_mul] at h2
    exact h2
  rw [h1, ← mul_assoc]
  congr 1
  have h3 : (2 * Real.pi * r) = Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi) * r) := by
    rw [← mul_assoc, Real.mul_self_sqrt Real.two_pi_pos.le]
  have h6 : Real.sqrt (2 * Real.pi) ^ Fintype.card κ ≠ 0 := (pow_pos hs2 _).ne'
  rw [h3, mul_pow, ← mul_assoc, inv_mul_cancel₀ h6, one_mul]

/-! ## Haar's measure on the circle and on a torus -/

lemma continuous_re_circle : Continuous fun z : Circle ↦ (z : ℂ).re :=
  Complex.continuous_re.comp continuous_subtype_val

/-- The circle, run through once. -/
def turnOnce (t : ℝ) : Circle := Circle.exp (2 * Real.pi * t)

lemma continuous_turnOnce : Continuous turnOnce :=
  Circle.exp.continuous.comp (continuous_const.mul continuous_id)

/-- **HAAR'S MEASURE ON THE CIRCLE IS THE IMAGE OF THE LENGTH OF ONE TURN.** -/
theorem map_turnOnce :
    (volume.restrict (Set.Ioc (-(1 / 2) : ℝ) (1 / 2))).map turnOnce = probHaar Circle := by
  have h1 := (UnitAddCircle.measurePreserving_mk (-(1 / 2))).map_eq
  have h2 : (-(1 / 2) : ℝ) + 1 = 1 / 2 := by norm_num
  rw [h2] at h1
  have hc : Measurable (AddCircle.toCircle : UnitAddCircle → Circle) :=
    AddCircle.continuous_toCircle.measurable
  have hfun : turnOnce =
      (AddCircle.toCircle : UnitAddCircle → Circle) ∘ ((↑) : ℝ → UnitAddCircle) := by
    funext t
    simp only [turnOnce, Function.comp_apply, AddCircle.toCircle_apply_mk, div_one]
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  rw [hfun, ← Measure.map_map hc
    (UnitAddCircle.measurePreserving_mk (-(1 / 2))).measurable, h1]
  have : IsProbabilityMeasure
      (Measure.map (AddCircle.toCircle : UnitAddCircle → Circle) volume) :=
    (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr inferInstance
  have : Measure.IsMulLeftInvariant
      (Measure.map (AddCircle.toCircle : UnitAddCircle → Circle) volume) := ⟨fun z ↦ by
    obtain ⟨a, ha⟩ : ∃ a : UnitAddCircle, AddCircle.toCircle a = z :=
      ⟨(AddCircle.homeomorphCircle one_ne_zero).symm z, by
        rw [← AddCircle.homeomorphCircle_apply one_ne_zero, Homeomorph.apply_symm_apply]⟩
    rw [← ha, Measure.map_map (measurable_const_mul _) hc]
    have h3 : (fun x ↦ AddCircle.toCircle a * x) ∘ (AddCircle.toCircle : UnitAddCircle → Circle) =
        (AddCircle.toCircle : UnitAddCircle → Circle) ∘ (fun x ↦ a + x) := by
      funext x
      simp only [Function.comp_apply, AddCircle.toCircle_add]
    rw [h3, ← Measure.map_map hc (measurable_const_add a), map_add_left_eq_self]⟩
  exact eq_probHaar_of_isMulLeftInvariant_prob Circle _

/-- **THE INTEGRAL OVER A TORUS** is the integral over the cube of one turn. -/
theorem integral_torus (g : (κ → Circle) → ℝ) (hg : Continuous g) :
    ∫ W, g W ∂(Measure.pi fun _ : κ ↦ probHaar Circle) =
      ∫ u in cube κ, g (fun i ↦ turnOnce (u i)) := by
  have hm : Measurable turnOnce := continuous_turnOnce.measurable
  have h1 : (Measure.pi fun _ : κ ↦ probHaar Circle) =
      (volume.restrict (cube κ)).map (fun (u : κ → ℝ) i ↦ turnOnce (u i)) := by
    have : ∀ _i : κ, SigmaFinite
        ((volume.restrict (Set.Ioc (-(1 / 2) : ℝ) (1 / 2))).map turnOnce) := fun _ ↦ by
      rw [map_turnOnce]; infer_instance
    have h := Measure.pi_map_pi (ι := κ)
      (μ := fun _ : κ ↦ volume.restrict (Set.Ioc (-(1 / 2) : ℝ) (1 / 2)))
      (f := fun _ ↦ turnOnce) (fun _ ↦ hm.aemeasurable)
    have h2 : (volume.restrict (cube κ) : Measure (κ → ℝ)) =
        Measure.pi fun _ : κ ↦ volume.restrict (Set.Ioc (-(1 / 2) : ℝ) (1 / 2)) := by
      rw [cube, volume_pi, Measure.restrict_pi_pi]
    rw [h2, h]
    congr 1
    funext _
    exact map_turnOnce.symm
  rw [h1, integral_map]
  · exact (measurable_pi_iff.mpr fun i ↦ hm.comp (measurable_pi_apply i)).aemeasurable
  · exact hg.aestronglyMeasurable

/-! ## The homomorphism of tori of an integer matrix -/

/-- The homomorphism of tori of an integer matrix. -/
def torusHom (P : Matrix κ E ℤ) (U : E → Circle) (i : κ) : Circle := ∏ e, U e ^ P i e

lemma zpow_finsetSum {G ι : Type*} [CommGroup G] (s : Finset ι) (a : G) (n : ι → ℤ) :
    a ^ (∑ i ∈ s, n i) = ∏ i ∈ s, a ^ n i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, _root_.zpow_add, ih]

omit [Fintype κ] in
lemma continuous_torusHom (P : Matrix κ E ℤ) : Continuous (torusHom P) := by
  refine continuous_pi fun i ↦ ?_
  unfold torusHom
  exact continuous_finsetProd _ fun e _ ↦ (continuous_apply e).zpow _

omit [Fintype F] in
lemma torusHom_mul (B : Matrix F κ ℤ) (P : Matrix κ E ℤ) (U : E → Circle) :
    torusHom (B * P) U = torusHom B (torusHom P U) := by
  funext f
  unfold torusHom
  have h1 : ∀ e, U e ^ (B * P) f e = ∏ i, U e ^ (B f i * P i e) := fun e ↦ by
    rw [Matrix.mul_apply, zpow_finsetSum]
  have h2 : ∀ i, (∏ e, U e ^ P i e) ^ B f i = ∏ e, U e ^ (B f i * P i e) := fun i ↦ by
    rw [← Finset.prod_zpow]
    exact Finset.prod_congr rfl fun e _ ↦ by rw [← _root_.zpow_mul, mul_comm]
  simp_rw [h1, h2]
  exact Finset.prod_comm

lemma torusHom_one [DecidableEq κ] (W : κ → Circle) : torusHom (1 : Matrix κ κ ℤ) W = W := by
  funext i
  unfold torusHom
  rw [Finset.prod_eq_single i]
  · rw [Matrix.one_apply_eq, zpow_one]
  · intro j _ hj
    rw [Matrix.one_apply_ne (Ne.symm hj), zpow_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- **A HOMOMORPHISM OF TORI WITH A RIGHT INVERSE TAKES HAAR'S MEASURE TO HAAR'S MEASURE.** -/
theorem map_torusHom [DecidableEq κ] {P : Matrix κ E ℤ} {S : Matrix E κ ℤ} (hS : P * S = 1) :
    (Measure.pi fun _ : E ↦ probHaar Circle).map (torusHom P) =
      Measure.pi fun _ : κ ↦ probHaar Circle := by
  let f : (E → Circle) →* (κ → Circle) :=
    { toFun := torusHom P
      map_one' := by
        funext i
        simp only [torusHom, Pi.one_apply, _root_.one_zpow, Finset.prod_const_one]
      map_mul' := fun U W ↦ by
        funext i
        simp only [torusHom, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib] }
  have hm : Measurable (torusHom P) := (continuous_torusHom P).measurable
  have hsurj : Function.Surjective (torusHom P) := fun W ↦
    ⟨torusHom S W, by rw [← torusHom_mul, hS, torusHom_one]⟩
  have : Measure.IsMulLeftInvariant
      ((Measure.pi fun _ : E ↦ probHaar Circle).map (torusHom P)) :=
    isMulLeftInvariant_map (μ := Measure.pi fun _ : E ↦ probHaar Circle) f.toMulHom hm hsurj
  have : IsProbabilityMeasure ((Measure.pi fun _ : E ↦ probHaar Circle).map (torusHom P)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  exact (eq_probHaar_of_isMulLeftInvariant_prob (κ → Circle) _).trans
    (eq_probHaar_of_isMulLeftInvariant_prob (κ → Circle)
      (Measure.pi fun _ : κ ↦ probHaar Circle)).symm

omit [Fintype F] in
lemma re_torusHom_turnOnce (B : Matrix F κ ℤ) (u : κ → ℝ) (f : F) :
    ((torusHom B (fun i ↦ turnOnce (u i)) f : Circle) : ℂ).re =
      Real.cos (2 * Real.pi * ang B u f) := by
  have h1 : ∀ i, turnOnce (u i) ^ B f i = Circle.exp (2 * Real.pi * ((B f i : ℝ) * u i)) := by
    intro i
    unfold turnOnce
    rw [← Circle.exp_zsmul, zsmul_eq_mul]
    congr 1
    ring
  have h2 : ∀ s : Finset κ, ∏ i ∈ s, Circle.exp (2 * Real.pi * ((B f i : ℝ) * u i)) =
      Circle.exp (2 * Real.pi * ∑ i ∈ s, (B f i : ℝ) * u i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, mul_add, Circle.exp_add]
  unfold torusHom ang
  simp_rw [h1]
  rw [h2, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- **THE INTEGRAL OVER THE TORUS OF THE COLUMNS, AT SMALL CHARGE.** Let the integer matrix `D` be
`B P`, where `P` has an integer right inverse and the angles of `B` are all whole only at whole
points; let `m` be the number of the columns of `B`. Then `(√(2 π) r) ^ m` times the integral of
`exp (- r² ∑ f, (1 - Re (torusHom D U f)))` against Haar's measure goes to `1 / √(det (Bᵀ B))`. -/
theorem tendsto_torus_integral [DecidableEq κ] {D : Matrix F E ℤ} {B : Matrix F κ ℤ}
    {P : Matrix κ E ℤ} {S : Matrix E κ ℤ} (hD : D = B * P) (hS : P * S = 1) (hB : Whole B) :
    0 < (gram B).det ∧
      Tendsto (fun r : ℝ ↦ (Real.sqrt (2 * Real.pi) * r) ^ Fintype.card κ *
        ∫ U : E → Circle, Real.exp (-(r ^ 2 * ∑ f, (1 - ((torusHom D U f : Circle) : ℂ).re)))
          ∂(Measure.pi fun _ : E ↦ probHaar Circle)) atTop
        (𝓝 (1 / Real.sqrt (gram B).det)) := by
  obtain ⟨h0, h1⟩ := tendsto_cube_integral hB
  refine ⟨h0, h1.congr fun r ↦ ?_⟩
  congr 1
  let w : (F → Circle) → ℝ := fun V ↦ Real.exp (-(r ^ 2 * ∑ f, (1 - ((V f : Circle) : ℂ).re)))
  have hw : Continuous w := by
    refine Real.continuous_exp.comp ((continuous_const.mul (continuous_finsetSum _ fun f _ ↦
      continuous_const.sub ?_)).neg)
    exact continuous_re_circle.comp (continuous_apply f)
  have hwB : Continuous fun W : κ → Circle ↦ w (torusHom B W) := hw.comp (continuous_torusHom B)
  have h2 : ∫ U : E → Circle, w (torusHom D U) ∂(Measure.pi fun _ : E ↦ probHaar Circle) =
      ∫ W : κ → Circle, w (torusHom B W) ∂(Measure.pi fun _ : κ ↦ probHaar Circle) := by
    rw [← map_torusHom hS, integral_map (continuous_torusHom P).measurable.aemeasurable
      hwB.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    simp only [hD, torusHom_mul]
  have h3 := integral_torus (fun W : κ → Circle ↦ w (torusHom B W)) hwB
  refine Eq.trans ?_ (h2.trans h3).symm
  refine setIntegral_congr_fun measurableSet_cube fun u _ ↦ ?_
  simp only [w, re_torusHom_turnOnce, energy]

end

end Aperanton.TorusIntegralOfAnIntegerMatrix4D
