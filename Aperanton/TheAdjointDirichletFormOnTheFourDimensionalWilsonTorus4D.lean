/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TwoNoncommutingPlaquettesUnderTheWilsonLawOfSU24D

/-!
# Simultaneous lower bound on traceless adjoint fields

Place an 01 face and a 23 face at each site of a square in the 02
plane. The two first links in each pair occur in no other face
under comparison. The probability estimate for noncommuting
holonomies thus holds on every such square.

Use the two paths around each of the two faces to bound its
commutator by the covariant derivatives. Move the squared norms of
an arbitrary traceless field between sites of the square. This
controls the adjoint Dirichlet form on all four directions at
displacement zero with a single exceptional event. The cost on
the fixed two-loop intervals is linear in the inverse coupling.
-/

namespace Aperanton.TheAdjointDirichletFormOnTheFourDimensionalWilsonTorus4D

open Finset
open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.SquareArraysOfSeparatedWilsonHolonomiesForEveryNonzeroOffset4D
open Aperanton.TwoNoncommutingPlaquettesUnderTheWilsonLawOfSU24D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
  (sum_add_right_eq)
open Aperanton.LatticeStressSliceAndWard4D
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.UniformAngularSeparationOfWilsonPlaquettesWithFreeLinks4D
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D

set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "E" => ymExpect4D G χ
variable {N : Fin 4 → ℕ}
local notation "Λ" => Site4D N
local notation "Ω" => (Link4D N → G)
local notation "Y" => (Site4D N → ℍ)
local notation "V" => (Fintype.card (Site4D N) : ℝ)
local notation "hol" => plaquetteHolonomy4D

def row : Axes := ⟨0,1,2,3,by decide,by decide,by decide,by decide,by decide,by decide⟩

def col : Axes := ⟨2,3,0,1,by decide,by decide,by decide,by decide,by decide,by decide⟩

def other (x : Λ) (i : Cell) := face col (atCell row x i)

variable [∀ i, NeZero (N i)]

theorem cross_a (x y : Λ) : face col y ∉ linkStaplePlaquettes N (pivot (face row x)) := by
  simp [linkStaplePlaquettes,face,row,col,pivot]

theorem cross_b (x y : Λ) : face row y ∉ linkStaplePlaquettes N (pivot (face col x)) := by
  simp [linkStaplePlaquettes,face,row,col,pivot]

theorem private_grid {k : ℕ} (hk : ∀ i, k ≤ N i) (x : Λ) :
    privatePair (grid k) (first row x) (other x) := by
  intro i hi
  refine ⟨⟨free_hol _ (cross_a _ _),free_hol _ (cross_b _ _)⟩,?_⟩
  intro j hj hij
  obtain ⟨hi₁,hi₂⟩ := mem_product.mp hi
  obtain ⟨hj₁,hj₂⟩ := mem_product.mp hj
  have he (A : Axes) (ha : row.a ≠ A.b) (hc : row.c ≠ A.b) :
      face A (atCell row x j) ∉ linkStaplePlaquettes N (pivot (face A (atCell row x i))) := by
    intro h
    have h₁ := incident h _ ha
    have h₂ := incident h _ hc
    rw [at_a,at_a] at h₁
    rw [at_c,at_c] at h₂
    exact hij (Prod.ext (nat_eq (hk _) (mem_range.mp hi₁) (mem_range.mp hj₁)
      (add_left_cancel h₁.symm)) (nat_eq (hk _) (mem_range.mp hi₂) (mem_range.mp hj₂)
        (add_left_cancel h₂.symm)))
  exact ⟨⟨he row (by decide) (by decide),cross_a _ _⟩,
    ⟨cross_b _ _,he col (by decide) (by decide)⟩⟩

def localPair (U : Ω) (t : ℝ) (x : Λ) := pairScore (face row x) (face col x) t U

def patch (k : ℕ) (t : ℝ) (x : Λ) (U : Ω) :=
  Real.exp ((k : ℝ)^2 / 6084) *
    Real.exp (-(∑ i ∈ grid k, localPair U t (atCell row x i)))

def exception (k : ℕ) (t : ℝ) (U : Ω) := ∑ x, patch k t x U

def Exceptional (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (k : ℕ) (t : ℝ) : Set (Link4D N → G) :=
  {U | 1 ≤ exception k t U}

omit [∀ i, NeZero (N i)] in
theorem patch_cont (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : Λ) :
    Continuous (patch k t x) := by
  have h (i : Cell) (_ : i ∈ grid k) :
      Continuous (fun U : Ω ↦ localPair U t (atCell row x i)) := pair_cont ht _ _
  exact continuous_const.mul (Real.continuous_exp.comp
    (continuous_finsetSum (grid k) h).neg)

theorem exception_cont (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (exception (N := N) k t) :=
  continuous_finsetSum _ fun x _ ↦ patch_cont k ht x

omit [∀ i, NeZero (N i)] in
theorem patch_nn (k : ℕ) (t : ℝ) (x : Λ) (U : Ω) : 0 ≤ patch k t x U :=
  mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

theorem exception_nn (k : ℕ) (t : ℝ) (U : Ω) : 0 ≤ exception k t U :=
  sum_nonneg fun _ _ ↦ patch_nn _ _ _ _

theorem patch_moment (hN : ∀ i, 2 ≤ N i) {k : ℕ} (hk : ∀ i, k ≤ N i)
    {t : ℝ} (ht : 0 ≤ t) (x : Λ) :
    E t N (patch k t x) ≤ Real.exp (-(k : ℝ)^2 / 6084) := by
  have h := pair_exponential hN ht (private_grid hk x)
  rw [grid_card,Nat.cast_pow] at h
  unfold patch
  rw [ymExpect4D_const_mul]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

theorem expectation (hN : ∀ i, 2 ≤ N i) {k : ℕ} (hk : ∀ i, k ≤ N i)
    {t : ℝ} (ht : 0 ≤ t) :
    E t N (exception k t) ≤ V * Real.exp (-(k : ℝ)^2 / 6084) := by
  unfold exception
  rw [Peristrophe.ymExpect4D_sum (continuous_charPlaq G su2FundRep) t univ (patch k t)
    (fun x _ ↦ patch_cont k ht x)]
  refine (sum_le_sum fun x _ ↦ patch_moment hN hk ht x).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]

theorem dense {U : Ω} {t : ℝ} {k : ℕ} (h : U ∉ Exceptional N k t) (x : Λ) :
    (k : ℝ)^2 < 6084 * ∑ i ∈ grid k, localPair U t (atCell row x i) := by
  by_contra! he
  apply h
  refine le_trans ?_ (single_le_sum (f := fun y ↦ patch k t y U)
    (fun _ _ ↦ patch_nn _ _ _ _) (mem_univ x))
  rw [patch,← Real.exp_add,Real.one_le_exp_iff]
  linarith only [he]

def radius (j : ℕ) := 8 * side j

theorem radius_pos (j : ℕ) : 0 < radius j := Nat.mul_pos (by decide) (side_pos _)

theorem small_exception (hN : ∀ i, 2 ≤ N i) {j B : ℕ}
    (hk : ∀ i, radius j ≤ N i) (hv : ∀ i, N i ≤ 2 ^ j * B) {t : ℝ} (ht : 0 ≤ t) :
    E t N (exception (radius j) t) ≤ (B : ℝ)^4 * Real.exp (j * (-30 : ℝ)) := by
  refine (expectation hN hk ht).trans
    ((mul_le_mul_of_nonneg_right (volume_le hv) (Real.exp_pos _).le).trans ?_)
  rw [mul_assoc,← Real.exp_add,radius]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  push_cast
  linarith only [side_lower j,Nat.cast_nonneg (α := ℝ) j]

theorem probability (hN : ∀ i, 2 ≤ N i) {j B : ℕ}
    (hk : ∀ i, radius j ≤ N i) (hv : ∀ i, N i ≤ 2 ^ j * B) {t : ℝ} (ht : 0 ≤ t) :
    wilsonProb4D G χ t N (Exceptional N (radius j) t) ≤
      (B : ℝ)^4 * Real.exp (j * (-30 : ℝ)) :=
  (wilsonProb4D_le_ymExpect4D G (continuous_charPlaq G su2FundRep) t N
    (measurableSet_le measurable_const (exception_cont _ ht).measurable)
    (exception_cont _ ht) (exception_nn _ _) (fun _ hu ↦ hu)).trans
      (small_exception hN hk hv ht)

omit [∀ i, NeZero (N i)] in
theorem loop_bound (U : Ω) (A : Axes) (X : Y) (x : Λ) :
    ‖bracket (quat (hol U (face A x))) (X x)‖^2 ≤ 4 * localEnergy U A 0 X x := by
  have h : ‖bracket (quat (hol U (face A x))) (X x)‖ ≤
      ‖grad U 0 A.b X (x + unitStep A.a)‖ + ‖grad U 0 A.a X x‖ +
        (‖grad U 0 A.a X (x + unitStep A.b)‖ + ‖grad U 0 A.b X x‖) := by
    rw [hol_path]
    have h₁ := path_norm U 0 A.a A.b X x
    have h₂ := path_norm U 0 A.b A.a X x
    rw [add_zero] at h₁ h₂
    rw [add_right_comm x (unitStep A.b)] at h₂
    exact (hol_norm _ _ _ _ _ (X (x+unitStep A.a+unitStep A.b))).trans (add_le_add h₁ h₂)
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  unfold localEnergy
  linarith only [hh,four_squares ‖grad U 0 A.b X (x+unitStep A.a)‖ ‖grad U 0 A.a X x‖
    ‖grad U 0 A.a X (x+unitStep A.b)‖ ‖grad U 0 A.b X x‖]

def Traceless (X : Y) := ∀ x, (X x).re = 0

omit [∀ i, NeZero (N i)] in
theorem point (U : Ω) {X : Y} (hx : Traceless X) (x : Λ) {t : ℝ} (ht : 0 ≤ t) :
    localPair U t x * ‖X x‖^2 ≤ 98304 * (t+1) *
      (localEnergy U row 0 X x + localEnergy U col 0 X x) := by
  refine (score_cost ht _ _ _ (hx x)).trans ?_
  have h := add_le_add (loop_bound U row X x) (loop_bound U col X x)
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ t+1)]

theorem total_weight (U : Ω) {X : Y} (hx : Traceless X) {t : ℝ} (ht : 0 ≤ t) :
    ∑ x, localPair U t x * ‖X x‖^2 ≤ 786432 * (t+1) * energy U 0 X := by
  refine (sum_le_sum (s := univ) fun x _ ↦ point U hx x ht).trans ?_
  rw [← mul_sum,sum_add_distrib]
  have he (A : Axes) := (local_sum U A 0 X).trans
    (mul_le_mul_of_nonneg_left (transverse_le U _ _ _) (by norm_num))
  linarith only [mul_le_mul_of_nonneg_left (add_le_add (he row) (he col))
    (show 0 ≤ t+1 by positivity)]

theorem cell_weight (U : Ω) {X : Y} (hx : Traceless X) {t : ℝ} (ht : 0 ≤ t)
    {k : ℕ} {i : Cell} (hi : i ∈ grid k) :
    (∑ x, localPair U t (atCell row x i) * ‖X x‖ ^ 2) ≤
      (8 * (k : ℝ)^2 + 1572864 * (t+1)) * energy U 0 X := by
  have he (x : Λ) : localPair U t (atCell row x i) * ‖X x‖ ^ 2 ≤
      2 * (‖X (atCell row x i)‖ - ‖X x‖)^2 +
        2 * (localPair U t (atCell row x i) * ‖X (atCell row x i)‖^2) :=
    move_weight (score_nn ht _ _) (score_le _ _ _)
  refine (sum_le_sum (s := univ) fun x _ ↦ he x).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have hs : (∑ x, localPair U t (atCell row x i) * ‖X (atCell row x i)‖^2) =
      ∑ x, localPair U t x * ‖X x‖^2 := by
    simp only [atCell,add_assoc]
    exact sum_add_right_eq (fun y ↦ localPair U t y * ‖X y‖^2) _
  rw [hs]
  have hm := (two_moves U row 0 X hi).trans
    (mul_le_mul_of_nonneg_left (transverse_le U _ _ _) (by positivity))
  linarith only [hm,total_weight U hx ht]

def price (k : ℕ) (t : ℝ) := 6084 * (8 * (k : ℝ)^2 + 1572864 * (t+1))

theorem price_pos (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 < price k t := by
  unfold price
  positivity

theorem adjoint_bound {U : Ω} {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : 0 < k)
    (h : U ∉ Exceptional N k t) {X : Y} (hx : Traceless X) :
    mass X ≤ price k t * energy U 0 X := by
  let W (i : Cell) (x : Λ) := localPair U t (atCell row x i) * ‖X x‖ ^ 2
  have he (x : Λ) : (k : ℝ)^2 * ‖X x‖^2 ≤ 6084 * ∑ i ∈ grid k, W i x := by
    have hw := mul_le_mul_of_nonneg_right (dense h x).le (sq_nonneg ‖X x‖)
    rw [mul_assoc,sum_mul] at hw
    exact hw
  have h₁ := sum_le_sum (s := univ) fun x _ ↦ he x
  rw [← mul_sum,← mul_sum,sum_comm (s := univ) (t := grid k)] at h₁
  have h₂ := sum_le_sum (s := grid k) fun i hi ↦ cell_weight U hx ht hi
  rw [sum_const,grid_card,nsmul_eq_mul,Nat.cast_pow] at h₂
  apply le_of_mul_le_mul_left _ (show 0 < (k : ℝ)^2 by positivity)
  refine h₁.trans ((mul_le_mul_of_nonneg_left h₂ (by norm_num)).trans ?_)
  unfold price
  exact le_of_eq (by ring)

theorem adjoint_price {j : ℕ} {t : ℝ} (ht : t ∈ band j) :
    price (radius j) t ≤ 214000000000 * (t+1) := by
  unfold price radius
  push_cast
  linarith only [side_upper j,lower_speed ht,Nat.cast_nonneg (α := ℝ) j]

theorem adjoint_band {U : Ω} {j : ℕ} {t : ℝ} (ht : t ∈ band j)
    (h : U ∉ Exceptional N (radius j) t) {X : Y} (hx : Traceless X) :
    mass X ≤ 214000000000 * (t+1) * energy U 0 X :=
  (adjoint_bound (by linarith only [lower_speed ht,Nat.cast_nonneg (α := ℝ) j])
    (radius_pos j) h hx).trans
      (mul_le_mul_of_nonneg_right (adjoint_price ht) (energy_nn _ _ _))

/-- All displacements at once, removing just the scalar component at zero. -/
theorem all_displacements {U : Ω} {j : ℕ} {t : ℝ} (ht : t ∈ band j)
    (h : U ∉ Exceptional N (radius j) t ∪ Bad N (side j) t)
    (d : Λ) (X : Y) (hx : d = 0 → Traceless X) :
    mass X ≤ 214000000000 * (t+1) * energy U d X := by
  by_cases hd : d = 0
  · subst d
    exact adjoint_band ht (fun he ↦ h (Or.inl he)) (hx rfl)
  refine (simultaneous ht (fun he ↦ h (Or.inr he)) hd X).trans
    (mul_le_mul_of_nonneg_right ?_ (energy_nn _ _ _))
  linarith only [lower_speed ht,Nat.cast_nonneg (α := ℝ) j]

theorem exception_union (hN : ∀ i, 2 ≤ N i) {j B : ℕ}
    (hk : ∀ i, radius j ≤ N i) (hv : ∀ i, N i ≤ 2 ^ j * B) {t : ℝ} (ht : 0 ≤ t) :
    wilsonProb4D G χ t N (Exceptional N (radius j) t ∪ Bad N (side j) t) ≤
      (B : ℝ)^4 * Real.exp (j * (-30 : ℝ)) + charge B j := by
  have hi (i : Fin 4) : side j ≤ N i :=
    (show side j ≤ radius j by unfold radius; omega).trans (hk i)
  let H := fun U : Ω ↦ exception (radius j) t U + bill (side j) t U
  have he : ∀ U ∈ Exceptional N (radius j) t ∪ Bad N (side j) t, 1 ≤ H U := by
    intro U hu
    rcases hu with h|h
    · exact le_trans h (le_add_of_nonneg_right (bill_nn _ _ _))
    exact le_trans h (le_add_of_nonneg_left (exception_nn _ _ _))
  have hc := continuous_charPlaq G su2FundRep
  have hm : MeasurableSet (Exceptional N (radius j) t) :=
    measurableSet_le measurable_const (exception_cont _ ht).measurable
  refine (wilsonProb4D_le_ymExpect4D G hc t N (hm.union (bad_measurable _ _))
    ((exception_cont _ ht).add (bill_cont _ _))
    (fun U ↦ add_nonneg (exception_nn _ _ _) (bill_nn _ _ _)) he).trans ?_
  change E t N (fun U ↦ exception (radius j) t U + bill (side j) t U) ≤ _
  rw [ymExpect4D_add G hc t N (exception_cont _ ht) (bill_cont _ _)]
  exact add_le_add (small_exception hN hk hv ht) (uniform_bill hN hi hv ht)

end
end Aperanton.TheAdjointDirichletFormOnTheFourDimensionalWilsonTorus4D
