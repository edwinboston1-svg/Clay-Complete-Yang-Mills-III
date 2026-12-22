/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ExactTangentContactInTheFourDimensionalWilsonCurvatureEquation4D

/-!
# The Wilson comparison along the full covariant walk

Evolve the face between its two endpoints in all four directions.
Split the action into exact heat increments. At the first time,
the entire tangent contact cancels before the two periodic boxes
are estimated. At every later time keep the pairing with the curl
of the centered current and the explicit nonlinear source.

The remainder is the squared mass of the transported face, so the
simultaneous spectral estimate for nonzero offsets applies directly.
Its unnormalized expectation including the exceptional set is
summable over doublings.
-/

namespace Aperanton.AnUnnormalizedSumOverCovariantHeatTimesForTheWilsonSlope4D

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.DefectSlopeLocalShift4D (card_site4D_half card_site4D_full)
open Aperanton.ClaySpecCellReflection4D (sum_planes)
open Aperanton.Klitys (plaqSum meanActionHalf_of_pos meanActionFull_of_pos defectSlope)
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep unit_val)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D
  (Plane)
open Aperanton.FiniteRangeInversionOfTheTransverseWilsonFormInOneDirection4D
open Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D
open Aperanton.CancellationOfTheTransverseCurrentInTheUnnormalizedWilsonSlope4D
  (dominate enough_space)
open Aperanton.SquareArraysOfSeparatedWilsonHolonomiesForEveryNonzeroOffset4D
  (Bad side side_pos bill bill_nn bill_cont uniform_bill charge volume_le)
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
  (sum_add_right_eq)
open Aperanton.TheCovariantCurlEquationForTheActualWilsonPlaquette4D
open Aperanton.ExactTangentContactInTheFourDimensionalWilsonCurvatureEquation4D

set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "D" => inner ℝ
local notation "E" => ymExpect4D G χ
variable {N : Fin 4 → ℕ}
local notation "Λ" => Site4D N
local notation "Ω" => (Link4D N → G)
local notation "Y" => (Site4D N → ℍ)
local notation "V" => (Fintype.card (Site4D N) : ℝ)

variable [∀ i, NeZero (N i)]

theorem component_bound (U : Ω) (d : Λ) (i : Fin 4) (X : Y) :
    along U d i X ≤ 4 * mass X := by
  have h (x : Λ) : ‖grad U d i X x‖^2 ≤
      2 * (‖X (x + unitStep i)‖^2 + ‖X x‖^2) := by
    unfold grad
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    rw [norm_mul,norm_mul,length_u,length_u,one_mul,mul_one]
    linarith only [sq_nonneg (‖X (x + unitStep i)‖ - ‖X x‖)]
  refine (sum_le_sum (s := univ) fun x _ ↦ h x).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_add_right_eq (fun x ↦ ‖X x‖^2) (unitStep i)]
  unfold mass
  exact le_of_eq (by ring)

theorem reverse_bound (U : Ω) (d : Λ) (i : Fin 4) (X : Y) :
    mass (down U i d X) ≤ 4 * mass X := by
  have h (x : Λ) : ‖down U i d X x‖^2 ≤
      2 * (‖X (x - unitStep i)‖^2 + ‖X x‖^2) := by
    rw [down,comm_val,← sub_eq_add_neg]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    simp only [norm_mul,back,norm_inv,length_u,inv_one,one_mul,mul_one]
    linarith only [sq_nonneg (‖X (x - unitStep i)‖ - ‖X x‖)]
  refine (sum_le_sum (s := univ) fun x _ ↦ h x).trans ?_
  rw [← mul_sum,sum_add_distrib,shift_left (fun x ↦ ‖X x‖^2) (unitStep i)]
  unfold mass
  exact le_of_eq (by ring)

theorem mass_four (X : Fin 4 → Y) :
    mass (∑ k, X k) ≤ 4 * ∑ k, mass (X k) := by
  unfold mass
  rw [sum_comm (s := (univ : Finset (Fin 4))),mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  rw [Finset.sum_apply]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa only [card_univ,Fintype.card_fin,Nat.cast_ofNat] using
    (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun k ↦ ‖X k x‖))

theorem lap4_bound (U : Ω) (d : Λ) (X : Y) :
    mass (lap4 U d X) ≤ 16 * energy U d X := by
  rw [lap4_val]
  refine (mass_four _).trans ?_
  rw [energy,mul_sum,mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  have h := reverse_bound U (unitStep i + d) i (up U i d X)
  rw [up_grad] at h ⊢
  unfold along
  linarith only [h]

omit [∀ i, NeZero (N i)] in
theorem step_at (U : Ω) (d : Λ) (X : Y) (x : Λ) :
    heatStep U d X x = X x - (1/16 : ℝ) • lap4 U d X x := rfl

theorem dissipation4 (U : Ω) (d : Λ) (X : Y) :
    mass (heatStep U d X) + (1/16 : ℝ) * energy U d X ≤ mass X := by
  have he : mass (heatStep U d X) = mass X - 2 * ((1/16 : ℝ) * pairing X (lap4 U d X)) +
      (1/16 : ℝ)^2 * mass (lap4 U d X) := by
    simp only [mass,step_at,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1/16),mul_pow,real_inner_smul_right,
      sum_add_distrib,sum_sub_distrib,← mul_sum,pairing]
  rw [lap4_energy] at he
  linarith only [he,lap4_bound U d X]

def evolve (U : Ω) (d : Λ) (m : ℕ) : Module.End ℝ Y := heatStep U d ^ m

omit [∀ i, NeZero (N i)] in
theorem evolve_zero (U : Ω) (d : Λ) (X : Y) : evolve U d 0 X = X := by
  rw [evolve,pow_zero]
  rfl

omit [∀ i, NeZero (N i)] in
theorem evolve_succ (U : Ω) (d : Λ) (m : ℕ) (X : Y) :
    evolve U d (m+1) X = heatStep U d (evolve U d m X) := by
  rw [evolve,pow_succ']
  rfl

omit [∀ i, NeZero (N i)] in
theorem evolve_add (U : Ω) (d : Λ) (m n : ℕ) (X : Y) :
    evolve U d (m+n) X = evolve U d m (evolve U d n X) := by
  rw [evolve,pow_add]
  rfl

theorem step_symm (U : Ω) (d : Λ) (X Z : Y) :
    pairing X (heatStep U d Z) = pairing (heatStep U d X) Z := by
  rw [pairing_symm _ Z]
  simp only [heatStep,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.smul_apply,
    pairing_sub_right,pairing_smul,square_form]
  rw [pairing_symm Z X]
  congr 2
  exact sum_congr rfl fun i _ ↦ pairing_symm _ _

theorem evolve_symm (U : Ω) (d : Λ) (m : ℕ) (X Z : Y) :
    pairing X (evolve U d m Z) = pairing (evolve U d m X) Z := by
  induction m generalizing X with
  | zero => rw [evolve_zero,evolve_zero]
  | succ m ih =>
    have he : evolve U d (m+1) X = evolve U d m (heatStep U d X) := by
      rw [evolve,pow_succ]
      rfl
    rw [he,evolve_succ,step_symm,ih]

theorem evolve_mass (U : Ω) (d : Λ) (m : ℕ) (X : Y) :
    mass (evolve U d m X) ≤ mass X := by
  induction m with
  | zero => rw [evolve_zero]
  | succ m ih =>
    rw [evolve_succ]
    linarith only [ih,dissipation4 U d (evolve U d m X),energy_nn U d (evolve U d m X)]

def decayRate (j : ℕ) (t : ℝ) := 1 / (16 * cost (side j) t)

theorem contraction {U : Ω} {d : Λ} (hd : d ≠ 0) {j : ℕ} {t : ℝ}
    (ht : 0 ≤ t) (hu : U ∉ Bad N (side j) t) (X : Y) :
    mass (heatStep U d X) ≤ Real.exp (-decayRate j t) * mass X := by
  have hc := cost_pos (side j) ht
  have he : decayRate j t * mass X ≤ energy U d X / 16 := by
    rw [decayRate,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [coercive ht (side_pos j) hu hd X]
  linarith only [dissipation4 U d X,he,
    mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-decayRate j t)) (mass_nn X)]

theorem decay4 {U : Ω} {d : Λ} (hd : d ≠ 0) {j : ℕ} {t : ℝ}
    (ht : 0 ≤ t) (hu : U ∉ Bad N (side j) t) (X : Y) (n : ℕ) :
    mass (evolve U d n X) ≤ Real.exp (-decayRate j t * n) * mass X := by
  induction n with
  | zero => simp [evolve_zero]
  | succ n ih =>
    rw [evolve_succ]
    refine (contraction hd ht hu _).trans ?_
    rw [Nat.cast_succ,mul_add,mul_one,add_comm,Real.exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le

theorem all_fields (U : Ω) {d : Λ} (hd : d ≠ 0) (j : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (X : Y) :
    mass (evolve U d (length j t) X) ≤
      (Real.exp (-30 * j) + bill (side j) t U) * mass X := by
  by_cases h : U ∈ Bad N (side j) t
  · have hu : 1 ≤ bill (side j) t U := h
    exact (evolve_mass _ _ _ _).trans (le_mul_of_one_le_left (mass_nn _)
      (hu.trans (le_add_of_nonneg_left (Real.exp_pos _).le)))
  have he : decayRate j t = 3/4 * rate j t := by
    unfold decayRate rate
    ring
  refine (decay4 hd ht h X _).trans (mul_le_mul_of_nonneg_right ?_ (mass_nn X))
  refine le_trans (Real.exp_le_exp.mpr ?_) (le_add_of_nonneg_right (bill_nn _ _ _))
  rw [he]
  linarith only [length_lower j ht]

omit [∀ i, NeZero (N i)] in
theorem down_cont {X : Ω → Y} (h : ∀ x, Continuous (fun U ↦ X U x)) (i : Fin 4) (d x : Λ) :
    Continuous (fun U ↦ down U i d (X U) x) :=
  ((inv_cont_u i _).mul (h _)).sub ((h x).mul (inv_cont_u i _))

omit [∀ i, NeZero (N i)] in
theorem lap4_cont {X : Ω → Y} (h : ∀ x, Continuous (fun U ↦ X U x)) (d x : Λ) :
    Continuous (fun U ↦ lap4 U d (X U) x) := by
  simp only [lap4_val,Finset.sum_apply]
  exact continuous_finsetSum _ fun i _ ↦ down_cont
    (X := fun U ↦ up U i d (X U)) (up_cont h i d) i (unitStep i + d) x

omit [∀ i, NeZero (N i)] in
theorem evolve_cont {X : Ω → Y} (h : ∀ x, Continuous (fun U ↦ X U x)) (d : Λ) (n : ℕ) (x : Λ) :
    Continuous (fun U ↦ evolve U d n (X U) x) := by
  induction n generalizing x with
  | zero => simp_rw [evolve_zero]; exact h x
  | succ n ih =>
    simp only [evolve_succ,step_at]
    have he := lap4_cont (X := fun U ↦ evolve U d n (X U)) ih d x
    exact (ih x).sub (he.const_smul (1/16 : ℝ))

omit [∀ i, NeZero (N i)] in
theorem offset_ne (hN : ∀ i, 2 ≤ N i) {i j : Fin 4} (h : i ≠ j) :
    unitStep (N := N) i + unitStep j ≠ 0 := by
  intro he
  have h₁ (k : Fin 4) : unitStep (N := N) i k = 0 := by
    by_cases hk : k = i
    · subst k
      have hx := congrFun he i
      simpa only [Pi.add_apply,Pi.zero_apply,unit_val,ite_eq_right h,add_zero] using hx
    rw [unit_val,ite_eq_right hk]
  exact unit_not_zero hN i (funext h₁)

theorem face_size (U : Ω) (i j : Fin 4) : mass (face U i j) ≤ 4 * V := by
  refine (component_bound U (unitStep j) i (u U j)).trans_eq ?_
  rw [unit_mass]

def transported (i j : Fin 4) (m : ℕ) (U : Ω) :=
  evolve U (unitStep i + unitStep j) m (face U i j)

def remainder (i j : Fin 4) (n : ℕ) (U : Ω) := mass (transported i j n U)

omit [∀ i, NeZero (N i)] in
theorem transported_cont (i j : Fin 4) (n : ℕ) (x : Λ) :
    Continuous (fun U : Ω ↦ transported i j n U x) :=
  evolve_cont (X := fun U ↦ face U i j) (continuous_face i j) _ n x

theorem remainder_cont (i j : Fin 4) (n : ℕ) : Continuous (remainder (N := N) i j n) :=
  mass_cont (X := transported i j n) (transported_cont i j n)

theorem remainder_bound (hN : ∀ a, 2 ≤ N a) {i j : Fin 4} (h : i ≠ j)
    {k B : ℕ} (hk : ∀ a, side k ≤ N a) (hv : ∀ a, N a ≤ 2 ^ k * B) {t : ℝ} (ht : 0 ≤ t) :
    |E t N (remainder i j (length k t))| ≤ 4 * errorBill B k := by
  have hc := continuous_charPlaq G su2FundRep
  have ha : Continuous (fun _ : Ω ↦ Real.exp (-30 * k)) := continuous_const
  have hb := bill_cont (N := N) (side k) t
  have hg : Continuous (fun U : Ω ↦ 4 * V * (Real.exp (-30 * k) + bill (side k) t U)) :=
    continuous_const.mul (ha.add hb)
  have hh (U : Ω) : |remainder i j (length k t) U| ≤
      4 * V * (Real.exp (-30 * k) + bill (side k) t U) := by
    rw [remainder,abs_of_nonneg (mass_nn _),mul_comm (4 * V)]
    exact (all_fields U (offset_ne hN h) k ht (face U i j)).trans
      (mul_le_mul_of_nonneg_left (face_size U i j) (add_nonneg (Real.exp_pos _).le (bill_nn _ _ _)))
  refine (dominate t (remainder_cont _ _ _) hg hh).trans ?_
  rw [ymExpect4D_const_mul,ymExpect4D_add G hc t N ha hb,ymExpect4D_const G hc]
  have he : Real.exp (-30 * (k : ℝ)) + E t N (bill (side k) t) ≤
      (1 + (B : ℝ)^8) * Real.exp (k * (-20 : ℝ)) := by
    rw [add_mul,one_mul]
    exact add_le_add (Real.exp_le_exp.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) k]))
      (uniform_bill hN hk hv ht)
  have hh' : Continuous (fun _ : Ω ↦ (0 : ℝ)) := continuous_const
  have h₀ : 0 ≤ E t N (bill (side k) t) :=
    (ymExpect4D_const G hc t N 0).symm.le.trans
      (ymExpect4D_mono G hc t N hh' hb (bill_nn _ _))
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (volume_le hv) he (add_nonneg (Real.exp_pos _).le h₀) (by positivity))
    (by norm_num : (0 : ℝ) ≤ 4)).trans_eq ?_
  rw [mul_mul_mul_comm ((B : ℝ)^4),← Real.exp_add,errorBill]
  ring_nf

def overlap (i j : Fin 4) (n : ℕ) (U : Ω) :=
  pairing (transported i j n U) (face U i j)

def tangent (i j : Fin 4) (t : ℝ) (n : ℕ) (U : Ω) :=
  pairing (transported i j n U) (curl U (noise t U) i j)

def nonlinearAt (i j : Fin 4) (t : ℝ) (n : ℕ) (U : Ω) :=
  pairing (transported i j n U) (source t U i j)

def item (i j : Fin 4) (t : ℝ) (n : ℕ) (U : Ω) :=
  (1/16 : ℝ) * (tangent i j t n U + nonlinearAt i j t n U)

omit [∀ i, NeZero (N i)] in
theorem transport_step (i j : Fin 4) (n : ℕ) (U : Ω) :
    transported i j (n+1) U = heatStep U (unitStep i + unitStep j) (transported i j n U) :=
  evolve_succ _ _ _ _

theorem next_time (i j : Fin 4) (n : ℕ) (U : Ω) :
    overlap i j (n+1) U =
      pairing (transported i j n U) (heatStep U (unitStep i + unitStep j) (face U i j)) := by
  rw [overlap,transport_step,step_symm]

theorem increment (i j : Fin 4) (t : ℝ) (n : ℕ) (U : Ω) :
    item i j t n U = overlap i j n U - overlap i j (n+1) U := by
  rw [next_time,heatStep,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.smul_apply,
    pairing_sub_right,pairing_smul,centered_equation t,pairing_add_right,overlap,
    sub_sub_cancel,item,tangent,nonlinearAt]

theorem square_time (i j : Fin 4) (n : ℕ) (U : Ω) :
    overlap i j (n+n) U = remainder i j n U := by
  rw [overlap,transported,evolve_add,← evolve_symm]
  simp only [remainder,transported,mass,pairing,real_inner_self_eq_norm_sq]

theorem overlap_cont (i j : Fin 4) (n : ℕ) : Continuous (overlap (N := N) i j n) :=
  pairing_cont (X := transported i j n) (Z := fun U ↦ face U i j)
    (transported_cont i j n) (continuous_face i j)

theorem item_cont (i j : Fin 4) (t : ℝ) (n : ℕ) : Continuous (item (N := N) i j t n) := by
  rw [show item (N := N) i j t n = _ from funext (increment i j t n)]
  exact (overlap_cont i j n).sub (overlap_cont i j (n+1))

theorem sum_time (i j : Fin 4) (t : ℝ) (m : ℕ) (U : Ω) :
    ∑ a ∈ range m, item i j t (a+1) U = leftOver i j U - overlap i j (m+1) U := by
  induction m with
  | zero =>
    rw [sum_range_zero,next_time,transported,evolve_zero,leftOver,sub_self]
  | succ m ih =>
    rw [sum_range_succ,ih,increment]
    ring

def partialEnergy (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (i j : Fin 4) (t : ℝ) (n : ℕ) :=
  (1/16 : ℝ) * E t N (recoil i j t) +
    ∑ m ∈ range (n+n-1), E t N (item i j t (m+1))

theorem partial_exact (i j : Fin 4) (t : ℝ) {n : ℕ} (hn : 0 < n) (U : Ω) :
    kept i j t U =
      ((1/16 : ℝ) * recoil i j t U + ∑ m ∈ range (n+n-1), item i j t (m+1) U) +
        remainder i j n U := by
  rw [sum_time,show n+n-1+1 = n+n by omega,square_time,kept]
  ring

theorem partial_mean (i j : Fin 4) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    E t N (kept i j t) = partialEnergy N i j t n + E t N (remainder i j n) := by
  have hc := continuous_charPlaq G su2FundRep
  let f := fun m ↦ item (N := N) i j t (m+1)
  have hf (m : ℕ) (_ : m ∈ range (n+n-1)) : Continuous (f m) := item_cont _ _ _ _
  have ha : Continuous (fun U : Ω ↦ (1/16 : ℝ) * recoil i j t U) :=
    continuous_const.mul (recoil_cont _ _ _)
  have hb : Continuous (fun U ↦ ∑ m ∈ range (n+n-1), f m U) := continuous_finsetSum _ hf
  have hsum : Continuous (fun U : Ω ↦ (1/16 : ℝ) * recoil i j t U +
      ∑ m ∈ range (n+n-1), f m U) := ha.add hb
  rw [show kept (N := N) i j t = _ from funext (partial_exact i j t hn),
    ymExpect4D_add G hc t N hsum (remainder_cont i j n),
    ymExpect4D_add G hc t N ha hb,ymExpect4D_const_mul,
    Peristrophe.ymExpect4D_sum hc t (range (n+n-1)) f hf]
  rfl

def partialBox (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (t : ℝ) (n : ℕ) :=
  ∑ p : Plane, partialEnergy N p.val.1 p.val.2 t n

def signedHeat (L : ℕ) [NeZero L] (t : ℝ) (n : ℕ) :=
  partialBox (boxFull4D L) t n - 2 * partialBox (boxHalf4D L) t n

theorem length_pos {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) : 0 < length k t := by
  have hp := cost_pos (side k) ht
  unfold length
  exact Nat.ceil_pos.mpr (by positivity)

theorem partial_bound (hN : ∀ a, 2 ≤ N a) {k B : ℕ} (hp : 0 < k)
    (hk : ∀ a, side k ≤ N a) (hv : ∀ a, N a ≤ 2 ^ k * B) {t : ℝ} (ht : 0 ≤ t) :
    |delayed N t - partialBox N t (length k t)| ≤ 24 * errorBill B k := by
  let n := length k t
  have he (p : Plane) :
      |E t N (kept p.val.1 p.val.2 t) - partialEnergy N p.val.1 p.val.2 t n| ≤
        4 * errorBill B k := by
    rw [partial_mean _ _ _ (length_pos hp ht),add_sub_cancel_left]
    exact remainder_bound hN p.property.ne hk hv ht
  rw [delayed,partialBox,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ ↦ he p).trans_eq ?_)
  rw [sum_planes]
  ring

theorem unnormalized_slope {L k B : ℕ} [NeZero L] (hL : 2 ≤ L) (hp : 0 < k)
    (hk : side k ≤ L) (hv : 2 * L ≤ 2 ^ k * B) {t : ℝ} (ht : 0 < t) :
    |defectSlope χ t L - signedHeat L t (length k t)| ≤ 72 * errorBill B k := by
  have hh (i : Fin 4) :
      2 ≤ boxHalf4D L i ∧ side k ≤ boxHalf4D L i ∧ boxHalf4D L i ≤ 2 ^ k * B := by
    fin_cases i <;> simp [boxHalf4D] <;> omega
  have hf (i : Fin 4) :
      2 ≤ boxFull4D L i ∧ side k ≤ boxFull4D L i ∧ boxFull4D L i ≤ 2 ^ k * B := by
    fin_cases i <;> simp [boxFull4D] <;> omega
  have h₁ := partial_bound (N := boxHalf4D L) (k := k) (B := B)
    (fun i ↦ (hh i).1) hp (fun i ↦ (hh i).2.1) (fun i ↦ (hh i).2.2) ht.le
  have h₂ := partial_bound (N := boxFull4D L) (k := k) (B := B)
    (fun i ↦ (hf i).1) hp (fun i ↦ (hf i).2.1) (fun i ↦ (hf i).2.2) ht.le
  rw [slope_after_heat hL ht,signedHeat,
    show ∀ a b c d : ℝ, a - 2*b - (c - 2*d) = a - c - 2*(b-d) by intros; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [h₁,h₂]

theorem summable_error (M : ℕ) [NeZero M] (t : ℕ → ℝ) (ht : ∀ j, 0 < t j) :
    Summable (fun j ↦ |defectSlope χ (t j) (2 * (2 ^ j * M)) -
      signedHeat (2 * (2 ^ j * M)) (t j) (length j (t j))|) := by
  refine Summable.of_norm_bounded_eventually_nat ((error_summable (4*M)).mul_left 72)
    (Filter.eventually_atTop.2 ⟨16,fun j hj ↦ ?_⟩)
  rw [Real.norm_eq_abs,abs_abs]
  have hm : 1 ≤ M := NeZero.pos M
  have hs : 2 ^ j ≤ 2 ^ j * M := by simpa using Nat.mul_le_mul_left (2 ^ j) hm
  have hp : 0 < 2 ^ j := by positivity
  exact unnormalized_slope (L := 2 * (2 ^ j * M)) (k := j) (B := 4*M) (by omega)
    (by omega) ((enough_space hj).trans (by omega)) (le_of_eq (by ring)) (ht j)

end
end Aperanton.AnUnnormalizedSumOverCovariantHeatTimesForTheWilsonSlope4D
