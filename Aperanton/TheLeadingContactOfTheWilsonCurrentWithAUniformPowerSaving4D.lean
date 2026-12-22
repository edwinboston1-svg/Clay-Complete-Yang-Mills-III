/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.HeatKernelDecayAndTransienceOfTheTransverseWilsonWalk4D
import Aperanton.CancellationOfTheTransverseCurrentInTheUnnormalizedWilsonSlope4D
import Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
import Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D

/-!
# Mixed radial and centered currents in the original Wilson law

Write J as R + H, the centered current and the radial source. In
the expansion of the transverse energy only the radial source
needs to be tested against the reconstructed spin. Its mixed
term with R has no contribution beyond one lattice step.

Estimate it using the heat bound in the three transverse directions
and Wilson moments of the six plaquettes around each link. After
rescaling by t the mixed term per site is at most a constant times
the Green bound divided by the square root of t. The leading
contact is three halves in these units, all periods even and at
least four.
-/

namespace Aperanton.TheLeadingContactOfTheWilsonCurrentWithAUniformPowerSaving4D

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep loss)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D
  (square as_loss u_cont)
open Aperanton.FiniteRangeInversionOfTheTransverseWilsonFormInOneDirection4D
open Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D
open Aperanton.SquareArraysOfSeparatedWilsonHolonomiesForEveryNonzeroOffset4D (side)
open Aperanton.HeatKernelDecayAndTransienceOfTheTransverseWilsonWalk4D
  (mixed mixed_green bound bound_pos)
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
  (su2_plaquette_moment_bound_4D)
open Aperanton.CancellationOfTheTransverseCurrentInTheUnnormalizedWilsonSlope4D
  (dominate enough_space)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
  (band_bound)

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

def EvenPeriods (N : Fin 4 → ℕ) := ∀ i, ∃ m : ℕ, N i = 2 * m ∧ 2 ≤ m

theorem even_lower (he : EvenPeriods N) (i : Fin 4) : 2 ≤ N i := by
  obtain ⟨m,hm,hl⟩ := he i
  omega

theorem second_price :
    (((2 : ℝ) + 2) / Real.exp 1) ^ 2 * (((2 : ℝ) + 2) ^ 2 / 4) ≤ 9 := by
  have h : ((2 : ℝ) + 2) / Real.exp 1 ≤ 3 / 2 :=
    (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith only [Real.exp_one_gt_d9])
  linarith only [pow_le_pow_left₀ (by positivity) h 2]

theorem square_cont (i r : Fin 4) (x : Λ) :
    Continuous (fun U : Ω ↦ square U i r x) := by
  unfold square grad
  exact (((u_cont i x).mul (u_cont r _)).sub ((u_cont r x).mul (u_cont i _))).norm.pow 2

def facePower (t : ℝ) (r i : Fin 4) (x : Λ) (U : Ω) := (t * square U i r x)^2

theorem face_cont (t : ℝ) (r i : Fin 4) (x : Λ) :
    Continuous (facePower t r i x) :=
  (continuous_const.mul (square_cont i r x)).pow 2

variable [∀ i, NeZero (N i)]

theorem upper_face (he : EvenPeriods N) {t : ℝ} (ht : 0 < t) (i r : Fin 4) (h : i < r)
    (x : Λ) : E t N (facePower t r i x) ≤ 9 := by
  obtain ⟨m,hm,hl⟩ := he i
  let p : Plaquette4D N := (x,⟨(i,r),h⟩)
  have hu := su2_plaquette_moment_bound_4D (p := p) i (Or.inl rfl) hm hl ht 2
  rw [Nat.cast_ofNat] at hu
  refine le_trans (le_of_eq ?_) (hu.trans second_price)
  congr 1
  funext U
  rw [facePower,← as_loss U h x,loss]

theorem face_moment (he : EvenPeriods N) {t : ℝ} (ht : 0 < t) (r : Fin 4) {i : Fin 4}
    (hi : i ≠ r) (x : Λ) : E t N (facePower t r i x) ≤ 9 := by
  rcases lt_or_gt_of_ne hi with h|h
  · exact upper_face he ht i r h x
  · have hs : (facePower t r i x) = facePower t i r x := by
      funext U
      rw [facePower,facePower,
        TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D.flip U i r]
    rw [hs]
    exact upper_face he ht r i h x

omit [∀ i, NeZero (N i)] in
theorem part_value (U : Ω) (r i : Fin 4) (x : Λ) :
    2 * D (u U r x) (part U r i (u U r) x) =
      square U i r x + square U i r (x - unitStep i) := by
  rw [part_dot]
  simp only [length_u,add_sub_cancel_right,square]

def loadPower (r : Fin 4) (x : Λ) (t : ℝ) (U : Ω) := (t * loadAt U r x)^2

omit [∀ i, NeZero (N i)] in
theorem power_cont (r : Fin 4) (x : Λ) (t : ℝ) :
    Continuous (loadPower r x t) := (continuous_const.mul (load_cont r x)).pow 2

omit [∀ i, NeZero (N i)] in
theorem load_le (r : Fin 4) (x : Λ) (t : ℝ) (U : Ω) :
    loadPower r x t U ≤ 3 / 2 * ∑ i ∈ univ.erase r,
      (facePower t r i x U + facePower t r i (x - unitStep i) U) := by
  let g (i : Fin 4) := t * D (u U r x) (part U r i (u U r) x)
  have he : t * loadAt U r x = ∑ i ∈ univ.erase r, g i := by
    simp only [loadAt,current,lap_val,inner_sum,mul_sum,g]
  have hp (i : Fin 4) : 2 * g i = t * square U i r x + t * square U i r (x - unitStep i) := by
    unfold g
    rw [mul_left_comm,part_value,mul_add]
  have hs (i : Fin 4) :
      2 * g i ^ 2 ≤ facePower t r i x U + facePower t r i (x - unitStep i) U := by
    unfold facePower
    linarith only [congrArg (fun z : ℝ ↦ z^2) (hp i),
      sq_nonneg (t * square U i r x - t * square U i r (x - unitStep i))]
  have hc : (univ.erase r).card = 3 := by simp
  have hu := sq_sum_le_card_mul_sum_sq (s := univ.erase r) (f := g)
  rw [hc,Nat.cast_ofNat] at hu
  have hl := sum_le_sum (s := univ.erase r) (fun i _ ↦ hs i)
  rw [← mul_sum] at hl
  rw [loadPower,he]
  linarith only [hu,hl]

theorem load_moment (he : EvenPeriods N) {t : ℝ} (ht : 0 < t) (r : Fin 4) (x : Λ) :
    E t N (loadPower r x t) ≤ 81 := by
  let f (i : Fin 4) (U : Ω) := facePower t r i x U + facePower t r i (x - unitStep i) U
  have hc := continuous_charPlaq G su2FundRep
  have hf (i : Fin 4) (_ : i ∈ univ.erase r) : Continuous (f i) :=
    (face_cont t r i x).add (face_cont t r i _)
  have hg : Continuous (fun U ↦ 3 / 2 * ∑ i ∈ univ.erase r, f i U) :=
    continuous_const.mul (continuous_finsetSum _ hf)
  refine (ymExpect4D_mono G hc t N (power_cont r x t) hg (load_le r x t)).trans ?_
  rw [ymExpect4D_const_mul,Peristrophe.ymExpect4D_sum hc t _ f hf]
  have h (i : Fin 4) (hi : i ∈ univ.erase r) : E t N (f i) ≤ 18 := by
    have hn := (mem_erase.mp hi).1
    unfold f
    rw [ymExpect4D_add G hc t N (face_cont t r i x) (face_cont t r i _)]
    linarith only [face_moment he ht r hn x,face_moment he ht r hn (x - unitStep i)]
  have hs := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,show (univ.erase r).card = 3 by simp,Nat.cast_ofNat] at hs
  linarith only [hs]

omit [∀ i, NeZero (N i)] in
theorem centered_square (t : ℝ) (U : Ω) (r : Fin 4) (x : Λ) :
    ‖noise t U r x‖ ^ 2 =
      ‖current U r x‖^2 - loadAt U r x ^ 2 + (3/(2*t))^2 := by
  rw [noise,Pi.sub_apply,drift,norm_sub_sq_real,norm_smul,length_u,mul_one,
    Real.norm_eq_abs,sq_abs,real_inner_smul_right,real_inner_comm (u U r x)]
  unfold loadAt
  ring

omit [∀ i, NeZero (N i)] in
theorem local_budget {t : ℝ} (ht : 1 / 10 ≤ t) (U : Ω) (r : Fin 4) (x : Λ) :
    t * (‖noise t U r x‖^2 + t * ‖drift t U r x‖^2) ≤
      t * (‖current U r x‖^2 - 12 * loadAt U r x) + 2 * loadPower r x t U + 45 := by
  have hp : 0 < t := by linarith
  have h₀ : t * (3/(2*t))^2 ≤ 45/2 := by
    field_simp
    linarith
  have he : t * (loadAt U r x - 3/(2*t)) = t * loadAt U r x - 3/2 := by
    field_simp
  rw [centered_square,drift,norm_smul,Real.norm_eq_abs,length_u,mul_one,sq_abs,loadPower]
  linarith only [h₀,congrArg (fun z : ℝ ↦ z^2) he,sq_nonneg (t * loadAt U r x - 9/2),
    mul_nonneg hp.le (sq_nonneg (loadAt U r x))]

def budget (r : Fin 4) (t : ℝ) (U : Ω) :=
  t * (mass (noise t U r) + t * mass (drift t U r))

theorem budget_cont (r : Fin 4) (t : ℝ) : Continuous (budget (N := N) r t) :=
  continuous_const.mul ((mass_cont (X := fun U ↦ noise t U r) (noise_cont t r)).add
    (continuous_const.mul (mass_cont (X := fun U ↦ drift t U r) (drift_cont t r))))

theorem budget_bound {t : ℝ} (ht : 1 / 10 ≤ t) (r : Fin 4) (U : Ω) :
    budget r t U ≤ 2 * (∑ x, loadPower r x t U) + V * 45 := by
  have hp : 0 < t := by linarith
  have h := sum_le_sum (s := univ) fun x _ ↦ local_budget ht U r x
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ] at h
  have he : mass (current U r) ≤ 12 * ∑ x, loadAt U r x := by
    change mass (lap U r (u U r)) ≤ 12 * pairing (u U r) (lap U r (u U r))
    rw [lap_pairing]
    exact lap_mass _ _ _
  unfold budget mass
  unfold mass at he
  linarith only [h,mul_le_mul_of_nonneg_left he hp.le]

theorem mean_budget (he : EvenPeriods N) {t : ℝ} (ht : 1 / 10 ≤ t) (r : Fin 4) :
    E t N (budget r t) ≤ 207 * V := by
  have hc := continuous_charPlaq G su2FundRep
  have hc₁ : Continuous (fun U : Ω ↦ 2 * ∑ x, loadPower r x t U) :=
    continuous_const.mul (continuous_finsetSum _ fun x _ ↦ power_cont r x t)
  have hc₂ : Continuous (fun _ : Ω ↦ V * 45) := continuous_const
  have h := ymExpect4D_mono G hc t N (budget_cont r t)
    (F' := fun U ↦ 2 * (∑ x, loadPower r x t U) + V * 45) (hc₁.add hc₂) (budget_bound ht r)
  rw [ymExpect4D_add G hc t N hc₁ hc₂,ymExpect4D_const_mul,ymExpect4D_const G hc,
    Peristrophe.ymExpect4D_sum hc t univ (fun x ↦ loadPower r x t)
      (fun x _ ↦ power_cont r x t)] at h
  have hu := sum_le_sum (s := univ) fun x _ ↦ load_moment he (by linarith : 0 < t) r x
  rw [sum_const,nsmul_eq_mul,card_univ] at hu
  linarith only [h,hu]

def cross (r : Fin 4) (t : ℝ) (n : ℕ) (U : Ω) :=
  pairing (noise t U r) (green U r n (drift t U r))

def localCross (r : Fin 4) (t : ℝ) (n : ℕ) (U : Ω) :=
  mixed r (green U r n) (noise t U r) (drift t U r)

omit [∀ i, NeZero (N i)] in
theorem far_cont (t : ℝ) (r : Fin 4) (x y : Λ) :
    Continuous (fun U : Ω ↦ remote r x (drift t U r) y) := by
  by_cases h : Reach r 1 y x
  · simp only [remote,ite_eq_left h]
    exact continuous_const
  · simp only [remote,ite_eq_right h]
    exact drift_cont t r y

omit [∀ i, NeZero (N i)] in
theorem far_fixed (r : Fin 4) (x : Λ) (a : Fin 3) (s t : ℝ) (U : Ω) :
    remote r x (drift t (moved r x a s U) r) = remote r x (drift t U r) := by
  funext y
  by_cases h : Reach r 1 y x
  · simp only [remote,ite_eq_left h]
  · have hy : y ≠ x := fun he ↦ h (Or.inl he)
    have he : current (moved r x a s U) r y = current U r y := current_fixed h a s U
    simp only [remote,ite_eq_right h,drift,loadAt,he,unchanged r hy]

def far (r : Fin 4) (t : ℝ) (n : ℕ) (x : Λ) (U : Ω) :=
  green U r n (remote r x (drift t U r)) x

omit [∀ i, NeZero (N i)] in
theorem far_green (r : Fin 4) (t : ℝ) (n : ℕ) (x : Λ) :
    Continuous (far r t n x) :=
  green_cont r (X := fun U ↦ remote r x (drift t U r)) (far_cont t r x) n x

theorem cross_cont (r : Fin 4) (t : ℝ) (n : ℕ) : Continuous (cross (N := N) r t n) :=
  pairing_cont (X := fun U ↦ noise t U r) (Z := fun U ↦ green U r n (drift t U r))
    (noise_cont t r) (green_cont r (X := fun U ↦ drift t U r) (drift_cont t r) n)

theorem cross_sub (r : Fin 4) (t : ℝ) (n : ℕ) (U : Ω) :
    localCross r t n U = cross r t n U - ∑ x, D (noise t U r x) (far r t n x U) := by
  simp only [localCross,mixed,near,map_sub,Pi.sub_apply,inner_sub_right,sum_sub_distrib,
    cross,pairing,far]

theorem local_cont (r : Fin 4) (t : ℝ) (n : ℕ) : Continuous (localCross (N := N) r t n) := by
  rw [show localCross (N := N) r t n = _ from funext (cross_sub r t n)]
  exact (cross_cont r t n).sub (continuous_finsetSum _ fun x _ ↦
    (noise_cont t r x).inner (far_green r t n x))

theorem at_contact (hN : ∀ i, 2 ≤ N i) (r : Fin 4) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    E t N (cross r t n) = E t N (localCross r t n) := by
  let Z (x : Λ) (U : Ω) := D (noise t U r x) (far r t n x U)
  have hz (x : Λ) (_ : x ∈ univ) : Continuous (Z x) :=
    (noise_cont t r x).inner (far_green r t n x)
  have h (x : Λ) : E t N (Z x) = 0 := by
    refine zero_against_fixed hN (far_green r t n x) ?_ ht
    intro a s U
    rw [far,← green_off (off_move r x a s U),far_fixed]
    rfl
  rw [show localCross (N := N) r t n = _ from funext (cross_sub r t n)]
  rw [ymExpect4D_sub G (continuous_charPlaq G su2FundRep) t N (cross_cont r t n)
      (show Continuous (fun U ↦ ∑ x, Z x U) from continuous_finsetSum _ hz),
    Peristrophe.ymExpect4D_sum (continuous_charPlaq G su2FundRep) t univ Z hz]
  simp only [h,sum_const_zero,sub_zero]

theorem mixed_point {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : ∀ i, 2 ^ k ≤ N i)
    (r : Fin 4) (n : ℕ) (U : Ω) :
    |(2 * t * Real.sqrt t) * localCross r t n U| ≤
      (7 * bound k n) * budget r t U := by
  have h := mixed_green U r hk n (noise t U r) (drift t U r) (Real.sqrt_nonneg t)
  rw [Real.sq_sqrt ht.le] at h
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2 * t * Real.sqrt t),budget,localCross]
  linarith only [mul_le_mul_of_nonneg_left h ht.le]

theorem mixed_mean (he : EvenPeriods N) {t : ℝ} (ht : 1 / 10 ≤ t)
    {k : ℕ} (hk : ∀ i, 2 ^ k ≤ N i) (r : Fin 4) (n : ℕ) :
    t * Real.sqrt t * |E t N (cross r t n)| ≤ 1449 / 2 * bound k n * V := by
  have hp : 0 < t := by linarith
  have hm := dominate t
    (f := fun U : Ω ↦ (2 * t * Real.sqrt t) * localCross r t n U)
    (g := fun U : Ω ↦ (7 * bound k n) * budget r t U)
    (continuous_const.mul (local_cont r t n)) (continuous_const.mul (budget_cont r t))
    (mixed_point hp hk r n)
  rw [ymExpect4D_const_mul,ymExpect4D_const_mul,abs_mul,
    abs_of_pos (by positivity : 0 < 2 * t * Real.sqrt t)] at hm
  rw [at_contact (even_lower he) r n hp]
  have hb := bound_pos k n
  linarith only [hm,mul_le_mul_of_nonneg_left (mean_budget he ht r) hb.le]

def residual (r : Fin 4) (t : ℝ) (n : ℕ) (U : Ω) :=
  pairing (noise t U r) (flow U r n (u U r))

theorem residual_continuous (r : Fin 4) (t : ℝ) (n : ℕ) :
    Continuous (residual (N := N) r t n) :=
  pairing_cont (X := fun U ↦ noise t U r) (Z := fun U ↦ flow U r n (u U r))
    (noise_cont t r) (flow_cont r (X := fun U ↦ u U r) (u_cont r) n)

def contact (r : Fin 4) (t : ℝ) (n : ℕ) (U : Ω) :=
  contacts r (green U r n) (noise t U r)

theorem contact_identity (r : Fin 4) (t : ℝ) (n : ℕ) (U : Ω) :
    pairing (noise t U r) (green U r n (noise t U r)) =
      V * (3/(2*t)) - cross r t n U - residual r t n U := by
  have hg : green U r n (noise t U r) =
      u U r - flow U r n (u U r) - green U r n (drift t U r) := by
    rw [noise,map_sub,current,green_lap]
  rw [hg,pairing_sub_right,pairing_sub_right,noise_total,cross,residual]
  ring

theorem exact_contact (hN : ∀ i, 2 ≤ N i) (r : Fin 4) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    E t N (contact r t n) = V * (3/(2*t)) - E t N (cross r t n) - E t N (residual r t n) := by
  have hc := continuous_charPlaq G su2FundRep
  have hb : Continuous (fun _ : Ω ↦ V * (3/(2*t))) := continuous_const
  have hd : Continuous (fun U : Ω ↦ V * (3/(2*t)) - cross r t n U) :=
    hb.sub (cross_cont r t n)
  unfold contact
  rw [← centered_green hN r n ht]
  simp_rw [contact_identity]
  rw [ymExpect4D_sub G hc t N hd (residual_continuous r t n),
    ymExpect4D_sub G hc t N hb (cross_cont r t n),ymExpect4D_const G hc]

theorem product_price (X Z : Y) {t : ℝ} (ht : 0 ≤ t) :
    |(2 * t * Real.sqrt t) * pairing X Z| ≤ t * mass X + t^2 * mass Z := by
  have h (x : Λ) :
      (2 * t * Real.sqrt t) * |D (X x) (Z x)| ≤ t * ‖X x‖^2 + t^2 * ‖Z x‖^2 := by
    refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)).trans ?_
    have he := mul_nonneg ht (sq_nonneg (‖X x‖ - Real.sqrt t * ‖Z x‖))
    rw [sub_sq,mul_pow,Real.sq_sqrt ht] at he
    linarith only [he]
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2 * t * Real.sqrt t),pairing]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [mul_sum,mass,mass,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun x _ ↦ h x

theorem residual_bound (he : EvenPeriods N) {t : ℝ} (ht : 1 / 10 ≤ t)
    {j B : ℕ} (hs : ∀ i, side j ≤ N i) (hv : ∀ i, N i ≤ 2 ^ j * B) (r : Fin 4) :
    2 * t * Real.sqrt t * |E t N (residual r t (length j t))| ≤
      207 * V + t^2 * errorBill B j := by
  have hp : 0 < t := by linarith
  let n := length j t
  let f (U : Ω) := mass (u U r - restore U r j t)
  have hf : Continuous f := residual_cont r (X := fun U ↦ u U r) (u_cont r) n
  have hg : Continuous (fun U : Ω ↦ t^2 * f U) := continuous_const.mul hf
  have h (U : Ω) : |(2 * t * Real.sqrt t) * residual r t n U| ≤ budget r t U + t^2 * f U := by
    have hu : f U = mass (flow U r n (u U r)) := by
      unfold f restore current
      rw [green_lap,sub_sub_cancel]
    rw [hu,residual]
    refine (product_price _ _ hp.le).trans (add_le_add ?_ le_rfl)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg hp.le (mass_nn _))) hp.le
  have hc := continuous_charPlaq G su2FundRep
  have hm := dominate t
    (f := fun U : Ω ↦ (2 * t * Real.sqrt t) * residual r t n U)
    (g := fun U : Ω ↦ budget r t U + t^2 * f U)
    (continuous_const.mul (residual_continuous r t n)) ((budget_cont r t).add hg) h
  rw [ymExpect4D_const_mul,abs_mul,abs_of_pos (by positivity : 0 < 2 * t * Real.sqrt t),
    ymExpect4D_add G hc t N (budget_cont r t) hg,ymExpect4D_const_mul] at hm
  exact hm.trans (add_le_add (mean_budget he ht r) (mul_le_mul_of_nonneg_left
    (wilson_reconstruction (even_lower he) hs hv hp.le r) (sq_nonneg t)))

theorem length_cost {j : ℕ} (hj : 48 ≤ j) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 2 ^ j) :
    bound j (length j t) ≤ 2801 := by
  have hj' : (j : ℝ) + 1 ≤ 2^j := by exact_mod_cast Nat.lt_two_pow_self (n := j)
  have hg : (15360000000001 : ℝ) ≤ 2^j := by
    exact (by norm_num : (15360000000001 : ℝ) ≤ 2^48).trans
      (pow_le_pow_right₀ (by norm_num) hj)
  have he : t + j + 1 ≤ 2 * 2^j := by linarith only [hu,hj']
  have hm := mul_le_mul he (by linarith only [hj'] : (j : ℝ) ≤ 2^j)
    (Nat.cast_nonneg _) (by positivity)
  have hn : (length j t : ℝ) ≤ 6 * (2 ^ j : ℝ)^3 := by
    linarith only [length_le j ht,hm,mul_le_mul_of_nonneg_right hg (sq_nonneg (2^j)),
      one_le_pow₀ (by linarith only [hg] : (1 : ℝ) ≤ 2^j) (n := 2)]
  have hl := (div_le_one (by positivity : 0 < 6 * (2 ^ j : ℝ)^3)).mpr hn
  unfold bound
  linarith only [hl]

theorem error_cost (j : ℕ) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 2 ^ j) :
    t^2 * errorBill (2^j) j ≤ 2 := by
  have hx : (2 : ℝ)^j ≤ Real.exp j := by
    have h : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
    simpa only [mul_one] using
      ((pow_le_pow_left₀ (by norm_num) h j).trans_eq (Real.exp_nat_mul 1 j).symm)
  have hp := Real.exp_pos (j : ℝ)
  have ho := Real.one_le_exp (Nat.cast_nonneg j)
  have hc : 1 + ((2 : ℝ)^j)^8 ≤ 2 * Real.exp (j : ℝ)^8 := by
    linarith only [one_le_pow₀ ho (n := 8),pow_le_pow_left₀ (by positivity) hx 8]
  unfold errorBill
  push_cast
  refine (mul_le_mul (pow_le_pow_left₀ ht (hu.trans hx) 2)
    (mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by positivity) hx 4)
      hc (by positivity) (by positivity)) (Real.exp_pos _).le)
    (by positivity) (by positivity)).trans ?_
  have he : Real.exp (j : ℝ)^14 * Real.exp (j * (-17 : ℝ)) ≤ 1 := by
    rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_one_iff]
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) j]
  linarith only [he]

theorem contact_power_saving (he : EvenPeriods N) {j : ℕ} (hj : 48 ≤ j)
    (hk : ∀ i, 2 ^ j ≤ N i) (hv : ∀ i, N i ≤ 2 ^ j * 2 ^ j)
    {t : ℝ} (ht : 1 / 10 ≤ t) (hu : t ≤ 2 ^ j) (r : Fin 4) :
    t * Real.sqrt t * |E t N (contact r t (length j t)) - V * (3/(2*t))| ≤ 2030000 * V := by
  have hp : 0 < t := by linarith
  have hn : 1 ≤ V := by exact_mod_cast (show 1 ≤ Fintype.card Λ from Fintype.card_pos)
  have hs (i : Fin 4) : side j ≤ N i := (enough_space (by omega : 16 ≤ j)).trans (hk i)
  have hb := mul_le_mul_of_nonneg_right (length_cost hj hp.le hu) (Nat.cast_nonneg
    (α := ℝ) (Fintype.card Λ))
  have hm := mixed_mean he ht hk r (length j t)
  have hr := residual_bound he ht hs hv r
  rw [exact_contact (even_lower he) r _ hp,show ∀ a b c : ℝ, a - b - c - a = -b - c by
    intros; ring]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity : 0 ≤ t * Real.sqrt t)).trans ?_
  rw [abs_neg]
  linarith only [hm,hr,hb,hn,error_cost j hp.le hu]

def rescaled (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (r : Fin 4) (j : ℕ) (t : ℝ) :=
  t * E t N (contact r t (length j t)) / (Fintype.card (Site4D N) : ℝ)

theorem contact_band (he : EvenPeriods N) {j : ℕ} (hj : 120 ≤ j)
    (hk : ∀ i, 2 ^ j ≤ N i) (hv : ∀ i, N i ≤ 2 ^ j * 2 ^ j)
    {t : ℝ} (ht : t ∈ band j) (r : Fin 4) :
    |rescaled N r j t - 3 / 2| ≤ 2030000 / Real.sqrt t := by
  have hh : (120 : ℝ) ≤ j := by exact_mod_cast hj
  have hp : 1/10 ≤ t := by linarith only [hh,lower_speed ht]
  have hu : t ≤ 2^j := by
    have hl : (j : ℝ) + 1 ≤ 2^j := by exact_mod_cast Nat.lt_two_pow_self (n := j)
    linarith only [hl,hh,(band_bound hj ht).2]
  have hn : 0 < V := Nat.cast_pos.mpr Fintype.card_pos
  have h₀ : 0 < t := (band_bound hj ht).1
  have h := contact_power_saving he (by omega) hk hv hp hu r
  rw [show rescaled N r j t - 3 / 2 =
      t * (E t N (contact r t (length j t)) - V * (3/(2*t))) / V by
    unfold rescaled
    field_simp]
  rw [abs_div,abs_mul,abs_of_pos hn,abs_of_pos h₀,div_le_div_iff₀ hn (by positivity)]
  linarith only [h]

/-- The same threshold works on all of the even tori and all four directions. -/
theorem contact_limit {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∀ j ≥ J, ∀ t ∈ band j, ∀ (N : Fin 4 → ℕ) [∀ i, NeZero (N i)],
      EvenPeriods N → (∀ i, 2 ^ j ≤ N i) → (∀ i, N i ≤ 2 ^ j * 2 ^ j) →
        ∀ r : Fin 4, |rescaled N r j t - 3 / 2| < ε := by
  obtain ⟨M,hM⟩ := exists_nat_gt (8 * (2030000 / ε)^2)
  refine ⟨max 120 M,?_⟩
  intro j hj t ht N _ he hk hv r
  obtain ⟨ha,hb⟩ := max_le_iff.mp hj
  refine (contact_band he ha hk hv ht r).trans_lt ?_
  have h₀ := (band_bound ha ht).1
  have hs : 2030000 / ε < Real.sqrt t := by
    apply (Real.lt_sqrt (by positivity)).mpr
    linarith only [hM,(Nat.cast_le.mpr hb : (M : ℝ) ≤ j),lower_speed ht]
  rw [div_lt_iff₀ (by positivity)]
  exact ((div_lt_iff₀ hε).mp hs).trans_eq (mul_comm _ _)

end
end Aperanton.TheLeadingContactOfTheWilsonCurrentWithAUniformPowerSaving4D
