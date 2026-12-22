/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D
import Aperanton.DefectSlopeLocalShift4D

/-!
# Cancellation of the transverse current in the signed Wilson slope

Sum the quadratic forms over the four link directions. Each face
is counted twice. Keep the radial sources and the contacts of the
centered sources after applying the finite Green sum. The explicit bulk
term cancels identically between twice the half and the full box.

Control the residual in the Wilson integral by the reconstruction
estimate in total squared norm. The error in the unnormalized slope
decays geometrically on dyadic boxes and is uniform for all couplings
at least one tenth, including couplings outside the two-loop bands.
-/

namespace Aperanton.CancellationOfTheTransverseCurrentInTheUnnormalizedWilsonSlope4D

open Finset
open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecCellReflection4D (sum_planes)
open Aperanton.DefectSlopeLocalShift4D (card_site4D_half card_site4D_full)
open Aperanton.Klitys (plaqSum meanActionHalf_of_pos meanActionFull_of_pos defectSlope)
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (loss)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.SquareArraysOfSeparatedWilsonHolonomiesForEveryNonzeroOffset4D
  (side volume_le side_upper)
open Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D
  (quadratic square diagonal as_loss Plane u_cont)
open Aperanton.FiniteRangeInversionOfTheTransverseWilsonFormInOneDirection4D
open Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D

set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "D" => inner ℝ
local notation "E" => ymExpect4D G χ
variable {N : Fin 4 → ℕ}
local notation "Λ" => Site4D N
local notation "Ω" => (Link4D N → G)

theorem current_norm (U : Ω) (r : Fin 4) (x : Λ) : ‖current U r x‖ ≤ 12 := by
  have h (i : Fin 4) : ‖part U r i (u U r) x‖ ≤ 4 := by
    unfold part
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans ?_)
    rw [fw_norm,bw_norm,length_u,length_u,length_u]
    norm_num
  unfold current
  rw [lap_val]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ ↦ h i).trans ?_)
  have he : (univ.erase r).card = 3 := by simp
  rw [sum_const,he]
  norm_num

theorem load_bound (U : Ω) (r : Fin 4) (x : Λ) : |loadAt U r x| ≤ 12 := by
  unfold loadAt
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [length_u,one_mul]
  exact current_norm _ _ _

theorem drift_bound {t : ℝ} (ht : 1 / 10 ≤ t) (U : Ω) (r : Fin 4) (x : Λ) :
    ‖drift t U r x‖ ≤ 27 := by
  have hp : 0 < t := by linarith
  have h : 3/(2*t) ≤ 15 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  rw [drift,norm_smul,Real.norm_eq_abs,length_u,mul_one]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_pos (by positivity : 0 < 3/(2*t))]
  linarith only [h,load_bound U r x]

theorem tail_factor {t : ℝ} (ht : 1 / 10 ≤ t) (U : Ω) (r : Fin 4) (x : Λ) :
    ‖(current U r - (2 : ℝ) • noise t U r) x‖ ≤ 66 := by
  have h : (current U r - (2 : ℝ) • noise t U r) x =
      (2 : ℝ) • drift t U r x - current U r x := by
    simp only [Pi.sub_apply,Pi.add_apply,noise,two_smul]
    abel
  rw [h]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [drift_bound ht U r x,current_norm U r x]

theorem scaled_product {a b : ℍ} (ha : ‖a‖ ≤ 66) (s : ℝ) :
    |D a b| ≤ 1089 * Real.exp (-s) + Real.exp s * ‖b‖^2 := by
  refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right ha
    (norm_nonneg _)).trans ?_)
  apply le_of_mul_le_mul_left _ (Real.exp_pos s)
  have he : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  linarith only [he,sq_nonneg (Real.exp s * ‖b‖ - 33)]

variable [∀ i, NeZero (N i)]

theorem pointwise {t : ℝ} (ht : 1 / 10 ≤ t) (r : Fin 4) (j : ℕ) (U : Ω) :
    |tail r t (length j t) U| ≤
      (Fintype.card Λ : ℝ) * (1089 * Real.exp (-(10 * j))) +
      Real.exp (10 * j) * mass (u U r - restore U r j t) := by
  rw [restore,current,green_lap,sub_sub_cancel,tail,pairing]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (s := univ) (fun x _ ↦ scaled_product
    (b := flow U r (length j t) (u U r) x) (tail_factor ht U r x) (10*j))).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,mass]

theorem dominate (t : ℝ) {f g : Ω → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ U, |f U| ≤ g U) : |E t N f| ≤ E t N g := by
  have hc := continuous_charPlaq G su2FundRep
  refine abs_le.mpr ⟨?_,ymExpect4D_mono G hc t N hf hg (fun U ↦ (abs_le.mp (h U)).2)⟩
  rw [← ymExpect4D_neg]
  exact ymExpect4D_mono G hc t N hg.neg hf (fun U ↦ (abs_le.mp (h U)).1)

def price (B j : ℕ) :=
  (B : ℝ)^4 * (1090 + (B : ℝ)^8) * Real.exp (j * (-7 : ℝ))

theorem price_sum (B : ℕ) : Summable (price B) :=
  (Real.summable_exp_nat_mul_iff.mpr (by norm_num : (-7 : ℝ) < 0)).mul_left _

theorem small_tail (hN : ∀ i, 2 ≤ N i) {j B : ℕ}
    (hk : ∀ i, side j ≤ N i) (hv : ∀ i, N i ≤ 2 ^ j * B)
    {t : ℝ} (ht : 1 / 10 ≤ t) (r : Fin 4) :
    |E t N (tail r t (length j t))| ≤ price B j := by
  have hs := continuous_charPlaq G su2FundRep
  have hr : Continuous (fun U : Ω ↦ mass (u U r - restore U r j t)) :=
    residual_cont r (X := fun U ↦ u U r) (u_cont r) (length j t)
  have hc : Continuous (fun _ : Ω ↦ (Fintype.card Λ : ℝ) *
      (1089 * Real.exp (-(10 * j)))) := continuous_const
  have hm : Continuous (fun U : Ω ↦ Real.exp (10 * j) * mass (u U r - restore U r j t)) :=
    continuous_const.mul hr
  refine (dominate (g := fun U ↦ (Fintype.card Λ : ℝ) * (1089 * Real.exp (-(10*j))) +
    Real.exp (10*j) * mass (u U r - restore U r j t)) t
    (tail_cont r t (length j t)) (hc.add hm)
    (pointwise ht r j)).trans ?_
  rw [ymExpect4D_add G hs t N hc hm,ymExpect4D_const G hs,ymExpect4D_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right (volume_le hv) (by positivity))
    (mul_le_mul_of_nonneg_left (wilson_reconstruction hN hk hv (by linarith : 0 ≤ t) r)
      (by positivity))).trans ?_
  rw [mul_mul_mul_comm,← Real.exp_add,errorBill,
    mul_left_comm (Real.exp (10 * j)),← Real.exp_add,price]
  exact le_of_eq (by ring_nf)

theorem direction (U : Ω) (r : Fin 4) :
    quadratic r U U = ∑ x, ∑ i, square U i r x := by
  unfold quadratic transverse along mass
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  have he := add_sum_erase univ (fun i ↦ square U i r x) (mem_univ r)
  change ∑ i ∈ univ.erase r, square U i r x = ∑ i, square U i r x
  simpa only [diagonal,zero_add] using he

omit [∀ i, NeZero (N i)] in
theorem around_site (U : Ω) (x : Λ) :
    (∑ r, ∑ i, square U i r x) = 2 * ∑ p : Plane, loss U (x,p) := by
  have rev := TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D.flip U
  simp only [Fin.sum_univ_four,sum_planes,as_loss,diagonal,
    rev 1 0,rev 2 0,rev 3 0,rev 2 1,rev 3 1,rev 3 2]
  ring

theorem sum_quadratic (U : Ω) :
    ∑ r, quadratic r U U = 2 * (12 * Fintype.card Λ - plaqSum χ U) := by
  simp_rw [direction]
  rw [sum_comm]
  simp_rw [around_site]
  rw [← mul_sum,plaqSum,Fintype.sum_prod_type]
  simp only [loss,sum_sub_distrib]
  have h : (∑ _ : Plane, (2 : ℝ)) = 12 := by rw [sum_planes]; norm_num
  rw [h,sum_const,card_univ,nsmul_eq_mul,mul_comm _ (12 : ℝ)]

def response (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (t : ℝ) (n : ℕ) :=
  (1/2 : ℝ) * ∑ r, (E t N (retained r t n) -
    E t N (fun U ↦ contacts r (green U r n) (noise t U r)))

def totalTail (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (t : ℝ) (n : ℕ) :=
  (1/2 : ℝ) * ∑ r, E t N (tail r t n)

theorem mean (hN : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    E t N (plaqSum χ) = (Fintype.card Λ : ℝ) * (12 - 6/t) -
      response N t n - totalTail N t n := by
  have hs := continuous_charPlaq G su2FundRep
  have hf (r : Fin 4) (_ : r ∈ univ) : Continuous (fun U : Ω ↦ quadratic r U U) := by
    simp_rw [quadratic,← lap_pairing]
    exact pairing_cont (X := fun U ↦ u U r) (Z := fun U ↦ current U r)
      (u_cont r) (current_cont r)
  have h := Peristrophe.ymExpect4D_sum hs t univ (fun r (U : Ω) ↦ quadratic r U U) hf
  have hc : Continuous (fun _ : Ω ↦ 12 * (Fintype.card Λ : ℝ)) := continuous_const
  simp_rw [sum_quadratic,split_energy hN _ n ht] at h
  rw [ymExpect4D_const_mul,ymExpect4D_sub G hs t N hc (Klitys.continuous_plaqSum hs),
    ymExpect4D_const G hs,sum_add_distrib,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
  unfold response totalTail
  linear_combination -h / 2

theorem small_total (hN : ∀ i, 2 ≤ N i) {j B : ℕ}
    (hk : ∀ i, side j ≤ N i) (hv : ∀ i, N i ≤ 2 ^ j * B)
    {t : ℝ} (ht : 1 / 10 ≤ t) :
    |totalTail N t (length j t)| ≤ 2 * price B j := by
  rw [totalTail,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ ↦ small_tail hN hk hv ht i)) (by norm_num : (0 : ℝ) ≤ 1/2)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

def signed (L : ℕ) [NeZero L] (t : ℝ) (n : ℕ) :=
  response (boxFull4D L) t n - 2 * response (boxHalf4D L) t n

theorem exact_slope {L : ℕ} [NeZero L] (hL : 2 ≤ L) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    defectSlope χ t L - signed L t n =
      totalTail (boxFull4D L) t n - 2 * totalTail (boxHalf4D L) t n := by
  have hh (i : Fin 4) : 2 ≤ boxHalf4D L i := by
    fin_cases i <;> simp [boxHalf4D] <;> omega
  have hf (i : Fin 4) : 2 ≤ boxFull4D L i := by
    fin_cases i <;> simp [boxFull4D] <;> omega
  rw [defectSlope,meanActionHalf_of_pos χ t (NeZero.pos L),
    meanActionFull_of_pos χ t (NeZero.pos L),mean hh ht n,mean hf ht n,
    card_site4D_half,card_site4D_full,signed]
  push_cast
  ring

theorem unnormalized_slope {L j B : ℕ} [NeZero L]
    (hL : 2 ≤ L) (hk : side j ≤ L) (hv : 2 * L ≤ 2 ^ j * B)
    {t : ℝ} (ht : 1 / 10 ≤ t) :
    |defectSlope χ t L - signed L t (length j t)| ≤ 6 * price B j := by
  have hh (i : Fin 4) :
      2 ≤ boxHalf4D L i ∧ side j ≤ boxHalf4D L i ∧ boxHalf4D L i ≤ 2 ^ j * B := by
    fin_cases i <;> simp [boxHalf4D] <;> omega
  have hf (i : Fin 4) :
      2 ≤ boxFull4D L i ∧ side j ≤ boxFull4D L i ∧ boxFull4D L i ≤ 2 ^ j * B := by
    fin_cases i <;> simp [boxFull4D] <;> omega
  have h₁ := small_total (N := boxHalf4D L) (j := j) (B := B)
    (fun i ↦ (hh i).1) (fun i ↦ (hh i).2.1) (fun i ↦ (hh i).2.2) ht
  have h₂ := small_total (N := boxFull4D L) (j := j) (B := B)
    (fun i ↦ (hf i).1) (fun i ↦ (hf i).2.1) (fun i ↦ (hf i).2.2) ht
  rw [exact_slope hL (by linarith : 0 < t)]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [h₁,h₂]

theorem enough_space {j : ℕ} (hj : 16 ≤ j) : side j ≤ 2 ^ j := by
  have h : 8192 * j + 2 ≤ (2 ^ j)^2 := by
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j hj ih =>
      rw [pow_succ 2 j,mul_pow,show (2 : ℕ)^2 = 4 by decide]
      omega
  have hh : side j ^ 2 ≤ 8192 * j + 2 := by exact_mod_cast side_upper j
  exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (Nat.zero_le _) (hh.trans h)

theorem summable_signed_error (M : ℕ) [NeZero M] (t : ℕ → ℝ) (ht : ∀ j, 1 / 10 ≤ t j) :
    Summable (fun j ↦ |defectSlope χ (t j) (2 * (2 ^ j * M)) -
      signed (2 * (2 ^ j * M)) (t j) (length j (t j))|) := by
  refine Summable.of_norm_bounded_eventually_nat ((price_sum (4*M)).mul_left 6)
    (Filter.eventually_atTop.2 ⟨16,fun j hj ↦ ?_⟩)
  rw [Real.norm_eq_abs,abs_abs]
  have hm : 1 ≤ M := NeZero.pos M
  have hs : 2 ^ j ≤ 2 ^ j * M := by simpa using Nat.mul_le_mul_left (2 ^ j) hm
  have hp : 0 < 2 ^ j := by positivity
  exact unnormalized_slope (L := 2 * (2 ^ j * M)) (j := j) (B := 4*M) (by omega)
    ((enough_space hj).trans (by omega)) (le_of_eq (by ring)) (ht j)

end
end Aperanton.CancellationOfTheTransverseCurrentInTheUnnormalizedWilsonSlope4D
