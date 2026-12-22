/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FiniteRangeInversionOfTheTransverseWilsonFormInOneDirection4D
import Aperanton.SU2HaarLieIBPCasimirAndWittenStein4D

/-!
# The transverse equation of motion under the Wilson law

Compute the change of the entire action along each Pauli circle
in a single link, using the transverse form from the other three
directions. The unit-sphere curvature contributes three to the
radial term. Separate this exact radial term from the current.

The remaining vector has zero mean against every continuous
vector independent of the link. In particular two such vectors
are orthogonal unless the two sites coincide or are transverse
neighbors, even after transport by a linear map depending on
all the other directions.
-/

namespace Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D

open Finset MeasureTheory
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.SU2HaarLieIBPCasimirAndWittenStein4D
open Aperanton.PeriodicCirclePinByPinTwistBridge4D (su2PauliDot)
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D
  (quadratic action_difference u_cont)
open Aperanton.FiniteRangeInversionOfTheTransverseWilsonFormInOneDirection4D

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

def basis : Fin 3 → ℍ := ![⟨0,0,0,-1⟩,⟨0,0,-1,0⟩,⟨0,1,0,0⟩]

theorem basis_sq (a : Fin 3) : basis a * basis a = -1 := by
  fin_cases a <;> apply Quaternion.ext <;> norm_num [basis]

theorem quat_rot (a : Fin 3) (s : ℝ) :
    quat (su2PauliRot a s) = Real.cos s • (1 : ℍ) + Real.sin s • basis a := by
  unfold quat
  rw [su2PauliRot_mat]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  fin_cases a <;> apply Quaternion.ext <;>
    simp [su2PauliMat,su2PauliDot,su2PauliVec,basis,-Complex.ofReal_cos,-Complex.ofReal_sin]

theorem tangent (q : ℍ) (a : Fin 3) : D q (q * basis a) = 0 := by
  fin_cases a <;> simp [Quaternion.inner_def,basis] <;> ring

theorem resolution {q : ℍ} (hq : ‖q‖ = 1) (v w : ℍ) :
    (∑ a, D (q * basis a) v * D (q * basis a) w) =
      D v w - D q v * D q w := by
  have h := Quaternion.normSq_eq_norm_mul_self q
  rw [hq,one_mul,Quaternion.normSq_def'] at h
  have he : (∑ a, D (q * basis a) v * D (q * basis a) w) + D q v * D q w =
      (q.1 ^ 2 + q.2 ^ 2 + q.3 ^ 2 + q.4 ^ 2) * D v w := by
    rw [Fin.sum_univ_three]
    simp [Quaternion.inner_def,basis]
    ring
  rw [h,one_mul] at he
  linarith only [he]

theorem rotation_value (g : G) (a : Fin 3) (s : ℝ) :
    quat (g * su2PauliRot a s) = Real.cos s • quat g + Real.sin s • (quat g * basis a) := by
  rw [quat_mul,quat_rot,mul_add,mul_smul_comm,mul_smul_comm,mul_one]

theorem rotation_deriv (g : G) (a : Fin 3) (s : ℝ) :
    HasDerivAt (fun t ↦ quat (g * su2PauliRot a t)) (quat (g * su2PauliRot a s) * basis a) s := by
  simp only [rotation_value,add_mul,smul_mul_assoc,mul_assoc,basis_sq,mul_neg_one]
  refine (((Real.hasDerivAt_cos s).smul_const (quat g)).add
    ((Real.hasDerivAt_sin s).smul_const (quat g * basis a))).congr_deriv ?_
  rw [neg_smul,smul_neg,add_comm]
def moved (r : Fin 4) (x : Λ) (a : Fin 3) (s : ℝ) (U : Ω) :=
  linkRightMul (x,r) (su2PauliRot a s) U

theorem move_zero (r : Fin 4) (x : Λ) (a : Fin 3) (U : Ω) : moved r x a 0 U = U := by
  rw [moved,su2PauliRot_zero,linkRightMul_one]

theorem move_cont (r : Fin 4) (x : Λ) (a : Fin 3) :
    Continuous (fun p : ℝ × Ω ↦ moved r x a p.1 p.2) :=
  (continuous_linkRightMul_joint G (x,r)).comp
    (((continuous_su2PauliRot a).comp continuous_fst).prodMk continuous_snd)

theorem off_move (r : Fin 4) (x : Λ) (a : Fin 3) (s : ℝ) (U : Ω) :
    Off r U (moved r x a s U) := by
  intro y i hi
  simp [moved,linkRightMul,Function.update_of_ne,hi]

theorem move_at (r : Fin 4) (x : Λ) (a : Fin 3) (s : ℝ) (U : Ω) :
    u (moved r x a s U) r x = quat (U (x,r) * su2PauliRot a s) := by
  simp only [moved,linkRightMul,u,Function.update_self]

theorem unchanged (r : Fin 4) {x y : Λ} (h : y ≠ x) (a : Fin 3) (s : ℝ) (U : Ω) :
    u (moved r x a s U) r y = u U r y := by
  simp [moved,linkRightMul,u,Function.update_of_ne,h]

theorem move_deriv (r : Fin 4) (x : Λ) (a : Fin 3) (s : ℝ) (U : Ω) :
    HasDerivAt (fun t ↦ u (moved r x a t U) r x)
      (u (moved r x a s U) r x * basis a) s := by
  simp only [move_at]
  exact rotation_deriv _ _ _

def spike (x : Λ) (q : ℍ) : Y := fun y ↦ if y = x then q else 0

theorem spike_at (x : Λ) (q : ℍ) : spike x q x = q := by simp [spike]

theorem spin_move (r : Fin 4) (x : Λ) (a : Fin 3) (s : ℝ) (U : Ω) :
    u (moved r x a s U) r = u U r + spike x (u (moved r x a s U) r x - u U r x) := by
  funext y
  by_cases h : y = x
  · subst y
    simp [spike]
  · simp [spike,h,unchanged _ h]

variable [∀ i, NeZero (N i)]

theorem spike_pair (x : Λ) (q : ℍ) (X : Y) : pairing (spike x q) X = D q (X x) := by
  unfold pairing
  rw [sum_eq_single x]
  · rw [spike_at]
  · intro y _ hy
    simp [spike,hy]
  · simp
omit [∀ i, NeZero (N i)] in
theorem lap_at (hN : ∀ i, 2 ≤ N i) (U : Ω) (r : Fin 4) (x : Λ) (q : ℍ) :
    lap U r (spike x q) x = (6 : ℝ) • q := by
  have he (i : Fin 4) : part U r i (spike x q) x = q + q := by
    have hp : x + unitStep i ≠ x := by
      intro h
      exact unit_not_zero hN i (add_eq_left.mp h)
    have hm : x - unitStep i ≠ x := by
      intro h
      exact unit_not_zero hN i (sub_eq_self.mp h)
    simp [part,fw,bw,spike,hp,hm]
  rw [lap_val]
  have hc : (univ.erase r).card = 3 := by simp
  simp only [he,sum_const,hc]
  rw [← two_smul ℝ q,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  norm_num

theorem radial_change (hN : ∀ i, 2 ≤ N i) (U : Ω) (r : Fin 4) (x : Λ) (q : ℍ) :
    pairing (u U r + spike x q) (lap U r (u U r + spike x q)) - pairing (u U r) (current U r) =
      2 * D q (current U r x) + 6 * ‖q‖^2 := by
  have hadd (X Z W : Y) : pairing (X + Z) W = pairing X W + pairing Z W := by
    rw [pairing_symm,pairing_add_right,pairing_symm W X,pairing_symm W Z]
  unfold current
  rw [map_add,pairing_add_right,hadd,hadd,lap_symm U r (u U r) (spike x q),
    pairing_symm (lap U r (u U r))]
  rw [spike_pair,spike_pair,lap_at hN,real_inner_smul_right,real_inner_self_eq_norm_sq]
  ring

theorem move_action (hN : ∀ i, 2 ≤ N i) (U : Ω) (r : Fin 4) (x : Λ) (a : Fin 3)
    (s t : ℝ) :
    wilsonAction4D χ t (moved r x a s U) = wilsonAction4D χ t U -
      2*t * D (u (moved r x a s U) r x - u U r x) (current U r x - (6 : ℝ) • u U r x) := by
  let V := moved r x a s U
  let q := u V r x - u U r x
  have he := action_difference (off_move r x a s U) t
  rw [← TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D.quadratic_off
    (off_move r x a s U)] at he
  unfold quadratic at he
  rw [← lap_pairing,← lap_pairing,spin_move] at he
  have hi := radial_change hN U r x q
  have hx : ‖q‖^2 = -2 * D q (u U r x) := by
    unfold q
    rw [norm_sub_sq_real,inner_sub_left,real_inner_self_eq_norm_sq,length_u,length_u]
    ring
  rw [hx] at hi
  unfold current at hi ⊢
  rw [inner_sub_right,real_inner_smul_right]
  change wilsonAction4D χ t V = wilsonAction4D χ t U -
    2*t * (D q (lap U r (u U r) x) - 6 * D q (u U r x))
  linarith only [he,congrArg (t * ·) hi]
omit [∀ i, NeZero (N i)] in
theorem current_cont (r : Fin 4) (x : Λ) : Continuous (fun U : Ω ↦ current U r x) :=
  lap_cont r (X := fun U ↦ u U r) (u_cont r) x

def rotationTangent (r : Fin 4) (x : Λ) (a : Fin 3) (U : Ω) := u U r x * basis a

def actionRate (r : Fin 4) (x : Λ) (a : Fin 3) (t s : ℝ) (U : Ω) :=
  -(2*t) * D (rotationTangent r x a (moved r x a s U))
    (current U r x - (6 : ℝ) • u U r x)

def dotWeight (r : Fin 4) (x : Λ) (a : Fin 3) (t s : ℝ) (U : Ω) :=
  Real.exp (wilsonAction4D χ t (moved r x a s U)) * actionRate r x a t s U

theorem derivative_wilson (hN : ∀ i, 2 ≤ N i) (U : Ω) (r : Fin 4) (x : Λ) (a : Fin 3)
    (s t : ℝ) : HasDerivAt (fun z ↦ wilsonBoltzmann4D χ t (moved r x a z U))
      (dotWeight r x a t s U) s := by
  unfold wilsonBoltzmann4D dotWeight
  apply HasDerivAt.exp
  have h := HasDerivAt.inner ℝ ((move_deriv r x a s U).sub_const (u U r x))
    (hasDerivAt_const s (current U r x - (6 : ℝ) • u U r x))
  simp_rw [move_action hN U r x a]
  simpa only [actionRate,rotationTangent,inner_zero_right,zero_add,neg_mul] using
    (h.const_mul (2*t)).const_sub (wilsonAction4D χ t U)

omit [∀ i, NeZero (N i)] in
theorem rate_zero (U : Ω) (r : Fin 4) (x : Λ) (a : Fin 3) (t : ℝ) :
    actionRate r x a t 0 U = -(2*t) * D (rotationTangent r x a U) (current U r x) := by
  rw [actionRate,move_zero,inner_sub_right,real_inner_smul_right,
    real_inner_comm (u U r x) (rotationTangent r x a U)]
  rw [rotationTangent,tangent,mul_zero,sub_zero]

omit [∀ i, NeZero (N i)] in
theorem tangent_cont (r : Fin 4) (x : Λ) (a : Fin 3) :
    Continuous (rotationTangent r x a) :=
  (u_cont r x).mul continuous_const

theorem dotWeight_cont (r : Fin 4) (x : Λ) (a : Fin 3) (t : ℝ) :
    Continuous (Function.uncurry (dotWeight r x a t)) := by
  have hw := continuous_wilsonBoltzmann4D G (N := N) (continuous_charPlaq G su2FundRep) t
  have hr := move_cont r x a
  have hl : Continuous (fun p : ℝ × Ω ↦ current p.2 r x - (6 : ℝ) • u p.2 r x) :=
    ((current_cont r x).comp continuous_snd).sub
      (((u_cont r x).comp continuous_snd).const_smul (6 : ℝ))
  exact (hw.comp hr).mul (continuous_const.mul
    (((tangent_cont r x a).comp hr).inner hl))
def Fixed (r : Fin 4) (x : Λ) (F : Ω → ℍ) : Prop :=
  ∀ a s U, F (moved r x a s U) = F U

omit [∀ i, NeZero (N i)] in
theorem test_deriv {r : Fin 4} {x : Λ} {F : Ω → ℍ} (hF : Fixed r x F)
    (a : Fin 3) (s : ℝ) (U : Ω) :
    HasDerivAt (fun z ↦ D (rotationTangent r x a (moved r x a z U)) (F (moved r x a z U)))
      (-D (u (moved r x a s U) r x) (F U)) s := by
  have he := HasDerivAt.inner ℝ ((move_deriv r x a s U).mul_const (basis a))
    (hasDerivAt_const s (F U))
  unfold Fixed at hF
  simp only [rotationTangent,hF]
  simpa only [mul_assoc,basis_sq,mul_neg_one,inner_zero_right,zero_add,inner_neg_left] using he

def fragment (r : Fin 4) (x : Λ) (a : Fin 3) (t : ℝ) (F : Ω → ℍ) (U : Ω) :=
  D (u U r x) (F U) + 2*t * (D (rotationTangent r x a U) (current U r x) *
    D (rotationTangent r x a U) (F U))

omit [∀ i, NeZero (N i)] in
theorem fragment_cont (r : Fin 4) (x : Λ) (a : Fin 3) (t : ℝ) {F : Ω → ℍ}
    (hf : Continuous F) : Continuous (fragment r x a t F) := by
  have h := tangent_cont (N := N) r x a
  exact ((u_cont r x).inner hf).add (continuous_const.mul
    ((h.inner (current_cont r x)).mul (h.inner hf)))

theorem one_axis (hN : ∀ i, 2 ≤ N i) {r : Fin 4} {x : Λ} {F : Ω → ℍ}
    (hf : Continuous F) (hF : Fixed r x F) (a : Fin 3) (t : ℝ) :
    E t N (fragment r x a t F) = 0 := by
  let w := (wilsonBoltzmann4D χ t : Ω → ℝ)
  let f (U : Ω) := D (rotationTangent r x a U) (F U)
  let df (s : ℝ) (U : Ω) := -D (u (moved r x a s U) r x) (F U)
  have hw : Continuous w := continuous_wilsonBoltzmann4D G
    (continuous_charPlaq G su2FundRep) t
  have hfc : Continuous f := (tangent_cont r x a).inner hf
  have hdc : Continuous (Function.uncurry df) :=
    (((u_cont r x).comp (move_cont r x a)).inner (hf.comp continuous_snd)).neg
  have h := (linkHaar4D_oneParam_right_ibp G (x,r) (su2PauliRot a)
    (continuous_su2PauliRot a) (su2PauliRot_zero a)
    w f (fun _ ↦ 1) (dotWeight r x a t) df (fun _ _ ↦ 0)
    hw hfc continuous_const (dotWeight_cont r x a t) hdc continuous_const
    (fun s U ↦ derivative_wilson hN U r x a s t) (test_deriv hF a)
    (fun s _ ↦ hasDerivAt_const s 1)).1
  unfold ymExpect4D
  rw [← zero_div (wilsonPartition4D G χ t N)]
  congr 1
  rw [← neg_zero,← h,← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun U ↦ ?_)
  simp only [w,f,df,dotWeight,move_zero,rate_zero,fragment,wilsonBoltzmann4D]
  ring
def loadAt (U : Ω) (r : Fin 4) (x : Λ) := D (u U r x) (current U r x)

def drift (t : ℝ) (U : Ω) (r : Fin 4) (x : Λ) :=
  (loadAt U r x - 3/(2*t)) • u U r x

def noise (t : ℝ) (U : Ω) (r : Fin 4) : Y := current U r - drift t U r

omit [∀ i, NeZero (N i)] in
theorem load_cont (r : Fin 4) (x : Λ) : Continuous (fun U : Ω ↦ loadAt U r x) :=
  (u_cont r x).inner (current_cont r x)

omit [∀ i, NeZero (N i)] in
theorem drift_cont (t : ℝ) (r : Fin 4) (x : Λ) :
    Continuous (fun U : Ω ↦ drift t U r x) :=
  ((load_cont r x).sub continuous_const).smul (u_cont r x)

omit [∀ i, NeZero (N i)] in
theorem noise_cont (t : ℝ) (r : Fin 4) (x : Λ) :
    Continuous (fun U : Ω ↦ noise t U r x) :=
  (current_cont r x).sub (drift_cont t r x)

omit [∀ i, NeZero (N i)] in
theorem expand {t : ℝ} (ht : 0 < t) (r : Fin 4) (x : Λ) (F : Ω → ℍ) (U : Ω) :
    (2*t) * D (noise t U r x) (F U) = ∑ a, fragment r x a t F U := by
  simp only [fragment,rotationTangent,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← mul_sum]
  rw [resolution (length_u U r x)]
  simp only [noise,Pi.sub_apply,drift,loadAt,inner_sub_left,real_inner_smul_left]
  field_simp
  ring

theorem zero_against_fixed (hN : ∀ i, 2 ≤ N i) {r : Fin 4} {x : Λ} {F : Ω → ℍ}
    (hf : Continuous F) (hF : Fixed r x F) {t : ℝ} (ht : 0 < t) :
    E t N (fun U ↦ D (noise t U r x) (F U)) = 0 := by
  apply mul_left_cancel₀ (show 2*t ≠ 0 by positivity)
  rw [← ymExpect4D_const_mul,mul_zero]
  simp_rw [expand ht]
  rw [Peristrophe.ymExpect4D_sum (continuous_charPlaq G su2FundRep) t univ
    (fun a ↦ fragment r x a t F) (fun a _ ↦ fragment_cont r x a t hf)]
  simp only [one_axis hN hf hF,sum_const_zero]

omit [∀ i, NeZero (N i)] in
theorem noise_on_spin (t : ℝ) (U : Ω) (r : Fin 4) (x : Λ) :
    D (noise t U r x) (u U r x) = 3 / (2*t) := by
  simp only [noise,Pi.sub_apply,drift,loadAt,inner_sub_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,length_u,one_pow,mul_one]
  rw [real_inner_comm (current U r x)]
  ring

theorem noise_total (t : ℝ) (U : Ω) (r : Fin 4) :
    pairing (noise t U r) (u U r) = Fintype.card Λ * (3/(2*t)) := by
  simp only [pairing,noise_on_spin,sum_const,card_univ,nsmul_eq_mul]
omit [∀ i, NeZero (N i)] in
theorem current_fixed {r : Fin 4} {x y : Λ} (h : ¬Reach r 1 y x) :
    Fixed r x (fun U ↦ current U r y) := by
  intro a s U
  have hy : y ≠ x := fun he ↦ h (Or.inl he)
  have hf (i : Fin 4) (hi : i ≠ r) : y + unitStep i ≠ x :=
    fun he ↦ h (Or.inr ⟨i,hi,Or.inl he⟩)
  have hb (i : Fin 4) (hi : i ≠ r) : y - unitStep i ≠ x :=
    fun he ↦ h (Or.inr ⟨i,hi,Or.inr he⟩)
  dsimp only [current]
  rw [← lap_off (off_move r x a s U),lap_val,lap_val]
  refine sum_congr rfl fun i hi ↦ ?_
  have hn := (mem_erase.mp hi).1
  rw [part,part,fw,fw,bw,bw,unchanged r hy,unchanged r (hf i hn),unchanged r (hb i hn)]

omit [∀ i, NeZero (N i)] in
theorem noise_fixed {r : Fin 4} {x y : Λ} (h : ¬Reach r 1 y x) (t : ℝ) :
    Fixed r x (fun U ↦ noise t U r y) := by
  intro a s U
  have hy : y ≠ x := fun he ↦ h (Or.inl he)
  have he : current (moved r x a s U) r y = current U r y := current_fixed h a s U
  simp only [noise,Pi.sub_apply,drift,loadAt,he,unchanged r hy]

open scoped Classical in
def remote (r : Fin 4) (x : Λ) (X : Y) : Y :=
  fun y ↦ if Reach r 1 y x then 0 else X y

def near (r : Fin 4) (x : Λ) (X : Y) : Y := X - remote r x X

omit [∀ i, NeZero (N i)] in
theorem near_zero {r : Fin 4} {x y : Λ} (h : ¬Reach r 1 y x) (X : Y) :
    near r x X y = 0 := by
  simp only [near,Pi.sub_apply,remote,ite_eq_right h,sub_self]

omit [∀ i, NeZero (N i)] in
theorem near_at {r : Fin 4} {x y : Λ} (h : Reach r 1 y x) (X : Y) :
    near r x X y = X y := by
  simp only [near,Pi.sub_apply,remote,ite_eq_left h,sub_zero]

omit [∀ i, NeZero (N i)] in
theorem remote_cont (t : ℝ) (r : Fin 4) (x y : Λ) :
    Continuous (fun U : Ω ↦ remote r x (noise t U r) y) := by
  by_cases h : Reach r 1 y x
  · simp only [remote,ite_eq_left h]
    exact continuous_const
  · simp only [remote,ite_eq_right h]
    exact noise_cont t r y

omit [∀ i, NeZero (N i)] in
theorem remote_fixed (r : Fin 4) (x : Λ) (a : Fin 3) (s t : ℝ) (U : Ω) :
    remote r x (noise t (moved r x a s U) r) = remote r x (noise t U r) := by
  funext y
  by_cases h : Reach r 1 y x
  · simp only [remote,ite_eq_left h]
  · simp only [remote,ite_eq_right h]
    exact noise_fixed h t a s U
def contacts (r : Fin 4) (K : Module.End ℝ Y) (X : Y) :=
  ∑ x, D (X x) (K (near r x X) x)

theorem centered_kernel (hN : ∀ i, 2 ≤ N i) (r : Fin 4) {t : ℝ} (ht : 0 < t)
    (K : Ω → Module.End ℝ Y)
    (ho : ∀ U V, Off r U V → K U = K V)
    (hc : ∀ X : Ω → Y, (∀ x, Continuous (fun U ↦ X U x)) →
      ∀ x, Continuous (fun U ↦ K U (X U) x)) :
    E t N (fun U ↦ pairing (noise t U r) (K U (noise t U r))) =
      E t N (fun U ↦ contacts r (K U) (noise t U r)) := by
  let A (x : Λ) (U : Ω) := D (noise t U r x) (K U (noise t U r) x)
  let F (x : Λ) (U : Ω) := K U (remote r x (noise t U r)) x
  let R (x : Λ) (U : Ω) := D (noise t U r x) (F x U)
  have hF (x : Λ) : Continuous (F x) := hc _ (remote_cont t r x) x
  have ho' (x : Λ) : Fixed r x (F x) := by
    intro a s U
    unfold F
    rw [← ho _ _ (off_move r x a s U),remote_fixed]
  have hA (x : Λ) : Continuous (A x) :=
    (noise_cont t r x).inner (hc _ (noise_cont t r) x)
  have hR (x : Λ) : Continuous (R x) := (noise_cont t r x).inner (hF x)
  have h₀ (x : Λ) : E t N (R x) = 0 := zero_against_fixed hN (hF x) (ho' x) ht
  have he (U : Ω) : contacts r (K U) (noise t U r) =
      (∑ x, A x U) - ∑ x, R x U := by
    simp only [contacts,near,map_sub,Pi.sub_apply,inner_sub_right,sum_sub_distrib,A,R,F]
  have h₁ : Continuous (fun U ↦ ∑ x, A x U) :=
    continuous_finsetSum _ fun x _ ↦ hA x
  have h₂ : Continuous (fun U ↦ ∑ x, R x U) :=
    continuous_finsetSum _ fun x _ ↦ hR x
  have hu := continuous_charPlaq G su2FundRep
  simp_rw [he]
  rw [ymExpect4D_sub G hu t N h₁ h₂,
    Peristrophe.ymExpect4D_sum hu t univ R (fun x _ ↦ hR x)]
  simp only [h₀,sum_const_zero,sub_zero]
  rfl

theorem centered_green (hN : ∀ i, 2 ≤ N i) (r : Fin 4) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    E t N (fun U ↦ pairing (noise t U r) (green U r n (noise t U r))) =
      E t N (fun U ↦ contacts r (green U r n) (noise t U r)) :=
  centered_kernel hN r ht _ (fun _ _ h ↦ green_off h n) (fun _ hc ↦ green_cont r hc n)
theorem paired (U : Ω) (r : Fin 4) (n : ℕ) (X J R : Y)
    (h : green U r n J = X - flow U r n X) :
    pairing J X = 2 * pairing R X +
      (pairing (J - R) (green U r n (J - R)) - pairing R (green U r n R)) +
      pairing (J - (2 : ℝ) • R) (flow U r n X) := by
  have hs (Z W T : Y) : pairing (Z - W) T = pairing Z T - pairing W T := by
    rw [pairing_symm,pairing_sub_right,pairing_symm T Z,pairing_symm T W]
  have he : pairing J (green U r n R) = pairing R (green U r n J) := by
    rw [green_symm,pairing_symm]
  rw [map_sub,hs,hs,pairing_sub_right,pairing_sub_right,he,h,
    pairing_sub_right,pairing_sub_right,pairing_symm ((2 : ℝ) • R),pairing_smul,
    pairing_symm _ R]
  ring

def retained (r : Fin 4) (t : ℝ) (n : ℕ) (U : Ω) :=
  pairing (drift t U r) (green U r n (drift t U r))

def tail (r : Fin 4) (t : ℝ) (n : ℕ) (U : Ω) :=
  pairing (current U r - (2 : ℝ) • noise t U r) (flow U r n (u U r))

theorem split_pointwise (U : Ω) (r : Fin 4) (n : ℕ) (t : ℝ) :
    quadratic r U U = (Fintype.card Λ : ℝ) * (3/t) +
      (retained r t n U - pairing (noise t U r) (green U r n (noise t U r))) +
      tail r t n U := by
  have h := paired U r n (u U r) (current U r) (noise t U r) (green_lap U r n (u U r))
  rw [show current U r - noise t U r = drift t U r by rw [noise,sub_sub_cancel],
    noise_total,pairing_symm (current U r)] at h
  rw [quadratic,← lap_pairing]
  unfold retained tail
  unfold current at h ⊢
  convert h using 3
  ring
theorem pairing_cont {X Z : Ω → Y} (hx : ∀ x, Continuous (fun U ↦ X U x))
    (hz : ∀ x, Continuous (fun U ↦ Z U x)) :
    Continuous (fun U ↦ pairing (X U) (Z U)) :=
  continuous_finsetSum _ fun x _ ↦ (hx x).inner (hz x)

theorem retained_cont (r : Fin 4) (t : ℝ) (n : ℕ) :
    Continuous (retained (N := N) r t n) :=
  pairing_cont (X := fun U ↦ drift t U r) (Z := fun U ↦ green U r n (drift t U r))
    (drift_cont t r) (green_cont r (X := fun U ↦ drift t U r) (drift_cont t r) n)

theorem tail_cont (r : Fin 4) (t : ℝ) (n : ℕ) :
    Continuous (tail (N := N) r t n) := by
  refine pairing_cont (X := fun U ↦ current U r - (2 : ℝ) • noise t U r)
    (Z := fun U ↦ flow U r n (u U r)) ?_ (flow_cont r (X := fun U ↦ u U r) (u_cont r) n)
  exact fun x ↦ (current_cont r x).sub ((noise_cont t r x).const_smul (2 : ℝ))

theorem split_energy (hN : ∀ i, 2 ≤ N i) (r : Fin 4) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    E t N (fun U ↦ quadratic r U U) = (Fintype.card Λ : ℝ) * (3/t) +
      (E t N (retained r t n) -
        E t N (fun U ↦ contacts r (green U r n) (noise t U r))) + E t N (tail r t n) := by
  have hc := continuous_charPlaq G su2FundRep
  have hb : Continuous (fun _ : Ω ↦ (Fintype.card Λ : ℝ) * (3/t)) := continuous_const
  have ha := retained_cont (N := N) r t n
  have hd : Continuous (fun U : Ω ↦ pairing (noise t U r) (green U r n (noise t U r))) :=
    pairing_cont (X := fun U ↦ noise t U r) (Z := fun U ↦ green U r n (noise t U r))
      (noise_cont t r) (green_cont r (X := fun U ↦ noise t U r) (noise_cont t r) n)
  let f (U : Ω) := retained r t n U - pairing (noise t U r) (green U r n (noise t U r))
  have hf : Continuous f := ha.sub hd
  let g (U : Ω) := (Fintype.card Λ : ℝ) * (3/t) + f U
  have hg : Continuous g := hb.add hf
  simp_rw [split_pointwise _ _ n t]
  change E t N (fun U ↦ g U + tail r t n U) = _
  rw [ymExpect4D_add G hc t N hg (tail_cont r t n)]
  unfold g
  rw [ymExpect4D_add G hc t N hb hf,ymExpect4D_const G hc]
  unfold f
  rw [ymExpect4D_sub G hc t N ha hd,centered_green hN r n ht]

end
end Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D
