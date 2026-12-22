/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SquareArraysOfSeparatedWilsonHolonomiesForEveryNonzeroOffset4D
import Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
import Aperanton.TheProbabilityOfSmallStaplesAndTheirSignedWilsonCost4D
import Aperanton.SU2HotWitness
import Mathlib.Analysis.Quaternion

/-!
# The covariant Dirichlet form of a Wilson field at a fixed displacement

Use unit quaternions for SU(2). At every site compare two
holonomies by the defect of an arbitrary quaternion intertwining
them. This defect dominates the distance of their conjugacy
classes times the norm of the quaternion. It is bounded above
by the four edge differences, using both routes around the face.

The resulting estimate holds for every link configuration. It
bounds the sum of squared norms weighted by the local strength
of the angular test by a constant times (t+1) times the covariant
Dirichlet form. On the event of simultaneous separation, moving
between sites in a square removes the weights with an extra cost
proportional to its squared side. This holds simultaneously for
every field at every nonzero displacement.
-/

namespace Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
  (sum_add_right_eq incSq sum_shift_sq_le)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D (speed)
open Aperanton.TheProbabilityOfSmallStaplesAndTheirSignedWilsonCost4D
  (price margin margin_pos)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band band_floor)
open Aperanton.SU2HotWitness (su2_mul_entry00 su2_mul_entry10)
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.ClayCompleteJaffeWittenTarget4D (shiftSite4D_eq_add_single)
open Aperanton.UniformAngularSeparationOfWilsonPlaquettesWithFreeLinks4D
open Aperanton.SquareArraysOfSeparatedWilsonHolonomiesForEveryNonzeroOffset4D

set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep

def quat (g : G) : ℍ :=
  ⟨(g.1.1 0 0).re,(g.1.1 0 0).im,(g.1.1 1 0).re,-(g.1.1 1 0).im⟩

theorem char_quat (g : G) : χ g = 2 * (quat g).re := su2_trace_re_eq_two_halfTrace g

theorem entry (g : G) : g.1.1 1 1 = star (g.1.1 0 0) := by
  conv_lhs => rw [su2_eq_su2OfPair g]
  rfl

theorem quat_mul (g h : G) : quat (g * h) = quat g * quat h := by
  unfold quat
  rw [su2_mul_entry00,su2_mul_entry10,entry]
  apply Quaternion.ext <;> simp <;> ring

theorem quat_unit (g : G) : ‖quat g‖ = 1 := by
  have hn := su2_col0_normSq_sum g
  simp only [Complex.normSq_apply] at hn
  have h : ‖quat g‖ ^ 2 = 1 := by
    rw [sq,← Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def']
    dsimp [quat]
    linarith only [hn]
  nlinarith only [h,norm_nonneg (quat g)]

theorem quat_ne (g : G) : quat g ≠ 0 := norm_ne_zero_iff.mp (by rw [quat_unit]; norm_num)

theorem quat_one : quat 1 = 1 := by
  apply mul_left_cancel₀ (quat_ne 1)
  rw [← quat_mul,one_mul,mul_one]

theorem quat_inv (g : G) : quat g⁻¹ = (quat g)⁻¹ := by
  apply mul_left_cancel₀ (quat_ne g)
  rw [← quat_mul,mul_inv_cancel,quat_one,mul_inv_cancel₀ (quat_ne g)]

theorem re_comm (x y : ℍ) : (x * y).re = (y * x).re := by
  rw [Quaternion.re_mul,Quaternion.re_mul]
  ring

theorem norm_split (x : ℍ) : ‖x‖ ^ 2 = x.re ^ 2 + ‖x.im‖ ^ 2 := by
  rw [sq ‖x‖,sq ‖x.im‖,← Quaternion.normSq_eq_norm_mul_self,
    ← Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def',Quaternion.normSq_def']
  simp only [Quaternion.re_im,Quaternion.imI_im,Quaternion.imJ_im,Quaternion.imK_im]
  ring

theorem projected (x : ℍ) : |x.re| ≤ ‖x‖ ∧ ‖x.im‖ ≤ ‖x‖ := by
  constructor <;> nlinarith only [norm_split x,sq_abs x.re,sq_nonneg x.re,sq_nonneg ‖x.im‖,
    norm_nonneg x]
theorem width_iff (g : G) {x : ℍ} (hx : ‖x‖ = 1) (he : x.re = (quat g).re) :
    width g = 2 * ‖x.im‖ := by
  have hw := width_sq g
  rw [char_quat,← he] at hw
  have h := norm_split x
  rw [hx] at h
  have heq : (width g) ^ 2 = (2 * ‖x.im‖) ^ 2 := by linarith only [h,hw]
  exact (sq_eq_sq₀ (width_nn g) (by positivity)).mp heq

theorem class_distance (g h : G) {x : ℍ} (hx : ‖x‖ = 1) (he : x.re = (quat h).re) :
    apart g h ≤ 4 * ‖quat g - x‖ := by
  have h₁ := (projected (quat g - x)).1
  have h₂ := (projected (quat g - x)).2
  rw [Quaternion.re_sub] at h₁
  rw [Quaternion.im_sub] at h₂
  have h₃ := (abs_norm_sub_norm_le (quat g).im x.im).trans h₂
  rw [apart,char_quat,char_quat,← he,width_iff g (quat_unit g) rfl,width_iff h hx he,
    ← mul_sub,← mul_sub,abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [h₁,h₃]

theorem intertwining (g h : G) (X : ℍ) :
    apart g h * ‖X‖ ≤ 4 * ‖quat g * X - X * quat h‖ := by
  by_cases hX : X = 0
  · simp [hX]
  let x := X * quat h * X⁻¹
  have hx : ‖x‖ = 1 := by
    rw [show x = X * quat h * X⁻¹ from rfl,norm_mul,norm_mul,quat_unit,norm_inv,mul_one]
    exact mul_inv_cancel₀ (norm_ne_zero_iff.mpr hX)
  have he : x.re = (quat h).re := by
    unfold x
    rw [re_comm,← mul_assoc,inv_mul_cancel₀ hX,one_mul]
  have h₀ := mul_le_mul_of_nonneg_right (class_distance g h hx he) (norm_nonneg X)
  rw [mul_assoc,← norm_mul,sub_mul] at h₀
  have hre : x * X = X * quat h := by
    unfold x
    rw [mul_assoc,inv_mul_cancel₀ hX,mul_one]
  rwa [hre] at h₀

variable {N : Fin 4 → ℕ}
local notation "Λ" => Site4D N
local notation "Ω" => (Link4D N → G)
abbrev Field (N : Fin 4 → ℕ) := Site4D N → ℍ

def u (U : Ω) (i : Fin 4) (x : Λ) := quat (U (x,i))

def grad (U : Ω) (d : Λ) (i : Fin 4) (X : Field N) (x : Λ) :=
  u U i x * X (x + unitStep i) - X x * u U i (x + d)

def path (U : Ω) (a b : Fin 4) (x : Λ) := U (x,a) * U (x + unitStep a,b)

theorem length_u (U : Ω) (i : Fin 4) (x : Λ) : ‖u U i x‖ = 1 := quat_unit _

theorem length_grad (U : Ω) (d : Λ) (i : Fin 4) (X : Field N) (x : Λ) :
    |‖X (x + unitStep i)‖ - ‖X x‖| ≤ ‖grad U d i X x‖ := by
  have h := abs_norm_sub_norm_le (u U i x * X (x + unitStep i)) (X x * u U i (x+d))
  rw [norm_mul,norm_mul,length_u,length_u,one_mul,mul_one] at h
  exact h
theorem path_norm (U : Ω) (d : Λ) (a b : Fin 4) (X : Field N) (x : Λ) :
    ‖quat (path U a b x) * X (x + unitStep a + unitStep b) -
      X x * quat (path U a b (x+d))‖ ≤
    ‖grad U d b X (x + unitStep a)‖ + ‖grad U d a X x‖ := by
  have he : quat (path U a b x) * X (x + unitStep a + unitStep b) -
      X x * quat (path U a b (x+d)) =
      u U a x * grad U d b X (x + unitStep a) +
      grad U d a X x * u U b (x + unitStep a + d) := by
    simp only [path,quat_mul,grad,u,show x + d + unitStep a = x + unitStep a + d by abel]
    noncomm_ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,length_u,length_u,one_mul,mul_one]

theorem hol_identity (L R P Q : G) (X Y : ℍ) :
    quat (L * R⁻¹) * X - X * quat (P * Q⁻¹) =
      (quat L * Y - X * quat P -
        quat (L * R⁻¹) * (quat R * Y - X * quat Q)) * quat Q⁻¹ := by
  have hl : quat (L * R⁻¹) * quat R = quat L := by rw [← quat_mul,inv_mul_cancel_right]
  have hq : quat Q * quat Q⁻¹ = 1 := by rw [← quat_mul,mul_inv_cancel,quat_one]
  have hx : quat (L * R⁻¹) * (X * quat Q) * quat Q⁻¹ = quat (L * R⁻¹) * X := by
    rw [mul_assoc,mul_assoc,hq,mul_one]
  rw [mul_sub (quat (L * R⁻¹)),← mul_assoc _ (quat R),hl,
    quat_mul P,sub_mul,sub_mul,sub_mul,hx]
  noncomm_ring

theorem hol_norm (L R P Q : G) (X Y : ℍ) :
    ‖quat (L * R⁻¹) * X - X * quat (P * Q⁻¹)‖ ≤
      ‖quat L * Y - X * quat P‖ + ‖quat R * Y - X * quat Q‖ := by
  rw [hol_identity L R P Q X Y,norm_mul,quat_unit,mul_one]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,quat_unit,one_mul]

theorem hol_path (U : Ω) (A : Axes) (x : Λ) :
    plaquetteHolonomy4D U (face A x) = path U A.a A.b x * (path U A.b A.a x)⁻¹ := by
  simp only [plaquetteHolonomy4D,face,path,shiftSite4D_eq_add_single,unitStep,
    mul_inv_rev,mul_assoc]
theorem loop_norm (U : Ω) (A : Axes) (d : Λ) (X : Field N) (x : Λ) :
    apart (plaquetteHolonomy4D U (face A x)) (plaquetteHolonomy4D U (face A (x+d))) *
      ‖X x‖ ≤ 4 * (‖grad U d A.b X (x + unitStep A.a)‖ + ‖grad U d A.a X x‖ +
        (‖grad U d A.a X (x + unitStep A.b)‖ + ‖grad U d A.b X x‖)) := by
  refine (intertwining _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [hol_path,hol_path]
  refine (hol_norm _ _ _ _ _ (X (x + unitStep A.a + unitStep A.b))).trans
    (add_le_add (path_norm U d A.a A.b X x) ?_)
  rw [show x + unitStep A.a + unitStep A.b = x + unitStep A.b + unitStep A.a by abel]
  exact path_norm U d A.b A.a X x

def localEnergy (U : Ω) (A : Axes) (d : Λ) (X : Field N) (x : Λ) :=
  ‖grad U d A.b X (x + unitStep A.a)‖ ^ 2 + ‖grad U d A.a X x‖ ^ 2 +
    (‖grad U d A.a X (x + unitStep A.b)‖ ^ 2 + ‖grad U d A.b X x‖ ^ 2)

theorem four_squares (a b c d : ℝ) :
    (4 * (a+b+(c+d))) ^ 2 ≤ 64 * (a^2+b^2+(c^2+d^2)) := by
  linarith only [sq_nonneg (a-b),sq_nonneg (c-d),sq_nonneg (a+b-(c+d))]

theorem pointwise_cost (U : Ω) (A : Axes) (d : Λ) (X : Field N) (x : Λ)
    {t : ℝ} (ht : 0 ≤ t) :
    localStrength A d U t x * ‖X x‖ ^ 2 ≤
      12582912 * (t+1) * localEnergy U A d X x := by
  have hs := (pow_le_pow_left₀ (mul_nonneg (apart_nn _ _) (norm_nonneg _))
    (loop_norm U A d X x) 2).trans (four_squares _ _ _ _)
  rw [mul_pow] at hs
  unfold localStrength
  refine (mul_le_mul_of_nonneg_right (strength_cost _ _ _) (sq_nonneg _)).trans ?_
  unfold localEnergy
  linarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 196608 * (t+1))]
variable [∀ i, NeZero (N i)]

def mass (X : Field N) : ℝ := ∑ x, ‖X x‖ ^ 2

def along (U : Ω) (d : Λ) (i : Fin 4) (X : Field N) := mass (grad U d i X)

def energy (U : Ω) (d : Λ) (X : Field N) : ℝ := ∑ i, along U d i X

theorem mass_nn (X : Field N) : 0 ≤ mass X := sum_nonneg fun _ _ ↦ sq_nonneg _

theorem energy_nn (U : Ω) (d : Λ) (X : Field N) : 0 ≤ energy U d X :=
  sum_nonneg fun _ _ ↦ mass_nn _

def transverse (U : Ω) (d : Λ) (r : Fin 4) (X : Field N) :=
  ∑ i ∈ univ.erase r, along U d i X

theorem transverse_nn (U : Ω) (d : Λ) (r : Fin 4) (X : Field N) :
    0 ≤ transverse U d r X := sum_nonneg fun _ _ ↦ mass_nn _

theorem transverse_le (U : Ω) (d : Λ) (r : Fin 4) (X : Field N) :
    transverse U d r X ≤ energy U d X :=
  sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ ↦ mass_nn _)

theorem along_le (U : Ω) (d : Λ) {r i : Fin 4} (h : r ≠ i) (X : Field N) :
    along U d i X ≤ transverse U d r X :=
  single_le_sum (f := fun j ↦ along U d j X) (fun _ _ ↦ mass_nn _)
    (mem_erase.mpr ⟨h.symm,mem_univ _⟩)

theorem local_sum (U : Ω) (A : Axes) (d : Λ) (X : Field N) :
    (∑ x, localEnergy U A d X x) ≤ 4 * transverse U d A.r X := by
  simp only [localEnergy,sum_add_distrib]
  rw [sum_add_right_eq (fun y ↦ ‖grad U d A.b X y‖ ^ 2) (unitStep A.a),
    sum_add_right_eq (fun y ↦ ‖grad U d A.a X y‖ ^ 2) (unitStep A.b)]
  change along U d A.b X + along U d A.a X + (along U d A.a X + along U d A.b X) ≤ _
  linarith only [along_le U d A.ra X,along_le U d A.rb X]

theorem weighted (U : Ω) (A : Axes) (d : Λ) (X : Field N) {t : ℝ} (ht : 0 ≤ t) :
    (∑ x, localStrength A d U t x * ‖X x‖ ^ 2) ≤ 50331648 * (t+1) * transverse U d A.r X := by
  refine (sum_le_sum (s := univ) fun x _ ↦ pointwise_cost U A d X x ht).trans ?_
  rw [← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (local_sum U A d X) (by
    positivity : 0 ≤ 12582912 * (t+1))]

theorem inc_le (U : Ω) (d : Λ) {r a : Fin 4} (ha : r ≠ a) (X : Field N) {k l : ℕ} (hl : l ≤ k) :
    incSq (fun x ↦ ‖X x‖) (l • unitStep a) ≤ (k : ℝ) ^ 2 * transverse U d r X := by
  have h : incSq (fun x ↦ ‖X x‖) (unitStep a) ≤ along U d a X := by
    apply sum_le_sum
    intro x _
    have he := pow_le_pow_left₀ (abs_nonneg _) (length_grad U d a X x) 2
    rwa [sq_abs] at he
  refine (sum_shift_sq_le _ _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left (h.trans (along_le U d ha X)) (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr hl) 2) (transverse_nn _ _ _ _))
theorem two_moves (U : Ω) (A : Axes) (d : Λ) (X : Field N)
    {k : ℕ} {i : Cell} (hi : i ∈ grid k) :
    (∑ x, (‖X (atCell A x i)‖ - ‖X x‖)^2) ≤ 4 * (k : ℝ)^2 * transverse U d A.r X := by
  let a : Λ := i.1 • unitStep A.a
  let c : Λ := i.2 • unitStep A.c
  let g (x : Λ) := ‖X x‖
  have h (x : Λ) : (‖X (atCell A x i)‖ - ‖X x‖)^2 ≤
      2 * (g (x+a+c) - g (x+a))^2 + 2 * (g (x+a) - g x)^2 := by
    change (g (x+a+c) - g x)^2 ≤ _
    linarith only [sq_nonneg (g (x+a+c) - 2 * g (x+a) + g x)]
  refine (sum_le_sum (s := univ) fun x _ ↦ h x).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,
    sum_add_right_eq (fun x ↦ (g (x+c) - g x)^2) a]
  obtain ⟨ha,hc⟩ := mem_product.mp hi
  change 2 * incSq g c + 2 * incSq g a ≤ _
  have hac : incSq g a ≤ (k : ℝ)^2 * transverse U d A.r X :=
    inc_le U d A.ra X (mem_range.mp ha).le
  have hcc : incSq g c ≤ (k : ℝ)^2 * transverse U d A.r X :=
    inc_le U d A.rc X (mem_range.mp hc).le
  linarith only [hac,hcc]

theorem move_weight {a b w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ 1) :
    w * a^2 ≤ 2 * (b-a)^2 + 2 * (w * b^2) := by
  linarith only [mul_nonneg h₀ (sq_nonneg (a-2*b)),
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg (b-a))]

theorem one_cell (U : Ω) (A : Axes) (d : Λ) (X : Field N) {t : ℝ} (ht : 0 ≤ t)
    {k : ℕ} {i : Cell} (hi : i ∈ grid k) :
    (∑ x, localStrength A d U t (atCell A x i) * ‖X x‖ ^ 2) ≤
      (8 * (k : ℝ)^2 + 100663296 * (t+1)) * transverse U d A.r X := by
  have he (x : Λ) : localStrength A d U t (atCell A x i) * ‖X x‖ ^ 2 ≤
      2 * (‖X (atCell A x i)‖ - ‖X x‖)^2 +
        2 * (localStrength A d U t (atCell A x i) * ‖X (atCell A x i)‖^2) :=
    move_weight (strength_nn ht _ _) (strength_le _ _ _)
  refine (sum_le_sum (s := univ) fun x _ ↦ he x).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have hs : (∑ x, localStrength A d U t (atCell A x i) * ‖X (atCell A x i)‖^2) =
      ∑ x, localStrength A d U t x * ‖X x‖^2 := by
    simp only [atCell,add_assoc]
    exact sum_add_right_eq (fun y ↦ localStrength A d U t y * ‖X y‖^2) _
  rw [hs]
  linarith only [two_moves U A d X hi,weighted U A d X ht]
def cost (k : ℕ) (t : ℝ) := 156 * (8 * (k : ℝ)^2 + 100663296 * (t+1))

theorem cost_pos (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 < cost k t := by
  unfold cost
  positivity

theorem coercive_transverse {U : Ω} {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : 0 < k)
    (h : U ∉ Bad N k t) {d : Λ} (hd : d ≠ 0) (X : Field N) :
    mass X ≤ cost k t * transverse U d (axes ⟨d,hd⟩).r X := by
  let A := axes (N := N) ⟨d,hd⟩
  let W (i : Cell) (x : Λ) := localStrength A d U t (atCell A x i) * ‖X x‖ ^ 2
  have hx (x : Λ) : (k : ℝ)^2 * ‖X x‖^2 ≤ 156 * ∑ i ∈ grid k, W i x := by
    have hw := mul_le_mul_of_nonneg_right (all_squares h ⟨d,hd⟩ x).le (sq_nonneg ‖X x‖)
    rw [mul_assoc, sum_mul] at hw
    exact hw
  have h₁ := sum_le_sum (s := univ) (fun x _ ↦ hx x)
  rw [← mul_sum,← mul_sum,sum_comm (s := univ) (t := grid k)] at h₁
  have h₂ := sum_le_sum (s := grid k) fun i hi ↦ one_cell U A d X ht hi
  rw [sum_const,grid_card,nsmul_eq_mul,Nat.cast_pow] at h₂
  apply le_of_mul_le_mul_left _ (show 0 < (k : ℝ)^2 by positivity)
  refine h₁.trans ((mul_le_mul_of_nonneg_left h₂ (by norm_num)).trans ?_)
  unfold cost
  exact le_of_eq (by ring)

theorem coercive {U : Ω} {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : 0 < k)
    (h : U ∉ Bad N k t) {d : Λ} (hd : d ≠ 0) (X : Field N) :
    mass X ≤ cost k t * energy U d X :=
  (coercive_transverse ht hk h hd X).trans
    (mul_le_mul_of_nonneg_left (transverse_le _ _ _ _) (cost_pos _ ht).le)


theorem lower_speed {j : ℕ} {t : ℝ} (ht : t ∈ band j) : (j : ℝ) ≤ 8 * t := by
  have h : 1 ≤ 8 * speed := by
    have hm := margin_pos
    unfold margin price at hm
    linarith only [hm, Real.log_two_gt_d9]
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg j),band_floor ht]

theorem cost_band {j : ℕ} {t : ℝ} (ht : t ∈ band j) :
    cost (side j) t ≤ 16000000000 * (t+1) := by
  unfold cost
  linarith only [side_upper j,lower_speed ht,Nat.cast_nonneg (α := ℝ) j]

theorem simultaneous {U : Ω} {j : ℕ} {t : ℝ} (ht : t ∈ band j)
    (h : U ∉ Bad N (side j) t) {d : Λ} (hd : d ≠ 0) (X : Field N) :
    mass X ≤ 16000000000 * (t+1) * energy U d X :=
  (coercive (by linarith only [lower_speed ht,Nat.cast_nonneg (α := ℝ) j])
    (side_pos j) h hd X).trans
      (mul_le_mul_of_nonneg_right (cost_band ht) (energy_nn _ _ _))

omit [∀ i, NeZero (N i)] in
theorem unit_not_zero (hN : ∀ i, 2 ≤ N i) (r : Fin 4) :
    unitStep (N := N) r ≠ 0 := by
  have h := Aperanton.Psychrotes.shiftSite4D_ne_self (0 : Λ) r (hN r)
  simpa only [shiftSite4D_eq_add_single,zero_add,unitStep] using h

omit [∀ i, NeZero (N i)] in
theorem unit_axis {r : Fin 4} (h : unitStep (N := N) r ≠ 0) :
    (axes (N := N) ⟨unitStep r,h⟩).r = r := by
  have he := detects (N := N) ⟨unitStep r,h⟩
  by_contra hn
  apply he
  change unitStep (N := N) r (axes (N := N) ⟨unitStep r,h⟩).r = 0
  rw [TheWilsonActionAroundALinkWithSmallStapleRadius4D.unit_val,ite_eq_right hn]

def Off (r : Fin 4) (U V : Ω) : Prop := ∀ (x : Λ) (i : Fin 4), i ≠ r → U (x,i) = V (x,i)

theorem off_transverse {r : Fin 4} {U V : Ω} (h : Off r U V) (d : Λ) (X : Field N) :
    transverse U d r X = transverse V d r X := by
  refine sum_congr rfl fun i hi ↦ ?_
  have h' : ∀ y, U (y,i) = V (y,i) := fun y ↦ h y i (mem_erase.mp hi).1
  simp only [along,mass,grad,u,h']

theorem all_replacements (hN : ∀ i, 2 ≤ N i) {U : Ω} {j : ℕ} {t : ℝ} (ht : t ∈ band j)
    (h : U ∉ Bad N (side j) t) {r : Fin 4} {V : Ω} (hv : Off r U V) (X : Field N) :
    mass X ≤ 16000000000 * (t+1) * transverse V (unitStep r) r X := by
  have hn : 0 ≤ t := by linarith only [lower_speed ht,Nat.cast_nonneg (α := ℝ) j]
  have hq := coercive_transverse hn (side_pos j) h (unit_not_zero hN r) X
  rw [unit_axis,off_transverse hv] at hq
  exact hq.trans (mul_le_mul_of_nonneg_right (cost_band ht) (transverse_nn _ _ _ _))

end
end Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
