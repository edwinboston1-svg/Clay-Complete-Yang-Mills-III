/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
import Aperanton.ClaySpecCellReflection4D

/-!
# The law of all links in one direction given the other three directions

In quaternion coordinates each plaquette deficit is the square
of a covariant difference of the links in either direction. If
one replaces all links in one direction, the full change in
the Wilson action is the change of a single quadratic form
on the product of unit spheres. Its coefficients see only the
other three directions.

Disintegrate the original integral exactly by Haar invariance.
The conditional density retains its full normalization. A
simultaneous lower bound on the quadratic forms applies to every
choice of the integrated links on the same exterior.
-/

namespace Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D

open Finset MeasureTheory
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ClaySpecCellReflection4D (sum_planes)
open Aperanton.MonopoleFreeOpenCylinder4D (integral_pos_of_continuous_pos)
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep loss loss_eq fixed)
open Aperanton.AnOctahedralEnergyBoundForTheSixWilsonStaples4D (deficit distU)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.SquareArraysOfSeparatedWilsonHolonomiesForEveryNonzeroOffset4D
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D

set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
variable {N : Fin 4 → ℕ}
local notation "Λ" => Site4D N
local notation "Ω" => (Link4D N → G)

theorem metric_eq (g h : G) : ‖quat g - quat h‖ ^ 2 = distU g h ^ 2 := by
  unfold distU
  rw [sq,← Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def',
    EuclideanSpace.norm_sq_eq,Fin.sum_univ_four]
  simp [quat,FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D.spin,
    Real.norm_eq_abs]
  ring

def square (U : Ω) (a b : Fin 4) (x : Λ) :=
  ‖grad U (unitStep b) a (u U b) x‖ ^ 2

theorem as_difference (U : Ω) (a b : Fin 4) (x : Λ) :
    grad U (unitStep b) a (u U b) x = quat (path U a b x) - quat (path U b a x) := by
  rw [path,path,quat_mul,quat_mul]
  rfl

theorem flip (U : Ω) (a b : Fin 4) (x : Λ) : square U a b x = square U b a x := by
  rw [square,square,as_difference,as_difference,norm_sub_rev]

theorem diagonal (U : Ω) (a : Fin 4) (x : Λ) : square U a a x = 0 := by
  rw [square,as_difference,sub_self,norm_zero]
  norm_num

theorem as_loss (U : Ω) {a b : Fin 4} (hab : a < b) (x : Λ) :
    loss U (x,⟨(a,b),hab⟩) = square U a b x := by
  rw [loss_eq U x hab,square,as_difference,metric_eq]
  rfl

theorem off_square {r a b : Fin 4} {U V : Ω} (h : Off r U V)
    (ha : a ≠ r) (hb : b ≠ r) (x : Λ) : square U a b x = square V a b x := by
  simp only [square,as_difference,path,h _ _ ha,h _ _ hb]
abbrev Plane := {p : Fin 4 × Fin 4 // p.1 < p.2}

theorem difference {x : Λ} {r : Fin 4} {U V : Ω} (h : Off r U V) :
    (∑ p : Plane, (loss U (x,p) - loss V (x,p))) =
    ∑ a ∈ univ.erase r, (square U a r x - square V a r x) := by
  have he : ∑ a ∈ univ.erase r, (square U a r x - square V a r x) =
      ∑ a, (square U a r x - square V a r x) := by
    have hh := add_sum_erase univ (fun a ↦ square U a r x - square V a r x) (mem_univ r)
    simpa only [diagonal,sub_self,zero_add] using hh
  rw [he,Fin.sum_univ_four,sum_planes]
  simp only [as_loss]
  have hs (a b : Fin 4) (h₁ : a ≠ r) (h₂ : b ≠ r) :
      square U a b x - square V a b x = 0 := sub_eq_zero.mpr (off_square h h₁ h₂ x)
  have hr (a b : Fin 4) :
      square U a b x - square V a b x = square U b a x - square V b a x := by
    rw [flip U a b,flip V a b]
  have hn : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases hn r with rfl|rfl|rfl|rfl
  · rw [hs 1 2 (by decide) (by decide),hs 1 3 (by decide) (by decide),
      hs 2 3 (by decide) (by decide),hr 1 0,hr 2 0,hr 3 0,diagonal,diagonal]
    ring
  · rw [hs 0 2 (by decide) (by decide),hs 0 3 (by decide) (by decide),
      hs 2 3 (by decide) (by decide),hr 2 1,hr 3 1,diagonal,diagonal]
    ring
  · rw [hs 0 1 (by decide) (by decide),hs 0 3 (by decide) (by decide),
      hs 1 3 (by decide) (by decide),hr 3 2,diagonal,diagonal]
    ring
  · rw [hs 0 1 (by decide) (by decide),hs 0 2 (by decide) (by decide),
      hs 1 2 (by decide) (by decide),diagonal,diagonal]
    ring
def paste (r : Fin 4) (U W : Ω) : Ω := fun e ↦ if e.2 = r then W e else U e

theorem pasted (r : Fin 4) (U W : Ω) : Off r U (paste r U W) := by
  intro x i hi
  simp [paste,hi]

theorem paste_same (r : Fin 4) (U : Ω) : paste r U U = U := by
  funext e
  simp [paste]

theorem paste_twice (r : Fin 4) (U V W : Ω) : paste r (paste r U V) W = paste r U W := by
  funext e
  by_cases h : e.2 = r <;> simp [paste,h]

theorem paste_cont (r : Fin 4) : Continuous (fun p : Ω × Ω ↦ paste r p.1 p.2) := by
  apply continuous_pi
  intro e
  unfold paste
  split_ifs
  · exact (continuous_apply e).comp continuous_snd
  · exact (continuous_apply e).comp continuous_fst

theorem paste_axis (r : Fin 4) (U W : Ω) : u (paste r U W) r = u W r := by
  funext x
  simp only [u,paste,ite_true]

variable [∀ i, NeZero (N i)]
local notation "ν" => linkHaar4D G N
local notation "BW" => wilsonBoltzmann4D χ

def quadratic (r : Fin 4) (U W : Ω) :=
  transverse U (unitStep r) r (u W r)

theorem quadratic_off {U V : Ω} {r : Fin 4} (h : Off r U V) (W : Ω) :
    quadratic r U W = quadratic r V W := off_transverse h _ _

theorem action_difference {U V : Ω} {r : Fin 4} (h : Off r U V) (t : ℝ) :
    wilsonAction4D χ t V - wilsonAction4D χ t U =
      t * (quadratic r U U - quadratic r V V) := by
  rw [wilsonAction4D,wilsonAction4D,← mul_sub,← sum_sub_distrib]
  congr 1
  have he (p : Plaquette4D N) :
      χ (plaquetteHolonomy4D V p) - χ (plaquetteHolonomy4D U p) = loss U p - loss V p := by
    unfold loss
    ring
  simp_rw [he]
  rw [Fintype.sum_prod_type]
  simp_rw [difference h]
  rw [sum_comm]
  unfold quadratic transverse along mass
  simp_rw [sum_sub_distrib]
  rfl
theorem paste_action (r : Fin 4) (U W : Ω) (t : ℝ) :
    wilsonAction4D χ t (paste r U W) =
      wilsonAction4D χ t U + t * (quadratic r U U - quadratic r U W) := by
  have he := action_difference (pasted r U W) t
  rw [← quadratic_off (pasted r U W),show quadratic r U (paste r U W) = quadratic r U W by
    unfold quadratic
    rw [paste_axis]] at he
  linarith only [he]

def weight (r : Fin 4) (t : ℝ) (U W : Ω) := Real.exp (-t * quadratic r U W)

def exterior (r : Fin 4) (t : ℝ) (U : Ω) :=
  Real.exp (wilsonAction4D χ t U + t * quadratic r U U)

theorem split_weight (r : Fin 4) (U W : Ω) (t : ℝ) :
    BW t (paste r U W) = exterior r t U * weight r t U W := by
  rw [wilsonBoltzmann4D,paste_action,exterior,weight,← Real.exp_add]
  exact congrArg Real.exp (by ring)

theorem quat_cont : Continuous quat := by
  let F (g : G) := ![(g.1.1 0 0).re,(g.1.1 0 0).im,(g.1.1 1 0).re,-(g.1.1 1 0).im]
  have hm : Continuous (fun g : G ↦ (g.1.1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hj (k : Fin 2) : Continuous (fun g : G ↦ g.1.1 k 0) :=
    (continuous_apply 0).comp ((continuous_apply k).comp hm)
  have hF : Continuous F := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact Complex.continuous_re.comp (hj 0)
    · exact Complex.continuous_im.comp (hj 0)
    · exact Complex.continuous_re.comp (hj 1)
    · exact (Complex.continuous_im.comp (hj 1)).neg
  exact Quaternion.linearIsometryEquivTuple.symm.continuous.comp
    ((PiLp.continuous_toLp 2 _).comp hF)

omit [∀ i, NeZero (N i)] in
theorem u_cont (r : Fin 4) (x : Λ) : Continuous (fun U : Ω ↦ u U r x) :=
  quat_cont.comp (continuous_apply (x,r))

theorem quadratic_cont (r : Fin 4) : Continuous (fun p : Ω × Ω ↦ quadratic r p.1 p.2) := by
  unfold quadratic transverse along mass
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun x _ ↦ ?_
  unfold grad
  refine Continuous.pow (Continuous.norm (Continuous.sub ?_ ?_)) _
  · exact ((u_cont i x).comp continuous_fst).mul ((u_cont r _).comp continuous_snd)
  · exact ((u_cont r x).comp continuous_snd).mul ((u_cont i _).comp continuous_fst)

theorem weight_cont (r : Fin 4) (t : ℝ) :
    Continuous (fun p : Ω × Ω ↦ weight r t p.1 p.2) :=
  Real.continuous_exp.comp (continuous_const.mul (quadratic_cont r))
omit [∀ i, NeZero (N i)] in
theorem paste_mul (r : Fin 4) (U W : Ω) : paste r U (U*W) = U * paste r 1 W := by
  funext e
  by_cases h : e.2 = r <;> simp [paste,h]

theorem integrate_paste (r : Fin 4) {f : Ω → ℝ} (hf : Continuous f) :
    (∫ U, ∫ W, f (paste r U W) ∂ν ∂ν) = ∫ U, f U ∂ν := by
  let _ : (ν).IsMulLeftInvariant := by unfold linkHaar4D; infer_instance
  let _ : (ν).IsMulRightInvariant := by unfold linkHaar4D; infer_instance
  have he (U : Ω) : (∫ W, f (paste r U W) ∂ν) = ∫ W, f (U * paste r 1 W) ∂ν := by
    rw [← integral_mul_left_eq_self (fun W ↦ f (paste r U W)) U]
    simp_rw [paste_mul]
  simp_rw [he]
  have hc : Continuous (fun p : Ω × Ω ↦ f (p.1 * paste r 1 p.2)) :=
    hf.comp (continuous_fst.mul ((paste_cont r).comp
      (continuous_const.prodMk continuous_snd)))
  rw [integral_integral_swap]
  · simp_rw [integral_mul_right_eq_self f,integral_const,probReal_univ,one_smul]
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def inside (r : Fin 4) (t : ℝ) (f : Ω → ℝ) (U : Ω) :=
  ∫ W, weight r t U W * f (paste r U W) ∂ν

def normalizer (r : Fin 4) (t : ℝ) (U : Ω) := ∫ W, weight r t U W ∂ν

def conditional (r : Fin 4) (t : ℝ) (f : Ω → ℝ) (U : Ω) :=
  inside r t f U / normalizer r t U

theorem weight_cont_at (r : Fin 4) (t : ℝ) (U : Ω) : Continuous (weight r t U) :=
  (weight_cont r t).comp (f := fun W : Ω ↦ (U,W)) (continuous_const.prodMk continuous_id)

theorem normalizer_pos (r : Fin 4) (t : ℝ) (U : Ω) : 0 < normalizer r t U :=
  integral_pos_of_continuous_pos
    (weight_cont_at r t U) (fun _ ↦ Real.exp_pos _)

theorem normalizer_cont (r : Fin 4) (t : ℝ) :
    Continuous (normalizer (N := N) r t) :=
  continuous_integral_compact ν (weight r t) (weight_cont r t)

theorem inside_cont (r : Fin 4) (t : ℝ) {f : Ω → ℝ} (hf : Continuous f) :
    Continuous (inside r t f) :=
  continuous_integral_compact ν (fun U W ↦ weight r t U W * f (paste r U W))
    ((weight_cont r t).mul (hf.comp (paste_cont r)))

theorem conditional_cont (r : Fin 4) (t : ℝ) {f : Ω → ℝ} (hf : Continuous f) :
    Continuous (conditional r t f) :=
  (inside_cont r t hf).div (normalizer_cont r t) fun U ↦ (normalizer_pos r t U).ne'
theorem weight_paste (r : Fin 4) (t : ℝ) (U V W : Ω) :
    weight r t (paste r U V) W = weight r t U W := by
  rw [weight,← quadratic_off (pasted r U V),weight]

theorem conditional_paste (r : Fin 4) (t : ℝ) (f : Ω → ℝ) (U V : Ω) :
    conditional r t f (paste r U V) = conditional r t f U := by
  simp only [conditional,inside,normalizer,weight_paste,paste_twice]

theorem inside_conditional (r : Fin 4) (t : ℝ) (f : Ω → ℝ) (U : Ω) :
    inside r t (conditional r t f) U = inside r t f U := by
  unfold inside
  simp_rw [conditional_paste]
  rw [integral_mul_const]
  change normalizer r t U * (inside r t f U / normalizer r t U) = _
  exact mul_div_cancel₀ _ (normalizer_pos r t U).ne'

theorem split_integral (r : Fin 4) (t : ℝ) {f : Ω → ℝ} (hf : Continuous f) :
    (∫ U, BW t U * f U ∂ν) = ∫ U, exterior r t U * inside r t f U ∂ν := by
  have hc : Continuous (fun U ↦ BW t U * f U) :=
    (continuous_wilsonBoltzmann4D G (continuous_charPlaq G su2FundRep) t).mul hf
  rw [← integrate_paste r hc]
  refine integral_congr_ae (ae_of_all _ fun U ↦ ?_)
  simp only [inside,split_weight,mul_assoc,integral_const_mul]

theorem wilson_conditional (r : Fin 4) (t : ℝ) {f : Ω → ℝ} (hf : Continuous f) :
    ymExpect4D G χ t N (conditional r t f) = ymExpect4D G χ t N f := by
  unfold ymExpect4D
  rw [split_integral r t (conditional_cont r t hf),split_integral r t hf]
  simp_rw [inside_conditional]

theorem partition (r : Fin 4) (t : ℝ) :
    wilsonPartition4D G χ t N = ∫ U, exterior r t U * normalizer r t U ∂ν := by
  simpa only [wilsonPartition4D,inside,mul_one,normalizer] using
    split_integral r t (f := fun _ : Ω ↦ 1) continuous_const
theorem conditional_mono (r : Fin 4) (t : ℝ) {f g : Ω → ℝ}
    (hf : Continuous f) (hg : Continuous g) (U : Ω)
    (h : ∀ W, f (paste r U W) ≤ g (paste r U W)) :
    conditional r t f U ≤ conditional r t g U := by
  apply div_le_div_of_nonneg_right _ (normalizer_pos r t U).le
  have hm : Continuous (fun W ↦ weight r t U W) :=
    weight_cont_at r t U
  have hp : Continuous (fun W ↦ paste r U W) :=
    (paste_cont r).comp (f := fun W : Ω ↦ (U,W)) (continuous_const.prodMk continuous_id)
  exact integral_mono (integrable_continuous_linkHaar4D G (hm.mul (hf.comp hp)))
    (integrable_continuous_linkHaar4D G (hm.mul (hg.comp hp)))
    (fun W ↦ mul_le_mul_of_nonneg_left (h W) (Real.exp_pos _).le)

theorem conditional_const (r : Fin 4) (t c : ℝ) (U : Ω) :
    conditional r t (fun _ ↦ c) U = c := by
  unfold conditional inside
  rw [integral_mul_const]
  change normalizer r t U * c / normalizer r t U = c
  rw [mul_comm,mul_div_cancel_right₀ _ (normalizer_pos r t U).ne']

def outsideCost (r : Fin 4) (j : ℕ) (t : ℝ) (U : Ω) :=
  conditional r t (bill (side j) t) U

theorem outside_off (r : Fin 4) (j : ℕ) (t : ℝ) (U V : Ω) :
    outsideCost r j t (paste r U V) = outsideCost r j t U := conditional_paste _ _ _ _ _

theorem outside_cont (r : Fin 4) (j : ℕ) (t : ℝ) :
    Continuous (outsideCost (N := N) r j t) := conditional_cont _ _ (bill_cont _ _)

theorem outside_nn (r : Fin 4) (j : ℕ) (t : ℝ) (U : Ω) : 0 ≤ outsideCost r j t U := by
  rw [← conditional_const r t 0 U]
  exact conditional_mono r t continuous_const (bill_cont _ _) U (fun _ ↦ bill_nn _ _ _)

theorem outside_expect (r : Fin 4) (hN : ∀ i, 2 ≤ N i) {j B : ℕ}
    (hk : ∀ i, side j ≤ N i) (hv : ∀ i, N i ≤ 2 ^ j * B)
    {t : ℝ} (ht : 0 ≤ t) :
    ymExpect4D G χ t N (outsideCost r j t) ≤ charge B j := by
  change ymExpect4D G χ t N (conditional r t (bill _ _)) ≤ _
  rw [wilson_conditional _ _ (bill_cont _ _)]
  exact uniform_bill hN hk hv ht
theorem good_extension {r : Fin 4} {j : ℕ} {t : ℝ} {U : Ω}
    (hu : outsideCost r j t U < 1) : ∃ W, paste r U W ∉ Bad N (side j) t := by
  by_contra! h
  have he := conditional_mono r t (f := fun _ ↦ 1) continuous_const
    (bill_cont (side j) t) U (fun W ↦ h W)
  rw [conditional_const] at he
  exact hu.not_ge he

theorem conditional_gap_all (hN : ∀ i, 2 ≤ N i) {r : Fin 4} {j : ℕ} {t : ℝ}
    (ht : 0 ≤ t) {U : Ω} (hu : outsideCost r j t U < 1)
    (X : AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D.Field N) :
    mass X ≤ cost (side j) t * transverse U (unitStep r) r X := by
  obtain ⟨W,hW⟩ := good_extension hu
  have hn := coercive_transverse ht (side_pos j) hW (unit_not_zero hN r) X
  rw [unit_axis,← off_transverse (pasted r U W)] at hn
  exact hn

theorem conditional_gap (hN : ∀ i, 2 ≤ N i) {r : Fin 4} {j : ℕ} {t : ℝ}
    (ht : t ∈ band j) {U : Ω} (hu : outsideCost r j t U < 1)
    (X : AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D.Field N) :
    mass X ≤ 16000000000 * (t+1) * transverse U (unitStep r) r X := by
  obtain ⟨W,hW⟩ := good_extension hu
  exact all_replacements hN ht hW (fun x i hi ↦ (pasted r U W x i hi).symm) X

theorem all_integrated_links (hN : ∀ i, 2 ≤ N i) {r : Fin 4} {j : ℕ} {t : ℝ}
    (ht : t ∈ band j) {U : Ω} (hu : outsideCost r j t U < 1) (W : Ω) :
    (Fintype.card Λ : ℝ) ≤ 16000000000 * (t+1) * quadratic r U W := by
  have he := conditional_gap hN ht hu (u W r)
  simpa only [quadratic,mass,length_u,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] using he
theorem normalizer_le (hN : ∀ i, 2 ≤ N i) {r : Fin 4} {j : ℕ} (hj : 8 ≤ j) {t : ℝ}
    (ht : t ∈ band j) {U : Ω} (hu : outsideCost r j t U < 1) :
    normalizer r t U ≤ Real.exp (-(Fintype.card Λ : ℝ) / 32000000000) := by
  have ht' : 1 ≤ t := by
    have h : (8 : ℝ) ≤ j := by exact_mod_cast hj
    linarith only [lower_speed ht,h]
  have hw (W : Ω) : weight r t U W ≤ Real.exp (-(Fintype.card Λ : ℝ) / 32000000000) := by
    have hn : 0 ≤ quadratic r U W := transverse_nn _ _ _ _
    apply Real.exp_le_exp.mpr
    linarith only [all_integrated_links hN ht hu W,mul_le_mul_of_nonneg_right ht' hn]
  have hc : Continuous (weight r t U) :=
    weight_cont_at r t U
  have hi := integral_mono (integrable_continuous_linkHaar4D G hc)
    (integrable_const (Real.exp (-(Fintype.card Λ : ℝ) / 32000000000))) hw
  simpa only [normalizer,integral_const,probReal_univ,one_smul] using hi

end
end Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D
