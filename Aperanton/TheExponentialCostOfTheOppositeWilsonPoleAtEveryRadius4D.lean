/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheProbabilityOfSmallStaplesAndTheirSignedWilsonCost4D

/-!
# The opposite pole at every value of the six-staple radius

On the octahedron the six sums of neighbours have total four
times the sum of the spins. Their squared lengths therefore
control the square of the total. Use this information both in
the full path comparison and in the four-face comparison on
each edge.

Switch estimates at radius 12/5. Together they pay
for the action of a link pointing towards the opposite pole at
every radius. For the retained field they bound the expectation
of the sum of exp(-3.9 t r) over all links of the cover.
-/

namespace Aperanton.TheExponentialCostOfTheOppositeWilsonPoleAtEveryRadius4D

open MeasureTheory Finset
open Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D
  (V spin spin_unit act Frame)
open Aperanton.AnOctahedralEnergyBoundForTheSixWilsonStaples4D
open Aperanton.TheLocalPlaquetteCostOfACollapsingWilsonStar4D
open Aperanton.TheDistinctPlaquettesAroundTheSixWilsonStaples4D (patch eval_patch)
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D
  (pull pull_time pull_space patch_to_box length_eq center star_formula)
open Aperanton.TheFullWilsonDeficitInABoxByFourChessboardEstimates4D
  (mass weight)
open Aperanton.LinkForceSchwingerDyson4D (plaqBoundary)
open Aperanton.MonopoleFreeOpenCylinder4D (wilsonProb4D wilsonProb4D_le_ymExpect4D)
open Aperanton.PerfectCoverDecimation4D
open Aperanton.TheRelativePhaseBetweenTwoRetainedWilsonFieldsAtComplexCoupling4D
  (radius_range)
open Aperanton.ShiftingAllSixStapleLengthsOffZeroInTheSignedWilsonSlope4D (box)
open Aperanton.TheProbabilityOfSmallStaplesAndTheirSignedWilsonCost4D
  (core_inside reconstruct lengthAt lengthAt_cont major major_cont box_as_sum
   two_costs allowance priceBound sum_allowance uniform_cost sizes speed_positive)
open Aperanton.TheSignedWilsonResponseAndTheDerivativeOfItsRadialCorrection4D
  (half_side half_even full_side full_even)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D (speed)

set_option autoImplicit false
noncomputable section

local notation "D" => inner ℝ
local notation "G" => SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep
local notation "W" => Aperanton.TheFullWilsonDeficitInABoxByFourChessboardEstimates4D.box

theorem neighbour_energy (u : Arm → V) :
    8 / 3 * ‖∑ i, u i‖ ^ 2 ≤ ∑ i, ‖rim u i‖ ^ 2 := by
  let w := ∑ i, u i
  have h : 0 ≤ ∑ i, ‖rim u i - (2 / 3 : ℝ) • w‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  simp only [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2/3),
    real_inner_smul_right,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,arm_count,
    nsmul_eq_mul,Nat.cast_ofNat,← mul_sum,← sum_inner,rim_sum,real_inner_smul_left,w,
    real_inner_self_eq_norm_sq] at h
  linarith only [h]

theorem neighbour_inner (u : Arm → V) :
    ∑ i, D (u i) (rim u i) ≤ 2 / 3 * ‖∑ i, u i‖ ^ 2 := by
  linarith only [rim_pair u,neighbour_energy u]

theorem strengthened (u : Arm → V) (hu : ∀ i, ‖u i‖ = 1)
    (x : Arm → Arm → V) (hx : ∀ i j, ‖x i j‖ = 1) (y : Arm → Arm → V) (z : Arm → ℝ)
    (hy : ∀ i, ∃ A : V →ₗ[ℝ] V, (∀ v, ‖A v‖ = ‖v‖) ∧
      (∀ v, ‖motion A v‖ ≤ z i * ‖v‖) ∧ ∀ j, y i j = A (x i j)) :
    39 / 4 - 4 / 5 * ‖∑ i, u i‖ ^ 2 ≤ shell u x y z := by
  have h := edges u hu x hx y
  rw [floor_sum] at h
  unfold shell
  linarith only [h,rows u hu x y z hy,rim_pair u,neighbour_inner u,sq_nonneg ‖∑ i, u i‖]

theorem central_eq (v : G) (u : Arm → G) :
    ∑ i, distU (u i) v ^ 2 = 12 - 2 * D (∑ i, spin (u i)) (spin v) := by
  simp only [distU,norm_sub_sq_real,spin_unit,sum_add_distrib,sum_sub_distrib,
    sum_const,card_univ,arm_count,nsmul_eq_mul,Nat.cast_ofNat,← mul_sum,sum_inner]
  ring

theorem strong_total (v : G) (u d : Arm → G) (x : Arm → Arm → G) (a : Arm → Frame) :
    12 - 2 * D (∑ i, spin (u i)) (spin v) +
      (39 / 4 - 4 / 5 * ‖∑ i, spin (u i)‖ ^ 2) ≤ energy v u d x a := by
  let y := fun i j ↦ spin (act (a i) (x i j))
  have he := strengthened (fun i ↦ spin (u i)) (fun _ ↦ spin_unit _)
    (fun i j ↦ spin (x i j)) (fun _ _ ↦ spin_unit _) y
    (fun i ↦ displacement (a i)) (fun i ↦ frame_shift (a i) (x i))
  rw [energy,central_eq]
  refine add_le_add le_rfl (he.trans (add_le_add ?_ le_rfl))
  exact sum_le_sum fun i _ ↦ row_le (u i) (d i) (x i) (a i) i

theorem spread (u : Arm → G) :
    6 - ‖∑ i, spin (u i)‖ ^ 2 / 6 ≤
    1 / 8 * ∑ i, ∑ j ∈ near i, distU (u i) (u j) ^ 2 := by
  simp only [distU,norm_sub_sq_real,spin_unit,sum_add_distrib,sum_sub_distrib,sum_const,
    near_count,card_univ,arm_count,nsmul_eq_mul,Nat.cast_ofNat,← mul_sum,← inner_sum]
  have h := neighbour_inner (fun i ↦ spin (u i))
  unfold rim at h
  linarith only [h]

variable (U : Patch)

theorem direct (i j : Arm) :
    1 / 4 * distU (via U 0 i) (via U 0 j) ^ 2 ≤
      timeSq U 0 (step i) j + timeSq U 0 (step j) i +
      spaceSq U 0 0 i j + spaceSq U 1 0 i j := by
  simpa only [timeSq,spaceSq,zero_add] using
    (four (positiveU _ _) (across_four U 0 i j)).1

theorem four_faces :
    1 / 8 * (∑ i, ∑ j ∈ near i, distU (via U 0 i) (via U 0 j) ^ 2) ≤
    (∑ i, ∑ j ∈ near i, timeSq U 0 (step i) j) +
    1 / 2 * ∑ i, ∑ j ∈ near i, (spaceSq U 0 0 i j + spaceSq U 1 0 i j) := by
  have h := sum_le_sum (s := univ) fun i _ ↦ sum_le_sum (s := near i) fun j _ ↦ direct U i j
  simp only [sum_add_distrib,← mul_sum,reverse_sum (fun i j ↦ timeSq U 0 (step i) j)] at h
  simp only [sum_add_distrib]
  linarith only [h]

theorem linear_faces :
    (∑ i, timeSq U 0 0 i) + ((∑ i, ∑ j ∈ near i, timeSq U 0 (step i) j) +
      1 / 2 * ∑ i, ∑ j ∈ near i, (spaceSq U 0 0 i j + spaceSq U 1 0 i j)) ≤
    bill (timeSq U) (spaceSq U) := by
  refine add_le_add le_rfl (add_le_add (sum_le_sum fun i _ ↦ ?_) ?_)
  · have hc (j : Arm) : timeSq U 0 (step i) j ≤ corner (timeSq U) (spaceSq U) i j := by
      unfold corner timeSq spaceSq
      exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
        (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
    refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le ?_ (sum_le_sum fun j _ ↦ hc j)) ?_
    · unfold radial timeSq
      positivity
    · refine mul_nonneg (by norm_num) (sum_nonneg fun j _ ↦ sum_nonneg fun k _ ↦ ?_)
      unfold triple timeSq spaceSq
      positivity
  · refine le_add_of_nonneg_of_le (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ ?_) ?_
    · unfold outerSides timeSq
      positivity
    · refine mul_le_mul_of_nonneg_left
        (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_) (by norm_num)
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)

def vector := ∑ i, spin (via U 0 i)

theorem linear_total : 12 - 2 * D (vector U) (spin (U.t 0 0)) + (6 - ‖vector U‖ ^ 2 / 6) ≤
    bill (timeSq U) (spaceSq U) := by
  refine le_trans (add_le_add ?_ ((spread (via U 0)).trans (four_faces U))) (linear_faces U)
  unfold vector
  rw [← central_eq]
  exact sum_le_sum fun i _ ↦ le_of_eq (congrArg (· ^ 2) (via_side U 0 i))

theorem shell_uniform {r c E : ℝ} (hr : 0 ≤ r) (hu : r ≤ 6)
    (h : 12 - c + (39 / 4 - 4 / 5 * r ^ 2) ≤ E)
    (h' : 12 - c + (6 - r ^ 2 / 6) ≤ E) :
    108 / 5 ≤ E + c + 19 / 10 * r := by
  rcases le_total r (12 / 5) with h₁|h₁
  · linarith only [h, h₁, mul_nonneg hr (sub_nonneg.mpr h₁)]
  · linarith only [h',h₁,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hu)]

theorem patch_bound : 108 / 5 ≤ bill (timeSq U) (spaceSq U) +
    2 * D (vector U) (spin (U.t 0 0)) + 19 / 10 * ‖vector U‖ := by
  have hv : ‖vector U‖ ≤ 6 := by
    unfold vector
    exact (norm_sum_le _ _).trans (by simp [spin_unit])
  refine shell_uniform (norm_nonneg _) hv ?_ (linear_total U)
  exact (strong_total (U.t 0 0) (via U 0) (fun i ↦ twice U 0 i i)
    (twice U 0) (swivel U)).trans (face_comparison U)

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]

local notation "Ω" => Link4D N → G

def alignment (a : CoverLink N) (U : Ω) :=
  ∑ p ∈ univ.filter (fun p : Plaquette4D N ↦ a.val ∈ plaqBoundary p),
    χ (plaquetteHolonomy4D U p)

theorem alignment_cont (a : CoverLink N) : Continuous (alignment a) :=
  continuous_finsetSum _ fun p _ ↦
    (continuous_charPlaq G su2FundRep).comp (continuous_plaquetteHolonomy4D G p)

theorem link_pair (hN : ∀ i, 5 ≤ N i) (a : CoverLink N) (U : Ω)
    (σ : Equiv.Perm (Fin 4)) (ha : a.val = (a.val.1, σ 0)) :
    alignment a U =
      2 * D (vector (pull a.val.1 σ U)) (spin ((pull a.val.1 σ U).t 0 0)) := by
  have he : (pull a.val.1 σ U).t 0 0 = U (a.val.1, σ 0) := by simp only [pull,center]
  have h := star_formula a.val.1 σ hN U
  rw [← ha] at h
  unfold alignment vector
  rw [he,← ha]
  exact h

theorem link_radius (hN : ∀ i, 5 ≤ N i) (hE : ∀ i, Even (N i)) (a : CoverLink N)
    (U : Ω) (σ : Equiv.Perm (Fin 4)) (ha : a.val = (a.val.1, σ 0)) :
    ‖vector (pull a.val.1 σ U)‖ =
      lengthAt (fun i ↦ (by decide : 2 ≤ 5).trans (hN i)) a U := by
  have h := length_eq _ _ hN hE a ha (fun b ↦ U b.val) (fun k ↦ U k.val)
  rw [reconstruct] at h
  exact h

theorem local_action (hN : ∀ i, 5 ≤ N i) (hE : ∀ i, Even (N i)) (a : CoverLink N) (U : Ω) :
    108 / 5 ≤ mass univ a.val.1 U + alignment a U +
      19 / 10 * lengthAt (fun i ↦ (by decide : 2 ≤ 5).trans (hN i)) a U := by
  let σ := Equiv.swap (0 : Fin 4) a.val.2
  have ha : a.val = (a.val.1, σ 0) := by simp [σ]
  rw [link_pair hN a U σ ha,← link_radius hN hE a U σ ha]
  refine (patch_bound (pull a.val.1 σ U)).trans
    (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  rw [pull_time, pull_space,← eval_patch]
  exact patch_to_box _ σ hN U _ (core_inside a.val.1)

theorem alignment_le (hN : ∀ i, 5 ≤ N i) (hE : ∀ i, Even (N i)) (a : CoverLink N) (U : Ω) :
    alignment a U ≤ 2 * lengthAt (fun i ↦ (by decide : 2 ≤ 5).trans (hN i)) a U := by
  let σ := Equiv.swap (0 : Fin 4) a.val.2
  have ha : a.val = (a.val.1, σ 0) := by simp [σ]
  rw [link_pair hN a U σ ha,← link_radius hN hE a U σ ha]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact le_trans (le_abs_self _) ((abs_real_inner_le_norm _ _).trans
    (le_of_eq (by rw [spin_unit,mul_one])))

def oppositeCap (hN : ∀ i, 2 ≤ N i) : Set (Ω) :=
  {U | ∃ a : CoverLink N, alignment a U ≤ -(19 / 10) * lengthAt hN a U}

theorem cap_measurable (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) :
    MeasurableSet (oppositeCap hN) := by
  rw [oppositeCap, Set.ofPred_exists]
  exact MeasurableSet.iUnion fun a ↦
    (isClosed_le (alignment_cont a) (continuous_const.mul (lengthAt_cont hN hE a))).measurableSet

theorem cap_probability (hN : ∀ i, 5 ≤ N i) (hE : ∀ i, Even (N i)) {t : ℝ} (ht : 0 ≤ t) :
    wilsonProb4D G χ t N (oppositeCap (fun i ↦ (by decide : 2 ≤ 5).trans (hN i))) ≤
    ymExpect4D G χ t N (major t) := by
  refine wilsonProb4D_le_ymExpect4D G (continuous_charPlaq G su2FundRep) t N
    (cap_measurable _ hE) (major_cont t)
    (Aperanton.TheProbabilityOfSmallStaplesAndTheirSignedWilsonCost4D.major_nn t) ?_
  rintro U ⟨a,ha⟩
  have h : 108 / 5 ≤ mass univ a.val.1 U := by linarith only [ha,local_action hN hE a U]
  refine le_trans ?_ (single_le_sum
    (f := fun b : CoverLink N ↦ Real.exp (-(108 / 5) * t) * weight univ b.val.1 t U)
    (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (mem_univ a))
  rw [weight,← Real.exp_add, Real.one_le_exp_iff]
  linarith only [mul_le_mul_of_nonneg_left h ht]

def remainder (t r : ℝ) := Real.exp (-(39 / 10) * t * r)

theorem remainder_cont (t : ℝ) : Continuous (remainder t) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id)

theorem remainder_bound (hN : ∀ i, 5 ≤ N i) (hE : ∀ i, Even (N i)) {t : ℝ} (ht : 0 ≤ t) :
    box (fun i ↦ (by decide : 2 ≤ 5).trans (hN i)) t (remainder t) ≤
    ymExpect4D G χ t N (major t) := by
  let h₂ := fun i ↦ (by decide : 2 ≤ 5).trans (hN i)
  rw [box_as_sum h₂ hE t (remainder_cont t)]
  refine ymExpect4D_mono G (continuous_charPlaq G su2FundRep) t N
    (continuous_finsetSum _ fun i _ ↦ (remainder_cont t).comp (lengthAt_cont h₂ hE i))
    (major_cont t) ?_
  intro U
  refine sum_le_sum fun a _ ↦ ?_
  have hc : 108 / 5 ≤ mass univ a.val.1 U + 39 / 10 * lengthAt h₂ a U := by
    linarith only [alignment_le hN hE a U,local_action hN hE a U]
  rw [remainder,weight,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hc ht]

/-- A single summable error budget pays the exponential remainder on
    the retained links and any entry into the opposite cap on either box. -/
theorem both_boxes (B : ℕ) :
    ∃ e : ℕ → ℝ, Summable e ∧ ∀ (j : ℕ) (t : ℝ), speed * j ≤ t →
      ∀ L : ℕ, ∀ [NeZero L], 8 ∣ L → 2 * L ≤ 2 ^ j * B →
      2 * box (half_side L) t (remainder t) ≤ e j ∧
      box (full_side L) t (remainder t) ≤ e j ∧
      2 * wilsonProb4D G χ t (boxHalf4D (2 * L)) (oppositeCap (half_side L)) ≤ e j ∧
      wilsonProb4D G χ t (boxFull4D (2 * L)) (oppositeCap (full_side L)) ≤ e j := by
  obtain ⟨C,hC⟩ := uniform_cost
  refine ⟨allowance C B,sum_allowance C B,?_⟩
  intro j t ht L _ hd hL
  have ht0 := (mul_nonneg speed_positive.le (Nat.cast_nonneg j)).trans ht
  obtain ⟨hh,hf,-⟩ := sizes L hd
  obtain ⟨h₁,h₂⟩ := two_costs hC B L j hd hL ht
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  exact ⟨(mul_le_mul_of_nonneg_left (remainder_bound hh (half_even L) ht0) h2).trans h₁,
    (remainder_bound hf (full_even L) ht0).trans h₂,
    (mul_le_mul_of_nonneg_left (cap_probability hh (half_even L) ht0) h2).trans h₁,
    (cap_probability hf (full_even L) ht0).trans h₂⟩

end
end Aperanton.TheExponentialCostOfTheOppositeWilsonPoleAtEveryRadius4D
