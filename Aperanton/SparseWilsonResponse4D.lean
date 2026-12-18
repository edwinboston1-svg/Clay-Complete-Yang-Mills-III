/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/

import Aperanton.EvenOddLogCoshJensenAndTwoLoopCumulantBound4D
import Mathlib.MeasureTheory.Measure.Tilted
import Aperanton.SparseWilson4D
import Aperanton.MultiscaleUVRGBlockPolymerEngine4D

/-!
# Signed bounds for the two-loop Wilson response on sparse configurations
-/

/-!
## Independent conditional copies and the two-loop Jensen inequality

Exchange the copies, leaving the coarse field fixed. No inversion symmetry
of the interacting law is needed. The rescaling below is an exact identity.
Uniform bounds on the rescaled coefficients do not follow from parity.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Filter Set Topology
open Aperanton.EvenOddLogCoshJensenAndTwoLoopCumulantBound4D

namespace Aperanton.SparseResponse

noncomputable section
variable {E : Type*} [TopologicalSpace E] [CompactSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E} [IsProbabilityMeasure μ]

lemma ci {f : E → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- EOLJ2d in logarithmic moment generating function units. -/
theorem eolj_split {ι : E → E} (hp : MeasurePreserving ι μ μ) (hi : ∀ x, ι (ι x) = x)
    {β : ℝ} (hβ : 0 < β) {O Q : E → ℝ} (ho : Continuous O) (hq : Continuous Q)
    (hodd : ∀ x, O (ι x) = -O x) (heven : ∀ x, Q (ι x) = Q x) :
    (∫ x, Q x ∂μ) + (1 / 2 : ℝ) * (∫ x, (O x)^2 ∂μ) -
      (1 / 12 : ℝ) * (∫ x, (O x)^4 ∂μ) ≤ Real.log (∫ x, Real.exp (O x + Q x) ∂μ) := by
  let C₃ := fun x ↦ -Real.sqrt β * O x
  let C₄ := fun x ↦ -β * Q x
  have h3 : Continuous C₃ := continuous_const.mul ho
  have h4 : Continuous C₄ := continuous_const.mul hq
  have hid : ∀ x, -((1 / Real.sqrt β) * C₃ x + (1 / β) * C₄ x + (0:ℝ)) = O x + Q x := by
    intro x
    unfold C₃ C₄
    have hsq := Real.sqrt_pos.mpr hβ
    field_simp
    ring
  have h := (evenOdd_logCosh_twoLoop_beta_expansion hp hi hβ (C₃ := C₃) (C₄ := C₄)
    (R_hi := fun _ ↦ 0)
    (fun x ↦ by unfold C₃; rw [hodd]; ring) (fun x ↦ by unfold C₄; rw [heven])
    (fun _ ↦ rfl) (by simp_rw [hid]; exact ci (Real.continuous_exp.comp (ho.add hq)))
    (ci h4) (integrable_const _) (ci h3).aestronglyMeasurable
    (ci (h3.pow 2)) (ci (h3.pow 4))).2
  have h2eq : ∀ x, (C₃ x)^2 = β * (O x)^2 := by
    intro x
    rw [show C₃ x = -Real.sqrt β * O x from rfl, mul_pow, neg_sq, Real.sq_sqrt hβ.le]
  have h4eq : ∀ x, (C₃ x)^4 = β^2 * (O x)^4 := by
    intro x
    rw [show (C₃ x)^4 = ((C₃ x)^2)^2 by ring, h2eq]
    ring
  simp_rw [hid, h2eq, h4eq] at h
  unfold C₄ at h
  rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_zero, add_zero] at h
  field_simp at h
  linarith

def replicaMoment (μ : MeasureTheory.Measure E) (X : E → ℝ) (n : ℕ) :=
  ∫ p : E × E, (X p.1 - X p.2)^n ∂(μ.prod μ)

def gain (μ : MeasureTheory.Measure E) (X : E → ℝ) (h : ℝ) :=
  max 0 (h^2 / 8 * replicaMoment μ X 2 - h^4 / 192 * replicaMoment μ X 4)

lemma gain_nn (X : E → ℝ) (h : ℝ) : 0 ≤ gain μ X h := le_max_left _ _

lemma mgf_jensen {β : ℝ} (hβ : 0 < β) {X : E → ℝ} (hx : Continuous X) (h : ℝ) :
    h * (∫ x, X x ∂μ) ≤ Real.log (∫ x, Real.exp (h * X x) ∂μ) := by
  have hh := eolj_split (MeasurePreserving.id μ) (fun _ ↦ rfl) hβ
    (O := fun _ ↦ 0) (Q := fun x ↦ h * X x) continuous_const (continuous_const.mul hx)
    (fun _ ↦ by simp) (fun _ ↦ rfl)
  simpa [integral_const_mul] using hh

/-- One copy carries the whole exponential. The other is independent at
the reference coupling. The odd part is half the replica difference. -/
theorem replica_lower {β : ℝ} (hβ : 0 < β) {X : E → ℝ} (hx : Continuous X) (h : ℝ) :
    h * (∫ x, X x ∂μ) + gain μ X h ≤ Real.log (∫ x, Real.exp (h * X x) ∂μ) := by
  let O := fun p : E × E ↦ (h / 2) * (X p.1 - X p.2)
  let Q := fun p : E × E ↦ (h / 2) * (X p.1 + X p.2)
  have h1 : Continuous (fun p : E × E ↦ X p.1) := hx.comp continuous_fst
  have h2 : Continuous (fun p : E × E ↦ X p.2) := hx.comp continuous_snd
  have ho : Continuous O := continuous_const.mul (h1.sub h2)
  have hq : Continuous Q := continuous_const.mul (h1.add h2)
  have hp : MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ) :=
    MeasureTheory.Measure.measurePreserving_swap
  have hem := eolj_split hp (fun _ ↦ rfl) hβ ho hq
    (fun p ↦ by simp [O]; ring) (fun p ↦ by simp [Q, add_comm])
  have heq : (fun p ↦ O p + Q p) = (fun p : E × E ↦ h * X p.1) := by
    funext p
    dsimp [O, Q]
    ring
  have hv : (∫ p : E × E, Q p ∂(μ.prod μ)) = h * (∫ x, X x ∂μ) := by
    unfold Q
    rw [integral_const_mul, integral_add (ci h1) (ci h2), integral_fun_fst, integral_fun_snd]
    simp
    ring
  have hpow (n : ℕ) : (∫ p : E × E, (O p)^n ∂(μ.prod μ)) =
      (h/2)^n * replicaMoment μ X n := by
    unfold O replicaMoment
    simp_rw [mul_pow, integral_const_mul]
  have hmgf : (∫ p : E × E, Real.exp (O p + Q p) ∂(μ.prod μ)) =
      ∫ x, Real.exp (h * X x) ∂μ := by
    simp_rw [show ∀ p, O p + Q p = h * X p.1 from congrFun heq]
    rw [integral_fun_fst (fun x ↦ Real.exp (h * X x))]
    simp
  rw [hv, hpow 2, hpow 4, hmgf] at hem
  unfold gain
  rw [add_max, add_zero]
  exact max_le (mgf_jensen hβ hx h) (by linarith)

#print axioms eolj_split
#print axioms replica_lower
end
end Aperanton.SparseResponse

/-! ## The exchange correction in single-copy Wilson moments -/
set_option autoImplicit false
open MeasureTheory Filter Set Topology
open Aperanton.EvenOddLogCoshJensenAndTwoLoopCumulantBound4D

namespace Aperanton.SparseResponse

noncomputable section
variable {E : Type*} [TopologicalSpace E] [CompactSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E} [IsProbabilityMeasure μ]

def secondDiff (m : ℕ → ℝ) := 2 * m 2 - 2 * (m 1)^2

def fourthDiff (m : ℕ → ℝ) := 2 * m 4 - 8 * m 3 * m 1 + 6 * (m 2)^2

def momentGain (m : ℕ → ℝ) (h : ℝ) :=
  max 0 (h^2 / 8 * secondDiff m - h^4 / 192 * fourthDiff m)

def raw (μ : MeasureTheory.Measure E) (X : E → ℝ) (j : ℕ) := ∫ x, (X x)^j ∂μ

theorem replica_two {X : E → ℝ} (hx : Continuous X) :
    replicaMoment μ X 2 = secondDiff (raw μ X) := by
  have hi : Continuous (fun p : E × E ↦ X p.1) := hx.comp continuous_fst
  have hj : Continuous (fun p : E × E ↦ X p.2) := hx.comp continuous_snd
  have heq (p : E × E) : (X p.1 - X p.2)^2 =
      (X p.1)^2 + (X p.2)^2 - 2 * (X p.1 * X p.2) := by ring
  unfold replicaMoment secondDiff raw
  simp_rw [heq]
  rw [integral_sub, integral_add, integral_const_mul,
    integral_prod_mul X X, integral_fun_fst (fun x ↦ X x ^ 2),
    integral_fun_snd (fun x ↦ X x ^ 2)]
  · simp
    ring
  all_goals apply ci; fun_prop

theorem replica_four {X : E → ℝ} (hx : Continuous X) :
    replicaMoment μ X 4 = fourthDiff (raw μ X) := by
  have hi : Continuous (fun p : E × E ↦ X p.1) := hx.comp continuous_fst
  have hj : Continuous (fun p : E × E ↦ X p.2) := hx.comp continuous_snd
  have heq (p : E × E) : (X p.1 - X p.2)^4 =
      (X p.1)^4 + (X p.2)^4 - 4 * ((X p.1)^3 * X p.2 + X p.1 * (X p.2)^3)
        + 6 * ((X p.1)^2 * (X p.2)^2) := by ring
  unfold replicaMoment fourthDiff raw
  simp_rw [heq]
  rw [integral_add, integral_sub, integral_add, integral_const_mul, integral_add,
    integral_const_mul, integral_prod_mul (fun x ↦ X x ^ 3) X,
    integral_prod_mul X (fun x ↦ X x ^ 3),
    integral_prod_mul (fun x ↦ X x ^ 2) (fun x ↦ X x ^ 2),
    integral_fun_fst (fun x ↦ X x ^ 4), integral_fun_snd (fun x ↦ X x ^ 4)]
  · simp
    ring
  all_goals apply ci; fun_prop

lemma gain_eq_moments {X : E → ℝ} (hx : Continuous X) (h : ℝ) :
    gain μ X h = momentGain (raw μ X) h := by
  rw [gain, replica_two hx, replica_four hx, momentGain]

/-- On increments with |h| times the single-copy amplitude at most 1,
the correction retains at least 5/24 of h² times the variance. -/
theorem gain_lower {X : E → ℝ} (hx : Continuous X) {h : ℝ} (hb : ∀ x, |h * X x| ≤ 1) :
    (5 / 48 : ℝ) * h^2 * replicaMoment μ X 2 ≤ gain μ X h := by
  have hi : Continuous (fun p : E × E ↦ X p.1) := hx.comp continuous_fst
  have hj : Continuous (fun p : E × E ↦ X p.2) := hx.comp continuous_snd
  have hm : h^4 * replicaMoment μ X 4 ≤ 4 * h^2 * replicaMoment μ X 2 := by
    unfold replicaMoment
    rw [← integral_const_mul, ← integral_const_mul]
    apply integral_mono (ci (continuous_const.mul ((hi.sub hj).pow 4)))
      (ci (continuous_const.mul ((hi.sub hj).pow 2)))
    intro p
    have h1 := abs_le.mp (hb p.1)
    have h2 := abs_le.mp (hb p.2)
    have h3 : |h*(X p.1-X p.2)| ≤ 2 := abs_le.mpr (by constructor <;> linarith)
    have h4 : (h*(X p.1-X p.2))^2 ≤ 4 := by
      simpa only [sq_abs, show (2:ℝ)^2 = 4 by norm_num] using
        pow_le_pow_left₀ (abs_nonneg _) h3 2
    change h^4 * (X p.1-X p.2)^4 ≤ 4 * h^2 * (X p.1-X p.2)^2
    nlinarith only [mul_le_mul_of_nonneg_right h4 (sq_nonneg (h*(X p.1-X p.2)))]
  unfold gain
  exact le_max_of_le_right (by linarith)

#print axioms replica_two
#print axioms replica_four
#print axioms gain_lower
end
end Aperanton.SparseResponse

/-!
## Finite interval bounds from conditional moments

For a partition of the coupling interval, the difference between the
uncorrected right and left sums telescopes exactly. The exchange correction
narrows both ends. No derivative estimate enters the width bound.
-/
set_option autoImplicit false
open Filter Set Topology
namespace Aperanton.SparseResponse
noncomputable section

def node (y h : ℝ) (n i : ℕ) := y + (i:ℝ) * (h/n)

def lower (m : ℝ → ℕ → ℝ) (y h : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, (h / n * m (node y h n i) 1 +
    momentGain (m (node y h n i)) (h / n))

def upper (m : ℝ → ℕ → ℝ) (y h : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, (h / n * m (node y h n (i+1)) 1 -
    momentGain (m (node y h n (i+1))) (h / n))

lemma node_zero (y h : ℝ) (n : ℕ) : node y h n 0 = y := by simp [node]

lemma node_last (y h : ℝ) {n : ℕ} (hn : 0 < n) : node y h n n = y+h := by
  have hne : (n:ℝ) ≠ 0 := by positivity
  unfold node
  field_simp

lemma node_succ (y h : ℝ) (n i : ℕ) :
    node y h n (i+1) = node y h n i + h/n := by
  unfold node
  push_cast
  ring

lemma momentGain_nn (m : ℕ → ℝ) (h : ℝ) : 0 ≤ momentGain m h := le_max_left _ _

lemma mesh_tel (z : ℝ → ℝ) (y h : ℝ) {n : ℕ} (hn : 0 < n) :
    (∑ i ∈ Finset.range n, (z (node y h n (i+1)) - z (node y h n i))) =
      z (y+h) - z y := by
  rw [Finset.sum_range_sub (fun i ↦ z (node y h n i)), node_zero, node_last y h hn]

theorem mesh_encloses (z : ℝ → ℝ) (m : ℝ → ℕ → ℝ) (y h : ℝ) {n : ℕ} (hn : 0 < n)
    (hl : ∀ t u, u * m t 1 + momentGain (m t) u ≤ z (t + u) - z t)
    (hu : ∀ t u, z (t + u) - z t ≤ u * m (t + u) 1 - momentGain (m (t + u)) u) :
    lower m y h n ≤ z (y+h) - z y ∧ z (y+h) - z y ≤ upper m y h n := by
  rw [← mesh_tel z y h hn]
  constructor
  · apply Finset.sum_le_sum
    intro i hi
    rw [node_succ]
    exact hl _ _
  · apply Finset.sum_le_sum
    intro i hi
    rw [node_succ]
    exact hu _ _

theorem mesh_width (m : ℝ → ℕ → ℝ) (y h : ℝ) {n : ℕ} (hn : 0 < n) {B : ℝ}
    (hb : ∀ t, |m t 1| ≤ B) :
    upper m y h n - lower m y h n ≤ 2 * |h/n| * B := by
  calc
    _ ≤ ∑ i ∈ Finset.range n,
        ((h/n) * m (node y h n (i+1)) 1 - (h/n) * m (node y h n i) 1) := by
      unfold upper lower
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ ↦
        sub_le_sub (sub_le_self _ (momentGain_nn _ _)) (le_add_of_nonneg_right (momentGain_nn _ _))
    _ = (h/n) * m (y+h) 1 - (h/n) * m y 1 :=
      mesh_tel (fun t ↦ (h/n) * m t 1) y h hn
    _ ≤ _ := by
      have aux (t : ℝ) : |(h/n) * m t 1| ≤ |h/n| * B := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hb t) (abs_nonneg _)
      linarith [(abs_le.mp (aux (y+h))).2, (abs_le.mp (aux y)).1]

theorem mesh_abs (z : ℝ → ℝ) (m : ℝ → ℕ → ℝ) (y h : ℝ) {B : ℝ}
    (hb : ∀ t, |m t 1| ≤ B)
    (hl : ∀ t u, u * m t 1 + momentGain (m t) u ≤ z (t + u) - z t)
    (hu : ∀ t u, z (t + u) - z t ≤ u * m (t + u) 1 - momentGain (m (t + u)) u) :
    |z (y+h) - z y| ≤ |h| * B := by
  have aux (t : ℝ) : |h * m t 1| ≤ |h| * B := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb t) (abs_nonneg _)
  rw [abs_le]
  exact ⟨(abs_le.mp (aux y)).1.trans
      ((le_add_of_nonneg_right (momentGain_nn _ _)).trans (hl y h)),
    (hu y h).trans ((sub_le_self _ (momentGain_nn _ _)).trans (abs_le.mp (aux (y+h))).2)⟩

section Continuous
variable {E : Type*} [TopologicalSpace E] {m : E → ℝ → ℕ → ℝ}

lemma continuous_gain (hm : ∀ t j, Continuous (fun x ↦ m x t j)) (t h : ℝ) :
    Continuous fun x ↦ momentGain (m x t) h := by
  unfold momentGain fourthDiff secondDiff
  have h1 := hm t 1
  have h2 := hm t 2
  have h3 := hm t 3
  have h4 := hm t 4
  fun_prop

lemma continuous_lower (hm : ∀ t j, Continuous (fun x ↦ m x t j)) (y h : ℝ) (n : ℕ) :
    Continuous fun x ↦ lower (m x) y h n :=
  continuous_finsetSum _ fun _ _ ↦
    (continuous_const.mul (hm _ _)).add (continuous_gain hm _ _)

lemma continuous_upper (hm : ∀ t j, Continuous (fun x ↦ m x t j)) (y h : ℝ) (n : ℕ) :
    Continuous fun x ↦ upper (m x) y h n :=
  continuous_finsetSum _ fun _ _ ↦
    (continuous_const.mul (hm _ _)).sub (continuous_gain hm _ _)
end Continuous

/-- An explicit mesh attaining any prescribed positive width. -/
def subdivisions (B h η : ℝ) : ℕ := ⌈2 * |h| * B / η⌉₊ + 1

lemma subdivisions_pos (B h η : ℝ) : 0 < subdivisions B h η := Nat.succ_pos _

lemma subdivisions_le (B h : ℝ) {η : ℝ} (hη : 0 < η) :
    2 * |h / (subdivisions B h η : ℝ)| * B ≤ η := by
  have hn : (0:ℝ) < subdivisions B h η := by exact_mod_cast subdivisions_pos _ _ _
  have h1 : 2 * |h| * B / η ≤ (subdivisions B h η : ℝ) :=
    (Nat.le_ceil _).trans (by unfold subdivisions; push_cast; linarith)
  rw [abs_div, abs_of_pos hn]
  have h2 := (div_le_iff₀ hη).mp h1
  field_simp
  nlinarith

#print axioms mesh_encloses
#print axioms mesh_width
#print axioms subdivisions_le
end
end Aperanton.SparseResponse

/-!
## Two signs of the conditional Wilson response

The fine law is the exact normalized stapled fibre at fixed V. Exchange
takes place inside the fibre. All coarse restrictions therefore survive.
The reverse estimate uses the law at the shifted temperature.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.Klitys Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D
open Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D
open Aperanton.TiltCurvatureCovarianceCancellationAndZeroTiltSlope4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.MultiscaleUVRGBlockPolymerEngine4D

namespace Aperanton.SparseResponse
noncomputable section
variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {d : ℕ}
variable (F : FaithfulGaugeCarrier G d)

def fibreExponent (a t : ℝ) (V : Link4D Nc → G) (U : Link4D Nf → G) :=
  Real.log (stapledBlockKer G F.wilsonPlaq a U V) + t * plaqSum F.wilsonPlaq U

def fibreLaw (Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] (a t : ℝ) (V : Link4D Nc → G) :=
  (linkHaar4D G Nf).tilted (fibreExponent F a t V)

def fibreLog (Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] (a t : ℝ) (V : Link4D Nc → G) :=
  Real.log (coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) F.wilsonPlaq a)
    F.wilsonPlaq t V)

def moment (Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] (a t : ℝ) (V : Link4D Nc → G) (n : ℕ) :=
  condFluctExpect G (Nf := Nf) F.wilsonPlaq a t (fun U ↦ (plaqSum F.wilsonPlaq U)^n) V

def amplitude (d : ℕ) (N : Fin 4 → ℕ) := (6 * ∏ μ : Fin 4, (N μ : ℝ)) * (d : ℝ)

lemma amplitude_nn (d : ℕ) (N : Fin 4 → ℕ) : 0 ≤ amplitude d N := by
  unfold amplitude
  positivity

lemma plaq_le (U : Link4D Nf → G) : |plaqSum F.wilsonPlaq U| ≤ amplitude d Nf :=
  abs_plaqSum_le (show ∀ g, |F.wilsonPlaq g| ≤ (d:ℝ) from abs_charPlaq_le_dim G F.rep) U

lemma continuous_fibreExponent (a t : ℝ) (V : Link4D Nc → G) :
    Continuous (fibreExponent F (Nf := Nf) a t V) :=
  ((continuous_stapledBlockKer_left G (Nf := Nf) F.continuous_wilsonPlaq a V).log
    (fun U ↦ (stapledBlockKer_pos G F.continuous_wilsonPlaq a U V).ne')).add
      (continuous_const.mul (continuous_plaqSum F.continuous_wilsonPlaq))

instance fibre_probability (a t : ℝ) (V : Link4D Nc → G) :
    IsProbabilityMeasure (fibreLaw F Nf a t V) :=
  isProbabilityMeasure_tilted (ci (Real.continuous_exp.comp (continuous_fibreExponent F a t V)))

lemma exp_fibreExponent (a t : ℝ) (V : Link4D Nc → G) (U : Link4D Nf → G) :
    Real.exp (fibreExponent F a t V U) =
      stapledBlockKer G F.wilsonPlaq a U V * wilsonBoltzmann4D F.wilsonPlaq t U := by
  rw [fibreExponent, Real.exp_add, Real.exp_log
    (stapledBlockKer_pos G F.continuous_wilsonPlaq a U V)]
  rfl

lemma integral_fibre (a t : ℝ) (V : Link4D Nc → G) (X : (Link4D Nf → G) → ℝ) :
    (∫ U, X U ∂fibreLaw F Nf a t V) =
      condFluctExpect G F.wilsonPlaq a t X V := by
  rw [fibreLaw, integral_tilted]
  simp_rw [exp_fibreExponent, smul_eq_mul, div_mul_eq_mul_div]
  rw [integral_div]
  rfl

lemma raw_fibre (a t : ℝ) (V : Link4D Nc → G) :
    raw (fibreLaw F Nf a t V) (plaqSum F.wilsonPlaq) = moment F Nf a t V := by
  funext n
  exact integral_fibre F a t V (fun U ↦ (plaqSum F.wilsonPlaq U)^n)

lemma fibre_mgf (a t u : ℝ) (V : Link4D Nc → G) :
    Real.log (∫ U, Real.exp (u * plaqSum F.wilsonPlaq U) ∂fibreLaw F Nf a t V) =
      fibreLog F Nf a (t+u) V - fibreLog F Nf a t V := by
  rw [fibreLaw, integral_exp_tilted _ (fun U ↦ u * plaqSum F.wilsonPlaq U)]
  have ha : (fibreExponent F (Nf := Nf) a t V + (fun U ↦ u * plaqSum F.wilsonPlaq U)) =
      fibreExponent F a (t+u) V := by
    funext U
    rw [Pi.add_apply, fibreExponent, fibreExponent]
    ring
  rw [ha]
  simp_rw [exp_fibreExponent]
  exact Real.log_div (coarseBoltzmann4D_stapled_pos G (Nf := Nf)
    F.continuous_wilsonPlaq a (t+u) V).ne' (coarseBoltzmann4D_stapled_pos G
      (Nf := Nf) F.continuous_wilsonPlaq a t V).ne'

lemma continuous_fibreLog (a t : ℝ) :
    Continuous (fibreLog F Nf (Nc := Nc) a t) :=
  (CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G (continuous_stapledBlockKer G
    (Nf := Nf) (Nc := Nc) F.continuous_wilsonPlaq a) F.continuous_wilsonPlaq t).log
    (fun V ↦ (coarseBoltzmann4D_stapled_pos G F.continuous_wilsonPlaq a t V).ne')

lemma continuous_moment (a t : ℝ) (n : ℕ) :
    Continuous fun V : Link4D Nc → G ↦ moment F Nf a t V n :=
  continuous_condFluctExpect G (Nf := Nf) F.continuous_wilsonPlaq a t
    ((continuous_plaqSum F.continuous_wilsonPlaq).pow n)

lemma moment_one (a t : ℝ) (V : Link4D Nc → G) :
    moment F Nf a t V 1 = ∫ U, plaqSum F.wilsonPlaq U ∂fibreLaw F Nf a t V := by
  rw [← raw_fibre, raw]
  simp only [pow_one]

lemma abs_moment_one (a t : ℝ) (V : Link4D Nc → G) :
    |moment F Nf a t V 1| ≤ amplitude d Nf := by
  rw [moment_one, ← Real.norm_eq_abs]
  simpa using (norm_integral_le_of_norm_le
    (integrable_const (μ := fibreLaw F Nf a t V) (amplitude d Nf))
    (Filter.Eventually.of_forall fun U ↦ show ‖plaqSum F.wilsonPlaq U‖ ≤ amplitude d Nf by
      rw [Real.norm_eq_abs]; exact plaq_le F U))

/-- Forward direction. EOLJ2d is applied to the conditional law at t. -/
theorem fibre_lower {β : ℝ} (hβ : 0 < β) (a t u : ℝ) (V : Link4D Nc → G) :
    u * moment F Nf a t V 1 + momentGain (moment F Nf a t V) u ≤
      fibreLog F Nf a (t+u) V - fibreLog F Nf a t V := by
  have hc := continuous_plaqSum (N := Nf) F.continuous_wilsonPlaq
  have h := replica_lower (μ := fibreLaw F Nf a t V) hβ hc u
  rw [gain_eq_moments hc, raw_fibre, fibre_mgf, ← moment_one] at h
  exact h

/-- Reverse direction. The same correction is subtracted at t + u. -/
theorem fibre_upper {β : ℝ} (hβ : 0 < β) (a t u : ℝ) (V : Link4D Nc → G) :
    fibreLog F Nf a (t+u) V - fibreLog F Nf a t V ≤
      u * moment F Nf a (t+u) V 1 - momentGain (moment F Nf a (t+u) V) u := by
  have h := fibre_lower F (Nf := Nf) hβ a (t+u) (-u) V
  rw [add_neg_cancel_right, show momentGain (moment F Nf a (t+u) V) (-u) =
    momentGain (moment F Nf a (t+u) V) u by simp [momentGain, show (-u)^4 = u^4 by ring]] at h
  linarith

#print axioms fibre_lower
#print axioms fibre_upper
#print axioms abs_moment_one
end
end Aperanton.SparseResponse

/-! ## The Wilson expectation restricted to the same sparse event at all nodes -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.Klitys Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D
open Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D
open Aperanton.TiltCurvatureCovarianceCancellationAndZeroTiltSlope4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.MultiscaleUVRGBlockPolymerEngine4D

namespace Aperanton.SparseResponse
noncomputable section
variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {d : ℕ}
variable (F : FaithfulGaugeCarrier G d)

open Aperanton.SparseWilson

lemma sparseMean_mono_add {ε b δ r : ℝ} {k : ℕ}
    (he : escape F ε b (radius ε b) k Nc ≤ δ) (hd : δ ≤ 1 / 2)
    {X Y : (Link4D Nc → G) → ℝ} (hx : Continuous X) (hy : Continuous Y)
    (hxy : ∀ V ∈ sparse F ε (radius ε b) k Nc, X V ≤ Y V + r) :
    sparseMean F ε b k X ≤ sparseMean F ε b k Y + r := by
  let W := wilsonBoltzmann4D F.wilsonPlaq b (N := Nc)
  let E := sparse F ε (radius ε b) k Nc
  let μ := linkHaar4D G Nc
  have hz := (log_sparseZ F he hd).1
  have hw : Continuous W := continuous_wilsonBoltzmann4D G F.continuous_wilsonPlaq b
  have hx' : IntegrableOn (fun V ↦ W V * X V) E μ :=
    (integrable_continuous_linkHaar4D G (hw.mul hx)).integrableOn
  have hy' : IntegrableOn (fun V ↦ W V * Y V) E μ :=
    (integrable_continuous_linkHaar4D G (hw.mul hy)).integrableOn
  have hr' : IntegrableOn (fun V ↦ W V * r) E μ :=
    (integrable_continuous_linkHaar4D G (hw.mul continuous_const)).integrableOn
  have hi : (∫ V in E, W V * X V ∂μ) ≤
      ∫ V in E, W V * Y V + W V * r ∂μ := by
    refine setIntegral_mono_on hx' (hy'.add hr') (sparse_meas F ε _ k) ?_
    intro V hV
    change W V * X V ≤ W V * Y V + W V * r
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hxy V hV) (Real.exp_pos _).le
  rw [integral_add hy' hr', integral_mul_const] at hi
  unfold sparseMean
  rw [div_le_iff₀ hz, add_mul, div_mul_cancel₀ _ hz.ne', mul_comm r]
  exact hi

/-- The cost of deleting the exceptional configurations is paid once on
the true response. Consequently it is independent of the mesh size. -/
theorem sparse_encloses {ε b δ A w : ℝ} {k : ℕ}
    (he : escape F ε b (radius ε b) k Nc ≤ δ) (hd : δ ≤ 1 / 2)
    {X P Q : (Link4D Nc → G) → ℝ}
    (hx : Continuous X) (hp : Continuous P) (hq : Continuous Q)
    (ha : 0 ≤ A) (hxA : ∀ V, |X V| ≤ A)
    (hi : ∀ V ∈ sparse F ε (radius ε b) k Nc, P V ≤ X V ∧ X V ≤ Q V)
    (hw : ∀ V ∈ sparse F ε (radius ε b) k Nc, Q V - P V ≤ w) :
    sparseMean F ε b k P - 2*A*δ ≤ ymExpect4D G F.wilsonPlaq b Nc X ∧
    ymExpect4D G F.wilsonPlaq b Nc X ≤ sparseMean F ε b k Q + 2*A*δ ∧
    sparseMean F ε b k Q - sparseMean F ε b k P ≤ w := by
  have h0 := abs_le.mp (mean_bound F he hd hx ha hxA).2
  have hl := sparseMean_mono_add F (r := 0) he hd hp hx (fun V hv ↦ by
    rw [add_zero]; exact (hi V hv).1)
  have hu := sparseMean_mono_add F (r := 0) he hd hx hq (fun V hv ↦ by
    rw [add_zero]; exact (hi V hv).2)
  have hdiff := sparseMean_mono_add F (r := w) he hd hq hp (fun V hv ↦ by
    linarith [hw V hv])
  exact ⟨by linarith, by linarith, by linarith⟩

def response (Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] (a y h : ℝ) (V : Link4D Nc → G) :=
  fibreLog F Nf a (y+h) V - fibreLog F Nf a y V

def lo (Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] (a y h : ℝ) (n : ℕ) (V : Link4D Nc → G) :=
  lower (fun t ↦ moment F Nf a t V) y h n

def hi (Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] (a y h : ℝ) (n : ℕ) (V : Link4D Nc → G) :=
  upper (fun t ↦ moment F Nf a t V) y h n

/-- Exact fine law on each coarse field. The sparse set is imposed only
on the outer expectation with the unshifted Wilson weight. -/
theorem sparse_fibre {ε y δ B : ℝ} {k n : ℕ} (hy : 0 < y) (hn : 0 < n)
    (he : escape F ε y (radius ε y) k Nc ≤ δ) (hd : δ ≤ 1 / 2)
    (hB : amplitude d Nf ≤ B) (a h : ℝ) :
    sparseMean F (N := Nc) ε y k (lo F Nf a y h n) - 2*(|h| * B)*δ ≤
      ymExpect4D G F.wilsonPlaq y Nc (response F Nf a y h) ∧
    ymExpect4D G F.wilsonPlaq y Nc (response F Nf a y h) ≤
      sparseMean F (N := Nc) ε y k (hi F Nf a y h n) + 2*(|h| * B)*δ ∧
    sparseMean F (N := Nc) ε y k (hi F Nf a y h n) -
      sparseMean F (N := Nc) ε y k (lo F Nf a y h n) ≤ 2*|h/n| * B := by
  let m := fun (V : Link4D Nc → G) (t : ℝ) ↦ moment F Nf a t V
  have hm : ∀ t j, Continuous (fun V ↦ m V t j) := continuous_moment F a
  have hc : Continuous (response F Nf (Nc := Nc) a y h) :=
    (continuous_fibreLog F a (y+h)).sub (continuous_fibreLog F a y)
  refine sparse_encloses F he hd hc (continuous_lower hm y h n)
    (continuous_upper hm y h n)
    (mul_nonneg (abs_nonneg h) ((amplitude_nn _ _).trans hB)) ?_ ?_ ?_
  · intro V
    exact mesh_abs (fun t ↦ fibreLog F Nf a t V) (m V) y h
      (fun t ↦ (abs_moment_one F a t V).trans hB)
      (fun t u ↦ fibre_lower F hy a t u V) (fun t u ↦ fibre_upper F hy a t u V)
  · intro V _
    exact mesh_encloses (fun t ↦ fibreLog F Nf a t V) (m V) y h hn
      (fun t u ↦ fibre_lower F hy a t u V) (fun t u ↦ fibre_upper F hy a t u V)
  · intro V _
    exact mesh_width (m V) y h hn (fun t ↦ (abs_moment_one F a t V).trans hB)

#print axioms sparse_encloses
#print axioms sparse_fibre
end
end Aperanton.SparseResponse

/-!
## MUV6f and the signed conditional increment

Inside each coarse expectation the action added in the Caswell–Jones
term cancels the action subtracted in the dressing. This identity uses
both terms at their actual coefficients. The comparison below keeps the
signed combination intact through the sparse restriction.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.Klitys Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D
open Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D
open Aperanton.TiltCurvatureCovarianceCancellationAndZeroTiltSlope4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.MultiscaleUVRGBlockPolymerEngine4D

namespace Aperanton.SparseResponse
noncomputable section
variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {d : ℕ}
variable (F : FaithfulGaugeCarrier G d)

open Aperanton.SparseWilson

local instance nzTwoMul (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

def dress (a y : ℝ) (L : ℕ) [NeZero L] :=
  2 * ymExpect4D G F.wilsonPlaq y (boxHalf4D L)
        (fun V ↦ ∫ β' in y..(y + caswellJonesDyadicIncrement F y),
          (condFluctExpect G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L)
            F.wilsonPlaq a β' (plaqSum F.wilsonPlaq) V - plaqSum F.wilsonPlaq V)) -
    ymExpect4D G F.wilsonPlaq y (boxFull4D L)
      (fun W ↦ ∫ β' in y..(y + caswellJonesDyadicIncrement F y),
        (condFluctExpect G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L)
          F.wilsonPlaq a β' (plaqSum F.wilsonPlaq) W - plaqSum F.wilsonPlaq W))

def shift (a y : ℝ) (L : ℕ) [NeZero L] :=
  caswellJonesDyadicIncrement F y * Klitys.defectSlope F.wilsonPlaq y L + dress F a y L

lemma muv6f (a y : ℝ) (L : ℕ) [NeZero L] :
    tiltSlope G F.wilsonPlaq a (carrierTwoLoopStep F y) y L 0 =
      tiltSlope G F.wilsonPlaq a y y L 0 + shift F a y L := by
  rw [tiltSlope_zero_twoLoopStep_eq_sameCoupling_add_defectSlope_add_condFluctDress, add_assoc]
  rfl

lemma rem_as_log (a t b : ℝ) (V : Link4D Nc → G) :
    polymerRem G (stapledBlockKer G (Nf := Nf) F.wilsonPlaq a) F.wilsonPlaq t b V =
      fibreLog F Nf a t V - b * plaqSum F.wilsonPlaq V := by
  rw [polymerRem, decoration, wilsonBoltzmann4D_eq_exp_plaqSum,
    Real.log_div (coarseBoltzmann4D_stapled_pos G F.continuous_wilsonPlaq a t V).ne'
      (Real.exp_pos _).ne', Real.log_exp]
  rfl

lemma ym_response (a y h : ℝ) :
    ymExpect4D G F.wilsonPlaq y Nc (response F Nf a y h) =
      ymExpect4D G F.wilsonPlaq y Nc
        (polymerRem G (stapledBlockKer G (Nf := Nf) F.wilsonPlaq a)
          F.wilsonPlaq (y+h) y) -
      ymExpect4D G F.wilsonPlaq y Nc
        (polymerRem G (stapledBlockKer G (Nf := Nf) F.wilsonPlaq a) F.wilsonPlaq y y) := by
  rw [← WilsonTimeSymmetries4D.ymExpect4D_sub G F.continuous_wilsonPlaq y Nc
    (exp_polymerRem_stapled G F.continuous_wilsonPlaq a (y+h) y).1
    (exp_polymerRem_stapled G F.continuous_wilsonPlaq a y y).1]
  congr 1
  funext V
  rw [rem_as_log, rem_as_log, response]
  ring

/-- The signed slope and dressing together equal a difference of true
fibre log ratios. No first order expansion of either term is taken. -/
theorem shift_eq_signed_response (a y : ℝ) (L : ℕ) [NeZero L] :
    shift F a y L =
      2 * ymExpect4D G F.wilsonPlaq y (boxHalf4D L)
        (response F (boxHalf4D (2*L)) a y (caswellJonesDyadicIncrement F y)) -
      ymExpect4D G F.wilsonPlaq y (boxFull4D L)
        (response F (boxFull4D (2*L)) a y (caswellJonesDyadicIncrement F y)) := by
  have hs := F.continuous_wilsonPlaq
  have h := muv6f F a y L
  rw [carrierTwoLoopStep_eq_add_caswellJonesDyadicIncrement,
    (tiltSlope_zero_and_twoSided_bounds_of_tiltCurvature hs a _ y L).1,
    (tiltSlope_zero_and_twoSided_bounds_of_tiltCurvature hs a y y L).1] at h
  rw [ym_response, ym_response]
  unfold remHalf remFull at h
  linarith only [h]

def signedLow (ε : ℝ) (k : ℕ) (a y : ℝ) (L n : ℕ) [NeZero L] :=
  2 * sparseMean F (N := boxHalf4D L) ε y k
    (lo F (boxHalf4D (2*L)) a y (caswellJonesDyadicIncrement F y) n) -
  sparseMean F (N := boxFull4D L) ε y k
    (hi F (boxFull4D (2*L)) a y (caswellJonesDyadicIncrement F y) n)

def signedHigh (ε : ℝ) (k : ℕ) (a y : ℝ) (L n : ℕ) [NeZero L] :=
  2 * sparseMean F (N := boxHalf4D L) ε y k
    (hi F (boxHalf4D (2*L)) a y (caswellJonesDyadicIncrement F y) n) -
  sparseMean F (N := boxFull4D L) ε y k
    (lo F (boxFull4D (2*L)) a y (caswellJonesDyadicIncrement F y) n)

lemma signed_arithmetic {x y x₁ x₂ y₁ y₂ c w : ℝ}
    (hx : x₁ - 2 * c ≤ x ∧ x ≤ x₂ + 2 * c ∧ x₂ - x₁ ≤ w)
    (hy : y₁ - 2 * c ≤ y ∧ y ≤ y₂ + 2 * c ∧ y₂ - y₁ ≤ w) :
    2*x₁ - y₂ - 6*c ≤ 2*x - y ∧ 2*x - y ≤ 2*x₂ - y₁ + 6*c ∧
    2*x₂ - y₁ - (2*x₁ - y₂) ≤ 3*w := by
  rcases hx with ⟨h1, h2, h3⟩
  rcases hy with ⟨h4, h5, h6⟩
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Both signs hold on the same two sparse events. Sharpness a is arbitrary.
The two exchange corrections in the upper estimate both have negative sign. -/
theorem signed_muv6f {ε y δ B : ℝ} {L k n : ℕ} [NeZero L] (hy : 0 < y) (hn : 0 < n)
    (eh : escape F ε y (radius ε y) k (boxHalf4D L) ≤ δ)
    (ef : escape F ε y (radius ε y) k (boxFull4D L) ≤ δ) (hd : δ ≤ 1 / 2)
    (bh : amplitude d (boxHalf4D (2 * L)) ≤ B)
    (bf : amplitude d (boxFull4D (2 * L)) ≤ B) (a : ℝ) :
    let u := caswellJonesDyadicIncrement F y
    signedLow F ε k a y L n - 6*(|u| * B*δ) ≤ shift F a y L ∧
    shift F a y L ≤ signedHigh F ε k a y L n + 6*(|u| * B*δ) ∧
    signedHigh F ε k a y L n - signedLow F ε k a y L n ≤ 3*(2*|u/n| * B) := by
  intro u
  rw [shift_eq_signed_response]
  have hh := sparse_fibre F hy hn eh hd bh a u
  have hf := sparse_fibre F hy hn ef hd bf a u
  simp only [mul_assoc 2 (|u| * B) δ] at hh hf
  exact signed_arithmetic hh hf

#print axioms muv6f
#print axioms shift_eq_signed_response
#print axioms signed_muv6f
end
end Aperanton.SparseResponse

/-! ## Dyadic localization on a fixed sparse set for the full forward coupling interval -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.Klitys Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D
open Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D
open Aperanton.TiltCurvatureCovarianceCancellationAndZeroTiltSlope4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.MultiscaleUVRGBlockPolymerEngine4D

namespace Aperanton.SparseResponse
noncomputable section
variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {d : ℕ}
variable (F : FaithfulGaugeCarrier G d)

open Aperanton.SparseWilson

local instance nzTwoMulI (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

open Aperanton.Stride5OneLoopResetAndLocalCubePeierlsDischarge4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D
open Aperanton.UnifiedColdRouteAtTheWilsonComparison4D
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.SignedWilson

open Aperanton.DefectSlopeLocalShift4D

lemma box_cards (L : ℕ) [NeZero L] :
    Fintype.card (Site4D (boxHalf4D L)) ≤ (2*L)^4 ∧
    Fintype.card (Site4D (boxFull4D L)) ≤ (2*L)^4 := by
  rw [card_site4D_half, card_site4D_full, mul_pow (2:ℕ) L 4]
  exact ⟨Nat.mul_le_mul_right _ (by decide), le_rfl⟩

lemma amplitude_scale {j M : ℕ} (d : ℕ)
    (hv : Fintype.card (Site4D Nc) ≤ (2 * (2 ^ j * M)) ^ 4) :
    amplitude d Nc ≤ actionScale d M j := by
  rw [card_site4D] at hv
  have hv' : (∏ μ : Fin 4, (Nc μ : ℝ)) ≤ (2 * (2^j * (M:ℝ)))^4 := by exact_mod_cast hv
  unfold amplitude
  calc
    _ ≤ 6 * (2 * (2^j * (M:ℝ)))^4 * d := by gcongr
    _ ≤ actionScale d M j := by
      unfold actionScale
      rw [add_mul]
      apply le_add_of_nonneg_of_le (by positivity)
      exact le_of_eq (by ring)

lemma fine_scales (d M j : ℕ) [NeZero M] :
    amplitude d (boxHalf4D (2*(2^j*M))) ≤ 16 * actionScale d M j ∧
    amplitude d (boxFull4D (2*(2^j*M))) ≤ 16 * actionScale d M j := by
  rw [show 2*(2^j*M) = 2^(j+1)*M by ring,
    show 16 * actionScale d M j = actionScale d M (j+1) by unfold actionScale; ring]
  obtain ⟨hh,hf⟩ := box_cards (2^(j+1)*M)
  exact ⟨amplitude_scale d hh, amplitude_scale d hf⟩

/-- Freeze the radius at y. The Peierls bound for this very event can
only decrease as the integration parameter t increases. -/
theorem fixed_escape {j M : ℕ} {s ε y t q : ℝ}
    (m : Fin 4 → ℕ) (hN : ∀ μ, Nc μ = 2 * m μ)
    (hv : Fintype.card (Site4D Nc) ≤ (2 * (2 ^ j * M)) ^ 4)
    (hε : 0 < ε) (hs : 0 < s) (hβ : slrpPeierlsBetaMin d ε 1 ≤ y)
    (hy : s * j ≤ y) (ht : y ≤ t) :
    escape F ε t (radius ε y) (cap ε s q) Nc ≤ bound M (cap ε s q) q j := by
  let k := cap ε s q
  have hv' : (Fintype.card (Site4D Nc) : ℝ) ≤ (2 * ((2^j * M : ℕ):ℝ))^4 :=
    by exact_mod_cast hv
  refine (escape_le F m hN hε (hβ.trans ht) (radius ε y) k).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (show -(ε/48 * t * (k:ℝ)) ≤ -(ε/48 * y * (k:ℝ)) by
      exact neg_le_neg (by gcongr))) (by positivity)) ?_
  rw [mul_assoc]
  apply le_trans (mul_le_mul hv' (local_count_paid hε ((by positivity : 0 ≤ s*j).trans hy) k)
    (by positivity) (by positivity))
  rw [← mul_assoc]
  exact volume_paid hε (cap_spec hε hs) hy

theorem eventually_fixed_escape (M : ℕ) [NeZero M] {ε s q : ℝ}
    (hε : 0 < ε) (hs : 0 < s) (hq : 0 < q) :
    let k := cap ε s q
    ∀ᶠ j : ℕ in atTop, bound M k q j ≤ 1/2 ∧
      ∀ y t : ℝ, s*j ≤ y → y ≤ t →
        escape F ε t (radius ε y) k (boxHalf4D (2^j*M)) ≤ bound M k q j ∧
        escape F ε t (radius ε y) k (boxFull4D (2^j*M)) ≤ bound M k q j := by
  intro k
  filter_upwards [eventually_ge_atTop 1,
    (grows hs).eventually (eventually_ge_atTop (slrpPeierlsBetaMin d ε 1)),
    (bound_summable M k hq).tendsto_atTop_zero.eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with j hj hb hd
  refine ⟨hd.le, ?_⟩
  intro y t hy ht
  have hβ : slrpPeierlsBetaMin d ε 1 ≤ y := hb.trans hy
  have hev : ∃ i, 2^j*M = 2*i := by
    cases j with
    | zero => omega
    | succ i => exact ⟨2^i*M, by ring⟩
  obtain ⟨i,hi⟩ := hev
  have hf : ∀ μ, boxFull4D (2^j*M) μ = 2 * (2^j*M) := by intro μ; fin_cases μ <;> rfl
  have hh : ∀ μ, boxHalf4D (2^j*M) μ = 2 * boxHalf4D i μ := by
    intro μ
    rw [hi]
    fin_cases μ <;> rfl
  obtain ⟨vh,vf⟩ := box_cards (2^j*M)
  exact ⟨fixed_escape F (boxHalf4D i) hh vh hε hs hβ hy ht,
    fixed_escape F (fun _ ↦ 2^j*M) hf vf hε hs hβ hy ht⟩

lemma increment_range {y : ℝ} (hy : 4 * faithfulOneLoopSlope F ≤ y) :
    0 < caswellJonesDyadicIncrement F y ∧
    |caswellJonesDyadicIncrement F y| ≤ 2 * faithfulOneLoopSlope F := by
  have he : stepSize F y = caswellJonesDyadicIncrement F y := by
    rw [stepSize, carrierTwoLoopStep_eq_add_caswellJonesDyadicIncrement]
    ring
  rw [← he, abs_of_pos (step_range F hy).1]
  exact ⟨(step_range F hy).1, step_upper F hy⟩

#print axioms eventually_fixed_escape
end
end Aperanton.SparseResponse

/-! ## Summable accuracy on the actual Caswell–Jones orbit -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.Klitys Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D
open Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D
open Aperanton.TiltCurvatureCovarianceCancellationAndZeroTiltSlope4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.MultiscaleUVRGBlockPolymerEngine4D

namespace Aperanton.SparseResponse
noncomputable section
variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {d : ℕ}
variable (F : FaithfulGaugeCarrier G d)

open Aperanton.SparseWilson

local instance nzTwoMulO (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

open Aperanton.Stride5OneLoopResetAndLocalCubePeierlsDischarge4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D
open Aperanton.UnifiedColdRouteAtTheWilsonComparison4D
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.SignedWilson

def shiftError (d M k : ℕ) (q c : ℝ) (j : ℕ) :=
  3 * bound M k q j + (192*c) * responseBound d M k q j

theorem shiftError_summable (d M k : ℕ) (c : ℝ) {q : ℝ} (hq : 0 < q) :
    Summable (shiftError d M k q c) :=
  ((bound_summable M k hq).mul_left 3).add ((response_summable d M k hq).mul_left (192*c))

def count (M k : ℕ) (q y : ℝ) (j : ℕ) :=
  subdivisions (16 * actionScale d M j) (caswellJonesDyadicIncrement F y) (bound M k q j)

def estimate (M : ℕ) [NeZero M] (k : ℕ) (ε q a y : ℝ) (j : ℕ) :=
  signedHigh F ε k a y (2^j*M) (count F M k q y j)

lemma charge_le {u c : ℝ} (hc : 0 < c) (hu : |u| ≤ 2 * c)
    (d M k : ℕ) (q : ℝ) (j : ℕ) :
    6 * (|u| * (16 * actionScale d M j) * bound M k (rate q) j) ≤
      (192*c) * responseBound d M k q j := by
  have h1 := scale_one d M j
  have hs : 0 ≤ actionScale d M j := zero_le_one.trans h1
  have h2 : actionScale d M j ≤ 18 * (actionScale d M j)^2 := by nlinarith
  have h3 := bound_nn M k (rate q) j
  unfold responseBound
  calc
    _ ≤ 6 * (2*c * (16 * actionScale d M j) * bound M k (rate q) j) := by gcongr
    _ = 192*c * (actionScale d M j * bound M k (rate q) j) := by ring
    _ ≤ _ := by gcongr

lemma bound_pos (M : ℕ) [NeZero M] (k : ℕ) (q : ℝ) (j : ℕ) : 0 < bound M k q j := by
  have := NeZero.pos M
  unfold bound
  positivity

theorem eventual_muv6f (M : ℕ) [NeZero M] {ε s q : ℝ}
    (hε : 0 < ε) (hs : 0 < s) (hq : 0 < q) :
    let k := cap ε s (rate q)
    let err := shiftError d M k q (faithfulOneLoopSlope F)
    Summable err ∧ ∀ᶠ j : ℕ in atTop, ∀ a y : ℝ, s*j ≤ y →
      |shift F a y (2^j*M) - estimate F M k ε q a y j| ≤ err j := by
  intro k err
  refine ⟨shiftError_summable d M k _ hq, ?_⟩
  have hr : 0 < rate q := add_pos hq (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
  have hc := ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos F
  filter_upwards [eventually_fixed_escape F M hε hs hr,
    (grows hs).eventually (eventually_ge_atTop (4 * faithfulOneLoopSlope F))] with j hj hy0
  intro a y hy
  have hy4 : 4 * faithfulOneLoopSlope F ≤ y := hy0.trans hy
  have hy' : 0 < y := by linarith
  obtain ⟨eh,ef⟩ := hj.2 y y hy le_rfl
  obtain ⟨bh,bf⟩ := fine_scales d M j
  let n := count F M k q y j
  have hn : 0 < n := subdivisions_pos _ _ _
  let u := caswellJonesDyadicIncrement F y
  obtain ⟨hl,hu,hw⟩ := signed_muv6f F hy' hn eh ef hj.1 bh bf a
  have hm : 2 * |u / (n:ℝ)| * (16 * actionScale d M j) ≤ bound M k q j :=
    subdivisions_le _ _ (bound_pos M k q j)
  have hw' := hw.trans (mul_le_mul_of_nonneg_left hm (by norm_num))
  have hcharge := charge_le hc (increment_range F hy4).2 d M k q j
  change |shift F a y (2^j*M) - signedHigh F ε k a y (2^j*M) n| ≤
    3 * bound M k q j + (192*faithfulOneLoopSlope F) * responseBound d M k q j
  have hb := bound_nn M k q j
  rw [abs_le]
  constructor <;> linarith only [hl,hu,hw',hcharge,hb]

/-- Errors are absolutely summable for every sharpness sequence, on the
unrestricted Wilson measure and the given two-loop orbit. -/
theorem orbit_muv6f (M : ℕ) [NeZero M] (a : ℕ → ℝ) {x ε q : ℝ}
    (hx : 0 < x) (hε : 0 < ε) (hq : 0 < q) :
    let c := faithfulOneLoopSlope F
    let y := twoLoopOrbit c x
    let k := cap ε (c * Real.log 2) (rate q)
    Summable fun j : ℕ ↦
      |(tiltSlope G F.wilsonPlaq (a j) (carrierTwoLoopStep F (y j)) (y j) (2^j*M) 0 -
        tiltSlope G F.wilsonPlaq (a j) (y j) (y j) (2^j*M) 0) -
          estimate F M k ε q (a j) (y j) j| := by
  intro c y k
  have hc : 0 < c := ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos F
  have hs : 0 < c * Real.log 2 := mul_pos hc (Real.log_pos (by norm_num))
  have hy (j : ℕ) : c * Real.log 2 * (j : ℝ) ≤ y j := by
    rw [mul_comm]
    exact (le_add_of_nonneg_left hx.le).trans (twoLoopOrbit_ge_linear hc hx j)
  obtain ⟨hsum,hev⟩ := eventual_muv6f F M hε hs hq
  apply Summable.of_norm_bounded_eventually_nat hsum
  filter_upwards [hev] with j hj
  rw [Real.norm_eq_abs, abs_abs, muv6f, add_sub_cancel_left]
  exact hj (a j) (y j) (hy j)

#print axioms eventual_muv6f
#print axioms orbit_muv6f
end
end Aperanton.SparseResponse

/-! ## Exponential paths for a finite reference measure, including Haar measure restricted to a
sparse set -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Filter Set Topology MeasureTheory
namespace Aperanton.SparseResponse
noncomputable section

variable {E : Type*} [TopologicalSpace E] [CompactSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] (ν : MeasureTheory.Measure E) [IsFiniteMeasure ν] [NeZero ν]

def pathLog (X : E → ℝ) (t : ℝ) := Real.log (∫ x, Real.exp (t * X x) ∂ν)

def pathMoment (X : E → ℝ) (t : ℝ) :=
  raw (ν.tilted fun x ↦ t * X x) X

lemma path_int {X : E → ℝ} (hx : Continuous X) (t : ℝ) :
    Integrable (fun x ↦ Real.exp (t * X x)) ν :=
  (Real.continuous_exp.comp (continuous_const.mul hx)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma path_forward {X : E → ℝ} (hx : Continuous X) {β : ℝ} (hβ : 0 < β) (t u : ℝ) :
    u * pathMoment ν X t 1 + momentGain (pathMoment ν X t) u ≤
      pathLog ν X (t+u) - pathLog ν X t := by
  let μ := ν.tilted fun x ↦ t * X x
  have : IsProbabilityMeasure μ := isProbabilityMeasure_tilted (path_int ν hx t)
  have h := replica_lower (μ := μ) hβ hx u
  have hm : (∫ x, X x ∂μ) = pathMoment ν X t 1 := by
    simp only [pathMoment, raw, pow_one, μ]
  rw [hm, gain_eq_moments hx] at h
  have he : (∫ x, Real.exp (u * X x) ∂μ) =
      (∫ x, Real.exp ((t+u)*X x) ∂ν) / ∫ x, Real.exp (t*X x) ∂ν := by
    unfold μ
    rw [integral_exp_tilted _ (fun x ↦ u * X x)]
    simp only [Pi.add_apply, add_mul]
  rw [he, Real.log_div (integral_exp_pos (path_int ν hx (t+u))).ne'
    (integral_exp_pos (path_int ν hx t)).ne'] at h
  exact h

lemma path_backward {X : E → ℝ} (hx : Continuous X) {β : ℝ} (hβ : 0 < β) (t u : ℝ) :
    pathLog ν X (t+u) - pathLog ν X t ≤
      u * pathMoment ν X (t+u) 1 - momentGain (pathMoment ν X (t+u)) u := by
  have h := path_forward ν hx hβ (t+u) (-u)
  rw [add_neg_cancel_right, show momentGain (pathMoment ν X (t+u)) (-u) =
    momentGain (pathMoment ν X (t+u)) u by simp [momentGain, show (-u)^4 = u^4 by ring]] at h
  linarith

lemma path_one_le {X : E → ℝ} (hx : Continuous X) {B : ℝ} (hb : ∀ x, |X x| ≤ B)
    (t : ℝ) : |pathMoment ν X t 1| ≤ B := by
  let μ := ν.tilted fun x ↦ t * X x
  have : IsProbabilityMeasure μ := isProbabilityMeasure_tilted (path_int ν hx t)
  simp only [pathMoment, raw, pow_one]
  rw [← Real.norm_eq_abs]
  simpa using (norm_integral_le_of_norm_le (integrable_const (μ := μ) B)
    (Filter.Eventually.of_forall fun x ↦ show ‖X x‖ ≤ B by rw [Real.norm_eq_abs]; exact hb x))

theorem path_mesh {X : E → ℝ} (hx : Continuous X) {β : ℝ} (hβ : 0 < β)
    {B : ℝ} (hb : ∀ x, |X x| ≤ B) (y h : ℝ) {n : ℕ} (hn : 0 < n) :
    lower (pathMoment ν X) y h n ≤ pathLog ν X (y+h) - pathLog ν X y ∧
    pathLog ν X (y+h) - pathLog ν X y ≤ upper (pathMoment ν X) y h n ∧
    upper (pathMoment ν X) y h n - lower (pathMoment ν X) y h n ≤ 2 * |h/n| * B := by
  have he := mesh_encloses (pathLog ν X) (pathMoment ν X) y h hn
    (path_forward ν hx hβ) (path_backward ν hx hβ)
  exact ⟨he.1,he.2,mesh_width _ y h hn (path_one_le ν hx hb)⟩

/-- When the substep resolves the amplitude, each exchange correction
has a nonnegative variance floor with an explicit coefficient. -/
theorem path_variance_gain {X : E → ℝ} (hx : Continuous X) {B u : ℝ}
    (hb : ∀ x, |X x| ≤ B) (hu : |u| * B ≤ 1) (t : ℝ) :
    (5/24:ℝ) * u^2 * (pathMoment ν X t 2 - (pathMoment ν X t 1)^2) ≤
      momentGain (pathMoment ν X t) u := by
  let μ := ν.tilted fun x ↦ t * X x
  have : IsProbabilityMeasure μ := isProbabilityMeasure_tilted (path_int ν hx t)
  have h := gain_lower (μ := μ) (h := u) hx (fun x ↦ by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hb x) (abs_nonneg u)).trans hu)
  rw [gain_eq_moments hx, replica_two hx, secondDiff] at h
  change (5/24:ℝ) * u^2 * (raw μ X 2 - (raw μ X 1)^2) ≤ momentGain (raw μ X) u
  linarith only [h]

#print axioms path_mesh
#print axioms path_variance_gain
end
end Aperanton.SparseResponse

/-!
## MUV7 on a single sparse event

The reference Haar measure is restricted before tilting, so the partition
function is a genuine unnormalized path. Only the two endpoint partition
functions need estimates on discarded fields, regardless of the number
of substeps. Each of the four moments is a Wilson integral on this event.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.Klitys Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D
open Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D
open Aperanton.TiltCurvatureCovarianceCancellationAndZeroTiltSlope4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.MultiscaleUVRGBlockPolymerEngine4D

namespace Aperanton.SparseResponse
noncomputable section
variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {d : ℕ}
variable (F : FaithfulGaugeCarrier G d)

open Aperanton.SparseWilson

local instance nzTwoMulD (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

open Aperanton.Stride5OneLoopResetAndLocalCubePeierlsDischarge4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D
open Aperanton.UnifiedColdRouteAtTheWilsonComparison4D
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.SignedWilson

open Aperanton.ComparisonStepFromTheLogarithmsOfTheTwoTotals4D

def frozen (ε : ℝ) (r k : ℕ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :=
  (linkHaar4D G N).restrict (sparse F ε r k N)

def sparseMoments (ε : ℝ) (r k : ℕ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :=
  pathMoment (frozen F ε r k N) (plaqSum F.wilsonPlaq)

lemma moments_are_integrals (ε : ℝ) (r k : ℕ) (t : ℝ) (j : ℕ) :
    sparseMoments F ε r k Nc t j =
      (∫ U in sparse F ε r k Nc, wilsonBoltzmann4D F.wilsonPlaq t U *
        (plaqSum F.wilsonPlaq U)^j ∂(linkHaar4D G Nc)) /
      ∫ U in sparse F ε r k Nc, wilsonBoltzmann4D F.wilsonPlaq t U ∂(linkHaar4D G Nc) := by
  unfold sparseMoments pathMoment raw
  rw [integral_tilted]
  simp_rw [smul_eq_mul, div_mul_eq_mul_div]
  rw [integral_div]
  rfl

lemma frozen_partition (ε t : ℝ) (r k : ℕ) :
    (∫ U, wilsonBoltzmann4D F.wilsonPlaq t U ∂frozen F ε r k Nc) =
      (1 - escape F ε t r k Nc) * wilsonPartition4D G F.wilsonPlaq t Nc := by
  let D := sparse F ε r k Nc
  let W := wilsonBoltzmann4D F.wilsonPlaq t (N := Nc)
  have hw : Integrable W (linkHaar4D G Nc) :=
    integrable_continuous_linkHaar4D G (continuous_wilsonBoltzmann4D G F.continuous_wilsonPlaq t)
  have hz := wilsonPartition4D_pos G F.continuous_wilsonPlaq t Nc
  have hm : MeasurableSet D := sparse_meas F ε r k
  have he : (fun U ↦ W U * Dᶜ.indicator (fun _ ↦ (1:ℝ)) U) = Dᶜ.indicator W := by
    funext U; by_cases h : U ∈ Dᶜ <;> simp [h]
  change (∫ U in D, W U ∂(linkHaar4D G Nc)) =
    (1 - (∫ U, W U * Dᶜ.indicator (fun _ ↦ (1:ℝ)) U ∂(linkHaar4D G Nc)) /
    wilsonPartition4D G F.wilsonPlaq t Nc) * _
  rw [he, integral_indicator hm.compl, sub_mul, one_mul, div_mul_cancel₀ _ hz.ne']
  exact eq_sub_of_add_eq (integral_add_compl hm hw)

lemma frozen_cost {ε t δ : ℝ} {r k : ℕ} (he : escape F ε t r k Nc ≤ δ) (hd : δ ≤ 1 / 2) :
    NeZero (frozen F ε r k Nc) ∧
    pathLog (frozen F ε r k Nc) (plaqSum F.wilsonPlaq) t ≤
      Real.log (wilsonPartition4D G F.wilsonPlaq t Nc) ∧
    Real.log (wilsonPartition4D G F.wilsonPlaq t Nc) -
      pathLog (frozen F ε r k Nc) (plaqSum F.wilsonPlaq) t ≤ 2*δ := by
  let u := escape F ε t r k Nc
  have hu : 0 ≤ u := escape_nonneg F ε t r k
  have hu' : u ≤ δ := he
  have hz := wilsonPartition4D_pos G F.continuous_wilsonPlaq t Nc
  have hp : 0 < 1-u := by linarith
  have heq : pathLog (frozen F ε r k Nc) (plaqSum F.wilsonPlaq) t =
      Real.log (1-u) + Real.log (wilsonPartition4D G F.wilsonPlaq t Nc) := by
    change Real.log (∫ U, wilsonBoltzmann4D F.wilsonPlaq t U ∂frozen F ε r k Nc) = _
    rw [frozen_partition, Real.log_mul hp.ne' hz.ne']
  rw [heq]
  refine ⟨⟨?_⟩, add_le_of_nonpos_left (Real.log_nonpos hp.le (by linarith)), ?_⟩
  · intro h0
    have h := frozen_partition F (Nc := Nc) ε t r k
    rw [h0, integral_zero_measure] at h
    exact (mul_pos hp hz).ne h
  · have hi : (1-u)⁻¹ ≤ 1+2*δ := by
      rw [inv_le_iff_one_le_mul₀ hp]
      nlinarith [mul_nonneg (sub_nonneg.mpr hu') (hu.trans hu'),
        mul_nonneg (hu.trans hu') (show 0 ≤ 1-2*δ by linarith)]
    linarith [Real.one_sub_inv_le_log_of_pos hp]

theorem frozen_box {ε y h δ B : ℝ} {r k n : ℕ} (hy : 0 < y) (hn : 0 < n)
    (h0 : escape F ε y r k Nc ≤ δ) (h1 : escape F ε (y + h) r k Nc ≤ δ)
    (hd : δ ≤ 1 / 2) (hb : amplitude d Nc ≤ B) :
    let m := sparseMoments F ε r k Nc
    let z := fun t ↦ Real.log (wilsonPartition4D G F.wilsonPlaq t Nc)
    lower m y h n - 2*δ ≤ z (y+h) - z y ∧
    z (y+h) - z y ≤ upper m y h n + 2*δ ∧
    upper m y h n - lower m y h n ≤ 2 * |h/n| * B := by
  intro m z
  obtain ⟨hne,hl,hu⟩ := frozen_cost F h0 hd
  obtain ⟨_,hl',hu'⟩ := frozen_cost F h1 hd
  have : NeZero (frozen F ε r k Nc) := hne
  have : IsFiniteMeasure (frozen F ε r k Nc) := by unfold frozen; infer_instance
  obtain ⟨h₁,h₂,h₃⟩ := path_mesh (frozen F ε r k Nc)
    (continuous_plaqSum F.continuous_wilsonPlaq) hy (fun x ↦ (plaq_le F x).trans hb) y h hn
  change lower m y h n ≤ _ at h₁
  change _ ≤ upper m y h n at h₂
  unfold z
  exact ⟨by linarith only [h₁,hl',hu], by linarith only [h₂,hl,hu'], h₃⟩

def directHigh (ε : ℝ) (r k L : ℕ) [NeZero L] (y h : ℝ) (n : ℕ) :=
  2 * upper (sparseMoments F ε r k (boxHalf4D L)) y h n -
    lower (sparseMoments F ε r k (boxFull4D L)) y h n

def directLow (ε : ℝ) (r k L : ℕ) [NeZero L] (y h : ℝ) (n : ℕ) :=
  2 * lower (sparseMoments F ε r k (boxHalf4D L)) y h n -
    upper (sparseMoments F ε r k (boxFull4D L)) y h n

/-- Direct signed increment of the unrestricted comparison at the same
volume. The endpoint price is 6δ throughout, including for a refined mesh. -/
theorem signed_muv7 {ε y h δ B : ℝ} {r k L n : ℕ} [NeZero L] (hy : 0 < y)
    (ht : 0 ≤ y + h) (hn : 0 < n)
    (eh : escape F ε y r k (boxHalf4D L) ≤ δ)
    (ef : escape F ε y r k (boxFull4D L) ≤ δ)
    (eh' : escape F ε (y + h) r k (boxHalf4D L) ≤ δ)
    (ef' : escape F ε (y + h) r k (boxFull4D L) ≤ δ)
    (hd : δ ≤ 1 / 2) (bh : amplitude d (boxHalf4D L) ≤ B)
    (bf : amplitude d (boxFull4D L) ≤ B) :
    let D := swapDefect4D G F.wilsonPlaq (y+h) L - swapDefect4D G F.wilsonPlaq y L
    directLow F ε r k L y h n - 6*δ ≤ D ∧
    D ≤ directHigh F ε r k L y h n + 6*δ ∧
    directHigh F ε r k L y h n - directLow F ε r k L y h n ≤ 3*(2 * |h/n| * B) := by
  have hh := frozen_box F hy hn eh eh' hd bh
  have hf := frozen_box F hy hn ef ef' hd bf
  have ha := signed_arithmetic hh hf
  dsimp only
  rw [swapDefect4D_eq_logs F.wilsonPlaq ht, swapDefect4D_eq_logs F.wilsonPlaq hy.le]
  unfold directHigh directLow
  exact ⟨by linarith only [ha.1], by linarith only [ha.2.1], ha.2.2⟩

#print axioms moments_are_integrals
#print axioms frozen_box
#print axioms signed_muv7
end
end Aperanton.SparseResponse

/-!
## Finite tests of the two-loop increment and of coldness after doubling

First test the original side with the 1/1200 allowance from MUV7c.
The second test keeps the actual slack at the doubled side. The
variance estimates used to form the comparison are inside the sums.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.Klitys Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D
open Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D
open Aperanton.TiltCurvatureCovarianceCancellationAndZeroTiltSlope4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.MultiscaleUVRGBlockPolymerEngine4D

namespace Aperanton.SparseResponse
noncomputable section
variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {d : ℕ}
variable (F : FaithfulGaugeCarrier G d)

open Aperanton.SparseWilson

local instance nzTwoMulT (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

open Aperanton.Stride5OneLoopResetAndLocalCubePeierlsDischarge4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D
open Aperanton.UnifiedColdRouteAtTheWilsonComparison4D
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.SignedWilson

open Aperanton.ComparisonStepFromTheLogarithmsOfTheTwoTotals4D

def directEstimate (M : ℕ) [NeZero M] (k : ℕ) (ε q y h : ℝ) (j : ℕ) :=
  directHigh F ε (radius ε y) k (2^j*M) y h
    (subdivisions (actionScale d M j) h (bound M k q j))

/-- Width is at most 3δ before restoring the two endpoints. -/
theorem eventual_direct (M : ℕ) [NeZero M] {ε s q : ℝ}
    (hε : 0 < ε) (hs : 0 < s) (hq : 0 < q) :
    let k := cap ε s q
    ∀ᶠ j : ℕ in atTop, ∀ y h : ℝ, s*j ≤ y → 0 ≤ h →
      let A := fun t ↦ swapDefect4D G F.wilsonPlaq t (2^j*M)
      let U := directEstimate F M k ε q y h j
      U - 9*bound M k q j ≤ A (y+h) - A y ∧
      A (y+h) - A y ≤ U + 6*bound M k q j := by
  intro k
  filter_upwards [eventually_fixed_escape F M hε hs hq, eventually_ge_atTop 1] with j hj h1
  intro y h hy hh A U
  have hjp : (0:ℝ) < (j:ℝ) := by exact_mod_cast h1
  have hy' := (mul_pos hs hjp).trans_le hy
  obtain ⟨eh,ef⟩ := hj.2 y y hy le_rfl
  obtain ⟨eh',ef'⟩ := hj.2 y (y+h) hy (le_add_of_nonneg_right hh)
  obtain ⟨vh,vf⟩ := box_cards (2^j*M)
  let n := subdivisions (actionScale d M j) h (bound M k q j)
  have hn : 0 < n := subdivisions_pos _ _ _
  have hw := subdivisions_le (actionScale d M j) h (bound_pos M k q j)
  obtain ⟨hl,hu,hd⟩ := signed_muv7 F hy' (add_nonneg hy'.le hh) hn eh ef eh' ef' hj.1
    (amplitude_scale d vh) (amplitude_scale d vf)
  have hw' := hd.trans (mul_le_mul_of_nonneg_left hw (by norm_num))
  change U - 9 * bound M k q j ≤ _ ∧ _
  suffices hlow : directHigh F ε (radius ε y) k (2^j*M) y h n - 9*bound M k q j ≤
      swapDefect4D G F.wilsonPlaq (y+h) (2^j*M) - swapDefect4D G F.wilsonPlaq y (2^j*M)
    from ⟨hlow,hu⟩
  linarith only [hl,hw']

/-- In particular the same-side test requires no curvature majorant on
the interval. Its threshold is sufficient for the doubling inequality. -/
theorem eventual_cold_step (M : ℕ) [NeZero M] {ε s q : ℝ}
    (hε : 0 < ε) (hs : 0 < s) (hq : 0 < q) :
    let k := cap ε s q
    ∀ᶠ j : ℕ in atTop, ∀ y h : ℝ, s*j ≤ y → 0 ≤ h →
      swapDefect4D G F.wilsonPlaq y (2^j*M) ≤ 1/80 →
      directEstimate F M k ε q y h j + 6 * bound M k q j ≤ 1/1200 →
      swapDefect4D G F.wilsonPlaq (y+h) (2*(2^j*M)) ≤ 1/80 := by
  intro k
  filter_upwards [eventual_direct F M hε hs hq] with j hj
  intro y h hy hh cold hem
  apply Klitys.swapDefect4D_double_of_le_seventy_five G F.rep _ _
  change swapDefect4D G F.wilsonPlaq (y+h) (2^j*M) ≤ 1/75
  have ht := (hj y h hy hh).2
  linarith only [cold,ht,hem]

theorem eventual_last_cold (C : IsCompactConnectedSimpleLieGroup G)
    (hf : Function.Injective C.carrier.rep.ρ)
    (M : ℕ) [NeZero M] {ε s q : ℝ} (hε : 0 < ε) (hs : 0 < s) (hq : 0 < q) :
    let F₀ := FaithfulGaugeCarrier.ofSimpleLieGroup C hf
    let k := cap ε s q
    ∀ᶠ j : ℕ in atTop,
      let L := 2^j*M
      let y := lastColdOf G C L
      let h := caswellJonesDyadicIncrement F₀ y
      s*j ≤ y →
      directEstimate F₀ M k ε q y h j + 6 * bound M k q j ≤ 1/1200 →
      carrierTwoLoopStep F₀ y ≤ lastColdOf G C (2*L) := by
  intro F₀ k
  filter_upwards [eventual_cold_step F₀ M hε hs hq,
    (grows hs).eventually (eventually_ge_atTop (4 * faithfulOneLoopSlope F₀))] with j hj hb
  intro L y h hy hu
  have hh : 0 < h := (increment_range F₀ (hb.trans hy)).1
  have h0 := lastColdOf_mem G C (NeZero.pos L)
  rw [carrierTwoLoopStep_eq_add_caswellJonesDyadicIncrement]
  exact le_lastColdOf G C (NeZero.pos (2*L)) (hj y h hy hh.le h0 hu)

/-- Keeping the exact doubled-volume slack removes the 1/1200 criterion
from the test. The estimate is made before comparing to 1/80. -/
def doubledEstimate (M : ℕ) [NeZero M] (k : ℕ) (ε q y h : ℝ) (j : ℕ) :=
  comparison F ε y k (2^j*(2*M)) + directEstimate F (2*M) k ε q y h j

theorem eventual_doubled (M : ℕ) [NeZero M] {ε s q : ℝ}
    (hε : 0 < ε) (hs : 0 < s) (hq : 0 < q) :
    let k := cap ε s q
    ∀ᶠ j : ℕ in atTop, ∀ y h : ℝ, s*j ≤ y → 0 ≤ h →
      let U := doubledEstimate F M k ε q y h j
      let D := swapDefect4D G F.wilsonPlaq (y+h) (2*(2^j*M))
      U - 13*bound (2*M) k q j ≤ D ∧ D ≤ U + 10*bound (2*M) k q j := by
  intro k
  filter_upwards [eventual_direct F (2*M) hε hs hq, eventually_swap F (2*M) hε hs hq]
    with j hj hb
  intro y h hy hh U D
  have he := abs_le.mp (hb y hy)
  have ht := hj y h hy hh
  unfold D U doubledEstimate
  rw [show 2*(2^j*M) = 2^j*(2*M) by ring]
  constructor <;> linarith only [he.1,he.2,ht.1,ht.2]

/-- The reference entry and the exact Caswell–Jones steps are unchanged.
Only the finite sparse action-moment expression enters the error series. -/
theorem orbit_doubled (M : ℕ) [NeZero M] {x ε q : ℝ}
    (hx : 0 < x) (hε : 0 < ε) (hq : 0 < q) :
    let c := faithfulOneLoopSlope F
    let y := twoLoopOrbit c x
    let k := cap ε (c*Real.log 2) q
    Summable fun j : ℕ ↦
      |swapDefect4D G F.wilsonPlaq (y (j+1)) (2^(j+1)*M) -
       doubledEstimate F M k ε q (y j) (caswellJonesDyadicIncrement F (y j)) j| := by
  intro c y k
  have hc : 0 < c := ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos F
  have hs : 0 < c * Real.log 2 := mul_pos hc (Real.log_pos (by norm_num))
  have hy (j : ℕ) : c * Real.log 2 * (j : ℝ) ≤ y j := by
    rw [mul_comm]
    exact (le_add_of_nonneg_left hx.le).trans (twoLoopOrbit_ge_linear hc hx j)
  apply Summable.of_norm_bounded_eventually_nat ((bound_summable (2*M) k hq).mul_left (13:ℝ))
  filter_upwards [eventual_doubled F M hε hs hq,
    (twoLoopOrbit_tendsto_atTop hc hx).eventually (eventually_ge_atTop (4*c))] with j hj hb
  have hh := (increment_range F (y := y j) hb).1
  have hz : y (j+1) = y j + caswellJonesDyadicIncrement F (y j) :=
    (twoLoopOrbit_succ c x j).trans (carrierTwoLoopStep_eq_add_caswellJonesDyadicIncrement F (y j))
  have hd := hj (y j) _ (hy j) hh.le
  rw [Real.norm_eq_abs, abs_abs, hz, show 2^(j+1)*M = 2*(2^j*M) by ring, abs_le]
  have hnn := bound_nn (2*M) k q j
  constructor <;> linarith only [hd.1,hd.2,hnn]

#print axioms eventual_direct
#print axioms eventual_last_cold
#print axioms eventual_doubled
#print axioms orbit_doubled
end
end Aperanton.SparseResponse

/-!
## What one EOLJ2d invocation can gain

The odd quadratic term less its fourth moment penalty is bounded above by
3/4 for every choice of the odd coefficient. The bound applies before any
decoupling or locality estimates.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory
namespace Aperanton.SparseResponse
noncomputable section

theorem eolj2d_ceiling {E : Type*} [MeasurableSpace E]
    {μ : MeasureTheory.Measure E} [IsProbabilityMeasure μ] {C : E → ℝ}
    {β : ℝ} (hβ : 0 < β) (h₂ : Integrable (fun x ↦ (C x) ^ 2) μ)
    (h₄ : Integrable (fun x ↦ (C x) ^ 4) μ) :
    1/(2*β) * (∫ x, (C x)^2 ∂μ) - 1/(12*β^2) * (∫ x, (C x)^4 ∂μ) ≤ 3/4 := by
  have h (x : E) : 1/(2*β) * (C x)^2 - 1/(12*β^2) * (C x)^4 ≤ (3/4 : ℝ) := by
    field_simp
    nlinarith only [sq_nonneg ((C x)^2 - 3*β)]
  have hi : (∫ x, 1/(2*β) * (C x)^2 - 1/(12*β^2) * (C x)^4 ∂μ) ≤ ∫ _x, (3/4:ℝ) ∂μ :=
    integral_mono ((h₂.const_mul _).sub (h₄.const_mul _)) (integrable_const _) h
  rw [integral_sub (h₂.const_mul _) (h₄.const_mul _), integral_const_mul,
    integral_const_mul] at hi
  simpa using hi

variable {E : Type*} [TopologicalSpace E] [CompactSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E} [IsProbabilityMeasure μ]

theorem replica_sq_le_four {X : E → ℝ} (hx : Continuous X) :
    (replicaMoment μ X 2)^2 ≤ replicaMoment μ X 4 := by
  let Z := fun p : E × E ↦ X p.1 - X p.2
  let m := replicaMoment μ X 2
  have hc : Continuous Z := (hx.comp continuous_fst).sub (hx.comp continuous_snd)
  have h2 : Integrable (fun p ↦ 2*m*(Z p)^2) (μ.prod μ) := (ci (hc.pow 2)).const_mul _
  have h4 : Integrable (fun p ↦ (Z p)^4) (μ.prod μ) := ci (hc.pow 4)
  have hd : Integrable (fun p ↦ (Z p)^4 - 2*m*(Z p)^2) (μ.prod μ) := h4.sub h2
  have ht : 0 ≤ ∫ p, ((Z p)^4 - 2*m*(Z p)^2) + m^2 ∂(μ.prod μ) :=
    integral_nonneg (fun p ↦ by change (0:ℝ) ≤ _; nlinarith only [sq_nonneg ((Z p)^2 - m)])
  rw [integral_add hd (integrable_const (m^2)), integral_sub h4 h2,
    integral_const_mul, integral_const, probReal_univ, one_smul] at ht
  change 0 ≤ replicaMoment μ X 4 - 2*m*m + m^2 at ht
  change m^2 ≤ replicaMoment μ X 4
  linarith

theorem gain_ceiling {X : E → ℝ} (hx : Continuous X) (h : ℝ) :
    gain μ X h ≤ 3/4 := by
  have hm := mul_le_mul_of_nonneg_left (replica_sq_le_four (μ := μ) hx) (by positivity : 0 ≤ h^4)
  unfold gain
  refine max_le (by norm_num) ?_
  linarith only [hm, sq_nonneg (h^2 * replicaMoment μ X 2 - 12)]

/-- If the scaled action variance reaches twelve, the exchange lower
bound reverts to its Jensen value. -/
theorem gain_zero_of_variance {X : E → ℝ} (hx : Continuous X) {h : ℝ}
    (hv : 12 ≤ h ^ 2 * (raw μ X 2 - (raw μ X 1) ^ 2)) : gain μ X h = 0 := by
  have hq : 24 ≤ h^2 * replicaMoment μ X 2 := by
    rw [replica_two hx, secondDiff]
    linarith
  have hm := mul_le_mul_of_nonneg_left (replica_sq_le_four (μ := μ) hx) (by positivity : 0 ≤ h^4)
  apply max_eq_left
  have hn : 0 ≤ h^2 * replicaMoment μ X 2 := by linarith
  linarith only [hm, mul_le_mul_of_nonneg_right hq hn]

lemma path_gain_ceiling (ν : MeasureTheory.Measure E) [IsFiniteMeasure ν] [NeZero ν]
    {X : E → ℝ} (hx : Continuous X) (t h : ℝ) :
    momentGain (pathMoment ν X t) h ≤ 3/4 := by
  have : IsProbabilityMeasure (ν.tilted fun x ↦ t * X x) :=
    isProbabilityMeasure_tilted (path_int ν hx t)
  rw [pathMoment, ← gain_eq_moments hx]
  exact gain_ceiling hx h

#print axioms eolj2d_ceiling
#print axioms gain_ceiling
#print axioms gain_zero_of_variance
end
end Aperanton.SparseResponse

