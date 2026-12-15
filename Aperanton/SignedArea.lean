/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SignedTwoLoop
import Aperanton.CarrierSmallBallRate4D
import Aperanton.BalabanSeamCancellation4D
import Aperanton.ColdCubeVarianceRate4D

/-!
# The loss of a box, and the change of the comparison with the coupling

Namespace `Aperanton.SignedWilson`. For a faithful carrier `F` of dimension `d` and a box `N`,
`loss F N β = β d #plaquettes - log Z (β; N)` and
`perSite d b = 96 + 8 d² log (⌊2 d √b⌋ + 1)`.

## What it proves
* `gap_nonneg`, `support`, `loss_mono`, `loss_zero`, `loss_step`: the loss is `0` at `β = 0`
  and monotone; `loss y - loss x ≤ (y - x) gapMean x`; and for `0 < b ≤ y ≤ z`,
  `loss z - loss y ≤ ((z - y) / b) loss b`.
* `loss_le`: for `b > 0`, `loss F N b ≤ #sites * perSite d b`.
* `axis_loss`, `box_loss`: the comparison along one axis, and
  `D z m = loss (full box) z - 2 loss (half box) z` for `z ≥ 0`.
* `area_bound`: for `0 ≤ z ≤ b`, `0 < b`: `D z m ≤ 2 (2 m)³ perSite d b`.
* `increment_bound`: for `0 < b ≤ y ≤ z`, `D z m - D y m ≤ ((z - y) / b) (2 m)⁴ perSite d b`.
-/

set_option linter.mathlibStandardSet false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

/-! Remove the extensive term before estimating the signed difference.
The bound is uniform in the initial coupling and still grows with the side. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Filter Set Topology
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.WilsonStepControl Aperanton.Klitys
namespace Aperanton.SignedWilson
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
variable (F : FaithfulGaugeCarrier G d)

open Aperanton.CarrierSmallBallRate4D Aperanton.WeakCouplingFloor4D
open Aperanton.ColdCubeVarianceRate4D Aperanton.BalabanSeamCancellation4D
open Aperanton.WilsonTimeSymmetries4D

variable (N : Fin 4 → ℕ) [∀ i, NeZero (N i)]

def loss (β : ℝ) :=
  β * ((d:ℝ) * Fintype.card (Plaquette4D N)) - Real.log (wilsonPartition4D G F.wilsonPlaq β N)

def gapMean (β : ℝ) :=
  (d:ℝ) * Fintype.card (Plaquette4D N) -
    ymExpect4D G F.wilsonPlaq β N (plaqSum F.wilsonPlaq)

lemma gap_nonneg (β : ℝ) : 0 ≤ gapMean F N β := by
  apply sub_nonneg.mpr
  exact ymExpect4D_plaqSum_le_max (continuous_charPlaq G F.rep)
    (fun g ↦ (le_abs_self _).trans (abs_charPlaq_le_dim G F.rep g)) β N

lemma support (x y : ℝ) : loss F N y - loss F N x ≤ (y-x) * gapMean F N x := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  unfold loss gapMean
  linarith [log_wilsonPartition4D_tangent hs x y N]

lemma loss_mono : Monotone (loss F N) := by
  intro x y h
  have h' := (support F N y x).trans (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr h) (gap_nonneg F N y))
  exact sub_nonpos.mp h'

omit [T2Space G] [SecondCountableTopology G] in
lemma loss_zero : loss F N 0 = 0 := by simp [loss]

lemma loss_step {b y z : ℝ} (hb : 0 < b) (hy : b ≤ y) (hz : y ≤ z) :
    loss F N z - loss F N y ≤ (z-y)/b * loss F N b := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have h0 := support F N b 0
  rw [loss_zero, zero_sub, zero_sub, neg_mul, neg_le_neg_iff] at h0
  have ha : gapMean F N y ≤ gapMean F N b :=
    sub_le_sub_left (ymExpect4D_plaqSum_mono hs hy N) _
  refine (support F N y z).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hb]
  calc
    _ = (z-y) * (b * gapMean F N y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left ha hb.le).trans h0) (sub_nonneg.mpr hz)

def cells (d : ℕ) (b : ℝ) : ℕ := ⌊2 * (d:ℝ) * Real.sqrt b⌋₊ + 1

def perSite (d : ℕ) (b : ℝ) :=
  96 + 4 * ((d * (d * 2) : ℕ) : ℝ) * Real.log (cells d b)

lemma perSite_pos (d : ℕ) (b : ℝ) : 0 < perSite d b := by
  have hc : 1 ≤ cells d b := Nat.succ_pos _
  have hl : 0 ≤ Real.log (cells d b) := Real.log_nonneg (by exact_mod_cast hc)
  unfold perSite
  positivity

/-- An explicit Haar bound on the unnormalized loss of an arbitrary box. -/
theorem loss_le {b : ℝ} (hb : 0 < b) :
    loss F N b ≤ ((∏ i, N i : ℕ) : ℝ) * perSite d b := by
  let W := {g : G | (d:ℝ) - F.wilsonPlaq g < 1/b}
  let M := cells d b
  have hm : 0 < M := Nat.succ_pos _
  have hmc : 0 < (M:ℝ) := by exact_mod_cast hm
  have hu : 2 * (d:ℝ) * Real.sqrt b < (M:ℝ) := by
    unfold M cells
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hmb : 4 * (d:ℝ)^2 < 1/b * (M:ℝ)^2 := by
    have hs := pow_lt_pow_left₀ hu (by positivity) (by norm_num : 2 ≠ 0)
    rw [mul_pow, Real.sq_sqrt hb.le] at hs
    rw [one_div, ← div_eq_inv_mul, lt_div_iff₀ hb]
    linarith
  have hw : ((M:ℝ)^(d*(d*2)))⁻¹ ≤ ((probHaar G) W).toReal :=
    carrier_ball_mass_ge F.rep hm hmb
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have ho : IsOpen W := isOpen_lt (continuous_const.sub hs) continuous_const
  have hf : ∀ a ∈ W, ∀ b' ∈ W, ∀ c ∈ W, ∀ e ∈ W,
      (d:ℝ) - 16 * (1/b) ≤ F.wilsonPlaq (a*b'*c⁻¹*e⁻¹) :=
    fun _ ha _ hb' _ hc _ he ↦ carrier_plaquette_floor F.rep ha hb' hc he
  have hz := wilsonPartition4D_ge_smallBall hs ho hf hb.le N
  have h := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by positivity : 0 ≤ ((M:ℝ)^(d*(d*2)))⁻¹) hw (Fintype.card (Link4D N)))
    (Real.exp_pos _).le).trans hz
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow,
    Real.log_inv, Real.log_pow, card_link4D, card_plaquette4D] at hl
  unfold loss perSite
  rw [card_plaquette4D]
  change _ ≤ _ * (96 + 4 * ((d*(d*2) : ℕ) : ℝ) * Real.log (M:ℝ))
  push_cast at hl ⊢
  have he : b * ((d:ℝ) - 16 * (1/b)) = b * d - 16 := by field_simp
  rw [← mul_assoc b, he] at hl
  linarith

lemma axis_loss (m : ℕ) [NeZero m] (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (z : ℝ) :
    exactAxis0Defect G F.rep z m S =
      loss F (cons4 (2*m) S) z - 2 * loss F (cons4 m S) z := by
  change 2 * Real.log (wilsonPartition4D G F.wilsonPlaq z (cons4 m S)) -
    Real.log (wilsonPartition4D G F.wilsonPlaq z (cons4 (2*m) S)) = _
  unfold loss
  have h (n : ℕ) : ∏ i, cons4 n S i = n * ∏ j, S j := by
    rw [Fin.prod_univ_succ]
    simp only [cons4_zero, cons4_succ]
  rw [card_plaquette4D, card_plaquette4D, h, h]
  push_cast
  ring

lemma area_bound (m : ℕ) [NeZero m] {z b : ℝ} (hz : 0 ≤ z) (hb : 0 < b) (hzb : z ≤ b) :
    swapDefect4D G F.wilsonPlaq z m ≤ 2 * (2*(m:ℝ))^3 * perSite d b := by
  let S := fun _ : Fin 3 ↦ 2*m
  have hs : ∀ i, NeZero (S i) := fun _ ↦ ⟨mul_ne_zero two_ne_zero (NeZero.ne m)⟩
  have h := exactAxis0Defect_antitone G F.rep hz 1 m one_pos (NeZero.pos m) S
  change swapDefect4D G (charPlaq G F.rep) z m ≤ _
  rw [swapDefect4D_eq_exactAxis0Defect_cubeRep G F.rep hz]
  refine h.trans ?_
  rw [axis_loss]
  have hlo : 0 ≤ loss F (cons4 1 S) z := by
    rw [← loss_zero F (cons4 1 S)]
    exact loss_mono F _ hz
  refine (sub_le_self _ (mul_nonneg (by norm_num) hlo)).trans
    ((loss_mono F _ hzb).trans ((loss_le F _ hb).trans ?_))
  rw [Fin.prod_univ_succ]
  simp only [cons4_zero, cons4_succ, S, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  exact le_of_eq (by ring)

omit [T2Space G] [SecondCountableTopology G] in
lemma box_loss (m : ℕ) [NeZero m] {z : ℝ} (hz : 0 ≤ z) :
    swapDefect4D G F.wilsonPlaq z m =
      loss F (boxFull4D m) z - 2 * loss F (boxHalf4D m) z := by
  rw [swapDefect4D_of_nonneg G _ hz (NeZero.pos m)]
  unfold loss
  rw [card_plaquette4D_full, card_plaquette4D_half]
  push_cast
  ring

theorem increment_bound (m : ℕ) [NeZero m] {y z b : ℝ} (hb : 0 < b) (hy : b ≤ y) (hz : y ≤ z) :
    swapDefect4D G F.wilsonPlaq z m - swapDefect4D G F.wilsonPlaq y m ≤
      (z-y)/b * ((2*(m:ℝ))^4 * perSite d b) := by
  rw [box_loss F _ (hb.le.trans (hy.trans hz)), box_loss F _ (hb.le.trans hy)]
  have h := (loss_step F (boxFull4D m) hb hy hz).trans
    (mul_le_mul_of_nonneg_left (loss_le F (boxFull4D m) hb)
      (div_nonneg (sub_nonneg.mpr hz) hb.le))
  have hp : ((∏ i, boxFull4D m i : ℕ) : ℝ) = (2*(m:ℝ))^4 := by
    simp [boxFull4D, Fin.prod_univ_four]
    ring
  rw [hp] at h
  linarith [loss_mono F (boxHalf4D m) hz]

end
end Aperanton.SignedWilson
