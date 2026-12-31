/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheThreeCircleCoefficientAndCenteredWilsonEnergyAtEveryCutoff4D
import Aperanton.ConvergenceOfTheFirstTwoPolynomialWilsonDerivatives4D
import Aperanton.TheSignedWilsonCurvatureFromTheTwoTransferEnergies4D

/-!
# The signed centered energy limit of the Wilson covariance

The short, doubled and tripled time circles determine the coefficient
of the squared slope. The remaining term is the limit of centered
Wilson transfer expressions. In the weighted covariance, replacing the
coefficient times the defect by one costs at most the slope squared,
uniformly in the box. The estimate retains the signed remainder.
-/

namespace Aperanton.WilsonEnergyLimit

set_option autoImplicit false
noncomputable section
open Filter Topology Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.TraceRung
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D (weightedShift)
open Aperanton.WilsonSmallSlope (factor)
open Aperanton.WilsonLimit (polyLog)
open Aperanton.WilsonSlopeProjection (coefficient)
open Aperanton.WilsonThreeCircle (at_cutoff diagonalPart otherPart remainder)
open Aperanton.WilsonRows (insertion)

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side
local notation "G" => SU2Group
local notation "R" => su2FundRep
local notation "χ" => charPlaq G R
local notation "A" => swapDefect4D G su2GaugeCarrier.wilsonPlaq

section Scalar

private theorem scale {a c : ℝ} (ha : 0 < a)
    (h : (1 - Real.exp (-a)) * c ∈ Set.Icc (Real.exp (-a)) 1) :
    |a * c - 1| ≤ a := by
  let r := Real.exp (-a)
  change (1-r)*c ∈ Set.Icc r 1 at h
  obtain ⟨hl,hu⟩ := h
  have hp : 0 < r := Real.exp_pos _
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  have hc := nonneg_of_mul_nonneg_right (hp.le.trans hl) (sub_pos.mpr hr)
  have h1 : -a + 1 ≤ r := Real.add_one_le_exp _
  have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp a) hp.le
  have he : Real.exp a * r = 1 := by unfold r; rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  rw [he] at h2
  rw [abs_le]
  constructor
  · linarith only [hl,h1,mul_le_mul_of_nonneg_right h1 hc]
  · linarith only [hu,mul_le_mul_of_nonneg_right hu ha.le,
      mul_le_mul_of_nonneg_right h2 hc]

private theorem weight_le {a : ℝ} (ha : 0 < a) (hu : a ≤ 1) : factor a ≤ 1 := by
  let x := -Real.log a / 2
  have hx : 0 ≤ x := div_nonneg (neg_nonneg.mpr (Real.log_nonpos ha.le hu)) (by norm_num)
  have hl : 2 * x ≤ Real.exp x := by
    have hm := Real.add_one_le_exp (x - 1)
    have hb := mul_le_mul_of_nonneg_right (show 2 ≤ Real.exp 1 from
      by linarith only [Real.exp_one_gt_d9]) (Real.exp_pos (x-1)).le
    rw [← Real.exp_add, show 1 + (x - 1) = x by ring] at hb
    linarith only [hm,hb]
  have h := pow_le_pow_left₀ (by positivity) hl 2
  rw [show 2 * x = -Real.log a by unfold x; ring, neg_sq, sq (Real.exp x),
    ← Real.exp_add, show x + x = -Real.log a by unfold x; ring,
    Real.exp_neg, Real.exp_log ha] at h
  exact (mul_le_mul_of_nonneg_left h ha.le).trans_eq (mul_inv_cancel₀ ha.ne')

theorem scalar_error {a c s q b : ℝ} (ha : 0 < a) (hu : a ≤ 1)
    (hc : (1 - Real.exp (-a)) * c ∈ Set.Icc (Real.exp (-a)) 1)
    (hq : q = c * s ^ 2 + b) :
    |factor a * q - ((Real.log a * s) ^ 2 + factor a * b)| ≤ factor a * s ^ 2 ∧
    factor a * s ^ 2 ≤ s ^ 2 := by
  refine ⟨?_, mul_le_of_le_one_left (sq_nonneg s) (weight_le ha hu)⟩
  rw [hq, show factor a * (c * s ^ 2 + b) - ((Real.log a * s) ^ 2 + factor a * b) =
    (a * c - 1) * (Real.log a * s) ^ 2 by unfold factor; ring,
    abs_mul, abs_of_nonneg (sq_nonneg (Real.log a * s))]
  exact (mul_le_mul_of_nonneg_right (scale ha hc) (sq_nonneg _)).trans_eq
    (by unfold factor; ring)

end Scalar

variable (N : ℕ) [NeZero N]
local notation "n" => (2 * N)
local notation "M" => slice4 N
local notation "Z" => wilsonPartition4D G χ
local notation "P" => polyPartition4D G R

/-- The tripled-circle ratio on the original Wilson measure. -/
def thirdTrace (β : ℝ) : ℝ :=
  Z β (cons4 (3 * n) M) / Z β (cons4 n M) ^ 3

private def thirdCut (β : ℝ) (k : ℕ) : ℝ :=
  P β k (cons4 (3 * n) M) / P β k (cons4 n M) ^ 3

private theorem third_limit {β : ℝ} (hb : 0 < β) :
    Tendsto (thirdCut N β) atTop (𝓝 (thirdTrace N β)) := by
  let d := (Fintype.card (Plaquette4D (cons4 n M)) : ℝ) * (β * ((↑(2 : ℕ) : ℝ) + 1))
  have he : (Fintype.card (Plaquette4D (cons4 (3 * n) M)) : ℝ) *
      (β * ((↑(2 : ℕ) : ℝ) + 1)) = 3 * d := by
    unfold d
    rw [card_plaquette4D, card_plaquette4D]
    simp only [Fin.prod_univ_succ, cons4_zero, cons4_succ]
    push_cast
    ring
  have hz := wilsonPartition4D_pos G (continuous_charPlaq G R) β (cons4 n M)
  have h1 : Tendsto (fun k ↦ P β k (cons4 n M)) atTop
      (𝓝 (Real.exp d * Z β (cons4 n M))) := tendsto_polyPartition4D G R hb.le _
  have h3 := tendsto_polyPartition4D G R hb.le (cons4 (3 * n) M)
  rw [he, show Real.exp (3 * d) = Real.exp d ^ 3 by
    simpa using Real.exp_nat_mul d 3] at h3
  have hl := h3.div (h1.pow 3) (by positivity)
  have eq : (Real.exp d ^ 3 * Z β (cons4 (3 * n) M)) /
      (Real.exp d * Z β (cons4 n M)) ^ 3 = thirdTrace N β := by
    unfold thirdTrace
    field_simp
  rwa [eq] at hl

local notation "S" => slope N
local notation "Q" => weightedShift N
local notation "aₖ" => fun b k ↦ polyAxis0Defect G R b k n M
local notation "vₖ" => fun b k ↦ deriv (polyLog N b k) 0
local notation "jₖ" => fun b k ↦ deriv (deriv (polyLog N b k)) 0 - deriv (polyLog N b k) 0
local notation "𝓘" => SliceMode M 2

/-- Coefficient of the measured squared slope in the exact Wilson comparison. -/
def slopeCoeff (β : ℝ) := coefficient (Real.exp (-A β n)) (thirdTrace N β)

private def cutCoeff (β : ℝ) (k : ℕ) :=
  coefficient (Real.exp (-aₖ β k)) (thirdCut N β k)

private theorem limits {β : ℝ} (hb : 0 < β) (ha : 0 < A β n) :
    Tendsto (aₖ β) atTop (𝓝 (A β n)) ∧
    Tendsto (cutCoeff N β) atTop (𝓝 (slopeCoeff N β)) ∧
    Tendsto (fun k ↦ (jₖ β k - cutCoeff N β k * (vₖ β k)^2) / β ^ 2) atTop
      (𝓝 (Q β - slopeCoeff N β * (S β)^2)) := by
  have hf : Tendsto (aₖ β) atTop (𝓝 (A β n)) := by
    have hA : A β n = exactAxis0Defect G R β n M := (kernel_box_facts G R hb.le N).1
    rw [hA]
    exact tendsto_polyAxis0Defect G R hb.le n M
  have hr := hf.neg.rexp
  have hn : 0 < 1 - Real.exp (-A β n) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  have hc : Tendsto (cutCoeff N β) atTop (𝓝 (slopeCoeff N β)) :=
    ((hr.sub (third_limit N hb)).const_mul 2).div
      (((tendsto_const_nhds (x := (1:ℝ))).sub hr).pow 2) (by positivity)
  obtain ⟨hd,hdd⟩ := WilsonJet.su2 N hb
  have hv := ((hdd.sub hd).sub (hc.mul (hd.pow 2))).div_const (β ^ 2)
  rw [show (β ^ 2 * Q β + β * S β - β * S β - slopeCoeff N β * (β * S β)^2) / β ^ 2 =
      Q β - slopeCoeff N β * S β ^ 2 by field_simp; ring] at hv
  exact ⟨hf,hc,hv⟩

private theorem late {β : ℝ} (hb : 0 < β) (ha : 0 < A β n) :
    ∀ᶠ k : ℕ in atTop, (1 - Real.exp (-aₖ β k)) * cutCoeff N β k ∈
      Set.Icc (Real.exp (-aₖ β k)) 1 := by
  classical
  have hl := (limits N hb ha).1
  have hN := NeZero.pos N
  filter_upwards [hl.eventually (lt_mem_nhds ha)] with k hk
  exact (at_cutoff G M R k hb n (by omega) hk).1

theorem coefficient_interval {β : ℝ} (hb : 0 < β) (ha : 0 < A β n) :
    (1 - Real.exp (-A β n)) * slopeCoeff N β ∈ Set.Icc (Real.exp (-A β n)) 1 := by
  obtain ⟨hf,hc,_⟩ := limits N hb ha
  have hr := hf.neg.rexp
  have h := ((tendsto_const_nhds (x := (1:ℝ))).sub hr).mul hc
  exact ⟨le_of_tendsto_of_tendsto hr h ((late N hb ha).mono fun _ hk ↦ hk.1),
    le_of_tendsto h ((late N hb ha).mono fun _ hk ↦ hk.2)⟩

open scoped Classical in
/-- Every sufficiently late cutoff has a Wilson spectral frame realizing
the centered remainder to arbitrary accuracy. The signed diagonal variance
also has a lower bound in that same frame. Both estimates use the physical
slope and the physical covariance. -/
theorem centered_limit {β : ℝ} (hb : 0 < β) (ha : 0 < A β n)
    (hu : A β n ≤ 1 / 40) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ (U C : Matrix (𝓘 k) (𝓘 k) ℝ) (x : 𝓘 k → ℝ),
      (∀ i j, HasDerivAt (fun t ↦ insertion G M R (β * Real.exp t) k i j) (C i j) 0) ∧
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ gramSlice G M R β (K := k) = U * diagonal x * Uᵀ ∧
      (∀ i, 0 ≤ x i) ∧
      let B := Uᵀ * insertion G M R β k * U
      let H := Uᵀ * C * U - B
      let z := P β k (cons4 n M)
      let w := P β k (cons4 (2 * n) M)
      let b := remainder x B H n z w (vₖ β k) / β ^ 2
      |b - (Q β - slopeCoeff N β * (S β)^2)| < ε ∧
      |factor (A β n) * Q β - ((Real.log (A β n) * S β)^2 + factor (A β n) * b)| ≤
        factor (A β n) * S β ^ 2 + ε ∧
      9 / 10 * (S β)^2 - ε < (1 - Real.exp (-A β n)) * diagonalPart x B n z w / β^2 := by
  obtain ⟨hf,_,hc⟩ := limits N hb ha
  have hN := NeZero.pos N
  have hs := (WilsonJet.su2 N hb).1
  have hr : Real.exp (-A β n) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  have hrl : 39 / 40 < Real.exp (-A β n) := by
    linarith only [hu, Real.add_one_lt_exp (show -A β n ≠ 0 by exact neg_ne_zero.mpr ha.ne')]
  have hF := (tendsto_const_nhds (x := (1:ℝ))).sub hf.neg.rexp
  have hξ := (((hs.pow 2).const_mul (9/10 : ℝ)).div hF (sub_ne_zero.mpr hr.ne')).const_mul
    (1 - Real.exp (-A β n))
  have hξ' := hξ.div_const (β ^ 2)
  rw [show (1 - Real.exp (-A β n)) *
       (9 / 10 * (β * S β)^2 / (1 - Real.exp (-A β n))) / β^2 =
        9 / 10 * S β ^ 2 by
          rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hr.ne')]
          field_simp] at hξ'
  filter_upwards [hf.eventually (lt_mem_nhds ha), hf.neg.rexp.eventually (lt_mem_nhds hrl),
    Metric.tendsto_nhds.mp hc ε he, hξ'.eventually (lt_mem_nhds (sub_lt_self _ he))]
    with k hk hk' he' hlow
  obtain ⟨_,U,C,x,hder,hU,hV,hT,hx,hh⟩ := at_cutoff G M R k hb n (by omega) hk
  dsimp only at hh
  rw [Real.dist_eq] at he'
  unfold polyLog cutCoeff thirdCut at he'
  rw [hh.2.1,add_sub_cancel_left] at he'
  refine ⟨U,C,x,hder,hU,hV,hT,hx,he',?_,?_⟩
  · have hcost := scalar_error ha (show A β n ≤ 1 by linarith)
      (coefficient_interval N hb ha)
      (s := S β) (q := Q β) (b := Q β - slopeCoeff N β * S β ^ 2) (by ring)
    have hf : 0 ≤ factor (A β n) := by unfold factor; positivity
    have hdif := mul_le_mul_of_nonneg_left he'.le hf
    have hdiff := hdif.trans (mul_le_of_le_one_left he.le (weight_le ha
      (show A β n ≤ 1 by linarith)))
    rw [← abs_of_nonneg hf, ← abs_mul] at hdiff
    rw [abs_le] at hdiff ⊢
    have ht := abs_le.mp hcost.1
    unfold polyLog
    constructor <;> linarith only [ht.1, ht.2, hdiff.1, hdiff.2]
  · have hpos := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hk))
    exact hlow.trans_le (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((div_le_iff₀ hpos).mpr
        (by rw [mul_comm]; exact hh.2.2 hk'.le)) (sub_nonneg.mpr hr.le)) (sq_nonneg _))

/-- The only error in replacing the three-circle slope contribution by
(log a * S)^2 is at most S^2, with the sharper factor a log² a. -/
theorem weighted_error {β : ℝ} (hb : 0 < β) (ha : 0 < A β n) (hu : A β n ≤ 1) :
    let a := A β n
    let b := Q β - slopeCoeff N β * S β ^ 2
    |factor a * Q β - ((Real.log a * S β)^2 + factor a * b)| ≤ factor a * S β ^ 2 ∧
      factor a * S β ^ 2 ≤ S β ^ 2 := by
  exact scalar_error ha hu (coefficient_interval N hb ha) (by ring)

end
end Aperanton.WilsonEnergyLimit
