/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CurvatureOfTheComparisonFromTheReadingOfTheBoxOfHalfTheSide4D
import Aperanton.SliceTransferDeriv4D
import Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D

/-!
# A power bound from the same box for the rising Wilson slope

Read one plaquette at every time. Its product controls a power sum of the
diagonal entries of the one-step insertion in the eigenbasis of the transfer
matrix. For a time-like plaquette use a symmetric sandwich inside the trace.
The two time lengths in the defect suffice for the estimate.
-/

namespace Aperanton.SameBoxPowerBoundForTheRisingWilsonSlope4D

set_option autoImplicit false
noncomputable section

open Filter Topology MeasureTheory Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.TransferClusterBound Aperanton.SliceInsertionTrace4D Aperanton.WeightedGramBlocks
open Aperanton.WeightedSliceTrace4D Aperanton.PlaquetteWordTrace4D
open Aperanton.WilsonSlabCluster4D Aperanton.WordVarianceCluster4D
open Aperanton.HilbertSchmidtThermalShift4D
open Aperanton.TraceRung Aperanton.Klitys Aperanton.UnboundedCold
open Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D
open Aperanton.ClayYangMillsDefs Aperanton.SimpleLieMatrixReduction4D
open Aperanton.DefectSlopeLocalShift4D
open Aperanton.ExactAxis0DefectFeynmanHellmannAndTwoLoopRung4D
open Aperanton.HilbertSchmidtSlopeAndTwoPointWeld4D
open Aperanton.LinearShiftOfTheMeanOfASliceFunctionBetweenTheHalfAndTheFullBox4D
open Aperanton.CentreFluxSectorTrace4D (gramSlice_posSemidef)
open Aperanton.SpatialSectorExchangeAndNeutralDoubling4D (insGram_posSemidef)
open Aperanton.ShiftOfTheMeanOfALayerOfPlaquettesAndTheSlopeOfTheComparison4D
open Aperanton.SliceTransferDeriv4D
open Aperanton.SlabPolynomialCluster4D
open Aperanton.CurvatureOfTheComparisonFromTheReadingOfTheBoxOfHalfTheSide4D
  (card_link3D_and_plaquette3D_slice4)

section RealBound

private theorem split {n : ℕ} (hn : 0 < n) {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : 0 < t) :
    x ^ (n - 1) * y ≤ t * x ^ n + y ^ n / t ^ (n - 1) := by
  have hn' : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rcases le_total y (t * x) with h | h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    refine (mul_le_mul_of_nonneg_left h (pow_nonneg hx _)).trans_eq ?_
    rw [← mul_assoc, mul_comm _ t, mul_assoc, ← pow_succ, hn']
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [le_div_iff₀ (by positivity)]
    have hk := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h (n-1)) hy
    rw [mul_pow, ← pow_succ, hn'] at hk
    convert hk using 1
    ring

private theorem coefficient {n : ℕ} (hn : 0 < n) {x y t z w : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) (hz : 0 < z) (hw : 0 < w)
    (hxz : x ^ n ≤ z) (hwz : w ≤ z ^ 2) :
    x ^ (n - 1) * y / z - x ^ (2 * n - 1) * y / w ≤
      t * (x ^ n / z - x ^ (2 * n) / z ^ 2) + y ^ n / t ^ (n - 1) / z := by
  have ha : 0 ≤ 1 - x ^ n / z := sub_nonneg.mpr ((div_le_one hz).mpr hxz)
  have hb : 1 - x ^ n / z ≤ 1 := sub_le_self _ (by positivity)
  calc
    _ ≤ x ^ (n - 1) * y / z - x ^ (2 * n - 1) * y / z ^ 2 :=
      sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) hw hwz) _
    _ = x ^ (n - 1) * y / z * (1 - x ^ n / z) := by
      rw [show 2 * n - 1 = n - 1 + n by omega, pow_add]
      field_simp
    _ ≤ (t * x ^ n + y ^ n / t ^ (n - 1)) / z * (1 - x ^ n / z) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (split hn hx hy ht) hz.le) ha
    _ = t * (x ^ n / z - x ^ (2 * n) / z ^ 2) +
        y ^ n / t ^ (n - 1) / z * (1 - x ^ n / z) := by
      rw [two_mul, pow_add]
      ring
    _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_right (by positivity) hb)

private theorem scalar {I : Type*} [Fintype I] {n : ℕ} (hn : 0 < n)
    {x y : I → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    {t z w : ℝ} (ht : 0 < t) (hz : 0 < z) (hw : 0 < w)
    (hz' : z = ∑ i, x i ^ n) (hw' : w = ∑ i, x i ^ (2 * n)) :
    (∑ i, x i ^ (n - 1) * y i) / z - (∑ i, x i ^ (2 * n - 1) * y i) / w ≤
      t * (1 - (z ^ 2 / w)⁻¹) + (∑ i, y i ^ n) / z / t ^ (n - 1) := by
  have hwz : w ≤ z ^ 2 := by
    rw [hz',hw']
    simp_rw [Nat.mul_comm 2 n, pow_mul]
    exact ShiftOfTheMeanOfALayerOfPlaquettesAndTheSlopeOfTheComparison4D.sum_sq_le_sq_sum
      _ _ (fun i _ ↦ pow_nonneg (hx i) _)
  have h := Finset.sum_le_sum (s := Finset.univ) fun i hi ↦
    coefficient hn (hx i) (hy i) ht hz hw
      ((Finset.single_le_sum (fun j _ ↦ pow_nonneg (hx j) n) hi).trans_eq hz'.symm) hwz
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib] at h
  simp only [← Finset.sum_div, ← hz', ← hw', div_self hz.ne'] at h
  rw [inv_div, div_right_comm (∑ i, y i ^ n) z]
  exact h

end RealBound

section Matrices

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem cycle (C D : Matrix I I ℝ) (n : ℕ) :
    ((C * D) ^ n).trace = ((D * C) ^ n).trace := by
  cases n with
  | zero => rw [pow_zero, pow_zero]
  | succ n =>
    have e : (C * D) ^ (n + 1) = C * (D * C) ^ n * D := by
      induction n with
      | zero => rw [zero_add, pow_one, pow_zero, Matrix.mul_one]
      | succ n ih =>
        rw [pow_succ, ih, pow_succ]
        simp only [Matrix.mul_assoc]
    rw [e, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← pow_succ]

private theorem diagonal_estimate (T B U : Matrix I I ℝ) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1)
    (hspec : T = U * diagonal x * Uᵀ)
    (hB : B.PosSemidef ∨ ∃ D, D.PosSemidef ∧ B = T * D) (n : ℕ) :
    (∀ i, 0 ≤ (Uᵀ * B * U) i i) ∧
      (∑ i, ((Uᵀ * B * U) i i) ^ n) ≤ (B ^ n).trace := by
  suffices ∃ W : Matrix I I ℝ, W.PosSemidef ∧ (∀ i, (Uᵀ * B * U) i i = W i i) ∧
      (B ^ n).trace = (W ^ n).trace by
    obtain ⟨W,hW,he,ht⟩ := this
    simp_rw [he,ht]
    exact ⟨fun _ ↦ hW.diag_nonneg, Finset.sum_le_sum fun i _ ↦ diag_pow_le_pow_diag hW n i⟩
  rcases hB with hB | ⟨D,hD,rfl⟩
  · refine ⟨Uᵀ * B * U, ?_, fun _ ↦ rfl, ?_⟩
    · rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hB.conjTranspose_mul_mul_same _
    · rw [conj_pow U B hU hU' n, Matrix.trace_mul_cycle, hU', Matrix.one_mul]
  let E : Matrix I I ℝ := diagonal (fun i ↦ Real.sqrt (x i))
  let C := U * E
  have hE : Eᵀ = E := Matrix.diagonal_transpose _
  have hT : T = C * Cᵀ := by
    have he : E * E = diagonal x := by
      unfold E
      rw [Matrix.diagonal_mul_diagonal]
      exact congrArg diagonal (funext fun i ↦ Real.mul_self_sqrt (hx i))
    rw [hspec, show C = U * E from rfl, Matrix.transpose_mul, hE, ← Matrix.mul_assoc,
      Matrix.mul_assoc U E E, he]
  refine ⟨Cᵀ * D * C, ?_, ?_, ?_⟩
  · rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hD.conjTranspose_mul_mul_same _
  · intro i
    have hc : Uᵀ * (T * D) * U = diagonal x * (Uᵀ * D * U) := by
      rw [hspec]
      simp only [← Matrix.mul_assoc, hU, Matrix.one_mul]
    have hc' : Cᵀ * D * C = E * (Uᵀ * D * U) * E := by
      unfold C
      rw [Matrix.transpose_mul, hE]
      simp only [Matrix.mul_assoc]
    rw [hc,hc',Matrix.diagonal_mul]
    unfold E
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_right_comm, Real.mul_self_sqrt (hx i)]
  · rw [hT, Matrix.mul_assoc C Cᵀ D, cycle]

/-- The same time lengths occur in both terms of the estimate. -/
theorem trace_shift {T B : Matrix I I ℝ} (hT : T.PosSemidef)
    (hB : B.PosSemidef ∨ ∃ D, D.PosSemidef ∧ B = T * D) {n : ℕ} (hn : 0 < n)
    (hz : 0 < (T ^ n).trace) (hw : 0 < (T ^ (2 * n)).trace) {t : ℝ} (ht : 0 < t) :
    (B * T ^ (n - 1)).trace / (T ^ n).trace -
      (B * T ^ (2 * n - 1)).trace / (T ^ (2 * n)).trace ≤
      t * (1 - ((T ^ n).trace ^ 2 / (T ^ (2 * n)).trace)⁻¹) +
        (B ^ n).trace / (T ^ n).trace / t ^ (n - 1) := by
  obtain ⟨U,hu,hu',hs⟩ := exists_frame T hT.1
  let x := hT.1.eigenvalues
  have hx : ∀ i, 0 ≤ x i := hT.eigenvalues_nonneg
  obtain ⟨hpos,hsum⟩ := diagonal_estimate T B U x hx hu hu' hs hB n
  have he (m : ℕ) : (B * T ^ m).trace = ∑ i, x i ^ m * (Uᵀ * B * U) i i := by
    rw [hs]
    exact trace_mul_conj_diag_pow U B x hu hu' m
  have ht' (m : ℕ) : (T ^ m).trace = ∑ i, x i ^ m := by
    rw [hs]
    exact trace_conj_diag_pow U x hu hu' m
  rw [he, he]
  apply (scalar hn hx hpos ht hz hw (ht' _) (ht' _)).trans
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right hsum hz.le) (by positivity))

end Matrices

section Circle

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

private theorem one_copy {Ms : Fin 3 → ℕ} [∀ i, NeZero (Ms i)] {L : ℕ} [NeZero L]
    (f : Plaquette4D (cons4 L Ms) → ℝ) (a : ZMod L) (x : Link3D Ms ⊕ Plaquette3D Ms) :
    stepProd f a (oneStep x) = f (layerPlaq L a x) := by
  rcases x with e | q
  · rw [stepProd, oneStep, sliceProd_zero, one_mul, layerProd,
      Finset.prod_eq_single_of_mem e (Finset.mem_univ _)]
    · change f (layerPlaq L a (Sum.inl e)) ^ (Pi.single e 1 : Link3D Ms → ℕ) e = _
      rw [Pi.single_eq_same, pow_one]
    · intro i _ hi
      change f (layerPlaq L a (Sum.inl i)) ^ (Pi.single e 1 : Link3D Ms → ℕ) i = 1
      rw [Pi.single_eq_of_ne hi, pow_zero]
  · rw [stepProd, oneStep, layerProd_zero, mul_one, sliceProd,
      Finset.prod_eq_single_of_mem q (Finset.mem_univ _)]
    · change f (layerPlaq L a (Sum.inr q)) ^ (Pi.single q 1 : Plaquette3D Ms → ℕ) q = _
      rw [Pi.single_eq_same, pow_one]
    · intro i _ hi
      change f (layerPlaq L a (Sum.inr i)) ^ (Pi.single q 1 : Plaquette3D Ms → ℕ) i = 1
      rw [Pi.single_eq_of_ne hi, pow_zero]

private theorem copies_bound {Ms : Fin 3 → ℕ} [∀ i, NeZero (Ms i)] {L : ℕ} [NeZero L]
    (f : Plaquette4D (cons4 L Ms) → ℝ) {c : ℝ} (hf : ∀ p, 0 ≤ f p ∧ f p ≤ c)
    (x : Link3D Ms ⊕ Plaquette3D Ms) (n : ℕ) (a : ZMod L) :
    0 ≤ wordProd f a (List.replicate n (oneStep x)) ∧
      wordProd f a (List.replicate n (oneStep x)) ≤ c ^ n := by
  induction n generalizing a with
  | zero => simp [wordProd]
  | succ n ih =>
    rw [List.replicate_succ, wordProd_cons, one_copy, pow_succ']
    have ha := hf (layerPlaq L a x)
    exact ⟨mul_nonneg ha.1 (ih _).1, mul_le_mul ha.2 (ih _).2 (ih _).1 (ha.1.trans ha.2)⟩

/-- Inserting the same plaquette at every time uses each physical plaquette once. -/
theorem all_copies {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ i, NeZero (Ms i)] (n : ℕ) [NeZero n]
    (x : Link3D Ms ⊕ Plaquette3D Ms) :
    ymExpect4D G (charPlaq G R) β (cons4 n Ms)
      (plaqMono G R β (wordIdx (L := n) (List.replicate n (oneStep x)))) ≤
      (β * (2 * (d : ℝ) + 1)) ^ n := by
  have hs := continuous_charPlaq G R
  rw [← ymExpect4D_const G hs β (cons4 n Ms) ((β * (2 * (d : ℝ) + 1)) ^ n)]
  refine ymExpect4D_mono G hs β _ (continuous_plaqMono G R β _) continuous_const ?_
  intro U
  rw [plaqMono_wordIdx_eq_wordProd G R β _ (by simp)]
  exact (copies_bound (plaqW G R β U) (c := β * (2 * (d : ℝ) + 1)) (fun p ↦
    ⟨mul_nonneg hβ (zero_le_one.trans (shiftedChar_bounds G R _).1),
      mul_le_mul_of_nonneg_left (shiftedChar_bounds G R _).2 hβ⟩) x n 0).2

private theorem poly_shift {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ i, NeZero (Ms i)] [DecidableEq (SliceMode Ms d K)]
    {n : ℕ} (hn : 0 < n) (x : Link3D Ms ⊕ Plaquette3D Ms) {t : ℝ} (ht : 0 < t) :
    (((stepAt n 0 (oneStep x)).map (stepMat G Ms R β K)).prod).trace /
        ((gramSlice G Ms R β (K := K)) ^ n).trace -
      (((stepAt (2 * n) 0 (oneStep x)).map (stepMat G Ms R β K)).prod).trace /
        ((gramSlice G Ms R β (K := K)) ^ (2 * n)).trace ≤
      t * (1 - (((gramSlice G Ms R β (K := K)) ^ n).trace ^ 2 /
        ((gramSlice G Ms R β (K := K)) ^ (2 * n)).trace)⁻¹) +
      (((List.replicate n (oneStep x)).map (stepMat G Ms R β K)).prod).trace /
        ((gramSlice G Ms R β (K := K)) ^ n).trace / t ^ (n - 1) := by
  rw [stepAt_prod G Ms R β K n 0, stepAt_prod G Ms R β K (2 * n) 0,
    List.map_replicate, List.prod_replicate]
  simp only [pow_zero, Matrix.one_mul, Nat.sub_zero]
  refine trace_shift (gramSlice_posSemidef G R β) ?_ hn
    (trace_gramSlice_pow_pos G R hβ Ms hn)
    (trace_gramSlice_pow_pos G R hβ Ms (by omega)) ht
  rcases x with e | q
  · rw [stepMat_oneStep_inl]
    exact .inr ⟨_,layerDiag_posSemidef _,rfl⟩
  · rw [stepMat_oneStep_inr]
    exact .inl (insGram_posSemidef G Ms R β
      (continuous_stepSlice G R β _) (stepSlice_nonneg G R hβ _))

/-- Shift of a layer term from the defect on the same pair of circles. -/
theorem layer_shift {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ i, NeZero (Ms i)] (n : ℕ) [NeZero n] [NeZero (2 * n)]
    (x : Link3D Ms ⊕ Plaquette3D Ms) {t : ℝ} (ht : 0 < t) :
    layerTerm G R β n Ms x - layerTerm G R β (2 * n) Ms x ≤
      t * (1 - (Real.exp (exactAxis0Defect G R β n Ms))⁻¹) +
        (β * (2 * (d : ℝ) + 1)) ^ n / t ^ (n - 1) := by
  classical
  have hn := NeZero.pos n
  have t1 := tendsto_word_expect G R hβ n Ms (word := stepAt n 0 (oneStep x))
    (stepAt_length n 0 hn (oneStep x))
  have t2 := tendsto_word_expect G R hβ (2 * n) Ms (word := stepAt (2 * n) 0 (oneStep x))
    (stepAt_length (2 * n) 0 (by omega) (oneStep x))
  have t3 := tendsto_word_expect G R hβ n Ms (word := List.replicate n (oneStep x))
    (List.length_replicate ..)
  have t4 := tendsto_trace_sq_div_trace_double G R hβ Ms n
  have ts := ((t4.inv₀ (Real.exp_pos _).ne').const_sub 1).const_mul t
  have h := le_of_tendsto_of_tendsto (t1.sub t2) (ts.add (t3.div_const (t ^ (n - 1))))
    (Filter.Eventually.of_forall fun K ↦ poly_shift G R hβ Ms (K := K) hn x ht)
  exact h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (all_copies G R hβ Ms n x) (by positivity)))

end Circle

section Boxes

private theorem optimize {n : ℕ} (hn : 0 < n) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ t : ℝ, 0 < t ∧ t * (1 - (Real.exp a)⁻¹) + c ^ n / t ^ (n - 1) ≤
      2 * c * a ^ (1 - (n : ℝ)⁻¹) := by
  let r := a ^ (n : ℝ)⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos ha _
  have he : r ^ n = a := Real.rpow_inv_natCast_pow ha.le hn.ne'
  have ht := div_pos hc hr
  have hm : 1 - (Real.exp a)⁻¹ ≤ a := by
    rw [← Real.exp_neg]
    linarith only [Real.add_one_le_exp (-a)]
  have hf : c ^ n / (c / r) ^ (n - 1) = (c / r) * a := by
    rw [div_eq_iff (pow_pos ht _).ne', mul_right_comm, ← pow_succ',
      Nat.sub_add_cancel hn, div_pow, he, div_mul_cancel₀ _ ha.ne']
  refine ⟨c / r,ht,?_⟩
  rw [hf, Real.rpow_sub ha, Real.rpow_one]
  exact (add_le_add (mul_le_mul_of_nonneg_left hm ht.le) le_rfl).trans_eq (by unfold r; ring)

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The positive part of the slope costs a power of the defect at the same side.
No comparison at a shorter time or at a smaller spatial side occurs. -/
theorem same_box {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))]
    (ha : 0 < swapDefect4D G (charPlaq G R) β (2 * N)) :
    defectSlope (charPlaq G R) β (2 * N) ≤
      3072 * (2 * (d : ℝ) + 1) * (N : ℝ) ^ 4 *
        swapDefect4D G (charPlaq G R) β (2 * N) ^ (1 - (↑(2 * N) : ℝ)⁻¹) := by
  obtain ⟨t,ht,hopt⟩ := optimize (NeZero.pos (2 * N)) ha
    (show 0 < β * (2 * (d : ℝ) + 1) by positivity)
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ ↦
    layer_shift G R hβ.le (slice4 N) (2 * N) x ht
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← (kernel_box_facts G R hβ.le N).1] at h
  have hu := h.trans (mul_le_mul_of_nonneg_left hopt (by positivity))
  apply le_of_mul_le_mul_left _ hβ
  rw [defectSlope_eq_meanAction_shift G R hβ N, mul_meanAction_shift_eq G R hβ.le]
  refine (mul_le_mul_of_nonneg_left hu (show 0 ≤ 4 * (N : ℝ) by positivity)).trans_eq ?_
  rw [Fintype.card_sum, (card_link3D_and_plaquette3D_slice4 N).1,
    (card_link3D_and_plaquette3D_slice4 N).2]
  push_cast
  ring

end Boxes

open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope)

local notation "A" => swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq

/-- Applied to the actual SU(2) Wilson boxes at a positive defect. -/
theorem su2_slope (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β) (ha : 0 < A β (2 * N)) :
    slope N β ≤ 15360 * (N : ℝ) ^ 4 * A β (2 * N) ^ (1 - (↑(2 * N) : ℝ)⁻¹) := by
  have h := same_box SU2Group su2FundRep hβ N ha
  rw [show 3072 * (2 * (↑(2 : ℕ) : ℝ) + 1) = 15360 by norm_num] at h
  exact h

/-- On every fixed positive slope band the defect is at least of order
the reciprocal volume. The threshold on the side is independent of β. -/
theorem defect_floor {p : ℝ} (hp : 0 < p) :
    ∀ᶠ N : ℕ in atTop, ∀ β : ℝ, 0 < β → 0 < A β (2 * N) → p ≤ slope N β →
      p ≤ 30720 * (N : ℝ) ^ 4 * A β (2 * N) := by
  have hlim := (tendsto_pow_const_mul_const_pow_of_lt_one 4
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)).const_mul 15360
  rw [mul_zero] at hlim
  filter_upwards [eventually_gt_atTop (0 : ℕ), hlim.eventually_lt_const hp] with N hN hs
  intro β hβ ha hS
  have : NeZero N := ⟨hN.ne'⟩
  let r := A β (2 * N) ^ (↑(2 * N) : ℝ)⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos ha _
  have he : r ^ (2 * N) = A β (2 * N) := Real.rpow_inv_natCast_pow ha.le (by omega)
  have hu := hS.trans (su2_slope N hβ ha)
  rw [Real.rpow_sub ha, Real.rpow_one] at hu
  change p ≤ 15360 * (N : ℝ) ^ 4 * (A β (2 * N) / r) at hu
  rcases le_total (1 / 2 : ℝ) r with h | h
  · have hx : A β (2 * N) / r ≤ 2 * A β (2 * N) := by
      rw [div_le_iff₀ hr]
      linarith only [mul_le_mul_of_nonneg_left h ha.le]
    exact hu.trans ((mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq (by ring))
  · have hx : A β (2 * N) / r = r ^ (2 * N - 1) := by
      rw [div_eq_iff hr.ne', ← pow_succ, Nat.sub_add_cancel (by omega), he]
    have hb : A β (2 * N) / r ≤ (1 / 2 : ℝ) ^ N := by
      rw [hx]
      exact (pow_le_pow_left₀ hr.le h _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    exact False.elim (hs.not_ge (hu.trans ((mul_le_mul_of_nonneg_left hb
      (by positivity)).trans_eq (by ring))))

end
end Aperanton.SameBoxPowerBoundForTheRisingWilsonSlope4D
