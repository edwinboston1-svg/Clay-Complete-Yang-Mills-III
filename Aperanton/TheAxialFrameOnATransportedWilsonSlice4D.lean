/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TransportedWilsonPlaquettesOnAnEntireSlice4D
import Aperanton.ExteriorCurlControlAtTheSquareRootOfTheFaceCount4D

/-!
# Returning a transported cut to the Wilson axial frame

Transport the axis through a list of at most L edges. Each axial
edge costs at most 4 W + 1 in the comparison by plaquette deficits.
For each weighted reading the frame error has fourth moment, after
multiplication by β², at most 256 C A⁴ / β² with
A = (L+1)(4 W+1). The plaquette deficits need no independence.

For any injective family of endpoints on the cut the main term uses
the square sum of the weights, while the transport error uses only
their sum. All integrals are in the unmodified Wilson measure.
-/

namespace Aperanton.TheAxialFrameOnATransportedWilsonSlice4D

open MeasureTheory Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.SliceInsertionTrace4D Aperanton.BondMoveDecimation4D
open Aperanton.LayerBlockSplit4D Aperanton.PositiveFormShift Aperanton.LayerReflectionForm4D
open Aperanton.LayerReflectionConfig4D Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D Aperanton.CarrierSmallBallRate4D
open Aperanton.ReflectionEstimateForMovingWilsonDirections4D

open Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D
open Aperanton.ExponentialMomentsOfTransportedWilsonCurrents4D
open Aperanton.ClayYangMillsDefs Aperanton

open Aperanton.UniformFourthMomentOfTransportedPauliCurrentsOnACut4D
open Aperanton.Peristrophe Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ConditionalWilsonIdentitiesInTransportedPauliFrames4D (field field_cont)
open Aperanton.TheConditionalDivergenceOfWilsonCurvatureInOneAxialFrame4D
open Aperanton.TheQuadraticForceTestForDissipationInAWilsonShell4D (law full integrable)

open Aperanton.TransportedWilsonPlaquettesOnAnEntireSlice4D
open Aperanton.LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D
open Aperanton.ExteriorApproximationForTheWilsonResidualPower4D
  (costField costField_cont)
open Aperanton.ExteriorCurlControlAtTheSquareRootOfTheFaceCount4D
  (fourthBound fourth_defect cost_fourth)
open Aperanton.TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D (fourth)
open Aperanton.TheFourthMomentOfAWilsonShellAverageByLines4D (fourth_sum)

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
variable {M m T L W : ℕ} [NeZero M] {β Q A : ℝ}
local notation "N" => cube4 M
local notation "Ω" => (Link4D N → G₂)
local notation "P" => Plaquette4D N
local notation "S" => Site4D N

/-! ## Comparison by the area of an axial path -/

omit [NeZero M] in
theorem lastSite_coord (x : S) (u : List (Fin 4)) (i : Fin 4) :
    lastSite x u i = x i + ((u.count i : ℕ) : ZMod (N i)) := by
  induction u with
  | nil => simp [lastSite]
  | cons a u ih =>
    by_cases h : i = a
    · subst i
      simp [lastSite,shiftSite4D,ih,add_assoc]
    simp [lastSite,shiftSite4D,h,ih,Ne.symm h]

theorem lastSite_bound (x v : S) (u : List (Fin 4)) (i : Fin 4) :
    ((lastSite x u + v) i).val ≤ ((x + v) i).val + u.length := by
  rw [←lastSite_add,lastSite_coord]
  rw [ZMod.val_add,ZMod.val_natCast,Nat.add_mod_mod]
  exact (Nat.mod_le _ _).trans (Nat.add_le_add_left List.count_le_length _)

def price (W L : ℕ) := ((L : ℝ) + 1) * (4 * (W : ℝ) + 1)

theorem route_area (x v : S) (u : List (Fin 4)) (hM : W ≤ M)
    (hc : ∀ i, ((x + v) i).val + u.length < W) :
    AreaBound (price W u.length) (fun U ↦ site v x U * carried x U u)
      (site v (lastSite x u)) := by
  induction u with
  | nil =>
    simp only [lastSite,carried,mul_one]
    exact AreaBound.refl _ _
  | cons a u ih =>
    simp only [List.length_cons] at hc ⊢
    have h₁ := ih (fun i ↦ by have := hc i; omega)
    let y := lastSite x u
    have hy (i : Fin 4) : ((y + v) i).val + 1 < W := by
      have h : ((y + v) i).val ≤ ((x + v) i).val + u.length := lastSite_bound x v u i
      have := hc i
      omega
    have hx : inBox4D W (y + v) := fun i ↦ by have := hy i; omega
    have h₂ := (adjacent v y a ((hy a).trans_le hM)).mono (by positivity)
      (add_le_add (height_le hx) le_rfl)
    have h₃ := h₁.trans h₂ (by unfold price; positivity) (by positivity)
    rw [show price W (u.length + 1) = price W u.length + (4 * (W : ℝ) + 1) by
      unfold price; push_cast; ring]
    refine h₃.change fun U ↦ ?_
    simp only [carried,lastSite,←mul_assoc]
    rw [←pairDeficit_mul_right su2FundRep
      (site v x U * carried x U u) (site v (shiftSite4D y a) U * (U (y,a))⁻¹) (U (y,a)),
      inv_mul_cancel_right]

/-! ## Fourth moment of the error in a reading -/

def axisValue (p : P) (i : Fin 3) (f : C(Ω, G₂)) : C(Ω, ℝ) :=
  ⟨field (fun _ ↦ f) i p,field_cont (b := fun _ ↦ f) (fun _ ↦ f.continuous) i p⟩

theorem axis_error (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (ha : 0 < A)
    (p : P) (i : Fin 3) (f g : C(Ω, G₂)) (h : AreaBound A f g) :
    fourth β (axisValue p i f - axisValue p i g) ≤ 256 * A ^ 4 * fourthBound / β ^ 2 := by
  obtain ⟨w,hw,hs,hz⟩ := h
  let X := axisValue p i f - axisValue p i g
  let Y := costField w
  have h₁ (U : Ω) : X U ^ 2 ≤ 16 * Y U * defect p U :=
    (field_distance (fun _ ↦ f) (fun _ ↦ g) i p U).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hz U) (by norm_num))
        (defect_nn p U))
  have h₂ (U : Ω) : A ^ 4 * X U ^ 4 ≤
      128 * (Y U ^ 4 + A ^ 8 * defect p U ^ 4) := by
    have hq := pow_le_pow_left₀ (sq_nonneg _) (h₁ U) 2
    linarith only [mul_le_mul_of_nonneg_left hq (show 0 ≤ A ^ 4 by positivity),
      sq_nonneg (Y U ^ 2 - A ^ 4 * defect p U ^ 2)]
  have hy := integrable β ((costField_cont w).pow 4)
  have hp := (integrable β ((defect_cont p).pow 4)).const_mul (A ^ 8)
  have h₃ := integral_mono ((integrable β (X.continuous.pow 4)).const_mul (A ^ 4))
    ((hy.add hp).const_mul 128) h₂
  rw [integral_const_mul,integral_const_mul,integral_add' hy hp,integral_const_mul] at h₃
  simp only [Pi.pow_apply] at h₃
  have h₄ := fourth_defect he hm hb p
  simp only [mul_pow,integral_const_mul] at h₄
  have h₅ := cost_fourth he hm hb w hw hs
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < A ^ 4)
  change A ^ 4 * (β ^ 2 * (∫ U, X U ^ 4 ∂law M β) * β ^ 2) ≤ _
  linarith only [h₅,mul_le_mul_of_nonneg_left h₃ (show 0 ≤ β ^ 4 by positivity),
    mul_le_mul_of_nonneg_left h₄ (show 0 ≤ A ^ 8 by positivity)]

theorem fourth_plus (β : ℝ) (F G : C(Ω, ℝ)) :
    fourth β (F + G) ≤ 8 * (fourth β F + fourth β G) := by
  have h (U : Ω) : (F+G) U ^ 4 ≤ 8 * (F U ^ 4 + G U ^ 4) := by
    rw [ContinuousMap.add_apply]
    have hh : (F U + G U) ^ 2 ≤ 2 * (F U ^ 2 + G U ^ 2) := by
      linarith only [sq_nonneg (F U - G U)]
    linarith only [pow_le_pow_left₀ (sq_nonneg _) hh 2,sq_nonneg (F U ^ 2 - G U ^ 2)]
  have hF := integrable β (F.continuous.pow 4)
  have hG := integrable β (G.continuous.pow 4)
  have hp := integral_mono (integrable β ((F+G).continuous.pow 4)) ((hF.add hG).const_mul 8) h
  rw [integral_const_mul,integral_add' hF hG] at hp
  simp only [Pi.pow_apply] at hp
  unfold TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D.fourth
  linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg β)]

/-! ## Apply a single cut estimate to all the transports -/

def carriedFrame (v x : S) (u : List (Fin 4)) : C(Ω, G₂) :=
  ⟨fun U ↦ site v x U * carried x U u,(site_cont v x).mul (carried_cont x u)⟩

def directFrame (v y : S) : C(Ω, G₂) := ⟨site v y,site_cont v y⟩

def axialReading (v y : S) (l k : Fin 4) (h : l < k) (i : Fin 3) :=
  axisValue (y,⟨(l,k),h⟩) i (directFrame v y)

def carriedReading (v x : S) (u : List (Fin 4)) (l k : Fin 4) (h : l < k) (i : Fin 3) :=
  axisValue (lastSite x u,⟨(l,k),h⟩) i (carriedFrame v x u)

theorem carried_fourth (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (v x : S) (l k : Fin 4) (h : l < k) (routes : Fin T → List (Fin 4))
    (w : Fin T → ℝ) (j : Fin 3)
    (hi : Function.Injective (fun t ↦ lastSite x (routes t))) (hn : ∀ t, ∀ a ∈ routes t, a ≠ k)
    (hq : 0 < Q) (hw : ∑ t, w t ^ 2 ≤ Q) (hL : ∀ t, (routes t).length ≤ T)
    (ht : 32 * (T : ℝ) ^ 3 ≤ β) :
    fourth β (∑ t, w t • carriedReading v x (routes t) l k h j) ≤
      9 * (Q ^ 2 * cutConstant) := by
  let X := ∑ t, w t • carriedReading v x (routes t) l k h j
  let Y (i : Fin 3) (U : Ω) := sliceSum x routes l k h w i U ^ 4
  have hy (i : Fin 3) : Continuous (Y i) := (slice_cont x routes l k h w i).pow 4
  have hs : Continuous (fun U ↦ ∑ i, Y i U) := continuous_finsetSum _ fun i _ ↦ hy i
  have hm' (U : Ω) : X U ^ 4 ≤ 3 * ∑ i, Y i U := by
    unfold X
    rw [ContinuousMap.sum_apply]
    exact common_fourth Finset.univ w (site v x U) (fun t ↦ carried x U (routes t))
      (fun t ↦ plaquetteHolonomy4D U (lastSite x (routes t),⟨(l,k),h⟩)) j
  have hh := integral_mono (integrable β (X.continuous.pow 4))
    ((integrable β hs).const_mul 3) hm'
  rw [integral_const_mul,integral_finsetSum _ (fun i _ ↦ integrable β (hy i))] at hh
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg β)).trans ?_
  rw [mul_left_comm,Finset.mul_sum]
  have hu (i : Fin 3) (_ : i ∈ Finset.univ) :
      β ^ 2 * ∫ U, Y i U ∂law M β ≤ Q ^ 2 * cutConstant := by
    rw [full β (hy i)]
    exact slice_fourth he hm hb x l k h routes w i hi hn hq hw hL ht
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hu) (by norm_num : (0 : ℝ) ≤ 3)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

def cutPrice (W L : ℕ) (β Q B : ℝ) :=
  8 * (B ^ 4 * (256 * price W L ^ 4 * fourthBound / β ^ 2) + 9 * (Q ^ 2 * cutConstant))

theorem axial_slice (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (v x : S) (l k : Fin 4) (h : l < k) (routes : Fin T → List (Fin 4))
    (w : Fin T → ℝ) (j : Fin 3) (B : ℝ)
    (hi : Function.Injective (fun t ↦ lastSite x (routes t))) (hn : ∀ t, ∀ a ∈ routes t, a ≠ k)
    (hq : 0 < Q) (hw : ∑ t, w t ^ 2 ≤ Q) (hL : ∀ t, (routes t).length ≤ L) (hT : L ≤ T)
    (ht : 32 * (T : ℝ) ^ 3 ≤ β) (hnn : ∀ t, 0 ≤ w t) (hs : ∑ t, w t ≤ B)
    (hM : W ≤ M) (hc : ∀ i, ((x + v) i).val + L < W) :
    fourth β (∑ t, w t • axialReading v (lastSite x (routes t)) l k h j) ≤
      cutPrice W L β Q B := by
  let Z (t : Fin T) := axialReading v (lastSite x (routes t)) l k h j
  let Y (t : Fin T) := carriedReading v x (routes t) l k h j
  let X (t : Fin T) := Z t - Y t
  let a := 256 * price W L ^ 4 * fourthBound / β ^ 2
  have hE (t : Fin T) (_ : t ∈ Finset.univ) : fourth β (X t) ≤ a := by
    have ha := route_area x v (routes t) hM (fun i ↦ (Nat.add_le_add_left (hL t) _).trans_lt
      (hc i))
    have hp : price W (routes t).length ≤ price W L := by
      unfold price
      gcongr
      exact hL t
    exact axis_error he hm hb (by unfold price; positivity) _ _
      (directFrame v (lastSite x (routes t))) (carriedFrame v x (routes t))
      (ha.symm.mono (by unfold price; positivity) hp)
  have hA := (fourth_sum Finset.univ w (fun t _ ↦ hnn t) X hE).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun t _ ↦ hnn t) hs 4)
      (show 0 ≤ a by unfold a fourthBound; positivity))
  have hB := carried_fourth he hm hb v x l k h routes w j hi hn hq hw
    (fun t ↦ (hL t).trans hT) ht
  have hsum : (∑ t, w t • Z t) = (∑ t, w t • X t) + (∑ t, w t • Y t) := by
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [←smul_add]; simp [X]
  rw [show (∑ t, w t • axialReading v (lastSite x (routes t)) l k h j) =
      (∑ t, w t • X t) + (∑ t, w t • Y t) from hsum]
  exact (fourth_plus β _ _).trans (mul_le_mul_of_nonneg_left (add_le_add hA hB) (by norm_num))

end
end Aperanton.TheAxialFrameOnATransportedWilsonSlice4D
