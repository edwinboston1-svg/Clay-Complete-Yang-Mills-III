/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.StraightLinesOfSignedWilsonPlaquettesInEveryPlane4D

/-!
# Fourth moment of transported Wilson plaquettes on one whole cut

Use every spatial link on the cut whose base occurs in the sum.
The paths from one anchor may cross, share edges and use all three
directions of the cut. Only the endpoints need be distinct. Permuting
the normal direction with time gives the estimate in every orientation.
The weights are arbitrary reals of square sum at most Q.

The lists run from the anchor to each base in reverse order. Prepending
a coordinate therefore takes one more step at the endpoint.
-/

namespace Aperanton.TransportedWilsonPlaquettesOnAnEntireSlice4D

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

open Aperanton.StraightLinesOfSignedWilsonPlaquettesInEveryPlane4D
  (start plane_inv reading_inv)

set_option autoImplicit false
noncomputable section


local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

variable {T : ℕ} {β Q : ℝ}

section Routes
variable {N : Fin 4 → ℕ}

def lastSite (x : Site4D N) : List (Fin 4) → Site4D N
  | [] => x
  | a :: u => shiftSite4D (lastSite x u) a

def carried (x : Site4D N) (U : Link4D N → G₂) : List (Fin 4) → G₂
  | [] => 1
  | a :: u => carried x U u * U (lastSite x u,a)

def sliceSum (x : Site4D N) (routes : Fin T → List (Fin 4))
    (l k : Fin 4) (h : l < k) (w : Fin T → ℝ) (i : Fin 3) (U : Link4D N → G₂) :=
  readSum Finset.univ w (fun t ↦ carried x U (routes t))
    (fun t ↦ plaquetteHolonomy4D U (lastSite x (routes t),⟨(l,k),h⟩)) i

theorem lastSite_add (x v : Site4D N) (u : List (Fin 4)) :
    lastSite (x + v) u = lastSite x u + v := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [lastSite,ih,shiftSite4D_add,lastSite]

theorem carried_add (x v : Site4D N) (U : Link4D N → G₂) (u : List (Fin 4)) :
    carried (x + v) (shiftConfig v U) u = carried x U u := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [carried,ih,lastSite_add,shiftConfig_apply,carried]

theorem slice_add (x v : Site4D N) (routes : Fin T → List (Fin 4))
    (l k : Fin 4) (h : l < k) (w : Fin T → ℝ) (i : Fin 3) (U : Link4D N → G₂) :
    sliceSum (x + v) routes l k h w i (shiftConfig v U) = sliceSum x routes l k h w i U := by
  simp only [sliceSum,readSum,carried_add,lastSite_add,plaquetteHolonomy4D_shiftConfig]

theorem lastSite_perm (σ : Equiv.Perm (Fin 4)) (x : Site4D N) (u : List (Fin 4)) :
    permSitePull σ (lastSite x (u.map σ)) = lastSite (permSitePull σ x) u := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.map_cons,lastSite,permSitePull_shift,ih,lastSite]

theorem carried_perm (σ : Equiv.Perm (Fin 4)) (x : Site4D N) (U : Link4D (N ∘ σ) → G₂)
    (u : List (Fin 4)) :
    carried x (permLinkConfig G₂ σ U) (u.map σ) = carried (permSitePull σ x) U u := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.map_cons,carried,ih,permLinkConfig_apply,lastSite_perm,carried]

theorem slice_perm (σ : Equiv.Perm (Fin 4)) (x : Site4D N)
    (u : Fin T → List (Fin 4)) (b : Fin 3)
    (h : σ b.succ < σ 0) (w : Fin T → ℝ) (i : Fin 3) (U : Link4D (N ∘ σ) → G₂) :
    sliceSum x (fun t ↦ (u t).map σ) (σ b.succ) (σ 0) h w i (permLinkConfig G₂ σ U) =
      -sliceSum (permSitePull σ x) u 0 b.succ b.succ_pos w i U := by
  simp only [sliceSum,readSum,carried_perm,plane_inv,lastSite_perm,reading_inv,mul_neg,
    Finset.sum_neg_distrib]

theorem carried_cont (x : Site4D N) (u : List (Fin 4)) :
    Continuous (fun U ↦ carried x U u) := by
  induction u with
  | nil => exact continuous_const
  | cons a u ih => exact ih.mul (continuous_apply _)

theorem slice_cont (x : Site4D N) (u : Fin T → List (Fin 4))
    (l k : Fin 4) (h : l < k) (w : Fin T → ℝ) (i : Fin 3) :
    Continuous (sliceSum x u l k h w i) := by
  unfold sliceSum readSum
  apply continuous_finsetSum
  intro t _
  apply Continuous.mul continuous_const
  have hp := carried_cont x (u t)
  have hu := continuous_plaquetteHolonomy4D G₂ (lastSite x (u t),⟨(l,k),h⟩)
  have hg := (hp.inv.mul (continuous_const (y := axis i))).mul hp
  have hs := continuous_charPlaq G₂ su2FundRep
  exact ((hs.comp (hg.mul hu.inv)).sub (hs.comp (hg.inv.mul hu.inv))).div_const 2

end Routes

section Cut
variable {Ms : Fin 3 → ℕ} {m : ℕ}
local notation "D" => cons4 (2 * (m + 1)) Ms

def base3 (Ms : Fin 3 → ℕ) : List (Fin 3) → Site3D Ms
  | [] => 0
  | a :: u => shiftSite3D (base3 Ms u) a

def word3 (Ms : Fin 3 → ℕ) : List (Fin 3) → Word Ms
  | [] => []
  | a :: u => word3 Ms u ++ [((base3 Ms u,a),true)]

theorem word3_length (Ms : Fin 3 → ℕ) (u : List (Fin 3)) :
    (word3 Ms u).length = u.length := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [word3,ih]

theorem lastSite_start (Ms : Fin 3 → ℕ) (m : ℕ) (u : List (Fin 3)) :
    lastSite (start Ms m) (u.map Fin.succ) =
      consSite4D (timeLo m (Fin.last m)) (base3 Ms u) := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.map_cons,lastSite,ih,shiftSite4D_cons_succ,base3]

theorem carried_start (U : Link4D D → G₂) (u : List (Fin 3)) :
    carried (start Ms m) U (u.map Fin.succ) = path (lo U) (word3 Ms u) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.map_cons,carried,ih,lastSite_start,word3]
    simp [path,lo,sliceAt]

theorem slice_start (U : Link4D D → G₂) (u : Fin T → List (Fin 3))
    (b : Fin 3) (w : Fin T → ℝ) (i : Fin 3) :
    sliceSum (start Ms m) (fun t ↦ (u t).map Fin.succ) 0 b.succ b.succ_pos w i U =
      cutSum m (fun t ↦ (base3 Ms (u t),b)) w (fun t ↦ word3 Ms (u t)) i U := by
  simp only [sliceSum,readSum,carried_start,lastSite_start]
  rfl

theorem position_inj (x : Site4D D) (u : Fin T → List (Fin 3)) (b : Fin 3)
    (hi : Function.Injective (fun t ↦ lastSite x ((u t).map Fin.succ))) :
    Function.Injective (fun t ↦ ((base3 Ms (u t),b) : Link3D Ms)) := by
  intro s t h
  have e : base3 Ms (u s) = base3 Ms (u t) := congrArg Prod.fst h
  let v := x - start Ms m
  have hx : x = start Ms m + v := by unfold v; abel
  apply hi
  dsimp only
  rw [hx,lastSite_add,lastSite_add,lastSite_start,lastSite_start,e]

end Cut

def BasisEstimate (N : Fin 4 → ℕ) [∀ k, NeZero (N k)] (u : Fin T → List (Fin 3))
    (b : Fin 3) (w : Fin T → ℝ) (i : Fin 3) (β Q : ℝ) :=
  ∀ x : Site4D N, Function.Injective (fun t ↦ lastSite x ((u t).map Fin.succ)) →
    β ^ 2 * ymExpect4D G₂ χ β N
      (fun U ↦ sliceSum x (fun t ↦ (u t).map Fin.succ) 0 b.succ b.succ_pos w i U ^ 4) ≤
        Q ^ 2 * cutConstant

theorem at_cut {Ms : Fin 3 → ℕ} [∀ k, NeZero (Ms k)] {m : ℕ}
    (hm : 0 < m) (hM : ∀ i, ∃ k, Ms i = 2 * k ∧ 2 ≤ k) (hb : 0 < β)
    (u : Fin T → List (Fin 3)) (b : Fin 3) (w : Fin T → ℝ) (i : Fin 3)
    (hq : 0 < Q) (hw : ∑ t, w t ^ 2 ≤ Q) (hL : ∀ t, (u t).length ≤ T)
    (ht : 32 * (T : ℝ) ^ 3 ≤ β) :
    BasisEstimate (cons4 (2 * (m + 1)) Ms) u b w i β Q := by
  intro x hi
  let y := start Ms m
  let v := x - y
  have h := cut_fourth hm hM hb (position_inj x u b hi) w
    (fun t ↦ word3 Ms (u t)) i hq hw
    (fun t ↦ (word3_length Ms (u t)).le.trans (hL t)) ht
  have he : x = y + v := by unfold v; abel
  rw [he,← ymExpect4D_shiftConfig χ β v]
  simp only [slice_add,y,slice_start]
  exact h

theorem at_cube {M m : ℕ} [NeZero M] (he : M = 2 * m) (hm : 2 ≤ m)
    (hb : 0 < β) (u : Fin T → List (Fin 3)) (b : Fin 3) (w : Fin T → ℝ) (i : Fin 3)
    (hq : 0 < Q) (hw : ∑ t, w t ^ 2 ≤ Q) (hL : ∀ t, (u t).length ≤ T)
    (ht : 32 * (T : ℝ) ^ 3 ≤ β) :
    BasisEstimate (cube4 M) u b w i β Q := by
  let Ms : Fin 3 → ℕ := fun _ ↦ M
  have ee : cube4 M = cons4 (2 * (m - 1 + 1)) Ms := by
    funext j
    refine Fin.cases ?_ (fun _ ↦ rfl) j
    rw [cons4_zero]
    change M = _
    omega
  let hh : ∀ k, NeZero (Ms k) := fun _ ↦ inferInstanceAs (NeZero M)
  have h := at_cut (Ms := Ms) (m := m - 1) (by omega)
    (fun _ ↦ ⟨m,he,hm⟩) hb u b w i hq hw hL ht
  exact (show ∀ (D : Fin 4 → ℕ) [∀ k, NeZero (D k)],
      D = cons4 (2 * (m - 1 + 1)) Ms → BasisEstimate D u b w i β Q from
    fun D _ eq ↦ by subst D; exact h) (cube4 M) ee

theorem route_change (σ : Equiv.Perm (Fin 4)) (u : List (Fin 4))
    (h : ∀ a ∈ u, a ≠ σ 0) :
    ∃ v : List (Fin 3), (v.map Fin.succ).map σ = u := by
  induction u with
  | nil => exact ⟨[],rfl⟩
  | cons a u ih =>
    have ha : σ.symm a ≠ 0 := fun e ↦
      h a List.mem_cons_self (by simpa using congrArg σ e)
    obtain ⟨v,hv⟩ := ih (fun b hb ↦ h b (List.mem_cons_of_mem _ hb))
    exact ⟨(σ.symm a).pred ha :: v,by
      rw [List.map_cons,List.map_cons,Fin.succ_pred,Equiv.apply_symm_apply,hv]⟩

theorem slice_fourth {M m : ℕ} [NeZero M] (he : M = 2 * m) (hm : 2 ≤ m)
    (hb : 0 < β) (x : Site4D (cube4 M)) (l k : Fin 4) (h : l < k)
    (routes : Fin T → List (Fin 4)) (w : Fin T → ℝ) (i : Fin 3)
    (hi : Function.Injective (fun t ↦ lastSite x (routes t))) (hn : ∀ t, ∀ a ∈ routes t, a ≠ k)
    (hq : 0 < Q) (hw : ∑ t, w t ^ 2 ≤ Q) (hL : ∀ t, (routes t).length ≤ T)
    (ht : 32 * (T : ℝ) ^ 3 ≤ β) :
    β ^ 2 * ymExpect4D G₂ χ β (cube4 M)
      (fun U ↦ sliceSum x routes l k h w i U ^ 4) ≤ Q ^ 2 * cutConstant := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 k
  have hs : σ 0 = k := Equiv.swap_apply_left _ _
  have hl : σ.symm l ≠ 0 := fun e ↦ h.ne (by simpa [hs] using congrArg σ e)
  let b := (σ.symm l).pred hl
  have heq : σ b.succ = l := by unfold b; rw [Fin.succ_pred,Equiv.apply_symm_apply]
  have hbk : σ b.succ < σ 0 := by rwa [heq,hs]
  choose u hu using fun t ↦ route_change σ (routes t)
    (fun a ha ↦ by rw [hs]; exact hn t a ha)
  have hu' : (fun t ↦ ((u t).map Fin.succ).map σ) = routes := funext hu
  have hi' : Function.Injective
      (fun t ↦ lastSite (permSitePull σ x) ((u t).map Fin.succ)) := by
    intro s t e
    apply hi
    dsimp only
    apply (permSitePull σ).injective
    rw [←hu s,←hu t,lastSite_perm,lastSite_perm]
    exact e
  have ht' (t) : (u t).length ≤ T := by
    simpa only [List.length_map] using (show (((u t).map Fin.succ).map σ).length ≤ T by
      rw [hu]; exact hL _)
  have hp (U : Link4D (cube4 M ∘ σ) → G₂) :
      sliceSum x routes l k h w i (permLinkConfig G₂ σ U) =
        -sliceSum (permSitePull σ x) (fun t ↦ (u t).map Fin.succ) 0 b.succ b.succ_pos w i U := by
    simpa only [hu',heq,hs] using
      slice_perm σ x (fun t ↦ (u t).map Fin.succ) b hbk w i U
  rw [←ymExpect4D_perm_axes G₂ (charPlaq_inv G₂ su2FundRep) β (cube4 M) σ]
  simp only [hp,Even.neg_pow (by norm_num : Even 4)]
  exact at_cube he hm hb u b w i hq hw ht' ht (permSitePull σ x) hi'

end
end Aperanton.TransportedWilsonPlaquettesOnAnEntireSlice4D
