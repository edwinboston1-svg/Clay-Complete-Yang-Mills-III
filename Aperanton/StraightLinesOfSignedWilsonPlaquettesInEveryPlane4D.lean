/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.UniformFourthMomentOfTransportedPauliCurrentsOnACut4D
import Aperanton.TheConditionalDivergenceOfWilsonCurvatureInOneAxialFrame4D

/-!
# Straight lines of signed Wilson plaquettes in every plane

Use the larger of the two plaquette directions as the cut normal.
The axial direction zero then lies in the cut. Transposing the axes
reverses the orientation of the plaquette and changes the sign of
each reading. Distinct sites on the line give distinct links on the
cut. Transport words follow the straight segment.

The translated axial frame factors on that segment as a single
configuration-dependent rotation times the successive transports.
For any weights of squared norm at most Q this bounds beta squared
times the fourth moment of the axial sum by 9 Q^2 cutConstant when
32 T^3 ≤ beta and the T steps stay in the chart.
-/

namespace Aperanton.StraightLinesOfSignedWilsonPlaquettesInEveryPlane4D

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

set_option autoImplicit false
noncomputable section


local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

/-! ## Path transport along a coordinate line -/

variable {T : ℕ} {β Q : ℝ}

section General

variable {N : Fin 4 → ℕ}

def walk (x : Site4D N) (a : Fin 4) : ℕ → Site4D N
  | 0 => x
  | n + 1 => shiftSite4D (walk x a n) a

def transport (x : Site4D N) (a : Fin 4) (U : Link4D N → G₂) : ℕ → G₂
  | 0 => 1
  | n + 1 => transport x a U n * U (walk x a n, a)

def sectionSum (x : Site4D N) (a l k : Fin 4) (h : l < k) (w : Fin T → ℝ)
    (i : Fin 3) (U : Link4D N → G₂) :=
  readSum Finset.univ w (fun t ↦ transport x a U t)
    (fun t ↦ plaquetteHolonomy4D U (walk x a t,⟨(l,k),h⟩)) i

theorem walk_add (x v : Site4D N) (a : Fin 4) (t : ℕ) :
    walk (x + v) a t = walk x a t + v := by
  induction t with
  | zero => rfl
  | succ t ih => rw [walk,ih,shiftSite4D_add,walk]

theorem transport_add (x v : Site4D N) (a : Fin 4) (U : Link4D N → G₂) (t : ℕ) :
    transport (x + v) a (shiftConfig v U) t = transport x a U t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [transport,ih,walk_add,shiftConfig_apply,transport]

theorem section_add (x v : Site4D N) (a l k : Fin 4) (h : l < k) (w : Fin T → ℝ)
    (i : Fin 3) (U : Link4D N → G₂) :
    sectionSum (x + v) a l k h w i (shiftConfig v U) = sectionSum x a l k h w i U := by
  simp only [sectionSum,readSum,transport_add,walk_add,plaquetteHolonomy4D_shiftConfig]

theorem walk_perm (σ : Equiv.Perm (Fin 4)) (x : Site4D N) (a : Fin 4) (t : ℕ) :
    permSitePull σ (walk x (σ a) t) = walk (permSitePull σ x) a t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [walk,permSitePull_shift,ih,walk]

theorem transport_perm (σ : Equiv.Perm (Fin 4)) (x : Site4D N) (a : Fin 4)
    (U : Link4D (N ∘ σ) → G₂) (t : ℕ) :
    transport x (σ a) (permLinkConfig G₂ σ U) t = transport (permSitePull σ x) a U t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [transport,ih,permLinkConfig_apply,walk_perm,transport]

theorem plane_inv (σ : Equiv.Perm (Fin 4)) (x : Site4D N) (b : Fin 3)
    (h : σ b.succ < σ 0) (U : Link4D (N ∘ σ) → G₂) :
    plaquetteHolonomy4D (permLinkConfig G₂ σ U) (x,⟨(σ b.succ,σ 0),h⟩) =
      (plaquetteHolonomy4D U (permSitePull σ x,⟨(0,b.succ),b.succ_pos⟩))⁻¹ := by
  simp only [plaquetteHolonomy4D,permLinkConfig_apply,permSitePull_shift]
  group

theorem reading_inv (g : G₂) (i : Fin 3) (x : G₂) : reading g i x⁻¹ = -reading g i x := by
  rw [reading,reading,reverse_current]

theorem section_perm (σ : Equiv.Perm (Fin 4)) (x : Site4D N) (a b : Fin 3)
    (h : σ b.succ < σ 0) (w : Fin T → ℝ) (i : Fin 3) (U : Link4D (N ∘ σ) → G₂) :
    sectionSum x (σ a.succ) (σ b.succ) (σ 0) h w i (permLinkConfig G₂ σ U) =
      -sectionSum (permSitePull σ x) a.succ 0 b.succ b.succ_pos w i U := by
  simp only [sectionSum,readSum,transport_perm,plane_inv,walk_perm,reading_inv,mul_neg,
    Finset.sum_neg_distrib]

theorem transport_cont (x : Site4D N) (a : Fin 4) (t : ℕ) :
    Continuous (fun U ↦ transport x a U t) := by
  induction t with
  | zero => exact continuous_const
  | succ t ih => exact ih.mul (continuous_apply _)

theorem section_cont (x : Site4D N) (a l k : Fin 4) (h : l < k) (w : Fin T → ℝ)
    (i : Fin 3) : Continuous (sectionSum x a l k h w i) := by
  unfold sectionSum readSum
  apply continuous_finsetSum
  intro t _
  apply Continuous.mul continuous_const
  have hp := transport_cont x a t
  have hu := continuous_plaquetteHolonomy4D G₂ (walk x a t,⟨(l,k),h⟩)
  have hg := (hp.inv.mul (continuous_const (y := axis i))).mul hp
  have hs := continuous_charPlaq G₂ su2FundRep
  exact ((hs.comp (hg.mul hu.inv)).sub (hs.comp (hg.inv.mul hu.inv))).div_const 2

end General

/-! ## Realizing the straight transport at a reflection cut -/

section Cut

variable {Ms : Fin 3 → ℕ} {m : ℕ}
local notation "D" => cons4 (2 * (m + 1)) Ms

def spatial (Ms : Fin 3 → ℕ) (a : Fin 3) : ℕ → Site3D Ms
  | 0 => 0
  | t + 1 => shiftSite3D (spatial Ms a t) a

def spatialWord (Ms : Fin 3 → ℕ) (a : Fin 3) : ℕ → Word Ms
  | 0 => []
  | t + 1 => spatialWord Ms a t ++ [((spatial Ms a t,a),true)]

def start (Ms : Fin 3 → ℕ) (m : ℕ) : Site4D (cons4 (2 * (m + 1)) Ms) :=
  consSite4D (timeLo m (Fin.last m)) 0

theorem spatial_axis (Ms : Fin 3 → ℕ) (a : Fin 3) (t : ℕ) :
    spatial Ms a t a = (t : ZMod (Ms a)) := by
  induction t with
  | zero => simp [spatial]
  | succ t ih => simp only [spatial,shiftSite3D,Function.update_self,ih,Nat.cast_succ]

def positions (Ms : Fin 3 → ℕ) (a b : Fin 3) (t : Fin T) : Link3D Ms :=
  (spatial Ms a t,b)

theorem positions_inj [∀ i, NeZero (Ms i)] (a b : Fin 3) (ht : T ≤ Ms a) :
    Function.Injective (positions (T := T) Ms a b) := by
  intro i j hij
  have hh := congrArg (fun e : Link3D Ms ↦ (e.1 a).val) hij
  change (spatial Ms a i a).val = (spatial Ms a j a).val at hh
  rw [spatial_axis,spatial_axis,ZMod.val_natCast_of_lt (i.isLt.trans_le ht),
    ZMod.val_natCast_of_lt (j.isLt.trans_le ht)] at hh
  exact Fin.ext hh

theorem spatial_length (Ms : Fin 3 → ℕ) (a : Fin 3) (t : ℕ) :
    (spatialWord Ms a t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [spatialWord,ih]

theorem site_cut (Ms : Fin 3 → ℕ) (m : ℕ) (a : Fin 3) (t : ℕ) :
    walk (start Ms m) a.succ t =
      consSite4D (timeLo m (Fin.last m)) (spatial Ms a t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [walk,ih,shiftSite4D_cons_succ,spatial]

theorem transport_cut (U : Link4D D → G₂) (a : Fin 3) (t : ℕ) :
    transport (start Ms m) a.succ U t = path (lo U) (spatialWord Ms a t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [transport,ih,site_cut,spatialWord]
    simp [path,lo,sliceAt]

theorem sum_cut (U : Link4D D → G₂) (a b : Fin 3) (w : Fin T → ℝ) (i : Fin 3) :
    sectionSum (start Ms m) a.succ 0 b.succ b.succ_pos w i U =
      cutSum m (positions Ms a b) w (fun t ↦ spatialWord Ms a t) i U := by
  simp only [sectionSum,readSum,transport_cut,site_cut]
  rfl

end Cut

/-! ## Translation and axis permutation at the level of the Wilson expectation -/

def CutEstimate (N : Fin 4 → ℕ) [∀ k, NeZero (N k)] (a b : Fin 3)
    (w : Fin T → ℝ) (i : Fin 3) (β Q : ℝ) :=
  ∀ x : Site4D N,
    β ^ 2 * ymExpect4D G₂ χ β N (fun U ↦ sectionSum x a.succ 0 b.succ b.succ_pos w i U ^ 4)
      ≤ Q ^ 2 * cutConstant

theorem cut_estimate {Ms : Fin 3 → ℕ} [∀ k, NeZero (Ms k)] {m : ℕ}
    (hm : 0 < m) (hM : ∀ i, ∃ k, Ms i = 2 * k ∧ 2 ≤ k) (hb : 0 < β)
    (a b : Fin 3) (w : Fin T → ℝ) (i : Fin 3)
    (hq : 0 < Q) (hw : ∑ t, w t ^ 2 ≤ Q)
    (hn : T ≤ Ms a) (ht : 32 * (T : ℝ) ^ 3 ≤ β) :
    CutEstimate (cons4 (2 * (m + 1)) Ms) a b w i β Q := by
  intro x
  let y := start Ms m
  let v := x - y
  have h := cut_fourth hm hM hb (positions_inj a b hn) w
    (fun t ↦ spatialWord Ms a t) i hq hw
    (fun t ↦ (spatial_length Ms a t).le.trans t.isLt.le) ht
  have he : x = y + v := by unfold v; abel
  rw [he,← ymExpect4D_shiftConfig χ β v]
  simp only [section_add, y, sum_cut]
  exact h

theorem cube_cut {M m : ℕ} [NeZero M] (he : M = 2 * m) (hm : 2 ≤ m)
    (hb : 0 < β) (a b : Fin 3) (w : Fin T → ℝ) (i : Fin 3)
    (hq : 0 < Q) (hw : ∑ t, w t ^ 2 ≤ Q) (hn : T ≤ M) (ht : 32 * (T : ℝ) ^ 3 ≤ β) :
    CutEstimate (cube4 M) a b w i β Q := by
  let Ms : Fin 3 → ℕ := fun _ ↦ M
  have ee : cube4 M = cons4 (2 * (m - 1 + 1)) Ms := by
    funext i
    refine Fin.cases ?_ (fun _ ↦ rfl) i
    rw [cons4_zero]
    change M = _
    omega
  let hh : ∀ k, NeZero (Ms k) := fun _ ↦ inferInstanceAs (NeZero M)
  have h := cut_estimate (Ms := Ms) (m := m - 1) (by omega)
    (fun _ ↦ ⟨m,he,hm⟩) hb a b w i hq hw hn ht
  exact (show ∀ (D : Fin 4 → ℕ) [∀ k, NeZero (D k)],
      D = cons4 (2 * (m - 1 + 1)) Ms → CutEstimate D a b w i β Q from
    fun D _ eq ↦ by subst D; exact h) (cube4 M) ee

theorem section_fourth {M m : ℕ} [NeZero M] (he : M = 2 * m) (hm : 2 ≤ m)
    (hb : 0 < β) (x : Site4D (cube4 M)) (l k : Fin 4) (h : l < k)
    (w : Fin T → ℝ) (i : Fin 3)
    (hq : 0 < Q) (hw : ∑ t, w t ^ 2 ≤ Q) (hn : T ≤ M) (ht : 32 * (T : ℝ) ^ 3 ≤ β) :
    β ^ 2 * ymExpect4D G₂ χ β (cube4 M) (fun U ↦ sectionSum x 0 l k h w i U ^ 4) ≤
      Q ^ 2 * cutConstant := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 k
  have hs : σ 0 = k := Equiv.swap_apply_left _ _
  have hg (d : Fin 4) (hd : d ≠ k) : ∃ a : Fin 3, σ a.succ = d := by
    have hh : σ.symm d ≠ 0 := fun e ↦ hd (by simpa [hs] using congrArg σ e)
    exact ⟨(σ.symm d).pred hh,by rw [Fin.succ_pred,Equiv.apply_symm_apply]⟩
  obtain ⟨a,ha⟩ := hg 0 (ne_of_lt (lt_of_le_of_lt (Fin.zero_le _) h))
  obtain ⟨b,hb'⟩ := hg l h.ne
  have hbk : σ b.succ < σ 0 := by rwa [hb',hs]
  have hp (U : Link4D (cube4 M ∘ σ) → G₂) :
      sectionSum x 0 l k h w i (permLinkConfig G₂ σ U) =
        -sectionSum (permSitePull σ x) a.succ 0 b.succ b.succ_pos w i U := by
    simpa only [ha,hb',hs] using section_perm σ x a b hbk w i U
  rw [← ymExpect4D_perm_axes G₂ (charPlaq_inv G₂ su2FundRep) β (cube4 M) σ]
  simp only [hp,Even.neg_pow (by norm_num : Even 4)]
  exact cube_cut he hm hb a b w i hq hw hn ht (permSitePull σ x)

/-! ## A line in one axial frame, for every orientation of its plaquettes -/

variable {M m : ℕ} [NeZero M]
local notation "N" => cube4 M
local notation "Ω" => (Link4D N → G₂)
local notation "S" => Site4D N

theorem axial_zero (v y : S) (hy : ((y + v) 0).val + 1 < M) (U : Ω) :
    site v (shiftSite4D y 0) U = site v y U * U (y,0) := by
  have hh := axial_tree (y + v) 0 hy (fun j hj ↦ (Fin.not_lt_zero j hj).elim)
    (shiftConfig v U)
  dsimp only [link,gaugeTransform4D] at hh
  rw [shiftSite4D_add,shiftConfig_apply,mul_inv_eq_one] at hh
  exact hh.symm

theorem along_line (v x : S) (U : Ω)
    (hc : ∀ t < T, ((walk x 0 t + v) 0).val + 1 < M) (t : ℕ) (ht : t ≤ T) :
    site v (walk x 0 t) U = site v x U * transport x 0 U t := by
  induction t with
  | zero => rw [walk,transport,mul_one]
  | succ t ih =>
    rw [walk,axial_zero _ _ (hc t ht),ih (Nat.le_of_succ_le ht),transport,mul_assoc]

def axialSum (v x : S) (l k : Fin 4) (h : l < k) (w : Fin T → ℝ)
    (j : Fin 3) : C(Ω, ℝ) :=
  ⟨fun U ↦ ∑ t, w t * field (frame v) j (walk x 0 t,⟨(l,k),h⟩) U,
    continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (field_cont (frame_cont v) _ _)⟩

theorem axial_pointwise (v x : S) (l k : Fin 4) (h : l < k) (w : Fin T → ℝ)
    (j : Fin 3) (hc : ∀ t < T, ((walk x 0 t + v) 0).val + 1 < M) (U : Ω) :
    axialSum v x l k h w j U ^ 4 ≤ 3 * ∑ i, sectionSum x 0 l k h w i U ^ 4 := by
  have hp (t : Fin T) := along_line v x U hc t t.isLt.le
  let H (t : Fin T) := plaquetteHolonomy4D U (walk x 0 t,⟨(l,k),h⟩)
  have he : axialSum v x l k h w j U =
      readSum Finset.univ w (fun t ↦ site v x U * transport x 0 U t) H j := by
    simp only [axialSum,ContinuousMap.coe_mk,field,frame,hp,H,readSum]
  rw [he]
  exact common_fourth Finset.univ w (site v x U) (fun t ↦ transport x 0 U t) H j

theorem axial_fourth (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (v x : S) (l k : Fin 4) (h : l < k) (w : Fin T → ℝ) (j : Fin 3)
    (hq : 0 < Q) (hw : ∑ t, w t ^ 2 ≤ Q) (hn : T ≤ M) (ht : 32 * (T : ℝ) ^ 3 ≤ β)
    (hc : ∀ t < T, ((walk x 0 t + v) 0).val + 1 < M) :
    β ^ 2 * (∫ U, axialSum v x l k h w j U ^ 4 ∂law M β) ≤ 9 * (Q ^ 2 * cutConstant) := by
  let F (i : Fin 3) (U : Ω) := sectionSum x 0 l k h w i U ^ 4
  have hf (i) : Continuous (F i) := (section_cont x 0 l k h w i).pow 4
  have hi (i) (_ : i ∈ Finset.univ) := integrable β (hf i)
  have hs : Continuous (fun U ↦ ∑ i, F i U) :=
    continuous_finsetSum _ fun i _ ↦ hf i
  have hh := integral_mono (integrable β ((axialSum v x l k h w j).continuous.pow 4))
    ((integrable β hs).const_mul 3) (axial_pointwise v x l k h w j hc)
  rw [integral_const_mul,integral_finsetSum _ hi] at hh
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg β)).trans ?_
  rw [mul_left_comm,Finset.mul_sum]
  have hu (i : Fin 3) (_ : i ∈ Finset.univ) :
      β ^ 2 * ∫ U, F i U ∂law M β ≤ Q ^ 2 * cutConstant := by
    rw [full β (hf i)]
    exact section_fourth he hm hb x l k h w i hq hw hn ht
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hu) (by norm_num : (0 : ℝ) ≤ 3)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

end
end Aperanton.StraightLinesOfSignedWilsonPlaquettesInEveryPlane4D
