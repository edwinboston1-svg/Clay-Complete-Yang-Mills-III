/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheAxialFrameOnATransportedWilsonSlice4D

/-!
# Slicing the harmonic Wilson average in all three spatial directions

For each plane take the larger of its two directions as the normal.
Parametrize the box by this coordinate and the remaining three.
The bases on a slice are reached from a common corner by paths in
the slice. These paths have length at most 12 K and stay in the
translated axial chart.

The square sum of the weights on a slice is at most (4 K+1)³ times
the square of 64/K⁴. A fourth power inequality is needed only in the
one remaining coordinate. In particular the principal contribution
to the fourth moment is of order K⁻⁶.
-/

namespace Aperanton.SlicingTheHarmonicWilsonAverageInAllThreeSpatialDirections4D

open MeasureTheory Filter Topology
open Aperanton Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.LatticeGaugeModel4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.MonopoleFreeOpenCylinder4D Aperanton.LinkForceSchwingerDyson4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D
  (ballCondGibbsMeasure ballCondExpect_eq_integral_gibbs
    ballCondExpect_linkVar_schwingerDyson_eq_zero)
open Aperanton.Psychrotes Aperanton.Klitys
open Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D

open Aperanton.ConditionalWilsonIdentitiesInTransportedPauliFrames4D
open Aperanton.TheQuadraticForceTestForDissipationInAWilsonShell4D (law full integrable)
open Aperanton.LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D
open Aperanton.ReflectionEstimateForMovingWilsonDirections4D
  (current_difference conjugate_distance reverse_current four_characters)
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.AnnulusMeanSecondMomentBound4D

open Aperanton.TheConditionalDivergenceOfWilsonCurvatureInOneAxialFrame4D

open Aperanton.TheSignedBianchiEstimateForConditionalWilsonCurvature4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.PlaquetteFourthCumulant4D (plaqThrough planeOf_of_lt planeOf_of_gt
  exists_plaqThrough_eq unshiftSite4D)
open Aperanton.PlaquetteSliceCumulant4D (shiftSite4D_unshiftSite4D)

open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D
open Aperanton.TwoSpatialAveragesForTheWilsonShellEnergy4D
open Aperanton.CubicResponseOfAnAxialPlaquetteAverageInTheWilsonLaw4D
open Aperanton.ExactContactOfTwoDiscreteHarmonicAverages4D
open Aperanton.DiscreteHarmonicAveragingOnFourDimensionalShells
  (weights_sum weights_nonneg kernel_sum weights_layer weights_bound)
local notation "wgt" => Aperanton.DiscreteHarmonicAveragingOnFourDimensionalShells.weights
open Aperanton.ConditionalVarianceShellDecomposition4D (torusInfDist_le_side)

open Aperanton.TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D
open Aperanton.UniformFourthMomentOfTransportedPauliCurrentsOnACut4D (cutConstant cutConstant_pos)
open Aperanton.StraightLinesOfSignedWilsonPlaquettesInEveryPlane4D
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D (raw)
open Aperanton.TheFourthMomentOfAWilsonShellAverageByLines4D
  (lineLength Index Tail point point_zero point_succ point_mem point_inj point_cover
    displaced fourth_sum)
open Aperanton.TransportedWilsonPlaquettesOnAnEntireSlice4D (lastSite)
open Aperanton.TheAxialFrameOnATransportedWilsonSlice4D
  (lastSite_coord cutPrice axialReading axial_slice)
set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
variable {M : ℕ} [NeZero M] {r : ℕ}
local notation "N" => cube4 M
local notation "Ω" => (Link4D N → G₂)
local notation "L" => Link4D N
local notation "P" => Plaquette4D N

local notation "δ" => pairDeficit su2FundRep
local notation "S" => Site4D N
variable {β : ℝ} {m : ℕ} {a b : ℝ}

variable {d K : ℕ}

def count3 (K : ℕ) := lineLength K ^ 3

def enumerate (K : ℕ) : Fin (count3 K) ≃ Tail K :=
  (Fintype.equivFinOfCardEq (α := Tail K)
    (show Fintype.card (Tail K) = count3 K by simp [Tail,Index,count3])).symm

def normal (k : Fin 4) : Equiv.Perm (Fin 4) := Equiv.swap 0 k

def spot (k : Fin 4) (b : Tail K) (t : Index K) : SiteZ4 :=
  fun i ↦ point K b t ((normal k).symm i)

theorem spot_value (k : Fin 4) (b : Tail K) (t : Index K) (i : Fin 4) :
    spot k b t (normal k i) = point K b t i := by simp [spot]

theorem spot_mem (k : Fin 4) (b : Tail K) (t : Index K) : spot k b t ∈ boxZ4 (2 * K) := by
  have h := point_mem K b t
  rw [mem_boxZ4_iff,infNormZ4,Finset.sup_le_iff] at h ⊢
  exact fun _ _ ↦ h _ (Finset.mem_univ _)

theorem spot_inj (k : Fin 4) : Function.Injective
    (fun q : Index K × Fin (count3 K) ↦ spot k (enumerate K q.2) q.1) := by
  intro x y e
  have h : point K (enumerate K x.2) x.1 = point K (enumerate K y.2) y.1 := by
    funext i
    simpa only [spot_value] using congrFun e (normal k i)
  have he : (enumerate K x.2,x.1) = (enumerate K y.2,y.1) :=
    @point_inj K (enumerate K x.2,x.1) (enumerate K y.2,y.1) h
  exact Prod.ext (congrArg Prod.snd he) ((enumerate K).injective (congrArg Prod.fst he))

theorem spot_cover (k : Fin 4) (x : SiteZ4) (hx : x ∈ boxZ4 (2 * K)) :
    ∃ q : Index K × Fin (count3 K), spot k (enumerate K q.2) q.1 = x := by
  let y : SiteZ4 := fun i ↦ x (normal k i)
  have hy : y ∈ boxZ4 (2 * K) := by
    rw [mem_boxZ4_iff,infNormZ4,Finset.sup_le_iff] at hx ⊢
    exact fun _ _ ↦ hx _ (Finset.mem_univ _)
  obtain ⟨⟨b,t⟩,h⟩ := point_cover K y hy
  refine ⟨(t,(enumerate K).symm b),?_⟩
  funext i
  obtain ⟨j,rfl⟩ := (normal k).surjective i
  change spot k (enumerate K ((enumerate K).symm b)) t (normal k j) = _
  rw [spot_value,Equiv.apply_symm_apply]
  exact congrFun h j

theorem slices {A : Type*} [AddCommMonoid A] (K : ℕ) (k : Fin 4) (f : SiteZ4 → A) :
    (∑ y ∈ boxZ4 (2 * K), f y) =
      ∑ t : Index K, ∑ i : Fin (count3 K), f (spot k (enumerate K i) t) := by
  rw [←Fintype.sum_prod_type'
    (fun (t : Index K) (i : Fin (count3 K)) ↦ f (spot k (enumerate K i) t))]
  symm
  refine Finset.sum_bij (fun q _ ↦ spot k (enumerate K q.2) q.1) (fun _ _ ↦ spot_mem _ _ _)
    (fun i _ j _ h ↦ @spot_inj K k i j h) ?_ (fun _ _ ↦ rfl)
  intro y hy
  obtain ⟨q,hq⟩ := spot_cover k y hy
  exact ⟨q,Finset.mem_univ _,hq⟩

/-! ## A path with three straight segments in the slice -/

def path3 (k : Fin 4) (b : Tail K) :=
  List.replicate (b 0).val (normal k 1) ++ List.replicate (b 1).val (normal k 2) ++
    List.replicate (b 2).val (normal k 3)

theorem path_count (k : Fin 4) (b : Tail K) (i : Fin 3) :
    (path3 k b).count (normal k i.succ) = (b i).val := by
  fin_cases i <;> simp [path3,List.count_replicate]

theorem path_no_normal (k : Fin 4) (b : Tail K) (a : Fin 4) (h : a ∈ path3 k b) : a ≠ k := by
  intro e
  have he : a = normal k 0 := by rw [e,normal,Equiv.swap_apply_left]
  rw [he] at h
  simp [path3,List.mem_replicate] at h

theorem path_size (k : Fin 4) (b : Tail K) : (path3 k b).length ≤ 12 * K := by
  have hb (i : Fin 3) : (b i).val < 4 * K + 1 := (b i).isLt
  simp only [path3,List.length_append,List.length_replicate]
  have h₁ := hb 0
  have h₂ := hb 1
  have h₃ := hb 2
  omega

theorem paths_fit (K : ℕ) : 12 * K ≤ count3 K := by
  unfold count3 lineLength
  nlinarith [Nat.zero_le (K ^ 3)]

def corner (k : Fin 4) (t : Index K) :=
  spot k (fun _ ↦ (⟨0,by unfold lineLength; omega⟩ : Index K)) t

theorem advance (k : Fin 4) (b : Tail K) (t : Index K) (i : Fin 4) :
    spot k b t i = corner k t i + ((path3 k b).count i : ℤ) := by
  obtain ⟨l,rfl⟩ := (normal k).surjective i
  unfold corner
  rw [spot_value,spot_value]
  refine Fin.cases ?_ (fun j ↦ ?_) l
  · have hc : (path3 k b).count (normal k 0) = 0 := by
      apply List.count_eq_zero_of_not_mem
      exact fun h ↦ path_no_normal _ _ _ h (Equiv.swap_apply_left _ _)
    rw [point_zero,point_zero,hc]
    simp
  rw [point_succ,point_succ,path_count]
  simp
  ring

def anchor3 (z : S) (p : CubeFace4D) (x : SiteZ4) (t : Index K) :=
  atSite z (offset p + (x + corner p.1.2.1.2 t))

omit [NeZero M] in
theorem reach (z : S) (p : CubeFace4D) (x : SiteZ4) (t : Index K) (b : Tail K) :
    lastSite (anchor3 z p x t) (path3 p.1.2.1.2 b) =
      atSite z (offset p + (x + spot p.1.2.1.2 b t)) := by
  funext i
  rw [lastSite_coord]
  simp only [anchor3,atSite,Pi.add_apply]
  rw [advance]
  push_cast
  ring

omit [NeZero M] in
theorem anchor_room (hM : width r ≤ M) (hr : 2 * d + 14 * K + 1 ≤ r)
    (z : S) (p : CubeFace4D) {x : SiteZ4} (hx : x ∈ boxZ4 (2 * d)) (t : Index K)
    (i : Fin 4) : ((anchor3 z p x t + chart r z) i).val + 12 * K < width r := by
  let y := corner p.1.2.1.2 t
  let u := offset p + (x + y)
  have hy : infNormZ4 y ≤ 2 * K := (mem_boxZ4_iff _ _).mp (spot_mem _ _ _)
  have h₁ : infNormZ4 u + 12 * K ≤ r := by
    have h := (mem_boxZ4_iff _ _).mp hx
    have h₂ := norm_add x y
    have h₃ := offset_bound p
    have h₄ : infNormZ4 u ≤ _ := norm_add (offset p) (x+y)
    omega
  have hi : (u i).natAbs ≤ infNormZ4 u :=
    Finset.le_sup (f := fun j ↦ (u j).natAbs) (Finset.mem_univ i)
  let a : ℤ := ((r + 1 : ℕ) : ℤ) + u i
  have hn : 0 < a ∧ a + 12 * K < (width r : ℤ) := by unfold a width; omega
  have he : (a : ZMod M).val = a.toNat := by
    rw [show (a : ZMod M) = (a.toNat : ZMod M) by
      rw [←Int.cast_natCast,Int.toNat_of_nonneg hn.1.le],ZMod.val_natCast_of_lt (by omega)]
  change ((atSite z u + chart r z) i).val + 12 * K < width r
  rw [chart_formula]
  change (a : ZMod M).val + 12 * K < width r
  omega

def inPlane (K : ℕ) (k : Fin 4) (i : Fin (count3 K)) := path3 k (enumerate K i)

omit [NeZero M] in
theorem reach_inj (hM : width r ≤ M) (hr : 2 * d + 14 * K + 1 ≤ r)
    (z : S) (p : CubeFace4D) {x : SiteZ4} (hx : x ∈ boxZ4 (2 * d)) (t : Index K) :
    Function.Injective (fun i ↦ lastSite (anchor3 z p x t) (inPlane K p.1.2.1.2 i)) := by
  let k := p.1.2.1.2
  have hu (i : Fin (count3 K)) : infNormZ4 (offset p + (x + spot k (enumerate K i) t)) ≤ r := by
    have h₁ := (mem_boxZ4_iff _ _).mp (spot_mem k (enumerate K i) t)
    have h₂ := (mem_boxZ4_iff _ _).mp hx
    have h₃ := norm_add x (spot k (enumerate K i) t)
    have h₄ := norm_add (offset p) (x + spot k (enumerate K i) t)
    have h₅ := offset_bound p
    omega
  intro i j hij
  simp only [inPlane,reach] at hij
  have h₁ := atSite_inj hM z (hu i) (hu j) hij
  have h₂ : spot k (enumerate K i) t = spot k (enumerate K j) t :=
    add_left_cancel (add_left_cancel h₁)
  have hp : (t,i) = (t,j) := @spot_inj K k (t,i) (t,j) h₂
  exact congrArg Prod.snd hp

/-! ## The fourth moment on one slice -/

def weights3 (k : Fin 4) (t : Index K) (i : Fin (count3 K)) := wgt K (spot k (enumerate K i) t)

def planeSum (r : ℕ) (z : S) (j : Fin 3) (p : CubeFace4D) (x : SiteZ4) (t : Index K) :=
  ∑ i : Fin (count3 K), weights3 p.1.2.1.2 t i •
    readFace z (chart r z) j p (x + spot p.1.2.1.2 (enumerate K i) t)

def size3 (K : ℕ) (a : ℕ) := (count3 K : ℝ) * (64 / (K : ℝ)^4) ^ a

theorem weights3_bound (hK : 1 ≤ K) (k : Fin 4) (t : Index K) (a : ℕ) :
    ∑ i, weights3 k t i ^ a ≤ size3 K a := by
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    pow_le_pow_left₀ (weights_nonneg hK (spot k (enumerate K i) t))
      (weights_bound hK _) a).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl

omit [NeZero M] in
theorem at_plane (v : S) (j : Fin 3) (q : P) (U : Ω) :
    field (frame v) j q U =
      axialReading v q.1 q.2.1.1 q.2.1.2 q.2.property j U := by
  rcases q with ⟨y,⟨⟨l,k⟩,hl⟩⟩
  simp only [axialReading,TheAxialFrameOnATransportedWilsonSlice4D.axisValue,
    ContinuousMap.coe_mk,field,frame,TheAxialFrameOnATransportedWilsonSlice4D.directFrame]

omit [NeZero M] in
theorem one_reading (z v : S) (j : Fin 3) (p : CubeFace4D) (x : SiteZ4) :
    readFace z v j p x = axialReading v (atSite z (offset p + x))
      p.1.2.1.1 p.1.2.1.2 p.1.2.property j := by
  refine ContinuousMap.ext (fun U ↦ ?_)
  exact at_plane v j (moved z p x) U

omit [NeZero M] in
theorem as_axial (r : ℕ) (z : S) (j : Fin 3) (p : CubeFace4D) (x : SiteZ4) (t : Index K) :
    planeSum r z j p x t =
      ∑ i, weights3 p.1.2.1.2 t i • axialReading (chart r z)
        (lastSite (anchor3 z p x t) (inPlane K p.1.2.1.2 i))
          p.1.2.1.1 p.1.2.1.2 p.1.2.property j := by
  unfold planeSum
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := reach z p x t (enumerate K i)
  rw [inPlane,h,one_reading]

def slicePrice (β : ℝ) (r K : ℕ) :=
  cutPrice (width r) (12*K) β (size3 K 2) (size3 K 1)

theorem one_plane (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hr : 2 * d + 14 * K + 1 ≤ r)
    (ht : 32 * (count3 K : ℝ) ^ 3 ≤ β) (z : S) (j : Fin 3) (p : CubeFace4D)
    {x : SiteZ4} (hx : x ∈ boxZ4 (2 * d)) (t : Index K) :
    fourth β (planeSum r z j p x t) ≤ slicePrice β r K := by
  rw [as_axial r z j p x t]
  exact axial_slice (T := count3 K) (Q := size3 K 2) («L» := 12*K) (W := width r)
    he hm hb (chart r z)
    (anchor3 z p x t) p.1.2.1.1 p.1.2.1.2 p.1.2.property (inPlane K p.1.2.1.2)
    (weights3 p.1.2.1.2 t) j (size3 K 1) (reach_inj hM hr z p hx t)
    (fun i ↦ path_no_normal p.1.2.1.2 (enumerate K i))
    (by unfold size3 count3 lineLength; positivity)
    (weights3_bound hK p.1.2.1.2 t 2)
    (fun i ↦ path_size p.1.2.1.2 (enumerate K i)) (paths_fit K) ht
    (fun i ↦ weights_nonneg hK (spot p.1.2.1.2 (enumerate K i) t))
    (by simpa only [pow_one] using weights3_bound hK p.1.2.1.2 t 1)
    hM (anchor_room hM hr z p hx t)

def allPlanes (β : ℝ) (r K : ℕ) := (lineLength K : ℝ)^4 * slicePrice β r K

theorem sliced_displaced (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hr : 2 * d + 14 * K + 1 ≤ r)
    (ht : 32 * (count3 K : ℝ) ^ 3 ≤ β) (z : S) (j : Fin 3) (p : CubeFace4D)
    {x : SiteZ4} (hx : x ∈ boxZ4 (2 * d)) :
    fourth β (displaced r K z j p x) ≤ allPlanes β r K := by
  have hu := fourth_sum Finset.univ (fun _ : Index K ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one)
    (planeSum r z j p x) (fun t _ ↦ one_plane he hm hb hM hK hr ht z j p hx t)
  simp only [Index,one_smul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one] at hu
  rw [displaced,slices K p.1.2.1.2 (fun y ↦ wgt K y • readFace z (chart r z) j p (x + y))]
  exact hu

theorem sliced_outer (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hd : 1 ≤ d) (hK : 1 ≤ K) (hr : 2 * d + 14 * K + 1 ≤ r)
    (ht : 32 * (count3 K : ℝ) ^ 3 ≤ β) (z : S) (j : Fin 3) (p : CubeFace4D) :
    fourth β (outer r d K z j p) ≤ allPlanes β r K := by
  have hh := fourth_sum (boxZ4 (2 * d)) (wgt d) (fun x _ ↦ weights_nonneg hd x)
    (displaced r K z j p) (fun _ hx ↦ sliced_displaced he hm hb hM hK hr ht z j p hx)
  rw [weights_sum hd,one_pow,one_mul] at hh
  exact hh

end
end Aperanton.SlicingTheHarmonicWilsonAverageInAllThreeSpatialDirections4D
