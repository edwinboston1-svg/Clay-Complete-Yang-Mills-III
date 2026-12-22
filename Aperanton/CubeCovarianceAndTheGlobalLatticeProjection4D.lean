/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ExteriorPowerAndTheSecondMomentOfTheConditionalWilsonCube4D
import Aperanton.ColdCubeAllAxisCellCovAndTail4D

/-!
# Two cubes in the Wilson law and the global lattice projection

Compute the leading term of the connected covariance of two normalized
cube observables in a single axial chart. At every displacement, including
overlap, the result after multiplication by the square of the coupling
is a sum of squares of entries of the projection onto closed forms on
the integer lattice, up to the stated error. The error is uniform over
the displacements that fit in the chart.
-/

namespace Aperanton.CubeCovarianceAndTheGlobalLatticeProjection4D

open MeasureTheory
open Aperanton Aperanton.Peristrophe Aperanton.Klitys Aperanton.Psychrotes
open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumO4Restoration4D
open Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D
open Aperanton.ConditionalWilsonIdentitiesInTransportedPauliFrames4D
open Aperanton.TheQuadraticForceTestForDissipationInAWilsonShell4D (law full integrable)
open Aperanton.TheConditionalDivergenceOfWilsonCurvatureInOneAxialFrame4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D
open Aperanton.TwoSpatialAveragesForTheWilsonShellEnergy4D
open Aperanton.CubicResponseOfAnAxialPlaquetteAverageInTheWilsonLaw4D
open Aperanton.TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D
open Aperanton.TheFourthMomentOfAWilsonShellAverageByLines4D
open Aperanton.CancellationOfTheContactInASignedWilsonPairWithAnEnergyInsertion4D
open Aperanton.WickEstimateForTwoWilsonPlaquettesInAnAxialChart4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
  (Face Plane basis globalProj basis_bound global_norm basis_norm)
open Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D
  (liftFace freeError free_pair planeTile tile_offset)
open Aperanton.RemovingInteriorCurlsFromTheConditionalWilsonPair4D (index)
open Aperanton.ExteriorPowerAndTheSecondMomentOfTheConditionalWilsonCube4D (source_at_sum)
open Aperanton.ColdCubeAllAxisCellCovAndTail4D (cubeCubeCov)
open Aperanton.LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D (inBox4D)

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
variable {M : ℕ} [NeZero M] {r d K m : ℕ} {β : ℝ}
local notation "N" => cube4 M
local notation "Ω" => (Link4D N → G₂)
local notation "S" => Site4D N

/-! ## The covariance as a sum of marked plaquette pairs -/

theorem covariance_sum (β : ℝ) (z y : S) :
    β ^ 2 * cubeCubeCov G₂ χ β z y =
      (48 ^ 2 : ℝ)⁻¹ * ∑ q : CubeFace4D, ∑ p : CubeFace4D,
        covariance β (tile y p) (tile z q) := by
  let X := cube z
  let Y := cube y
  have he : cubeCubeCov G₂ χ β z y =
      ∫ U, (X U - mean β X) * (Y U - mean β Y) ∂law M β := by
    have h (U : Ω) : (X U - mean β X) * (Y U - mean β Y) =
        (X U * Y U - X U * mean β Y) - mean β X * (Y U - mean β Y) := by ring
    have hi : Integrable (fun U ↦ X U * Y U) (law M β) :=
      integrable β (X.continuous.mul Y.continuous)
    have hx := integrable β X.continuous
    have hy := integrable β Y.continuous
    simp_rw [h]
    have hxy : Integrable (fun U ↦ X U * Y U - X U * mean β Y) (law M β) :=
      hi.sub (hx.mul_const _)
    have hy' : Integrable (fun U ↦ mean β X * (Y U - mean β Y)) (law M β) :=
      (show Integrable (fun U ↦ Y U - mean β Y) (law M β) from
        hy.sub (integrable_const _)).const_mul _
    rw [integral_sub hxy hy',
      integral_sub hi (hx.mul_const _),integral_mul_const,integral_const_mul,
      integral_sub hy (integrable_const _)]
    simp only [integral_const,probReal_univ,one_smul,mean,sub_self,mul_zero,sub_zero]
    rw [full β (show Continuous (fun U ↦ X U * Y U) from X.continuous.mul Y.continuous),
      full β X.continuous,full β Y.continuous]
    rfl
  let Z (q p : CubeFace4D) (U : Ω) := mark β (tile z q) U * mark β (tile y p) U
  have hi (q p) (_ : p ∈ Finset.univ) : Integrable (Z q p) (law M β) :=
    integrable β ((mark_cont β _).mul (mark_cont β _))
  have hh (U : Ω) : β ^ 2 * ((X U - mean β X) * (Y U - mean β Y)) =
      (48 ^ 2 : ℝ)⁻¹ * ∑ q, ∑ p, Z q p U := by
    rw [sq,mul_mul_mul_comm]
    unfold X Y
    rw [source_at_sum,source_at_sum]
    simp only [Z,← Finset.mul_sum,← Finset.sum_mul]
    ring
  rw [he,← integral_const_mul]
  simp_rw [hh]
  rw [integral_const_mul,integral_finsetSum _
    (fun q _ ↦ integrable_finsetSum _ (hi q))]
  congr 1
  exact Finset.sum_congr rfl fun q _ ↦ integral_finsetSum _ (hi q)

/-! ## Each of the 576 terms in the same chart -/

def displaced (x : SiteZ4) (p : CubeFace4D) : Face := (offset p + x,p.1.2)

def entry (x : SiteZ4) (q p : CubeFace4D) :=
  globalProj (basis (index q)) (displaced x p)

def pairKernel (x : SiteZ4) :=
  (1 / 1536 : ℝ) * ∑ q : CubeFace4D, ∑ p : CubeFace4D, entry x q p ^ 2

def cubePairCost (β : ℝ) (r K : ℕ) :=
  Real.sqrt (wickError β r K) +
    3 * (Real.sqrt (freeError β r K) * (Real.sqrt productPrice + 2)) / 8

omit [NeZero M] in
theorem tile_at (z : S) (x : SiteZ4) (p : CubeFace4D) :
    tile (atSite z x) p = moved z p x := by
  rw [← moved_zero,moved,add_zero,atSite_add,add_comm x]
  rfl

omit [NeZero M] in
theorem origin_face (z : S) (q : CubeFace4D) : tile z q = liftFace z (index q) := by
  rw [← moved_zero,moved,add_zero]
  rfl

theorem entry_bound (x : SiteZ4) (q p : CubeFace4D) : |entry x q p| ≤ 1 :=
  (basis_bound _ _).trans ((global_norm _).trans_eq (basis_norm _))

theorem pair_entry (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r) (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β)
    (z : S) {x : SiteZ4} (hx : infNormZ4 x + 1 ≤ 2 * d) (q p : CubeFace4D) :
    |covariance β (tile (atSite z x) p) (tile z q) - (3 / 2) * entry x q p ^ 2| ≤
      cubePairCost β r K := by
  let v := chart r z
  let Y (j) := corr β (frame v) j (tile (atSite z x) p) (tile z q)
  let X := entry x q p
  have hq : inBox4D (width r) ((tile z q).1 + v) := by
    rw [← moved_zero]
    exact local_box (d := d) hM z q
      ((mem_boxZ4_iff _ _).mpr (by simp [infNormZ4])) (by omega)
  have h₁ : |covariance β (tile (atSite z x) p) (tile z q) -
      wick β v (tile (atSite z x) p) (tile z q)| ≤ Real.sqrt (wickError β r K) := by
    rw [tile_at]
    exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt
      (wick_bound he hm hb hM hK hr ht z p ((mem_boxZ4_iff _ _).mpr (by omega)) hq))
  have hp : (displaced x p).1 ∈ boxZ4 (2 * d) := by
    apply (mem_boxZ4_iff _ _).mpr
    exact (norm_add _ _).trans ((Nat.add_le_add_right (offset_bound p) _).trans (by omega))
  have h₂ (j : Fin 3) : |Y j - 2 * X| ≤ Real.sqrt (freeError β r K) := by
    unfold Y
    rw [corr_swap,origin_face,tile_at]
    exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt
      (free_pair he hm hb hM hK hr ht z j (q := index q)
        ((offset_bound q).trans_lt (by omega)) (p := displaced x p) hp))
  have h₃ (j : Fin 3) : |Y j ^ 2 - 4 * X ^ 2| ≤
      Real.sqrt (freeError β r K) * (Real.sqrt productPrice + 2) := by
    have hY : |Y j| ≤ Real.sqrt productPrice :=
      (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt
        (corr_sq he hm hb (frame_cont v) j _ _))
    have hX : |2 * X| ≤ 2 := by
      rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact (mul_le_mul_of_nonneg_left (entry_bound x q p) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
        (mul_one _)
    rw [show Y j ^ 2 - 4 * X ^ 2 = (Y j - 2 * X) * (Y j + 2 * X) by ring,abs_mul]
    exact mul_le_mul (h₂ j) ((abs_add_le _ _).trans (add_le_add hY hX))
      (abs_nonneg _) (Real.sqrt_nonneg _)
  refine (abs_sub_le _ _ _).trans (add_le_add h₁ ?_)
  have h₄ : |∑ j : Fin 3, (Y j ^ 2 - 4 * X ^ 2)| ≤
      3 * (Real.sqrt (freeError β r K) * (Real.sqrt productPrice + 2)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ h₃ j).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  have h₅ : wick β v (tile (atSite z x) p) (tile z q) - (3 / 2) * entry x q p ^ 2 =
      (∑ j : Fin 3, (Y j ^ 2 - 4 * X ^ 2)) / 8 := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold wick Y X
    push_cast
    ring
  rw [h₅,abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  exact div_le_div_of_nonneg_right h₄ (by norm_num)

theorem cube_pair (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r) (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β)
    (z : S) {x : SiteZ4} (hx : infNormZ4 x + 1 ≤ 2 * d) :
    |β ^ 2 * cubeCubeCov G₂ χ β z (atSite z x) - pairKernel x| ≤
      cubePairCost β r K / 4 := by
  let f (q p : CubeFace4D) :=
    covariance β (tile (atSite z x) p) (tile z q) - (3 / 2) * entry x q p ^ 2
  have h (q) : |∑ p, f q p| ≤ 24 * cubePairCost β r K := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (fun p _ ↦ pair_entry he hm hb hM hK hr ht z hx q p)).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,card_cubeFace4D,nsmul_eq_mul]
    norm_num
  have e : β ^ 2 * cubeCubeCov G₂ χ β z (atSite z x) - pairKernel x =
      (48 ^ 2 : ℝ)⁻¹ * ∑ q, ∑ p, f q p := by
    rw [covariance_sum]
    simp only [f,Finset.sum_sub_distrib,← Finset.mul_sum,pairKernel]
    ring
  rw [e,abs_mul]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s := Finset.univ) (fun q _ ↦ h q))) (abs_nonneg _)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,card_cubeFace4D,nsmul_eq_mul]
  norm_num
  ring

theorem pairKernel_entry (x : SiteZ4) (q p : CubeFace4D) :
    entry x q p ^ 2 / 1536 ≤ pairKernel x := by
  have h : entry x q p ^ 2 ≤ ∑ u, entry x q u ^ 2 :=
    Finset.single_le_sum (f := fun u ↦ entry x q u ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p)
  have g := h.trans (Finset.single_le_sum (f := fun v ↦ ∑ u, entry x v u ^ 2)
    (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) (Finset.mem_univ q))
  unfold pairKernel
  linarith only [g]

theorem plane_entry (x : SiteZ4) (a b : Plane) :
    entry x (planeTile a) (planeTile b) = globalProj (basis (0,a)) (x,b) := by
  simp only [entry,index,displaced,tile_offset,zero_add]
  rfl

end
end Aperanton.CubeCovarianceAndTheGlobalLatticeProjection4D
