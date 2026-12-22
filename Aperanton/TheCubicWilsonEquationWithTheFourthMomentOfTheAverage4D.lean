/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CubicResponseOfAnAxialPlaquetteAverageInTheWilsonLaw4D

/-!
# The fourth moment inside the cubic Wilson equation

Compare the link-adapted cubic test with the same test in the common frame.
Keep the fourth moment of the spatial average as a factor. To do this, split
the product of the change of the squared average with the adapted force into
a mixed quadratic average and a change in just one factor of the force pair.
Only the latter needs a frame estimate.

For the contact use the six incident plaquettes and the maximum weight.
The error squared in the lattice Poisson equation is bounded by a multiple
of the local price times the sum of the fourth moment, the squared maximum
weight and the local price.
-/

namespace Aperanton.TheCubicWilsonEquationWithTheFourthMomentOfTheAverage4D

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
open Aperanton.TwoSpatialAveragesForTheWilsonShellEnergy4D (flux_scale bianchi_scale)
open Aperanton.ConditionalVarianceShellDecomposition4D (torusInfDist_le_side)
open Aperanton.CubicResponseOfAnAxialPlaquetteAverageInTheWilsonLaw4D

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

variable {R : ℕ} {v : Site4D (cube4 M)} {e : Link4D (cube4 M)}
  {w : Plaquette4D (cube4 M) → ℝ}
  {B C : Plaquette4D (cube4 M) → (Link4D (cube4 M) → SU2Group) → SU2Group}
  {F H : (Link4D (cube4 M) → SU2Group) → ℝ}

def coefficient (β : ℝ) (R : ℕ) := rowPrice β R + cycleCost β R

theorem row_nn (hb : 0 < β) (R : ℕ) : 0 ≤ rowPrice β R := by
  have h := thirdBound_nn
  unfold rowPrice secondPrice fluxBound
  positivity

theorem row_le (hb : 0 < β) (R : ℕ) : rowPrice β R ≤ coefficient β R := by
  have h := thirdBound_nn
  have hc := bianchiCost_nn R
  unfold coefficient cycleCost
  exact le_add_of_nonneg_right (by positivity)

theorem coefficient_nn (hb : 0 < β) (R : ℕ) : 0 ≤ coefficient β R :=
  (row_nn hb R).trans (row_le hb R)

theorem energy_le (hb : 0 < β) (R : ℕ) :
    36 * (changePrice R / β) ≤ coefficient β R := by
  have h : 0 ≤ secondPrice / β ^ 2 := by unfold secondPrice; positivity
  have h' : 0 ≤ fluxBound R / β := by
    have := thirdBound_nn
    unfold fluxBound
    positivity
  have he : 36 * (changePrice R / β) = fluxBound R / β := by
    unfold fluxBound changePrice
    ring
  rw [he]
  exact le_trans (by unfold rowPrice; linarith only [h,h']) (row_le hb R)

def oneChange (B C : P → Ω → G₂) (j : Fin 3) (q l : P) (U : Ω) :=
  (field B j q U - field C j q U) * field C j l U

theorem one_change (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hB : ∀ q, Continuous (B q)) (hC : ∀ q, Continuous (C q))
    (j : Fin 3) (q l : P) (hq : AreaBound (lengthBound R) (B q) (C q)) :
    SqCost β (changePrice R / β) (fun U ↦ β * oneChange B C j q l U) := by
  have hc : Continuous (oneChange B C j q l) :=
    ((field_cont hB j q).sub (field_cont hC j q)).mul (field_cont hC j l)
  apply scaled_sq hb hc
  let Z := cost β (B q) (C q) q l
  have hz : Continuous Z := cost_cont β (hB q) (hC q) _ _
  have hi : Integrable (fun U ↦ β ^ 3 * oneChange B C j q l U ^ 2) (law M β) :=
    integrable β (continuous_const.mul (hc.pow 2))
  have ht (U : Ω) : β ^ 3 * oneChange B C j q l U ^ 2 ≤ 64 * Z U := by
    have h := mul_le_mul (field_distance B C j q U) (field_square C j l U)
      (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (pairDeficit_nonneg _ _ _))
        (defect_nn _ _))
    rw [oneChange,mul_pow]
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ β ^ 3)).trans_eq
      (by unfold Z TheConditionalDivergenceOfWilsonCurvatureInOneAxialFrame4D.cost; ring)
  refine (integral_mono hi ((integrable β hz).const_mul 64) ht).trans ?_
  rw [integral_const_mul]
  have hh := cost_bound he hm hb (hB q) (hC q) hq q l
  have hx := mul_nonneg (sq_nonneg (lengthBound R)) thirdBound_nn
  unfold changePrice Z
  linarith only [hh,hx]

def movedForce (β : ℝ) (B C : P → Ω → G₂) (j : Fin 3) (w : P → ℝ) (e : L) (U : Ω) :=
  β * ((linear B j w U - linear C j w U) * row e C j U)

theorem moved_force (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (j : Fin 3) (hw : LocalWeights v R w) (hin : inside v R e) (p : P) :
    SqCost β (coefficient β R) (movedForce β (frame v) (adapted v e p) j w e) := by
  let A := frame v
  let D := adapted v e p
  let X (q l : P) (U : Ω) := incidence e l * (β * oneChange A D j q l U)
  have ht (q : P) (hq : inBox4D R (q.1 + v)) :
      SqCost β (coefficient β R)
        (fun U ↦ ∑ l ∈ linkStaplePlaquettes N e, X q l U) := by
    have hh (l : P) (hl : l ∈ linkStaplePlaquettes N e) :
        SqCost β (changePrice R / β) (X q l) := by
      have h := (one_change he hm hb (frame_cont v) (adapted_cont v e p) j q l
        (frame_close hin p q hq)).smul (incidence e l)
      rw [incidence_sq hl,one_mul] at h
      exact h
    have hh' := SqCost.sum _ (X := X q) hh
    rw [card_linkStaplePlaquettes («N» := N) (fun _ ↦ by change 2 ≤ M; omega)] at hh'
    exact hh'.mono (le_trans (le_of_eq (by push_cast; ring))
      (energy_le hb R))
  have hs (U : Ω) : movedForce β A D j w e U =
      ∑ q, w q * ∑ l ∈ linkStaplePlaquettes N e, X q l U := by
    rw [movedForce,linear,linear,←Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hu : ∑ l ∈ linkStaplePlaquettes N e, X q l U = ∑ l, X q l U :=
      Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ by
        simp only [X,incidence,hl,↓reduceIte,zero_mul]
    rw [hu,row,divergence,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by unfold X oneChange; ring
  change SqCost β _ (movedForce β A D j w e)
  rw [funext hs]
  exact hw.average (X := fun q U ↦ ∑ l ∈ linkStaplePlaquettes N e, X q l U) ht

theorem local_contact (hm : 2 ≤ M) (β : ℝ) (hw : LocalWeights v R w)
    (hl : ∀ p, w p ≤ b) (e : L) :
    SqCost β (144 * b^2) (contact e w) := by
  let X (p : P) (U : Ω) := w p * (incidence e p * face p U)
  have hx (p : P) (_ : p ∈ linkStaplePlaquettes N e) : SqCost β (4 * b^2) (X p) := by
    have hc : Continuous (X p) := continuous_const.mul (continuous_const.mul (face_cont p))
    have ht (U) : X p U ^ 2 ≤ 4 * b^2 := by
      have h : |face p U| ≤ 2 := su2_abs_charPlaq_le_two _
      have hf : face p U ^ 2 ≤ 4 := by
        linarith only [sq_abs (face p U),pow_le_pow_left₀ (abs_nonneg (face p U)) h 2]
      unfold X
      rw [mul_pow,mul_pow,mul_comm (w p ^ 2)]
      exact mul_le_mul ((mul_le_mul (incidence_bound e p) hf
        (sq_nonneg _) zero_le_one).trans_eq (one_mul _))
        (pow_le_pow_left₀ (hw.nonneg p) (hl p) 2) (sq_nonneg _) (by norm_num)
    refine ⟨hc,(integral_mono (integrable β (hc.pow 2)) (integrable_const _) ht).trans_eq ?_⟩
    simp
  have ht := SqCost.sum _ (X := X) hx
  rw [card_linkStaplePlaquettes («N» := N) (fun _ ↦ hm)] at ht
  have hs (U) : ∑ p ∈ linkStaplePlaquettes N e, X p U = contact e w U :=
    Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ by
      simp only [X,incidence,hp,↓reduceIte,zero_mul,mul_zero]
  simp_rw [hs] at ht
  exact ht.mono (le_of_eq (by push_cast; ring))

def mixed (β : ℝ) (B C : P → Ω → G₂) (j : Fin 3) (w : P → ℝ) (U : Ω) :=
  β * ((linear B j w U + linear C j w U) * linear C j w U)

theorem mixed_square (x y z : ℝ) :
    (z * ((x + y) * y)) ^ 2 ≤ (z * x ^ 2)^2 + 3 * (z * y ^ 2)^2 := by
  linarith only [sq_nonneg (z * (x^2 - y^2)),sq_nonneg (z * y * (x - y))]

theorem mixed_cost (hB : ∀ q, Continuous (B q)) (hC : ∀ q, Continuous (C q))
    {j : Fin 3} (h : SqCost β a (energy β B j w)) (h' : SqCost β b (energy β C j w)) :
    SqCost β (a + 3 * b) (mixed β B C j w) := by
  have hc : Continuous (mixed β B C j w) :=
    continuous_const.mul (((linear_cont hB j w).add (linear_cont hC j w)).mul (linear_cont hC j w))
  have hi := integrable β (h.1.pow 2)
  have hj := integrable β (h'.1.pow 2)
  have hx (U) : mixed β B C j w U ^ 2 ≤
      energy β B j w U ^ 2 + 3 * energy β C j w U ^ 2 :=
    mixed_square (linear B j w U) (linear C j w U) β
  refine ⟨hc,(integral_mono (integrable β (hc.pow 2)) (hi.add (hj.const_mul 3)) hx).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hi (hj.const_mul 3),integral_const_mul]
  exact add_le_add h.2 (mul_le_mul_of_nonneg_left h'.2 (by norm_num))

theorem split_frame (β : ℝ) (v : S) (e : L) (p : P) (j : Fin 3) (w : P → ℝ) :
    let A := energy β (frame v) j w
    let D := energy β (adapted v e p) j w
    let E := fun U ↦ A U - D U
    let Y := exactRow β (adapted v e p) j w e
    dot β E Y =
      dot β (mixed β (frame v) (adapted v e p) j w)
        (movedForce β (frame v) (adapted v e p) j w e) -
      dot β E (fun U ↦ 3 * contact e w U) := by
  intro A D E Y
  let B := adapted v e p
  have he : Continuous E := (continuous_const.mul
    ((linear_cont (frame_cont v) j w).pow 2)).sub (continuous_const.mul
    ((linear_cont (adapted_cont v e p) j w).pow 2))
  have hf : Continuous (pairedRow β B j w e) :=
    continuous_const.mul ((linear_cont (adapted_cont v e p) j w).mul
      (continuous_finsetSum _ fun q _ ↦
        continuous_const.mul (field_cont (adapted_cont v e p) j q)))
  have hh : Continuous (fun U ↦ 3 * contact e w U) := continuous_const.mul (contact_cont e w)
  have hY : Y = fun U ↦ pairedRow β B j w e U - 3 * contact e w U := rfl
  rw [hY,dot_sub_right he hf hh]
  congr 1
  unfold dot
  congr 1
  funext U
  unfold E A D mixed movedForce pairedRow B energy
  ring

def allowance (β : ℝ) (R : ℕ) (a b : ℝ) := a + b^2 + coefficient β R

theorem add_three {s x y z t : ℝ} (he : s = x + (y - z))
    (h₁ : x ^ 2 ≤ t) (h₂ : y ^ 2 ≤ 13 * t) (h₃ : z ^ 2 ≤ 1296 * t) :
    s ^ 2 ≤ 3930 * t := by
  rw [he]
  linarith only [h₁,h₂,h₃,sq_nonneg (x-y),sq_nonneg (x+z),sq_nonneg (y+z)]

theorem sharpened_contact (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (j : Fin 3) (hw : LocalWeights v R w) (hin : inside v R e)
    (hl : ∀ q, w q ≤ b) (ha : SqCost β a (energy β (frame v) j w)) :
    dot β (energy β (frame v) j w) (trueRow β v j w e) ^ 2 ≤
      3930 * (allowance β R a b * coefficient β R) := by
  obtain ⟨p,hp⟩ := bypass_exists e
  let A := energy β (frame v) j w
  let D := energy β (adapted v e p) j w
  let X := trueRow β v j w e
  let Y := exactRow β (adapted v e p) j w e
  let E := fun U ↦ A U - D U
  let J := mixed β (frame v) (adapted v e p) j w
  let Q := movedForce β (frame v) (adapted v e p) j w e
  let G := fun U ↦ 3 * contact e w U
  let t := allowance β R a b
  let c := coefficient β R
  have hc := coefficient_nn hb R
  have hA : SqCost β t A := ha.mono (by unfold t allowance; linarith only [hc,sq_nonneg b])
  have ht : c ≤ t := by unfold t allowance c; linarith only [ha.nonneg,sq_nonneg b]
  have hE : SqCost β c E := by
    have h := energy_change he hm hb j hw hin p
    exact h.mono (by unfold c; linarith only [h.nonneg,energy_le hb R])
  have hD : SqCost β (4 * t) D := by
    have h := hA.sub hE
    have hh : (fun U ↦ A U - E U) = D := by funext U; unfold E; ring
    rw [hh] at h
    exact h.mono (by linarith only [ht])
  have hY := (residual_cost he hm hb (adapted_cont v e p) j hw e).1
  have hX : Continuous X :=
    (pairedRow_cost he hm hb (frame_cont v) j hw e).1.sub continuous_const
  have h₁ : dot β A (fun U ↦ X U - Y U) ^ 2 ≤ t * c :=
    dot_bound hA ((true_change he hm hb j hw hin p).mono (row_le hb R))
  have hJ : SqCost β (13 * t) J :=
    (mixed_cost (frame_cont v) (adapted_cont v e p) hA hD).mono
      (le_of_eq (by ring))
  have h₂ : dot β J Q ^ 2 ≤ 13 * (t * c) :=
    (dot_bound hJ (moved_force he hm hb j hw hin p)).trans_eq (by unfold c; ring)
  have hG : SqCost β (1296 * t) G :=
    ((local_contact (by omega) β hw hl e).smul 3).mono
      (by unfold t allowance; linarith only [ha.nonneg,hc])
  have h₃ : dot β E G ^ 2 ≤ 1296 * (t * c) := (dot_bound hE hG).trans_eq (by ring)
  have hz : dot β D Y = 0 := adapted_vanish (by omega) β v j w hp
  have h : dot β E Y = dot β J Q - dot β E G := split_frame β v e p j w
  rw [dot_sub_right hA.1 hX hY] at h₁
  have h' : dot β E Y = dot β A Y := by
    unfold E
    rw [dot_sub_left hA.1 hD.1 hY,hz,sub_zero]
  rw [h'] at h
  exact add_three (by rw [← h,sub_add_cancel]) h₁ h₂ h₃

theorem refined_row (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (j : Fin 3) (hw : LocalWeights v R w) (hin : inside v R e)
    (hl : ∀ q, w q ≤ b) (ha : SqCost β a (energy β (frame v) j w)) :
    (thirdTest β v j w (row e (frame v) j) -
      6 * scaleMean β v j w * divergence e w) ^ 2 ≤
        3930 * (allowance β R a b * coefficient β R) := by
  let A := energy β (frame v) j w
  let Y := pairedRow β (frame v) j w e
  have hA := (energy_cost he hm hb (frame_cont v) j hw).1
  have hY := (pairedRow_cost he hm hb (frame_cont v) j hw e).1
  have h := sharpened_contact he hm hb j hw hin hl ha
  have ht : trueRow β v j w e = fun U ↦ Y U - 6 * divergence e w := rfl
  rw [ht,dot_sub_right hA hY continuous_const] at h
  have hc : dot β A (fun _ ↦ 6 * divergence e w) =
      6 * scaleMean β v j w * divergence e w := by
    unfold dot
    rw [integral_mul_const]
    change scaleMean β v j w * _ = _
    ring
  rw [hc] at h
  exact h

theorem refined_cycle (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (j : Fin 3) (hw : LocalWeights v R w) (x : S) (l k d : Fin 4)
    (hx : inBox4D R (x + v)) (h : ∀ i, ((x + v) i).val + 1 < M)
    (b : ℝ) (ha : SqCost β a (energy β (frame v) j w)) :
    thirdTest β v j w (cycleDiff v j x l k d) ^ 2 ≤
      allowance β R a b * coefficient β R := by
  let F := cycleDiff v j x l k d
  let X (p : P) (U : Ω) := β * (F U * field (frame v) j p U)
  have hf := signed_estimate he hm hb j v x l k d hx h
  have hx' (p : P) : SqCost β (cycleCost β R) (X p) :=
    scaled_sq hb (hf.1.mul (field_cont (frame_cont v) j p)) (hf.pair hb v j p)
  have ht := hw.average (X := X) fun p _ ↦ hx' p
  have hs (U : Ω) : (∑ p, w p * X p U) = β * (linear (frame v) j w U * F U) := by
    rw [linear,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by unfold X; ring
  simp_rw [hs] at ht
  have h₁ : a ≤ allowance β R a b := by
    unfold allowance
    linarith only [coefficient_nn hb R,sq_nonneg b]
  have h₂ : cycleCost β R ≤ coefficient β R := le_add_of_nonneg_left (row_nn hb R)
  exact dot_bound (ha.mono h₁) (ht.mono h₂)


def remainderPrice (β : ℝ) (R : ℕ) (a b : ℝ) :=
  125888 * (allowance β R a b * coefficient β R)

theorem remainder_nn (ha : 0 ≤ a) (hb : 0 < β) (R : ℕ) (b : ℝ) :
    0 ≤ remainderPrice β R a b := by
  have := coefficient_nn hb R
  unfold remainderPrice allowance
  positivity

theorem lap_with_fourth (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (j : Fin 3) (hw : LocalWeights v R w) (o : S) (l k : Fin 4) (x : SiteZ4)
    {z : S} (hs : stencil r R z v o x)
    (hl : ∀ q, w q ≤ b) (ha : SqCost β a (energy β (frame v) j w)) :
    (-lapZ4 (tested β v o j w l k) x -
      6 * scaleMean β v j w * curlSource o w l k x) ^ 2 ≤ remainderPrice β R a b := by
  let u := allowance β R a b * coefficient β R
  let D := tested β v o j w
  let c := 6 * scaleMean β v j w
  have hM : 2 ≤ M := by omega
  have ht (a : Fin 4) (y : SiteZ4) (hy : inside v R (atSite o y,a)) :
      (coDerivZ4 D a y - c * divSource o w a y) ^ 2 ≤ (3930 * u) := by
    unfold D
    rw [tested_div hM]
    exact refined_row he hm hb j hw hy hl ha
  have hd (a t : Fin 4) :
      (fwdDiffZ4 t (coDerivZ4 D a) x - c * fwdDiffZ4 t (divSource o w a) x) ^ 2 ≤
        4 * (3930 * u) := by
    have h := diff_sq (ht a _ (hs.1 a t).2.1) (ht a _ (hs.1 a t).1.1)
    unfold fwdDiffZ4
    exact (le_of_eq (by ring)).trans h
  let T (t : Fin 4) := bwdDiffZ4 t (bianchiDefectZ4 D t l k) x
  have hc (t : Fin 4) : T t ^ 2 ≤ 4 * u := by
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hs.2 t
    unfold T bwdDiffZ4 D
    rw [tested_bianchi,tested_bianchi]
    exact diff_sq (refined_cycle he hm hb j hw _ t l k h₁ h₂ b ha)
      (refined_cycle he hm hb j hw _ t l k h₃ h₄ b ha)
  have hsum : (∑ t, T t) ^ 2 ≤ 64 * u := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) T
    have hh' := Finset.sum_le_sum (s := Finset.univ) fun t _ ↦ hc t
    simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul] at hh hh'
    push_cast at hh hh'
    linarith only [hh,hh']
  have h1 := diff_sq (hd k l) (hd l k)
  let X := (fwdDiffZ4 l (coDerivZ4 D k) x - c * fwdDiffZ4 l (divSource o w k) x) -
    (fwdDiffZ4 k (coDerivZ4 D l) x - c * fwdDiffZ4 k (divSource o w l) x)
  have hx : X ^ 2 ≤ 16 * (3930 * u) := h1.trans_eq (by ring)
  have hi : -lapZ4 (D l k) x - c * curlSource o w l k x = X - ∑ t, T t := by
    rw [weitzenbock_skewTwoFormZ4 D (tested_skew β v o j w),curlSource]
    unfold X T
    ring
  change (-lapZ4 (D l k) x - c * curlSource o w l k x) ^ 2 ≤
    125888 * u
  rw [hi]
  linarith only [hx,hsum,sq_nonneg (X + ∑ t, T t)]


theorem coefficient_bound (hr : 1 ≤ r) (hb : 1 ≤ β) :
    β * coefficient β (width r) ≤ (r : ℝ) ^ 2 * coefficient 1 6 := by
  have hp : 0 < β := by linarith only [hb]
  have h : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hu : 1 ≤ β * (r : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ h)
  have hs : 0 ≤ secondPrice := by unfold secondPrice; positivity
  have ha : β * (secondPrice / β ^ 2) ≤ (r : ℝ) ^ 2 * secondPrice := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < β ^ 2)]
    linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg hp.le hs)]
  have hx : β * rowPrice β (width r) ≤ (r : ℝ) ^ 2 * rowPrice 1 6 := by
    unfold rowPrice
    rw [← mul_assoc,mul_comm β 2,mul_assoc,mul_add,mul_div_cancel₀ _ hp.ne']
    norm_num
    linarith only [flux_scale hr,ha]
  have hc : β * cycleCost β (width r) ≤ (r : ℝ) ^ 2 * cycleCost 1 6 := by
    unfold cycleCost
    rw [mul_div_cancel₀ _ hp.ne',div_one]
    linarith only [mul_le_mul_of_nonneg_right (bianchi_scale hr) thirdBound_nn]
  unfold coefficient
  linarith only [hx,hc]

end
end Aperanton.TheCubicWilsonEquationWithTheFourthMomentOfTheAverage4D
