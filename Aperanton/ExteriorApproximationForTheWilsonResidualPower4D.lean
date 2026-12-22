/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RemovingInteriorCurlsFromTheConditionalWilsonPair4D
import Aperanton.TwoWilsonConfigurationsWithACommonExterior4D

/-!
# The residual power of a Wilson cube in two configurations

Use the translated axial frame on the same integer chart for both
configurations. Align them by one constant conjugation at the negative
corner. Matching torus links outside the ball give exactly the exterior
gauge relation of the lattice estimate. The Pauli sum is invariant under
the alignment. A weighted sum of plaquette deficits controls the error
and has an explicit third moment under the full Wilson law.
-/

namespace Aperanton.ExteriorApproximationForTheWilsonResidualPower4D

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
open Aperanton.CancellationOfTheContactInASignedWilsonPairWithAnEnergyInsertion4D
open Aperanton.DiscreteHarmonicAveragingOnFourDimensionalShells (representation kernel_nonneg)
open Aperanton.WickEstimateForTwoWilsonPlaquettesInAnAxialChart4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls (Face Forms)
open Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D (liftFace)
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
  (edges insideSpace boxProj box_norm box_mem)
open Aperanton.ACompactPrimitiveForALatticeCurlWithExplicitNormBound (amplitude bounded_combination)
open Aperanton.FiniteCurlTestsOnTheIntegerLattice4D
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D (shell)
open Aperanton.RemovingInteriorCurlsFromTheConditionalWilsonPair4D
open Aperanton.TwoWilsonConfigurationsWithACommonExterior4D
open Aperanton.TheExteriorOfAFourDimensionalLinkBox (corner by_coord)
open Aperanton.UniformFourthMomentOfTransportedPauliCurrentsOnACut4D (common_sum readSum)
open Aperanton.RescaledOffDiagShellBound4D (torusCoordDist torusInfDist)
open scoped RealInnerProductSpace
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

/-! ## The torus exterior in a chart -/

variable {t : ℕ} {U V : (Link4D (cube4 M) → SU2Group)}

def Agree (t : ℕ) (z : S) (U V : Ω) := ∀ e, ¬ballLinkPred M t z e → U e = V e

theorem lift_dist (x y : ZMod M) (hd : torusCoordDist M x y ≤ t) :
    ∃ a : ℤ, a.natAbs ≤ t ∧ x + (a : ZMod M) = y := by
  rcases min_le_iff.mp hd with h|h
  · refine ⟨-((x - y).val : ℤ),?_,?_⟩
    · simpa only [Int.natAbs_neg,Int.natAbs_natCast] using h
    rw [Int.cast_neg,Int.cast_natCast,ZMod.natCast_zmod_val]
    abel
  refine ⟨((y - x).val : ℤ),?_,?_⟩
  · simpa only [Int.natAbs_natCast] using h
  rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  abel

theorem chart_outside (hM : width r ≤ M) (z : S) {x : SiteZ4} (hx : infNormZ4 x ≤ r)
    (ht : t < infNormZ4 x) : t < torusInfDist M z (atSite z x) := by
  by_contra! h
  have hh (i : Fin 4) : torusCoordDist M (z i) (atSite z x i) ≤ t :=
    (Finset.le_sup (f := fun i ↦ torusCoordDist M (z i) (atSite z x i))
      (Finset.mem_univ i)).trans h
  choose a ha he using fun i ↦ lift_dist (z i) (atSite z x i) (hh i)
  have he' : atSite z a = atSite z x := funext he
  have ha' : infNormZ4 a ≤ t := by_coord ha
  have e := atSite_inj hM z (ha'.trans (by omega)) hx he'
  exact ht.not_ge (e ▸ ha')

def rotated (v z : S) (U : Ω) (g : G₂) (x : SiteZ4) :=
  g * site v (atSite z x) U

def links (v z : S) (U : Ω) (g : G₂) : Connection :=
  fun x i ↦ rotated v z U g x * U (atSite z x,i) * (rotated v z U g (shiftZ4 x i))⁻¹

def aligner (t : ℕ) (v z : S) (U V : Ω) :=
  rotated v z U 1 (corner (t + 3)) * (rotated v z V 1 (corner (t + 3)))⁻¹

def changeFrame (t : ℕ) (v z : S) (U V : Ω) (x : SiteZ4) :=
  rotated v z U 1 x * (rotated v z V (aligner t v z U V) x)⁻¹

theorem aligned_links (hM : width r ≤ M) (hr : t + 3 ≤ r) (v z : S) (hu : Agree t z U V) :
    Matches t (t + 3) (links v z U 1) (links v z V (aligner t v z U V))
      (changeFrame t v z U V) := by
  constructor
  · unfold changeFrame aligner rotated
    group
  intro x hx ho i
  have e : U (atSite z x,i) = V (atSite z x,i) :=
    hu _ (not_le.mpr (chart_outside hM z (hx.trans hr) ho))
  unfold links changeFrame
  rw [e]
  group

omit [NeZero M] in
theorem links_hol (v z : S) (U : Ω) (g : G₂) (p : Face) :
    TwoWilsonConfigurationsWithACommonExterior4D.hol (links v z U g) p =
      rotated v z U g p.1 * plaquetteHolonomy4D U (liftFace z p) *
        (rotated v z U g p.1)⁻¹ := by
  simp only [TwoWilsonConfigurationsWithACommonExterior4D.hol,links,plaquetteHolonomy4D,
    liftFace,atSite_shift]
  rw [shiftZ4_comm p.1 p.2.1.1 p.2.1.2]
  group

omit [NeZero M] in
theorem links_sum (v z : S) (U : Ω) (g : G₂) (s : ℕ) (F : Forms) (j : Fin 3) :
    signedSum s F (links v z U g) j =
      readSum (faces s) F (fun p ↦ g * frame v (liftFace z p) U)
        (fun p ↦ plaquetteHolonomy4D U (liftFace z p)) j := by
  simp only [signedSum,readSum,links_hol,reading_eq]
  rfl

omit [NeZero M] in
theorem links_power (v z : S) (U : Ω) (g : G₂) (t : ℕ) (p : CubeFace4D) :
    sumPower (t + 1) (remnant t (index p)) (links v z U g) = residualPower t v z p U := by
  let F := remnant t (index p)
  rw [sumPower,residualPower,ContinuousMap.sum_apply]
  simp_rw [links_sum]
  rw [common_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [readSum,residualField,combo,ContinuousMap.pow_apply,ContinuousMap.sum_apply,
    ContinuousMap.smul_apply,smul_eq_mul,mode,ContinuousMap.coe_mk,field]

/-! ## A common price for all the links of the chart -/

def weightBudget (r t : ℕ) :=
  ((edges (t + 3)).card : ℝ) * TheSignedBianchiEstimateForConditionalWilsonCurvature4D.length
    (width r) ^ 2

def costField (w : P → ℝ) (U : Ω) := ∑ p, w p * defect p U

def Pays (t : ℕ) (v z : S) (w : P → ℝ) :=
  ∀ U g, ∀ x, infNormZ4 x ≤ t + 3 → ∀ i,
    δ 1 (links v z U g x i) ≤ costField w U

theorem costField_nn {w : P → ℝ} (hw : ∀ p, 0 ≤ w p) (U : Ω) :
    0 ≤ costField w U := Finset.sum_nonneg fun p _ ↦ mul_nonneg (hw p) (defect_nn p U)

theorem costField_cont (w : P → ℝ) : Continuous (costField w) :=
  continuous_finsetSum _ fun p _ ↦ continuous_const.mul (defect_cont p)

omit [NeZero M] in
theorem links_deficit (v z : S) (U : Ω) (g : G₂) (x : SiteZ4) (i : Fin 4) :
    δ 1 (links v z U g x i) = δ 1 (links v z U 1 x i) := by
  have h : links v z U g x i = g * links v z U 1 x i * g⁻¹ := by
    unfold links rotated
    group
  rw [h,← len_sq,len_conj,len_sq]

theorem links_price (hM : width r ≤ M) (hr : t + 3 ≤ r) (z : S)
    {e : SiteZ4 × Fin 4} (he : e ∈ edges (t + 3)) :
    AreaBound (TheSignedBianchiEstimateForConditionalWilsonCurvature4D.length (width r))
      (fun _ ↦ 1) (fun U ↦ links (chart r z) z U 1 e.1 e.2) := by
  obtain ⟨x,i⟩ := e
  let y := atSite z x
  let v := chart r z
  have h := chart_bounds hM z ((edge_mem.mp he).trans hr)
  have hi : ((y + v) i).val + 1 < M := (h i).2.2
  have hin : inBox4D (width r) (y + v) := fun k ↦ (h k).2.1
  have hx := ((axial_length (y + v) i hi).shift v).mono (by positivity)
    (show (height (y + v) : ℝ) + 1 ≤
      TheSignedBianchiEstimateForConditionalWilsonCurvature4D.length (width r) from
        add_le_add (height_le hin) le_rfl)
  refine hx.change fun U ↦ ?_
  simp only [link,gaugeTransform4D,links,rotated,one_mul,atSite_shift,shiftSite4D_add,
    shiftConfig_apply,site,axial,y,v]

theorem exists_weights (hM : width r ≤ M) (hr : t + 3 ≤ r) (z : S) :
    ∃ w : P → ℝ, (∀ p, 0 ≤ w p) ∧ ∑ p, w p ≤ weightBudget r t ∧ Pays t (chart r z) z w := by
  let v := chart r z
  let D := edges (t + 3)
  let a := TheSignedBianchiEstimateForConditionalWilsonCurvature4D.length (width r)
  have h (e : SiteZ4 × Fin 4) (he : e ∈ D) : ∃ w : P → ℝ, (∀ p, 0 ≤ w p) ∧
      ∑ p, w p ≤ a ^ 2 ∧ ∀ U, δ 1 (links v z U 1 e.1 e.2) ≤ costField w U :=
    links_price hM hr z he
  choose! w hw hsum hdom using h
  refine ⟨fun p ↦ ∑ e ∈ D, w e p,fun p ↦ Finset.sum_nonneg fun e he ↦ hw e he p,?_,?_⟩
  · rw [Finset.sum_comm]
    refine (Finset.sum_le_sum hsum).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    rfl
  intro U g x hx i
  have he : (x,i) ∈ D := edge_mem.mpr hx
  rw [links_deficit]
  refine (hdom _ he U).trans ?_
  simp only [costField,Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := D)]
  exact Finset.single_le_sum (f := fun e ↦ ∑ p, w e p * defect p U)
    (fun e he ↦ costField_nn (hw e he) U) he

/-! ## The price for one refresh in a Wilson ball -/

variable {w : Plaquette4D (cube4 M) → ℝ}

theorem short_links {z : S} (hp : Pays t (chart r z) z w) (U : Ω) (g : G₂)
    {D : ℝ} (hd : costField w U ≤ D) :
    Short (t + 3) (Real.sqrt D) (links (chart r z) z U g) :=
  fun x hx i ↦ Real.sqrt_le_sqrt ((hp U g x hx i).trans hd)

theorem model_change (hM : width r ≤ M) (hr : t + 3 ≤ r) (z : S)
    (hw : ∀ p, 0 ≤ w p) (hp : Pays t (chart r z) z w) (hu : Agree t z U V) :
    |model t (chart r z) z U - model t (chart r z) z V| ≤
      (powerPrice (t + 1) / 8) * Real.sqrt (costField w U + costField w V) ^ 3 := by
  let v := chart r z
  let E := Real.sqrt (costField w U + costField w V)
  let g := aligner t v z U V
  have ha : Short (t + 3) E (links v z U 1) :=
    short_links hp U _ (le_add_of_nonneg_right (costField_nn hw V))
  have hb : Short (t + 3) E (links v z V g) :=
    short_links hp V _ (le_add_of_nonneg_left (costField_nn hw U))
  have h (p : CubeFace4D) : |residualPower t v z p U - residualPower t v z p V| ≤
      powerPrice (t + 1) * E ^ 3 := by
    rw [← links_power v z U 1,← links_power v z V g]
    exact power_difference (s := t + 1) (by omega) (Real.sqrt_nonneg _) ha hb
      (aligned_links hM hr v z hu) (remnant_in t (index_mem t p)) (remnant_norm _ _)
      (remnant_orthogonal _ _)
  simp only [model,ContinuousMap.smul_apply,ContinuousMap.sum_apply,smul_eq_mul,← mul_sub,
    abs_mul,← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s := Finset.univ) fun p _ ↦ h p)) (abs_nonneg _)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,card_cubeFace4D]
  unfold E
  norm_num
  ring

theorem model_square_change (hM : width r ≤ M) (hr : t + 3 ≤ r) (z : S)
    (hw : ∀ p, 0 ≤ w p) (hp : Pays t (chart r z) z w) (hu : Agree t z U V) :
    (model t (chart r z) z U - model t (chart r z) z V) ^ 2 ≤
      (powerPrice (t + 1) ^ 2 / 16) * (costField w U ^ 3 + costField w V ^ 3) := by
  have hu' := costField_nn hw U
  have hv' := costField_nn hw V
  have h := pow_le_pow_left₀ (abs_nonneg _) (model_change hM hr z hw hp hu) 2
  rw [sq_abs,mul_pow,← pow_mul,mul_comm 3 2,pow_mul,Real.sq_sqrt (add_nonneg hu' hv')] at h
  have hh : (costField w U + costField w V) ^ 3 ≤
      4 * (costField w U ^ 3 + costField w V ^ 3) := by
    linarith only [mul_nonneg (add_nonneg hu' hv') (sq_nonneg (costField w U - costField w V))]
  refine h.trans ((mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq ?_)
  ring

/-! ## The third moment of the price -/

theorem weighted_cube {ι : Type*} [Fintype ι] (w X : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ X i) :
    (∑ i, w i * X i) ^ 3 ≤ (∑ i, w i) ^ 2 * ∑ i, w i * X i ^ 3 := by
  let a := ∑ i, w i
  let b := ∑ i, w i * X i
  have ha : 0 ≤ a := Finset.sum_nonneg fun i _ ↦ hw i
  have hb : 0 ≤ b := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hx i)
  rcases ha.eq_or_lt with h|h
  · have hz (i : ι) : w i = 0 :=
      le_antisymm ((Finset.single_le_sum (f := w) (fun k _ ↦ hw k)
        (Finset.mem_univ i)).trans_eq h.symm) (hw i)
    simp [hz]
  have hh (i : ι) : 3 * b ^ 2 * a * (w i * X i) ≤ a ^ 3 * (w i * X i ^ 3) +
      2 * b ^ 3 * w i := by
    have h₁ : 0 ≤ a * X i + 2 * b :=
      add_nonneg (mul_nonneg ha (hx i)) (by positivity)
    linarith only [mul_nonneg (hw i) (mul_nonneg (sq_nonneg (a * X i - b)) h₁)]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hh i
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at hs
  change 3 * b ^ 2 * a * b ≤ a ^ 3 * (∑ i, w i * X i ^ 3) + 2 * b ^ 3 * a at hs
  change b ^ 3 ≤ a ^ 2 * _
  apply le_of_mul_le_mul_left _ h
  linarith only [hs]

theorem cost_moment (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hw : ∀ p, 0 ≤ w p) (hW : ∑ p, w p ≤ b) :
    β ^ 3 * (∫ U, costField w U ^ 3 ∂law M β) ≤ b ^ 3 * thirdBound := by
  let X (p : P) (U : Ω) := (β * defect p U) ^ 3
  let a := ∑ p, w p
  have ha : 0 ≤ a := Finset.sum_nonneg fun p _ ↦ hw p
  have hi (p) : Integrable (fun U ↦ w p * X p U) (law M β) :=
    (integrable β ((continuous_const.mul (defect_cont p)).pow 3)).const_mul _
  have hx (U : Ω) : β ^ 3 * costField w U ^ 3 ≤ a ^ 2 * ∑ p, w p * X p U := by
    have h := weighted_cube w (fun p ↦ β * defect p U) hw
      (fun p ↦ mul_nonneg hb.le (defect_nn p U))
    rw [← mul_pow,costField,Finset.mul_sum]
    simp_rw [mul_left_comm β (w _) (defect _ U)]
    exact h
  rw [← integral_const_mul]
  refine (integral_mono ((integrable β ((costField_cont w).pow 3)).const_mul _)
    ((integrable_finsetSum _ fun p _ ↦ hi p).const_mul _) hx).trans ?_
  rw [integral_const_mul,integral_finsetSum _ (fun p _ ↦ hi p)]
  have hh (p) : (∫ U, w p * X p U ∂law M β) ≤ w p * thirdBound := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (third_moment he hm hb p) (hw p)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun p _ ↦ hh p)
    (sq_nonneg a)).trans ?_
  rw [← Finset.sum_mul]
  refine le_trans (le_of_eq (show a ^ 2 * (a * thirdBound) = a ^ 3 * thirdBound by ring)) ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hW _) thirdBound_nn

end
end Aperanton.ExteriorApproximationForTheWilsonResidualPower4D
