/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheCommonInteriorTermsOfTwoWilsonShellEnergies4D

/-!
# Exterior curl control at the square root of the face count

After removing a gradient, erase the exterior part of the potential
and pair the resulting curl with the residual. Its pairing vanishes
exactly by orthogonality. The erased part contributes at most four
times the exterior bound per face. Cauchy-Schwarz on the faces keeps
the square root of their number.

Pass to the power by retaining the actual sum of squares of the two
residuals. A fourth power estimate then separates one measured source
and two unconditioned powers from the fourth moments of the individual
link deficits.

-/

namespace Aperanton.ExteriorCurlControlAtTheSquareRootOfTheFaceCount4D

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
open Aperanton.ExteriorApproximationForTheWilsonResidualPower4D
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
  (raw_full shell_continuous shell_eq)
open Aperanton.NestedBallConditionalTowerLaw4D (ballCondExpect_congr_exterior)
open Aperanton.ExteriorPowerAndTheSecondMomentOfTheConditionalWilsonCube4D
  (cross sumCross energy_pair predictionPrice)
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
  (basis basis_bound basis_norm globalProj global_norm global_eq global_mem harmonic)
open Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D
  (planeTile free_pair freeError tile_moved)
open Aperanton.TheLatticeHarmonicKernelInTheWilsonShellEnergy4D
  (marked contraction R probe linearResponse remainderSum kernel kernelEnergy kernel_bound
    expand_remainder)
open Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D
  (difference difference_div difference_skew signed_pair)
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
  (column_dot basis_dot val_forward Plane)
open Aperanton.TheCommonInteriorTermsOfTwoWilsonShellEnergies4D (weighted_bound)
open Aperanton.ACompactPrimitiveForALatticeCurlWithExplicitNormBound (Pot replace replace_curl)
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls (column_mem)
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

variable {s t : ℕ} {F : Forms} {D E : ℝ}

theorem erase_outside (h : InBox s F) (hf : ‖F‖ ≤ 1) (hi : F ∈ (insideSpace t)ᗮ)
    (g : Face → ℝ) (A : Pot) (u : SiteZ4 → ℝ) (hd : 0 ≤ D) (he : 0 ≤ E)
    (hg : ∀ p ∈ faces s, |g p - fieldStrengthZ4 A p.2.1.1 p.2.1.2 p.1| ≤ D)
    (ha : ∀ e ∈ edges (s + 1), t < infNormZ4 e.1 → |A e.1 e.2 - fwdDiffZ4 e.2 u e.1| ≤ E) :
    |∑ p ∈ faces s, F p * g p| ≤ Real.sqrt ((faces s).card : ℝ) * (D + 4 * E) := by
  let B := replace A u
  let C : Pot := fun x i ↦ if infNormZ4 x ≤ t then B x i else 0
  let f (p : Face) := fieldStrengthZ4 C p.2.1.1 p.2.1.2 p.1
  have hz : (∑ p ∈ faces s, F p * f p) = 0 := by
    unfold f
    rw [test_curl h C]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    by_cases hx : infNormZ4 e.1 ≤ t
    · rw [hi _ (column_mem ((mem_boxZ4_iff _ _).mpr hx) e.2),mul_zero]
    · rw [show C e.1 e.2 = 0 from ite_eq_right hx,zero_mul]
  have he' (x) (hx : infNormZ4 x ≤ s + 1) (i : Fin 4) : |B x i - C x i| ≤ E := by
    unfold C
    split_ifs with ht
    · rwa [sub_self,abs_zero]
    · rw [sub_zero]
      exact ha (x,i) (edge_mem.mpr hx) (lt_of_not_ge ht)
  have hx (p) (hp : p ∈ faces s) : |g p - f p| ≤ D + 4 * E := by
    have hy : infNormZ4 p.1 ≤ s := face_mem.mp hp
    have h₁ := hg p hp
    rw [←replace_curl A u] at h₁
    have hc (i j : Fin 4) :
        |fwdDiffZ4 i (fun x ↦ B x j) p.1 - fwdDiffZ4 i (fun x ↦ C x j) p.1| ≤ E + E := by
      unfold fwdDiffZ4
      rw [sub_sub_sub_comm]
      exact (abs_sub _ _).trans (add_le_add (he' _
        ((infNormZ4_shift_le _ _).1.trans (Nat.succ_le_succ hy)) j)
        (he' _ (Nat.le_succ_of_le hy) j))
    refine (abs_sub_le _ _ _).trans (add_le_add h₁ ?_)
    change |fieldStrengthZ4 B p.2.1.1 p.2.1.2 p.1 - fieldStrengthZ4 C p.2.1.1 p.2.1.2 p.1| ≤ _
    unfold fieldStrengthZ4
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add (hc _ _) (hc _ _)).trans_eq (by ring))
  have hh := weighted_bound hf hx
  simp only [mul_sub,Finset.sum_sub_distrib,hz,sub_zero,
    abs_of_nonneg (show 0 ≤ D + 4 * E by positivity)] at hh
  exact hh

variable {A B : Connection} {H : SiteZ4 → G₂}

def coefficient (s : ℕ) :=
  Real.sqrt ((faces s).card : ℝ) * (24 + 4 * edgeFactor (s + 2))

theorem new_difference (hs : t < s + 2) (he : 0 ≤ E)
    (ha : Short (s + 2) E A) (hb : Short (s + 2) E B) (hm : Matches t (s + 2) A B H)
    (hf : InBox s F) (hn : ‖F‖ ≤ 1) (hi : F ∈ (insideSpace t)ᗮ) (j : Fin 3) :
    |signedSum s F A j - signedSum s F B j| ≤ coefficient s * E ^ 2 := by
  have h := erase_outside hf hn hi (fun p ↦
    coordinate j (TwoWilsonConfigurationsWithACommonExterior4D.hol A p) -
      coordinate j (TwoWilsonConfigurationsWithACommonExterior4D.hol B p))
    (relative A B j) (fun x ↦ -coordinate j (H x))
    (show 0 ≤ 24 * E ^ 2 by positivity)
    (show 0 ≤ edgeFactor (s + 2) * E ^ 2 by unfold edgeFactor; positivity)
    (face_difference ha hb j) (exterior_linear hs he ha hb hm j)
  simp only [mul_sub,Finset.sum_sub_distrib] at h
  refine h.trans_eq ?_
  unfold coefficient
  ring

theorem power_diff {ι : Type*} [Fintype ι] {X Y : ι → ℝ} {Z : ι → ℝ}
    (hz : ∀ i, (X i - Y i) ^ 2 ≤ a * Z i) :
    ((∑ i, X i) - ∑ i, Y i) ^ 2 ≤ (Fintype.card ι : ℝ) * (a * ∑ i, Z i) := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι ↦ (1 : ℝ))
    (fun i ↦ X i - Y i)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hh
  rw [←Finset.sum_sub_distrib]
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ ↦ hz i)

theorem retain_power (hs : t < s + 2) (he : 0 ≤ E)
    (ha : Short (s + 2) E A) (hb : Short (s + 2) E B) (hm : Matches t (s + 2) A B H)
    (hf : InBox s F) (hn : ‖F‖ ≤ 1) (hi : F ∈ (insideSpace t)ᗮ) :
    (sumPower s F A - sumPower s F B) ^ 2 ≤
      6 * (coefficient s * E ^ 2) ^ 2 * (sumPower s F A + sumPower s F B) := by
  let X := signedSum s F A
  let Y := signedSum s F B
  have h (j : Fin 3) : (X j ^ 2 - Y j ^ 2) ^ 2 ≤
      (2 * (coefficient s * E ^ 2) ^ 2) * (X j ^ 2 + Y j ^ 2) := by
    have h₁ : (X j - Y j) ^ 2 ≤ (coefficient s * E ^ 2) ^ 2 := by
      rw [←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (new_difference hs he ha hb hm hf hn hi j) 2
    have h₂ : (X j + Y j) ^ 2 ≤ 2 * (X j ^ 2 + Y j ^ 2) := by
      linarith only [sq_nonneg (X j - Y j)]
    rw [sq_sub_sq, mul_comm, mul_pow]
    exact (mul_le_mul h₁ h₂ (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have hx := power_diff (X := fun j ↦ X j ^ 2) (Y := fun j ↦ Y j ^ 2)
    (Z := fun j ↦ X j ^ 2 + Y j ^ 2) h
  rw [Fintype.card_fin,Finset.sum_add_distrib] at hx
  refine hx.trans_eq ?_
  unfold sumPower X Y
  push_cast
  ring

variable {U V : Link4D (cube4 M) → SU2Group}

omit [NeZero M] in
theorem model_nonpos (t : ℕ) (v z : S) (U : Ω) : model t v z U ≤ 0 := by
  simp only [model,ContinuousMap.smul_apply,ContinuousMap.sum_apply,smul_eq_mul,residualPower,
    ContinuousMap.pow_apply]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)

theorem retain_model (hM : width r ≤ M) (hr : t + 3 ≤ r) (z : S)
    (hu : Agree t z U V) (he : 0 ≤ E)
    (ha : Short (t + 3) E (links (chart r z) z U 1))
    (hb : Short (t + 3) E (links (chart r z) z V (aligner t (chart r z) z U V))) :
    (model t (chart r z) z U - model t (chart r z) z V) ^ 2 ≤
      (coefficient (t+1) * E ^ 2) ^ 2 *
        (-model t (chart r z) z U + -model t (chart r z) z V) := by
  let v := chart r z
  let g := aligner t v z U V
  let X (p : CubeFace4D) := residualPower t v z p U
  let Y (p : CubeFace4D) := residualPower t v z p V
  have h (p : CubeFace4D) : (X p - Y p) ^ 2 ≤
      6 * (coefficient (t+1) * E ^ 2) ^ 2 * (X p + Y p) := by
    unfold X Y
    rw [←links_power v z U 1,←links_power v z V g]
    exact retain_power (s := t + 1) (by omega) he ha hb (aligned_links hM hr v z hu)
      (remnant_in t (index_mem t p)) (remnant_norm _ _) (remnant_orthogonal _ _)
  have h₀ := power_diff (X := X) (Y := Y) (Z := fun p ↦ X p + Y p) h
  rw [card_cubeFace4D,Finset.sum_add_distrib] at h₀
  have h₁ : 0 ≤ (∑ p, X p) + ∑ p, Y p := by
    simp only [X,Y,residualPower,ContinuousMap.sum_apply,ContinuousMap.pow_apply]
    exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  simp only [model,ContinuousMap.smul_apply,ContinuousMap.sum_apply,smul_eq_mul]
  unfold X Y v at h₀ h₁
  push_cast at h₀
  linarith only [h₀,mul_nonneg (sq_nonneg (coefficient (t+1) * E ^ 2)) h₁]

def fourthBound := (6 / Real.exp 1) ^ 4 * 9

theorem fourth_defect (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (q : P) :
    (∫ U, (β * defect q U) ^ 4 ∂law M β) ≤ fourthBound := by
  have hc : Continuous (fun U ↦ (β * defect q U) ^ 4) :=
    (continuous_const.mul (defect_cont q)).pow 4
  rw [full β hc]
  exact (su2_plaquette_moment_bound_4D («N» := N) (p := q) q.2.1.1 (Or.inl rfl)
    he hm hb 4).trans_eq (by unfold fourthBound; push_cast; ring)

theorem average_fourth {ι : Type*} [Fintype ι] (hb : 0 < β)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (X : ι → Ω → ℝ) (hc : ∀ i, Continuous (X i))
    (hx : ∀ i, (∫ U, X i U ^ 4 ∂law M β) ≤ a) :
    (∫ U, (∑ i, w i * X i U) ^ 4 ∂law M β) ≤ (∑ i, w i) ^ 4 * a := by
  let f (i) : C(Ω, ℝ) := ⟨X i,hc i⟩
  have hh := fourth_sum Finset.univ w (fun i _ ↦ hw i) f
    (a := β ^ 2 * a) (β := β) (fun i _ ↦ mul_le_mul_of_nonneg_left (hx i) (sq_nonneg β))
  simp only [TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D.fourth,
    ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,f,ContinuousMap.coe_mk] at hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < β ^ 2)
  exact hh.trans_eq (by ring)

theorem cost_fourth (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (w : P → ℝ) (hw : ∀ p, 0 ≤ w p) (hs : ∑ p, w p ≤ a ^ 2) :
    β ^ 4 * (∫ U, costField w U ^ 4 ∂law M β) ≤ a ^ 8 * fourthBound := by
  have h := average_fourth hb w hw (fun p U ↦ β * defect p U)
    (fun p ↦ continuous_const.mul (defect_cont p)) (fourth_defect he hm hb)
  simp only [mul_left_comm (w _) β,←Finset.mul_sum,mul_pow,integral_const_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by unfold fourthBound; positivity))
  exact (pow_le_pow_left₀ (Finset.sum_nonneg fun p _ ↦ hw p) hs 4).trans_eq
    (by rw [←pow_mul])

def edgePrice (r t : ℕ) :=
  ((edges (t+3)).card : ℝ) *
    (TheSignedBianchiEstimateForConditionalWilsonCurvature4D.length (width r) ^ 8 * fourthBound)

theorem edge_moment (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hr : t + 3 ≤ r) (z : S) :
    ∃ Y : Ω → ℝ, Continuous Y ∧ (∀ U, 0 ≤ Y U) ∧
      β ^ 4 * (∫ U, Y U ∂law M β) ≤ edgePrice r t ∧
      ∀ U g, ∀ x, infNormZ4 x ≤ t + 3 → ∀ i,
        len (links (chart r z) z U g x i) ^ 8 ≤ Y U := by
  let v := chart r z
  let D := edges (t + 3)
  let c := TheSignedBianchiEstimateForConditionalWilsonCurvature4D.length (width r)
  have h (e : SiteZ4 × Fin 4) (he' : e ∈ D) : ∃ w : P → ℝ, (∀ p, 0 ≤ w p) ∧
      ∑ p, w p ≤ c ^ 2 ∧ ∀ U, δ 1 (links v z U 1 e.1 e.2) ≤ costField w U :=
    links_price hM hr z he'
  choose! w hw hsum hdom using h
  let Y (e) (U : Ω) := costField (w e) U ^ 4
  have hc (e) : Continuous (Y e) := (costField_cont (w e)).pow 4
  have hn (e U) : 0 ≤ Y e U := by unfold Y; positivity
  refine ⟨fun U ↦ ∑ e ∈ D, Y e U,continuous_finsetSum _ fun e _ ↦ hc e,
    fun U ↦ Finset.sum_nonneg fun e _ ↦ hn e U,?_,?_⟩
  · rw [integral_finsetSum D (fun e _ ↦ integrable β (hc e)),Finset.mul_sum]
    refine (Finset.sum_le_sum (s := D) (fun e h' ↦
      cost_fourth he hm hb (w e) (hw e h') (hsum e h'))).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    rfl
  intro U g x hx i
  have hi : (x,i) ∈ D := edge_mem.mpr hx
  refine le_trans ?_ (Finset.single_le_sum (f := fun e ↦ Y e U) (fun e _ ↦ hn e U) hi)
  rw [show 8 = 2 * 4 from rfl,pow_mul,len_sq,links_deficit]
  exact pow_le_pow_left₀ (pairDeficit_nonneg _ _ _) (hdom _ hi U) 4

theorem absorb_product {X A B u Z : ℝ} (hx : 0 ≤ X) (ha : 0 ≤ A)
    (h : B ^ 2 ≤ A * X) :
    |Z * u * B| ≤ u ^ 4 + X + Z ^ 4 * A ^ 2 := by
  have h₁ : |Z * u * B| ≤ X + Z ^ 2 * u ^ 2 * A := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [sq_abs,mul_pow]
    have hh := mul_le_mul_of_nonneg_left h (sq_nonneg (Z * u))
    linarith only [hh,sq_nonneg X,sq_nonneg (Z ^ 2 * u ^ 2 * A),
      mul_nonneg (mul_nonneg (sq_nonneg (Z * u)) ha) hx]
  refine h₁.trans ?_
  linarith only [sq_nonneg (u ^ 2 - Z ^ 2 * A),
    mul_nonneg (mul_nonneg (sq_nonneg Z) (sq_nonneg u)) ha]

def toll (β Z : ℝ) (t : ℕ) := Z ^ 4 * β ^ 2 * coefficient (t+1) ^ 4

theorem weighted_change (hM : width r ≤ M) (hr : t + 3 ≤ r) (z : S)
    (hu : Agree t z U V) (hb : 0 < β) (Z u : ℝ) {Y : Ω → ℝ} (hn : ∀ W, 0 ≤ Y W)
    (hY : ∀ W g, ∀ x, infNormZ4 x ≤ t + 3 → ∀ i,
      len (links (chart r z) z W g x i) ^ 8 ≤ Y W) :
    |Z * u * (β * (model t (chart r z) z U - model t (chart r z) z V))| ≤
      u ^ 4 + β * (-model t (chart r z) z U + -model t (chart r z) z V) +
        toll β Z t * (Y U + Y V) := by
  let v := chart r z
  let E := Real.sqrt (Real.sqrt (Real.sqrt (Y U + Y V)))
  have he : 0 ≤ E := Real.sqrt_nonneg _
  have heq : E ^ 8 = Y U + Y V := by
    unfold E
    rw [show 8 = 2 * 2 * 2 from rfl,pow_mul,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (add_nonneg (hn U) (hn V))]
  have hs (W : Ω) (g : G₂) (h : Y W ≤ Y U + Y V) : Short (t + 3) E (links v z W g) := by
    intro x hx i
    exact le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) he
      (((hY W g x hx i).trans h).trans_eq heq.symm)
  have h := retain_model hM hr z hu he (hs U 1 (le_add_of_nonneg_right (hn V)))
    (hs V _ (le_add_of_nonneg_left (hn U)))
  let A := β * (coefficient (t+1) * E ^ 2) ^ 2
  let X := β * (-model t v z U + -model t v z V)
  have hx : 0 ≤ X := mul_nonneg hb.le
    (add_nonneg (neg_nonneg.mpr (model_nonpos _ _ _ _)) (neg_nonneg.mpr (model_nonpos _ _ _ _)))
  have hh : (β * (model t v z U - model t v z V)) ^ 2 ≤ A * X := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg β)).trans_eq (by unfold A X v; ring)
  refine (absorb_product (u := u) (Z := Z) hx (by unfold A; positivity) hh).trans_eq ?_
  rw [←heq]
  unfold A X v toll
  ring

end
end Aperanton.ExteriorCurlControlAtTheSquareRootOfTheFaceCount4D
