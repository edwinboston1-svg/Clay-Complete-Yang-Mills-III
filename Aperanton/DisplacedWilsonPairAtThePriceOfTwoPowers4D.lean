/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TwoOverlappingWilsonBallsAndTheDisplacedCubeSource4D
import Aperanton.TheDisplacedProjectionBoundFromTwoWilsonBalls4D

/-!
# The Wilson cube covariance between two independent scales

For an observation at displacement x take a radius s for two
disjoint balls and a radius t for a single enclosing ball. On an
even torus of side at least 16 t⁴ and at coupling at least t⁴⁰,
subtract the displaced residual square before applying the bound
on the signed field. The contribution of the global projection
then occurs with its exact coefficient. The remaining signed
correction multiplies an entry at separation x or an entry in
the enclosing ball. Both products cost at most a constant times
(s t)⁻⁴. Sum the displaced residuals with signs before using the
enclosing-ball estimate.

-/

namespace Aperanton.DisplacedWilsonPairAtThePriceOfTwoPowers4D

open MeasureTheory Filter Topology
open Aperanton Aperanton.Peristrophe Aperanton.Psychrotes Aperanton.Klitys
open Aperanton.ContinuumO4Restoration4D
open Aperanton.LatticeGaugeModel4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.TheQuadraticForceTestForDissipationInAWilsonShell4D (law full integrable)
open Aperanton.TheConditionalDivergenceOfWilsonCurvatureInOneAxialFrame4D
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D
open Aperanton.TwoSpatialAveragesForTheWilsonShellEnergy4D
open Aperanton.CubicResponseOfAnAxialPlaquetteAverageInTheWilsonLaw4D
open Aperanton.CancellationOfTheContactInASignedWilsonPairWithAnEnergyInsertion4D
open Aperanton.WickEstimateForTwoWilsonPlaquettesInAnAxialChart4D
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
  (raw raw_full shell shell_eq shell_continuous raw_nonneg)
open Aperanton.NestedBallConditionalTowerLaw4D (ballCondExpect_congr_exterior)
open Aperanton.RemovingInteriorCurlsFromTheConditionalWilsonPair4D
open Aperanton.TwoWilsonConfigurationsWithACommonExterior4D
open Aperanton.ExteriorApproximationForTheWilsonResidualPower4D
open Aperanton.ExteriorPowerAndTheSecondMomentOfTheConditionalWilsonCube4D (source_at_sum)
open Aperanton.TheSourceWeightedInteriorRefreshOfTheWilsonResidual4D
  (fourthSource fourth_mark pairing_error errorBound)
open Aperanton.ExteriorCurlControlAtTheSquareRootOfTheFaceCount4D
  (average_fourth fourthBound)
open Aperanton.UniformWilsonShellEnergyOnAPowerWindow4D
  (power_window uniformConstant uniformConstant_pos)
open Aperanton.TheCommonTermEstimateOnTheFortiethPowerWilsonWindow4D
  (reach chart_sizes error_scale power_eight)
open Aperanton.AnnulusMeanSecondMomentBound4D
open Aperanton.RescaledOffDiagShellBound4D (torusInfDist)
open Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D (tile)

open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
  (basis basis_dot globalProj Face)
open Aperanton.FiniteCurlTestsOnTheIntegerLattice4D
open Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D (liftFace)
open Aperanton.TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D (offset_bound norm_add)
open Aperanton.TheLatticeHarmonicKernelInTheWilsonShellEnergy4D
  (kernel kernel_bound marked contraction R linearResponse probe expand_remainder)
open Aperanton.TheCommonInteriorTermsOfTwoWilsonShellEnergies4D
  (shift count rem weighted_bound curlCost shift_bound rem_reduced signed_reduced expense)
open Aperanton.DoubleSmoothingOfTheSignedWilsonPair4D
  (global_flip twoError uniform_shift)
open Aperanton.SquareSumPriceForRemovingInteriorCurlsAndTheHarmonicDiagonal4D (harmonic_entry)
open Aperanton.TheCommonTermEstimateOnTheFortiethPowerWilsonWindow4D
  (signed_scale power_four curl_scale entryPrice outer)
open Aperanton.TheDisplacedProjectionBoundFromTwoWilsonBalls4D (global_projection_entry_decay)
open Aperanton.CubeCovarianceAndTheGlobalLatticeProjection4D
  (pairKernel entry displaced tile_at origin_face covariance_sum)
open Aperanton.TwoOverlappingWilsonBallsAndTheDisplacedCubeSource4D
  (displacedSum displacedCross interior_residual insidePrice)
open Aperanton.ColdCubeAllAxisCellCovAndTail4D (cubeCubeCov cubeCubeCov_symm)

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
variable {M : ℕ} [NeZero M]
local notation "N" => cube4 M
local notation "Ω" => (Link4D N → G₂)
local notation "S" => Site4D N
variable {β : ℝ} {m : ℕ}

variable {r s t : ℕ} {p q : Face} {x : SiteZ4}

/-- Subtract the residual square with both legs still in the same chart. -/
theorem marked_pair_difference (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hr : t + 1 < r) (z : S) (j : Fin 3)
    (hq : q ∈ faces (t + 1)) (hp : p ∈ faces (t + 1)) :
    let v := chart r z
    let A := globalProj (basis q) p
    let B := kernel t p q
    |marked β v z j q p p - probe β (liftFace z q) (combo t v z j (remnant t p) ^ 2) -
      2 * A ^ 2| ≤ curlCost β r t + 2 * (|A| + |B|) * |shift β v z j q p| + 2 * |B| ^ 2 := by
  intro v A B
  let Y := linearResponse β t v z j q (remnant t p)
  let w := shift β v z j q p
  let X := probe β (liftFace z q) (combo t v z j (remnant t p) ^ 2)
  let D := marked β v z j q p p
  have h₁ : |X - Y ^ 2 / 2 - (D - (2 * A + w) ^ 2 / 2)| ≤
      (count t + 1) * expense t (divPrice β (width r)) := by
    have hw : 2 * A + w = R β v z j q p := by unfold w shift A; ring
    rw [hw,sq (R β v z j q p)]
    have h := rem_reduced he hm hb hM hr.le z j hq hp
    rw [←expand_remainder] at h
    exact h
  have h₂ : |Y - 2 * B - w| ≤ expense t (divCost β (width r)) :=
    signed_reduced he hm hb hM hr z j hq hp
  have hy : |Y| ≤ count t * Real.sqrt productPrice := by
    rw [←abs_of_nonneg (Real.sqrt_nonneg productPrice)]
    exact weighted_bound (remnant_norm t p) (g := R β v z j q)
      (s := t + 1) fun u _ ↦ (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt
        (corr_sq he hm hb (frame_cont v) j (liftFace z q) (liftFace z u)))
  have hx : |2 * B| ≤ 2 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left (kernel_bound t _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
      (mul_one _)
  have hw : |w| ≤ Real.sqrt productPrice + 2 := shift_bound he hm hb v z j _ _
  have h₃ := (abs_add_le (Y + 2*B) w).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add hy hx)) hw)
  change |D - X - 2 * A ^ 2| ≤ _
  rw [show D - X - 2 * A ^ 2 =
    -(X - Y ^ 2 / 2 - (D - (2 * A + w) ^ 2 / 2)) -
      (Y - 2 * B - w) * (Y + 2*B + w) / 2 + 2 * (A-B) * w - 2 * B ^ 2 by ring]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
  · rwa [abs_neg]
  · rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2),abs_mul]
    exact div_le_div_of_nonneg_right
      (mul_le_mul h₂ h₃ (abs_nonneg _) ((abs_nonneg _).trans h₂)) (by norm_num)
  · rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_sub A B)
      (by norm_num : (0 : ℝ) ≤ 2)) (abs_nonneg _)
  · rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2),abs_pow]

def farPrice : ℝ := 64 * 64 ^ 4

theorem far_entry (hp : 2 * infNormZ4 p.1 ≤ t) (hq : 2 * infNormZ4 q.1 ≤ t) :
    (t : ℝ) ^ 4 * |kernel t p q| ≤ farPrice := by
  by_cases ht : t < 32
  · have hh : (t : ℝ) ≤ 32 := by exact_mod_cast ht.le
    exact (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hh 4) (kernel_bound _ _ _)
      (abs_nonneg _) (by norm_num)).trans (by norm_num [farPrice])
  let d := t / 32
  have hd : 1 ≤ d := by unfold d; omega
  have hx : infNormZ4 p.1 + 8 * d + 1 < t := by unfold d; omega
  have hy : infNormZ4 q.1 + 8 * d + 1 < t := by unfold d; omega
  have h : |kernel t p q| ≤ 64 / (d : ℝ) ^ 4 := harmonic_entry hd hx hy p.2 q.2
  have hz : (t : ℝ) ≤ 64 * d := by exact_mod_cast (show t ≤ 64 * d by unfold d; omega)
  refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hz 4) h
    (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold farPrice
  field_simp

def entryError := curlCost 1 6 1 + 2 * (24 * entryPrice + farPrice) * twoError 1 6 1 +
  2 * farPrice ^ 2

theorem weight_bound {A B D C : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) (hb : (t : ℝ) ^ 40 ≤ β)
    (ha : (s : ℝ) ^ 4 * |A| ≤ 24 * entryPrice)
    (hk : (t : ℝ) ^ 4 * |B| ≤ farPrice)
    (hw : |D| ≤ twoError β (reach t) (outer t))
    (h : |C| ≤ curlCost β (reach t) t + 2 * (|A| + |B|) * |D| + 2 * |B| ^ 2) :
    ((s : ℝ) ^ 4 * (t : ℝ) ^ 4) * |C| ≤ entryError := by
  have ht := hs.trans hst
  have hks : (s : ℝ) ^ 4 * |B| ≤ farPrice := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg s) (by exact_mod_cast hst : (s : ℝ) ≤ t) _)
      (abs_nonneg _)).trans hk
  have hd := (mul_le_mul_of_nonneg_left hw (show 0 ≤ (t : ℝ) ^ 4 by positivity)).trans
    (power_four (signed_scale ht hb))
  have hp := mul_le_mul (add_le_add ha hks) hd (by positivity)
    (by unfold entryPrice farPrice; positivity)
  have hq := mul_le_mul hks hk (by positivity) (by unfold farPrice; positivity)
  have hc := power_eight (curl_scale ht le_rfl hb) hst
  refine (mul_le_mul_of_nonneg_left h (by positivity :
      0 ≤ (s : ℝ) ^ 4 * (t : ℝ) ^ 4)).trans ?_
  unfold entryError
  linarith only [hp,hq,hc]

theorem one_component (he : M = 2 * m) (hm : 2 ≤ m) (hs : 1 ≤ s)
    (hx : 4 * s + 3 ≤ infNormZ4 x) (ht : 2 * (infNormZ4 x + 1) ≤ t)
    (hM : 16 * t ^ 4 ≤ M) (hb : (t : ℝ) ^ 40 ≤ β) (q p : CubeFace4D) (j : Fin 3) :
    let y := atSite (0 : S) x
    let v := chart (reach t) (0 : S)
    ((s : ℝ) ^ 4 * (t : ℝ) ^ 4) *
      |dot β (mark β (tile y q)) (pair β (frame v) j (tile 0 p) (tile 0 p)) -
        displacedCross β (reach t) t y q p j - 2 * entry x p q ^ 2| ≤ entryError := by
  intro y v
  let a := index p
  let b := displaced x q
  have ht₀ : 0 < t := by omega
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  have ha : infNormZ4 a.1 ≤ 1 := offset_bound p
  have hq : infNormZ4 b.1 ≤ infNormZ4 x + 1 :=
    (norm_add _ _).trans ((Nat.add_le_add_right (offset_bound q) _).trans (by omega))
  have hbt : b ∈ faces (t+1) := face_mem.mpr (by omega)
  obtain ⟨hw,hk,hr,hc⟩ := chart_sizes (by omega) hM hb
  have h₁ := marked_pair_difference he hm hp hw (show t + 1 < reach t by omega)
    0 j hbt (index_mem t p)
  have h₂ : |shift β v 0 j b a| ≤ twoError β (reach t) (outer t) :=
    uniform_shift he hm hp hw hk hr hc 0 j
      ((mem_boxZ4_iff _ _).mpr (by omega)) ((mem_boxZ4_iff _ _).mpr (by omega))
  have h₃ : globalProj (basis b) a = entry x p q := by
    rw [←basis_dot,global_flip,basis_dot]
    rfl
  have h₄ : tile y q = liftFace 0 b := tile_at 0 x q
  have h₅ : dot β (mark β (tile y q)) (pair β (frame v) j (tile 0 p) (tile 0 p)) =
      marked β v 0 j b a a := by
    rw [h₄,origin_face]
    rfl
  have h₆ : displacedCross β (reach t) t y q p j =
      probe β (liftFace 0 b) (combo t v 0 j (remnant t a) ^ 2) := by
    rw [displacedCross,h₄]
    rfl
  rw [h₅,h₆,←h₃]
  refine weight_bound hs (by omega) hb ?_ (far_entry (p := a) (q := b)
    (by omega) (by omega)) h₂ h₁
  rw [h₃]
  exact global_projection_entry_decay hs hx p q

def littlePrice := Real.sqrt (markPrice * ((6 / Real.exp 1) ^ 4 * 9))

theorem small_pair (he : M = 2 * m) (hm : 2 ≤ m) (hs : 1 ≤ s) (hst : s ≤ t)
    (hb : (t : ℝ) ^ 40 ≤ β) (p q : Plaquette4D N) :
    ((s : ℝ) ^ 4 * (t : ℝ) ^ 4) * |dot β (mark β q) (small β p)| ≤ littlePrice := by
  have ht := hs.trans hst
  have hu : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  have h₁ : (s : ℝ) ^ 4 * (t : ℝ) ^ 4 ≤ β := by
    have h : (s : ℝ) ^ 4 ≤ (t : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hst) _
    refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (t : ℝ) ^ 4)).trans ?_
    rw [←pow_add]
    exact (pow_le_pow_right₀ hu (by decide : 4 + 4 ≤ 40)).trans hb
  refine (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)).trans ?_
  have h := dot_bound (mark_cost he hm hp q) (small_cost he hm hp p)
  unfold fourthPrice at h
  rw [←mul_div_assoc] at h
  rw [show β * |dot β (mark β q) (small β p)| =
    |β * dot β (mark β q) (small β p)| by rw [abs_mul,abs_of_pos hp],
    ←Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [mul_pow,mul_comm]
  exact (le_div_iff₀ (by positivity)).mp h

def faceError := (3 * entryError + littlePrice) / 4

theorem one_face (he : M = 2 * m) (hm : 2 ≤ m) (hs : 1 ≤ s)
    (hx : 4 * s + 3 ≤ infNormZ4 x) (ht : 2 * (infNormZ4 x + 1) ≤ t)
    (hM : 16 * t ^ 4 ≤ M) (hb : (t : ℝ) ^ 40 ≤ β) (q p : CubeFace4D) :
    let y := atSite (0 : S) x
    ((s : ℝ) ^ 4 * (t : ℝ) ^ 4) *
      |covariance β (tile 0 p) (tile y q) -
        (∑ j, displacedCross β (reach t) t y q p j) / 4 - 3/2 * entry x p q ^ 2| ≤
      faceError := by
  intro y
  let W := (s : ℝ) ^ 4 * (t : ℝ) ^ 4
  have hw : 0 ≤ W := by unfold W; positivity
  let v := chart (reach t) (0 : S)
  let g (j : Fin 3) :=
    dot β (mark β (tile y q)) (pair β (frame v) j (tile 0 p) (tile 0 p)) -
      displacedCross β (reach t) t y q p j - 2 * entry x p q ^ 2
  let z := dot β (mark β (tile y q)) (small β (tile 0 p))
  have hz : W * |z| ≤ littlePrice := small_pair he hm hs (by omega) hb _ _
  have hg : W * |∑ j, g j| ≤ 3 * entryError := by
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hw).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (fun j _ ↦ one_component he hm hs hx ht hM hb q p j)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  have e : covariance β (tile 0 p) (tile y q) -
      (∑ j, displacedCross β (reach t) t y q p j) / 4 - 3/2 * entry x p q ^ 2 =
      ((∑ j, g j) + z) / 4 := by
    simp only [g,z,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    push_cast
    linarith only [covariance_split β v (tile 0 p) (tile y q)]
  rw [e,abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 4),←mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hw).trans ?_
  rw [mul_add]
  exact add_le_add hg hz

def pairPrice := faceError / 4 + insidePrice

theorem all_pairs (he : M = 2 * m) (hm : 2 ≤ m) (hs : 1 ≤ s)
    (hx : 4 * s + 3 ≤ infNormZ4 x) (ht : 2 * (infNormZ4 x + 1) ≤ t)
    (hM : 16 * t ^ 4 ≤ M) (hb : (t : ℝ) ^ 40 ≤ β) :
    let y := atSite (0 : S) x
    ((s : ℝ) ^ 4 * (t : ℝ) ^ 4) *
      |β ^ 2 * cubeCubeCov G₂ χ β 0 y - pairKernel x| ≤ pairPrice := by
  intro y
  let W := (s : ℝ) ^ 4 * (t : ℝ) ^ 4
  have hw : 0 ≤ W := by unfold W; positivity
  let f (q p : CubeFace4D) := covariance β (tile 0 p) (tile y q) -
    (∑ j, displacedCross β (reach t) t y q p j) / 4 - 3/2 * entry x p q ^ 2
  have h (q) : W * |∑ p, f q p| ≤ 24 * faceError := by
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hw).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (fun p _ ↦ one_face he hm hs hx ht hM hb q p)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,card_cubeFace4D,nsmul_eq_mul]
    norm_num
  have h₁ : W * |(48 ^ 2 : ℝ)⁻¹ * ∑ q, ∑ p, f q p| ≤ faceError / 4 := by
    rw [abs_mul,mul_left_comm]
    have hi : W * |∑ q, ∑ p, f q p| ≤ 24 * (24 * faceError) := by
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hw).trans ?_
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum (fun q _ ↦ h q)).trans_eq ?_
      rw [Finset.sum_const,Finset.card_univ,card_cubeFace4D,nsmul_eq_mul]
      norm_num
    refine (mul_le_mul_of_nonneg_left hi (abs_nonneg _)).trans_eq ?_
    norm_num
    ring
  have h₂ : W * |displacedSum β (reach t) t y| ≤ insidePrice := by
    have hd : torusInfDist M 0 y ≤ infNormZ4 x := atSite_dist _ _
    exact interior_residual he hm (by omega) hs (by omega) hM hb
  have e : β ^ 2 * cubeCubeCov G₂ χ β 0 y - pairKernel x =
      (48 ^ 2 : ℝ)⁻¹ * (∑ q, ∑ p, f q p) + displacedSum β (reach t) t y := by
    rw [cubeCubeCov_symm,covariance_sum,pairKernel,
      Finset.sum_comm (f := fun p q ↦ entry x p q ^ 2)]
    simp only [f,Finset.sum_sub_distrib,←Finset.sum_div,←Finset.mul_sum,displacedSum]
    ring
  rw [e]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hw).trans ?_
  rw [mul_add]
  exact add_le_add h₁ h₂

end
end Aperanton.DisplacedWilsonPairAtThePriceOfTwoPowers4D
