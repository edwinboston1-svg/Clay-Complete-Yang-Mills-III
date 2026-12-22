/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheLatticeHarmonicKernelInTheWilsonShellEnergy4D

/-!
# The common terms in the Wilson covariance with a residual square

Write the signed pair as twice the global projection plus its
difference from that projection. Remove an interior curl from the
difference using the divergence equation. What remains is a single
entry at the original two faces, independent of the radius.

For the covariance with a marked face, first subtract the product
of pairings. This cancels the divergence source in both variables.
Removing the two interior curls brings the entire remainder back
to the three original faces, independently of the radius. The errors
are estimated directly by the two divergence bounds.
-/

namespace Aperanton.TheCommonInteriorTermsOfTwoWilsonShellEnergies4D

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

variable {t : ℕ} {p q u : Face}

local notation "col" => HarmonicProjectionOfFourDimensionalLatticeCurls.column

def expense (t : ℕ) (a : ℝ) :=
  ((edges t).card : ℝ) * (amplitude (t+1) * Real.sqrt a)

theorem remove {D : Fin 4 → Fin 4 → SiteZ4 → ℝ} {g : Face → ℝ}
    (hp : p ∈ faces (t + 1))
    (hd : ∀ i k x, D k i x = -D i k x) (hg : ∀ x l, g (x, l) = D l.1.1 l.1.2 x)
    (h : ∀ i y, infNormZ4 y ≤ t → coDerivZ4 D i y ^ 2 ≤ a) :
    |(∑ u ∈ faces (t+1), remnant t p u * g u) - g p| ≤ expense t a := by
  let Y := sample (t+1) (fun e ↦ D e.2.1.1 e.2.1.2 e.1)
  have hs (u : Face) (hu : u ∈ faces (t+1)) : Y u = g u := by
    obtain ⟨x,l⟩ := u
    rw [hg]
    exact (sample_at ..).trans (ite_eq_left hu)
  have hc (i) (y) (hy : infNormZ4 y ≤ t) :
      ⟪col y i,Y⟫ = coDerivZ4 D i y := by
    rw [column_dot]
    unfold coDerivZ4 bwdDiffZ4
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    unfold Y
    rw [sample_val _ hd _ _ (Nat.le_succ_of_le hy),
      sample_val _ hd _ _ ((infNormZ4_shift_le y k).2.trans (Nat.succ_le_succ hy))]
  have he : (∑ u ∈ faces (t+1), remnant t p u * g u) - g p =
      -⟪boxProj t (basis p),Y⟫ := by
    have hx := dot_sum (remnant_in t hp) Y
    rw [Finset.sum_congr rfl (show ∀ u ∈ faces (t+1), remnant t p u * Y u =
      remnant t p u * g u from fun u hu ↦ by rw [hs _ hu])] at hx
    rw [←hx,remnant,inner_sub_left,basis_dot,hs _ hp]
    ring
  obtain ⟨A,hA,hrep⟩ := bounded_combination (box_mem t (basis p))
  have hloc (e : SiteZ4 × Fin 4) (he' : e ∈ edges t) :
      |A e.1 e.2 * ⟪col e.1 e.2,Y⟫| ≤ amplitude (t+1) * Real.sqrt a := by
    have hy := edge_mem.mp he'
    rw [abs_mul,hc _ _ hy]
    have hn := box_norm t (basis p)
    rw [basis_norm] at hn
    refine mul_le_mul ((hA _ _).trans ?_) ?_ (abs_nonneg _) (by unfold amplitude; positivity)
    · exact (mul_le_mul_of_nonneg_left hn (by unfold amplitude; positivity)).trans_eq (mul_one _)
    · exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt (h _ _ hy))
  rw [he,abs_neg,hrep,sum_inner]
  simp only [real_inner_smul_left]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum hloc).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul]; rfl))

def shift (β : ℝ) (v z : S) (j : Fin 3) (q p : Face) :=
  R β v z j q p - 2 * globalProj (basis q) p

def rem (β : ℝ) (v z : S) (j : Fin 3) (q p u : Face) :=
  marked β v z j q p u - contraction β v z j q p u

theorem rem_swap (β : ℝ) (v z : S) (j : Fin 3) (q p u : Face) :
    rem β v z j q p u = rem β v z j q u p := by
  unfold rem marked contraction
  rw [mul_comm (mode v z j p),mul_comm (R β v z j q p)]

theorem signed_reduced (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hr : t + 1 < r) (z : S) (j : Fin 3)
    (hq : q ∈ faces (t + 1)) (hp : p ∈ faces (t + 1)) :
    |linearResponse β t (chart r z) z j q (remnant t p) -
        2 * kernel t p q - shift β (chart r z) z j q p| ≤
      expense t (divCost β (width r)) := by
  let v := chart r z
  have hval (x : SiteZ4) (l : Plane) :
      shift β v z j q (x, l) = difference β v z j q l.1.1 l.1.2 x := by
    unfold difference shift
    rw [signed_pair,val_forward _ l.2]
    rfl
  have hdiv (i y) (hy : infNormZ4 y ≤ t) :=
    difference_div he hm hb hM z j ((face_mem.mp hq).trans_lt hr) i
      (hy.trans (Nat.le_of_succ_le hr.le))
  have hh := remove hp (difference_skew β v z j q) hval hdiv
  unfold shift at hh
  simp only [mul_sub,Finset.sum_sub_distrib,mul_left_comm (remnant t p _) (2 : ℝ),
    ← Finset.mul_sum,TheLatticeHarmonicKernelInTheWilsonShellEnergy4D.kernel_sum hp] at hh
  exact hh

theorem rem_value (β : ℝ) (v z : S) (j : Fin 3) (q p : Face) (x : SiteZ4) (l : Plane) :
    rem β v z j q p (x, l) =
      values (testForm β v j (liftFace z p) (liftFace z q)) v z j l.1.1 l.1.2 x := by
  have h := readFace_eq z v j (planeTile l) x
  rw [TheSignedWilsonPairAndTheLatticeProjection4D.tile_origin] at h
  unfold values
  change _ = testForm β v j (liftFace z p) (liftFace z q)
    (element v j (planeTile l).1.2.1.1 (planeTile l).1.2.1.2 (atSite z x))
  have h' : readFace z v j (planeTile l) x = mode v z j (x, l) := by
    apply ContinuousMap.ext
    intro U
    change field (frame v) j (moved z (planeTile l) x) U = _
    rw [tile_moved]
    rfl
  rw [←h,h']
  change marked β v z j q p (x, l) - contraction β v z j q p (x, l) =
    marked β v z j q p (x, l) -
      corr β (frame v) j (liftFace z p) (liftFace z q) / 2 * R β v z j q (x, l)
  rw [corr_swap β v j (liftFace z q) (liftFace z p),div_mul_eq_mul_div]
  rfl

theorem one_remainder (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hr : t + 1 ≤ r) (z : S) (j : Fin 3)
    (hq : q ∈ faces (t + 1)) (hp : p ∈ faces (t + 1)) (hu : u ∈ faces (t + 1)) :
    |(∑ f ∈ faces (t+1), remnant t p f * rem β (chart r z) z j q u f) -
      rem β (chart r z) z j q u p| ≤ expense t (divPrice β (width r)) := by
  let v := chart r z
  have hlocal {p : Face} (h : p ∈ faces (t + 1)) :
      inBox4D (width r) ((liftFace z p).1 + v) :=
    fun i ↦ (chart_bounds hM z ((face_mem.mp h).trans hr) i).2.1
  let J := testForm β v j (liftFace z u) (liftFace z q)
  refine remove hp (values_skew J v z j) (rem_value β v z j q u) ?_
  intro i y hy
  have hi : inside v (width r) (atSite z y,i) := by
    intro k
    have h := chart_bounds hM z (hy.trans (by omega)) k
    exact ⟨h.1,h.2.1⟩
  rw [values_div (by omega : 2 ≤ M)]
  exact remainder_row he hm hb hi j (hlocal hu) (hlocal hq)

theorem weighted_bound {F : Forms} (hf : ‖F‖ ≤ 1) {g : Face → ℝ}
    {s : ℕ} (h : ∀ p ∈ faces s, |g p| ≤ b) :
    |∑ p ∈ faces s, F p * g p| ≤ Real.sqrt ((faces s).card : ℝ) * |b| := by
  have hl : ∑ p ∈ faces s, F p ^ 2 ≤ 1 :=
    (sq_sum_le s F).trans ((pow_le_pow_left₀ (norm_nonneg F) hf 2).trans_eq (one_pow _))
  have hr : ∑ p ∈ faces s, g p ^ 2 ≤ ((faces s).card : ℝ) * b ^ 2 := by
    refine (Finset.sum_le_sum (s := faces s) (fun p hp ↦ ?_ :
      ∀ p ∈ faces s, g p ^ 2 ≤ b ^ 2)).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])
    rw [←sq_abs (g p)]
    exact pow_le_pow_left₀ (abs_nonneg _) (h p hp) 2
  rw [←Real.sqrt_sq_eq_abs,←Real.sqrt_sq_eq_abs b,←Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt ((Finset.sum_mul_sq_le_sq_mul_sq _ (fun p ↦ F p) g).trans
    ((mul_le_mul hl hr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one).trans_eq
      (one_mul _)))

def count (t : ℕ) := Real.sqrt ((faces (t+1)).card : ℝ)

theorem rem_reduced (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hr : t + 1 ≤ r) (z : S) (j : Fin 3)
    (hq : q ∈ faces (t + 1)) (hp : p ∈ faces (t + 1)) :
    |remainderSum β t (chart r z) z j q (remnant t p) -
      rem β (chart r z) z j q p p| ≤
        (count t + 1) * expense t (divPrice β (width r)) := by
  let v := chart r z
  let f := remnant t p
  let g (u w) := rem β v z j q u w
  let B := expense t (divPrice β (width r))
  have hh (u) (hu : u ∈ faces (t + 1)) :
      |(∑ w ∈ faces (t+1), f w * g u w) - g p u| ≤ B := by
    unfold g
    rw [rem_swap β v z j q p u]
    exact one_remainder he hm hb hM hr z j hq hp hu
  have h := weighted_bound (remnant_norm t p) hh
  simp only [f,mul_sub,Finset.sum_sub_distrib] at h
  have h0 : 0 ≤ B := (abs_nonneg _).trans (hh p hp)
  rw [abs_of_nonneg h0] at h
  rw [add_mul,one_mul]
  exact (abs_sub_le _ (∑ u ∈ faces (t+1), f u * g p u) _).trans
    (add_le_add h (one_remainder he hm hb hM hr z j hq hp hp))

def common (β : ℝ) (v z : S) (j : Fin 3) (q p : Face) :=
  rem β v z j q p p + shift β v z j q p ^ 2 / 2

def curlCost (β : ℝ) (r t : ℕ) :=
  (count t + 1) * expense t (divPrice β (width r)) +
    expense t (divCost β (width r)) *
      (count t * Real.sqrt productPrice + 2 +
        (Real.sqrt productPrice + 2)) / 2

theorem shift_bound (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (v z : S) (j : Fin 3) (q p : Face) :
    |shift β v z j q p| ≤ Real.sqrt productPrice + 2 := by
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt
      (corr_sq he hm hb (frame_cont v) j (liftFace z q) (liftFace z p)))
  · rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left ((basis_bound _ _).trans
      ((global_norm _).trans_eq (basis_norm q))) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (mul_one _)

theorem common_cross (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hr : t + 1 < r) (z : S) (j : Fin 3) (p q : CubeFace4D) :
    |cross β t (chart r z) z p q j - 2 * kernel t (index p) (index q) ^ 2 -
      common β (chart r z) z j (index q) (index p)| ≤
        curlCost β r t + 2 * |kernel t (index p) (index q)| *
          |shift β (chart r z) z j (index q) (index p)| := by
  let v := chart r z
  let y := linearResponse β t v z j (index q) (remnant t (index p))
  let x := kernel t (index p) (index q)
  let w := shift β v z j (index q) (index p)
  let u := rem β v z j (index q) (index p) (index p)
  have hm' : liftFace z (index q) = tile z q := by
    rw [← moved_zero]
    simp only [liftFace,index,moved,add_zero]
  have h₁ : |cross β t v z p q j - y ^ 2 / 2 - u| ≤
      (count t + 1) * expense t (divPrice β (width r)) := by
    have h := rem_reduced he hm hb hM hr.le z j (index_mem t q) (index_mem t p)
    rw [←expand_remainder,hm'] at h
    exact h
  have h₂ : |y - 2 * x - w| ≤ expense t (divCost β (width r)) :=
    signed_reduced he hm hb hM hr z j (index_mem t q) (index_mem t p)
  have hy : |y| ≤ count t * Real.sqrt productPrice := by
    rw [←abs_of_nonneg (Real.sqrt_nonneg productPrice)]
    exact weighted_bound (remnant_norm t (index p)) (g := R β v z j (index q))
      (s := t + 1) fun p _ ↦ (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt
        (corr_sq he hm hb (frame_cont v) j (liftFace z (index q)) (liftFace z p)))
  have hx : |2 * x| ≤ 2 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left (kernel_bound t _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
      (mul_one _)
  have hw : |w| ≤ Real.sqrt productPrice + 2 := shift_bound he hm hb v z j _ _
  have h₃ := (abs_add_le (y + 2*x) w).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add hy hx)) hw)
  change |cross β t v z p q j - 2 * x ^ 2 - (u + w ^ 2 / 2)| ≤
    curlCost β r t + 2 * |x| * |w|
  rw [show cross β t v z p q j - 2 * x ^ 2 - (u + w ^ 2 / 2) =
    (cross β t v z p q j - y ^ 2 / 2 - u) + (y - 2 * x - w) * (y + 2*x + w) / 2 +
      2 * x * w by ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ ?_)) ?_)
  · rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2),abs_mul]
    exact div_le_div_of_nonneg_right
      (mul_le_mul h₂ h₃ (abs_nonneg _) ((abs_nonneg _).trans h₂)) (by norm_num)
  · rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]

def offsetTerm (M : ℕ) [NeZero M] (β : ℝ) (r : ℕ) :=
  (48 * 192 : ℝ)⁻¹ * ∑ q : CubeFace4D, ∑ p : CubeFace4D, ∑ j : Fin 3,
    common β (chart r 0) (0 : Site4D (cube4 M)) j (index q) (index p)

theorem common_sumCross (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hr : t + 1 < r)
    (hs : ∀ (q p : CubeFace4D) (j : Fin 3),
      |kernel t (index p) (index q)| *
        |shift β (chart r 0) (0 : S) j (index q) (index p)| ≤ a) :
    |sumCross M β r t - kernelEnergy t - offsetTerm M β r| ≤
      (3 / 16) * (curlCost β r t + 2 * a) := by
  let X (q p : CubeFace4D) (j : Fin 3) := cross β t (chart r 0) (0 : S) p q j -
    2 * kernel t (index p) (index q) ^ 2 -
    common β (chart r 0) (0 : S) j (index q) (index p)
  let B := curlCost β r t + 2 * a
  have hx (q p j) : |X q p j| ≤ B := by
    refine (common_cross he hm hb hM hr 0 j p q).trans (by
      rw [mul_assoc (2 : ℝ)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hs q p j) (by norm_num)))
  have h (q p) : |∑ j, X q p j| ≤ 3 * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (s := Finset.univ) (fun j _ ↦ hx q p j)).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  have g (q) : |∑ p, ∑ j, X q p j| ≤ 24 * (3 * B) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (s := Finset.univ) (fun p _ ↦ h q p)).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,card_cubeFace4D,nsmul_eq_mul]
    norm_num
  have e : sumCross M β r t - kernelEnergy t - offsetTerm M β r =
      (48 * 192 : ℝ)⁻¹ * ∑ q, ∑ p, ∑ j, X q p j := by
    simp only [X,sumCross,kernelEnergy,offsetTerm,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
    push_cast
    ring
  rw [e,abs_mul]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s := Finset.univ) (fun q _ ↦ g q))) (abs_nonneg _)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,card_cubeFace4D,nsmul_eq_mul]
  unfold B
  norm_num
  ring

theorem two_radii (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) {d : ℕ} (ht : t + 1 < r) (hd : d + 1 < r)
    (hs : ∀ (q p : CubeFace4D) (j : Fin 3),
      |kernel t (index p) (index q)| *
        |shift β (chart r 0) (0 : S) j (index q) (index p)| ≤ a)
    (hs' : ∀ (q p : CubeFace4D) (j : Fin 3),
      |kernel d (index p) (index q)| *
        |shift β (chart r 0) (0 : S) j (index q) (index p)| ≤ b) :
    |(sumCross M β r t - sumCross M β r d) - (kernelEnergy t - kernelEnergy d)| ≤
      (3 / 16) * (curlCost β r t + 2 * a) + (3 / 16) * (curlCost β r d + 2 * b) := by
  rw [show sumCross M β r t - sumCross M β r d - (kernelEnergy t - kernelEnergy d) =
      (sumCross M β r t - kernelEnergy t - offsetTerm M β r) -
        (sumCross M β r d - kernelEnergy d - offsetTerm M β r) by ring]
  exact (abs_sub _ _).trans (add_le_add (common_sumCross he hm hb hM ht hs)
    (common_sumCross he hm hb hM hd hs'))

end
end Aperanton.TheCommonInteriorTermsOfTwoWilsonShellEnergies4D
