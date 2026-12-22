/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheCommonInteriorTermsOfTwoWilsonShellEnergies4D

/-!
# Smoothing the signed Wilson pair in both variables

The difference of the signed Wilson pair and twice the infinite
lattice projection has small Laplacian in each variable. Use both
equations before applying the fourth moment bound on lines. Each
of the two smeared Wilson observables contributes a factor of the
inverse square root of the averaging radius. The projection term
has a smaller bound from the square norm of the stencil.

The final bound on the mean residual square uses the norm of a
projection and the square sum of the coefficients of the residual.

-/

namespace Aperanton.DoubleSmoothingOfTheSignedWilsonPair4D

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
open Aperanton.TheCommonInteriorTermsOfTwoWilsonShellEnergies4D
  (shift count weighted_bound)
open Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D
  (stencilWeight stencilWeight_dot stencilWeight_sq difference_lap projectionPrice free_tail)
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls (val_plane)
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

variable {K d : ℕ} {p q : Face}

def slide (p : Face) (x : SiteZ4) : Face := (p.1 + x, p.2)

def twice (K : ℕ) (q p : Face) (g : Face → Face → ℝ) :=
  smear K fun y ↦ smear K fun x ↦ g (slide q y) (slide p x)

theorem global_flip (F G : Forms) :
    ⟪F,globalProj G⟫ = ⟪G,globalProj F⟫ := by
  rw [←global_eq (global_mem G),real_inner_comm,global_eq (global_mem F)]

theorem shift_flip (β : ℝ) (v z : S) (j : Fin 3) (q p : Face) :
    shift β v z j q p = shift β v z j p q := by
  unfold shift R
  rw [corr_swap β v j (liftFace z p) (liftFace z q),
    ← basis_dot,global_flip,basis_dot]

theorem smear_err (hK : 1 ≤ K) {f g : SiteZ4 → ℝ}
    (h : ∀ x ∈ boxZ4 (2 * K), |f x - g x| ≤ a) :
    |smear K f - smear K g| ≤ a := by
  simp only [smear,← Finset.sum_sub_distrib,←mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (s := boxZ4 (2*K)) (g := fun x ↦ wgt K x * a) (fun x hx ↦ ?_)).trans_eq ?_)
  · rw [abs_mul,abs_of_nonneg (weights_nonneg hK x)]
    exact mul_le_mul_of_nonneg_left (h x hx) (weights_nonneg hK x)
  · rw [←Finset.sum_mul,weights_sum hK,one_mul]

def smoothLoss (β : ℝ) (r K : ℕ) :=
  Real.sqrt (smoothingCost K (projectionPrice β (width r)))

theorem once_shift (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r)
    (z : S) (j : Fin 3) (hq : infNormZ4 q.1 < r) (hp : p.1 ∈ boxZ4 (2 * d)) :
    |shift β (chart r z) z j q p -
      smear K (fun x ↦ shift β (chart r z) z j q (slide p x))| ≤ smoothLoss β r K := by
  obtain ⟨x,l⟩ := p
  change x ∈ boxZ4 (2 * d) at hp
  let v := chart r z
  let f := difference β v z j q l.1.1 l.1.2
  have h (y) (hy : y ∈ boxZ4 (2 * K)) :
      lapZ4 f (x + y) ^ 2 ≤ projectionPrice β (width r) := by
    have nx := (mem_boxZ4_iff _ _).mp hp
    have ny := (mem_boxZ4_iff _ _).mp hy
    have ns := norm_add x y
    exact difference_lap he hm hb hM z j hq _ _ (by omega)
  have hs := scalar_smear hK f x h
  have hv (t) : f t = shift β v z j q (t, l) := by
    unfold f difference
    rw [signed_pair,val_plane]
    rfl
  simp_rw [hv] at hs
  exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hs)

theorem twice_shift (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r)
    (z : S) (j : Fin 3) (hq : q.1 ∈ boxZ4 (2 * d)) (hp : p.1 ∈ boxZ4 (2 * d)) :
    |shift β (chart r z) z j q p -
      twice K q p (shift β (chart r z) z j)| ≤ 2 * smoothLoss β r K := by
  let v := chart r z
  let g := shift β v z j
  have hp' : infNormZ4 p.1 < r := by
    have np := (mem_boxZ4_iff _ _).mp hp
    omega
  have h₁ : |g q p - smear K (fun y ↦ g (slide q y) p)| ≤ smoothLoss β r K := by
    simp only [g,shift_flip β v z j _ p]
    exact once_shift he hm hb hM hK hr z j hp' hq
  rw [two_mul]
  refine (abs_sub_le _ _ _).trans (add_le_add h₁ (smear_err hK ?_))
  intro y hy
  have h : infNormZ4 (slide q y).1 < r := by
    change infNormZ4 (q.1 + y) < r
    have nx := (mem_boxZ4_iff _ _).mp hq
    have ny := (mem_boxZ4_iff _ _).mp hy
    have ns := norm_add q.1 y
    omega
  exact once_shift he hm hb hM hK hr z j h hp

theorem twice_free (hK : 1 ≤ K) (q p : Face) :
    |twice K q p (fun u w ↦ globalProj (basis u) w)| ≤ 64 / (K : ℝ) ^ 4 := by
  let X := stencilWeight K p.2 p.1
  let Y := stencilWeight K q.2 q.1
  have e : twice K q p (fun u w ↦ globalProj (basis u) w) = ⟪Y,globalProj X⟫ := by
    unfold twice
    rw [show ⟪Y,globalProj X⟫ = smear K (fun y ↦ globalProj X (slide q y))
      from stencilWeight_dot K q.2 q.1 _]
    congr 1
    funext y
    change smear K (fun x ↦ globalProj (basis (slide q y)) (p.1 + x, p.2)) = _
    rw [←stencilWeight_dot,global_flip,basis_dot]
  rw [e]
  refine (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (global_norm X) (norm_nonneg Y)).trans ?_)
  have hx : ‖X‖ ^ 2 = normSq K := stencilWeight_sq K _ _
  have hy : ‖Y‖ ^ 2 = normSq K := stencilWeight_sq K _ _
  exact le_trans (b := normSq K) (by nlinarith only [hx,hy,sq_nonneg (‖X‖ - ‖Y‖)])
    (normSq_bounds hK).2

def pairMean (M : ℕ) [NeZero M] (β : ℝ) : C(Link4D (cube4 M) → G₂, ℝ) →ₗ[ℝ] ℝ where
  toFun X := mean β (fun U ↦ β * X U)
  map_add' X Y := by
    have hi (Z : C(Link4D (cube4 M) → G₂, ℝ)) : Integrable (fun U ↦ β * Z U) (law M β) :=
      integrable β (continuous_const.mul Z.continuous)
    simp only [mean,ContinuousMap.add_apply,mul_add,integral_add (hi X) (hi Y)]
  map_smul' a X := by
    simp only [mean,ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply,
      mul_left_comm β a,integral_const_mul]

theorem pairMean_expand {ι : Type*} (M : ℕ) [NeZero M] (β : ℝ)
    (s : Finset ι) (c : ι → ℝ) (X : ι → C(Link4D (cube4 M) → G₂, ℝ)) :
    pairMean M β ((∑ i ∈ s, c i • X i) ^ 2) =
      ∑ i ∈ s, c i * ∑ h ∈ s, c h * pairMean M β (X i * X h) := by
  simp only [sq,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]
  simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul]

theorem mean_bound (hb : 0 < β) (hK : 1 ≤ K) {X Y : C(Link4D (cube4 M) → G₂, ℝ)}
    (hx : TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D.fourth β X ≤
      lineConstant / (K : ℝ) ^ 2)
    (hy : TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D.fourth β Y ≤
      lineConstant / (K : ℝ) ^ 2) :
    |pairMean M β (X * Y)| ≤ Real.sqrt lineConstant / (K : ℝ) := by
  have h (Z : C(Ω, ℝ)) (hz : TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D.fourth β Z ≤
      lineConstant / (K : ℝ) ^ 2) :
      pairMean M β (Z ^ 2) ≤ Real.sqrt lineConstant / (K : ℝ) := by
    have hg : SqCost β (lineConstant / (K : ℝ) ^ 2) (fun U ↦ β * Z U ^ 2) := by
      refine ⟨continuous_const.mul (Z.continuous.pow 2),?_⟩
      simp only [mul_pow,← pow_mul,integral_const_mul]
      exact hz
    have hh := cost_mean hg
    rw [←Real.sq_sqrt lineConstant_pos.le,←div_pow] at hh
    exact le_of_sq_le_sq hh (by positivity)
  have hn (Z : C(Link4D (cube4 M) → G₂, ℝ)) : 0 ≤ pairMean M β (Z ^ 2) :=
    integral_nonneg fun U ↦ mul_nonneg hb.le (sq_nonneg (Z U))
  have ha := hn (X + Y)
  have hs := hn (X - Y)
  rw [add_sq,show 2 * X * Y = X * Y + X * Y by ring,map_add,map_add,map_add] at ha
  rw [sub_sq,show 2 * X * Y = X * Y + X * Y by ring,map_add,map_sub,map_add] at hs
  exact abs_le.mpr ⟨by linarith only [ha,h X hx,h Y hy],by linarith only [hs,h X hx,h Y hy]⟩

omit [NeZero M] in
theorem read_slide (v z : S) (j : Fin 3) (p : Face) (x : SiteZ4) :
    readFace z v j (planeTile p.2) (p.1 + x) = mode v z j (slide p x) := by
  apply ContinuousMap.ext
  intro U
  change field (frame v) j (moved z (planeTile p.2) (p.1 + x)) U = _
  rw [tile_moved]
  rfl

theorem twice_law (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r)
    (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β)
    (z : S) (j : Fin 3) (hq : q.1 ∈ boxZ4 (2 * d)) (hp : p.1 ∈ boxZ4 (2 * d)) :
    |twice K q p (R β (chart r z) z j)| ≤ Real.sqrt lineConstant / (K : ℝ) := by
  let v := chart r z
  let X (p : Face) := displaced r K z j (planeTile p.2) p.1
  have e : pairMean M β (X q * X p) = twice K q p (R β v z j) := by
    simp only [X,displaced,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]
    simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul,
      twice,smear,read_slide]
    rfl
  rw [←e]
  exact mean_bound hb hK (displaced_fourth he hm hb hM hK hr.le ht z j _ hq)
    (displaced_fourth he hm hb hM hK hr.le ht z j _ hp)

def twoError (β : ℝ) (r K : ℕ) :=
  2 * smoothLoss β r K + (Real.sqrt lineConstant / (K : ℝ) + 2 * (64 / (K : ℝ) ^ 4))

theorem uniform_shift (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r)
    (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β)
    (z : S) (j : Fin 3) (hq : q.1 ∈ boxZ4 (2 * d)) (hp : p.1 ∈ boxZ4 (2 * d)) :
    |shift β (chart r z) z j q p| ≤ twoError β r K := by
  let v := chart r z
  let D := twice K q p (shift β v z j)
  have e : D = twice K q p (R β v z j) -
      2 * twice K q p (fun u w ↦ globalProj (basis u) w) := by
    simp only [D,twice,shift,smear,mul_sub,Finset.sum_sub_distrib,mul_left_comm _ (2 : ℝ),
      Finset.mul_sum]
  have h : |shift β v z j q p| ≤ |shift β v z j q p - D| + |D| := by
    simpa only [sub_zero] using abs_sub_le (shift β v z j q p) D 0
  refine h.trans
    (add_le_add (twice_shift he hm hb hM hK hr z j hq hp) ?_)
  rw [e]
  refine (abs_sub _ _).trans (add_le_add (twice_law he hm hb hM hK hr ht z j hq hp) ?_)
  rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (twice_free hK q p) (by norm_num)

variable {t : ℕ} {F : Forms}

theorem pairMean_identity (β : ℝ) (v z : S) (j : Fin 3) (hf : InBox (t + 1) F) :
    pairMean M β (combo t v z j F ^ 2) - 2 * ⟪F,globalProj F⟫ =
      ∑ q ∈ faces (t+1), F q * ∑ p ∈ faces (t+1), F p * shift β v z j q p := by
  have eg (q) :
      (∑ p ∈ faces (t+1), F p * globalProj (basis q) p) = globalProj F q := by
    rw [←dot_sum hf,global_flip,basis_dot]
  have ep : pairMean M β (combo t v z j F ^ 2) =
      ∑ q ∈ faces (t+1), F q * ∑ p ∈ faces (t+1), F p * R β v z j q p :=
    pairMean_expand M β (faces (t+1)) (fun p ↦ F p) (mode v z j)
  rw [ep,dot_sum hf]
  simp only [shift,mul_sub,mul_left_comm _ (2 : ℝ),Finset.sum_sub_distrib,←Finset.mul_sum,eg]

def squarePrice (β : ℝ) (r K t : ℕ) :=
  2 + ((faces (t+1)).card : ℝ) * twoError β r K

theorem combo_bound (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r)
    (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β) (hs : t + 1 ≤ 2 * d)
    (z : S) (j : Fin 3) (hf : InBox (t + 1) F) (hn : ‖F‖ ≤ 1) :
    pairMean M β (combo t (chart r z) z j F ^ 2) ≤ squarePrice β r K t := by
  let v := chart r z
  have loc (q : Face) (hq : q ∈ faces (t+1)) : q.1 ∈ boxZ4 (2 * d) :=
    (mem_boxZ4_iff _ _).mpr ((face_mem.mp hq).trans hs)
  have h₀ : 0 ≤ twoError β r K := by unfold twoError smoothLoss; positivity
  have h₁ (q) (hq : q ∈ faces (t+1)) :
      |∑ p ∈ faces (t+1), F p * shift β v z j q p| ≤ count t * twoError β r K := by
    have h := weighted_bound hn (s := t+1) (g := shift β v z j q)
      (fun p hp ↦ uniform_shift he hm hb hM hK hr ht z j (loc q hq) (loc p hp))
    rw [abs_of_nonneg h₀] at h
    exact h
  have h₂ := weighted_bound hn h₁
  rw [←pairMean_identity β v z j hf,
    abs_of_nonneg (mul_nonneg (show 0 ≤ count t by unfold count; positivity) h₀)] at h₂
  unfold count at h₂
  rw [←mul_assoc,Real.mul_self_sqrt (by positivity)] at h₂
  have h₃ : ⟪F,globalProj F⟫ ≤ 1 :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hn ((global_norm _).trans hn) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)))
  unfold squarePrice
  linarith only [(abs_le.mp h₂).2,h₃]

end
end Aperanton.DoubleSmoothingOfTheSignedWilsonPair4D
