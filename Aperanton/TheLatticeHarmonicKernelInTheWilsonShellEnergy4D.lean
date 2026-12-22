/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ExteriorPowerAndTheSecondMomentOfTheConditionalWilsonCube4D

/-!
# The lattice harmonic kernel in the conditional Wilson shell energy

Pair the centered insertion with the unconditioned square of a signed
residual. Sum the cancelled contact test in each variable, and estimate
the remaining signed pair by the global projection. On the residual,
this projection is precisely the harmonic projection. The resulting
kernel is independent of the torus side and coupling.
-/

namespace Aperanton.TheLatticeHarmonicKernelInTheWilsonShellEnergy4D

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

variable {t K d : ℕ} {p q : Face} {F : Forms}

def probe (β : ℝ) (q : P) : C(Ω, ℝ) →ₗ[ℝ] ℝ where
  toFun X := dot β (mark β q) (fun U ↦ β * X U)
  map_add' X Y := by
    have hf (Z : C(Ω, ℝ)) : Continuous (fun U ↦ β * Z U) :=
      continuous_const.mul Z.continuous
    have hi (Z : C(Ω, ℝ)) : Integrable (fun U ↦ mark β q U * (β * Z U)) (law M β) :=
      integrable β ((mark_cont β q).mul (hf Z))
    simp only [dot,ContinuousMap.add_apply,mul_add,integral_add (hi X) (hi Y)]
  map_smul' a X := by
    simp only [dot,ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply,mul_left_comm β a,
      mul_left_comm (mark β q _) a,integral_const_mul]

def R (β : ℝ) (v z : S) (j : Fin 3) (q p : Face) :=
  corr β (frame v) j (liftFace z q) (liftFace z p)

def marked (β : ℝ) (v z : S) (j : Fin 3) (q p u : Face) :=
  probe β (liftFace z q) (mode v z j p * mode v z j u)

def contraction (β : ℝ) (v z : S) (j : Fin 3) (q p u : Face) :=
  R β v z j q p * R β v z j q u / 2

theorem simple_contact (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r) (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β)
    (z : S) (j : Fin 3) (hq : q ∈ faces (2 * d)) (hp : p ∈ faces (2 * d))
    {u : Face} (hu : u ∈ faces (2 * d)) :
    |marked β (chart r z) z j q p u - contraction β (chart r z) z j q p u| ≤
      Real.sqrt (contactPrice β r K) := by
  let v := chart r z
  have hlocal {p : Face} (h : p ∈ faces (2 * d)) :
      inBox4D (width r) ((liftFace z p).1 + v) :=
    fun i ↦ (chart_bounds hM z ((face_mem.mp h).trans (by omega)) i).2.1
  obtain ⟨x,l⟩ := u
  have hx : x ∈ boxZ4 (2 * d) := (Finset.mem_product.mp hu).1
  have h := contact he hm hb hM hK hr ht z j (planeTile l) hx (hlocal hp) (hlocal hq)
  have h' : readFace z v j (planeTile l) x = mode v z j (x,l) := by
    apply ContinuousMap.ext
    intro U
    change field (frame v) j (moved z (planeTile l) x) U = _
    rw [tile_moved]
    rfl
  rw [h'] at h
  have hh : (marked β v z j q p (x,l) -
      corr β (frame v) j (liftFace z p) (liftFace z q) / 2 * R β v z j q (x,l)) ^ 2 ≤
      contactPrice β r K := h
  rw [corr_swap β v j (liftFace z q) (liftFace z p),div_mul_eq_mul_div] at hh
  exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hh)

def linearResponse (β : ℝ) (t : ℕ) (v z : S) (j : Fin 3) (q : Face) (F : Forms) :=
  ∑ p ∈ faces (t + 1), F p * R β v z j q p

def remainderSum (β : ℝ) (t : ℕ) (v z : S) (j : Fin 3) (q : Face) (F : Forms) :=
  ∑ p ∈ faces (t + 1), F p * ∑ u ∈ faces (t + 1), F u *
    (marked β v z j q p u - contraction β v z j q p u)

theorem expand_remainder (β : ℝ) (t : ℕ) (v z : S) (j : Fin 3) (q : Face) (F : Forms) :
    probe β (liftFace z q) (combo t v z j F ^ 2) - linearResponse β t v z j q F ^ 2 / 2 =
      remainderSum β t v z j q F := by
  let D := faces (t + 1)
  let J := probe β (liftFace z q)
  let Y := combo t v z j F
  let C := linearResponse β t v z j q F
  have h₁ : J (Y ^ 2) = ∑ p ∈ D, F p * ∑ u ∈ D, F u * marked β v z j q p u := by
    simp only [Y,sq,combo,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]
    simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul,D,J,marked]
  have h₂ (p) : ∑ u ∈ D, F u * contraction β v z j q p u =
      R β v z j q p * C / 2 := by
    unfold C linearResponse D
    rw [Finset.mul_sum,Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    unfold contraction
    ring
  have h₃ : ∑ p ∈ D, F p * (R β v z j q p * C / 2) = C ^ 2 / 2 := by
    have e : C = ∑ p ∈ D, F p * R β v z j q p := rfl
    rw [sq]
    conv_rhs => lhs; lhs; rw [e]
    rw [Finset.sum_mul,Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change J (Y ^ 2) - C ^ 2 / 2 = _
  rw [h₁,← h₃]
  simp only [remainderSum,mul_sub,Finset.sum_sub_distrib,h₂,D]

theorem sum_bound {s : ℕ} (hf : ‖F‖ ≤ 1) {g : Face → ℝ} {b : ℝ}
    (h : ∀ p ∈ faces s, |g p| ≤ b) :
    |∑ p ∈ faces s, F p * g p| ≤ ((faces s).card : ℝ) * b := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hh (p) (hp : p ∈ faces s) : |F p * g p| ≤ b := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right ((basis_bound _ _).trans hf)
      (abs_nonneg _)).trans (by rw [one_mul]; exact h _ hp)
  exact (Finset.sum_le_sum hh).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])

theorem sum_contact (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r) (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β)
    (z : S) (j : Fin 3) (hq : q ∈ faces (2 * d)) (hs : t + 1 ≤ 2 * d) (hf : ‖F‖ ≤ 1) :
    |probe β (liftFace z q) (combo t (chart r z) z j F ^ 2) -
      linearResponse β t (chart r z) z j q F ^ 2 / 2| ≤
      ((faces (t + 1)).card : ℝ) ^ 2 * Real.sqrt (contactPrice β r K) := by
  rw [expand_remainder,sq,mul_assoc]
  have hm' (p) (hp : p ∈ faces (t + 1)) : p ∈ faces (2 * d) :=
    face_mem.mpr ((face_mem.mp hp).trans hs)
  exact sum_bound hf fun p hp ↦ sum_bound hf fun u hu ↦
    simple_contact he hm hb hM hK hr ht z j hq (hm' p hp) (hm' u hu)

def kernel (t : ℕ) (p q : Face) := harmonic t (basis p) q

theorem kernel_sum (hp : p ∈ faces (t + 1)) (q : Face) :
    ∑ u ∈ faces (t + 1), remnant t p u * globalProj (basis q) u = kernel t p q := by
  rw [← dot_sum (remnant_in t hp)]
  have h : ⟪remnant t p, globalProj (basis q)⟫ =
      ⟪globalProj (remnant t p),basis q⟫ :=
    by
      rw [← global_eq (global_mem _),real_inner_comm (globalProj (basis q)),
        global_eq (global_mem _),real_inner_comm]
  rw [h,remnant_global,HarmonicProjectionOfFourDimensionalLatticeCurls.dot_basis]
  rfl

theorem kernel_bound (t : ℕ) (p q : Face) : |kernel t p q| ≤ 1 := by
  unfold kernel
  rw [← remnant_global]
  exact (basis_bound _ _).trans ((global_norm _).trans (remnant_norm t p))

theorem sum_kernel (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r) (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β)
    (z : S) (j : Fin 3) (hq : q ∈ faces (2 * d)) (hs : t + 1 ≤ 2 * d)
    (hp : p ∈ faces (t + 1)) :
    |linearResponse β t (chart r z) z j q (remnant t p) - 2 * kernel t p q| ≤
      ((faces (t + 1)).card : ℝ) * Real.sqrt (freeError β r K) := by
  let v := chart r z
  let f (u : Face) := R β v z j q u - 2 * globalProj (basis q) u
  have h (u) (hu : u ∈ faces (t + 1)) : |f u| ≤ Real.sqrt (freeError β r K) := by
    have hh := free_pair he hm hb hM hK hr ht z j (q := q)
      ((face_mem.mp hq).trans_lt (by omega)) (p := u)
      ((mem_boxZ4_iff _ _).mpr ((face_mem.mp hu).trans hs))
    exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hh)
  have hh := sum_bound (remnant_norm t p) h
  unfold f at hh
  simp only [mul_sub,Finset.sum_sub_distrib,mul_left_comm (remnant t p _) (2 : ℝ),
    ← Finset.mul_sum,kernel_sum hp] at hh
  exact hh

theorem response_bound (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (v z : S) (j : Fin 3) (q : Face) (hf : ‖F‖ ≤ 1) (t : ℕ) :
    |linearResponse β t v z j q F| ≤ ((faces (t + 1)).card : ℝ) * Real.sqrt productPrice := by
  refine sum_bound hf fun u _ ↦ ?_
  exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt
    (corr_sq he hm hb (frame_cont v) j (liftFace z q) (liftFace z u)))

def comparePrice (β : ℝ) (r t K : ℕ) :=
  let n := ((faces (t + 1)).card : ℝ)
  n ^ 2 * Real.sqrt (contactPrice β r K) +
    (n * Real.sqrt (freeError β r K)) * (n * Real.sqrt productPrice + 2) / 2

theorem cross_kernel (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r) (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β)
    (z : S) (j : Fin 3) (hs : t + 1 ≤ 2 * d) (p q : CubeFace4D) :
    |cross β t (chart r z) z p q j - 2 * kernel t (index p) (index q) ^ 2| ≤
      comparePrice β r t K := by
  let v := chart r z
  let y := linearResponse β t v z j (index q) (remnant t (index p))
  let x := kernel t (index p) (index q)
  let n := ((faces (t + 1)).card : ℝ)
  have hq : index q ∈ faces (2 * d) :=
    face_mem.mpr ((face_mem.mp (index_mem t q)).trans hs)
  have hm' : liftFace z (index q) = tile z q := by
    rw [← moved_zero]
    simp only [liftFace,index,moved,add_zero]
  have h₁ : |cross β t v z p q j - y ^ 2 / 2| ≤ n ^ 2 * Real.sqrt (contactPrice β r K) := by
    have h := sum_contact he hm hb hM hK hr ht z j hq hs (remnant_norm t (index p))
    rw [hm'] at h
    exact h
  have h₂ : |y - 2 * x| ≤ n * Real.sqrt (freeError β r K) :=
    sum_kernel he hm hb hM hK hr ht z j hq hs (index_mem t p)
  have hy : |y| ≤ n * Real.sqrt productPrice :=
    response_bound he hm hb v z j _ (remnant_norm t (index p)) t
  have hx : |2 * x| ≤ 2 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left (kernel_bound t _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
      (mul_one _)
  have h₃ : |y ^ 2 / 2 - 2 * x ^ 2| ≤
      (n * Real.sqrt (freeError β r K)) * (n * Real.sqrt productPrice + 2) / 2 := by
    rw [show y ^ 2 / 2 - 2 * x ^ 2 = (y - 2 * x) * (y + 2 * x) / 2 by ring,
      abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2),abs_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul h₂ ((abs_add_le _ _).trans (add_le_add hy hx))
      (abs_nonneg _) ((abs_nonneg _).trans h₂)) (by norm_num)
  exact (abs_sub_le _ (y ^ 2 / 2) _).trans (add_le_add h₁ h₃)

/-- Infinite-lattice comparison for a cube with 24 face incidences. -/
def kernelEnergy (t : ℕ) :=
  (1 / 1536 : ℝ) * ∑ q : CubeFace4D, ∑ p : CubeFace4D, kernel t (index p) (index q) ^ 2

theorem sum_kernel_energy (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r) (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β)
    (hs : t + 1 ≤ 2 * d) :
    |sumCross M β r t - kernelEnergy t| ≤ (3 / 16) * comparePrice β r t K := by
  let X (q p : CubeFace4D) (j : Fin 3) := cross β t (chart r 0) (0 : S) p q j -
    2 * kernel t (index p) (index q) ^ 2
  have h (q p) : |∑ j, X q p j| ≤ 3 * comparePrice β r t K := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (s := Finset.univ) (fun j _ ↦ cross_kernel he hm hb hM hK hr ht 0 j hs p q)).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  have g (q) : |∑ p, ∑ j, X q p j| ≤ 24 * (3 * comparePrice β r t K) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (s := Finset.univ) (fun p _ ↦ h q p)).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,card_cubeFace4D,nsmul_eq_mul]
    norm_num
  have e : sumCross M β r t - kernelEnergy t =
      (48 * 192 : ℝ)⁻¹ * ∑ q, ∑ p, ∑ j, X q p j := by
    simp only [X,sumCross,kernelEnergy,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
    push_cast
    ring
  rw [e,abs_mul]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s := Finset.univ) (fun q _ ↦ g q))) (abs_nonneg _)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,card_cubeFace4D,nsmul_eq_mul]
  norm_num
  ring

def totalPrice (β : ℝ) (r t K : ℕ) :=
  Real.sqrt (markPrice / 4 * predictionPrice β r t) + (3 / 16) * comparePrice β r t K

theorem wilson_shell_energy (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r) (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β)
    (hs : t + 1 ≤ 2 * d) :
    |β ^ 2 * raw β (Set.univ : Set Ω) t - kernelEnergy t| ≤ totalPrice β r t K := by
  have h := energy_pair he hm hb hM (show t + 3 ≤ r by omega)
  exact (abs_sub_le _ (sumCross M β r t) _).trans (add_le_add
    ((Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt h))
    (sum_kernel_energy he hm hb hM hK hr ht hs))

end
end Aperanton.TheLatticeHarmonicKernelInTheWilsonShellEnergy4D
