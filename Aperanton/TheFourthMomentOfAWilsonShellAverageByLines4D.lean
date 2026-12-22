/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D
import Aperanton.StraightLinesOfSignedWilsonPlaquettesInEveryPlane4D

/-!
# The fourth moment of a Wilson shell average by lines

Disintegrate the lattice box into straight lines along axis zero.
On each line the harmonic weights have squared norm bounded by its
length times (64/K^4)^2. The fourth moment estimate for each line
and the finite fourth power inequality give a bound lineConstant/K^2
for beta squared times the fourth moment of the displaced average.
The same bound holds after the inner average by convexity.

Use the exact contact and the cubic equation to return to the inner
fourth moment. Insert it into the two spatial averages for the
centered conditional cube on the full Wilson measure. All errors
are explicit in the radii, chart width and coupling.
-/

namespace Aperanton.TheFourthMomentOfAWilsonShellAverageByLines4D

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

/-! ## A finite fourth moment bound with general weights -/

variable {d K : ℕ}

theorem fourth_power {ι : Type*} (s : Finset ι) (w X : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * X i) ^ 4 ≤ (∑ i ∈ s, w i) ^ 3 * ∑ i ∈ s, w i * X i ^ 4 := by
  have h := weighted_square s w X hw
  have hh := weighted_square s w (fun i ↦ X i ^ 2) hw
  simp only [← pow_mul,show (2 : ℕ) * 2 = 4 from rfl] at hh
  rw [show (4 : ℕ) = 2 * 2 from rfl,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h 2).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (by ring)

theorem fourth_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (X : ι → C(Ω, ℝ))
    (hx : ∀ i ∈ s, fourth β (X i) ≤ a) :
    fourth β (∑ i ∈ s, w i • X i) ≤ (∑ i ∈ s, w i) ^ 4 * a := by
  let c := ∑ i ∈ s, w i
  have hc : 0 ≤ c := Finset.sum_nonneg hw
  let F := ∑ i ∈ s, w i • X i
  have h (U : Ω) : F U ^ 4 ≤ c ^ 3 * ∑ i ∈ s, w i * X i U ^ 4 := by
    simp only [F,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
    exact fourth_power s w (fun i ↦ X i U) hw
  have hi (i) (_ : i ∈ s) : Integrable (fun U ↦ w i * X i U ^ 4) (law M β) :=
    (integrable β ((X i).continuous.pow 4)).const_mul _
  have hh := integral_mono (integrable β (F.continuous.pow 4))
    ((integrable_finsetSum s hi).const_mul _) h
  rw [integral_const_mul,integral_finsetSum _ hi] at hh
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg β)).trans ?_
  rw [mul_left_comm,Finset.mul_sum]
  have hu (i) (h : i ∈ s) :
      β ^ 2 * (∫ U, w i * X i U ^ 4 ∂law M β) ≤ w i * a := by
    rw [integral_const_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hx i h) (hw i h)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hu) (pow_nonneg hc 3)).trans_eq ?_
  rw [← Finset.sum_mul]
  unfold c
  ring

/-! ## Partitioning the shell box into lines -/

def lineLength (K : ℕ) := 4 * K + 1

abbrev Index (K : ℕ) := Fin (lineLength K)
abbrev Tail (K : ℕ) := Fin 3 → Index K

def point (K : ℕ) (b : Tail K) (t : ℕ) : SiteZ4 :=
  @Fin.cons 3 (fun _ ↦ ℤ) ((t : ℤ) - 2 * K) (fun i ↦ ((b i).val : ℤ) - 2 * K)

theorem point_zero (K : ℕ) (b : Tail K) (t : ℕ) :
    point K b t 0 = (t : ℤ) - 2 * K := rfl

theorem point_succ (K : ℕ) (b : Tail K) (t : ℕ) (i : Fin 3) :
    point K b t i.succ = ((b i).val : ℤ) - 2 * K := rfl

theorem point_mem (K : ℕ) (b : Tail K) (t : Index K) : point K b t ∈ boxZ4 (2 * K) := by
  rw [mem_boxZ4_iff,infNormZ4,Finset.sup_le_iff]
  intro i _
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [point_zero]
    have ht := t.isLt
    unfold lineLength at ht
    omega
  rw [point_succ]
  have hj := (b j).isLt
  unfold lineLength at hj
  omega

theorem point_step (K : ℕ) (b : Tail K) (x : SiteZ4) (t : ℕ) :
    x + point K b (t + 1) = shiftZ4 (x + point K b t) 0 := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [point_zero,shiftZ4]
    ring
  simp [point_succ,shiftZ4]

theorem point_inj (K : ℕ) :
    Function.Injective (fun q : Tail K × Index K ↦ point K q.1 q.2) := by
  intro x y h
  change point K x.1 x.2 = point K y.1 y.2 at h
  refine Prod.ext (funext fun i ↦ Fin.ext ?_) (Fin.ext ?_)
  · have hh := congrFun h i.succ
    rw [point_succ,point_succ] at hh
    omega
  have hh := congrFun h 0
  rw [point_zero,point_zero] at hh
  omega

theorem point_cover (K : ℕ) (x : SiteZ4) (hx : x ∈ boxZ4 (2 * K)) :
    ∃ q : Tail K × Index K, point K q.1 q.2 = x := by
  rw [boxZ4,Fintype.mem_piFinset] at hx
  have h (i) := Finset.mem_Icc.mp (hx i)
  let c (i : Fin 4) : Index K := ⟨(x i + 2 * (K : ℤ)).toNat,by
    have := h i
    unfold lineLength
    omega⟩
  have hc (i) : ((c i).val : ℤ) - 2 * K = x i := by
    have := h i
    change ((x i + 2 * (K : ℤ)).toNat : ℤ) - 2 * K = x i
    omega
  refine ⟨(fun j ↦ c j.succ, c 0),?_⟩
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact hc 0
  exact hc j.succ

theorem by_lines {A : Type*} [AddCommMonoid A] (K : ℕ) (f : SiteZ4 → A) :
    (∑ x ∈ boxZ4 (2 * K), f x) = ∑ b : Tail K, ∑ t : Index K, f (point K b t) := by
  rw [← Fintype.sum_prod_type' (fun (b : Tail K) (t : Index K) ↦ f (point K b t))]
  symm
  exact Finset.sum_bij (fun q _ ↦ point K q.1 q.2) (fun q _ ↦ point_mem K q.1 q.2)
    (fun _ _ _ _ h ↦ point_inj K h)
    (fun x hx ↦ by
      obtain ⟨q,hq⟩ := point_cover K x hx
      exact ⟨q,Finset.mem_univ _,hq⟩) (fun _ _ ↦ rfl)

/-! ## Identifying the actual plaquettes along each line -/

def anchor (z : S) (p : CubeFace4D) (x : SiteZ4) (b : Tail K) :=
  atSite z (offset p + (x + point K b 0))

omit [NeZero M] in
theorem along (z : S) (p : CubeFace4D) (x : SiteZ4) (b : Tail K) (t : ℕ) :
    atSite z (offset p + (x + point K b t)) = walk (anchor z p x b) 0 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [walk,← ih,← atSite_shift,← add_assoc,← add_assoc,point_step]

omit [NeZero M] in
theorem in_chart (hM : width r ≤ M) (hr : 2 * d + 2 * K + 1 ≤ r)
    (z : S) (p : CubeFace4D) {x : SiteZ4} (hx : x ∈ boxZ4 (2 * d)) (b : Tail K)
    (t : ℕ) (ht : t < lineLength K) :
    ((walk (anchor z p x b) 0 t + chart r z) 0).val + 1 < M := by
  rw [← along]
  have hx' := (mem_boxZ4_iff _ _).mp hx
  have hy : infNormZ4 (point K b t) ≤ 2 * K :=
    (mem_boxZ4_iff _ _).mp (point_mem K b ⟨t,ht⟩)
  have hh : infNormZ4 (offset p + (x + point K b t)) ≤ r := by
    have := offset_bound p
    have h₁ := norm_add (offset p) (x + point K b t)
    have h₂ := norm_add x (point K b t)
    omega
  exact (chart_bounds hM z hh 0).2.2

def lineWeights (K : ℕ) (b : Tail K) (t : Index K) := wgt K (point K b t)

def size (K : ℕ) := (lineLength K : ℝ) * (64 / (K : ℝ) ^ 4) ^ 2

theorem size_pos (hK : 1 ≤ K) : 0 < size K := by
  unfold size lineLength
  positivity

theorem size_bound (hK : 1 ≤ K) (b : Tail K) :
    ∑ t, lineWeights K b t ^ 2 ≤ size K := by
  refine (Finset.sum_le_sum (s := Finset.univ) fun (t : Index K) _ ↦
    pow_le_pow_left₀ (weights_nonneg hK (point K b t)) (weights_bound hK _) 2).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl

def displaced (r K : ℕ) (z : S) (j : Fin 3) (p : CubeFace4D) (x : SiteZ4) : C(Ω, ℝ) :=
  ∑ y ∈ boxZ4 (2 * K), wgt K y • readFace z (chart r z) j p (x + y)

def line (r : ℕ) (z : S) (j : Fin 3) (p : CubeFace4D) (x : SiteZ4)
    (b : Tail K) : C(Ω, ℝ) :=
  axialSum (chart r z) (anchor z p x b) p.1.2.1.1 p.1.2.1.2 p.1.2.property (lineWeights K b) j

set_option maxHeartbeats 600000 in
-- The kernel checks the chart transport under each summand of the continuous map.
omit [NeZero M] in
theorem single_line (r : ℕ) (z : S) (j : Fin 3) (p : CubeFace4D) (x : SiteZ4)
    (b : Tail K) :
    (∑ t : Index K, wgt K (point K b t) •
      readFace z (chart r z) j p (x + point K b t)) = line r z j p x b := by
  apply ContinuousMap.ext
  intro U
  rw [ContinuousMap.sum_apply]
  change _ = ∑ t : Index K, lineWeights K b t * field (frame (chart r z)) j
    (walk (anchor z p x b) 0 t,p.1.2) U
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  change lineWeights K b t * field (frame (chart r z)) j (moved z p (x + point K b t)) U = _
  exact congrArg (fun w ↦ lineWeights K b t * field (frame (chart r z)) j (w,p.1.2) U)
    (along z p x b t)

omit [NeZero M] in
theorem displaced_sum (r K : ℕ) (z : S) (j : Fin 3) (p : CubeFace4D) (x : SiteZ4) :
    displaced r K z j p x = ∑ b : Tail K, line r z j p x b :=
  (by_lines K (fun y ↦ wgt K y • readFace z (chart r z) j p (x + y))).trans
    (Finset.sum_congr rfl (fun b _ ↦ single_line r z j p x b))

/-! ## Fourth moment from the exact line decomposition -/

def lineConstant := (5 : ℝ) ^ 14 * 9 * 64 ^ 4 * cutConstant

theorem lineConstant_pos : 0 < lineConstant := by
  have := cutConstant_pos
  unfold lineConstant
  positivity

theorem line_price (hK : 1 ≤ K) :
    (∑ _ : Tail K, (1 : ℝ)) ^ 4 * (9 * (size K ^ 2 * cutConstant)) ≤
      lineConstant / (K : ℝ) ^ 2 := by
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hl : (lineLength K : ℝ) ≤ 5 * K := by
    unfold lineLength
    push_cast
    linarith
  have hc := cutConstant_pos
  have hn : (K : ℝ) ≠ 0 := by positivity
  have ht : (∑ _ : Tail K, (1 : ℝ)) = (lineLength K : ℝ) ^ 3 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    simp [Tail,Index]
  rw [ht]
  calc
    _ = (lineLength K : ℝ) ^ 14 * (9 * 64 ^ 4 * cutConstant / (K : ℝ) ^ 16) := by
      unfold size
      ring
    _ ≤ (5 * (K : ℝ)) ^ 14 * (9 * 64 ^ 4 * cutConstant / (K : ℝ) ^ 16) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hl _) (by positivity)
    _ = _ := by
      unfold lineConstant
      field_simp

theorem displaced_fourth (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 ≤ r)
    (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β)
    (z : S) (j : Fin 3) (p : CubeFace4D) {x : SiteZ4} (hx : x ∈ boxZ4 (2 * d)) :
    fourth β (displaced r K z j p x) ≤ lineConstant / (K : ℝ) ^ 2 := by
  have hn : lineLength K ≤ M := by unfold lineLength; unfold width at hM; omega
  have hu (b : Tail K) (_ : b ∈ Finset.univ) : fourth β (line r z j p x b) ≤
      9 * (size K ^ 2 * cutConstant) :=
    axial_fourth he hm hb _ _ _ _ _ _ _ (size_pos hK) (size_bound hK b) hn ht
      (in_chart hM hr z p hx b)
  have hh := fourth_sum Finset.univ (fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ zero_le_one) (line r z j p x) hu
  simpa only [displaced_sum,one_smul] using hh.trans (line_price hK)

theorem outer_fourth (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hd : 1 ≤ d) (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 ≤ r)
    (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β)
    (z : S) (j : Fin 3) (p : CubeFace4D) :
    fourth β (outer r d K z j p) ≤ lineConstant / (K : ℝ) ^ 2 := by
  have hh := fourth_sum (boxZ4 (2 * d)) (wgt d) (fun x _ ↦ weights_nonneg hd x)
    (displaced r K z j p) (fun _ hx ↦ displaced_fourth he hm hb hM hK hr ht z j p hx)
  rw [weights_sum hd,one_pow,one_mul] at hh
  exact hh

def averageCost (β : ℝ) (r d K : ℕ) :=
  2 * (lineConstant / (K : ℝ) ^ 2) + 144 * (64 / (d : ℝ) ^ 4) ^ 2 + outerError β r K

theorem fourth_from_lines (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hd : 1 ≤ d) (h : 4 * d ≤ K) (hr : 2 * d + 2 * K + 1 < r)
    (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β)
    (z : S) (j : Fin 3) (p : CubeFace4D) :
    fourth β (averaged r d z j p) ≤ averageCost β r d K := by
  have hu := outer_fourth he hm hb hM hd (by omega) hr.le ht z j p
  have hn : 0 ≤ normSq d := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hf := pow_le_pow_left₀ hn (normSq_bounds hd).2 2
  refine (fourth_from_outer he hm hb hM hd h hr z j p).trans ?_
  unfold averageCost
  linarith only [hf,hu]

theorem raw_by_lines {t : ℕ} (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hd : 1 ≤ d) (h : 4 * d ≤ K) (hr : 2 * d + 2 * K + 1 < r)
    (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β) (hl : 2 * d + 1 < t) (hu : t ≤ r) :
    β ^ 2 * raw β (Set.univ : Set Ω) t ≤
      2 * shellCost β r d + (9 / 32) * averageCost β r d K := by
  have hf : β ^ 2 * fourthSum M β r d ≤ 72 * averageCost β r d K := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun p _ ↦
      Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦
        fourth_from_lines he hm hb hM hd h hr ht 0 j p))
    simp only [TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D.fourth,
      Finset.sum_const,Finset.card_univ,card_cubeFace4D,Fintype.card_fin,
      nsmul_eq_mul,← Finset.mul_sum] at hh
    push_cast at hh
    exact hh.trans_eq (by ring)
  exact (raw_spatial he hm hb hM hd hl hu).trans (by linarith only [hf])

end
end Aperanton.TheFourthMomentOfAWilsonShellAverageByLines4D
