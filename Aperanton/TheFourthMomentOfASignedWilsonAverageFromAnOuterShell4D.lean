/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CubicResponseOfAnAxialPlaquetteAverageInTheWilsonLaw4D
import Aperanton.ExactContactOfTwoDiscreteHarmonicAverages4D

/-!
# Fourth moment of a signed Wilson average from a distant shell

Apply the cubic response equation to weights transported from integer
lattice sites onto parallel plaquettes of the actual torus. Compute the
two signed columns of the incidence matrix, including the backwards
links. The integrated source is exactly three times the scaled second
moment times the squared norm of the spatial weights. Absorb the mixed
moment by an explicit scalar inequality, retaining the fourth moment of
the distant average and the error in the local equation.
-/

namespace Aperanton.TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D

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
/-! ## A plaquette average with its actual torus support -/

variable {d K : ℕ}

theorem norm_add (x y : SiteZ4) :
    infNormZ4 (x + y) ≤ infNormZ4 x + infNormZ4 y := by
  refine Finset.sup_le fun i hi ↦ ?_
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add
    (Finset.le_sup (f := fun i ↦ (x i).natAbs) hi) (Finset.le_sup (f := fun i ↦ (y i).natAbs) hi))

theorem offset_bound (p : CubeFace4D) : infNormZ4 (offset p) ≤ 1 := by
  refine Finset.sup_le fun i _ ↦ ?_
  unfold offset
  split <;> simp

omit [NeZero M] in
theorem atSite_add (z : S) (x y : SiteZ4) :
    atSite (atSite z x) y = atSite z (x + y) := by
  funext i
  simp [atSite,add_assoc]

omit [NeZero M] in
theorem atSite_inj (hM : width r ≤ M) (z : S) {x y : SiteZ4}
    (hx : infNormZ4 x ≤ r) (hy : infNormZ4 y ≤ r) (he : atSite z x = atSite z y) :
    x = y := by
  have hh (t : SiteZ4) (ht : infNormZ4 t ≤ r) (i : Fin 4) :
      (((atSite z t + chart r z) i).val : ℤ) = ((r + 1 : ℕ) : ℤ) + t i := by
    have hi : (t i).natAbs ≤ r :=
      (Finset.le_sup (f := fun i ↦ (t i).natAbs) (Finset.mem_univ i)).trans ht
    let a : ℤ := ((r + 1 : ℕ) : ℤ) + t i
    have ha : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by unfold a; omega)
    have hm : a.toNat < M := by unfold a; unfold width at hM; omega
    rw [chart_formula]
    change ((a : ZMod M).val : ℤ) = a
    have he' : (a : ZMod M) = (a.toNat : ZMod M) := by rw [← Int.cast_natCast,ha]
    rw [he',ZMod.val_natCast_of_lt hm,ha]
  funext i
  have h := hh x hx i
  rw [he,hh y hy i] at h
  exact (add_left_cancel h).symm

def weight (z : S) (p : CubeFace4D) (d : ℕ) (q : P) : ℝ :=
  ∑ x ∈ boxZ4 (2 * d), if moved z p x = q then wgt d x else 0

theorem weight_sum (z : S) (p : CubeFace4D) (d : ℕ) (f : P → ℝ) :
    (∑ q, weight z p d q * f q) = ∑ x ∈ boxZ4 (2 * d), wgt d x * f (moved z p x) := by
  simp only [weight,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

theorem weight_local (hM : width r ≤ M) (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r)
    (z : S) (p : CubeFace4D) : LocalWeights (chart r z) (width r) (weight z p d) := by
  constructor
  · intro q
    exact Finset.sum_nonneg fun x _ ↦ by
      split
      · exact weights_nonneg hd x
      exact le_rfl
  · simpa only [mul_one,weights_sum hd] using weight_sum z p d (fun _ ↦ 1)
  intro q hq
  obtain ⟨x,hx,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  split at ha
  next he =>
    subst q
    exact fun i ↦ (chart_bounds hM z ((moved_bound p hx).trans hr) i).2.1
  exact (ha rfl).elim

theorem weight_average (r d : ℕ) (z : S) (p : CubeFace4D) (j : Fin 3) (U : Ω) :
    linear (frame (chart r z)) j (weight z p d) U = averaged r d z j p U := by
  rw [averaged_apply,linear]
  exact weight_sum z p d (fun q ↦ field (frame (chart r z)) j q U)

/-! ## Boundary incidence of translates of a single plane -/

def origin (z : S) (p : CubeFace4D) := atSite z (offset p)

omit [NeZero M] in
theorem moved_eq (z : S) (p : CubeFace4D) (x : SiteZ4) :
    moved z p x = (atSite (origin z p) x,p.1.2) := by
  rw [moved,origin,atSite_add]

theorem weights_support (hd : 1 ≤ d) {x : SiteZ4} (h : x ∉ boxZ4 (2 * d)) : wgt d x = 0 := by
  by_contra hn
  apply h
  rw [mem_boxZ4_iff]
  apply DiscreteHarmonicAveragingOnFourDimensionalShells.rho_sup_le
  push_cast
  exact (weights_layer hd hn).2.le

omit [NeZero M] in
theorem weight_value (hM : width r ≤ M) (hd : 1 ≤ d) (hr : 2 * d ≤ r)
    (z : S) (p : CubeFace4D) {x : SiteZ4} (hx : infNormZ4 x ≤ r) :
    weight z p d (moved z p x) = wgt d x := by
  have he (u) (hu : u ∈ boxZ4 (2 * d)) : moved z p u = moved z p x ↔ u = x := by
    simp only [moved_eq,Prod.mk.injEq,and_true]
    exact ⟨atSite_inj hM _ (((mem_boxZ4_iff _ _).mp hu).trans hr) hx,fun e ↦ e ▸ rfl⟩
  have hh : weight z p d (moved z p x) =
      ∑ u ∈ boxZ4 (2 * d), if u = x then wgt d u else 0 :=
    Finset.sum_congr rfl fun u hu ↦ by simp only [he u hu]
  rw [hh,Finset.sum_ite_eq']
  split
  · rfl
  next h => exact (weights_support hd h).symm

omit [NeZero M] in
theorem weight_plane {z : S} {p : CubeFace4D} {q : P} (h : weight z p d q ≠ 0) :
    q.2 = p.1.2 := by
  by_contra hn
  apply h
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  split
  next he => exact (hn (congrArg Prod.snd he.symm)).elim
  rfl

def plane (y : S) (p : CubeFace4D) : P := (y,p.1.2)

set_option maxHeartbeats 750000 in
-- Each of the four incidence branches is checked for both directions of the plane.
theorem column (hm : 2 ≤ M) (z : S) (p : CubeFace4D) (d : ℕ) (y : S) :
    let l := p.1.2.1.1
    let k := p.1.2.1.2
    let w := weight z p d
    divergence (y,l) w = w (plane y p) - w (plane (unshiftSite4D y k) p) ∧
    divergence (y,k) w = w (plane (unshiftSite4D y l) p) - w (plane y p) := by
  intro l k w
  have hlk : l ≠ k := ne_of_lt p.1.2.property
  have hplane (q : P) (hq : w q ≠ 0) : q = plane q.1 p := Prod.ext rfl (weight_plane hq)
  have hex (a : Fin 4) : plane y p ≠ plane (unshiftSite4D y a) p := fun h ↦
    (PlaquetteSliceCumulant4D.unshiftSite4D_ne_self y a hm) (congrArg Prod.fst h.symm)
  have hs (a b : Fin 4) (hab : (a = l ∧ b = k) ∨ (a = k ∧ b = l)) :
      divergence (y,a) w = ∑ q ∈ ({plane y p,plane (unshiftSite4D y b) p} : Finset P),
        incidence (y,a) q * w q := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ ?_
    by_cases hw : w q = 0
    · rw [hw,mul_zero]
    by_cases hi : q ∈ linkStaplePlaquettes N (y,a)
    · have hh := (Finset.mem_filter.mp hi).2
      exfalso
      apply hq
      rw [hplane q hw]
      change (q.1,q.2.1.1) = (y,a) ∨ (shiftSite4D q.1 q.2.1.1,q.2.1.2) = (y,a) ∨
        (shiftSite4D q.1 q.2.1.2,q.2.1.1) = (y,a) ∨ (q.1,q.2.1.2) = (y,a) at hh
      rw [weight_plane hw] at hh
      change (q.1,l) = (y,a) ∨ (shiftSite4D q.1 l,k) = (y,a) ∨
        (shiftSite4D q.1 k,l) = (y,a) ∨ (q.1,k) = (y,a) at hh
      simp only [Prod.mk.injEq] at hh
      rcases hab with ⟨ha,hb⟩|⟨ha,hb⟩ <;> subst a b
      all_goals
        simp only [hlk,hlk.symm,and_false,or_false,false_or,and_true] at hh
        rcases hh with h|h
      all_goals first
        | exact Finset.mem_insert.mpr (Or.inl (congrArg (fun x ↦ plane x p) h))
        | exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
            (congrArg (fun x ↦ plane x p)
              (PlaquetteFourthCumulant4D.eq_unshiftSite4D_of_shiftSite4D_eq h))))
    simp only [incidence,hi,↓reduceIte,zero_mul]
  have h₁ : incidence (y,l) (plane y p) = 1 := (signs hm (plane y p)).1
  have h₂ : incidence (y,k) (plane y p) = -1 := (signs hm (plane y p)).2.2.2
  have h₃ : incidence (y,l) (plane (unshiftSite4D y k) p) = -1 := by
    have h := (signs hm (plane (unshiftSite4D y k) p)).2.2.1
    change incidence (shiftSite4D (unshiftSite4D y k) k,l) _ = -1 at h
    rwa [shiftSite4D_unshiftSite4D] at h
  have h₄ : incidence (y,k) (plane (unshiftSite4D y l) p) = 1 := by
    have h := (signs hm (plane (unshiftSite4D y l) p)).2.1
    change incidence (shiftSite4D (unshiftSite4D y l) l,k) _ = 1 at h
    rwa [shiftSite4D_unshiftSite4D] at h
  rw [hs l k (Or.inl ⟨rfl,rfl⟩),hs k l (Or.inr ⟨rfl,rfl⟩),
    Finset.sum_pair (hex k),Finset.sum_pair (hex l),h₁,h₂,h₃,h₄]
  constructor <;> ring

theorem div_expression (hm : 2 ≤ M) (hM : width r ≤ M) (hd : 1 ≤ d) (hr : 2 * d ≤ r)
    (z : S) (p : CubeFace4D) {x : SiteZ4} (hx : infNormZ4 x < r) :
    let l := p.1.2.1.1
    let k := p.1.2.1.2
    let A := divSource (origin z p) (weight z p d)
    A l x = bwdDiffZ4 k (wgt d) x ∧ A k x = -bwdDiffZ4 l (wgt d) x := by
  intro l k A
  let o := origin z p
  have h (y : SiteZ4) (hy : infNormZ4 y ≤ r) :
      weight z p d (plane (atSite o y) p) = wgt d y := by
    rw [show plane (atSite o y) p = moved z p y from (moved_eq z p y).symm]
    exact weight_value hM hd hr z p hy
  have ht (i : Fin 4) : weight z p d (plane (unshiftSite4D (atSite o x) i) p) =
      wgt d (unshiftZ4 x i) := by
    rw [← atSite_unshift]
    exact h _ ((infNormZ4_shift_le x i).2.trans hx)
  obtain ⟨ha,hb⟩ := column hm z p d (atSite o x)
  change divergence (atSite o x,l) (weight z p d) = _ ∧
    divergence (atSite o x,k) (weight z p d) = _
  rw [ha,hb,h _ hx.le,ht,ht]
  unfold bwdDiffZ4
  simp only [l,k,neg_sub,and_self]

theorem plane_expression (hm : 2 ≤ M) (hM : width r ≤ M) (hd : 1 ≤ d) (hr : 2 * d ≤ r)
    (z : S) (p : CubeFace4D) {x : SiteZ4} (hx : infNormZ4 x + 1 < r) :
    curlSource (origin z p) (weight z p d) p.1.2.1.1 p.1.2.1.2 x =
      planeSource p.1.2.1.1 p.1.2.1.2 (wgt d) x := by
  have ha := div_expression hm hM hd hr z p (show infNormZ4 x < r by omega)
  have ht (i : Fin 4) := div_expression hm hM hd hr z p
    ((infNormZ4_shift_le x i).1.trans_lt hx)
  rw [curlSource,fwdDiffZ4,fwdDiffZ4,(ht _).2,ha.2,(ht _).1,ha.1]
  simp only [bwdDiffZ4,unshiftZ4_shiftZ4,planeSource,axisLap]
  ring

omit [NeZero M] in
theorem local_stencil (hM : width r ≤ M) (z : S) (p : CubeFace4D)
    {x : SiteZ4} (hx : infNormZ4 x + 1 < r) :
    stencil r (width r) z (chart r z) (origin z p) x := by
  have hh : infNormZ4 (offset p + x) < r :=
    (norm_add _ _).trans_lt (by have := offset_bound p; omega)
  have hs := chart_stencil hM z hh
  have hf (i : Fin 4) : offset p + shiftZ4 x i = shiftZ4 (offset p + x) i := by
    funext k
    simp [shiftZ4,add_assoc]
  have hb (i : Fin 4) : offset p + unshiftZ4 x i = unshiftZ4 (offset p + x) i := by
    funext k
    simp [unshiftZ4,add_sub_assoc]
  simpa only [stencil,origin,atSite_add,hf,hb] using hs


/-! ## The self-interaction of the average and its value against the outer shell -/

def response (β : ℝ) (r d : ℕ) (z : S) (j : Fin 3) (p : CubeFace4D) :=
  tested β (chart r z) (origin z p) j (weight z p d) p.1.2.1.1 p.1.2.1.2

def outer (r d K : ℕ) (z : S) (j : Fin 3) (p : CubeFace4D) : C(Ω, ℝ) :=
  ∑ x ∈ boxZ4 (2 * d), wgt d x •
    ∑ y ∈ boxZ4 (2 * K), wgt K y • readFace z (chart r z) j p (x + y)

omit [NeZero M] in
theorem readFace_eq (z v : S) (j : Fin 3) (p : CubeFace4D) (x : SiteZ4) :
    readFace z v j p x = element v j p.1.2.1.1 p.1.2.1.2 (atSite (origin z p) x) := by
  have he : readFace z v j p x =
      element v j p.1.2.1.1 p.1.2.1.2 (moved z p x).1 :=
    ContinuousMap.ext fun U ↦ (component_face v j (moved z p x) U).symm
  exact he.trans (congrArg (element v j p.1.2.1.1 p.1.2.1.2)
    (congrArg Prod.fst (moved_eq z p x)))

theorem response_eq (β : ℝ) (r d : ℕ) (z : S) (j : Fin 3) (p : CubeFace4D)
    (x : SiteZ4) :
    response β r d z j p x =
      cubicForm β (chart r z) j (weight z p d) (readFace z (chart r z) j p x) := by
  exact (tested_eq β (chart r z) (origin z p) j (weight z p d) _ _ x).trans
    (congrArg (cubicForm β (chart r z) j (weight z p d))
      (readFace_eq z (chart r z) j p x).symm)

theorem inner_eq (β : ℝ) (r d : ℕ) (z : S) (j : Fin 3) (p : CubeFace4D) :
    inner d (response β r d z j p) =
      β ^ 2 * ∫ U, averaged r d z j p U ^ 4 ∂law M β := by
  have h : inner d (response β r d z j p) =
      cubicForm β (chart r z) j (weight z p d) (averaged r d z j p) := by
    simp only [ExactContactOfTwoDiscreteHarmonicAverages4D.inner,response_eq,
      averaged,map_sum,map_smul,smul_eq_mul]
  rw [h]
  change thirdTest β (chart r z) j (weight z p d) (⇑(averaged r d z j p)) = _
  have ha := funext (weight_average r d z p j)
  rw [← ha,test_self]

theorem distant_eq (β : ℝ) (r d K : ℕ) (z : S) (j : Fin 3) (p : CubeFace4D) :
    distant d K (response β r d z j p) =
      β ^ 2 * ∫ U, averaged r d z j p U ^ 3 * outer r d K z j p U ∂law M β := by
  have h : distant d K (response β r d z j p) =
      cubicForm β (chart r z) j (weight z p d) (outer r d K z j p) := by
    simp only [distant,response_eq,outer,map_sum,map_smul,smul_eq_mul]
  rw [h]
  change thirdTest β (chart r z) j (weight z p d) (⇑(outer r d K z j p)) = _
  rw [thirdTest,dot,← integral_const_mul]
  congr 1
  funext U
  rw [energy,weight_average]
  ring

theorem mean_value_wilson (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hd : 1 ≤ d) (h : 4 * d ≤ K) (hr : 2 * d + 2 * K + 1 < r)
    (z : S) (j : Fin 3) (p : CubeFace4D) :
    (inner d (response β r d z j p) - distant d K (response β r d z j p) -
      6 * scaleMean β (chart r z) j (weight z p d) * (normSq d / 2)) ^ 2 ≤
      ((K : ℝ) ^ 2 / 2) ^ 2 * lapPrice β (width r) := by
  refine mean_value hd h (l := p.1.2.1.1) (k := p.1.2.1.2) ?_
  intro x hx y hy
  have htt : infNormZ4 (x + y) + 1 < r := by
    have := norm_add x y
    rw [mem_boxZ4_iff] at hx hy
    omega
  rw [← plane_expression (by omega : 2 ≤ M) hM hd (by omega) z p htt]
  exact lap_cubic he hm hb j (weight_local hM hd (by omega) z p)
    _ _ _ _ (local_stencil hM z p htt)

/-! ## Absorbing the mixed fourth moment -/

def fourth (β : ℝ) (X : C(Ω, ℝ)) := β ^ 2 * ∫ U, X U ^ 4 ∂law M β

theorem fourth_nonneg (β : ℝ) (X : C(Ω, ℝ)) : 0 ≤ fourth β X :=
  mul_nonneg (sq_nonneg _) (integral_nonneg fun U ↦ by positivity)

theorem mean_le (β : ℝ) (r d : ℕ) (z : S) (j : Fin 3) (p : CubeFace4D) :
    scaleMean β (chart r z) j (weight z p d) ^ 2 ≤ fourth β (averaged r d z j p) := by
  let X := averaged r d z j p
  have hx : Continuous (fun U ↦ X U ^ 2) := X.continuous.pow 2
  have h := WeightedGramBlocks.integral_mul_sq_le (law M β) hx
    (continuous_const (y := (1 : ℝ)))
  simp only [mul_one,← sq,← pow_mul,one_pow,
    integral_const,probReal_univ,one_smul] at h
  rw [scaleMean,show energy β (frame (chart r z)) j (weight z p d) =
      fun U ↦ β * X U ^ 2 from funext fun U ↦ by rw [energy,weight_average],
    integral_const_mul,mul_pow]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg β)

theorem young (X Y : ℝ) : 4 * (X ^ 3 * Y) ≤ 3 * X ^ 4 + Y ^ 4 := by
  have h := mul_nonneg (sq_nonneg (X - Y))
    (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg X)) (sq_nonneg (X + Y)))
  linarith only [h]

theorem mixed_le (β : ℝ) (X Y : C(Ω, ℝ)) :
    4 * (β ^ 2 * ∫ U, X U ^ 3 * Y U ∂law M β) ≤ 3 * fourth β X + fourth β Y := by
  have hx : Continuous (fun U ↦ X U ^ 4) := X.continuous.pow 4
  have hy : Continuous (fun U ↦ Y U ^ 4) := Y.continuous.pow 4
  have hz : Continuous (fun U ↦ X U ^ 3 * Y U) := (X.continuous.pow 3).mul Y.continuous
  have h := integral_mono ((integrable β hz).const_mul 4)
    (((integrable β hx).const_mul 3).add (integrable β hy)) (fun U ↦ young (X U) (Y U))
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add ((integrable β hx).const_mul 3) (integrable β hy),
    integral_const_mul] at h
  unfold fourth
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg β)]

theorem absorb {A B T m n e : ℝ}
    (hm : m ^ 2 ≤ A) (ht : 4 * T ≤ 3 * A + B)
    (he : (A - T - 6 * m * (n / 2)) ^ 2 ≤ e) :
    A ≤ 2 * B + 144 * n ^ 2 + 8 * Real.sqrt e := by
  have hh := Real.le_sqrt_of_sq_le he
  linarith only [hh,hm,ht,sq_nonneg (m - 12 * n)]

def outerError (β : ℝ) (r K : ℕ) :=
  8 * Real.sqrt (((K : ℝ) ^ 2 / 2) ^ 2 * lapPrice β (width r))

theorem fourth_from_outer (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hd : 1 ≤ d) (h : 4 * d ≤ K) (hr : 2 * d + 2 * K + 1 < r)
    (z : S) (j : Fin 3) (p : CubeFace4D) :
    fourth β (averaged r d z j p) ≤
      2 * fourth β (outer r d K z j p) + 144 * normSq d ^ 2 + outerError β r K := by
  have hh := mean_value_wilson he hm hb hM hd h hr z j p
  rw [inner_eq,distant_eq] at hh
  exact absorb (mean_le β r d z j p) (mixed_le β _ _) hh

end
end Aperanton.TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D
