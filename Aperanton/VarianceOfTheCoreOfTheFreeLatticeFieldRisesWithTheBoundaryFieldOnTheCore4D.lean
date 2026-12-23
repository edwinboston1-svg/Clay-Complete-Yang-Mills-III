/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ExcessVarianceOfTheFreeLatticeFieldIsBoundedBelowAtEverySideOfTheBox4D
import Aperanton.ExtensionOfAClosedLatticeTwoFormFromACubeToACurlInTheDoubleCube4D

/-!
# The variance of the core of the free lattice field rises with the boundary field on the core

Namespace
`Aperanton.VarianceOfTheCoreOfTheFreeLatticeFieldRisesWithTheBoundaryFieldOnTheCore4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file, without its probe and its forged claim for now. PROBE AND FORGED
CLAIM OWED: the probe (`#print axioms`) and the forged claim of this module were not run.

## What it binds

The curls on the torus `curlLin`, `allCurls`, `innerCurls`, the cores `coreAt`, `coreForm` and the
bound `excessVariance_free_ge_uniform` of root 2342; the covariance `pinnedCov` of root 2335 and
the tilted unit action of root 2338; the Gaussian law `multivariateGaussian` of Mathlib with the
observables `quadObs` and their variance `quadObs_multivariateGaussian` of root 2305; the
extension of a closed form from a cube `exists_extension` of root 2352.

## What it proves

1. `norm_sq_le_mul_norm_sq_starProjection`: in a real inner product space, if a vector `H` of a
   subspace has the inner product `|v| ^ 2` with `v` and `|H| ^ 2 ≤ K |v| ^ 2`, then
   `|v| ^ 2 ≤ K` times the square norm of the projection of `v` on the subspace.
2. `smul_pinnedCov_sub_proj_posSemidef`, `inv_mul_dotProduct_proj_le`: THE COVARIANCE FROM BELOW.
   For an action `Λ` between `0` and `κ`, `κ` times the covariance on the range of a projection
   `P` is at least `P`. `tilt_le`: the tilted unit action `β - a U` is at most `β + |a|`.
3. `floor_core`: THE FLOOR. On the torus of the side `M`, for `1 ≤ r`, `2 r ≤ t`, `4 r < M` and
   every curl `F`: the square norm of `F` on the faces of the box of the radius `r` is at most
   `315171` times the square norm of the projection of that field on the curls of the links of
   the box of the radius `t`. The constant holds none of `r`, `t`, `M`.
4. `variance_pinned_ge_floor`: THE VARIANCE RISES WITH THE FIELD OF THE BOUNDARY ON THE CORE. For
   an action between `0` and `κ` and the links outside the box of the radius `t` held: under the
   law with a mean `h` that is a curl, the variance of the energy of the core is at least the
   variance under the law with the mean `0` plus `1 / (315171 κ)` times the square norm of `h`
   on the core.
5. `excessVariance_free_ge_floor`: THE EXCESS VARIANCE WITH THE FIELD OF THE BOUNDARY. In the
   setting of `excessVariance_free_ge_uniform` of root 2342 with `1 ≤ r`, at every boundary field
   `h` that is a curl and every tilt `|a| < β`, `μ = β - |a|`: the excess variance is at least
   `|h on the core| ^ 2 / (315171 (β + |a|)) - (9216 β ^ 2 / μ ^ 4 + 18874368 β ^ 4 / μ ^ 6)`.

## The row

Root 2305 holds that the variance under the pinned law is least at the boundary field zero
(`variance_pinned_zero_le`); the gain is `(A h) ⬝ D (A h)`, the form of the covariance at the
field of the boundary on the core. Here that gain is bounded below by the square norm of the
field on the core, with a constant that holds neither the side of the core, nor the side of the
box, nor the side of the torus: the third statement of the fourth theorem of the plan of the
tilted boxes, for the free lattice field.

## The constants

The gain is `3.17e-6 / (β + |a|)` times the square norm of the field of the boundary on the core.
The plan gives the desk value `0.248 / β` for the constant field on the box of the side `4`
(432 inner links, 216 faces of the core): the constant of this module is lower by a factor of
about 78000 and holds at every radius. A loss of the order `1 / β ^ 2` times the same square
norm is under the gain from `β` of the order `3.2e5` times the constant of the loss on.

## The controls

A field on the faces that is orthogonal to every curl (the divergence of a function of the cubes
with support in the core) has the projection zero and is not zero on the core: the hypothesis
that the mean is a curl cannot be left out. With the free links in a box of a fixed radius and the
core growing, the projection holds a part of the field on the core that tends to zero: the
hypothesis `2 r ≤ t`, the collar of the width of the core, is what the constant pays for.

## The field it works towards

The term of the boundary field in the excess conditional variance of roots 2298, 2302 and 2314,
for the free lattice field: the reference law of the first conjunct of
`CoverSpanningCutSetLayer2AHyp` (the premise `h2A` of root 1594) and of the joint moment clause in
the third premise of root 1594.

## The proofs

Statement 3: the field of a curl read on the integer lattice is skew and closed
(`bianchi_fieldStrengthZ4`); the extension of root 2352 gives a link function with support in
the double cube and the curl of the field on the faces of the cube; carried to the torus (the box
of the radius `2 r` is embedded since `4 r < M`) it is a link function of the box of the radius
`t`; its curl `H` is the field on the faces of the core, is zero off the image of the box of the
radius `2 r`, and `|H| ^ 2 ≤ 315171 |v| ^ 2` for the field `v` of the core; statement 1 with
`⟪v, H⟫ = |v| ^ 2`. Statement 2: with `D` the covariance, `P = (D Λ P) (P Λ D) ≤ D Λ Λ D ≤ κ D`,
and `Λ (κ - Λ)` is positive semidefinite since `κ Λ (κ - Λ) = Λ (κ - Λ) Λ + (κ - Λ) Λ (κ - Λ)`.
Statement 4: the variance at the mean `h` is the variance at the mean `0` plus
`(W h) ⬝ D (W h)` (root 2305), which is at least `(W h) ⬝ P (W h) / κ`, the square norm of the
projection of the field of the core over `κ`. Statement 5: root 2342 at the mean `0` and
statement 4 with `κ = β + |a|`.
-/

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls (Plane)
open Aperanton.ExcessVarianceOfAQuadraticObservableOfAGaussianVectorIsBoundedByTheCasimirShift
open Aperanton.GaussianFieldFromItsActionPinnedAtABoundaryAndTheCopiesOfAnObservable
open Aperanton.CasimirShiftOfATiltedFieldFromTheTraceOfTheHarmonicPartOnTheCore
open Aperanton.ExcessVarianceOfTheFreeLatticeFieldIsBoundedBelowAtEverySideOfTheBox4D
open Aperanton.PotentialOfAClosedLatticeTwoFormOnACubeWithNormOfTheOrderOfTheSide4D (shift_same
  shift_ne)
open Aperanton.CutoffOfALatticePotentialAndTheSumOfTheSquaresOfItsCurl4D (shift_mem_box)
open Aperanton.ExtensionOfAClosedLatticeTwoFormFromACubeToACurlInTheDoubleCube4D
  (exists_extension)

namespace Aperanton.VarianceOfTheCoreOfTheFreeLatticeFieldRisesWithTheBoundaryFieldOnTheCore4D

noncomputable section

/-! ## Section 1. A vector, a test vector of a subspace and the projection on the subspace -/

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If a vector `H` of the subspace has the inner product `|v| ^ 2` with `v` and the square of its
    norm is at most `K * |v| ^ 2`, the square of the norm of `v` is at most `K` times that of its
    projection on the subspace. -/
theorem norm_sq_le_mul_norm_sq_starProjection (S : Submodule ℝ E) [S.HasOrthogonalProjection]
    {v H : E} (hH : H ∈ S) (h1 : ⟪v, H⟫ = ‖v‖ ^ 2) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ‖H‖ ^ 2 ≤ K * ‖v‖ ^ 2) : ‖v‖ ^ 2 ≤ K * ‖S.starProjection v‖ ^ 2 := by
  have h2 : ⟪v - S.starProjection v, H⟫ = 0 := Submodule.starProjection_inner_eq_zero v H hH
  rw [inner_sub_left, sub_eq_zero] at h2
  have h3 : ‖v‖ ^ 2 ≤ ‖S.starProjection v‖ * ‖H‖ := by
    rw [← h1, h2]
    exact real_inner_le_norm _ _
  by_cases hv0 : ‖v‖ ^ 2 = 0
  · rw [hv0]
    exact mul_nonneg hK0 (sq_nonneg _)
  · have hvpos : 0 < ‖v‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hv0)
    have h4 : (‖v‖ ^ 2) ^ 2 ≤ ‖S.starProjection v‖ ^ 2 * ‖H‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (sq_nonneg _) h3 2
    have h5 : (‖v‖ ^ 2) ^ 2 ≤ K * ‖S.starProjection v‖ ^ 2 * ‖v‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hK (sq_nonneg ‖S.starProjection v‖)]
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_lt_mul_of_pos_right hcon hvpos]

end Hilbert

/-! ## Section 2. The covariance from below -/

section Covariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **THE COVARIANCE FROM BELOW.** If the action is at most `κ`, then `κ` times the covariance on
    the range of `P` is at least `P`. -/
theorem smul_pinnedCov_sub_proj_posSemidef {Λ P : Matrix ι ι ℝ} (hΛ : Λ.PosDef)
    (hP : IsStarProjection P) {κ : ℝ} (hκ : 0 < κ)
    (hκΛ : (κ • (1 : Matrix ι ι ℝ) - Λ).PosSemidef) : (κ • pinnedCov Λ P - P).PosSemidef := by
  obtain ⟨D, hD⟩ : ∃ D : Matrix ι ι ℝ, D = pinnedCov Λ P := ⟨_, rfl⟩
  rw [← hD]
  have hDh : D.IsHermitian := by
    rw [hD]
    exact pinnedCov_isHermitian hΛ hP
  have hDD : D * Λ * D = D := by
    rw [hD]
    exact pinnedCov_mul_mul_self hΛ hP
  have hPD : P * Λ * D = P := by
    rw [hD]
    exact proj_mul_mul_pinnedCov hΛ hP
  have hDP : D * Λ * P = P := by
    rw [hD]
    exact pinnedCov_mul_mul_proj hΛ hP
  have hΛh := hΛ.isHermitian
  obtain ⟨N, hN⟩ : ∃ N : Matrix ι ι ℝ, N = κ • (1 : Matrix ι ι ℝ) - Λ := ⟨_, rfl⟩
  rw [← hN] at hκΛ
  have hΛN : Λ * N = N * Λ := by
    rw [hN, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul]
  have hsum : Λ + N = κ • (1 : Matrix ι ι ℝ) := by
    rw [hN]
    abel
  -- the product of the action and of what it leaves under `κ` is positive semidefinite
  have hLN : (Λ * N).PosSemidef := by
    have h1 := hκΛ.conjTranspose_mul_mul_same Λ
    have h2 := hΛ.posSemidef.conjTranspose_mul_mul_same N
    rw [hΛh.eq] at h1
    rw [hκΛ.isHermitian.eq] at h2
    have e : Λ * N * Λ + N * Λ * N = κ • (Λ * N) := by
      rw [← hΛN, ← Matrix.mul_add, hsum, Matrix.mul_smul, Matrix.mul_one]
    have h3 := (h1.add h2).smul (inv_pos.mpr hκ).le
    rwa [e, smul_smul, inv_mul_cancel₀ hκ.ne', one_smul] at h3
  have hT1 := (proj_posSemidef hP.one_sub).conjTranspose_mul_mul_same (Λ * D)
  have hT2 := hLN.conjTranspose_mul_mul_same D
  have e0 : (Λ * D)ᴴ = D * Λ := by rw [conjTranspose_mul, hDh.eq, hΛh.eq]
  rw [e0] at hT1
  rw [hDh.eq] at hT2
  have eP : P * (Λ * D) = P := by
    rw [← Matrix.mul_assoc]
    exact hPD
  have e1 : D * Λ * (1 - P) * (Λ * D) = D * Λ * (Λ * D) - P := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hDP, eP]
  have e2 : D * (Λ * N) * D = κ • D - D * Λ * (Λ * D) := by
    have x : Λ * N = κ • Λ - Λ * Λ := by
      rw [hN, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
    rw [x, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hDD]
    simp only [Matrix.mul_assoc]
  have e : D * Λ * (1 - P) * (Λ * D) + D * (Λ * N) * D = κ • D - P := by
    rw [e1, e2]
    abel
  rw [← e]
  exact hT1.add hT2

/-- The quadratic form of the covariance is at least that of `P / κ`. -/
theorem inv_mul_dotProduct_proj_le {Λ P : Matrix ι ι ℝ} (hΛ : Λ.PosDef)
    (hP : IsStarProjection P) {κ : ℝ} (hκ : 0 < κ)
    (hκΛ : (κ • (1 : Matrix ι ι ℝ) - Λ).PosSemidef) (w : ι → ℝ) :
    κ⁻¹ * (w ⬝ᵥ P *ᵥ w) ≤ w ⬝ᵥ pinnedCov Λ P *ᵥ w := by
  have h := (smul_pinnedCov_sub_proj_posSemidef hΛ hP hκ hκΛ).dotProduct_mulVec_nonneg w
  rw [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h
  have h1 : w ⬝ᵥ P *ᵥ w ≤ κ * (w ⬝ᵥ pinnedCov Λ P *ᵥ w) := by linarith
  calc κ⁻¹ * (w ⬝ᵥ P *ᵥ w) ≤ κ⁻¹ * (κ * (w ⬝ᵥ pinnedCov Λ P *ᵥ w)) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hκ.le)
    _ = w ⬝ᵥ pinnedCov Λ P *ᵥ w := by rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul]

/-- The tilted unit action is at most `β + |a|`. -/
theorem tilt_le {U : Matrix ι ι ℝ} (hU : IsStarProjection U) (β a : ℝ) :
    ((β + |a|) • (1 : Matrix ι ι ℝ) - (β • (1 : Matrix ι ι ℝ) - a • U)).PosSemidef := by
  have h1 : (1 : Matrix ι ι ℝ).PosSemidef := PosSemidef.one
  rcases le_or_gt 0 a with ha | ha
  · have e : (β + |a|) • (1 : Matrix ι ι ℝ) - (β • (1 : Matrix ι ι ℝ) - a • U) =
        a • (1 : Matrix ι ι ℝ) + a • U := by
      rw [abs_of_nonneg ha]
      module
    rw [e]
    exact (h1.smul ha).add ((proj_posSemidef hU).smul ha)
  · have e : (β + |a|) • (1 : Matrix ι ι ℝ) - (β • (1 : Matrix ι ι ℝ) - a • U) =
        (-a) • (1 - U) := by
      rw [abs_of_neg ha]
      module
    rw [e]
    exact (proj_posSemidef hU.one_sub).smul (neg_nonneg.mpr ha.le)

end Covariance

/-! ## Section 3. The floor: the projection of the field of the core on the curls of the box -/

section Floor

variable {M : ℕ} [NeZero M]

/-- The projection on the faces with all corners in the box of the radius `r` about the site
    `0`. -/
def coreProj (M r : ℕ) [NeZero M] : Matrix (TFace M) (TFace M) ℝ :=
  haveI := Classical.decPred (coreAt M r 0)
  setProj (coreAt M r 0)

theorem coreProj_isStarProjection (r : ℕ) : IsStarProjection (coreProj M r) := by
  classical
  unfold coreProj
  exact setProj_isStarProjection _

theorem coreProj_mulVec (r : ℕ) (w : TFace M → ℝ) (f : TFace M) :
    (coreAt M r 0 f → (coreProj M r *ᵥ w) f = w f) ∧
      (¬ coreAt M r 0 f → (coreProj M r *ᵥ w) f = 0) := by
  unfold coreProj setProj
  rw [mulVec_diagonal]
  constructor
  · intro h
    rw [ite_eq_left h, one_mul]
  · intro h
    rw [ite_eq_right h, zero_mul]

/-- **THE FLOOR.** On the torus of the side `M`, for `1 ≤ r`, `2 r ≤ t` and `4 r < M`: the field
    of a curl on the faces of the box of the radius `r` has a square norm at most `315171` times
    that of its projection on the curls of the links of the box of the radius `t`. The constant
    does not hold `r`, `t` or `M`. -/
theorem floor_core {r t : ℕ} (hr : 1 ≤ r) (ht : 2 * r ≤ t) (hM : 4 * r < M)
    {F : EuclideanSpace ℝ (TFace M)} (hF : F ∈ allCurls M) :
    ‖(toLp 2 (coreProj M r *ᵥ F.ofLp) : EuclideanSpace ℝ (TFace M))‖ ^ 2 ≤
      315171 * ‖(innerCurls M t).starProjection (toLp 2 (coreProj M r *ᵥ F.ofLp))‖ ^ 2 := by
  classical
  obtain ⟨A0, rfl⟩ := hF
  obtain ⟨B, hB⟩ : ∃ B : SiteZ4 → Fin 4 → ℝ, B = fun y j ↦ A0 (red M y) j := ⟨_, rfl⟩
  -- the field read on the integer lattice
  have hFB : ∀ (y : SiteZ4) (p : Plane),
      curlLin M A0 (red M y, p) = fieldStrengthZ4 B p.1.1 p.1.2 y := by
    intro y p
    rw [curlLin_apply, hB]
    simp only [fieldStrengthZ4, fwdDiffZ4, red_shift]
  obtain ⟨a, ha0, hacurl, hasum⟩ := exists_extension hr (G := fieldStrengthZ4 B)
    (fun i j y ↦ (bianchi_fieldStrengthZ4 B i i j y).1)
    (fun k i j y _ _ _ _ ↦ (bianchi_fieldStrengthZ4 B k i j y).2)
  have hcoord : ∀ (y : SiteZ4) (i : Fin 4), (y i).natAbs ≤ infNormZ4 y := fun y i ↦
    Finset.le_sup (f := fun k : Fin 4 ↦ (y k).natAbs) (Finset.mem_univ i)
  -- the link function of the extension, carried to the torus
  obtain ⟨ab, hab⟩ : ∃ ab : TSite M → Fin 4 → ℝ,
      ab = fun z j ↦ ∑ y ∈ boxZ4 (2 * r), if red M y = z then a y j else 0 := ⟨_, rfl⟩
  have hred : ∀ y, infNormZ4 y ≤ 2 * r + 1 → ∀ j, ab (red M y) j = a y j := by
    intro y hy j
    have h1 : ∀ y' ∈ boxZ4 (2 * r), (if red M y' = red M y then a y' j else 0) =
        if y' = y then a y' j else 0 := by
      intro y' _
      by_cases hyy : y' = y
      · rw [ite_eq_left hyy, ite_eq_left (congrArg (red M) hyy)]
      · rw [ite_eq_right hyy]
        by_cases hr' : red M y' = red M y
        · rw [ite_eq_left hr']
          by_contra hne
          have h2 : infNormZ4 y' < 2 * r := by
            by_contra h3
            exact hne (ha0 y' (not_lt.mp h3) j)
          refine hyy (red_inj hM hr' fun i ↦ ?_)
          have h4 := hcoord y' i
          have h5 := hcoord y i
          omega
        · exact ite_eq_right hr'
    rw [hab]
    change ∑ y' ∈ boxZ4 (2 * r), (if red M y' = red M y then a y' j else 0) = a y j
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
    by_cases hmem : y ∈ boxZ4 (2 * r)
    · exact ite_eq_left hmem
    · rw [ite_eq_right hmem]
      have h2 := (mem_boxZ4_iff (2 * r) y).not.mp hmem
      exact (ha0 y (by omega) j).symm
  have hin : ab ∈ innerPot M t := fun x hx j ↦ by
    rw [hab]
    exact Finset.sum_eq_zero fun y hy ↦ ite_eq_right
      (hx y (((mem_boxZ4_iff (2 * r) y).mp hy).trans ht))
  have hHmem : curlLin M ab ∈ innerCurls M t := ⟨ab, hin, rfl⟩
  have hH : ∀ y, infNormZ4 y ≤ 2 * r → ∀ p : Plane,
      curlLin M ab (red M y, p) = fieldStrengthZ4 a p.1.1 p.1.2 y := by
    intro y hy p
    have h1 := hred y (by omega)
    have h2 := hred (shiftZ4 y p.1.1) ((infNormZ4_shift_le y p.1.1).1.trans (by omega))
    have h3 := hred (shiftZ4 y p.1.2) ((infNormZ4_shift_le y p.1.2).1.trans (by omega))
    rw [curlLin_apply]
    change (ab (red M y + Pi.single p.1.1 1) p.1.2 - ab (red M y) p.1.2) -
      (ab (red M y + Pi.single p.1.2 1) p.1.1 - ab (red M y) p.1.1) = _
    rw [← red_shift, ← red_shift, h1, h1, h2, h3]
    rfl
  have hab0 : ∀ (z : TSite M) (j : Fin 4), (∀ y, infNormZ4 y < 2 * r → red M y ≠ z) →
      ab z j = 0 := by
    intro z j hz
    rw [hab]
    change ∑ y ∈ boxZ4 (2 * r), (if red M y = z then a y j else 0) = 0
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases h : red M y = z
    · rw [ite_eq_left h]
      exact ha0 y (not_lt.mp fun hlt ↦ hz y hlt h) j
    · exact ite_eq_right h
  have hHout : ∀ f : TFace M, (∀ y, infNormZ4 y ≤ 2 * r → red M y ≠ f.1) →
      curlLin M ab f = 0 := by
    intro f hf
    have h0 : ∀ j, ab f.1 j = 0 := fun j ↦ hab0 f.1 j fun y hy ↦ hf y hy.le
    have h1 : ∀ i j, ab (f.1 + Pi.single i 1) j = 0 := by
      intro i j
      refine hab0 _ j fun y hy hyz ↦ hf (unshiftZ4 y i) ?_ ?_
      · exact (infNormZ4_shift_le y i).2.trans (by omega)
      · rw [red_unshift, hyz, add_sub_cancel_right]
    rw [curlLin_apply, h1, h1, h0, h0]
    ring
  have hredinj : ∀ y ∈ boxZ4 (2 * r), ∀ z ∈ boxZ4 (2 * r), red M y = red M z → y = z := by
    intro y hy z hz hyz
    have h1 := (mem_boxZ4_iff _ _).mp hy
    have h2 := (mem_boxZ4_iff _ _).mp hz
    refine red_inj hM hyz fun i ↦ ?_
    have h3 := hcoord y i
    have h4 := hcoord z i
    omega
  have hinj2 : Set.InjOn (red M) (boxZ4 (2 * r) : Set SiteZ4) := fun y hy z hz hyz ↦
    hredinj y (Finset.mem_coe.mp hy) z (Finset.mem_coe.mp hz) hyz
  have hr2 : r ≤ 2 * r := Nat.le_mul_of_pos_left r (by norm_num)
  have hinj1 : Set.InjOn (red M) (boxZ4 r : Set SiteZ4) := fun y hy z hz hyz ↦
    hredinj y (boxZ4_mono hr2 (Finset.mem_coe.mp hy)) z (boxZ4_mono hr2 (Finset.mem_coe.mp hz))
      hyz
  -- the norm of the test field
  have hHnorm : ‖curlLin M ab‖ ^ 2 ≤
      ∑ y ∈ boxZ4 (2 * r), ∑ p : Plane, fieldStrengthZ4 a p.1.1 p.1.2 y ^ 2 := by
    have h1 : ∑ z : TSite M, ∑ p : Plane, curlLin M ab (z, p) ^ 2 =
        ∑ z ∈ (boxZ4 (2 * r)).image (red M), ∑ p : Plane, curlLin M ab (z, p) ^ 2 := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ ?_).symm
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [hHout (z, p) fun y hy hyz ↦
        hz (Finset.mem_image.mpr ⟨y, (mem_boxZ4_iff _ _).mpr hy, hyz⟩)]
      norm_num
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, h1, Finset.sum_image hinj2]
    exact le_of_eq (Finset.sum_congr rfl fun y hy ↦ Finset.sum_congr rfl fun p _ ↦ by
      rw [hH y ((mem_boxZ4_iff _ _).mp hy) p])
  -- the field of the core
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (TFace M),
      v = toLp 2 (coreProj M r *ᵥ (curlLin M A0).ofLp) := ⟨_, rfl⟩
  rw [← hv]
  have hvin : ∀ f, coreAt M r 0 f → v f = curlLin M A0 f := fun f hf ↦ by
    rw [hv]
    exact (coreProj_mulVec r _ f).1 hf
  have hvout : ∀ f, ¬ coreAt M r 0 f → v f = 0 := fun f hf ↦ by
    rw [hv]
    exact (coreProj_mulVec r _ f).2 hf
  have hcore : ∀ f, coreAt M r 0 f → curlLin M ab f = curlLin M A0 f := by
    intro f hf
    obtain ⟨y, hy, hy2, hfy⟩ := hf
    rw [zero_add] at hfy
    have e : f = (red M y, f.2) := Prod.ext hfy rfl
    have hlt : f.2.1.1 ≠ f.2.1.2 := ne_of_lt f.2.2
    have h1 := hcoord (shiftZ4 (shiftZ4 y f.2.1.1) f.2.1.2) f.2.1.1
    have h2 := hcoord (shiftZ4 (shiftZ4 y f.2.1.1) f.2.1.2) f.2.1.2
    have e1 : shiftZ4 (shiftZ4 y f.2.1.1) f.2.1.2 f.2.1.1 = y f.2.1.1 + 1 := by
      rw [shift_ne _ hlt, shift_same]
    have e2 : shiftZ4 (shiftZ4 y f.2.1.1) f.2.1.2 f.2.1.2 = y f.2.1.2 + 1 := by
      rw [shift_same, shift_ne _ hlt.symm]
    rw [e1] at h1
    rw [e2] at h2
    have hi : y f.2.1.1 < (r : ℤ) := by omega
    have hj : y f.2.1.2 < (r : ℤ) := by omega
    rw [e, hH y (hy.trans hr2) f.2, hFB y f.2]
    exact hacurl y ((mem_boxZ4_iff r y).mpr hy) f.2.1.1 f.2.1.2 f.2.2 hi hj
  have hinner : ⟪v, curlLin M ab⟫ = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    change curlLin M ab f * v f = v f * v f
    by_cases hf : coreAt M r 0 f
    · rw [hcore f hf, hvin f hf]
    · rw [hvout f hf, mul_zero, mul_zero]
  have hvnorm : ∑ x ∈ boxZ4 r, ∑ p : Plane,
      (if x p.1.1 < (r : ℤ) ∧ x p.1.2 < (r : ℤ) then fieldStrengthZ4 B p.1.1 p.1.2 x ^ 2
        else 0) ≤ ‖v‖ ^ 2 := by
    calc ∑ x ∈ boxZ4 r, ∑ p : Plane,
          (if x p.1.1 < (r : ℤ) ∧ x p.1.2 < (r : ℤ) then fieldStrengthZ4 B p.1.1 p.1.2 x ^ 2
            else 0)
        ≤ ∑ x ∈ boxZ4 r, ∑ p : Plane, v (red M x, p) ^ 2 := by
          refine Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun p _ ↦ ?_
          by_cases h : x p.1.1 < (r : ℤ) ∧ x p.1.2 < (r : ℤ)
          · rw [ite_eq_left h]
            have hs : infNormZ4 (shiftZ4 (shiftZ4 x p.1.1) p.1.2) ≤ r :=
              (mem_boxZ4_iff r _).mp (shift_mem_box (shift_mem_box hx h.1)
                (by rw [shift_ne x (ne_of_lt p.2).symm]; exact h.2))
            have hc : coreAt M r 0 (red M x, p) := by
              unfold coreAt
              exact ⟨x, (mem_boxZ4_iff r x).mp hx, hs, (zero_add _).symm⟩
            exact le_of_eq (by rw [hvin _ hc, hFB x p])
          · rw [ite_eq_right h]
            exact sq_nonneg _
      _ = ∑ z ∈ (boxZ4 r).image (red M), ∑ p : Plane, v (z, p) ^ 2 :=
          (Finset.sum_image (f := fun z ↦ ∑ p : Plane, v (z, p) ^ 2) hinj1).symm
      _ ≤ ∑ z : TSite M, ∑ p : Plane, v (z, p) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      _ = ‖v‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  have hK : ‖curlLin M ab‖ ^ 2 ≤ 315171 * ‖v‖ ^ 2 :=
    hHnorm.trans (hasum.trans (mul_le_mul_of_nonneg_left hvnorm (by norm_num)))
  exact norm_sq_le_mul_norm_sq_starProjection (innerCurls M t) hHmem hinner (by norm_num) hK

/-- **THE VARIANCE OF THE CORE RISES WITH THE FIELD OF THE BOUNDARY ON THE CORE.** On the torus of
    the side `M`, for `1 ≤ r`, `2 r ≤ t`, `4 r < M`, any action `Λ` between `0` and `κ`, the links
    outside the box of the radius `t` held: under the law with the mean `h`, a curl, the variance
    of the energy of the core is at least the variance under the law with the mean `0` plus
    `1 / (315171 κ)` times the square norm of `h` on the core. -/
theorem variance_pinned_ge_floor {r t : ℕ} (hr : 1 ≤ r) (ht : 2 * r ≤ t) (hM : 4 * r < M)
    {Λ : Matrix (TFace M) (TFace M) ℝ} (hΛ : Λ.PosDef) {κ : ℝ} (hκ : 0 < κ)
    (hκΛ : (κ • (1 : Matrix (TFace M) (TFace M) ℝ) - Λ).PosSemidef)
    {h : EuclideanSpace ℝ (TFace M)} (hh : h ∈ allCurls M) :
    Var[quadObs (coreProj M r);
          multivariateGaussian 0 (pinnedCov Λ (projMat (innerCurls M t)))] +
        (315171 * κ)⁻¹ * ((coreProj M r *ᵥ h.ofLp) ⬝ᵥ (coreProj M r *ᵥ h.ofLp)) ≤
      Var[quadObs (coreProj M r);
        multivariateGaussian h (pinnedCov Λ (projMat (innerCurls M t)))] := by
  have hP := projMat_isStarProjection (innerCurls M t)
  have hD := pinnedCov_posSemidef hΛ hP
  have hW : (coreProj M r).IsHermitian := proj_isHermitian (coreProj_isStarProjection r)
  rw [(quadObs_multivariateGaussian hW hD 0).2.2, (quadObs_multivariateGaussian hW hD h).2.2,
    ofLp_zero, mulVec_zero, zero_dotProduct, add_zero]
  have h2 := floor_core hr ht hM hh
  obtain ⟨w, hw⟩ : ∃ w : TFace M → ℝ, w = coreProj M r *ᵥ h.ofLp := ⟨_, rfl⟩
  rw [← hw] at h2 ⊢
  have h1 := inv_mul_dotProduct_proj_le hΛ hP hκ hκΛ w
  have e1 : ‖(toLp 2 w : EuclideanSpace ℝ (TFace M))‖ ^ 2 = w ⬝ᵥ w := by
    rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
    exact Finset.sum_congr rfl fun f _ ↦ sq _
  have e2 : ‖(innerCurls M t).starProjection (toLp 2 w)‖ ^ 2 =
      w ⬝ᵥ projMat (innerCurls M t) *ᵥ w := by
    have h3 : (toLp 2 (projMat (innerCurls M t) *ᵥ w) : EuclideanSpace ℝ (TFace M)) =
        (innerCurls M t).starProjection (toLp 2 w) := projMat_mulVec (innerCurls M t) (toLp 2 w)
    have h4 := EuclideanSpace.inner_eq_star_dotProduct
      (toLp 2 (projMat (innerCurls M t) *ᵥ w) : EuclideanSpace ℝ (TFace M)) (toLp 2 w)
    rw [star_trivial] at h4
    rw [← real_inner_self_eq_norm_sq, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _), ← h3]
    exact h4
  rw [e1, e2] at h2
  have hκ0 : (0 : ℝ) < 315171 * κ := mul_pos (by norm_num) hκ
  have h5 : (315171 * κ)⁻¹ * (w ⬝ᵥ w) ≤ κ⁻¹ * (w ⬝ᵥ projMat (innerCurls M t) *ᵥ w) := by
    have h6 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hκ0.le)
    have e3 : (315171 * κ)⁻¹ * (315171 * (w ⬝ᵥ projMat (innerCurls M t) *ᵥ w)) =
        κ⁻¹ * (w ⬝ᵥ projMat (innerCurls M t) *ᵥ w) := by
      rw [mul_inv]
      ring
    rwa [e3] at h6
  linarith

end Floor

/-! ## Section 4. The tiles of the torus and the tilted free lattice field -/

section Tiles

variable {m l : ℕ} [NeZero m] [NeZero l]

theorem coreForm_zero (r : ℕ) : coreForm m l r 0 = coreProj (m * l) r := by
  unfold coreForm coreProj
  rw [centre_zero]

/-- The sum of the forms of the cores of all tiles is a projection when the cores do not meet. -/
theorem sum_coreForm_isStarProjection {r : ℕ} (hl : 2 * r < l) :
    IsStarProjection (∑ s, coreForm m l r s) := by
  classical
  have hne : ∀ s s' : Fin 4 → ZMod m, s ≠ s' → ∀ f, coreAt (m * l) r (centre m l s) f →
      ¬ coreAt (m * l) r (centre m l s') f := by
    rintro s s' hss f ⟨y, hy, -, hfy⟩ ⟨z, hz, -, hfz⟩
    refine hss (sub_eq_zero.mp (centre_eq_zero_of_near (y := y) (z := z) (l := l) ?_ (by omega)))
    have h1 : centre m l s = centre m l (s - s') + centre m l s' := by
      rw [← centre_add, sub_add_cancel]
    rw [hfy, h1] at hfz
    have h2 : centre m l s' + (centre m l (s - s') + red (m * l) y) =
        centre m l s' + red (m * l) z := by
      rw [← hfz]
      abel
    exact add_left_cancel h2
  exact isStarProjection_sum (A := coreForm m l r) (fun s ↦ setProj_isStarProjection _)
    (fun s s' hss ↦ setProj_mul_eq_zero (hne s s' hss)) Finset.univ

/-- **THE EXCESS VARIANCE OF THE FREE LATTICE FIELD WITH THE FIELD OF THE BOUNDARY.** In the
    setting of `excessVariance_free_ge_uniform` (the torus of the side `m * l` cut into the tiles
    of the side `l ≥ 4 r + 5`, the core of the radius `r ≥ 1`, the links of the box of the radius
    `3 r + 3` free, the tilt `a` with `|a| < β`, `μ = β - |a|`): at every boundary field `h` that
    is a curl, the excess variance is at least
    `|h on the core| ^ 2 / (315171 (β + |a|)) - (9216 β ^ 2 / μ ^ 4 + 18874368 β ^ 4 / μ ^ 6)`. -/
theorem excessVariance_free_ge_floor {r : ℕ} (hr : 1 ≤ r) (hl : 4 * r + 5 ≤ l) {β a μ : ℝ}
    (ha : |a| < β) (hμ : μ = β - |a|) {h : EuclideanSpace ℝ (TFace (m * l))}
    (hh : h ∈ allCurls (m * l)) (Λ : Matrix (TFace (m * l)) (TFace (m * l)) ℝ)
    (hΛ : Λ = β • (1 : Matrix (TFace (m * l)) (TFace (m * l)) ℝ) - a • ∑ s, coreForm m l r s) :
    (315171 * (β + |a|))⁻¹ *
          ((coreForm m l r 0 *ᵥ h.ofLp) ⬝ᵥ (coreForm m l r 0 *ᵥ h.ofLp)) -
        (9216 * (β ^ 2 / μ ^ 4) + 18874368 * (β ^ 4 / μ ^ 6)) ≤
      Var[quadObs (coreForm m l r 0);
          multivariateGaussian h (pinnedCov Λ (projMat (innerCurls (m * l) (3 * r + 3))))] -
        (Fintype.card (Fin 4 → ZMod m) : ℝ)⁻¹ *
          Var[quadObs (∑ s, coreForm m l r s);
            multivariateGaussian 0 (pinnedCov Λ (projMat (allCurls (m * l))))] := by
  have hS := sum_coreForm_isStarProjection (m := m) (l := l) (r := r) (by omega)
  have hμ0 : 0 < μ := hμ ▸ sub_pos.mpr ha
  have ha0 := abs_nonneg a
  have ha1 := le_abs_self a
  have hΛpd : Λ.PosDef := by
    rw [hΛ]
    exact tilt_posDef hS hμ0 (by rw [hμ]; linarith) (by rw [hμ]; linarith)
  have hκ : 0 < β + |a| := by linarith
  have hκΛ : ((β + |a|) • (1 : Matrix (TFace (m * l)) (TFace (m * l)) ℝ) - Λ).PosSemidef := by
    rw [hΛ]
    exact tilt_le hS β a
  have hlM : l ≤ m * l := Nat.le_mul_of_pos_left l (NeZero.pos m)
  have h1 := variance_pinned_ge_floor (M := m * l) (r := r) (t := 3 * r + 3) hr (by omega)
    (by omega) hΛpd hκ hκΛ hh
  have h2 := excessVariance_free_ge_uniform (m := m) (l := l) (r := r) hl ha hμ 0 Λ hΛ
  rw [← coreForm_zero (m := m) (l := l) r] at h1
  linarith

end Tiles

end

end Aperanton.VarianceOfTheCoreOfTheFreeLatticeFieldRisesWithTheBoundaryFieldOnTheCore4D
