/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CasimirShiftOfATiltedFieldFromTheTraceOfTheHarmonicPartOnTheCore
import Aperanton.InteriorEvaluationOfALatticeHarmonicTwoForm4D

/-!
# The excess variance of the free lattice field is bounded below at every side of the box

Namespace
`Aperanton.ExcessVarianceOfTheFreeLatticeFieldIsBoundedBelowAtEverySideOfTheBox4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file, without its probe and its forged claim for now. PROBE AND FORGED
CLAIM OWED: the probe (`#print axioms`) and the forged claim of this module were not run.

## What it binds

The Gaussian law `multivariateGaussian` of Mathlib; the observables `quadObs` of root 2305; the
covariance `pinnedCov` of root 2335 and the bound `neg_trace_le_excessVariance` of the module
`CasimirShiftOfATiltedFieldFromTheTraceOfTheHarmonicPartOnTheCore`; the integer lattice of root 705
with its field strength and Weitzenbock identity; the value of a discrete harmonic function inside
a box (`value`, root 1746).

## What it proves

1. `projMat`, `setProj`: the projection on a subspace and on a set of coordinates as matrices;
   `permMatrix_mul_projMat`: a permutation of the coordinates that keeps a subspace commutes with
   its projection.
2. `curlLin`, `inner_curlLin`: the curl of a link function on the torus of the side `M` and its
   adjoint, the divergence. `allCurls`: the fields of the lattice without boundary. `innerCurls`:
   the fields that are free when every link outside the box of the radius `t` is held.
3. `lap_eq_zero`: a curl orthogonal to `innerCurls` has components that are harmonic inside the
   box.
4. `value_le`, `harmonicPart_diag_le`: THE DIAGONAL OF THE HARMONIC PART INSIDE THE BOX: at a face
   with the base at most `r` from the centre, `r + 2 d + 1 ≤ t`, on a torus of a side above `4 d`,
   the diagonal entry of the projection on `allCurls` less the projection on `innerCurls` lies
   between `0` and `64 / d ^ 4`.
5. `trace_core_le`: the trace of that difference over the faces of the core of the radius `r` is
   at most `384 * ((2 r + 1) / d) ^ 4`.
6. `excessVariance_free_ge`: THE EXCESS VARIANCE OF THE FREE LATTICE FIELD IS BOUNDED BELOW AT EVERY
   SIDE OF THE BOX. The torus of the side `m * l` is cut into `m ^ 4` tiles of the side `l`; the
   field is the curl of a link function with the action `β / 2 * |F| ^ 2`, tilted by `a` times the
   sum over the tiles of `1 / 2 * |F| ^ 2` on their cores, `|a| < β`. At every boundary field the
   variance of the energy of the central core with the links outside the box held, less the
   variance for one tile of the sum of the energies of all cores, is at least
   `-(3 / 2 * β ^ 2 * e / μ ^ 4 + 1 / 2 * (β ^ 2 * e / μ ^ 3) ^ 2)` with `μ = β - |a|` and
   `e = 384 * ((2 r + 1) / d) ^ 4`.
7. `excessVariance_free_ge_uniform`: ONE CONSTANT FOR EVERY SIDE: for the core of any radius `r`,
   the box of the radius `3 r + 3` and tiles of a side at least `4 r + 5`, the bound is
   `-(9216 * β ^ 2 / μ ^ 4 + 18874368 * β ^ 4 / μ ^ 6)`. No power of `r` enters.

## The row

Root 2305 bounds the excess variance of a Gaussian vector by the Casimir shift of two given
covariances; roots 1747 and 1759 hold the harmonic projection of the curls of the integer lattice
and its entries inside a box. Here the field lives on the torus cut into tiles, the two covariances
are those of the tilted action on all curls and on the curls of the links of the box, and the
bound does not grow with the side.

## The constants

At `a = 0` the bound of statement 7 is `-18883584 / β ^ 2`; for `|a| ≤ β / 2` it is at least
`-1208107008 / β ^ 2`. The variance for one tile of the sum of the energies of the cores under the
free law is at most `3 * (2 r + 1) ^ 4 / β ^ 2` (desk: half the trace of the square of a product
of two projections, over at most `6 * (2 r + 1) ^ 4` faces); at `a = 0` the constant of statement
7 is the smaller of the two from `2 r + 1 ≥ 51` on. The factor `64` of statement 4 is that of root
1746; no statement asks the constants to be sharp: they hold no power of `r`.

## The controls

For `d` of the order one the bound `384 * ((2 r + 1) / d) ^ 4` of statement 5 grows as `r ^ 4`:
the box of the free links must hold a collar of a width of the order `r` about the core. On a
torus of a side at most `4 d` the box of the mean value of statement 4 meets itself and the sum
of the squares over it is not bounded by the norm.

## The field it works towards

The excess conditional variance of roots 2298, 2302 and 2314 for the free lattice field: the
reference law of the first conjunct of `CoverSpanningCutSetLayer2AHyp` (the premise `h2A` of
root 1594) and of the joint moment clause in the third premise of root 1594.

## The proofs

Statement 3: the adjoint of the curl is the divergence, and Weitzenbock's identity of root 705 for
the components read on the integer lattice through the classes of the sites. Statement 4: the
value of a discrete harmonic function at the centre of a box of the radius `2 d` (root 1746); the
diagonal entry is the square of the norm of the harmonic part of the unit field at the face.
Statement 6: the bound of the module before this one, with the cores as pairwise orthogonal
projections and the translations by the centres of the tiles as the symmetries.
-/

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls (Plane)
open Aperanton.FiniteCurlTestsOnTheIntegerLattice4D (faces faces_count face_mem)
open Aperanton.InteriorGradientOfADiscreteHarmonicFunctionInFourDimensions (value)
open Aperanton.TwoSpatialAveragesForTheWilsonShellEnergy4D (lap_translate)
open Aperanton.TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D (norm_add)
open Aperanton.ExcessVarianceOfAQuadraticObservableOfAGaussianVectorIsBoundedByTheCasimirShift
open Aperanton.GaussianFieldFromItsActionPinnedAtABoundaryAndTheCopiesOfAnObservable
open Aperanton.CasimirShiftOfATiltedFieldFromTheTraceOfTheHarmonicPartOnTheCore

namespace Aperanton.ExcessVarianceOfTheFreeLatticeFieldIsBoundedBelowAtEverySideOfTheBox4D

noncomputable section

/-! ## Section 1. The projection on a subspace and on a set of coordinates as matrices -/

section Projections

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of the orthogonal projection on a subspace. -/
def projMat (S : Submodule ℝ (EuclideanSpace ℝ ι)) : Matrix ι ι ℝ :=
  (toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm S.starProjection

theorem projMat_isStarProjection (S : Submodule ℝ (EuclideanSpace ℝ ι)) :
    IsStarProjection (projMat S) :=
  (isStarProjection_starProjection (U := S)).map (toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm

theorem projMat_mul_of_le {S S' : Submodule ℝ (EuclideanSpace ℝ ι)} (h : S ≤ S') :
    projMat S * projMat S' = projMat S := by
  rw [projMat, projMat, ← map_mul]
  exact congrArg _ (Submodule.starProjection_comp_starProjection_of_le h)

theorem projMat_mulVec (S : Submodule ℝ (EuclideanSpace ℝ ι)) (v : EuclideanSpace ℝ ι) :
    toLp 2 (projMat S *ᵥ v.ofLp) = S.starProjection v := by
  have h : toEuclideanCLM (n := ι) (𝕜 := ℝ) (projMat S) = S.starProjection :=
    (toEuclideanCLM (n := ι) (𝕜 := ℝ)).apply_symm_apply _
  rw [← h]
  rfl

theorem projMat_apply (S : Submodule ℝ (EuclideanSpace ℝ ι)) (i j : ι) :
    projMat S i j = S.starProjection (EuclideanSpace.single j 1) i := by
  rw [← projMat_mulVec]
  change _ = (projMat S *ᵥ Pi.single j 1) i
  rw [mulVec_single_one]
  rfl

/-- A permutation of the coordinates that maps the subspace into itself, with its inverse, commutes
    with the projection. -/
theorem permMatrix_mul_projMat {S : Submodule ℝ (EuclideanSpace ℝ ι)} (σ : Equiv.Perm ι)
    (h1 : ∀ v ∈ S, (toLp 2 (v.ofLp ∘ σ) : EuclideanSpace ℝ ι) ∈ S)
    (h2 : ∀ v ∈ S, (toLp 2 (v.ofLp ∘ σ.symm) : EuclideanSpace ℝ ι) ∈ S) :
    σ.permMatrix ℝ * projMat S = projMat S * σ.permMatrix ℝ := by
  have key : ∀ τ : Equiv.Perm ι, (∀ v ∈ S, (toLp 2 (v.ofLp ∘ τ) : EuclideanSpace ℝ ι) ∈ S) →
      projMat S * (τ.permMatrix ℝ * projMat S) = τ.permMatrix ℝ * projMat S := by
    intro τ hτ
    refine Matrix.ext_of_mulVec_single fun j ↦ ?_
    rw [← mulVec_mulVec]
    set w : ι → ℝ := (τ.permMatrix ℝ * projMat S) *ᵥ Pi.single j 1 with hw
    have h3 : (toLp 2 w : EuclideanSpace ℝ ι) ∈ S := by
      have h4 := hτ _ (Submodule.starProjection_apply_mem S (toLp 2 (Pi.single j (1 : ℝ))))
      rw [← projMat_mulVec] at h4
      have e : w = (projMat S *ᵥ Pi.single j 1) ∘ τ := by
        rw [hw, ← mulVec_mulVec, permMatrix_mulVec]
      rw [e]
      exact h4
    have h5 := projMat_mulVec S (toLp 2 w)
    rw [Submodule.starProjection_eq_self_iff.mpr h3] at h5
    exact congrArg ofLp h5
  have hP := proj_isHermitian (projMat_isStarProjection S)
  have h3 := key σ h1
  have h4 := congrArg conjTranspose (key σ⁻¹ h2)
  rw [conjTranspose_mul, conjTranspose_mul, hP.eq, conjTranspose_permMatrix, inv_inv,
    Matrix.mul_assoc] at h4
  rw [← h3, ← Matrix.mul_assoc]
  exact (Matrix.mul_assoc _ _ _).trans h4

variable (K K' : ι → Prop) [DecidablePred K] [DecidablePred K']

/-- The projection on the coordinates of a set. -/
def setProj : Matrix ι ι ℝ := diagonal fun i ↦ if K i then 1 else 0

theorem setProj_isStarProjection : IsStarProjection (setProj K) where
  isIdempotentElem := by
    change setProj K * setProj K = setProj K
    rw [setProj, diagonal_mul_diagonal]
    congr 1
    funext i
    split_ifs <;> norm_num
  isSelfAdjoint := by
    change (setProj K)ᴴ = setProj K
    rw [setProj, diagonal_conjTranspose]
    congr 1

variable {K K'}

theorem setProj_mul_eq_zero (h : ∀ i, K i → ¬ K' i) : setProj K * setProj K' = 0 := by
  rw [setProj, setProj, diagonal_mul_diagonal, ← diagonal_zero]
  congr 1
  funext i
  by_cases hi : K i
  · rw [ite_eq_right (h i hi), mul_zero]
  · rw [ite_eq_right hi, zero_mul]

theorem trace_setProj_mul (M : Matrix ι ι ℝ) :
    (setProj K * M).trace = ∑ i, if K i then M i i else 0 := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diag_apply, setProj, diagonal_mul]
  split_ifs
  · rw [one_mul]
  · rw [zero_mul]

/-- If every vector of the subspace vanishes on the set, the product of the projections is `0`. -/
theorem projMat_mul_setProj {S : Submodule ℝ (EuclideanSpace ℝ ι)}
    (h : ∀ v ∈ S, ∀ i, K i → v i = 0) : projMat S * setProj K = 0 := by
  have h1 : setProj K * projMat S = 0 := by
    ext i j
    rw [setProj, diagonal_mul, Matrix.zero_apply]
    split_ifs with hi
    · rw [one_mul, projMat_apply]
      exact h _ (Submodule.starProjection_apply_mem S _) i hi
    · rw [zero_mul]
  have h2 := congrArg conjTranspose h1
  rwa [conjTranspose_mul, (proj_isHermitian (projMat_isStarProjection S)).eq,
    (proj_isHermitian (setProj_isStarProjection K)).eq, conjTranspose_zero] at h2

theorem permMatrix_conj_setProj (σ : Equiv.Perm ι) (h : ∀ i, K' i ↔ K (σ.symm i)) :
    setProj K' = (σ.permMatrix ℝ)ᵀ * setProj K * σ.permMatrix ℝ := by
  rw [transpose_permMatrix, Matrix.mul_assoc]
  change _ = σ⁻¹.toPEquiv.toMatrix * (setProj K * σ.toPEquiv.toMatrix)
  rw [PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul, submatrix_submatrix]
  change _ = (setProj K).submatrix σ.symm σ.symm
  rw [setProj, setProj, submatrix_diagonal_equiv]
  congr 1
  funext i
  exact if_congr (h i) rfl rfl

end Projections

/-! ## Section 2. Curls on the torus and their divergence -/

/-- The sites of the torus of the side `M`. -/
abbrev TSite (M : ℕ) := Fin 4 → ZMod M

/-- The faces of the torus: a site and a plane. -/
abbrev TFace (M : ℕ) := TSite M × Plane

/-- The class of a site of the integer lattice on the torus. -/
def red (M : ℕ) (y : SiteZ4) : TSite M := fun i ↦ (y i : ZMod M)

theorem red_add (M : ℕ) (x y : SiteZ4) : red M (x + y) = red M x + red M y := by
  funext i
  exact Int.cast_add _ _

theorem red_shift (M : ℕ) (y : SiteZ4) (i : Fin 4) :
    red M (shiftZ4 y i) = red M y + Pi.single i 1 := by
  funext j
  rw [Pi.add_apply, Pi.single_apply]
  simp only [red, shiftZ4, Int.cast_add]
  split_ifs <;> simp

theorem red_unshift (M : ℕ) (y : SiteZ4) (i : Fin 4) :
    red M (unshiftZ4 y i) = red M y - Pi.single i 1 := by
  funext j
  rw [Pi.sub_apply, Pi.single_apply]
  simp only [red, unshiftZ4, Int.cast_sub]
  split_ifs <;> simp

/-- Two sites of the lattice of one class, at a distance under the side, are equal. -/
theorem red_inj {M s : ℕ} (hs : s < M) {x y : SiteZ4} (h : red M x = red M y)
    (hxy : ∀ i, (x i - y i).natAbs ≤ s) : x = y := by
  funext i
  have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub (x i) (y i) M).mp (congrFun h i)
  have h2 : y i - x i = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd h1 ?_
    have h3 := hxy i
    rw [abs_lt]
    omega
  omega

section Curl

variable {M : ℕ}

/-- **THE CURL OF A LINK FUNCTION ON THE TORUS.** -/
def curlLin (M : ℕ) : (TSite M → Fin 4 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (TFace M) where
  toFun A := toLp 2 fun f ↦
    (A (f.1 + Pi.single f.2.1.1 1) f.2.1.2 - A f.1 f.2.1.2) -
      (A (f.1 + Pi.single f.2.1.2 1) f.2.1.1 - A f.1 f.2.1.1)
  map_add' A B := by
    ext f
    simp only [Pi.add_apply, PiLp.add_apply]
    ring
  map_smul' c A := by
    ext f
    simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem curlLin_apply (A : TSite M → Fin 4 → ℝ) (f : TFace M) :
    curlLin M A f = (A (f.1 + Pi.single f.2.1.1 1) f.2.1.2 - A f.1 f.2.1.2) -
      (A (f.1 + Pi.single f.2.1.2 1) f.2.1.1 - A f.1 f.2.1.1) := rfl

/-- The skew components of a function of the faces. -/
def skewComp (F : TFace M → ℝ) (i j : Fin 4) (x : TSite M) : ℝ :=
  if h : i < j then F (x, ⟨(i, j), h⟩) else if h : j < i then -F (x, ⟨(j, i), h⟩) else 0

theorem skewComp_plane (F : TFace M → ℝ) (p : Plane) (x : TSite M) :
    skewComp F p.1.1 p.1.2 x = F (x, p) := dite_eq_left p.2

theorem skewComp_skew (F : TFace M → ℝ) (i j : Fin 4) (x : TSite M) :
    skewComp F j i x = -skewComp F i j x := by
  rcases lt_trichotomy i j with h | h | h
  · rw [skewComp, skewComp, dite_eq_right h.not_gt, dite_eq_left h, dite_eq_left h]
  · subst h
    rw [skewComp, dite_eq_right (lt_irrefl i), dite_eq_right (lt_irrefl i), neg_zero]
  · rw [skewComp, skewComp, dite_eq_left h, dite_eq_right h.not_gt, dite_eq_left h, neg_neg]

/-- The components of a curl, read on the integer lattice, are the field strength of the potential
    read there. -/
theorem skewComp_curlLin (A : TSite M → Fin 4 → ℝ) :
    (fun i j y ↦ skewComp (curlLin M A).ofLp i j (red M y)) =
      fieldStrengthZ4 fun y j ↦ A (red M y) j := by
  have h1 : ∀ (i j : Fin 4) (_ : i < j) (y : SiteZ4),
      skewComp (curlLin M A).ofLp i j (red M y) =
        fieldStrengthZ4 (fun y j ↦ A (red M y) j) i j y := by
    intro i j h y
    rw [skewComp, dite_eq_left h]
    change curlLin M A (red M y, ⟨(i, j), h⟩) = _
    rw [curlLin_apply]
    simp only [fieldStrengthZ4, fwdDiffZ4, red_shift]
  funext i j y
  rcases lt_trichotomy i j with h | h | h
  · exact h1 i j h y
  · subst h
    rw [skewComp, dite_eq_right (lt_irrefl i), dite_eq_right (lt_irrefl i)]
    simp only [fieldStrengthZ4, sub_self]
  · rw [skewComp_skew, h1 j i h y, (bianchi_fieldStrengthZ4 _ i j i y).1]

/-- A sum over the planes of a skew function against the skew part of any function. -/
theorem sum_plane_skew {c : Fin 4 → Fin 4 → ℝ} (hc : ∀ i j, c j i = -c i j)
    (D : Fin 4 → Fin 4 → ℝ) :
    ∑ p : Plane, (D p.1.1 p.1.2 - D p.1.2 p.1.1) * c p.1.1 p.1.2 =
      ∑ i, ∑ j, D i j * c i j := by
  have h1 : ∑ p : Plane, (D p.1.1 p.1.2 - D p.1.2 p.1.1) * c p.1.1 p.1.2 =
      ∑ q ∈ Finset.univ.filter (fun q : Fin 4 × Fin 4 ↦ q.1 < q.2),
        (D q.1 q.2 - D q.2 q.1) * c q.1 q.2 :=
    (Finset.sum_subtype _ (fun q ↦ by
      rw [Finset.mem_filter]
      exact and_iff_right (Finset.mem_univ q))
      fun q : Fin 4 × Fin 4 ↦ (D q.1 q.2 - D q.2 q.1) * c q.1 q.2).symm
  have h0 : ∀ i, c i i = 0 := fun i ↦ by linarith [hc i i]
  rw [h1, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four]
  have l01 : (0 : Fin 4) < 1 := by decide
  have l02 : (0 : Fin 4) < 2 := by decide
  have l03 : (0 : Fin 4) < 3 := by decide
  have l12 : (1 : Fin 4) < 2 := by decide
  have l13 : (1 : Fin 4) < 3 := by decide
  have l23 : (2 : Fin 4) < 3 := by decide
  simp only [l01, l02, l03, l12, l13, l23, l01.not_gt, l02.not_gt, l03.not_gt, l12.not_gt,
    l13.not_gt, l23.not_gt, lt_irrefl, ite_true, ite_false, h0, hc 0 1, hc 0 2, hc 0 3, hc 1 2,
    hc 1 3, hc 2 3]
  ring

variable [NeZero M]

/-- **THE DIVERGENCE IS THE ADJOINT OF THE CURL.** -/
theorem inner_curlLin (F : EuclideanSpace ℝ (TFace M)) (A : TSite M → Fin 4 → ℝ) :
    ⟪curlLin M A, F⟫ = ∑ x, ∑ j, A x j *
      ∑ i, (skewComp F.ofLp i j (x - Pi.single i 1) - skewComp F.ofLp i j x) := by
  have h1 : ⟪curlLin M A, F⟫ = ∑ x : TSite M, ∑ i, ∑ j,
      (A (x + Pi.single i 1) j - A x j) * skewComp F.ofLp i j x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have e := sum_plane_skew (fun i j ↦ skewComp_skew F.ofLp i j x)
      fun i j ↦ A (x + Pi.single i 1) j - A x j
    refine Eq.trans (Finset.sum_congr rfl fun p _ ↦ ?_) e
    change F.ofLp (x, p) * (curlLin M A).ofLp (x, p) =
      ((A (x + Pi.single p.1.1 1) p.1.2 - A x p.1.2) -
        (A (x + Pi.single p.1.2 1) p.1.1 - A x p.1.1)) * skewComp F.ofLp p.1.1 p.1.2 x
    rw [skewComp_plane, curlLin_apply]
    exact mul_comm _ _
  have h2 : ∀ i j, ∑ x : TSite M, A (x + Pi.single i 1) j * skewComp F.ofLp i j x =
      ∑ x : TSite M, A x j * skewComp F.ofLp i j (x - Pi.single i 1) := by
    intro i j
    have e := Equiv.sum_comp (Equiv.addRight (Pi.single i (1 : ZMod M)))
      fun x : TSite M ↦ A x j * skewComp F.ofLp i j (x - Pi.single i 1)
    refine Eq.trans (Finset.sum_congr rfl fun x _ ↦ ?_) e
    change A (x + Pi.single i 1) j * skewComp F.ofLp i j x =
      A (x + Pi.single i 1) j * skewComp F.ofLp i j (x + Pi.single i 1 - Pi.single i 1)
    rw [add_sub_cancel_right]
  calc ⟪curlLin M A, F⟫
      = ∑ i, ∑ j, ∑ x : TSite M,
          (A (x + Pi.single i 1) j - A x j) * skewComp F.ofLp i j x := by
        rw [h1, Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ x : TSite M,
          A x j * (skewComp F.ofLp i j (x - Pi.single i 1) - skewComp F.ofLp i j x) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
        rw [h2 i j]
    _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm]
        exact Finset.sum_comm

/-! ## Section 3. The harmonic part and the estimate inside the box -/

/-- The link functions on the links whose base lies in the box of the radius `t`. -/
def innerPot (M t : ℕ) : Submodule ℝ (TSite M → Fin 4 → ℝ) where
  carrier := {A | ∀ x, (∀ y : SiteZ4, infNormZ4 y ≤ t → red M y ≠ x) → ∀ j, A x j = 0}
  add_mem' := fun {A B} hA hB x hx j ↦ by
    rw [Pi.add_apply, Pi.add_apply, hA x hx j, hB x hx j, add_zero]
  zero_mem' := fun _ _ _ ↦ rfl
  smul_mem' := fun c A hA x hx j ↦ by
    rw [Pi.smul_apply, Pi.smul_apply, hA x hx j, smul_zero]

omit [NeZero M] in
/-- **THE CURLS ON THE TORUS**: the fields of the lattice without its boundary. -/
def allCurls (M : ℕ) : Submodule ℝ (EuclideanSpace ℝ (TFace M)) := LinearMap.range (curlLin M)

omit [NeZero M] in
/-- **THE CURLS OF THE LINKS OF THE BOX**: the fields that are free when every link outside the box
    is held. -/
def innerCurls (M t : ℕ) : Submodule ℝ (EuclideanSpace ℝ (TFace M)) :=
  (innerPot M t).map (curlLin M)

omit [NeZero M] in
theorem innerCurls_le (t : ℕ) : innerCurls M t ≤ allCurls M := by
  rintro _ ⟨A, -, rfl⟩
  exact LinearMap.mem_range_self _ A

variable {t : ℕ} {F : EuclideanSpace ℝ (TFace M)}

/-- A field orthogonal to the curls of the links of the box has no divergence at these links. -/
theorem coDeriv_eq_zero (hF : ∀ G ∈ innerCurls M t, ⟪G, F⟫ = 0) {y : SiteZ4}
    (hy : infNormZ4 y ≤ t) (j : Fin 4) :
    coDerivZ4 (fun i j y ↦ skewComp F.ofLp i j (red M y)) j y = 0 := by
  classical
  set A : TSite M → Fin 4 → ℝ := fun x k ↦ if x = red M y ∧ k = j then 1 else 0 with hA
  have h1 : A ∈ innerPot M t := fun x hx k ↦ by
    have hne : ¬ (x = red M y ∧ k = j) := fun h ↦ hx y hy h.1.symm
    exact ite_eq_right hne
  have h2 := hF _ ⟨A, h1, rfl⟩
  rw [inner_curlLin, Finset.sum_eq_single (red M y), Finset.sum_eq_single j] at h2
  · have h3 : A (red M y) j = 1 := ite_eq_left ⟨rfl, rfl⟩
    rw [h3, one_mul] at h2
    rw [coDerivZ4, ← Finset.sum_neg_distrib, ← h2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [bwdDiffZ4, red_unshift]
    ring
  · intro k _ hk
    have h3 : A (red M y) k = 0 := ite_eq_right fun h ↦ hk h.2
    rw [h3, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h
  · intro x _ hx
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have h3 : A x k = 0 := ite_eq_right fun h ↦ hx h.1
    rw [h3, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- **THE COMPONENTS OF THE HARMONIC PART ARE HARMONIC INSIDE THE BOX.** -/
theorem lap_eq_zero (hF : F ∈ allCurls M) (hF' : ∀ G ∈ innerCurls M t, ⟪G, F⟫ = 0)
    {y : SiteZ4} (hy : infNormZ4 y + 1 ≤ t) (i j : Fin 4) :
    lapZ4 (fun y ↦ skewComp F.ofLp i j (red M y)) y = 0 := by
  obtain ⟨A, rfl⟩ := hF
  have hd := fun (z : SiteZ4) (hz : infNormZ4 z ≤ t) (k : Fin 4) ↦ coDeriv_eq_zero hF' hz k
  rw [skewComp_curlLin] at hd
  have hs : ∀ k, infNormZ4 (shiftZ4 y k) ≤ t := fun k ↦ (infNormZ4_shift_le y k).1.trans hy
  have hy' : infNormZ4 y ≤ t := (Nat.le_succ _).trans hy
  have hb := fun κ z ↦ (bianchi_fieldStrengthZ4 (fun y j ↦ A (red M y) j) κ i j z).2
  have h := weitzenbock_skewTwoFormZ4 (fieldStrengthZ4 fun y j ↦ A (red M y) j)
    (fun a b z ↦ (bianchi_fieldStrengthZ4 _ a a b z).1) i j y
  have e : (fun y ↦ skewComp (curlLin M A).ofLp i j (red M y)) =
      fieldStrengthZ4 (fun y j ↦ A (red M y) j) i j :=
    congrFun (congrFun (skewComp_curlLin A) i) j
  rw [e]
  simpa only [fwdDiffZ4, bwdDiffZ4, hd y hy', hd _ (hs i), hd _ (hs j), hb, sub_self,
    Finset.sum_const_zero, neg_eq_zero] using h

/-- **THE VALUE INSIDE THE BOX.** At a face with the base at most `r` from the centre, `d` the width
    left to the boundary, the square of a harmonic field is at most `64 / d ^ 4` times the square of
    its norm, at every side of the torus. -/
theorem value_le {d r : ℕ} (hd : 1 ≤ d) (hr : r + 2 * d + 1 ≤ t) (hM : 4 * d < M)
    (hF : F ∈ allCurls M) (hF' : ∀ G ∈ innerCurls M t, ⟪G, F⟫ = 0) {x : SiteZ4}
    (hx : infNormZ4 x ≤ r) (q : Plane) :
    (d : ℝ) ^ 4 * F (red M x, q) ^ 2 ≤ 64 * ‖F‖ ^ 2 := by
  set f : SiteZ4 → ℝ := fun y ↦ skewComp F.ofLp q.1.1 q.1.2 (red M (x + y)) with hf
  have hl : ∀ y ∈ boxZ4 (2 * d), lapZ4 f y = 0 := by
    intro y hy
    have h1 := (mem_boxZ4_iff _ _).mp hy
    have h2 := norm_add x y
    rw [hf, lap_translate fun z ↦ skewComp F.ofLp q.1.1 q.1.2 (red M z)]
    exact lap_eq_zero hF hF' (by omega) _ _
  have h1 := value hd hl
  have h2 : f 0 = F (red M x, q) := by
    rw [hf]
    change skewComp F.ofLp q.1.1 q.1.2 (red M (x + 0)) = _
    rw [add_zero, skewComp_plane]
  have h3 : ∑ y ∈ boxZ4 (2 * d), f y ^ 2 ≤ ‖F‖ ^ 2 := by
    have hinj : Set.InjOn (fun y : SiteZ4 ↦ ((red M (x + y), q) : TFace M))
        (boxZ4 (2 * d) : Set SiteZ4) := by
      intro y hy z hz hyz
      have h4 := (mem_boxZ4_iff _ _).mp hy
      have h5 := (mem_boxZ4_iff _ _).mp hz
      have h6 : red M (x + y) = red M (x + z) := congrArg Prod.fst hyz
      refine add_left_cancel (red_inj hM h6 fun i ↦ ?_)
      have h7 : (y i).natAbs ≤ infNormZ4 y :=
        Finset.le_sup (f := fun k : Fin 4 ↦ (y k).natAbs) (Finset.mem_univ i)
      have h8 : (z i).natAbs ≤ infNormZ4 z :=
        Finset.le_sup (f := fun k : Fin 4 ↦ (z k).natAbs) (Finset.mem_univ i)
      rw [Pi.add_apply, Pi.add_apply]
      omega
    calc ∑ y ∈ boxZ4 (2 * d), f y ^ 2
        = ∑ y ∈ boxZ4 (2 * d), F ((red M (x + y), q) : TFace M) ^ 2 :=
          Finset.sum_congr rfl fun y _ ↦ by rw [hf]; exact congrArg (· ^ 2) (skewComp_plane _ q _)
      _ = ∑ g ∈ (boxZ4 (2 * d)).image fun y ↦ ((red M (x + y), q) : TFace M), F g ^ 2 :=
          (Finset.sum_image (f := fun g ↦ F g ^ 2) hinj).symm
      _ ≤ ∑ g, F g ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ sq_nonneg _
      _ = ‖F‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq F).symm
  rw [h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))

/-- **THE DIAGONAL OF THE HARMONIC PART INSIDE THE BOX.** -/
theorem harmonicPart_diag_le {d r : ℕ} (hd : 1 ≤ d) (hr : r + 2 * d + 1 ≤ t) (hM : 4 * d < M)
    {x : SiteZ4} (hx : infNormZ4 x ≤ r) (q : Plane) :
    0 ≤ (projMat (allCurls M) - projMat (innerCurls M t)) (red M x, q) (red M x, q) ∧
      (projMat (allCurls M) - projMat (innerCurls M t)) (red M x, q) (red M x, q) ≤
        64 / (d : ℝ) ^ 4 := by
  classical
  set e : EuclideanSpace ℝ (TFace M) := EuclideanSpace.single (red M x, q) 1 with he
  set G := (allCurls M).starProjection e - (innerCurls M t).starProjection e with hG
  have h1 : (projMat (allCurls M) - projMat (innerCurls M t)) (red M x, q) (red M x, q) =
      G (red M x, q) := by
    rw [Matrix.sub_apply, projMat_apply, projMat_apply]
    rfl
  have hG1 : G ∈ allCurls M := Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ e)
    (innerCurls_le t (Submodule.starProjection_apply_mem _ e))
  have hG2 : ∀ H ∈ innerCurls M t, ⟪H, G⟫ = 0 := by
    intro H hH
    have h2 := Submodule.starProjection_inner_eq_zero (K := allCurls M) e H (innerCurls_le t hH)
    have h3 := Submodule.starProjection_inner_eq_zero (K := innerCurls M t) e H hH
    rw [real_inner_comm, hG]
    rw [inner_sub_left] at h2 h3 ⊢
    linarith
  have h2 : G (red M x, q) = ‖G‖ ^ 2 := by
    have h3 : ⟪e, G⟫ = G (red M x, q) := by
      rw [he, EuclideanSpace.inner_single_left]
      simp
    have h4 := Submodule.starProjection_inner_eq_zero (K := allCurls M) e G hG1
    have h5 : ⟪(innerCurls M t).starProjection e, G⟫ = 0 :=
      hG2 _ (Submodule.starProjection_apply_mem _ e)
    have h6 : ⟪G, G⟫ = ⟪(allCurls M).starProjection e, G⟫ -
        ⟪(innerCurls M t).starProjection e, G⟫ := by
      conv_lhs => rw [hG]
      rw [inner_sub_left]
    rw [inner_sub_left] at h4
    rw [← h3, ← real_inner_self_eq_norm_sq]
    linarith
  have h3 := value_le hd hr hM hG1 hG2 hx q
  rw [h1]
  refine ⟨h2 ▸ sq_nonneg _, ?_⟩
  have hd0 : (0 : ℝ) < (d : ℝ) ^ 4 := by positivity
  rw [le_div_iff₀ hd0]
  rcases eq_or_lt_of_le (sq_nonneg ‖G‖) with h4 | h4
  · rw [h2, ← h4, zero_mul]
    norm_num
  · rw [h2] at h3 ⊢
    refine le_of_mul_le_mul_right ?_ h4
    calc ‖G‖ ^ 2 * (d : ℝ) ^ 4 * ‖G‖ ^ 2 = (d : ℝ) ^ 4 * (‖G‖ ^ 2) ^ 2 := by ring
      _ ≤ 64 * ‖G‖ ^ 2 := h3

end Curl

/-! ## Section 4. The tiles and their cores -/

section Tiles

/-- The faces with all corners in the box of the radius `r` about the site `c`. -/
def coreAt (M r : ℕ) (c : TSite M) (f : TFace M) : Prop :=
  ∃ y : SiteZ4, infNormZ4 y ≤ r ∧ infNormZ4 (shiftZ4 (shiftZ4 y f.2.1.1) f.2.1.2) ≤ r ∧
    f.1 = c + red M y

/-- The centre of a tile of the side `l` on the torus of the side `m * l`. -/
def centre (m l : ℕ) (s : Fin 4 → ZMod m) : TSite (m * l) :=
  red (m * l) fun i ↦ (l : ℤ) * ((s i).val : ℤ)

/-- The translation of the faces by a site. -/
def translate {M : ℕ} (c : TSite M) : Equiv.Perm (TFace M) :=
  (Equiv.addRight c).prodCongr (Equiv.refl _)

variable {m l : ℕ} [NeZero m]

theorem centre_add (s s' : Fin 4 → ZMod m) :
    centre m l (s + s') = centre m l s + centre m l s' := by
  rw [centre, centre, centre, ← red_add]
  funext i
  refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr ?_
  have h1 : (m : ℤ) ∣ ((s i).val : ℤ) + ((s' i).val : ℤ) - (((s + s') i).val : ℤ) := by
    refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp ?_
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rfl
  obtain ⟨k, hk⟩ := h1
  refine ⟨k, ?_⟩
  change (l : ℤ) * ((s i).val : ℤ) + (l : ℤ) * ((s' i).val : ℤ) -
    (l : ℤ) * (((s + s') i).val : ℤ) = _
  push_cast
  linear_combination (l : ℤ) * hk

omit [NeZero m] in
theorem centre_zero : centre m l 0 = 0 := by
  funext i
  simp [centre, red]

/-- The boxes about the centres of two different tiles do not meet. -/
theorem centre_eq_zero_of_near {s : Fin 4 → ZMod m} {y z : SiteZ4}
    (h : centre m l s + red (m * l) y = red (m * l) z) (hl : infNormZ4 y + infNormZ4 z < l) :
    s = 0 := by
  rw [centre, ← red_add] at h
  funext i
  have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrFun h i)
  have hy : (y i).natAbs ≤ infNormZ4 y :=
    Finset.le_sup (f := fun k : Fin 4 ↦ (y k).natAbs) (Finset.mem_univ i)
  have hz : (z i).natAbs ≤ infNormZ4 z :=
    Finset.le_sup (f := fun k : Fin 4 ↦ (z k).natAbs) (Finset.mem_univ i)
  have h2 : (((m * l : ℕ) : ℤ)) ∣ z i - ((l : ℤ) * ((s i).val : ℤ) + y i) := h1
  have hl0 : 0 < l := by omega
  have h3 : z i - y i = 0 := by
    have h4 : (l : ℤ) ∣ z i - y i := by
      have h5 : (l : ℤ) ∣ z i - ((l : ℤ) * ((s i).val : ℤ) + y i) :=
        (Dvd.intro_left (m : ℤ) (by push_cast; ring)).trans h2
      have h6 := h5.add (Dvd.intro ((s i).val : ℤ) rfl : (l : ℤ) ∣ (l : ℤ) * ((s i).val : ℤ))
      have e : z i - ((l : ℤ) * ((s i).val : ℤ) + y i) + (l : ℤ) * ((s i).val : ℤ) =
          z i - y i := by ring
      rwa [e] at h6
    refine Int.eq_zero_of_abs_lt_dvd h4 ?_
    rw [abs_lt]
    omega
  have h7 : ((m * l : ℕ) : ℤ) ∣ (l : ℤ) * ((s i).val : ℤ) := by
    have e : z i - ((l : ℤ) * ((s i).val : ℤ) + y i) = -((l : ℤ) * ((s i).val : ℤ)) := by
      linear_combination h3
    rw [e] at h2
    exact (dvd_neg.mp h2)
  have h8 : m ∣ (s i).val := by
    have h9 : m * l ∣ l * (s i).val := by exact_mod_cast h7
    rw [mul_comm m l] at h9
    exact Nat.dvd_of_mul_dvd_mul_left hl0 h9
  have h10 : (s i).val = 0 := Nat.eq_zero_of_dvd_of_lt h8 (ZMod.val_lt _)
  exact (ZMod.val_eq_zero _).mp h10

theorem coreAt_centre_add {r : ℕ} (s s' : Fin 4 → ZMod m) (f : TFace (m * l)) :
    coreAt (m * l) r (centre m l (s + s')) f ↔
      coreAt (m * l) r (centre m l s) ((translate (centre m l s')).symm f) := by
  have e : ((translate (centre m l s')).symm f).1 = f.1 - centre m l s' := by
    change f.1 + -centre m l s' = _
    rw [sub_eq_add_neg]
  unfold coreAt
  rw [e, centre_add]
  refine exists_congr fun y ↦ and_congr_right fun _ ↦ and_congr Iff.rfl ?_
  rw [sub_eq_iff_eq_add]
  constructor <;> intro h
  · rw [h]; abel
  · rw [h]; abel

/-- The number of the faces of a core, against a constant. -/
theorem sum_coreAt_le {M r : ℕ} [NeZero M] (c : TSite M) [DecidablePred (coreAt M r c)]
    {u : TFace M → ℝ} {b : ℝ} (hb : 0 ≤ b) (hu : ∀ f, coreAt M r c f → u f ≤ b) :
    ∑ f, (if coreAt M r c f then u f else 0) ≤ ((2 * r + 1) ^ 4 * 6 : ℕ) * b := by
  classical
  have h1 : Finset.univ.filter (coreAt M r c) ⊆
      (faces r).image fun p ↦ ((c + red M p.1, p.2) : TFace M) := by
    intro f hf
    obtain ⟨y, hy, -, hfy⟩ := (Finset.mem_filter.mp hf).2
    exact Finset.mem_image.mpr ⟨(y, f.2), face_mem.mpr hy, Prod.ext hfy.symm rfl⟩
  rw [← Finset.sum_filter]
  calc ∑ f ∈ Finset.univ.filter (coreAt M r c), u f
      ≤ ∑ _f ∈ Finset.univ.filter (coreAt M r c), b :=
        Finset.sum_le_sum fun f hf ↦ hu f (Finset.mem_filter.mp hf).2
    _ = ((Finset.univ.filter (coreAt M r c)).card : ℝ) * b := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * r + 1) ^ 4 * 6 : ℕ) * b := by
        refine mul_le_mul_of_nonneg_right ?_ hb
        exact_mod_cast ((Finset.card_le_card h1).trans Finset.card_image_le).trans_eq
          (faces_count r)

theorem translate_curl {M : ℕ} (c : TSite M) (v : EuclideanSpace ℝ (TFace M))
    (hv : v ∈ allCurls M) :
    (toLp 2 (v.ofLp ∘ translate c) : EuclideanSpace ℝ (TFace M)) ∈ allCurls M := by
  obtain ⟨A, rfl⟩ := hv
  refine ⟨fun x j ↦ A (x + c) j, ?_⟩
  ext f
  change curlLin M (fun x j ↦ A (x + c) j) f = curlLin M A (f.1 + c, f.2)
  rw [curlLin_apply, curlLin_apply]
  simp only [add_right_comm]

theorem translate_symm {M : ℕ} (c : TSite M) : (translate c).symm = translate (-c) := by
  ext f
  · rfl
  · rfl
  · rfl

end Tiles

/-! ## Section 5. The excess variance of the free lattice field -/

section Main

variable {m l : ℕ} [NeZero m] [NeZero l]

/-- The square of the field on the core of the tile `s`: the matrix of the observable
    `1 / 2 * ∑ (F f) ^ 2` over the faces of the core. -/
def coreForm (m l r : ℕ) [NeZero m] [NeZero l] (s : Fin 4 → ZMod m) :
    Matrix (TFace (m * l)) (TFace (m * l)) ℝ :=
  haveI := Classical.decPred (coreAt (m * l) r (centre m l s))
  setProj (coreAt (m * l) r (centre m l s))

/-- **THE TRACE OF THE HARMONIC PART ON THE CORE DOES NOT GROW WITH THE SIDE.** -/
theorem trace_core_le {r d t : ℕ} (hd : 1 ≤ d) (hr : r + 2 * d + 1 ≤ t)
    (hM : 4 * d < m * l) :
    (coreForm m l r 0 * (projMat (allCurls (m * l)) - projMat (innerCurls (m * l) t))).trace ≤
      ((2 * r + 1) ^ 4 * 6 : ℕ) * (64 / (d : ℝ) ^ 4) := by
  classical
  have h0 : centre m l 0 = 0 := centre_zero
  unfold coreForm
  rw [trace_setProj_mul]
  refine sum_coreAt_le _ (by positivity) fun f hf ↦ ?_
  obtain ⟨y, hy, -, hfy⟩ := hf
  rw [h0, zero_add] at hfy
  have e : f = (red (m * l) y, f.2) := Prod.ext hfy rfl
  rw [e]
  exact (harmonicPart_diag_le hd hr hM hy f.2).2

/-- **THE EXCESS VARIANCE OF THE FREE LATTICE FIELD IS BOUNDED BELOW AT EVERY SIDE OF THE BOX.**
    The torus of the side `m * l` is cut into the tiles of the side `l`. The core of a tile is the
    set of the faces with all corners in the box of the radius `r` about its centre; the box of the
    radius `t` about the centre of the central tile holds the free links; `r + 2 d + 1 ≤ t` with
    `1 ≤ d`, `4 d < l` and `r + t + 1 < l`. The field is the curl of a link function with the action
    `β / 2 * |F| ^ 2`, tilted by `a` times the sum over the tiles of `1 / 2 * |F| ^ 2` on their
    cores, `|a| < β`. For every boundary field `h`: the variance of the energy of the central core
    with the links outside the box held, less the variance for one tile of the sum of the energies
    of all cores on the torus, is at least
    `-(3 / 2 * β ^ 2 * e / μ ^ 4 + 1 / 2 * (β ^ 2 * e / μ ^ 3) ^ 2)`, with `μ = β - |a|` and
    `e = 384 * ((2 r + 1) / d) ^ 4`. -/
theorem excessVariance_free_ge {r d t : ℕ} (hd : 1 ≤ d) (hr : r + 2 * d + 1 ≤ t)
    (hd4 : 4 * d < l) (hl : r + t + 1 < l) {β a μ : ℝ} (ha : |a| < β) (hμ : μ = β - |a|)
    (h : EuclideanSpace ℝ (TFace (m * l)))
    (Λ : Matrix (TFace (m * l)) (TFace (m * l)) ℝ)
    (hΛ : Λ = β • (1 : Matrix (TFace (m * l)) (TFace (m * l)) ℝ) - a • ∑ s, coreForm m l r s) :
    -(3 / 2 * (β ^ 2 * (384 * ((2 * r + 1) / d : ℝ) ^ 4) / μ ^ 4) +
        1 / 2 * (β ^ 2 * (384 * ((2 * r + 1) / d : ℝ) ^ 4) / μ ^ 3) ^ 2) ≤
      Var[quadObs (coreForm m l r 0);
          multivariateGaussian h (pinnedCov Λ (projMat (innerCurls (m * l) t)))] -
        (Fintype.card (Fin 4 → ZMod m) : ℝ)⁻¹ *
          Var[quadObs (∑ s, coreForm m l r s);
            multivariateGaussian 0 (pinnedCov Λ (projMat (allCurls (m * l))))] := by
  classical
  have hlM : l ≤ m * l := Nat.le_mul_of_pos_left l (NeZero.pos m)
  have he := trace_core_le (m := m) (l := l) hd hr (by omega)
  have e1 : (((2 * r + 1) ^ 4 * 6 : ℕ) : ℝ) * (64 / (d : ℝ) ^ 4) =
      384 * ((2 * r + 1) / d : ℝ) ^ 4 := by
    push_cast
    rw [div_pow]
    ring
  rw [e1] at he
  -- the cores of different tiles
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
  -- the links of the box do not reach the cores of the other tiles
  have hout : ∀ s : Fin 4 → ZMod m, s ≠ 0 →
      projMat (innerCurls (m * l) t) * coreForm m l r s = 0 := by
    intro s hs
    refine projMat_mul_setProj ?_
    rintro _ ⟨A, hA, rfl⟩ f ⟨y, hy, -, hfy⟩
    have h1 : ∀ z : SiteZ4, infNormZ4 z ≤ r + 1 → ∀ j,
        A (centre m l s + red (m * l) z) j = 0 := by
      intro z hz j
      refine hA _ (fun w hw hwz ↦ hs ?_) j
      exact centre_eq_zero_of_near (y := z) (z := w) (l := l) hwz.symm (by omega)
    have h2 : ∀ i j, A (f.1 + Pi.single i 1) j = 0 := by
      intro i j
      rw [hfy, add_assoc, ← red_shift]
      exact h1 _ ((infNormZ4_shift_le y i).1.trans (Nat.succ_le_succ hy)) j
    have h3 : ∀ j, A f.1 j = 0 := by
      intro j
      rw [hfy]
      exact h1 y (hy.trans (Nat.le_succ r)) j
    change curlLin (m * l) A f = 0
    rw [curlLin_apply, h2, h2, h3, h3]
    ring
  -- the translations
  set R : (Fin 4 → ZMod m) → Matrix (TFace (m * l)) (TFace (m * l)) ℝ :=
    fun s ↦ (translate (centre m l s)).permMatrix ℝ with hR
  have hAR' : ∀ s s' : Fin 4 → ZMod m,
      coreForm m l r (s + s') = (R s')ᵀ * coreForm m l r s * R s' := fun s s' ↦
    permMatrix_conj_setProj (translate (centre m l s')) fun f ↦ coreAt_centre_add s s' f
  refine neg_trace_le_excessVariance (projMat_isStarProjection _) (projMat_isStarProjection _)
    (projMat_mul_of_le (innerCurls_le t)) 0 (A := coreForm m l r) (R := R)
    (fun s ↦ setProj_isStarProjection _) (fun s s' hss ↦ setProj_mul_eq_zero (hne s s' hss))
    hout (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) he ha hμ h Λ hΛ
  · rw [hR, transpose_permMatrix]
    change (translate (centre m l s))⁻¹.permMatrix ℝ * (translate (centre m l s)).permMatrix ℝ = 1
    rw [← permMatrix_mul, mul_inv_cancel, permMatrix_one]
  · refine permMatrix_mul_projMat _ (translate_curl _) ?_
    rw [translate_symm]
    exact translate_curl _
  · have h1 := hAR' 0 s
    rwa [zero_add] at h1
  · rw [Matrix.mul_sum, Matrix.sum_mul]
    rw [Finset.sum_congr rfl fun s' _ ↦ (hAR' s' s).symm]
    exact Equiv.sum_comp (Equiv.addRight s) fun s' ↦ coreForm m l r s'

/-- **ONE CONSTANT FOR EVERY SIDE.** For the core of any radius `r` in tiles of a side at least
    `4 r + 5`, on a torus of any number of tiles, at every boundary field and every tilt `a` with
    `|a| < β`: with `μ = β - |a|` the excess variance of the free lattice field is at least
    `-(9216 * β ^ 2 / μ ^ 4 + 18874368 * β ^ 4 / μ ^ 6)`. No power of `r` enters. -/
theorem excessVariance_free_ge_uniform {r : ℕ} (hl : 4 * r + 5 ≤ l) {β a μ : ℝ} (ha : |a| < β)
    (hμ : μ = β - |a|) (h : EuclideanSpace ℝ (TFace (m * l)))
    (Λ : Matrix (TFace (m * l)) (TFace (m * l)) ℝ)
    (hΛ : Λ = β • (1 : Matrix (TFace (m * l)) (TFace (m * l)) ℝ) - a • ∑ s, coreForm m l r s) :
    -(9216 * (β ^ 2 / μ ^ 4) + 18874368 * (β ^ 4 / μ ^ 6)) ≤
      Var[quadObs (coreForm m l r 0);
          multivariateGaussian h (pinnedCov Λ (projMat (innerCurls (m * l) (3 * r + 3))))] -
        (Fintype.card (Fin 4 → ZMod m) : ℝ)⁻¹ *
          Var[quadObs (∑ s, coreForm m l r s);
            multivariateGaussian 0 (pinnedCov Λ (projMat (allCurls (m * l))))] := by
  have h1 := excessVariance_free_ge (m := m) (l := l) (r := r) (d := r + 1) (t := 3 * r + 3)
    (by omega) (by omega) (by omega) (by omega) ha hμ h Λ hΛ
  refine le_trans (neg_le_neg ?_) h1
  have hμ0 : 0 < μ := hμ ▸ sub_pos.mpr ha
  have hq : ((2 * r + 1) / (r + 1 : ℕ) : ℝ) ^ 4 ≤ 16 := by
    have h2 : ((2 * r + 1) / (r + 1 : ℕ) : ℝ) ≤ 2 := by
      push_cast
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact (pow_le_pow_left₀ (by positivity) h2 4).trans_eq (by norm_num)
  set e : ℝ := 384 * ((2 * r + 1) / (r + 1 : ℕ) : ℝ) ^ 4 with he
  have he0 : 0 ≤ e := by positivity
  have he1 : e ≤ 6144 := by rw [he]; linarith
  have h3 : β ^ 2 * e / μ ^ 4 ≤ 6144 * (β ^ 2 / μ ^ 4) := by
    rw [mul_comm (β ^ 2), mul_div_assoc]
    exact mul_le_mul_of_nonneg_right he1 (by positivity)
  have h4 : (β ^ 2 * e / μ ^ 3) ^ 2 ≤ 37748736 * (β ^ 4 / μ ^ 6) := by
    have h5 : β ^ 2 * e / μ ^ 3 ≤ 6144 * (β ^ 2 / μ ^ 3) := by
      rw [mul_comm (β ^ 2), mul_div_assoc]
      exact mul_le_mul_of_nonneg_right he1 (by positivity)
    refine (pow_le_pow_left₀ (by positivity) h5 2).trans_eq ?_
    rw [mul_pow, div_pow]
    ring
  linarith

end Main

end

end Aperanton.ExcessVarianceOfTheFreeLatticeFieldIsBoundedBelowAtEverySideOfTheBox4D
