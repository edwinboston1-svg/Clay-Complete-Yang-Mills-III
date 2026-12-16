/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvedStapledKernelNormalizationAndGaussianSaddle4D
import Aperanton.SingleStepCurvedSaddleAndClusterPushforward4D

/-!
# Curved Gaussian Determinant Evaluation, Normalized Effective-Action Ratio,
# Unconditional Odd-Taylor `log det`, and Linear-Transport Variational Flow (`UNB §71`)

Preregistered in `DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`
(Section 71, staked at `23a7575e96` strictly before code).

1. **`CGDE1` (`curvedQuadHessMat`, `curvedQuadHessMat_isSymm_and_quadForm_eq`,
   `spd_gaussian_full_and_ball_integral_bounds`):**
   Extracts the explicit real symmetric coercive matrix `curvedQuadHessMat F hNf U_nt β a`
   representing `2 * Q_tot` from `CSGK4a` (`(F.c_R / 12) * ∑ x² ≤ xᵀ H x` whenever `0 ≤ β, 0 ≤ a`)
   and proves exact full-space Gaussian determinant evaluation plus a free-parameter `θ ∈ (0, 1)`
   Markov ball-truncation two-sided sandwich.
   `gaussTail_lt_one_iff`, `coordinates_lt_of_gaussTail_lt_one`: for `0 < θ < 1` the tail term
   `(1 - θ) ^ (-n / 2) * exp (-(θ * c / 2) * r ^ 2)` of that sandwich is below one exactly when
   `n * (-log (1 - θ)) < θ * c * r ^ 2`; where it is below one, `n < c * r ^ 2`, and
   `n < c / 1024` at a radius with `32 * r ≤ 1`.
2. **`CGDE2` (`covSmoothQuarter_normalized_effectiveAction_detRatio_sandwich`):**
   Wires `CSGK4a` + `CGDE1` at `V` and at the trivial reference `V₀ = 1`, cancelling
   `freeLinkPartition G F a ^ |Link4D Nc|`, `haarChartConst H hCl ^ |NonTree|`, and
   `(2 * Real.pi) ^ (N_tot / 2)` identically into the exact zero-`A_bg` normalized 1-step
   effective-action determinant ratio (zero `+(a / 8) * S_W(V)` bare shift).
   **`CGDE2c` (`covSmoothQuarter_normalized_effectiveAction_detRatio_sandwich_of_coercive`):**
   the same statement with a coercivity constant `c > 0` of the two matrices `H_V`, `H_1` as a
   hypothesis in the place of the constant `F.c_R / 12` of `CGDE1b`, and the tail term
   `(1 - θ) ^ (-N_tot / 2) * exp (-(θ * c / 2) * r_f ^ 2)`.
   **`haarExpJacobian_log_bound_of_simple`:** for a compact connected simple Lie group with a
   faithful carrier the hypothesis `hlog_J` of `CGDE2` and `CGDE2c` holds at `r_J = 1 / 10`
   with one constant (root 480, `log_haarExpJacobian_expansion`).
   **`curvedQuadHessMat_one_coercive`:** for `β > 0`, `a > 0`, on every torus with
   `Nf = 2 * Nc`, the matrix `curvedQuadHessMat F hNf (fun _ ↦ 1) β a` at the unit field has
   `(min (β / 46208) (a / 32) + F.c_R / 12) * ∑ x_k² ≤ xᵀ H x` for every `x`: at the unit field
   the covariant curl of a plaquette and the mean over the 192 stapled paths are the flat
   ones, and root 485 (`nonTree_plaq_stapled_quadratic_coercive`) bounds the flat forms on the
   non-tree links from below.
   **`curvedQuadHessMat_quadForm_exists`:** for every background, `β ≥ 0`, `a ≥ 0` and every
   coordinate vector `x` there is a fluctuation field `ξ` on the non-tree links with
   `∑ ‖ξ i‖² = ∑ x_k²` and
   `xᵀ H x = β ∑_p ‖covPlaqCurl‖² + a ∑_ℓ ‖covStapledMeanCurl‖² + (c_R / 12) ∑ ‖ξ i‖²`.
3. **`CGDE3` (`posDef_logDet_oddTaylor_upper_bound`,
   `posDef_logDet_cubic_upper_and_local_trace_floor`):**
   Proves `THEOREM ODD-TAYLOR-LOGDET` unconditionally across the entire SPD cone (zero `r < 1`
   upper bound), instantiates exact `k = 2` (`(1/2) Tr(Y) - (1/4) Tr(Y²) + (1/6) Tr(Y³)`), and
   proves the volume-uniform local `R`-ball subset trace floor `∑_{E_loc} (S Δ S)² ≤ Tr(Y²)`.
   **`posDef_logDet_and_trace_bounds_of_form_sandwich`:** for symmetric coercive `H₀`, `H` with
   `lo * xᵀ H₀ x ≤ xᵀ H x ≤ hi * xᵀ H₀ x` (`0 < lo`): `n * log lo ≤ log det H - log det H₀ ≤
   n * log hi`, and `|Tr(Y ^ (j + 1))| ≤ n * (max (1 - lo) (hi - 1)) ^ (j + 1)` for every `j`.
4. **`CGDE4` (`posDef_linearTransport_half_thirdOrder_bound`,
   `linearTransport_jensen_freeEnergy_upper_bound`):**
   Proves `THEOREM LINEAR-TRANSPORT-3RD-ORDER` for `M_half = 1 - (1/2) H₀⁻¹ (H - H₀)` with exact
   `O(Y⁴)` sharpness (`≤ (3/4) Tr(Y⁴)` on `(1/2) H₀ ≤ H ≤ (5/2) H₀`) and the all-`β`
   non-perturbative linear-transport Jensen free-energy upper bound.

## From which hypotheses

Each statement takes the hypotheses it names.  `curvedQuadHessMat F hNf U_nt β a` is a
definition: the real matrix, in the `Fintype.card (Site4D Nc × CellNonTreeIdx) * m` chart
coordinates of the non-tree links, of the quadratic form `β ∑ ‖covPlaqCurl‖² +
a ∑ ‖covStapledMeanCurl‖² + (F.c_R / 12) ∑ ‖ξ‖²`.  `CGDE1b` takes `0 ≤ β`, `0 ≤ a` and no
condition on the field `U_nt`.  `CGDE1c` is a statement on a real symmetric matrix `H` with a
coercivity constant `0 < c`, a radius `0 ≤ r_f`, a parameter `0 < θ < 1` and a measurable set
`B` that contains the open ball of radius `r_f`.  `CGDE2` takes the hypotheses of `CSGK4a` of
the text below it (`covCurvGrad F V z α p q = 0` at every site, the bound `δ_V` of the
plaquette deficits with its size conditions, the bound `hlog_J` of the logarithm of the
Jacobian of the exponential chart, the size condition `hsmall_tot`), `0 < F.c_R`, `0 < θ < 1`
and the hypothesis `htail_lt` that the tail term `δ_tail` is below 1; its conclusion compares
the integral `I_block V` over the set `S_cov_of V` with `I_block V₀` at the unit field `V₀`.
By `coordinates_lt_of_gaussTail_lt_one`, with the constant `F.c_R / 12` and `32 * r_f ≤ 1` the
hypothesis `htail_lt` of `CGDE2` asks `N_tot < F.c_R / 12288`. `CGDE2c` takes a constant `c`
with `c * ∑ x_i² ≤ xᵀ H_V x` and `c * ∑ x_i² ≤ xᵀ H_1 x`; its tail hypothesis asks
`N_tot * (-log (1 - θ)) < θ * c * r_f ^ 2`. Root 485 (`nonTree_plaq_stapled_quadratic_coercive`)
holds the lower bound `min (1 / 46208) (a / 32)` of the flat forms on the non-tree links, and
`curvedQuadHessMat_one_coercive` carries it to the matrix at the unit field with the constant
`min (β / 46208) (a / 32) + F.c_R / 12`; it takes `0 < β` and `0 < a` and no other hypothesis.
`CGDE3a`, `CGDE3b` and `CGDE4a` are statements on two real symmetric matrices `H₀`, `H` with
coercivity constants `c₀`, `c₁`; `CGDE3b` takes a symmetric `S` with `S * S = H₀⁻¹` and any
finite set `E_loc` of index pairs; `CGDE4a` takes `xᵀ H x < 3 xᵀ H₀ x` for `x ≠ 0`, and for its
last bound `(1 / 2) xᵀ H₀ x ≤ xᵀ H x ≤ (5 / 2) xᵀ H₀ x`.  `CGDE4b` is a statement on two
continuous functions `S₀`, `S` on `Fin n → ℝ` and a matrix `M` with `M.det ≠ 0`, with the
integrability of `exp (-S₀)`, of `exp (-S)` and of `exp (-S₀) * |S ∘ M - S₀|` as hypotheses.
A bound of the integral over the complement of `S_cov_of V`, the values of the trace terms of
`CGDE3` and `CGDE4` at `curvedQuadHessMat`, and an application of `CGDE4b` to the block
integral are not among the statements of this file.

## Origin

A text of the working directory of 2026-11-26, the seventeenth of a chain of seventeen texts:
folder `STDLIB/build/aperanton/exothen2/unify/integrate_2026-11-26/stack`, file
`CurvedGaussianDetEvaluationAndOddTaylorFlow4D.lean`.  As found it did not compile (85 errors
on the repaired texts below it).  The repairs of 2026-12-14 (the scripts `chain_generic.cjs`
to `chain_generic11.cjs`, `chain_frob.cjs`, `chain17_fix1.cjs` to `chain17_fix5.cjs`, folder
`STDLIB/build/aperanton/exothen2/unify/hand_20261210b/chain`): one `open` line of a namespace
that the library does not hold taken out and the namespace of `quadFormMat` opened; in proof
bodies: the symmetry of the matrix by two stated sum rules, the flattening of the fluctuation
to coordinates through an uncurry equivalence stated in the proof, with the value of the
equivalence at a coordinate by `congrArg`, the quadratic form at a column of the eigenvector
matrix through `A U = U D`, the quadratic form through the symmetric root as a calc, the
derivative of a finite sum by `HasDerivAt.fun_sum`, the geometric sum of an odd power as a
stated quotient, the sign of an integral over an interval through the integral of the negated
integrand, the derivative of a square as a product, the two bounds of the scalar gap with
their integrals stated, the similarity of the transport matrix as a calc, the determinant of
an inverse through `Ring.inverse_eq_inv`, the ratio bounds with the arguments of
`div_le_div₀` in their order, three calls of `ring` on terms under a sum or a function written
with the congruence of the sum or of the function, and the repairs that recur.  Statements:
the private `coordIdxEquiv_cgde`, `coordToFluct_cgde`, `fluctToCoord_cgde` and
`basisFluct_cgde` are marked `noncomputable`, and in the private
`covSmoothQuarter_one_identities_cgde` a hypothesis that the proof does not use has a name
that starts with an underscore; every other statement is as found.
-/

set_option autoImplicit false

namespace Aperanton.CurvedGaussianDetEvaluationAndOddTaylorFlow4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix.Norms.Frobenius
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.LieExpHaarJacobian4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.CombesThomasLogDetAndNonlinearStepClosure4D
open Aperanton.SingleStepCurvedSaddleAndClusterPushforward4D
open Aperanton.SmoothQuarterAngleBackgroundAndSaddleRelaxation4D
open Aperanton.NonTreeChartLocalizationAndSaddleSplit4D
open Aperanton.CovariantQuarterSaddleActionAndNonlinearRelaxation4D
open Aperanton.CurvedQuarterSaddleFluctuationExpansion4D
open Aperanton.CurvedStapledKernelNormalizationAndGaussianSaddle4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.BalabanMultiscaleDescent4D

/-! ## Section 1 (`CGDE1`): Curved Hessian Matrix Extraction & Ball-Truncated Gaussian Det -/

section CGDE1

private noncomputable def coordIdxEquiv_cgde (I : Type*) [Fintype I] (m : ℕ) :
    I × Fin m ≃ Fin (Fintype.card I * m) :=
  ((Fintype.equivFin I).prodCongr (Equiv.refl (Fin m))).trans finProdFinEquiv

private noncomputable def coordToFluct_cgde (I : Type*) [Fintype I] (m : ℕ)
    (x : Fin (Fintype.card I * m) → ℝ) : I → EuclideanSpace ℝ (Fin m) :=
  fun i ↦ WithLp.toLp 2 (fun c ↦ x (coordIdxEquiv_cgde I m (i, c)))

private noncomputable def fluctToCoord_cgde (I : Type*) [Fintype I] (m : ℕ)
    (ξ : I → EuclideanSpace ℝ (Fin m)) : Fin (Fintype.card I * m) → ℝ :=
  fun k ↦ (ξ ((coordIdxEquiv_cgde I m).symm k).1).ofLp ((coordIdxEquiv_cgde I m).symm k).2

private lemma coordToFluct_fluctToCoord_cgde (I : Type*) [Fintype I] (m : ℕ)
    (ξ : I → EuclideanSpace ℝ (Fin m)) :
    coordToFluct_cgde I m (fluctToCoord_cgde I m ξ) = ξ := by
  funext i; apply PiLp.ext; intro c
  dsimp only [coordToFluct_cgde, fluctToCoord_cgde]
  simp [(coordIdxEquiv_cgde I m).symm_apply_apply]

private lemma fluctToCoord_coordToFluct_cgde (I : Type*) [Fintype I] (m : ℕ)
    (x : Fin (Fintype.card I * m) → ℝ) :
    fluctToCoord_cgde I m (coordToFluct_cgde I m x) = x := by
  funext k
  dsimp only [coordToFluct_cgde, fluctToCoord_cgde]
  have hp : (((coordIdxEquiv_cgde I m).symm k).1, ((coordIdxEquiv_cgde I m).symm k).2) =
      (coordIdxEquiv_cgde I m).symm k := Prod.mk.eta
  rw [hp, (coordIdxEquiv_cgde I m).apply_symm_apply]

private lemma sum_norm_sq_eq_sum_coord_sq_cgde (I : Type*) [Fintype I] (m : ℕ)
    (x : Fin (Fintype.card I * m) → ℝ) :
    (∑ i : I, ‖coordToFluct_cgde I m x i‖ ^ 2) =
      ∑ k : Fin (Fintype.card I * m), x k ^ 2 := by
  have hnorm : ∀ i : I,
      ‖coordToFluct_cgde I m x i‖ ^ 2 = ∑ c : Fin m, x (coordIdxEquiv_cgde I m (i, c)) ^ 2 :=
    fun i ↦ by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun c _ ↦ by simp [coordToFluct_cgde]
  simp_rw [hnorm]
  rw [← Fintype.sum_prod_type']
  exact Equiv.sum_comp (coordIdxEquiv_cgde I m) (fun k ↦ x k ^ 2)

private noncomputable def basisFluct_cgde (I : Type*) [Fintype I] [DecidableEq I] (m : ℕ)
    (k : Fin (Fintype.card I * m)) : I → EuclideanSpace ℝ (Fin m) :=
  coordToFluct_cgde I m (Pi.single k (1 : ℝ))

private lemma coordToFluct_eq_sum_basis_cgde (I : Type*) [Fintype I] [DecidableEq I] (m : ℕ)
    (x : Fin (Fintype.card I * m) → ℝ) :
    coordToFluct_cgde I m x = ∑ k : Fin (Fintype.card I * m), x k • basisFluct_cgde I m k := by
  funext i; apply PiLp.ext; intro c
  simp only [Finset.sum_apply, Pi.smul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, smul_eq_mul,
    coordToFluct_cgde, basisFluct_cgde]
  rw [Finset.sum_eq_single (coordIdxEquiv_cgde I m (i, c))]
  · simp
  · intro k _ hk; simp [Pi.single_eq_of_ne hk.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma extendTreeZero_sum_cgde {E : Type*} [AddCommMonoid E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {ι : Type*} (s : Finset ι)
    (W : ι → NonTreeLink4D Nc Nf → E) :
    extendTreeZero (fun w ↦ ∑ j ∈ s, W j w) =
      fun e ↦ ∑ j ∈ s, extendTreeZero (W j) e := by
  funext e; unfold extendTreeZero
  by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · simp only [dite_eq_left he]
  · simp only [he, ↓reduceDIte, Finset.sum_const_zero]

private lemma extendTreeZero_smul_cgde {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (c : ℝ) (W : NonTreeLink4D Nc Nf → E) :
    extendTreeZero (fun w ↦ c • W w) = fun e ↦ c • extendTreeZero W e := by
  funext e; unfold extendTreeZero
  by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · simp only [dite_eq_left he]
  · simp only [he, ↓reduceDIte, smul_zero]

private lemma covPlaqCurl_linear_sum_cgde
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {N : Fin 4 → ℕ}
    (U : Link4D N → G) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (X : ι → Link4D N →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))))
    (p : Plaquette4D N) :
    covPlaqCurl F U (fun e ↦ ∑ j ∈ s, c j • X j e) p =
      ∑ j ∈ s, ((c j : ℂ) • covPlaqCurl F U (X j) p) := by
  unfold covPlaqCurl
  have hlin : ∀ (g : G) (e : Link4D N),
      F.rep.ρ g * (chartToLie (faithfulRange F) (isClosed_faithfulRange F)
        (∑ j ∈ s, c j • X j e)).1 * F.rep.ρ g⁻¹ =
      ∑ j ∈ s, (c j : ℂ) • (F.rep.ρ g * (chartToLie (faithfulRange F) (isClosed_faithfulRange F)
        (X j e)).1 * F.rep.ρ g⁻¹) := fun g e ↦ by
    rw [map_sum, AddSubmonoidClass.coe_finsetSum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul]; change F.rep.ρ g * ((c j : ℂ) • _) * F.rep.ρ g⁻¹ = _
    rw [Matrix.mul_smul, Matrix.smul_mul]
  dsimp only
  rw [hlin, hlin, hlin, hlin]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← smul_add, ← smul_sub]

private lemma signedStepsTransportList_linear_sum_cgde
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nf Nc : Fin 4 → ℕ}
    (U_bg : Link4D Nf → G) (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4))
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (X : ι → Link4D Nf → F.lieAlg) :
    (covStapledPathCurl F U_bg (fun e ↦ ∑ j ∈ s, c j • X j e) ℓ η σ).1 =
      ∑ j ∈ s, (c j : ℂ) • (covStapledPathCurl F U_bg (X j) ℓ η σ).1 := by
  have had_lin : ∀ (g : G) (f : ι → F.lieAlg),
      (faithfulAdjointConj F g (∑ j ∈ s, c j • f j)).1 =
        ∑ j ∈ s, (c j : ℂ) • (faithfulAdjointConj F g (f j)).1 := fun g f ↦ by
    dsimp only [faithfulAdjointConj]
    rw [AddSubmonoidClass.coe_finsetSum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change F.rep.ρ g * ((c j : ℂ) • (f j).1) * (F.rep.ρ g)ᴴ = _
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have hneg_lin : ∀ (g : G) (f : ι → F.lieAlg),
      (faithfulAdjointConj F g (-(∑ j ∈ s, c j • f j))).1 =
        ∑ j ∈ s, (c j : ℂ) • (faithfulAdjointConj F g (-(f j))).1 := fun g f ↦ by
    dsimp only [faithfulAdjointConj]
    rw [Submodule.coe_neg, AddSubmonoidClass.coe_finsetSum, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change -(F.rep.ρ g * ((c j : ℂ) • (f j).1) * (F.rep.ρ g)ᴴ) =
      (c j : ℂ) • (F.rep.ρ g * (-(f j).1) * (F.rep.ρ g)ᴴ)
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, smul_neg]
  have hstep_f : ∀ (W : G) (y : Site4D Nf) (α : Fin 4) (b : Bool)
      (r_sum : List (G × F.lieAlg × Bool)) (r_j : ι → List (G × F.lieAlg × Bool)),
      (∀ W' : G, (signedStepsTransportList F W' r_sum).sum.1 =
        ∑ j ∈ s, (c j : ℂ) • (signedStepsTransportList F W' (r_j j)).sum.1) →
      (signedStepsTransportList F W
        ((if b then (U_bg (y, α), ∑ j ∈ s, c j • X j (y, α), true)
          else (1, 0, true)) :: r_sum)).sum.1 =
      ∑ j ∈ s, (c j : ℂ) • (signedStepsTransportList F W
        ((if b then (U_bg (y, α), X j (y, α), true) else (1, 0, true)) :: r_j j)).sum.1 := by
    intro W y α b r_sum r_j hrest
    cases b
    · have h0 : (faithfulAdjointConj F (W * 1) (0 : F.lieAlg)).1 = 0 := by
        dsimp only [faithfulAdjointConj]; simp
      simp only [Bool.false_eq_true, ↓reduceIte, signedStepsTransportList, List.sum_cons,
        Submodule.coe_add, hrest, h0, zero_add]
    · simp only [↓reduceIte, signedStepsTransportList, List.sum_cons, Submodule.coe_add,
        had_lin, hrest, ← Finset.sum_add_distrib, smul_add]
  have hstep_b : ∀ (W : G) (y : Site4D Nf) (α : Fin 4) (b : Bool)
      (r_sum : List (G × F.lieAlg × Bool)) (r_j : ι → List (G × F.lieAlg × Bool)),
      (∀ W' : G, (signedStepsTransportList F W' r_sum).sum.1 =
        ∑ j ∈ s, (c j : ℂ) • (signedStepsTransportList F W' (r_j j)).sum.1) →
      (signedStepsTransportList F W
        ((if b then (U_bg (y, α), ∑ j ∈ s, c j • X j (y, α), false)
          else (1, 0, false)) :: r_sum)).sum.1 =
      ∑ j ∈ s, (c j : ℂ) • (signedStepsTransportList F W
        ((if b then (U_bg (y, α), X j (y, α), false) else (1, 0, false)) :: r_j j)).sum.1 := by
    intro W y α b r_sum r_j hrest
    cases b
    · have h0 : (faithfulAdjointConj F W (-(0 : F.lieAlg))).1 = 0 := by
        dsimp only [faithfulAdjointConj]; simp
      simp only [Bool.false_eq_true, ↓reduceIte, signedStepsTransportList, List.sum_cons,
        Submodule.coe_add, hrest, h0, zero_add]
    · simp only [↓reduceIte, signedStepsTransportList, List.sum_cons, Submodule.coe_add,
        hneg_lin, hrest, ← Finset.sum_add_distrib, smul_add]
  have hstep_l : ∀ (W : G) (y : Site4D Nf) (α : Fin 4)
      (r_sum : List (G × F.lieAlg × Bool)) (r_j : ι → List (G × F.lieAlg × Bool)),
      (∀ W' : G, (signedStepsTransportList F W' r_sum).sum.1 =
        ∑ j ∈ s, (c j : ℂ) • (signedStepsTransportList F W' (r_j j)).sum.1) →
      (signedStepsTransportList F W
        ((U_bg (y, α), ∑ j ∈ s, c j • X j (y, α), true) :: r_sum)).sum.1 =
      ∑ j ∈ s, (c j : ℂ) • (signedStepsTransportList F W
        ((U_bg (y, α), X j (y, α), true) :: r_j j)).sum.1 := by
    intro W y α r_sum r_j hrest
    simp only [signedStepsTransportList, List.sum_cons, Submodule.coe_add,
      had_lin, hrest, ← Finset.sum_add_distrib, smul_add]
  unfold covStapledPathCurl stapledPathSteps; dsimp only
  refine hstep_f _ _ _ _ _ _ fun _ ↦ hstep_f _ _ _ _ _ _ fun _ ↦
    hstep_f _ _ _ _ _ _ fun _ ↦ hstep_f _ _ _ _ _ _ fun _ ↦
    hstep_l _ _ _ _ _ fun _ ↦ hstep_l _ _ _ _ _ fun _ ↦
    hstep_b _ _ _ _ _ _ fun _ ↦ hstep_b _ _ _ _ _ _ fun _ ↦
    hstep_b _ _ _ _ _ _ fun _ ↦ hstep_b _ _ _ _ _ _ fun _ ↦ by
      simp [signedStepsTransportList]

private lemma covStapledMeanCurl_linear_sum_cgde
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nf Nc : Fin 4 → ℕ}
    (U_bg : Link4D Nf → G) (ℓ : Link4D Nc)
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (X : ι → Link4D Nf → F.lieAlg) :
    (covStapledMeanCurl F U_bg (fun e ↦ ∑ j ∈ s, c j • X j e) ℓ).1 =
      ∑ j ∈ s, (c j : ℂ) • (covStapledMeanCurl F U_bg (X j) ℓ).1 := by
  unfold covStapledMeanCurl
  have hcoe : ∀ Y : Link4D Nf → F.lieAlg,
      (((1 / 192 : ℝ) • ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        covStapledPathCurl F U_bg Y ℓ η σ : F.lieAlg) : Matrix (Fin d) (Fin d) ℂ) =
      ((1 / 192 : ℝ) : ℂ) • ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        (covStapledPathCurl F U_bg Y ℓ η σ).1 := by
    intro Y
    simp only [Submodule.coe_smul, Submodule.coe_sum]
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  simp_rw [hcoe]
  simp_rw [signedStepsTransportList_linear_sum_cgde]
  have hsw1 : (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        ∑ j ∈ s, (c j : ℂ) • (covStapledPathCurl F U_bg (X j) ℓ η σ).1) =
      ∑ j ∈ s, (c j : ℂ) • ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        (covStapledPathCurl F U_bg (X j) ℓ η σ).1 := by
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := s)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [← Finset.smul_sum]
  rw [hsw1, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _

/-- **`CGDE1a` (`curvedQuadHessMat`):**
    Explicit real symmetric matrix `H : Matrix (Fin N_tot) (Fin N_tot) ℝ`
    (`N_tot = |Site4D Nc × CellNonTreeIdx| * lieDim`) whose quadratic form `(1 / 2) * xᵀ H x`
    equals `Q_tot` from `CSGK4a` identically across all fluctuations `ξ : I → E`. -/
noncomputable def curvedQuadHessMat
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (U_nt : Link4D Nf → G) (β a : ℝ) :
    Matrix
      (Fin (Fintype.card (Site4D Nc × CellNonTreeIdx) *
        lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)))
      (Fin (Fintype.card (Site4D Nc × CellNonTreeIdx) *
        lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))) ℝ :=
  let I := Site4D Nc × CellNonTreeIdx
  let m := lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)
  let eBasis : Fin (Fintype.card I * m) → Link4D Nf → EuclideanSpace ℝ (Fin m) := fun k ↦
    extendTreeZero (fun w ↦ basisFluct_cgde I m k ((nonTreeCellEquiv hNf).symm w))
  let lBasis : Fin (Fintype.card I * m) → Link4D Nf → F.lieAlg := fun k ↦
    treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (basisFluct_cgde I m k i))
  fun k₁ k₂ ↦
    β * (∑ p : Plaquette4D Nf,
      frobInner (covPlaqCurl F U_nt (eBasis k₁) p) (covPlaqCurl F U_nt (eBasis k₂) p)) +
    a * (∑ ℓ : Link4D Nc,
      frobInner (covStapledMeanCurl F U_nt (lBasis k₁) ℓ).1
        (covStapledMeanCurl F U_nt (lBasis k₂) ℓ).1) +
    if k₁ = k₂ then F.c_R / 12 else 0

/-- **`CGDE1b` (`curvedQuadHessMat_isSymm_and_quadForm_eq`):**
    Exact symmetry, exact quadratic-form identity `(1 / 2) * xᵀ H x = Q_tot ξ`, and
    unconditional coercivity `(F.c_R / 12) * ∑ k, x k ^ 2 ≤ xᵀ H x` (whenever `0 ≤ β, 0 ≤ a`)
    of `curvedQuadHessMat F hNf U_nt β a`. -/
theorem curvedQuadHessMat_isSymm_and_quadForm_eq
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (U_nt : Link4D Nf → G) {β a : ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a) :
    let H := faithfulRange F
    let hCl := isClosed_faithfulRange F
    let m := lieDimSubgroup H hCl
    let I := Site4D Nc × CellNonTreeIdx
    let Q_mat := curvedQuadHessMat F hNf U_nt β a
    Q_mat.IsSymm ∧
    (∀ ξ : I → EuclideanSpace ℝ (Fin m),
      let x := fluctToCoord_cgde I m ξ
      let X_e := extendTreeZero (fun w ↦ ξ ((nonTreeCellEquiv hNf).symm w))
      let X := treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i))
      (1 / 2 : ℝ) * dotProduct x (Q_mat.mulVec x) =
        (β / 2 : ℝ) * (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U_nt X_e p) ^ 2) +
        (a / 2 : ℝ) * (∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F U_nt X ℓ).1 ^ 2) +
        (F.c_R / 24 : ℝ) * (∑ i : I, ‖ξ i‖ ^ 2)) ∧
    (∀ x : Fin (Fintype.card I * m) → ℝ,
      (F.c_R / 12 : ℝ) * (∑ k : Fin (Fintype.card I * m), x k ^ 2) ≤
        dotProduct x (Q_mat.mulVec x)) := by
  intro H hCl m I Q_mat
  have hsymm : Q_mat.IsSymm := by
    ext k₁ k₂
    have hite : (if k₂ = k₁ then F.c_R / 12 else (0 : ℝ)) =
        if k₁ = k₂ then F.c_R / 12 else 0 := by
      by_cases h : k₁ = k₂
      · subst h; rfl
      · have h' : ¬ k₂ = k₁ := fun h2 ↦ h h2.symm
        simp only [h, h', ↓reduceIte]
    change curvedQuadHessMat F hNf U_nt β a k₂ k₁ = curvedQuadHessMat F hNf U_nt β a k₁ k₂
    unfold curvedQuadHessMat
    dsimp only
    rw [hite]
    have hsum1 : ∀ (f g : Plaquette4D Nf → Matrix (Fin d) (Fin d) ℂ),
        (∑ p : Plaquette4D Nf, frobInner (f p) (g p)) =
          ∑ p : Plaquette4D Nf, frobInner (g p) (f p) :=
      fun f g ↦ Finset.sum_congr rfl fun p _ ↦ frobInner_symm _ _
    have hsum2 : ∀ (f g : Link4D Nc → Matrix (Fin d) (Fin d) ℂ),
        (∑ ℓ : Link4D Nc, frobInner (f ℓ) (g ℓ)) = ∑ ℓ : Link4D Nc, frobInner (g ℓ) (f ℓ) :=
      fun f g ↦ Finset.sum_congr rfl fun ℓ _ ↦ frobInner_symm _ _
    rw [hsum1, hsum2]
  have hquad_id : ∀ ξ : I → EuclideanSpace ℝ (Fin m),
      let x := fluctToCoord_cgde I m ξ
      let X_e := extendTreeZero (fun w ↦ ξ ((nonTreeCellEquiv hNf).symm w))
      let X := treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i))
      (1 / 2 : ℝ) * dotProduct x (Q_mat.mulVec x) =
        (β / 2 : ℝ) * (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U_nt X_e p) ^ 2) +
        (a / 2 : ℝ) * (∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F U_nt X ℓ).1 ^ 2) +
        (F.c_R / 24 : ℝ) * (∑ i : I, ‖ξ i‖ ^ 2) := by
    intro ξ x X_e X
    let eBasis : Fin (Fintype.card I * m) → Link4D Nf → EuclideanSpace ℝ (Fin m) := fun k ↦
      extendTreeZero (fun w ↦ basisFluct_cgde I m k ((nonTreeCellEquiv hNf).symm w))
    let lBasis : Fin (Fintype.card I * m) → Link4D Nf → F.lieAlg := fun k ↦
      treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (basisFluct_cgde I m k i))
    have hξ_eq : ξ = ∑ k : Fin (Fintype.card I * m), x k • basisFluct_cgde I m k := by
      have h1 := coordToFluct_fluctToCoord_cgde I m ξ
      rw [← h1]; exact coordToFluct_eq_sum_basis_cgde I m x
    have hXe_eq : X_e = fun e ↦ ∑ k : Fin (Fintype.card I * m), x k • eBasis k e := by
      dsimp only [X_e, eBasis]
      conv_lhs => rw [hξ_eq]
      have h1 : (fun w : NonTreeLink4D Nc Nf ↦
            (∑ k : Fin (Fintype.card I * m), x k • basisFluct_cgde I m k)
              ((nonTreeCellEquiv hNf).symm w)) =
          fun w ↦ ∑ k : Fin (Fintype.card I * m),
            x k • basisFluct_cgde I m k ((nonTreeCellEquiv hNf).symm w) := by
        funext w
        exact Finset.sum_apply _ _ _
      rw [h1, extendTreeZero_sum_cgde]
      funext e; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [extendTreeZero_smul_cgde]
    have hX_eq : X = fun e ↦ ∑ k : Fin (Fintype.card I * m), x k • lBasis k e := by
      dsimp only [X, lBasis]; unfold treeZeroLieEmbed
      conv_lhs => rw [hξ_eq]
      have h1 : ((fun i ↦ chartToFaithfulLie F
            ((∑ k : Fin (Fintype.card I * m), x k • basisFluct_cgde I m k) i)) ∘
            (nonTreeCellEquiv hNf).symm) =
          fun w ↦ ∑ k : Fin (Fintype.card I * m),
            x k • chartToFaithfulLie F (basisFluct_cgde I m k ((nonTreeCellEquiv hNf).symm w)) := by
        funext w; apply Subtype.ext
        simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, chartToFaithfulLie]
        rw [map_sum, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul]; rfl
      rw [h1, extendTreeZero_sum_cgde]
      funext e; refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact congrFun (extendTreeZero_smul_cgde (x k) _) e
    have hbilin : ∀ (v : Fin (Fintype.card I * m) → Matrix (Fin d) (Fin d) ℂ),
        frobNorm (∑ k : Fin (Fintype.card I * m), (x k : ℂ) • v k) ^ 2 =
          ∑ k₁ : Fin (Fintype.card I * m), ∑ k₂ : Fin (Fintype.card I * m),
            x k₁ * x k₂ * frobInner (v k₁) (v k₂) := fun v ↦ by
      rw [← frobInner_self_eq_frobNorm_sq, frobInner_sum_left_general]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [frobInner_sum_right_general]
      refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      change frobInner (x k₁ • v k₁) (x k₂ • v k₂) = _
      rw [frobInner_smul_left, frobInner_smul_right]; ring
    have hplaq_sum : (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U_nt X_e p) ^ 2) =
        ∑ k₁ : Fin (Fintype.card I * m), ∑ k₂ : Fin (Fintype.card I * m),
          x k₁ * x k₂ * ∑ p : Plaquette4D Nf,
            frobInner (covPlaqCurl F U_nt (eBasis k₁) p) (covPlaqCurl F U_nt (eBasis k₂) p) := by
      have hpt : ∀ p : Plaquette4D Nf,
          frobNorm (covPlaqCurl F U_nt X_e p) ^ 2 =
            ∑ k₁ : Fin (Fintype.card I * m), ∑ k₂ : Fin (Fintype.card I * m),
              x k₁ * x k₂ * frobInner (covPlaqCurl F U_nt (eBasis k₁) p)
                (covPlaqCurl F U_nt (eBasis k₂) p) := fun p ↦ by
        rw [hXe_eq, covPlaqCurl_linear_sum_cgde]; exact hbilin _
      simp_rw [hpt]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₂ _ ↦ by rw [Finset.mul_sum]
    have hwire_sum : (∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F U_nt X ℓ).1 ^ 2) =
        ∑ k₁ : Fin (Fintype.card I * m), ∑ k₂ : Fin (Fintype.card I * m),
          x k₁ * x k₂ * ∑ ℓ : Link4D Nc,
            frobInner (covStapledMeanCurl F U_nt (lBasis k₁) ℓ).1
              (covStapledMeanCurl F U_nt (lBasis k₂) ℓ).1 := by
      have hpt : ∀ ℓ : Link4D Nc,
          frobNorm (covStapledMeanCurl F U_nt X ℓ).1 ^ 2 =
            ∑ k₁ : Fin (Fintype.card I * m), ∑ k₂ : Fin (Fintype.card I * m),
              x k₁ * x k₂ * frobInner (covStapledMeanCurl F U_nt (lBasis k₁) ℓ).1
                (covStapledMeanCurl F U_nt (lBasis k₂) ℓ).1 := fun ℓ ↦ by
        rw [hX_eq, covStapledMeanCurl_linear_sum_cgde]; exact hbilin _
      simp_rw [hpt]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₂ _ ↦ by rw [Finset.mul_sum]
    have hdiag_sum : (∑ i : I, ‖ξ i‖ ^ 2) = ∑ k : Fin (Fintype.card I * m), x k ^ 2 := by
      have h1 := sum_norm_sq_eq_sum_coord_sq_cgde I m x
      rw [coordToFluct_fluctToCoord_cgde] at h1; exact h1
    have hdot : dotProduct x (Q_mat.mulVec x) =
        ∑ k₁ : Fin (Fintype.card I * m), ∑ k₂ : Fin (Fintype.card I * m),
          x k₁ * x k₂ * Q_mat k₁ k₂ := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ by ring
    have hdiag_q : (∑ k₁ : Fin (Fintype.card I * m), ∑ k₂ : Fin (Fintype.card I * m),
          x k₁ * x k₂ * (if k₁ = k₂ then F.c_R / 12 else 0)) =
        (F.c_R / 12 : ℝ) * ∑ k : Fin (Fintype.card I * m), x k ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.sum_eq_single k₁]
      · simp only [↓reduceIte]; ring
      · intro k₂ _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ k₁) h
    rw [hdot, hplaq_sum, hwire_sum, hdiag_sum]
    dsimp only [Q_mat, curvedQuadHessMat]
    have hexp : (∑ k₁ : Fin (Fintype.card I * m), ∑ k₂ : Fin (Fintype.card I * m),
          x k₁ * x k₂ *
            (β * (∑ p : Plaquette4D Nf, frobInner (covPlaqCurl F U_nt (eBasis k₁) p)
                (covPlaqCurl F U_nt (eBasis k₂) p)) +
              a * (∑ ℓ : Link4D Nc, frobInner (covStapledMeanCurl F U_nt (lBasis k₁) ℓ).1
                (covStapledMeanCurl F U_nt (lBasis k₂) ℓ).1) +
              if k₁ = k₂ then F.c_R / 12 else 0)) =
        β * (∑ k₁, ∑ k₂, x k₁ * x k₂ * ∑ p : Plaquette4D Nf,
              frobInner (covPlaqCurl F U_nt (eBasis k₁) p) (covPlaqCurl F U_nt (eBasis k₂) p)) +
        a * (∑ k₁, ∑ k₂, x k₁ * x k₂ * ∑ ℓ : Link4D Nc,
              frobInner (covStapledMeanCurl F U_nt (lBasis k₁) ℓ).1
                (covStapledMeanCurl F U_nt (lBasis k₂) ℓ).1) +
        (F.c_R / 12 : ℝ) * ∑ k : Fin (Fintype.card I * m), x k ^ 2 := by
      rw [← hdiag_q]
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; congr 1
      · refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
      · refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp]; ring
  refine ⟨hsymm, hquad_id, fun x ↦ ?_⟩
  have hq := hquad_id (coordToFluct_cgde I m x)
  rw [fluctToCoord_coordToFluct_cgde, sum_norm_sq_eq_sum_coord_sq_cgde] at hq
  have hp_nn : 0 ≤ (β / 2 : ℝ) * ∑ p : Plaquette4D Nf,
      frobNorm (covPlaqCurl F U_nt
        (extendTreeZero (fun w ↦ coordToFluct_cgde I m x ((nonTreeCellEquiv hNf).symm w))) p) ^ 2 :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hw_nn : 0 ≤ (a / 2 : ℝ) * ∑ ℓ : Link4D Nc,
      frobNorm (covStapledMeanCurl F U_nt
        (treeZeroLieEmbed F hNf (fun i ↦
          chartToFaithfulLie F (coordToFluct_cgde I m x i))) ℓ).1 ^ 2 :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

private lemma quadFormMat_eq_dotProduct_cgde {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    quadFormMat H x = dotProduct x (H.mulVec x) := by
  simp only [quadFormMat, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma rpow_half_pi_eq_sqrt_pow_cgde (n : ℕ) :
    (Real.sqrt (2 * Real.pi)) ^ n = (2 * Real.pi) ^ ((n : ℝ) / 2) := by
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpi]
  congr 1; ring

/-- **`CGDE1c` (`spd_gaussian_full_and_ball_integral_bounds`):**
    For EVERY `n : ℕ`, EVERY symmetric coercive `H : Matrix (Fin n) (Fin n) ℝ` (`c > 0`), EVERY
    radius `r_f ≥ 0`, EVERY free Markov parameter `θ ∈ (0, 1)`, and EVERY measurable set
    `B : Set (Fin n → ℝ)` containing the Euclidean ball `{ x | ∑ k, x k ^ 2 < r_f ^ 2 }`:
    1. `0 < H.det`;
    2. Exact full-space Gaussian determinant evaluation:
       `∫ x, exp(-(1 / 2) * xᵀ H x) ∂volume = (2 * Real.pi) ^ ((n : ℝ) / 2) * (Real.sqrt H.det)⁻¹`;
    3. Exact two-sided ball-truncation sandwich:
       `(1 - (1 - θ) ^ (-(n : ℝ) / 2) * exp(-(θ * c / 2) * r_f ^ 2)) * I_full ≤
          ∫ x in B, exp(-(1 / 2) * xᵀ H x) ∂volume ≤ I_full`. -/
theorem spd_gaussian_full_and_ball_integral_bounds
    {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (hH_symm : H.IsSymm)
    {c r_f θ : ℝ} (hc : 0 < c) (_hrf : 0 ≤ r_f) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hH_co : ∀ x : Fin n → ℝ, c * (∑ i : Fin n, x i ^ 2) ≤ dotProduct x (H.mulVec x))
    {B : Set (Fin n → ℝ)} (hB_meas : MeasurableSet B)
    (hB_ball : { x : Fin n → ℝ | (∑ i : Fin n, x i ^ 2) < r_f ^ 2 } ⊆ B) :
    let I_full : ℝ := (2 * Real.pi) ^ ((n : ℝ) / 2) * (Real.sqrt H.det)⁻¹
    0 < H.det ∧
    (∫ x : Fin n → ℝ, Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x)) ∂volume) = I_full ∧
    (1 - (1 - θ) ^ (-(n : ℝ) / 2) * Real.exp (-(θ * c / 2) * r_f ^ 2)) * I_full ≤
      (∫ x in B, Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x)) ∂volume) ∧
    (∫ x in B, Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x)) ∂volume) ≤ I_full := by
  intro I_full
  have hH_herm : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hH_symm
  have hco_q : ∀ x : Fin n → ℝ, c * (∑ i : Fin n, x i ^ 2) ≤ quadFormMat H x := fun x ↦ by
    rw [quadFormMat_eq_dotProduct_cgde]; exact hH_co x
  obtain ⟨hdet_pos, hint_q, hZ_eq⟩ := gaussian_multidim_integral_eq_det H hH_herm hc hco_q
  have hfn_eq : (fun x : Fin n → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x))) =
      fun x ↦ Real.exp (-(1 / 2 : ℝ) * quadFormMat H x) := by
    funext x; rw [quadFormMat_eq_dotProduct_cgde]
  have hint_g : Integrable
      (fun x : Fin n → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x))) volume := by
    rw [hfn_eq]; exact hint_q
  have hfull_eq : (∫ x : Fin n → ℝ,
      Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x)) ∂volume) = I_full := by
    rw [hfn_eq]; change multidimGaussZ H = I_full
    rw [hZ_eq, Fintype.card_fin, rpow_half_pi_eq_sqrt_pow_cgde, div_eq_mul_inv]
  -- Scaled matrix `H_s := (1 - θ) • H` for the Markov complement integral on `Bᶜ`.
  have h1θ : 0 < 1 - θ := by linarith
  let H_s : Matrix (Fin n) (Fin n) ℝ := (1 - θ) • H
  have hHs_herm : H_s.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [H_s]; rw [Matrix.transpose_smul, hH_symm]
  have hHs_co : ∀ x : Fin n → ℝ, ((1 - θ) * c) * (∑ i : Fin n, x i ^ 2) ≤ quadFormMat H_s x :=
    fun x ↦ by
      rw [quadFormMat_eq_dotProduct_cgde]
      dsimp only [H_s]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hH_co x) h1θ.le
  obtain ⟨_, hint_s, hZs_eq⟩ :=
    gaussian_multidim_integral_eq_det H_s hHs_herm (mul_pos h1θ hc) hHs_co
  have hZs_scale : multidimGaussZ H_s = (1 - θ) ^ (-(n : ℝ) / 2) * I_full := by
    rw [hZs_eq, Fintype.card_fin, rpow_half_pi_eq_sqrt_pow_cgde, div_eq_mul_inv]
    have hdet_s : H_s.det = (1 - θ) ^ n * H.det := by
      dsimp only [H_s]; rw [Matrix.det_smul, Fintype.card_fin]
    rw [hdet_s, Real.sqrt_mul (pow_nonneg h1θ.le n), mul_inv]
    have hrt_pow : (Real.sqrt ((1 - θ) ^ n))⁻¹ = (1 - θ) ^ (-(n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1θ.le, ← Real.rpow_neg h1θ.le]
      congr 1; ring
    rw [hrt_pow]; dsimp only [I_full]; ring
  have hcompl_bd : (∫ x in Bᶜ, Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x)) ∂volume) ≤
      (1 - θ) ^ (-(n : ℝ) / 2) * Real.exp (-(θ * c / 2) * r_f ^ 2) * I_full := by
    have hpt : ∀ x ∈ Bᶜ,
        Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x)) ≤
          Real.exp (-(θ * c / 2) * r_f ^ 2) * Real.exp (-(1 / 2 : ℝ) * quadFormMat H_s x) := by
      intro x hx
      have hge : r_f ^ 2 ≤ ∑ i : Fin n, x i ^ 2 := by
        by_contra hlt; exact hx (hB_ball (not_le.mp hlt))
      have hq_s : quadFormMat H_s x = (1 - θ) * dotProduct x (H.mulVec x) := by
        rw [quadFormMat_eq_dotProduct_cgde]; dsimp only [H_s]
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [← Real.exp_add, hq_s]
      have h1 : c * r_f ^ 2 ≤ c * ∑ i : Fin n, x i ^ 2 := mul_le_mul_of_nonneg_left hge hc.le
      have h2 : c * r_f ^ 2 ≤ dotProduct x (H.mulVec x) := h1.trans (hH_co x)
      have h3 : θ * (c * r_f ^ 2) ≤ θ * dotProduct x (H.mulVec x) :=
        mul_le_mul_of_nonneg_left h2 hθ0.le
      exact Real.exp_le_exp.mpr (by linarith)
    have hm1 : (∫ x in Bᶜ, Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x)) ∂volume) ≤
        ∫ x in Bᶜ, Real.exp (-(θ * c / 2) * r_f ^ 2) *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat H_s x) ∂volume :=
      setIntegral_mono_on hint_g.integrableOn (hint_s.const_mul _).integrableOn hB_meas.compl hpt
    have hm2 : (∫ x in Bᶜ, Real.exp (-(θ * c / 2) * r_f ^ 2) *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat H_s x) ∂volume) ≤
        ∫ x : Fin n → ℝ, Real.exp (-(θ * c / 2) * r_f ^ 2) *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat H_s x) ∂volume :=
      setIntegral_le_integral (hint_s.const_mul _)
        (Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    have hfull_s : (∫ x : Fin n → ℝ, Real.exp (-(θ * c / 2) * r_f ^ 2) *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat H_s x) ∂volume) =
        Real.exp (-(θ * c / 2) * r_f ^ 2) * multidimGaussZ H_s :=
      MeasureTheory.integral_const_mul _ _
    rw [hfull_s, hZs_scale] at hm2
    exact (hm1.trans hm2).trans_eq (by ring)
  have hadd := MeasureTheory.integral_add_compl hB_meas hint_g
  have hup : (∫ x in B, Real.exp (-(1 / 2 : ℝ) * dotProduct x (H.mulVec x)) ∂volume) ≤ I_full := by
    rw [← hfull_eq]
    exact setIntegral_le_integral hint_g (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  refine ⟨hdet_pos, hfull_eq, ?_, hup⟩
  linarith [hadd, hfull_eq, hcompl_bd]

/-- **The tail term of `CGDE1c` (`gaussTail_lt_one_iff`).** For `0 < θ < 1` the tail term
    `(1 - θ) ^ (-n / 2) * exp (-(θ * c / 2) * r ^ 2)` is below one exactly when
    `n * (-log (1 - θ)) < θ * c * r ^ 2`. -/
theorem gaussTail_lt_one_iff {n : ℕ} {θ c r : ℝ} (_hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (1 - θ) ^ (-(n : ℝ) / 2) * Real.exp (-(θ * c / 2) * r ^ 2) < 1 ↔
      (n : ℝ) * (-Real.log (1 - θ)) < θ * c * r ^ 2 := by
  have h1 : 0 < 1 - θ := by linarith
  have key : ∀ u : ℝ, Real.exp u < 1 ↔ u < 0 := fun u ↦ by
    constructor
    · intro h
      by_contra hu
      exact absurd h (not_lt.mpr (Real.one_le_exp (not_lt.mp hu)))
    · intro h
      calc Real.exp u < Real.exp 0 := Real.exp_lt_exp.mpr h
        _ = 1 := Real.exp_zero
  rw [Real.rpow_def_of_pos h1, ← Real.exp_add, key]
  constructor <;> intro h <;> linarith

/-- **What the tail term asks of the number of coordinates
    (`coordinates_lt_of_gaussTail_lt_one`).** If the tail term is below one, the number `n` of
    coordinates is below `c * r ^ 2`; at a radius with `32 * r ≤ 1` it is below `c / 1024`. -/
theorem coordinates_lt_of_gaussTail_lt_one {n : ℕ} {θ c r : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (h : (1 - θ) ^ (-(n : ℝ) / 2) * Real.exp (-(θ * c / 2) * r ^ 2) < 1) :
    (n : ℝ) < c * r ^ 2 ∧ (0 ≤ c → 0 ≤ r → 32 * r ≤ 1 → (n : ℝ) < c / 1024) := by
  have h1 : 0 < 1 - θ := by linarith
  have h2 := (gaussTail_lt_one_iff (n := n) (c := c) (r := r) hθ0 hθ1).mp h
  have h3 : θ ≤ -Real.log (1 - θ) := by
    have h4 := Real.log_le_sub_one_of_pos h1
    linarith
  have h5 : (n : ℝ) * θ ≤ (n : ℝ) * (-Real.log (1 - θ)) :=
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n)
  have h6 : θ * (n : ℝ) < θ * (c * r ^ 2) := by linarith
  have h7 : (n : ℝ) < c * r ^ 2 := lt_of_mul_lt_mul_left h6 hθ0.le
  refine ⟨h7, fun hc hr0 hr ↦ ?_⟩
  have h8 : r ^ 2 ≤ 1 / 1024 := by nlinarith
  have h9 : c * r ^ 2 ≤ c * (1 / 1024) := mul_le_mul_of_nonneg_left h8 hc
  linarith

end CGDE1

/-! ## Section 2 (`CGDE2`): Complete Normalized 1-Step Effective-Action Determinant Ratio -/

section CGDE2

private lemma measurePreserving_fluctToCoord_cgde (I : Type*) [Fintype I] (m : ℕ) :
    let e_meas : (I → EuclideanSpace ℝ (Fin m)) ≃ᵐ (Fin (Fintype.card I * m) → ℝ) :=
      (euclFlattenEquiv I m).trans
        (MeasurableEquiv.arrowCongr' (coordIdxEquiv_cgde I m) (MeasurableEquiv.refl ℝ))
    (∀ ξ : I → EuclideanSpace ℝ (Fin m), e_meas ξ = fluctToCoord_cgde I m ξ) ∧
    MeasurePreserving e_meas volume volume := by
  intro e_meas
  have hmp1 : MeasurePreserving (euclFlattenEquiv I m) volume volume := by
    let eI : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
    let me_eucl : EuclideanSpace ℝ (Fin m) ≃ᵐ (Fin m → ℝ) :=
      (EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph.toMeasurableEquiv
    have hm1 : MeasurePreserving (MeasurableEquiv.arrowCongr' eI me_eucl) volume volume :=
      MeasureTheory.volume_preserving_arrowCongr' eI me_eucl (PiLp.volume_preserving_ofLp (Fin m))
    let unc : ∀ n : ℕ, (Fin n → Fin m → ℝ) ≃ᵐ (Fin n × Fin m → ℝ) := fun n ↦
      { toFun := fun f p ↦ f p.1 p.2
        invFun := fun g i c ↦ g (i, c)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        measurable_toFun := measurable_pi_iff.mpr fun p ↦
          (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
        measurable_invFun := measurable_pi_iff.mpr fun i ↦
          measurable_pi_iff.mpr fun c ↦ measurable_pi_apply (i, c) }
    have hfun_unc : ∀ (n : ℕ), MeasurePreserving (unc n) volume volume := by
      intro n; induction n with
      | zero =>
          let e1 : (Fin 0 → Fin m → ℝ) ≃ᵐ Unit :=
            MeasurableEquiv.ofUniqueOfUnique (Fin 0 → Fin m → ℝ) Unit
          let e2 : (Fin 0 × Fin m → ℝ) ≃ᵐ Unit :=
            MeasurableEquiv.ofUniqueOfUnique (Fin 0 × Fin m → ℝ) Unit
          have hm1' : MeasurePreserving e1 volume (Measure.dirac ()) :=
            MeasureTheory.volume_preserving_pi_empty (fun _ : Fin 0 ↦ Fin m → ℝ)
          have hm2' : MeasurePreserving e2 volume (Measure.dirac ()) :=
            MeasureTheory.volume_preserving_pi_empty (fun _ : Fin 0 × Fin m ↦ ℝ)
          have hcomp : unc 0 = e1.trans e2.symm := by
            ext f ⟨i, _⟩; exact Fin.elim0 i
          rw [hcomp]
          exact hm2'.symm.comp hm1'
      | succ k ih =>
          let s1 : (Fin (k + 1) → Fin m → ℝ) ≃ᵐ (Fin m → ℝ) × (Fin k → Fin m → ℝ) :=
            MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Fin m → ℝ) 0
          have hms1 : MeasurePreserving s1 volume volume :=
            MeasureTheory.measurePreserving_piFinSuccAbove
              (fun _ : Fin (k + 1) ↦ (volume : Measure (Fin m → ℝ))) 0
          let s2 : (Fin m → ℝ) × (Fin k → Fin m → ℝ) ≃ᵐ (Fin m → ℝ) × (Fin k × Fin m → ℝ) :=
            (MeasurableEquiv.refl (Fin m → ℝ)).prodCongr (unc k)
          have hms2 : MeasurePreserving s2 volume volume :=
            (MeasurePreserving.id volume).prod ih
          let s3 : (Fin m → ℝ) × (Fin k × Fin m → ℝ) ≃ᵐ (Fin m ⊕ (Fin k × Fin m) → ℝ) :=
            (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ (Fin k × Fin m) ↦ ℝ)).symm
          have hms3 : MeasurePreserving s3 volume volume :=
            MeasureTheory.volume_measurePreserving_sumPiEquivProdPi_symm
              (fun _ : Fin m ⊕ (Fin k × Fin m) ↦ ℝ)
          let eqvIdx : (Fin m ⊕ (Fin k × Fin m)) ≃ (Fin (k + 1) × Fin m) :=
            { toFun := fun s ↦ match s with
                | Sum.inl c => (0, c)
                | Sum.inr (i, c) => (i.succ, c)
              invFun := fun p ↦ Fin.cases (Sum.inl p.2) (fun i ↦ Sum.inr (i, p.2)) p.1
              left_inv := fun s ↦ by
                cases s with
                | inl c => rfl
                | inr ic => rcases ic with ⟨i, c⟩; simp
              right_inv := fun ⟨j, c⟩ ↦ by
                refine Fin.cases ?_ (fun i ↦ ?_) j <;> rfl }
          let s4 : (Fin m ⊕ (Fin k × Fin m) → ℝ) ≃ᵐ (Fin (k + 1) × Fin m → ℝ) :=
            MeasurableEquiv.arrowCongr' eqvIdx (MeasurableEquiv.refl ℝ)
          have hms4 : MeasurePreserving s4 volume volume :=
            MeasureTheory.volume_preserving_arrowCongr' eqvIdx (MeasurableEquiv.refl ℝ)
              (MeasurePreserving.id volume)
          have hfn : (unc (k + 1) : (Fin (k + 1) → Fin m → ℝ) → (Fin (k + 1) × Fin m → ℝ)) =
              s4 ∘ s3 ∘ s2 ∘ s1 := by
            funext f ⟨j, c⟩
            refine Fin.cases ?_ (fun i ↦ ?_) j
            · rfl
            · rfl
          change MeasurePreserving
            (unc (k + 1) : (Fin (k + 1) → Fin m → ℝ) → (Fin (k + 1) × Fin m → ℝ)) volume volume
          rw [hfn]
          exact hms4.comp (hms3.comp (hms2.comp hms1))
    have hm3 : MeasurePreserving
        (MeasurableEquiv.arrowCongr' (Equiv.prodCongrLeft fun _ : Fin m ↦ eI.symm)
          (MeasurableEquiv.refl ℝ)) volume volume :=
      MeasureTheory.volume_preserving_arrowCongr' (Equiv.prodCongrLeft fun _ : Fin m ↦ eI.symm)
        (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)
    exact hm3.comp ((hfun_unc (Fintype.card I)).comp hm1)
  have hmp2 : MeasurePreserving
      (MeasurableEquiv.arrowCongr' (coordIdxEquiv_cgde I m) (MeasurableEquiv.refl ℝ))
      volume volume :=
    MeasureTheory.volume_preserving_arrowCongr' (coordIdxEquiv_cgde I m)
      (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)
  refine ⟨fun ξ ↦ ?_, hmp2.comp hmp1⟩
  funext k
  have h := (Fintype.equivFin I).symm_apply_apply ((coordIdxEquiv_cgde I m).symm k).1
  exact congrArg (fun i ↦ (ξ i).ofLp ((coordIdxEquiv_cgde I m).symm k).2) h

private lemma covSmoothQuarter_one_identities_cgde
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    let V₀ : Link4D Nc → G := fun _ ↦ 1
    (∀ p_c : Plaquette4D Nc, (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V₀ p_c) = 0) ∧
    (∀ (z : Site4D Nc) (α p q : Fin 4), covCurvGrad F V₀ z α p q = 0) := by
  intro V₀
  have hplaq1 : ∀ p_c : Plaquette4D Nc, plaquetteHolonomy4D V₀ p_c = 1 := fun p_c ↦ by
    unfold plaquetteHolonomy4D V₀; simp
  have hD0 : ∀ p_c : Plaquette4D Nc, (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V₀ p_c) = 0 :=
    fun p_c ↦ by
      have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
      rw [hplaq1, hs1, sub_self]
  have hlog1 : logVec (faithfulRange F) (isClosed_faithfulRange F) (faithfulOnto F (1 : G)) = 0 :=
    by
    have h1 : faithfulOnto F (1 : G) = expEucl (faithfulRange F) (isClosed_faithfulRange F) 0 := by
      apply Subtype.ext; apply Subtype.ext
      change F.rep.ρ 1 = ((expEucl (faithfulRange F) (isClosed_faithfulRange F) 0).1 :
        Matrix (Fin d) (Fin d) ℂ)
      rw [F.rep.ρ_one, expEucl_zero_mat]
    rw [h1, logVec_expEucl _ _ (by rw [norm_zero]; norm_num)]
  have hcurv0 : ∀ (x : Site4D Nc) (μ ν : Fin 4), coarseCurvMat F V₀ x μ ν = 0 := fun x μ ν ↦ by
    unfold coarseCurvMat coarseCurvVec
    by_cases h1 : μ < ν
    · simp only [h1, ↓reduceDIte, hplaq1, hlog1, map_zero, ZeroMemClass.coe_zero]
    · by_cases h2 : ν < μ
      · simp only [h1, h2, ↓reduceDIte, hplaq1, hlog1, neg_zero, map_zero, ZeroMemClass.coe_zero]
      · simp only [h1, h2, ↓reduceDIte, map_zero, ZeroMemClass.coe_zero]
  refine ⟨hD0, fun z α p q ↦ ?_⟩
  unfold covCurvGrad
  rw [hcurv0, hcurv0, Matrix.mul_zero, Matrix.zero_mul, sub_zero]

/-- **`CGDE2` (`covSmoothQuarter_normalized_effectiveAction_detRatio_sandwich`):**
    Complete zero-`A_bg` normalized 1-step effective-action determinant ratio wiring `CSGK4a`
    directly to `CGDE1`: for EVERY compact Lie group `G` with faithful gauge carrier `F`
    (`0 < F.c_R`), every covariantly constant small-field coarse `V`, every `β > 0`, `a ≥ 1`,
    and every Markov parameter `θ ∈ (0, 1)` with tail deficit `δ_tail < 1`, the normalization
    prefactors `freeLinkPartition G F a ^ |Link4D Nc|`, `haarChartConst H hCl ^ |NonTree|`,
    and `(2 * Real.pi) ^ (N_tot / 2)` cancel identically between `V` and `V₀ = 1`, giving:
    `|-Real.log (I_block(V) / I_block(1)) -
      (β * S_W(V) + (1 / 2) * (Real.log H_V.det - Real.log H_1.det))| ≤
      E_tot(V) + E_tot(1) - Real.log (1 - δ_tail)`
    with zero `+(a / 8) * S_W(V)` bare shift! -/
theorem covSmoothQuarter_normalized_effectiveAction_detRatio_sandwich
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (hcR : 0 < F.c_R)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {β a δ_V r_f r_J C_J θ : ℝ}
    (hβ : 0 < β) (ha : 1 ≤ a) (hδ_nn : 0 ≤ δ_V)
    (hrad : 2 * Real.sqrt (2 * δ_V) < faithfulChartExtRadius F)
    (hδ_10 : 12 * Real.sqrt (2 * δ_V) ≤ 1 / 10)
    (hrf_pos : 0 < r_f) (hrf_32 : 32 * r_f ≤ 1)
    (hrf_chart : r_f ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F))
    (hrf_J : r_f ≤ r_J) (hrJ_10 : r_J ≤ 1 / 10) (hCJ : 0 ≤ C_J)
    (hlog_J : ∀ X : lieTangent (faithfulRange F) (isClosed_faithfulRange F),
      frobNorm X.1 ≤ r_J →
      |Real.log (haarExpJacobian X) + (F.c_R / 24) * frobNorm X.1 ^ 2| ≤
        C_J * frobNorm X.1 ^ 4)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {V : Link4D Nc → G}
    (hV : ∀ p_c : Plaquette4D Nc, (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ δ_V)
    (hcov_const : ∀ (z : Site4D Nc) (α p q : Fin 4), covCurvGrad F V z α p q = 0)
    (hsmall_tot : 200 * r_f ^ 2 +
      (48 * δ_V + 30 * r_f * (12 * Real.sqrt (2 * δ_V)) + 12000 * r_f ^ 3) +
      a * (100 * r_f ^ 2) ^ 2 ≤ 1 / 2)
    (htail_lt :
      (1 - θ) ^ (-((Fintype.card (Site4D Nc × CellNonTreeIdx) *
        lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F) : ℕ) : ℝ) / 2) *
        Real.exp (-(θ * (F.c_R / 12) / 2) * r_f ^ 2) < 1) :
    let H := faithfulRange F
    let hCl := isClosed_faithfulRange F
    let m := lieDimSubgroup H hCl
    let I := Site4D Nc × CellNonTreeIdx
    let N_tot := Fintype.card I * m
    let V₀ : Link4D Nc → G := fun _ ↦ 1
    let U_V := extendTreeOne (covSmoothQuarterNonTree F hNf V)
    let U_1 := extendTreeOne (covSmoothQuarterNonTree F hNf V₀)
    let H_V := curvedQuadHessMat F hNf U_V β a
    let H_1 := curvedQuadHessMat F hNf U_1 β a
    let S_W : ℝ := ∑ p_c : Plaquette4D Nc, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c))
    let L_free : ℝ := Real.log (freeLinkPartition G F (a / 2) / freeLinkPartition G F a)
    let r_rem : ℝ := 48 * δ_V + 30 * r_f * (12 * Real.sqrt (2 * δ_V)) + 12000 * r_f ^ 3
    let ε_link : ℝ := 200 * r_f ^ 2 + r_rem + a * (100 * r_f ^ 2) ^ 2
    let E_link : ℝ := 2 * ε_link * L_free +
      a * (r_rem / 2 + 10 * r_f * r_rem + 1000 * r_f ^ 3 + 16000 * r_f ^ 4)
    let E_wilson : ℝ := β * (192000 * (Fintype.card (Plaquette4D Nc) : ℝ) * δ_V ^ (3 / 2 : ℝ) +
      2450 * δ_V * (Fintype.card (Link4D Nf) : ℝ) * r_f +
      240 * (3 * Real.sqrt (2 * δ_V) + r_f) * (Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2)
    let E_tot_V : ℝ := E_wilson + (Fintype.card (Link4D Nc) : ℝ) * E_link +
      C_J * (Fintype.card I : ℝ) * r_f ^ 4
    let r_rem1 : ℝ := 12000 * r_f ^ 3
    let ε_link1 : ℝ := 200 * r_f ^ 2 + r_rem1 + a * (100 * r_f ^ 2) ^ 2
    let E_link1 : ℝ := 2 * ε_link1 * L_free +
      a * (r_rem1 / 2 + 10 * r_f * r_rem1 + 1000 * r_f ^ 3 + 16000 * r_f ^ 4)
    let E_tot_1 : ℝ := β * (240 * r_f * (Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2) +
      (Fintype.card (Link4D Nc) : ℝ) * E_link1 + C_J * (Fintype.card I : ℝ) * r_f ^ 4
    let δ_tail : ℝ :=
      (1 - θ) ^ (-(N_tot : ℝ) / 2) * Real.exp (-(θ * (F.c_R / 12) / 2) * r_f ^ 2)
    let S_cov_of : (Link4D Nc → G) → Set (NonTreeLink4D Nc Nf → G) := fun V' ↦
      { W | ∀ w : NonTreeLink4D Nc Nf,
        faithfulOnto F ((covSmoothQuarterNonTree F hNf V' w)⁻¹ * W w) ∈ expBall H hCl r_f }
    let I_block : (Link4D Nc → G) → ℝ := fun V' ↦
      ∫ W in S_cov_of V',
        stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V' *
          Real.exp (-β * ∑ p : Plaquette4D Nf,
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p)))
        ∂(nonTreeHaar4D G Nc Nf)
    0 < H_V.det ∧ 0 < H_1.det ∧ 0 < I_block V ∧ 0 < I_block V₀ ∧
    |-Real.log (I_block V / I_block V₀) -
        (β * S_W + (1 / 2 : ℝ) * (Real.log H_V.det - Real.log H_1.det))| ≤
      E_tot_V + E_tot_1 - Real.log (1 - δ_tail) := by
  intro H hCl m I N_tot V₀ U_V U_1 H_V H_1 S_W L_free r_rem ε_link E_link E_wilson E_tot_V
    r_rem1 ε_link1 E_link1 E_tot_1 δ_tail S_cov_of I_block
  have ha_nn : 0 ≤ a := by linarith
  have hc_pos : 0 < F.c_R / 12 := by linarith
  have hZa_pos : 0 < freeLinkPartition G F a := (freeLinkPartition_pos G F a).1
  have hZ_pref_pos : 0 < ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
      (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) :=
    mul_pos (inv_pos.mpr (pow_pos hZa_pos _)) (pow_pos (haarChartConst_pos H hCl) _)
  -- Step 1: Apply `CSGK4a` at `V` and at `V₀ = 1` (with `δ_V = 0`).
  have hp_V := covSmoothQuarter_normalized_stapledSaddle_pullback G F hNf hβ ha hδ_nn hrad hδ_10
    hrf_pos hrf_32 hrf_chart hrf_J hrJ_10 hCJ hlog_J hV hcov_const hsmall_tot
  obtain ⟨hV₀_D, hV₀_cov⟩ := covSmoothQuarter_one_identities_cgde F hNf
  have hrad0 : 2 * Real.sqrt (2 * (0 : ℝ)) < faithfulChartExtRadius F := by
    simp only [mul_zero, Real.sqrt_zero]; exact (faithfulChartExtRadius_spec F).1
  have hsmall0 : 200 * r_f ^ 2 +
      (48 * (0 : ℝ) + 30 * r_f * (12 * Real.sqrt (2 * (0 : ℝ))) + 12000 * r_f ^ 3) +
      a * (100 * r_f ^ 2) ^ 2 ≤ 1 / 2 := by
    have hnn : 0 ≤ 48 * δ_V + 30 * r_f * (12 * Real.sqrt (2 * δ_V)) := by positivity
    simp only [mul_zero, Real.sqrt_zero, zero_add]; linarith
  have hp_1 := covSmoothQuarter_normalized_stapledSaddle_pullback G F hNf hβ ha le_rfl hrad0
    (by norm_num) hrf_pos hrf_32 hrf_chart hrf_J hrJ_10 hCJ hlog_J
    (fun p_c ↦ (hV₀_D p_c).le) hV₀_cov hsmall0
  have hSW1 : (∑ p_c : Plaquette4D Nc, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V₀ p_c))) = 0 :=
    Finset.sum_eq_zero fun p_c _ ↦ hV₀_D p_c
  -- Step 2: Convert BOTH ball Gaussian integrals `I_gauss(U_nt)` via `CGDE1` (`e_meas`).
  let B_fluct : Set (I → EuclideanSpace ℝ (Fin m)) := { ξ | ∀ i : I, ‖ξ i‖ < r_f }
  let e_meas : (I → EuclideanSpace ℝ (Fin m)) ≃ᵐ (Fin N_tot → ℝ) :=
    (euclFlattenEquiv I m).trans
      (MeasurableEquiv.arrowCongr' (coordIdxEquiv_cgde I m) (MeasurableEquiv.refl ℝ))
  obtain ⟨he_apply, hmp_e⟩ := measurePreserving_fluctToCoord_cgde I m
  let B_flat : Set (Fin N_tot → ℝ) := e_meas.symm ⁻¹' B_fluct
  have hBf_meas : MeasurableSet B_fluct := by
    have heq : B_fluct = Set.univ.pi (fun _ : I ↦
      Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r_f) := by
      ext ξ; simp only [B_fluct, Set.mem_ofPred_eq, Set.mem_univ_pi, Metric.mem_ball,
        dist_zero_right]
    rw [heq]; exact MeasurableSet.univ_pi fun _ ↦ Metric.isOpen_ball.measurableSet
  have hBflat_meas : MeasurableSet B_flat := e_meas.symm.measurable hBf_meas
  have hBflat_ball : { x : Fin N_tot → ℝ | (∑ k : Fin N_tot, x k ^ 2) < r_f ^ 2 } ⊆ B_flat := by
    intro x hx
    change ∀ i : I, ‖e_meas.symm x i‖ < r_f
    have hsym : e_meas.symm x = coordToFluct_cgde I m x := by
      apply e_meas.injective
      rw [e_meas.apply_symm_apply, he_apply, fluctToCoord_coordToFluct_cgde]
    rw [hsym]; intro i
    have hi_le : ‖coordToFluct_cgde I m x i‖ ^ 2 ≤ ∑ k : Fin N_tot, x k ^ 2 := by
      rw [← sum_norm_sq_eq_sum_coord_sq_cgde]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖coordToFluct_cgde I m x j‖)
        (Finset.mem_univ i)
    have hsq_lt : ‖coordToFluct_cgde I m x i‖ ^ 2 < r_f ^ 2 := lt_of_le_of_lt hi_le hx
    nlinarith [norm_nonneg (coordToFluct_cgde I m x i), hrf_pos]
  have hgauss_eval : ∀ (U_bg : Link4D Nf → G),
      let H_bg := curvedQuadHessMat F hNf U_bg β a
      let I_full := (2 * Real.pi) ^ ((N_tot : ℝ) / 2) * (Real.sqrt H_bg.det)⁻¹
      let Q_bg : (I → EuclideanSpace ℝ (Fin m)) → ℝ := fun ξ ↦
        let X_e := extendTreeZero (fun w ↦ ξ ((nonTreeCellEquiv hNf).symm w))
        let X := treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i))
        (β / 2 : ℝ) * (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U_bg X_e p) ^ 2) +
        (a / 2 : ℝ) * (∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F U_bg X ℓ).1 ^ 2) +
        (F.c_R / 24 : ℝ) * (∑ i : I, ‖ξ i‖ ^ 2)
      0 < H_bg.det ∧
      (1 - δ_tail) * I_full ≤ (∫ ξ in B_fluct, Real.exp (-Q_bg ξ) ∂volume) ∧
      (∫ ξ in B_fluct, Real.exp (-Q_bg ξ) ∂volume) ≤ I_full := by
    intro U_bg H_bg I_full Q_bg
    obtain ⟨hHsymm, hHquad, hHco⟩ :=
      curvedQuadHessMat_isSymm_and_quadForm_eq F hNf U_bg hβ.le ha_nn
    obtain ⟨hdet, _, hlo, hhi⟩ := spd_gaussian_full_and_ball_integral_bounds H_bg hHsymm
      hc_pos hrf_pos.le hθ0 hθ1 hHco hBflat_meas hBflat_ball
    have hint_eq : (∫ ξ in B_fluct, Real.exp (-Q_bg ξ) ∂volume) =
        ∫ x in B_flat, Real.exp (-(1 / 2 : ℝ) * dotProduct x (H_bg.mulVec x)) ∂volume := by
      have hpre : e_meas ⁻¹' B_flat = B_fluct := by
        ext ξ; simp [B_flat]
      have hmp_res : MeasurePreserving e_meas (volume.restrict B_fluct) (volume.restrict B_flat)
        := by
        rw [← hpre]
        exact hmp_e.restrict_preimage hBflat_meas
      have hcomp := hmp_res.integral_comp e_meas.measurableEmbedding
        (fun x : Fin N_tot → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * dotProduct x (H_bg.mulVec x)))
      rw [← hcomp]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      have hξ : e_meas ξ = fluctToCoord_cgde I m ξ := he_apply ξ
      have hq : (1 / 2 : ℝ) * dotProduct (fluctToCoord_cgde I m ξ)
          (H_bg.mulVec (fluctToCoord_cgde I m ξ)) = Q_bg ξ := hHquad ξ
      change Real.exp (-Q_bg ξ) =
        Real.exp (-(1 / 2 : ℝ) * dotProduct (e_meas ξ) (H_bg.mulVec (e_meas ξ)))
      rw [hξ, ← hq]
      congr 1
      ring
    rw [hint_eq]
    exact ⟨hdet, hlo, hhi⟩
  obtain ⟨hdetV, hGV_lo, hGV_hi⟩ := hgauss_eval U_V
  obtain ⟨hdet1, hG1_lo, hG1_hi⟩ := hgauss_eval U_1
  -- Step 3: Cancel `Z_pref` and `(2 * π) ^ (N_tot / 2)` in `I_block V / I_block V₀`!
  have h1mδ : 0 < 1 - δ_tail := by linarith
  have hpi_pos : 0 < (2 * Real.pi) ^ ((N_tot : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hIF_V_pos : 0 < (2 * Real.pi) ^ ((N_tot : ℝ) / 2) * (Real.sqrt H_V.det)⁻¹ :=
    mul_pos hpi_pos (inv_pos.mpr (Real.sqrt_pos.mpr hdetV))
  have hIF_1_pos : 0 < (2 * Real.pi) ^ ((N_tot : ℝ) / 2) * (Real.sqrt H_1.det)⁻¹ :=
    mul_pos hpi_pos (inv_pos.mpr (Real.sqrt_pos.mpr hdet1))
  have hIV_lo : ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
      (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) *
      Real.exp (-β * S_W - E_tot_V) *
      ((1 - δ_tail) * ((2 * Real.pi) ^ ((N_tot : ℝ) / 2) * (Real.sqrt H_V.det)⁻¹)) ≤
      I_block V :=
    (mul_le_mul_of_nonneg_left hGV_lo (mul_nonneg hZ_pref_pos.le (Real.exp_pos _).le)).trans hp_V.1
  have hIV_hi : I_block V ≤ ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
      (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) *
      Real.exp (-β * S_W + E_tot_V) *
      ((2 * Real.pi) ^ ((N_tot : ℝ) / 2) * (Real.sqrt H_V.det)⁻¹) :=
    hp_V.2.trans (mul_le_mul_of_nonneg_left hGV_hi (mul_nonneg hZ_pref_pos.le (Real.exp_pos _).le))
  have hE1_eq : (β * (192000 * (Fintype.card (Plaquette4D Nc) : ℝ) * (0 : ℝ) ^ (3 / 2 : ℝ) +
      2450 * (0 : ℝ) * (Fintype.card (Link4D Nf) : ℝ) * r_f +
      240 * (3 * Real.sqrt (2 * (0 : ℝ)) + r_f) * (Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2) +
      (Fintype.card (Link4D Nc) : ℝ) *
        (2 * (200 * r_f ^ 2 +
            (48 * (0 : ℝ) + 30 * r_f * (12 * Real.sqrt (2 * (0 : ℝ))) + 12000 * r_f ^ 3) +
            a * (100 * r_f ^ 2) ^ 2) * L_free +
          a * ((48 * (0 : ℝ) + 30 * r_f * (12 * Real.sqrt (2 * (0 : ℝ))) + 12000 * r_f ^ 3) / 2 +
            10 * r_f * (48 * (0 : ℝ) + 30 * r_f * (12 * Real.sqrt (2 * (0 : ℝ))) +
              12000 * r_f ^ 3) + 1000 * r_f ^ 3 + 16000 * r_f ^ 4)) +
      C_J * (Fintype.card I : ℝ) * r_f ^ 4) = E_tot_1 := by
    dsimp only [E_tot_1, E_link1, ε_link1, r_rem1]
    simp only [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), mul_zero, zero_mul,
      Real.sqrt_zero, zero_add]
  have hI1_lo : ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
      (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) *
      Real.exp (-E_tot_1) *
      ((1 - δ_tail) * ((2 * Real.pi) ^ ((N_tot : ℝ) / 2) * (Real.sqrt H_1.det)⁻¹)) ≤
      I_block V₀ := by
    have h1 := hp_1.1
    rw [hSW1, mul_zero, zero_sub, hE1_eq] at h1
    exact (mul_le_mul_of_nonneg_left hG1_lo (mul_nonneg hZ_pref_pos.le (Real.exp_pos _).le)).trans
      h1
  have hI1_hi : I_block V₀ ≤ ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
      (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) *
      Real.exp E_tot_1 *
      ((2 * Real.pi) ^ ((N_tot : ℝ) / 2) * (Real.sqrt H_1.det)⁻¹) := by
    have h2 := hp_1.2
    rw [hSW1, mul_zero, zero_add, hE1_eq] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left hG1_hi (mul_nonneg hZ_pref_pos.le (Real.exp_pos
      _).le))
  have hIV_pos : 0 < I_block V :=
    lt_of_lt_of_le (mul_pos (mul_pos hZ_pref_pos (Real.exp_pos _)) (mul_pos h1mδ hIF_V_pos)) hIV_lo
  have hI1_pos : 0 < I_block V₀ :=
    lt_of_lt_of_le (mul_pos (mul_pos hZ_pref_pos (Real.exp_pos _)) (mul_pos h1mδ hIF_1_pos)) hI1_lo
  -- Compute exact cancelled lower/upper ratios for `I_block V / I_block V₀`.
  have hrat_lo : Real.exp (-β * S_W - E_tot_V - E_tot_1) * (1 - δ_tail) *
      ((Real.sqrt H_V.det)⁻¹ / (Real.sqrt H_1.det)⁻¹) ≤ I_block V / I_block V₀ := by
    have hch_ne : haarChartConst H hCl ≠ 0 := (haarChartConst_pos H hCl).ne'
    have hstep := div_le_div₀ hIV_pos.le hIV_lo hI1_pos hI1_hi
    refine (le_of_eq ?_).trans hstep
    have hz_ne : (((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
        (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf))) ≠ 0 := hZ_pref_pos.ne'
    have hpi_ne : (2 * Real.pi) ^ ((N_tot : ℝ) / 2) ≠ 0 := hpi_pos.ne'
    have hrtV_ne : Real.sqrt H_V.det ≠ 0 := (Real.sqrt_pos.mpr hdetV).ne'
    have hrt1_ne : Real.sqrt H_1.det ≠ 0 := (Real.sqrt_pos.mpr hdet1).ne'
    rw [show -β * S_W - E_tot_V - E_tot_1 = (-β * S_W - E_tot_V) + (-E_tot_1) by ring,
      Real.exp_add, Real.exp_neg]
    field_simp [hz_ne, hch_ne, hpi_ne, hrtV_ne, hrt1_ne, (Real.exp_pos E_tot_1).ne']
  have hrat_hi : I_block V / I_block V₀ ≤
      Real.exp (-β * S_W + E_tot_V + E_tot_1) * (1 - δ_tail)⁻¹ *
        ((Real.sqrt H_V.det)⁻¹ / (Real.sqrt H_1.det)⁻¹) := by
    have hden_pos : 0 < ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
        (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) *
        Real.exp (-E_tot_1) *
        ((1 - δ_tail) * ((2 * Real.pi) ^ ((N_tot : ℝ) / 2) * (Real.sqrt H_1.det)⁻¹)) :=
      mul_pos (mul_pos hZ_pref_pos (Real.exp_pos _)) (mul_pos h1mδ hIF_1_pos)
    have hch_ne : haarChartConst H hCl ≠ 0 := (haarChartConst_pos H hCl).ne'
    have hstep := div_le_div₀ (hIV_pos.le.trans hIV_hi) hIV_hi hden_pos hI1_lo
    refine hstep.trans (le_of_eq ?_)
    have hz_ne : (((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
        (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf))) ≠ 0 := hZ_pref_pos.ne'
    have hpi_ne : (2 * Real.pi) ^ ((N_tot : ℝ) / 2) ≠ 0 := hpi_pos.ne'
    have hrtV_ne : Real.sqrt H_V.det ≠ 0 := (Real.sqrt_pos.mpr hdetV).ne'
    have hrt1_ne : Real.sqrt H_1.det ≠ 0 := (Real.sqrt_pos.mpr hdet1).ne'
    rw [show -β * S_W + E_tot_V + E_tot_1 = (-β * S_W + E_tot_V) - (-E_tot_1) by ring,
      Real.exp_sub]
    field_simp [hz_ne, hch_ne, hpi_ne, hrtV_ne, hrt1_ne, h1mδ.ne', (Real.exp_pos (-E_tot_1)).ne']
  have hlog_rt : Real.log ((Real.sqrt H_V.det)⁻¹ / (Real.sqrt H_1.det)⁻¹) =
      -(1 / 2 : ℝ) * (Real.log H_V.det - Real.log H_1.det) := by
    rw [Real.log_div (inv_ne_zero (Real.sqrt_pos.mpr hdetV).ne')
        (inv_ne_zero (Real.sqrt_pos.mpr hdet1).ne'),
      Real.log_inv, Real.log_inv, Real.log_sqrt hdetV.le, Real.log_sqrt hdet1.le]
    ring
  have hlog_lo := Real.log_le_log
    (mul_pos (mul_pos (Real.exp_pos _) h1mδ)
      (div_pos (inv_pos.mpr (Real.sqrt_pos.mpr hdetV)) (inv_pos.mpr (Real.sqrt_pos.mpr hdet1))))
    hrat_lo
  rw [Real.log_mul (mul_pos (Real.exp_pos _) h1mδ).ne'
      (div_pos (inv_pos.mpr (Real.sqrt_pos.mpr hdetV))
        (inv_pos.mpr (Real.sqrt_pos.mpr hdet1))).ne',
    Real.log_mul (Real.exp_pos _).ne' h1mδ.ne', Real.log_exp, hlog_rt] at hlog_lo
  have hlog_hi := Real.log_le_log (div_pos hIV_pos hI1_pos) hrat_hi
  rw [Real.log_mul (mul_pos (Real.exp_pos _) (inv_pos.mpr h1mδ)).ne'
      (div_pos (inv_pos.mpr (Real.sqrt_pos.mpr hdetV))
        (inv_pos.mpr (Real.sqrt_pos.mpr hdet1))).ne',
    Real.log_mul (Real.exp_pos _).ne' (inv_pos.mpr h1mδ).ne', Real.log_exp,
    Real.log_inv, hlog_rt] at hlog_hi
  refine ⟨hdetV, hdet1, hIV_pos, hI1_pos, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- **`CGDE2c` (`covSmoothQuarter_normalized_effectiveAction_detRatio_sandwich_of_coercive`):**
    the statement of `CGDE2` with a coercivity constant `c > 0` of the two matrices as a
    hypothesis in the place of the constant `F.c_R / 12` of `CGDE1b`: FROM
    `c * ∑ x_i² ≤ xᵀ H_V x` and `c * ∑ x_i² ≤ xᵀ H_1 x` for every `x`, and the tail term
    `δ_tail = (1 - θ) ^ (-N_tot / 2) * exp (-(θ * c / 2) * r_f ^ 2) < 1`, the bound of `CGDE2`
    holds with that `δ_tail`. With `c = F.c_R / 12` it is `CGDE2`. -/
theorem covSmoothQuarter_normalized_effectiveAction_detRatio_sandwich_of_coercive
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {β a δ_V r_f r_J C_J θ c : ℝ}
    (hβ : 0 < β) (ha : 1 ≤ a) (hδ_nn : 0 ≤ δ_V)
    (hrad : 2 * Real.sqrt (2 * δ_V) < faithfulChartExtRadius F)
    (hδ_10 : 12 * Real.sqrt (2 * δ_V) ≤ 1 / 10)
    (hrf_pos : 0 < r_f) (hrf_32 : 32 * r_f ≤ 1)
    (hrf_chart : r_f ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F))
    (hrf_J : r_f ≤ r_J) (hrJ_10 : r_J ≤ 1 / 10) (hCJ : 0 ≤ C_J)
    (hlog_J : ∀ X : lieTangent (faithfulRange F) (isClosed_faithfulRange F),
      frobNorm X.1 ≤ r_J →
      |Real.log (haarExpJacobian X) + (F.c_R / 24) * frobNorm X.1 ^ 2| ≤
        C_J * frobNorm X.1 ^ 4)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hc : 0 < c)
    {V : Link4D Nc → G}
    (hV : ∀ p_c : Plaquette4D Nc, (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ δ_V)
    (hcov_const : ∀ (z : Site4D Nc) (α p q : Fin 4), covCurvGrad F V z α p q = 0)
    (hsmall_tot : 200 * r_f ^ 2 +
      (48 * δ_V + 30 * r_f * (12 * Real.sqrt (2 * δ_V)) + 12000 * r_f ^ 3) +
      a * (100 * r_f ^ 2) ^ 2 ≤ 1 / 2)
    (htail_lt :
      (1 - θ) ^ (-((Fintype.card (Site4D Nc × CellNonTreeIdx) *
        lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F) : ℕ) : ℝ) / 2) *
        Real.exp (-(θ * c / 2) * r_f ^ 2) < 1)
    (hco_V : ∀ x : Fin (Fintype.card (Site4D Nc × CellNonTreeIdx) *
        lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) → ℝ,
      c * (∑ i, x i ^ 2) ≤ dotProduct x
        ((curvedQuadHessMat F hNf (extendTreeOne (covSmoothQuarterNonTree F hNf V)) β a).mulVec
          x))
    (hco_1 : ∀ x : Fin (Fintype.card (Site4D Nc × CellNonTreeIdx) *
        lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) → ℝ,
      c * (∑ i, x i ^ 2) ≤ dotProduct x
        ((curvedQuadHessMat F hNf
          (extendTreeOne (covSmoothQuarterNonTree F hNf (fun _ : Link4D Nc ↦ (1 : G)))) β
            a).mulVec x)) :
    let H := faithfulRange F
    let hCl := isClosed_faithfulRange F
    let m := lieDimSubgroup H hCl
    let I := Site4D Nc × CellNonTreeIdx
    let N_tot := Fintype.card I * m
    let V₀ : Link4D Nc → G := fun _ ↦ 1
    let U_V := extendTreeOne (covSmoothQuarterNonTree F hNf V)
    let U_1 := extendTreeOne (covSmoothQuarterNonTree F hNf V₀)
    let H_V := curvedQuadHessMat F hNf U_V β a
    let H_1 := curvedQuadHessMat F hNf U_1 β a
    let S_W : ℝ := ∑ p_c : Plaquette4D Nc, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c))
    let L_free : ℝ := Real.log (freeLinkPartition G F (a / 2) / freeLinkPartition G F a)
    let r_rem : ℝ := 48 * δ_V + 30 * r_f * (12 * Real.sqrt (2 * δ_V)) + 12000 * r_f ^ 3
    let ε_link : ℝ := 200 * r_f ^ 2 + r_rem + a * (100 * r_f ^ 2) ^ 2
    let E_link : ℝ := 2 * ε_link * L_free +
      a * (r_rem / 2 + 10 * r_f * r_rem + 1000 * r_f ^ 3 + 16000 * r_f ^ 4)
    let E_wilson : ℝ := β * (192000 * (Fintype.card (Plaquette4D Nc) : ℝ) * δ_V ^ (3 / 2 : ℝ) +
      2450 * δ_V * (Fintype.card (Link4D Nf) : ℝ) * r_f +
      240 * (3 * Real.sqrt (2 * δ_V) + r_f) * (Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2)
    let E_tot_V : ℝ := E_wilson + (Fintype.card (Link4D Nc) : ℝ) * E_link +
      C_J * (Fintype.card I : ℝ) * r_f ^ 4
    let r_rem1 : ℝ := 12000 * r_f ^ 3
    let ε_link1 : ℝ := 200 * r_f ^ 2 + r_rem1 + a * (100 * r_f ^ 2) ^ 2
    let E_link1 : ℝ := 2 * ε_link1 * L_free +
      a * (r_rem1 / 2 + 10 * r_f * r_rem1 + 1000 * r_f ^ 3 + 16000 * r_f ^ 4)
    let E_tot_1 : ℝ := β * (240 * r_f * (Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2) +
      (Fintype.card (Link4D Nc) : ℝ) * E_link1 + C_J * (Fintype.card I : ℝ) * r_f ^ 4
    let δ_tail : ℝ :=
      (1 - θ) ^ (-(N_tot : ℝ) / 2) * Real.exp (-(θ * c / 2) * r_f ^ 2)
    let S_cov_of : (Link4D Nc → G) → Set (NonTreeLink4D Nc Nf → G) := fun V' ↦
      { W | ∀ w : NonTreeLink4D Nc Nf,
        faithfulOnto F ((covSmoothQuarterNonTree F hNf V' w)⁻¹ * W w) ∈ expBall H hCl r_f }
    let I_block : (Link4D Nc → G) → ℝ := fun V' ↦
      ∫ W in S_cov_of V',
        stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V' *
          Real.exp (-β * ∑ p : Plaquette4D Nf,
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p)))
        ∂(nonTreeHaar4D G Nc Nf)
    0 < H_V.det ∧ 0 < H_1.det ∧ 0 < I_block V ∧ 0 < I_block V₀ ∧
    |-Real.log (I_block V / I_block V₀) -
        (β * S_W + (1 / 2 : ℝ) * (Real.log H_V.det - Real.log H_1.det))| ≤
      E_tot_V + E_tot_1 - Real.log (1 - δ_tail) := by
  intro H hCl m I N_tot V₀ U_V U_1 H_V H_1 S_W L_free r_rem ε_link E_link E_wilson E_tot_V
    r_rem1 ε_link1 E_link1 E_tot_1 δ_tail S_cov_of I_block
  have ha_nn : 0 ≤ a := by linarith
  have hZa_pos : 0 < freeLinkPartition G F a := (freeLinkPartition_pos G F a).1
  have hZ_pref_pos : 0 < ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
      (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) :=
    mul_pos (inv_pos.mpr (pow_pos hZa_pos _)) (pow_pos (haarChartConst_pos H hCl) _)
  -- Step 1: Apply `CSGK4a` at `V` and at `V₀ = 1` (with `δ_V = 0`).
  have hp_V := covSmoothQuarter_normalized_stapledSaddle_pullback G F hNf hβ ha hδ_nn hrad hδ_10
    hrf_pos hrf_32 hrf_chart hrf_J hrJ_10 hCJ hlog_J hV hcov_const hsmall_tot
  obtain ⟨hV₀_D, hV₀_cov⟩ := covSmoothQuarter_one_identities_cgde F hNf
  have hrad0 : 2 * Real.sqrt (2 * (0 : ℝ)) < faithfulChartExtRadius F := by
    simp only [mul_zero, Real.sqrt_zero]; exact (faithfulChartExtRadius_spec F).1
  have hsmall0 : 200 * r_f ^ 2 +
      (48 * (0 : ℝ) + 30 * r_f * (12 * Real.sqrt (2 * (0 : ℝ))) + 12000 * r_f ^ 3) +
      a * (100 * r_f ^ 2) ^ 2 ≤ 1 / 2 := by
    have hnn : 0 ≤ 48 * δ_V + 30 * r_f * (12 * Real.sqrt (2 * δ_V)) := by positivity
    simp only [mul_zero, Real.sqrt_zero, zero_add]; linarith
  have hp_1 := covSmoothQuarter_normalized_stapledSaddle_pullback G F hNf hβ ha le_rfl hrad0
    (by norm_num) hrf_pos hrf_32 hrf_chart hrf_J hrJ_10 hCJ hlog_J
    (fun p_c ↦ (hV₀_D p_c).le) hV₀_cov hsmall0
  have hSW1 : (∑ p_c : Plaquette4D Nc, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V₀ p_c))) = 0 :=
    Finset.sum_eq_zero fun p_c _ ↦ hV₀_D p_c
  -- Step 2: Convert BOTH ball Gaussian integrals `I_gauss(U_nt)` via `CGDE1` (`e_meas`).
  let B_fluct : Set (I → EuclideanSpace ℝ (Fin m)) := { ξ | ∀ i : I, ‖ξ i‖ < r_f }
  let e_meas : (I → EuclideanSpace ℝ (Fin m)) ≃ᵐ (Fin N_tot → ℝ) :=
    (euclFlattenEquiv I m).trans
      (MeasurableEquiv.arrowCongr' (coordIdxEquiv_cgde I m) (MeasurableEquiv.refl ℝ))
  obtain ⟨he_apply, hmp_e⟩ := measurePreserving_fluctToCoord_cgde I m
  let B_flat : Set (Fin N_tot → ℝ) := e_meas.symm ⁻¹' B_fluct
  have hBf_meas : MeasurableSet B_fluct := by
    have heq : B_fluct = Set.univ.pi (fun _ : I ↦
      Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r_f) := by
      ext ξ; simp only [B_fluct, Set.mem_ofPred_eq, Set.mem_univ_pi, Metric.mem_ball,
        dist_zero_right]
    rw [heq]; exact MeasurableSet.univ_pi fun _ ↦ Metric.isOpen_ball.measurableSet
  have hBflat_meas : MeasurableSet B_flat := e_meas.symm.measurable hBf_meas
  have hBflat_ball : { x : Fin N_tot → ℝ | (∑ k : Fin N_tot, x k ^ 2) < r_f ^ 2 } ⊆ B_flat := by
    intro x hx
    change ∀ i : I, ‖e_meas.symm x i‖ < r_f
    have hsym : e_meas.symm x = coordToFluct_cgde I m x := by
      apply e_meas.injective
      rw [e_meas.apply_symm_apply, he_apply, fluctToCoord_coordToFluct_cgde]
    rw [hsym]; intro i
    have hi_le : ‖coordToFluct_cgde I m x i‖ ^ 2 ≤ ∑ k : Fin N_tot, x k ^ 2 := by
      rw [← sum_norm_sq_eq_sum_coord_sq_cgde]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖coordToFluct_cgde I m x j‖)
        (Finset.mem_univ i)
    have hsq_lt : ‖coordToFluct_cgde I m x i‖ ^ 2 < r_f ^ 2 := lt_of_le_of_lt hi_le hx
    nlinarith [norm_nonneg (coordToFluct_cgde I m x i), hrf_pos]
  have hgauss_eval : ∀ (U_bg : Link4D Nf → G),
      (∀ x : Fin N_tot → ℝ, c * (∑ i, x i ^ 2) ≤
        dotProduct x ((curvedQuadHessMat F hNf U_bg β a).mulVec x)) →
      let H_bg := curvedQuadHessMat F hNf U_bg β a
      let I_full := (2 * Real.pi) ^ ((N_tot : ℝ) / 2) * (Real.sqrt H_bg.det)⁻¹
      let Q_bg : (I → EuclideanSpace ℝ (Fin m)) → ℝ := fun ξ ↦
        let X_e := extendTreeZero (fun w ↦ ξ ((nonTreeCellEquiv hNf).symm w))
        let X := treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i))
        (β / 2 : ℝ) * (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U_bg X_e p) ^ 2) +
        (a / 2 : ℝ) * (∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F U_bg X ℓ).1 ^ 2) +
        (F.c_R / 24 : ℝ) * (∑ i : I, ‖ξ i‖ ^ 2)
      0 < H_bg.det ∧
      (1 - δ_tail) * I_full ≤ (∫ ξ in B_fluct, Real.exp (-Q_bg ξ) ∂volume) ∧
      (∫ ξ in B_fluct, Real.exp (-Q_bg ξ) ∂volume) ≤ I_full := by
    intro U_bg hco H_bg I_full Q_bg
    obtain ⟨hHsymm, hHquad, _⟩ :=
      curvedQuadHessMat_isSymm_and_quadForm_eq F hNf U_bg hβ.le ha_nn
    obtain ⟨hdet, _, hlo, hhi⟩ := spd_gaussian_full_and_ball_integral_bounds H_bg hHsymm
      hc hrf_pos.le hθ0 hθ1 hco hBflat_meas hBflat_ball
    have hint_eq : (∫ ξ in B_fluct, Real.exp (-Q_bg ξ) ∂volume) =
        ∫ x in B_flat, Real.exp (-(1 / 2 : ℝ) * dotProduct x (H_bg.mulVec x)) ∂volume := by
      have hpre : e_meas ⁻¹' B_flat = B_fluct := by
        ext ξ; simp [B_flat]
      have hmp_res : MeasurePreserving e_meas (volume.restrict B_fluct) (volume.restrict B_flat)
        := by
        rw [← hpre]
        exact hmp_e.restrict_preimage hBflat_meas
      have hcomp := hmp_res.integral_comp e_meas.measurableEmbedding
        (fun x : Fin N_tot → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * dotProduct x (H_bg.mulVec x)))
      rw [← hcomp]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      have hξ : e_meas ξ = fluctToCoord_cgde I m ξ := he_apply ξ
      have hq : (1 / 2 : ℝ) * dotProduct (fluctToCoord_cgde I m ξ)
          (H_bg.mulVec (fluctToCoord_cgde I m ξ)) = Q_bg ξ := hHquad ξ
      change Real.exp (-Q_bg ξ) =
        Real.exp (-(1 / 2 : ℝ) * dotProduct (e_meas ξ) (H_bg.mulVec (e_meas ξ)))
      rw [hξ, ← hq]
      congr 1
      ring
    rw [hint_eq]
    exact ⟨hdet, hlo, hhi⟩
  obtain ⟨hdetV, hGV_lo, hGV_hi⟩ := hgauss_eval U_V hco_V
  obtain ⟨hdet1, hG1_lo, hG1_hi⟩ := hgauss_eval U_1 hco_1
  -- Step 3: Cancel `Z_pref` and `(2 * π) ^ (N_tot / 2)` in `I_block V / I_block V₀`!
  have h1mδ : 0 < 1 - δ_tail := by linarith
  have hpi_pos : 0 < (2 * Real.pi) ^ ((N_tot : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hIF_V_pos : 0 < (2 * Real.pi) ^ ((N_tot : ℝ) / 2) * (Real.sqrt H_V.det)⁻¹ :=
    mul_pos hpi_pos (inv_pos.mpr (Real.sqrt_pos.mpr hdetV))
  have hIF_1_pos : 0 < (2 * Real.pi) ^ ((N_tot : ℝ) / 2) * (Real.sqrt H_1.det)⁻¹ :=
    mul_pos hpi_pos (inv_pos.mpr (Real.sqrt_pos.mpr hdet1))
  have hIV_lo : ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
      (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) *
      Real.exp (-β * S_W - E_tot_V) *
      ((1 - δ_tail) * ((2 * Real.pi) ^ ((N_tot : ℝ) / 2) * (Real.sqrt H_V.det)⁻¹)) ≤
      I_block V :=
    (mul_le_mul_of_nonneg_left hGV_lo (mul_nonneg hZ_pref_pos.le (Real.exp_pos _).le)).trans hp_V.1
  have hIV_hi : I_block V ≤ ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
      (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) *
      Real.exp (-β * S_W + E_tot_V) *
      ((2 * Real.pi) ^ ((N_tot : ℝ) / 2) * (Real.sqrt H_V.det)⁻¹) :=
    hp_V.2.trans (mul_le_mul_of_nonneg_left hGV_hi (mul_nonneg hZ_pref_pos.le (Real.exp_pos _).le))
  have hE1_eq : (β * (192000 * (Fintype.card (Plaquette4D Nc) : ℝ) * (0 : ℝ) ^ (3 / 2 : ℝ) +
      2450 * (0 : ℝ) * (Fintype.card (Link4D Nf) : ℝ) * r_f +
      240 * (3 * Real.sqrt (2 * (0 : ℝ)) + r_f) * (Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2) +
      (Fintype.card (Link4D Nc) : ℝ) *
        (2 * (200 * r_f ^ 2 +
            (48 * (0 : ℝ) + 30 * r_f * (12 * Real.sqrt (2 * (0 : ℝ))) + 12000 * r_f ^ 3) +
            a * (100 * r_f ^ 2) ^ 2) * L_free +
          a * ((48 * (0 : ℝ) + 30 * r_f * (12 * Real.sqrt (2 * (0 : ℝ))) + 12000 * r_f ^ 3) / 2 +
            10 * r_f * (48 * (0 : ℝ) + 30 * r_f * (12 * Real.sqrt (2 * (0 : ℝ))) +
              12000 * r_f ^ 3) + 1000 * r_f ^ 3 + 16000 * r_f ^ 4)) +
      C_J * (Fintype.card I : ℝ) * r_f ^ 4) = E_tot_1 := by
    dsimp only [E_tot_1, E_link1, ε_link1, r_rem1]
    simp only [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), mul_zero, zero_mul,
      Real.sqrt_zero, zero_add]
  have hI1_lo : ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
      (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) *
      Real.exp (-E_tot_1) *
      ((1 - δ_tail) * ((2 * Real.pi) ^ ((N_tot : ℝ) / 2) * (Real.sqrt H_1.det)⁻¹)) ≤
      I_block V₀ := by
    have h1 := hp_1.1
    rw [hSW1, mul_zero, zero_sub, hE1_eq] at h1
    exact (mul_le_mul_of_nonneg_left hG1_lo (mul_nonneg hZ_pref_pos.le (Real.exp_pos _).le)).trans
      h1
  have hI1_hi : I_block V₀ ≤ ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
      (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) *
      Real.exp E_tot_1 *
      ((2 * Real.pi) ^ ((N_tot : ℝ) / 2) * (Real.sqrt H_1.det)⁻¹) := by
    have h2 := hp_1.2
    rw [hSW1, mul_zero, zero_add, hE1_eq] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left hG1_hi (mul_nonneg hZ_pref_pos.le (Real.exp_pos
      _).le))
  have hIV_pos : 0 < I_block V :=
    lt_of_lt_of_le (mul_pos (mul_pos hZ_pref_pos (Real.exp_pos _)) (mul_pos h1mδ hIF_V_pos)) hIV_lo
  have hI1_pos : 0 < I_block V₀ :=
    lt_of_lt_of_le (mul_pos (mul_pos hZ_pref_pos (Real.exp_pos _)) (mul_pos h1mδ hIF_1_pos)) hI1_lo
  -- Compute exact cancelled lower/upper ratios for `I_block V / I_block V₀`.
  have hrat_lo : Real.exp (-β * S_W - E_tot_V - E_tot_1) * (1 - δ_tail) *
      ((Real.sqrt H_V.det)⁻¹ / (Real.sqrt H_1.det)⁻¹) ≤ I_block V / I_block V₀ := by
    have hch_ne : haarChartConst H hCl ≠ 0 := (haarChartConst_pos H hCl).ne'
    have hstep := div_le_div₀ hIV_pos.le hIV_lo hI1_pos hI1_hi
    refine (le_of_eq ?_).trans hstep
    have hz_ne : (((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
        (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf))) ≠ 0 := hZ_pref_pos.ne'
    have hpi_ne : (2 * Real.pi) ^ ((N_tot : ℝ) / 2) ≠ 0 := hpi_pos.ne'
    have hrtV_ne : Real.sqrt H_V.det ≠ 0 := (Real.sqrt_pos.mpr hdetV).ne'
    have hrt1_ne : Real.sqrt H_1.det ≠ 0 := (Real.sqrt_pos.mpr hdet1).ne'
    rw [show -β * S_W - E_tot_V - E_tot_1 = (-β * S_W - E_tot_V) + (-E_tot_1) by ring,
      Real.exp_add, Real.exp_neg]
    field_simp [hz_ne, hch_ne, hpi_ne, hrtV_ne, hrt1_ne, (Real.exp_pos E_tot_1).ne']
  have hrat_hi : I_block V / I_block V₀ ≤
      Real.exp (-β * S_W + E_tot_V + E_tot_1) * (1 - δ_tail)⁻¹ *
        ((Real.sqrt H_V.det)⁻¹ / (Real.sqrt H_1.det)⁻¹) := by
    have hden_pos : 0 < ((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
        (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) *
        Real.exp (-E_tot_1) *
        ((1 - δ_tail) * ((2 * Real.pi) ^ ((N_tot : ℝ) / 2) * (Real.sqrt H_1.det)⁻¹)) :=
      mul_pos (mul_pos hZ_pref_pos (Real.exp_pos _)) (mul_pos h1mδ hIF_1_pos)
    have hch_ne : haarChartConst H hCl ≠ 0 := (haarChartConst_pos H hCl).ne'
    have hstep := div_le_div₀ (hIV_pos.le.trans hIV_hi) hIV_hi hden_pos hI1_lo
    refine hstep.trans (le_of_eq ?_)
    have hz_ne : (((freeLinkPartition G F a) ^ (Fintype.card (Link4D Nc)))⁻¹ *
        (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf))) ≠ 0 := hZ_pref_pos.ne'
    have hpi_ne : (2 * Real.pi) ^ ((N_tot : ℝ) / 2) ≠ 0 := hpi_pos.ne'
    have hrtV_ne : Real.sqrt H_V.det ≠ 0 := (Real.sqrt_pos.mpr hdetV).ne'
    have hrt1_ne : Real.sqrt H_1.det ≠ 0 := (Real.sqrt_pos.mpr hdet1).ne'
    rw [show -β * S_W + E_tot_V + E_tot_1 = (-β * S_W + E_tot_V) - (-E_tot_1) by ring,
      Real.exp_sub]
    field_simp [hz_ne, hch_ne, hpi_ne, hrtV_ne, hrt1_ne, h1mδ.ne', (Real.exp_pos (-E_tot_1)).ne']
  have hlog_rt : Real.log ((Real.sqrt H_V.det)⁻¹ / (Real.sqrt H_1.det)⁻¹) =
      -(1 / 2 : ℝ) * (Real.log H_V.det - Real.log H_1.det) := by
    rw [Real.log_div (inv_ne_zero (Real.sqrt_pos.mpr hdetV).ne')
        (inv_ne_zero (Real.sqrt_pos.mpr hdet1).ne'),
      Real.log_inv, Real.log_inv, Real.log_sqrt hdetV.le, Real.log_sqrt hdet1.le]
    ring
  have hlog_lo := Real.log_le_log
    (mul_pos (mul_pos (Real.exp_pos _) h1mδ)
      (div_pos (inv_pos.mpr (Real.sqrt_pos.mpr hdetV)) (inv_pos.mpr (Real.sqrt_pos.mpr hdet1))))
    hrat_lo
  rw [Real.log_mul (mul_pos (Real.exp_pos _) h1mδ).ne'
      (div_pos (inv_pos.mpr (Real.sqrt_pos.mpr hdetV))
        (inv_pos.mpr (Real.sqrt_pos.mpr hdet1))).ne',
    Real.log_mul (Real.exp_pos _).ne' h1mδ.ne', Real.log_exp, hlog_rt] at hlog_lo
  have hlog_hi := Real.log_le_log (div_pos hIV_pos hI1_pos) hrat_hi
  rw [Real.log_mul (mul_pos (Real.exp_pos _) (inv_pos.mpr h1mδ)).ne'
      (div_pos (inv_pos.mpr (Real.sqrt_pos.mpr hdetV))
        (inv_pos.mpr (Real.sqrt_pos.mpr hdet1))).ne',
    Real.log_mul (Real.exp_pos _).ne' (inv_pos.mpr h1mδ).ne', Real.log_exp,
    Real.log_inv, hlog_rt] at hlog_hi
  refine ⟨hdetV, hdet1, hIV_pos, hI1_pos, abs_le.mpr ⟨by linarith, by linarith⟩⟩


/-- **The bound of the Jacobian for a simple group (`haarExpJacobian_log_bound_of_simple`).**
    For a compact connected simple Lie group with a faithful carrier, the hypothesis `hlog_J`
    of `CGDE2` and `CGDE2c` holds at `r_J = 1 / 10` with one constant `C_J > 0`: it is
    `log_haarExpJacobian_expansion` of root 480, read at the carrier
    `FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith`, whose range is the carrier range of `L`
    and whose constant `c_R` is `killingRatio L`. -/
theorem haarExpJacobian_log_bound_of_simple
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    ∃ C_J : ℝ, 0 < C_J ∧
      ∀ X : lieTangent (faithfulRange (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith))
          (isClosed_faithfulRange (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)),
        frobNorm X.1 ≤ 1 / 10 →
        |Real.log (haarExpJacobian X) +
            ((FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).c_R / 24) * frobNorm X.1 ^ 2| ≤
          C_J * frobNorm X.1 ^ 4 := by
  obtain ⟨C, hC, h⟩ := log_haarExpJacobian_expansion L
  exact ⟨C, hC, h⟩

/-! ### The matrix at the unit field is coercive with a constant that grows with the couplings -/

/-- The transport of a tangent vector by the unit element is the vector. -/
private lemma faithfulAdjointConj_one_cgde {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (Y : F.lieAlg) : faithfulAdjointConj F 1 Y = Y := by
  apply Subtype.ext
  simp [faithfulAdjointConj, F.rep.ρ_one]

/-- At the unit field the covariant curl of a plaquette is the image, under the chart of the
    tangent space, of the flat curl of the chart coordinates. -/
private lemma covPlaqCurl_one_cgde {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {N : Fin 4 → ℕ}
    (X : Link4D N →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))))
    (p : Plaquette4D N) :
    covPlaqCurl F (fun _ ↦ (1 : G)) X p =
      (chartToLie (faithfulRange F) (isClosed_faithfulRange F) (linPlaqCurl X p)).1 := by
  unfold covPlaqCurl linPlaqCurl
  simp only [mul_one, inv_one, F.rep.ρ_one, Matrix.one_mul, map_add, map_sub,
    Submodule.coe_add, Submodule.coe_sub]

/-- At the unit field the transported sum along a stapled path is the flat sum along the path. -/
private lemma covStapledPathCurl_one_cgde {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nf Nc : Fin 4 → ℕ}
    (X : Link4D Nf → F.lieAlg) (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    covStapledPathCurl F (fun _ ↦ (1 : G)) X ℓ η σ = linStapledPath X ℓ η σ := by
  unfold covStapledPathCurl stapledPathSteps linStapledPath linFwdTrans linLongTwoStep linCondStep
  cases h0 : η (σ 0) <;> cases h1 : η (σ 1) <;> cases h2 : η (σ 2) <;> cases h3 : η (σ 3) <;>
    simp [signedStepsTransportList, faithfulAdjointConj_one_cgde] <;> abel

/-- At the unit field the mean over the 192 stapled paths is the flat mean. -/
private lemma covStapledMeanCurl_one_cgde {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nf Nc : Fin 4 → ℕ}
    (X : Link4D Nf → F.lieAlg) (ℓ : Link4D Nc) :
    covStapledMeanCurl F (fun _ ↦ (1 : G)) X ℓ = linStapledAvg X ℓ := by
  unfold covStapledMeanCurl linStapledAvg
  simp only [covStapledPathCurl_one_cgde]

/-- The flat mean over the stapled paths commutes with a linear map. -/
private lemma linStapledAvg_map_cgde {E E' : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup E'] [Module ℝ E'] (T : E →ₗ[ℝ] E') {Nf Nc : Fin 4 → ℕ}
    (A : Link4D Nf → E) (ℓ : Link4D Nc) :
    linStapledAvg (fun e ↦ T (A e)) ℓ = T (linStapledAvg A ℓ) := by
  unfold linStapledAvg linStapledPath linFwdTrans linLongTwoStep linCondStep
  simp only [map_smul, map_sum, map_add, map_sub]
  congr 1
  refine Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  cases η (σ 0) <;> cases η (σ 1) <;> cases η (σ 2) <;> cases η (σ 3) <;> simp

/-- The chart of the tangent space into the Lie algebra of a faithful carrier, as a linear map. -/
private noncomputable def chartFaithfulLM_cgde {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [T2Space G] {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)))
      →ₗ[ℝ] F.lieAlg where
  toFun := chartToFaithfulLie F
  map_add' x y := by
    apply Subtype.ext
    simp [chartToFaithfulLie]
  map_smul' c x := by
    apply Subtype.ext
    simp [chartToFaithfulLie]

/-- **The matrix at the unit field is coercive (`curvedQuadHessMat_one_coercive`).** For
    `β > 0`, `a > 0` and every vector `x` of chart coordinates of the non-tree links,
    `(min (β / 46208) (a / 32) + F.c_R / 12) * ∑ x_k² ≤ xᵀ H_1 x`, with `H_1` the matrix
    `curvedQuadHessMat` at the unit field. At the unit field the covariant curl and the mean
    over the stapled paths are the flat ones, and root 485
    (`nonTree_plaq_stapled_quadratic_coercive`) bounds the flat forms on the non-tree links of
    every torus from below. -/
theorem curvedQuadHessMat_one_coercive
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {β a : ℝ} (hβ : 0 < β) (ha : 0 < a)
    (x : Fin (Fintype.card (Site4D Nc × CellNonTreeIdx) *
      lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) → ℝ) :
    (min (β / 46208) (a / 32) + F.c_R / 12) * (∑ k, x k ^ 2) ≤
      dotProduct x ((curvedQuadHessMat F hNf (fun _ ↦ (1 : G)) β a).mulVec x) := by
  obtain ⟨_, hquad, _⟩ :=
    curvedQuadHessMat_isSymm_and_quadForm_eq F hNf (fun _ ↦ (1 : G)) hβ.le ha.le
  have hq := hquad (coordToFluct_cgde (Site4D Nc × CellNonTreeIdx)
    (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) x)
  dsimp only at hq
  rw [fluctToCoord_coordToFluct_cgde] at hq
  set ξ := coordToFluct_cgde (Site4D Nc × CellNonTreeIdx)
    (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) x with hξ
  set X_e : Link4D Nf →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))) :=
    extendTreeZero (fun w ↦ ξ ((nonTreeCellEquiv hNf).symm w)) with hXe
  have hXT : treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i)) =
      fun e ↦ chartFaithfulLM_cgde F (X_e e) := by
    funext e
    rw [hXe]
    unfold treeZeroLieEmbed extendTreeZero
    split_ifs with he
    · exact (map_zero (chartFaithfulLM_cgde F)).symm
    · rfl
  have hc : ∀ p : Plaquette4D Nf,
      frobNorm (covPlaqCurl F (fun _ ↦ (1 : G)) X_e p) = ‖linPlaqCurl X_e p‖ := fun p ↦ by
    rw [covPlaqCurl_one_cgde, frobNorm_chartToLie]
  have hs : ∀ ℓ : Link4D Nc,
      frobNorm (covStapledMeanCurl F (fun _ ↦ (1 : G))
        (treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i))) ℓ).1 =
        ‖linStapledAvg X_e ℓ‖ := fun ℓ ↦ by
    rw [covStapledMeanCurl_one_cgde, hXT, linStapledAvg_map_cgde]
    exact frobNorm_chartToLie _ _ _
  simp only [hc, hs] at hq
  have hOL := nonTree_plaq_stapled_quadratic_coercive hNf (a := a / β) (div_pos ha hβ)
    (fun w ↦ ξ ((nonTreeCellEquiv hNf).symm w))
  rw [← hXe] at hOL
  have hsumW : (∑ w : NonTreeLink4D Nc Nf, ‖ξ ((nonTreeCellEquiv hNf).symm w)‖ ^ 2) =
      ∑ i : Site4D Nc × CellNonTreeIdx, ‖ξ i‖ ^ 2 :=
    Equiv.sum_comp (nonTreeCellEquiv hNf).symm (fun i ↦ ‖ξ i‖ ^ 2)
  have hsumξ : (∑ i : Site4D Nc × CellNonTreeIdx, ‖ξ i‖ ^ 2) = ∑ k, x k ^ 2 :=
    sum_norm_sq_eq_sum_coord_sq_cgde _ _ x
  rw [hsumW, hsumξ] at hOL
  rw [hsumξ] at hq
  have hconst : β * nonTreeCoercivityConst (a / β) = min (β / 46208) (a / 32) := by
    unfold nonTreeCoercivityConst
    rw [mul_min_of_nonneg _ _ hβ.le]
    congr 1
    · ring
    · field_simp
  have hmul := mul_le_mul_of_nonneg_left hOL hβ.le
  have hab : β * (a / β) = a := mul_div_cancel₀ a hβ.ne'
  rw [← mul_assoc, hconst, mul_add, ← mul_assoc, hab] at hmul
  linarith

/-- **The quadratic form of the block Hessian in the fluctuation fields
    (`curvedQuadHessMat_quadForm_exists`).** For every background `U_nt`, `β ≥ 0`, `a ≥ 0` and
    every coordinate vector `x` there is a fluctuation field `ξ` on the non-tree links of the
    cells with `∑ ‖ξ i‖² = ∑ x_k²` and
    `xᵀ H x = β ∑_p ‖covPlaqCurl‖² + a ∑_ℓ ‖covStapledMeanCurl‖² + (c_R / 12) ∑ ‖ξ i‖²`,
    the two sums taken at the extension of `ξ` by zero on the tree links. -/
theorem curvedQuadHessMat_quadForm_exists
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (U_nt : Link4D Nf → G) {β a : ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a)
    (x : Fin (Fintype.card (Site4D Nc × CellNonTreeIdx) *
      lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) → ℝ) :
    ∃ ξ : Site4D Nc × CellNonTreeIdx →
        EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))),
      (∑ i, ‖ξ i‖ ^ 2) = ∑ k, x k ^ 2 ∧
      dotProduct x ((curvedQuadHessMat F hNf U_nt β a).mulVec x) =
        β * (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U_nt
          (extendTreeZero (fun w ↦ ξ ((nonTreeCellEquiv hNf).symm w))) p) ^ 2) +
        a * (∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F U_nt
          (treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i))) ℓ).1 ^ 2) +
        F.c_R / 12 * (∑ i, ‖ξ i‖ ^ 2) := by
  obtain ⟨_, hquad, _⟩ := curvedQuadHessMat_isSymm_and_quadForm_eq F hNf U_nt hβ ha
  have hq := hquad (coordToFluct_cgde (Site4D Nc × CellNonTreeIdx)
    (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) x)
  dsimp only at hq
  rw [fluctToCoord_coordToFluct_cgde] at hq
  refine ⟨coordToFluct_cgde (Site4D Nc × CellNonTreeIdx)
    (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) x,
    sum_norm_sq_eq_sum_coord_sq_cgde _ _ x, ?_⟩
  linarith

end CGDE2

/-! ## Section 3 (`CGDE3`): Unconditional Odd-Taylor `log det` & Local `R`-Ball Trace Floor -/

section CGDE3

/-- Shared symmetric-coercive inverse square root and congruent diagonalization helper. -/
private lemma spd_congruent_spectral_cgde
    {n : ℕ} (H₀ H : Matrix (Fin n) (Fin n) ℝ)
    (hH₀_symm : H₀.IsSymm) (hH_symm : H.IsSymm)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hH₀_co : ∀ x : Fin n → ℝ, c₀ * (∑ i : Fin n, x i ^ 2) ≤ dotProduct x (H₀.mulVec x))
    (hH_co : ∀ x : Fin n → ℝ, c₁ * (∑ i : Fin n, x i ^ 2) ≤ dotProduct x (H.mulVec x)) :
    ∃ (S Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
      0 < H₀.det ∧ 0 < H.det ∧ S.IsSymm ∧ S * S = H₀⁻¹ ∧ S * H₀ * S = 1 ∧
      S.det ^ 2 = H₀.det⁻¹ ∧ Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧
      S * H * S = Q * Matrix.diagonal lam * Qᵀ ∧
      (∀ k : Fin n, 0 < lam k) ∧
      (∀ k : Fin n, lam k =
        dotProduct (S.mulVec (Q.mulVec (Pi.single k 1)))
          (H.mulVec (S.mulVec (Q.mulVec (Pi.single k 1)))) ∧
        dotProduct (S.mulVec (Q.mulVec (Pi.single k 1)))
          (H₀.mulVec (S.mulVec (Q.mulVec (Pi.single k 1)))) = 1) := by
  have hspec_pos : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (hSymm : A.IsSymm) {c : ℝ}, 0 < c →
      (∀ x : Fin n → ℝ, c * (∑ i : Fin n, x i ^ 2) ≤ dotProduct x (A.mulVec x)) →
      ∃ S : Matrix (Fin n) (Fin n) ℝ,
        0 < A.det ∧ S.IsSymm ∧ S * S = A⁻¹ ∧ S * A * S = 1 ∧ S.det ^ 2 = A.det⁻¹ := by
    intro A hSymm c hc hco
    have hAh : A.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hSymm
    obtain ⟨U, hUtU, hUUt, hspec⟩ := Aperanton.ClusterTrace.spectral_data A hAh
    have hUtU' : Uᵀ * U = 1 := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hUtU
    have hUUt' : U * Uᵀ = 1 := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hUUt
    have hspec' : A = U * Matrix.diagonal hAh.eigenvalues * Uᵀ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hspec
    have hev_pos : ∀ k : Fin n, c ≤ hAh.eigenvalues k := fun k ↦ by
      let ek : Fin n → ℝ := Pi.single k 1
      have hnorm : (∑ i : Fin n, (U.mulVec ek i) ^ 2) = 1 := by
        have hdp : (∑ i : Fin n, (U.mulVec ek i) ^ 2) = dotProduct (U.mulVec ek) (U.mulVec ek) :=
          Finset.sum_congr rfl fun _ _ ↦ sq _
        rw [hdp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
          hUtU', Matrix.one_mulVec]
        unfold dotProduct; rw [Finset.sum_eq_single k]
        · simp [ek]
        · intro j _ hj; simp [ek, hj]
        · intro h; exact absurd (Finset.mem_univ k) h
      have hq : dotProduct (U.mulVec ek) (A.mulVec (U.mulVec ek)) = hAh.eigenvalues k := by
        have hAU : A * U = U * Matrix.diagonal hAh.eigenvalues := by
          calc A * U = U * Matrix.diagonal hAh.eigenvalues * Uᵀ * U := congrArg (· * U) hspec'
            _ = U * Matrix.diagonal hAh.eigenvalues * (Uᵀ * U) := by rw [Matrix.mul_assoc]
            _ = U * Matrix.diagonal hAh.eigenvalues := by rw [hUtU', Matrix.mul_one]
        have hAv : A.mulVec (U.mulVec ek) =
            U.mulVec ((Matrix.diagonal hAh.eigenvalues).mulVec ek) := by
          calc A.mulVec (U.mulVec ek) = (A * U).mulVec ek := Matrix.mulVec_mulVec _ _ _
            _ = (U * Matrix.diagonal hAh.eigenvalues).mulVec ek := by rw [hAU]
            _ = U.mulVec ((Matrix.diagonal hAh.eigenvalues).mulVec ek) :=
                (Matrix.mulVec_mulVec _ _ _).symm
        rw [hAv, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
          hUtU', Matrix.one_mulVec]
        unfold dotProduct; rw [Finset.sum_eq_single k]
        · simp [ek]
        · intro j _ hj; simp [ek, hj]
        · intro h; exact absurd (Finset.mem_univ k) h
      have h1 := hco (U.mulVec ek)
      rw [hnorm, mul_one, hq] at h1; exact h1
    have hdet_pos : 0 < A.det := by
      rw [hAh.det_eq_prod_eigenvalues]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      exact Finset.prod_pos fun k _ ↦ lt_of_lt_of_le hc (hev_pos k)
    let S : Matrix (Fin n) (Fin n) ℝ :=
      U * Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹) * Uᵀ
    have hS_symm : S.IsSymm := by
      dsimp only [S]
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    have hSS : S * S = U * Matrix.diagonal (fun k ↦ (hAh.eigenvalues k)⁻¹) * Uᵀ := by
      dsimp only [S]
      calc (U * Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹) * Uᵀ) *
            (U * Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹) * Uᵀ)
          = U * (Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹) *
              Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹)) * Uᵀ := by
                simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hUtU', Matrix.one_mul]
        _ = U * Matrix.diagonal (fun k ↦ (hAh.eigenvalues k)⁻¹) * Uᵀ := by
              have hdiag : Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹) *
                  Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹) =
                  Matrix.diagonal (fun k ↦ (hAh.eigenvalues k)⁻¹) := by
                rw [Matrix.diagonal_mul_diagonal]
                congr 1; funext k
                rw [← mul_inv, Real.mul_self_sqrt (lt_of_lt_of_le hc (hev_pos k)).le]
              rw [hdiag]
    have hASS : A * (S * S) = 1 := by
      rw [hspec', hSS]
      calc (U * Matrix.diagonal hAh.eigenvalues * Uᵀ) *
            (U * Matrix.diagonal (fun k ↦ (hAh.eigenvalues k)⁻¹) * Uᵀ)
          = U * (Matrix.diagonal hAh.eigenvalues *
              Matrix.diagonal (fun k ↦ (hAh.eigenvalues k)⁻¹)) * Uᵀ := by
                simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hUtU', Matrix.one_mul]
        _ = U * 1 * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              have hd : Matrix.diagonal (fun k ↦ hAh.eigenvalues k * (hAh.eigenvalues k)⁻¹) = 1 :=
                by
                rw [← Matrix.diagonal_one]; congr 1; ext k
                exact mul_inv_cancel₀ (lt_of_lt_of_le hc (hev_pos k)).ne'
              rw [hd]
        _ = 1 := by rw [Matrix.mul_one, hUUt']
    have hSS_inv : S * S = A⁻¹ := (Matrix.inv_eq_right_inv hASS).symm
    have hSAS : S * A * S = 1 := by
      have hA' : S * A * S = S * (U * Matrix.diagonal hAh.eigenvalues * Uᵀ) * S :=
        congrArg (fun B ↦ S * B * S) hspec'
      rw [hA']
      dsimp only [S]
      calc (U * Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹) * Uᵀ) *
            (U * Matrix.diagonal hAh.eigenvalues * Uᵀ) *
            (U * Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹) * Uᵀ)
          = U * (Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹) *
              Matrix.diagonal hAh.eigenvalues *
              Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹)) * Uᵀ := by
                simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hUtU', Matrix.one_mul]
        _ = U * 1 * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
              have hd : Matrix.diagonal (fun k ↦ (Real.sqrt (hAh.eigenvalues k))⁻¹ *
                  hAh.eigenvalues k * (Real.sqrt (hAh.eigenvalues k))⁻¹) = 1 := by
                rw [← Matrix.diagonal_one]; congr 1; ext k
                have hk : 0 < hAh.eigenvalues k := lt_of_lt_of_le hc (hev_pos k)
                have hrt : Real.sqrt (hAh.eigenvalues k) ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
                have hss : Real.sqrt (hAh.eigenvalues k) * Real.sqrt (hAh.eigenvalues k) =
                    hAh.eigenvalues k := Real.mul_self_sqrt hk.le
                calc (Real.sqrt (hAh.eigenvalues k))⁻¹ * hAh.eigenvalues k *
                      (Real.sqrt (hAh.eigenvalues k))⁻¹
                    = (Real.sqrt (hAh.eigenvalues k))⁻¹ *
                        (Real.sqrt (hAh.eigenvalues k) * Real.sqrt (hAh.eigenvalues k)) *
                        (Real.sqrt (hAh.eigenvalues k))⁻¹ := by rw [hss]
                  _ = 1 := by
                      rw [← mul_assoc, inv_mul_cancel₀ hrt, one_mul, mul_inv_cancel₀ hrt]
              rw [hd]
        _ = 1 := by rw [Matrix.mul_one, hUUt']
    have hSdet : S.det ^ 2 = A.det⁻¹ := by
      have h1 : S.det ^ 2 * A.det = 1 := by
        calc S.det ^ 2 * A.det = (S.det * A.det) * S.det := by ring
          _ = (S * A * S).det := by rw [Matrix.det_mul (S * A) S, Matrix.det_mul S A]
          _ = 1 := by rw [hSAS, Matrix.det_one]
      exact eq_inv_of_mul_eq_one_left h1
    exact ⟨S, hdet_pos, hS_symm, hSS_inv, hSAS, hSdet⟩
  obtain ⟨S, hH₀_det, hSs, hSS, hSAS, hSdet⟩ := hspec_pos H₀ hH₀_symm hc₀ hH₀_co
  obtain ⟨_, hH_det, _, _, _, _⟩ := hspec_pos H hH_symm hc₁ hH_co
  let M : Matrix (Fin n) (Fin n) ℝ := S * H * S
  have hMs : M.IsSymm := by
    dsimp only [M]; rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hSs, hH_symm,
      Matrix.mul_assoc]
  have hMh : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hMs
  obtain ⟨Q, hQtQ, hQQt, hMspec⟩ := Aperanton.ClusterTrace.spectral_data M hMh
  have hQtQ' : Qᵀ * Q = 1 := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQtQ
  have hQQt' : Q * Qᵀ = 1 := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQQt
  have hMspec' : M = Q * Matrix.diagonal hMh.eigenvalues * Qᵀ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hMspec
  have hM_ev_quad : ∀ k : Fin n,
      hMh.eigenvalues k = dotProduct (S.mulVec (Q.mulVec (Pi.single k 1)))
        (H.mulVec (S.mulVec (Q.mulVec (Pi.single k 1)))) ∧
      dotProduct (S.mulVec (Q.mulVec (Pi.single k 1)))
        (H₀.mulVec (S.mulVec (Q.mulVec (Pi.single k 1)))) = 1 := fun k ↦ by
    let ek : Fin n → ℝ := Pi.single k 1
    let u := Q.mulVec ek
    have hu_norm : dotProduct u u = 1 := by
      dsimp only [u]; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, hQtQ', Matrix.one_mulVec]
      unfold dotProduct; rw [Finset.sum_eq_single k]
      · simp [ek]
      · intro j _ hj; simp [ek, hj]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hMu : dotProduct u (M.mulVec u) = hMh.eigenvalues k := by
      dsimp only [u]
      have hMQ : M * Q = Q * Matrix.diagonal hMh.eigenvalues := by
        calc M * Q = Q * Matrix.diagonal hMh.eigenvalues * Qᵀ * Q := congrArg (· * Q) hMspec'
          _ = Q * Matrix.diagonal hMh.eigenvalues * (Qᵀ * Q) := by rw [Matrix.mul_assoc]
          _ = Q * Matrix.diagonal hMh.eigenvalues := by rw [hQtQ', Matrix.mul_one]
      have hMv : M.mulVec (Q.mulVec ek) =
          Q.mulVec ((Matrix.diagonal hMh.eigenvalues).mulVec ek) := by
        calc M.mulVec (Q.mulVec ek) = (M * Q).mulVec ek := Matrix.mulVec_mulVec _ _ _
          _ = (Q * Matrix.diagonal hMh.eigenvalues).mulVec ek := by rw [hMQ]
          _ = Q.mulVec ((Matrix.diagonal hMh.eigenvalues).mulVec ek) :=
              (Matrix.mulVec_mulVec _ _ _).symm
      rw [hMv, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        hQtQ', Matrix.one_mulVec]
      unfold dotProduct; rw [Finset.sum_eq_single k]
      · simp [ek]
      · intro j _ hj; simp [ek, hj]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hSt : ∀ C : Matrix (Fin n) (Fin n) ℝ,
        dotProduct (S.mulVec u) (C.mulVec (S.mulVec u)) =
          dotProduct u ((S * C * S).mulVec u) := fun C ↦ by
      have hSt' : Sᵀ = S := hSs
      calc dotProduct (S.mulVec u) (C.mulVec (S.mulVec u))
          = dotProduct (Sᵀ.mulVec u) (C.mulVec (S.mulVec u)) := by rw [hSt']
        _ = dotProduct (Matrix.vecMul u S) (C.mulVec (S.mulVec u)) := by
              rw [Matrix.mulVec_transpose]
        _ = dotProduct u (S.mulVec (C.mulVec (S.mulVec u))) :=
              (Matrix.dotProduct_mulVec u S _).symm
        _ = dotProduct u ((S * C * S).mulVec u) := by
              rw [Matrix.mulVec_mulVec (S.mulVec u) S C, Matrix.mulVec_mulVec u (S * C) S]
    refine ⟨?_, ?_⟩
    · rw [hSt H]; exact hMu.symm
    · rw [hSt H₀, hSAS, Matrix.one_mulVec]; exact hu_norm
  have hM_ev_pos : ∀ k : Fin n, 0 < hMh.eigenvalues k := fun k ↦ by
    rw [(hM_ev_quad k).1]
    set v := S.mulVec (Q.mulVec (Pi.single k 1))
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hq := (hM_ev_quad k).2
      change dotProduct v (H₀.mulVec v) = 1 at hq
      rw [hv0, Matrix.mulVec_zero, dotProduct_zero] at hq
      norm_num at hq
    have hsum_pos : 0 < ∑ i : Fin n, v i ^ 2 := by
      obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv_ne
      exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (v j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    exact lt_of_lt_of_le (mul_pos hc₁ hsum_pos) (hH_co v)
  exact ⟨S, Q, hMh.eigenvalues, hH₀_det, hH_det, hSs, hSS, hSAS, hSdet, hQtQ', hQQt',
    hMspec', hM_ev_pos, hM_ev_quad⟩

private lemma trace_congruent_pow_eq_cgde {n : ℕ}
    (S Δ : Matrix (Fin n) (Fin n) ℝ) :
    ∀ m : ℕ, ((S * S * Δ) ^ (m + 1)).trace = ((S * Δ * S) ^ (m + 1)).trace := by
  have hshift : ∀ m : ℕ, (S * S * Δ) ^ (m + 1) = S * ((S * Δ * S) ^ m * (S * Δ)) := by
    intro m; induction m with
    | zero => simp [Matrix.mul_assoc]
    | succ k ih =>
        rw [pow_succ, ih, pow_succ]
        simp only [Matrix.mul_assoc]
  intro m
  rw [hshift m, Matrix.trace_mul_comm]
  have hr : (S * Δ * S) ^ m * (S * Δ) * S = (S * Δ * S) ^ (m + 1) := by
    rw [pow_succ]; simp only [Matrix.mul_assoc]
  rw [hr]

private lemma trace_orth_diag_pow_cgde {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQtQ : Qᵀ * Q = 1) (d_v : Fin n → ℝ) :
    ∀ m : ℕ, ((Q * Matrix.diagonal d_v * Qᵀ) ^ (m + 1)).trace = ∑ i : Fin n, d_v i ^ (m + 1) := by
  have hpow : ∀ m : ℕ,
      (Q * Matrix.diagonal d_v * Qᵀ) ^ (m + 1) =
        Q * Matrix.diagonal (fun i ↦ d_v i ^ (m + 1)) * Qᵀ := by
    intro m; induction m with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, ih]
        calc (Q * Matrix.diagonal (fun i ↦ d_v i ^ (k + 1)) * Qᵀ) *
              (Q * Matrix.diagonal d_v * Qᵀ)
            = Q * (Matrix.diagonal (fun i ↦ d_v i ^ (k + 1)) * Matrix.diagonal d_v) * Qᵀ := by
                simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQtQ, Matrix.one_mul]
          _ = Q * Matrix.diagonal (fun i ↦ d_v i ^ (k + 1 + 1)) * Qᵀ := by
                rw [Matrix.diagonal_mul_diagonal]; congr 2
  intro m; rw [hpow m]
  calc (Q * Matrix.diagonal (fun i ↦ d_v i ^ (m + 1)) * Qᵀ).trace
      = (Qᵀ * (Q * Matrix.diagonal (fun i ↦ d_v i ^ (m + 1)))).trace := Matrix.trace_mul_comm _ _
    _ = (Matrix.diagonal (fun i ↦ d_v i ^ (m + 1))).trace := by
          rw [← Matrix.mul_assoc, hQtQ, Matrix.one_mul]
    _ = ∑ i : Fin n, d_v i ^ (m + 1) := by simp [Matrix.trace]

private lemma oddTaylor_log_upper_scalar_cgde {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : -1 < y) :
    Real.log (1 + y) ≤
      ∑ j ∈ Finset.range (2 * k - 1), ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) * y ^ (j + 1) := by
  set m : ℕ := 2 * k - 1
  have hm_odd : Odd m := ⟨k - 1, by omega⟩
  let f : ℝ → ℝ := fun t ↦
    (∑ j ∈ Finset.range m, ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) * t ^ (j + 1)) - Real.log (1 + t)
  have hf0 : f 0 = 0 := by
    dsimp only [f]; simp [Real.log_one]
  have hf_deriv : ∀ t : ℝ, -1 < t → HasDerivAt f (t ^ m / (1 + t)) t := fun t ht ↦ by
    have ht1 : 1 + t ≠ 0 := by linarith
    have hsum_d : HasDerivAt
        (fun s : ℝ ↦ ∑ j ∈ Finset.range m, ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) * s ^ (j + 1))
        (∑ j ∈ Finset.range m, (-t) ^ j) t := by
      have hterm : ∀ j ∈ Finset.range m,
          HasDerivAt (fun s : ℝ ↦ ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) * s ^ (j + 1))
            ((-t) ^ j) t := fun j _ ↦ by
        have hp := (hasDerivAt_pow (j + 1) t).const_mul ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ))
        refine hp.congr_deriv ?_
        have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
        rw [Nat.add_sub_cancel, neg_pow t j, ← mul_assoc, div_mul_cancel₀ _ hne]
      exact HasDerivAt.fun_sum hterm
    have hlog_d : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      simpa using h1.log ht1
    refine (hsum_d.sub hlog_d).congr_deriv ?_
    have hgeom : (∑ j ∈ Finset.range m, (-t) ^ j) * (1 + t) = 1 - (-t) ^ m := by
      have h1 := geom_sum_mul (-t) m
      have h2 : (-t) - 1 = -(1 + t) := by ring
      rw [h2] at h1; linarith
    have hneg_pow : (-t) ^ m = -t ^ m := hm_odd.neg_pow t
    have hsum_eq : (∑ j ∈ Finset.range m, (-t) ^ j) = (1 + t ^ m) / (1 + t) := by
      rw [eq_div_iff ht1, hgeom, hneg_pow]; ring
    rw [hsum_eq, ← sub_div]
    congr 1; ring
  have hcont_on : ∀ a b : ℝ, -1 < a → a ≤ b →
      IntervalIntegrable (fun t : ℝ ↦ t ^ m / (1 + t)) volume a b := fun a b ha hab ↦ by
    have hc : ContinuousOn (fun t : ℝ ↦ t ^ m / (1 + t)) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      refine (continuous_pow m).continuousOn.div (continuous_const.add continuous_id).continuousOn
        ?_
      intro t ht; linarith [ht.1]
    exact hc.intervalIntegrable
  suffices hge : 0 ≤ f y by dsimp only [f] at hge; linarith
  rcases le_or_gt 0 y with hy0 | hy0
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := y)
      (f := f) (f' := fun t ↦ t ^ m / (1 + t))
      (fun t ht ↦ by
        rw [Set.uIcc_of_le hy0] at ht; exact hf_deriv t (by linarith [ht.1]))
      (hcont_on 0 y (by norm_num) hy0)
    rw [hf0, sub_zero] at hftc
    rw [← hftc]
    exact intervalIntegral.integral_nonneg hy0 fun t ht ↦
      div_nonneg (pow_nonneg ht.1 m) (by linarith [ht.1])
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y) (b := (0 : ℝ))
      (f := f) (f' := fun t ↦ t ^ m / (1 + t))
      (fun t ht ↦ by
        rw [Set.uIcc_of_le hy0.le] at ht; exact hf_deriv t (by linarith [ht.1]))
      (hcont_on y 0 hy hy0.le)
    rw [hf0, zero_sub] at hftc
    have hnonpos : (∫ t in y..(0 : ℝ), t ^ m / (1 + t)) ≤ 0 := by
      have h1 : 0 ≤ ∫ t in y..(0 : ℝ), -(t ^ m / (1 + t)) :=
        intervalIntegral.integral_nonneg hy0.le fun t ht ↦ by
          have hnum : t ^ m ≤ 0 := by
            have hnt : 0 ≤ (-t) ^ m := pow_nonneg (by linarith [ht.2]) m
            rw [hm_odd.neg_pow] at hnt; linarith
          have h2 := div_nonpos_of_nonpos_of_nonneg hnum (by linarith [ht.1] : (0 : ℝ) ≤ 1 + t)
          linarith
      rw [intervalIntegral.integral_neg] at h1
      linarith
    linarith

/-- **`CGDE3a` (`posDef_logDet_oddTaylor_upper_bound` — `THEOREM ODD-TAYLOR-LOGDET`):**
    Unconditional all-SPD-cone odd-order Taylor upper bound on `(1 / 2) * log (H.det / H₀.det)`
    (ZERO `r < 1` or `‖Y‖ < 1` norm hypothesis!): for EVERY `n : ℕ`, EVERY symmetric coercive
    `H₀, H : Matrix (Fin n) (Fin n) ℝ`, and EVERY `k : ℕ` (`1 ≤ k`), letting `Y := H₀⁻¹ * (H - H₀)`:
    `(1 / 2) * (Real.log H.det - Real.log H₀.det) ≤
      (1 / 2) * ∑ j ∈ Finset.range (2 * k - 1), ((-1)^j / (j + 1)) * (Y ^ (j + 1)).trace`. -/
theorem posDef_logDet_oddTaylor_upper_bound
    {n : ℕ} (H₀ H : Matrix (Fin n) (Fin n) ℝ)
    (hH₀_symm : H₀.IsSymm) (hH_symm : H.IsSymm)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hH₀_co : ∀ x : Fin n → ℝ, c₀ * (∑ i : Fin n, x i ^ 2) ≤ dotProduct x (H₀.mulVec x))
    (hH_co : ∀ x : Fin n → ℝ, c₁ * (∑ i : Fin n, x i ^ 2) ≤ dotProduct x (H.mulVec x))
    {k : ℕ} (hk : 1 ≤ k) :
    let Y : Matrix (Fin n) (Fin n) ℝ := H₀⁻¹ * (H - H₀)
    0 < H₀.det ∧ 0 < H.det ∧
    (1 / 2 : ℝ) * (Real.log H.det - Real.log H₀.det) ≤
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range (2 * k - 1),
        ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) * (Y ^ (j + 1)).trace := by
  intro Y
  obtain ⟨S, Q, lam, hH₀_det, hH_det, _, hSS, hSAS, hSdet, hQtQ, hQQt, hMspec, hlam_pos, _⟩ :=
    spd_congruent_spectral_cgde H₀ H hH₀_symm hH_symm hc₀ hc₁ hH₀_co hH_co
  let M : Matrix (Fin n) (Fin n) ℝ := S * H * S
  have hM_det : M.det = H.det / H₀.det := by
    dsimp only [M]
    rw [Matrix.det_mul, Matrix.det_mul, show S.det * H.det * S.det = S.det ^ 2 * H.det by ring,
      hSdet, inv_mul_eq_div]
  have hM_det_prod : M.det = ∏ i : Fin n, lam i := by
    change (S * H * S).det = _
    rw [hMspec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hQdet : Q.det * Qᵀ.det = 1 := by
      rw [← Matrix.det_mul, hQQt, Matrix.det_one]
    calc Q.det * (∏ i : Fin n, lam i) * Qᵀ.det
        = (Q.det * Qᵀ.det) * (∏ i : Fin n, lam i) := by ring
      _ = ∏ i : Fin n, lam i := by rw [hQdet, one_mul]
  have hlog_eq : Real.log H.det - Real.log H₀.det = ∑ i : Fin n, Real.log (lam i) := by
    rw [← Real.log_div hH_det.ne' hH₀_det.ne', ← hM_det, hM_det_prod]
    exact Real.log_prod fun i _ ↦ (hlam_pos i).ne'
  have hM1_spec : S * (H - H₀) * S = Q * Matrix.diagonal (fun i ↦ lam i - 1) * Qᵀ := by
    have h1 : S * (H - H₀) * S = M - 1 := by
      dsimp only [M]; rw [Matrix.mul_sub, Matrix.sub_mul, hSAS]
    rw [h1]; change S * H * S - 1 = _; rw [hMspec, ← hQQt]
    have hd : Matrix.diagonal lam - 1 = Matrix.diagonal (fun i ↦ lam i - 1) := by
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_sub]
    calc Q * Matrix.diagonal lam * Qᵀ - Q * Qᵀ
        = Q * (Matrix.diagonal lam - 1) * Qᵀ := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      _ = _ := by rw [hd]
  have htr_pow : ∀ j : ℕ, (Y ^ (j + 1)).trace = ∑ i : Fin n, (lam i - 1) ^ (j + 1) := fun j ↦ by
    dsimp only [Y]; rw [← hSS, trace_congruent_pow_eq_cgde S (H - H₀) j, hM1_spec]
    exact trace_orth_diag_pow_cgde Q hQtQ (fun i ↦ lam i - 1) j
  refine ⟨hH₀_det, hH_det, ?_⟩
  rw [hlog_eq]
  have hrhs : (∑ j ∈ Finset.range (2 * k - 1),
      ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) * (Y ^ (j + 1)).trace) =
      ∑ i : Fin n, ∑ j ∈ Finset.range (2 * k - 1),
        ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) * (lam i - 1) ^ (j + 1) := by
    simp_rw [htr_pow, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hrhs]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hsc := oddTaylor_log_upper_scalar_cgde hk (y := lam i - 1) (by linarith [hlam_pos i])
  rwa [show 1 + (lam i - 1) = lam i by ring] at hsc

/-- **`CGDE3b` (`posDef_logDet_cubic_upper_and_local_trace_floor`):**
    1. Exact cubic `k = 2` unconditional SPD upper bound (`Pass 45` `#264`):
       `(1 / 2) * (Real.log H.det - Real.log H₀.det) ≤
          (1 / 2) * Y.trace - (1 / 4) * (Y ^ 2).trace + (1 / 6) * (Y ^ 3).trace`;
    2. Exact **volume-uniform local `R`-ball subset trace floor** (`Pass 47A` `#265`): for ANY
       symmetric inverse square root `S` (`S.IsSymm`, `S * S = H₀⁻¹`) and ANY local pair subset
       `E_loc : Finset (Fin n × Fin n)`:
       `∑ p ∈ E_loc, (S * (H - H₀) * S) p.1 p.2 ^ 2 ≤ (Y ^ 2).trace`,
       immediately yielding `(1 / 2) * (Real.log H.det - Real.log H₀.det) ≤
         (1 / 2) * Y.trace - (1 / 4) * ∑ p ∈ E_loc, (S * (H - H₀) * S) p.1 p.2 ^ 2 +
         (1 / 6) * (Y ^ 3).trace`! -/
theorem posDef_logDet_cubic_upper_and_local_trace_floor
    {n : ℕ} (H₀ H : Matrix (Fin n) (Fin n) ℝ)
    (hH₀_symm : H₀.IsSymm) (hH_symm : H.IsSymm)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hH₀_co : ∀ x : Fin n → ℝ, c₀ * (∑ i : Fin n, x i ^ 2) ≤ dotProduct x (H₀.mulVec x))
    (hH_co : ∀ x : Fin n → ℝ, c₁ * (∑ i : Fin n, x i ^ 2) ≤ dotProduct x (H.mulVec x))
    (S : Matrix (Fin n) (Fin n) ℝ) (hS_symm : S.IsSymm) (hSS : S * S = H₀⁻¹)
    (E_loc : Finset (Fin n × Fin n)) :
    let Y : Matrix (Fin n) (Fin n) ℝ := H₀⁻¹ * (H - H₀)
    let W : Matrix (Fin n) (Fin n) ℝ := S * (H - H₀) * S
    (1 / 2 : ℝ) * (Real.log H.det - Real.log H₀.det) ≤
      (1 / 2 : ℝ) * Y.trace - (1 / 4 : ℝ) * (Y ^ 2).trace + (1 / 6 : ℝ) * (Y ^ 3).trace ∧
    (∑ p ∈ E_loc, W p.1 p.2 ^ 2) ≤ (Y ^ 2).trace ∧
    (1 / 2 : ℝ) * (Real.log H.det - Real.log H₀.det) ≤
      (1 / 2 : ℝ) * Y.trace - (1 / 4 : ℝ) * (∑ p ∈ E_loc, W p.1 p.2 ^ 2) +
        (1 / 6 : ℝ) * (Y ^ 3).trace := by
  intro Y W
  have hodd := (posDef_logDet_oddTaylor_upper_bound H₀ H hH₀_symm hH_symm hc₀ hc₁ hH₀_co hH_co
    (k := 2) (by decide)).2.2
  have hsum3 : (1 / 2 : ℝ) * ∑ j ∈ Finset.range (2 * 2 - 1),
        ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) * (Y ^ (j + 1)).trace =
      (1 / 2 : ℝ) * Y.trace - (1 / 4 : ℝ) * (Y ^ 2).trace + (1 / 6 : ℝ) * (Y ^ 3).trace := by
    rw [show 2 * 2 - 1 = 3 by decide, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [zero_add, pow_zero, pow_one, Nat.cast_one]
    ring
  rw [hsum3] at hodd
  have hW_symm : W.IsSymm := by
    dsimp only [W]
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_sub, hS_symm,
      hH_symm, hH₀_symm, Matrix.mul_assoc]
  have hY2_eq : (Y ^ 2).trace = ∑ p : Fin n × Fin n, W p.1 p.2 ^ 2 := by
    have htr : (Y ^ 2).trace = (W ^ 2).trace := by
      dsimp only [Y, W]; rw [← hSS]; exact trace_congruent_pow_eq_cgde S (H - H₀) 1
    rw [htr, sq]
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : W j i = W i j := by
      have h := congrFun (congrFun hW_symm i) j
      simpa [Matrix.transpose_apply] using h
    rw [hji, sq]
  have hloc_le : (∑ p ∈ E_loc, W p.1 p.2 ^ 2) ≤ (Y ^ 2).trace := by
    rw [hY2_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E_loc)
      fun p _ _ ↦ sq_nonneg (W p.1 p.2)
  exact ⟨hodd, hloc_le, by linarith⟩

/-- **The determinant ratio and the traces under a two-sided bound of the forms.** For real
    symmetric coercive matrices `H₀`, `H` with `lo * xᵀ H₀ x ≤ xᵀ H x ≤ hi * xᵀ H₀ x` for every
    `x` (`0 < lo`), and `Y := H₀⁻¹ * (H - H₀)`:
    `n * log lo ≤ log H.det - log H₀.det ≤ n * log hi`, and for every `j`,
    `|(Y ^ (j + 1)).trace| ≤ n * (max (1 - lo) (hi - 1)) ^ (j + 1)`. -/
theorem posDef_logDet_and_trace_bounds_of_form_sandwich
    {n : ℕ} (H₀ H : Matrix (Fin n) (Fin n) ℝ)
    (hH₀_symm : H₀.IsSymm) (hH_symm : H.IsSymm)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hH₀_co : ∀ x : Fin n → ℝ, c₀ * (∑ i : Fin n, x i ^ 2) ≤ dotProduct x (H₀.mulVec x))
    (hH_co : ∀ x : Fin n → ℝ, c₁ * (∑ i : Fin n, x i ^ 2) ≤ dotProduct x (H.mulVec x))
    {lo hi : ℝ} (hlo : 0 < lo)
    (hform_lo : ∀ x : Fin n → ℝ,
      lo * dotProduct x (H₀.mulVec x) ≤ dotProduct x (H.mulVec x))
    (hform_hi : ∀ x : Fin n → ℝ,
      dotProduct x (H.mulVec x) ≤ hi * dotProduct x (H₀.mulVec x)) :
    let Y : Matrix (Fin n) (Fin n) ℝ := H₀⁻¹ * (H - H₀)
    (n : ℝ) * Real.log lo ≤ Real.log H.det - Real.log H₀.det ∧
    Real.log H.det - Real.log H₀.det ≤ (n : ℝ) * Real.log hi ∧
    ∀ j : ℕ, |(Y ^ (j + 1)).trace| ≤ (n : ℝ) * (max (1 - lo) (hi - 1)) ^ (j + 1) := by
  intro Y
  obtain ⟨S, Q, lam, hH₀_det, hH_det, _, hSS, hSAS, hSdet, hQtQ, hQQt, hMspec, hlam_pos,
    hM_ev_quad⟩ := spd_congruent_spectral_cgde H₀ H hH₀_symm hH_symm hc₀ hc₁ hH₀_co hH_co
  have hlam_lo : ∀ i : Fin n, lo ≤ lam i := fun i ↦ by
    have h := hform_lo (S.mulVec (Q.mulVec (Pi.single i 1)))
    rw [(hM_ev_quad i).2, mul_one, ← (hM_ev_quad i).1] at h
    exact h
  have hlam_hi : ∀ i : Fin n, lam i ≤ hi := fun i ↦ by
    have h := hform_hi (S.mulVec (Q.mulVec (Pi.single i 1)))
    rw [(hM_ev_quad i).2, mul_one, ← (hM_ev_quad i).1] at h
    exact h
  let M : Matrix (Fin n) (Fin n) ℝ := S * H * S
  have hM_det : M.det = H.det / H₀.det := by
    dsimp only [M]
    rw [Matrix.det_mul, Matrix.det_mul, show S.det * H.det * S.det = S.det ^ 2 * H.det by ring,
      hSdet, inv_mul_eq_div]
  have hM_det_prod : M.det = ∏ i : Fin n, lam i := by
    change (S * H * S).det = _
    rw [hMspec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hQdet : Q.det * Qᵀ.det = 1 := by
      rw [← Matrix.det_mul, hQQt, Matrix.det_one]
    calc Q.det * (∏ i : Fin n, lam i) * Qᵀ.det
        = (Q.det * Qᵀ.det) * (∏ i : Fin n, lam i) := by ring
      _ = ∏ i : Fin n, lam i := by rw [hQdet, one_mul]
  have hlog_eq : Real.log H.det - Real.log H₀.det = ∑ i : Fin n, Real.log (lam i) := by
    rw [← Real.log_div hH_det.ne' hH₀_det.ne', ← hM_det, hM_det_prod]
    exact Real.log_prod fun i _ ↦ (hlam_pos i).ne'
  have hM1_spec : S * (H - H₀) * S = Q * Matrix.diagonal (fun i ↦ lam i - 1) * Qᵀ := by
    have h1 : S * (H - H₀) * S = M - 1 := by
      dsimp only [M]; rw [Matrix.mul_sub, Matrix.sub_mul, hSAS]
    rw [h1]; change S * H * S - 1 = _; rw [hMspec, ← hQQt]
    have hd : Matrix.diagonal lam - 1 = Matrix.diagonal (fun i ↦ lam i - 1) := by
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_sub]
    calc Q * Matrix.diagonal lam * Qᵀ - Q * Qᵀ
        = Q * (Matrix.diagonal lam - 1) * Qᵀ := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      _ = _ := by rw [hd]
  have htr_pow : ∀ j : ℕ, (Y ^ (j + 1)).trace = ∑ i : Fin n, (lam i - 1) ^ (j + 1) := fun j ↦ by
    dsimp only [Y]; rw [← hSS, trace_congruent_pow_eq_cgde S (H - H₀) j, hM1_spec]
    exact trace_orth_diag_pow_cgde Q hQtQ (fun i ↦ lam i - 1) j
  have hcard : ∀ c : ℝ, (∑ _i : Fin n, c) = (n : ℝ) * c := fun c ↦ by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨?_, ?_, fun j ↦ ?_⟩
  · rw [hlog_eq, ← hcard]
    exact Finset.sum_le_sum fun i _ ↦ Real.log_le_log hlo (hlam_lo i)
  · rw [hlog_eq, ← hcard]
    exact Finset.sum_le_sum fun i _ ↦ Real.log_le_log (hlam_pos i) (hlam_hi i)
  · rw [htr_pow j, ← hcard]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨?_, ?_⟩) _
    · have h1 := le_max_left (1 - lo) (hi - 1)
      have h2 := hlam_lo i
      linarith
    · have h1 := le_max_right (1 - lo) (hi - 1)
      have h2 := hlam_hi i
      linarith

end CGDE3

/-! ## Section 4 (`CGDE4`): Linear-Transport 3rd-Order Bound & All-`β` Variational Jensen Flow -/

section CGDE4

private lemma linearTransport_scalar_gap_cgde {y : ℝ} (hy_lo : -1 < y) (hy_hi : y < 2) :
    let gap : ℝ := -Real.log (1 - y / 2) + (1 / 2 : ℝ) * ((1 - y / 2) ^ 2 * (1 + y) - 1) -
      (1 / 2 : ℝ) * Real.log (1 + y)
    0 ≤ gap ∧ (-1 / 2 ≤ y → y ≤ 3 / 2 → gap ≤ (3 / 4 : ℝ) * y ^ 4) := by
  intro gap
  let g : ℝ → ℝ := fun t ↦ -Real.log (1 - t / 2) + (1 / 2 : ℝ) * ((1 - t / 2) ^ 2 * (1 + t) - 1) -
    (1 / 2 : ℝ) * Real.log (1 + t)
  have hg0 : g 0 = 0 := by dsimp only [g]; norm_num [Real.log_one]
  have hg_deriv : ∀ t : ℝ, -1 < t → t < 2 →
      HasDerivAt g (3 * t ^ 3 * (3 - t) / (8 * (2 - t) * (1 + t))) t := fun t ht1 ht2 ↦ by
    have h1 : 1 - t / 2 ≠ 0 := by linarith
    have h2 : 1 + t ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun s : ℝ ↦ -Real.log (1 - s / 2)) (-( (-1 / 2) / (1 - t / 2))) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ 1 - s / 2) (-1 / 2) t := by
        have h := ((hasDerivAt_id' t).div_const 2).const_sub 1
        exact h.congr_deriv (by norm_num)
      exact (ha.log h1).neg
    have hd2 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ((1 - s / 2) ^ 2 * (1 + s) - 1))
        ((1 / 2 : ℝ) * (2 * (1 - t / 2) * (-1 / 2) * (1 + t) + (1 - t / 2) ^ 2 * 1)) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ 1 - s / 2) (-1 / 2) t := by
        have h := ((hasDerivAt_id' t).div_const 2).const_sub 1
        exact h.congr_deriv (by norm_num)
      have ha2 : HasDerivAt (fun s : ℝ ↦ (1 - s / 2) ^ 2) (2 * (1 - t / 2) ^ 1 * (-1 / 2)) t := by
        have hmul := ha.mul ha
        have hfun : (fun s : ℝ ↦ (1 - s / 2) ^ 2) = fun s : ℝ ↦ (1 - s / 2) * (1 - s / 2) := by
          funext s; ring
        rw [hfun]
        exact hmul.congr_deriv (by ring)
      have hb : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      have hprod := ha2.mul hb
      have hsub := hprod.sub_const 1
      refine (hsub.const_mul (1 / 2 : ℝ)).congr_deriv ?_; ring
    have hd3 : HasDerivAt (fun s : ℝ ↦
      (1 / 2 : ℝ) * Real.log (1 + s)) ((1 / 2 : ℝ) * (1 / (1 + t))) t := by
      have hb : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      exact (hb.log h2).const_mul (1 / 2 : ℝ)
    refine ((hd1.add hd2).sub hd3).congr_deriv ?_
    have h2m : 2 - t ≠ 0 := by linarith
    field_simp [h1, h2, h2m]; ring
  have hint_on : ∀ a b : ℝ, -1 < a → b < 2 → a ≤ b →
      IntervalIntegrable (fun t : ℝ ↦ 3 * t ^ 3 * (3 - t) / (8 * (2 - t) * (1 + t))) volume a b :=
    fun a b ha hb hab ↦ by
      have hc : ContinuousOn (fun t : ℝ ↦ 3 * t ^ 3 * (3 - t) / (8 * (2 - t) * (1 + t)))
          (Set.uIcc a b) := by
        rw [Set.uIcc_of_le hab]
        refine ((continuous_const.mul (continuous_pow 3)).mul
            (continuous_const.sub continuous_id)).continuousOn.div
          ((continuous_const.mul (continuous_const.sub continuous_id)).mul
            (continuous_const.add continuous_id)).continuousOn fun t ht ↦ ?_
        have hpos : 0 < 8 * (2 - t) * (1 + t) := by nlinarith [ht.1, ht.2]
        exact hpos.ne'
      exact hc.intervalIntegrable
  have h3int : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ ↦ (3 : ℝ) * t ^ 3) volume a b :=
    fun a b ↦ (by fun_prop : Continuous fun t : ℝ ↦ (3 : ℝ) * t ^ 3).intervalIntegrable a b
  have hd4 : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ (3 / 4 : ℝ) * s ^ 4) (3 * s ^ 3) s := fun s ↦ by
    have h := (hasDerivAt_pow 4 s).const_mul (3 / 4 : ℝ)
    have he : (3 / 4 : ℝ) * (((4 : ℕ) : ℝ) * s ^ (4 - 1)) = 3 * s ^ 3 := by
      simp only [Nat.cast_ofNat, Nat.reduceSub]; ring
    exact h.congr_deriv he
  have hge0 : 0 ≤ g y := by
    rcases le_or_gt 0 y with hy0 | hy0
    · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := y)
        (f := g) (f' := fun t ↦ 3 * t ^ 3 * (3 - t) / (8 * (2 - t) * (1 + t)))
        (fun t ht ↦ by
          rw [Set.uIcc_of_le hy0] at ht
          exact hg_deriv t (by linarith [ht.1]) (by linarith [ht.2]))
        (hint_on 0 y (by norm_num) hy_hi hy0)
      rw [hg0, sub_zero] at hftc; rw [← hftc]
      exact intervalIntegral.integral_nonneg hy0 fun t ht ↦
        div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ht.1 3)) (by linarith [ht.2]))
          (mul_nonneg (mul_nonneg (by norm_num) (by linarith [ht.2])) (by linarith [ht.1]))
    · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y) (b := (0 : ℝ))
        (f := g) (f' := fun t ↦ 3 * t ^ 3 * (3 - t) / (8 * (2 - t) * (1 + t)))
        (fun t ht ↦ by
          rw [Set.uIcc_of_le hy0.le] at ht
          exact hg_deriv t (by linarith [ht.1]) (by linarith [ht.2]))
        (hint_on y 0 hy_lo (by norm_num) hy0.le)
      rw [hg0, zero_sub] at hftc
      have hnn : 0 ≤ ∫ t in y..(0 : ℝ), -(3 * t ^ 3 * (3 - t) / (8 * (2 - t) * (1 + t))) :=
        intervalIntegral.integral_nonneg hy0.le fun t ht ↦ by
          have ht3 : t ^ 3 ≤ 0 := by
            have h3 : 0 ≤ (-t) ^ 3 := pow_nonneg (by linarith [ht.2]) 3
            have h4 : (-t) ^ 3 = -t ^ 3 := by ring
            linarith
          have hnum : 3 * t ^ 3 * (3 - t) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [ht.2])
          have hden : (0 : ℝ) ≤ 8 * (2 - t) * (1 + t) :=
            mul_nonneg (mul_nonneg (by norm_num) (by linarith [ht.2])) (by linarith [ht.1])
          have hq := div_nonpos_of_nonpos_of_nonneg hnum hden
          linarith
      rw [intervalIntegral.integral_neg] at hnn
      linarith
  refine ⟨hge0, fun hy_m hy_p ↦ ?_⟩
  have hgap : gap = g y := rfl
  have hcoef : ∀ t : ℝ, -1 / 2 ≤ t → t ≤ 3 / 2 →
      3 * (3 - t) / (8 * (2 - t) * (1 + t)) ≤ 3 := fun t ht1 ht2 ↦ by
    have hden_ge : (10 : ℝ) ≤ 8 * (2 - t) * (1 + t) := by
      have : 8 * (2 - t) * (1 + t) - 10 = 8 * (3 / 2 - t) * (t + 1 / 2) := by ring
      nlinarith
    rw [div_le_iff₀ (by linarith)]
    linarith
  rcases le_or_gt 0 y with hy0 | hy0
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := y)
      (f := g) (f' := fun t ↦ 3 * t ^ 3 * (3 - t) / (8 * (2 - t) * (1 + t)))
      (fun t ht ↦ by
        rw [Set.uIcc_of_le hy0] at ht
        exact hg_deriv t (by linarith [ht.1]) (by linarith [ht.2]))
      (hint_on 0 y (by norm_num) hy_hi hy0)
    rw [hg0, sub_zero] at hftc
    have hmono : (∫ t in (0 : ℝ)..y, 3 * t ^ 3 * (3 - t) / (8 * (2 - t) * (1 + t))) ≤
        ∫ t in (0 : ℝ)..y, (3 : ℝ) * t ^ 3 :=
      intervalIntegral.integral_mono_on hy0 (hint_on 0 y (by norm_num) hy_hi hy0) (h3int 0 y)
        fun t ht ↦ by
          have hc := hcoef t (by linarith [ht.1]) (by linarith [ht.2])
          have hrew : 3 * t ^ 3 * (3 - t) / (8 * (2 - t) * (1 + t)) =
              t ^ 3 * (3 * (3 - t) / (8 * (2 - t) * (1 + t))) := by ring
          have hm := mul_le_mul_of_nonneg_left hc (pow_nonneg ht.1 3)
          rw [hrew]; linarith
    have hp4 : (∫ t in (0 : ℝ)..y, (3 : ℝ) * t ^ 3) = (3 / 4 : ℝ) * y ^ 4 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := y)
        (f := fun s : ℝ ↦ (3 / 4 : ℝ) * s ^ 4) (f' := fun s : ℝ ↦ 3 * s ^ 3)
        (fun s _ ↦ hd4 s) (h3int 0 y)
      have h' : (3 / 4 : ℝ) * y ^ 4 - (3 / 4 : ℝ) * (0 : ℝ) ^ 4 = (3 / 4 : ℝ) * y ^ 4 := by ring
      exact h.trans h'
    linarith
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y) (b := (0 : ℝ))
      (f := g) (f' := fun t ↦ 3 * t ^ 3 * (3 - t) / (8 * (2 - t) * (1 + t)))
      (fun t ht ↦ by
        rw [Set.uIcc_of_le hy0.le] at ht
        exact hg_deriv t (by linarith [ht.1]) (by linarith [ht.2]))
      (hint_on y 0 hy_lo (by norm_num) hy0.le)
    rw [hg0, zero_sub] at hftc
    have hmono : (∫ t in y..(0 : ℝ), (3 : ℝ) * t ^ 3) ≤
        ∫ t in y..(0 : ℝ), 3 * t ^ 3 * (3 - t) / (8 * (2 - t) * (1 + t)) :=
      intervalIntegral.integral_mono_on hy0.le (h3int y 0)
        (hint_on y 0 hy_lo (by norm_num) hy0.le) fun t ht ↦ by
          have hc := hcoef t (by linarith [ht.1]) (by linarith [ht.2])
          have hrew : 3 * t ^ 3 * (3 - t) / (8 * (2 - t) * (1 + t)) =
              t ^ 3 * (3 * (3 - t) / (8 * (2 - t) * (1 + t))) := by ring
          have ht3 : t ^ 3 ≤ 0 := by
            have h3 : 0 ≤ (-t) ^ 3 := pow_nonneg (by linarith [ht.2]) 3
            have h4 : (-t) ^ 3 = -t ^ 3 := by ring
            linarith
          have hm := mul_le_mul_of_nonpos_left hc ht3
          rw [hrew]; linarith
    have hp4 : (∫ t in y..(0 : ℝ), (3 : ℝ) * t ^ 3) = -(3 / 4 : ℝ) * y ^ 4 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y) (b := (0 : ℝ))
        (f := fun s : ℝ ↦ (3 / 4 : ℝ) * s ^ 4) (f' := fun s : ℝ ↦ 3 * s ^ 3)
        (fun s _ ↦ hd4 s) (h3int y 0)
      have h' : (3 / 4 : ℝ) * (0 : ℝ) ^ 4 - (3 / 4 : ℝ) * y ^ 4 = -(3 / 4 : ℝ) * y ^ 4 := by ring
      exact h.trans h'
    linarith

/-- **`CGDE4a` (`posDef_linearTransport_half_thirdOrder_bound` — `THEOREM
  LINEAR-TRANSPORT-3RD-ORDER`):**
    For EVERY `n : ℕ` and symmetric coercive `H₀, H : Matrix (Fin n) (Fin n) ℝ` with
    `∀ x ≠ 0, xᵀ H x < 3 * xᵀ H₀ x`, the explicit flat-propagator linear transport
    `M_half := 1 - (1 / 2 : ℝ) • (H₀⁻¹ * (H - H₀))` (zero `H⁻¹`, zero color involutions!)
    satisfies:
    1. `0 < M_half.det`;
    2. Exact upper bound `(1 / 2) * (Real.log H.det - Real.log H₀.det) ≤
       -Real.log M_half.det + (1 / 2) * (H₀⁻¹ * (M_halfᵀ * H * M_half - H₀)).trace`;
    3. Exact 3rd-order `O(Y⁴)` sharpness: whenever `(1 / 2) xᵀ H₀ x ≤ xᵀ H x ≤ (5 / 2) xᵀ H₀ x`
       for all `x`, the transport gap is bounded by `(3 / 4) * ((H₀⁻¹ * (H - H₀)) ^ 4).trace`. -/
theorem posDef_linearTransport_half_thirdOrder_bound
    {n : ℕ} (H₀ H : Matrix (Fin n) (Fin n) ℝ)
    (hH₀_symm : H₀.IsSymm) (hH_symm : H.IsSymm)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hH₀_co : ∀ x : Fin n → ℝ, c₀ * (∑ i : Fin n, x i ^ 2) ≤ dotProduct x (H₀.mulVec x))
    (hH_co : ∀ x : Fin n → ℝ, c₁ * (∑ i : Fin n, x i ^ 2) ≤ dotProduct x (H.mulVec x))
    (hH_lt3 : ∀ x : Fin n → ℝ, x ≠ 0 →
      dotProduct x (H.mulVec x) < 3 * dotProduct x (H₀.mulVec x)) :
    let Y : Matrix (Fin n) (Fin n) ℝ := H₀⁻¹ * (H - H₀)
    let M_half : Matrix (Fin n) (Fin n) ℝ := 1 - (1 / 2 : ℝ) • Y
    0 < M_half.det ∧
    (1 / 2 : ℝ) * (Real.log H.det - Real.log H₀.det) ≤
      -Real.log M_half.det + (1 / 2 : ℝ) * (H₀⁻¹ * (M_halfᵀ * H * M_half - H₀)).trace ∧
    ((∀ x : Fin n → ℝ,
        (1 / 2 : ℝ) * dotProduct x (H₀.mulVec x) ≤ dotProduct x (H.mulVec x) ∧
        dotProduct x (H.mulVec x) ≤ (5 / 2 : ℝ) * dotProduct x (H₀.mulVec x)) →
      (-Real.log M_half.det + (1 / 2 : ℝ) * (H₀⁻¹ * (M_halfᵀ * H * M_half - H₀)).trace) -
        (1 / 2 : ℝ) * (Real.log H.det - Real.log H₀.det) ≤
        (3 / 4 : ℝ) * (Y ^ 4).trace) := by
  intro Y M_half
  obtain ⟨S, Q, lam, hH₀_det, hH_det, hSs, hSS, hSAS, hSdet, hQtQ, hQQt, hMspec, hlam_pos,
    hM_ev_quad⟩ := spd_congruent_spectral_cgde H₀ H hH₀_symm hH_symm hc₀ hc₁ hH₀_co hH_co
  have hS_det_ne : S.det ≠ 0 := by
    intro h0
    have h1 : (0 : ℝ) = H₀.det⁻¹ := by rw [← hSdet, h0]; norm_num
    exact (inv_ne_zero hH₀_det.ne') h1.symm
  have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS_det_ne)
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS_det_ne)
  let M : Matrix (Fin n) (Fin n) ℝ := S * H * S
  let B : Matrix (Fin n) (Fin n) ℝ := 1 - (1 / 2 : ℝ) • (M - 1)
  have hB_symm : B.IsSymm := by
    have hMs : M.IsSymm := by
      dsimp only [M]; rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hSs, hH_symm,
        Matrix.mul_assoc]
    dsimp only [B]
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
      Matrix.transpose_sub, hMs, Matrix.transpose_one]
  have hB_spec : B = Q * Matrix.diagonal (fun i ↦ 1 - (lam i - 1) / 2) * Qᵀ := by
    have hM1 : M - 1 = Q * Matrix.diagonal (fun i ↦ lam i - 1) * Qᵀ := by
      dsimp only [M]; rw [hMspec, ← hQQt]
      have hd : Matrix.diagonal lam - 1 = Matrix.diagonal (fun i ↦ lam i - 1) := by
        rw [← Matrix.diagonal_one, ← Matrix.diagonal_sub]
      calc Q * Matrix.diagonal lam * Qᵀ - Q * Qᵀ
          = Q * (Matrix.diagonal lam - 1) * Qᵀ := by
              rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
        _ = _ := by rw [hd]
    dsimp only [B]; rw [hM1, ← hQQt]
    have hd : (1 : Matrix (Fin n) (Fin n) ℝ) - (1 / 2 : ℝ) • Matrix.diagonal (fun i ↦ lam i - 1) =
        Matrix.diagonal (fun i ↦ 1 - (lam i - 1) / 2) := by
      ext i j; by_cases h : i = j
      · subst h
        simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
          Matrix.diagonal_apply_eq, smul_eq_mul]
        ring
      · simp [h]
    calc Q * Qᵀ - (1 / 2 : ℝ) • (Q * Matrix.diagonal (fun i ↦ lam i - 1) * Qᵀ)
        = Q * (1 - (1 / 2 : ℝ) • Matrix.diagonal (fun i ↦ lam i - 1)) * Qᵀ := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
      _ = _ := by rw [hd]
  have hMhalf_sim : M_half = S * B * S⁻¹ := by
    dsimp only [M_half, Y, B, M]
    rw [← hSS]
    have hM1' : S * (H - H₀) * S = S * H * S - 1 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hSAS]
    have hY_eq : S * (S * H * S - 1) * S⁻¹ = S * S * (H - H₀) := by
      calc S * (S * H * S - 1) * S⁻¹
          = S * (S * (H - H₀) * S) * S⁻¹ := by rw [hM1']
        _ = (S * S * (H - H₀)) * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
        _ = S * S * (H - H₀) := by rw [hSSinv, Matrix.mul_one]
    calc 1 - (1 / 2 : ℝ) • (S * S * (H - H₀))
        = S * S⁻¹ - (1 / 2 : ℝ) • (S * (S * H * S - 1) * S⁻¹) := by rw [hSSinv, hY_eq]
      _ = S * (1 - (1 / 2 : ℝ) • (S * H * S - 1)) * S⁻¹ := by
            symm
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul,
              Matrix.smul_mul]
  have hlam_lt3 : ∀ k : Fin n, lam k < 3 := fun k ↦ by
    set v := S.mulVec (Q.mulVec (Pi.single k 1))
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hq := (hM_ev_quad k).2
      change dotProduct v (H₀.mulVec v) = 1 at hq
      rw [hv0, Matrix.mulVec_zero, dotProduct_zero] at hq
      norm_num at hq
    have hlt := hH_lt3 v hv_ne
    rw [(hM_ev_quad k).2, mul_one, ← (hM_ev_quad k).1] at hlt; exact hlt
  have hMhalf_det : M_half.det = ∏ i : Fin n, (1 - (lam i - 1) / 2) := by
    rw [hMhalf_sim, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv]
    have hS_cancel : S.det * B.det * (S.det)⁻¹ = B.det := by
      rw [mul_comm (S.det * B.det), ← mul_assoc, inv_mul_cancel₀ hS_det_ne, one_mul]
    rw [hS_cancel, hB_spec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hQdet : Q.det * Qᵀ.det = 1 := by rw [← Matrix.det_mul, hQQt, Matrix.det_one]
    calc Q.det * (∏ i : Fin n, (1 - (lam i - 1) / 2)) * Qᵀ.det
        = (Q.det * Qᵀ.det) * (∏ i : Fin n, (1 - (lam i - 1) / 2)) := by ring
      _ = _ := by rw [hQdet, one_mul]
  have hMhalf_det_pos : 0 < M_half.det := by
    rw [hMhalf_det]
    exact Finset.prod_pos fun i _ ↦ by linarith [hlam_lt3 i]
  have hlog_Mhalf : Real.log M_half.det = ∑ i : Fin n, Real.log (1 - (lam i - 1) / 2) := by
    rw [hMhalf_det]
    exact Real.log_prod fun i _ ↦ (by linarith [hlam_lt3 i] : 0 < 1 - (lam i - 1) / 2).ne'
  have hlog_H : Real.log H.det - Real.log H₀.det = ∑ i : Fin n, Real.log (lam i) := by
    have hM_det : M.det = H.det / H₀.det := by
      dsimp only [M]
      rw [Matrix.det_mul, Matrix.det_mul, show S.det * H.det * S.det = S.det ^ 2 * H.det by ring,
        hSdet, inv_mul_eq_div]
    have hM_prod : M.det = ∏ i : Fin n, lam i := by
      change (S * H * S).det = _; rw [hMspec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
      have hQdet : Q.det * Qᵀ.det = 1 := by rw [← Matrix.det_mul, hQQt, Matrix.det_one]
      calc Q.det * (∏ i : Fin n, lam i) * Qᵀ.det = (Q.det * Qᵀ.det) * (∏ i, lam i) := by ring
        _ = ∏ i, lam i := by rw [hQdet, one_mul]
    rw [← Real.log_div hH_det.ne' hH₀_det.ne', ← hM_det, hM_prod]
    exact Real.log_prod fun i _ ↦ (hlam_pos i).ne'
  have htr_trans : (H₀⁻¹ * (M_halfᵀ * H * M_half - H₀)).trace =
      ∑ i : Fin n, ((1 - (lam i - 1) / 2) ^ 2 * lam i - 1) := by
    have hSinv_symm : (S⁻¹)ᵀ = S⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hSs]
    have hMt : M_halfᵀ = S⁻¹ * B * S := by
      rw [hMhalf_sim, Matrix.transpose_mul, Matrix.transpose_mul, hSinv_symm, hB_symm, hSs,
        Matrix.mul_assoc]
    have htr1 : (H₀⁻¹ * (M_halfᵀ * H * M_half - H₀)).trace = (B * M * B - 1).trace := by
      rw [← hSS]
      calc (S * S * (M_halfᵀ * H * M_half - H₀)).trace
          = (S * (S * (M_halfᵀ * H * M_half - H₀))).trace := by rw [Matrix.mul_assoc]
        _ = (S * (M_halfᵀ * H * M_half - H₀) * S).trace := Matrix.trace_mul_comm _ _
        _ = (B * M * B - 1).trace := by
            congr 1
            rw [Matrix.mul_sub, Matrix.sub_mul, hSAS, hMt, hMhalf_sim]
            have h1 : S * (S⁻¹ * B * S * H * (S * B * S⁻¹)) * S = B * M * B := by
              dsimp only [M]
              calc S * (S⁻¹ * B * S * H * (S * B * S⁻¹)) * S
                  = (S * S⁻¹) * (B * (S * H * S) * B) * (S⁻¹ * S) := by simp only [Matrix.mul_assoc]
                _ = B * (S * H * S) * B := by rw [hSSinv, hSinvS, Matrix.one_mul, Matrix.mul_one]
            rw [h1]
    have hBMB : B * M * B - 1 =
        Q * Matrix.diagonal (fun i ↦ (1 - (lam i - 1) / 2) ^ 2 * lam i - 1) * Qᵀ := by
      rw [hB_spec]; change (Q * Matrix.diagonal _ * Qᵀ) * (S * H * S) * _ - 1 = _
      rw [hMspec]
      calc (Q * Matrix.diagonal (fun i ↦ 1 - (lam i - 1) / 2) * Qᵀ) *
            (Q * Matrix.diagonal lam * Qᵀ) *
            (Q * Matrix.diagonal (fun i ↦ 1 - (lam i - 1) / 2) * Qᵀ) - 1
          = Q * (Matrix.diagonal (fun i ↦ 1 - (lam i - 1) / 2) * Matrix.diagonal lam *
              Matrix.diagonal (fun i ↦ 1 - (lam i - 1) / 2)) * Qᵀ - Q * Qᵀ := by
                rw [hQQt]
                simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQtQ, Matrix.one_mul]
        _ = Q * (Matrix.diagonal (fun i ↦ (1 - (lam i - 1) / 2) ^ 2 * lam i) - 1) * Qᵀ := by
              rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.mul_sub,
                Matrix.sub_mul, Matrix.mul_one]
              congr 3
              exact congrArg Matrix.diagonal (funext fun i ↦ by ring)
        _ = _ := by
              have hd : Matrix.diagonal (fun i ↦ (1 - (lam i - 1) / 2) ^ 2 * lam i) - 1 =
                  Matrix.diagonal (fun i ↦ (1 - (lam i - 1) / 2) ^ 2 * lam i - 1) := by
                rw [← Matrix.diagonal_one, ← Matrix.diagonal_sub]
              rw [hd]
    rw [htr1, hBMB]
    calc (Q * Matrix.diagonal (fun i ↦ (1 - (lam i - 1) / 2) ^ 2 * lam i - 1) * Qᵀ).trace
        = (Qᵀ * (Q * Matrix.diagonal (fun i ↦ (1 - (lam i - 1) / 2) ^ 2 * lam i - 1))).trace :=
            Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal (fun i ↦ (1 - (lam i - 1) / 2) ^ 2 * lam i - 1)).trace := by
            rw [← Matrix.mul_assoc, hQtQ, Matrix.one_mul]
      _ = _ := by simp [Matrix.trace]
  have hgap_sum : (-Real.log M_half.det +
    (1 / 2 : ℝ) * (H₀⁻¹ * (M_halfᵀ * H * M_half - H₀)).trace) -
        (1 / 2 : ℝ) * (Real.log H.det - Real.log H₀.det) =
      ∑ i : Fin n, (-Real.log (1 - (lam i - 1) / 2) +
        (1 / 2 : ℝ) * ((1 - (lam i - 1) / 2) ^ 2 * (1 + (lam i - 1)) - 1) -
        (1 / 2 : ℝ) * Real.log (1 + (lam i - 1))) := by
    rw [hlog_Mhalf, htr_trans, hlog_H, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by
      rw [show 1 + (lam i - 1) = lam i by ring]
  refine ⟨hMhalf_det_pos, ?_, fun hbox ↦ ?_⟩
  · have hnn : 0 ≤ (-Real.log M_half.det +
        (1 / 2 : ℝ) * (H₀⁻¹ * (M_halfᵀ * H * M_half - H₀)).trace) -
        (1 / 2 : ℝ) * (Real.log H.det - Real.log H₀.det) := by
      rw [hgap_sum]
      exact Finset.sum_nonneg fun i _ ↦
        (linearTransport_scalar_gap_cgde (by linarith [hlam_pos i]) (by linarith [hlam_lt3 i])).1
    linarith
  · have hY4 : (Y ^ 4).trace = ∑ i : Fin n, (lam i - 1) ^ 4 := by
      have hM1 : S * (H - H₀) * S = Q * Matrix.diagonal (fun i ↦ lam i - 1) * Qᵀ := by
        have h1 : S * (H - H₀) * S = M - 1 := by
          dsimp only [M]; rw [Matrix.mul_sub, Matrix.sub_mul, hSAS]
        rw [h1]; change S * H * S - 1 = _; rw [hMspec, ← hQQt]
        have hd : Matrix.diagonal lam - 1 = Matrix.diagonal (fun i ↦ lam i - 1) := by
          rw [← Matrix.diagonal_one, ← Matrix.diagonal_sub]
        calc Q * Matrix.diagonal lam * Qᵀ - Q * Qᵀ
            = Q * (Matrix.diagonal lam - 1) * Qᵀ := by
                rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
          _ = _ := by rw [hd]
      dsimp only [Y]; rw [← hSS]
      exact (trace_congruent_pow_eq_cgde S (H - H₀) 3).trans
        (by rw [hM1]; exact trace_orth_diag_pow_cgde Q hQtQ (fun i ↦ lam i - 1) 3)
    rw [hgap_sum, hY4, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hbi := hbox (S.mulVec (Q.mulVec (Pi.single i 1)))
    rw [(hM_ev_quad i).2, mul_one, ← (hM_ev_quad i).1] at hbi
    exact (linearTransport_scalar_gap_cgde (by linarith [hlam_pos i])
      (by linarith [hlam_lt3 i])).2 (by linarith [hbi.1]) (by linarith [hbi.2])

/-- **`CGDE4b` (`linearTransport_jensen_freeEnergy_upper_bound`):**
    All-`β` non-perturbative linear-transport Jensen free-energy upper bound (`Pass 47B`/`Pass 48`
    `#265–#266`, zero small-field cutoff!): for EVERY `n : ℕ`, EVERY invertible linear transport
    `M : Matrix (Fin n) (Fin n) ℝ` (`M.det ≠ 0`), and ANY continuous integrable Boltzmann actions
    `S₀, S : (Fin n → ℝ) → ℝ`:
    `-Real.log ((∫ x, Real.exp (-S x) ∂volume) / (∫ x, Real.exp (-S₀ x) ∂volume)) ≤
      -Real.log |M.det| +
      (∫ x, Real.exp (-S₀ x) * (S (M.mulVec x) - S₀ x) ∂volume) /
        (∫ x, Real.exp (-S₀ x) ∂volume)`. -/
theorem linearTransport_jensen_freeEnergy_upper_bound
    {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM_det : M.det ≠ 0)
    (S₀ S : (Fin n → ℝ) → ℝ)
    (hS₀_cont : Continuous S₀) (hS_cont : Continuous S)
    (hZ₀_int : Integrable (fun x : Fin n → ℝ ↦ Real.exp (-S₀ x)) volume)
    (hZ_int : Integrable (fun x : Fin n → ℝ ↦ Real.exp (-S x)) volume)
    (hΔ_int : Integrable (fun x : Fin n → ℝ ↦ Real.exp (-S₀ x) * |S (M.mulVec x) - S₀ x|) volume) :
    let Z₀ : ℝ := ∫ x : Fin n → ℝ, Real.exp (-S₀ x) ∂volume
    let Z : ℝ := ∫ x : Fin n → ℝ, Real.exp (-S x) ∂volume
    0 < Z₀ ∧ 0 < Z ∧
    -Real.log (Z / Z₀) ≤
      -Real.log |M.det| +
        (∫ x : Fin n → ℝ, Real.exp (-S₀ x) * (S (M.mulVec x) - S₀ x) ∂volume) / Z₀ := by
  intro Z₀ Z
  have hpos_int : ∀ (f : (Fin n → ℝ) → ℝ), Continuous f →
      Integrable (fun x : Fin n → ℝ ↦ Real.exp (-f x)) volume →
      0 < ∫ x : Fin n → ℝ, Real.exp (-f x) ∂volume := fun f hf hint ↦ by
    have hball_m : MeasurableSet (Metric.ball (0 : Fin n → ℝ) 1) := Metric.isOpen_ball.measurableSet
    have hle : (∫ x in Metric.ball (0 : Fin n → ℝ) 1, Real.exp (-f x) ∂volume) ≤
        ∫ x : Fin n → ℝ, Real.exp (-f x) ∂volume :=
      setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    have hcomp : IsCompact (Metric.closedBall (0 : Fin n → ℝ) 1) := isCompact_closedBall 0 1
    have hne : (Metric.closedBall (0 : Fin n → ℝ) 1).Nonempty :=
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    obtain ⟨x_m, _, hxm⟩ := hcomp.exists_isMinOn hne (Real.continuous_exp.comp hf.neg).continuousOn
    set c_m : ℝ := Real.exp (-f x_m)
    have hcm_pos : 0 < c_m := Real.exp_pos _
    have hvol_pos : 0 < (volume (Metric.ball (0 : Fin n → ℝ) 1)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Fin n → ℝ) zero_lt_one).ne'
        measure_ball_lt_top.ne
    have hcm_int : IntegrableOn (fun _ : Fin n → ℝ ↦ c_m) (Metric.ball (0 : Fin n → ℝ) 1) volume :=
      integrableOn_const measure_ball_lt_top.ne
    have hm := setIntegral_mono_on hcm_int hint.integrableOn hball_m fun x hx ↦
      hxm (Metric.ball_subset_closedBall hx)
    rw [setIntegral_const, smul_eq_mul] at hm
    exact lt_of_lt_of_le (mul_pos hvol_pos hcm_pos) (hm.trans hle)
  have hZ₀_pos : 0 < Z₀ := hpos_int S₀ hS₀_cont hZ₀_int
  have hZ_pos : 0 < Z := hpos_int S hS_cont hZ_int
  -- Linear change of variables `y = M.mulVec x`: `Z = |M.det| * ∫ x, exp(-S (M.mulVec x))`.
  let fL : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' M)
  have hfL_app : ∀ x, fL x = M.mulVec x := fun x ↦ Matrix.toLin'_apply M x
  have hMinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM_det)
  have hMMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM_det)
  have hinj : Set.InjOn fL Set.univ := fun x _ y _ hxy ↦ by
    have h1 := congrArg M⁻¹.mulVec (by simpa [hfL_app] using hxy)
    simpa only [Matrix.mulVec_mulVec, hMinvM, Matrix.one_mulVec] using h1
  have himg : fL '' Set.univ = Set.univ := Set.eq_univ_of_forall fun y ↦
    ⟨M⁻¹.mulVec y, Set.mem_univ _, by rw [hfL_app, Matrix.mulVec_mulVec, hMMinv, Matrix.one_mulVec]⟩
  have hdet_fL : |fL.det| = |M.det| := by
    change |LinearMap.det (Matrix.toLin' M)| = |M.det|
    rw [LinearMap.det_toLin']
  have hcov_Z : Z = |M.det| * ∫ x : Fin n → ℝ, Real.exp (-S (M.mulVec x)) ∂volume := by
    have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      (s := Set.univ) (f := fL) (f' := fun _ ↦ fL)
      MeasurableSet.univ (fun _ _ ↦ fL.hasFDerivAt.hasFDerivWithinAt) hinj
      (fun y : Fin n → ℝ ↦ Real.exp (-S y))
    rw [himg, Measure.restrict_univ] at hcov
    change (∫ y : Fin n → ℝ, Real.exp (-S y) ∂volume) = _
    rw [hcov, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul, hdet_fL, hfL_app]
  -- Integrability of `x ↦ exp(-S (M.mulVec x))` via `Measure.map` / linear homeomorph.
  have hZ_pull_int : Integrable (fun x : Fin n → ℝ ↦ Real.exp (-S (M.mulVec x))) volume := by
    have h1 : Integrable (fun x : Fin n → ℝ ↦ |M.det| * Real.exp (-S (M.mulVec x))) volume := by
      have hcov_n := MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
        volume MeasurableSet.univ (fun _ _ ↦ fL.hasFDerivAt.hasFDerivWithinAt) hinj
        (g := fun y : Fin n → ℝ ↦ Real.exp (-S y))
      rw [himg, integrableOn_univ, integrableOn_univ] at hcov_n
      have h2 := hcov_n.mp hZ_int
      refine h2.congr (Eventually.of_forall fun x ↦ ?_)
      simp only [smul_eq_mul, hdet_fL, hfL_app]
    have h2 := h1.const_mul (|M.det|⁻¹)
    refine h2.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr hM_det).ne', one_mul]
  -- Elementary 3-line Jensen via `Real.add_one_le_exp`!
  let Δ : (Fin n → ℝ) → ℝ := fun x ↦ S (M.mulVec x) - S₀ x
  have hΔ_raw_int : Integrable (fun x : Fin n → ℝ ↦ Real.exp (-S₀ x) * Δ x) volume := by
    refine hΔ_int.mono'
      ((Real.continuous_exp.comp hS₀_cont.neg).mul
        ((hS_cont.comp fL.continuous).sub hS₀_cont)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  set μ : ℝ := (∫ x : Fin n → ℝ, Real.exp (-S₀ x) * Δ x ∂volume) / Z₀
  have hpt : ∀ x : Fin n → ℝ,
      Real.exp (-μ) * (Real.exp (-S₀ x) * (1 + μ) - Real.exp (-S₀ x) * Δ x) ≤
        Real.exp (-S (M.mulVec x)) := fun x ↦ by
    have hexp := Real.add_one_le_exp (-(Δ x - μ))
    have hmul :=
      mul_le_mul_of_nonneg_left hexp (mul_nonneg (Real.exp_pos (-μ)).le (Real.exp_pos (-S₀ x)).le)
    have hrhs : Real.exp (-μ) * Real.exp (-S₀ x) * Real.exp (-(Δ x - μ)) =
        Real.exp (-S (M.mulVec x)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [Δ]; ring
    rw [hrhs] at hmul
    exact (le_of_eq (by ring)).trans hmul
  have hlhs_int : Integrable
      (fun x : Fin n → ℝ ↦ Real.exp (-μ) * (Real.exp (-S₀ x) * (1 + μ) - Real.exp (-S₀ x) * Δ x))
      volume :=
    ((hZ₀_int.mul_const (1 + μ)).sub hΔ_raw_int).const_mul (Real.exp (-μ))
  have hint_le := MeasureTheory.integral_mono hlhs_int hZ_pull_int hpt
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_sub (hZ₀_int.mul_const (1 +
    μ)) hΔ_raw_int,
    MeasureTheory.integral_mul_const] at hint_le
  have hΔ_eq : (∫ x : Fin n → ℝ, Real.exp (-S₀ x) * Δ x ∂volume) = μ * Z₀ :=
    (div_mul_cancel₀ _ hZ₀_pos.ne').symm
  have hlhs_simp : Real.exp (-μ) * (Z₀ * (1 + μ) - ∫ x : Fin n →
    ℝ, Real.exp (-S₀ x) * Δ x ∂volume) =
      Real.exp (-μ) * Z₀ := by
    rw [hΔ_eq]; ring
  rw [hlhs_simp] at hint_le
  have hZ_lo : |M.det| * Real.exp (-μ) * Z₀ ≤ Z := by
    rw [hcov_Z]
    have hm := mul_le_mul_of_nonneg_left hint_le (abs_nonneg M.det)
    calc |M.det| * Real.exp (-μ) * Z₀ = |M.det| * (Real.exp (-μ) * Z₀) := by ring
      _ ≤ _ := hm
  have hrat_lo : |M.det| * Real.exp (-μ) ≤ Z / Z₀ := by
    rw [le_div_iff₀ hZ₀_pos]; exact hZ_lo
  have hlog := Real.log_le_log (mul_pos (abs_pos.mpr hM_det) (Real.exp_pos (-μ))) hrat_lo
  rw [Real.log_mul (abs_pos.mpr hM_det).ne' (Real.exp_pos (-μ)).ne', Real.log_exp] at hlog
  refine ⟨hZ₀_pos, hZ_pos, by linarith⟩

end CGDE4

end Aperanton.CurvedGaussianDetEvaluationAndOddTaylorFlow4D
