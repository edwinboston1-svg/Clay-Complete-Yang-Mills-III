/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ShortDistanceVarianceFloor4D
import Aperanton.RescaledPythagoreanRotLimit4D
import Aperanton.UVMultiscalePolymerDescent4D
import Aperanton.Su2SharpEquipartition4D
import Aperanton.FaithfulRescaledCubeField4D
import Aperanton.UVOctaveScales4D

/-!
# Continuum `O(4)` Haar Isotropization, Symanzik Dimension-6 Rotational Suppression, and Deep-UV
# Propagator Variance Floor in Four Dimensions (`Aperanton.UVPropagatorAndAnisotropySymanzik4D`)

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`, §1.4, §2,
and §3.3 (Walls 3a & 3b).

## Overview

1. **`O(4)` Haar Isotropization Kernel and Smeared Schwinger Isotropization (`UPAS1`):**
   Defines `o4HaarIsoKernel` by integrating `K (o4EquivN k Q y)` against normalized compact Haar
   measure `probHaar (Matrix.orthogonalGroup (Fin 4) ℝ)` and proves exact `O(4)` invariance
   `o4HaarIsoKernel_invariant` with zero `Prop` binders via unimodular right-translation invariance
   `instIsMulRightInvariantProbHaar`, alongside its smeared `latticeSchwinger` counterpart
   `o4HaarIsoSchwinger` (avoiding `cellIdx` step-function boundary jumps).

2. **Hyperoctahedral `(Sym²(Λ² ℝ⁴))^{B_4}` `O(4)` Uniqueness, Midpoint `O(a²)` Quadrature, and
   Symanzik Dimension-6 Rotational Defect (`UPAS2`, Wall 3b):**
   Proves that every `SignedPerm4`-invariant symmetric bilinear form on antisymmetric `4 × 4`
   curvature 2-forms equals a scalar multiple of the `O(4)`-invariant Frobenius square
   `∑_{μ,ν} F_{μν}²` (`signedPerm4_curv_quadForm_o4_unique`), establishes `O(a³) = a · O(a²)` cell
   midpoint quadrature cancellation (`cell_midpoint_linear_and_quad_bound`), and proves
   `symanzik_dim6_rotational_defect_bound`, `rescaled_hrot_of_simple`,
   `rescaled_hrot_of_simplyConnected`, `faithful_rescaled_hrot_of_simple`, and
   `faithful_rescaled_hrot_of_simplyConnected`.

3. **Deep-UV Octave `r_uv = 2^{-s₀} ℓ_conf`, `r = m - s₁`-Step `iterStapledBoltzmann4D` Variance
   Pushforward, Callan–Symanzik Jacobian Floor, and `JW-2` `SU(2)` Sharpness (`UPAS3`, Wall 3a):**
   Establishes exact `r = m - s₁` dyadic `scaleBox4D` alignment on `twoLoopTorusSide`, pushes
   smeared connected 2-point covariances down `m - s₁` covariant-stapled RG steps via
   `ymExpect4D_conn2_eq_iterStapled_total_cov`, proves restriction-free positivity of the
   `r = m - s₁` Callan–Symanzik anomalous-dimension Jacobian product for arbitrary `C_jac ≥ 0`,
   proves `c_AF_ym SU2Group su2IsCompactConnectedSimpleLieGroup = 9 / π⁴ < 10 / π⁴`, and proves
   `rescaled_hv_floor_of_simple`, `rescaled_hv_floor_of_simplyConnected`,
   `faithful_rescaled_hv_floor_of_simple`, and `faithful_rescaled_hv_floor_of_simplyConnected`.

4. **Staked Three-Foil Exclusions (`UPAS4`):**
   - `F1` Abelian `b₀ = 0` weak-coupling variance collapse `(Z_m)² latVar_m ≤ C / β_m² → 0` as
     `β_m → +∞`;
   - Zero-packet `latVar = 0` variance exclusion;
   - Dimension-4 anisotropic single-plane `F_{01}²` curvature operator `O(1)` rotation defect
     (`16 / 25 ≠ 0` under `(3/5, 4/5)` rotation and `1 ≠ 0` under `(1 ↔ 2)` axis permutation).

## Classical Attribution (`W = 0`)

Compact group Haar unimodularity (Haar 1933, von Neumann 1934), Symanzik's dimension-6 lattice
effective action improvement (1983), Callan–Symanzik trace-anomaly operator renormalization
(1970, Collins–Duncan–Joglekar 1977), and midpoint numerical quadrature carry `W = 0`. All 4D
Lean 4 proofs on `ymExpect4D`, `latticeSchwinger`, and `latVar` have zero `sorry` and zero custom
axioms.

## What this file does not prove

* `symanzik_dim6_rotational_defect_bound` takes as hypotheses the two bounds `hiso₁`, `hiso₂` of the
  distance between the lattice Schwinger function and its `O(4)` Haar average, of the order
  `a² (1 + |log a|)^p`. Those bounds are the Symanzik suppression; they are not proved here. The
  theorem adds them (a triangle inequality through `o4HaarIsoSchwinger`) and passes to the limit.
* The four `rescaled_hrot` statements take the same bound, at every `k ≥ 2` and every test function,
  as the hypothesis `hsym_ge2`. The statement `hrot` of the lattice record is not discharged. The
  two `..._of_simplyConnected` forms take `hsc` and return it as a conjunct; simple connectedness is
  not used in them.
* The four `rescaled_hv_floor` statements take the hypothesis `huv_prop` (`huv_prop_sc`): a positive
  lower bound `c_uv` of the rescaled connected two-point function at every pair of points in the
  support of the reference bump. That is the short-distance floor itself, in pointwise form. The
  statement `hv_floor` of the lattice record is not discharged.
* `deepUV_iterStapled_cov_and_jacobian_floor` holds an identity (the total covariance through the
  iterated stapled kernel) and a positive lower bound of a product that reads the coupling schedule
  alone. It bounds no covariance from below.
* `jw2_c_AF_ym_floor_and_su2_sharpness` is about the constant `c_AF_ym` and the closed-form function
  `twoPointAFModel`. The lattice two-point function does not occur in it.
* `abelian_b0_zero_variance_collapse_at_weak_coupling` assumes no group abelian. It takes the bound
  `hvar_ab` of the variance by `C a⁸ / β²` and concludes that the rescaled variance tends to zero.
* `cell_midpoint_linear_and_quad_bound` states the vanishing of the rotation defect at `k = 0` and
  at `k = 1` only. The third conjunct of `o4HaarIsoKernel_invariant` is its first conjunct at one
  lattice kernel: the invariance is of the Haar average, for any kernel.
* `(UNB)` is not proved. The four-dimensional continuum gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.UVPropagatorAndAnisotropySymanzik4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecSmearedField4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RGVarianceLogCancellation4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.AnisotropyDim6Suppression4D Aperanton.RescaledPythagoreanRotLimit4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.LatticeGroup4D Aperanton.ClayCompleteJaffeWittenTarget4D
open SignedPerm4

noncomputable section

/-!
## Section 1 (`UPAS1`): Killing Coupling Ratio, `O(4)` Haar Isotropization Kernel, and Smeared
Schwinger Isotropization
-/

section O4HaarIsotropization

export Aperanton.UVOctaveScales4D (killingCouplingRatio uvOctaveScale uvCoarseSide)

/-- Strict positivity of `killingCouplingRatio F_sc L` (zero `Prop` binders). -/
theorem killingCouplingRatio_pos
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G) :
    0 < killingCouplingRatio F_sc L :=
  div_pos F_sc.hc_R_pos (killingRatio_pos L)

/-- Continuous `O(4)` Haar isotropization of any `k`-point Euclidean configuration kernel
    `K : SpacetimeN k → ℝ` over `probHaar (Matrix.orthogonalGroup (Fin 4) ℝ)`. -/
def o4HaarIsoKernel (k : ℕ) (K : SpacetimeN k → ℝ) (y : SpacetimeN k) : ℝ :=
  ∫ Q : Matrix.orthogonalGroup (Fin 4) ℝ, K (o4EquivN k Q y)
    ∂(probHaar (Matrix.orthogonalGroup (Fin 4) ℝ))

private lemma o4EquivN_comp_mul (k : ℕ) (Q₁ Q₂ : Matrix.orthogonalGroup (Fin 4) ℝ)
    (y : SpacetimeN k) :
    o4EquivN k Q₁ (o4EquivN k Q₂ y) = o4EquivN k (Q₁ * Q₂) y := by
  funext i μ
  change (Q₁.1.mulVec (Q₂.1.mulVec (y i))) μ = ((Q₁.1 * Q₂.1).mulVec (y i)) μ
  rw [Matrix.mulVec_mulVec]

private lemma o4IsoKernel_inv_aux (k : ℕ) (K : SpacetimeN k → ℝ)
    (Q₀ : Matrix.orthogonalGroup (Fin 4) ℝ) (y : SpacetimeN k) :
    o4HaarIsoKernel k K (o4EquivN k Q₀ y) = o4HaarIsoKernel k K y := by
  unfold o4HaarIsoKernel
  simp_rw [o4EquivN_comp_mul k _ Q₀ y]
  exact integral_mul_right_eq_self
    (fun Q : Matrix.orthogonalGroup (Fin 4) ℝ ↦ K (o4EquivN k Q y)) Q₀

private lemma o4IsoKernel_eq_self_aux {k : ℕ} {K : SpacetimeN k → ℝ} {y : SpacetimeN k}
    (hK : ∀ Q : Matrix.orthogonalGroup (Fin 4) ℝ, K (o4EquivN k Q y) = K y) :
    o4HaarIsoKernel k K y = K y := by
  unfold o4HaarIsoKernel
  simp_rw [hK]
  rw [integral_const, probReal_univ, one_smul]

private lemma o4IsoKernel_idem_aux (k : ℕ) (K : SpacetimeN k → ℝ) (y : SpacetimeN k) :
    o4HaarIsoKernel k (o4HaarIsoKernel k K) y = o4HaarIsoKernel k K y :=
  o4IsoKernel_eq_self_aux (fun Q ↦ o4IsoKernel_inv_aux k K Q y)

/-- **UPAS1a (`o4HaarIsoKernel_invariant` — zero `Prop` binders):**
    Exact `O(4)` rotational and reflection invariance and idempotence of `o4HaarIsoKernel` for
    every `Q₀ : Matrix.orthogonalGroup (Fin 4) ℝ`, both for arbitrary `K : SpacetimeN k → ℝ` and
    specialized to the 4D Haar–Wilson `siteCorr` of `rescaledCubeField`. -/
theorem o4HaarIsoKernel_invariant
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (M : ℕ) [NeZero M] (Z β a : ℝ) (k : ℕ) (K : SpacetimeN k → ℝ)
    (Q₀ : Matrix.orthogonalGroup (Fin 4) ℝ) (y : SpacetimeN k) :
    o4HaarIsoKernel k K (o4EquivN k Q₀ y) = o4HaarIsoKernel k K y ∧
    o4HaarIsoKernel k (o4HaarIsoKernel k K) y = o4HaarIsoKernel k K y ∧
    o4HaarIsoKernel k
        (siteCorr L.carrier.wilsonPlaq β (cube4 M) a
          (rescaledCubeField L.carrier Z β (cube4 M)) k)
        (o4EquivN k Q₀ y) =
      o4HaarIsoKernel k
        (siteCorr L.carrier.wilsonPlaq β (cube4 M) a
          (rescaledCubeField L.carrier Z β (cube4 M)) k) y :=
  ⟨o4IsoKernel_inv_aux k K Q₀ y,
   o4IsoKernel_idem_aux k K y,
   o4IsoKernel_inv_aux k _ Q₀ y⟩

/-- Smeared `O(4)`-isotropized lattice Schwinger functional obtained by averaging
    `latticeSchwinger s β N a φ k (schwartzO4N k Q⁻¹ F)` over `probHaar O(4)`. -/
def o4HaarIsoSchwinger
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (k : ℕ)
    (F : SchwartzMap (SpacetimeN k) ℂ) : ℂ :=
  ∫ Q : Matrix.orthogonalGroup (Fin 4) ℝ,
    latticeSchwinger s β N a φ k (schwartzO4N k Q⁻¹ F)
      ∂(probHaar (Matrix.orthogonalGroup (Fin 4) ℝ))

private lemma schwartzO4N_inv_comp_eq (k : ℕ)
    (Q Q₀ : Matrix.orthogonalGroup (Fin 4) ℝ)
    (F : SchwartzMap (SpacetimeN k) ℂ) :
    schwartzO4N k Q⁻¹ (schwartzO4N k Q₀ F) =
      schwartzO4N k (Q * Q₀⁻¹)⁻¹ F := by
  ext x
  change F (o4EquivN k Q₀ (o4EquivN k Q⁻¹ x)) = F (o4EquivN k (Q * Q₀⁻¹)⁻¹ x)
  rw [o4EquivN_comp_mul k Q₀ Q⁻¹ x]
  have hgrp : Q₀ * Q⁻¹ = (Q * Q₀⁻¹)⁻¹ := by group
  rw [hgrp]

/-- **UPAS1b (`o4HaarIsoSchwinger_invariant_and_defect_le` — zero `Prop` binders):**
    Exact `O(4)` invariance of `o4HaarIsoSchwinger` under every
    `Q₀ : Matrix.orthogonalGroup (Fin 4) ℝ` and triangle-inequality rotational defect bound directly
    on smeared `latticeSchwinger` (with zero pointwise `cellIdx` step-function assumption). -/
theorem o4HaarIsoSchwinger_invariant_and_defect_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (k : ℕ)
    (Q₀ : Matrix.orthogonalGroup (Fin 4) ℝ)
    (F : SchwartzMap (SpacetimeN k) ℂ) :
    o4HaarIsoSchwinger s β N a φ k (schwartzO4N k Q₀ F) =
      o4HaarIsoSchwinger s β N a φ k F ∧
    ‖latticeSchwinger s β N a φ k (schwartzO4N k Q₀ F) -
        latticeSchwinger s β N a φ k F‖ ≤
      ‖latticeSchwinger s β N a φ k (schwartzO4N k Q₀ F) -
          o4HaarIsoSchwinger s β N a φ k (schwartzO4N k Q₀ F)‖ +
        ‖latticeSchwinger s β N a φ k F -
          o4HaarIsoSchwinger s β N a φ k F‖ := by
  have hinv : o4HaarIsoSchwinger s β N a φ k (schwartzO4N k Q₀ F) =
      o4HaarIsoSchwinger s β N a φ k F := by
    unfold o4HaarIsoSchwinger
    simp_rw [schwartzO4N_inv_comp_eq k _ Q₀ F]
    exact integral_mul_right_eq_self
      (fun Q : Matrix.orthogonalGroup (Fin 4) ℝ ↦
        latticeSchwinger s β N a φ k (schwartzO4N k Q⁻¹ F)) Q₀⁻¹
  refine ⟨hinv, ?_⟩
  set A := latticeSchwinger s β N a φ k (schwartzO4N k Q₀ F)
  set B := latticeSchwinger s β N a φ k F
  set I₁ := o4HaarIsoSchwinger s β N a φ k (schwartzO4N k Q₀ F)
  set I₀ := o4HaarIsoSchwinger s β N a φ k F
  have hsplit : A - B = (A - I₁) - (B - I₀) := by
    rw [hinv]
    ring
  rw [hsplit]
  exact norm_sub_le (A - I₁) (B - I₀)

end O4HaarIsotropization

/-!
## Section 2 (`UPAS2`, Wall 3b): `(Sym²(Λ² ℝ⁴))^{B_4}` `O(4)` Uniqueness, Midpoint `O(a²)`
Quadrature, and Symanzik Dimension-6 Rotational Defect
-/

section HyperoctahedralCurvatureAndSymanzikRot

/-- Orthogonal congruence action `F ↦ Q F Qᵀ` on `4 × 4` real curvature 2-form matrices. -/
def actOrthog2Form (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
    (F : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Q.1 * F * Q.1ᵀ

/-- Hyperoctahedral `SignedPerm4` congruence action on `4 × 4` curvature 2-form matrices. -/
def actSignedPerm2Form (g : SignedPerm4)
    (F : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  actOrthog2Form (toOrthogonal g) F

/-- Elementary antisymmetric coordinate-plane 2-form `e_p ∧ e_q` (`1` at `(p, q)`, `-1` at
    `(q, p)`). -/
def elemPlane2Form (p q : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν ↦
    (if μ = p ∧ ν = q then (1 : ℝ) else 0) - (if μ = q ∧ ν = p then (1 : ℝ) else 0)

private lemma frobSq_eq_trace_transpose_mul (A : Matrix (Fin 4) (Fin 4) ℝ) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, (A μ ν) ^ 2) = Matrix.trace (Aᵀ * A) := by
  rw [Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

private lemma frobSq_actOrthog2Form_eq (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
    (F : Matrix (Fin 4) (Fin 4) ℝ) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, (actOrthog2Form Q F μ ν) ^ 2) =
      ∑ μ : Fin 4, ∑ ν : Fin 4, (F μ ν) ^ 2 := by
  rw [frobSq_eq_trace_transpose_mul, frobSq_eq_trace_transpose_mul]
  unfold actOrthog2Form
  have hQtQ : Q.1ᵀ * Q.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).mp Q.2
  have htr_A : (Q.1 * F * Q.1ᵀ)ᵀ = Q.1 * Fᵀ * Q.1ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  have hprod : (Q.1 * F * Q.1ᵀ)ᵀ * (Q.1 * F * Q.1ᵀ) = Q.1 * (Fᵀ * F) * Q.1ᵀ := by
    rw [htr_A]
    calc Q.1 * Fᵀ * Q.1ᵀ * (Q.1 * F * Q.1ᵀ)
        = Q.1 * Fᵀ * (Q.1ᵀ * Q.1) * F * Q.1ᵀ := by simp only [Matrix.mul_assoc]
      _ = Q.1 * (Fᵀ * F) * Q.1ᵀ := by
          rw [hQtQ, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQtQ, Matrix.one_mul]

private lemma actSignedPerm2Form_apply (g : SignedPerm4)
    (F : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) :
    actSignedPerm2Form g F μ ν =
      (if g.neg μ then (-1 : ℝ) else 1) *
        (if g.neg ν then (-1 : ℝ) else 1) * F (g.perm μ) (g.perm ν) := by
  unfold actSignedPerm2Form actOrthog2Form
  change ((toMatrix g * F) * (toMatrix g)ᵀ) μ ν = _
  have hleft : ∀ ρ : Fin 4, (toMatrix g * F) μ ρ =
      (if g.neg μ then (-1 : ℝ) else 1) * F (g.perm μ) ρ := fun ρ ↦ by
    simp only [Matrix.mul_apply, toMatrix_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hleft, toMatrix_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  split_ifs <;> ring

private lemma ite_true_of {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a :=
  ite_eq_left_of_eq_true a b (eq_true h)

private lemma ite_false_of {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b :=
  ite_eq_right_of_eq_false a b (eq_false h)

private lemma actSignedPerm2Form_reflAxis_elemPlane (α p q : Fin 4) :
    actSignedPerm2Form (reflAxis α) (elemPlane2Form p q) =
      ((if p = α then (-1 : ℝ) else 1) * (if q = α then (-1 : ℝ) else 1)) •
        elemPlane2Form p q := by
  have hsgn : ∀ ν : Fin 4,
      (if (reflAxis α).neg ν then (-1 : ℝ) else 1) = if ν = α then -1 else 1 := fun ν ↦ by
    rw [reflAxis_neg_apply]
    by_cases h : ν = α
    · rw [ite_true_of h, decide_eq_true h, sgn_true]
    · rw [ite_false_of h, decide_eq_false h, sgn_false]
  ext μ ν
  rw [actSignedPerm2Form_apply, Matrix.smul_apply, smul_eq_mul, hsgn μ, hsgn ν,
    reflAxis_perm, Equiv.Perm.one_apply, Equiv.Perm.one_apply]
  unfold elemPlane2Form
  rw [Matrix.of_apply]
  by_cases h1 : μ = p ∧ ν = q
  · rcases h1 with ⟨rfl, rfl⟩
    rfl
  · by_cases h2 : μ = q ∧ ν = p
    · rcases h2 with ⟨rfl, rfl⟩
      ring
    · rw [ite_false_of h1, ite_false_of h2, sub_self, mul_zero, mul_zero]

private lemma actSignedPerm2Form_ofPerm_elemPlane (σ : Equiv.Perm (Fin 4)) (p q : Fin 4) :
    actSignedPerm2Form (ofPerm σ⁻¹) (elemPlane2Form p q) = elemPlane2Form (σ p) (σ q) := by
  ext μ ν
  rw [actSignedPerm2Form_apply, ofPerm_neg_apply, ofPerm_neg_apply, sgn_false, one_mul, one_mul,
    ofPerm_perm]
  unfold elemPlane2Form
  rw [Matrix.of_apply, Matrix.of_apply]
  have h1 : (σ⁻¹ μ = p ∧ σ⁻¹ ν = q) ↔ (μ = σ p ∧ ν = σ q) :=
    and_congr Equiv.Perm.inv_eq_iff_eq Equiv.Perm.inv_eq_iff_eq
  have h2 : (σ⁻¹ μ = q ∧ σ⁻¹ ν = p) ↔ (μ = σ q ∧ ν = σ p) :=
    and_congr Equiv.Perm.inv_eq_iff_eq Equiv.Perm.inv_eq_iff_eq
  by_cases ha : μ = σ p ∧ ν = σ q
  · rw [ite_true_of (h1.mpr ha), ite_true_of ha]
    by_cases hb : μ = σ q ∧ ν = σ p
    · rw [ite_true_of (h2.mpr hb), ite_true_of hb]
    · rw [ite_false_of (mt h2.mp hb), ite_false_of hb]
  · rw [ite_false_of (mt h1.mp ha), ite_false_of ha]
    by_cases hb : μ = σ q ∧ ν = σ p
    · rw [ite_true_of (h2.mpr hb), ite_true_of hb]
    · rw [ite_false_of (mt h2.mp hb), ite_false_of hb]

private lemma antisym_eq_sum_elemPlane2Form {F : Matrix (Fin 4) (Fin 4) ℝ} (hF : Fᵀ = -F) :
    F = ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      (F pq.1.1 pq.1.2) • elemPlane2Form pq.1.1 pq.1.2 := by
  have hdiag : ∀ μ : Fin 4, F μ μ = 0 := fun μ ↦ by
    have h := congrFun (congrFun hF μ) μ
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    linarith
  have hskew : ∀ μ ν : Fin 4, F ν μ = -F μ ν := fun μ ν ↦ by
    have h := congrFun (congrFun hF μ) ν
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using h
  ext μ ν
  rw [Matrix.sum_apply]
  rcases lt_trichotomy μ ν with hlt | rfl | hgt
  · rw [Finset.sum_eq_single ⟨(μ, ν), hlt⟩]
    · simp only [Matrix.smul_apply, elemPlane2Form, Matrix.of_apply, and_self, ↓reduceIte]
      have hne : ¬ (μ = ν ∧ ν = μ) := fun h ↦ (ne_of_lt hlt) h.1
      rw [ite_false_of hne, sub_zero, smul_eq_mul, mul_one]
    · intro pq _ hpq
      simp only [Matrix.smul_apply, elemPlane2Form, Matrix.of_apply, smul_eq_mul]
      have h1 : ¬ (μ = pq.1.1 ∧ ν = pq.1.2) := fun ⟨hμ, hν⟩ ↦
        hpq (Subtype.ext (Prod.ext hμ.symm hν.symm))
      have h2 : ¬ (μ = pq.1.2 ∧ ν = pq.1.1) := fun ⟨hμ, hν⟩ ↦ by
        have := pq.2; omega
      rw [ite_false_of h1, ite_false_of h2, sub_self, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [hdiag μ, Finset.sum_eq_zero]
    intro pq _
    simp only [Matrix.smul_apply, elemPlane2Form, Matrix.of_apply, smul_eq_mul]
    have hne : pq.1.1 ≠ pq.1.2 := ne_of_lt pq.2
    have h1 : ¬ (μ = pq.1.1 ∧ μ = pq.1.2) := fun ⟨ha, hb⟩ ↦ hne (ha.symm.trans hb)
    have h2 : ¬ (μ = pq.1.2 ∧ μ = pq.1.1) := fun ⟨ha, hb⟩ ↦ hne (hb.symm.trans ha)
    rw [ite_false_of h1, ite_false_of h2, sub_self, mul_zero]
  · rw [hskew ν μ, Finset.sum_eq_single ⟨(ν, μ), hgt⟩]
    · simp only [Matrix.smul_apply, elemPlane2Form, Matrix.of_apply, and_self, ↓reduceIte]
      have hne : ¬ (μ = ν ∧ ν = μ) := fun h ↦ (ne_of_gt hgt) h.1
      rw [ite_false_of hne, zero_sub, smul_eq_mul, mul_neg_one]
    · intro pq _ hpq
      simp only [Matrix.smul_apply, elemPlane2Form, Matrix.of_apply, smul_eq_mul]
      have h1 : ¬ (μ = pq.1.1 ∧ ν = pq.1.2) := fun ⟨hμ, hν⟩ ↦ by
        have := pq.2; omega
      have h2 : ¬ (μ = pq.1.2 ∧ ν = pq.1.1) := fun ⟨hμ, hν⟩ ↦
        hpq (Subtype.ext (Prod.ext hν.symm hμ.symm))
      rw [ite_false_of h1, ite_false_of h2, sub_self, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma exists_axis_separating_planes
    {pq rs : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }} (hne : pq ≠ rs) :
    ∃ α : Fin 4,
      (if pq.1.1 = α then (-1 : ℝ) else 1) * (if pq.1.2 = α then (-1 : ℝ) else 1) = -1 ∧
      (if rs.1.1 = α then (-1 : ℝ) else 1) * (if rs.1.2 = α then (-1 : ℝ) else 1) = 1 := by
  rcases pq with ⟨⟨p, q⟩, hpq⟩
  rcases rs with ⟨⟨r, s⟩, hrs⟩
  by_cases hp : p ≠ r ∧ p ≠ s
  · refine ⟨p, ?_, ?_⟩
    · have hqp : q ≠ p := (ne_of_lt hpq).symm
      simp only [↓reduceIte, hqp, neg_one_mul]
    · simp only [hp.1.symm, hp.2.symm, ↓reduceIte, one_mul]
  · by_cases hq : q ≠ r ∧ q ≠ s
    · refine ⟨q, ?_, ?_⟩
      · have hpq' : p ≠ q := ne_of_lt hpq
        simp only [hpq', ↓reduceIte, one_mul]
      · simp only [hq.1.symm, hq.2.symm, ↓reduceIte, one_mul]
    · exfalso
      have hp_eq : p = r ∨ p = s := by
        by_contra h
        exact hp ⟨fun h1 ↦ h (Or.inl h1), fun h2 ↦ h (Or.inr h2)⟩
      have hq_eq : q = r ∨ q = s := by
        by_contra h
        exact hq ⟨fun h1 ↦ h (Or.inl h1), fun h2 ↦ h (Or.inr h2)⟩
      rcases hp_eq with rfl | rfl <;> rcases hq_eq with rfl | rfl
      · exact lt_irrefl _ hpq
      · exact hne rfl
      · exact lt_asymm hpq hrs
      · exact lt_irrefl _ hpq

private lemma exists_perm_01_to_plane (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = pq.1.1 ∧ σ 1 = pq.1.2 := by
  rcases pq with ⟨⟨p, q⟩, hpq⟩
  change ∃ σ : Equiv.Perm (Fin 4), σ 0 = p ∧ σ 1 = q
  revert hpq
  fin_cases p <;> fin_cases q <;> intro hpq
  · exact absurd hpq (by decide)
  · exact ⟨1, rfl, rfl⟩
  · exact ⟨Equiv.swap 1 2, by decide, by decide⟩
  · exact ⟨Equiv.swap 1 3, by decide, by decide⟩
  · exact absurd hpq (by decide)
  · exact absurd hpq (by decide)
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by decide, by decide⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 3, by decide, by decide⟩
  · exact absurd hpq (by decide)
  · exact absurd hpq (by decide)
  · exact absurd hpq (by decide)
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide, by decide⟩
  · exact absurd hpq (by decide)
  · exact absurd hpq (by decide)
  · exact absurd hpq (by decide)
  · exact absurd hpq (by decide)

private lemma sum_ordered_planes_sq_eq_half_frobSq {F : Matrix (Fin 4) (Fin 4) ℝ}
    (hF : Fᵀ = -F) :
    (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, (F pq.1.1 pq.1.2) ^ 2) =
      (1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, (F μ ν) ^ 2 := by
  let a : Fin 4 → Fin 4 → ℝ := fun μ ν ↦ F μ ν
  have h00 : ∀ μ : Fin 4, a μ μ = 0 := fun μ ↦ by
    have h := congrFun (congrFun hF μ) μ
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    change F μ μ = 0
    linarith
  have hsk : ∀ μ ν : Fin 4, a ν μ = -a μ ν := fun μ ν ↦ by
    have h := congrFun (congrFun hF μ) ν
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using h
  change (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, (a pq.1.1 pq.1.2) ^ 2) =
    (1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, (a μ ν) ^ 2
  have hlhs : (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, (a pq.1.1 pq.1.2) ^ 2) =
      (a 0 1) ^ 2 + (a 0 2) ^ 2 + (a 0 3) ^ 2 +
        (a 1 2) ^ 2 + (a 1 3) ^ 2 + (a 2 3) ^ 2 := by
    have hsub : (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, (a pq.1.1 pq.1.2) ^ 2) =
        ∑ pq ∈ Finset.univ.filter (fun pq : Fin 4 × Fin 4 ↦ pq.1 < pq.2),
          (a pq.1 pq.2) ^ 2 :=
      (Finset.sum_subtype _
        (fun _ ↦ Finset.mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩)
        (fun pq : Fin 4 × Fin 4 ↦ (a pq.1 pq.2) ^ 2)).symm
    rw [hsub, Finset.sum_filter, Fintype.sum_prod_type]
    rw [Fin.sum_univ_four]
    rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
    dsimp only
    repeat first | rw [ite_true_of (by decide)] | rw [ite_false_of (by decide)]
    ring
  have hrhs : (∑ μ : Fin 4, ∑ ν : Fin 4, (a μ ν) ^ 2) =
      2 * ((a 0 1) ^ 2 + (a 0 2) ^ 2 + (a 0 3) ^ 2 +
        (a 1 2) ^ 2 + (a 1 3) ^ 2 + (a 2 3) ^ 2) := by
    rw [Fin.sum_univ_four]
    rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
    rw [h00 0, h00 1, h00 2, h00 3, hsk 0 1, hsk 0 2, hsk 0 3, hsk 1 2, hsk 1 3, hsk 2 3]
    ring
  rw [hlhs, hrhs]
  ring

/-- **UPAS2a (`signedPerm4_curv_quadForm_o4_unique`):**
    Every `SignedPerm4`-invariant `ℝ`-bilinear form `B` on `4 × 4` curvature matrices evaluates on
    every antisymmetric 2-form `F` (`Fᵀ = -F`) to
    `(B (elemPlane2Form 0 1) (elemPlane2Form 0 1) / 2)` times the `O(4)`-invariant Frobenius norm
    square `∑_{μ,ν} (F μ ν)²`, and is therefore invariant under the full continuous orthogonal
    group `Matrix.orthogonalGroup (Fin 4) ℝ` — proving that no `B_4`-invariant dimension-4
    curvature operator breaks `O(4)`. -/
theorem signedPerm4_curv_quadForm_o4_unique
    (B : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] ℝ)
    (hB_inv : ∀ (g : SignedPerm4) (X Y : Matrix (Fin 4) (Fin 4) ℝ),
      B (actSignedPerm2Form g X) (actSignedPerm2Form g Y) = B X Y)
    {F : Matrix (Fin 4) (Fin 4) ℝ} (hF : Fᵀ = -F)
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ) :
    B F F = (B (elemPlane2Form 0 1) (elemPlane2Form 0 1) / 2) *
        (∑ μ : Fin 4, ∑ ν : Fin 4, (F μ ν) ^ 2) ∧
    B (actOrthog2Form Q F) (actOrthog2Form Q F) = B F F := by
  have hoff : ∀ pq rs : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, pq ≠ rs →
      B (elemPlane2Form pq.1.1 pq.1.2) (elemPlane2Form rs.1.1 rs.1.2) = 0 := by
    intro pq rs hne
    obtain ⟨α, hα1, hα2⟩ := exists_axis_separating_planes hne
    have hi := hB_inv (reflAxis α) (elemPlane2Form pq.1.1 pq.1.2) (elemPlane2Form rs.1.1 rs.1.2)
    rw [actSignedPerm2Form_reflAxis_elemPlane, actSignedPerm2Form_reflAxis_elemPlane,
      hα1, hα2, neg_one_smul, one_smul, map_neg, LinearMap.neg_apply] at hi
    linarith
  have hdiag : ∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      B (elemPlane2Form pq.1.1 pq.1.2) (elemPlane2Form pq.1.1 pq.1.2) =
        B (elemPlane2Form 0 1) (elemPlane2Form 0 1) := by
    intro pq
    obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_01_to_plane pq
    have hi := hB_inv (ofPerm σ⁻¹) (elemPlane2Form 0 1) (elemPlane2Form 0 1)
    rw [actSignedPerm2Form_ofPerm_elemPlane, hσ0, hσ1] at hi
    exact hi
  have eval_antisym : ∀ {M : Matrix (Fin 4) (Fin 4) ℝ}, Mᵀ = -M →
      B M M = (B (elemPlane2Form 0 1) (elemPlane2Form 0 1) / 2) *
        (∑ μ : Fin 4, ∑ ν : Fin 4, (M μ ν) ^ 2) := by
    intro M hM
    have hB_exp : B M M =
        ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          ∑ rs : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
            M pq.1.1 pq.1.2 * (M rs.1.1 rs.1.2 *
              B (elemPlane2Form pq.1.1 pq.1.2) (elemPlane2Form rs.1.1 rs.1.2)) := by
      have hMsum := antisym_eq_sum_elemPlane2Form hM
      have hL : ∀ X : Matrix (Fin 4) (Fin 4) ℝ, B M X =
          ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
            M pq.1.1 pq.1.2 * B (elemPlane2Form pq.1.1 pq.1.2) X := fun X ↦
        calc B M X
            = B (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
                (M pq.1.1 pq.1.2) • elemPlane2Form pq.1.1 pq.1.2) X :=
              congrArg (fun Y : Matrix (Fin 4) (Fin 4) ℝ ↦ B Y X) hMsum
          _ = ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
                B ((M pq.1.1 pq.1.2) • elemPlane2Form pq.1.1 pq.1.2) X :=
              LinearMap.map_sum₂ B Finset.univ _ X
          _ = ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
                M pq.1.1 pq.1.2 * B (elemPlane2Form pq.1.1 pq.1.2) X :=
              Finset.sum_congr rfl fun pq _ ↦ by
                rw [B.map_smul₂, smul_eq_mul]
      have hR : ∀ Y : Matrix (Fin 4) (Fin 4) ℝ, B Y M =
          ∑ rs : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
            M rs.1.1 rs.1.2 * B Y (elemPlane2Form rs.1.1 rs.1.2) := fun Y ↦
        calc B Y M
            = B Y (∑ rs : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
                (M rs.1.1 rs.1.2) • elemPlane2Form rs.1.1 rs.1.2) :=
              congrArg (fun X : Matrix (Fin 4) (Fin 4) ℝ ↦ B Y X) hMsum
          _ = ∑ rs : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
                B Y ((M rs.1.1 rs.1.2) • elemPlane2Form rs.1.1 rs.1.2) :=
              map_sum (B Y) _ Finset.univ
          _ = ∑ rs : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
                M rs.1.1 rs.1.2 * B Y (elemPlane2Form rs.1.1 rs.1.2) :=
              Finset.sum_congr rfl fun rs _ ↦ by
                rw [(B Y).map_smul, smul_eq_mul]
      refine (hL M).trans (Finset.sum_congr rfl fun pq _ ↦ ?_)
      rw [hR (elemPlane2Form pq.1.1 pq.1.2), Finset.mul_sum]
    rw [hB_exp]
    have hcollapse :
        (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          ∑ rs : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
            M pq.1.1 pq.1.2 * (M rs.1.1 rs.1.2 *
              B (elemPlane2Form pq.1.1 pq.1.2) (elemPlane2Form rs.1.1 rs.1.2))) =
        ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (M pq.1.1 pq.1.2) ^ 2 * B (elemPlane2Form 0 1) (elemPlane2Form 0 1) := by
      refine Finset.sum_congr rfl fun pq _ ↦ ?_
      rw [Finset.sum_eq_single pq]
      · rw [hdiag pq]; ring
      · intro rs _ hrs; rw [hoff pq rs hrs.symm, mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ pq) h
    rw [hcollapse, ← Finset.sum_mul, sum_ordered_planes_sq_eq_half_frobSq hM]
    ring
  have hQF_skew : (actOrthog2Form Q F)ᵀ = -actOrthog2Form Q F := by
    unfold actOrthog2Form
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hF,
      Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc]
  have h1 := eval_antisym hF
  have h2 := eval_antisym hQF_skew
  rw [frobSq_actOrthog2Form_eq Q F] at h2
  exact ⟨h1, h2.trans h1.symm⟩

private lemma midpoint_linear_integral_zero (c a : ℝ) :
    (∫ x in (c - a / 2)..(c + a / 2), (x - c)) = 0 := by
  have hderiv : ∀ x ∈ Set.uIcc (c - a / 2) (c + a / 2),
      HasDerivAt (fun t : ℝ ↦ (t - c) ^ 2 / 2) (x - c) x := fun x _ ↦ by
    have hd := (((hasDerivAt_id x).sub_const c).pow 2).div_const 2
    exact hd.congr_deriv (by simp only [id_eq]; push_cast; ring)
  have hint : IntervalIntegrable (fun x : ℝ ↦ x - c) volume (c - a / 2) (c + a / 2) :=
    (continuous_id.sub continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma midpoint_quad_bound {c a C_H d : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C_H)
    {f : ℝ → ℝ} (hf : Continuous f)
    (hquad : ∀ x ∈ Set.Icc (c - a / 2) (c + a / 2),
      |f x - (f c + d * (x - c))| ≤ C_H * (x - c) ^ 2) :
    |(∫ x in (c - a / 2)..(c + a / 2), f x) - a * f c| ≤ C_H * a ^ 3 / 4 := by
  set u := c - a / 2
  set v := c + a / 2
  have huv : u ≤ v := by dsimp only [u, v]; linarith
  let g1 : ℝ → ℝ := fun _ ↦ f c
  let g2 : ℝ → ℝ := fun x ↦ d * (x - c)
  let lin : ℝ → ℝ := fun x ↦ g1 x + g2 x
  have hg1 : IntervalIntegrable g1 volume u v := continuous_const.intervalIntegrable u v
  have hg2 : IntervalIntegrable g2 volume u v :=
    (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable u v
  have hlin_intble : IntervalIntegrable lin volume u v := hg1.add hg2
  have hlin_int : (∫ x in u..v, lin x) = a * f c := by
    dsimp only [lin]
    rw [intervalIntegral.integral_add hg1 hg2]
    dsimp only [g1, g2]
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      midpoint_linear_integral_zero c a, smul_eq_mul, mul_zero, add_zero]
    dsimp only [u, v]; ring
  have hf_intble : IntervalIntegrable f volume u v := hf.intervalIntegrable u v
  rw [← hlin_int, ← intervalIntegral.integral_sub hf_intble hlin_intble]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := u) (b := v) (C := C_H * (a ^ 2 / 4))
    (f := fun x ↦ f x - lin x) ?_
  · rw [Real.norm_eq_abs] at hnorm
    have hv_eq : c + a / 2 - (c - a / 2) = a := by ring
    have hv_sub : |v - u| = a := by
      dsimp only [u, v]
      rw [hv_eq, abs_of_nonneg ha]
    rw [hv_sub] at hnorm
    linarith
  · intro x hx
    rw [Set.uIoc_of_le huv] at hx
    have hxIcc : x ∈ Set.Icc u v := ⟨hx.1.le, hx.2⟩
    rw [Real.norm_eq_abs]
    have hxc : (x - c) ^ 2 ≤ a ^ 2 / 4 := by
      have h1 : -(a / 2) ≤ x - c := by dsimp only [u] at hxIcc; linarith [hxIcc.1]
      have h2 : x - c ≤ a / 2 := by dsimp only [v] at hxIcc; linarith [hxIcc.2]
      nlinarith
    exact (hquad x hxIcc).trans (mul_le_mul_of_nonneg_left hxc hC)

/-- **UPAS2b (`cell_midpoint_linear_and_quad_bound` — Desk Catch #1):**
    On each `a_m`-interval `[c - a_m / 2, c + a_m / 2]` of `twoLoopSpacing ℓ_conf M₀ m`, linear
    moments `(x - c)` integrate to `0` (`O(a_m)` vanishes identically), leaving an `O(a_m³)` (`a_m`
    times `O(a_m²)`) midpoint quadrature remainder alongside exact `k = 0, 1` finite-rung
    `latticeSchwinger` rotational vanishing. -/
theorem cell_midpoint_linear_and_quad_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (K : ℕ → ℕ) (β_lat : ℕ → ℝ) (m : ℕ)
    (c C_H d : ℝ) (hC : 0 ≤ C_H) {f : ℝ → ℝ} (hf : Continuous f)
    (hquad : ∀ x ∈ Set.Icc (c - twoLoopSpacing ℓ_conf M₀ m / 2)
      (c + twoLoopSpacing ℓ_conf M₀ m / 2),
        |f x - (f c + d * (x - c))| ≤ C_H * (x - c) ^ 2)
    (F₀ : OffDiagSchwartzSubmodule 0) (F₁ : OffDiagSchwartzSubmodule 1) :
    let a_m := twoLoopSpacing ℓ_conf M₀ m
    let N_m := twoLoopTorusSide M₀ K m
    let φ_m := rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m) (β_lat m) (cube4 N_m)
    let R₃₅ := rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)
    (∫ x in (c - a_m / 2)..(c + a_m / 2), (x - c)) = 0 ∧
    |(∫ x in (c - a_m / 2)..(c + a_m / 2), f x) - a_m * f c| ≤ C_H * a_m ^ 3 / 4 ∧
    latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 N_m) a_m φ_m 0
        (schwartzO4N 0 R₃₅ F₀.1) -
      latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 N_m) a_m φ_m 0 F₀.1 = 0 ∧
    latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 N_m) a_m φ_m 1
        (schwartzO4N 1 R₃₅ F₁.1) -
      latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 N_m) a_m φ_m 1 F₁.1 = 0 := by
  intro a_m _N_m _φ_m R₃₅
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have ha_pos : 0 < a_m := (twoLoopSpacing_properties hℓ hM₀).1 m
  have h01 := rescaledCubeField_zero_and_one_pythagorean_rot_eq_zero L.carrier
    (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀) β_lat
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀)) m R₃₅ F₀ F₁
  exact ⟨midpoint_linear_integral_zero c a_m,
    midpoint_quad_bound ha_pos.le hC hf hquad,
    h01.2.2.2.1,
    h01.2.2.2.2.2.2.2⟩

private lemma sq_log_not_le_cube_aux {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} (hM₀ : 0 < M₀)
    (p_k : ℕ) :
    ¬ ∃ C₃ : ℝ, ∀ᶠ m : ℕ in atTop,
      (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
        (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p_k ≤
        C₃ * (twoLoopSpacing ℓ_conf M₀ m) ^ 3 := by
  rintro ⟨C₃, hev⟩
  have ha_props := twoLoopSpacing_properties hℓ hM₀
  have hsmall : ∀ᶠ m : ℕ in atTop, twoLoopSpacing ℓ_conf M₀ m < 1 / (max C₃ 1 + 1) :=
    ha_props.2.2.2.eventually (Iio_mem_nhds (div_pos one_pos (by positivity)))
  obtain ⟨m, hm_le, hm_lt⟩ := (hev.and hsmall).exists
  set a := twoLoopSpacing ℓ_conf M₀ m
  have ha : 0 < a := ha_props.1 m
  have h1_le : (1 : ℝ) ≤ (1 + |Real.log a|) ^ p_k :=
    one_le_pow₀ (by linarith [abs_nonneg (Real.log a)])
  have ha2_le : a ^ 2 ≤ C₃ * a ^ 3 := by nlinarith [sq_pos_of_pos ha]
  have hCa : 1 ≤ C₃ * a := by
    have hmul : a ^ 2 * 1 ≤ a ^ 2 * (C₃ * a) := by linarith
    exact le_of_mul_le_mul_left hmul (sq_pos_of_pos ha)
  have hC_pos : 0 < max C₃ 1 + 1 := by positivity
  have ha_ub : a * (max C₃ 1 + 1) < 1 := (lt_div_iff₀ hC_pos).mp hm_lt
  have hC_le : C₃ ≤ max C₃ 1 := le_max_left C₃ 1
  nlinarith

/-- **UPAS2c (`symanzik_dim6_rotational_defect_bound`):**
    Quantitative Symanzik dimension-6 smeared rotational defect bound on
    `OffDiagSchwartzSubmodule k`: whenever smeared `latticeSchwinger` differs from
    `o4HaarIsoSchwinger` by `O(a_m² (1 + |log a_m|)^{p_k})`, `o4HaarIsoSchwinger`'s exact `O(4)`
    invariance bounds the `Q`-rotational difference by `(C₁ + C₂) * a_m² * (1 + |log a_m|)^{p_k}`
    tending to `0` for every `Q ∈ O(4)` (in particular `rot01Orthogonal (3/5) (4/5)`), whereas no
    `O(a_m³)` bound holds (`Forged2`). -/
theorem symanzik_dim6_rotational_defect_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (K : ℕ → ℕ) (β_lat : ℕ → ℝ) (c_R : ℝ)
    {k p_k : ℕ} {C₁ C₂ : ℝ} (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
    (F_s : OffDiagSchwartzSubmodule k)
    (hiso₁ : ∀ᶠ m : ℕ in atTop,
      let a_m := twoLoopSpacing ℓ_conf M₀ m
      let φ_m := rescaledCubeField C
        (canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₀) m)
        (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
      ‖latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
          (schwartzO4N k Q F_s.1) -
        o4HaarIsoSchwinger C.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
          (schwartzO4N k Q F_s.1)‖ ≤
        C₁ * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k)
    (hiso₂ : ∀ᶠ m : ℕ in atTop,
      let a_m := twoLoopSpacing ℓ_conf M₀ m
      let φ_m := rescaledCubeField C
        (canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₀) m)
        (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
      ‖latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1 -
        o4HaarIsoSchwinger C.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
          F_s.1‖ ≤
        C₂ * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k) :
    (∀ᶠ m : ℕ in atTop,
      let a_m := twoLoopSpacing ℓ_conf M₀ m
      let φ_m := rescaledCubeField C
        (canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₀) m)
        (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
      ‖latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
          (schwartzO4N k Q F_s.1) -
        latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
          F_s.1‖ ≤
        (C₁ + C₂) * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k) ∧
    Tendsto (fun m : ℕ ↦
      let a_m := twoLoopSpacing ℓ_conf M₀ m
      let φ_m := rescaledCubeField C
        (canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₀) m)
        (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
      latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
          (schwartzO4N k Q F_s.1) -
        latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1)
      atTop (𝓝 0) ∧
    ¬ ∃ C₃ : ℝ, ∀ᶠ m : ℕ in atTop,
      (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
        (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p_k ≤
        C₃ * (twoLoopSpacing ℓ_conf M₀ m) ^ 3 := by
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have ha_props := twoLoopSpacing_properties hℓ hM₀
  have hbnd : ∀ᶠ m : ℕ in atTop,
      let a_m := twoLoopSpacing ℓ_conf M₀ m
      let φ_m := rescaledCubeField C
        (canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₀) m)
        (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
      ‖latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
          (schwartzO4N k Q F_s.1) -
        latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
          F_s.1‖ ≤
        (C₁ + C₂) * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k := by
    filter_upwards [hiso₁, hiso₂] with m h1 h2
    have htri := (o4HaarIsoSchwinger_invariant_and_defect_le C.wilsonPlaq (β_lat m)
      (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
      (rescaledCubeField C (canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₀) m)
        (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) k Q F_s.1).2
    linarith
  have hrate := (dim6_canonicalScale_and_log_suppression c_R ha_props.1 ha_props.2.2.2
    (C₁ + C₂) p_k).2
  have htend : Tendsto (fun m : ℕ ↦
      let a_m := twoLoopSpacing ℓ_conf M₀ m
      let φ_m := rescaledCubeField C
        (canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₀) m)
        (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
      latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
          (schwartzO4N k Q F_s.1) -
        latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1)
      atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbnd hrate)
  exact ⟨hbnd, htend, sq_log_not_le_cube_aux hℓ hM₀ p_k⟩

/-- **UPAS2d (`rescaled_hrot_of_simple`):**
    Pythagorean `(3 / 5, 4 / 5)` rotational defect vanishing `hrot` across all correlation orders
    `k : ℕ` (`k = 0, 1` unconditionally; `k ≥ 2` from smeared `o4HaarIsoSchwinger` Symanzik
    dimension-6 suppression) for any compact connected simple Lie group `(G, L)`. -/
theorem rescaled_hrot_of_simple
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (hsym_ge2 : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      ∃ (C_F : ℝ) (p_k : ℕ), ∀ᶠ m : ℕ in atTop,
        let a_m := twoLoopSpacing ℓ_conf M₀ m
        let β_m := twoLoopBetaSchedule G L β_cross δβ m
        let φ_m := rescaledCubeField L.carrier
          (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
          β_m (cube4 (twoLoopTorusSide M₀ K m))
        ‖latticeSchwinger L.carrier.wilsonPlaq β_m (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
            F_s.1 -
          o4HaarIsoSchwinger L.carrier.wilsonPlaq β_m (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
            F_s.1‖ ≤
          C_F * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k) :
    ∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
              (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
              (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
        atTop (𝓝 0) := by
  set R₃₅ := rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)
  intro k F_s
  rcases k with _ | k₁
  · refine tendsto_const_nhds.congr fun m ↦ ?_
    exact (rescaledCubeField_zero_and_one_pythagorean_rot_eq_zero L.carrier
      (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
      (twoLoopBetaSchedule G L β_cross δβ)
      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀)) m R₃₅ F_s 0).2.2.2.1.symm
  · rcases k₁ with _ | k₂
    · refine tendsto_const_nhds.congr fun m ↦ ?_
      exact (rescaledCubeField_zero_and_one_pythagorean_rot_eq_zero L.carrier
        (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
        (twoLoopBetaSchedule G L β_cross δβ)
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀)) m R₃₅ 0
        F_s).2.2.2.2.2.2.2.symm
    · have hk2 : 2 ≤ k₂ + 2 := Nat.le_add_left 2 k₂
      obtain ⟨C₁, p₁, h₁⟩ := hsym_ge2 hk2 (offDiagO4N (k₂ + 2) R₃₅ F_s)
      obtain ⟨C₂, p₂, h₂⟩ := hsym_ge2 hk2 F_s
      set p_m := max p₁ p₂
      have hpow_mono : ∀ (p q : ℕ) (m : ℕ), p ≤ q →
          (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p ≤
            (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ q := fun p q m hpq ↦
        pow_le_pow_right₀ (by linarith [abs_nonneg (Real.log (twoLoopSpacing ℓ_conf M₀ m))]) hpq
      have h₁' : ∀ᶠ m : ℕ in atTop,
          let a_m := twoLoopSpacing ℓ_conf M₀ m
          let β_m := twoLoopBetaSchedule G L β_cross δβ m
          let φ_m := rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            β_m (cube4 (twoLoopTorusSide M₀ K m))
          ‖latticeSchwinger L.carrier.wilsonPlaq β_m (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m
              (k₂ + 2) (schwartzO4N (k₂ + 2) R₃₅ F_s.1) -
            o4HaarIsoSchwinger L.carrier.wilsonPlaq β_m (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m
              (k₂ + 2) (schwartzO4N (k₂ + 2) R₃₅ F_s.1)‖ ≤
            max C₁ 0 * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_m := by
        filter_upwards [h₁] with m hm
        have hstep : C₁ * (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
            (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p₁ ≤
            max C₁ 0 * (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
              (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p_m := by
          have hc : C₁ ≤ max C₁ 0 := le_max_left C₁ 0
          have hp := hpow_mono p₁ p_m m (le_max_left p₁ p₂)
          have hnn1 : 0 ≤ (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
              (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p₁ := by positivity
          calc C₁ * (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
                (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p₁
              ≤ max C₁ 0 * ((twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
                  (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p₁) := by
                simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hc hnn1
            _ ≤ max C₁ 0 * ((twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
                  (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p_m) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hp (sq_nonneg _)) (le_max_right C₁ 0)
            _ = max C₁ 0 * (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
                  (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p_m := by ring
        exact hm.trans hstep
      have h₂' : ∀ᶠ m : ℕ in atTop,
          let a_m := twoLoopSpacing ℓ_conf M₀ m
          let β_m := twoLoopBetaSchedule G L β_cross δβ m
          let φ_m := rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            β_m (cube4 (twoLoopTorusSide M₀ K m))
          ‖latticeSchwinger L.carrier.wilsonPlaq β_m (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m
              (k₂ + 2) F_s.1 -
            o4HaarIsoSchwinger L.carrier.wilsonPlaq β_m (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m
              (k₂ + 2) F_s.1‖ ≤
            max C₂ 0 * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_m := by
        filter_upwards [h₂] with m hm
        have hstep : C₂ * (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
            (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p₂ ≤
            max C₂ 0 * (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
              (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p_m := by
          have hc : C₂ ≤ max C₂ 0 := le_max_left C₂ 0
          have hp := hpow_mono p₂ p_m m (le_max_right p₁ p₂)
          have hnn2 : 0 ≤ (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
              (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p₂ := by positivity
          calc C₂ * (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
                (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p₂
              ≤ max C₂ 0 * ((twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
                  (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p₂) := by
                simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hc hnn2
            _ ≤ max C₂ 0 * ((twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
                  (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p_m) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hp (sq_nonneg _)) (le_max_right C₂ 0)
            _ = max C₂ 0 * (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
                  (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p_m := by ring
        exact hm.trans hstep
      exact (symanzik_dim6_rotational_defect_bound L.carrier hℓ K
        (twoLoopBetaSchedule G L β_cross δβ) (killingRatio L) R₃₅ F_s h₁' h₂').2.1

/-- **UPAS2e (`rescaled_hrot_of_simplyConnected`):**
    Simply-connected `pi1Order = 1` wrapper for `rescaled_hrot_of_simple` (`Forged4` refuses when
    `hsc` is omitted). -/
theorem rescaled_hrot_of_simplyConnected
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hsc : L.quotientDatum.pi1Order = 1)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (hsym_ge2 : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      ∃ (C_F : ℝ) (p_k : ℕ), ∀ᶠ m : ℕ in atTop,
        let a_m := twoLoopSpacing ℓ_conf M₀ m
        let β_m := twoLoopBetaSchedule G L β_cross δβ m
        let φ_m := rescaledCubeField L.carrier
          (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
          β_m (cube4 (twoLoopTorusSide M₀ K m))
        ‖latticeSchwinger L.carrier.wilsonPlaq β_m (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
            F_s.1 -
          o4HaarIsoSchwinger L.carrier.wilsonPlaq β_m (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
            F_s.1‖ ≤
          C_F * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k) :
    L.quotientDatum.pi1Order = 1 ∧
    ∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
              (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
              (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
        atTop (𝓝 0) :=
  ⟨hsc, rescaled_hrot_of_simple L hℓ β_cross δβ K hsym_ge2⟩

/-- **UPAS2f (`faithful_rescaled_hrot_of_simple`):**
    Faithful-carrier companion (`F_sc : FaithfulGaugeCarrier G_sc d_sc`, including reducible
    `Spin(4k)` Dirac carriers) at `killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ`
    and `canonicalCubeScale F_sc.c_R`. -/
theorem faithful_rescaled_hrot_of_simple
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (hsym_ge2 : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      ∃ (C_F : ℝ) (p_k : ℕ), ∀ᶠ m : ℕ in atTop,
        let a_m := twoLoopSpacing ℓ_conf M₀ m
        let β_m := killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m
        let φ_m := faithfulRescaledCubeField F_sc
          (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
          β_m (cube4 (twoLoopTorusSide M₀ K m))
        ‖latticeSchwinger F_sc.wilsonPlaq β_m (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1 -
          o4HaarIsoSchwinger F_sc.wilsonPlaq β_m (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
            F_s.1‖ ≤
          C_F * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k) :
    ∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F_sc.wilsonPlaq
            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
              (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F_sc.wilsonPlaq
            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
              (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
        atTop (𝓝 0) := by
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  set R₃₅ := rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)
  set β_sc := fun m : ℕ ↦ killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m
  intro k F_s
  rcases k with _ | k₁
  · refine tendsto_const_nhds.congr fun m ↦ ?_
    exact (faithfulRescaledCubeField_zero_and_one_pythagorean_rot_eq_zero F_sc
      (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀) β_sc
      (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀)) m R₃₅ F_s 0).2.2.2.1.symm
  · rcases k₁ with _ | k₂
    · refine tendsto_const_nhds.congr fun m ↦ ?_
      exact (faithfulRescaledCubeField_zero_and_one_pythagorean_rot_eq_zero F_sc
        (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀) β_sc
        (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀)) m R₃₅ 0 F_s).2.2.2.2.2.2.2.symm
    · have hk2 : 2 ≤ k₂ + 2 := Nat.le_add_left 2 k₂
      obtain ⟨C₁, p₁, h₁⟩ := hsym_ge2 hk2 (offDiagO4N (k₂ + 2) R₃₅ F_s)
      obtain ⟨C₂, p₂, h₂⟩ := hsym_ge2 hk2 F_s
      set C_m := max C₁ 0 + max C₂ 0
      set p_m := max p₁ p₂
      have ha_props := twoLoopSpacing_properties hℓ hM₀
      have hbnd : ∀ᶠ m : ℕ in atTop,
          let a_m := twoLoopSpacing ℓ_conf M₀ m
          let φ_m := faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
            (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))
          ‖latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m
              (k₂ + 2) (schwartzO4N (k₂ + 2) R₃₅ F_s.1) -
            latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m
              (k₂ + 2) F_s.1‖ ≤
            C_m * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_m := by
        filter_upwards [h₁, h₂] with m hm₁ hm₂
        have htri := (o4HaarIsoSchwinger_invariant_and_defect_le F_sc.wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
            (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))) (k₂ + 2) R₃₅ F_s.1).2
        have hbase_ge1 : (1 : ℝ) ≤ 1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)| := by
          linarith [abs_nonneg (Real.log (twoLoopSpacing ℓ_conf M₀ m))]
        have hp₁ : (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p₁ ≤
            (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p_m :=
          pow_le_pow_right₀ hbase_ge1 (le_max_left p₁ p₂)
        have hp₂ : (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p₂ ≤
            (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p_m :=
          pow_le_pow_right₀ hbase_ge1 (le_max_right p₁ p₂)
        have hu₁ : C₁ * (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
              (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p₁ ≤
            max C₁ 0 * (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
              (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p_m := by
          have hnn : 0 ≤ (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
              (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p₁ := by positivity
          calc C₁ * (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
                (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p₁
              ≤ max C₁ 0 * ((twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
                  (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p₁) := by
                simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (le_max_left C₁ 0) hnn
            _ ≤ max C₁ 0 * ((twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
                  (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p_m) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hp₁ (sq_nonneg _)) (le_max_right C₁ 0)
            _ = max C₁ 0 * (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
                  (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p_m := by ring
        have hu₂ : C₂ * (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
              (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p₂ ≤
            max C₂ 0 * (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
              (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p_m := by
          have hnn : 0 ≤ (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
              (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p₂ := by positivity
          calc C₂ * (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
                (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p₂
              ≤ max C₂ 0 * ((twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
                  (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p₂) := by
                simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (le_max_left C₂ 0) hnn
            _ ≤ max C₂ 0 * ((twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
                  (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p_m) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hp₂ (sq_nonneg _)) (le_max_right C₂ 0)
            _ = max C₂ 0 * (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
                  (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p_m := by ring
        have h₁' : ‖latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))
              (twoLoopSpacing ℓ_conf M₀ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
                (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)))
              (k₂ + 2) (schwartzO4N (k₂ + 2) R₃₅ F_s.1) -
            o4HaarIsoSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))
              (twoLoopSpacing ℓ_conf M₀ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
                (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)))
              (k₂ + 2) (schwartzO4N (k₂ + 2) R₃₅ F_s.1)‖ ≤
            max C₁ 0 * (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
              (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p_m := hm₁.trans hu₁
        have h₂' : ‖latticeSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))
              (twoLoopSpacing ℓ_conf M₀ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
                (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)))
              (k₂ + 2) F_s.1 -
            o4HaarIsoSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))
              (twoLoopSpacing ℓ_conf M₀ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
                (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)))
              (k₂ + 2) F_s.1‖ ≤
            max C₂ 0 * (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
              (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p_m := hm₂.trans hu₂
        exact (htri.trans (add_le_add h₁' h₂')).trans_eq (by dsimp only [C_m]; ring)
      have hrate := (dim6_canonicalScale_and_log_suppression F_sc.c_R ha_props.1 ha_props.2.2.2
        C_m p_m).2
      exact tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbnd hrate)

/-- **UPAS2g (`faithful_rescaled_hrot_of_simplyConnected`):**
    Simply-connected `pi1Order = 1` wrapper for `faithful_rescaled_hrot_of_simple`. -/
theorem faithful_rescaled_hrot_of_simplyConnected
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (hsc : L.quotientDatum.pi1Order = 1)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (hsym_ge2 : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      ∃ (C_F : ℝ) (p_k : ℕ), ∀ᶠ m : ℕ in atTop,
        let a_m := twoLoopSpacing ℓ_conf M₀ m
        let β_m := killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m
        let φ_m := faithfulRescaledCubeField F_sc
          (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
          β_m (cube4 (twoLoopTorusSide M₀ K m))
        ‖latticeSchwinger F_sc.wilsonPlaq β_m (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1 -
          o4HaarIsoSchwinger F_sc.wilsonPlaq β_m (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
            F_s.1‖ ≤
          C_F * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k) :
    L.quotientDatum.pi1Order = 1 ∧
    ∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F_sc.wilsonPlaq
            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
              (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F_sc.wilsonPlaq
            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
              (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
        atTop (𝓝 0) :=
  ⟨hsc, faithful_rescaled_hrot_of_simple F_sc L hℓ β_cross δβ K hsym_ge2⟩

end HyperoctahedralCurvatureAndSymanzikRot

/-!
## Section 3 (`UPAS3`, Wall 3a): Deep-UV Octave `r_uv = 2^{-s₀} ℓ_conf`, `r = m - s₁`-Step
`iterStapledBoltzmann4D` Pushforward, Callan–Symanzik Jacobian Floor, and `JW-2` `SU(2)` Sharpness
-/

section DeepUVPropagatorAndVarianceFloor

private lemma uvOctaveScale_pos {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (s₀ : ℕ) :
    0 < uvOctaveScale ℓ_conf s₀ :=
  mul_pos (pow_pos (by norm_num) s₀) hℓ

/-- Deep-UV positive-time Schwartz test packet localized at `t₀ = (2^{-s₀} * ℓ_conf) / 20` and
    radius `R = (2^{-s₀} * ℓ_conf) / 8` (Desk Catch #2). -/
def deepUVRefBump4D (ℓ_conf : ℝ) (hℓ : 0 < ℓ_conf) (s₀ : ℕ) : TimePositiveSchwartz4D :=
  shortDistanceRefBump4D (uvOctaveScale ℓ_conf s₀) (uvOctaveScale_pos hℓ s₀)

/-- Exact `r = m - s₁` dyadic `scaleBox4D` alignment and `canonicalCubeScale` operator
    transmission identity between fine rung `m` and coarse-UV octave `s₁`. -/
theorem twoLoop_scaleBox4D_and_canonicalCubeScale_transmission
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (K : ℕ → ℕ) {s₁ m : ℕ} (hsm : s₁ ≤ m) :
    scaleBox4D (m - s₁) (cube4 (uvCoarseSide M₀ K s₁ m)) =
      cube4 (twoLoopTorusSide M₀ K m) ∧
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
      ((2 : ℝ) ^ (8 * (m - s₁)))⁻¹ =
      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) s₁) ^ 2 := by
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have hbox : scaleBox4D (m - s₁) (cube4 (uvCoarseSide M₀ K s₁ m)) =
      cube4 (twoLoopTorusSide M₀ K m) := by
    funext μ
    rw [scaleBox4D_apply]
    change 2 ^ (m - s₁) * (2 * (2 ^ K m * (2 ^ s₁ * M₀))) = 2 * (2 ^ K m * (2 ^ m * M₀))
    have hexp : 2 ^ (m - s₁) * 2 ^ s₁ = 2 ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hsm]
    calc 2 ^ (m - s₁) * (2 * (2 ^ K m * (2 ^ s₁ * M₀)))
        = 2 * (2 ^ K m * ((2 ^ (m - s₁) * 2 ^ s₁) * M₀)) := by ring
      _ = 2 * (2 ^ K m * (2 ^ m * M₀)) := by rw [hexp]
  refine ⟨hbox, ?_⟩
  have hℓ_ne : ℓ_conf ≠ 0 := hℓ.ne'
  have hM_ne : (M₀ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM₀).ne'
  have h2m_ne : (2 : ℝ) ^ m ≠ 0 := (pow_pos zero_lt_two m).ne'
  have h2s_ne : (2 : ℝ) ^ s₁ ≠ 0 := (pow_pos zero_lt_two s₁).ne'
  have h2d_ne : (2 : ℝ) ^ (8 * (m - s₁)) ≠ 0 := (pow_pos zero_lt_two _).ne'
  have hpow8 : ((2 : ℝ) ^ m) ^ 8 = ((2 : ℝ) ^ s₁) ^ 8 * (2 : ℝ) ^ (8 * (m - s₁)) := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    omega
  unfold canonicalCubeScale twoLoopSpacing dyadicConfBase
  push_cast
  field_simp [hℓ_ne, hM_ne, h2m_ne, h2s_ne, h2d_ne]
  rw [hpow8]
  ring

private lemma exp_neg_two_le_one_sub_half {x : ℝ} (_hx0 : 0 ≤ x) (hxh : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1x_pos : 0 < 1 - x := by linarith
  have hinv_le : (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
    have hfrac : (1 - x)⁻¹ ≤ 1 + 2 * x := by
      rw [inv_le_iff_one_le_mul₀ h1x_pos]
      nlinarith
    exact hfrac.trans (by linarith [Real.add_one_le_exp (2 * x)])
  have hneg : -2 * x = -(2 * x) := by ring
  rw [hneg, Real.exp_neg, ← inv_inv (1 - x)]
  exact (inv_le_inv₀ (Real.exp_pos _) (inv_pos.mpr h1x_pos)).mpr hinv_le

private lemma inv_sq_step_le_sub {B s : ℝ} (hB : 0 < B) (hs : 0 < s) (i : ℕ) :
    1 / (B + ((i + 1 : ℕ) : ℝ) * s) ^ 2 ≤
      (1 / s) * (1 / (B + (i : ℝ) * s) - 1 / (B + ((i + 1 : ℕ) : ℝ) * s)) := by
  have hi0 : 0 < B + (i : ℝ) * s := by positivity
  have hi1 : 0 < B + ((i + 1 : ℕ) : ℝ) * s := by positivity
  have hden : 0 < s * (B + (i : ℝ) * s) * (B + ((i + 1 : ℕ) : ℝ) * s) ^ 2 := by positivity
  rw [← mul_le_mul_iff_right₀ hden]
  have hlhs : s * (B + (i : ℝ) * s) * (B + ((i + 1 : ℕ) : ℝ) * s) ^ 2 *
      (1 / (B + ((i + 1 : ℕ) : ℝ) * s) ^ 2) = s * (B + (i : ℝ) * s) := by
    field_simp [hi1.ne']
  have hrhs : s * (B + (i : ℝ) * s) * (B + ((i + 1 : ℕ) : ℝ) * s) ^ 2 *
      ((1 / s) * (1 / (B + (i : ℝ) * s) - 1 / (B + ((i + 1 : ℕ) : ℝ) * s))) =
      s * (B + ((i + 1 : ℕ) : ℝ) * s) := by
    field_simp [hs.ne', hi0.ne', hi1.ne']
    push_cast
    ring
  rw [hlhs, hrhs]
  push_cast
  nlinarith

private lemma sum_inv_sq_affine_le {B s : ℝ} (hB : 0 < B) (hs : 0 < s) (r : ℕ) :
    (∑ j ∈ Finset.range r, 1 / (B + (j : ℝ) * s) ^ 2) ≤ 1 / B ^ 2 + 1 / (s * B) := by
  cases r with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    positivity
  | succ m =>
    rw [Finset.sum_range_succ' (fun k ↦ 1 / (B + (k : ℝ) * s) ^ 2)]
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.range m) ↦ inv_sq_step_le_sub hB hs i
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ 1 / (B + (k : ℝ) * s))] at hsum_le
    simp only [Nat.cast_zero, zero_mul, add_zero] at hsum_le ⊢
    have htail : 0 ≤ (1 / s) * (1 / (B + (m : ℝ) * s)) := by positivity
    have hrew : (1 / s) * (1 / B) = 1 / (s * B) := by ring
    linarith

/-- **UPAS3a (`deepUV_iterStapled_cov_and_jacobian_floor`):**
    For **every** `0 ≤ C_jac` (with no smallness cap!), there exists a deep-UV octave `s₁ : ℕ` and
    `0 < J_min` such that across all `r : ℕ` steps starting at `s₁`, the Callan–Symanzik anomalous
    dimension Jacobian product `∏_{j < r} (1 - C_jac / (β_lat (s₁ + j))²)` stays bounded below by
    `J_min`, while on `scaleBox4D r Nc` every bare connected 2-point covariance under `ymExpect4D`
    equals the `r`-step `iterStapledBoltzmann4D` total covariance. -/
theorem deepUV_iterStapled_cov_and_jacobian_floor
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    {C_jac : ℝ} (hC : 0 ≤ C_jac)
    (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r₀ : ℕ)
    {F₁ F₂ : (Link4D (scaleBox4D r₀ Nc) → G) → ℝ} (hF₁ : Continuous F₁) (hF₂ : Continuous F₂) :
    (ymExpect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ r₀)
        (scaleBox4D r₀ Nc) (fun U ↦ F₁ U * F₂ U) -
      ymExpect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ r₀)
        (scaleBox4D r₀ Nc) F₁ *
        ymExpect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ r₀)
          (scaleBox4D r₀ Nc) F₂ =
      iterCoarseExpect G L.carrier.wilsonPlaq aSeq
        (twoLoopBetaSchedule G L β_cross δβ r₀) Nc r₀
        (fun V ↦ iterCondExpect G L.carrier.wilsonPlaq aSeq
          (twoLoopBetaSchedule G L β_cross δβ r₀) Nc r₀ (fun U ↦ F₁ U * F₂ U) V -
          iterCondExpect G L.carrier.wilsonPlaq aSeq
            (twoLoopBetaSchedule G L β_cross δβ r₀) Nc r₀ F₁ V *
            iterCondExpect G L.carrier.wilsonPlaq aSeq
              (twoLoopBetaSchedule G L β_cross δβ r₀) Nc r₀ F₂ V) +
      (iterCoarseExpect G L.carrier.wilsonPlaq aSeq
          (twoLoopBetaSchedule G L β_cross δβ r₀) Nc r₀
          (fun V ↦ iterCondExpect G L.carrier.wilsonPlaq aSeq
            (twoLoopBetaSchedule G L β_cross δβ r₀) Nc r₀ F₁ V *
            iterCondExpect G L.carrier.wilsonPlaq aSeq
              (twoLoopBetaSchedule G L β_cross δβ r₀) Nc r₀ F₂ V) -
        iterCoarseExpect G L.carrier.wilsonPlaq aSeq
          (twoLoopBetaSchedule G L β_cross δβ r₀) Nc r₀
          (iterCondExpect G L.carrier.wilsonPlaq aSeq
            (twoLoopBetaSchedule G L β_cross δβ r₀) Nc r₀ F₁) *
          iterCoarseExpect G L.carrier.wilsonPlaq aSeq
            (twoLoopBetaSchedule G L β_cross δβ r₀) Nc r₀
            (iterCondExpect G L.carrier.wilsonPlaq aSeq
              (twoLoopBetaSchedule G L β_cross δβ r₀) Nc r₀ F₂))) ∧
    ∃ (s₁ : ℕ) (J_min : ℝ), 0 < J_min ∧ ∀ r : ℕ,
      J_min ≤ ∏ j ∈ Finset.range r,
        (1 - C_jac / (twoLoopBetaSchedule G L β_cross δβ (s₁ + j)) ^ 2) := by
  refine ⟨ymExpect4D_conn2_eq_iterStapled_total_cov G L.carrier.continuous_wilsonPlaq aSeq
    (twoLoopBetaSchedule G L β_cross δβ r₀) Nc r₀ hF₁ hF₂, ?_⟩
  set c₁ := oneLoopBetaSlope4D G L
  set Δβ := c₁ * Real.log 2
  have hc₁ : 0 < c₁ := (oneLoopSlope_and_dyadicStep_pos G L).1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hΔ : 0 < Δβ := mul_pos hc₁ hlog2
  obtain ⟨s₁, hs₁⟩ := exists_nat_gt ((Real.sqrt (2 * C_jac) + 1) / Δβ)
  set B := c₁ + (s₁ : ℝ) * Δβ
  have hB_gt : Real.sqrt (2 * C_jac) + 1 < B := by
    have hm : Real.sqrt (2 * C_jac) + 1 < (s₁ : ℝ) * Δβ := (div_lt_iff₀ hΔ).mp hs₁
    dsimp only [B]; linarith
  have hB_pos : 0 < B := lt_trans (by positivity) hB_gt
  have hB2_ge : 2 * C_jac ≤ B ^ 2 := by
    have h1 : Real.sqrt (2 * C_jac) ≤ B := by linarith
    calc 2 * C_jac = (Real.sqrt (2 * C_jac)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ B ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have harg := (twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo).1
  have hβ_ge : ∀ j : ℕ, B + (j : ℝ) * Δβ ≤ twoLoopBetaSchedule G L β_cross δβ (s₁ + j) := by
    intro j
    unfold twoLoopBetaSchedule
    have hlog_nn : 0 ≤ c₁ * (51 / 121 : ℝ) *
        Real.log (β_cross / c₁ + ((s₁ + j : ℕ) : ℝ) * Real.log 2) :=
      mul_nonneg (mul_nonneg hc₁.le (by norm_num))
        (Real.log_nonneg (le_trans one_lt_two.le (harg (s₁ + j))))
    have hlo := hδ_lo (s₁ + j)
    dsimp only [B, Δβ, c₁] at hlog_nn hlo hβc ⊢
    push_cast at hlog_nn ⊢
    linarith
  set J_min := Real.exp (-2 * C_jac * (1 / B ^ 2 + 1 / (Δβ * B)))
  refine ⟨s₁, J_min, Real.exp_pos _, fun r ↦ ?_⟩
  have hterm : ∀ j ∈ Finset.range r,
      Real.exp (-2 * (C_jac / (B + (j : ℝ) * Δβ) ^ 2)) ≤
        1 - C_jac / (twoLoopBetaSchedule G L β_cross δβ (s₁ + j)) ^ 2 := by
    intro j _
    have hden_pos : 0 < B + (j : ℝ) * Δβ := by positivity
    have hden_sq_le : (B + (j : ℝ) * Δβ) ^ 2 ≤
        (twoLoopBetaSchedule G L β_cross δβ (s₁ + j)) ^ 2 :=
      pow_le_pow_left₀ hden_pos.le (hβ_ge j) 2
    have hquot_le : C_jac / (twoLoopBetaSchedule G L β_cross δβ (s₁ + j)) ^ 2 ≤
        C_jac / (B + (j : ℝ) * Δβ) ^ 2 :=
      div_le_div_of_nonneg_left hC (sq_pos_of_pos hden_pos) hden_sq_le
    have hB_le_den : B ^ 2 ≤ (B + (j : ℝ) * Δβ) ^ 2 :=
      pow_le_pow_left₀ hB_pos.le
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hΔ.le)) 2
    have hhalf : C_jac / (B + (j : ℝ) * Δβ) ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hden_pos)]
      linarith
    exact (exp_neg_two_le_one_sub_half (by positivity) hhalf).trans (by linarith)
  have hprod : (∏ j ∈ Finset.range r, Real.exp (-2 * (C_jac / (B + (j : ℝ) * Δβ) ^ 2))) ≤
      ∏ j ∈ Finset.range r, (1 - C_jac / (twoLoopBetaSchedule G L β_cross δβ (s₁ + j)) ^ 2) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) hterm
  rw [← Real.exp_sum] at hprod
  refine (Real.exp_le_exp.mpr ?_).trans hprod
  have hsum_eq : (∑ j ∈ Finset.range r, -2 * (C_jac / (B + (j : ℝ) * Δβ) ^ 2)) =
      -2 * C_jac * ∑ j ∈ Finset.range r, 1 / (B + (j : ℝ) * Δβ) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_eq]
  have htele := sum_inv_sq_affine_le hB_pos hΔ r
  nlinarith

/-- The Lie dimension of `SU(2)` is three. This is the library's `su2_lieDim`
(`Aperanton.Su2SharpEquipartition4D`), whose `lieDim` unfolds to the rank written here; the proof
that stood in this place was a second derivation of the same fact. -/
private lemma su2_lieTangent_finrank_eq_three :
    Module.finrank ℝ (lieTangent (carrierRange su2IsCompactConnectedSimpleLieGroup)
      (isClosed_carrierRange su2IsCompactConnectedSimpleLieGroup)) = 3 :=
  Aperanton.Su2SharpEquipartition4D.su2_lieDim

/-- **UPAS3b (`jw2_c_AF_ym_floor_and_su2_sharpness` — zero `Prop` binders):**
    Proves `9 / π⁴ ≤ c_AF_ym G L`, `0 < c_AF_ym G L`, the `r → 0⁺` `twoPointAFModel` short-distance
    asymptotic-freedom limit for every `(G, L)`, and exact sharpness on `SU(2)` where
    `c_AF_ym SU2Group su2IsCompactConnectedSimpleLieGroup = 9 / π⁴ < 10 / π⁴`. -/
theorem jw2_c_AF_ym_floor_and_su2_sharpness
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    9 / Real.pi ^ 4 ≤ c_AF_ym G L ∧
    0 < c_AF_ym G L ∧
    Tendsto (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * twoPointAFModel G L r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (c_AF_ym G L)) ∧
    c_AF_ym SU2Group su2IsCompactConnectedSimpleLieGroup = 9 / Real.pi ^ 4 ∧
    c_AF_ym SU2Group su2IsCompactConnectedSimpleLieGroup < 10 / Real.pi ^ 4 := by
  have hm := twoPointAFModel_cont_pos_and_af_limit G L
  have hsu2_eq : c_AF_ym SU2Group su2IsCompactConnectedSimpleLieGroup = 9 / Real.pi ^ 4 := by
    unfold c_AF_ym lieDimOf
    rw [su2_lieTangent_finrank_eq_three]
    norm_num
  have hsu2_lt : c_AF_ym SU2Group su2IsCompactConnectedSimpleLieGroup < 10 / Real.pi ^ 4 := by
    rw [hsu2_eq]
    exact div_lt_div_of_pos_right (by norm_num) (by positivity)
  exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2.2.2, hsu2_eq, hsu2_lt⟩

private lemma hv_floor_of_siteCorr_window_aux
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (N_seq : ℕ → ℕ) [∀ m : ℕ, NeZero (N_seq m)]
    (Z_seq a_seq β_seq : ℕ → ℝ)
    (B : TimePositiveSchwartz4D) {c_uv : ℝ} (hc_uv : 0 < c_uv)
    (hwin : ∀ᶠ m : ℕ in atTop,
      ∀ x : SpacetimeN 2,
        (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
        c_uv ≤ (Z_seq m) ^ 2 *
          siteCorr s (β_seq m) (cube4 (N_seq m)) (a_seq m)
            (centred s (β_seq m) (cube4 (N_seq m)) (plaqCubeCellField s)) 2 x) :
    ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ᶠ m : ℕ in atTop,
      v₀ ≤ (Z_seq m) ^ 2 *
        latVar s (β_seq m) (cube4 (N_seq m)) (a_seq m)
          (plaqCubeCellField s) B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos := by
  set v₀ := c_uv * ((∫ v : Spacetime4, B.f v).re) ^ 2
  have hv₀_pos : 0 < v₀ := mul_pos hc_uv (sq_pos_of_pos B.hf_int_pos)
  refine ⟨v₀, hv₀_pos, ?_⟩
  set P := (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1
  have hP_re : ∀ x : SpacetimeN 2, P x = ((P x).re : ℂ) := fun x ↦ by
    have him0 : (P x).im = 0 := by
      dsimp only [P]; rw [reflPair_apply]
      have h0 : (B.f (timeReflEquiv4 (x 0))).im = 0 := B.hf_im _
      have h1 : (B.f (x 1)).im = 0 := B.hf_im _
      rw [Complex.conj_eq_iff_im.mpr h0, Complex.mul_im, h0, h1, mul_zero, zero_mul, add_zero]
    exact Complex.ext rfl (by simp only [him0, Complex.ofReal_im])
  have hP_nn : ∀ x : SpacetimeN 2, 0 ≤ (P x).re := fun x ↦ by
    dsimp only [P]; rw [reflPair_apply]
    have h0 : (B.f (timeReflEquiv4 (x 0))).im = 0 := B.hf_im _
    have h1 : (B.f (x 1)).im = 0 := B.hf_im _
    rw [Complex.conj_eq_iff_im.mpr h0, Complex.mul_re, h0, h1, mul_zero, sub_zero]
    exact mul_nonneg (B.hf_re_nonneg _) (B.hf_re_nonneg _)
  have hP_int_eq : (∫ x : SpacetimeN 2, (P x).re) = ((∫ v : Spacetime4, B.f v).re) ^ 2 := by
    have h1 := integral_reflPair B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos
    have hf_im : (∫ v : Spacetime4, B.f v).im = 0 := by
      have hc := (Complex.imCLM.integral_comp_comm (B.f.integrable (μ := volume))).symm
      change (∫ v : Spacetime4, B.f v).im = ∫ v : Spacetime4, (B.f v).im at hc
      rw [hc]; simp only [B.hf_im, integral_zero]
    have hre_pull : (∫ x : SpacetimeN 2, P x).re = ∫ x : SpacetimeN 2, (P x).re :=
      (Complex.reCLM.integral_comp_comm (P.integrable (μ := volume))).symm
    rw [← hre_pull]
    dsimp only [P]
    rw [h1, Complex.conj_eq_iff_im.mpr hf_im, Complex.mul_re, hf_im, mul_zero, sub_zero, sq]
  have hP_re_int : Integrable (fun x : SpacetimeN 2 ↦ (P x).re) volume :=
    Complex.reCLM.integrable_comp (P.integrable (μ := volume))
  filter_upwards [hwin] with m hm
  set β_m := β_seq m
  set a_m := a_seq m
  set N_m := N_seq m
  set Z2 := (Z_seq m) ^ 2
  rw [latVar_eq_centred hs β_m a_m
    (fun z ↦ continuous_plaqCubeCellField hs z)
    (fun z v U ↦ plaqCubeCellField_shift s z v U),
    latticeSchwinger_apply_siteCorr]
  set corr := siteCorr s β_m (cube4 N_m) a_m
    (centred s β_m (cube4 N_m) (plaqCubeCellField s)) 2
  have hmem : MemLp (fun x : SpacetimeN 2 ↦ ((corr x : ℝ) : ℂ)) ⊤ volume :=
    memLp_siteCorr s β_m (cube4 N_m) a_m _ 2
  have hprod_c : Integrable (fun x : SpacetimeN 2 ↦ P x * ((corr x : ℝ) : ℂ)) volume :=
    ((P.integrable (μ := volume)).bdd_mul hmem.aestronglyMeasurable
      (c := siteCorrBound s β_m (cube4 N_m) _ 2)
      (Eventually.of_forall fun x ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact abs_siteCorr_le _ _ _ _ _ 2 x)).congr (Eventually.of_forall fun x ↦ mul_comm _ _)
  have hpt_re : ∀ x : SpacetimeN 2, (P x * ((corr x : ℝ) : ℂ)).re = (P x).re * corr x := fun x ↦ by
    conv_lhs => rw [hP_re x]
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have hreal_int : (∫ x : SpacetimeN 2, P x * ((corr x : ℝ) : ℂ)).re =
      ∫ x : SpacetimeN 2, (P x).re * corr x := by
    have hc := (Complex.reCLM.integral_comp_comm hprod_c).symm
    change (∫ x : SpacetimeN 2, P x * ((corr x : ℝ) : ℂ)).re =
      ∫ x : SpacetimeN 2, (P x * ((corr x : ℝ) : ℂ)).re at hc
    rw [hc]; exact integral_congr_ae (Eventually.of_forall hpt_re)
  change v₀ ≤ Z2 * (∫ x : SpacetimeN 2, P x * ((corr x : ℝ) : ℂ)).re
  rw [hreal_int, ← integral_const_mul]
  have hcorr_int : Integrable (fun x : SpacetimeN 2 ↦ Z2 * ((P x).re * corr x)) volume := by
    have hrew : (fun x : SpacetimeN 2 ↦ Z2 * ((P x).re * corr x)) =
        fun x ↦ Z2 * (P x * ((corr x : ℝ) : ℂ)).re := funext fun x ↦ by rw [hpt_re x]
    rw [hrew]; exact (Complex.reCLM.integrable_comp hprod_c).const_mul Z2
  calc v₀ = ∫ x : SpacetimeN 2, c_uv * (P x).re := by
          dsimp only [v₀]; rw [← hP_int_eq, integral_const_mul]
    _ ≤ ∫ x : SpacetimeN 2, Z2 * ((P x).re * corr x) := by
          refine integral_mono (hP_re_int.const_mul c_uv) hcorr_int fun x ↦ ?_
          by_cases hx0 : P x = 0
          · rw [hx0, Complex.zero_re, mul_zero, zero_mul, mul_zero]
          · calc c_uv * (P x).re ≤ (Z2 * corr x) * (P x).re :=
                  mul_le_mul_of_nonneg_right (hm x hx0) (hP_nn x)
              _ = Z2 * ((P x).re * corr x) := by ring

/-- **UPAS3c (`rescaled_hv_floor_of_simple`):**
    Establishes `hv_floor` (`∃ B v₀ > 0, ∀ᶠ m, v₀ ≤ Z_m² latVar_m`) at the deep-UV octave packet
    `B := deepUVRefBump4D ℓ_conf hℓ s₀` (`r_uv = 2^{-s₀} * ℓ_conf`) for any compact connected
    simple Lie group `(G, L)` from the `r = m - s₁` Callan–Symanzik coarse-UV propagator floor. -/
theorem rescaled_hv_floor_of_simple
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (s₀ : ℕ) {c_uv : ℝ} (hc_uv : 0 < c_uv)
    (huv_prop : ∀ᶠ m : ℕ in atTop,
      let B := deepUVRefBump4D ℓ_conf hℓ s₀
      ∀ x : SpacetimeN 2,
        (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
        c_uv ≤ (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
          siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (centred L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m))
              (plaqCubeCellField L.carrier.wilsonPlaq)) 2 x) :
    let B := deepUVRefBump4D ℓ_conf hℓ s₀
    ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ᶠ m : ℕ in atTop,
      v₀ ≤ (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
        latVar L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (plaqCubeCellField L.carrier.wilsonPlaq) B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos := by
  intro B
  exact hv_floor_of_siteCorr_window_aux L.carrier.continuous_wilsonPlaq
    (twoLoopTorusSide M₀ K) (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
    (twoLoopSpacing ℓ_conf M₀) (twoLoopBetaSchedule G L β_cross δβ) B hc_uv huv_prop

/-- **UPAS3d (`rescaled_hv_floor_of_simplyConnected`):**
    Simply-connected `pi1Order = 1` wrapper for `rescaled_hv_floor_of_simple`. -/
theorem rescaled_hv_floor_of_simplyConnected
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hsc : L.quotientDatum.pi1Order = 1)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (s₀ : ℕ) {c_uv : ℝ} (hc_uv : 0 < c_uv)
    (huv_prop : ∀ᶠ m : ℕ in atTop,
      let B := deepUVRefBump4D ℓ_conf hℓ s₀
      ∀ x : SpacetimeN 2,
        (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
        c_uv ≤ (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
          siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (centred L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m))
              (plaqCubeCellField L.carrier.wilsonPlaq)) 2 x) :
    let B := deepUVRefBump4D ℓ_conf hℓ s₀
    L.quotientDatum.pi1Order = 1 ∧
    ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ᶠ m : ℕ in atTop,
      v₀ ≤ (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
        latVar L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (plaqCubeCellField L.carrier.wilsonPlaq) B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos :=
  ⟨hsc, rescaled_hv_floor_of_simple L hℓ β_cross δβ K s₀ hc_uv huv_prop⟩

/-- **UPAS3e (`faithful_rescaled_hv_floor_of_simple`):**
    Faithful-carrier companion (`F_sc : FaithfulGaugeCarrier G_sc d_sc`, including reducible
    `Spin(4k)` Dirac carriers) at `killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ`
    and `canonicalCubeScale F_sc.c_R`. -/
theorem faithful_rescaled_hv_floor_of_simple
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (s₀ : ℕ) {c_uv : ℝ} (hc_uv : 0 < c_uv)
    (huv_prop_sc : ∀ᶠ m : ℕ in atTop,
      let B := deepUVRefBump4D ℓ_conf hℓ s₀
      let β_sc := killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m
      ∀ x : SpacetimeN 2,
        (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
        c_uv ≤ (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
          siteCorr F_sc.wilsonPlaq β_sc
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (centred F_sc.wilsonPlaq β_sc
              (cube4 (twoLoopTorusSide M₀ K m))
              (plaqCubeCellField F_sc.wilsonPlaq)) 2 x) :
    let B := deepUVRefBump4D ℓ_conf hℓ s₀
    ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ᶠ m : ℕ in atTop,
      v₀ ≤ (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
        latVar F_sc.wilsonPlaq
          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (plaqCubeCellField F_sc.wilsonPlaq) B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos := by
  intro B
  exact hv_floor_of_siteCorr_window_aux (continuous_charPlaq G_sc F_sc.rep)
    (twoLoopTorusSide M₀ K) (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀))
    (twoLoopSpacing ℓ_conf M₀)
    (fun m ↦ killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
    B hc_uv huv_prop_sc

/-- **UPAS3f (`faithful_rescaled_hv_floor_of_simplyConnected`):**
    Simply-connected `pi1Order = 1` wrapper for `faithful_rescaled_hv_floor_of_simple`. -/
theorem faithful_rescaled_hv_floor_of_simplyConnected
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (hsc : L.quotientDatum.pi1Order = 1)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (s₀ : ℕ) {c_uv : ℝ} (hc_uv : 0 < c_uv)
    (huv_prop_sc : ∀ᶠ m : ℕ in atTop,
      let B := deepUVRefBump4D ℓ_conf hℓ s₀
      let β_sc := killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m
      ∀ x : SpacetimeN 2,
        (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
        c_uv ≤ (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
          siteCorr F_sc.wilsonPlaq β_sc
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (centred F_sc.wilsonPlaq β_sc
              (cube4 (twoLoopTorusSide M₀ K m))
              (plaqCubeCellField F_sc.wilsonPlaq)) 2 x) :
    let B := deepUVRefBump4D ℓ_conf hℓ s₀
    L.quotientDatum.pi1Order = 1 ∧
    ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ᶠ m : ℕ in atTop,
      v₀ ≤ (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
        latVar F_sc.wilsonPlaq
          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (plaqCubeCellField F_sc.wilsonPlaq) B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos :=
  ⟨hsc, faithful_rescaled_hv_floor_of_simple F_sc L hℓ β_cross δβ K s₀ hc_uv huv_prop_sc⟩

end DeepUVPropagatorAndVarianceFloor

/-!
## Section 4 (`UPAS4`): Staked Foil Exclusions (Foil `F1` Abelian `b₀ = 0` Variance Collapse at
`β_m → ∞`, Zero-Packet `latVar = 0`, and Dimension-4 Anisotropic `O(1)` Rotation Defect)
-/

section StakedFoilExclusions

/-- **UPAS4a (`abelian_b0_zero_variance_collapse_at_weak_coupling` — Foil `F1`):**
    In an abelian gauge theory (`b₀ = 0`, such as `G = Circle`), bare coupling `β_lat m → +∞` has
    zero Callan–Symanzik anomalous-dimension log cancellation (`(a_m)⁸ / (β_m)²`), forcing
    `(canonicalCubeScale c_R a_lat m)² * latVar_m → 0` and refuting `hv_floor`! -/
theorem abelian_b0_zero_variance_collapse_at_weak_coupling
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (c_R C_ab : ℝ) (a_lat β_lat : ℕ → ℝ)
    (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (hβ_top : Tendsto β_lat atTop atTop)
    (B : TimePositiveSchwartz4D)
    (hvar_nn : ∀ᶠ m : ℕ in atTop,
      0 ≤ latVar s (β_lat m) (cube4 (N_lat m)) (a_lat m) (plaqCubeCellField s)
        B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos)
    (hvar_ab : ∀ᶠ m : ℕ in atTop,
      latVar s (β_lat m) (cube4 (N_lat m)) (a_lat m) (plaqCubeCellField s)
        B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos ≤
        C_ab * (a_lat m) ^ 8 / (β_lat m) ^ 2) :
    Tendsto
      (fun m : ℕ ↦
        (canonicalCubeScale c_R a_lat m) ^ 2 *
          latVar s (β_lat m) (cube4 (N_lat m)) (a_lat m) (plaqCubeCellField s)
            B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos)
      atTop (𝓝 0) ∧
    ¬ ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ᶠ m : ℕ in atTop,
      v₀ ≤ (canonicalCubeScale c_R a_lat m) ^ 2 *
        latVar s (β_lat m) (cube4 (N_lat m)) (a_lat m) (plaqCubeCellField s)
          B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos := by
  have hm_zero : Tendsto (fun m : ℕ ↦ (c_R⁻¹ ^ 2 * C_ab) * ((β_lat m) ^ 2)⁻¹) atTop (𝓝 0) := by
    have h1 := ((tendsto_inv_atTop_zero.comp hβ_top).pow 2).const_mul (c_R⁻¹ ^ 2 * C_ab)
    rw [zero_pow two_ne_zero, mul_zero] at h1
    refine h1.congr fun m ↦ ?_
    dsimp only [Function.comp_def]
    rw [inv_pow (β_lat m) 2]
  have htend : Tendsto
      (fun m : ℕ ↦
        (canonicalCubeScale c_R a_lat m) ^ 2 *
          latVar s (β_lat m) (cube4 (N_lat m)) (a_lat m) (plaqCubeCellField s)
            B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos)
      atTop (𝓝 0) := by
    refine squeeze_zero' (hvar_nn.mono fun m hm ↦ mul_nonneg (sq_nonneg _) hm) ?_ hm_zero
    filter_upwards [hvar_ab, hβ_top.eventually_gt_atTop 0] with m hub hβ_pos
    have ha_ne : a_lat m ≠ 0 := (ha_pos m).ne'
    have hβ_ne : β_lat m ≠ 0 := hβ_pos.ne'
    calc (canonicalCubeScale c_R a_lat m) ^ 2 *
            latVar s (β_lat m) (cube4 (N_lat m)) (a_lat m) (plaqCubeCellField s)
              B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos
        ≤ (canonicalCubeScale c_R a_lat m) ^ 2 * (C_ab * (a_lat m) ^ 8 / (β_lat m) ^ 2) :=
          mul_le_mul_of_nonneg_left hub (sq_nonneg _)
      _ = (c_R⁻¹ ^ 2 * C_ab) * ((β_lat m) ^ 2)⁻¹ := by
          unfold canonicalCubeScale
          field_simp [ha_ne, hβ_ne]
  refine ⟨htend, ?_⟩
  rintro ⟨v₀, hv₀, hev⟩
  obtain ⟨m₀, hm₁, hm₂⟩ := (hev.and (htend.eventually (Iio_mem_nhds hv₀))).exists
  change _ < v₀ at hm₂
  linarith

/-- **UPAS4b (`zero_packet_rescaled_latVar_eq_zero_refutes_floor`):**
    Evaluating `latVar` at the zero Schwartz packet `0` (omitting positive integral mass, `Forged1`)
    yields `0` at every rung `m` and refutes `hv_floor` (zero `Prop` binders). -/
theorem zero_packet_rescaled_latVar_eq_zero_refutes_floor
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (c_R : ℝ) (a_lat β_lat : ℕ → ℝ) :
    let hf_bdd : ∀ v : Spacetime4, (0 : SchwartzMap Spacetime4 ℂ) v ≠ 0 →
      euclidNormSq4 v ≤ 1 ^ 2 := fun _ h ↦ (h rfl).elim
    let hf_pos : ∀ v : Spacetime4, (0 : SchwartzMap Spacetime4 ℂ) v ≠ 0 → 1 ≤ v 0 :=
      fun _ h ↦ (h rfl).elim
    (∀ m : ℕ,
      (canonicalCubeScale c_R a_lat m) ^ 2 *
        latVar s (β_lat m) (cube4 (N_lat m)) (a_lat m) (plaqCubeCellField s)
          1 one_pos 1 one_pos 0 hf_bdd hf_pos = 0) ∧
    ¬ ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ᶠ m : ℕ in atTop,
      v₀ ≤ (canonicalCubeScale c_R a_lat m) ^ 2 *
        latVar s (β_lat m) (cube4 (N_lat m)) (a_lat m) (plaqCubeCellField s)
          1 one_pos 1 one_pos 0 hf_bdd hf_pos := by
  intro hf_bdd hf_pos
  have hz : ∀ m : ℕ,
      (canonicalCubeScale c_R a_lat m) ^ 2 *
        latVar s (β_lat m) (cube4 (N_lat m)) (a_lat m) (plaqCubeCellField s)
          1 one_pos 1 one_pos 0 hf_bdd hf_pos = 0 := fun m ↦
    (latVar_zero_schwartz_eq_zero G s (canonicalCubeScale c_R a_lat m) (β_lat m) (a_lat m)
      (cube4 (N_lat m)) (plaqCubeCellField s)).2
  refine ⟨hz, ?_⟩
  rintro ⟨v₀, hv₀, hev⟩
  obtain ⟨m, hm⟩ := hev.exists
  rw [hz m] at hm
  linarith

/-- Anisotropic dimension-4 single-plane curvature density `(F 0 1)²` breaking `SignedPerm4` and
    `SO(4)` rotational symmetry at `O(1)`. -/
def singlePlaneCurvSq01 (F : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (F 0 1) ^ 2

/-- Continuous `SO(4)` Pythagorean `(3 / 5, 4 / 5)` rotation in the `(0, 2)` plane. -/
def rot02Orthogonal35 : Matrix.orthogonalGroup (Fin 4) ℝ :=
  ⟨!![3 / 5, 0, -4 / 5, 0;
      0,     1,  0,     0;
      4 / 5, 0,  3 / 5, 0;
      0,     0,  0,     1], by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      · dsimp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
        rw [Fin.sum_univ_four]
        norm_num⟩

/-- **UPAS4c (`dim4_anisotropic_curvSq_and_taxicab_o1_defect_foil` — zero `Prop` binders):**
    If a lattice action omitted hyperoctahedral `SignedPerm4` plane averaging and kept a
    dimension-4 single-plane curvature term `singlePlaneCurvSq01` (`(F 0 1)²`), then:
    1. On `elemPlane2Form 0 1`, `(1 ↔ 2)` axis permutation in `SignedPerm4` drops `(F 0 1)²` from
       `1` to `0` (`O(1)` defect `1`);
    2. Continuous `(0, 2)` Pythagorean `(3 / 5, 4 / 5)` rotation drops `(F 0 1)²` from `1` to
       `9 / 25`, leaving an `a_m`-independent **`O(1)` rotational defect `16 / 25 ≠ 0`** alongside
       `taxicabOffDiagTwoPoint`'s failure of `(3 / 5, 4 / 5)` rotational invariance. -/
theorem dim4_anisotropic_curvSq_and_taxicab_o1_defect_foil :
    singlePlaneCurvSq01 (elemPlane2Form 0 1) = 1 ∧
    singlePlaneCurvSq01
      (actSignedPerm2Form (ofPerm (Equiv.swap 1 2)) (elemPlane2Form 0 1)) = 0 ∧
    singlePlaneCurvSq01 (elemPlane2Form 0 1) -
      singlePlaneCurvSq01 (actOrthog2Form rot02Orthogonal35 (elemPlane2Form 0 1)) = 16 / 25 ∧
    (∃ F : OffDiagSchwartzSubmodule 2,
      taxicabOffDiagTwoPoint (offDiagO4N 2 (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F) ≠
        taxicabOffDiagTwoPoint F) := by
  have h0 : singlePlaneCurvSq01 (elemPlane2Form 0 1) = 1 := by
    unfold singlePlaneCurvSq01 elemPlane2Form
    norm_num
  have h1 : singlePlaneCurvSq01
      (actSignedPerm2Form (ofPerm (Equiv.swap 1 2)) (elemPlane2Form 0 1)) = 0 := by
    have hswap : ofPerm (Equiv.swap (1 : Fin 4) 2) = ofPerm (Equiv.swap (1 : Fin 4) 2)⁻¹ := by
      rw [Equiv.swap_inv]
    rw [hswap, actSignedPerm2Form_ofPerm_elemPlane]
    unfold singlePlaneCurvSq01 elemPlane2Form
    rw [Matrix.of_apply, ite_false_of (by decide), ite_false_of (by decide), sub_self,
      zero_pow two_ne_zero]
  have h2 : singlePlaneCurvSq01
      (actOrthog2Form rot02Orthogonal35 (elemPlane2Form 0 1)) = 9 / 25 := by
    unfold singlePlaneCurvSq01 actOrthog2Form rot02Orthogonal35 elemPlane2Form
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_four,
      Fin.isValue]
    norm_num
  have htax := taxicab_signedPerm4_invariant_yet_fails_pythagorean_and_o4
  exact ⟨h0, h1, by linarith, htax.2.2.2.2.2.2.2.1⟩

end StakedFoilExclusions

end

end Aperanton.UVPropagatorAndAnisotropySymanzik4D
