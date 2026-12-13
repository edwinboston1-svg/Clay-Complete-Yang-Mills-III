/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D
import Aperanton.LipschitzSquareExponentialMomentUnderMidpointConvexDensity4D
import Aperanton.NestedShellGroupRoughContractionAndDyadicRungSum4D

/-!
# Outer-Shell-Conditioned Centre-Pickup Exponential Moments, Two-Coarse-Field Ball Mean Response,
# Exact Unitary Frobenius-Square Plaquette Deficit, and Stride-(n + 9) Disjoint Shell Groups

## What this file proves

* **Section 1 (OSCM1): Outer-Shell Coordinate Split, Marginal Convexity, Faded Slope, and
  Exponential Moments**
  (`flatSplitOutEquiv`, `flatSplitOutVec`, `flatSplitOutVec_head_and_layeredDensity`,
  `boxIterIntegral_flatSplitOut_eq`, `outerShellMarginalNegLog`, `outerShellCondMean`,
  `outerShellCondMean_midConvex_and_expect_eq`,
  `outerShellCondMean_lipschitz_and_subgaussian_sq_mgf`).
  Splits the flat layered coordinate space of layers 0 .. m + 1 orthogonally into inner layers
  1 .. m + 1 and outermost shell 0, proves Prekopa-Leindler strong midpoint convexity of the
  outermost-shell marginal negative log-density and the tower expectation identity, and at
  m = n + 1 bounds the Lipschitz slope of the outer-shell-conditioned centre pickup mean by
  L_G * ell * chainSlopeConst kappa ell 1 n / kappa (carrying zero sqrt(D 0) and zero box-radius
  factor), establishing Maurey sub-Gaussian and Root-889 centred-square exponential moments.
* **Section 2 (OSCM2): Single-Potential Outer Lipschitzness, Two-Coarse-Field Ball Mean Response,
  and Lattice Outer-Shell Exponential Moments**
  (`annulusOuterPot_single_lip_le`,
  `concentricBlockBall_twoCoarse_twoExteriors_lipschitzPickup_le`,
  `concentricBlockBall_outerShellCondMean_mgf_and_betaFree_slope`).
  Proves single-potential Lipschitzness of the outermost-shell straddle potential, extends Root
  909's additive ball response to two exteriors and two coarse fields agreeing near the centre
  (including exact agreement of the canonical coarse background), and instantiates OSCM1 on the
  concentric lattice ball of n + 3 shells with a beta-free, D_0-free, r_sf-free slope ceiling.
* **Section 3 (OSCM3): Exact Unitary Frobenius-Square Plaquette-Deficit Identity and Centre-Block
  Lipschitz / Square-MGF Bounds**
  (`unitary_plaqDeficit_eq_half_frobNorm_sub_one_sq`, `frobNorm_sub_frobNorm_le`,
  `centreBlock_plaquette_lipschitz_and_deficit_sq_mgf`).
  Proves (d : Real) - (Matrix.trace U.1).re = (1 / 2) * frobNorm (U.1 - 1) ^ 2 for every unitary
  matrix U and reverse triangle inequality for frobNorm, and proves on any chart region with
  sqrt(m) * r_sf <= 1 / 16 that every plaquette deficit is identically the square of a
  (3 * sqrt 2)-Lipschitz function (L ^ 2 = 18), yielding Root-889 square exponential moments with
  zero box-radius factor.
* **Section 4 (OSCM4): Stride-(n + 9) Pairwise-Disjoint 3-Collar Shell Groups and Joint
  Bad-Cell Product Weight**
  (`strideShellGroup4D`, `pairwiseDisjoint_regCollar3_strideShellGroup4D`,
  `strideShellGroup4D_collar3_lt_next_hole`,
  `strideShellGroups_iterTowerExpect4D_jointBad_pow_le`).
  Constructs concentric annular shell groups of thickness n + 2 at stride n + 9, proves
  pairwise disjointness of their 3-block collars and strict inner-hole nesting, and bounds their
  K-group joint bad-cell weight on the one-step tower expectation via Root 891.

## Domain of the theorems

Section 1 holds for all continuous layered densities on boxes [a, b]^D (a < b, kappa > 0).
Sections 2 and 4 hold for every compact connected simple Lie group (G, L) on doubled 4D tori
Nf = 2 * Nc. Section 3's matrix identities hold on d x d complex and unitary matrices for every
d : Nat, and its chart theorems hold for every (G, L) and region Lambda with
sqrt(m) * r_sf <= 1 / 16.
GRADE AT ENTRY (2026-12-08, the desk; root 916).

WHAT IT BINDS. Box densities of a chain of layers (boxProbExpect, flatLayeredDensity,
chainSlopeConst of roots 871, 880 to 882); on the lattice the chart density
regStapledChartNegLogDensity of a ball of blocks (root 852) with the annulus potentials
annulusInnerPot, annulusLayerCoupling, annulusOuterPot of root 886, the canonical coarse
background canonicalCoarseBg, root 897's collar conditions and constants; the one-step tower
expectation iterTowerExpect4D and root 852's bad cell event.

WHAT IT PROVES.
(1) OSCM1 (flatSplitOutEquiv, flatSplitOutVec, flatSplitOutVec_head_and_layeredDensity,
    boxIterIntegral_flatSplitOut_eq, outerShellMarginalNegLog, outerShellCondMean,
    outerShellCondMean_midConvex_and_expect_eq,
    outerShellCondMean_lipschitz_and_subgaussian_sq_mgf). On a chain of layers 0 .. m + 1:
    the flat coordinates split into the outermost layer 0 and the inner layers; the marginal
    negative log density of the outermost layer is midpoint convex with the modulus of the
    whole (Prekopa-Leindler), and the mean of a pickup of the innermost layer is the
    marginal's mean of its conditional mean GIVEN THE OUTERMOST LAYER; at m = n + 1 that
    conditional mean is Lipschitz in the outermost layer with the constant
    L_G l chainSlopeConst kappa l 1 n / kappa (no factor of the dimension of the layer 0 and
    none of the box radius), hence its centred exponential moment is at most
    exp(L_eff^2 s^2 / kappa) for every s, and the exponential moment of u times its centred
    square is at most exp(2 u L_eff^2 / kappa) for 8 L_eff^2 u <= kappa.
(2) OSCM2 (annulusOuterPot_single_lip_le,
    concentricBlockBall_twoCoarse_twoExteriors_lipschitzPickup_le,
    concentricBlockBall_outerShellCondMean_mgf_and_betaFree_slope). The outermost shell's
    potential at ONE exterior is Lipschitz. ROOT 909'S ADDITIVE RESPONSE AT TWO EXTERIORS AND
    TWO COARSE FIELDS: for coarse fields V1, V0 that agree on every coarse link within the
    ball (the canonical backgrounds then agree on the ball), each exterior with the collar
    conditions at its coarse field, and a continuous L_G-Lipschitz pickup of the centre
    block's chart coordinates, the two box means differ by at most
    L_G chainSlopeConst kappa l_c lam n / kappa. And (1) on the lattice ball of n + 3
    shells: the tower identity, L_eff <= L_G (C_l / C_kappa)^2 sqrt(q_clean^n) for beta > 0
    (free of beta, of the dimension of the outermost shell and of r_sf), and the two
    exponential moments of the outer-shell-conditioned centre mean under the outermost
    shell's marginal.
(3) OSCM3 (unitary_plaqDeficit_eq_half_frobNorm_sub_one_sq, frobNorm_sub_frobNorm_le,
    centreBlock_plaquette_lipschitz_and_deficit_sq_mgf). For every unitary matrix U of size
    d: d - Re tr U = (1/2) |U - 1|_F^2; the reverse triangle inequality of the Frobenius
    norm; on a chart region with sqrt(m) r_sf <= 1/16 every plaquette deficit is the square
    of a function with the Lipschitz constant 3 sqrt 2 in the chart coordinates, and root
    889's exponential moment of its centred value holds with the constants 54 and 144 over
    kappa and no factor of the box radius.
(4) OSCM4 (strideShellGroup4D, strideShellGroup4D_collar3_lt_next_hole,
    pairwiseDisjoint_regCollar3_strideShellGroup4D,
    strideShellGroups_iterTowerExpect4D_jointBad_pow_le). The annular groups of n + 2 shells
    at the stride n + 9 around a centre block: the 3-collar of the group k lies more than
    two blocks inside the inner radius of the group k + 1, the 3-collars are pairwise
    disjoint, and on the one-step tower expectation the weight that EVERY one of K groups
    holds a bad cell in its 3-collar is at most (V_grp C_bad exp(-c_bad beta0))^K, V_grp a
    bound of the number of blocks of a 3-collar, with no factor of the volume of the box.

HOW IT MEETS THE OTHER ROOTS. (2)'s two-coarse-field statement is 16.27 (a) of the proof
line: the number mu of root 910 moves by at most the additive constant when the coarse
field changes outside the ball. (1) and (2)'s moments are 16.27 (b), root 880's LCS2 with
the conditioning on the OUTER shell. (3) is 16.27 (c): the Lipschitz constant of the
pickups that occur. (4) gives the groups of roots 913 and 915 (LRS2) their places and the
joint weight of their rough events on the tower (root 891's bound on these groups).

ITS STRENGTH. In (2) the two coarse fields agree on the whole ball of the group; the
response to a change of the coarse field INSIDE the ball (the share that the level below
reads) is not in it. The moments of (1) and (2) are under the chart box's own marginal of
the outermost shell at one exterior and one coarse field. (4) is a bound of the mean over
the one-step tower, for an even base box.

THE DOMAIN OF ITS THEOREMS. (1): continuous layered densities on boxes [a, b]^D, a < b,
kappa > 0. (2) and (4): every compact connected simple Lie group on its matrix carrier,
every doubled 4D torus Nf = 2 Nc, a_ker in (0, 1 / (10^17 d^2)], the smallness conditions
of root 897; beta >= 0 in the two-coarse-field statement and beta > 0 in the moments; in
(4) a_ker > 0, 0 < delta_f, 0 < delta_w, 512 delta_f <= delta_w, beta0 >= 1, an even base
box. (3): unitary matrices of every size; chart regions with sqrt(m) r_sf <= 1/16.

THE CONTROL WORKS: the forged file claims that the trace deficit 2 - Re tr U of the
identity of the unitary group of size 2 is at least 1; it is 0, and the claim is rejected,
LEAN_RC=1.

Every one of the eighteen names of the module's header is a declaration of the module.
-/

set_option autoImplicit false

namespace Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D
open Aperanton.LayerChainConditionalMeanVarianceDecay4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.LayerChainLinearPathCouplingAndBoundedPickup4D
open Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D
open Aperanton.LayerChainNonnegativePickupRatioTwoExteriors4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.StapledKernelCrossLipschitzAndTopLevelCondFluctFading4D
open Aperanton.LipschitzSquareExponentialMomentUnderMidpointConvexDensity4D
open Aperanton.NestedShellGroupRoughContractionAndDyadicRungSum4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D

noncomputable section

/-!
## Section 1 (OSCM1): Outer-Shell Coordinate Split, Marginal Convexity, Faded Slope, and
   Exponential Moments
-/

private lemma flatDim_in_add_zero_oscm (D : ℕ → ℕ) :
    ∀ m : ℕ, flatDim (fun k ↦ D (k + 1)) m + D 0 = flatDim D (m + 1)
  | 0 => rfl
  | m + 1 => by
      change (D (m + 2) + flatDim (fun k ↦ D (k + 1)) m) + D 0 =
        D (m + 2) + flatDim D (m + 1)
      rw [Nat.add_assoc, flatDim_in_add_zero_oscm D m]

/-- **`OSCM1` (`flatSplitOutEquiv`).**
    Order-preserving coordinate bijection identifying the inner layers `1 .. m + 1` appended with
    the outermost shell `0` against `Fin (flatDim D (m + 1))`. -/
def flatSplitOutEquiv (D : ℕ → ℕ) (m : ℕ) :
    Fin (flatDim (fun k ↦ D (k + 1)) m + D 0) ≃ Fin (flatDim D (m + 1)) :=
  finCongr (flatDim_in_add_zero_oscm D m)

/-- **`OSCM1` (`flatSplitOutVec`).**
    Combines an inner-layer vector `w` on layers `1 .. m + 1` with an outermost-shell vector `x₀`
    on layer `0` into a flat vector on `Fin (flatDim D (m + 1))`. -/
def flatSplitOutVec (D : ℕ → ℕ) (m : ℕ)
    (w : Fin (flatDim (fun k ↦ D (k + 1)) m) → ℝ) (x₀ : Fin (D 0) → ℝ) :
    Fin (flatDim D (m + 1)) → ℝ :=
  fun j ↦ Fin.append w x₀ ((flatSplitOutEquiv D m).symm j)

private lemma fin_append_castAdd_natAdd_oscm {D₁ D₂ : ℕ} (u : Fin (D₁ + D₂) → ℝ) :
    Fin.append (fun i : Fin D₁ ↦ u (Fin.castAdd D₂ i))
      (fun k : Fin D₂ ↦ u (Fin.natAdd D₁ k)) = u := by
  funext idx
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective idx
  cases s with
  | inl i => simp [finSumFinEquiv_apply_left, Fin.append_left]
  | inr k => simp [finSumFinEquiv_apply_right, Fin.append_right]

private lemma fin_append_val_lt_oscm {D₁ D₂ : ℕ} (u : Fin D₁ → ℝ) (v : Fin D₂ → ℝ)
    (idx : Fin (D₁ + D₂)) (hlt : idx.val < D₁) :
    Fin.append u v idx = u ⟨idx.val, hlt⟩ := by
  have heq : idx = Fin.castAdd D₂ ⟨idx.val, hlt⟩ := Fin.ext rfl
  conv_lhs => rw [heq]
  exact Fin.append_left u v ⟨idx.val, hlt⟩

private lemma fin_append_val_ge_oscm {D₁ D₂ : ℕ} (u : Fin D₁ → ℝ) (v : Fin D₂ → ℝ)
    (idx : Fin (D₁ + D₂)) (hge : D₁ ≤ idx.val) :
    Fin.append u v idx = v ⟨idx.val - D₁, by have := idx.isLt; omega⟩ := by
  have heq : idx = Fin.natAdd D₁ ⟨idx.val - D₁, by have := idx.isLt; omega⟩ := by
    apply Fin.ext
    dsimp [Fin.natAdd]
    omega
  conv_lhs => rw [heq]
  exact Fin.append_right u v ⟨idx.val - D₁, by have := idx.isLt; omega⟩

private lemma flatSplitOutVec_succ_append_oscm (D : ℕ → ℕ) (m : ℕ)
    (y : Fin (D (m + 2)) → ℝ) (w' : Fin (flatDim (fun k ↦ D (k + 1)) m) → ℝ)
    (x₀ : Fin (D 0) → ℝ) :
    flatSplitOutVec D (m + 1) (Fin.append y w') x₀ =
      Fin.append y (flatSplitOutVec D m w' x₀) := by
  let D_in : ℕ → ℕ := fun k ↦ D (k + 1)
  let xy : Fin (flatDim D_in (m + 1)) → ℝ := Fin.append y w'
  funext idx
  have hidx_lt : idx.val < D (m + 2) + flatDim D (m + 1) := idx.isLt
  by_cases h1 : idx.val < D (m + 2)
  · rw [fin_append_val_lt_oscm y _ idx h1]
    change Fin.append xy x₀ ((finCongr (flatDim_in_add_zero_oscm D (m + 1))).symm idx) = _
    have hlt_tot : ((finCongr (flatDim_in_add_zero_oscm D (m + 1))).symm idx).val <
        flatDim D_in (m + 1) := by
      change idx.val < D (m + 2) + flatDim D_in m
      omega
    rw [fin_append_val_lt_oscm xy x₀ _ hlt_tot]
    have hlt_y : (⟨idx.val, hlt_tot⟩ : Fin (D (m + 2) + flatDim D_in m)).val < D (m + 2) := h1
    exact fin_append_val_lt_oscm y w' _ hlt_y
  · have hge1 : D (m + 2) ≤ idx.val := Nat.le_of_not_lt h1
    have hidx_sub : idx.val - D (m + 2) < flatDim D (m + 1) := by omega
    rw [fin_append_val_ge_oscm y _ idx hge1]
    change Fin.append xy x₀ ((finCongr (flatDim_in_add_zero_oscm D (m + 1))).symm idx) =
      Fin.append w' x₀ ((finCongr (flatDim_in_add_zero_oscm D m)).symm _)
    by_cases h2 : idx.val < flatDim D_in (m + 1)
    · have h2' : ((finCongr (flatDim_in_add_zero_oscm D (m + 1))).symm idx).val <
          flatDim D_in (m + 1) := h2
      rw [fin_append_val_lt_oscm xy x₀ _ h2']
      change Fin.append y w' ⟨idx.val, h2⟩ = _
      rw [fin_append_val_ge_oscm y w' ⟨idx.val, h2⟩ hge1]
      have hsub_lt : ((finCongr (flatDim_in_add_zero_oscm D m)).symm
          ⟨idx.val - D (m + 2), hidx_sub⟩).val < flatDim D_in m := by
        change idx.val - D (m + 2) < flatDim D_in m
        change idx.val < D (m + 2) + flatDim D_in m at h2
        omega
      rw [fin_append_val_lt_oscm w' x₀ _ hsub_lt]
      rfl
    · have hge2 : flatDim D_in (m + 1) ≤
          ((finCongr (flatDim_in_add_zero_oscm D (m + 1))).symm idx).val :=
        Nat.le_of_not_lt h2
      rw [fin_append_val_ge_oscm xy x₀ _ hge2]
      have hsub_ge : flatDim D_in m ≤
          ((finCongr (flatDim_in_add_zero_oscm D m)).symm
            ⟨idx.val - D (m + 2), hidx_sub⟩).val := by
        change flatDim D_in m ≤ idx.val - D (m + 2)
        change ¬ idx.val < D (m + 2) + flatDim D_in m at h2
        omega
      rw [fin_append_val_ge_oscm w' x₀ _ hsub_ge]
      congr 1
      apply Fin.ext
      change idx.val - (D (m + 2) + flatDim D_in m) = idx.val - D (m + 2) - flatDim D_in m
      omega

/-- **`OSCM1` (`flatSplitOutVec_head_and_layeredDensity`).**
    Under `flatSplitOutVec`, the innermost head `flatHead D (m + 1)` depends only on `w`,
    `flatLayeredDensity D A B (m + 1) t` decomposes into the inner sub-chain with exterior
    potential `y₁ ↦ A 0 y₁ x₀` plus `B t x₀`, and Euclidean squared distances split orthogonally. -/
theorem flatSplitOutVec_head_and_layeredDensity (D : ℕ → ℕ)
    (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ)
    (B : ℝ → (Fin (D 0) → ℝ) → ℝ) (t : ℝ) :
    ∀ (m : ℕ) (w w' : Fin (flatDim (fun k ↦ D (k + 1)) m) → ℝ)
      (x₀ x₀' : Fin (D 0) → ℝ),
      flatHead D (m + 1) (flatSplitOutVec D m w x₀) =
        flatHead (fun k ↦ D (k + 1)) m w ∧
      flatLayeredDensity D A B (m + 1) t (flatSplitOutVec D m w x₀) =
        flatLayeredDensity (fun k ↦ D (k + 1)) (fun k ↦ A (k + 1))
          (fun _ y₁ ↦ A 0 y₁ x₀) m 0 w + B t x₀ ∧
      (∑ idx : Fin (flatDim D (m + 1)),
          (flatSplitOutVec D m w x₀ idx - flatSplitOutVec D m w' x₀' idx) ^ 2) =
        (∑ i : Fin (flatDim (fun k ↦ D (k + 1)) m), (w i - w' i) ^ 2) +
          (∑ j : Fin (D 0), (x₀ j - x₀' j) ^ 2) := by
  intro m
  have hnorm_all : ∀ (k : ℕ) (u u' : Fin (flatDim (fun r ↦ D (r + 1)) k) → ℝ)
      (v v' : Fin (D 0) → ℝ),
      (∑ idx : Fin (flatDim D (k + 1)),
          (flatSplitOutVec D k u v idx - flatSplitOutVec D k u' v' idx) ^ 2) =
        (∑ i : Fin (flatDim (fun r ↦ D (r + 1)) k), (u i - u' i) ^ 2) +
          (∑ j : Fin (D 0), (v j - v' j) ^ 2) := fun k u u' v v' ↦ by
    unfold flatSplitOutVec
    rw [Equiv.sum_comp (flatSplitOutEquiv D k).symm
      (fun r ↦ (Fin.append u v r - Fin.append u' v' r) ^ 2)]
    rw [← Equiv.sum_comp finSumFinEquiv
      (fun r ↦ (Fin.append u v r - Fin.append u' v' r) ^ 2),
      Fintype.sum_sum_type]
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.append_left, Fin.append_right]
  induction m with
  | zero =>
      intro w w' x₀ x₀'
      refine ⟨?_, ?_, hnorm_all 0 w w' x₀ x₀'⟩
      · change flatHead D 1 (Fin.append w x₀) = w
        exact flatHead_succ_append D 0 w x₀
      · exact flatLayeredDensity_succ_append D A B 0 t w x₀
  | succ m ih =>
      intro w w' x₀ x₀'
      let y : Fin (D (m + 2)) → ℝ := flatHead (fun k ↦ D (k + 1)) (m + 1) w
      let u : Fin (flatDim (fun k ↦ D (k + 1)) m) → ℝ :=
        flatTail (fun k ↦ D (k + 1)) m w
      have hw_eq : Fin.append y u = w :=
        fin_append_castAdd_natAdd_oscm w
      obtain ⟨hhead_u, hlay_u, _⟩ := ih u u x₀ x₀'
      refine ⟨?_, ?_, hnorm_all (m + 1) w w' x₀ x₀'⟩
      · rw [← hw_eq, flatSplitOutVec_succ_append_oscm,
          flatHead_succ_append, flatHead_succ_append]
      · rw [← hw_eq, flatSplitOutVec_succ_append_oscm,
          flatLayeredDensity_succ_append, flatLayeredDensity_succ_append,
          hhead_u, hlay_u]
        ring

private def swapAddEquiv_oscm (D₁ D₂ : ℕ) : Fin (D₂ + D₁) ≃ Fin (D₁ + D₂) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin D₂) (Fin D₁)).trans finSumFinEquiv)

private lemma fin_append_swapAddEquiv_symm_oscm {D₁ D₂ : ℕ}
    (x₀ : Fin D₂ → ℝ) (w : Fin D₁ → ℝ) :
    (fun k : Fin (D₁ + D₂) ↦ Fin.append x₀ w ((swapAddEquiv_oscm D₁ D₂).symm k)) =
      Fin.append w x₀ := by
  funext k
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
  unfold swapAddEquiv_oscm
  cases s with
  | inl i =>
      simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Fin.append_left, Fin.append_right]
  | inr j =>
      simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Fin.append_left, Fin.append_right]

/-- **`OSCM1` (`boxIterIntegral_flatSplitOut_eq`).**
    Fubini split of `boxIterIntegral` on `Fin (flatDim D (m + 1))` into an outer integral over
    the outermost shell `x₀ : Fin (D 0) → ℝ` and an inner integral over the inner layers `w`. -/
theorem boxIterIntegral_flatSplitOut_eq {a b : ℝ} (hab : a ≤ b) (D : ℕ → ℕ) (m : ℕ)
    {f : (Fin (flatDim D (m + 1)) → ℝ) → ℝ} (hf : Continuous f) :
    boxIterIntegral (flatDim D (m + 1)) a b f =
      boxIterIntegral (D 0) a b
        (fun x₀ ↦ boxIterIntegral (flatDim (fun k ↦ D (k + 1)) m) a b
          (fun w ↦ f (flatSplitOutVec D m w x₀))) := by
  let D_in := flatDim (fun k ↦ D (k + 1)) m
  let eqv : Fin (D 0 + D_in) ≃ Fin (flatDim D (m + 1)) :=
    (swapAddEquiv_oscm D_in (D 0)).trans (flatSplitOutEquiv D m)
  rw [← boxIterIntegral_reindex hab eqv hf]
  have hcomp_c : Continuous (fun z : Fin (D 0 + D_in) → ℝ ↦ f (fun j ↦ z (eqv.symm j))) :=
    hf.comp (continuous_pi fun j ↦ continuous_apply (eqv.symm j))
  rw [boxIterIntegral_append_split hab (D 0) D_in hcomp_c]
  congr 1; funext x₀; congr 1; funext w
  congr 1
  have h1 := congrFun (fin_append_swapAddEquiv_symm_oscm x₀ w)
  funext j
  exact h1 ((flatSplitOutEquiv D m).symm j)

/-- **`OSCM1` (`outerShellMarginalNegLog`).**
    Marginal negative log-density on the outermost shell `x₀ : Fin (D 0) → ℝ` obtained by
    integrating out the inner layers `1 .. m + 1` over `[a, b]^{flatDim D_in m}`. -/
def outerShellMarginalNegLog (D : ℕ → ℕ) (a b : ℝ)
    (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ)
    (B : ℝ → (Fin (D 0) → ℝ) → ℝ) (t : ℝ) (m : ℕ)
    (J : (Fin (D (m + 1)) → ℝ) → ℝ) (x₀ : Fin (D 0) → ℝ) : ℝ :=
  boxMarginalNegLog (flatDim (fun k ↦ D (k + 1)) m) a b
    (fun w y₀ ↦ J (flatHead D (m + 1) (flatSplitOutVec D m w y₀)) +
      flatLayeredDensity D A B (m + 1) t (flatSplitOutVec D m w y₀)) x₀

/-- **`OSCM1` (`outerShellCondMean`).**
    Conditional mean of a centre-layer pickup `G` on layer `m + 1` given the outermost shell
    coordinate `x₀ : Fin (D 0) → ℝ` (independent of the exterior potential `B t` on layer `0`). -/
def outerShellCondMean (D : ℕ → ℕ) (a b : ℝ)
    (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ) (m : ℕ)
    (J G : (Fin (D (m + 1)) → ℝ) → ℝ) (x₀ : Fin (D 0) → ℝ) : ℝ :=
  boxProbExpect (flatDim (fun k ↦ D (k + 1)) m) a b
    (fun w ↦ J (flatHead (fun k ↦ D (k + 1)) m w) +
      flatLayeredDensity (fun k ↦ D (k + 1)) (fun k ↦ A (k + 1))
        (fun _ y₁ ↦ A 0 y₁ x₀) m 0 w)
    (fun w ↦ G (flatHead (fun k ↦ D (k + 1)) m w))

private lemma continuous_flatSplitOutVec_pair_oscm (D : ℕ → ℕ) (m : ℕ) :
    Continuous (fun p : (Fin (D 0) → ℝ) × (Fin (flatDim (fun k ↦ D (k + 1)) m) → ℝ) ↦
      flatSplitOutVec D m p.2 p.1) := by
  unfold flatSplitOutVec
  refine continuous_pi fun j ↦ ?_
  have happ : Continuous (fun p : (Fin (D 0) → ℝ) ×
        (Fin (flatDim (fun k ↦ D (k + 1)) m) → ℝ) ↦ Fin.append p.2 p.1) :=
    (continuous_append_pair _ _).comp (continuous_snd.prodMk continuous_fst)
  exact (continuous_apply ((flatSplitOutEquiv D m).symm j)).comp happ

private lemma continuous_outerShellCondMean_oscm {D : ℕ → ℕ} {a b : ℝ} (hlt : a < b)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ} (m : ℕ)
    (hAc : ∀ k < m + 1, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2)
    {J G : (Fin (D (m + 1)) → ℝ) → ℝ} (hJ : Continuous J) (hG : Continuous G) :
    Continuous (outerShellCondMean D a b A m J G) := by
  let D_in : ℕ → ℕ := fun k ↦ D (k + 1)
  let B₀ : ℝ → (Fin (D 0) → ℝ) → ℝ := fun _ _ ↦ 0
  have hsplit_c := continuous_flatSplitOutVec_pair_oscm D m
  have hΦ_in : Continuous (fun p : (Fin (D 0) → ℝ) × (Fin (flatDim D_in m) → ℝ) ↦
      J (flatHead D_in m p.2) +
        flatLayeredDensity D_in (fun k ↦ A (k + 1)) (fun _ y₁ ↦ A 0 y₁ p.1) m 0 p.2) := by
    have heq : (fun p : (Fin (D 0) → ℝ) × (Fin (flatDim D_in m) → ℝ) ↦
          J (flatHead D_in m p.2) +
            flatLayeredDensity D_in (fun k ↦ A (k + 1)) (fun _ y₁ ↦ A 0 y₁ p.1) m 0 p.2) =
        fun p ↦ J (flatHead D (m + 1) (flatSplitOutVec D m p.2 p.1)) +
          flatLayeredDensity D A B₀ (m + 1) 0 (flatSplitOutVec D m p.2 p.1) := by
      funext p
      obtain ⟨hh, hl, _⟩ := flatSplitOutVec_head_and_layeredDensity D A B₀ 0 m p.2 p.2 p.1 p.1
      rw [hh, hl]
      dsimp [B₀]
      ring
    rw [heq]
    exact (hJ.comp ((continuous_flatHead D (m + 1)).comp hsplit_c)).add
      ((continuous_flatLayeredDensity (B := B₀) (t := 0) continuous_const (m + 1) hAc).comp
        hsplit_c)
  have hG_p : Continuous (fun p : (Fin (D 0) → ℝ) × (Fin (flatDim D_in m) → ℝ) ↦
      G (flatHead D_in m p.2)) :=
    hG.comp ((continuous_flatHead D_in m).comp continuous_snd)
  have hnum_c : Continuous (fun x₀ : Fin (D 0) → ℝ ↦
      boxIterIntegral (flatDim D_in m) a b (fun w ↦
        G (flatHead D_in m w) *
          Real.exp (-(J (flatHead D_in m w) +
            flatLayeredDensity D_in (fun k ↦ A (k + 1)) (fun _ y₁ ↦ A 0 y₁ x₀) m 0 w)))) :=
    continuous_boxIterIntegral_parameter (flatDim D_in m) a b
      (hG_p.mul (Real.continuous_exp.comp hΦ_in.neg))
  have hden_c : Continuous (fun x₀ : Fin (D 0) → ℝ ↦
      boxIterIntegral (flatDim D_in m) a b (fun w ↦
        Real.exp (-(J (flatHead D_in m w) +
          flatLayeredDensity D_in (fun k ↦ A (k + 1)) (fun _ y₁ ↦ A 0 y₁ x₀) m 0 w)))) :=
    continuous_boxIterIntegral_parameter (flatDim D_in m) a b
      (Real.continuous_exp.comp hΦ_in.neg)
  unfold outerShellCondMean boxProbExpect
  refine hnum_c.div hden_c fun x₀ ↦ ?_
  have hslice_c : Continuous (fun w : Fin (flatDim D_in m) → ℝ ↦
      J (flatHead D_in m w) +
        flatLayeredDensity D_in (fun k ↦ A (k + 1)) (fun _ y₁ ↦ A 0 y₁ x₀) m 0 w) :=
    hΦ_in.comp (continuous_const.prodMk continuous_id)
  exact (boxPartition_pos hlt hslice_c).ne'

/-- **`OSCM1` (`outerShellCondMean_midConvex_and_expect_eq`).**
    Under `FlatChainConvex D a b κ A B t (m + 1) J`:
    (1) `outerShellMarginalNegLog` is continuous and `κ`-strongly midpoint convex on `[a, b]^{D 0}`;
    (2) for every `x₀ ∈ [a, b]^{D 0}`, the inner sub-chain satisfies `FlatChainConvex` with modulus
        `κ` at exterior potential `y₁ ↦ A 0 y₁ x₀`;
    (3) the outer-shell expectation of `outerShellCondMean` equals the full flat-box expectation of
        `z ↦ G (flatHead D (m + 1) z)`. -/
theorem outerShellCondMean_midConvex_and_expect_eq {D : ℕ → ℕ} {a b κ : ℝ}
    (hlt : a < b) (hκ : 0 < κ)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} (m : ℕ)
    (hBc : Continuous (B t))
    (hAc : ∀ k < m + 1, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2)
    {J G : (Fin (D (m + 1)) → ℝ) → ℝ} (hJ : Continuous J) (hG : Continuous G)
    (hfull : FlatChainConvex D a b κ A B t (m + 1) J) :
    Continuous (outerShellMarginalNegLog D a b A B t m J) ∧
    MidConvexOn (D 0) a b (outerShellMarginalNegLog D a b A B t m J) κ ∧
    (∀ x₀ : Fin (D 0) → ℝ, (∀ j, x₀ j ∈ Set.Icc a b) →
      FlatChainConvex (fun k ↦ D (k + 1)) a b κ (fun k ↦ A (k + 1))
        (fun _ y₁ ↦ A 0 y₁ x₀) 0 m J) ∧
    boxProbExpect (D 0) a b (outerShellMarginalNegLog D a b A B t m J)
        (outerShellCondMean D a b A m J G) =
      boxProbExpect (flatDim D (m + 1)) a b
        (fun z ↦ J (flatHead D (m + 1) z) + flatLayeredDensity D A B (m + 1) t z)
        (fun z ↦ G (flatHead D (m + 1) z)) := by
  let D_in : ℕ → ℕ := fun k ↦ D (k + 1)
  let Φ_tot : (Fin (flatDim D (m + 1)) → ℝ) → ℝ :=
    fun z ↦ J (flatHead D (m + 1) z) + flatLayeredDensity D A B (m + 1) t z
  have hΦ_tot_c : Continuous Φ_tot :=
    (hJ.comp (continuous_flatHead D (m + 1))).add
      (continuous_flatLayeredDensity hBc (m + 1) hAc)
  let Φ : (Fin (flatDim D_in m) → ℝ) → (Fin (D 0) → ℝ) → ℝ :=
    fun w x₀ ↦ Φ_tot (flatSplitOutVec D m w x₀)
  have hΦ_pair_c : Continuous (fun p : (Fin (D 0) → ℝ) × (Fin (flatDim D_in m) → ℝ) ↦
      Φ p.2 p.1) :=
    hΦ_tot_c.comp (continuous_flatSplitOutVec_pair_oscm D m)
  have hmarg_c : Continuous (outerShellMarginalNegLog D a b A B t m J) :=
    continuous_boxMarginalNegLog hlt (flatDim D_in m) (D 0) hΦ_pair_c
  have hvec_in_box : ∀ {w : Fin (flatDim D_in m) → ℝ} {x₀ : Fin (D 0) → ℝ},
      (∀ i, w i ∈ Set.Icc a b) → (∀ j, x₀ j ∈ Set.Icc a b) →
      ∀ idx, flatSplitOutVec D m w x₀ idx ∈ Set.Icc a b := by
    intro w x₀ hw hx₀ idx
    unfold flatSplitOutVec
    obtain ⟨s, hs⟩ := finSumFinEquiv.surjective ((flatSplitOutEquiv D m).symm idx)
    rw [← hs]
    cases s with
    | inl i => simpa [finSumFinEquiv_apply_left, Fin.append_left] using hw i
    | inr j => simpa [finSumFinEquiv_apply_right, Fin.append_right] using hx₀ j
  have hvec_mid : ∀ (w w' : Fin (flatDim D_in m) → ℝ) (x₀ x₀' : Fin (D 0) → ℝ),
      flatSplitOutVec D m (fun i ↦ (w i + w' i) / 2) (fun j ↦ (x₀ j + x₀' j) / 2) =
        fun idx ↦ (flatSplitOutVec D m w x₀ idx + flatSplitOutVec D m w' x₀' idx) / 2 := by
    intro w w' x₀ x₀'
    funext idx
    unfold flatSplitOutVec
    obtain ⟨s, hs⟩ := finSumFinEquiv.surjective ((flatSplitOutEquiv D m).symm idx)
    rw [← hs]
    cases s with
    | inl i => simp [finSumFinEquiv_apply_left, Fin.append_left]
    | inr j => simp [finSumFinEquiv_apply_right, Fin.append_right]
  have hmarg_sc : MidConvexOn (D 0) a b (outerShellMarginalNegLog D a b A B t m J) κ := by
    intro x₀ x₀' hx₀ hx₀'
    have hslice : ∀ y₀ : Fin (D 0) → ℝ, Continuous fun w ↦ Φ w y₀ :=
      fun y₀ ↦ hΦ_pair_c.comp (continuous_const.prodMk continuous_id)
    have hpl := boxMarginalNegLog_midpoint_le hlt (flatDim D_in m)
      (hslice x₀) (hslice x₀') (hslice fun j ↦ (x₀ j + x₀' j) / 2)
      ((κ / 8) * ∑ j : Fin (D 0), (x₀ j - x₀' j) ^ 2)
      (fun w w' hw hw' ↦ by
        have hj := hfull (flatSplitOutVec D m w x₀) (flatSplitOutVec D m w' x₀')
          (hvec_in_box hw hx₀) (hvec_in_box hw' hx₀')
        obtain ⟨_, _, hnorm⟩ := flatSplitOutVec_head_and_layeredDensity D A B t m w w' x₀ x₀'
        have hw_nn : 0 ≤ ∑ i : Fin (flatDim D_in m), (w i - w' i) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        rw [← hvec_mid, hnorm] at hj
        dsimp only [Φ, Φ_tot] at hj ⊢
        nlinarith [hκ.le, hw_nn])
    unfold outerShellMarginalNegLog
    linarith
  have hinner_sc : ∀ x₀ : Fin (D 0) → ℝ, (∀ j, x₀ j ∈ Set.Icc a b) →
      FlatChainConvex D_in a b κ (fun k ↦ A (k + 1)) (fun _ y₁ ↦ A 0 y₁ x₀) 0 m J := by
    intro x₀ hx₀ w w' hw hw'
    have hj := hfull (flatSplitOutVec D m w x₀) (flatSplitOutVec D m w' x₀)
      (hvec_in_box hw hx₀) (hvec_in_box hw' hx₀)
    have hx0_self : (fun j : Fin (D 0) ↦ (x₀ j + x₀ j) / 2) = x₀ := by
      funext j; ring
    rw [← hvec_mid w w' x₀ x₀, hx0_self] at hj
    obtain ⟨hh_m, hl_m, _⟩ := flatSplitOutVec_head_and_layeredDensity D A B t m
      (fun i ↦ (w i + w' i) / 2) (fun i ↦ (w i + w' i) / 2) x₀ x₀
    obtain ⟨hh_1, hl_1, hnorm⟩ := flatSplitOutVec_head_and_layeredDensity D A B t m w w' x₀ x₀
    obtain ⟨hh_2, hl_2, _⟩ := flatSplitOutVec_head_and_layeredDensity D A B t m w' w' x₀ x₀
    have hx_zero : (∑ j : Fin (D 0), (x₀ j - x₀ j) ^ 2) = 0 := by simp
    dsimp only at hj ⊢
    rw [hh_m, hl_m, hh_1, hl_1, hh_2, hl_2, hnorm, hx_zero, add_zero] at hj
    linarith
  have hexp_eq : boxProbExpect (D 0) a b (outerShellMarginalNegLog D a b A B t m J)
        (outerShellCondMean D a b A m J G) =
      boxProbExpect (flatDim D (m + 1)) a b Φ_tot
        (fun z ↦ G (flatHead D (m + 1) z)) := by
    have hexp_tot_c : Continuous (fun z ↦ Real.exp (-Φ_tot z)) :=
      Real.continuous_exp.comp hΦ_tot_c.neg
    have hnum_tot_c : Continuous (fun z ↦ G (flatHead D (m + 1) z) * Real.exp (-Φ_tot z)) :=
      (hG.comp (continuous_flatHead D (m + 1))).mul hexp_tot_c
    have hden_split := boxIterIntegral_flatSplitOut_eq hlt.le D m hexp_tot_c
    have hnum_split := boxIterIntegral_flatSplitOut_eq hlt.le D m hnum_tot_c
    have hden_pt : ∀ x₀ : Fin (D 0) → ℝ,
        Real.exp (-outerShellMarginalNegLog D a b A B t m J x₀) =
          boxIterIntegral (flatDim D_in m) a b
            (fun w ↦ Real.exp (-Φ_tot (flatSplitOutVec D m w x₀))) := fun x₀ ↦
      exp_neg_boxMarginalNegLog hlt (flatDim D_in m) x₀
        (hΦ_pair_c.comp (continuous_const.prodMk continuous_id))
    have hnum_pt : ∀ x₀ : Fin (D 0) → ℝ,
        outerShellCondMean D a b A m J G x₀ *
            Real.exp (-outerShellMarginalNegLog D a b A B t m J x₀) =
          boxIterIntegral (flatDim D_in m) a b
            (fun w ↦ G (flatHead D (m + 1) (flatSplitOutVec D m w x₀)) *
              Real.exp (-Φ_tot (flatSplitOutVec D m w x₀))) := fun x₀ ↦ by
      rw [hden_pt x₀]
      let Φ_in : (Fin (flatDim D_in m) → ℝ) → ℝ := fun w ↦
        J (flatHead D_in m w) +
          flatLayeredDensity D_in (fun k ↦ A (k + 1)) (fun _ y₁ ↦ A 0 y₁ x₀) m 0 w
      have hΦ_in_c : Continuous Φ_in := by
        have heq : Φ_in = fun w ↦ Φ_tot (flatSplitOutVec D m w x₀) - B t x₀ := by
          funext w
          obtain ⟨hh, hl, _⟩ := flatSplitOutVec_head_and_layeredDensity D A B t m w w x₀ x₀
          dsimp [Φ_tot, Φ_in]
          rw [hh, hl]; ring
        rw [heq]
        exact (hΦ_pair_c.comp (continuous_const.prodMk continuous_id)).sub continuous_const
      have hZ_in_pos : 0 < boxIterIntegral (flatDim D_in m) a b (fun w ↦ Real.exp (-Φ_in w)) :=
        boxPartition_pos hlt hΦ_in_c
      have hden_fac : boxIterIntegral (flatDim D_in m) a b
            (fun w ↦ Real.exp (-Φ_tot (flatSplitOutVec D m w x₀))) =
          Real.exp (-B t x₀) *
            boxIterIntegral (flatDim D_in m) a b (fun w ↦ Real.exp (-Φ_in w)) := by
        have heq : (fun w ↦ Real.exp (-Φ_tot (flatSplitOutVec D m w x₀))) =
            fun w ↦ Real.exp (-B t x₀) * Real.exp (-Φ_in w) := by
          funext w
          obtain ⟨hh, hl, _⟩ := flatSplitOutVec_head_and_layeredDensity D A B t m w w x₀ x₀
          dsimp [Φ_tot, Φ_in]
          rw [hh, hl, ← Real.exp_add]; congr 1; ring
        rw [heq]
        exact boxIterIntegral_const_mul' hlt.le (flatDim D_in m) (Real.exp (-B t x₀))
          (Real.continuous_exp.comp hΦ_in_c.neg)
      have hnum_fac : boxIterIntegral (flatDim D_in m) a b
            (fun w ↦ G (flatHead D (m + 1) (flatSplitOutVec D m w x₀)) *
              Real.exp (-Φ_tot (flatSplitOutVec D m w x₀))) =
          Real.exp (-B t x₀) *
            boxIterIntegral (flatDim D_in m) a b
              (fun w ↦ G (flatHead D_in m w) * Real.exp (-Φ_in w)) := by
        have heq : (fun w ↦ G (flatHead D (m + 1) (flatSplitOutVec D m w x₀)) *
              Real.exp (-Φ_tot (flatSplitOutVec D m w x₀))) =
            fun w ↦ Real.exp (-B t x₀) * (G (flatHead D_in m w) * Real.exp (-Φ_in w)) := by
          funext w
          obtain ⟨hh, hl, _⟩ := flatSplitOutVec_head_and_layeredDensity D A B t m w w x₀ x₀
          dsimp [Φ_tot, Φ_in]
          rw [hh, hl]
          have hexp : Real.exp (-(J (flatHead D_in m w) +
                (flatLayeredDensity D_in (fun k ↦ A (k + 1)) (fun _ y₁ ↦ A 0 y₁ x₀) m 0 w +
                  B t x₀))) =
              Real.exp (-B t x₀) * Real.exp (-Φ_in w) := by
            dsimp [Φ_in]; rw [← Real.exp_add]; congr 1; ring
          rw [hexp]; ring
        rw [heq]
        exact boxIterIntegral_const_mul' hlt.le (flatDim D_in m) (Real.exp (-B t x₀))
          ((hG.comp (continuous_flatHead D_in m)).mul (Real.continuous_exp.comp hΦ_in_c.neg))
      rw [hden_fac, hnum_fac]
      unfold outerShellCondMean boxProbExpect
      dsimp only [Φ_in, D_in] at hZ_in_pos ⊢
      field_simp [hZ_in_pos.ne']
    unfold boxProbExpect
    rw [hnum_split, hden_split]
    congr 1
    · exact congrArg (boxIterIntegral (D 0) a b) (funext hnum_pt)
    · exact congrArg (boxIterIntegral (D 0) a b) (funext hden_pt)
  exact ⟨hmarg_c, hmarg_sc, hinner_sc, hexp_eq⟩

/-- **`OSCM1` (`outerShellCondMean_lipschitz_and_subgaussian_sq_mgf`).**
    For `n + 2` couplings (`0 .. n + 1`), `outerShellCondMean` on `[a, b]^{D 0}` is continuous and
    `L_eff`-Lipschitz with `L_eff = L_G * ℓ * chainSlopeConst κ ℓ 1 n / κ` (zero `√(D 0)` factor
    and zero box-radius factor), and satisfies both Maurey sub-Gaussian and Root-889 (`LSQ4`)
    centred-square exponential moment bounds under `outerShellMarginalNegLog`. -/
theorem outerShellCondMean_lipschitz_and_subgaussian_sq_mgf
    {D : ℕ → ℕ} {a b κ ℓ L_G : ℝ}
    (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hLG : 0 ≤ L_G)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} (n : ℕ)
    (hBc : Continuous (B t))
    (hAc : ∀ k < n + 2, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2)
    (hX : ∀ k < n + 2, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin (D (k + 1)), (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin (D k), (x i - x' i) ^ 2))
    {J G : (Fin (D (n + 2)) → ℝ) → ℝ} (hJ : Continuous J) (hG : Continuous G)
    (hfull : FlatChainConvex D a b κ A B t (n + 2) J)
    (hG_lip : ∀ x y : Fin (D (n + 2)) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |G x - G y| ≤ L_G * Real.sqrt (∑ i : Fin (D (n + 2)), (x i - y i) ^ 2)) :
    let W_out := outerShellMarginalNegLog D a b A B t (n + 1) J
    let μ_in := outerShellCondMean D a b A (n + 1) J G
    let L_eff := L_G * ℓ * chainSlopeConst κ ℓ 1 n / κ
    Continuous μ_in ∧
    (∀ x₀ x₀' : Fin (D 0) → ℝ, (∀ i, x₀ i ∈ Set.Icc a b) → (∀ i, x₀' i ∈ Set.Icc a b) →
      |μ_in x₀ - μ_in x₀'| ≤ L_eff * Real.sqrt (∑ i : Fin (D 0), (x₀ i - x₀' i) ^ 2)) ∧
    (∀ s : ℝ,
      boxProbExpect (D 0) a b W_out
          (fun x₀ ↦ Real.exp (s * (μ_in x₀ - boxProbExpect (D 0) a b W_out μ_in))) ≤
        Real.exp (L_eff ^ 2 * s ^ 2 / κ)) ∧
    (∀ {u : ℝ}, 0 ≤ u → 8 * L_eff ^ 2 * u ≤ κ →
      boxProbExpect (D 0) a b W_out
          (fun x₀ ↦ Real.exp (u * (μ_in x₀ - boxProbExpect (D 0) a b W_out μ_in) ^ 2)) ≤
        Real.exp (2 * u * (L_eff ^ 2 / κ))) := by
  intro W_out μ_in L_eff
  obtain ⟨hW_c, hW_sc, hinner_sc, _⟩ :=
    outerShellCondMean_midConvex_and_expect_eq hlt hκ (n + 1) hBc hAc hJ hG hfull
  have hμ_c : Continuous μ_in :=
    continuous_outerShellCondMean_oscm hlt (n + 1) hAc hJ hG
  have hL_eff_nn : 0 ≤ L_eff := by
    dsimp only [L_eff]
    have hcs := chainSlopeConst_nonneg hκ hℓ zero_le_one n
    positivity
  have hμ_lip : ∀ x₀ x₀' : Fin (D 0) → ℝ,
      (∀ i, x₀ i ∈ Set.Icc a b) → (∀ i, x₀' i ∈ Set.Icc a b) →
      |μ_in x₀ - μ_in x₀'| ≤ L_eff * Real.sqrt (∑ i : Fin (D 0), (x₀ i - x₀' i) ^ 2) := by
    intro x₀ x₀' hx₀ hx₀'
    let D_in : ℕ → ℕ := fun k ↦ D (k + 1)
    let r_x : ℝ := Real.sqrt (∑ i : Fin (D 0), (x₀ i - x₀' i) ^ 2)
    have hlam_nn : 0 ≤ ℓ * r_x := mul_nonneg hℓ (Real.sqrt_nonneg _)
    have hA_in_c : ∀ k < n + 1,
        Continuous fun p : (Fin (D_in (k + 1)) → ℝ) × (Fin (D_in k) → ℝ) ↦
          A (k + 1) p.1 p.2 :=
      fun k hk ↦ hAc (k + 1) (Nat.succ_lt_succ hk)
    have hX_in : ∀ k < n + 1, ∀ y y' : Fin (D_in (k + 1)) → ℝ,
        (∀ j, y j ∈ Set.Icc a b) → (∀ j, y' j ∈ Set.Icc a b) →
        ∀ x x' : Fin (D_in k) → ℝ,
        (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
        |(A (k + 1) y' x - A (k + 1) y x) - (A (k + 1) y' x' - A (k + 1) y x')| ≤
          ℓ * Real.sqrt (∑ j : Fin (D_in (k + 1)), (y' j - y j) ^ 2) *
            Real.sqrt (∑ i : Fin (D_in k), (x i - x' i) ^ 2) :=
      fun k hk ↦ hX (k + 1) (Nat.succ_lt_succ hk)
    have hB0_c : Continuous (fun y₁ : Fin (D_in 0) → ℝ ↦ A 0 y₁ x₀') :=
      (hAc 0 (Nat.zero_lt_succ (n + 1))).comp (continuous_id.prodMk continuous_const)
    have hB1_c : Continuous (fun y₁ : Fin (D_in 0) → ℝ ↦ A 0 y₁ x₀) :=
      (hAc 0 (Nat.zero_lt_succ (n + 1))).comp (continuous_id.prodMk continuous_const)
    have hdiff_0 : ∀ y₁ y₁' : Fin (D_in 0) → ℝ,
        (∀ i, y₁ i ∈ Set.Icc a b) → (∀ i, y₁' i ∈ Set.Icc a b) →
        |((A 0 y₁ x₀ - A 0 y₁ x₀') - (A 0 y₁' x₀ - A 0 y₁' x₀'))| ≤
          (ℓ * r_x) * Real.sqrt (∑ i : Fin (D_in 0), (y₁ i - y₁' i) ^ 2) := by
      intro y₁ y₁' hy₁ hy₁'
      have h0 := hX 0 (Nat.zero_lt_succ (n + 1)) y₁' y₁ hy₁' hy₁ x₀ x₀' hx₀ hx₀'
      have heq1 : (A 0 y₁ x₀ - A 0 y₁ x₀') - (A 0 y₁' x₀ - A 0 y₁' x₀') =
          (A 0 y₁ x₀ - A 0 y₁' x₀) - (A 0 y₁ x₀' - A 0 y₁' x₀') := by ring
      rw [heq1]
      exact h0.trans_eq (by dsimp [r_x]; ring)
    have hlpm := boxProbExpect_flatLayered_lipschitz_pickup_two_exteriors_of_full_flat
      (D := D_in) (A := fun k ↦ A (k + 1))
      (B₀ := fun y₁ ↦ A 0 y₁ x₀') (B₁ := fun y₁ ↦ A 0 y₁ x₀)
      hlt hκ hℓ hlam_nn hLG n hA_in_c hX_in hB0_c hB1_c hdiff_0
      (hinner_sc x₀' hx₀') (hinner_sc x₀ hx₀) hJ hG hG_lip
    refine hlpm.trans_eq ?_
    dsimp only [L_eff, r_x]
    unfold chainSlopeConst
    ring
  refine ⟨hμ_c, hμ_lip, fun s ↦ ?_, fun {u} hu huκ ↦ ?_⟩
  · exact (maurey_box_strong_midpoint_convex_subgaussian_mgf (D 0)
      hlt hκ hL_eff_nn hW_c hμ_c hW_sc hμ_lip s).2
  · exact boxProbExpect_exp_centered_sq_le hlt hκ hL_eff_nn hW_c hμ_c hW_sc hμ_lip hu huκ

/-!
## Section 2 (OSCM2): Single-Potential Outer Lipschitzness, Two-Coarse-Field Ball Mean Response,
   and Lattice Outer-Shell Exponential Moments
-/

private lemma finset_cs_oscm {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    (∑ i ∈ s, f i * g i) ≤
      Real.sqrt (∑ i ∈ s, f i ^ 2) * Real.sqrt (∑ i ∈ s, g i ^ 2) := by
  have hsq := Finset.sum_mul_sq_le_sq_mul_sq s f g
  have h1 : 0 ≤ ∑ i ∈ s, f i * g i := Finset.sum_nonneg fun i hi ↦ mul_nonneg (hf i hi) (hg i hi)
  have h2 : 0 ≤ Real.sqrt (∑ i ∈ s, f i ^ 2) * Real.sqrt (∑ i ∈ s, g i ^ 2) := by positivity
  have h3 : (Real.sqrt (∑ i ∈ s, f i ^ 2) * Real.sqrt (∑ i ∈ s, g i ^ 2)) ^ 2 =
      (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  nlinarith

/-- **`OSCM2` (`annulusOuterPot_single_lip_le`).**
    Single-potential Lipschitz bound for `annulusOuterPot`: for any single exterior `W_out` and
    coarse field `V`, `annulusOuterPot L hNf z₀ r_in m a β W_bg_Λ W_out V` is
    `((36 * √d * β + 240 * √d * |a|) * √(D 0))`-Lipschitz on `[-r_sf, r_sf]^{D 0}` whenever
    `0 ≤ β` and `√(blockFibreLieDim L) * r_sf ≤ 1 / 16`. -/
theorem annulusOuterPot_single_lip_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in m : ℕ)
    {a β r_sf : ℝ} (hβ : 0 ≤ β)
    (hr_sf : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in m) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in m) → G)
    (V : Link4D Nc → G)
    (x y : Fin (annulusShellDim4D L hNf z₀ r_in m 0) → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (-r_sf) r_sf)
    (hy : ∀ i, y i ∈ Set.Icc (-r_sf) r_sf) :
    |annulusOuterPot L hNf z₀ r_in m a β W_bg_Λ W_out V x -
        annulusOuterPot L hNf z₀ r_in m a β W_bg_Λ W_out V y| ≤
      (36 * Real.sqrt (L.repDim : ℝ) * β + 240 * Real.sqrt (L.repDim : ℝ) * |a|) *
        Real.sqrt (annulusShellDim4D L hNf z₀ r_in m 0 : ℝ) *
        Real.sqrt (∑ i, (x i - y i) ^ 2) := by
  let S_0 := annulusBlockShell4D z₀ r_in m 0
  let D0 := annulusShellDim4D L hNf z₀ r_in m 0
  let sd : ℝ := Real.sqrt (L.repDim : ℝ)
  let V_bg := nonTreeBgToGroupField L
    (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in m) W_bg_Λ W_out)
  let U_x := blockFibreGroupField L Nc Nf V_bg (embedSingleShellVec L hNf z₀ r_in m 0 x)
  let U_y := blockFibreGroupField L Nc Nf V_bg (embedSingleShellVec L hNf z₀ r_in m 0 y)
  have h10_slice : ∀ {v : Fin D0 → ℝ}, (∀ i, v i ∈ Set.Icc (-r_sf) r_sf) →
      ∀ u : NonTreeIn4D Nc Nf hNf S_0,
        ‖WithLp.toLp 2 (coordBlockSlice v (regNonTreeIndexEquiv hNf S_0 u))‖ ≤ 1 / 10 := by
    intro v hv u
    have hrsf_nn : 0 ≤ r_sf := by
      have b := hv (annulusCoordPairEquiv4D L hNf S_0
        (u, ⟨0, lt_of_lt_of_le (by norm_num : 0 < 3) (three_le_finrank_lieTangent L)⟩))
      linarith [b.1, b.2]
    have hsq : ‖WithLp.toLp 2 (coordBlockSlice v (regNonTreeIndexEquiv hNf S_0 u))‖ ^ 2 ≤
        (Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      refine (Finset.sum_le_sum (g := fun _ ↦ r_sf ^ 2) fun r _ ↦ ?_).trans_eq ?_
      · change (coordBlockSlice v (regNonTreeIndexEquiv hNf S_0 u) r) ^ 2 ≤ r_sf ^ 2
        have hcp : coordBlockSlice v (regNonTreeIndexEquiv hNf S_0 u) r =
            v (annulusCoordPairEquiv4D L hNf S_0 (u, r)) := rfl
        rw [hcp]
        have b := hv (annulusCoordPairEquiv4D L hNf S_0 (u, r))
        nlinarith [b.1, b.2, hrsf_nn]
      · simp [Finset.sum_const, nsmul_eq_mul]
    have habs := sq_le_sq.mp hsq
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at habs
    exact habs.trans (hr_sf.trans (by norm_num))
  let δ_f : Link4D Nf → ℝ := fun e ↦
    if he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) then
      if hs : fineBlock4D hNf e.1 ∈ S_0 then
        (3 / 2 : ℝ) * ‖WithLp.toLp 2 (coordBlockSlice x
            (regNonTreeIndexEquiv hNf S_0 ⟨⟨e, he⟩, hs⟩)) -
          WithLp.toLp 2 (coordBlockSlice y
            (regNonTreeIndexEquiv hNf S_0 ⟨⟨e, he⟩, hs⟩))‖
      else 0
    else 0
  have hδf_nn : ∀ e, 0 ≤ δ_f e := fun e ↦ by
    dsimp only [δ_f]
    split_ifs <;> positivity
  have hunit_left : ∀ (U : Matrix.unitaryGroup (Fin L.repDim) ℂ)
      (M : Matrix (Fin L.repDim) (Fin L.repDim) ℂ),
      frobNorm (U.1 * M) = frobNorm M := fun U M ↦ by
    have hsq : frobNorm (U.1 * M) ^ 2 = frobNorm M ^ 2 := by
      have huu : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
      rw [← frobInner_self_eq_frobNorm_sq, ← frobInner_self_eq_frobNorm_sq]
      unfold frobInner
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (U.1ᴴ) U.1 M, huu, Matrix.one_mul]
    nlinarith [frobNorm_nonneg (U.1 * M), frobNorm_nonneg M]
  have hunit_right : ∀ (M : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
      (U : Matrix.unitaryGroup (Fin L.repDim) ℂ),
      frobNorm (M * U.1) = frobNorm M := fun M U ↦ by
    rw [← frobNorm_conjTranspose (M * U.1), Matrix.conjTranspose_mul,
      hunit_left ⟨U.1ᴴ, (U⁻¹).2⟩ Mᴴ, frobNorm_conjTranspose]
  have hfrob_add : ∀ (A B : Matrix (Fin L.repDim) (Fin L.repDim) ℂ),
      frobNorm (A + B) ≤ frobNorm A + frobNorm B := fun A B ↦ by
    have hcauchy : ∀ (P Q : Matrix (Fin L.repDim) (Fin L.repDim) ℂ),
        |frobInner P Q| ≤ frobNorm P * frobNorm Q := fun P Q ↦ by
      by_cases hP0 : P = 0
      · rw [hP0, frobNorm_zero, zero_mul]; unfold frobInner; simp
      · have hPp : 0 < frobNorm P := frobNorm_pos_iff.mpr hP0
        let t : ℝ := frobInner P Q / frobNorm P ^ 2
        have hnn : 0 ≤ frobInner (Q - t • P) (Q - t • P) := by
          rw [frobInner_self_eq_frobNorm_sq]; positivity
        rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
          frobInner_smul_left, frobInner_smul_left, frobInner_smul_right, frobInner_smul_right,
          frobInner_symm Q P, frobInner_self_eq_frobNorm_sq,
          frobInner_self_eq_frobNorm_sq] at hnn
        have hsimp : frobNorm Q ^ 2 - t * frobInner P Q -
              (t * frobInner P Q - t * (t * frobNorm P ^ 2)) =
            frobNorm Q ^ 2 - (frobInner P Q) ^ 2 / frobNorm P ^ 2 := by
          dsimp [t]; field_simp [hPp.ne']; ring
        rw [hsimp] at hnn
        have hmul := mul_nonneg hnn (sq_nonneg (frobNorm P))
        have hdiv : (frobNorm Q ^ 2 - (frobInner P Q) ^ 2 / frobNorm P ^ 2) * frobNorm P ^ 2 =
            (frobNorm P * frobNorm Q) ^ 2 - (frobInner P Q) ^ 2 := by
          field_simp [hPp.ne']
        have hsq : |frobInner P Q| ^ 2 ≤ (frobNorm P * frobNorm Q) ^ 2 := by
          rw [sq_abs]; linarith
        nlinarith [abs_nonneg (frobInner P Q), mul_nonneg (frobNorm_nonneg P) (frobNorm_nonneg Q)]
    have hsq : frobNorm (A + B) ^ 2 ≤ (frobNorm A + frobNorm B) ^ 2 := by
      rw [← frobInner_self_eq_frobNorm_sq, frobInner_add_left, frobInner_add_right,
        frobInner_add_right, frobInner_symm B A, frobInner_self_eq_frobNorm_sq,
        frobInner_self_eq_frobNorm_sq]
      have hc := (abs_le.mp (hcauchy A B)).2
      linarith
    nlinarith [frobNorm_nonneg (A + B), frobNorm_nonneg A, frobNorm_nonneg B]
  have hfrob_sub_mul : ∀ (A₁ A₂ B₁ B₂ : carrierRange L),
      frobNorm ((A₁ * B₁).1.1 - (A₂ * B₂).1.1) ≤
        frobNorm (A₁.1.1 - A₂.1.1) + frobNorm (B₁.1.1 - B₂.1.1) := fun A₁ A₂ B₁ B₂ ↦ by
    have hid : (A₁ * B₁).1.1 - (A₂ * B₂).1.1 =
        (A₁.1.1 - A₂.1.1) * B₁.1.1 + A₂.1.1 * (B₁.1.1 - B₂.1.1) := by
      change A₁.1.1 * B₁.1.1 - A₂.1.1 * B₂.1.1 = _
      noncomm_ring
    rw [hid]
    exact (hfrob_add _ _).trans_eq
      (by rw [hunit_right _ B₁.1, hunit_left A₂.1 _])
  have hU_frob : ∀ e : Link4D Nf, frobNorm ((U_x e).1.1 - (U_y e).1.1) ≤ δ_f e := fun e ↦ by
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · by_cases hs : fineBlock4D hNf e.1 ∈ S_0
      · dsimp only [U_x, U_y, δ_f, embedSingleShellVec]
        unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
        rw [dite_eq_left he, dite_eq_left he, dite_eq_left he, dite_eq_left hs,
          coordBlockSlice_embedRegChartVec_in L hNf S_0 x ⟨e, he⟩ hs,
          coordBlockSlice_embedRegChartVec_in L hNf S_0 y ⟨e, he⟩ hs]
        have hm : ((V_bg e * expEucl (carrierRange L) (isClosed_carrierRange L)
              (WithLp.toLp 2 (coordBlockSlice x
                (regNonTreeIndexEquiv hNf S_0 ⟨⟨e, he⟩, hs⟩)))).1.1 -
            (V_bg e * expEucl (carrierRange L) (isClosed_carrierRange L)
              (WithLp.toLp 2 (coordBlockSlice y
                (regNonTreeIndexEquiv hNf S_0 ⟨⟨e, he⟩, hs⟩)))).1.1) =
            (V_bg e).1.1 * ((expEucl (carrierRange L) (isClosed_carrierRange L)
              (WithLp.toLp 2 (coordBlockSlice x
                (regNonTreeIndexEquiv hNf S_0 ⟨⟨e, he⟩, hs⟩)))).1.1 -
            (expEucl (carrierRange L) (isClosed_carrierRange L)
              (WithLp.toLp 2 (coordBlockSlice y
                (regNonTreeIndexEquiv hNf S_0 ⟨⟨e, he⟩, hs⟩)))).1.1) := by
          change (V_bg e).1.1 * _ - (V_bg e).1.1 * _ = _
          rw [← Matrix.mul_sub]
        rw [hm, hunit_left (V_bg e).1]
        exact (expEucl_biLipschitz_tenth (carrierRange L) (isClosed_carrierRange L)
          (h10_slice hx ⟨⟨e, he⟩, hs⟩) (h10_slice hy ⟨⟨e, he⟩, hs⟩)).2
      · dsimp only [U_x, U_y, δ_f, embedSingleShellVec]
        rw [dite_eq_left he, dite_eq_right hs,
          ((embedRegChartVec_laws L hNf S_0).2.2.2.2.2 V_bg x e hs).2,
          ((embedRegChartVec_laws L hNf S_0).2.2.2.2.2 V_bg y e hs).2,
          sub_self, frobNorm_zero]
    · dsimp only [U_x, U_y, δ_f]
      unfold blockFibreGroupField blockFibreEuclField extendTreeZero
      rw [dite_eq_right he, dite_eq_right he, dite_eq_right he, expEucl_zero, mul_one,
        sub_self, frobNorm_zero]
  have hsum_δf : (∑ e : Link4D Nf, δ_f e) ≤
      (3 / 2 : ℝ) * Real.sqrt (D0 : ℝ) * Real.sqrt (∑ i, (x i - y i) ^ 2) := by
    let eqvT := Equiv.sumCompl (fun e : Link4D Nf ↦ e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf))
    rw [← Equiv.sum_comp eqvT, Fintype.sum_sum_type]
    have htr0 : (∑ t : { e : Link4D Nf // ¬ e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) },
        δ_f (eqvT (Sum.inr t))) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by
        dsimp only [δ_f, eqvT, Equiv.sumCompl_apply_inr]; exact dite_eq_right t.2
    rw [htr0, add_zero]
    let eqvS := Equiv.sumCompl (fun w : NonTreeLink4D Nc Nf ↦ fineBlock4D hNf w.1.1 ∈ S_0)
    have hnt_eq : (∑ w : NonTreeLink4D Nc Nf, δ_f (eqvT (Sum.inl w))) =
        ∑ u : NonTreeIn4D Nc Nf hNf S_0,
          (3 / 2 : ℝ) * ‖WithLp.toLp 2 (coordBlockSlice x (regNonTreeIndexEquiv hNf S_0 u)) -
            WithLp.toLp 2 (coordBlockSlice y (regNonTreeIndexEquiv hNf S_0 u))‖ := by
      rw [← Equiv.sum_comp eqvS, Fintype.sum_sum_type]
      have ho0 : (∑ v : NonTreeOut4D Nc Nf hNf S_0, δ_f (eqvT (Sum.inl (eqvS (Sum.inr v))))) =
          0 := Finset.sum_eq_zero fun v _ ↦ by
        dsimp only [δ_f, eqvT, eqvS, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
        rw [dite_eq_left v.1.2, dite_eq_right v.2]
      rw [ho0, add_zero]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp only [δ_f, eqvT, eqvS, Equiv.sumCompl_apply_inl]
      rw [dite_eq_left u.1.2, dite_eq_left u.2]
    rw [hnt_eq, ← Finset.mul_sum]
    have hcs := finset_cs_oscm (Finset.univ : Finset (NonTreeIn4D Nc Nf hNf S_0))
      (fun _ : NonTreeIn4D Nc Nf hNf S_0 ↦ (1 : ℝ))
      (fun u : NonTreeIn4D Nc Nf hNf S_0 ↦
        ‖WithLp.toLp 2 (coordBlockSlice x (regNonTreeIndexEquiv hNf S_0 u)) -
          WithLp.toLp 2 (coordBlockSlice y (regNonTreeIndexEquiv hNf S_0 u))‖)
      (fun _ _ ↦ zero_le_one) (fun _ _ ↦ norm_nonneg _)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one] at hcs
    have hcard_le : (Fintype.card (NonTreeIn4D Nc Nf hNf S_0) : ℝ) ≤ (D0 : ℝ) := by
      have hm1 : 1 ≤ blockFibreLieDim L :=
        le_trans (by norm_num : 1 ≤ 3) (three_le_finrank_lieTangent L)
      have hnat : Fintype.card (NonTreeIn4D Nc Nf hNf S_0) ≤ D0 :=
        Nat.le_mul_of_pos_right _ hm1
      exact_mod_cast hnat
    have hsum_norm : (∑ u : NonTreeIn4D Nc Nf hNf S_0,
        ‖WithLp.toLp 2 (coordBlockSlice x (regNonTreeIndexEquiv hNf S_0 u)) -
          WithLp.toLp 2 (coordBlockSlice y (regNonTreeIndexEquiv hNf S_0 u))‖ ^ 2) =
        ∑ i, (x i - y i) ^ 2 := by
      have hpt : ∀ u : NonTreeIn4D Nc Nf hNf S_0,
          ‖WithLp.toLp 2 (coordBlockSlice x (regNonTreeIndexEquiv hNf S_0 u)) -
            WithLp.toLp 2 (coordBlockSlice y (regNonTreeIndexEquiv hNf S_0 u))‖ ^ 2 =
          ∑ r : Fin (blockFibreLieDim L),
            (x (annulusCoordPairEquiv4D L hNf S_0 (u, r)) -
              y (annulusCoordPairEquiv4D L hNf S_0 (u, r))) ^ 2 := fun u ↦ by
        rw [EuclideanSpace.real_norm_sq_eq]
        rfl
      simp_rw [hpt]
      rw [← Fintype.sum_prod_type (fun p ↦
          (x (annulusCoordPairEquiv4D L hNf S_0 p) -
            y (annulusCoordPairEquiv4D L hNf S_0 p)) ^ 2),
        Equiv.sum_comp (annulusCoordPairEquiv4D L hNf S_0) (fun i ↦ (x i - y i) ^ 2)]
    rw [hsum_norm] at hcs
    have hm1 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hcard_le)
      (Real.sqrt_nonneg (∑ i, (x i - y i) ^ 2))
    linarith [mul_le_mul_of_nonneg_left (hcs.trans hm1) (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  have htr_le : ∀ M : Matrix (Fin L.repDim) (Fin L.repDim) ℂ,
      |(Matrix.trace M).re| ≤ sd * frobNorm M := fun M ↦ by
    have heq : (Matrix.trace M).re = frobInner 1 M := by
      unfold frobInner; rw [Matrix.conjTranspose_one, Matrix.one_mul]
    have hf1 : frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) = sd := by
      have hsq : frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) ^ 2 = (L.repDim : ℝ) := by
        rw [← frobInner_self_eq_frobNorm_sq]; unfold frobInner
        rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin,
          Complex.natCast_re]
      dsimp only [sd]; rw [← hsq, Real.sqrt_sq (frobNorm_nonneg _)]
    by_cases hM0 : M = 0
    · rw [hM0, frobNorm_zero, mul_zero]; simp
    · have hMp : 0 < frobNorm M := frobNorm_pos_iff.mpr hM0
      let t : ℝ := frobInner M 1 / frobNorm M ^ 2
      have hnn : 0 ≤ frobInner ((1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - t • M)
          ((1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - t • M) := by
        rw [frobInner_self_eq_frobNorm_sq]; positivity
      rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
        frobInner_smul_left, frobInner_smul_left, frobInner_smul_right, frobInner_smul_right,
        frobInner_symm 1 M, frobInner_self_eq_frobNorm_sq,
        frobInner_self_eq_frobNorm_sq, hf1] at hnn
      have hsimp : sd ^ 2 - t * frobInner M 1 - (t * frobInner M 1 - t * (t * frobNorm M ^ 2)) =
          sd ^ 2 - (frobInner M 1) ^ 2 / frobNorm M ^ 2 := by
        dsimp [t]; field_simp [hMp.ne']; ring
      rw [hsimp] at hnn
      have hmul := mul_nonneg hnn (sq_nonneg (frobNorm M))
      have hdiv : (sd ^ 2 - (frobInner M 1) ^ 2 / frobNorm M ^ 2) * frobNorm M ^ 2 =
          (sd * frobNorm M) ^ 2 - (frobInner M 1) ^ 2 := by
        field_simp [hMp.ne']
      rw [heq, frobInner_symm 1 M]
      have hsq : |frobInner M 1| ^ 2 ≤ (sd * frobNorm M) ^ 2 := by
        rw [sq_abs]; linarith
      nlinarith [abs_nonneg (frobInner M 1),
        mul_nonneg (Real.sqrt_nonneg (L.repDim : ℝ)) (frobNorm_nonneg M)]
  have hpl_pt : ∀ p : Plaquette4D Nf,
      |matrixPlaq L (plaquetteHolonomy4D U_x p) - matrixPlaq L (plaquetteHolonomy4D U_y p)| ≤
        sd * (δ_f (p.1, p.2.1.1) + δ_f (shiftSite4D p.1 p.2.1.1, p.2.1.2) +
          δ_f (shiftSite4D p.1 p.2.1.2, p.2.1.1) + δ_f (p.1, p.2.1.2)) := fun p ↦ by
    unfold matrixPlaq charPlaq carrierRangeRep ContUnitaryRep.char
    dsimp only
    rw [← Complex.sub_re, ← Matrix.trace_sub]
    refine (htr_le _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    unfold plaquetteHolonomy4D
    have hinv : ∀ e, frobNorm (((U_x e)⁻¹).1.1 - ((U_y e)⁻¹).1.1) =
        frobNorm ((U_x e).1.1 - (U_y e).1.1) := fun e ↦ by
      change frobNorm ((U_x e).1.1ᴴ - (U_y e).1.1ᴴ) = _
      rw [← Matrix.conjTranspose_sub, frobNorm_conjTranspose]
    have m1 := hfrob_sub_mul
      (U_x (p.1, p.2.1.1)) (U_y (p.1, p.2.1.1))
      (U_x (shiftSite4D p.1 p.2.1.1, p.2.1.2)) (U_y (shiftSite4D p.1 p.2.1.1, p.2.1.2))
    have m2 := hfrob_sub_mul
      (U_x (p.1, p.2.1.1) * U_x (shiftSite4D p.1 p.2.1.1, p.2.1.2))
      (U_y (p.1, p.2.1.1) * U_y (shiftSite4D p.1 p.2.1.1, p.2.1.2))
      (U_x (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹ (U_y (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹
    have m3 := hfrob_sub_mul
      (U_x (p.1, p.2.1.1) * U_x (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
        (U_x (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹)
      (U_y (p.1, p.2.1.1) * U_y (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
        (U_y (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹)
      (U_x (p.1, p.2.1.2))⁻¹ (U_y (p.1, p.2.1.2))⁻¹
    rw [hinv] at m2 m3
    linarith [hU_frob (p.1, p.2.1.1), hU_frob (shiftSite4D p.1 p.2.1.1, p.2.1.2),
      hU_frob (shiftSite4D p.1 p.2.1.2, p.2.1.1), hU_frob (p.1, p.2.1.2)]
  have h24_sum : (∑ p : Plaquette4D Nf,
        (δ_f (p.1, p.2.1.1) + δ_f (shiftSite4D p.1 p.2.1.1, p.2.1.2) +
          δ_f (shiftSite4D p.1 p.2.1.2, p.2.1.1) + δ_f (p.1, p.2.1.2))) ≤
      24 * ∑ e : Link4D Nf, δ_f e := by
    have hsh : ∀ (μ ν : Fin 4),
        (∑ s_f : Site4D Nf, δ_f (shiftSite4D s_f μ, ν)) =
          ∑ s_f : Site4D Nf, δ_f (s_f, ν) := fun μ ν ↦ by
      let eqv : Site4D Nf ≃ Site4D Nf :=
        { toFun := fun s_f ↦ shiftSite4D s_f μ
          invFun := fun s_f ↦ Function.update s_f μ (s_f μ - 1)
          left_inv := fun s_f ↦ by
            funext ρ; by_cases h : ρ = μ
            · subst h; simp [shiftSite4D]
            · simp [shiftSite4D, h]
          right_inv := fun s_f ↦ by
            funext ρ; by_cases h : ρ = μ
            · subst h; simp [shiftSite4D]
            · simp [shiftSite4D, h] }
      exact Equiv.sum_comp eqv (fun s_f ↦ δ_f (s_f, ν))
    have hax : ∀ μ : Fin 4, (∑ s_f : Site4D Nf, δ_f (s_f, μ)) ≤ ∑ e : Link4D Nf, δ_f e :=
      fun μ ↦ by
        rw [Fintype.sum_prod_type_right]
        exact Finset.single_le_sum (fun ν _ ↦ Finset.sum_nonneg fun s_f _ ↦ hδf_nn (s_f, ν))
          (Finset.mem_univ μ)
    rw [Fintype.sum_prod_type_right]
    have hpl : ∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        (∑ s_f : Site4D Nf, (δ_f (s_f, pq.1.1) + δ_f (shiftSite4D s_f pq.1.1, pq.1.2) +
          δ_f (shiftSite4D s_f pq.1.2, pq.1.1) + δ_f (s_f, pq.1.2))) ≤
          4 * ∑ e : Link4D Nf, δ_f e := fun pq ↦ by
      simp only [Finset.sum_add_distrib, hsh]
      linarith [hax pq.1.1, hax pq.1.2]
    have hc6 : Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } = 6 := by decide
    refine (Finset.sum_le_sum fun pq _ ↦ hpl pq).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, hc6, nsmul_eq_mul]; ring
  have hW_part : |(-β * ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
          plaquetteMinShellDist hNf z₀ p ≤ r_in + m ∧ r_in + m < plaquetteMaxShellDist hNf z₀ p),
        matrixPlaq L (plaquetteHolonomy4D U_x p)) -
      (-β * ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
          plaquetteMinShellDist hNf z₀ p ≤ r_in + m ∧ r_in + m < plaquetteMaxShellDist hNf z₀ p),
        matrixPlaq L (plaquetteHolonomy4D U_y p))| ≤
      (36 * sd * β * Real.sqrt (D0 : ℝ)) * Real.sqrt (∑ i, (x i - y i) ^ 2) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_neg, abs_of_nonneg hβ]
    have hs1 : |∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
          plaquetteMinShellDist hNf z₀ p ≤ r_in + m ∧ r_in + m < plaquetteMaxShellDist hNf z₀ p),
        (matrixPlaq L (plaquetteHolonomy4D U_x p) -
          matrixPlaq L (plaquetteHolonomy4D U_y p))| ≤
        sd * (24 * ∑ e : Link4D Nf, δ_f e) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun p _ ↦ hpl_pt p).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      exact (Finset.sum_le_univ_sum_of_nonneg fun p ↦
        add_nonneg (add_nonneg (add_nonneg (hδf_nn _) (hδf_nn _)) (hδf_nn _))
          (hδf_nn _)).trans h24_sum
    have hm1 := mul_le_mul_of_nonneg_left hs1 hβ
    have hm2 := mul_le_mul_of_nonneg_left hsum_δf (by positivity : 0 ≤ 24 * β * sd)
    linarith
  let Δ_w : Site4D Nc → ℝ := fun w ↦
    Real.sqrt ((9 / 4 : ℝ) *
      ∑ u ∈ Finset.univ.filter (fun u : NonTreeIn4D Nc Nf hNf S_0 ↦
          fineBlock4D hNf u.1.1.1 = w),
        ‖WithLp.toLp 2 (coordBlockSlice x (regNonTreeIndexEquiv hNf S_0 u)) -
          WithLp.toLp 2 (coordBlockSlice y (regNonTreeIndexEquiv hNf S_0 u))‖ ^ 2)
  have hΔ_nn : ∀ w, 0 ≤ Δ_w w := fun _ ↦ Real.sqrt_nonneg _
  have hΔ_link : ∀ (w : Site4D Nc) (e : Link4D Nf),
      fineBlock4D hNf e.1 = w → frobNorm ((U_x e).1.1 - (U_y e).1.1) ≤ Δ_w w := by
    intro w e hew
    refine (hU_frob e).trans ?_
    dsimp only [δ_f]
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [dite_eq_left he]
      by_cases hs : fineBlock4D hNf e.1 ∈ S_0
      · rw [dite_eq_left hs]
        let u0 : NonTreeIn4D Nc Nf hNf S_0 := ⟨⟨e, he⟩, hs⟩
        have hu_mem : u0 ∈ Finset.univ.filter (fun u : NonTreeIn4D Nc Nf hNf S_0 ↦
            fineBlock4D hNf u.1.1.1 = w) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hew⟩
        have hle_sq : ((3 / 2 : ℝ) *
              ‖WithLp.toLp 2 (coordBlockSlice x (regNonTreeIndexEquiv hNf S_0 u0)) -
                WithLp.toLp 2 (coordBlockSlice y (regNonTreeIndexEquiv hNf S_0 u0))‖) ^ 2 ≤
            (9 / 4 : ℝ) *
              ∑ u ∈ Finset.univ.filter (fun u : NonTreeIn4D Nc Nf hNf S_0 ↦
                  fineBlock4D hNf u.1.1.1 = w),
                ‖WithLp.toLp 2 (coordBlockSlice x (regNonTreeIndexEquiv hNf S_0 u)) -
                  WithLp.toLp 2 (coordBlockSlice y (regNonTreeIndexEquiv hNf S_0 u))‖ ^ 2 := by
          have h1 := Finset.single_le_sum (fun u _ ↦ sq_nonneg
            ‖WithLp.toLp 2 (coordBlockSlice x (regNonTreeIndexEquiv hNf S_0 u)) -
              WithLp.toLp 2 (coordBlockSlice y (regNonTreeIndexEquiv hNf S_0 u))‖) hu_mem
          nlinarith
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) * _)]
        exact Real.sqrt_le_sqrt hle_sq
      · rw [dite_eq_right hs]; exact hΔ_nn w
    · rw [dite_eq_right he]; exact hΔ_nn w
  have hK_pt : ∀ ℓ : Link4D Nc,
      |(-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_x ℓ
          (carrierOnto L (V ℓ)))) -
        (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_y ℓ
          (carrierOnto L (V ℓ))))| ≤
        20 * sd * |a| * (Δ_w ℓ.1 + Δ_w (shiftSite4D ℓ.1 ℓ.2)) := fun ℓ ↦ by
    refine stapledLinkKer_negLog_lip_le L hNf a ℓ
      (add_nonneg (hΔ_nn ℓ.1) (hΔ_nn (shiftSite4D ℓ.1 ℓ.2))) (fun e he ↦ ?_) _
    rcases he with he1 | he2
    · linarith [hΔ_link ℓ.1 e he1, hΔ_nn (shiftSite4D ℓ.1 ℓ.2)]
    · linarith [hΔ_link (shiftSite4D ℓ.1 ℓ.2) e he2, hΔ_nn ℓ.1]
  have hΔ_sum : (∑ w : Site4D Nc, Δ_w w ^ 2) = (9 / 4 : ℝ) * ∑ i, (x i - y i) ^ 2 := by
    have hsq_w : ∀ w : Site4D Nc, Δ_w w ^ 2 =
        (9 / 4 : ℝ) * ∑ u ∈ Finset.univ.filter (fun u : NonTreeIn4D Nc Nf hNf S_0 ↦
            fineBlock4D hNf u.1.1.1 = w),
          ‖WithLp.toLp 2 (coordBlockSlice x (regNonTreeIndexEquiv hNf S_0 u)) -
            WithLp.toLp 2 (coordBlockSlice y (regNonTreeIndexEquiv hNf S_0 u))‖ ^ 2 :=
      fun w ↦ Real.sq_sqrt (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    simp_rw [hsq_w, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
    have hpt : ∀ u : NonTreeIn4D Nc Nf hNf S_0,
        ‖WithLp.toLp 2 (coordBlockSlice x (regNonTreeIndexEquiv hNf S_0 u)) -
          WithLp.toLp 2 (coordBlockSlice y (regNonTreeIndexEquiv hNf S_0 u))‖ ^ 2 =
        ∑ r : Fin (blockFibreLieDim L),
          (x (annulusCoordPairEquiv4D L hNf S_0 (u, r)) -
            y (annulusCoordPairEquiv4D L hNf S_0 (u, r))) ^ 2 := fun u ↦ by
      rw [EuclideanSpace.real_norm_sq_eq]; rfl
    simp_rw [hpt]
    rw [← Fintype.sum_prod_type (fun p ↦
        (x (annulusCoordPairEquiv4D L hNf S_0 p) -
          y (annulusCoordPairEquiv4D L hNf S_0 p)) ^ 2),
      Equiv.sum_comp (annulusCoordPairEquiv4D L hNf S_0) (fun i ↦ (x i - y i) ^ 2)]
  have hsum_Δ : (∑ w : Site4D Nc, Δ_w w) ≤
      (3 / 2 : ℝ) * Real.sqrt (D0 : ℝ) * Real.sqrt (∑ i, (x i - y i) ^ 2) := by
    have hout0 : ∀ w : Site4D Nc, w ∉ S_0 → Δ_w w = 0 := fun w hw ↦ by
      dsimp only [Δ_w]
      have hemp : (Finset.univ.filter
          (fun u : NonTreeIn4D Nc Nf hNf S_0 ↦ fineBlock4D hNf u.1.1.1 = w)) = ∅ := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; intro heq; exact hw (heq ▸ u.2)
      rw [hemp]; simp
    have hfilt : (∑ w : Site4D Nc, Δ_w w) = ∑ w ∈ S_0, Δ_w w := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : Site4D Nc ↦ w ∈ S_0)]
      have h1 : Finset.univ.filter (fun w : Site4D Nc ↦ w ∈ S_0) = S_0 := by ext w; simp
      have h2 : (∑ w ∈ Finset.univ.filter (fun w : Site4D Nc ↦ ¬ w ∈ S_0), Δ_w w) = 0 :=
        Finset.sum_eq_zero fun w hw ↦ hout0 w (Finset.mem_filter.mp hw).2
      rw [h1, h2, add_zero]
    rw [hfilt]
    have hcs := finset_cs_oscm S_0 (fun _ ↦ (1 : ℝ)) Δ_w
      (fun _ _ ↦ zero_le_one) (fun w _ ↦ hΔ_nn w)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsq_sub : (∑ w ∈ S_0, Δ_w w ^ 2) ≤ (9 / 4 : ℝ) * ∑ i, (x i - y i) ^ 2 :=
      (Finset.sum_le_univ_sum_of_nonneg fun w ↦ sq_nonneg (Δ_w w)).trans_eq hΔ_sum
    have hcard_D0 : (S_0.card : ℝ) ≤ (D0 : ℝ) := by
      have hm1 : 1 ≤ blockFibreLieDim L :=
        le_trans (by norm_num : 1 ≤ 3) (three_le_finrank_lieTangent L)
      have hnat : S_0.card ≤ D0 := by
        unfold D0 annulusShellDim4D regBlockFibreDim
        rw [card_nonTreeIn4D_eq_fortyNine_mul]
        have h1 : S_0.card ≤ 49 * S_0.card := by omega
        exact le_trans h1 (Nat.le_mul_of_pos_right _ hm1)
      exact_mod_cast hnat
    have hm1 := mul_le_mul (Real.sqrt_le_sqrt hcard_D0) (Real.sqrt_le_sqrt hsq_sub)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h94 : Real.sqrt ((9 / 4 : ℝ) * ∑ i, (x i - y i) ^ 2) =
        (3 / 2 : ℝ) * Real.sqrt (∑ i, (x i - y i) ^ 2) := by
      have h : (9 / 4 : ℝ) * ∑ i, (x i - y i) ^ 2 =
          (3 / 2 : ℝ) ^ 2 * ∑ i, (x i - y i) ^ 2 := by ring
      rw [h, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [h94] at hm1
    linarith [hcs.trans hm1]
  have h8_sum : (∑ ℓ : Link4D Nc, (Δ_w ℓ.1 + Δ_w (shiftSite4D ℓ.1 ℓ.2))) =
      8 * ∑ w : Site4D Nc, Δ_w w := by
    have hc4 : Fintype.card (Fin 4) = 4 := by decide
    rw [Finset.sum_add_distrib, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    have hbij : ∀ μ : Fin 4,
        (∑ w : Site4D Nc, Δ_w (shiftSite4D w μ)) = ∑ w : Site4D Nc, Δ_w w := fun μ ↦ by
      let eqv : Site4D Nc ≃ Site4D Nc :=
        { toFun := fun w ↦ shiftSite4D w μ
          invFun := fun w ↦ Function.update w μ (w μ - 1)
          left_inv := fun w ↦ by
            funext ρ; by_cases h : ρ = μ
            · subst h; simp [shiftSite4D]
            · simp [shiftSite4D, h]
          right_inv := fun w ↦ by
            funext ρ; by_cases h : ρ = μ
            · subst h; simp [shiftSite4D]
            · simp [shiftSite4D, h] }
      exact Equiv.sum_comp eqv Δ_w
    simp_rw [hbij]
    simp only [Finset.sum_const, Finset.card_univ, hc4, nsmul_eq_mul]; ring
  have hK_part : |(-(∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
          coarseLinkMinShellDist z₀ ℓ ≤ r_in + m ∧ r_in + m < coarseLinkMaxShellDist z₀ ℓ),
        Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_x ℓ
          (carrierOnto L (V ℓ))))) -
      (-(∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
          coarseLinkMinShellDist z₀ ℓ ≤ r_in + m ∧ r_in + m < coarseLinkMaxShellDist z₀ ℓ),
        Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_y ℓ
          (carrierOnto L (V ℓ)))))| ≤
      (240 * sd * |a| * Real.sqrt (D0 : ℝ)) * Real.sqrt (∑ i, (x i - y i) ^ 2) := by
    have hneg_sum : (-(∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
            coarseLinkMinShellDist z₀ ℓ ≤ r_in + m ∧ r_in + m < coarseLinkMaxShellDist z₀ ℓ),
          Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_x ℓ
            (carrierOnto L (V ℓ))))) -
        (-(∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
            coarseLinkMinShellDist z₀ ℓ ≤ r_in + m ∧ r_in + m < coarseLinkMaxShellDist z₀ ℓ),
          Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_y ℓ
            (carrierOnto L (V ℓ))))) =
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
            coarseLinkMinShellDist z₀ ℓ ≤ r_in + m ∧ r_in + m < coarseLinkMaxShellDist z₀ ℓ),
          ((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_x ℓ
              (carrierOnto L (V ℓ)))) -
            (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_y ℓ
              (carrierOnto L (V ℓ))))) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [hneg_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun ℓ _ ↦ hK_pt ℓ).trans ?_)
    rw [← Finset.mul_sum]
    have hle_u : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
          coarseLinkMinShellDist z₀ ℓ ≤ r_in + m ∧ r_in + m < coarseLinkMaxShellDist z₀ ℓ),
        (Δ_w ℓ.1 + Δ_w (shiftSite4D ℓ.1 ℓ.2))) ≤ 8 * ∑ w : Site4D Nc, Δ_w w :=
      (Finset.sum_le_univ_sum_of_nonneg fun ℓ ↦ add_nonneg (hΔ_nn _) (hΔ_nn _)).trans_eq h8_sum
    have hm1 := mul_le_mul_of_nonneg_left hle_u (by positivity : 0 ≤ 20 * sd * |a|)
    have hm2 := mul_le_mul_of_nonneg_left hsum_Δ (by positivity : 0 ≤ 160 * sd * |a|)
    linarith
  have hsplit : annulusOuterPot L hNf z₀ r_in m a β W_bg_Λ W_out V x -
      annulusOuterPot L hNf z₀ r_in m a β W_bg_Λ W_out V y =
      ((-β * ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
            plaquetteMinShellDist hNf z₀ p ≤ r_in + m ∧
              r_in + m < plaquetteMaxShellDist hNf z₀ p),
          matrixPlaq L (plaquetteHolonomy4D U_x p)) -
        (-β * ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
            plaquetteMinShellDist hNf z₀ p ≤ r_in + m ∧
              r_in + m < plaquetteMaxShellDist hNf z₀ p),
          matrixPlaq L (plaquetteHolonomy4D U_y p))) +
      ((-(∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
            coarseLinkMinShellDist z₀ ℓ ≤ r_in + m ∧ r_in + m < coarseLinkMaxShellDist z₀ ℓ),
          Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_x ℓ
            (carrierOnto L (V ℓ))))) -
        (-(∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
            coarseLinkMinShellDist z₀ ℓ ≤ r_in + m ∧ r_in + m < coarseLinkMaxShellDist z₀ ℓ),
          Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_y ℓ
            (carrierOnto L (V ℓ)))))) := by
    unfold annulusOuterPot
    dsimp only [V_bg, U_x, U_y]
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans ((add_le_add hW_part hK_part).trans_eq (by dsimp [sd, D0]; ring))

private lemma annulusComponents_continuous_oscm
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (a β : ℝ)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in M) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in M) → G)
    (V : Link4D Nc → G)
    (hW_c : Continuous (regStapledChartNegLogDensity L hNf
      (concentricBlockAnnulus4D z₀ r_in M) a β W_bg_Λ W_out V)) :
    let D := annulusShellDim4D L hNf z₀ r_in M
    Continuous (annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) ∧
    Continuous (annulusInnerPot L hNf z₀ r_in M a β W_bg_Λ W_out V) ∧
    (∀ k < M, Continuous (fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      annulusLayerCoupling L hNf z₀ r_in M a β W_bg_Λ V k p.1 p.2)) := by
  intro D
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  have hs_c : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  have hcond_c : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      Continuous fun U : Link4D Nf → H ↦ condStepHol U y ν b := fun y ν b ↦ by
    cases b
    · exact continuous_const
    · exact continuous_apply (y, ν)
  have hfwd_c : ∀ (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      Continuous fun U : Link4D Nf → H ↦ fwdTransPath U z η σ := fun z η σ ↦ by
    unfold fwdTransPath
    exact (((hcond_c _ _ _).mul (hcond_c _ _ _)).mul (hcond_c _ _ _)).mul (hcond_c _ _ _)
  have hstap_c : ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      Continuous fun U : Link4D Nf → H ↦ stapledPathHolonomy U ℓ η σ := fun ℓ η σ ↦ by
    unfold stapledPathHolonomy longTwoStep
    exact ((hfwd_c _ η σ).mul ((continuous_apply (blockSite4D ℓ.1 η, ℓ.2)).mul
      (continuous_apply (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2)))).mul (hfwd_c _ η σ).inv
  have hgrp_vec_c : ∀ (V_bg : Link4D Nf → H),
      Continuous (blockFibreGroupField L Nc Nf V_bg) := fun V_bg ↦ by
    refine continuous_pi fun e ↦ ?_
    unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_eq_left he]
      exact continuous_const.mul ((continuous_expEucl H hCl).comp
        ((EuclideanSpace.equiv (Fin (blockFibreLieDim L)) ℝ).symm.continuous.comp
          (continuous_pi fun _ ↦ continuous_apply _)))
    · simp_rw [dite_eq_right he]; exact continuous_const
  have hker_link_c : ∀ (ℓ : Link4D Nc) (v₀ : H),
      Continuous (fun U : Link4D Nf → H ↦
        Real.log (stapledLinkKer H (matrixPlaq L) a U ℓ v₀)) := fun ℓ v₀ ↦ by
    have hact_c : Continuous (fun U : Link4D Nf → H ↦
        stapledLinkAct (matrixPlaq L) a U ℓ v₀) := by
      simp_rw [stapledLinkAct_def]
      exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
        continuous_finsetSum _ fun σ _ ↦
          hs_c.comp ((hstap_c ℓ η σ).inv.mul continuous_const))
    have hnorm_c : Continuous (fun U : Link4D Nf → H ↦
        stapledLinkNorm H (matrixPlaq L) a U ℓ) :=
      continuous_stapledLinkNorm H Nf Nc hs_c a ℓ
    have hker_c : Continuous (fun U : Link4D Nf → H ↦
        stapledLinkKer H (matrixPlaq L) a U ℓ v₀) := by
      unfold stapledLinkKer
      exact (Real.continuous_exp.comp hact_c).div hnorm_c fun U ↦
        (stapledLinkNorm_pos H hs_c a U ℓ).ne'
    exact hker_c.log fun U ↦ (stapledLinkKer_pos H hs_c a U ℓ v₀).ne'
  have hBout_c : Continuous (annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) := by
    unfold annulusOuterPot embedSingleShellVec
    set V_bg := nonTreeBgToGroupField L
      (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in M) W_bg_Λ W_out)
    have hU_c := (hgrp_vec_c V_bg).comp
      (embedRegChartVec_laws L hNf (annulusBlockShell4D z₀ r_in M 0)).1
    exact (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      hs_c.comp ((continuous_plaquetteHolonomy4D H p).comp hU_c))).sub
      (continuous_finsetSum _ fun ℓ _ ↦ (hker_link_c ℓ _).comp hU_c)
  let A_fn := annulusLayerCoupling L hNf z₀ r_in M a β W_bg_Λ V
  have hAdiff_c : ∀ k : ℕ,
      Continuous (fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        A_fn k p.1 p.2 - A_fn k 0 p.2) := fun k ↦ by
    set V_bg₁ := nonTreeBgToGroupField L
      (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in M) W_bg_Λ (fun _ ↦ 1))
    have hcancel : (fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
          A_fn k p.1 p.2 - A_fn k 0 p.2) =
        fun p ↦
          ((-β * ∑ q ∈ Finset.univ.filter (fun q : Plaquette4D Nf ↦
                plaquetteMaxShellDist hNf z₀ q = r_in + (M - k)),
              matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg₁
                (embedTwoShellVec L hNf z₀ r_in M k p.1 p.2)) q)) -
            (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
                coarseLinkMaxShellDist z₀ ℓ = r_in + (M - k)),
              Real.log (stapledLinkKer H (matrixPlaq L) a
                (blockFibreGroupField L Nc Nf V_bg₁
                  (embedTwoShellVec L hNf z₀ r_in M k p.1 p.2)) ℓ
                (carrierOnto L (V ℓ))))) -
          ((-β * ∑ q ∈ Finset.univ.filter (fun q : Plaquette4D Nf ↦
                plaquetteMaxShellDist hNf z₀ q = r_in + (M - k)),
              matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg₁
                (embedTwoShellVec L hNf z₀ r_in M k 0 p.2)) q)) -
            (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
                coarseLinkMaxShellDist z₀ ℓ = r_in + (M - k)),
              Real.log (stapledLinkKer H (matrixPlaq L) a
                (blockFibreGroupField L Nc Nf V_bg₁
                  (embedTwoShellVec L hNf z₀ r_in M k 0 p.2)) ℓ
                (carrierOnto L (V ℓ))))) := by
      funext p; dsimp only [A_fn, V_bg₁]; unfold annulusLayerCoupling; ring
    rw [hcancel]
    have hemb2_c : Continuous (fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        embedTwoShellVec L hNf z₀ r_in M k p.1 p.2) := by
      unfold embedTwoShellVec embedSingleShellVec
      exact ((embedRegChartVec_laws L hNf _).1.comp continuous_fst).add
        ((embedRegChartVec_laws L hNf _).1.comp continuous_snd)
    have hU1_c := (hgrp_vec_c V_bg₁).comp hemb2_c
    have h0_c : Continuous fun _ : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        (0 : Fin (D (k + 1)) → ℝ) := continuous_const
    have hU0_c := (hgrp_vec_c V_bg₁).comp (hemb2_c.comp (h0_c.prodMk continuous_snd))
    exact ((continuous_const.mul (continuous_finsetSum _ fun q _ ↦
        hs_c.comp ((continuous_plaquetteHolonomy4D H q).comp hU1_c))).sub
      (continuous_finsetSum _ fun ℓ _ ↦ (hker_link_c ℓ _).comp hU1_c)).sub
      ((continuous_const.mul (continuous_finsetSum _ fun q _ ↦
        hs_c.comp ((continuous_plaquetteHolonomy4D H q).comp hU0_c))).sub
      (continuous_finsetSum _ fun ℓ _ ↦ (hker_link_c ℓ _).comp hU0_c))
  have hAy0_c : ∀ (k : ℕ) (x₀ : Fin (D k) → ℝ),
      Continuous (fun y : Fin (D (k + 1)) → ℝ ↦ A_fn k y x₀) := fun k x₀ ↦ by
    have h : (fun y : Fin (D (k + 1)) → ℝ ↦ A_fn k y x₀) =
        fun y ↦ (A_fn k y x₀ - A_fn k 0 x₀) + A_fn k 0 x₀ := by funext y; ring
    rw [h]
    exact ((hAdiff_c k).comp (continuous_id.prodMk continuous_const)).add continuous_const
  let e := annulusChartEquivFlatDim L hNf z₀ r_in M
  have hFtot_c : Continuous (fun z : Fin (flatDim D M) → ℝ ↦
      regStapledChartNegLogDensity L hNf (concentricBlockAnnulus4D z₀ r_in M) a β W_bg_Λ W_out V
        (fun i ↦ z (e i))) :=
    hW_c.comp (continuous_pi fun i ↦ continuous_apply (e i))
  have hJin_c : Continuous (annulusInnerPot L hNf z₀ r_in M a β W_bg_Λ W_out V) := by
    cases M with
    | zero =>
        have h : annulusInnerPot L hNf z₀ r_in 0 a β W_bg_Λ W_out V =
            fun y : Fin (D 0) → ℝ ↦
              regStapledChartNegLogDensity L hNf (concentricBlockAnnulus4D z₀ r_in 0)
                  a β W_bg_Λ W_out V (fun i ↦ y (e i)) -
                annulusExtConst L hNf z₀ r_in 0 a β W_bg_Λ W_out V -
                annulusOuterPot L hNf z₀ r_in 0 a β W_bg_Λ W_out V y := by
          funext y
          have hlay := regStapledChartNegLogDensity_annulus_eq_flatLayered
            L hNf z₀ r_in 0 a β W_bg_Λ W_out V y
          dsimp only [flatHead, flatLayeredDensity] at hlay
          linarith
        rw [h]; exact (hFtot_c.sub continuous_const).sub hBout_c
    | succ m =>
        have h : annulusInnerPot L hNf z₀ r_in (m + 1) a β W_bg_Λ W_out V =
            fun y : Fin (D (m + 1)) → ℝ ↦
              regStapledChartNegLogDensity L hNf (concentricBlockAnnulus4D z₀ r_in (m + 1))
                  a β W_bg_Λ W_out V
                  (fun i ↦ Fin.append y (0 : Fin (flatDim D m) → ℝ) (e i)) -
                annulusExtConst L hNf z₀ r_in (m + 1) a β W_bg_Λ W_out V -
                A_fn m y (flatHead D m 0) -
                flatLayeredDensity D A_fn
                  (fun _ ↦ annulusOuterPot L hNf z₀ r_in (m + 1) a β W_bg_Λ W_out V) m 0 0 := by
          funext y
          have hlay := regStapledChartNegLogDensity_annulus_eq_flatLayered
            L hNf z₀ r_in (m + 1) a β W_bg_Λ W_out V
            (Fin.append y (0 : Fin (flatDim D m) → ℝ))
          dsimp only at hlay
          rw [flatHead_succ_append, flatLayeredDensity_succ_append] at hlay
          dsimp only [A_fn]; linarith
        rw [h]
        have happ_c : Continuous (fun y : Fin (D (m + 1)) → ℝ ↦
            Fin.append y (0 : Fin (flatDim D m) → ℝ)) :=
          (continuous_append_pair _ _).comp (continuous_id.prodMk continuous_const)
        exact (((hFtot_c.comp happ_c).sub continuous_const).sub
          (hAy0_c m (flatHead D m 0))).sub continuous_const
  have hFlat_M_c : Continuous (flatLayeredDensity D A_fn
      (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) M 0) := by
    have h : flatLayeredDensity D A_fn
          (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) M 0 =
        fun z : Fin (flatDim D M) → ℝ ↦
          regStapledChartNegLogDensity L hNf (concentricBlockAnnulus4D z₀ r_in M)
              a β W_bg_Λ W_out V (fun i ↦ z (e i)) -
            annulusExtConst L hNf z₀ r_in M a β W_bg_Λ W_out V -
            annulusInnerPot L hNf z₀ r_in M a β W_bg_Λ W_out V (flatHead D M z) := by
      funext z
      have hlay := regStapledChartNegLogDensity_annulus_eq_flatLayered
        L hNf z₀ r_in M a β W_bg_Λ W_out V z
      dsimp only [A_fn] at hlay ⊢; linarith
    rw [h]; exact (hFtot_c.sub continuous_const).sub (hJin_c.comp (continuous_flatHead D M))
  have hind : ∀ j : ℕ,
      Continuous (flatLayeredDensity D A_fn
        (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) j 0) →
      ∀ k < j, Continuous (fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        A_fn k p.1 p.2) := by
    intro j
    induction j with
    | zero => intro _ k hk; exact absurd hk (Nat.not_lt_zero k)
    | succ j ih =>
        intro hFj1
        have hslice_w : Continuous (fun w : Fin (flatDim D j) → ℝ ↦
            A_fn j 0 (flatHead D j w) +
              flatLayeredDensity D A_fn
                (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) j 0 w) := by
          have heq : (fun w : Fin (flatDim D j) → ℝ ↦
                A_fn j 0 (flatHead D j w) +
                  flatLayeredDensity D A_fn
                    (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) j 0 w) =
              fun w ↦ flatLayeredDensity D A_fn
                (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) (j + 1) 0
                (Fin.append (0 : Fin (D (j + 1)) → ℝ) w) := by
            funext w; exact (flatLayeredDensity_succ_append D A_fn _ j 0 0 w).symm
          rw [heq]
          exact hFj1.comp ((continuous_append_pair _ _).comp
            (continuous_const.prodMk continuous_id))
        have hAj0_c : Continuous (fun x : Fin (D j) → ℝ ↦ A_fn j 0 x) := by
          cases j with
          | zero =>
              have heq : (fun x : Fin (D 0) → ℝ ↦ A_fn 0 0 x) =
                  fun x ↦ (A_fn 0 0 (flatHead D 0 x) +
                    flatLayeredDensity D A_fn
                      (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) 0 0 x) -
                    annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V x := by
                funext x; dsimp only [flatHead, flatLayeredDensity]; ring
              rw [heq]; exact hslice_w.sub hBout_c
          | succ j' =>
              let emb : (Fin (D (j' + 1)) → ℝ) → (Fin (flatDim D (j' + 1)) → ℝ) :=
                fun x ↦ Fin.append x (0 : Fin (flatDim D j') → ℝ)
              have hemb_c : Continuous emb :=
                (continuous_append_pair _ _).comp (continuous_id.prodMk continuous_const)
              have heq : (fun x : Fin (D (j' + 1)) → ℝ ↦ A_fn (j' + 1) 0 x) =
                  fun x ↦ (A_fn (j' + 1) 0 (flatHead D (j' + 1) (emb x)) +
                    flatLayeredDensity D A_fn
                      (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V)
                      (j' + 1) 0 (emb x)) -
                    A_fn j' x (flatHead D j' 0) -
                    flatLayeredDensity D A_fn
                      (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) j' 0 0 := by
                funext x; dsimp only [emb]
                rw [flatHead_succ_append, flatLayeredDensity_succ_append]; ring
              rw [heq]
              exact ((hslice_w.comp hemb_c).sub (hAy0_c j' (flatHead D j' 0))).sub
                continuous_const
        have hAj_c : Continuous (fun p : (Fin (D (j + 1)) → ℝ) × (Fin (D j) → ℝ) ↦
            A_fn j p.1 p.2) := by
          have heq : (fun p : (Fin (D (j + 1)) → ℝ) × (Fin (D j) → ℝ) ↦ A_fn j p.1 p.2) =
              fun p ↦ (A_fn j p.1 p.2 - A_fn j 0 p.2) + A_fn j 0 p.2 := by funext p; ring
          rw [heq]; exact (hAdiff_c j).add (hAj0_c.comp continuous_snd)
        have hFj_c : Continuous (flatLayeredDensity D A_fn
            (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) j 0) := by
          have heq : flatLayeredDensity D A_fn
                (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) j 0 =
              fun w ↦ (A_fn j 0 (flatHead D j w) +
                flatLayeredDensity D A_fn
                  (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) j 0 w) -
                A_fn j 0 (flatHead D j w) := by funext w; ring
          rw [heq]; exact hslice_w.sub (hAj0_c.comp (continuous_flatHead D j))
        intro k hk
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
        · exact hAj_c
        · exact ih hFj_c k hlt
  exact ⟨hBout_c, hJin_c, hind M hFlat_M_c⟩

private lemma sub_middle_congr_oscm {a b₁ b₂ c : ℝ} (hb : b₁ = b₂) :
    a - b₁ - c = a - b₂ - c := by rw [hb]

private lemma cancel_extConst_midConvex_oscm {c u_mid v_mid u₁ v₁ u₂ v₂ d : ℝ}
    (h : c + u_mid + v_mid ≤ ((c + u₁ + v₁) + (c + u₂ + v₂)) / 2 - d) :
    u_mid + v_mid ≤ ((u₁ + v₁) + (u₂ + v₂)) / 2 - d := by
  linarith

private lemma flatLayeredDensity_congr_A_oscm {D : ℕ → ℕ}
    {A₁ A₂ : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    (B : ℝ → (Fin (D 0) → ℝ) → ℝ) (t : ℝ) :
    ∀ (j : ℕ), (∀ k < j, A₁ k = A₂ k) → ∀ z : Fin (flatDim D j) → ℝ,
      flatLayeredDensity D A₁ B j t z = flatLayeredDensity D A₂ B j t z
  | 0, _, _ => rfl
  | j + 1, hA, z => by
      change A₁ j _ _ + flatLayeredDensity D A₁ B j t (flatTail D j z) =
        A₂ j _ _ + flatLayeredDensity D A₂ B j t (flatTail D j z)
      rw [hA j (Nat.lt_succ_self j),
        flatLayeredDensity_congr_A_oscm B t j (fun k hk ↦ hA k (Nat.lt_succ_of_lt hk))]

private lemma annulusInnerPot_congr_V_oscm
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (n : ℕ) (a β : ℝ)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) → G)
    (W_out₁ W_out₀ : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) → G)
    (V₁ V₀ : Link4D Nc → G)
    (hV : ∀ ℓ : Link4D Nc, coarseLinkMaxShellDist z₀ ℓ ≤ n + 1 → V₁ ℓ = V₀ ℓ) :
    annulusInnerPot L hNf z₀ 0 (n + 1) a β W_bg_Λ W_out₁ V₁ =
      annulusInnerPot L hNf z₀ 0 (n + 1) a β W_bg_Λ W_out₀ V₀ := by
  funext y
  rw [annulusInnerPot_indep_of_W_out_at_zero L hNf z₀ (n + 1) a β W_bg_Λ W_out₁ W_out₀ V₁ y]
  unfold annulusInnerPot
  dsimp only
  refine sub_middle_congr_oscm (Finset.sum_congr rfl fun ℓ hℓ ↦ ?_)
  have hmx : coarseLinkMaxShellDist z₀ ℓ = 0 := (Finset.mem_filter.mp hℓ).2
  rw [hV ℓ (by omega)]

private lemma annulusLayerCoupling_congr_V_oscm
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (n : ℕ) (a β : ℝ)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) → G)
    (V₁ V₀ : Link4D Nc → G)
    (hV : ∀ ℓ : Link4D Nc, coarseLinkMaxShellDist z₀ ℓ ≤ n + 1 → V₁ ℓ = V₀ ℓ)
    {k : ℕ} (hk : k < n + 1) :
    annulusLayerCoupling L hNf z₀ 0 (n + 1) a β W_bg_Λ V₁ k =
      annulusLayerCoupling L hNf z₀ 0 (n + 1) a β W_bg_Λ V₀ k := by
  funext y x
  unfold annulusLayerCoupling
  dsimp only
  refine sub_middle_congr_oscm (Finset.sum_congr rfl fun ℓ hℓ ↦ ?_)
  have hmx : coarseLinkMaxShellDist z₀ ℓ = 0 + (n + 1 - k) := (Finset.mem_filter.mp hℓ).2
  rw [hV ℓ (by omega)]

/-- **`OSCM2` (`concentricBlockBall_twoCoarse_twoExteriors_lipschitzPickup_le`).**
    Two-coarse-field extension of Root 909 (`LPM1`) on
    `Λ_ann = concentricBlockAnnulus4D z₀ 0 (n + 1)`:
    (1) `canonicalCoarseBg` agrees identically on `NonTreeIn4D ... Λ_ann` whenever `V₁, V₀` agree on
        `coarseLinkMaxShellDist z₀ ℓ ≤ n + 2`;
    (2) whenever `V₁, V₀` agree on `coarseLinkMaxShellDist z₀ ℓ ≤ n + 1` and `(W_out₁, V₁)` and
        `(W_out₀, V₀)` satisfy their respective collar bounds, the centre-block `boxProbExpect` of
        any `L_G`-Lipschitz pickup differs between `(W_out₁, V₁)` and `(W_out₀, V₀)` by at most
        `L_G * chainSlopeConst κ ℓ_c lam n / κ`. -/
theorem concentricBlockBall_twoCoarse_twoExteriors_lipschitzPickup_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n : ℕ)
        (V₁ V₀ : Link4D Nc → G),
        ((∀ ℓ : Link4D Nc, coarseLinkMaxShellDist z₀ ℓ ≤ n + 2 → V₁ ℓ = V₀ ℓ) →
          (fun u : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) ↦
            canonicalCoarseBg hNf V₁ u.1) =
          (fun u : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) ↦
            canonicalCoarseBg hNf V₀ u.1)) ∧
        ∀ {a_ker β r_sf r_plaq r_align : ℝ}
          (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) → G)
          (W_out₁ W_out₀ : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 (n + 1)) → G),
          (∀ ℓ : Link4D Nc, coarseLinkMaxShellDist z₀ ℓ ≤ n + 1 → V₁ ℓ = V₀ ℓ) →
          0 < a_ker →
          a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
          0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
          Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
          2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
            sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
          2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
            cleanCollarPathRadius L →
          (∀ W_out ∈ ({W_out₁, W_out₀} : Set _),
            ∀ p : Plaquette4D Nf,
              fineBlock4D hNf p.1 ∈
                regCollarBlocks Nc 1 (concentricBlockAnnulus4D z₀ 0 (n + 1)) →
              frobNorm ((plaquetteHolonomy4D
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 (n + 1)) W_bg_Λ W_out)) p).1.1 - 1) ≤
                2 * r_plaq) →
          (∀ ℓ ∈ regActiveCoarseLinks Nc (concentricBlockAnnulus4D z₀ 0 (n + 1)),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 (n + 1)) W_bg_Λ W_out₁)) ℓ η σ)⁻¹ *
                carrierOnto L (V₁ ℓ)).1.1) - 1) ≤ 2 * r_align ∧
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 (n + 1)) W_bg_Λ W_out₀)) ℓ η σ)⁻¹ *
                carrierOnto L (V₀ ℓ)).1.1) - 1) ≤ 2 * r_align) →
          let Λ_ann := concentricBlockAnnulus4D z₀ 0 (n + 1)
          let D := annulusShellDim4D L hNf z₀ 0 (n + 1)
          let e := annulusChartEquivFlatDim L hNf z₀ 0 (n + 1)
          let κ := kappaStapledChart L a_ker β
          let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
          let lam := (72 * Real.sqrt (L.repDim : ℝ) * β +
            480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D 0 : ℝ)
          ∀ {G_in : (Fin (D (n + 1)) → ℝ) → ℝ} {L_G : ℝ},
            0 ≤ L_G →
            Continuous G_in →
            (∀ y y' : Fin (D (n + 1)) → ℝ, (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
              (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
              |G_in y - G_in y'| ≤
                L_G * Real.sqrt (∑ j : Fin (D (n + 1)), (y j - y' j) ^ 2)) →
            |boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
                (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₁ V₁)
                (fun x_Λ ↦ G_in (flatHead D (n + 1) (fun j ↦ x_Λ (e.symm j)))) -
              boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
                (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₀ V₀)
                (fun x_Λ ↦ G_in (flatHead D (n + 1) (fun j ↦ x_Λ (e.symm j))))| ≤
              L_G * chainSlopeConst κ ℓ_c lam n / κ := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hconv_thm⟩ :=
    regStapledChartNegLogDensity_collar_midpoint_strong_convex L
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ n V₁ V₀
  refine ⟨fun hV2 ↦ ?_, ?_⟩
  · funext u
    unfold canonicalCoarseBg
    dsimp only
    cases ((blockSiteEquiv hNf).symm u.1.1.1).2 u.1.1.2
    · rfl
    · dsimp only [Bool.cond_true]
      apply hV2
      have hfb : ((blockSiteEquiv hNf).symm u.1.1.1).1 = fineBlock4D hNf u.1.1.1 := rfl
      rw [hfb]
      have hu_mem := u.2
      simp only [concentricBlockAnnulus4D, Finset.mem_filter, Finset.mem_univ, true_and] at hu_mem
      have hsh : siteInfDist z₀ (shiftSite4D (fineBlock4D hNf u.1.1.1) u.1.1.2) ≤ n + 2 := by
        have h1 := siteInfDist_triangle z₀ (fineBlock4D hNf u.1.1.1)
          (shiftSite4D (fineBlock4D hNf u.1.1.1) u.1.1.2)
        have h2 := siteInfDist_shiftSite4D_le_one (fineBlock4D hNf u.1.1.1) u.1.1.2
        omega
      unfold coarseLinkMaxShellDist
      dsimp only
      omega
  · intro a_ker β r_sf r_plaq r_align W_bg_Λ W_out₁ W_out₀ hV1
      ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign_act
      Λ_ann D e κ ℓ_c lam
    have ha_nn : 0 ≤ a_ker * β := mul_nonneg ha_pos.le hβ
    have hlt : -r_sf < r_sf := by linarith
    obtain ⟨hκ_pos, hW1_c, hW1_sc⟩ := hconv_thm hNf Λ_ann W_bg_Λ W_out₁ V₁
      ha_pos ha_max hβ hrsf_pos.le hrplaq hralign hrm_le
      (hplaq_col W_out₁ (Set.mem_insert _ _))
      (fun ℓ hℓ η hη σ ↦ (halign_act ℓ hℓ η hη σ).1) hr_cap
    obtain ⟨_, hW0_c, hW0_sc⟩ := hconv_thm hNf Λ_ann W_bg_Λ W_out₀ V₀
      ha_pos ha_max hβ hrsf_pos.le hrplaq hralign hrm_le
      (hplaq_col W_out₀ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      (fun ℓ hℓ η hη σ ↦ (halign_act ℓ hℓ η hη σ).2) hr_cap
    obtain ⟨hB1_c, _, _⟩ := annulusComponents_continuous_oscm L hNf z₀ 0 (n + 1)
      (a_ker * β) β W_bg_Λ W_out₁ V₁ hW1_c
    obtain ⟨hB0_c, hJ0_c, hA_c⟩ := annulusComponents_continuous_oscm L hNf z₀ 0 (n + 1)
      (a_ker * β) β W_bg_Λ W_out₀ V₀ hW0_c
    set J := annulusInnerPot L hNf z₀ 0 (n + 1) (a_ker * β) β W_bg_Λ W_out₀ V₀
    set A := annulusLayerCoupling L hNf z₀ 0 (n + 1) (a_ker * β) β W_bg_Λ V₀
    set B₁ := annulusOuterPot L hNf z₀ 0 (n + 1) (a_ker * β) β W_bg_Λ W_out₁ V₁
    set B₀ := annulusOuterPot L hNf z₀ 0 (n + 1) (a_ker * β) β W_bg_Λ W_out₀ V₀
    have hJ1_eq : annulusInnerPot L hNf z₀ 0 (n + 1) (a_ker * β) β W_bg_Λ W_out₁ V₁ = J :=
      annulusInnerPot_congr_V_oscm L hNf z₀ n (a_ker * β) β W_bg_Λ W_out₁ W_out₀ V₁ V₀ hV1
    have hflat_eq_A : ∀ (B_fn : (Fin (D 0) → ℝ) → ℝ) (z : Fin (flatDim D (n + 1)) → ℝ),
        flatLayeredDensity D (annulusLayerCoupling L hNf z₀ 0 (n + 1) (a_ker * β) β W_bg_Λ V₁)
          (fun _ ↦ B_fn) (n + 1) 0 z =
        flatLayeredDensity D A (fun _ ↦ B_fn) (n + 1) 0 z :=
      fun B_fn z ↦ flatLayeredDensity_congr_A_oscm (fun _ ↦ B_fn) 0 (n + 1)
        (fun k hk ↦ annulusLayerCoupling_congr_V_oscm L hNf z₀ n (a_ker * β) β W_bg_Λ V₁ V₀ hV1 hk)
        z
    have hflat1 : FlatChainConvex D (-r_sf) r_sf κ A (fun _ ↦ B₁) 0 (n + 1) J := by
      intro z₁ z₂ hz₁ hz₂
      have h1 := hW1_sc (fun i ↦ z₁ (e i)) (fun i ↦ z₂ (e i))
        (fun i ↦ hz₁ (e i)) (fun i ↦ hz₂ (e i))
      have hmid_e : (fun i ↦ (z₁ (e i) + z₂ (e i)) / 2) =
          fun i ↦ ((fun j ↦ (z₁ j + z₂ j) / 2) (e i)) := rfl
      rw [hmid_e,
        regStapledChartNegLogDensity_annulus_eq_flatLayered L hNf z₀ 0 (n + 1) (a_ker * β) β
          W_bg_Λ W_out₁ V₁ (fun j ↦ (z₁ j + z₂ j) / 2),
        regStapledChartNegLogDensity_annulus_eq_flatLayered L hNf z₀ 0 (n + 1) (a_ker * β) β
          W_bg_Λ W_out₁ V₁ z₁,
        regStapledChartNegLogDensity_annulus_eq_flatLayered L hNf z₀ 0 (n + 1) (a_ker * β) β
          W_bg_Λ W_out₁ V₁ z₂] at h1
      have hnorm_e : (∑ i : Fin (regBlockFibreDim L hNf Λ_ann), (z₁ (e i) - z₂ (e i)) ^ 2) =
          ∑ j : Fin (flatDim D (n + 1)), (z₁ j - z₂ j) ^ 2 :=
        Equiv.sum_comp e (fun j ↦ (z₁ j - z₂ j) ^ 2)
      rw [hJ1_eq, hflat_eq_A B₁, hflat_eq_A B₁, hflat_eq_A B₁, hnorm_e] at h1
      exact cancel_extConst_midConvex_oscm h1
    have hflat0 : FlatChainConvex D (-r_sf) r_sf κ A (fun _ ↦ B₀) 0 (n + 1) J := by
      intro z₁ z₂ hz₁ hz₂
      have h1 := hW0_sc (fun i ↦ z₁ (e i)) (fun i ↦ z₂ (e i))
        (fun i ↦ hz₁ (e i)) (fun i ↦ hz₂ (e i))
      have hmid_e : (fun i ↦ (z₁ (e i) + z₂ (e i)) / 2) =
          fun i ↦ ((fun j ↦ (z₁ j + z₂ j) / 2) (e i)) := rfl
      rw [hmid_e,
        regStapledChartNegLogDensity_annulus_eq_flatLayered L hNf z₀ 0 (n + 1) (a_ker * β) β
          W_bg_Λ W_out₀ V₀ (fun j ↦ (z₁ j + z₂ j) / 2),
        regStapledChartNegLogDensity_annulus_eq_flatLayered L hNf z₀ 0 (n + 1) (a_ker * β) β
          W_bg_Λ W_out₀ V₀ z₁,
        regStapledChartNegLogDensity_annulus_eq_flatLayered L hNf z₀ 0 (n + 1) (a_ker * β) β
          W_bg_Λ W_out₀ V₀ z₂] at h1
      have hnorm_e : (∑ i : Fin (regBlockFibreDim L hNf Λ_ann), (z₁ (e i) - z₂ (e i)) ^ 2) =
          ∑ j : Fin (flatDim D (n + 1)), (z₁ j - z₂ j) ^ 2 :=
        Equiv.sum_comp e (fun j ↦ (z₁ j - z₂ j) ^ 2)
      rw [hnorm_e] at h1
      exact cancel_extConst_midConvex_oscm h1
    have hX : ∀ k < n + 1, ∀ y y' : Fin (D (k + 1)) → ℝ,
        (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) → (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
        ∀ x x' : Fin (D k) → ℝ,
        (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) →
        |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
          ℓ_c * Real.sqrt (∑ j, (y' j - y j) ^ 2) * Real.sqrt (∑ i, (x i - x' i) ^ 2) := by
      intro k hk y y' hy hy' x x' hx hx'
      refine annulusLayerCoupling_cleanCollar_crossLip_le L hNf z₀ 0 (n + 1)
        ha_nn hβ hralign W_bg_Λ V₀ hk (fun ℓ hmx η hη σ ↦ ?_) hcollar_cap y y' hy hy' x x' hx hx'
      have h1_in : ℓ.1 ∈ Λ_ann := by
        unfold coarseLinkMaxShellDist at hmx
        simp only [Λ_ann, concentricBlockAnnulus4D, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hact_mem : ℓ ∈ regActiveCoarseLinks Nc Λ_ann := by
        simp [regActiveCoarseLinks, h1_in]
      have hhol_eq : stapledPathHolonomy
            (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ (fun _ ↦ 1))) ℓ η σ =
          stapledPathHolonomy
            (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₀)) ℓ η σ :=
        stapledPathHolonomy_congr_pair hNf ℓ (fun e_f he ↦ by
          have hm_e : fineBlock4D hNf e_f.1 ∈ Λ_ann := by
            rcases he with h1 | h2
            · rwa [h1]
            · rw [h2]; unfold coarseLinkMaxShellDist at hmx
              simp only [Λ_ann, concentricBlockAnnulus4D, Finset.mem_filter, Finset.mem_univ,
                true_and]; omega
          unfold nonTreeBgToGroupField extendTreeOne patchNonTree
          by_cases hnt : e_f ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
          · rw [dite_eq_left hnt, dite_eq_left hnt]; dsimp only
            rw [dite_eq_left hm_e, dite_eq_left hm_e]
          · rw [dite_eq_right hnt, dite_eq_right hnt]) hη σ
      rw [hhol_eq]
      exact (halign_act ℓ hact_mem η hη σ).2
    have hB_diff : ∀ x y : Fin (D 0) → ℝ,
        (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
        |(B₁ x - B₀ x) - (B₁ y - B₀ y)| ≤
          lam * Real.sqrt (∑ i, (x i - y i) ^ 2) := fun x y hx hy ↦ by
      have hr16 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16 :=
        hrm_le.trans (hr_0_100.trans (by norm_num))
      have hb1 := annulusOuterPot_single_lip_le L hNf z₀ 0 (n + 1) (a := a_ker * β)
        hβ hr16 W_bg_Λ W_out₁ V₁ x y hx hy
      have hb0 := annulusOuterPot_single_lip_le L hNf z₀ 0 (n + 1) (a := a_ker * β)
        hβ hr16 W_bg_Λ W_out₀ V₀ x y hx hy
      rw [abs_of_nonneg ha_nn] at hb1 hb0
      have hord : (B₁ x - B₀ x) - (B₁ y - B₀ y) = (B₁ x - B₁ y) - (B₀ x - B₀ y) := by ring
      rw [hord]
      exact (abs_sub _ _).trans ((add_le_add hb1 hb0).trans_eq (by dsimp [lam]; ring))
    have hℓ_nn : 0 ≤ ℓ_c := by
      dsimp only [ℓ_c]; unfold annulusCleanCrossConst
      have hc := (cleanStapledKerCrossConst_pos L).le
      positivity
    have hlam_nn : 0 ≤ lam := by dsimp only [lam]; positivity
    intro G_in L_G hLG hG_c hG_lip
    have hφ_c : Continuous (fun x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ ↦
        G_in (flatHead D (n + 1) (fun j ↦ x_Λ (e.symm j)))) :=
      hG_c.comp ((continuous_flatHead D (n + 1)).comp
        (continuous_pi fun j ↦ continuous_apply (e.symm j)))
    have hrw1 := boxProbExpect_annulus_eq_flatLayered L hNf z₀ 0 (n + 1) hrsf_pos
      (a_ker * β) β W_bg_Λ W_out₁ V₁ hW1_c hφ_c
    have hrw0 := boxProbExpect_annulus_eq_flatLayered L hNf z₀ 0 (n + 1) hrsf_pos
      (a_ker * β) β W_bg_Λ W_out₀ V₀ hW0_c hφ_c
    dsimp only at hrw1 hrw0
    have hcomp_e : (fun z : Fin (flatDim D (n + 1)) → ℝ ↦
        G_in (flatHead D (n + 1) (fun j ↦ z (e (e.symm j))))) =
        fun z ↦ G_in (flatHead D (n + 1) z) := by
      funext z; congr 2; funext j; rw [e.apply_symm_apply]
    have hdens1_eq : (fun z : Fin (flatDim D (n + 1)) → ℝ ↦
          annulusInnerPot L hNf z₀ 0 (n + 1) (a_ker * β) β W_bg_Λ W_out₁ V₁
              (flatHead D (n + 1) z) +
            flatLayeredDensity D
              (annulusLayerCoupling L hNf z₀ 0 (n + 1) (a_ker * β) β W_bg_Λ V₁)
              (fun _ ↦ B₁) (n + 1) 0 z) =
        fun z ↦ J (flatHead D (n + 1) z) +
          flatLayeredDensity D A (fun _ ↦ B₁) (n + 1) 0 z := by
      funext z
      rw [hJ1_eq, hflat_eq_A B₁ z]
    rw [hdens1_eq, hcomp_e] at hrw1
    rw [hcomp_e] at hrw0
    rw [hrw1, hrw0]
    exact boxProbExpect_flatLayered_lipschitz_pickup_two_exteriors_of_full_flat
      hlt hκ_pos hℓ_nn hlam_nn hLG n hA_c hX hB0_c hB1_c hB_diff hflat0 hflat1 hJ0_c hG_c hG_lip

/-- **`OSCM2` (`concentricBlockBall_outerShellCondMean_mgf_and_betaFree_slope`).**
    On the concentric lattice ball `concentricBlockAnnulus4D z₀ 0 (n + 2)` (`n + 3` shells),
    the outer-shell-conditioned centre pickup mean `μ_in` has expectation equal to the full ball
    `boxProbExpect`, satisfies sub-Gaussian and Root-889 centred-square exponential moments under
    the `κ`-strongly midpoint-convex outermost-shell marginal, and for `0 < β` its Lipschitz slope
    `L_eff` is bounded by `L_G * (C_ℓ / C_κ)^2 * √(q_clean^n)` (free of `β`, `D 0`, and `r_sf`). -/
theorem concentricBlockBall_outerShellCondMean_mgf_and_betaFree_slope
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n : ℕ)
        {a_ker β r_sf r_plaq r_align : ℝ}
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 (n + 2)) → G)
        (W_out : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 (n + 2)) → G)
        (V : Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 < β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        (∀ p : Plaquette4D Nf,
          fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 (concentricBlockAnnulus4D z₀ 0 (n + 2)) →
          frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L (patchNonTree hNf
              (concentricBlockAnnulus4D z₀ 0 (n + 2)) W_bg_Λ W_out)) p).1.1 - 1) ≤
            2 * r_plaq) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc (concentricBlockAnnulus4D z₀ 0 (n + 2)),
          ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L (patchNonTree hNf
                (concentricBlockAnnulus4D z₀ 0 (n + 2)) W_bg_Λ W_out)) ℓ η σ)⁻¹ *
              carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        let Λ_ann := concentricBlockAnnulus4D z₀ 0 (n + 2)
        let D := annulusShellDim4D L hNf z₀ 0 (n + 2)
        let e := annulusChartEquivFlatDim L hNf z₀ 0 (n + 2)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let J := annulusInnerPot L hNf z₀ 0 (n + 2) (a_ker * β) β W_bg_Λ W_out V
        let A := annulusLayerCoupling L hNf z₀ 0 (n + 2) (a_ker * β) β W_bg_Λ V
        let B := annulusOuterPot L hNf z₀ 0 (n + 2) (a_ker * β) β W_bg_Λ W_out V
        let W_marg := outerShellMarginalNegLog D (-r_sf) r_sf A (fun _ ↦ B) 0 (n + 1) J
        ∀ {G_in : (Fin (D (n + 2)) → ℝ) → ℝ} {L_G : ℝ},
          0 ≤ L_G →
          Continuous G_in →
          (∀ y y' : Fin (D (n + 2)) → ℝ, (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
            (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
            |G_in y - G_in y'| ≤
              L_G * Real.sqrt (∑ j : Fin (D (n + 2)), (y j - y' j) ^ 2)) →
          let μ_in := outerShellCondMean D (-r_sf) r_sf A (n + 1) J G_in
          let L_eff := L_G * ℓ_c * chainSlopeConst κ ℓ_c 1 n / κ
          boxProbExpect (D 0) (-r_sf) r_sf W_marg μ_in =
            boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out V)
              (fun x_Λ ↦ G_in (flatHead D (n + 2) (fun j ↦ x_Λ (e.symm j)))) ∧
          L_eff ≤
            L_G *
              ((54 * Real.sqrt (L.repDim : ℝ) + 18 * cleanStapledKerCrossConst L * a_ker) /
                ((1 / 8 : ℝ) * sharpNonTreeCoercivityConst a_ker)) ^ 2 *
              Real.sqrt (annulusCleanContractionRatio L a_ker ^ n) ∧
          (∀ s : ℝ,
            boxProbExpect (D 0) (-r_sf) r_sf W_marg
                (fun x₀ ↦ Real.exp (s * (μ_in x₀ -
                  boxProbExpect (D 0) (-r_sf) r_sf W_marg μ_in))) ≤
              Real.exp (L_eff ^ 2 * s ^ 2 / κ)) ∧
          (∀ {u : ℝ}, 0 ≤ u → 8 * L_eff ^ 2 * u ≤ κ →
            boxProbExpect (D 0) (-r_sf) r_sf W_marg
                (fun x₀ ↦ Real.exp (u * (μ_in x₀ -
                  boxProbExpect (D 0) (-r_sf) r_sf W_marg μ_in) ^ 2)) ≤
              Real.exp (2 * u * (L_eff ^ 2 / κ))) := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hconv_thm⟩ :=
    regStapledChartNegLogDensity_collar_midpoint_strong_convex L
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ n a_ker β r_sf r_plaq r_align W_bg_Λ W_out V
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign_act
    Λ_ann D e κ ℓ_c J A B W_marg G_in L_G hLG hG_c hG_lip μ_in L_eff
  have ha_nn : 0 ≤ a_ker * β := mul_nonneg ha_pos.le hβ.le
  have hlt : -r_sf < r_sf := by linarith
  obtain ⟨hκ_pos, hW_c, hW_sc⟩ := hconv_thm hNf Λ_ann W_bg_Λ W_out V
    ha_pos ha_max hβ.le hrsf_pos.le hrplaq hralign hrm_le hplaq_col halign_act hr_cap
  obtain ⟨hB_c, hJ_c, hA_c⟩ := annulusComponents_continuous_oscm L hNf z₀ 0 (n + 2)
    (a_ker * β) β W_bg_Λ W_out V hW_c
  have hflat : FlatChainConvex D (-r_sf) r_sf κ A (fun _ ↦ B) 0 (n + 2) J := by
    intro z₁ z₂ hz₁ hz₂
    have h1 := hW_sc (fun i ↦ z₁ (e i)) (fun i ↦ z₂ (e i))
      (fun i ↦ hz₁ (e i)) (fun i ↦ hz₂ (e i))
    have hmid_e : (fun i ↦ (z₁ (e i) + z₂ (e i)) / 2) =
        fun i ↦ ((fun j ↦ (z₁ j + z₂ j) / 2) (e i)) := rfl
    rw [hmid_e,
      regStapledChartNegLogDensity_annulus_eq_flatLayered L hNf z₀ 0 (n + 2) (a_ker * β) β
        W_bg_Λ W_out V (fun j ↦ (z₁ j + z₂ j) / 2),
      regStapledChartNegLogDensity_annulus_eq_flatLayered L hNf z₀ 0 (n + 2) (a_ker * β) β
        W_bg_Λ W_out V z₁,
      regStapledChartNegLogDensity_annulus_eq_flatLayered L hNf z₀ 0 (n + 2) (a_ker * β) β
        W_bg_Λ W_out V z₂] at h1
    have hnorm_e : (∑ i : Fin (regBlockFibreDim L hNf Λ_ann), (z₁ (e i) - z₂ (e i)) ^ 2) =
        ∑ j : Fin (flatDim D (n + 2)), (z₁ j - z₂ j) ^ 2 :=
      Equiv.sum_comp e (fun j ↦ (z₁ j - z₂ j) ^ 2)
    rw [hnorm_e] at h1
    dsimp only [A, B, J] at h1 ⊢
    linarith
  have hX : ∀ k < n + 2, ∀ y y' : Fin (D (k + 1)) → ℝ,
      (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) → (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
      ∀ x x' : Fin (D k) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ_c * Real.sqrt (∑ j, (y' j - y j) ^ 2) * Real.sqrt (∑ i, (x i - x' i) ^ 2) := by
    intro k hk y y' hy hy' x x' hx hx'
    refine annulusLayerCoupling_cleanCollar_crossLip_le L hNf z₀ 0 (n + 2)
      ha_nn hβ.le hralign W_bg_Λ V hk (fun ℓ hmx η hη σ ↦ ?_) hcollar_cap y y' hy hy' x x' hx hx'
    have h1_in : ℓ.1 ∈ Λ_ann := by
      unfold coarseLinkMaxShellDist at hmx
      simp only [Λ_ann, concentricBlockAnnulus4D, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hact_mem : ℓ ∈ regActiveCoarseLinks Nc Λ_ann := by
      simp [regActiveCoarseLinks, h1_in]
    have hhol_eq : stapledPathHolonomy
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ (fun _ ↦ 1))) ℓ η σ =
        stapledPathHolonomy
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out)) ℓ η σ :=
      stapledPathHolonomy_congr_pair hNf ℓ (fun e_f he ↦ by
        have hm_e : fineBlock4D hNf e_f.1 ∈ Λ_ann := by
          rcases he with h1 | h2
          · rwa [h1]
          · rw [h2]; unfold coarseLinkMaxShellDist at hmx
            simp only [Λ_ann, concentricBlockAnnulus4D, Finset.mem_filter, Finset.mem_univ,
              true_and]; omega
        unfold nonTreeBgToGroupField extendTreeOne patchNonTree
        by_cases hnt : e_f ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
        · rw [dite_eq_left hnt, dite_eq_left hnt]; dsimp only
          rw [dite_eq_left hm_e, dite_eq_left hm_e]
        · rw [dite_eq_right hnt, dite_eq_right hnt]) hη σ
    rw [hhol_eq]
    exact halign_act ℓ hact_mem η hη σ
  have hℓ_nn : 0 ≤ ℓ_c := by
    dsimp only [ℓ_c]; unfold annulusCleanCrossConst
    have hc := (cleanStapledKerCrossConst_pos L).le
    positivity
  obtain ⟨_, _, _, hexp_eq⟩ :=
    outerShellCondMean_midConvex_and_expect_eq hlt hκ_pos (n + 1) hB_c hA_c hJ_c hG_c hflat
  obtain ⟨_, _, hmgf_sg, hmgf_sq⟩ :=
    outerShellCondMean_lipschitz_and_subgaussian_sq_mgf hlt hκ_pos hℓ_nn hLG n hB_c hA_c hX
      hJ_c hG_c hflat hG_lip
  have hφ_c : Continuous (fun x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ ↦
      G_in (flatHead D (n + 2) (fun j ↦ x_Λ (e.symm j)))) :=
    hG_c.comp ((continuous_flatHead D (n + 2)).comp
      (continuous_pi fun j ↦ continuous_apply (e.symm j)))
  have hrw := boxProbExpect_annulus_eq_flatLayered L hNf z₀ 0 (n + 2) hrsf_pos
    (a_ker * β) β W_bg_Λ W_out V hW_c hφ_c
  dsimp only at hrw
  have hcomp_e : (fun z : Fin (flatDim D (n + 2)) → ℝ ↦
      G_in (flatHead D (n + 2) (fun j ↦ z (e (e.symm j))))) =
      fun z ↦ G_in (flatHead D (n + 2) z) := by
    funext z; congr 2; funext j; rw [e.apply_symm_apply]
  rw [hcomp_e] at hrw
  have hslope_le : L_eff ≤
      L_G *
        ((54 * Real.sqrt (L.repDim : ℝ) + 18 * cleanStapledKerCrossConst L * a_ker) /
          ((1 / 8 : ℝ) * sharpNonTreeCoercivityConst a_ker)) ^ 2 *
        Real.sqrt (annulusCleanContractionRatio L a_ker ^ n) := by
    obtain ⟨_, _, hq_le⟩ := annulusCleanContractionRatio_beta_independent L ha_pos
    let Cℓ : ℝ := 54 * Real.sqrt (L.repDim : ℝ) + 18 * cleanStapledKerCrossConst L * a_ker
    let Cκ : ℝ := (1 / 8 : ℝ) * sharpNonTreeCoercivityConst a_ker
    have hc_a_pos : 0 < sharpNonTreeCoercivityConst a_ker :=
      lt_min (by norm_num) (div_pos ha_pos (by norm_num))
    have hCκ_pos : 0 < Cκ := by dsimp [Cκ]; positivity
    have hCℓ_nn : 0 ≤ Cℓ := by
      dsimp [Cℓ]; have hc := (cleanStapledKerCrossConst_pos L).le; positivity
    have hℓ_eq : ℓ_c = Cℓ * β := by
      dsimp [ℓ_c, Cℓ]; unfold annulusCleanCrossConst; ring
    have hkr_pos : 0 < killingRatio L / 48 := div_pos (killingRatio_pos L) (by norm_num)
    have hκ_ge : Cκ * β ≤ κ := by
      dsimp [κ, Cκ]; unfold kappaStapledChart; linarith
    have hCκβ_pos : 0 < Cκ * β := mul_pos hCκ_pos hβ
    have hrat_le : ℓ_c / κ ≤ Cℓ / Cκ := by
      have h1 : (Cℓ * β) / κ ≤ (Cℓ * β) / (Cκ * β) :=
        div_le_div_of_nonneg_left (mul_nonneg hCℓ_nn hβ.le) hCκβ_pos hκ_ge
      rw [hℓ_eq]
      refine h1.trans_eq ?_
      field_simp [hβ.ne', hCκ_pos.ne']
    have hrat_sq : (ℓ_c / κ) ^ 2 ≤ (Cℓ / Cκ) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hℓ_nn hκ_pos.le) hrat_le 2
    have hq_n : (ℓ_c ^ 2 / (ℓ_c ^ 2 + κ ^ 2)) ^ n ≤
        annulusCleanContractionRatio L a_ker ^ n :=
      pow_le_pow_left₀ (div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        (hq_le hβ.le) n
    have hL_rew : L_eff = L_G * (ℓ_c / κ) ^ 2 *
        Real.sqrt ((ℓ_c ^ 2 / (ℓ_c ^ 2 + κ ^ 2)) ^ n) := by
      dsimp [L_eff]; unfold chainSlopeConst; ring
    rw [hL_rew]
    have hm1 := mul_le_mul_of_nonneg_left hrat_sq hLG
    exact mul_le_mul hm1 (Real.sqrt_le_sqrt hq_n) (Real.sqrt_nonneg _) (by positivity)
  exact ⟨hexp_eq.trans hrw.symm, hslope_le, hmgf_sg, hmgf_sq⟩

/-!
## Section 3 (OSCM3): Exact Unitary Frobenius-Square Plaquette-Deficit Identity and Centre-Block
   Lipschitz / Square-MGF Bounds
-/

/-- **`OSCM3` (`unitary_plaqDeficit_eq_half_frobNorm_sub_one_sq`).**
    For every unitary matrix `U ∈ Matrix.unitaryGroup (Fin d) ℂ`, the trace deficit from the
    identity is identically `(1 / 2) * frobNorm (U.1 - 1) ^ 2`. -/
theorem unitary_plaqDeficit_eq_half_frobNorm_sub_one_sq {d : ℕ}
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (d : ℝ) - (Matrix.trace U.1).re = (1 / 2 : ℝ) * frobNorm (U.1 - 1) ^ 2 := by
  have h1 : frobNorm (U.1 - 1) ^ 2 = (Matrix.trace ((U.1 - 1)ᴴ * (U.1 - 1))).re := by
    rw [← frobInner_self_eq_frobNorm_sq]; rfl
  have huu : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hexp : (U.1 - 1)ᴴ * (U.1 - 1) = (1 : Matrix (Fin d) (Fin d) ℂ) + 1 - U.1ᴴ - U.1 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, huu, Matrix.mul_one, Matrix.one_mul]
    ext i j; simp; ring
  have htr_conj : (Matrix.trace U.1ᴴ).re = (Matrix.trace U.1).re := by
    unfold Matrix.trace Matrix.diag; simp
  have htr_one : (Matrix.trace (1 : Matrix (Fin d) (Fin d) ℂ)).re = (d : ℝ) := by
    rw [Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]
  have hrhs : (Matrix.trace ((U.1 - 1)ᴴ * (U.1 - 1))).re =
      2 * (d : ℝ) - 2 * (Matrix.trace U.1).re := by
    rw [hexp, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add,
      Complex.sub_re, Complex.sub_re, Complex.add_re, htr_conj, htr_one]
    ring
  linarith

/-- **`OSCM3` (`frobNorm_sub_frobNorm_le`).**
    Reverse triangle inequality for the Frobenius norm on `Matrix (Fin d) (Fin d) ℂ`. -/
theorem frobNorm_sub_frobNorm_le {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    |frobNorm A - frobNorm B| ≤ frobNorm (A - B) := by
  have hadd : ∀ (X Y : Matrix (Fin d) (Fin d) ℂ),
      frobNorm (X + Y) ≤ frobNorm X + frobNorm Y := fun X Y ↦ by
    have hcauchy : |frobInner X Y| ≤ frobNorm X * frobNorm Y := by
      by_cases hX0 : X = 0
      · rw [hX0, frobNorm_zero, zero_mul]; unfold frobInner; simp
      · have hXp : 0 < frobNorm X := frobNorm_pos_iff.mpr hX0
        let t : ℝ := frobInner X Y / frobNorm X ^ 2
        have hnn : 0 ≤ frobInner (Y - t • X) (Y - t • X) := by
          rw [frobInner_self_eq_frobNorm_sq]; positivity
        rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
          frobInner_smul_left, frobInner_smul_left, frobInner_smul_right, frobInner_smul_right,
          frobInner_symm Y X, frobInner_self_eq_frobNorm_sq,
          frobInner_self_eq_frobNorm_sq] at hnn
        have hsimp : frobNorm Y ^ 2 - t * frobInner X Y -
              (t * frobInner X Y - t * (t * frobNorm X ^ 2)) =
            frobNorm Y ^ 2 - (frobInner X Y) ^ 2 / frobNorm X ^ 2 := by
          dsimp [t]; field_simp [hXp.ne']; ring
        rw [hsimp] at hnn
        have hmul := mul_nonneg hnn (sq_nonneg (frobNorm X))
        have hdiv : (frobNorm Y ^ 2 - (frobInner X Y) ^ 2 / frobNorm X ^ 2) * frobNorm X ^ 2 =
            (frobNorm X * frobNorm Y) ^ 2 - (frobInner X Y) ^ 2 := by
          field_simp [hXp.ne']
        have hsq : |frobInner X Y| ^ 2 ≤ (frobNorm X * frobNorm Y) ^ 2 := by
          rw [sq_abs]; linarith
        nlinarith [abs_nonneg (frobInner X Y), mul_nonneg (frobNorm_nonneg X) (frobNorm_nonneg Y)]
    have hsq : frobNorm (X + Y) ^ 2 ≤ (frobNorm X + frobNorm Y) ^ 2 := by
      rw [← frobInner_self_eq_frobNorm_sq, frobInner_add_left, frobInner_add_right,
        frobInner_add_right, frobInner_symm Y X, frobInner_self_eq_frobNorm_sq,
        frobInner_self_eq_frobNorm_sq]
      linarith [(abs_le.mp hcauchy).2]
    nlinarith [frobNorm_nonneg (X + Y), frobNorm_nonneg X, frobNorm_nonneg Y]
  have h1 : frobNorm A ≤ frobNorm (A - B) + frobNorm B := by
    have heq : A = (A - B) + B := by abel
    conv_lhs => rw [heq]
    exact hadd (A - B) B
  have h2 : frobNorm B ≤ frobNorm (A - B) + frobNorm A := by
    have heq : B = -(A - B) + A := by abel
    have hneg : frobNorm (-(A - B)) = frobNorm (A - B) := by
      have hn : -(A - B) = (-1 : ℝ) • (A - B) := by ext i j; simp
      rw [hn, frobNorm_smul, abs_neg, abs_one, one_mul]
    conv_lhs => rw [heq]
    exact (hadd (-(A - B)) A).trans_eq (by rw [hneg])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma continuous_frobNorm_oscm {d : ℕ} :
    Continuous (frobNorm : Matrix (Fin d) (Fin d) ℂ → ℝ) := by
  have heq : (frobNorm : Matrix (Fin d) (Fin d) ℂ → ℝ) =
      fun M ↦ Real.sqrt ((Matrix.trace (Mᴴ * M)).re) := by
    funext M
    have hsq : frobNorm M ^ 2 = (Matrix.trace (Mᴴ * M)).re := by
      rw [← frobInner_self_eq_frobNorm_sq]; rfl
    rw [← hsq, Real.sqrt_sq (frobNorm_nonneg M)]
  rw [heq]
  have hct : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦ Mᴴ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
  have htr : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦ Matrix.trace M) :=
    continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp (continuous_apply i)
  exact Real.continuous_sqrt.comp
    (Complex.continuous_re.comp (htr.comp (hct.mul continuous_id)))

/-- **`OSCM3` (`centreBlock_plaquette_lipschitz_and_deficit_sq_mgf`).**
    On any chart region `Λ : Finset (Site4D Nc)` with `0 < r_sf` and
    `√(blockFibreLieDim L) * r_sf ≤ 1 / 16`, for every fine plaquette `p : Plaquette4D Nf`:
    (1) `g_p(y) := (1 / √2) * frobNorm ((plaquetteHolonomy4D U_y p).1.1 - 1)` is continuous and
        satisfies `g_p(y)^2 = (L.repDim : ℝ) - matrixPlaq L (plaquetteHolonomy4D U_y p)`;
    (2) `matrixPlaq L (plaquetteHolonomy4D U_y p)` is `(6 * √(L.repDim))`-Lipschitz and `g_p` is
        `(3 * √2)`-Lipschitz (`L^2 = 18`, independent of `d, β, r_sf, V_bg, Λ`);
    (3) under any `κ`-strongly midpoint-convex density `W` on `[-r_sf, r_sf]^{D_Λ}`, every
        plaquette deficit satisfies Root-889 (`LSQ3` & `LSQ5`) exponential moment bounds with zero
        box-radius factor. -/
theorem centreBlock_plaquette_lipschitz_and_deficit_sq_mgf
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc))
    (V_bg : Link4D Nf → carrierRange L)
    (p : Plaquette4D Nf)
    {r_sf : ℝ} (hrsf_pos : 0 < r_sf)
    (hr_sf : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16) :
    let D_Λ := regBlockFibreDim L hNf Λ
    let U_of : (Fin D_Λ → ℝ) → (Link4D Nf → carrierRange L) :=
      fun y ↦ blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ y)
    let def_p : (Fin D_Λ → ℝ) → ℝ :=
      fun y ↦ (L.repDim : ℝ) - matrixPlaq L (plaquetteHolonomy4D (U_of y) p)
    let g_p : (Fin D_Λ → ℝ) → ℝ :=
      fun y ↦ (1 / Real.sqrt 2) * frobNorm ((plaquetteHolonomy4D (U_of y) p).1.1 - 1)
    Continuous g_p ∧
    (∀ y : Fin D_Λ → ℝ, g_p y ^ 2 = def_p y) ∧
    (∀ y y' : Fin D_Λ → ℝ, (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
      (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
      |matrixPlaq L (plaquetteHolonomy4D (U_of y) p) -
          matrixPlaq L (plaquetteHolonomy4D (U_of y') p)| ≤
        (6 * Real.sqrt (L.repDim : ℝ)) * Real.sqrt (∑ j : Fin D_Λ, (y j - y' j) ^ 2) ∧
      |g_p y - g_p y'| ≤
        (3 * Real.sqrt 2) * Real.sqrt (∑ j : Fin D_Λ, (y j - y' j) ^ 2)) ∧
    (∀ {W : (Fin D_Λ → ℝ) → ℝ} {κ : ℝ},
      0 < κ → Continuous W → MidConvexOn D_Λ (-r_sf) r_sf W κ →
      (∀ {t : ℝ}, 0 ≤ t → 144 * t ≤ κ →
        boxProbExpect D_Λ (-r_sf) r_sf W (fun y ↦ Real.exp (t * def_p y)) ≤
          Real.exp (2 * t * boxProbExpect D_Λ (-r_sf) r_sf W def_p)) ∧
      (∀ {a₀ : ℝ}, 0 ≤ a₀ → 288 * a₀ ≤ κ →
        boxProbExpect D_Λ (-r_sf) r_sf W
            (fun y ↦ Real.exp (a₀ * |def_p y - boxProbExpect D_Λ (-r_sf) r_sf W def_p|)) ≤
          2 * Real.exp (54 * a₀ / κ +
            144 * a₀ ^ 2 * (boxProbExpect D_Λ (-r_sf) r_sf W g_p) ^ 2 / κ))) := by
  intro D_Λ U_of def_p g_p
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  have hU_c : Continuous U_of := by
    have hbf_c : Continuous (blockFibreGroupField L Nc Nf V_bg) := by
      refine continuous_pi fun e ↦ ?_
      unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · simp_rw [dite_eq_left he]
        exact continuous_const.mul ((continuous_expEucl H hCl).comp
          ((EuclideanSpace.equiv (Fin (blockFibreLieDim L)) ℝ).symm.continuous.comp
            (continuous_pi fun _ ↦ continuous_apply _)))
      · simp_rw [dite_eq_right he]; exact continuous_const
    exact hbf_c.comp (embedRegChartVec_laws L hNf Λ).1
  have hmat_c : Continuous (fun y : Fin D_Λ → ℝ ↦
      ((plaquetteHolonomy4D (U_of y) p).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) :=
    continuous_subtype_val.comp
      (continuous_subtype_val.comp ((continuous_plaquetteHolonomy4D H p).comp hU_c))
  have hgp_c : Continuous g_p :=
    continuous_const.mul (continuous_frobNorm_oscm.comp (hmat_c.sub continuous_const))
  have hgp_sq : ∀ y : Fin D_Λ → ℝ, g_p y ^ 2 = def_p y := fun y ↦ by
    dsimp only [g_p, def_p]
    unfold matrixPlaq charPlaq carrierRangeRep ContUnitaryRep.char
    dsimp only
    rw [unitary_plaqDeficit_eq_half_frobNorm_sub_one_sq (plaquetteHolonomy4D (U_of y) p).1,
      mul_pow, div_pow, one_pow, Real.sq_sqrt zero_le_two]
  have hunit_left : ∀ (U : Matrix.unitaryGroup (Fin L.repDim) ℂ)
      (M : Matrix (Fin L.repDim) (Fin L.repDim) ℂ),
      frobNorm (U.1 * M) = frobNorm M := fun U M ↦ by
    have hsq : frobNorm (U.1 * M) ^ 2 = frobNorm M ^ 2 := by
      have huu : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
      rw [← frobInner_self_eq_frobNorm_sq, ← frobInner_self_eq_frobNorm_sq]
      unfold frobInner
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (U.1ᴴ) U.1 M, huu, Matrix.one_mul]
    nlinarith [frobNorm_nonneg (U.1 * M), frobNorm_nonneg M]
  have hunit_right : ∀ (M : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
      (U : Matrix.unitaryGroup (Fin L.repDim) ℂ),
      frobNorm (M * U.1) = frobNorm M := fun M U ↦ by
    rw [← frobNorm_conjTranspose (M * U.1), Matrix.conjTranspose_mul,
      hunit_left ⟨U.1ᴴ, (U⁻¹).2⟩ Mᴴ, frobNorm_conjTranspose]
  have hfrob_sub_mul : ∀ (A₁ A₂ B₁ B₂ : carrierRange L),
      frobNorm ((A₁ * B₁).1.1 - (A₂ * B₂).1.1) ≤
        frobNorm (A₁.1.1 - A₂.1.1) + frobNorm (B₁.1.1 - B₂.1.1) := fun A₁ A₂ B₁ B₂ ↦ by
    have hid : (A₁ * B₁).1.1 - (A₂ * B₂).1.1 =
        (A₁.1.1 - A₂.1.1) * B₁.1.1 + A₂.1.1 * (B₁.1.1 - B₂.1.1) := by
      change A₁.1.1 * B₁.1.1 - A₂.1.1 * B₂.1.1 = _; noncomm_ring
    have htri := frobNorm_sub_frobNorm_le
      ((A₁.1.1 - A₂.1.1) * B₁.1.1 + A₂.1.1 * (B₁.1.1 - B₂.1.1))
      (A₂.1.1 * (B₁.1.1 - B₂.1.1))
    rw [add_sub_cancel_right] at htri
    have hle := (abs_le.mp htri).2
    rw [hid]
    linarith [hunit_right (A₁.1.1 - A₂.1.1) B₁.1, hunit_left A₂.1 (B₁.1.1 - B₂.1.1)]
  have hlip_both : ∀ y y' : Fin D_Λ → ℝ, (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
      (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
      |matrixPlaq L (plaquetteHolonomy4D (U_of y) p) -
          matrixPlaq L (plaquetteHolonomy4D (U_of y') p)| ≤
        (6 * Real.sqrt (L.repDim : ℝ)) * Real.sqrt (∑ j : Fin D_Λ, (y j - y' j) ^ 2) ∧
      |g_p y - g_p y'| ≤
        (3 * Real.sqrt 2) * Real.sqrt (∑ j : Fin D_Λ, (y j - y' j) ^ 2) := by
    intro y y' hy hy'
    let r_yy : ℝ := Real.sqrt (∑ j : Fin D_Λ, (y j - y' j) ^ 2)
    have hlink_le : ∀ e : Link4D Nf,
        frobNorm (((U_of y e).1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) -
          (U_of y' e).1.1) ≤ (3 / 2 : ℝ) * r_yy := fun e ↦ by
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · by_cases hs : fineBlock4D hNf e.1 ∈ Λ
        · dsimp only [U_of]
          unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
          rw [dite_eq_left he, dite_eq_left he,
            coordBlockSlice_embedRegChartVec_in L hNf Λ y ⟨e, he⟩ hs,
            coordBlockSlice_embedRegChartVec_in L hNf Λ y' ⟨e, he⟩ hs]
          let u : NonTreeIn4D Nc Nf hNf Λ := ⟨⟨e, he⟩, hs⟩
          have hm : ((V_bg e * expEucl H hCl
                (WithLp.toLp 2 (coordBlockSlice y (regNonTreeIndexEquiv hNf Λ u)))).1.1 -
              (V_bg e * expEucl H hCl
                (WithLp.toLp 2 (coordBlockSlice y' (regNonTreeIndexEquiv hNf Λ u)))).1.1) =
              (V_bg e).1.1 * ((expEucl H hCl
                (WithLp.toLp 2 (coordBlockSlice y (regNonTreeIndexEquiv hNf Λ u)))).1.1 -
              (expEucl H hCl
                (WithLp.toLp 2 (coordBlockSlice y' (regNonTreeIndexEquiv hNf Λ u)))).1.1) := by
            change (V_bg e).1.1 * _ - (V_bg e).1.1 * _ = _; rw [← Matrix.mul_sub]
          rw [hm, hunit_left (V_bg e).1]
          have h10 : ∀ {v : Fin D_Λ → ℝ}, (∀ i, v i ∈ Set.Icc (-r_sf) r_sf) →
              ‖WithLp.toLp 2 (coordBlockSlice v (regNonTreeIndexEquiv hNf Λ u))‖ ≤ 1 / 10 := by
            intro v hv
            have hsq : ‖WithLp.toLp 2 (coordBlockSlice v (regNonTreeIndexEquiv hNf Λ u))‖ ^ 2 ≤
                (Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
              refine (Finset.sum_le_sum (g := fun _ ↦ r_sf ^ 2) fun r _ ↦ ?_).trans_eq ?_
              · change (v (annulusCoordPairEquiv4D L hNf Λ (u, r))) ^ 2 ≤ r_sf ^ 2
                have b := hv (annulusCoordPairEquiv4D L hNf Λ (u, r))
                nlinarith [b.1, b.2, hrsf_pos.le]
              · simp [Finset.sum_const, nsmul_eq_mul]
            have habs := sq_le_sq.mp hsq
            rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at habs
            exact habs.trans (hr_sf.trans (by norm_num))
          have hbi := (expEucl_biLipschitz_tenth H hCl (h10 hy) (h10 hy')).2
          have hslice_le : ‖WithLp.toLp 2 (coordBlockSlice y (regNonTreeIndexEquiv hNf Λ u)) -
                WithLp.toLp 2 (coordBlockSlice y' (regNonTreeIndexEquiv hNf Λ u))‖ ≤ r_yy := by
            rw [← Real.sqrt_sq (norm_nonneg _)]
            refine Real.sqrt_le_sqrt ?_
            have hpt : ‖WithLp.toLp 2 (coordBlockSlice y (regNonTreeIndexEquiv hNf Λ u)) -
                  WithLp.toLp 2 (coordBlockSlice y' (regNonTreeIndexEquiv hNf Λ u))‖ ^ 2 =
                ∑ r : Fin (blockFibreLieDim L),
                  (y (annulusCoordPairEquiv4D L hNf Λ (u, r)) -
                    y' (annulusCoordPairEquiv4D L hNf Λ (u, r))) ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq]; rfl
            rw [hpt, ← Equiv.sum_comp (annulusCoordPairEquiv4D L hNf Λ)
              (fun j ↦ (y j - y' j) ^ 2), Fintype.sum_prod_type]
            exact Finset.single_le_sum
              (f := fun u' : NonTreeIn4D Nc Nf hNf Λ ↦
                ∑ r : Fin (blockFibreLieDim L),
                  (y (annulusCoordPairEquiv4D L hNf Λ (u', r)) -
                    y' (annulusCoordPairEquiv4D L hNf Λ (u', r))) ^ 2)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ u)
          exact hbi.trans (mul_le_mul_of_nonneg_left hslice_le (by norm_num))
        · dsimp only [U_of]
          rw [((embedRegChartVec_laws L hNf Λ).2.2.2.2.2 V_bg y e hs).2,
            ((embedRegChartVec_laws L hNf Λ).2.2.2.2.2 V_bg y' e hs).2,
            sub_self, frobNorm_zero]
          dsimp [r_yy]; positivity
      · dsimp only [U_of]
        unfold blockFibreGroupField blockFibreEuclField extendTreeZero
        rw [dite_eq_right he, dite_eq_right he, expEucl_zero, mul_one, sub_self, frobNorm_zero]
        dsimp [r_yy]; positivity
    have hplaq_frob : frobNorm ((plaquetteHolonomy4D (U_of y) p).1.1 -
          (plaquetteHolonomy4D (U_of y') p).1.1) ≤ 6 * r_yy := by
      unfold plaquetteHolonomy4D
      have hinv : ∀ e, frobNorm (((U_of y e)⁻¹).1.1 - ((U_of y' e)⁻¹).1.1) =
          frobNorm ((U_of y e).1.1 - (U_of y' e).1.1) := fun e ↦ by
        change frobNorm ((U_of y e).1.1ᴴ - (U_of y' e).1.1ᴴ) = _
        rw [← Matrix.conjTranspose_sub, frobNorm_conjTranspose]
      have m1 := hfrob_sub_mul
        (U_of y (p.1, p.2.1.1)) (U_of y' (p.1, p.2.1.1))
        (U_of y (shiftSite4D p.1 p.2.1.1, p.2.1.2)) (U_of y' (shiftSite4D p.1 p.2.1.1, p.2.1.2))
      have m2 := hfrob_sub_mul
        (U_of y (p.1, p.2.1.1) * U_of y (shiftSite4D p.1 p.2.1.1, p.2.1.2))
        (U_of y' (p.1, p.2.1.1) * U_of y' (shiftSite4D p.1 p.2.1.1, p.2.1.2))
        (U_of y (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹
        (U_of y' (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹
      have m3 := hfrob_sub_mul
        (U_of y (p.1, p.2.1.1) * U_of y (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
          (U_of y (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹)
        (U_of y' (p.1, p.2.1.1) * U_of y' (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
          (U_of y' (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹)
        (U_of y (p.1, p.2.1.2))⁻¹ (U_of y' (p.1, p.2.1.2))⁻¹
      rw [hinv] at m2 m3
      linarith [hlink_le (p.1, p.2.1.1), hlink_le (shiftSite4D p.1 p.2.1.1, p.2.1.2),
        hlink_le (shiftSite4D p.1 p.2.1.2, p.2.1.1), hlink_le (p.1, p.2.1.2)]
    refine ⟨?_, ?_⟩
    · unfold matrixPlaq charPlaq carrierRangeRep ContUnitaryRep.char
      dsimp only
      rw [← Complex.sub_re, ← Matrix.trace_sub]
      let M_diff := (plaquetteHolonomy4D (U_of y) p).1.1 -
        (plaquetteHolonomy4D (U_of y') p).1.1
      have htr_le : |(Matrix.trace M_diff).re| ≤
          Real.sqrt (L.repDim : ℝ) * frobNorm M_diff := by
        by_cases hM0 : M_diff = 0
        · rw [hM0, frobNorm_zero, mul_zero]; simp
        · have hMp : 0 < frobNorm M_diff := frobNorm_pos_iff.mpr hM0
          have hf1 : frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) ^ 2 =
              (L.repDim : ℝ) := by
            rw [← frobInner_self_eq_frobNorm_sq]; unfold frobInner
            rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin,
              Complex.natCast_re]
          let t : ℝ := frobInner M_diff 1 / frobNorm M_diff ^ 2
          have hnn : 0 ≤ frobInner ((1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - t • M_diff)
              ((1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - t • M_diff) := by
            rw [frobInner_self_eq_frobNorm_sq]; positivity
          rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
            frobInner_smul_left, frobInner_smul_left, frobInner_smul_right,
            frobInner_smul_right, frobInner_symm 1 M_diff, frobInner_self_eq_frobNorm_sq,
            frobInner_self_eq_frobNorm_sq, hf1] at hnn
          have hsimp : (L.repDim : ℝ) - t * frobInner M_diff 1 -
                (t * frobInner M_diff 1 - t * (t * frobNorm M_diff ^ 2)) =
              (L.repDim : ℝ) - (frobInner M_diff 1) ^ 2 / frobNorm M_diff ^ 2 := by
            dsimp [t]; field_simp [hMp.ne']; ring
          rw [hsimp] at hnn
          have hmul := mul_nonneg hnn (sq_nonneg (frobNorm M_diff))
          have hdiv : ((L.repDim : ℝ) - (frobInner M_diff 1) ^ 2 / frobNorm M_diff ^ 2) *
                frobNorm M_diff ^ 2 =
              (Real.sqrt (L.repDim : ℝ) * frobNorm M_diff) ^ 2 - (frobInner M_diff 1) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; field_simp [hMp.ne']
          have heq : (Matrix.trace M_diff).re = frobInner M_diff 1 := by
            rw [frobInner_symm M_diff 1]; unfold frobInner
            rw [Matrix.conjTranspose_one, Matrix.one_mul]
          rw [heq]
          have hsq : |frobInner M_diff 1| ^ 2 ≤
              (Real.sqrt (L.repDim : ℝ) * frobNorm M_diff) ^ 2 := by
            rw [sq_abs]; linarith
          nlinarith [abs_nonneg (frobInner M_diff 1),
            mul_nonneg (Real.sqrt_nonneg (L.repDim : ℝ)) (frobNorm_nonneg M_diff)]
      refine htr_le.trans ?_
      have hm := mul_le_mul_of_nonneg_left hplaq_frob (Real.sqrt_nonneg (L.repDim : ℝ))
      linarith
    · dsimp only [g_p]
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2)]
      have hsub : ((plaquetteHolonomy4D (U_of y) p).1.1 - 1) -
            ((plaquetteHolonomy4D (U_of y') p).1.1 - 1) =
          (plaquetteHolonomy4D (U_of y) p).1.1 - (plaquetteHolonomy4D (U_of y') p).1.1 := by
        abel
      have hrev := frobNorm_sub_frobNorm_le
        ((plaquetteHolonomy4D (U_of y) p).1.1 - 1)
        ((plaquetteHolonomy4D (U_of y') p).1.1 - 1)
      rw [hsub] at hrev
      have hm := mul_le_mul_of_nonneg_left (hrev.trans hplaq_frob)
        (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2)
      have h6_sqrt2 : (1 / Real.sqrt 2) * (6 * r_yy) = (3 * Real.sqrt 2) * r_yy := by
        have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
        field_simp [hs2_ne]
        rw [Real.sq_sqrt zero_le_two]
        ring
      linarith
  refine ⟨hgp_c, hgp_sq, hlip_both, fun {W} {κ} hκ hW hW_sc ↦ ?_⟩
  have hlt : -r_sf < r_sf := by linarith
  have hL_nn : (0 : ℝ) ≤ 3 * Real.sqrt 2 := by positivity
  have hL_sq : (3 * Real.sqrt 2) ^ 2 = 18 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hdef_eq : (fun y : Fin D_Λ → ℝ ↦ g_p y ^ 2) = def_p := funext hgp_sq
  refine ⟨fun {t} ht htκ ↦ ?_, fun {a₀} ha₀ ha₀κ ↦ ?_⟩
  · have h3 := boxProbExpect_exp_sq_le_exp_two_mul_secondMoment hlt hκ hL_nn hW hgp_c hW_sc
      (fun y y' hy hy' ↦ (hlip_both y y' hy hy').2) ht (by rw [hL_sq]; linarith)
    simpa only [hdef_eq, hgp_sq] using h3
  · have h5 := boxProbExpect_exp_abs_sq_sub_secondMoment_le hlt hκ hL_nn hW hgp_c hW_sc
      (fun y y' hy hy' ↦ (hlip_both y y' hy hy').2) ha₀ (by rw [hL_sq]; linarith)
    rw [hL_sq] at h5
    have hexp_rew : 3 * a₀ * (18 / κ) +
          8 * a₀ ^ 2 * (boxProbExpect D_Λ (-r_sf) r_sf W g_p) ^ 2 * (18 / κ) =
        54 * a₀ / κ +
          144 * a₀ ^ 2 * (boxProbExpect D_Λ (-r_sf) r_sf W g_p) ^ 2 / κ := by
      ring
    rw [hexp_rew] at h5
    simpa only [hdef_eq, hgp_sq] using h5

/-!
## Section 4 (OSCM4): Stride-(n + 9) Pairwise-Disjoint 3-Collar Shell Groups and Joint
   Bad-Cell Product Weight
-/

/-- **`OSCM4` (`strideShellGroup4D`).**
    `k`-th concentric annular shell group of thickness `n + 2` (`n + 1` shell steps) at stride
    `n + 9` around `z₀`: `concentricBlockAnnulus4D z₀ (k * (n + 9)) (n + 1)`. -/
def strideShellGroup4D {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (n k : ℕ) : Finset (Site4D Nc) :=
  concentricBlockAnnulus4D z₀ (k * (n + 9)) (n + 1)

/-- **`OSCM4` (`strideShellGroup4D_collar3_lt_next_hole`).**
    Every coarse block `w` in the `3`-block collar of `strideShellGroup4D z₀ n k` satisfies
    `siteInfDist z₀ w + 2 < (k + 1) * (n + 9)` (strictly inside the inner hole of group `k + 1`
    with a `2`-block margin to spare). -/
theorem strideShellGroup4D_collar3_lt_next_hole
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (n k : ℕ) {w : Site4D Nc}
    (hw : w ∈ regCollarBlocks Nc 3 (strideShellGroup4D z₀ n k)) :
    siteInfDist z₀ w + 2 < (k + 1) * (n + 9) := by
  obtain ⟨_, z, hz, hwz⟩ := Finset.mem_filter.mp hw
  simp only [strideShellGroup4D, concentricBlockAnnulus4D, Finset.mem_filter, Finset.mem_univ,
    true_and] at hz
  have hzw : siteInfDist z w ≤ 3 := by rwa [siteInfDist_symm]
  have htri := siteInfDist_triangle z₀ z w
  have hmul : (k + 1) * (n + 9) = k * (n + 9) + (n + 9) := Nat.succ_mul k (n + 9)
  omega

/-- **`OSCM4` (`pairwiseDisjoint_regCollar3_strideShellGroup4D`).**
    The `3`-block collars `regCollarBlocks Nc 3 (strideShellGroup4D z₀ n k)` are pairwise disjoint
    across all `k : ℕ`. -/
theorem pairwiseDisjoint_regCollar3_strideShellGroup4D
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (n : ℕ) {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (regCollarBlocks Nc 3 (strideShellGroup4D z₀ n k₁))
      (regCollarBlocks Nc 3 (strideShellGroup4D z₀ n k₂)) := by
  have hlt_disj : ∀ {a b : ℕ}, a < b →
      Disjoint (regCollarBlocks Nc 3 (strideShellGroup4D z₀ n a))
        (regCollarBlocks Nc 3 (strideShellGroup4D z₀ n b)) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro w hwa hwb
    obtain ⟨_, za, hza, hwza⟩ := Finset.mem_filter.mp hwa
    obtain ⟨_, zb, hzb, hwzb⟩ := Finset.mem_filter.mp hwb
    simp only [strideShellGroup4D, concentricBlockAnnulus4D, Finset.mem_filter, Finset.mem_univ,
      true_and] at hza hzb
    have hzaw : siteInfDist za w ≤ 3 := by rwa [siteInfDist_symm]
    have htria := siteInfDist_triangle z₀ za w
    have htrib := siteInfDist_triangle z₀ w zb
    have hmul1 : (a + 1) * (n + 9) = a * (n + 9) + (n + 9) := Nat.succ_mul a (n + 9)
    have hmul2 : (a + 1) * (n + 9) ≤ b * (n + 9) := Nat.mul_le_mul_right (n + 9) hab
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_disj hlt
  · exact (hlt_disj hgt).symm

/-- **`OSCM4` (`strideShellGroups_iterTowerExpect4D_jointBad_pow_le`).**
    Across `K` concentric stride-`(n + 9)` shell groups whose `3`-block collars have cardinality
    at most `V_grp`, the one-step `iterTowerExpect4D` weight that **every** group's `3`-block
    collar simultaneously contains a Root-852 bad cell is at most
    `((V_grp : ℝ) * (C_bad * Real.exp (-c_bad * β₀))) ^ K`, free of `|Nc|`. -/
theorem strideShellGroups_iterTowerExpect4D_jointBad_pow_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker δ_f δ_w : ℝ} (ha : 0 < a_ker) (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (h512 : 512 * δ_f ≤ δ_w) :
    ∃ C_bad c_bad : ℝ, 0 < C_bad ∧ 0 < c_bad ∧
      ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (n' : Fin 4 → ℕ),
        (∀ μ, Nc μ = 2 * n' μ) →
        ∀ {β₀ : ℝ}, 1 ≤ β₀ →
        ∀ (z₀ : Site4D Nc) (n K V_grp : ℕ),
          (∀ i : Fin K,
            (regCollarBlocks Nc 3 (strideShellGroup4D z₀ n i.1)).card ≤ V_grp) →
          iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc 1
              ({ tr : ScaleTower4D G Nc 1 |
                ∀ i : Fin K, ∃ z ∈ regCollarBlocks Nc 3 (strideShellGroup4D z₀ n i.1),
                  tr ∈ cellBadStepEvent L (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl)
                    δ_f δ_w z }.indicator fun _ ↦ (1 : ℝ)) ≤
            ((V_grp : ℝ) * (C_bad * Real.exp (-c_bad * β₀))) ^ K := by
  obtain ⟨C_bad, c_bad, hCb, hcb, hdisj_pow⟩ :=
    disjointRegionGroups_iterTowerExpect4D_jointBad_pow_le L ha hδf hδw h512
  refine ⟨C_bad, c_bad, hCb, hcb,
    fun Nc _ n' hn' {β₀} hβ1 z₀ n K V_grp hcard ↦ ?_⟩
  exact hdisj_pow Nc n' hn' hβ1
    (fun i : Fin K ↦ regCollarBlocks Nc 3 (strideShellGroup4D z₀ n i.1))
    (fun i j hij ↦ pairwiseDisjoint_regCollar3_strideShellGroup4D z₀ n (Fin.val_ne_of_ne hij))
    hcard

end

end Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
