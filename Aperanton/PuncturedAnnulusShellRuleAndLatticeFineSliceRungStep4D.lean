/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
import Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
import Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
import Aperanton.ExponentialCoupledLayerFadingAndInhomSchurIncrement4D

/-!
# Shell Rule for Concentric Ring Groups with Frozen Holes and 5-Shell Lattice Fine-Slice Rung Step

## What this file proves

* **Section 1 (PASR1)**:
  `puncturedAnnulus4D`, `puncturedShell4D`, `puncturedShellDim4D`, `embedSubRegionChartVec`,
  `embedPuncturedShellVec`, `embedPuncturedToFullBg`, `embedPuncturedToFullOut`,
  `regStapledChartNegLogDensity_punctured_eq_full_embed`, `puncturedChartEquivFlatDim`,
  `puncturedExtConst`, `puncturedInnerPot`, `puncturedLayerCoupling`, `puncturedOuterPot`,
  `regStapledChartNegLogDensity_punctured_eq_flatLayered`,
  `boxProbExpect_punctured_eq_flatLayered`, `puncturedLayerCoupling_cleanActive_crossLip_le`,
  and `puncturedOuterPot_twoExteriors_lip_le`.
  Restricting the regional chart negative log-density onto a concentric ring group minus an
  arbitrary frozen hole set agrees identically with zero-extending hole coordinates into the full
  ring group, preserving the exact 2-shell flat-layered decomposition and linear clean-active
  cross-Lipschitz constant uniformly over arbitrary frozen settings inside the holes.
* **Section 2 (PASR2)**:
  `puncturedBlockAnnulus_boxProbExpect_fading_and_ratio`.
  Across any concentric ring group with frozen holes whose active 1-collar is clean, varying the
  outer exterior settings while keeping the inner cavity and frozen holes fixed shifts any bounded
  innermost-shell pickup and preserves the two-sided nonnegative pickup ratio at the damping-free
  contraction rate.
* **Section 3 (PASR3)**:
  `fiveShellWindow_integratedFineSlice_coarse_expLayerCross`,
  `two_mul_siteInfDist_halfSite4D_le_add_one`, `latticeDoubledShell_fiveWindow_containment`,
  `coarseChartGroupField4D`, `stapledLinkKer_negLog_fineCoarse_mixedDiff_le`, and
  `regStapledFineSlice_coarse_expLayerCross`.
  Generalizes the integrated fine-slice rung regularity step to 5-fine-shell coupling windows
  {2 * k, 2 * k + 1, 2 * k + 2, 2 * k + 3, 2 * k + 4}, proves doubled-torus 5-shell containment
  for every super-coarse link in shell k, proves partition-function cancellation in the
  fine-coarse mixed second difference of the stapled link kernel, and feeds the regional lattice
  fine-slice negative log-density into the rung-to-rung exponential cross-regularity step.

## Domain of the theorems

 Sections 1 and 2 hold for all compact connected simple Lie groups on doubled 4D tori across
arbitrary inner radii, shell counts, and frozen hole sets (including holes that empty individual
shells). In Section 3, `fiveShellWindow_integratedFineSlice_coarse_expLayerCross` holds for all
continuous midpoint-convex box densities (2 * M_c + 4 <= M_f), and its lattice instantiation
holds across all three-level doubled 4D tori (2 <= r_in_c).
GRADE AT ENTRY (2026-12-08, the desk; root 940; the text read has the digest
1363214970 341218).

WHAT IT BINDS. The chart side of one block step of a compact connected simple Lie group on a
doubled 4D torus: the regional chart negative log density regStapledChartNegLogDensity of a
region of coarse blocks (the density of stapledBlockKer * wilsonBoltzmann4D in the tree gauge
and the Lie chart, at a background, an outside and a coarse field), the box mean boxProbExpect
and the box free energy boxFreeEnergy on the chart box [-r_sf, r_sf]^D, the concentric ring
groups of root 913 and their shells, and the layer statements of root 925 (MidConvexOn,
ExpLayerCrossLipOn).

WHAT IT PROVES.
(1) PASR1 (puncturedAnnulus4D, puncturedShell4D, puncturedShellDim4D,
    embedSubRegionChartVec, embedPuncturedShellVec, embedPuncturedToFullBg,
    embedPuncturedToFullOut, regStapledChartNegLogDensity_punctured_eq_full_embed,
    puncturedChartEquivFlatDim, puncturedExtConst, puncturedInnerPot,
    puncturedLayerCoupling, puncturedOuterPot,
    regStapledChartNegLogDensity_punctured_eq_flatLayered,
    boxProbExpect_punctured_eq_flatLayered,
    puncturedLayerCoupling_cleanActive_crossLip_le, puncturedOuterPot_twoExteriors_lip_le):
    THE RING GROUP WITH FROZEN HOLES. For a ring group minus an arbitrary set H of blocks, the
    chart density of the punctured region is the chart density of the full ring group at the
    hole coordinates 0, with the holes' values carried in the background and the outside; it
    has the two-shell layered form (a constant of the outside, an inner potential, a coupling
    of consecutive shells, an outer potential), and its box mean is the layered box mean. The
    coupling of the shells k + 1 and k has a mixed second difference at most
    annulusCleanCrossConst times the two displacements, asked the alignment of the stapled
    paths only at the coarse links with both ends in the ring minus H, for every setting of
    the frozen holes. The outer potential at two outsides that agree on the ring group has a
    difference that is Lipschitz with the constant (72 sqrt(d) beta + 480 sqrt(d) |a|) times
    the square root of the outer shell's dimension.
(2) PASR2 (puncturedBlockAnnulus_boxProbExpect_fading_and_ratio): there is a radius r_0 in
    (0, 1/100], below the Haar chart radius, such that for every ring group of n + 1 shells
    minus H, 0 < a_ker <= 1 / (10^17 d^2), beta >= 0, the three radii under r_0 and the
    library's caps, two outsides that agree up to the outer shell, and at both of them every
    plaquette of the 1-collar within 2 r_plaq of the unit and every stapled path of an active
    coarse link within 2 r_align of the coarse value: a continuous pickup of the innermost
    shell bounded by BG on the chart box has box means that differ by at most
    2 BG (e^(2 Omega_n) - 1), and a nonnegative one keeps the ratio e^(2 Omega_n), with
    Omega_n = chainSlopeConst kappa l_c lam n * (sqrt(D (n + 1)) * 2 r_sf).
(3) PASR3 (fiveShellWindow_integratedFineSlice_coarse_expLayerCross,
    two_mul_siteInfDist_halfSite4D_le_add_one, latticeDoubledShell_fiveWindow_containment,
    coarseChartGroupField4D, stapledLinkKer_negLog_fineCoarse_mixedDiff_le,
    regStapledFineSlice_coarse_expLayerCross): THE INTEGRATED FINE SLICE. On boxes: for a
    continuous W_fine(u, y) that is midpoint convex with the modulus kappa_f in u and has the
    layer cross bound in u at every y of the coarse box, whose dependence on the coarse shell
    k is carried by the five fine shells 2 k to 2 k + 4 with a Lipschitz constant L_ker, and
    whose direct coarse mixed difference is at most m_dir rho_f^(2 (I - J - 1)): the box free
    energy y -> F_slice(y) has the layer cross bound on the coarse shells with the constant
    m_dir + 2 L_ker^2 / (rho_f^2 sqrt(1 - gamma_f^2) kappa_f) and the rate rho_f^2 < 1. On
    the lattice: the links of a coarse shell k of a ring group of the next level lie in the
    five fine shells; the mixed second difference of the logarithm of the stapled link kernel
    in a fine and a coarse displacement is bounded with the partition function cancelled; and
    for the fine regional chart density over a ring group of the next level (with frozen
    holes at both levels, inner radius at least 2), FROM its midpoint convexity and its layer
    cross bound at every coarse chart value of the box: the integrated fine slice is
    continuous and has the layer cross bound on the coarse shells with the constant
    2 (60 |a|)^2 / (rho_f^2 sqrt(1 - gamma_f^2) kappa_f) and the rate rho_f^2 < 1.

HOW IT MEETS THE OTHER ROOTS. Part (a) of the rung theorem (the proof line's 16.37 (ii) and
the finish line page's S3): the rung below the finest integrates against the integrated fine
slice, and (3) gives that slice the cross bound between coarse shells that root 925's chain
asks; (1) and (2) are the shell rule of root 921 for a ring whose bad cells are frozen
holes, the form 16.36 (a) asks at wide footprints.

ITS STRENGTH. (2) is on the chart box: it bounds box means of the chart density at two
outsides under the clean-collar and alignment conditions; the passage to the one-rung mean of
the links (the weight of the chart event and of the holes) is not in this module. The
lattice statement of (3) takes two hypotheses: the midpoint convexity with a modulus kappa_f
and the layer cross bound of the fine chart density, at every coarse chart value of the box;
its conclusion is the cross bound of the integrated slice, and the convexity of the
integrated slice in the coarse variable is not a statement of the module.

THE DOMAIN OF ITS THEOREMS. (1), (2): every compact connected simple Lie group with its
matrix carrier, every doubled 4D torus, every centre, inner radius, number of shells and
hole set (holes may empty a shell). The box statement of (3): continuous box densities with
2 M_c + 4 <= M_f. Its lattice statement: three levels of doubled 4D tori, inner radius of
the coarse ring group at least 2, sqrt(dim) r_sf <= 1/10 and sqrt(dim) r_sc <= 1/10.

THE CONTROL WORKS: the false claim (the dimension of the shell 0 of the ring group of SU(2)
with every block frozen is 1; by the module's definitions it is 0) is rejected with a type
mismatch at the claim, LEAN_RC=1.

Every one of the twenty-four names of the module's header is a declaration of the module.
-/

set_option autoImplicit false

namespace Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D Aperanton.LieExpHaarJacobian4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.NestedBoxTowerAndOneStepVarianceContraction4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D
open Aperanton.LayerChainNonnegativePickupRatioTwoExteriors4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.StapledKernelCrossLipschitzAndTopLevelCondFluctFading4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D hiding flatLayerProj
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.ExponentialCoupledLayerFadingAndInhomSchurIncrement4D

noncomputable section

private lemma dite_pos_pasr {α : Type*} {P : Prop} [Decidable P] (h : P)
    (f : P → α) (g : ¬ P → α) : (if hp : P then f hp else g hp) = f h := by
  simp only [h, ↓reduceDIte]

private lemma dite_neg_pasr {α : Type*} {P : Prop} [Decidable P] (h : ¬ P)
    (f : P → α) (g : ¬ P → α) : (if hp : P then f hp else g hp) = g h := by
  simp only [h, ↓reduceDIte]

private lemma ite_pos_pasr {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  simp only [h, ↓reduceIte]

private lemma ite_neg_pasr {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by
  simp only [h, ↓reduceIte]

private lemma finset_sum_mul_le_sqrt_mul_sqrt_pasr {ι : Type*} (s : Finset ι)
    (f g : ι → ℝ) (_hf : ∀ i ∈ s, 0 ≤ f i) (_hg : ∀ i ∈ s, 0 ≤ g i) :
    ∑ i ∈ s, f i * g i ≤
      Real.sqrt (∑ i ∈ s, (f i) ^ 2) * Real.sqrt (∑ i ∈ s, (g i) ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ sq_nonneg (f i))]
  refine Real.le_sqrt_of_sq_le ?_
  exact Finset.sum_mul_sq_le_sq_mul_sq s f g

private lemma flatLayerProj_zero_pos_pasr (D : ℕ → ℕ) {k : ℕ} (hk : k = 0)
    (z : Fin (flatDim D 0) → ℝ) :
    flatLayerProj D 0 k z = fun i ↦ z (Fin.cast (congrArg D hk) i) := by
  dsimp only [flatLayerProj]; exact dite_pos_pasr hk _ _

private lemma flatLayerProj_succ_pos_pasr (D : ℕ → ℕ) (M : ℕ) {k : ℕ} (hk : k = M + 1)
    (z : Fin (flatDim D (M + 1)) → ℝ) :
    flatLayerProj D (M + 1) k z =
      fun i ↦ flatHead D (M + 1) z (Fin.cast (congrArg D hk) i) := by
  dsimp only [flatLayerProj]; exact dite_pos_pasr hk _ _

private lemma flatLayerProj_succ_neg_pasr (D : ℕ → ℕ) (M : ℕ) {k : ℕ} (hk : k ≠ M + 1)
    (z : Fin (flatDim D (M + 1)) → ℝ) :
    flatLayerProj D (M + 1) k z = flatLayerProj D M k (flatTail D M z) := by
  dsimp only [flatLayerProj]; exact dite_neg_pasr hk _ _

private lemma cleanCollarPathRadius_props_pasr
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    0 < cleanCollarPathRadius L ∧ cleanCollarPathRadius L ≤ 1 / 128 := by
  let g_rad : ℝ := min (cleanCollarChartRadius L / 2)
    (Classical.choose (exists_ball_subset_exp_lieTangent
      (carrierRange L) (isClosed_carrierRange L)) / 2)
  have hdef : cleanCollarPathRadius L = g_rad ^ 2 / (32 * Real.sqrt (L.repDim : ℝ)) := rfl
  have hr_b := cleanCollarChartRadius_pos L
  have hδ₀ := (Classical.choose_spec (exists_ball_subset_exp_lieTangent
    (carrierRange L) (isClosed_carrierRange L))).1
  have hrb_1024 : cleanCollarChartRadius L ≤ 1 / 1024 := by
    unfold cleanCollarChartRadius
    have hm_nn : (0 : ℝ) ≤ (blockFibreLieDim L : ℝ) := Nat.cast_nonneg _
    rw [div_le_iff₀ (by linarith)]
    have hmin : min (Classical.choose (negLog_haarExpJacobian_midpoint_convex L)) (1 / 512) ≤
        1 / 512 := min_le_right _ _
    linarith
  have hgp : 0 < g_rad := lt_min (by positivity) (by positivity)
  have hgp_le : g_rad ≤ 1 / 2048 := (min_le_left _ _).trans (by linarith)
  have hd_pos : 0 < L.repDim := lt_of_lt_of_le zero_lt_two L.hrepDim
  have hd1 : (1 : ℝ) ≤ Real.sqrt (L.repDim : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast hd_pos
  rw [hdef]
  refine ⟨div_pos (pow_pos hgp 2) (by positivity), ?_⟩
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 32 * Real.sqrt (L.repDim : ℝ))]
  have hsq : g_rad ^ 2 ≤ (1 / 2048 : ℝ) ^ 2 := pow_le_pow_left₀ hgp.le hgp_le 2
  nlinarith

private lemma torusCoordDist_self_pasr (M : ℕ) (u : ZMod M) :
    torusCoordDist M u u = 0 := by
  unfold torusCoordDist; simp

private lemma torusCoordDist_symm_pasr (M : ℕ) (u v : ZMod M) :
    torusCoordDist M u v = torusCoordDist M v u :=
  min_comm _ _

private lemma torusCoordDist_triangle_pasr {M : ℕ} [NeZero M] (a b c : ZMod M) :
    torusCoordDist M a c ≤ torusCoordDist M a b + torusCoordDist M b c := by
  have hadd_le : ∀ x y : ZMod M, (x + y).val ≤ x.val + y.val := fun x y ↦ by
    rw [ZMod.val_add]; exact Nat.mod_le _ _
  have hsub_le : ∀ x y : ZMod M, min (x - y).val (y - x).val ≤ x.val + y.val := fun x y ↦ by
    have hx : x.val < M := ZMod.val_lt x
    have hy : y.val < M := ZMod.val_lt y
    rcases le_total y.val x.val with hle | hle
    · refine (min_le_left _ _).trans ?_
      have hcast : x - y = ((x.val - y.val : ℕ) : ZMod M) := by
        rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [hcast, ZMod.val_natCast_of_lt (by omega)]; omega
    · refine (min_le_right _ _).trans ?_
      have hcast : y - x = ((y.val - x.val : ℕ) : ZMod M) := by
        rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [hcast, ZMod.val_natCast_of_lt (by omega)]; omega
  unfold torusCoordDist
  rcases min_cases (a - b).val (b - a).val with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases min_cases (b - c).val (c - b).val with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rw [h1, h2]
  · refine (min_le_left _ _).trans ?_
    have heq : a - c = (a - b) + (b - c) := by ring
    rw [heq]; exact hadd_le _ _
  · have heq1 : a - c = (a - b) - (c - b) := by ring
    have heq2 : c - a = (c - b) - (a - b) := by ring
    rw [heq1, heq2]; exact hsub_le (a - b) (c - b)
  · have heq1 : a - c = (b - c) - (b - a) := by ring
    have heq2 : c - a = (b - a) - (b - c) := by ring
    rw [heq1, heq2, min_comm]; exact hsub_le (b - a) (b - c)
  · refine (min_le_right _ _).trans ?_
    have heq : c - a = (c - b) + (b - a) := by ring
    rw [heq, add_comm]; exact hadd_le _ _

/-!
## Section 1 (PASR1): Zero-Hole-Coordinate Restriction and 2-Shell Flat-Layered Rule on
   Punctured Ring Groups
-/

/-- Concentric coarse-block ring group `concentricBlockAnnulus4D z₀ r_in n` punctured by a frozen
    hole set `H : Finset (Site4D Nc)`. -/
def puncturedAnnulus4D {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc)) : Finset (Site4D Nc) :=
  concentricBlockAnnulus4D z₀ r_in n \ H

/-- Shell `k` (`0` outermost, `n` innermost) of `puncturedAnnulus4D z₀ r_in n H`. -/
def puncturedShell4D {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc)) (k : ℕ) : Finset (Site4D Nc) :=
  annulusBlockShell4D z₀ r_in n k \ H

/-- Euclidean Lie-chart dimension of punctured shell `k`. -/
abbrev puncturedShellDim4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc)) (k : ℕ) : ℕ :=
  regBlockFibreDim L hNf (puncturedShell4D z₀ r_in n H k)

private def puncturedOuterShells4D {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc)) (j : ℕ) : Finset (Site4D Nc) :=
  annulusOuterShells4D z₀ r_in n j \ H

private lemma puncturedOuterShells4D_zero {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc)) :
    puncturedOuterShells4D z₀ r_in n H 0 = puncturedShell4D z₀ r_in n H 0 := by
  ext w
  simp [puncturedOuterShells4D, puncturedShell4D, annulusOuterShells4D]

private lemma puncturedShell_disjoint {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc)) {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (puncturedShell4D z₀ r_in n H k₁) (puncturedShell4D z₀ r_in n H k₂) :=
  Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset
    ((concentricBlockAnnulus_biUnion_disjoint z₀ r_in n).1 hne)

private lemma puncturedOuterShells4D_succ {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc)) (j : ℕ) :
    puncturedOuterShells4D z₀ r_in n H (j + 1) =
      puncturedShell4D z₀ r_in n H (j + 1) ∪ puncturedOuterShells4D z₀ r_in n H j ∧
    Disjoint (puncturedShell4D z₀ r_in n H (j + 1)) (puncturedOuterShells4D z₀ r_in n H j) := by
  have h1 : annulusOuterShells4D z₀ r_in n (j + 1) =
      annulusBlockShell4D z₀ r_in n (j + 1) ∪ annulusOuterShells4D z₀ r_in n j := by
    ext w
    simp only [annulusOuterShells4D, Finset.mem_biUnion, Finset.mem_range_succ_iff,
      Finset.mem_union]
    constructor
    · rintro ⟨k, hk, hwk⟩
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact Or.inl hwk
      · exact Or.inr ⟨k, Nat.lt_succ_iff.mp hlt, hwk⟩
    · rintro (hwj | ⟨k, hlt, hwk⟩)
      · exact ⟨j + 1, le_rfl, hwj⟩
      · exact ⟨k, Nat.le_succ_of_le hlt, hwk⟩
  refine ⟨?_, ?_⟩
  · ext w
    simp only [puncturedOuterShells4D, puncturedShell4D, h1, Finset.mem_sdiff, Finset.mem_union]
    tauto
  · refine Finset.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
    have ha1 : w ∈ annulusBlockShell4D z₀ r_in n (j + 1) := (Finset.mem_sdiff.mp hw1).1
    have ha2 : w ∈ annulusOuterShells4D z₀ r_in n j := (Finset.mem_sdiff.mp hw2).1
    obtain ⟨k, hk, hwk⟩ := Finset.mem_biUnion.mp ha2
    have hne : j + 1 ≠ k := Nat.ne_of_gt (Finset.mem_range.mp hk)
    exact Finset.disjoint_left.mp
      ((concentricBlockAnnulus_biUnion_disjoint z₀ r_in n).1 hne) ha1 hwk

private lemma puncturedOuterShells4D_top {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc)) :
    puncturedOuterShells4D z₀ r_in n H n = puncturedAnnulus4D z₀ r_in n H := by
  unfold puncturedOuterShells4D puncturedAnnulus4D
  rw [(concentricBlockAnnulus_biUnion_disjoint z₀ r_in n).2]

/-- Zero-extends a regional chart vector from a subregion `Λ₁ ⊆ Λ₂` to `Λ₂`, setting all
    coordinates in `Λ₂ \ Λ₁` to `0`. -/
def embedSubRegionChartVec
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {Λ₁ Λ₂ : Finset (Site4D Nc)} (_hsub : Λ₁ ⊆ Λ₂)
    (x₁ : Fin (regBlockFibreDim L hNf Λ₁) → ℝ) :
    Fin (regBlockFibreDim L hNf Λ₂) → ℝ := fun idx ↦
  let p := (annulusCoordPairEquiv4D L hNf Λ₂).symm idx
  if h1 : fineBlock4D hNf p.1.1.1.1 ∈ Λ₁ then
    x₁ (annulusCoordPairEquiv4D L hNf Λ₁ (⟨p.1.1, h1⟩, p.2))
  else 0

private lemma embedSubRegionChartVec_apply_pair
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {Λ₁ Λ₂ : Finset (Site4D Nc)} (hsub : Λ₁ ⊆ Λ₂)
    (x₁ : Fin (regBlockFibreDim L hNf Λ₁) → ℝ)
    (u : NonTreeIn4D Nc Nf hNf Λ₂) (r : Fin (blockFibreLieDim L)) :
    embedSubRegionChartVec L hNf hsub x₁
        (annulusCoordPairEquiv4D L hNf Λ₂ (u, r)) =
      if h1 : fineBlock4D hNf u.1.1.1 ∈ Λ₁ then
        x₁ (annulusCoordPairEquiv4D L hNf Λ₁ (⟨u.1, h1⟩, r))
      else 0 := by
  unfold embedSubRegionChartVec
  dsimp only
  rw [(annulusCoordPairEquiv4D L hNf Λ₂).symm_apply_apply]

private lemma coordBlockSlice_annulusCoordPair_pasr
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (x : Fin (regBlockFibreDim L hNf Λ) → ℝ)
    (u : NonTreeIn4D Nc Nf hNf Λ) (r : Fin (blockFibreLieDim L)) :
    coordBlockSlice x (regNonTreeIndexEquiv hNf Λ u) r =
      x (annulusCoordPairEquiv4D L hNf Λ (u, r)) := rfl

private lemma embedRegChartVec_embedSubRegionChartVec
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {Λ₁ Λ₂ : Finset (Site4D Nc)} (hsub : Λ₁ ⊆ Λ₂)
    (x₁ : Fin (regBlockFibreDim L hNf Λ₁) → ℝ) :
    embedRegChartVec L hNf Λ₂ (embedSubRegionChartVec L hNf hsub x₁) =
      embedRegChartVec L hNf Λ₁ x₁ := by
  funext idx
  unfold embedRegChartVec
  dsimp only
  generalize hw_def :
    (nonTreeIndexEquiv Nc Nf).symm
      ⟨idx.1 / blockFibreLieDim L, _⟩ = w
  by_cases hw1 : fineBlock4D hNf w.1.1 ∈ Λ₁
  · have hw2 : fineBlock4D hNf w.1.1 ∈ Λ₂ := hsub hw1
    rw [dite_pos_pasr hw2, dite_pos_pasr hw1,
      coordBlockSlice_annulusCoordPair_pasr, coordBlockSlice_annulusCoordPair_pasr,
      embedSubRegionChartVec_apply_pair, dite_pos_pasr hw1]
  · rw [dite_neg_pasr hw1]
    by_cases hw2 : fineBlock4D hNf w.1.1 ∈ Λ₂
    · rw [dite_pos_pasr hw2, coordBlockSlice_annulusCoordPair_pasr,
        embedSubRegionChartVec_apply_pair, dite_neg_pasr hw1]
    · rw [dite_neg_pasr hw2]

private lemma embedSubRegionChartVec_mem_box
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {Λ₁ Λ₂ : Finset (Site4D Nc)} (hsub : Λ₁ ⊆ Λ₂)
    {r_sf : ℝ} (hr : 0 ≤ r_sf)
    {x₁ : Fin (regBlockFibreDim L hNf Λ₁) → ℝ}
    (hx : ∀ i, x₁ i ∈ Set.Icc (-r_sf) r_sf) :
    ∀ j, embedSubRegionChartVec L hNf hsub x₁ j ∈ Set.Icc (-r_sf) r_sf := fun j ↦ by
  unfold embedSubRegionChartVec
  dsimp only
  by_cases h1 : fineBlock4D hNf ((annulusCoordPairEquiv4D L hNf Λ₂).symm j).1.1.1.1 ∈ Λ₁
  · rw [dite_pos_pasr h1]; exact hx _
  · rw [dite_neg_pasr h1]; exact ⟨by linarith, hr⟩

private lemma embedSubRegionChartVec_sum_sq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {Λ₁ Λ₂ : Finset (Site4D Nc)} (hsub : Λ₁ ⊆ Λ₂)
    (x₁ y₁ : Fin (regBlockFibreDim L hNf Λ₁) → ℝ) :
    (∑ j : Fin (regBlockFibreDim L hNf Λ₂),
      (embedSubRegionChartVec L hNf hsub x₁ j -
        embedSubRegionChartVec L hNf hsub y₁ j) ^ 2) =
      ∑ i : Fin (regBlockFibreDim L hNf Λ₁), (x₁ i - y₁ i) ^ 2 := by
  let e₂ := annulusCoordPairEquiv4D L hNf Λ₂
  let e₁ := annulusCoordPairEquiv4D L hNf Λ₁
  rw [← e₂.sum_comp (fun j ↦ (embedSubRegionChartVec L hNf hsub x₁ j -
    embedSubRegionChartVec L hNf hsub y₁ j) ^ 2)]
  rw [Fintype.sum_prod_type]
  let eqvS := Equiv.sumCompl (fun u : NonTreeIn4D Nc Nf hNf Λ₂ ↦
    fineBlock4D hNf u.1.1.1 ∈ Λ₁)
  rw [← eqvS.sum_comp, Fintype.sum_sum_type]
  have hout0 : (∑ v : { u : NonTreeIn4D Nc Nf hNf Λ₂ // ¬ fineBlock4D hNf u.1.1.1 ∈ Λ₁ },
      ∑ r : Fin (blockFibreLieDim L),
        (embedSubRegionChartVec L hNf hsub x₁ (e₂ (eqvS (Sum.inr v), r)) -
          embedSubRegionChartVec L hNf hsub y₁ (e₂ (eqvS (Sum.inr v), r))) ^ 2) = 0 :=
    Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun r _ ↦ by
      dsimp only [e₂, eqvS, Equiv.sumCompl_apply_inr]
      rw [embedSubRegionChartVec_apply_pair, embedSubRegionChartVec_apply_pair,
        dite_neg_pasr v.2, dite_neg_pasr v.2]
      ring
  rw [hout0, add_zero]
  let eIn : { u : NonTreeIn4D Nc Nf hNf Λ₂ // fineBlock4D hNf u.1.1.1 ∈ Λ₁ } ≃
      NonTreeIn4D Nc Nf hNf Λ₁ :=
    { toFun := fun u ↦ ⟨u.1.1, u.2⟩
      invFun := fun u ↦ ⟨⟨u.1, hsub u.2⟩, u.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← eIn.symm.sum_comp]
  have hmatch : (∑ u : NonTreeIn4D Nc Nf hNf Λ₁,
      ∑ r : Fin (blockFibreLieDim L),
        (embedSubRegionChartVec L hNf hsub x₁ (e₂ (eqvS (Sum.inl (eIn.symm u)), r)) -
          embedSubRegionChartVec L hNf hsub y₁ (e₂ (eqvS (Sum.inl (eIn.symm u)), r))) ^ 2) =
      ∑ p : NonTreeIn4D Nc Nf hNf Λ₁ × Fin (blockFibreLieDim L),
        (x₁ (e₁ p) - y₁ (e₁ p)) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [e₂, e₁, eqvS, eIn, Equiv.sumCompl_apply_inl, Equiv.coe_fn_symm_mk]
    rw [embedSubRegionChartVec_apply_pair, embedSubRegionChartVec_apply_pair,
      dite_pos_pasr u.2, dite_pos_pasr u.2]
  rw [hmatch]
  exact e₁.sum_comp (fun i ↦ (x₁ i - y₁ i) ^ 2)

/-- Zero-on-holes isometric embedding of a punctured-shell chart vector into the full shell chart
    space. -/
def embedPuncturedShellVec
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc)) (k : ℕ)
    (v : Fin (puncturedShellDim4D L hNf z₀ r_in n H k) → ℝ) :
    Fin (annulusShellDim4D L hNf z₀ r_in n k) → ℝ :=
  embedSubRegionChartVec L hNf (Finset.sdiff_subset : puncturedShell4D z₀ r_in n H k ⊆
    annulusBlockShell4D z₀ r_in n k) v

/-- Combines active background `W_bg` on `Γ \ H` with frozen hole settings from `W_out` on
    `Γ ∩ H` to form an interior background on the full unpunctured annulus `Γ`. -/
def embedPuncturedToFullBg
    {G : Type*} {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G) :
    NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in n) → G := fun u ↦
  if hp : fineBlock4D hNf u.1.1.1 ∈ puncturedAnnulus4D z₀ r_in n H then
    W_bg ⟨u.1, hp⟩
  else
    W_out ⟨u.1, hp⟩

/-- Restricts `W_out` outside `Γ \ H` to the exterior of the full unpunctured annulus `Γ`. -/
def embedPuncturedToFullOut
    {G : Type*} {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G) :
    NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in n) → G := fun v ↦
  W_out ⟨v.1, fun hp ↦ v.2 (Finset.sdiff_subset hp)⟩

private lemma patchNonTree_punctured_eq_full
    {G : Type*} {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G) :
    patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in n)
        (embedPuncturedToFullBg hNf z₀ r_in n H W_bg W_out)
        (embedPuncturedToFullOut hNf z₀ r_in n H W_out) =
      patchNonTree hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out := by
  funext w
  unfold patchNonTree embedPuncturedToFullBg embedPuncturedToFullOut
  by_cases hp : fineBlock4D hNf w.1.1 ∈ puncturedAnnulus4D z₀ r_in n H
  · have hg : fineBlock4D hNf w.1.1 ∈ concentricBlockAnnulus4D z₀ r_in n :=
      Finset.sdiff_subset hp
    rw [dite_pos_pasr hg, dite_pos_pasr hp]
  · rw [dite_neg_pasr hp]
    by_cases hg : fineBlock4D hNf w.1.1 ∈ concentricBlockAnnulus4D z₀ r_in n
    · rw [dite_pos_pasr hg, dite_neg_pasr hp]
    · rw [dite_neg_pasr hg]

/-- **`PASR1` (`regStapledChartNegLogDensity_punctured_eq_full_embed`).**
    Evaluating `regStapledChartNegLogDensity` on `puncturedAnnulus4D z₀ r_in n H` equals
    evaluating `regStapledChartNegLogDensity` on the full unpunctured annulus with frozen hole
    coordinates set to `0`. -/
theorem regStapledChartNegLogDensity_punctured_eq_full_embed
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
    (a β : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (V : Link4D Nc → G)
    (x_punc : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in n H)) → ℝ) :
    regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in n H) a β W_bg W_out V x_punc =
      regStapledChartNegLogDensity L hNf (concentricBlockAnnulus4D z₀ r_in n) a β
        (embedPuncturedToFullBg hNf z₀ r_in n H W_bg W_out)
        (embedPuncturedToFullOut hNf z₀ r_in n H W_out) V
        (embedSubRegionChartVec L hNf
          (Λ₁ := puncturedAnnulus4D z₀ r_in n H)
          (Λ₂ := concentricBlockAnnulus4D z₀ r_in n)
          Finset.sdiff_subset x_punc) := by
  unfold regStapledChartNegLogDensity
  rw [patchNonTree_punctured_eq_full,
    embedRegChartVec_embedSubRegionChartVec L hNf
      (Λ₁ := puncturedAnnulus4D z₀ r_in n H)
      (Λ₂ := concentricBlockAnnulus4D z₀ r_in n) Finset.sdiff_subset x_punc]

private def nonTreeUnionSplitEquiv_pasr
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {Λ₁ Λ₂ Λ : Finset (Site4D Nc)} (hun : Λ = Λ₁ ∪ Λ₂) (hdisj : Disjoint Λ₁ Λ₂) :
    NonTreeIn4D Nc Nf hNf Λ ≃
      (NonTreeIn4D Nc Nf hNf Λ₁ ⊕ NonTreeIn4D Nc Nf hNf Λ₂) where
  toFun u :=
    if h1 : fineBlock4D hNf u.1.1.1 ∈ Λ₁ then
      Sum.inl ⟨u.1, h1⟩
    else
      Sum.inr ⟨u.1, by
        have hm : fineBlock4D hNf u.1.1.1 ∈ Λ₁ ∪ Λ₂ := hun ▸ u.2
        exact (Finset.mem_union.mp hm).resolve_left h1⟩
  invFun
    | Sum.inl u₁ => ⟨u₁.1, hun.symm ▸ Finset.mem_union_left Λ₂ u₁.2⟩
    | Sum.inr u₂ => ⟨u₂.1, hun.symm ▸ Finset.mem_union_right Λ₁ u₂.2⟩
  left_inv u := by dsimp only; split_ifs with h1 <;> rfl
  right_inv s := by
    cases s with
    | inl u₁ => dsimp only; rw [dite_pos_pasr u₁.2]
    | inr u₂ =>
        have hnot1 : fineBlock4D hNf u₂.1.1.1 ∉ Λ₁ :=
          Finset.disjoint_right.mp hdisj u₂.2
        dsimp only; rw [dite_neg_pasr hnot1]

private def puncturedOuterPairToFlatEquiv
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc)) :
    ∀ j : ℕ,
      (NonTreeIn4D Nc Nf hNf (puncturedOuterShells4D z₀ r_in n H j) ×
          Fin (blockFibreLieDim L)) ≃
        Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) j)
  | 0 =>
      let h0 := puncturedOuterShells4D_zero z₀ r_in n H
      let eSub : NonTreeIn4D Nc Nf hNf (puncturedOuterShells4D z₀ r_in n H 0) ≃
          NonTreeIn4D Nc Nf hNf (puncturedShell4D z₀ r_in n H 0) :=
        { toFun := fun u ↦ ⟨u.1, h0 ▸ u.2⟩
          invFun := fun u ↦ ⟨u.1, h0.symm ▸ u.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      (eSub.prodCongr (Equiv.refl _)).trans
        (annulusCoordPairEquiv4D L hNf (puncturedShell4D z₀ r_in n H 0))
  | j + 1 =>
      let hs := puncturedOuterShells4D_succ z₀ r_in n H j
      let eSplit := nonTreeUnionSplitEquiv_pasr hNf hs.1 hs.2
      ((eSplit.prodCongr (Equiv.refl _)).trans (Equiv.sumProdDistrib _ _ _)).trans
        (((annulusCoordPairEquiv4D L hNf (puncturedShell4D z₀ r_in n H (j + 1))).sumCongr
          (puncturedOuterPairToFlatEquiv L hNf z₀ r_in n H j)).trans finSumFinEquiv)

/-- **`PASR1` (`puncturedChartEquivFlatDim`).**
    Shell-ordered coordinate bijection between
    `Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in n H))` and
    `Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n)`. -/
def puncturedChartEquivFlatDim
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc)) :
    Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in n H)) ≃
      Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) :=
  let htop := puncturedOuterShells4D_top z₀ r_in n H
  let eSub : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) ≃
      NonTreeIn4D Nc Nf hNf (puncturedOuterShells4D z₀ r_in n H n) :=
    { toFun := fun u ↦ ⟨u.1, htop.symm ▸ u.2⟩
      invFun := fun u ↦ ⟨u.1, htop ▸ u.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  (annulusCoordPairEquiv4D L hNf (puncturedAnnulus4D z₀ r_in n H)).symm.trans
    ((eSub.prodCongr (Equiv.refl _)).trans
      (puncturedOuterPairToFlatEquiv L hNf z₀ r_in n H n))

private lemma puncturedOuterPairEquiv_reads_flatLayerProj
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc)) :
    ∀ (j : ℕ) (z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) j) → ℝ)
      (k : ℕ), k ≤ j →
      ∀ (w : NonTreeLink4D Nc Nf)
      (hw : fineBlock4D hNf w.1.1 ∈ puncturedShell4D z₀ r_in n H k)
      (hw_out : fineBlock4D hNf w.1.1 ∈ puncturedOuterShells4D z₀ r_in n H j)
      (r : Fin (blockFibreLieDim L)),
      z (puncturedOuterPairToFlatEquiv L hNf z₀ r_in n H j (⟨w, hw_out⟩, r)) =
        flatLayerProj (puncturedShellDim4D L hNf z₀ r_in n H) j k z
          (annulusCoordPairEquiv4D L hNf (puncturedShell4D z₀ r_in n H k) (⟨w, hw⟩, r))
  | 0, z, k, hkj, w, hw, hw_out, r => by
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkj
      subst hk0
      rw [flatLayerProj_zero_pos_pasr _ rfl]
      dsimp only [puncturedOuterPairToFlatEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
        Equiv.refl_apply, Prod.map_apply, Fin.cast]
      congr 1
  | j + 1, z, k, hkj, w, hw, hw_out, r => by
      have hstep_eq : puncturedOuterPairToFlatEquiv L hNf z₀ r_in n H (j + 1)
          (⟨w, hw_out⟩, r) =
        finSumFinEquiv
          (((annulusCoordPairEquiv4D L hNf
              (puncturedShell4D z₀ r_in n H (j + 1))).sumCongr
            (puncturedOuterPairToFlatEquiv L hNf z₀ r_in n H j))
            (Equiv.sumProdDistrib _ _ _
              (nonTreeUnionSplitEquiv_pasr hNf
                (puncturedOuterShells4D_succ z₀ r_in n H j).1
                (puncturedOuterShells4D_succ z₀ r_in n H j).2 ⟨w, hw_out⟩, r))) := rfl
      rcases Nat.eq_or_lt_of_le hkj with rfl | hlt
      · have hproj_top : flatLayerProj (puncturedShellDim4D L hNf z₀ r_in n H)
            (j + 1) (j + 1) z =
            flatHead (puncturedShellDim4D L hNf z₀ r_in n H) (j + 1) z := by
          rw [flatLayerProj_succ_pos_pasr _ j rfl]; rfl
        rw [hproj_top]
        have hsp : nonTreeUnionSplitEquiv_pasr hNf
            (puncturedOuterShells4D_succ z₀ r_in n H j).1
            (puncturedOuterShells4D_succ z₀ r_in n H j).2 ⟨w, hw_out⟩ = Sum.inl ⟨w, hw⟩ := by
          unfold nonTreeUnionSplitEquiv_pasr
          dsimp only [Equiv.coe_fn_mk]
          rw [dite_pos_pasr hw]
        have hidx : puncturedOuterPairToFlatEquiv L hNf z₀ r_in n H (j + 1)
            (⟨w, hw_out⟩, r) =
          Fin.castAdd (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) j)
            (annulusCoordPairEquiv4D L hNf
              (puncturedShell4D z₀ r_in n H (j + 1)) (⟨w, hw⟩, r)) :=
          hstep_eq.trans (congrArg (fun s ↦ finSumFinEquiv
            (((annulusCoordPairEquiv4D L hNf
                (puncturedShell4D z₀ r_in n H (j + 1))).sumCongr
              (puncturedOuterPairToFlatEquiv L hNf z₀ r_in n H j))
              (Equiv.sumProdDistrib _ _ _ (s, r)))) hsp)
        exact congrArg z hidx
      · have hne : k ≠ j + 1 := Nat.ne_of_lt hlt
        have hproj_lt : flatLayerProj (puncturedShellDim4D L hNf z₀ r_in n H)
            (j + 1) k z =
            flatLayerProj (puncturedShellDim4D L hNf z₀ r_in n H) j k
              (flatTail (puncturedShellDim4D L hNf z₀ r_in n H) j z) :=
          flatLayerProj_succ_neg_pasr _ j hne z
        rw [hproj_lt]
        have hnot_top : fineBlock4D hNf w.1.1 ∉ puncturedShell4D z₀ r_in n H (j + 1) :=
          Finset.disjoint_left.mp (puncturedShell_disjoint z₀ r_in n H hne) hw
        have hw_j : fineBlock4D hNf w.1.1 ∈ puncturedOuterShells4D z₀ r_in n H j := by
          have hm : fineBlock4D hNf w.1.1 ∈
              puncturedShell4D z₀ r_in n H (j + 1) ∪
                puncturedOuterShells4D z₀ r_in n H j :=
            (puncturedOuterShells4D_succ z₀ r_in n H j).1 ▸ hw_out
          exact (Finset.mem_union.mp hm).resolve_left hnot_top
        have hsp : nonTreeUnionSplitEquiv_pasr hNf
            (puncturedOuterShells4D_succ z₀ r_in n H j).1
            (puncturedOuterShells4D_succ z₀ r_in n H j).2 ⟨w, hw_out⟩ = Sum.inr ⟨w, hw_j⟩ := by
          unfold nonTreeUnionSplitEquiv_pasr
          dsimp only [Equiv.coe_fn_mk]
          rw [dite_neg_pasr hnot_top]
        have hidx : puncturedOuterPairToFlatEquiv L hNf z₀ r_in n H (j + 1)
            (⟨w, hw_out⟩, r) =
          Fin.natAdd (puncturedShellDim4D L hNf z₀ r_in n H (j + 1))
            (puncturedOuterPairToFlatEquiv L hNf z₀ r_in n H j (⟨w, hw_j⟩, r)) :=
          hstep_eq.trans (congrArg (fun s ↦ finSumFinEquiv
            (((annulusCoordPairEquiv4D L hNf
                (puncturedShell4D z₀ r_in n H (j + 1))).sumCongr
              (puncturedOuterPairToFlatEquiv L hNf z₀ r_in n H j))
              (Equiv.sumProdDistrib _ _ _ (s, r)))) hsp)
        exact (congrArg z hidx).trans
          (puncturedOuterPairEquiv_reads_flatLayerProj L hNf z₀ r_in n H j
            (flatTail (puncturedShellDim4D L hNf z₀ r_in n H) j z) k
            (Nat.lt_succ_iff.mp hlt) w hw hw_j r)

private def puncturedShellJacSum
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc)) (k : ℕ)
    (v_k : Fin (puncturedShellDim4D L hNf z₀ r_in n H k) → ℝ) : ℝ :=
  ∑ idx : Fin (Fintype.card (NonTreeIn4D Nc Nf hNf (puncturedShell4D z₀ r_in n H k))),
    Real.log (max ((1 / 2 : ℝ) ^ (blockFibreLieDim L))
      (haarExpJacobian (chartToLie (carrierRange L) (isClosed_carrierRange L)
        (WithLp.toLp 2 (coordBlockSlice v_k idx)))))

/-- Exterior constant term of `regStapledChartNegLogDensity` on `puncturedAnnulus4D`. -/
def puncturedExtConst
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
    (a β : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (V : Link4D Nc → G) : ℝ :=
  annulusExtConst L hNf z₀ r_in n a β
    (embedPuncturedToFullBg hNf z₀ r_in n H W_bg W_out)
    (embedPuncturedToFullOut hNf z₀ r_in n H W_out) V

/-- Innermost punctured-shell (`k = n`) potential `J_in` on `puncturedAnnulus4D`. -/
def puncturedInnerPot
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
    (a β : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (V : Link4D Nc → G)
    (y_n : Fin (puncturedShellDim4D L hNf z₀ r_in n H n) → ℝ) : ℝ :=
  let V_bg := nonTreeBgToGroupField L
    (patchNonTree hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out)
  let U_y := blockFibreGroupField L Nc Nf V_bg
    (embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H n) y_n)
  (-β * ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
      plaquetteMaxShellDist hNf z₀ p = r_in),
    matrixPlaq L (plaquetteHolonomy4D U_y p)) -
  (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
      coarseLinkMaxShellDist z₀ ℓ = r_in),
    Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_y ℓ (carrierOnto L (V ℓ)))) -
  puncturedShellJacSum L hNf z₀ r_in n H n y_n

/-- Consecutive punctured-shell (`k + 1` and `k`, `0 ≤ k < n`) coupling potential `A k y x`,
    depending on `W_out` only through frozen holes `Γ ∩ H` (and independent of exterior data
    strictly outside `Γ`). -/
def puncturedLayerCoupling
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
    (a β : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (V : Link4D Nc → G) (k : ℕ)
    (y : Fin (puncturedShellDim4D L hNf z₀ r_in n H (k + 1)) → ℝ)
    (x : Fin (puncturedShellDim4D L hNf z₀ r_in n H k) → ℝ) : ℝ :=
  let V_bg₁ := nonTreeBgToGroupField L
    (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in n)
      (embedPuncturedToFullBg hNf z₀ r_in n H W_bg W_out) (fun _ ↦ 1))
  let U_yx := blockFibreGroupField L Nc Nf V_bg₁
    (embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H (k + 1)) y +
      embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H k) x)
  (-β * ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
      plaquetteMaxShellDist hNf z₀ p = r_in + (n - k)),
    matrixPlaq L (plaquetteHolonomy4D U_yx p)) -
  (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
      coarseLinkMaxShellDist z₀ ℓ = r_in + (n - k)),
    Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_yx ℓ (carrierOnto L (V ℓ)))) -
  puncturedShellJacSum L hNf z₀ r_in n H k x

/-- Outermost punctured-shell (`k = 0`) exterior straddle potential `B_out`. -/
def puncturedOuterPot
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
    (a β : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (V : Link4D Nc → G)
    (x₀ : Fin (puncturedShellDim4D L hNf z₀ r_in n H 0) → ℝ) : ℝ :=
  annulusOuterPot L hNf z₀ r_in n a β
    (embedPuncturedToFullBg hNf z₀ r_in n H W_bg W_out)
    (embedPuncturedToFullOut hNf z₀ r_in n H W_out) V
    (embedPuncturedShellVec L hNf z₀ r_in n H 0 x₀)

private lemma flatLayeredDensity_eq_sum_layers_pasr {D : ℕ → ℕ}
    (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ)
    (B : ℝ → (Fin (D 0) → ℝ) → ℝ) :
    ∀ (j : ℕ) (t : ℝ) (z : Fin (flatDim D j) → ℝ),
      flatLayeredDensity D A B j t z =
        (∑ k ∈ Finset.range j,
          A k (flatLayerProj D j (k + 1) z) (flatLayerProj D j k z)) +
        B t (flatLayerProj D j 0 z)
  | 0, t, z => by
      dsimp only [flatLayeredDensity]
      have h0 : flatLayerProj D 0 0 z = z := flatLayerProj_zero_pos_pasr D rfl z
      rw [h0]; simp
  | j + 1, t, z => by
      change A j (flatHead D (j + 1) z) (flatHead D j (flatTail D j z)) +
          flatLayeredDensity D A B j t (flatTail D j z) = _
      rw [flatLayeredDensity_eq_sum_layers_pasr A B j t (flatTail D j z),
        Finset.sum_range_succ]
      have htop : flatLayerProj D (j + 1) (j + 1) z = flatHead D (j + 1) z :=
        flatLayerProj_succ_pos_pasr D j rfl z
      have hsub : flatLayerProj D (j + 1) j z = flatHead D j (flatTail D j z) := by
        rw [flatLayerProj_succ_neg_pasr D j (Nat.ne_of_lt (Nat.lt_succ_self j))]
        cases j with
        | zero => exact flatLayerProj_zero_pos_pasr D rfl (flatTail D 0 z)
        | succ j' => exact flatLayerProj_succ_pos_pasr D j' rfl (flatTail D (j' + 1) z)
      have h0 : flatLayerProj D (j + 1) 0 z =
          flatLayerProj D j 0 (flatTail D j z) :=
        flatLayerProj_succ_neg_pasr D j (Nat.ne_of_lt (Nat.zero_lt_succ j)) z
      have hsum : (∑ k ∈ Finset.range j,
            A k (flatLayerProj D (j + 1) (k + 1) z)
              (flatLayerProj D (j + 1) k z)) =
          ∑ k ∈ Finset.range j,
            A k (flatLayerProj D j (k + 1) (flatTail D j z))
              (flatLayerProj D j k (flatTail D j z)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hlt : k < j := Finset.mem_range.mp hk
        have h1 := flatLayerProj_succ_neg_pasr D j
          (Nat.ne_of_lt (Nat.succ_lt_succ hlt)) z
        have h2 := flatLayerProj_succ_neg_pasr D j
          (Nat.ne_of_lt (Nat.lt_succ_of_lt hlt)) z
        rw [h1, h2]
      rw [htop, hsub, h0, hsum]
      ring

private lemma sum_bucket_partition_pasr {ι : Type*} [Fintype ι]
    (r_in n : ℕ) (mn mx : ι → ℕ) (hmn_le : ∀ i, mn i ≤ mx i) (f : ι → ℝ) :
    (∑ i : ι, f i) =
      (∑ i ∈ Finset.univ.filter (fun i ↦ mx i < r_in ∨ r_in + n < mn i), f i) +
      (∑ i ∈ Finset.univ.filter (fun i ↦ mx i = r_in), f i) +
      (∑ k ∈ Finset.range n,
        ∑ i ∈ Finset.univ.filter (fun i ↦ mx i = r_in + (n - k)), f i) +
      (∑ i ∈ Finset.univ.filter (fun i ↦ mn i ≤ r_in + n ∧ r_in + n < mx i), f i) := by
  classical
  let S₁ := Finset.univ.filter (fun i : ι ↦ mx i < r_in ∨ r_in + n < mn i)
  let S₂ := Finset.univ.filter (fun i : ι ↦ mx i = r_in)
  let S₃ := (Finset.range n).biUnion
    (fun k ↦ Finset.univ.filter (fun i : ι ↦ mx i = r_in + (n - k)))
  let S₄ := Finset.univ.filter (fun i : ι ↦ mn i ≤ r_in + n ∧ r_in + n < mx i)
  have hpw3 : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint
      (fun k ↦ Finset.univ.filter (fun i : ι ↦ mx i = r_in + (n - k))) := by
    intro k₁ hk₁ k₂ hk₂ hne
    have hlt₁ : k₁ < n := Finset.mem_range.mp hk₁
    have hlt₂ : k₂ < n := Finset.mem_range.mp hk₂
    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
    have h1 := (Finset.mem_filter.mp hi₁).2
    have h2 := (Finset.mem_filter.mp hi₂).2
    omega
  have hbi3 : (∑ k ∈ Finset.range n,
      ∑ i ∈ Finset.univ.filter (fun i : ι ↦ mx i = r_in + (n - k)), f i) =
      ∑ i ∈ S₃, f i := (Finset.sum_biUnion hpw3).symm
  rw [hbi3]
  have hd12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    have a1 := (Finset.mem_filter.mp h1).2
    have a2 := (Finset.mem_filter.mp h2).2
    have hle := hmn_le i; omega
  have hd12_3 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_left.mpr fun i h12 h3 ↦ by
    obtain ⟨k, hk, hik⟩ := Finset.mem_biUnion.mp h3
    have hlt : k < n := Finset.mem_range.mp hk
    have a3 := (Finset.mem_filter.mp hik).2
    have hle := hmn_le i
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have a1 := (Finset.mem_filter.mp h1).2; omega
    · have a2 := (Finset.mem_filter.mp h2).2; omega
  have hd123_4 : Disjoint ((S₁ ∪ S₂) ∪ S₃) S₄ :=
    Finset.disjoint_left.mpr fun i h123 h4 ↦ by
      have a4 := (Finset.mem_filter.mp h4).2
      have hle := hmn_le i
      rcases Finset.mem_union.mp h123 with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · have a1 := (Finset.mem_filter.mp h1).2; omega
        · have a2 := (Finset.mem_filter.mp h2).2; omega
      · obtain ⟨k, hk, hik⟩ := Finset.mem_biUnion.mp h3
        have hlt : k < n := Finset.mem_range.mp hk
        have a3 := (Finset.mem_filter.mp hik).2; omega
  rw [← Finset.sum_union hd12, ← Finset.sum_union hd12_3, ← Finset.sum_union hd123_4]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext i
  simp only [Finset.mem_univ, true_iff, Finset.mem_union, S₁, S₂, S₃, S₄,
    Finset.mem_filter, true_and, Finset.mem_biUnion, Finset.mem_range]
  have hle := hmn_le i
  by_cases hlt1 : mx i < r_in
  · exact Or.inl (Or.inl (Or.inl (Or.inl hlt1)))
  · by_cases heq1 : mx i = r_in
    · exact Or.inl (Or.inl (Or.inr heq1))
    · by_cases hle_top : mx i ≤ r_in + n
      · refine Or.inl (Or.inr ⟨r_in + n - mx i, by omega, by omega⟩)
      · by_cases hmn_top : mn i ≤ r_in + n
        · exact Or.inr ⟨hmn_top, by omega⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inr (by omega))))

private lemma groupField_punctured_eq_on_shell
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
    (V_bg : Link4D Nf → carrierRange L)
    (z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ) :
    let Λ_p := puncturedAnnulus4D z₀ r_in n H
    let e := puncturedChartEquivFlatDim L hNf z₀ r_in n H
    let D := puncturedShellDim4D L hNf z₀ r_in n H
    (∀ e_f : Link4D Nf, fineBlock4D hNf e_f.1 ∉ Λ_p →
      blockFibreGroupField L Nc Nf V_bg
        (embedRegChartVec L hNf Λ_p (fun i ↦ z (e i))) e_f = V_bg e_f) ∧
    (∀ (k : ℕ) (_hk : k ≤ n) (e_f : Link4D Nf),
      fineBlock4D hNf e_f.1 ∈ annulusBlockShell4D z₀ r_in n k →
      blockFibreGroupField L Nc Nf V_bg
        (embedRegChartVec L hNf Λ_p (fun i ↦ z (e i))) e_f =
      blockFibreGroupField L Nc Nf V_bg
        (embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H k)
          (flatLayerProj D n k z)) e_f) := by
  intro Λ_p e D
  refine ⟨fun e_f hout ↦ ((embedRegChartVec_laws L hNf Λ_p).2.2.2.2.2
    V_bg (fun i ↦ z (e i)) e_f hout).2, fun k hk e_f hsh_full ↦ ?_⟩
  by_cases hH : fineBlock4D hNf e_f.1 ∈ H
  · have hnot_p : fineBlock4D hNf e_f.1 ∉ Λ_p := fun hp ↦ (Finset.mem_sdiff.mp hp).2 hH
    have hnot_s : fineBlock4D hNf e_f.1 ∉ puncturedShell4D z₀ r_in n H k :=
      fun hs ↦ (Finset.mem_sdiff.mp hs).2 hH
    rw [((embedRegChartVec_laws L hNf Λ_p).2.2.2.2.2 V_bg _ e_f hnot_p).2,
      ((embedRegChartVec_laws L hNf (puncturedShell4D z₀ r_in n H k)).2.2.2.2.2
        V_bg _ e_f hnot_s).2]
  · have hsh_p : fineBlock4D hNf e_f.1 ∈ puncturedShell4D z₀ r_in n H k :=
      Finset.mem_sdiff.mpr ⟨hsh_full, hH⟩
    have hout_p : fineBlock4D hNf e_f.1 ∈ puncturedOuterShells4D z₀ r_in n H n := by
      refine Finset.mem_sdiff.mpr ⟨?_, hH⟩
      simp only [annulusOuterShells4D]
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hsh_full⟩
    have hmem_p : fineBlock4D hNf e_f.1 ∈ Λ_p := by
      dsimp only [Λ_p]; rw [← puncturedOuterShells4D_top z₀ r_in n H]; exact hout_p
    by_cases he : e_f ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
      rw [dite_pos_pasr he, dite_pos_pasr he,
        coordBlockSlice_embedRegChartVec_in L hNf Λ_p (fun i ↦ z (e i)) ⟨e_f, he⟩ hmem_p,
        coordBlockSlice_embedRegChartVec_in L hNf (puncturedShell4D z₀ r_in n H k)
          (flatLayerProj D n k z) ⟨e_f, he⟩ hsh_p]
      congr 3
      funext r
      rw [coordBlockSlice_annulusCoordPair_pasr, coordBlockSlice_annulusCoordPair_pasr]
      have hkey := puncturedOuterPairEquiv_reads_flatLayerProj L hNf z₀ r_in n H n z k hk
        ⟨e_f, he⟩ hsh_p hout_p r
      have hpair : e (annulusCoordPairEquiv4D L hNf Λ_p (⟨⟨e_f, he⟩, hmem_p⟩, r)) =
          puncturedOuterPairToFlatEquiv L hNf z₀ r_in n H n
            (⟨⟨e_f, he⟩, hout_p⟩, r) := by
        dsimp [e, puncturedChartEquivFlatDim]
        rw [(annulusCoordPairEquiv4D L hNf Λ_p).symm_apply_apply]
        rfl
      rw [← hkey, ← hpair]
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero
      rw [dite_neg_pasr he, dite_neg_pasr he]

private lemma puncturedSingle_eq_twoShell_on_pair
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc)) (k : ℕ)
    (V_bg : Link4D Nf → carrierRange L)
    (y : Fin (puncturedShellDim4D L hNf z₀ r_in n H (k + 1)) → ℝ)
    (x : Fin (puncturedShellDim4D L hNf z₀ r_in n H k) → ℝ) (e_f : Link4D Nf) :
    (fineBlock4D hNf e_f.1 ∈ annulusBlockShell4D z₀ r_in n (k + 1) →
      blockFibreGroupField L Nc Nf V_bg
          (embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H (k + 1)) y +
            embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H k) x) e_f =
        blockFibreGroupField L Nc Nf V_bg
          (embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H (k + 1)) y) e_f) ∧
    (fineBlock4D hNf e_f.1 ∈ annulusBlockShell4D z₀ r_in n k →
      blockFibreGroupField L Nc Nf V_bg
          (embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H (k + 1)) y +
            embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H k) x) e_f =
        blockFibreGroupField L Nc Nf V_bg
          (embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H k) x) e_f) := by
  have hdisj := (concentricBlockAnnulus_biUnion_disjoint z₀ r_in n).1
    (Nat.succ_ne_self k)
  refine ⟨fun h1 ↦ ?_, fun h0 ↦ ?_⟩
  · have hnot0 : fineBlock4D hNf e_f.1 ∉ puncturedShell4D z₀ r_in n H k :=
      fun hp0 ↦ Finset.disjoint_left.mp hdisj h1 (Finset.sdiff_subset hp0)
    by_cases he : e_f ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
      rw [dite_pos_pasr he, dite_pos_pasr he]
      congr 3; funext r
      have hz0 : coordBlockSlice
          (embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H k) x)
          (nonTreeIndexEquiv Nc Nf ⟨e_f, he⟩) r = 0 := by
        rw [coordBlockSlice_embedRegChartVec_out L hNf _ x ⟨e_f, he⟩ hnot0]; rfl
      change _ + coordBlockSlice
          (embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H k) x)
          (nonTreeIndexEquiv Nc Nf ⟨e_f, he⟩) r = _
      rw [hz0, add_zero]; rfl
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero
      rw [dite_neg_pasr he, dite_neg_pasr he]
  · have hnot1 : fineBlock4D hNf e_f.1 ∉ puncturedShell4D z₀ r_in n H (k + 1) :=
      fun hp1 ↦ Finset.disjoint_right.mp hdisj h0 (Finset.sdiff_subset hp1)
    by_cases he : e_f ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
      rw [dite_pos_pasr he, dite_pos_pasr he]
      congr 3; funext r
      have hz1 : coordBlockSlice
          (embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H (k + 1)) y)
          (nonTreeIndexEquiv Nc Nf ⟨e_f, he⟩) r = 0 := by
        rw [coordBlockSlice_embedRegChartVec_out L hNf _ y ⟨e_f, he⟩ hnot1]; rfl
      change coordBlockSlice
          (embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H (k + 1)) y)
          (nonTreeIndexEquiv Nc Nf ⟨e_f, he⟩) r + _ = _
      rw [hz1, zero_add]; rfl
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero
      rw [dite_neg_pasr he, dite_neg_pasr he]

/-- **`PASR1` (`regStapledChartNegLogDensity_punctured_eq_flatLayered`).**
    Under `puncturedChartEquivFlatDim`, `regStapledChartNegLogDensity` on
    `puncturedAnnulus4D z₀ r_in n H` decomposes identically across the entire punctured chart space
    into `puncturedExtConst + puncturedInnerPot (flatHead) + flatLayeredDensity D_p A_p B_p n`. -/
theorem regStapledChartNegLogDensity_punctured_eq_flatLayered
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
    (a β : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (V : Link4D Nc → G)
    (z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ) :
    let Λ_p := puncturedAnnulus4D z₀ r_in n H
    let D := puncturedShellDim4D L hNf z₀ r_in n H
    let e := puncturedChartEquivFlatDim L hNf z₀ r_in n H
    regStapledChartNegLogDensity L hNf Λ_p a β W_bg W_out V (fun i ↦ z (e i)) =
      puncturedExtConst L hNf z₀ r_in n H a β W_bg W_out V +
        puncturedInnerPot L hNf z₀ r_in n H a β W_bg W_out V (flatHead D n z) +
        flatLayeredDensity D
          (puncturedLayerCoupling L hNf z₀ r_in n H a β W_bg W_out V)
          (fun _ ↦ puncturedOuterPot L hNf z₀ r_in n H a β W_bg W_out V) n 0 z := by
  intro Λ_p D e
  have hs_c : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  let Γ := concentricBlockAnnulus4D z₀ r_in n
  set V_bg := nonTreeBgToGroupField L (patchNonTree hNf Λ_p W_bg W_out)
  set V_bg₁ := nonTreeBgToGroupField L
    (patchNonTree hNf Γ (embedPuncturedToFullBg hNf z₀ r_in n H W_bg W_out) (fun _ ↦ 1))
  let U_z := blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ_p (fun i ↦ z (e i)))
  obtain ⟨hUz_out, hUz_shell⟩ := groupField_punctured_eq_on_shell L hNf z₀ r_in n H V_bg z
  have hproj_self : flatLayerProj D n n z = flatHead D n z := by
    cases n with
    | zero => exact flatLayerProj_zero_pos_pasr D rfl z
    | succ m => exact flatLayerProj_succ_pos_pasr D m rfl z
  have hVbg_full : V_bg = nonTreeBgToGroupField L
      (patchNonTree hNf Γ
        (embedPuncturedToFullBg hNf z₀ r_in n H W_bg W_out)
        (embedPuncturedToFullOut hNf z₀ r_in n H W_out)) := by
    dsimp only [V_bg]; rw [patchNonTree_punctured_eq_full]
  have hVbg_eq : ∀ e_f : Link4D Nf, fineBlock4D hNf e_f.1 ∈ Γ → V_bg e_f = V_bg₁ e_f := by
    intro e_f hmem
    rw [hVbg_full]
    dsimp only [V_bg₁]
    unfold nonTreeBgToGroupField extendTreeOne patchNonTree
    by_cases he : e_f ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [dite_pos_pasr he, dite_pos_pasr he]; dsimp only
      rw [dite_pos_pasr hmem, dite_pos_pasr hmem]
    · rw [dite_neg_pasr he, dite_neg_pasr he]
  have hker_log : Real.log (stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc)
        (matrixPlaq L) a U_z (fun ℓ ↦ carrierOnto L (V ℓ))) =
      ∑ ℓ : Link4D Nc,
        Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_z ℓ
          (carrierOnto L (V ℓ))) := by
    unfold stapledBlockKer
    exact Real.log_prod fun ℓ _ ↦
      (stapledLinkKer_pos (carrierRange L) hs_c a U_z ℓ (carrierOnto L (V ℓ))).ne'
  have hplaq_links : ∀ (p : Plaquette4D Nf) {U₁ U₂ : Link4D Nf → carrierRange L},
      (∀ e_f : Link4D Nf,
        plaquetteMinShellDist hNf z₀ p ≤ siteInfDist z₀ (fineBlock4D hNf e_f.1) →
        siteInfDist z₀ (fineBlock4D hNf e_f.1) ≤ plaquetteMaxShellDist hNf z₀ p →
        U₁ e_f = U₂ e_f) →
      plaquetteHolonomy4D U₁ p = plaquetteHolonomy4D U₂ p := fun p {U₁ U₂} hU ↦ by
    have d0 : plaquetteMinShellDist hNf z₀ p ≤ siteInfDist z₀ (fineBlock4D hNf p.1) ∧
        siteInfDist z₀ (fineBlock4D hNf p.1) ≤ plaquetteMaxShellDist hNf z₀ p := by
      unfold plaquetteMinShellDist plaquetteMaxShellDist; omega
    have d1 : plaquetteMinShellDist hNf z₀ p ≤
          siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 p.2.1.1)) ∧
        siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 p.2.1.1)) ≤
          plaquetteMaxShellDist hNf z₀ p := by
      unfold plaquetteMinShellDist plaquetteMaxShellDist; omega
    have d2 : plaquetteMinShellDist hNf z₀ p ≤
          siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 p.2.1.2)) ∧
        siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 p.2.1.2)) ≤
          plaquetteMaxShellDist hNf z₀ p := by
      unfold plaquetteMinShellDist plaquetteMaxShellDist; omega
    dsimp only [plaquetteHolonomy4D]
    rw [hU (p.1, p.2.1.1) d0.1 d0.2,
      hU (shiftSite4D p.1 p.2.1.1, p.2.1.2) d1.1 d1.2,
      hU (shiftSite4D p.1 p.2.1.2, p.2.1.1) d2.1 d2.2,
      hU (p.1, p.2.1.2) d0.1 d0.2]
  have hclink_bounds : ∀ (ℓ : Link4D Nc) (e_f : Link4D Nf),
      (fineBlock4D hNf e_f.1 = ℓ.1 ∨ fineBlock4D hNf e_f.1 = shiftSite4D ℓ.1 ℓ.2) →
      coarseLinkMinShellDist z₀ ℓ ≤ siteInfDist z₀ (fineBlock4D hNf e_f.1) ∧
      siteInfDist z₀ (fineBlock4D hNf e_f.1) ≤ coarseLinkMaxShellDist z₀ ℓ := by
    rintro ℓ e_f (h1 | h2)
    · rw [h1]; unfold coarseLinkMinShellDist coarseLinkMaxShellDist; omega
    · rw [h2]; unfold coarseLinkMinShellDist coarseLinkMaxShellDist; omega
  have hp_split := sum_bucket_partition_pasr r_in n
    (plaquetteMinShellDist hNf z₀) (plaquetteMaxShellDist hNf z₀)
    (fun p ↦ (plaquetteMaxShellDist_le_min_add_one hNf z₀ p).1)
    (fun p ↦ matrixPlaq L (plaquetteHolonomy4D U_z p))
  have hl_split := sum_bucket_partition_pasr r_in n
    (coarseLinkMinShellDist z₀) (coarseLinkMaxShellDist z₀)
    (fun ℓ ↦ (coarseLinkMaxShellDist_le_min_add_one z₀ ℓ).1)
    (fun ℓ ↦ Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_z ℓ
      (carrierOnto L (V ℓ))))
  have hlink_b1 : ∀ {mn mx : ℕ}, (mx < r_in ∨ r_in + n < mn) →
      ∀ e_f : Link4D Nf, mn ≤ siteInfDist z₀ (fineBlock4D hNf e_f.1) →
      siteInfDist z₀ (fineBlock4D hNf e_f.1) ≤ mx → U_z e_f = V_bg e_f := by
    intro mn mx hb e_f hge hle
    refine hUz_out e_f fun hmem ↦ ?_
    have hd := (Finset.mem_filter.mp (Finset.sdiff_subset hmem)).2
    omega
  have hlink_b2 : ∀ {mn mx : ℕ}, mx = r_in → mx ≤ mn + 1 →
      ∀ e_f : Link4D Nf, mn ≤ siteInfDist z₀ (fineBlock4D hNf e_f.1) →
      siteInfDist z₀ (fineBlock4D hNf e_f.1) ≤ mx →
      U_z e_f = blockFibreGroupField L Nc Nf V_bg
        (embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H n) (flatHead D n z)) e_f := by
    intro mn mx hmx _hspan e_f hge hle
    by_cases hmem : fineBlock4D hNf e_f.1 ∈ Γ
    · have hd := (Finset.mem_filter.mp hmem).2
      have hdeq : siteInfDist z₀ (fineBlock4D hNf e_f.1) = r_in := by omega
      have hsh : fineBlock4D hNf e_f.1 ∈ annulusBlockShell4D z₀ r_in n n := by
        simp [annulusBlockShell4D, hdeq]
      dsimp only [U_z, Λ_p, e]
      rw [hUz_shell n le_rfl e_f hsh, hproj_self]
    · have hnot_p : fineBlock4D hNf e_f.1 ∉ Λ_p := fun hp ↦ hmem (Finset.sdiff_subset hp)
      have hnot_sh : fineBlock4D hNf e_f.1 ∉ puncturedShell4D z₀ r_in n H n := fun hs ↦
        hmem (by
          have hd : siteInfDist z₀ (fineBlock4D hNf e_f.1) = r_in := by
            simpa [annulusBlockShell4D] using (Finset.sdiff_subset hs)
          simp only [Γ, concentricBlockAnnulus4D, Finset.mem_filter, Finset.mem_univ,
            true_and]; omega)
      dsimp only [U_z, Λ_p, e]
      rw [hUz_out e_f hnot_p,
        ((embedRegChartVec_laws L hNf _).2.2.2.2.2 V_bg _ e_f hnot_sh).2]
  have hlink_b3 : ∀ {k : ℕ} (hk : k < n) {mn mx : ℕ},
      mx = r_in + (n - k) → mx ≤ mn + 1 →
      ∀ e_f : Link4D Nf, mn ≤ siteInfDist z₀ (fineBlock4D hNf e_f.1) →
      siteInfDist z₀ (fineBlock4D hNf e_f.1) ≤ mx →
      U_z e_f = blockFibreGroupField L Nc Nf V_bg₁
        (embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H (k + 1))
            (flatLayerProj D n (k + 1) z) +
          embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H k)
            (flatLayerProj D n k z)) e_f := by
    intro k hk mn mx hmx hspan e_f hge hle
    have hmem : fineBlock4D hNf e_f.1 ∈ Γ := by
      simp only [Γ, concentricBlockAnnulus4D, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hbg_e := hVbg_eq e_f hmem
    rcases eq_or_ne (siteInfDist z₀ (fineBlock4D hNf e_f.1)) (r_in + (n - k)) with heq | hne
    · have hsh : fineBlock4D hNf e_f.1 ∈ annulusBlockShell4D z₀ r_in n k := by
        simp [annulusBlockShell4D, hk.le, heq]
      dsimp only [U_z, Λ_p, e]
      rw [hUz_shell k hk.le e_f hsh,
        (puncturedSingle_eq_twoShell_on_pair L hNf z₀ r_in n H k V_bg₁ _ _ e_f).2 hsh]
      unfold blockFibreGroupField; rw [hbg_e]
    · have heq1 : siteInfDist z₀ (fineBlock4D hNf e_f.1) = r_in + (n - (k + 1)) := by omega
      have hsh1 : fineBlock4D hNf e_f.1 ∈ annulusBlockShell4D z₀ r_in n (k + 1) := by
        simp [annulusBlockShell4D, hk, heq1]
      dsimp only [U_z, Λ_p, e]
      rw [hUz_shell (k + 1) hk e_f hsh1,
        (puncturedSingle_eq_twoShell_on_pair L hNf z₀ r_in n H k V_bg₁ _ _ e_f).1 hsh1]
      unfold blockFibreGroupField; rw [hbg_e]
  have hsh0_emb : embedSingleShellVec L hNf z₀ r_in n 0
      (embedPuncturedShellVec L hNf z₀ r_in n H 0 (flatLayerProj D n 0 z)) =
      embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H 0)
        (flatLayerProj D n 0 z) := by
    unfold embedSingleShellVec embedPuncturedShellVec
    exact embedRegChartVec_embedSubRegionChartVec L hNf Finset.sdiff_subset _
  have hlink_b4 : ∀ {mn mx : ℕ}, mn ≤ r_in + n → r_in + n < mx → mx ≤ mn + 1 →
      ∀ e_f : Link4D Nf, mn ≤ siteInfDist z₀ (fineBlock4D hNf e_f.1) →
      siteInfDist z₀ (fineBlock4D hNf e_f.1) ≤ mx →
      U_z e_f = blockFibreGroupField L Nc Nf V_bg
        (embedSingleShellVec L hNf z₀ r_in n 0
          (embedPuncturedShellVec L hNf z₀ r_in n H 0
            (flatLayerProj D n 0 z))) e_f := by
    intro mn mx hmn hmx hspan e_f hge hle
    rw [hsh0_emb]
    by_cases hmem : fineBlock4D hNf e_f.1 ∈ Γ
    · have hd := (Finset.mem_filter.mp hmem).2
      have hdeq : siteInfDist z₀ (fineBlock4D hNf e_f.1) = r_in + n := by omega
      have hsh0 : fineBlock4D hNf e_f.1 ∈ annulusBlockShell4D z₀ r_in n 0 := by
        simp [annulusBlockShell4D, hdeq]
      exact hUz_shell 0 (Nat.zero_le n) e_f hsh0
    · have hnot_p : fineBlock4D hNf e_f.1 ∉ Λ_p := fun hp ↦ hmem (Finset.sdiff_subset hp)
      have hnot0 : fineBlock4D hNf e_f.1 ∉ puncturedShell4D z₀ r_in n H 0 := fun hs0 ↦
        hmem (by
          have hd : siteInfDist z₀ (fineBlock4D hNf e_f.1) = r_in + n := by
            simpa [annulusBlockShell4D] using (Finset.sdiff_subset hs0)
          simp only [Γ, concentricBlockAnnulus4D, Finset.mem_filter, Finset.mem_univ,
            true_and]; omega)
      dsimp only [U_z, Λ_p, e]
      rw [hUz_out e_f hnot_p,
        ((embedRegChartVec_laws L hNf _).2.2.2.2.2 V_bg _ e_f hnot0).2]
  have hp1_eq : (∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
      plaquetteMaxShellDist hNf z₀ p < r_in ∨
        r_in + n < plaquetteMinShellDist hNf z₀ p),
      matrixPlaq L (plaquetteHolonomy4D U_z p)) =
      ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
        plaquetteMaxShellDist hNf z₀ p < r_in ∨
          r_in + n < plaquetteMinShellDist hNf z₀ p),
      matrixPlaq L (plaquetteHolonomy4D V_bg p) :=
    Finset.sum_congr rfl fun p hp ↦ congrArg (matrixPlaq L)
      (hplaq_links p (hlink_b1 (Finset.mem_filter.mp hp).2))
  have hp2_eq : (∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
      plaquetteMaxShellDist hNf z₀ p = r_in),
      matrixPlaq L (plaquetteHolonomy4D U_z p)) =
      ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
        plaquetteMaxShellDist hNf z₀ p = r_in),
      matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg
        (embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H n) (flatHead D n z))) p) :=
    Finset.sum_congr rfl fun p hp ↦ congrArg (matrixPlaq L)
      (hplaq_links p (hlink_b2 (Finset.mem_filter.mp hp).2
        (plaquetteMaxShellDist_le_min_add_one hNf z₀ p).2))
  have hp3_eq : ∀ k ∈ Finset.range n,
      (∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
        plaquetteMaxShellDist hNf z₀ p = r_in + (n - k)),
        matrixPlaq L (plaquetteHolonomy4D U_z p)) =
      ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
        plaquetteMaxShellDist hNf z₀ p = r_in + (n - k)),
        matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg₁
          (embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H (k + 1))
              (flatLayerProj D n (k + 1) z) +
            embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H k)
              (flatLayerProj D n k z))) p) :=
    fun k hk ↦ Finset.sum_congr rfl fun p hp ↦ congrArg (matrixPlaq L)
      (hplaq_links p (hlink_b3 (Finset.mem_range.mp hk) (Finset.mem_filter.mp hp).2
        (plaquetteMaxShellDist_le_min_add_one hNf z₀ p).2))
  have hp4_eq : (∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
      plaquetteMinShellDist hNf z₀ p ≤ r_in + n ∧
        r_in + n < plaquetteMaxShellDist hNf z₀ p),
      matrixPlaq L (plaquetteHolonomy4D U_z p)) =
      ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
        plaquetteMinShellDist hNf z₀ p ≤ r_in + n ∧
          r_in + n < plaquetteMaxShellDist hNf z₀ p),
      matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg
        (embedSingleShellVec L hNf z₀ r_in n 0
          (embedPuncturedShellVec L hNf z₀ r_in n H 0
            (flatLayerProj D n 0 z)))) p) :=
    Finset.sum_congr rfl fun p hp ↦ congrArg (matrixPlaq L)
      (hplaq_links p (hlink_b4 (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2
        (plaquetteMaxShellDist_le_min_add_one hNf z₀ p).2))
  have hl1_eq : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
      coarseLinkMaxShellDist z₀ ℓ < r_in ∨
        r_in + n < coarseLinkMinShellDist z₀ ℓ),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_z ℓ
        (carrierOnto L (V ℓ)))) =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
        coarseLinkMaxShellDist z₀ ℓ < r_in ∨
          r_in + n < coarseLinkMinShellDist z₀ ℓ),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a V_bg ℓ
        (carrierOnto L (V ℓ))) :=
    Finset.sum_congr rfl fun ℓ hℓ ↦ congrArg Real.log
      ((stapledLinkKer_congr_pair (carrierRange L) hNf (matrixPlaq L) a ℓ
        (fun e_f he ↦ hlink_b1 (Finset.mem_filter.mp hℓ).2 e_f
          (hclink_bounds ℓ e_f he).1 (hclink_bounds ℓ e_f he).2) _).2.2)
  have hl2_eq : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
      coarseLinkMaxShellDist z₀ ℓ = r_in),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_z ℓ
        (carrierOnto L (V ℓ)))) =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
        coarseLinkMaxShellDist z₀ ℓ = r_in),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
        (blockFibreGroupField L Nc Nf V_bg
          (embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H n) (flatHead D n z))) ℓ
        (carrierOnto L (V ℓ))) :=
    Finset.sum_congr rfl fun ℓ hℓ ↦ congrArg Real.log
      ((stapledLinkKer_congr_pair (carrierRange L) hNf (matrixPlaq L) a ℓ
        (fun e_f he ↦ hlink_b2 (Finset.mem_filter.mp hℓ).2
          (coarseLinkMaxShellDist_le_min_add_one z₀ ℓ).2 e_f
          (hclink_bounds ℓ e_f he).1 (hclink_bounds ℓ e_f he).2) _).2.2)
  have hl3_eq : ∀ k ∈ Finset.range n,
      (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
        coarseLinkMaxShellDist z₀ ℓ = r_in + (n - k)),
        Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_z ℓ
          (carrierOnto L (V ℓ)))) =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
        coarseLinkMaxShellDist z₀ ℓ = r_in + (n - k)),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
        (blockFibreGroupField L Nc Nf V_bg₁
          (embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H (k + 1))
              (flatLayerProj D n (k + 1) z) +
            embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H k)
              (flatLayerProj D n k z))) ℓ
        (carrierOnto L (V ℓ))) :=
    fun k hk ↦ Finset.sum_congr rfl fun ℓ hℓ ↦ congrArg Real.log
      ((stapledLinkKer_congr_pair (carrierRange L) hNf (matrixPlaq L) a ℓ
        (fun e_f he ↦ hlink_b3 (Finset.mem_range.mp hk) (Finset.mem_filter.mp hℓ).2
          (coarseLinkMaxShellDist_le_min_add_one z₀ ℓ).2 e_f
          (hclink_bounds ℓ e_f he).1 (hclink_bounds ℓ e_f he).2) _).2.2)
  have hl4_eq : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
      coarseLinkMinShellDist z₀ ℓ ≤ r_in + n ∧
        r_in + n < coarseLinkMaxShellDist z₀ ℓ),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U_z ℓ
        (carrierOnto L (V ℓ)))) =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
        coarseLinkMinShellDist z₀ ℓ ≤ r_in + n ∧
          r_in + n < coarseLinkMaxShellDist z₀ ℓ),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
        (blockFibreGroupField L Nc Nf V_bg
          (embedSingleShellVec L hNf z₀ r_in n 0
            (embedPuncturedShellVec L hNf z₀ r_in n H 0
              (flatLayerProj D n 0 z)))) ℓ
        (carrierOnto L (V ℓ))) :=
    Finset.sum_congr rfl fun ℓ hℓ ↦ congrArg Real.log
      ((stapledLinkKer_congr_pair (carrierRange L) hNf (matrixPlaq L) a ℓ
        (fun e_f he ↦ hlink_b4 (Finset.mem_filter.mp hℓ).2.1 (Finset.mem_filter.mp hℓ).2.2
          (coarseLinkMaxShellDist_le_min_add_one z₀ ℓ).2 e_f
          (hclink_bounds ℓ e_f he).1 (hclink_bounds ℓ e_f he).2) _).2.2)
  have hjac_split : (∑ idx : Fin (Fintype.card (NonTreeLink4D Nc Nf)),
      Real.log (max ((1 / 2 : ℝ) ^ (blockFibreLieDim L))
        (haarExpJacobian (chartToLie (carrierRange L) (isClosed_carrierRange L)
          (WithLp.toLp 2 (coordBlockSlice
            (embedRegChartVec L hNf Λ_p (fun i ↦ z (e i))) idx)))))) =
      puncturedShellJacSum L hNf z₀ r_in n H n (flatHead D n z) +
        ∑ k ∈ Finset.range n,
          puncturedShellJacSum L hNf z₀ r_in n H k (flatLayerProj D n k z) := by
    rw [← Equiv.sum_comp (nonTreeIndexEquiv Nc Nf)]
    let f_jac : NonTreeLink4D Nc Nf → ℝ := fun w ↦
      Real.log (max ((1 / 2 : ℝ) ^ (blockFibreLieDim L))
        (haarExpJacobian (chartToLie (carrierRange L) (isClosed_carrierRange L)
          (WithLp.toLp 2 (coordBlockSlice (embedRegChartVec L hNf Λ_p (fun i ↦ z (e i)))
            (nonTreeIndexEquiv Nc Nf w))))))
    change (∑ w : NonTreeLink4D Nc Nf, f_jac w) = _
    have hzero_out : ∀ w : NonTreeLink4D Nc Nf, fineBlock4D hNf w.1.1 ∉ Λ_p →
        f_jac w = 0 := fun w hout ↦ by
      dsimp only [f_jac]
      rw [coordBlockSlice_embedRegChartVec_out L hNf Λ_p (fun i ↦ z (e i)) w hout]
      have h0 : WithLp.toLp 2 (0 : Fin (blockFibreLieDim L) → ℝ) = 0 := rfl
      rw [h0, map_zero, haarExpJacobian_zero,
        max_eq_right (pow_le_one₀ (by norm_num) (by norm_num)), Real.log_one]
    have hfilt_p : (∑ w : NonTreeLink4D Nc Nf, f_jac w) =
        ∑ w ∈ Finset.univ.filter (fun w : NonTreeLink4D Nc Nf ↦ fineBlock4D hNf w.1.1 ∈ Λ_p),
          f_jac w := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : fineBlock4D hNf w.1.1 ∈ Λ_p
      · simp [hw]
      · simp [hw, hzero_out w hw]
    rw [hfilt_p]
    have hpw_sh : (↑(Finset.range (n + 1)) : Set ℕ).PairwiseDisjoint
        (fun k ↦ Finset.univ.filter
          (fun w : NonTreeLink4D Nc Nf ↦
            fineBlock4D hNf w.1.1 ∈ puncturedShell4D z₀ r_in n H k)) := by
      intro k₁ _ k₂ _ hne
      refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
        Finset.disjoint_left.mp (puncturedShell_disjoint z₀ r_in n H hne)
          (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2
    have hbi_eq : Finset.univ.filter
          (fun w : NonTreeLink4D Nc Nf ↦ fineBlock4D hNf w.1.1 ∈ Λ_p) =
        (Finset.range (n + 1)).biUnion
          (fun k ↦ Finset.univ.filter
            (fun w : NonTreeLink4D Nc Nf ↦
              fineBlock4D hNf w.1.1 ∈ puncturedShell4D z₀ r_in n H k)) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Λ_p, ← puncturedOuterShells4D_top z₀ r_in n H,
        puncturedOuterShells4D, puncturedShell4D, annulusOuterShells4D, Finset.mem_sdiff]
      tauto
    rw [hbi_eq, Finset.sum_biUnion hpw_sh, Finset.sum_range_succ, add_comm]
    have hshell_jac : ∀ (k : ℕ) (_hk : k ≤ n),
        (∑ w ∈ Finset.univ.filter
            (fun w : NonTreeLink4D Nc Nf ↦
              fineBlock4D hNf w.1.1 ∈ puncturedShell4D z₀ r_in n H k),
          f_jac w) =
        puncturedShellJacSum L hNf z₀ r_in n H k (flatLayerProj D n k z) := by
      intro k hk
      unfold puncturedShellJacSum
      rw [← Equiv.sum_comp (regNonTreeIndexEquiv hNf (puncturedShell4D z₀ r_in n H k))]
      let eSub : NonTreeIn4D Nc Nf hNf (puncturedShell4D z₀ r_in n H k) ≃
          { w : NonTreeLink4D Nc Nf //
            w ∈ Finset.univ.filter
              (fun w ↦ fineBlock4D hNf w.1.1 ∈ puncturedShell4D z₀ r_in n H k) } :=
        { toFun := fun u ↦ ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩⟩
          invFun := fun u ↦ ⟨u.1, (Finset.mem_filter.mp u.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Finset.sum_coe_sort (Finset.univ.filter
        (fun w : NonTreeLink4D Nc Nf ↦
          fineBlock4D hNf w.1.1 ∈ puncturedShell4D z₀ r_in n H k)),
        ← Equiv.sum_comp eSub]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      change f_jac u.1 = _
      dsimp only [f_jac]
      have hout_u : fineBlock4D hNf u.1.1.1 ∈ puncturedOuterShells4D z₀ r_in n H n := by
        refine Finset.mem_sdiff.mpr ⟨?_, (Finset.mem_sdiff.mp u.2).2⟩
        simp only [annulusOuterShells4D]
        exact Finset.mem_biUnion.mpr
          ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), (Finset.mem_sdiff.mp u.2).1⟩
      have hmem_u : fineBlock4D hNf u.1.1.1 ∈ Λ_p := by
        dsimp only [Λ_p]; rw [← puncturedOuterShells4D_top z₀ r_in n H]; exact hout_u
      rw [coordBlockSlice_embedRegChartVec_in L hNf Λ_p (fun i ↦ z (e i)) u.1 hmem_u]
      congr 4; congr 1
      funext r
      rw [coordBlockSlice_annulusCoordPair_pasr, coordBlockSlice_annulusCoordPair_pasr]
      have hkey := puncturedOuterPairEquiv_reads_flatLayerProj L hNf z₀ r_in n H n z k hk
        u.1 u.2 hout_u r
      have hpair : e (annulusCoordPairEquiv4D L hNf Λ_p (⟨u.1, hmem_u⟩, r)) =
          puncturedOuterPairToFlatEquiv L hNf z₀ r_in n H n (⟨u.1, hout_u⟩, r) := by
        dsimp [e, puncturedChartEquivFlatDim]
        rw [(annulusCoordPairEquiv4D L hNf Λ_p).symm_apply_apply]
        rfl
      rw [← hkey, ← hpair]
    rw [hshell_jac n le_rfl, hproj_self]
    congr 1
    exact Finset.sum_congr rfl fun k hk ↦ hshell_jac k (Finset.mem_range.mp hk).le
  unfold regStapledChartNegLogDensity stapledChartNegLogDensity wilsonAction4D
  change (-(β * ∑ p : Plaquette4D Nf, matrixPlaq L (plaquetteHolonomy4D U_z p))) -
    Real.log (stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U_z
      (fun ℓ ↦ carrierOnto L (V ℓ))) - _ = _
  rw [hker_log, hp_split, hl_split, hjac_split, hp1_eq, hp2_eq, hp4_eq, hl1_eq, hl2_eq, hl4_eq,
    Finset.sum_congr rfl hp3_eq, Finset.sum_congr rfl hl3_eq,
    flatLayeredDensity_eq_sum_layers_pasr]
  dsimp only [puncturedExtConst, puncturedInnerPot, puncturedLayerCoupling, puncturedOuterPot,
    annulusExtConst, annulusOuterPot, V_bg, V_bg₁, Γ]
  rw [← hVbg_full]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private lemma boxProbExpect_add_const_pasr {D : ℕ} {a b : ℝ} (hlt : a < b) (c : ℝ)
    {W φ : (Fin D → ℝ) → ℝ} (hW : Continuous W) (hφ : Continuous φ) :
    boxProbExpect D a b (fun z ↦ c + W z) φ = boxProbExpect D a b W φ := by
  unfold boxProbExpect
  have hE : Continuous fun z : Fin D → ℝ ↦ Real.exp (-W z) := Real.continuous_exp.comp hW.neg
  have hnum : (fun z : Fin D → ℝ ↦ φ z * Real.exp (-(c + W z))) =
      fun z ↦ Real.exp (-c) * (φ z * Real.exp (-W z)) := by
    funext z; rw [neg_add, Real.exp_add]; ring
  have hden : (fun z : Fin D → ℝ ↦ Real.exp (-(c + W z))) =
      fun z ↦ Real.exp (-c) * Real.exp (-W z) := by
    funext z; rw [neg_add, Real.exp_add]
  rw [hnum, hden,
    boxIterIntegral_const_mul' (f := fun z ↦ φ z * Real.exp (-W z))
      hlt.le D (Real.exp (-c)) (hφ.mul hE),
    boxIterIntegral_const_mul' hlt.le D (Real.exp (-c)) hE,
    mul_div_mul_left _ _ (Real.exp_pos (-c)).ne']

/-- **`PASR1` (`boxProbExpect_punctured_eq_flatLayered`).**
    Carries `boxProbExpect` of `regStapledChartNegLogDensity` on `puncturedAnnulus4D z₀ r_in n H`
    directly onto `boxProbExpect` of `puncturedInnerPot (flatHead) + flatLayeredDensity`. -/
theorem boxProbExpect_punctured_eq_flatLayered
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
    {r_sf : ℝ} (hr : 0 < r_sf) (a β : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (V : Link4D Nc → G)
    {φ : (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in n H)) → ℝ) → ℝ}
    (hW_c : Continuous (regStapledChartNegLogDensity L hNf
      (puncturedAnnulus4D z₀ r_in n H) a β W_bg W_out V))
    (hφ : Continuous φ) :
    let Λ_p := puncturedAnnulus4D z₀ r_in n H
    let D := puncturedShellDim4D L hNf z₀ r_in n H
    let e := puncturedChartEquivFlatDim L hNf z₀ r_in n H
    boxProbExpect (regBlockFibreDim L hNf Λ_p) (-r_sf) r_sf
        (regStapledChartNegLogDensity L hNf Λ_p a β W_bg W_out V) φ =
      boxProbExpect (flatDim D n) (-r_sf) r_sf
        (fun z ↦ puncturedInnerPot L hNf z₀ r_in n H a β W_bg W_out V (flatHead D n z) +
          flatLayeredDensity D (puncturedLayerCoupling L hNf z₀ r_in n H a β W_bg W_out V)
            (fun _ ↦ puncturedOuterPot L hNf z₀ r_in n H a β W_bg W_out V) n 0 z)
        (fun z ↦ φ (fun i ↦ z (e i))) := by
  intro Λ_p D e
  have hlt : -r_sf < r_sf := by linarith
  have hre := (boxProbExpect_reindex hlt.le e.symm hW_c hφ).symm
  dsimp only [Equiv.symm_symm] at hre
  rw [hre]
  have heq : (fun z : Fin (flatDim D n) → ℝ ↦
      regStapledChartNegLogDensity L hNf Λ_p a β W_bg W_out V (fun i ↦ z (e i))) =
      fun z ↦ puncturedExtConst L hNf z₀ r_in n H a β W_bg W_out V +
        (puncturedInnerPot L hNf z₀ r_in n H a β W_bg W_out V (flatHead D n z) +
          flatLayeredDensity D (puncturedLayerCoupling L hNf z₀ r_in n H a β W_bg W_out V)
            (fun _ ↦ puncturedOuterPot L hNf z₀ r_in n H a β W_bg W_out V) n 0 z) := by
    funext z
    rw [regStapledChartNegLogDensity_punctured_eq_flatLayered, add_assoc]
  have hWc_re : Continuous (fun z : Fin (flatDim D n) → ℝ ↦
      regStapledChartNegLogDensity L hNf Λ_p a β W_bg W_out V (fun i ↦ z (e i))) :=
    hW_c.comp (continuous_pi fun i ↦ continuous_apply (e i))
  have hW_lay_c : Continuous (fun z : Fin (flatDim D n) → ℝ ↦
      puncturedInnerPot L hNf z₀ r_in n H a β W_bg W_out V (flatHead D n z) +
        flatLayeredDensity D (puncturedLayerCoupling L hNf z₀ r_in n H a β W_bg W_out V)
          (fun _ ↦ puncturedOuterPot L hNf z₀ r_in n H a β W_bg W_out V) n 0 z) := by
    have hsub : (fun z : Fin (flatDim D n) → ℝ ↦
        puncturedInnerPot L hNf z₀ r_in n H a β W_bg W_out V (flatHead D n z) +
          flatLayeredDensity D (puncturedLayerCoupling L hNf z₀ r_in n H a β W_bg W_out V)
            (fun _ ↦ puncturedOuterPot L hNf z₀ r_in n H a β W_bg W_out V) n 0 z) =
        fun z ↦
          regStapledChartNegLogDensity L hNf Λ_p a β W_bg W_out V (fun i ↦ z (e i)) -
          puncturedExtConst L hNf z₀ r_in n H a β W_bg W_out V := by
      funext z; have hz := congrFun heq z; linarith
    rw [hsub]
    exact hWc_re.sub continuous_const
  change boxProbExpect (flatDim D n) (-r_sf) r_sf
      (fun z ↦ regStapledChartNegLogDensity L hNf Λ_p a β W_bg W_out V (fun i ↦ z (e i)))
      (fun z ↦ φ (fun i ↦ z (e i))) = _
  rw [heq]
  exact boxProbExpect_add_const_pasr hlt _ hW_lay_c
    (hφ.comp (continuous_pi fun i ↦ continuous_apply (e i)))

private lemma shiftSite4D_blockSite4D_false_pasr {Nc Nf : Fin 4 → ℕ}
    (z : Site4D Nc) {ξ : Fin 4 → Bool} {ν : Fin 4} (hξ : ξ ν = false) :
    shiftSite4D (blockSite4D (Nf := Nf) z ξ) ν =
      blockSite4D (Nf := Nf) z (Function.update ξ ν true) := by
  funext ρ
  by_cases h : ρ = ν
  · subst h; simp [shiftSite4D, blockSite4D, fineOffset, boolStep, hξ]
  · simp [shiftSite4D, blockSite4D, fineOffset, h]

private lemma condStepSite_blockSite4D_false_pasr {Nc Nf : Fin 4 → ℕ}
    (z : Site4D Nc) {ξ : Fin 4 → Bool} {ν : Fin 4} (b : Bool)
    (hb : b = true → ξ ν = false) :
    condStepSite (blockSite4D (Nf := Nf) z ξ) ν b =
      blockSite4D (Nf := Nf) z (Function.update ξ ν (b || ξ ν)) := by
  cases b
  · simp only [condStepSite, Bool.cond_false, Bool.false_or]
    rw [Function.update_eq_self]
  · dsimp only [condStepSite, Bool.cond_true, Bool.true_or]
    exact shiftSite4D_blockSite4D_false_pasr z (hb rfl)

private lemma frobNorm_unitary_mul_left_pasr {d : ℕ}
    (U : Matrix.unitaryGroup (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (U.1 * A) = frobNorm A := by
  have hsq : frobNorm (U.1 * A) ^ 2 = frobNorm A ^ 2 := by
    have huu : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
    rw [← frobInner_self_eq_frobNorm_sq, ← frobInner_self_eq_frobNorm_sq]
    unfold frobInner
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (U.1ᴴ) U.1 A, huu, Matrix.one_mul]
  nlinarith [frobNorm_nonneg (U.1 * A), frobNorm_nonneg A]

private lemma frobNorm_unitary_mul_right_pasr {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    frobNorm (A * U.1) = frobNorm A := by
  rw [← frobNorm_conjTranspose (A * U.1), Matrix.conjTranspose_mul,
    frobNorm_unitary_mul_left_pasr ⟨U.1ᴴ, (U⁻¹).2⟩ Aᴴ, frobNorm_conjTranspose]

private lemma frobNorm_sub_mul_carrier_pasr
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (A B C D : carrierRange L) :
    frobNorm ((A * C).1.1 - (B * D).1.1) ≤
      frobNorm (A.1.1 - B.1.1) + frobNorm (C.1.1 - D.1.1) := by
  have hid : A.1.1 * C.1.1 - B.1.1 * D.1.1 =
      A.1.1 * (C.1.1 - D.1.1) + (A.1.1 - B.1.1) * D.1.1 := by
    simp [Matrix.mul_sub, Matrix.sub_mul]
  change frobNorm (A.1.1 * C.1.1 - B.1.1 * D.1.1) ≤ _
  rw [hid]
  have h1 := frobNorm_add_le (A.1.1 * (C.1.1 - D.1.1)) ((A.1.1 - B.1.1) * D.1.1)
  rw [frobNorm_unitary_mul_left_pasr A.1 (C.1.1 - D.1.1),
    frobNorm_unitary_mul_right_pasr (A.1.1 - B.1.1) D.1] at h1
  linarith

private lemma fwdTransPath_frob_diff_le_four_pasr
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {U₁ U₂ : Link4D Nf → carrierRange L} (w : Site4D Nc) {δ : ℝ} (hδ : 0 ≤ δ)
    (hU : ∀ e : Link4D Nf, fineBlock4D hNf e.1 = w →
      frobNorm ((U₁ e).1.1 - (U₂ e).1.1) ≤ δ)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    frobNorm ((fwdTransPath U₁ (dblSite4D (Nf := Nf) w) η σ).1.1 -
      (fwdTransPath U₂ (dblSite4D (Nf := Nf) w) η σ).1.1) ≤ 4 * δ := by
  let ζ0 : Fin 4 → Bool := fun _ ↦ false
  let ζ1 : Fin 4 → Bool := Function.update ζ0 (σ 0) (η (σ 0) || ζ0 (σ 0))
  let ζ2 : Fin 4 → Bool := Function.update ζ1 (σ 1) (η (σ 1) || ζ1 (σ 1))
  let ζ3 : Fin 4 → Bool := Function.update ζ2 (σ 2) (η (σ 2) || ζ2 (σ 2))
  have h1_ζ : η (σ 1) = true → ζ1 (σ 1) = false := fun _ ↦ by
    have hne : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    simp [ζ1, ζ0, hne]
  have h2_ζ : η (σ 2) = true → ζ2 (σ 2) = false := fun _ ↦ by
    have hne21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    simp [ζ2, ζ1, ζ0, hne21, hne20]
  have hy0 : dblSite4D (Nf := Nf) w = blockSite4D (Nf := Nf) w ζ0 :=
    (blockSite4D_zeroParity w).symm
  have hs0 := condStepSite_blockSite4D_false_pasr (Nf := Nf) w (ξ := ζ0) (ν := σ 0)
    (η (σ 0)) (fun _ ↦ rfl)
  have hs1 := condStepSite_blockSite4D_false_pasr (Nf := Nf) w (ξ := ζ1) (ν := σ 1)
    (η (σ 1)) h1_ζ
  have hs2 := condStepSite_blockSite4D_false_pasr (Nf := Nf) w (ξ := ζ2) (ν := σ 2)
    (η (σ 2)) h2_ζ
  have hstep : ∀ (ζ : Fin 4 → Bool) (ν : Fin 4) (b : Bool),
      frobNorm ((condStepHol U₁ (blockSite4D (Nf := Nf) w ζ) ν b).1.1 -
        (condStepHol U₂ (blockSite4D (Nf := Nf) w ζ) ν b).1.1) ≤ δ := fun ζ ν b ↦ by
    cases b
    · dsimp only [condStepHol, Bool.cond_false]
      rw [sub_self, frobNorm_zero]; exact hδ
    · dsimp only [condStepHol, Bool.cond_true]
      exact hU _ (fineBlock4D_blockSite4D hNf w ζ)
  unfold fwdTransPath
  dsimp only
  rw [hy0, hs0, hs1, hs2]
  have m1 := frobNorm_sub_mul_carrier_pasr L
    (condStepHol U₁ (blockSite4D w ζ0) (σ 0) (η (σ 0)))
    (condStepHol U₂ (blockSite4D w ζ0) (σ 0) (η (σ 0)))
    (condStepHol U₁ (blockSite4D w ζ1) (σ 1) (η (σ 1)))
    (condStepHol U₂ (blockSite4D w ζ1) (σ 1) (η (σ 1)))
  have m2 := frobNorm_sub_mul_carrier_pasr L
    (condStepHol U₁ (blockSite4D w ζ0) (σ 0) (η (σ 0)) *
      condStepHol U₁ (blockSite4D w ζ1) (σ 1) (η (σ 1)))
    (condStepHol U₂ (blockSite4D w ζ0) (σ 0) (η (σ 0)) *
      condStepHol U₂ (blockSite4D w ζ1) (σ 1) (η (σ 1)))
    (condStepHol U₁ (blockSite4D w ζ2) (σ 2) (η (σ 2)))
    (condStepHol U₂ (blockSite4D w ζ2) (σ 2) (η (σ 2)))
  have m3 := frobNorm_sub_mul_carrier_pasr L
    (condStepHol U₁ (blockSite4D w ζ0) (σ 0) (η (σ 0)) *
      condStepHol U₁ (blockSite4D w ζ1) (σ 1) (η (σ 1)) *
      condStepHol U₁ (blockSite4D w ζ2) (σ 2) (η (σ 2)))
    (condStepHol U₂ (blockSite4D w ζ0) (σ 0) (η (σ 0)) *
      condStepHol U₂ (blockSite4D w ζ1) (σ 1) (η (σ 1)) *
      condStepHol U₂ (blockSite4D w ζ2) (σ 2) (η (σ 2)))
    (condStepHol U₁ (blockSite4D w ζ3) (σ 3) (η (σ 3)))
    (condStepHol U₂ (blockSite4D w ζ3) (σ 3) (η (σ 3)))
  linarith [hstep ζ0 (σ 0) (η (σ 0)), hstep ζ1 (σ 1) (η (σ 1)),
    hstep ζ2 (σ 2) (η (σ 2)), hstep ζ3 (σ 3) (η (σ 3))]

private lemma stapledPathHolonomy_frob_diff_le_pasr
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {U₁ U₂ : Link4D Nf → carrierRange L} (ℓ : Link4D Nc)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (h1 : ∀ e : Link4D Nf, fineBlock4D hNf e.1 = ℓ.1 →
      frobNorm ((U₁ e).1.1 - (U₂ e).1.1) ≤ δ₁)
    (h2 : ∀ e : Link4D Nf, fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2 →
      frobNorm ((U₁ e).1.1 - (U₂ e).1.1) ≤ δ₂)
    {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2) (σ : Equiv.Perm (Fin 4)) :
    frobNorm ((stapledPathHolonomy U₁ ℓ η σ).1.1 -
      (stapledPathHolonomy U₂ ℓ η σ).1.1) ≤ 6 * δ₁ + 4 * δ₂ := by
  have hη0 : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
  have hf1 := fwdTransPath_frob_diff_le_four_pasr L hNf ℓ.1 hδ₁ h1 η σ
  have hf2 := fwdTransPath_frob_diff_le_four_pasr L hNf (shiftSite4D ℓ.1 ℓ.2) hδ₂ h2 η σ
  have hl1 : frobNorm ((U₁ (blockSite4D ℓ.1 η, ℓ.2)).1.1 -
      (U₂ (blockSite4D ℓ.1 η, ℓ.2)).1.1) ≤ δ₁ :=
    h1 _ (fineBlock4D_blockSite4D hNf ℓ.1 η)
  have hl2 : frobNorm ((U₁ (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2)).1.1 -
      (U₂ (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2)).1.1) ≤ δ₁ := by
    rw [shiftSite4D_blockSite4D_false_pasr ℓ.1 hη0]
    exact h1 _ (fineBlock4D_blockSite4D hNf ℓ.1 _)
  have hlong := frobNorm_sub_mul_carrier_pasr L
    (U₁ (blockSite4D ℓ.1 η, ℓ.2)) (U₂ (blockSite4D ℓ.1 η, ℓ.2))
    (U₁ (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2))
    (U₂ (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2))
  have hstart : frobNorm ((stapledStartFactor U₁ ℓ η σ).1.1 -
      (stapledStartFactor U₂ ℓ η σ).1.1) ≤ 6 * δ₁ := by
    have htot := frobNorm_sub_mul_carrier_pasr L
      (fwdTransPath U₁ (dblSite4D ℓ.1) η σ) (fwdTransPath U₂ (dblSite4D ℓ.1) η σ)
      (longTwoStep U₁ (blockSite4D ℓ.1 η) ℓ.2) (longTwoStep U₂ (blockSite4D ℓ.1 η) ℓ.2)
    unfold stapledStartFactor longTwoStep
    unfold longTwoStep at htot
    linarith
  have hend : frobNorm (((stapledEndFactor U₁ ℓ η σ)⁻¹).1.1 -
      ((stapledEndFactor U₂ ℓ η σ)⁻¹).1.1) ≤ 4 * δ₂ := by
    have hinv : frobNorm (((stapledEndFactor U₁ ℓ η σ)⁻¹).1.1 -
        ((stapledEndFactor U₂ ℓ η σ)⁻¹).1.1) =
        frobNorm ((stapledEndFactor U₁ ℓ η σ).1.1 - (stapledEndFactor U₂ ℓ η σ).1.1) := by
      change frobNorm ((stapledEndFactor U₁ ℓ η σ).1.1ᴴ -
        (stapledEndFactor U₂ ℓ η σ).1.1ᴴ) = _
      rw [← Matrix.conjTranspose_sub, frobNorm_conjTranspose]
    rw [hinv]; exact hf2
  rw [stapledPathHolonomy_eq_start_mul_end_inv U₁, stapledPathHolonomy_eq_start_mul_end_inv U₂]
  have hmul := frobNorm_sub_mul_carrier_pasr L
    (stapledStartFactor U₁ ℓ η σ) (stapledStartFactor U₂ ℓ η σ)
    (stapledEndFactor U₁ ℓ η σ)⁻¹ (stapledEndFactor U₂ ℓ η σ)⁻¹
  linarith

private def blockNonTreeDelta_pasr
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_s : Finset (Site4D Nc))
    (v₁ v₀ : Fin (regBlockFibreDim L hNf Λ_s) → ℝ) (w : Site4D Nc) : ℝ :=
  (3 / 2 : ℝ) * Real.sqrt
    (∑ u ∈ Finset.univ.filter
        (fun u : NonTreeIn4D Nc Nf hNf Λ_s ↦ fineBlock4D hNf u.1.1.1 = w),
      ∑ r : Fin (blockFibreLieDim L),
        (v₁ (annulusCoordPairEquiv4D L hNf Λ_s (u, r)) -
          v₀ (annulusCoordPairEquiv4D L hNf Λ_s (u, r))) ^ 2)

private lemma blockNonTreeDelta_props_pasr
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_s : Finset (Site4D Nc))
    {r_sf : ℝ} (hr_sf : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16)
    {v₁ v₀ : Fin (regBlockFibreDim L hNf Λ_s) → ℝ}
    (hv₁ : ∀ j, v₁ j ∈ Set.Icc (-r_sf) r_sf)
    (hv₀ : ∀ j, v₀ j ∈ Set.Icc (-r_sf) r_sf) :
    (∀ w : Site4D Nc, 0 ≤ blockNonTreeDelta_pasr L hNf Λ_s v₁ v₀ w) ∧
    (∀ w : Site4D Nc, blockNonTreeDelta_pasr L hNf Λ_s v₁ v₀ w ≤ 2) ∧
    (∑ w : Site4D Nc, (blockNonTreeDelta_pasr L hNf Λ_s v₁ v₀ w) ^ 2) =
      (9 / 4 : ℝ) * ∑ j : Fin (regBlockFibreDim L hNf Λ_s), (v₁ j - v₀ j) ^ 2 ∧
    (∀ (V_bg : Link4D Nf → carrierRange L)
      (s s' : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → s' ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (w : Site4D Nc) (e : Link4D Nf), fineBlock4D hNf e.1 = w →
        let vs := fun τ : ℝ ↦ fun j ↦ (1 - τ) * v₀ j + τ * v₁ j
        frobNorm ((blockFibreGroupField L Nc Nf V_bg
              (embedRegChartVec L hNf Λ_s (vs s')) e).1.1 -
            (blockFibreGroupField L Nc Nf V_bg
              (embedRegChartVec L hNf Λ_s (vs s)) e).1.1) ≤
          blockNonTreeDelta_pasr L hNf Λ_s v₁ v₀ w * |s' - s|) := by
  let m := blockFibreLieDim L
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  refine ⟨fun w ↦ by unfold blockNonTreeDelta_pasr; positivity,
    fun w ↦ ?_, ?_, fun V_bg s s' hs hs' w e hew ↦ ?_⟩
  · by_cases hD0 : regBlockFibreDim L hNf Λ_s = 0
    · unfold blockNonTreeDelta_pasr
      have hemp : (Finset.univ.filter
          (fun u : NonTreeIn4D Nc Nf hNf Λ_s ↦ fineBlock4D hNf u.1.1.1 = w)) = ∅ := by
        ext u
        exact False.elim (Fin.elim0 (hD0 ▸ annulusCoordPairEquiv4D L hNf Λ_s
          (u, ⟨0, lt_of_lt_of_le (by norm_num : 0 < 3) (three_le_finrank_lieTangent L)⟩)))
      rw [hemp]; simp
    · have hrsf_nn : 0 ≤ r_sf := by
        have h0 := hv₀ ⟨0, Nat.pos_of_ne_zero hD0⟩; linarith [h0.1, h0.2]
      have hcard64 : (Finset.univ.filter
          (fun u : NonTreeIn4D Nc Nf hNf Λ_s ↦ fineBlock4D hNf u.1.1.1 = w)).card ≤ 64 := by
        let f : (Fin 4 → Bool) × Fin 4 → Link4D Nf :=
          fun p ↦ (blockSite4D (Nf := Nf) w p.1, p.2)
        have hsub : (Finset.univ.filter
            (fun u : NonTreeIn4D Nc Nf hNf Λ_s ↦ fineBlock4D hNf u.1.1.1 = w)).image
              (fun u ↦ u.1.1) ⊆ Finset.univ.image f := fun e_f hef ↦ by
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hef
          have huw : ((blockSiteEquiv hNf).symm u.1.1.1).1 = w := (Finset.mem_filter.mp hu).2
          refine Finset.mem_image.mpr ⟨(((blockSiteEquiv hNf).symm u.1.1.1).2, u.1.1.2),
            Finset.mem_univ _, ?_⟩
          apply Prod.ext
          · change blockSite4D (Nf := Nf) w ((blockSiteEquiv hNf).symm u.1.1.1).2 = u.1.1.1
            rw [← huw]; exact (blockSiteEquiv hNf).apply_symm_apply u.1.1.1
          · rfl
        have hinj : Set.InjOn (fun u : NonTreeIn4D Nc Nf hNf Λ_s ↦ u.1.1) ↑(Finset.univ.filter
            (fun u : NonTreeIn4D Nc Nf hNf Λ_s ↦ fineBlock4D hNf u.1.1.1 = w)) :=
          fun u₁ _ u₂ _ h ↦ Subtype.ext (Subtype.ext h)
        have hc : Fintype.card ((Fin 4 → Bool) × Fin 4) = 64 := by decide
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [hc]))
      have hsum_le : (∑ u ∈ Finset.univ.filter
            (fun u : NonTreeIn4D Nc Nf hNf Λ_s ↦ fineBlock4D hNf u.1.1.1 = w),
          ∑ r : Fin m, (v₁ (annulusCoordPairEquiv4D L hNf Λ_s (u, r)) -
            v₀ (annulusCoordPairEquiv4D L hNf Λ_s (u, r))) ^ 2) ≤ 1 := by
        have hinner : ∀ u : NonTreeIn4D Nc Nf hNf Λ_s,
            (∑ r : Fin m, (v₁ (annulusCoordPairEquiv4D L hNf Λ_s (u, r)) -
              v₀ (annulusCoordPairEquiv4D L hNf Λ_s (u, r))) ^ 2) ≤
            4 * (Real.sqrt (m : ℝ) * r_sf) ^ 2 := fun u ↦ by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
          refine (Finset.sum_le_sum (g := fun _ ↦ 4 * r_sf ^ 2) fun r _ ↦ ?_).trans_eq ?_
          · have b1 := hv₁ (annulusCoordPairEquiv4D L hNf Λ_s (u, r))
            have b0 := hv₀ (annulusCoordPairEquiv4D L hNf Λ_s (u, r))
            nlinarith [b1.1, b1.2, b0.1, b0.2, hrsf_nn]
          · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        let S_w := Finset.univ.filter
          (fun u : NonTreeIn4D Nc Nf hNf Λ_s ↦ fineBlock4D hNf u.1.1.1 = w)
        have hSw64 : (S_w.card : ℝ) ≤ 64 := by exact_mod_cast hcard64
        have htot := (Finset.sum_le_sum (s := S_w)
          (g := fun _ ↦ 4 * (Real.sqrt (m : ℝ) * r_sf) ^ 2) fun u _ ↦ hinner u).trans
          (by
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hSw64 (by positivity))
        have hmr : (Real.sqrt (m : ℝ) * r_sf) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hr_sf 2
        nlinarith
      unfold blockNonTreeDelta_pasr
      have hsq1 : Real.sqrt (∑ u ∈ Finset.univ.filter
            (fun u : NonTreeIn4D Nc Nf hNf Λ_s ↦ fineBlock4D hNf u.1.1.1 = w),
          ∑ r : Fin m, (v₁ (annulusCoordPairEquiv4D L hNf Λ_s (u, r)) -
            v₀ (annulusCoordPairEquiv4D L hNf Λ_s (u, r))) ^ 2) ≤ 1 := by
        simpa using Real.sqrt_le_sqrt hsum_le
      linarith
  · have hpt : ∀ w : Site4D Nc, (blockNonTreeDelta_pasr L hNf Λ_s v₁ v₀ w) ^ 2 =
        (9 / 4 : ℝ) * ∑ u ∈ Finset.univ.filter
          (fun u : NonTreeIn4D Nc Nf hNf Λ_s ↦ fineBlock4D hNf u.1.1.1 = w),
          ∑ r : Fin m, (v₁ (annulusCoordPairEquiv4D L hNf Λ_s (u, r)) -
            v₀ (annulusCoordPairEquiv4D L hNf Λ_s (u, r))) ^ 2 := fun w ↦ by
      unfold blockNonTreeDelta_pasr
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        sq_nonneg _)]
      ring
    simp_rw [hpt, ← Finset.mul_sum]
    congr 1
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (NonTreeIn4D Nc Nf hNf Λ_s)))
      (t := (Finset.univ : Finset (Site4D Nc)))
      (g := fun u ↦ fineBlock4D hNf u.1.1.1)
      (fun _ _ ↦ Finset.mem_univ _)
      (f := fun u ↦ ∑ r : Fin m,
        (v₁ (annulusCoordPairEquiv4D L hNf Λ_s (u, r)) -
          v₀ (annulusCoordPairEquiv4D L hNf Λ_s (u, r))) ^ 2)
    change (∑ w ∈ Finset.univ, _) = _
    rw [hfib]
    change (∑ u : NonTreeIn4D Nc Nf hNf Λ_s, _) = _
    rw [← Fintype.sum_prod_type (fun x ↦
        (v₁ (annulusCoordPairEquiv4D L hNf Λ_s x) -
          v₀ (annulusCoordPairEquiv4D L hNf Λ_s x)) ^ 2),
      Equiv.sum_comp (annulusCoordPairEquiv4D L hNf Λ_s) (fun j ↦ (v₁ j - v₀ j) ^ 2)]
  · intro vs
    have hvs_in : ∀ {τ : ℝ}, τ ∈ Set.Icc (0 : ℝ) 1 →
        ∀ j, vs τ j ∈ Set.Icc (-r_sf) r_sf := fun {τ} hτ j ↦
      ⟨by dsimp [vs]; nlinarith [(hv₀ j).1, (hv₁ j).1, hτ.1, hτ.2],
       by dsimp [vs]; nlinarith [(hv₀ j).2, (hv₁ j).2, hτ.1, hτ.2]⟩
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · by_cases hw_in : w ∈ Λ_s
      · have he_in : fineBlock4D hNf e.1 ∈ Λ_s := hew ▸ hw_in
        let u₀ : NonTreeIn4D Nc Nf hNf Λ_s := ⟨⟨e, he⟩, he_in⟩
        have hslice_tenth : ∀ {τ : ℝ}, τ ∈ Set.Icc (0 : ℝ) 1 →
            ‖WithLp.toLp 2 (coordBlockSlice (vs τ) (regNonTreeIndexEquiv hNf Λ_s u₀))‖ ≤
              1 / 10 := by
          intro τ hτ
          have hrsf_nn : 0 ≤ r_sf := by
            have b := hv₀ (annulusCoordPairEquiv4D L hNf Λ_s
              (u₀, ⟨0, lt_of_lt_of_le (by norm_num : 0 < 3) (three_le_finrank_lieTangent L)⟩))
            linarith [b.1, b.2]
          have hsq : ‖WithLp.toLp 2 (coordBlockSlice (vs τ)
              (regNonTreeIndexEquiv hNf Λ_s u₀))‖ ^ 2 ≤ (Real.sqrt (m : ℝ) * r_sf) ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
            refine (Finset.sum_le_sum (g := fun _ ↦ r_sf ^ 2) fun r _ ↦ ?_).trans_eq ?_
            · change (coordBlockSlice (vs τ) (regNonTreeIndexEquiv hNf Λ_s u₀) r) ^ 2 ≤ r_sf ^ 2
              rw [coordBlockSlice_annulusCoordPair_pasr]
              have b := hvs_in hτ (annulusCoordPairEquiv4D L hNf Λ_s (u₀, r))
              nlinarith [b.1, b.2, hrsf_nn]
            · simp [Finset.sum_const, nsmul_eq_mul, m]
          have habs := sq_le_sq.mp hsq
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at habs
          exact habs.trans (hr_sf.trans (by norm_num))
        have hgf : ∀ τ : ℝ, blockFibreGroupField L Nc Nf V_bg
            (embedRegChartVec L hNf Λ_s (vs τ)) e =
            V_bg e * expEucl H hCl (WithLp.toLp 2
              (coordBlockSlice (vs τ) (regNonTreeIndexEquiv hNf Λ_s u₀))) := fun τ ↦ by
          unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
          rw [dite_pos_pasr he, coordBlockSlice_embedRegChartVec_in L hNf Λ_s (vs τ) ⟨e, he⟩ he_in]
        rw [hgf s', hgf s]
        have hm : ((V_bg e * expEucl H hCl (WithLp.toLp 2
              (coordBlockSlice (vs s') (regNonTreeIndexEquiv hNf Λ_s u₀)))).1.1 -
            (V_bg e * expEucl H hCl (WithLp.toLp 2
              (coordBlockSlice (vs s) (regNonTreeIndexEquiv hNf Λ_s u₀)))).1.1) =
            (V_bg e).1.1 * ((expEucl H hCl (WithLp.toLp 2
              (coordBlockSlice (vs s') (regNonTreeIndexEquiv hNf Λ_s u₀)))).1.1 -
            (expEucl H hCl (WithLp.toLp 2
              (coordBlockSlice (vs s) (regNonTreeIndexEquiv hNf Λ_s u₀)))).1.1) := by
          change (V_bg e).1.1 * _ - (V_bg e).1.1 * _ = _
          rw [← Matrix.mul_sub]
        rw [hm, frobNorm_unitary_mul_left_pasr (V_bg e).1]
        have hbi := (expEucl_biLipschitz_tenth H hCl (hslice_tenth hs') (hslice_tenth hs)).2
        refine hbi.trans ?_
        have hnorm_eq : ‖WithLp.toLp 2 (coordBlockSlice (vs s')
              (regNonTreeIndexEquiv hNf Λ_s u₀)) -
            WithLp.toLp 2 (coordBlockSlice (vs s)
              (regNonTreeIndexEquiv hNf Λ_s u₀))‖ =
            |s' - s| * Real.sqrt (∑ r : Fin m,
              (v₁ (annulusCoordPairEquiv4D L hNf Λ_s (u₀, r)) -
                v₀ (annulusCoordPairEquiv4D L hNf Λ_s (u₀, r))) ^ 2) := by
          have hsq : ‖WithLp.toLp 2 (coordBlockSlice (vs s')
                (regNonTreeIndexEquiv hNf Λ_s u₀)) -
              WithLp.toLp 2 (coordBlockSlice (vs s)
                (regNonTreeIndexEquiv hNf Λ_s u₀))‖ ^ 2 =
              (s' - s) ^ 2 * ∑ r : Fin m,
                (v₁ (annulusCoordPairEquiv4D L hNf Λ_s (u₀, r)) -
                  v₀ (annulusCoordPairEquiv4D L hNf Λ_s (u₀, r))) ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            change (coordBlockSlice (vs s') (regNonTreeIndexEquiv hNf Λ_s u₀) r -
              coordBlockSlice (vs s) (regNonTreeIndexEquiv hNf Λ_s u₀) r) ^ 2 = _
            rw [coordBlockSlice_annulusCoordPair_pasr, coordBlockSlice_annulusCoordPair_pasr]
            dsimp only [vs]; ring
          rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_sq_eq_abs]
        rw [hnorm_eq]
        have hle_sum : Real.sqrt (∑ r : Fin m,
              (v₁ (annulusCoordPairEquiv4D L hNf Λ_s (u₀, r)) -
                v₀ (annulusCoordPairEquiv4D L hNf Λ_s (u₀, r))) ^ 2) ≤
            Real.sqrt (∑ u ∈ Finset.univ.filter
                (fun u : NonTreeIn4D Nc Nf hNf Λ_s ↦ fineBlock4D hNf u.1.1.1 = w),
              ∑ r : Fin m, (v₁ (annulusCoordPairEquiv4D L hNf Λ_s (u, r)) -
                v₀ (annulusCoordPairEquiv4D L hNf Λ_s (u, r))) ^ 2) :=
          Real.sqrt_le_sqrt (Finset.single_le_sum
            (f := fun u : NonTreeIn4D Nc Nf hNf Λ_s ↦
              ∑ r : Fin m, (v₁ (annulusCoordPairEquiv4D L hNf Λ_s (u, r)) -
                v₀ (annulusCoordPairEquiv4D L hNf Λ_s (u, r))) ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hew⟩))
        unfold blockNonTreeDelta_pasr
        have hm2 := mul_le_mul_of_nonneg_left hle_sum
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) (abs_nonneg (s' - s)))
        linarith
      · have he_out : fineBlock4D hNf e.1 ∉ Λ_s := hew ▸ hw_in
        rw [((embedRegChartVec_laws L hNf Λ_s).2.2.2.2.2 V_bg (vs s') e he_out).2,
          ((embedRegChartVec_laws L hNf Λ_s).2.2.2.2.2 V_bg (vs s) e he_out).2,
          sub_self, frobNorm_zero]
        unfold blockNonTreeDelta_pasr; positivity
    · have htr : ∀ τ : ℝ, blockFibreGroupField L Nc Nf V_bg
          (embedRegChartVec L hNf Λ_s (vs τ)) e = V_bg e := fun τ ↦ by
        unfold blockFibreGroupField blockFibreEuclField extendTreeZero
        rw [dite_neg_pasr he, expEucl_zero, mul_one]
      rw [htr s', htr s, sub_self, frobNorm_zero]
      unfold blockNonTreeDelta_pasr; positivity

private lemma puncturedTwoShell_off_eq_pasr
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc)) (k : ℕ)
    (V_bg : Link4D Nf → carrierRange L)
    (y : Fin (puncturedShellDim4D L hNf z₀ r_in n H (k + 1)) → ℝ)
    (x : Fin (puncturedShellDim4D L hNf z₀ r_in n H k) → ℝ) (e_f : Link4D Nf) :
    (fineBlock4D hNf e_f.1 ∉ puncturedShell4D z₀ r_in n H (k + 1) →
      blockFibreGroupField L Nc Nf V_bg
          (embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H (k + 1)) y +
            embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H k) x) e_f =
        blockFibreGroupField L Nc Nf V_bg
          (embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H k) x) e_f) ∧
    (fineBlock4D hNf e_f.1 ∉ puncturedShell4D z₀ r_in n H k →
      blockFibreGroupField L Nc Nf V_bg
          (embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H (k + 1)) y +
            embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H k) x) e_f =
        blockFibreGroupField L Nc Nf V_bg
          (embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H (k + 1)) y) e_f) := by
  refine ⟨fun hn1 ↦ ?_, fun hn0 ↦ ?_⟩
  · by_cases he : e_f ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
      rw [dite_pos_pasr he, dite_pos_pasr he]
      congr 3; funext r
      have hz1 : coordBlockSlice
          (embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H (k + 1)) y)
          (nonTreeIndexEquiv Nc Nf ⟨e_f, he⟩) r = 0 := by
        rw [coordBlockSlice_embedRegChartVec_out L hNf _ y ⟨e_f, he⟩ hn1]; rfl
      change coordBlockSlice
          (embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H (k + 1)) y)
          (nonTreeIndexEquiv Nc Nf ⟨e_f, he⟩) r + _ = _
      rw [hz1, zero_add]; rfl
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero
      rw [dite_neg_pasr he, dite_neg_pasr he]
  · by_cases he : e_f ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
      rw [dite_pos_pasr he, dite_pos_pasr he]
      congr 3; funext r
      have hz0 : coordBlockSlice
          (embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H k) x)
          (nonTreeIndexEquiv Nc Nf ⟨e_f, he⟩) r = 0 := by
        rw [coordBlockSlice_embedRegChartVec_out L hNf _ x ⟨e_f, he⟩ hn0]; rfl
      change _ + coordBlockSlice
          (embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H k) x)
          (nonTreeIndexEquiv Nc Nf ⟨e_f, he⟩) r = _
      rw [hz0, add_zero]; rfl
    · unfold blockFibreGroupField blockFibreEuclField extendTreeZero
      rw [dite_neg_pasr he, dite_neg_pasr he]

private lemma puncturedTwoShell_bond_move_pasr
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc)) (k : ℕ)
    {r_sf : ℝ} (hrsf_nn : 0 ≤ r_sf)
    (hr_sf10 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 10)
    (V_bg₁ : Link4D Nf → carrierRange L)
    (ysv : Fin (puncturedShellDim4D L hNf z₀ r_in n H (k + 1)) → ℝ)
    (hys_i : ∀ j, ysv j ∈ Set.Icc (-r_sf) r_sf)
    (xtv : Fin (puncturedShellDim4D L hNf z₀ r_in n H k) → ℝ)
    (hxt_i : ∀ j, xtv j ∈ Set.Icc (-r_sf) r_sf)
    (e : Link4D Nf) :
    frobNorm ((blockFibreGroupField L Nc Nf V_bg₁
        (embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H (k + 1)) ysv +
          embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H k) xtv) e).1.1 -
      (V_bg₁ e).1.1) ≤
      (3 / 2 : ℝ) * (Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) := by
  let S_p1 := puncturedShell4D z₀ r_in n H (k + 1)
  let S_p0 := puncturedShell4D z₀ r_in n H k
  have hdisj_p := puncturedShell_disjoint z₀ r_in n H (Nat.succ_ne_self k)
  have hbox : ∀ i, (embedRegChartVec L hNf S_p1 ysv +
      embedRegChartVec L hNf S_p0 xtv) i ∈ Set.Icc (-r_sf) r_sf := fun i ↦ by
    let w_nt := (nonTreeIndexEquiv Nc Nf).symm
      ⟨i.1 / blockFibreLieDim L,
        (Nat.div_lt_iff_lt_mul (lt_of_lt_of_le (by norm_num : 0 < 3)
          (three_le_finrank_lieTangent L))).mpr i.2⟩
    let r_nt : Fin (blockFibreLieDim L) :=
      ⟨i.1 % blockFibreLieDim L, Nat.mod_lt i.1
        (lt_of_lt_of_le (by norm_num : 0 < 3) (three_le_finrank_lieTangent L))⟩
    have hi_eq : ∀ v : Fin (blockFibreDim L Nc Nf) → ℝ,
        v i = coordBlockSlice v (nonTreeIndexEquiv Nc Nf w_nt) r_nt := fun v ↦ by
      dsimp only [coordBlockSlice, w_nt, r_nt]
      rw [(nonTreeIndexEquiv Nc Nf).apply_symm_apply]
      congr 1; apply Fin.ext; dsimp only
      rw [Nat.mul_comm (i.1 / blockFibreLieDim L), Nat.div_add_mod]
    rw [hi_eq (embedRegChartVec L hNf S_p1 ysv + embedRegChartVec L hNf S_p0 xtv)]
    change (coordBlockSlice (embedRegChartVec L hNf S_p1 ysv)
        (nonTreeIndexEquiv Nc Nf w_nt) r_nt +
      coordBlockSlice (embedRegChartVec L hNf S_p0 xtv)
        (nonTreeIndexEquiv Nc Nf w_nt) r_nt) ∈ Set.Icc (-r_sf) r_sf
    by_cases hw1 : fineBlock4D hNf w_nt.1.1 ∈ S_p1
    · have hw0 : fineBlock4D hNf w_nt.1.1 ∉ S_p0 :=
        Finset.disjoint_left.mp hdisj_p hw1
      rw [coordBlockSlice_embedRegChartVec_out L hNf S_p0 xtv w_nt hw0]
      change _ + (0 : ℝ) ∈ _; rw [add_zero, ← hi_eq]
      exact (embedRegChartVec_laws L hNf S_p1).2.2.2.1 hrsf_nn ysv hys_i i
    · rw [coordBlockSlice_embedRegChartVec_out L hNf S_p1 ysv w_nt hw1]
      change (0 : ℝ) + _ ∈ _; rw [zero_add, ← hi_eq]
      exact (embedRegChartVec_laws L hNf S_p0).2.2.2.1 hrsf_nn xtv hxt_i i
  by_cases he_nt : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
    rw [dite_pos_pasr he_nt]
    set v_sum := embedRegChartVec L hNf S_p1 ysv + embedRegChartVec L hNf S_p0 xtv
    have hm : ((V_bg₁ e * expEucl (carrierRange L) (isClosed_carrierRange L)
          (WithLp.toLp 2 (coordBlockSlice v_sum
            (nonTreeIndexEquiv Nc Nf ⟨e, he_nt⟩)))).1.1 - (V_bg₁ e).1.1) =
        (V_bg₁ e).1.1 * ((expEucl (carrierRange L) (isClosed_carrierRange L)
          (WithLp.toLp 2 (coordBlockSlice v_sum
            (nonTreeIndexEquiv Nc Nf ⟨e, he_nt⟩)))).1.1 - 1) := by
      change (V_bg₁ e).1.1 * _ - (V_bg₁ e).1.1 = _
      rw [Matrix.mul_sub, Matrix.mul_one]
    rw [hm, frobNorm_unitary_mul_left_pasr (V_bg₁ e).1]
    have hnorm_le : ‖WithLp.toLp 2 (coordBlockSlice v_sum
        (nonTreeIndexEquiv Nc Nf ⟨e, he_nt⟩))‖ ≤
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf := by
      have hsq : ‖WithLp.toLp 2 (coordBlockSlice v_sum
          (nonTreeIndexEquiv Nc Nf ⟨e, he_nt⟩))‖ ^ 2 ≤
          (Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        refine (Finset.sum_le_sum (g := fun _ ↦ r_sf ^ 2) fun r _ ↦ ?_).trans ?_
        · have hidx : (nonTreeIndexEquiv Nc Nf ⟨e, he_nt⟩).1 *
              blockFibreLieDim L + r.1 < blockFibreDim L Nc Nf := by
            have h1 := (nonTreeIndexEquiv Nc Nf ⟨e, he_nt⟩).2
            have h2 := r.2
            change _ < Fintype.card (NonTreeLink4D Nc Nf) * blockFibreLieDim L
            nlinarith
          have h_abs : |v_sum ⟨_, hidx⟩| ≤ r_sf := abs_le.mpr (hbox ⟨_, hidx⟩)
          dsimp only [coordBlockSlice]
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h_abs 2
        · simp [Finset.sum_const, nsmul_eq_mul]
      have habs := sq_le_sq.mp hsq
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at habs
      exact habs
    exact (expEucl_sub_one_le (carrierRange L) (isClosed_carrierRange L)
      (hnorm_le.trans hr_sf10)).trans
      (mul_le_mul_of_nonneg_left hnorm_le (by positivity))
  · unfold blockFibreGroupField blockFibreEuclField extendTreeZero
    rw [dite_neg_pasr he_nt, expEucl_zero, mul_one, sub_self, frobNorm_zero]
    positivity

private lemma finset_link_shift_cs18_pasr
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (L_filt : Finset (Link4D Nc))
    (Δy Δx : Site4D Nc → ℝ)
    (hΔy_nn : ∀ w, 0 ≤ Δy w) (hΔx_nn : ∀ w, 0 ≤ Δx w)
    {Sy Sx : ℝ} (hSy : 0 ≤ Sy) (hSx : 0 ≤ Sx)
    (hΔy_sum : (∑ w : Site4D Nc, (Δy w) ^ 2) = (9 / 4 : ℝ) * Sy)
    (hΔx_sum : (∑ w : Site4D Nc, (Δx w) ^ 2) = (9 / 4 : ℝ) * Sx) :
    (∑ ℓ ∈ L_filt,
      (Δy ℓ.1 * Δx (shiftSite4D ℓ.1 ℓ.2) + Δy (shiftSite4D ℓ.1 ℓ.2) * Δx ℓ.1)) ≤
      18 * Real.sqrt Sy * Real.sqrt Sx := by
  have _ := hSy
  have _ := hSx
  have hshift_sum : ∀ (f : Site4D Nc → ℝ),
      (∑ ℓ : Link4D Nc, f ℓ.1) = 4 * ∑ w : Site4D Nc, f w ∧
      (∑ ℓ : Link4D Nc, f (shiftSite4D ℓ.1 ℓ.2)) = 4 * ∑ w : Site4D Nc, f w := fun f ↦ by
    have hc4 : Fintype.card (Fin 4) = 4 := by decide
    refine ⟨?_, ?_⟩
    · rw [Fintype.sum_prod_type_right]
      simp only [Finset.sum_const, Finset.card_univ, hc4, nsmul_eq_mul, Nat.cast_ofNat]
    · rw [Fintype.sum_prod_type_right]
      have hbij : ∀ μ : Fin 4,
          (∑ w : Site4D Nc, f (shiftSite4D w μ)) = ∑ w : Site4D Nc, f w := fun μ ↦ by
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
        exact Equiv.sum_comp eqv f
      simp_rw [hbij]
      simp only [Finset.sum_const, Finset.card_univ, hc4, nsmul_eq_mul, Nat.cast_ofNat]
  have hle_univ : (∑ ℓ ∈ L_filt,
        (Δy ℓ.1 * Δx (shiftSite4D ℓ.1 ℓ.2) + Δy (shiftSite4D ℓ.1 ℓ.2) * Δx ℓ.1)) ≤
      (∑ ℓ : Link4D Nc, Δy ℓ.1 * Δx (shiftSite4D ℓ.1 ℓ.2)) +
        (∑ ℓ : Link4D Nc, Δy (shiftSite4D ℓ.1 ℓ.2) * Δx ℓ.1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_univ_sum_of_nonneg fun ℓ ↦
      add_nonneg (mul_nonneg (hΔy_nn _) (hΔx_nn _)) (mul_nonneg (hΔy_nn _) (hΔx_nn _))
  have cs1 := finset_sum_mul_le_sqrt_mul_sqrt_pasr Finset.univ
    (fun ℓ : Link4D Nc ↦ Δy ℓ.1) (fun ℓ : Link4D Nc ↦ Δx (shiftSite4D ℓ.1 ℓ.2))
    (fun ℓ _ ↦ hΔy_nn ℓ.1) (fun ℓ _ ↦ hΔx_nn _)
  have cs2 := finset_sum_mul_le_sqrt_mul_sqrt_pasr Finset.univ
    (fun ℓ : Link4D Nc ↦ Δy (shiftSite4D ℓ.1 ℓ.2)) (fun ℓ : Link4D Nc ↦ Δx ℓ.1)
    (fun ℓ _ ↦ hΔy_nn _) (fun ℓ _ ↦ hΔx_nn ℓ.1)
  rw [(hshift_sum (fun w ↦ (Δy w) ^ 2)).1, (hshift_sum (fun w ↦ (Δx w) ^ 2)).2] at cs1
  rw [(hshift_sum (fun w ↦ (Δy w) ^ 2)).2, (hshift_sum (fun w ↦ (Δx w) ^ 2)).1] at cs2
  rw [hΔy_sum, hΔx_sum] at cs1 cs2
  have h9y : Real.sqrt (4 * ((9 / 4 : ℝ) * Sy)) = 3 * Real.sqrt Sy := by
    have h1 : 4 * ((9 / 4 : ℝ) * Sy) = (3 : ℝ) ^ 2 * Sy := by ring
    rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h9x : Real.sqrt (4 * ((9 / 4 : ℝ) * Sx)) = 3 * Real.sqrt Sx := by
    have h1 : 4 * ((9 / 4 : ℝ) * Sx) = (3 : ℝ) ^ 2 * Sx := by ring
    rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [h9y, h9x] at cs1 cs2
  linarith

private lemma puncturedActive_collar_st_pasr
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc)) (k : ℕ)
    {r_sf r_align : ℝ} (hrsf_nn : 0 ≤ r_sf)
    (hr_sf10 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 10)
    (hcollar_cap : 2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
      cleanCollarPathRadius L)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (V : Link4D Nc → G) (ℓ : Link4D Nc)
    (h1_ann : ℓ.1 ∈ concentricBlockAnnulus4D z₀ r_in n)
    (h2_ann : shiftSite4D ℓ.1 ℓ.2 ∈ concentricBlockAnnulus4D z₀ r_in n)
    (halign_ℓ : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      frobNorm ((((stapledPathHolonomy
        (nonTreeBgToGroupField L (patchNonTree hNf
          (puncturedAnnulus4D z₀ r_in n H) W_bg W_out)) ℓ η σ)⁻¹ *
        carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align)
    (ysv : Fin (puncturedShellDim4D L hNf z₀ r_in n H (k + 1)) → ℝ)
    (hysv : ∀ j, ysv j ∈ Set.Icc (-r_sf) r_sf)
    (xtv : Fin (puncturedShellDim4D L hNf z₀ r_in n H k) → ℝ)
    (hxtv : ∀ i, xtv i ∈ Set.Icc (-r_sf) r_sf) :
    let V_bg₁ := nonTreeBgToGroupField L
      (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in n)
        (embedPuncturedToFullBg hNf z₀ r_in n H W_bg W_out) (fun _ ↦ 1))
    let U_st := blockFibreGroupField L Nc Nf V_bg₁
      (embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H (k + 1)) ysv +
        embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H k) xtv)
    ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      frobNorm ((stapledPathHolonomy U_st ℓ η σ).1.1 -
        (carrierOnto L (V ℓ)).1.1) ≤ cleanCollarPathRadius L := by
  intro V_bg₁ U_st η hη σ
  have hhol_bg : stapledPathHolonomy V_bg₁ ℓ η σ =
      stapledPathHolonomy (nonTreeBgToGroupField L
        (patchNonTree hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out)) ℓ η σ :=
    stapledPathHolonomy_congr_pair hNf ℓ (fun e_f he ↦ by
      have hm_g : fineBlock4D hNf e_f.1 ∈ concentricBlockAnnulus4D z₀ r_in n := by
        rcases he with h1 | h2
        · rw [h1]; exact h1_ann
        · rw [h2]; exact h2_ann
      rw [← patchNonTree_punctured_eq_full hNf z₀ r_in n H W_bg W_out]
      dsimp only [V_bg₁]
      unfold nonTreeBgToGroupField extendTreeOne patchNonTree
      by_cases hnt : e_f ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [dite_pos_pasr hnt, dite_pos_pasr hnt]; dsimp only
        rw [dite_pos_pasr hm_g, dite_pos_pasr hm_g]
      · rw [dite_neg_pasr hnt, dite_neg_pasr hnt]) hη σ
  have hbg_al : frobNorm ((((stapledPathHolonomy V_bg₁ ℓ η σ)⁻¹ *
      carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align := by
    rw [hhol_bg]
    exact halign_ℓ η hη σ
  have hbg_frob : frobNorm ((stapledPathHolonomy V_bg₁ ℓ η σ).1.1 -
      (carrierOnto L (V ℓ)).1.1) ≤ 2 * r_align := by
    have hm : (stapledPathHolonomy V_bg₁ ℓ η σ).1.1 *
        ((((stapledPathHolonomy V_bg₁ ℓ η σ)⁻¹ * carrierOnto L (V ℓ)).1.1) - 1) =
        (carrierOnto L (V ℓ)).1.1 - (stapledPathHolonomy V_bg₁ ℓ η σ).1.1 := by
      rw [Matrix.mul_sub, Matrix.mul_one]
      have h1 : (stapledPathHolonomy V_bg₁ ℓ η σ).1.1 *
          ((stapledPathHolonomy V_bg₁ ℓ η σ)⁻¹ * carrierOnto L (V ℓ)).1.1 =
          (stapledPathHolonomy V_bg₁ ℓ η σ *
            ((stapledPathHolonomy V_bg₁ ℓ η σ)⁻¹ * carrierOnto L (V ℓ))).1.1 := rfl
      rw [h1, mul_inv_cancel_left]
    have hneg : (stapledPathHolonomy V_bg₁ ℓ η σ).1.1 - (carrierOnto L (V ℓ)).1.1 =
        -((carrierOnto L (V ℓ)).1.1 - (stapledPathHolonomy V_bg₁ ℓ η σ).1.1) := by abel
    rw [hneg, frobNorm_neg, ← hm,
      frobNorm_unitary_mul_left_pasr (stapledPathHolonomy V_bg₁ ℓ η σ).1]
    exact hbg_al
  have hbond_move : ∀ e : Link4D Nf,
      frobNorm ((U_st e).1.1 - (V_bg₁ e).1.1) ≤
        (3 / 2 : ℝ) * (Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) :=
    puncturedTwoShell_bond_move_pasr L hNf z₀ r_in n H k hrsf_nn hr_sf10 V_bg₁ ysv hysv xtv hxtv
  have hp_diff := stapledPathHolonomy_frob_diff_le_pasr L hNf ℓ
    (δ₁ := (3 / 2 : ℝ) * (Real.sqrt (blockFibreLieDim L : ℝ) * r_sf))
    (δ₂ := (3 / 2 : ℝ) * (Real.sqrt (blockFibreLieDim L : ℝ) * r_sf))
    (by positivity) (by positivity)
    (fun e _ ↦ hbond_move e) (fun e _ ↦ hbond_move e) hη σ
  have htri := frobNorm_add_le
    ((stapledPathHolonomy U_st ℓ η σ).1.1 - (stapledPathHolonomy V_bg₁ ℓ η σ).1.1)
    ((stapledPathHolonomy V_bg₁ ℓ η σ).1.1 - (carrierOnto L (V ℓ)).1.1)
  rw [sub_add_sub_cancel] at htri
  linarith

private lemma convex_seg_mem_Icc_pasr {r u v t : ℝ}
    (hu : u ∈ Set.Icc (-r) r) (hv : v ∈ Set.Icc (-r) r) (ht : t ∈ Set.Icc 0 1) :
    (1 - t) * u + t * v ∈ Set.Icc (-r) r :=
  ⟨by nlinarith [hu.1, hv.1, ht.1, ht.2], by nlinarith [hu.2, hv.2, ht.1, ht.2]⟩

private lemma puncturedSingleLink_hole_ker_pasr
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
    (a : ℝ) (k : ℕ) (V_bg₁ : Link4D Nf → carrierRange L)
    (V : Link4D Nc → G) (ℓ : Link4D Nc)
    (hends : (ℓ.1 ∈ annulusBlockShell4D z₀ r_in n k ∧
        shiftSite4D ℓ.1 ℓ.2 ∈ annulusBlockShell4D z₀ r_in n k) ∨
      (ℓ.1 ∈ annulusBlockShell4D z₀ r_in n (k + 1) ∧
        shiftSite4D ℓ.1 ℓ.2 ∈ annulusBlockShell4D z₀ r_in n k) ∨
      (ℓ.1 ∈ annulusBlockShell4D z₀ r_in n k ∧
        shiftSite4D ℓ.1 ℓ.2 ∈ annulusBlockShell4D z₀ r_in n (k + 1)))
    (hH_touch : ℓ.1 ∈ H ∨ shiftSite4D ℓ.1 ℓ.2 ∈ H)
    (y y' : Fin (puncturedShellDim4D L hNf z₀ r_in n H (k + 1)) → ℝ)
    (x x' : Fin (puncturedShellDim4D L hNf z₀ r_in n H k) → ℝ) :
    let U_yx := fun (yv : Fin (puncturedShellDim4D L hNf z₀ r_in n H (k + 1)) → ℝ)
        (xv : Fin (puncturedShellDim4D L hNf z₀ r_in n H k) → ℝ) ↦
      blockFibreGroupField L Nc Nf V_bg₁
        (embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H (k + 1)) yv +
          embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H k) xv)
    (((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y' x) ℓ
          (carrierOnto L (V ℓ)))) -
        (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y x) ℓ
          (carrierOnto L (V ℓ))))) -
      ((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y' x') ℓ
          (carrierOnto L (V ℓ)))) -
        (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y x') ℓ
          (carrierOnto L (V ℓ)))))) = 0 := by
  intro U_yx
  let S_p1 := puncturedShell4D z₀ r_in n H (k + 1)
  let S_p0 := puncturedShell4D z₀ r_in n H k
  have hdisj_k : Disjoint (annulusBlockShell4D z₀ r_in n (k + 1))
      (annulusBlockShell4D z₀ r_in n k) :=
    (concentricBlockAnnulus_biUnion_disjoint z₀ r_in n).1 (Nat.succ_ne_self k)
  have hno_p1_or_p0 :
      (ℓ.1 ∉ S_p1 ∧ shiftSite4D ℓ.1 ℓ.2 ∉ S_p1) ∨
      (ℓ.1 ∉ S_p0 ∧ shiftSite4D ℓ.1 ℓ.2 ∉ S_p0) := by
    rcases hends with ⟨h10, h20⟩ | ⟨h11, h20⟩ | ⟨h10, h21⟩
    · exact Or.inl
        ⟨fun hp ↦ Finset.disjoint_left.mp hdisj_k (Finset.sdiff_subset hp) h10,
         fun hp ↦ Finset.disjoint_left.mp hdisj_k (Finset.sdiff_subset hp) h20⟩
    · rcases hH_touch with hH1 | hH2
      · exact Or.inl
          ⟨fun hp ↦ (Finset.mem_sdiff.mp hp).2 hH1,
           fun hp ↦ Finset.disjoint_left.mp hdisj_k (Finset.sdiff_subset hp) h20⟩
      · exact Or.inr
          ⟨fun hp ↦ Finset.disjoint_left.mp hdisj_k h11 (Finset.sdiff_subset hp),
           fun hp ↦ (Finset.mem_sdiff.mp hp).2 hH2⟩
    · rcases hH_touch with hH1 | hH2
      · exact Or.inr
          ⟨fun hp ↦ (Finset.mem_sdiff.mp hp).2 hH1,
           fun hp ↦ Finset.disjoint_left.mp hdisj_k h21 (Finset.sdiff_subset hp)⟩
      · exact Or.inl
          ⟨fun hp ↦ Finset.disjoint_left.mp hdisj_k (Finset.sdiff_subset hp) h10,
           fun hp ↦ (Finset.mem_sdiff.mp hp).2 hH2⟩
  rcases hno_p1_or_p0 with ⟨hn1_1, hn1_2⟩ | ⟨hn0_1, hn0_2⟩
  · have hind_y : ∀ xv, stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y' xv) ℓ
        (carrierOnto L (V ℓ)) =
      stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y xv) ℓ
        (carrierOnto L (V ℓ)) := fun xv ↦
      (stapledLinkKer_congr_pair (carrierRange L) hNf (matrixPlaq L) a ℓ
        (fun e he ↦ by
          have hn : fineBlock4D hNf e.1 ∉ S_p1 := by
            rcases he with h1 | h2 <;> [rwa [h1]; rwa [h2]]
          dsimp only [U_yx]
          rw [(puncturedTwoShell_off_eq_pasr L hNf z₀ r_in n H k V_bg₁ y' xv e).1 hn,
            (puncturedTwoShell_off_eq_pasr L hNf z₀ r_in n H k V_bg₁ y xv e).1 hn])
        _).2.2
    rw [hind_y x, hind_y x']; ring
  · have hind_x : ∀ yv, stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx yv x) ℓ
        (carrierOnto L (V ℓ)) =
      stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx yv x') ℓ
        (carrierOnto L (V ℓ)) := fun yv ↦
      (stapledLinkKer_congr_pair (carrierRange L) hNf (matrixPlaq L) a ℓ
        (fun e he ↦ by
          have hn : fineBlock4D hNf e.1 ∉ S_p0 := by
            rcases he with h1 | h2 <;> [rwa [h1]; rwa [h2]]
          dsimp only [U_yx]
          rw [(puncturedTwoShell_off_eq_pasr L hNf z₀ r_in n H k V_bg₁ yv x e).2 hn,
            (puncturedTwoShell_off_eq_pasr L hNf z₀ r_in n H k V_bg₁ yv x' e).2 hn])
        _).2.2
    rw [hind_x y', hind_x y]; ring

private lemma puncturedSingleLink_ker_mixedDiff_pasr
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
    {a r_sf r_align : ℝ} (ha : 0 ≤ a) (hrsf_nn : 0 ≤ r_sf)
    (hr_sf16 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16)
    (hr_sf10 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 10)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (V : Link4D Nc → G) {k : ℕ} (hk : k < n)
    (halign_act : ∀ ℓ : Link4D Nc,
      coarseLinkMaxShellDist z₀ ℓ = r_in + (n - k) →
      ℓ.1 ∈ puncturedAnnulus4D z₀ r_in n H →
      shiftSite4D ℓ.1 ℓ.2 ∈ puncturedAnnulus4D z₀ r_in n H →
      ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy
          (nonTreeBgToGroupField L (patchNonTree hNf
            (puncturedAnnulus4D z₀ r_in n H) W_bg W_out)) ℓ η σ)⁻¹ *
          carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align)
    (hcollar_cap : 2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
      cleanCollarPathRadius L)
    (y y' : Fin (puncturedShellDim4D L hNf z₀ r_in n H (k + 1)) → ℝ)
    (hy : ∀ j, y j ∈ Set.Icc (-r_sf) r_sf) (hy' : ∀ j, y' j ∈ Set.Icc (-r_sf) r_sf)
    (x x' : Fin (puncturedShellDim4D L hNf z₀ r_in n H k) → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (-r_sf) r_sf) (hx' : ∀ i, x' i ∈ Set.Icc (-r_sf) r_sf)
    (ℓ : Link4D Nc) (hmx : coarseLinkMaxShellDist z₀ ℓ = r_in + (n - k)) :
    let V_bg₁ := nonTreeBgToGroupField L
      (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in n)
        (embedPuncturedToFullBg hNf z₀ r_in n H W_bg W_out) (fun _ ↦ 1))
    let U_yx := fun (yv : Fin (puncturedShellDim4D L hNf z₀ r_in n H (k + 1)) → ℝ)
        (xv : Fin (puncturedShellDim4D L hNf z₀ r_in n H k) → ℝ) ↦
      blockFibreGroupField L Nc Nf V_bg₁
        (embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H (k + 1)) yv +
          embedRegChartVec L hNf (puncturedShell4D z₀ r_in n H k) xv)
    let Δy := blockNonTreeDelta_pasr L hNf (puncturedShell4D z₀ r_in n H (k + 1)) y' y
    let Δx := blockNonTreeDelta_pasr L hNf (puncturedShell4D z₀ r_in n H k) x x'
    |(((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y' x) ℓ
          (carrierOnto L (V ℓ)))) -
        (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y x) ℓ
          (carrierOnto L (V ℓ))))) -
      ((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y' x') ℓ
          (carrierOnto L (V ℓ)))) -
        (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y x') ℓ
          (carrierOnto L (V ℓ))))))| ≤
    cleanStapledKerCrossConst L * a *
      (Δy ℓ.1 * Δx (shiftSite4D ℓ.1 ℓ.2) + Δy (shiftSite4D ℓ.1 ℓ.2) * Δx ℓ.1) := by
  intro V_bg₁ U_yx Δy Δx
  let S_p1 := puncturedShell4D z₀ r_in n H (k + 1)
  let S_p0 := puncturedShell4D z₀ r_in n H k
  let S_k1 := annulusBlockShell4D z₀ r_in n (k + 1)
  let S_k0 := annulusBlockShell4D z₀ r_in n k
  obtain ⟨hΔy_nn, hΔy_2, _, hΔy_move⟩ := blockNonTreeDelta_props_pasr L hNf S_p1 hr_sf16 hy' hy
  obtain ⟨hΔx_nn, hΔx_2, _, hΔx_move⟩ := blockNonTreeDelta_props_pasr L hNf S_p0 hr_sf16 hx hx'
  have hnonneg_rhs : 0 ≤ cleanStapledKerCrossConst L * a *
      (Δy ℓ.1 * Δx (shiftSite4D ℓ.1 ℓ.2) + Δy (shiftSite4D ℓ.1 ℓ.2) * Δx ℓ.1) :=
    mul_nonneg (mul_nonneg (cleanStapledKerCrossConst_pos L).le ha)
      (add_nonneg (mul_nonneg (hΔy_nn _) (hΔx_nn _)) (mul_nonneg (hΔy_nn _) (hΔx_nn _)))
  have hdisj_k : Disjoint S_k1 S_k0 :=
    (concentricBlockAnnulus_biUnion_disjoint z₀ r_in n).1 (Nat.succ_ne_self k)
  have hspan := coarseLinkMaxShellDist_le_min_add_one z₀ ℓ
  have hends : (ℓ.1 ∈ S_k0 ∧ shiftSite4D ℓ.1 ℓ.2 ∈ S_k0) ∨
      (ℓ.1 ∈ S_k1 ∧ shiftSite4D ℓ.1 ℓ.2 ∈ S_k0) ∨
      (ℓ.1 ∈ S_k0 ∧ shiftSite4D ℓ.1 ℓ.2 ∈ S_k1) := by
    unfold coarseLinkMaxShellDist at hmx
    unfold coarseLinkMinShellDist coarseLinkMaxShellDist at hspan
    by_cases h1 : siteInfDist z₀ ℓ.1 = r_in + (n - k)
    · by_cases h2 : siteInfDist z₀ (shiftSite4D ℓ.1 ℓ.2) = r_in + (n - k)
      · exact Or.inl ⟨by simp [S_k0, annulusBlockShell4D, hk.le, h1],
                      by simp [S_k0, annulusBlockShell4D, hk.le, h2]⟩
      · have h2' : siteInfDist z₀ (shiftSite4D ℓ.1 ℓ.2) = r_in + (n - (k + 1)) := by omega
        exact Or.inr (Or.inr ⟨by simp [S_k0, annulusBlockShell4D, hk.le, h1],
                              by simp [S_k1, annulusBlockShell4D, hk, h2']⟩)
    · have h1' : siteInfDist z₀ ℓ.1 = r_in + (n - (k + 1)) := by omega
      have h2 : siteInfDist z₀ (shiftSite4D ℓ.1 ℓ.2) = r_in + (n - k) := by omega
      exact Or.inr (Or.inl ⟨by simp [S_k1, annulusBlockShell4D, hk, h1'],
                            by simp [S_k0, annulusBlockShell4D, hk.le, h2]⟩)
  by_cases hH_touch : ℓ.1 ∈ H ∨ shiftSite4D ℓ.1 ℓ.2 ∈ H
  · rw [puncturedSingleLink_hole_ker_pasr L hNf z₀ r_in n H a k V_bg₁ V ℓ hends hH_touch y y' x x',
      abs_zero]
    exact hnonneg_rhs
  · have hnotH := not_or.mp hH_touch
    have hsh_sub : ∀ {j : ℕ}, j ≤ n →
        annulusBlockShell4D z₀ r_in n j ⊆ concentricBlockAnnulus4D z₀ r_in n :=
      fun {j} hj w hw ↦ by
        rw [← (concentricBlockAnnulus_biUnion_disjoint z₀ r_in n).2]
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hw⟩
    have h1_ann : ℓ.1 ∈ concentricBlockAnnulus4D z₀ r_in n := by
      rcases hends with ⟨h10, _⟩ | ⟨h11, _⟩ | ⟨h10, _⟩
      · exact hsh_sub hk.le h10
      · exact hsh_sub hk h11
      · exact hsh_sub hk.le h10
    have h2_ann : shiftSite4D ℓ.1 ℓ.2 ∈ concentricBlockAnnulus4D z₀ r_in n := by
      rcases hends with ⟨_, h20⟩ | ⟨_, h20⟩ | ⟨_, h21⟩
      · exact hsh_sub hk.le h20
      · exact hsh_sub hk.le h20
      · exact hsh_sub hk h21
    have h1_p : ℓ.1 ∈ puncturedAnnulus4D z₀ r_in n H :=
      Finset.mem_sdiff.mpr ⟨h1_ann, hnotH.1⟩
    have h2_p : shiftSite4D ℓ.1 ℓ.2 ∈ puncturedAnnulus4D z₀ r_in n H :=
      Finset.mem_sdiff.mpr ⟨h2_ann, hnotH.2⟩
    let ys := fun s : ℝ ↦ fun j ↦ (1 - s) * y j + s * y' j
    let xt := fun t : ℝ ↦ fun i ↦ (1 - t) * x' i + t * x i
    have hys0 : ys 0 = y := by funext j; dsimp [ys]; ring
    have hys1 : ys 1 = y' := by funext j; dsimp [ys]; ring
    have hxt0 : xt 0 = x' := by funext i; dsimp [xt]; ring
    have hxt1 : xt 1 = x := by funext i; dsimp [xt]; ring
    have hcollar_st : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
          frobNorm ((stapledPathHolonomy (U_yx (ys s) (xt t)) ℓ η σ).1.1 -
            (carrierOnto L (V ℓ)).1.1) ≤ cleanCollarPathRadius L :=
      fun s hs t ht ↦ puncturedActive_collar_st_pasr L hNf z₀ r_in n H k hrsf_nn hr_sf10
        hcollar_cap W_bg W_out V ℓ h1_ann h2_ann (halign_act ℓ hmx h1_p h2_p)
        (ys s) (fun j ↦ convex_seg_mem_Icc_pasr (hy j) (hy' j) hs)
        (xt t) (fun j ↦ convex_seg_mem_Icc_pasr (hx' j) (hx j) ht)
    rcases hends with ⟨h10, h20⟩ | ⟨h11, h20⟩ | ⟨h10, h21⟩
    · have hind_y : ∀ xv, stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y' xv) ℓ
            (carrierOnto L (V ℓ)) =
          stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y xv) ℓ
            (carrierOnto L (V ℓ)) := fun xv ↦
        (stapledLinkKer_congr_pair (carrierRange L) hNf (matrixPlaq L) a ℓ
          (fun e he ↦ by
            dsimp only [U_yx]
            rcases he with he1 | he2
            · have hs : fineBlock4D hNf e.1 ∈ S_k0 := he1 ▸ h10
              rw [(puncturedSingle_eq_twoShell_on_pair L hNf z₀ r_in n H k
                    V_bg₁ y' xv e).2 hs,
                (puncturedSingle_eq_twoShell_on_pair L hNf z₀ r_in n H k
                  V_bg₁ y xv e).2 hs]
            · have hs : fineBlock4D hNf e.1 ∈ S_k0 := he2 ▸ h20
              rw [(puncturedSingle_eq_twoShell_on_pair L hNf z₀ r_in n H k
                    V_bg₁ y' xv e).2 hs,
                (puncturedSingle_eq_twoShell_on_pair L hNf z₀ r_in n H k
                  V_bg₁ y xv e).2 hs]) _).2.2
      rw [hind_y x, hind_y x', sub_self, sub_self, sub_self, abs_zero]
      exact hnonneg_rhs
    · have hfwd := stapledLinkKer_negLog_cleanCollar_mixedDiff_linear_a L hNf ha ℓ
        (fun s t ↦ U_yx (ys s) (xt t)) (carrierOnto L (V ℓ))
        (hΔy_nn ℓ.1) (hΔx_nn (shiftSite4D ℓ.1 ℓ.2))
        (hΔy_2 ℓ.1) (hΔx_2 (shiftSite4D ℓ.1 ℓ.2))
        hcollar_st
        (fun s hs s' hs' t _ e he ↦ by
          dsimp only [U_yx]; have hs0 : fineBlock4D hNf e.1 ∈ S_k1 := he ▸ h11
          rw [(puncturedSingle_eq_twoShell_on_pair L hNf z₀ r_in n H k V_bg₁
                (ys s') (xt t) e).1 hs0,
            (puncturedSingle_eq_twoShell_on_pair L hNf z₀ r_in n H k V_bg₁ (ys s) (xt t) e).1 hs0]
          exact hΔy_move V_bg₁ s s' hs hs' ℓ.1 e he)
        (fun s _ s' _ t _ e he ↦ by
          dsimp only [U_yx]; have hs0 : fineBlock4D hNf e.1 ∈ S_k0 := he ▸ h20
          rw [(puncturedSingle_eq_twoShell_on_pair L hNf z₀ r_in n H k V_bg₁
                (ys s') (xt t) e).2 hs0,
            (puncturedSingle_eq_twoShell_on_pair L hNf z₀ r_in n H k V_bg₁ (ys s) (xt t) e).2 hs0])
        (fun s _ t ht t' ht' e he ↦ by
          dsimp only [U_yx]; have hs0 : fineBlock4D hNf e.1 ∈ S_k0 := he ▸ h20
          rw [(puncturedSingle_eq_twoShell_on_pair L hNf z₀ r_in n H k V_bg₁
                (ys s) (xt t') e).2 hs0,
            (puncturedSingle_eq_twoShell_on_pair L hNf z₀ r_in n H k V_bg₁ (ys s) (xt t) e).2 hs0]
          exact hΔx_move V_bg₁ t t' ht ht' (shiftSite4D ℓ.1 ℓ.2) e he)
        (fun s _ t _ t' _ e he ↦ by
          dsimp only [U_yx]; have hs0 : fineBlock4D hNf e.1 ∈ S_k1 := he ▸ h11
          rw [(puncturedSingle_eq_twoShell_on_pair L hNf z₀ r_in n H k V_bg₁
                (ys s) (xt t') e).1 hs0,
            (puncturedSingle_eq_twoShell_on_pair L hNf z₀ r_in n H k V_bg₁ (ys s) (xt t) e).1 hs0])
        (carrierOnto L (V ℓ))
      dsimp only at hfwd
      rw [hys0, hys1, hxt0, hxt1] at hfwd
      refine hfwd.trans ?_
      have hextra : 0 ≤ cleanStapledKerCrossConst L * a * (Δy (shiftSite4D ℓ.1 ℓ.2) * Δx ℓ.1) :=
        mul_nonneg (mul_nonneg (cleanStapledKerCrossConst_pos L).le ha)
          (mul_nonneg (hΔy_nn _) (hΔx_nn _))
      linarith
    · have hbwd := stapledLinkKer_negLog_cleanCollar_mixedDiff_linear_a L hNf ha ℓ
        (fun t s ↦ U_yx (ys s) (xt t)) (carrierOnto L (V ℓ))
        (hΔx_nn ℓ.1) (hΔy_nn (shiftSite4D ℓ.1 ℓ.2))
        (hΔx_2 ℓ.1) (hΔy_2 (shiftSite4D ℓ.1 ℓ.2))
        (fun t ht s hs ↦ hcollar_st s hs t ht)
        (fun t ht t' ht' s _ e he ↦ by
          dsimp only [U_yx]; have hs0 : fineBlock4D hNf e.1 ∈ S_k0 := he ▸ h10
          rw [(puncturedSingle_eq_twoShell_on_pair L hNf z₀ r_in n H k V_bg₁
                (ys s) (xt t') e).2 hs0,
            (puncturedSingle_eq_twoShell_on_pair L hNf z₀ r_in n H k V_bg₁ (ys s) (xt t) e).2 hs0]
          exact hΔx_move V_bg₁ t t' ht ht' ℓ.1 e he)
        (fun t _ t' _ s _ e he ↦ by
          dsimp only [U_yx]; have hs0 : fineBlock4D hNf e.1 ∈ S_k1 := he ▸ h21
          rw [(puncturedSingle_eq_twoShell_on_pair L hNf z₀ r_in n H k V_bg₁
                (ys s) (xt t') e).1 hs0,
            (puncturedSingle_eq_twoShell_on_pair L hNf z₀ r_in n H k V_bg₁ (ys s) (xt t) e).1 hs0])
        (fun t _ s hs s' hs' e he ↦ by
          dsimp only [U_yx]; have hs0 : fineBlock4D hNf e.1 ∈ S_k1 := he ▸ h21
          rw [(puncturedSingle_eq_twoShell_on_pair L hNf z₀ r_in n H k V_bg₁
                (ys s') (xt t) e).1 hs0,
            (puncturedSingle_eq_twoShell_on_pair L hNf z₀ r_in n H k V_bg₁ (ys s) (xt t) e).1 hs0]
          exact hΔy_move V_bg₁ s s' hs hs' (shiftSite4D ℓ.1 ℓ.2) e he)
        (fun t _ s _ s' _ e he ↦ by
          dsimp only [U_yx]; have hs0 : fineBlock4D hNf e.1 ∈ S_k0 := he ▸ h10
          rw [(puncturedSingle_eq_twoShell_on_pair L hNf z₀ r_in n H k V_bg₁
                (ys s') (xt t) e).2 hs0,
            (puncturedSingle_eq_twoShell_on_pair L hNf z₀ r_in n H k V_bg₁ (ys s) (xt t) e).2 hs0])
        (carrierOnto L (V ℓ))
      dsimp only at hbwd
      rw [hys0, hys1, hxt0, hxt1] at hbwd
      have hsym : ((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y' x) ℓ
              (carrierOnto L (V ℓ)))) -
            (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y x) ℓ
              (carrierOnto L (V ℓ))))) -
          ((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y' x') ℓ
              (carrierOnto L (V ℓ)))) -
            (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y x') ℓ
              (carrierOnto L (V ℓ))))) =
          ((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y' x) ℓ
              (carrierOnto L (V ℓ)))) -
            (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y' x') ℓ
              (carrierOnto L (V ℓ))))) -
          ((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y x) ℓ
              (carrierOnto L (V ℓ)))) -
            (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y x') ℓ
              (carrierOnto L (V ℓ))))) := by ring
      rw [hsym]
      refine hbwd.trans ?_
      have hextra : 0 ≤ cleanStapledKerCrossConst L * a * (Δy ℓ.1 * Δx (shiftSite4D ℓ.1 ℓ.2)) :=
        mul_nonneg (mul_nonneg (cleanStapledKerCrossConst_pos L).le ha)
          (mul_nonneg (hΔy_nn _) (hΔx_nn _))
      linarith

/-- **`PASR1` (`puncturedLayerCoupling_cleanActive_crossLip_le`).**
    Clean-active cross-Lipschitz bound on `puncturedLayerCoupling`: requires alignment **only** on
    active-to-active coarse links (`ℓ.1 ∈ Γ \ H ∧ shiftSite4D ℓ.1 ℓ.2 ∈ Γ \ H`), remaining
    completely invariant under arbitrary wild or frustrated settings of `W_out` inside the frozen
    holes `H` (since any coupler touching `H` has zero fluctuation on `H` and therefore zero mixed
    second difference). -/
theorem puncturedLayerCoupling_cleanActive_crossLip_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
    {a β r_sf r_align : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β) (hr_align : 0 ≤ r_align)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (V : Link4D Nc → G) {k : ℕ} (hk : k < n)
    (halign_act : ∀ ℓ : Link4D Nc,
      coarseLinkMaxShellDist z₀ ℓ = r_in + (n - k) →
      ℓ.1 ∈ puncturedAnnulus4D z₀ r_in n H →
      shiftSite4D ℓ.1 ℓ.2 ∈ puncturedAnnulus4D z₀ r_in n H →
      ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy
          (nonTreeBgToGroupField L (patchNonTree hNf
            (puncturedAnnulus4D z₀ r_in n H) W_bg W_out)) ℓ η σ)⁻¹ *
          carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align)
    (hcollar_cap : 2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
      cleanCollarPathRadius L)
    (y y' : Fin (puncturedShellDim4D L hNf z₀ r_in n H (k + 1)) → ℝ)
    (hy : ∀ j, y j ∈ Set.Icc (-r_sf) r_sf) (hy' : ∀ j, y' j ∈ Set.Icc (-r_sf) r_sf)
    (x x' : Fin (puncturedShellDim4D L hNf z₀ r_in n H k) → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (-r_sf) r_sf) (hx' : ∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) :
    let A := puncturedLayerCoupling L hNf z₀ r_in n H a β W_bg W_out V k
    |(A y' x - A y x) - (A y' x' - A y x')| ≤
      annulusCleanCrossConst L a β *
        Real.sqrt (∑ j, (y' j - y j) ^ 2) *
        Real.sqrt (∑ i, (x i - x' i) ^ 2) := by
  intro A
  by_cases hD1 : puncturedShellDim4D L hNf z₀ r_in n H (k + 1) = 0
  · have hy_eq : y' = y := funext fun j ↦ Fin.elim0 (hD1 ▸ j)
    rw [hy_eq, sub_self, sub_self, sub_self, abs_zero]
    have hc := (cleanStapledKerCrossConst_pos L).le
    unfold annulusCleanCrossConst; positivity
  · by_cases hD0 : puncturedShellDim4D L hNf z₀ r_in n H k = 0
    · have hx_eq : x' = x := funext fun i ↦ Fin.elim0 (hD0 ▸ i)
      rw [hx_eq, sub_self, abs_zero]
      have hc := (cleanStapledKerCrossConst_pos L).le
      unfold annulusCleanCrossConst; positivity
    · have hrsf_nn : 0 ≤ r_sf := by
        have b := hy ⟨0, Nat.pos_of_ne_zero hD1⟩; linarith [b.1, b.2]
      have hc_rad := (cleanCollarPathRadius_props_pasr L).2
      have hr_sf16 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16 := by linarith
      have hr_sf10 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 10 :=
        hr_sf16.trans (by norm_num)
      let W_bg_full := embedPuncturedToFullBg hNf z₀ r_in n H W_bg W_out
      let Y := embedPuncturedShellVec L hNf z₀ r_in n H (k + 1) y
      let Y' := embedPuncturedShellVec L hNf z₀ r_in n H (k + 1) y'
      let X := embedPuncturedShellVec L hNf z₀ r_in n H k x
      let X' := embedPuncturedShellVec L hNf z₀ r_in n H k x'
      have hY_box := embedSubRegionChartVec_mem_box L hNf Finset.sdiff_subset hrsf_nn hy
      have hY'_box := embedSubRegionChartVec_mem_box L hNf Finset.sdiff_subset hrsf_nn hy'
      have hX_box := embedSubRegionChartVec_mem_box L hNf Finset.sdiff_subset hrsf_nn hx
      have hX'_box := embedSubRegionChartVec_mem_box L hNf Finset.sdiff_subset hrsf_nn hx'
      have hW_mix := annulusLayerWilsonPart_crossLip_le L hNf z₀ r_in n hβ hr_sf10
        W_bg_full hk Y Y' hY_box hY'_box X X' hX_box hX'_box
      have hsq_y : (∑ j, (Y' j - Y j) ^ 2) = ∑ j, (y' j - y j) ^ 2 :=
        embedSubRegionChartVec_sum_sq L hNf Finset.sdiff_subset y' y
      have hsq_x : (∑ i, (X i - X' i) ^ 2) = ∑ i, (x i - x' i) ^ 2 :=
        embedSubRegionChartVec_sum_sq L hNf Finset.sdiff_subset x x'
      dsimp only at hW_mix
      rw [hsq_y, hsq_x] at hW_mix
      let S_p1 := puncturedShell4D z₀ r_in n H (k + 1)
      let S_p0 := puncturedShell4D z₀ r_in n H k
      let S_k1 := annulusBlockShell4D z₀ r_in n (k + 1)
      let S_k0 := annulusBlockShell4D z₀ r_in n k
      let V_bg₁ := nonTreeBgToGroupField L
        (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in n) W_bg_full (fun _ ↦ 1))
      let U_yx := fun (yv : Fin (puncturedShellDim4D L hNf z₀ r_in n H (k + 1)) → ℝ)
          (xv : Fin (puncturedShellDim4D L hNf z₀ r_in n H k) → ℝ) ↦
        blockFibreGroupField L Nc Nf V_bg₁
          (embedRegChartVec L hNf S_p1 yv + embedRegChartVec L hNf S_p0 xv)
      have htwo_eq : ∀ yv xv,
          embedTwoShellVec L hNf z₀ r_in n k
              (embedPuncturedShellVec L hNf z₀ r_in n H (k + 1) yv)
              (embedPuncturedShellVec L hNf z₀ r_in n H k xv) =
            embedRegChartVec L hNf S_p1 yv + embedRegChartVec L hNf S_p0 xv :=
        fun yv xv ↦ congrArg₂ (· + ·)
          (embedRegChartVec_embedSubRegionChartVec L hNf Finset.sdiff_subset yv)
          (embedRegChartVec_embedSubRegionChartVec L hNf Finset.sdiff_subset xv)
      let L_filt := Finset.univ.filter
        (fun ℓ : Link4D Nc ↦ coarseLinkMaxShellDist z₀ ℓ = r_in + (n - k))
      have hA_split : (A y' x - A y x) - (A y' x' - A y x') =
          ((annulusLayerWilsonPart L hNf z₀ r_in n β W_bg_full k Y' X -
              annulusLayerWilsonPart L hNf z₀ r_in n β W_bg_full k Y X) -
            (annulusLayerWilsonPart L hNf z₀ r_in n β W_bg_full k Y' X' -
              annulusLayerWilsonPart L hNf z₀ r_in n β W_bg_full k Y X')) +
          ∑ ℓ ∈ L_filt,
            (((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y' x) ℓ
                  (carrierOnto L (V ℓ)))) -
                (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y x) ℓ
                  (carrierOnto L (V ℓ))))) -
              ((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y' x') ℓ
                  (carrierOnto L (V ℓ)))) -
                (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y x') ℓ
                  (carrierOnto L (V ℓ)))))) := by
        dsimp only [A, U_yx, V_bg₁, L_filt, W_bg_full, Y, Y', X, X', S_p1, S_p0]
        unfold puncturedLayerCoupling annulusLayerWilsonPart
        simp_rw [htwo_eq]
        simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
        ring
      rw [hA_split]
      obtain ⟨hΔy_nn, _, hΔy_sum, _⟩ :=
        blockNonTreeDelta_props_pasr L hNf S_p1 hr_sf16 hy' hy
      obtain ⟨hΔx_nn, _, hΔx_sum, _⟩ :=
        blockNonTreeDelta_props_pasr L hNf S_p0 hr_sf16 hx hx'
      let Δy := blockNonTreeDelta_pasr L hNf S_p1 y' y
      let Δx := blockNonTreeDelta_pasr L hNf S_p0 x x'
      have hlink_ker : ∀ ℓ ∈ L_filt,
          |(((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y' x) ℓ
                (carrierOnto L (V ℓ)))) -
              (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y x) ℓ
                (carrierOnto L (V ℓ))))) -
            ((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y' x') ℓ
                (carrierOnto L (V ℓ)))) -
              (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y x') ℓ
                (carrierOnto L (V ℓ))))))| ≤
          cleanStapledKerCrossConst L * a *
            (Δy ℓ.1 * Δx (shiftSite4D ℓ.1 ℓ.2) + Δy (shiftSite4D ℓ.1 ℓ.2) * Δx ℓ.1) :=
        fun ℓ hℓ_mem ↦ puncturedSingleLink_ker_mixedDiff_pasr L hNf z₀ r_in n H ha hrsf_nn
          hr_sf16 hr_sf10 W_bg W_out V hk halign_act hcollar_cap y y' hy hy' x x' hx hx'
          ℓ (Finset.mem_filter.mp hℓ_mem).2
      -- Sum over `L_filt` via Cauchy-Schwarz (`9 + 9 = 18`)
      have hcs_18 : (∑ ℓ ∈ L_filt,
            (Δy ℓ.1 * Δx (shiftSite4D ℓ.1 ℓ.2) + Δy (shiftSite4D ℓ.1 ℓ.2) * Δx ℓ.1)) ≤
          18 * Real.sqrt (∑ j, (y' j - y j) ^ 2) * Real.sqrt (∑ i, (x i - x' i) ^ 2) :=
        finset_link_shift_cs18_pasr L_filt Δy Δx hΔy_nn hΔx_nn
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hΔy_sum hΔx_sum
      have hker_sum : |∑ ℓ ∈ L_filt,
            (((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y' x) ℓ
                  (carrierOnto L (V ℓ)))) -
                (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y x) ℓ
                  (carrierOnto L (V ℓ))))) -
              ((-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y' x') ℓ
                  (carrierOnto L (V ℓ)))) -
                (-Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a (U_yx y x') ℓ
                  (carrierOnto L (V ℓ))))))| ≤
          (18 * cleanStapledKerCrossConst L * a) *
            Real.sqrt (∑ j, (y' j - y j) ^ 2) *
            Real.sqrt (∑ i, (x i - x' i) ^ 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum hlink_ker).trans ?_
        rw [← Finset.mul_sum]
        have hm := mul_le_mul_of_nonneg_left hcs_18
          (mul_nonneg (cleanStapledKerCrossConst_pos L).le ha)
        linarith
      refine (abs_add_le _ _).trans ((add_le_add hW_mix hker_sum).trans_eq ?_)
      unfold annulusCleanCrossConst
      ring

/-- **`PASR1` (`puncturedOuterPot_twoExteriors_lip_le`).**
    Lipschitz bound on the difference of `puncturedOuterPot` between any two exterior configurations
    `W_out₁, W_out₀`: pulled back along the zero-on-holes isometry `embedPuncturedShellVec`. -/
theorem puncturedOuterPot_twoExteriors_lip_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
    {a β r_sf : ℝ} (hβ : 0 ≤ β)
    (hr_sf : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out₁ W_out₀ : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (hagree_holes : ∀ v : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H),
      fineBlock4D hNf v.1.1.1 ∈ concentricBlockAnnulus4D z₀ r_in n →
        W_out₁ v = W_out₀ v)
    (V : Link4D Nc → G)
    (x y : Fin (puncturedShellDim4D L hNf z₀ r_in n H 0) → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (-r_sf) r_sf) (hy : ∀ i, y i ∈ Set.Icc (-r_sf) r_sf) :
    let B₁ := puncturedOuterPot L hNf z₀ r_in n H a β W_bg W_out₁ V
    let B₀ := puncturedOuterPot L hNf z₀ r_in n H a β W_bg W_out₀ V
    |(B₁ x - B₀ x) - (B₁ y - B₀ y)| ≤
      ((72 * Real.sqrt (L.repDim : ℝ) * β + 480 * Real.sqrt (L.repDim : ℝ) * |a|) *
        Real.sqrt (annulusShellDim4D L hNf z₀ r_in n 0 : ℝ)) *
        Real.sqrt (∑ i, (x i - y i) ^ 2) := by
  intro B₁ B₀
  by_cases hD0 : puncturedShellDim4D L hNf z₀ r_in n H 0 = 0
  · have hxy : x = y := funext fun i ↦ Fin.elim0 (hD0 ▸ i)
    rw [hxy, sub_self, abs_zero]
    positivity
  · have hrsf_nn : 0 ≤ r_sf := by
      have b := hx ⟨0, Nat.pos_of_ne_zero hD0⟩; linarith [b.1, b.2]
    have hbg_eq : embedPuncturedToFullBg hNf z₀ r_in n H W_bg W_out₁ =
        embedPuncturedToFullBg hNf z₀ r_in n H W_bg W_out₀ := by
      funext u
      unfold embedPuncturedToFullBg
      split_ifs with hp
      · rfl
      · exact hagree_holes ⟨u.1, hp⟩ u.2
    dsimp only [B₁, B₀]
    unfold puncturedOuterPot
    rw [hbg_eq]
    have hfull := annulusOuterPot_twoExteriors_lip_le L hNf z₀ r_in n (a := a) hβ hr_sf
      (embedPuncturedToFullBg hNf z₀ r_in n H W_bg W_out₀)
      (embedPuncturedToFullOut hNf z₀ r_in n H W_out₁)
      (embedPuncturedToFullOut hNf z₀ r_in n H W_out₀) V
      (embedPuncturedShellVec L hNf z₀ r_in n H 0 x)
      (embedPuncturedShellVec L hNf z₀ r_in n H 0 y)
      (embedSubRegionChartVec_mem_box L hNf Finset.sdiff_subset hrsf_nn hx)
      (embedSubRegionChartVec_mem_box L hNf Finset.sdiff_subset hrsf_nn hy)
    have hsq_xy : (∑ j, (embedPuncturedShellVec L hNf z₀ r_in n H 0 x j -
          embedPuncturedShellVec L hNf z₀ r_in n H 0 y j) ^ 2) =
        ∑ i, (x i - y i) ^ 2 :=
      embedSubRegionChartVec_sum_sq L hNf Finset.sdiff_subset x y
    dsimp only at hfull
    rwa [hsq_xy] at hfull

/-!
## Section 2 (PASR2): Damping-Uniform Exterior Fading and Nonnegative Pickup Ratio on
   Punctured Ring Groups
-/

private lemma continuous_finAppend_pasr {D₁ D₂ : ℕ} {X : Type*} [TopologicalSpace X]
    {f : X → Fin D₁ → ℝ} {g : X → Fin D₂ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x : X ↦ Fin.append (f x) (g x)) := by
  refine continuous_pi fun j ↦ ?_
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
  cases s with
  | inl i =>
      have h : (fun x : X ↦ Fin.append (f x) (g x) (finSumFinEquiv (Sum.inl i))) =
          fun x ↦ f x i := funext fun _ ↦ by simp
      rw [h]; exact (continuous_apply i).comp hf
  | inr i =>
      have h : (fun x : X ↦ Fin.append (f x) (g x) (finSumFinEquiv (Sum.inr i))) =
          fun x ↦ g x i := funext fun _ ↦ by simp
      rw [h]; exact (continuous_apply i).comp hg

private lemma continuous_stapledPathHolonomy_pasr
    {H₀ : Type*} [Group H₀] [TopologicalSpace H₀] [IsTopologicalGroup H₀]
    {Nf Nc : Fin 4 → ℕ} (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    Continuous fun U : Link4D Nf → H₀ ↦ stapledPathHolonomy U ℓ η σ := by
  have hcsh : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      Continuous fun U : Link4D Nf → H₀ ↦ condStepHol U y ν b := fun y ν b ↦ by
    cases b
    · exact continuous_const
    · exact continuous_apply (y, ν)
  have hfwd : ∀ z : Site4D Nf, Continuous fun U : Link4D Nf → H₀ ↦ fwdTransPath U z η σ :=
    fun z ↦ by
      unfold fwdTransPath
      exact (((hcsh _ _ _).mul (hcsh _ _ _)).mul (hcsh _ _ _)).mul (hcsh _ _ _)
  unfold stapledPathHolonomy longTwoStep
  exact ((hfwd _).mul ((continuous_apply _).mul (continuous_apply _))).mul (hfwd _).inv

private lemma puncturedComponents_continuous_pasr
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in M : ℕ) (H : Finset (Site4D Nc))
    (a β : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → G)
    (V : Link4D Nc → G)
    (hW_c : Continuous (regStapledChartNegLogDensity L hNf
      (puncturedAnnulus4D z₀ r_in M H) a β W_bg W_out V)) :
    let D := puncturedShellDim4D L hNf z₀ r_in M H
    Continuous (puncturedOuterPot L hNf z₀ r_in M H a β W_bg W_out V) ∧
    Continuous (puncturedInnerPot L hNf z₀ r_in M H a β W_bg W_out V) ∧
    (∀ k < M, Continuous (fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      puncturedLayerCoupling L hNf z₀ r_in M H a β W_bg W_out V k p.1 p.2)) := by
  intro D
  let Hc := carrierRange L
  let hCl := isClosed_carrierRange L
  have hs_c : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  have hgrp_vec_c : ∀ (V_bg : Link4D Nf → Hc),
      Continuous (blockFibreGroupField L Nc Nf V_bg) := fun V_bg ↦ by
    refine continuous_pi fun e ↦ ?_
    unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_pos_pasr he]
      exact continuous_const.mul ((continuous_expEucl Hc hCl).comp
        ((EuclideanSpace.equiv (Fin (blockFibreLieDim L)) ℝ).symm.continuous.comp
          (continuous_pi fun _ ↦ continuous_apply _)))
    · simp_rw [dite_neg_pasr he]; exact continuous_const
  have hker_link_c : ∀ (ℓ : Link4D Nc) (v₀ : Hc),
      Continuous (fun U : Link4D Nf → Hc ↦
        Real.log (stapledLinkKer Hc (matrixPlaq L) a U ℓ v₀)) := fun ℓ v₀ ↦ by
    have hact_c : Continuous (fun U : Link4D Nf → Hc ↦
        stapledLinkAct (matrixPlaq L) a U ℓ v₀) := by
      simp_rw [stapledLinkAct_def]
      exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
        continuous_finsetSum _ fun σ _ ↦
          hs_c.comp ((continuous_stapledPathHolonomy_pasr ℓ η σ).inv.mul continuous_const))
    have hnorm_c := continuous_stapledLinkNorm Hc Nf Nc hs_c a ℓ
    have hker_c : Continuous (fun U : Link4D Nf → Hc ↦
        stapledLinkKer Hc (matrixPlaq L) a U ℓ v₀) := by
      unfold stapledLinkKer
      exact (Real.continuous_exp.comp hact_c).div hnorm_c fun U ↦
        (stapledLinkNorm_pos Hc hs_c a U ℓ).ne'
    exact hker_c.log fun U ↦ (stapledLinkKer_pos Hc hs_c a U ℓ v₀).ne'
  have hBout_c : Continuous (puncturedOuterPot L hNf z₀ r_in M H a β W_bg W_out V) := by
    unfold puncturedOuterPot annulusOuterPot
    set V_bg := nonTreeBgToGroupField L
      (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in M)
        (embedPuncturedToFullBg hNf z₀ r_in M H W_bg W_out)
        (embedPuncturedToFullOut hNf z₀ r_in M H W_out))
    have hemb_eq : ∀ x₀ : Fin (D 0) → ℝ,
        embedSingleShellVec L hNf z₀ r_in M 0
          (embedPuncturedShellVec L hNf z₀ r_in M H 0 x₀) =
          embedRegChartVec L hNf (puncturedShell4D z₀ r_in M H 0) x₀ :=
      fun x₀ ↦ embedRegChartVec_embedSubRegionChartVec L hNf Finset.sdiff_subset x₀
    simp_rw [hemb_eq]
    have hU_c := (hgrp_vec_c V_bg).comp
      (embedRegChartVec_laws L hNf (puncturedShell4D z₀ r_in M H 0)).1
    exact (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      hs_c.comp ((continuous_plaquetteHolonomy4D Hc p).comp hU_c))).sub
      (continuous_finsetSum _ fun ℓ _ ↦ (hker_link_c ℓ _).comp hU_c)
  let A_fn := puncturedLayerCoupling L hNf z₀ r_in M H a β W_bg W_out V
  have hAdiff_c : ∀ k : ℕ,
      Continuous (fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        A_fn k p.1 p.2 - A_fn k 0 p.2) := fun k ↦ by
    set V_bg₁ := nonTreeBgToGroupField L
      (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in M)
        (embedPuncturedToFullBg hNf z₀ r_in M H W_bg W_out) (fun _ ↦ 1))
    let twoV := fun yv xv ↦
      embedRegChartVec L hNf (puncturedShell4D z₀ r_in M H (k + 1)) yv +
        embedRegChartVec L hNf (puncturedShell4D z₀ r_in M H k) xv
    have hcancel : (fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
          A_fn k p.1 p.2 - A_fn k 0 p.2) =
        fun p ↦
          ((-β * ∑ q ∈ Finset.univ.filter (fun q : Plaquette4D Nf ↦
                plaquetteMaxShellDist hNf z₀ q = r_in + (M - k)),
              matrixPlaq L (plaquetteHolonomy4D
                (blockFibreGroupField L Nc Nf V_bg₁ (twoV p.1 p.2)) q)) -
            (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
                coarseLinkMaxShellDist z₀ ℓ = r_in + (M - k)),
              Real.log (stapledLinkKer Hc (matrixPlaq L) a
                (blockFibreGroupField L Nc Nf V_bg₁ (twoV p.1 p.2)) ℓ
                (carrierOnto L (V ℓ))))) -
          ((-β * ∑ q ∈ Finset.univ.filter (fun q : Plaquette4D Nf ↦
                plaquetteMaxShellDist hNf z₀ q = r_in + (M - k)),
              matrixPlaq L (plaquetteHolonomy4D
                (blockFibreGroupField L Nc Nf V_bg₁ (twoV 0 p.2)) q)) -
            (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
                coarseLinkMaxShellDist z₀ ℓ = r_in + (M - k)),
              Real.log (stapledLinkKer Hc (matrixPlaq L) a
                (blockFibreGroupField L Nc Nf V_bg₁ (twoV 0 p.2)) ℓ
                (carrierOnto L (V ℓ))))) := by
      funext p; dsimp only [A_fn, V_bg₁, twoV]; unfold puncturedLayerCoupling; ring
    rw [hcancel]
    have hemb2_c : Continuous (fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        twoV p.1 p.2) :=
      ((embedRegChartVec_laws L hNf _).1.comp continuous_fst).add
        ((embedRegChartVec_laws L hNf _).1.comp continuous_snd)
    have hU1_c := (hgrp_vec_c V_bg₁).comp hemb2_c
    have h0_c : Continuous fun _ : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        (0 : Fin (D (k + 1)) → ℝ) := continuous_const
    have hU0_c := (hgrp_vec_c V_bg₁).comp (hemb2_c.comp (h0_c.prodMk continuous_snd))
    exact ((continuous_const.mul (continuous_finsetSum _ fun q _ ↦
        hs_c.comp ((continuous_plaquetteHolonomy4D Hc q).comp hU1_c))).sub
      (continuous_finsetSum _ fun ℓ _ ↦ (hker_link_c ℓ _).comp hU1_c)).sub
      ((continuous_const.mul (continuous_finsetSum _ fun q _ ↦
        hs_c.comp ((continuous_plaquetteHolonomy4D Hc q).comp hU0_c))).sub
      (continuous_finsetSum _ fun ℓ _ ↦ (hker_link_c ℓ _).comp hU0_c))
  have hAy0_c : ∀ (k : ℕ) (x₀ : Fin (D k) → ℝ),
      Continuous (fun y : Fin (D (k + 1)) → ℝ ↦ A_fn k y x₀) := fun k x₀ ↦ by
    have h : (fun y : Fin (D (k + 1)) → ℝ ↦ A_fn k y x₀) =
        fun y ↦ (A_fn k y x₀ - A_fn k 0 x₀) + A_fn k 0 x₀ := by funext y; ring
    rw [h]
    exact ((hAdiff_c k).comp (continuous_id.prodMk continuous_const)).add continuous_const
  let e := puncturedChartEquivFlatDim L hNf z₀ r_in M H
  have hFtot_c : Continuous (fun z : Fin (flatDim D M) → ℝ ↦
      regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in M H) a β W_bg W_out V
        (fun i ↦ z (e i))) :=
    hW_c.comp (continuous_pi fun i ↦ continuous_apply (e i))
  have hJin_c : Continuous (puncturedInnerPot L hNf z₀ r_in M H a β W_bg W_out V) := by
    cases M with
    | zero =>
        have h : puncturedInnerPot L hNf z₀ r_in 0 H a β W_bg W_out V =
            fun y : Fin (D 0) → ℝ ↦
              regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in 0 H)
                  a β W_bg W_out V (fun i ↦ y (e i)) -
                puncturedExtConst L hNf z₀ r_in 0 H a β W_bg W_out V -
                puncturedOuterPot L hNf z₀ r_in 0 H a β W_bg W_out V y := by
          funext y
          have hlay := regStapledChartNegLogDensity_punctured_eq_flatLayered
            L hNf z₀ r_in 0 H a β W_bg W_out V y
          dsimp only [flatHead, flatLayeredDensity] at hlay; linarith
        rw [h]
        exact (hFtot_c.sub continuous_const).sub hBout_c
    | succ m =>
        have h : puncturedInnerPot L hNf z₀ r_in (m + 1) H a β W_bg W_out V =
            fun y : Fin (D (m + 1)) → ℝ ↦
              regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in (m + 1) H)
                  a β W_bg W_out V
                  (fun i ↦ Fin.append y (0 : Fin (flatDim D m) → ℝ) (e i)) -
                puncturedExtConst L hNf z₀ r_in (m + 1) H a β W_bg W_out V -
                A_fn m y (flatHead D m 0) -
                flatLayeredDensity D A_fn
                  (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (m + 1) H a β W_bg W_out V)
                  m 0 0 := by
          funext y
          have hlay := regStapledChartNegLogDensity_punctured_eq_flatLayered
            L hNf z₀ r_in (m + 1) H a β W_bg W_out V
            (Fin.append y (0 : Fin (flatDim D m) → ℝ))
          dsimp only at hlay
          rw [flatHead_succ_append, flatLayeredDensity_succ_append] at hlay
          dsimp only [A_fn]; linarith
        rw [h]
        have happ_c := continuous_finAppend_pasr
          (f := fun y : Fin (D (m + 1)) → ℝ ↦ y)
          (g := fun _ : Fin (D (m + 1)) → ℝ ↦ (0 : Fin (flatDim D m) → ℝ))
          continuous_id continuous_const
        exact (((hFtot_c.comp happ_c).sub continuous_const).sub
          (hAy0_c m (flatHead D m 0))).sub continuous_const
  have hFlat_M_c : Continuous (flatLayeredDensity D A_fn
      (fun _ ↦ puncturedOuterPot L hNf z₀ r_in M H a β W_bg W_out V) M 0) := by
    have h : flatLayeredDensity D A_fn
          (fun _ ↦ puncturedOuterPot L hNf z₀ r_in M H a β W_bg W_out V) M 0 =
        fun z : Fin (flatDim D M) → ℝ ↦
          regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in M H)
              a β W_bg W_out V (fun i ↦ z (e i)) -
            puncturedExtConst L hNf z₀ r_in M H a β W_bg W_out V -
            puncturedInnerPot L hNf z₀ r_in M H a β W_bg W_out V (flatHead D M z) := by
      funext z
      have hlay := regStapledChartNegLogDensity_punctured_eq_flatLayered
        L hNf z₀ r_in M H a β W_bg W_out V z
      dsimp only [A_fn] at hlay ⊢; linarith
    rw [h]
    exact (hFtot_c.sub continuous_const).sub (hJin_c.comp (continuous_flatHead D M))
  have hind : ∀ j : ℕ,
      Continuous (flatLayeredDensity D A_fn
        (fun _ ↦ puncturedOuterPot L hNf z₀ r_in M H a β W_bg W_out V) j 0) →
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
                (fun _ ↦ puncturedOuterPot L hNf z₀ r_in M H a β W_bg W_out V) j 0 w) := by
          have heq : (fun w : Fin (flatDim D j) → ℝ ↦
                A_fn j 0 (flatHead D j w) +
                  flatLayeredDensity D A_fn
                    (fun _ ↦ puncturedOuterPot L hNf z₀ r_in M H a β W_bg W_out V) j 0 w) =
              fun w ↦ flatLayeredDensity D A_fn
                (fun _ ↦ puncturedOuterPot L hNf z₀ r_in M H a β W_bg W_out V) (j + 1) 0
                (Fin.append (0 : Fin (D (j + 1)) → ℝ) w) := by
            funext w; exact (flatLayeredDensity_succ_append D A_fn _ j 0 0 w).symm
          rw [heq]
          exact hFj1.comp (continuous_finAppend_pasr continuous_const continuous_id)
        have hAj0_c : Continuous (fun x : Fin (D j) → ℝ ↦ A_fn j 0 x) := by
          cases j with
          | zero =>
              have heq : (fun x : Fin (D 0) → ℝ ↦ A_fn 0 0 x) =
                  fun x ↦ (A_fn 0 0 (flatHead D 0 x) +
                    flatLayeredDensity D A_fn
                      (fun _ ↦ puncturedOuterPot L hNf z₀ r_in M H a β W_bg W_out V) 0 0 x) -
                    puncturedOuterPot L hNf z₀ r_in M H a β W_bg W_out V x := by
                funext x; dsimp only [flatHead, flatLayeredDensity]; ring
              rw [heq]; exact hslice_w.sub hBout_c
          | succ j' =>
              let emb : (Fin (D (j' + 1)) → ℝ) → (Fin (flatDim D (j' + 1)) → ℝ) :=
                fun x ↦ Fin.append x (0 : Fin (flatDim D j') → ℝ)
              have hemb_c : Continuous emb :=
                continuous_finAppend_pasr continuous_id continuous_const
              have heq : (fun x : Fin (D (j' + 1)) → ℝ ↦ A_fn (j' + 1) 0 x) =
                  fun x ↦ (A_fn (j' + 1) 0 (flatHead D (j' + 1) (emb x)) +
                    flatLayeredDensity D A_fn
                      (fun _ ↦ puncturedOuterPot L hNf z₀ r_in M H a β W_bg W_out V)
                      (j' + 1) 0 (emb x)) -
                    A_fn j' x (flatHead D j' 0) -
                    flatLayeredDensity D A_fn
                      (fun _ ↦ puncturedOuterPot L hNf z₀ r_in M H a β W_bg W_out V) j' 0 0 := by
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
            (fun _ ↦ puncturedOuterPot L hNf z₀ r_in M H a β W_bg W_out V) j 0) := by
          have heq : flatLayeredDensity D A_fn
                (fun _ ↦ puncturedOuterPot L hNf z₀ r_in M H a β W_bg W_out V) j 0 =
              fun w ↦ (A_fn j 0 (flatHead D j w) +
                flatLayeredDensity D A_fn
                  (fun _ ↦ puncturedOuterPot L hNf z₀ r_in M H a β W_bg W_out V) j 0 w) -
                A_fn j 0 (flatHead D j w) := by funext w; ring
          rw [heq]; exact hslice_w.sub (hAj0_c.comp (continuous_flatHead D j))
        intro k hk
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
        · exact hAj_c
        · exact ih hFj_c k hlt
  exact ⟨hBout_c, hJin_c, hind M hFlat_M_c⟩

private lemma puncturedInnerPot_congr_inner_and_holes
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in m : ℕ) (H : Finset (Site4D Nc))
    (a β : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in m H) → G)
    {W_out₁ W_out₀ : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in m H) → G}
    (hagree : ∀ v : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in m H),
      siteInfDist z₀ (fineBlock4D hNf v.1.1.1) ≤ r_in + m → W_out₁ v = W_out₀ v)
    (V : Link4D Nc → G)
    (y_m : Fin (puncturedShellDim4D L hNf z₀ r_in m H m) → ℝ) :
    puncturedInnerPot L hNf z₀ r_in m H a β W_bg W_out₁ V y_m =
      puncturedInnerPot L hNf z₀ r_in m H a β W_bg W_out₀ V y_m := by
  let Λ_p := puncturedAnnulus4D z₀ r_in m H
  have hU_in : ∀ e_f : Link4D Nf, siteInfDist z₀ (fineBlock4D hNf e_f.1) ≤ r_in →
      blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_p W_bg W_out₁))
          (embedRegChartVec L hNf (puncturedShell4D z₀ r_in m H m) y_m) e_f =
        blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_p W_bg W_out₀))
          (embedRegChartVec L hNf (puncturedShell4D z₀ r_in m H m) y_m) e_f := fun e_f hle ↦ by
    have hv : nonTreeBgToGroupField L (patchNonTree hNf Λ_p W_bg W_out₁) e_f =
        nonTreeBgToGroupField L (patchNonTree hNf Λ_p W_bg W_out₀) e_f := by
      unfold nonTreeBgToGroupField extendTreeOne patchNonTree
      by_cases hnt : e_f ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [dite_pos_pasr hnt, dite_pos_pasr hnt]; dsimp only
        by_cases hp : fineBlock4D hNf e_f.1 ∈ Λ_p
        · rw [dite_pos_pasr hp, dite_pos_pasr hp]
        · rw [dite_neg_pasr hp, dite_neg_pasr hp,
            hagree ⟨⟨e_f, hnt⟩, hp⟩ (hle.trans (Nat.le_add_right r_in m))]
      · rw [dite_neg_pasr hnt, dite_neg_pasr hnt]
    unfold blockFibreGroupField; rw [hv]
  unfold puncturedInnerPot
  dsimp only
  have hp_eq : (∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
        plaquetteMaxShellDist hNf z₀ p = r_in),
      matrixPlaq L (plaquetteHolonomy4D
        (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_p W_bg W_out₁))
          (embedRegChartVec L hNf (puncturedShell4D z₀ r_in m H m) y_m)) p)) =
      ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D Nf ↦
        plaquetteMaxShellDist hNf z₀ p = r_in),
      matrixPlaq L (plaquetteHolonomy4D
        (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_p W_bg W_out₀))
          (embedRegChartVec L hNf (puncturedShell4D z₀ r_in m H m) y_m)) p) :=
    Finset.sum_congr rfl fun p hp ↦ by
      have hmx : plaquetteMaxShellDist hNf z₀ p = r_in := (Finset.mem_filter.mp hp).2
      have d0 : siteInfDist z₀ (fineBlock4D hNf p.1) ≤ r_in := by
        unfold plaquetteMaxShellDist at hmx; omega
      have d1 : siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 p.2.1.1)) ≤ r_in := by
        unfold plaquetteMaxShellDist at hmx; omega
      have d2 : siteInfDist z₀ (fineBlock4D hNf (shiftSite4D p.1 p.2.1.2)) ≤ r_in := by
        unfold plaquetteMaxShellDist at hmx; omega
      refine congrArg (matrixPlaq L) ?_
      unfold plaquetteHolonomy4D; dsimp only
      rw [hU_in (p.1, p.2.1.1) d0, hU_in (shiftSite4D p.1 p.2.1.1, p.2.1.2) d1,
        hU_in (shiftSite4D p.1 p.2.1.2, p.2.1.1) d2, hU_in (p.1, p.2.1.2) d0]
  have hl_eq : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
        coarseLinkMaxShellDist z₀ ℓ = r_in),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
        (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_p W_bg W_out₁))
          (embedRegChartVec L hNf (puncturedShell4D z₀ r_in m H m) y_m)) ℓ
        (carrierOnto L (V ℓ)))) =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
        coarseLinkMaxShellDist z₀ ℓ = r_in),
      Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
        (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_p W_bg W_out₀))
          (embedRegChartVec L hNf (puncturedShell4D z₀ r_in m H m) y_m)) ℓ
        (carrierOnto L (V ℓ))) :=
    Finset.sum_congr rfl fun ℓ hℓ ↦ by
      have hmx : coarseLinkMaxShellDist z₀ ℓ = r_in := (Finset.mem_filter.mp hℓ).2
      refine congrArg Real.log ((stapledLinkKer_congr_pair (carrierRange L) hNf
        (matrixPlaq L) a ℓ (fun e_f he ↦ hU_in e_f (by
          unfold coarseLinkMaxShellDist at hmx
          rcases he with h1 | h2 <;> [rw [h1]; rw [h2]] <;> omega)) _).2.2)
  dsimp only [Λ_p] at hp_eq hl_eq
  rw [hp_eq, hl_eq]

/-- **`PASR2` (`puncturedBlockAnnulus_boxProbExpect_fading_and_ratio`).**
    Across any concentric ring group `puncturedAnnulus4D z₀ r_in (n + 1) H` punctured by an
    arbitrary frozen hole set `H`, whenever the `1`-collar and active coarse links of the active
    complement `Γ \ H` are clean, varying the outer exterior settings (`siteInfDist > r_in + n + 1`)
    while keeping the inner cavity (`siteInfDist < r_in`) and frozen holes (`Γ ∩ H`) fixed shifts
    any bounded continuous innermost-shell pickup by at most `2 * BG * (exp(2 * Ω_n) - 1)` and
    preserves the two-sided nonnegative pickup ratio `exp(2 * Ω_n)` at the damping-free contraction
    rate `annulusCleanContractionRatio L a_ker < 1`. -/
theorem puncturedBlockAnnulus_boxProbExpect_fading_and_ratio
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
        {a_ker β r_sf r_plaq r_align : ℝ}
        (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (W_out₁ W_out₀ : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (V : Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        (∀ v : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H),
          siteInfDist z₀ (fineBlock4D hNf v.1.1.1) ≤ r_in + (n + 1) → W_out₁ v = W_out₀ v) →
        (∀ W_out ∈ ({W_out₁, W_out₀} : Set _),
          ∀ p : Plaquette4D Nf,
            fineBlock4D hNf p.1 ∈
              regCollarBlocks Nc 1 (puncturedAnnulus4D z₀ r_in (n + 1) H) →
            frobNorm ((plaquetteHolonomy4D
              (nonTreeBgToGroupField L (patchNonTree hNf
                (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) p).1.1 - 1) ≤
              2 * r_plaq) →
        (∀ W_out ∈ ({W_out₁, W_out₀} : Set _),
          ∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ η σ)⁻¹ *
                carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        let Λ_p := puncturedAnnulus4D z₀ r_in (n + 1) H
        let D := puncturedShellDim4D L hNf z₀ r_in (n + 1) H
        let e := puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) *
            Real.sqrt (annulusShellDim4D L hNf z₀ r_in (n + 1) 0 : ℝ)
        let Ω_n := chainSlopeConst κ ℓ_c lam n * (Real.sqrt (D (n + 1) : ℝ) * (2 * r_sf))
        (∀ {G_in : (Fin (D (n + 1)) → ℝ) → ℝ} {BG : ℝ},
          Continuous G_in →
          (∀ y : Fin (D (n + 1)) → ℝ, (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) → |G_in y| ≤ BG) →
          |boxProbExpect (regBlockFibreDim L hNf Λ_p) (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_p (a_ker * β) β W_bg W_out₁ V)
              (fun x_p ↦ G_in (flatHead D (n + 1) (fun j ↦ x_p (e.symm j)))) -
            boxProbExpect (regBlockFibreDim L hNf Λ_p) (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_p (a_ker * β) β W_bg W_out₀ V)
              (fun x_p ↦ G_in (flatHead D (n + 1) (fun j ↦ x_p (e.symm j))))| ≤
            2 * BG * (Real.exp (2 * Ω_n) - 1)) ∧
        (∀ {G_in : (Fin (D (n + 1)) → ℝ) → ℝ},
          Continuous G_in →
          (∀ y : Fin (D (n + 1)) → ℝ, (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) → 0 ≤ G_in y) →
          boxProbExpect (regBlockFibreDim L hNf Λ_p) (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_p (a_ker * β) β W_bg W_out₁ V)
              (fun x_p ↦ G_in (flatHead D (n + 1) (fun j ↦ x_p (e.symm j)))) ≤
            Real.exp (2 * Ω_n) *
              boxProbExpect (regBlockFibreDim L hNf Λ_p) (-r_sf) r_sf
                (regStapledChartNegLogDensity L hNf Λ_p (a_ker * β) β W_bg W_out₀ V)
                (fun x_p ↦ G_in (flatHead D (n + 1) (fun j ↦ x_p (e.symm j))))) := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hconv_thm⟩ :=
    regStapledChartNegLogDensity_collar_midpoint_strong_convex L
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker β r_sf r_plaq r_align W_bg W_out₁ W_out₀ V
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hagree hplaq_col halign_act
    Λ_p D e κ ℓ_c lam Ω_n
  have ha_nn : 0 ≤ a_ker * β := mul_nonneg ha_pos.le hβ
  have hlt : -r_sf < r_sf := by linarith
  have h2rsf : r_sf - (-r_sf) = 2 * r_sf := by ring
  obtain ⟨hκ_pos, hW1_c, hW1_sc⟩ := hconv_thm hNf Λ_p W_bg W_out₁ V
    ha_pos ha_max hβ hrsf_pos.le hrplaq hralign hrm_le
    (hplaq_col W_out₁ (Set.mem_insert _ _))
    (halign_act W_out₁ (Set.mem_insert _ _)) hr_cap
  obtain ⟨_, hW0_c, hW0_sc⟩ := hconv_thm hNf Λ_p W_bg W_out₀ V
    ha_pos ha_max hβ hrsf_pos.le hrplaq hralign hrm_le
    (hplaq_col W_out₀ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    (halign_act W_out₀ (Set.mem_insert_of_mem _ (Set.mem_singleton _))) hr_cap
  obtain ⟨hB1_c, _, _⟩ := puncturedComponents_continuous_pasr L hNf z₀ r_in (n + 1) H
    (a_ker * β) β W_bg W_out₁ V hW1_c
  obtain ⟨hB0_c, hJ0_c, hA0_c⟩ := puncturedComponents_continuous_pasr L hNf z₀ r_in (n + 1) H
    (a_ker * β) β W_bg W_out₀ V hW0_c
  set J := puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out₀ V
  set A := puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out₀ V
  set B₁ := puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out₁ V
  set B₀ := puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out₀ V
  have hagree_holes : ∀ v : NonTreeOut4D Nc Nf hNf Λ_p,
      fineBlock4D hNf v.1.1.1 ∈ concentricBlockAnnulus4D z₀ r_in (n + 1) →
        W_out₁ v = W_out₀ v := fun v hv ↦
    hagree v (Finset.mem_filter.mp hv).2.2
  have hbg_full_eq : embedPuncturedToFullBg hNf z₀ r_in (n + 1) H W_bg W_out₁ =
      embedPuncturedToFullBg hNf z₀ r_in (n + 1) H W_bg W_out₀ := by
    funext u; unfold embedPuncturedToFullBg
    split_ifs with hp
    · rfl
    · exact hagree_holes ⟨u.1, hp⟩ u.2
  have hA1_eq : puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out₁ V = A := by
    funext k y x; unfold A puncturedLayerCoupling; rw [hbg_full_eq]
  have hJ1_eq : puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out₁ V = J :=
    funext fun y ↦ puncturedInnerPot_congr_inner_and_holes L hNf z₀ r_in (n + 1) H
      (a_ker * β) β W_bg hagree V y
  have hflat1 : FlatChainConvex D (-r_sf) r_sf κ A (fun _ ↦ B₁) 0 (n + 1) J := by
    intro z₁ z₂ hz₁ hz₂
    have h1 := hW1_sc (fun i ↦ z₁ (e i)) (fun i ↦ z₂ (e i))
      (fun i ↦ hz₁ (e i)) (fun i ↦ hz₂ (e i))
    have hmid_e : (fun i ↦ (z₁ (e i) + z₂ (e i)) / 2) =
        fun i ↦ ((fun j ↦ (z₁ j + z₂ j) / 2) (e i)) := rfl
    rw [hmid_e,
      regStapledChartNegLogDensity_punctured_eq_flatLayered L hNf z₀ r_in (n + 1) H (a_ker * β) β
        W_bg W_out₁ V (fun j ↦ (z₁ j + z₂ j) / 2),
      regStapledChartNegLogDensity_punctured_eq_flatLayered L hNf z₀ r_in (n + 1) H (a_ker * β) β
        W_bg W_out₁ V z₁,
      regStapledChartNegLogDensity_punctured_eq_flatLayered L hNf z₀ r_in (n + 1) H (a_ker * β) β
        W_bg W_out₁ V z₂] at h1
    have hnorm_e : (∑ i : Fin (regBlockFibreDim L hNf Λ_p), (z₁ (e i) - z₂ (e i)) ^ 2) =
        ∑ j : Fin (flatDim D (n + 1)), (z₁ j - z₂ j) ^ 2 :=
      Equiv.sum_comp e (fun j ↦ (z₁ j - z₂ j) ^ 2)
    rw [hJ1_eq, hA1_eq, hnorm_e] at h1
    dsimp only [B₁] at h1 ⊢
    linarith
  have hflat0 : FlatChainConvex D (-r_sf) r_sf κ A (fun _ ↦ B₀) 0 (n + 1) J := by
    intro z₁ z₂ hz₁ hz₂
    have h1 := hW0_sc (fun i ↦ z₁ (e i)) (fun i ↦ z₂ (e i))
      (fun i ↦ hz₁ (e i)) (fun i ↦ hz₂ (e i))
    have hmid_e : (fun i ↦ (z₁ (e i) + z₂ (e i)) / 2) =
        fun i ↦ ((fun j ↦ (z₁ j + z₂ j) / 2) (e i)) := rfl
    rw [hmid_e,
      regStapledChartNegLogDensity_punctured_eq_flatLayered L hNf z₀ r_in (n + 1) H (a_ker * β) β
        W_bg W_out₀ V (fun j ↦ (z₁ j + z₂ j) / 2),
      regStapledChartNegLogDensity_punctured_eq_flatLayered L hNf z₀ r_in (n + 1) H (a_ker * β) β
        W_bg W_out₀ V z₁,
      regStapledChartNegLogDensity_punctured_eq_flatLayered L hNf z₀ r_in (n + 1) H (a_ker * β) β
        W_bg W_out₀ V z₂] at h1
    have hnorm_e : (∑ i : Fin (regBlockFibreDim L hNf Λ_p), (z₁ (e i) - z₂ (e i)) ^ 2) =
        ∑ j : Fin (flatDim D (n + 1)), (z₁ j - z₂ j) ^ 2 :=
      Equiv.sum_comp e (fun j ↦ (z₁ j - z₂ j) ^ 2)
    rw [hnorm_e] at h1
    dsimp only [J, A, B₀] at h1 ⊢
    linarith
  have hX : ∀ k < n + 1, ∀ y y' : Fin (D (k + 1)) → ℝ,
      (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) → (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
      ∀ x x' : Fin (D k) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ_c * Real.sqrt (∑ j, (y' j - y j) ^ 2) * Real.sqrt (∑ i, (x i - x' i) ^ 2) := by
    intro k hk y y' hy hy' x x' hx hx'
    refine puncturedLayerCoupling_cleanActive_crossLip_le L hNf z₀ r_in (n + 1) H
      ha_nn hβ hralign W_bg W_out₀ V hk (fun ℓ _ h1p _ η hη σ ↦ ?_) hcollar_cap
      y y' hy hy' x x' hx hx'
    have hact_mem : ℓ ∈ regActiveCoarseLinks Nc Λ_p :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, Or.inl h1p⟩
    exact halign_act W_out₀ (Set.mem_insert_of_mem _ (Set.mem_singleton _)) ℓ hact_mem η hη σ
  have hB_diff : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
      |(B₁ x - B₀ x) - (B₁ y - B₀ y)| ≤
        lam * Real.sqrt (∑ i, (x i - y i) ^ 2) := fun x y hx hy ↦ by
    have hr16 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16 :=
      hrm_le.trans (hr_0_100.trans (by norm_num))
    have hb := puncturedOuterPot_twoExteriors_lip_le L hNf z₀ r_in (n + 1) H (a := a_ker * β)
      hβ hr16 W_bg W_out₁ W_out₀ hagree_holes V x y hx hy
    rwa [abs_of_nonneg ha_nn] at hb
  have hℓ_nn : 0 ≤ ℓ_c := by
    dsimp only [ℓ_c]; unfold annulusCleanCrossConst
    have hc := (cleanStapledKerCrossConst_pos L).le; positivity
  have hlam_nn : 0 ≤ lam := by dsimp only [lam]; positivity
  refine ⟨fun {G_in BG} hG_c hGb ↦ ?_, fun {G_in} hG_c hG_nn ↦ ?_⟩
  · have hφ_c : Continuous (fun x_p : Fin (regBlockFibreDim L hNf Λ_p) → ℝ ↦
        G_in (flatHead D (n + 1) (fun j ↦ x_p (e.symm j)))) :=
      hG_c.comp ((continuous_flatHead D (n + 1)).comp
        (continuous_pi fun j ↦ continuous_apply (e.symm j)))
    have hrw1 := boxProbExpect_punctured_eq_flatLayered L hNf z₀ r_in (n + 1) H hrsf_pos
      (a_ker * β) β W_bg W_out₁ V hW1_c hφ_c
    have hrw0 := boxProbExpect_punctured_eq_flatLayered L hNf z₀ r_in (n + 1) H hrsf_pos
      (a_ker * β) β W_bg W_out₀ V hW0_c hφ_c
    dsimp only at hrw1 hrw0
    have hcomp_e : (fun z : Fin (flatDim D (n + 1)) → ℝ ↦
        G_in (flatHead D (n + 1) (fun j ↦ z (e (e.symm j))))) =
        fun z ↦ G_in (flatHead D (n + 1) z) := by
      funext z; congr 2; funext j; rw [e.apply_symm_apply]
    rw [hJ1_eq, hA1_eq, hcomp_e] at hrw1
    rw [hcomp_e] at hrw0
    rw [hrw1, hrw0]
    have hfjc := boxProbExpect_flatLayered_bounded_pickup_two_exteriors_of_full_flat
      hlt hκ_pos hℓ_nn hlam_nn n hA0_c hX hB0_c hB1_c hB_diff hflat0 hflat1 hJ0_c hG_c hGb
    rwa [h2rsf] at hfjc
  · have hφ_c : Continuous (fun x_p : Fin (regBlockFibreDim L hNf Λ_p) → ℝ ↦
        G_in (flatHead D (n + 1) (fun j ↦ x_p (e.symm j)))) :=
      hG_c.comp ((continuous_flatHead D (n + 1)).comp
        (continuous_pi fun j ↦ continuous_apply (e.symm j)))
    have hrw1 := boxProbExpect_punctured_eq_flatLayered L hNf z₀ r_in (n + 1) H hrsf_pos
      (a_ker * β) β W_bg W_out₁ V hW1_c hφ_c
    have hrw0 := boxProbExpect_punctured_eq_flatLayered L hNf z₀ r_in (n + 1) H hrsf_pos
      (a_ker * β) β W_bg W_out₀ V hW0_c hφ_c
    dsimp only at hrw1 hrw0
    have hcomp_e : (fun z : Fin (flatDim D (n + 1)) → ℝ ↦
        G_in (flatHead D (n + 1) (fun j ↦ z (e (e.symm j))))) =
        fun z ↦ G_in (flatHead D (n + 1) z) := by
      funext z; congr 2; funext j; rw [e.apply_symm_apply]
    rw [hJ1_eq, hA1_eq, hcomp_e] at hrw1
    rw [hcomp_e] at hrw0
    rw [hrw1, hrw0]
    have hnpr := (boxProbExpect_flatLayered_nonneg_pickup_ratio_two_exteriors
      hlt hκ_pos hℓ_nn hlam_nn n hA0_c hX hB0_c hB1_c hB_diff
      (fun y hy ↦ flatChainConvex_slice hflat0 y hy)
      (fun y hy ↦ flatChainConvex_slice hflat1 y hy) hJ0_c hG_c hG_nn).1
    rwa [h2rsf] at hnpr

/-!
## Section 3 (PASR3): 5-Fine-Shell Window Generalization of the (E2) Rung Step and Regional
   Lattice Fine-Slice Feed
-/

private lemma flatDim_mono_pasr (D_s : ℕ → ℕ) :
    ∀ {a₁ a₂ : ℕ}, a₁ ≤ a₂ → flatDim D_s a₁ ≤ flatDim D_s a₂
  | _, 0, hle => by
      have h0 := Nat.eq_zero_of_le_zero hle; subst h0; exact le_rfl
  | a₁, a₂ + 1, hle => by
      by_cases ht : a₁ = a₂ + 1
      · subst ht; exact le_rfl
      · exact (flatDim_mono_pasr D_s (by omega : a₁ ≤ a₂)).trans (Nat.le_add_left _ _)

private lemma flatDim_add_le_of_lt_pasr (D_s : ℕ → ℕ) {m f : ℕ} (h : m < f) :
    D_s f + flatDim D_s m ≤ flatDim D_s f := by
  obtain ⟨f', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f ≠ 0)
  have h1 : flatDim D_s m ≤ flatDim D_s f' := flatDim_mono_pasr D_s (by omega)
  change D_s (f' + 1) + flatDim D_s m ≤ D_s (f' + 1) + flatDim D_s f'
  omega

private lemma flatDim_range_split_eq_pasr (D : ℕ → ℕ) (m : ℕ) :
    ∀ r : ℕ, flatDim (fun q ↦ D (m + 1 + q)) r + flatDim D m = flatDim D (m + 1 + r)
  | 0 => rfl
  | r + 1 => by
      change (D (m + 1 + (r + 1)) + flatDim (fun q ↦ D (m + 1 + q)) r) + flatDim D m =
        D (m + 1 + (r + 1)) + flatDim D (m + 1 + r)
      rw [add_assoc, flatDim_range_split_eq_pasr D m r]



private lemma flatLayerSet_zero_pos_pasr (D : ℕ → ℕ) {k : ℕ} (hk : k = 0)
    (z : Fin (flatDim D 0) → ℝ) (v : Fin (D k) → ℝ) :
    flatLayerSet D 0 k z v = fun i ↦ v (Fin.cast (congrArg D hk.symm) i) := by
  dsimp only [flatLayerSet]; exact dite_pos_pasr hk _ _

private lemma flatLayerSet_zero_neg_pasr (D : ℕ → ℕ) {k : ℕ} (hk : k ≠ 0)
    (z : Fin (flatDim D 0) → ℝ) (v : Fin (D k) → ℝ) :
    flatLayerSet D 0 k z v = z := by
  dsimp only [flatLayerSet]; exact dite_neg_pasr hk _ _

private lemma flatLayerSet_succ_pos_pasr (D : ℕ → ℕ) (M : ℕ) {k : ℕ} (hk : k = M + 1)
    (z : Fin (flatDim D (M + 1)) → ℝ) (v : Fin (D k) → ℝ) :
    flatLayerSet D (M + 1) k z v =
      (Fin.append (fun i ↦ v (Fin.cast (congrArg D hk.symm) i)) (flatTail D M z) :
        Fin (flatDim D (M + 1)) → ℝ) := by
  dsimp only [flatLayerSet]; exact dite_pos_pasr hk _ _

private lemma flatLayerSet_succ_neg_pasr (D : ℕ → ℕ) (M : ℕ) {k : ℕ} (hk : k ≠ M + 1)
    (z : Fin (flatDim D (M + 1)) → ℝ) (v : Fin (D k) → ℝ) :
    flatLayerSet D (M + 1) k z v =
      (Fin.append (flatHead D (M + 1) z) (flatLayerSet D M k (flatTail D M z) v) :
        Fin (flatDim D (M + 1)) → ℝ) := by
  dsimp only [flatLayerSet]; exact dite_neg_pasr hk _ _

private lemma flatHead_tail_append_pasr (D : ℕ → ℕ) (M : ℕ) (z : Fin (flatDim D (M + 1)) → ℝ) :
    Fin.append (flatHead D (M + 1) z) (flatTail D M z) = z := by
  funext idx
  induction idx using Fin.addCases with
  | left i => rw [Fin.append_left]; rfl
  | right j => rw [Fin.append_right]; rfl

private lemma flatLayerSet_mem_box_pasr {D : ℕ → ℕ} {a b : ℝ} :
    ∀ (M k : ℕ) {z : Fin (flatDim D M) → ℝ} {v : Fin (D k) → ℝ},
      (∀ idx, z idx ∈ Set.Icc a b) → (∀ i, v i ∈ Set.Icc a b) →
      ∀ idx, flatLayerSet D M k z v idx ∈ Set.Icc a b
  | 0, k, z, v, hz, hv, idx => by
      by_cases hk0 : k = 0
      · rw [flatLayerSet_zero_pos_pasr D hk0]; exact hv _
      · rw [flatLayerSet_zero_neg_pasr D hk0]; exact hz idx
  | M + 1, k, z, v, hz, hv, idx => by
      by_cases htop : k = M + 1
      · rw [flatLayerSet_succ_pos_pasr D M htop]
        exact append_mem_box (fun _ ↦ hv _)
          (fun j ↦ hz (Fin.natAdd (D (M + 1)) j)) idx
      · rw [flatLayerSet_succ_neg_pasr D M htop]
        exact append_mem_box (fun i ↦ hz (Fin.castAdd (flatDim D M) i))
          (flatLayerSet_mem_box_pasr M k (fun j ↦ hz (Fin.natAdd (D (M + 1)) j)) hv) idx

private lemma flatLayerSet_self_pasr (D : ℕ → ℕ) :
    ∀ (M k : ℕ) (z : Fin (flatDim D M) → ℝ),
      flatLayerSet D M k z (flatLayerProj D M k z) = z
  | 0, k, z => by
      by_cases hk0 : k = 0
      · subst hk0; dsimp only [flatLayerSet, flatLayerProj]; simp only [↓reduceDIte]; rfl
      · exact flatLayerSet_zero_neg_pasr D hk0 z _
  | M + 1, k, z => by
      by_cases htop : k = M + 1
      · erw [flatLayerSet_succ_pos_pasr D M htop, flatLayerProj_succ_pos_pasr D M htop]
        have hhd : (fun i : Fin (D (M + 1)) ↦
            flatHead D (M + 1) z (Fin.cast (congrArg D htop)
              (Fin.cast (congrArg D htop.symm) i))) = flatHead D (M + 1) z := by
          funext i; simp only [Fin.cast_cast, Fin.cast_refl, id_eq]
        rw [hhd, flatHead_tail_append_pasr]
      · rw [flatLayerSet_succ_neg_pasr D M htop, flatLayerProj_succ_neg_pasr D M htop,
          flatLayerSet_self_pasr D M k (flatTail D M z), flatHead_tail_append_pasr]

private lemma flatLayerSet_comm_pasr (D : ℕ → ℕ) :
    ∀ (M i j : ℕ), i ≠ j → ∀ (z : Fin (flatDim D M) → ℝ)
      (u : Fin (D i) → ℝ) (v : Fin (D j) → ℝ),
      flatLayerSet D M i (flatLayerSet D M j z v) u =
        flatLayerSet D M j (flatLayerSet D M i z u) v
  | 0, i, j, hij, z, u, v => by
      by_cases hi0 : i = 0
      · have hj0 : j ≠ 0 := fun h ↦ hij (hi0.trans h.symm)
        subst hi0; dsimp only [flatLayerSet]; simp only [hj0, ↓reduceDIte]
      · by_cases hj0 : j = 0
        · subst hj0; dsimp only [flatLayerSet]; simp only [hi0, ↓reduceDIte]
        · dsimp only [flatLayerSet]; simp only [hi0, hj0, ↓reduceDIte]
  | M + 1, i, j, hij, z, u, v => by
      by_cases hi : i = M + 1
      · have hj : j ≠ M + 1 := fun h ↦ hij (hi.trans h.symm)
        erw [flatLayerSet_succ_neg_pasr D M hj, flatLayerSet_succ_pos_pasr D M hi,
          flatLayerSet_succ_pos_pasr D M hi, flatLayerSet_succ_neg_pasr D M hj]
        have htl1 : flatTail D M (Fin.append (flatHead D (M + 1) z)
            (flatLayerSet D M j (flatTail D M z) v)) =
            flatLayerSet D M j (flatTail D M z) v :=
          funext fun q ↦ Fin.append_right _ _ q
        have hhd2 : flatHead D (M + 1) (Fin.append
            (fun q ↦ u (Fin.cast (congrArg D hi.symm) q))
            (flatTail D M z)) = fun q ↦ u (Fin.cast (congrArg D hi.symm) q) :=
          flatHead_succ_append D M _ _
        have htl2 : flatTail D M (Fin.append
            (fun q ↦ u (Fin.cast (congrArg D hi.symm) q))
            (flatTail D M z)) = flatTail D M z :=
          funext fun q ↦ Fin.append_right _ _ q
        rw [htl1, hhd2, htl2]
      · by_cases hj : j = M + 1
        · erw [flatLayerSet_succ_neg_pasr D M hi, flatLayerSet_succ_pos_pasr D M hj,
            flatLayerSet_succ_pos_pasr D M hj, flatLayerSet_succ_neg_pasr D M hi]
          have hhd1 : flatHead D (M + 1) (Fin.append
              (fun q ↦ v (Fin.cast (congrArg D hj.symm) q))
              (flatTail D M z)) = fun q ↦ v (Fin.cast (congrArg D hj.symm) q) :=
            flatHead_succ_append D M _ _
          have htl1 : flatTail D M (Fin.append
              (fun q ↦ v (Fin.cast (congrArg D hj.symm) q))
              (flatTail D M z)) = flatTail D M z :=
            funext fun q ↦ Fin.append_right _ _ q
          have htl2 : flatTail D M (Fin.append (flatHead D (M + 1) z)
              (flatLayerSet D M i (flatTail D M z) u)) =
              flatLayerSet D M i (flatTail D M z) u :=
            funext fun q ↦ Fin.append_right _ _ q
          rw [hhd1, htl1, htl2]
        · erw [flatLayerSet_succ_neg_pasr D M hi, flatLayerSet_succ_neg_pasr D M hj,
            flatLayerSet_succ_neg_pasr D M hj, flatLayerSet_succ_neg_pasr D M hi]
          have hhd1 : flatHead D (M + 1) (Fin.append (flatHead D (M + 1) z)
              (flatLayerSet D M j (flatTail D M z) v)) = flatHead D (M + 1) z :=
            flatHead_succ_append D M _ _
          have htl1 : flatTail D M (Fin.append (flatHead D (M + 1) z)
              (flatLayerSet D M j (flatTail D M z) v)) =
              flatLayerSet D M j (flatTail D M z) v :=
            funext fun q ↦ Fin.append_right _ _ q
          have hhd2 : flatHead D (M + 1) (Fin.append (flatHead D (M + 1) z)
              (flatLayerSet D M i (flatTail D M z) u)) = flatHead D (M + 1) z :=
            flatHead_succ_append D M _ _
          have htl2 : flatTail D M (Fin.append (flatHead D (M + 1) z)
              (flatLayerSet D M i (flatTail D M z) u)) =
              flatLayerSet D M i (flatTail D M z) u :=
            funext fun q ↦ Fin.append_right _ _ q
          rw [hhd1, htl1, hhd2, htl2,
            flatLayerSet_comm_pasr D M i j hij (flatTail D M z) u v]

private lemma flatLayerProj_flatLayerSet_ne_pasr (D : ℕ → ℕ) :
    ∀ (M i j : ℕ), i ≠ j → ∀ (z : Fin (flatDim D M) → ℝ) (v : Fin (D j) → ℝ),
      flatLayerProj D M i (flatLayerSet D M j z v) = flatLayerProj D M i z
  | 0, i, j, hij, z, v => by
      by_cases hj : j = 0
      · subst hj; dsimp only [flatLayerProj]; rw [dite_neg_pasr hij, dite_neg_pasr hij]
      · rw [flatLayerSet_zero_neg_pasr D hj]
  | M + 1, i, j, hij, z, v => by
      by_cases hi : i = M + 1
      · have hj : j ≠ M + 1 := fun h ↦ hij (hi.trans h.symm)
        rw [flatLayerProj_succ_pos_pasr D M hi, flatLayerProj_succ_pos_pasr D M hi]
        erw [flatLayerSet_succ_neg_pasr D M hj]
        funext q; exact Fin.append_left _ _ _
      · rw [flatLayerProj_succ_neg_pasr D M hi, flatLayerProj_succ_neg_pasr D M hi]
        by_cases hj : j = M + 1
        · rw [flatLayerSet_succ_pos_pasr D M hj]
          have htl : flatTail D M (Fin.append
              (fun q ↦ v (Fin.cast (congrArg D hj.symm) q)) (flatTail D M z)) = flatTail D M z :=
            funext fun q ↦ Fin.append_right _ _ q
          rw [htl]
        · rw [flatLayerSet_succ_neg_pasr D M hj]
          have htl : flatTail D M (Fin.append (flatHead D (M + 1) z)
              (flatLayerSet D M j (flatTail D M z) v)) = flatLayerSet D M j (flatTail D M z) v :=
            funext fun q ↦ Fin.append_right _ _ q
          rw [htl, flatLayerProj_flatLayerSet_ne_pasr D M i j hij]

private lemma flatLayerProj_flatLayerSet_eq_pasr (D : ℕ → ℕ) :
    ∀ (M k : ℕ), k ≤ M → ∀ (z : Fin (flatDim D M) → ℝ) (v : Fin (D k) → ℝ),
      flatLayerProj D M k (flatLayerSet D M k z v) = v
  | 0, k, hk, z, v => by
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk; subst hk0
      rw [flatLayerProj_zero_pos_pasr D rfl, flatLayerSet_zero_pos_pasr D rfl]; rfl
  | M + 1, k, hk, z, v => by
      by_cases htop : k = M + 1
      · subst htop
        rw [flatLayerProj_succ_pos_pasr D M rfl, flatLayerSet_succ_pos_pasr D M rfl]
        funext q; rw [flatHead_succ_append]; rfl
      · rw [flatLayerProj_succ_neg_pasr D M htop, flatLayerSet_succ_neg_pasr D M htop]
        have htl : flatTail D M (Fin.append (flatHead D (M + 1) z)
            (flatLayerSet D M k (flatTail D M z) v)) = flatLayerSet D M k (flatTail D M z) v :=
          funext fun q ↦ Fin.append_right _ _ q
        rw [htl]
        exact flatLayerProj_flatLayerSet_eq_pasr D M k (by omega) _ v

private lemma eq_of_forall_flatLayerProj_eq_pasr (D : ℕ → ℕ) :
    ∀ (M : ℕ) {z₁ z₂ : Fin (flatDim D M) → ℝ},
      (∀ k ≤ M, flatLayerProj D M k z₁ = flatLayerProj D M k z₂) → z₁ = z₂
  | 0, z₁, z₂, h => by
      have h0 := h 0 le_rfl
      rw [flatLayerProj_zero_pos_pasr D rfl, flatLayerProj_zero_pos_pasr D rfl] at h0
      exact h0
  | M + 1, z₁, z₂, h => by
      rw [← flatHead_tail_append_pasr D M z₁, ← flatHead_tail_append_pasr D M z₂]
      congr 1
      · have htop := h (M + 1) le_rfl
        rw [flatLayerProj_succ_pos_pasr D M rfl, flatLayerProj_succ_pos_pasr D M rfl] at htop
        exact htop
      · refine eq_of_forall_flatLayerProj_eq_pasr D M fun k hk ↦ ?_
        have hne : k ≠ M + 1 := by omega
        have hk1 := h k (by omega)
        rwa [flatLayerProj_succ_neg_pasr D M hne, flatLayerProj_succ_neg_pasr D M hne] at hk1

private def layerPrefixVec_pasr (D : ℕ → ℕ) (M : ℕ)
    (z z' : Fin (flatDim D M) → ℝ) : ℕ → Fin (flatDim D M) → ℝ
  | 0 => z
  | n + 1 => flatLayerSet D M n (layerPrefixVec_pasr D M z z' n) (flatLayerProj D M n z')

private lemma layerPrefixVec_proj_pasr (D : ℕ → ℕ) (M : ℕ)
    (z z' : Fin (flatDim D M) → ℝ) :
    ∀ (n k : ℕ), k ≤ M →
      flatLayerProj D M k (layerPrefixVec_pasr D M z z' n) =
        if k < n then flatLayerProj D M k z' else flatLayerProj D M k z
  | 0, k, _ => by simp [layerPrefixVec_pasr]
  | n + 1, k, hk => by
      dsimp only [layerPrefixVec_pasr]
      by_cases hkn : k = n
      · subst hkn
        rw [flatLayerProj_flatLayerSet_eq_pasr D M k hk, ite_pos_pasr (Nat.lt_succ_self k)]
      · rw [flatLayerProj_flatLayerSet_ne_pasr D M k n hkn,
          layerPrefixVec_proj_pasr D M z z' n k hk]
        by_cases hlt : k < n
        · rw [ite_pos_pasr hlt, ite_pos_pasr (Nat.lt_succ_of_lt hlt)]
        · have hnot1 : ¬ k < n + 1 := by omega
          rw [ite_neg_pasr hlt, ite_neg_pasr hnot1]

private lemma layerPrefixVec_top_pasr (D : ℕ → ℕ) (M : ℕ)
    (z z' : Fin (flatDim D M) → ℝ) :
    layerPrefixVec_pasr D M z z' (M + 1) = z' := by
  refine eq_of_forall_flatLayerProj_eq_pasr D M fun k hk ↦ ?_
  rw [layerPrefixVec_proj_pasr D M z z' (M + 1) k hk, ite_pos_pasr (Nat.lt_succ_of_le hk)]

private lemma continuous_flatLayerSet_pasr (D : ℕ → ℕ) :
    ∀ (M k : ℕ) (z : Fin (flatDim D M) → ℝ),
      Continuous fun v : Fin (D k) → ℝ ↦ flatLayerSet D M k z v
  | 0, k, z => by
      by_cases hk0 : k = 0
      · simp_rw [flatLayerSet_zero_pos_pasr D hk0]
        exact continuous_pi fun i ↦ continuous_apply (Fin.cast (congrArg D hk0.symm) i)
      · simp_rw [flatLayerSet_zero_neg_pasr D hk0]; exact continuous_const
  | M + 1, k, z => by
      by_cases htop : k = M + 1
      · simp_rw [flatLayerSet_succ_pos_pasr D M htop]
        exact continuous_finAppend_pasr
          (continuous_pi fun i ↦ continuous_apply (Fin.cast (congrArg D htop.symm) i))
          continuous_const
      · simp_rw [flatLayerSet_succ_neg_pasr D M htop]
        exact continuous_finAppend_pasr continuous_const
          (continuous_flatLayerSet_pasr D M k (flatTail D M z))

private lemma continuous_flatLayerSet_pair_pasr (D : ℕ → ℕ) :
    ∀ (M k : ℕ),
      Continuous fun p : (Fin (flatDim D M) → ℝ) × (Fin (D k) → ℝ) ↦
        flatLayerSet D M k p.1 p.2
  | 0, k => by
      by_cases hk0 : k = 0
      · simp_rw [flatLayerSet_zero_pos_pasr D hk0]
        exact continuous_pi fun i ↦
          (continuous_apply (Fin.cast (congrArg D hk0.symm) i)).comp continuous_snd
      · simp_rw [flatLayerSet_zero_neg_pasr D hk0]; exact continuous_fst
  | M + 1, k => by
      by_cases htop : k = M + 1
      · simp_rw [flatLayerSet_succ_pos_pasr D M htop]
        exact continuous_finAppend_pasr
          (continuous_pi fun i ↦
            (continuous_apply (Fin.cast (congrArg D htop.symm) i)).comp continuous_snd)
          (continuous_pi fun j : Fin (flatDim D M) ↦
            (continuous_apply (Fin.natAdd (D (M + 1)) j)).comp continuous_fst)
      · simp_rw [flatLayerSet_succ_neg_pasr D M htop]
        have htl_c : Continuous fun p : (Fin (flatDim D (M + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
            flatTail D M p.1 :=
          continuous_pi fun j : Fin (flatDim D M) ↦
            (continuous_apply (Fin.natAdd (D (M + 1)) j)).comp continuous_fst
        exact continuous_finAppend_pasr
          ((continuous_flatHead D (M + 1)).comp continuous_fst)
          ((continuous_flatLayerSet_pair_pasr D M k).comp (htl_c.prodMk continuous_snd))

private lemma sum_sq_flatLayerSet_sub_pasr (D : ℕ → ℕ) :
    ∀ (M k : ℕ), k ≤ M → ∀ (z : Fin (flatDim D M) → ℝ) (v v' : Fin (D k) → ℝ),
      (∑ idx : Fin (flatDim D M),
          (flatLayerSet D M k z v' idx - flatLayerSet D M k z v idx) ^ 2) =
        ∑ i : Fin (D k), (v' i - v i) ^ 2
  | 0, k, hk, _, v, v' => by
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk; subst hk0
      rw [flatLayerSet_zero_pos_pasr D rfl, flatLayerSet_zero_pos_pasr D rfl]; rfl
  | M + 1, k, hk, z, v, v' => by
      by_cases htop : k = M + 1
      · subst htop
        rw [flatLayerSet_succ_pos_pasr D M rfl, flatLayerSet_succ_pos_pasr D M rfl]
        change (∑ idx : Fin (D (M + 1) + flatDim D M), _) = _
        rw [Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right, sub_self, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero]
        rfl
      · rw [flatLayerSet_succ_neg_pasr D M htop, flatLayerSet_succ_neg_pasr D M htop]
        change (∑ idx : Fin (D (M + 1) + flatDim D M), _) = _
        rw [Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right, sub_self, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_add]
        exact sum_sq_flatLayerSet_sub_pasr D M k (by omega) (flatTail D M z) v v'

private lemma flatRangeSplit_proj_in_pasr (D : ℕ → ℕ) (m : ℕ) :
    ∀ (r : ℕ) (y_in : Fin (flatDim (fun q ↦ D (m + 1 + q)) r) → ℝ)
      (w_out : Fin (flatDim D m) → ℝ) (r' : ℕ), r' ≤ r →
      flatLayerProj D (m + 1 + r) (m + 1 + r')
        (fun ix ↦ Fin.append y_in w_out ((flatRangeSplitEquiv D m r).symm ix)) =
      flatLayerProj (fun q ↦ D (m + 1 + q)) r r' y_in
  | 0, y_in, w_out, r', hr' => by
      have hr0 : r' = 0 := Nat.eq_zero_of_le_zero hr'; subst hr0
      rw [flatLayerProj_zero_pos_pasr (fun q ↦ D (m + 1 + q)) rfl,
        flatLayerProj_succ_pos_pasr D m rfl]
      funext i
      dsimp only [flatHead, flatRangeSplitEquiv]
      have heq_d : D (m + 1 + 0) = flatDim (fun q ↦ D (m + 1 + q)) 0 := rfl
      change Fin.append y_in w_out (Fin.castAdd (flatDim D m) (Fin.cast heq_d i)) = _
      rw [Fin.append_left]
  | r + 1, y_in, w_out, r', hr' => by
      let z_top : Fin (flatDim D ((m + 1 + r) + 1)) → ℝ :=
        fun ix ↦ Fin.append y_in w_out ((flatRangeSplitEquiv D m (r + 1)).symm ix)
      change flatLayerProj D ((m + 1 + r) + 1) (m + 1 + r') z_top = _
      by_cases htop : r' = r + 1
      · subst htop
        change flatLayerProj D ((m + 1 + r) + 1) ((m + 1 + r) + 1) z_top = _
        rw [flatLayerProj_succ_pos_pasr (fun q ↦ D (m + 1 + q)) r rfl,
          flatLayerProj_succ_pos_pasr D (m + 1 + r) rfl]
        funext i
        have hD_eq : D (m + 1 + (r + 1)) = D (m + 1 + r + 1) := rfl
        have hlt : i.val < flatDim (fun q ↦ D (m + 1 + q)) (r + 1) := by
          have := i.isLt
          change i.val < D (m + 1 + (r + 1)) + flatDim (fun q ↦ D (m + 1 + q)) r
          omega
        let a : Fin (flatDim (fun q ↦ D (m + 1 + q)) (r + 1)) := ⟨i.val, hlt⟩
        have ha : (flatRangeSplitEquiv D m (r + 1)).symm
            (Fin.castAdd (flatDim D (m + 1 + r)) (Fin.cast (by omega) i)) =
            Fin.castAdd (flatDim D m) a := by
          ext; simp [flatRangeSplitEquiv, finCongr, a]; rfl
        dsimp only [flatHead, z_top]
        rw [ha, Fin.append_left]
        rfl
      · have hr_le : r' ≤ r := by omega
        have hne_top : m + 1 + r' ≠ (m + 1 + r) + 1 := by omega
        rw [flatLayerProj_succ_neg_pasr (fun q ↦ D (m + 1 + q)) r htop,
          flatLayerProj_succ_neg_pasr D (m + 1 + r) hne_top]
        have htl_eq : flatTail D (m + 1 + r) z_top =
            (fun ix ↦ Fin.append (flatTail (fun q ↦ D (m + 1 + q)) r y_in) w_out
              ((flatRangeSplitEquiv D m r).symm ix)) := by
          funext j
          have hD_eq : D (m + 1 + (r + 1)) = D (m + 1 + r + 1) := rfl
          by_cases hlt : j.val < flatDim (fun q ↦ D (m + 1 + q)) r
          · let a1 : Fin (flatDim (fun q ↦ D (m + 1 + q)) (r + 1)) :=
              ⟨D (m + 1 + (r + 1)) + j.val, by
                change _ < D (m + 1 + (r + 1)) + flatDim (fun q ↦ D (m + 1 + q)) r; omega⟩
            let a0 : Fin (flatDim (fun q ↦ D (m + 1 + q)) r) := ⟨j.val, hlt⟩
            have ha1 : (flatRangeSplitEquiv D m (r + 1)).symm
                (Fin.natAdd (D (m + 1 + r + 1)) j) = Fin.castAdd (flatDim D m) a1 := by
              ext; simp [flatRangeSplitEquiv, finCongr, a1]; rfl
            have ha0 : (flatRangeSplitEquiv D m r).symm j = Fin.castAdd (flatDim D m) a0 := by
              ext; simp [flatRangeSplitEquiv, finCongr, a0]
            dsimp only [flatTail, z_top]
            rw [ha1, ha0, Fin.append_left, Fin.append_left]; rfl
          · let b0 : Fin (flatDim D m) := ⟨j.val - flatDim (fun q ↦ D (m + 1 + q)) r, by
              have hj := j.isLt
              have hsp := flatDim_range_split_eq_pasr D m r; omega⟩
            have hb1 : (flatRangeSplitEquiv D m (r + 1)).symm
                (Fin.natAdd (D (m + 1 + r + 1)) j) =
                Fin.natAdd (flatDim (fun q ↦ D (m + 1 + q)) (r + 1)) b0 := by
              ext
              simp only [Nat.add_eq, Fin.val_natAdd]
              change D (m + 1 + r + 1) + j.val =
                (D (m + 1 + (r + 1)) + flatDim (fun q ↦ D (m + 1 + q)) r) +
                  (j.val - flatDim (fun q ↦ D (m + 1 + q)) r)
              omega
            have hb2 : (flatRangeSplitEquiv D m r).symm j =
                Fin.natAdd (flatDim (fun q ↦ D (m + 1 + q)) r) b0 := by
              ext; simp [flatRangeSplitEquiv, finCongr, b0]; omega
            dsimp only [flatTail, z_top]
            rw [hb1, hb2, Fin.append_right, Fin.append_right]
        rw [htl_eq]
        exact flatRangeSplit_proj_in_pasr D m r _ w_out r' hr_le

private lemma expLayerCross_cast_pasr {D : ℕ → ℕ} {a b ℓ₀ γ : ℝ} {M₁ M₂ : ℕ}
    (hM : M₁ = M₂) {W : (Fin (flatDim D M₂) → ℝ) → ℝ}
    (hX : ExpLayerCrossLipOn D a b ℓ₀ γ M₂ W) :
    ExpLayerCrossLipOn D a b ℓ₀ γ M₁
      (fun u ↦ W (fun idx ↦ u (Fin.cast (congrArg (flatDim D) hM.symm) idx))) := by
  subst hM; exact hX

private def coalFiveWindowDim (D_f : ℕ → ℕ) (J I M_f : ℕ) : ℕ → ℕ
  | 0 => flatDim D_f (2 * J + 4)
  | p + 1 =>
      if p < 2 * I - (2 * J + 5) then D_f (2 * J + 5 + p)
      else flatDim (fun q ↦ D_f (2 * I + q)) (M_f - 2 * I)

private lemma flatDim_coalFiveWindowDim_mid (D_f : ℕ → ℕ) (J I M_f : ℕ) :
    ∀ n : ℕ, n ≤ 2 * I - (2 * J + 5) →
      flatDim (coalFiveWindowDim D_f J I M_f) n = flatDim D_f (2 * J + 4 + n)
  | 0, _ => rfl
  | n + 1, hn => by
      have hlt : n < 2 * I - (2 * J + 5) := by omega
      change coalFiveWindowDim D_f J I M_f (n + 1) +
        flatDim (coalFiveWindowDim D_f J I M_f) n = flatDim D_f (2 * J + 4 + (n + 1))
      dsimp only [coalFiveWindowDim]
      rw [ite_pos_pasr hlt, flatDim_coalFiveWindowDim_mid D_f J I M_f n (by omega)]
      have hadd : 2 * J + 4 + (n + 1) = (2 * J + 4 + n) + 1 := by omega
      have h2 : 2 * J + 5 + n = (2 * J + 4 + n) + 1 := by omega
      rw [hadd, h2]; rfl

private lemma flatDim_coalFiveWindowDim_top (D_f : ℕ → ℕ) {J I M_f : ℕ}
    (hsep : 2 * J + 4 < 2 * I) (hIM : 2 * I ≤ M_f) :
    flatDim (coalFiveWindowDim D_f J I M_f) ((2 * I - (2 * J + 5)) + 1) = flatDim D_f M_f := by
  let K_mid := 2 * I - (2 * J + 5)
  change coalFiveWindowDim D_f J I M_f (K_mid + 1) +
    flatDim (coalFiveWindowDim D_f J I M_f) K_mid = flatDim D_f M_f
  dsimp only [coalFiveWindowDim]
  rw [ite_neg_pasr (lt_irrefl K_mid),
    flatDim_coalFiveWindowDim_mid D_f J I M_f K_mid le_rfl]
  have hm_eq : 2 * J + 4 + K_mid = 2 * I - 1 := by dsimp only [K_mid]; omega
  rw [hm_eq]
  have h1 := flatDim_range_split_eq_pasr D_f (2 * I - 1) (M_f - 2 * I)
  have hfn : (fun q ↦ D_f (2 * I - 1 + 1 + q)) = (fun q ↦ D_f (2 * I + q)) := by
    funext q; congr 1; omega
  have htop : 2 * I - 1 + 1 + (M_f - 2 * I) = M_f := by omega
  rw [hfn, htop] at h1
  exact h1

private lemma flatLayerProj_eq_of_slice_eq_pasr (D_s : ℕ → ℕ) :
    ∀ (N k : ℕ), k ≤ N →
      ∀ (a₁ a₂ : Fin (flatDim D_s N) → ℝ),
        (∀ idx : Fin (flatDim D_s N),
          flatDim D_s N - flatDim D_s k ≤ idx.val →
          idx.val < flatDim D_s N - flatDim D_s k + D_s k →
          a₁ idx = a₂ idx) →
        flatLayerProj D_s N k a₁ = flatLayerProj D_s N k a₂
  | 0, k, hk, a₁, a₂, hval => by
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk; subst hk0
      rw [flatLayerProj_zero_pos_pasr D_s rfl, flatLayerProj_zero_pos_pasr D_s rfl]
      funext i; exact hval i (by simp) (by simp [flatDim])
  | N' + 1, k, hk, a₁, a₂, hval => by
      by_cases htop : k = N' + 1
      · subst htop
        rw [flatLayerProj_succ_pos_pasr D_s N' rfl, flatLayerProj_succ_pos_pasr D_s N' rfl]
        funext i
        exact hval (Fin.castAdd (flatDim D_s N') i) (by simp) (by simp [flatDim])
      · rw [flatLayerProj_succ_neg_pasr D_s N' htop,
          flatLayerProj_succ_neg_pasr D_s N' htop]
        have hk_le : k ≤ N' := by omega
        have hfk : flatDim D_s k ≤ flatDim D_s N' := flatDim_mono_pasr D_s hk_le
        refine flatLayerProj_eq_of_slice_eq_pasr D_s N' k hk_le
          (flatTail D_s N' a₁) (flatTail D_s N' a₂) fun idx hlo hhi ↦ ?_
        exact hval (Fin.natAdd (D_s (N' + 1)) idx)
          (by simp [flatDim]; omega) (by simp [flatDim]; omega)

private lemma flatLayerSet_val_off_pasr (D_s : ℕ → ℕ) :
    ∀ (N k : ℕ), k ≤ N →
      ∀ (z₀ : Fin (flatDim D_s N) → ℝ) (v₀ : Fin (D_s k) → ℝ)
        (idx : Fin (flatDim D_s N)),
        (idx.val < flatDim D_s N - flatDim D_s k ∨
          flatDim D_s N - flatDim D_s k + D_s k ≤ idx.val) →
        flatLayerSet D_s N k z₀ v₀ idx = z₀ idx
  | 0, k, hk, _, _, idx, h_off => by
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk; subst hk0
      have := idx.isLt; simp [flatDim] at h_off this; omega
  | N' + 1, k, hk, z₀, v₀, idx, h_off => by
      by_cases htop : k = N' + 1
      · subst htop
        rw [flatLayerSet_succ_pos_pasr D_s N' rfl]
        induction idx using Fin.addCases with
        | left a => have := a.isLt; simp [flatDim] at h_off; omega
        | right _ => rw [Fin.append_right]; rfl
      · rw [flatLayerSet_succ_neg_pasr D_s N' htop]
        have hk_le : k ≤ N' := by omega
        have hfk : flatDim D_s k ≤ flatDim D_s N' := flatDim_mono_pasr D_s hk_le
        induction idx using Fin.addCases with
        | left _ => rw [Fin.append_left]; rfl
        | right b =>
            rw [Fin.append_right]
            exact flatLayerSet_val_off_pasr D_s N' k hk_le (flatTail D_s N' z₀) v₀ b
              (by simp [flatDim] at h_off; omega)

private lemma coalFiveWindow_set_and_cross_pasr
    {D_f : ℕ → ℕ} {a_f b_f ℓ_f γ_f : ℝ}
    (hℓ_f : 0 ≤ ℓ_f) (hγ0 : 0 ≤ γ_f) (hγ1 : γ_f < 1)
    {J I M_f : ℕ} (hsep : 2 * J + 4 < 2 * I) (h2I_le : 2 * I ≤ M_f) :
    let K_mid := 2 * I - (2 * J + 5)
    let M_coal := K_mid + 1
    let D_coal := coalFiveWindowDim D_f J I M_f
    let e_coal : Fin (flatDim D_coal M_coal) ≃ Fin (flatDim D_f M_f) :=
      finCongr (flatDim_coalFiveWindowDim_top D_f hsep h2I_le)
    let lo_f : ℕ → ℕ := fun p ↦ if p = 0 then 0 else 2 * J + 4 + p
    let hi_f : ℕ → ℕ := fun p ↦ if p < M_coal then 2 * J + 4 + p else M_f
    (∀ (p : ℕ), p ≤ M_coal →
      ∀ (z : Fin (flatDim D_coal M_coal) → ℝ) (w₁ w₂ : Fin (D_coal p) → ℝ),
        let u_1 : Fin (flatDim D_f M_f) → ℝ :=
          fun idx ↦ flatLayerSet D_coal M_coal p z w₁ (e_coal.symm idx)
        let u_2 : Fin (flatDim D_f M_f) → ℝ :=
          fun idx ↦ flatLayerSet D_coal M_coal p z w₂ (e_coal.symm idx)
        (∑ idx : Fin (flatDim D_f M_f), (u_2 idx - u_1 idx) ^ 2 =
          ∑ q : Fin (D_coal p), (w₂ q - w₁ q) ^ 2) ∧
        (∀ f ≤ M_f, (f < lo_f p ∨ hi_f p < f) →
          flatLayerProj D_f M_f f u_1 = flatLayerProj D_f M_f f u_2)) ∧
    (∀ {W₀ : (Fin (flatDim D_f M_f) → ℝ) → ℝ},
      ExpLayerCrossLipOn D_f a_f b_f ℓ_f γ_f M_f W₀ →
      ExpLayerCrossLipOn D_coal a_f b_f (ℓ_f / (1 - γ_f ^ 2)) γ_f M_coal
        (fun z ↦ W₀ (fun idx ↦ z (e_coal.symm idx)))) := by
  intro K_mid M_coal D_coal e_coal lo_f hi_f
  have hset_coal_props : ∀ (p : ℕ), p ≤ M_coal →
      ∀ (z : Fin (flatDim D_coal M_coal) → ℝ) (w₁ w₂ : Fin (D_coal p) → ℝ),
        let u_1 : Fin (flatDim D_f M_f) → ℝ :=
          fun idx ↦ flatLayerSet D_coal M_coal p z w₁ (e_coal.symm idx)
        let u_2 : Fin (flatDim D_f M_f) → ℝ :=
          fun idx ↦ flatLayerSet D_coal M_coal p z w₂ (e_coal.symm idx)
        (∑ idx : Fin (flatDim D_f M_f), (u_2 idx - u_1 idx) ^ 2 =
          ∑ q : Fin (D_coal p), (w₂ q - w₁ q) ^ 2) ∧
        (∀ f ≤ M_f, (f < lo_f p ∨ hi_f p < f) →
          flatLayerProj D_f M_f f u_1 = flatLayerProj D_f M_f f u_2) := by
    intro p hp z w₁ w₂
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [e_coal.symm.sum_comp (fun k ↦ (flatLayerSet D_coal M_coal p z w₂ k -
        flatLayerSet D_coal M_coal p z w₁ k) ^ 2)]
      exact sum_sq_flatLayerSet_sub_pasr D_coal M_coal p hp z w₁ w₂
    · intro f hf h_out
      have htop_dim := flatDim_coalFiveWindowDim_top D_f hsep h2I_le
      refine flatLayerProj_eq_of_slice_eq_pasr D_f M_f f hf _ _ fun idx _ _ ↦ ?_
      have hoff_p : (e_coal.symm idx).val < flatDim D_coal M_coal - flatDim D_coal p ∨
          flatDim D_coal M_coal - flatDim D_coal p + D_coal p ≤ (e_coal.symm idx).val := by
        have hval_eq : (e_coal.symm idx).val = idx.val := rfl
        rw [hval_eq, htop_dim]
        by_cases hp0 : p = 0
        · subst hp0
          dsimp only [lo_f, hi_f] at h_out
          have hM_pos : 0 < M_coal := Nat.succ_pos _
          simp only [↓reduceIte, hM_pos, Nat.add_zero] at h_out
          rcases h_out with hlt0 | hgt
          · omega
          · left
            have hfd0 : flatDim D_coal 0 = flatDim D_f (2 * J + 4) := rfl
            have hstep_f : D_f f + flatDim D_f (2 * J + 4) ≤ flatDim D_f f :=
              flatDim_add_le_of_lt_pasr D_f hgt
            have hle_Mf := flatDim_mono_pasr D_f hf
            rw [hfd0]; omega
        · by_cases hp_top : p = M_coal
          · subst hp_top
            dsimp only [lo_f, hi_f, M_coal, K_mid] at h_out
            have hne0 : (2 * I - (2 * J + 5)) + 1 ≠ 0 := Nat.succ_ne_zero _
            simp only [hne0, ↓reduceIte, lt_irrefl] at h_out
            rcases h_out with hlt_top | hgt_Mf
            · right
              have hDc_top : D_coal M_coal =
                  flatDim (fun q ↦ D_f (2 * I + q)) (M_f - 2 * I) := by
                dsimp only [D_coal, M_coal, coalFiveWindowDim]
                rw [ite_neg_pasr (lt_irrefl K_mid)]
              have hr_sp := flatDim_range_split_eq_pasr D_f (2 * I - 1) (M_f - 2 * I)
              have hfn : (fun q ↦ D_f (2 * I - 1 + 1 + q)) = (fun q ↦ D_f (2 * I + q)) := by
                funext q; congr 1; omega
              have htop_i : 2 * I - 1 + 1 + (M_f - 2 * I) = M_f := by omega
              rw [hfn, htop_i] at hr_sp
              have hle_f := flatDim_mono_pasr D_f (by omega : f ≤ 2 * I - 1)
              rw [htop_dim, hDc_top]; omega
            · omega
          · have hp_lt : p < M_coal := by omega
            have hp_le_K : p ≤ K_mid := by dsimp only [M_coal] at hp_lt; omega
            have hfd_p : flatDim D_coal p = flatDim D_f (2 * J + 4 + p) :=
              flatDim_coalFiveWindowDim_mid D_f J I M_f p hp_le_K
            have hDc_p : D_coal p = D_f (2 * J + 4 + p) := by
              obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp0
              dsimp only [D_coal, coalFiveWindowDim]
              rw [ite_pos_pasr (by omega : p' < K_mid)]
              congr 1; omega
            dsimp only [lo_f, hi_f] at h_out
            simp only [hp0, hp_lt, ↓reduceIte] at h_out
            rw [hfd_p, hDc_p]
            rcases h_out with hlt_p | hgt_p
            · right
              have hle1 := flatDim_mono_pasr D_f (by omega : f ≤ 2 * J + 3 + p)
              have hle_Mf := flatDim_mono_pasr D_f
                (by dsimp only [M_coal, K_mid] at hp_lt; omega : 2 * J + 4 + p ≤ M_f)
              have hsucc : flatDim D_f (2 * J + 4 + p) =
                  D_f (2 * J + 4 + p) + flatDim D_f (2 * J + 3 + p) := by
                have ha : 2 * J + 4 + p = (2 * J + 3 + p) + 1 := by omega
                rw [ha]; rfl
              rw [hsucc] at hle_Mf ⊢; omega
            · left
              have hstep_f := flatDim_add_le_of_lt_pasr D_f hgt_p
              have hle_Mf := flatDim_mono_pasr D_f hf
              omega
      rw [flatLayerSet_val_off_pasr D_coal M_coal p hp z w₁ (e_coal.symm idx) hoff_p,
        flatLayerSet_val_off_pasr D_coal M_coal p hp z w₂ (e_coal.symm idx) hoff_p]
  refine ⟨hset_coal_props, ?_⟩
  intro W₀ hX_y p q hqp hpM z hz w₁ w₂ hw₁ hw₂ s₁ s₂ hs₁ hs₂
  have hq_lt_M : q < M_coal := lt_of_lt_of_le hqp hpM
  have hlo_p : lo_f p = 2 * J + 4 + p := by
    dsimp only [lo_f]; rw [ite_neg_pasr (by omega : p ≠ 0)]
  let m_cut := 2 * J + 4 + q
  let r_cut := M_f - (m_cut + 1)
  have hm_cut_eq : m_cut + 1 + r_cut = M_f := by
    dsimp only [m_cut, r_cut, M_coal, K_mid] at *; omega
  have hm_cut_dim : flatDim D_f (m_cut + 1 + r_cut) = flatDim D_f M_f :=
    congrArg (flatDim D_f) hm_cut_eq
  let W_c : (Fin (flatDim D_f (m_cut + 1 + r_cut)) → ℝ) → ℝ :=
    fun u ↦ W₀ (fun idx ↦ u (Fin.cast hm_cut_dim.symm idx))
  have hWc_X : ExpLayerCrossLipOn D_f a_f b_f ℓ_f γ_f (m_cut + 1 + r_cut) W_c :=
    expLayerCross_cast_pasr hm_cut_eq hX_y
  obtain ⟨_, hblk_c⟩ := expLayerCross_block_mixed_le hℓ_f hγ0 hγ1 hWc_X
  let e_cut := flatRangeSplitEquiv D_f m_cut r_cut
  let D_in_cut := fun k ↦ D_f (m_cut + 1 + k)
  let y_in1 : Fin (flatDim D_in_cut r_cut) → ℝ := fun k ↦
    flatLayerSet D_coal M_coal p z w₁
      (e_coal.symm (Fin.cast hm_cut_dim (e_cut (Fin.castAdd (flatDim D_f m_cut) k))))
  let y_in2 : Fin (flatDim D_in_cut r_cut) → ℝ := fun k ↦
    flatLayerSet D_coal M_coal p z w₂
      (e_coal.symm (Fin.cast hm_cut_dim (e_cut (Fin.castAdd (flatDim D_f m_cut) k))))
  let w_out1 : Fin (flatDim D_f m_cut) → ℝ := fun k ↦
    flatLayerSet D_coal M_coal q z s₁
      (e_coal.symm (Fin.cast hm_cut_dim (e_cut (Fin.natAdd (flatDim D_in_cut r_cut) k))))
  let w_out2 : Fin (flatDim D_f m_cut) → ℝ := fun k ↦
    flatLayerSet D_coal M_coal q z s₂
      (e_coal.symm (Fin.cast hm_cut_dim (e_cut (Fin.natAdd (flatDim D_in_cut r_cut) k))))
  have hcorner : ∀ (wa : Fin (D_coal p) → ℝ) (sb : Fin (D_coal q) → ℝ),
      let y_a : Fin (flatDim D_in_cut r_cut) → ℝ := fun k ↦
        flatLayerSet D_coal M_coal p z wa
          (e_coal.symm (Fin.cast hm_cut_dim (e_cut (Fin.castAdd (flatDim D_f m_cut) k))))
      let w_b : Fin (flatDim D_f m_cut) → ℝ := fun k ↦
        flatLayerSet D_coal M_coal q z sb
          (e_coal.symm (Fin.cast hm_cut_dim (e_cut (Fin.natAdd (flatDim D_in_cut r_cut) k))))
      (fun idx : Fin (flatDim D_f M_f) ↦
        flatLayerSet D_coal M_coal p (flatLayerSet D_coal M_coal q z sb) wa (e_coal.symm idx)) =
      (fun idx ↦ Fin.append y_a w_b (e_cut.symm (Fin.cast hm_cut_dim.symm idx))) := by
    intro wa sb y_a w_b
    funext idx
    generalize hj_def : e_cut.symm (Fin.cast hm_cut_dim.symm idx) = j
    have hidx_eq : Fin.cast hm_cut_dim (e_cut j) = idx := by
      rw [← hj_def, e_cut.apply_symm_apply]; ext; rfl
    have hDin_val : flatDim D_in_cut r_cut = flatDim D_f M_f - flatDim D_f m_cut := by
      have hr := flatDim_range_split_eq_pasr D_f m_cut r_cut
      rw [hm_cut_eq] at hr; dsimp only [D_in_cut]; omega
    have htop_dim := flatDim_coalFiveWindowDim_top D_f hsep h2I_le
    have hfd_q : flatDim D_coal q = flatDim D_f m_cut := by
      by_cases hq0 : q = 0
      · subst hq0; rfl
      · exact flatDim_coalFiveWindowDim_mid D_f J I M_f q
          (by dsimp only [M_coal] at hq_lt_M; omega)
    induction j using Fin.addCases with
    | left a =>
        rw [Fin.append_left]; dsimp only [y_a]; rw [hidx_eq]
        rw [flatLayerSet_comm_pasr D_coal M_coal p q (ne_of_gt hqp)]
        have ha_lt : (e_coal.symm idx).val < flatDim D_coal M_coal - flatDim D_coal q := by
          have hv : (e_coal.symm idx).val = a.val := by
            rw [← hidx_eq]
            simp [e_coal, e_cut, flatRangeSplitEquiv, finCongr_symm, finCongr_apply]
          rw [hv, htop_dim, hfd_q]; linarith [a.isLt]
        exact flatLayerSet_val_off_pasr D_coal M_coal q hq_lt_M.le _ sb (e_coal.symm idx)
          (Or.inl ha_lt)
    | right b =>
        rw [Fin.append_right]; dsimp only [w_b]; rw [hidx_eq]
        have hb_ge : flatDim D_coal M_coal - flatDim D_coal p + D_coal p ≤
            (e_coal.symm idx).val := by
          have hv : (e_coal.symm idx).val = flatDim D_in_cut r_cut + b.val := by
            rw [← hidx_eq]
            simp [e_coal, e_cut, flatRangeSplitEquiv, finCongr_symm, finCongr_apply]
            rfl
          rw [hv, htop_dim, hDin_val]
          have hqp_dim : flatDim D_f m_cut + D_coal p ≤ flatDim D_coal p := by
            obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
            have hle_qp' : flatDim D_f m_cut ≤ flatDim D_coal p' := by
              have hp'_le : p' ≤ K_mid := by dsimp only [M_coal] at hpM; omega
              rw [flatDim_coalFiveWindowDim_mid D_f J I M_f p' hp'_le]
              exact flatDim_mono_pasr D_f (by dsimp only [m_cut]; omega)
            change flatDim D_f m_cut + D_coal (p' + 1) ≤ D_coal (p' + 1) + flatDim D_coal p'
            omega
          have hle_M : flatDim D_coal p ≤ flatDim D_f M_f := by
            rw [← htop_dim]; exact flatDim_mono_pasr D_coal hpM
          omega
        exact flatLayerSet_val_off_pasr D_coal M_coal p hpM _ wa (e_coal.symm idx)
          (Or.inr hb_ge)
  have hm₁_le : p - q - 1 ≤ r_cut := by
    dsimp only [r_cut, m_cut, M_coal, K_mid] at *; omega
  let w_z0 : Fin (flatDim D_f m_cut) → ℝ := fun k ↦
    z (e_coal.symm (Fin.cast hm_cut_dim (e_cut (Fin.natAdd (flatDim D_in_cut r_cut) k))))
  let y_z0 : Fin (flatDim D_in_cut r_cut) → ℝ := fun k ↦
    z (e_coal.symm (Fin.cast hm_cut_dim (e_cut (Fin.castAdd (flatDim D_f m_cut) k))))
  have hz_in_eq : ∀ (wa : Fin (D_coal p) → ℝ),
      let y_a : Fin (flatDim D_in_cut r_cut) → ℝ := fun k ↦
        flatLayerSet D_coal M_coal p z wa
          (e_coal.symm (Fin.cast hm_cut_dim (e_cut (Fin.castAdd (flatDim D_f m_cut) k))))
      (fun idx : Fin (flatDim D_f M_f) ↦
        flatLayerSet D_coal M_coal p z wa (e_coal.symm idx)) =
      (fun idx ↦ Fin.append y_a w_z0 (e_cut.symm (Fin.cast hm_cut_dim.symm idx))) := by
    intro wa y_a
    have hc0 := hcorner wa (flatLayerProj D_coal M_coal q z)
    simpa only [flatLayerSet_self_pasr D_coal M_coal q z] using hc0
  have hz_out_eq : ∀ (sb : Fin (D_coal q) → ℝ),
      let w_b : Fin (flatDim D_f m_cut) → ℝ := fun k ↦
        flatLayerSet D_coal M_coal q z sb
          (e_coal.symm (Fin.cast hm_cut_dim (e_cut (Fin.natAdd (flatDim D_in_cut r_cut) k))))
      (fun idx : Fin (flatDim D_f M_f) ↦
        flatLayerSet D_coal M_coal q z sb (e_coal.symm idx)) =
      (fun idx ↦ Fin.append y_z0 w_b (e_cut.symm (Fin.cast hm_cut_dim.symm idx))) := by
    intro sb w_b
    have hc0 := hcorner (flatLayerProj D_coal M_coal p z) sb
    have hpr_ne := flatLayerProj_flatLayerSet_ne_pasr D_coal M_coal p q (ne_of_gt hqp) z sb
    have hlhs : flatLayerSet D_coal M_coal p (flatLayerSet D_coal M_coal q z sb)
        (flatLayerProj D_coal M_coal p z) = flatLayerSet D_coal M_coal q z sb := by
      rw [← hpr_ne, flatLayerSet_self_pasr]
    simpa only [hlhs, flatLayerSet_self_pasr D_coal M_coal p z] using hc0
  have hbd := hblk_c (p - q - 1) m_cut le_rfl hm₁_le
    y_in1 y_in2
    (fun k ↦ flatLayerSet_mem_box_pasr M_coal p hz hw₁ _)
    (fun k ↦ flatLayerSet_mem_box_pasr M_coal p hz hw₂ _)
    (fun r' hr' ↦ by
      have h1 := flatRangeSplit_proj_in_pasr D_f m_cut r_cut y_in1 w_z0 r'
        (hr'.le.trans hm₁_le)
      have h2 := flatRangeSplit_proj_in_pasr D_f m_cut r_cut y_in2 w_z0 r'
        (hr'.le.trans hm₁_le)
      rw [← h1, ← h2]
      have hp_prop := (hset_coal_props p hpM z w₁ w₂).2 (m_cut + 1 + r') (by omega)
        (Or.inl (by rw [hlo_p]; dsimp only [m_cut]; omega))
      have htr : ∀ (N' : ℕ) (hN' : m_cut + 1 + r_cut = N')
          (a₁ a₂ : Fin (flatDim D_f N') → ℝ),
          flatLayerProj D_f N' (m_cut + 1 + r') a₁ =
            flatLayerProj D_f N' (m_cut + 1 + r') a₂ →
          flatLayerProj D_f (m_cut + 1 + r_cut) (m_cut + 1 + r')
            (fun ix ↦ a₁ (Fin.cast (congrArg (flatDim D_f) hN') ix)) =
          flatLayerProj D_f (m_cut + 1 + r_cut) (m_cut + 1 + r')
            (fun ix ↦ a₂ (Fin.cast (congrArg (flatDim D_f) hN') ix)) := by
        intro N' hN' a₁ a₂ heq; subst hN'; exact heq
      have hp_tr := htr M_f hm_cut_eq _ _ hp_prop
      have hc1 : (fun ix : Fin (flatDim D_f (m_cut + 1 + r_cut)) ↦
          flatLayerSet D_coal M_coal p z w₁ (e_coal.symm (Fin.cast hm_cut_dim ix))) =
          (fun ix ↦ Fin.append y_in1 w_z0 (e_cut.symm ix)) := by
        funext ix
        have h := congrFun (hz_in_eq w₁) (Fin.cast hm_cut_dim ix)
        simpa using h
      have hc2 : (fun ix : Fin (flatDim D_f (m_cut + 1 + r_cut)) ↦
          flatLayerSet D_coal M_coal p z w₂ (e_coal.symm (Fin.cast hm_cut_dim ix))) =
          (fun ix ↦ Fin.append y_in2 w_z0 (e_cut.symm ix)) := by
        funext ix
        have h := congrFun (hz_in_eq w₂) (Fin.cast hm_cut_dim ix)
        simpa using h
      rwa [hc1, hc2] at hp_tr)
    w_out1 w_out2
    (fun k ↦ flatLayerSet_mem_box_pasr M_coal q hz hs₁ _)
    (fun k ↦ flatLayerSet_mem_box_pasr M_coal q hz hs₂ _)
    (fun j hgt hle ↦ absurd (lt_of_lt_of_le hgt hle) (lt_irrefl m_cut))
  have hWc_eval : ∀ (wa : Fin (D_coal p) → ℝ) (sb : Fin (D_coal q) → ℝ),
      let y_a : Fin (flatDim D_in_cut r_cut) → ℝ := fun k ↦
        flatLayerSet D_coal M_coal p z wa
          (e_coal.symm (Fin.cast hm_cut_dim (e_cut (Fin.castAdd (flatDim D_f m_cut) k))))
      let w_b : Fin (flatDim D_f m_cut) → ℝ := fun k ↦
        flatLayerSet D_coal M_coal q z sb
          (e_coal.symm (Fin.cast hm_cut_dim (e_cut (Fin.natAdd (flatDim D_in_cut r_cut) k))))
      W_c (fun ix ↦ Fin.append y_a w_b (e_cut.symm ix)) =
        W₀ (fun idx ↦ flatLayerSet D_coal M_coal p
          (flatLayerSet D_coal M_coal q z sb) wa (e_coal.symm idx)) := by
    intro wa sb y_a w_b; dsimp only [W_c]; rw [← hcorner wa sb]
  rw [hWc_eval w₂ s₂, hWc_eval w₁ s₂, hWc_eval w₂ s₁, hWc_eval w₁ s₁] at hbd
  have hnorm_in : (∑ idx : Fin (flatDim D_in_cut r_cut), (y_in2 idx - y_in1 idx) ^ 2) =
      ∑ k : Fin (D_coal p), (w₂ k - w₁ k) ^ 2 := by
    have h1 := (hset_coal_props p hpM z w₁ w₂).1
    rw [← h1, hz_in_eq w₁, hz_in_eq w₂]
    let e_tot : Fin (flatDim D_in_cut r_cut + flatDim D_f m_cut) ≃ Fin (flatDim D_f M_f) :=
      e_cut.trans (finCongr hm_cut_dim)
    have harg : ∀ idx : Fin (flatDim D_f M_f),
        e_cut.symm (Fin.cast hm_cut_dim.symm idx) = e_tot.symm idx := fun _ ↦ rfl
    simp_rw [harg]
    rw [e_tot.symm.sum_comp (fun j ↦
      (Fin.append y_in2 w_z0 j - Fin.append y_in1 w_z0 j) ^ 2), sum_sq_append]
    have h0 : ∑ j : Fin (flatDim D_f m_cut), (w_z0 j - w_z0 j) ^ 2 = 0 := by simp
    linarith
  have hnorm_out : (∑ idx : Fin (flatDim D_f m_cut), (w_out2 idx - w_out1 idx) ^ 2) =
      ∑ k : Fin (D_coal q), (s₂ k - s₁ k) ^ 2 := by
    have h1 := (hset_coal_props q hq_lt_M.le z s₁ s₂).1
    rw [← h1, hz_out_eq s₁, hz_out_eq s₂]
    let e_tot : Fin (flatDim D_in_cut r_cut + flatDim D_f m_cut) ≃ Fin (flatDim D_f M_f) :=
      e_cut.trans (finCongr hm_cut_dim)
    have harg : ∀ idx : Fin (flatDim D_f M_f),
        e_cut.symm (Fin.cast hm_cut_dim.symm idx) = e_tot.symm idx := fun _ ↦ rfl
    simp_rw [harg]
    rw [e_tot.symm.sum_comp (fun j ↦
      (Fin.append y_z0 w_out2 j - Fin.append y_z0 w_out1 j) ^ 2), sum_sq_append]
    have h0 : ∑ j : Fin (flatDim D_in_cut r_cut), (y_z0 j - y_z0 j) ^ 2 = 0 := by simp
    linarith
  have hexp_eq : p - q - 1 + (m_cut - m_cut) = p - q - 1 := by omega
  rw [hnorm_in, hnorm_out, hexp_eq] at hbd
  exact hbd

/-- **`PASR3` (`fiveShellWindow_integratedFineSlice_coarse_expLayerCross`).**
    5-fine-shell window generalization of Root 925's `(E2)` rung step: when varying coarse shell
    `k ≤ M_c` perturbs `W_fine` locally on the 5-fine-shell window `{2 * k, ..., 2 * k + 4}`
    (`2 * M_c + 4 ≤ M_f`) with Lipschitz constant `L_ker` and direct coarse-coarse mixed difference
    `m_dir`, the integrated slice free energy
    `F_slice y = boxFreeEnergy _ a_f b_f (fun u ↦ W_fine u y)` satisfies `ExpLayerCrossLipOn`
    on the coarse shells with the same geometric rate `ρ_f ^ 2 < 1`
    and prefactor `m_dir + 2 * L_ker ^ 2 / (ρ_f ^ 2 * Real.sqrt (1 - γ_f ^ 2) * κ_f)`. -/
theorem fiveShellWindow_integratedFineSlice_coarse_expLayerCross
    {D_f D_c : ℕ → ℕ} {a_f b_f a_c b_c κ_f ℓ_f γ_f L_ker m_dir : ℝ}
    (hlt_f : a_f < b_f) (hκ_f : 0 < κ_f) (hℓ_f : 0 ≤ ℓ_f)
    (hγ0 : 0 ≤ γ_f) (hγ1 : γ_f < 1) (hLk : 0 ≤ L_ker)
    {M_f M_c : ℕ} (hM_fc : 2 * M_c + 4 ≤ M_f)
    {W_fine : (Fin (flatDim D_f M_f) → ℝ) → (Fin (flatDim D_c M_c) → ℝ) → ℝ}
    (hWf_c : Continuous fun p : (Fin (flatDim D_f M_f) → ℝ) × (Fin (flatDim D_c M_c) → ℝ) ↦
      W_fine p.1 p.2)
    (hWf_sc : ∀ y : Fin (flatDim D_c M_c) → ℝ, (∀ idx, y idx ∈ Set.Icc a_c b_c) →
      MidConvexOn (flatDim D_f M_f) a_f b_f (fun u ↦ W_fine u y) κ_f)
    (hWf_X : ∀ y : Fin (flatDim D_c M_c) → ℝ, (∀ idx, y idx ∈ Set.Icc a_c b_c) →
      ExpLayerCrossLipOn D_f a_f b_f ℓ_f γ_f M_f (fun u ↦ W_fine u y))
    (hloc_lip : ∀ (k : ℕ), k ≤ M_c →
      ∀ (y : Fin (flatDim D_c M_c) → ℝ), (∀ idx, y idx ∈ Set.Icc a_c b_c) →
      ∀ (v v' : Fin (D_c k) → ℝ), (∀ i, v i ∈ Set.Icc a_c b_c) → (∀ i, v' i ∈ Set.Icc a_c b_c) →
        (∀ (f : ℕ), f ≤ M_f → (f < 2 * k ∨ 2 * k + 4 < f) →
          ∀ (u : Fin (flatDim D_f M_f) → ℝ) (w : Fin (D_f f) → ℝ),
            W_fine (flatLayerSet D_f M_f f u w) (flatLayerSet D_c M_c k y v') -
              W_fine (flatLayerSet D_f M_f f u w) (flatLayerSet D_c M_c k y v) =
            W_fine u (flatLayerSet D_c M_c k y v') -
              W_fine u (flatLayerSet D_c M_c k y v)) ∧
        (∀ (u u' : Fin (flatDim D_f M_f) → ℝ),
          (∀ idx, u idx ∈ Set.Icc a_f b_f) → (∀ idx, u' idx ∈ Set.Icc a_f b_f) →
          |(W_fine u' (flatLayerSet D_c M_c k y v') - W_fine u' (flatLayerSet D_c M_c k y v)) -
              (W_fine u (flatLayerSet D_c M_c k y v') - W_fine u (flatLayerSet D_c M_c k y v))| ≤
            L_ker * Real.sqrt (∑ i : Fin (D_c k), (v' i - v i) ^ 2) *
              Real.sqrt (∑ idx : Fin (flatDim D_f M_f), (u' idx - u idx) ^ 2)))
    (hdir_mix :
      let N_st := expLayerMacroStep ((ℓ_f / (1 - γ_f ^ 2)) / κ_f) γ_f
      let ρ_f := (1 / 2 : ℝ) ^ (1 / (N_st : ℝ))
      ∀ (I J : ℕ), J < I → I ≤ M_c →
        ∀ (y : Fin (flatDim D_c M_c) → ℝ), (∀ idx, y idx ∈ Set.Icc a_c b_c) →
        ∀ (u₁ u₂ : Fin (D_c I) → ℝ),
          (∀ i, u₁ i ∈ Set.Icc a_c b_c) → (∀ i, u₂ i ∈ Set.Icc a_c b_c) →
        ∀ (v₁ v₂ : Fin (D_c J) → ℝ),
          (∀ i, v₁ i ∈ Set.Icc a_c b_c) → (∀ i, v₂ i ∈ Set.Icc a_c b_c) →
        ∀ (u : Fin (flatDim D_f M_f) → ℝ), (∀ idx, u idx ∈ Set.Icc a_f b_f) →
          |(W_fine u (flatLayerSet D_c M_c I (flatLayerSet D_c M_c J y v₂) u₂) -
                W_fine u (flatLayerSet D_c M_c I (flatLayerSet D_c M_c J y v₂) u₁)) -
              (W_fine u (flatLayerSet D_c M_c I (flatLayerSet D_c M_c J y v₁) u₂) -
                W_fine u (flatLayerSet D_c M_c I (flatLayerSet D_c M_c J y v₁) u₁))| ≤
            m_dir * (ρ_f ^ 2) ^ (I - J - 1) *
              Real.sqrt (∑ i : Fin (D_c I), (u₂ i - u₁ i) ^ 2) *
              Real.sqrt (∑ i : Fin (D_c J), (v₂ i - v₁ i) ^ 2)) :
    let N_st := expLayerMacroStep ((ℓ_f / (1 - γ_f ^ 2)) / κ_f) γ_f
    let ρ_f := (1 / 2 : ℝ) ^ (1 / (N_st : ℝ))
    let F_slice : (Fin (flatDim D_c M_c) → ℝ) → ℝ :=
      fun y ↦ boxFreeEnergy (flatDim D_f M_f) a_f b_f (fun u ↦ W_fine u y)
    0 < ρ_f ^ 2 ∧ ρ_f ^ 2 < 1 ∧
    Continuous F_slice ∧
    ExpLayerCrossLipOn D_c a_c b_c
      (m_dir + 2 * L_ker ^ 2 / (ρ_f ^ 2 * Real.sqrt (1 - γ_f ^ 2) * κ_f))
      (ρ_f ^ 2) M_c F_slice := by
  intro N_st ρ_f F_slice
  have hN_pos : 0 < N_st := expLayerMacroStep_pos _ _
  have hNr_pos : (0 : ℝ) < (N_st : ℝ) := by exact_mod_cast hN_pos
  have hρ_pos : 0 < ρ_f := Real.rpow_pos_of_pos (by norm_num) _
  have hρ_lt1 : ρ_f < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (one_div_pos.mpr hNr_pos)
  have hρ2_pos : 0 < ρ_f ^ 2 := pow_pos hρ_pos 2
  have hρ2_lt1 : ρ_f ^ 2 < 1 := by nlinarith
  have h1m_pos : 0 < 1 - γ_f ^ 2 := by nlinarith
  have hFs_c : Continuous F_slice := by
    have hswap : Continuous fun p : (Fin (flatDim D_c M_c) → ℝ) × (Fin (flatDim D_f M_f) → ℝ) ↦
        W_fine p.2 p.1 := hWf_c.comp (continuous_snd.prodMk continuous_fst)
    have hE := continuous_fibreFreeEnergy (a := a_f) (b := b_f) hlt_f
      (A := fun y u ↦ W_fine u y) (E₀ := fun _ ↦ 0) hswap continuous_const
    simp only [add_zero] at hE; exact hE
  refine ⟨hρ2_pos, hρ2_lt1, hFs_c, ?_⟩
  intro I J hJI hIMc y hy u₁ u₂ hu₁ hu₂ v₁ v₂ hv₁ hv₂
  let du := Real.sqrt (∑ i : Fin (D_c I), (u₂ i - u₁ i) ^ 2)
  let dv := Real.sqrt (∑ i : Fin (D_c J), (v₂ i - v₁ i) ^ 2)
  have hdu_nn : 0 ≤ du := Real.sqrt_nonneg _
  have hdv_nn : 0 ≤ dv := Real.sqrt_nonneg _
  let u_seg : ℝ → Fin (D_c I) → ℝ := fun s i ↦ (1 - s) * u₁ i + s * u₂ i
  let v_seg : ℝ → Fin (D_c J) → ℝ := fun t i ↦ (1 - t) * v₁ i + t * v₂ i
  have hu_seg_0 : u_seg 0 = u₁ := by funext i; dsimp only [u_seg]; ring
  have hu_seg_1 : u_seg 1 = u₂ := by funext i; dsimp only [u_seg]; ring
  have hv_seg_0 : v_seg 0 = v₁ := by funext i; dsimp only [v_seg]; ring
  have hv_seg_1 : v_seg 1 = v₂ := by funext i; dsimp only [v_seg]; ring
  have hu_seg_box : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i, u_seg s i ∈ Set.Icc a_c b_c :=
    fun s hs i ↦ ⟨by nlinarith [hs.1, hs.2, (hu₁ i).1, (hu₂ i).1],
      by nlinarith [hs.1, hs.2, (hu₁ i).2, (hu₂ i).2]⟩
  have hv_seg_box : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, v_seg t i ∈ Set.Icc a_c b_c :=
    fun t ht i ↦ ⟨by nlinarith [ht.1, ht.2, (hv₁ i).1, (hv₂ i).1],
      by nlinarith [ht.1, ht.2, (hv₁ i).2, (hv₂ i).2]⟩
  have hu_seg_c : Continuous u_seg :=
    continuous_pi fun i ↦ ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hu_seg_dist : ∀ s s' : ℝ,
      Real.sqrt (∑ i : Fin (D_c I), (u_seg s' i - u_seg s i) ^ 2) = |s' - s| * du := by
    intro s s'
    have heq : (∑ i : Fin (D_c I), (u_seg s' i - u_seg s i) ^ 2) =
        (s' - s) ^ 2 * ∑ i : Fin (D_c I), (u₂ i - u₁ i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [u_seg]; ring
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have hv_seg_dist : ∀ t t' : ℝ,
      Real.sqrt (∑ i : Fin (D_c J), (v_seg t' i - v_seg t i) ^ 2) = |t' - t| * dv := by
    intro t t'
    have heq : (∑ i : Fin (D_c J), (v_seg t' i - v_seg t i) ^ 2) =
        (t' - t) ^ 2 * ∑ i : Fin (D_c J), (v₂ i - v₁ i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [v_seg]; ring
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  -- Split into short separation `I - J ≤ 2` (Root 866) vs separated windows `3 ≤ I - J` (Root 925)
  by_cases hshort : I - J ≤ 2
  · let Φ : ℝ → ℝ → (Fin (flatDim D_f M_f) → ℝ) → ℝ :=
      fun s t u ↦ W_fine u (flatLayerSet D_c M_c I (flatLayerSet D_c M_c J y (v_seg t)) (u_seg s))
    have hy_st_box : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∀ idx, flatLayerSet D_c M_c I (flatLayerSet D_c M_c J y (v_seg t)) (u_seg s) idx ∈
          Set.Icc a_c b_c :=
      fun s hs t ht ↦ flatLayerSet_mem_box_pasr M_c I
        (flatLayerSet_mem_box_pasr M_c J hy (hv_seg_box t ht)) (hu_seg_box s hs)
    have hraw := boxFreeEnergy_abs_mixed_difference_le (D := flatDim D_f M_f)
      (a := a_f) (b := b_f) (κ := κ_f)
      (ℓ₁ := L_ker * du) (ℓ₂ := L_ker * dv)
      (m := m_dir * (ρ_f ^ 2) ^ (I - J - 1) * du * dv)
      hlt_f hκ_f (mul_nonneg hLk hdu_nn) (mul_nonneg hLk hdv_nn) (Φ := Φ)
      (fun s _ t _ ↦ hWf_c.comp (continuous_id.prodMk continuous_const))
      (fun s hs t ht u u' hu hu' ↦ hWf_sc _ (hy_st_box s hs t ht) u u' hu hu')
      (fun s hs s' hs' t ht u' u hu' hu ↦ by
        have hb := (hloc_lip I hIMc (flatLayerSet D_c M_c J y (v_seg t))
          (flatLayerSet_mem_box_pasr M_c J hy (hv_seg_box t ht))
          (u_seg s) (u_seg s') (hu_seg_box s hs) (hu_seg_box s' hs')).2 u u' hu hu'
        rw [hu_seg_dist s s'] at hb
        dsimp only [Φ]
        linarith [show L_ker * (|s' - s| * du) *
            Real.sqrt (∑ idx : Fin (flatDim D_f M_f), (u' idx - u idx) ^ 2) =
          L_ker * du * |s' - s| *
            Real.sqrt (∑ idx : Fin (flatDim D_f M_f), (u' idx - u idx) ^ 2) by ring])
      (fun s hs t ht t' ht' u' u hu' hu ↦ by
        have hcomm1 := flatLayerSet_comm_pasr D_c M_c I J (ne_of_gt hJI) y (u_seg s) (v_seg t)
        have hcomm2 := flatLayerSet_comm_pasr D_c M_c I J (ne_of_gt hJI) y (u_seg s) (v_seg t')
        have hb := (hloc_lip J (hJI.le.trans hIMc) (flatLayerSet D_c M_c I y (u_seg s))
          (flatLayerSet_mem_box_pasr M_c I hy (hu_seg_box s hs))
          (v_seg t) (v_seg t') (hv_seg_box t ht) (hv_seg_box t' ht')).2 u u' hu hu'
        rw [hv_seg_dist t t'] at hb
        dsimp only [Φ]
        rw [hcomm1, hcomm2]
        linarith [show L_ker * (|t' - t| * dv) *
            Real.sqrt (∑ idx : Fin (flatDim D_f M_f), (u' idx - u idx) ^ 2) =
          L_ker * dv * |t' - t| *
            Real.sqrt (∑ idx : Fin (flatDim D_f M_f), (u' idx - u idx) ^ 2) by ring])
      (fun s hs s' hs' u hu ↦ by
        have hd := hdir_mix I J hJI hIMc y hy (u_seg s) (u_seg s')
          (hu_seg_box s hs) (hu_seg_box s' hs') v₁ v₂ hv₁ hv₂ u hu
        rw [hu_seg_dist s s'] at hd
        dsimp only [Φ]
        rw [hv_seg_0, hv_seg_1]
        linarith [show m_dir * (ρ_f ^ 2) ^ (I - J - 1) * (|s' - s| * du) * dv =
          m_dir * (ρ_f ^ 2) ^ (I - J - 1) * du * dv * |s' - s| by ring])
    dsimp only [Φ, F_slice] at hraw ⊢
    rw [hu_seg_0, hu_seg_1, hv_seg_0, hv_seg_1] at hraw
    -- Compare `(L_ker * du) * (L_ker * dv) / κ_f` against the `(ρ_f ^ 2) ^ (I - J - 1)` bound
    have hpow_ge : ρ_f ^ 2 ≤ (ρ_f ^ 2) ^ (I - J - 1) := by
      have hk_cases : I - J - 1 = 0 ∨ I - J - 1 = 1 := by omega
      rcases hk_cases with h0 | h1
      · rw [h0, pow_zero]; linarith
      · rw [h1, pow_one]
    have hsqrt_le : Real.sqrt (1 - γ_f ^ 2) ≤ 1 :=
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg γ_f] : 1 - γ_f ^ 2 ≤ 1)).trans_eq Real.sqrt_one
    have hden_pos : 0 < ρ_f ^ 2 * Real.sqrt (1 - γ_f ^ 2) * κ_f :=
      mul_pos (mul_pos hρ2_pos (Real.sqrt_pos.mpr h1m_pos)) hκ_f
    have hratio_ge : 1 ≤ 2 * (ρ_f ^ 2) ^ (I - J - 1) / (ρ_f ^ 2 * Real.sqrt (1 - γ_f ^ 2)) := by
      rw [le_div_iff₀ (mul_pos hρ2_pos (Real.sqrt_pos.mpr h1m_pos)), one_mul]
      have hm1 : ρ_f ^ 2 * Real.sqrt (1 - γ_f ^ 2) ≤ ρ_f ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hsqrt_le hρ2_pos.le
      linarith
    have hcov_le : (L_ker * du) * (L_ker * dv) / κ_f ≤
        (2 * L_ker ^ 2 / (ρ_f ^ 2 * Real.sqrt (1 - γ_f ^ 2) * κ_f)) *
          (ρ_f ^ 2) ^ (I - J - 1) * du * dv := by
      have hfac := mul_le_mul_of_nonneg_left hratio_ge
        (div_nonneg (mul_nonneg (sq_nonneg L_ker) (mul_nonneg hdu_nn hdv_nn)) hκ_f.le)
      have heq1 : (L_ker ^ 2 * (du * dv) / κ_f) * 1 = (L_ker * du) * (L_ker * dv) / κ_f := by
        ring
      have heq2 : (L_ker ^ 2 * (du * dv) / κ_f) *
          (2 * (ρ_f ^ 2) ^ (I - J - 1) / (ρ_f ^ 2 * Real.sqrt (1 - γ_f ^ 2))) =
          (2 * L_ker ^ 2 / (ρ_f ^ 2 * Real.sqrt (1 - γ_f ^ 2) * κ_f)) *
            (ρ_f ^ 2) ^ (I - J - 1) * du * dv := by
        field_simp [hκ_f.ne', hρ2_pos.ne', (Real.sqrt_pos.mpr h1m_pos).ne']
      linarith
    refine hraw.trans (le_trans (add_le_add le_rfl hcov_le) (le_of_eq ?_))
    ring
  · -- Separated 5-shell windows: `3 ≤ I - J`, so `2 * J + 4 < 2 * I`!
    have hsep : 2 * J + 4 < 2 * I := by omega
    have h2I_le : 2 * I ≤ M_f := by omega
    let K_mid := 2 * I - (2 * J + 5)
    let M_coal := K_mid + 1
    let D_coal := coalFiveWindowDim D_f J I M_f
    let e_coal : Fin (flatDim D_coal M_coal) ≃ Fin (flatDim D_f M_f) :=
      finCongr (flatDim_coalFiveWindowDim_top D_f hsep h2I_le)
    let lo_f : ℕ → ℕ := fun p ↦ if p = 0 then 0 else 2 * J + 4 + p
    let hi_f : ℕ → ℕ := fun p ↦ if p < M_coal then 2 * J + 4 + p else M_f
    obtain ⟨hset_coal_props, hcoal_gen⟩ :=
      coalFiveWindow_set_and_cross_pasr (a_f := a_f) (b_f := b_f)
        hℓ_f hγ0 hγ1 hsep h2I_le
    have hcoal_X : ∀ {y₀ : Fin (flatDim D_c M_c) → ℝ}, (∀ idx, y₀ idx ∈ Set.Icc a_c b_c) →
        ExpLayerCrossLipOn D_coal a_f b_f (ℓ_f / (1 - γ_f ^ 2)) γ_f M_coal
          (fun z ↦ W_fine (fun idx ↦ z (e_coal.symm idx)) y₀) :=
      fun hy₀ ↦ hcoal_gen (hWf_X _ hy₀)
    have hfine_const_off : ∀ {k : ℕ} (hk : k ≤ M_c)
        {y₀ : Fin (flatDim D_c M_c) → ℝ} (hy₀ : ∀ idx, y₀ idx ∈ Set.Icc a_c b_c)
        {wa wb : Fin (D_c k) → ℝ}
        (hwa : ∀ i, wa i ∈ Set.Icc a_c b_c) (hwb : ∀ i, wb i ∈ Set.Icc a_c b_c)
        (u u' : Fin (flatDim D_f M_f) → ℝ),
        (∀ f ≤ M_f, (2 * k ≤ f ∧ f ≤ 2 * k + 4) →
          flatLayerProj D_f M_f f u = flatLayerProj D_f M_f f u') →
        W_fine u' (flatLayerSet D_c M_c k y₀ wb) - W_fine u' (flatLayerSet D_c M_c k y₀ wa) =
          W_fine u (flatLayerSet D_c M_c k y₀ wb) - W_fine u (flatLayerSet D_c M_c k y₀ wa) := by
      intro k hk y₀ hy₀ wa wb hwa hwb u u' hsame
      have hloc1 := (hloc_lip k hk y₀ hy₀ wa wb hwa hwb).1
      let p_seq := layerPrefixVec_pasr D_f M_f u u'
      have hstep_eq : ∀ n ≤ M_f + 1,
          W_fine (p_seq n) (flatLayerSet D_c M_c k y₀ wb) -
            W_fine (p_seq n) (flatLayerSet D_c M_c k y₀ wa) =
          W_fine u (flatLayerSet D_c M_c k y₀ wb) -
            W_fine u (flatLayerSet D_c M_c k y₀ wa) := by
        intro n
        induction n with
        | zero => intro _; rfl
        | succ n ih =>
            intro hn
            have hnM : n ≤ M_f := by omega
            rw [← ih (by omega)]
            dsimp only [p_seq, layerPrefixVec_pasr]
            by_cases h5 : 2 * k ≤ n ∧ n ≤ 2 * k + 4
            · have hpr : flatLayerProj D_f M_f n u' =
                  flatLayerProj D_f M_f n (p_seq n) := by
                rw [layerPrefixVec_proj_pasr D_f M_f u u' n n hnM, ite_neg_pasr (lt_irrefl n)]
                exact (hsame n hnM h5).symm
              rw [hpr, flatLayerSet_self_pasr]
            · have h5' : n < 2 * k ∨ 2 * k + 4 < n := by omega
              exact hloc1 n hnM h5' (p_seq n) (flatLayerProj D_f M_f n u')
      have htop := hstep_eq (M_f + 1) le_rfl
      dsimp only [p_seq] at htop
      rwa [layerPrefixVec_top_pasr D_f M_f u u'] at htop
    have hone_side : ∀ (va vb : Fin (D_c J) → ℝ),
        (∀ i, va i ∈ Set.Icc a_c b_c) → (∀ i, vb i ∈ Set.Icc a_c b_c) →
        (F_slice (flatLayerSet D_c M_c I (flatLayerSet D_c M_c J y vb) u₂) -
            F_slice (flatLayerSet D_c M_c I (flatLayerSet D_c M_c J y vb) u₁)) -
          (F_slice (flatLayerSet D_c M_c I (flatLayerSet D_c M_c J y va) u₂) -
            F_slice (flatLayerSet D_c M_c I (flatLayerSet D_c M_c J y va) u₁)) ≤
        (m_dir + 2 * L_ker ^ 2 / (ρ_f ^ 2 * Real.sqrt (1 - γ_f ^ 2) * κ_f)) *
          (ρ_f ^ 2) ^ (I - J - 1) * du * Real.sqrt (∑ i : Fin (D_c J), (vb i - va i) ^ 2) := by
      intro va vb hva hvb
      let dva := Real.sqrt (∑ i : Fin (D_c J), (vb i - va i) ^ 2)
      have hdva_nn : 0 ≤ dva := Real.sqrt_nonneg _
      let y_base_a := flatLayerSet D_c M_c J y va
      let y_base_b := flatLayerSet D_c M_c J y vb
      have hy_ba : ∀ idx, y_base_a idx ∈ Set.Icc a_c b_c :=
        flatLayerSet_mem_box_pasr M_c J hy hva
      have hy_bb : ∀ idx, y_base_b idx ∈ Set.Icc a_c b_c :=
        flatLayerSet_mem_box_pasr M_c J hy hvb
      let y_a : ℝ → Fin (flatDim D_c M_c) → ℝ := fun s ↦ flatLayerSet D_c M_c I y_base_a (u_seg s)
      let y_b : ℝ → Fin (flatDim D_c M_c) → ℝ := fun s ↦ flatLayerSet D_c M_c I y_base_b (u_seg s)
      have hya_box : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ idx, y_a s idx ∈ Set.Icc a_c b_c :=
        fun s hs ↦ flatLayerSet_mem_box_pasr M_c I hy_ba (hu_seg_box s hs)
      have hyb_box : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ idx, y_b s idx ∈ Set.Icc a_c b_c :=
        fun s hs ↦ flatLayerSet_mem_box_pasr M_c I hy_bb (hu_seg_box s hs)
      have hWa_c : ∀ s : ℝ, Continuous fun u : Fin (flatDim D_f M_f) → ℝ ↦ W_fine u (y_a s) :=
        fun s ↦ hWf_c.comp (continuous_id.prodMk (continuous_const (y := y_a s)))
      have hWb_c : ∀ s : ℝ, Continuous fun u : Fin (flatDim D_f M_f) → ℝ ↦ W_fine u (y_b s) :=
        fun s ↦ hWf_c.comp (continuous_id.prodMk (continuous_const (y := y_b s)))
      let m_eff := m_dir * (ρ_f ^ 2) ^ (I - J - 1) * du * dva
      let C_fade := (2 * L_ker ^ 2 / (ρ_f ^ 2 * Real.sqrt (1 - γ_f ^ 2) * κ_f)) *
        (ρ_f ^ 2) ^ (I - J - 1) * du * dva
      let ℓ₁ := L_ker * du
      have hℓ₁_nn : 0 ≤ ℓ₁ := mul_nonneg hLk hdu_nn
      have hstep_sub : ∀ {s s' : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → s' ∈ Set.Icc (0 : ℝ) 1 →
          (F_slice (y_b s') - F_slice (y_b s)) - (F_slice (y_a s') - F_slice (y_a s)) ≤
            (m_eff + C_fade) * |s' - s| + (ℓ₁ ^ 2 / κ_f) * |s' - s| ^ 2 := by
        intro s s' hs hs'
        have hup := boxFreeEnergy_sub_le hlt_f (hWb_c s) (hWb_c s')
        have hlow := le_boxFreeEnergy_sub hlt_f (hWa_c s) (hWa_c s')
        have hda_c : Continuous fun u : Fin (flatDim D_f M_f) → ℝ ↦
            W_fine u (y_a s') - W_fine u (y_a s) := (hWa_c s').sub (hWa_c s)
        have hdb_c : Continuous fun u : Fin (flatDim D_f M_f) → ℝ ↦
            W_fine u (y_b s') - W_fine u (y_b s) := (hWb_c s').sub (hWb_c s)
        have ht1 : boxProbExpect (flatDim D_f M_f) a_f b_f (fun u ↦ W_fine u (y_b s))
              (fun u ↦ W_fine u (y_b s') - W_fine u (y_b s)) ≤
            boxProbExpect (flatDim D_f M_f) a_f b_f (fun u ↦ W_fine u (y_b s))
              (fun u ↦ W_fine u (y_a s') - W_fine u (y_a s)) + m_eff * |s' - s| := by
          have hm := boxProbExpect_mono hlt_f (hWb_c s)
            (φ := fun u ↦ W_fine u (y_b s') - W_fine u (y_b s))
            (ψ := fun u ↦ (W_fine u (y_a s') - W_fine u (y_a s)) + m_eff * |s' - s|)
            hdb_c (hda_c.add continuous_const)
            (fun u hu ↦ by
              have hd := hdir_mix I J hJI hIMc y hy (u_seg s) (u_seg s')
                (hu_seg_box s hs) (hu_seg_box s' hs') va vb hva hvb u hu
              rw [hu_seg_dist s s'] at hd
              have hd2 := (abs_le.mp hd).2
              dsimp only [y_a, y_b, y_base_a, y_base_b, m_eff] at hd2 ⊢
              linarith [show m_dir * (ρ_f ^ 2) ^ (I - J - 1) * (|s' - s| * du) * dva =
                m_dir * (ρ_f ^ 2) ^ (I - J - 1) * du * dva * |s' - s| by ring])
          rw [boxProbExpect_add (φ := fun u ↦ W_fine u (y_a s') - W_fine u (y_a s))
            (ψ := fun _ ↦ m_eff * |s' - s|) (hWb_c s) hda_c continuous_const,
            boxProbExpect_const hlt_f (hWb_c s)] at hm
          exact hm
        have ht2 : |boxProbExpect (flatDim D_f M_f) a_f b_f (fun u ↦ W_fine u (y_b s))
                (fun u ↦ W_fine u (y_a s') - W_fine u (y_a s)) -
              boxProbExpect (flatDim D_f M_f) a_f b_f (fun u ↦ W_fine u (y_a s))
                (fun u ↦ W_fine u (y_a s') - W_fine u (y_a s))| ≤
            C_fade * |s' - s| := by
          let W₀_c : (Fin (flatDim D_coal M_coal) → ℝ) → ℝ :=
            fun z ↦ W_fine (fun idx ↦ z (e_coal.symm idx)) (y_a s)
          let W₁_c : (Fin (flatDim D_coal M_coal) → ℝ) → ℝ :=
            fun z ↦ W_fine (fun idx ↦ z (e_coal.symm idx)) (y_b s)
          have hW₀_c : Continuous W₀_c :=
            (hWa_c s).comp (continuous_pi fun idx ↦ continuous_apply (e_coal.symm idx))
          have hW₁_c : Continuous W₁_c :=
            (hWb_c s).comp (continuous_pi fun idx ↦ continuous_apply (e_coal.symm idx))
          have hsc_pull : ∀ {y₀ : Fin (flatDim D_c M_c) → ℝ},
              (∀ idx, y₀ idx ∈ Set.Icc a_c b_c) →
              MidConvexOn (flatDim D_coal M_coal) a_f b_f
                (fun z ↦ W_fine (fun idx ↦ z (e_coal.symm idx)) y₀) κ_f := by
            intro y₀ hy₀ z₁ z₂ hz₁ hz₂
            have h := hWf_sc y₀ hy₀ (fun idx ↦ z₁ (e_coal.symm idx))
              (fun idx ↦ z₂ (e_coal.symm idx)) (fun _ ↦ hz₁ _) (fun _ ↦ hz₂ _)
            have hsq : (∑ idx : Fin (flatDim D_f M_f),
                (z₁ (e_coal.symm idx) - z₂ (e_coal.symm idx)) ^ 2) =
                ∑ k : Fin (flatDim D_coal M_coal), (z₁ k - z₂ k) ^ 2 :=
              e_coal.symm.sum_comp (fun k ↦ (z₁ k - z₂ k) ^ 2)
            rwa [hsq] at h
          let z_tail0 : Fin (flatDim D_coal K_mid) → ℝ := fun _ ↦ a_f
          have hz_tail0_box : ∀ j, z_tail0 j ∈ Set.Icc a_f b_f := fun _ ↦ ⟨le_rfl, hlt_f.le⟩
          let G_head : (Fin (D_coal M_coal) → ℝ) → ℝ := fun x ↦
            W_fine (fun idx ↦ Fin.append x z_tail0 (e_coal.symm idx)) (y_a s') -
              W_fine (fun idx ↦ Fin.append x z_tail0 (e_coal.symm idx)) (y_a s)
          have hG_c : Continuous G_head := by
            dsimp only [G_head]
            exact hda_c.comp ((continuous_pi fun idx ↦ continuous_apply (e_coal.symm idx)).comp
              (continuous_finAppend_pasr continuous_id continuous_const))
          have hG_eq : ∀ z : Fin (flatDim D_coal M_coal) → ℝ,
              G_head (flatHead D_coal M_coal z) =
                W_fine (fun idx ↦ z (e_coal.symm idx)) (y_a s') -
                  W_fine (fun idx ↦ z (e_coal.symm idx)) (y_a s) := by
            intro z
            dsimp only [G_head, y_a]
            refine (hfine_const_off hIMc hy_ba (hu_seg_box s hs) (hu_seg_box s' hs')
              (fun idx ↦ Fin.append (flatHead D_coal M_coal z) z_tail0 (e_coal.symm idx))
              (fun idx ↦ z (e_coal.symm idx)) ?_).symm
            intro f hf h5I
            let z_init : Fin (flatDim D_coal M_coal) → ℝ :=
              Fin.append (flatHead D_coal M_coal z) z_tail0
            let p_c := layerPrefixVec_pasr D_coal M_coal z_init z
            have hp_top : p_c M_coal = z := by
              refine eq_of_forall_flatLayerProj_eq_pasr D_coal M_coal fun p hp ↦ ?_
              rw [layerPrefixVec_proj_pasr D_coal M_coal z_init z M_coal p hp]
              by_cases hlt_p : p < M_coal
              · simp [hlt_p]
              · have hp_eq : p = M_coal := by omega
                subst hp_eq
                simp only [lt_irrefl, ↓reduceIte]
                dsimp only [z_init, M_coal]
                erw [flatLayerProj_succ_pos_pasr D_coal K_mid rfl,
                  flatLayerProj_succ_pos_pasr D_coal K_mid rfl]
                funext q; rw [flatHead_succ_append]
            have hstep_f : ∀ n ≤ M_coal,
                flatLayerProj D_f M_f f (fun idx ↦ z_init (e_coal.symm idx)) =
                  flatLayerProj D_f M_f f (fun idx ↦ p_c n (e_coal.symm idx)) := by
              intro n
              induction n with
              | zero => intro _; rfl
              | succ n ih =>
                  intro hn_le
                  have hn_lt : n < M_coal := by omega
                  rw [ih hn_lt.le]
                  dsimp only [p_c, layerPrefixVec_pasr]
                  have hhi_lt_f : hi_f n < f := by
                    dsimp only [hi_f, M_coal, K_mid] at hn_lt ⊢
                    rw [ite_pos_pasr hn_lt]
                    omega
                  have hpr := (hset_coal_props n hn_lt.le (p_c n)
                    (flatLayerProj D_coal M_coal n (p_c n))
                    (flatLayerProj D_coal M_coal n z)).2 f hf (Or.inr hhi_lt_f)
                  rwa [flatLayerSet_self_pasr] at hpr
            have hfin := hstep_f M_coal le_rfl
            rwa [hp_top] at hfin
          have hG_lip : ∀ x₁ x₂ : Fin (D_coal M_coal) → ℝ,
              (∀ i, x₁ i ∈ Set.Icc a_f b_f) → (∀ i, x₂ i ∈ Set.Icc a_f b_f) →
              |G_head x₁ - G_head x₂| ≤
                (ℓ₁ * |s' - s|) * Real.sqrt (∑ i : Fin (D_coal M_coal), (x₁ i - x₂ i) ^ 2) := by
            intro x₁ x₂ hx₁ hx₂
            have hb := (hloc_lip I hIMc y_base_a hy_ba (u_seg s) (u_seg s')
              (hu_seg_box s hs) (hu_seg_box s' hs')).2
              (fun idx ↦ Fin.append x₂ z_tail0 (e_coal.symm idx))
              (fun idx ↦ Fin.append x₁ z_tail0 (e_coal.symm idx))
              (fun _ ↦ append_mem_box hx₂ hz_tail0_box _)
              (fun _ ↦ append_mem_box hx₁ hz_tail0_box _)
            have hsq : (∑ idx : Fin (flatDim D_f M_f),
                (Fin.append x₁ z_tail0 (e_coal.symm idx) -
                  Fin.append x₂ z_tail0 (e_coal.symm idx)) ^ 2) =
                ∑ i : Fin (D_coal M_coal), (x₁ i - x₂ i) ^ 2 := by
              rw [e_coal.symm.sum_comp (fun k ↦
                (Fin.append x₁ z_tail0 k - Fin.append x₂ z_tail0 k) ^ 2)]
              change (∑ k : Fin (D_coal M_coal + flatDim D_coal K_mid), _) = _
              rw [Fin.sum_univ_add]
              simp only [Fin.append_left, Fin.append_right, sub_self, ne_eq,
                OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero]
            rw [hu_seg_dist s s', hsq] at hb
            dsimp only [G_head, y_a, ℓ₁] at hb ⊢
            linarith [show L_ker * (|s' - s| * du) *
                Real.sqrt (∑ i : Fin (D_coal M_coal), (x₁ i - x₂ i) ^ 2) =
              L_ker * du * |s' - s| *
                Real.sqrt (∑ i : Fin (D_coal M_coal), (x₁ i - x₂ i) ^ 2) by ring]
          have hF_coal : ExpLayerForceLipOn D_coal a_f b_f (L_ker * dva) γ_f M_coal
              (fun z ↦ W₁_c z - W₀_c z) := by
            intro p hp z hz w₁ w₂ hw₁ hw₂
            let y_mid_s := flatLayerSet D_c M_c I y (u_seg s)
            have hym_box : ∀ idx, y_mid_s idx ∈ Set.Icc a_c b_c :=
              flatLayerSet_mem_box_pasr M_c I hy (hu_seg_box s hs)
            have hya_eq := flatLayerSet_comm_pasr D_c M_c I J (ne_of_gt hJI) y (u_seg s) va
            have hyb_eq := flatLayerSet_comm_pasr D_c M_c I J (ne_of_gt hJI) y (u_seg s) vb
            dsimp only [W₁_c, W₀_c, y_a, y_b, y_base_a, y_base_b]
            rw [hya_eq, hyb_eq]
            by_cases hp0 : p = 0
            · subst hp0; rw [pow_zero, mul_one]
              have hb := (hloc_lip J (hJI.le.trans hIMc) y_mid_s hym_box va vb hva hvb).2
                (fun idx ↦ flatLayerSet D_coal M_coal 0 z w₁ (e_coal.symm idx))
                (fun idx ↦ flatLayerSet D_coal M_coal 0 z w₂ (e_coal.symm idx))
                (fun _ ↦ flatLayerSet_mem_box_pasr M_coal 0 hz hw₁ _)
                (fun _ ↦ flatLayerSet_mem_box_pasr M_coal 0 hz hw₂ _)
              rwa [(hset_coal_props 0 (Nat.zero_le _) z w₁ w₂).1] at hb
            · have heq0 := hfine_const_off (hJI.le.trans hIMc) hym_box hva hvb
                (fun idx ↦ flatLayerSet D_coal M_coal p z w₁ (e_coal.symm idx))
                (fun idx ↦ flatLayerSet D_coal M_coal p z w₂ (e_coal.symm idx))
                (fun f hf h5J ↦ by
                  have hlt_lo : f < lo_f p := by
                    dsimp only [lo_f]; rw [ite_neg_pasr hp0]; omega
                  exact (hset_coal_props p hp z w₁ w₂).2 f hf (Or.inl hlt_lo))
              rw [heq0, sub_self, abs_zero]
              exact mul_nonneg (mul_nonneg (mul_nonneg hLk hdva_nn) (pow_nonneg hγ0 p))
                (Real.sqrt_nonneg _)
          obtain ⟨_, _, _, hfade⟩ := expCoupledFlatBox_twoExteriors_lipschitzPickup_fading
            (D := D_coal) (a := a_f) (b := b_f) (κ := κ_f)
            (ℓ₀ := ℓ_f / (1 - γ_f ^ 2)) (Λ₀ := L_ker * dva) (γ := γ_f)
            (L_G := ℓ₁ * |s' - s|) hlt_f hκ_f (div_nonneg hℓ_f h1m_pos.le)
            (mul_nonneg hLk hdva_nn) hγ0 hγ1 (mul_nonneg hℓ₁_nn (abs_nonneg _)) M_coal
            hW₀_c hW₁_c (hsc_pull (hya_box s hs)) (hsc_pull (hyb_box s hs))
            (hcoal_X (hya_box s hs)) (hcoal_X (hyb_box s hs)) hF_coal hG_c hG_lip
          have hre_a := boxProbExpect_reindex hlt_f.le e_coal (hWa_c s) hda_c
          have hre_ba := boxProbExpect_reindex hlt_f.le e_coal (hWb_c s) hda_c
          simp_rw [hG_eq] at hfade
          change |boxProbExpect (flatDim D_coal M_coal) a_f b_f W₁_c _ -
            boxProbExpect (flatDim D_coal M_coal) a_f b_f W₀_c _| ≤ _ at hfade
          rw [← hre_ba, ← hre_a]
          have hpow_eq : ρ_f ^ M_coal * ρ_f ^ 2 = (ρ_f ^ 2) ^ (I - J - 1) := by
            have hm_exp : M_coal + 2 = 2 * (I - J - 1) := by
              dsimp only [M_coal, K_mid]; omega
            rw [← pow_add, hm_exp, pow_mul]
          refine hfade.trans (le_of_eq ?_)
          dsimp only [C_fade, ℓ₁]
          have h1 : ρ_f ^ M_coal = (ρ_f ^ 2) ^ (I - J - 1) / ρ_f ^ 2 := by
            rw [eq_div_iff hρ2_pos.ne']; exact hpow_eq
          rw [h1]
          field_simp [hκ_f.ne', hρ2_pos.ne', (Real.sqrt_pos.mpr h1m_pos).ne']
        have hmem_seg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, s + τ * (s' - s) ∈ Set.Icc (0 : ℝ) 1 :=
          fun τ hτ ↦ ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hτ.2) hs.1, mul_nonneg hτ.1 hs'.1],
            by nlinarith [mul_nonneg (sub_nonneg.mpr hτ.2) (sub_nonneg.mpr hs.2),
              mul_nonneg hτ.1 (sub_nonneg.mpr hs'.2)]⟩
        have hga_lip : ∀ u u' : Fin (flatDim D_f M_f) → ℝ,
            (∀ idx, u idx ∈ Set.Icc a_f b_f) → (∀ idx, u' idx ∈ Set.Icc a_f b_f) →
            |(W_fine u (y_a s') - W_fine u (y_a s)) - (W_fine u' (y_a s') - W_fine u' (y_a s))| ≤
              (ℓ₁ * |s' - s|) *
                Real.sqrt (∑ idx : Fin (flatDim D_f M_f), (u idx - u' idx) ^ 2) := by
          intro u u' hu hu'
          have hb := (hloc_lip I hIMc y_base_a hy_ba (u_seg s) (u_seg s')
            (hu_seg_box s hs) (hu_seg_box s' hs')).2 u' u hu' hu
          rw [hu_seg_dist s s'] at hb
          dsimp only [y_a, ℓ₁] at hb ⊢
          linarith [show L_ker * (|s' - s| * du) *
              Real.sqrt (∑ idx : Fin (flatDim D_f M_f), (u idx - u' idx) ^ 2) =
            L_ker * du * |s' - s| *
              Real.sqrt (∑ idx : Fin (flatDim D_f M_f), (u idx - u' idx) ^ 2) by ring]
        have ht3_raw := boxProbExpect_mean_response_le_of_family (D := flatDim D_f M_f)
          (a := a_f) (b := b_f) (κ := κ_f) (L_g := ℓ₁ * |s' - s|) (ℓ := ℓ₁ * |s' - s|)
          hlt_f hκ_f (mul_nonneg hℓ₁_nn (abs_nonneg _)) (mul_nonneg hℓ₁_nn (abs_nonneg _))
          (W := fun τ u ↦ W_fine u (y_a (s + τ * (s' - s))))
          (g := fun u ↦ W_fine u (y_a s') - W_fine u (y_a s))
          (fun τ _ ↦ hWa_c (s + τ * (s' - s))) hda_c
          (fun τ hτ u u' hu hu' ↦ hWf_sc _ (hya_box _ (hmem_seg τ hτ)) u u' hu hu')
          hga_lip
          (fun τ₁ hτ₁ τ₂ hτ₂ u u' hu hu' ↦ by
            have hb := (hloc_lip I hIMc y_base_a hy_ba
              (u_seg (s + τ₁ * (s' - s))) (u_seg (s + τ₂ * (s' - s)))
              (hu_seg_box _ (hmem_seg τ₁ hτ₁)) (hu_seg_box _ (hmem_seg τ₂ hτ₂))).2 u' u hu' hu
            rw [hu_seg_dist] at hb
            have habs_eq : |(s + τ₂ * (s' - s)) - (s + τ₁ * (s' - s))| = |τ₂ - τ₁| * |s' - s| := by
              rw [show (s + τ₂ * (s' - s)) - (s + τ₁ * (s' - s)) = (τ₂ - τ₁) * (s' - s) by ring,
                abs_mul]
            rw [habs_eq] at hb
            dsimp only [y_a, ℓ₁] at hb ⊢
            linarith [show L_ker * (|τ₂ - τ₁| * |s' - s| * du) *
                Real.sqrt (∑ idx : Fin (flatDim D_f M_f), (u idx - u' idx) ^ 2) =
              L_ker * du * |s' - s| * |τ₂ - τ₁| *
                Real.sqrt (∑ idx : Fin (flatDim D_f M_f), (u idx - u' idx) ^ 2) by ring])
        have hs0 : s + 0 * (s' - s) = s := by ring
        have hs1 : s + 1 * (s' - s) = s' := by ring
        rw [hs0, hs1] at ht3_raw
        have hsq_ell : (ℓ₁ * |s' - s|) * (ℓ₁ * |s' - s|) / κ_f =
            (ℓ₁ ^ 2 / κ_f) * |s' - s| ^ 2 := by ring
        rw [hsq_ell] at ht3_raw
        have ht2_hi := (abs_sub_le_iff.mp ht2).1
        have ht3_hi := (abs_sub_le_iff.mp ht3_raw).2
        change ((boxFreeEnergy (flatDim D_f M_f) a_f b_f fun u ↦ W_fine u (y_b s')) -
            boxFreeEnergy (flatDim D_f M_f) a_f b_f fun u ↦ W_fine u (y_b s)) -
          ((boxFreeEnergy (flatDim D_f M_f) a_f b_f fun u ↦ W_fine u (y_a s')) -
            boxFreeEnergy (flatDim D_f M_f) a_f b_f fun u ↦ W_fine u (y_a s)) ≤ _
        linarith [hup, hlow, ht1, ht2_hi, ht3_hi]
      -- Subdivision `N → ∞` eliminates `(ℓ₁^2 / κ_f) * (1 / N)`
      have hsub_N : ∀ (N : ℕ), 0 < N →
          (F_slice (y_b 1) - F_slice (y_b 0)) - (F_slice (y_a 1) - F_slice (y_a 0)) ≤
            (m_eff + C_fade) + (ℓ₁ ^ 2 / κ_f) * (1 / (N : ℝ)) := by
        intro N hN
        have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        let h := (1 : ℝ) / (N : ℝ)
        have hh_pos : 0 < h := one_div_pos.mpr hNr
        have hNh : (N : ℝ) * h = 1 := mul_one_div_cancel hNr.ne'
        have hk_mem : ∀ k ≤ N, (k : ℝ) * h ∈ Set.Icc (0 : ℝ) 1 := fun k hk ↦ by
          have hkr : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
          exact ⟨mul_nonneg (Nat.cast_nonneg k) hh_pos.le,
            (mul_le_mul_of_nonneg_right hkr hh_pos.le).trans_eq hNh⟩
        have hsum := Finset.sum_le_sum (s := Finset.range N)
          (f := fun k : ℕ ↦
            (F_slice (y_b (((k + 1 : ℕ) : ℝ) * h)) - F_slice (y_b ((k : ℝ) * h))) -
              (F_slice (y_a (((k + 1 : ℕ) : ℝ) * h)) - F_slice (y_a ((k : ℝ) * h))))
          (g := fun _ ↦ (m_eff + C_fade) * h + (ℓ₁ ^ 2 / κ_f) * h ^ 2)
          (fun k hk ↦ by
            have hk_lt : k < N := Finset.mem_range.mp hk
            have hdiff : |(((k + 1 : ℕ) : ℝ) * h) - ((k : ℝ) * h)| = h := by
              rw [Nat.cast_add, Nat.cast_one, show ((k : ℝ) + 1) * h - (k : ℝ) * h = h by ring,
                abs_of_pos hh_pos]
            refine (hstep_sub (hk_mem k hk_lt.le) (hk_mem (k + 1) hk_lt)).trans_eq ?_
            rw [hdiff])
        have htel_b := Finset.sum_range_sub (fun k : ℕ ↦ F_slice (y_b ((k : ℝ) * h))) N
        have htel_a := Finset.sum_range_sub (fun k : ℕ ↦ F_slice (y_a ((k : ℝ) * h))) N
        rw [Finset.sum_sub_distrib, htel_b, htel_a, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul] at hsum
        have h0 : ((0 : ℕ) : ℝ) * h = 0 := by simp
        rw [h0, hNh] at hsum
        refine hsum.trans_eq ?_
        dsimp only [h]
        field_simp [hNr.ne']
      have hsl_eq : y_b 1 = flatLayerSet D_c M_c I (flatLayerSet D_c M_c J y vb) u₂ ∧
          y_b 0 = flatLayerSet D_c M_c I (flatLayerSet D_c M_c J y vb) u₁ ∧
          y_a 1 = flatLayerSet D_c M_c I (flatLayerSet D_c M_c J y va) u₂ ∧
          y_a 0 = flatLayerSet D_c M_c I (flatLayerSet D_c M_c J y va) u₁ := by
        dsimp only [y_a, y_b, y_base_a, y_base_b]
        rw [hu_seg_0, hu_seg_1]
        exact ⟨rfl, rfl, rfl, rfl⟩
      rw [← hsl_eq.1, ← hsl_eq.2.1, ← hsl_eq.2.2.1, ← hsl_eq.2.2.2]
      have hgoal_eq : (m_dir + 2 * L_ker ^ 2 / (ρ_f ^ 2 * Real.sqrt (1 - γ_f ^ 2) * κ_f)) *
          (ρ_f ^ 2) ^ (I - J - 1) * du * dva = m_eff + C_fade := by
        dsimp only [m_eff, C_fade]; ring
      dsimp only [dva] at hgoal_eq
      rw [hgoal_eq]
      refine le_of_not_gt fun hgt ↦ ?_
      set Δ_ex := ((F_slice (y_b 1) - F_slice (y_b 0)) - (F_slice (y_a 1) - F_slice (y_a 0))) -
        (m_eff + C_fade)
      have hΔ_pos : 0 < Δ_ex := sub_pos.mpr hgt
      have he0 : 0 ≤ ℓ₁ ^ 2 / κ_f := div_nonneg (sq_nonneg _) hκ_f.le
      obtain ⟨N, hNbig⟩ := exists_nat_gt ((ℓ₁ ^ 2 / κ_f) / Δ_ex + 1)
      have hq_nn : 0 ≤ (ℓ₁ ^ 2 / κ_f) / Δ_ex := div_nonneg he0 hΔ_pos.le
      have hNr : (0 : ℝ) < (N : ℝ) := by linarith
      have hNpos : 0 < N := by exact_mod_cast hNr
      have hb := hsub_N N hNpos
      have hlt_q : (ℓ₁ ^ 2 / κ_f) / Δ_ex < (N : ℝ) := by linarith
      have h3 := (div_lt_iff₀ hΔ_pos).mp hlt_q
      have h4 : (ℓ₁ ^ 2 / κ_f) * (1 / (N : ℝ)) < Δ_ex := by
        rw [mul_one_div, div_lt_iff₀ hNr, mul_comm Δ_ex (N : ℝ)]; exact h3
      linarith
    have hup := hone_side v₁ v₂ hv₁ hv₂
    have hlow := hone_side v₂ v₁ hv₂ hv₁
    have hsym_v : Real.sqrt (∑ i : Fin (D_c J), (v₁ i - v₂ i) ^ 2) =
        Real.sqrt (∑ i : Fin (D_c J), (v₂ i - v₁ i) ^ 2) := by
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [hsym_v] at hlow
    rw [abs_le]
    exact ⟨by linarith, hup⟩

private lemma half_add_two_eq_pasr {M : ℕ} [NeZero M] (w : ZMod (2 * M)) :
    ((((w + 2).val / 2 : ℕ) : ZMod M)) = (((w.val / 2 : ℕ) : ZMod M)) + 1 := by
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have : NeZero (2 * M) := ⟨by omega⟩
  have hw_lt : w.val < 2 * M := ZMod.val_lt w
  by_cases hlt : w.val + 2 < 2 * M
  · have hw2 : w + 2 = ((w.val + 2 : ℕ) : ZMod (2 * M)) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_ofNat]
    rw [hw2, ZMod.val_natCast_of_lt hlt]
    have hdiv : (w.val + 2) / 2 = w.val / 2 + 1 := by omega
    rw [hdiv, Nat.cast_add, Nat.cast_one]
  · have hdiv_w : w.val / 2 = M - 1 := by omega
    have hrem : (w + 2).val = w.val + 2 - 2 * M := by
      have hw2 : w + 2 = (((w.val + 2 - 2 * M) + 2 * M : ℕ) : ZMod (2 * M)) := by
        have heq : (w.val + 2 - 2 * M) + 2 * M = w.val + 2 := by omega
        rw [heq, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_ofNat]
      rw [hw2, Nat.cast_add, ZMod.natCast_self, add_zero,
        ZMod.val_natCast_of_lt (by omega : w.val + 2 - 2 * M < 2 * M)]
    rw [hrem, hdiv_w]
    have hdiv0 : (w.val + 2 - 2 * M) / 2 = 0 := by omega
    rw [hdiv0, Nat.cast_zero]
    symm
    have hM1 : M - 1 + 1 = M := by omega
    calc ((M - 1 : ℕ) : ZMod M) + 1
        = ((M - 1 + 1 : ℕ) : ZMod M) := by push_cast; ring
      _ = (M : ZMod M) := by rw [hM1]
      _ = 0 := ZMod.natCast_self M

private lemma half_add_two_mul_eq_pasr {M : ℕ} [NeZero M] :
    ∀ (q : ℕ) (w : ZMod (2 * M)),
      ((((w + ((2 * q : ℕ) : ZMod (2 * M))).val / 2 : ℕ) : ZMod M)) =
        (((w.val / 2 : ℕ) : ZMod M)) + (q : ZMod M)
  | 0, w => by simp
  | q + 1, w => by
      have h1 : w + ((2 * (q + 1) : ℕ) : ZMod (2 * M)) =
          (w + ((2 * q : ℕ) : ZMod (2 * M))) + 2 := by push_cast; ring
      rw [h1, half_add_two_eq_pasr, half_add_two_mul_eq_pasr q w]
      push_cast; ring

private lemma torusCoordDist_add_nat_le_pasr {M : ℕ} [NeZero M] (a : ZMod M) (q : ℕ) :
    torusCoordDist M a (a + (q : ZMod M)) ≤ q := by
  unfold torusCoordDist
  have hsub : (a + (q : ZMod M)) - a = (q : ZMod M) := by ring
  rw [min_comm, hsub]
  exact (min_le_left _ _).trans (zmod_val_natCast_le_self q)

private lemma two_mul_torusCoordDist_half_le_pasr {M : ℕ} [NeZero M] (u v : ZMod (2 * M)) :
    2 * torusCoordDist M (((u.val / 2 : ℕ) : ZMod M)) (((v.val / 2 : ℕ) : ZMod M)) ≤
      torusCoordDist (2 * M) u v + 1 := by
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have : NeZero (2 * M) := ⟨by omega⟩
  have hstep : ∀ (a : ZMod (2 * M)) (k : ℕ),
      2 * torusCoordDist M (((a.val / 2 : ℕ) : ZMod M))
        ((((a + (k : ZMod (2 * M))).val / 2 : ℕ) : ZMod M)) ≤ k + 1 := by
    intro a k
    let q := k / 2
    let r := k % 2
    have hk_eq : k = 2 * q + r := (Nat.div_add_mod k 2).symm
    have hr01 : r = 0 ∨ r = 1 := by omega
    rcases hr01 with hr0 | hr1
    · have hk2 : k = 2 * q := by omega
      rw [hk2, half_add_two_mul_eq_pasr q a]
      have hd := torusCoordDist_add_nat_le_pasr (((a.val / 2 : ℕ) : ZMod M)) q
      omega
    · have hk2 : k = 2 * q + 1 := by omega
      let w := a + ((2 * q : ℕ) : ZMod (2 * M))
      have hw1 : a + (k : ZMod (2 * M)) = w + ((1 : ℕ) : ZMod (2 * M)) := by
        dsimp only [w]; rw [hk2]; push_cast; ring
      rw [hw1]
      have htr := torusCoordDist_triangle_pasr (M := M)
        (((a.val / 2 : ℕ) : ZMod M))
        (((w.val / 2 : ℕ) : ZMod M))
        ((((w + ((1 : ℕ) : ZMod (2 * M))).val / 2 : ℕ) : ZMod M))
      have hd1 : torusCoordDist M (((a.val / 2 : ℕ) : ZMod M))
          (((w.val / 2 : ℕ) : ZMod M)) ≤ q := by
        dsimp only [w]
        rw [half_add_two_mul_eq_pasr q a]
        exact torusCoordDist_add_nat_le_pasr _ q
      have hd2 : torusCoordDist M (((w.val / 2 : ℕ) : ZMod M))
          ((((w + ((1 : ℕ) : ZMod (2 * M))).val / 2 : ℕ) : ZMod M)) ≤ 1 := by
        have h1 : torusCoordDist (2 * M) w (w + ((1 : ℕ) : ZMod (2 * M))) ≤ 1 :=
          torusCoordDist_add_nat_le_pasr w 1
        exact (torusCoordDist_half_le w (w + ((1 : ℕ) : ZMod (2 * M)))).trans h1
      omega
  change 2 * torusCoordDist M _ _ ≤ min (u - v).val (v - u).val + 1
  rcases le_total (u - v).val (v - u).val with hle | hle
  · rw [min_eq_left hle]
    have hu : u = v + (((u - v).val : ℕ) : ZMod (2 * M)) := by
      rw [ZMod.natCast_zmod_val]; abel
    conv_lhs => rw [hu, torusCoordDist_symm_pasr M]
    exact hstep v (u - v).val
  · rw [min_eq_right hle]
    have hv : v = u + (((v - u).val : ℕ) : ZMod (2 * M)) := by
      rw [ZMod.natCast_zmod_val]; abel
    conv_lhs => rw [hv]
    exact hstep u (v - u).val

/-- **`PASR3` (`two_mul_siteInfDist_halfSite4D_le_add_one`).**
    Forward halving bound complementing `BCT0`: twice the `ℓ^∞` distance between the coarse halves
    of two sites on `2 * Nc` is at most their fine `ℓ^∞` distance plus `1`. -/
theorem two_mul_siteInfDist_halfSite4D_le_add_one {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (x y : Site4D (fun μ ↦ 2 * Nc μ)) :
    2 * siteInfDist (halfSite4D x) (halfSite4D y) ≤ siteInfDist x y + 1 := by
  have hsup_mul : ∀ (f : Fin 4 → ℕ), 2 * Finset.univ.sup f = Finset.univ.sup (fun μ ↦ 2 * f μ) := by
    intro f
    apply le_antisymm
    · obtain ⟨μ₀, _, hmax⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨0, Finset.mem_univ 0⟩ f
      change 2 * (Finset.univ.sup f) ≤ _
      rw [show Finset.univ.sup f = f μ₀ from hmax]
      exact Finset.le_sup (f := fun μ ↦ 2 * f μ) (Finset.mem_univ μ₀)
    · exact Finset.sup_le fun μ hμ ↦
        Nat.mul_le_mul_left 2 (Finset.le_sup (f := f) hμ)
  unfold siteInfDist
  rw [hsup_mul]
  refine Finset.sup_le fun μ _ ↦ ?_
  have h1 := two_mul_torusCoordDist_half_le_pasr (x μ) (y μ)
  have h2 : torusCoordDist (2 * Nc μ) (x μ) (y μ) ≤
      Finset.univ.sup (fun ν : Fin 4 ↦ torusCoordDist (2 * Nc ν) (x ν) (y ν)) :=
    Finset.le_sup (f := fun ν : Fin 4 ↦ torusCoordDist (2 * Nc ν) (x ν) (y ν)) (Finset.mem_univ μ)
  exact h1.trans (Nat.add_le_add_right h2 1)

private lemma siteInfDist_shiftSite4D_le_one_pasr {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (z : Site4D N) (μ : Fin 4) :
    siteInfDist z (shiftSite4D z μ) ≤ 1 := by
  unfold siteInfDist
  refine Finset.sup_le fun ν _ ↦ ?_
  by_cases hν : ν = μ
  · subst hν
    unfold shiftSite4D
    rw [Function.update_self]
    have h := torusCoordDist_add_nat_le_pasr (z ν) 1
    simpa using h
  · unfold shiftSite4D
    rw [Function.update_of_ne hν, torusCoordDist_self_pasr]
    exact Nat.zero_le 1

/-- **`PASR3` (`latticeDoubledShell_fiveWindow_containment`).**
    On any doubled 4D torus `hNc : ∀ μ, Nc μ = 2 * N₀ μ` with `2 ≤ r_in_c` and `k ≤ M_c`, every
    coarse link `ℓ = (z, μ) : Link4D Nc` whose super-coarse block `fineBlock4D hNc z` lies in
    super-coarse shell `k` of `concentricBlockAnnulus4D z₀ r_in_c M_c` has **both** end-sites `z`
    and `shiftSite4D z μ` strictly inside the `5` consecutive doubled-torus shells
    `{2 * k, 2 * k + 1, 2 * k + 2, 2 * k + 3, 2 * k + 4}` of
    `concentricBlockAnnulus4D (dblSite4D z₀) (2 * r_in_c - 2) (2 * M_c + 4)`. -/
theorem latticeDoubledShell_fiveWindow_containment
    {N₀ Nc : Fin 4 → ℕ} [∀ μ, NeZero (N₀ μ)] [∀ μ, NeZero (Nc μ)]
    (hNc : ∀ μ : Fin 4, Nc μ = 2 * N₀ μ)
    (z₀ : Site4D N₀) {r_in_c M_c k : ℕ} (hr_in : 2 ≤ r_in_c) (hk : k ≤ M_c)
    (ℓ : Link4D Nc)
    (hsh_c : fineBlock4D hNc ℓ.1 ∈ annulusBlockShell4D z₀ r_in_c M_c k) :
    let z_dbl := dblSite4D (Nf := Nc) z₀
    let r_in_f := 2 * r_in_c - 2
    let M_f := 2 * M_c + 4
    (∃ f₁ : ℕ, 2 * k ≤ f₁ ∧ f₁ ≤ 2 * k + 4 ∧
      ℓ.1 ∈ annulusBlockShell4D z_dbl r_in_f M_f f₁) ∧
    (∃ f₂ : ℕ, 2 * k ≤ f₂ ∧ f₂ ≤ 2 * k + 4 ∧
      shiftSite4D ℓ.1 ℓ.2 ∈ annulusBlockShell4D z_dbl r_in_f M_f f₂) := by
  intro z_dbl r_in_f M_f
  have hdc_orig : siteInfDist z₀ (fineBlock4D hNc ℓ.1) = r_in_c + (M_c - k) := by
    unfold annulusBlockShell4D at hsh_c
    rw [ite_pos_pasr hk] at hsh_c
    exact (Finset.mem_filter.mp hsh_c).2
  have hN_eq : Nc = (fun μ ↦ 2 * N₀ μ) := funext hNc
  subst hN_eq
  have hdc_eq : siteInfDist z₀ (fineBlock4D (fun _ ↦ rfl) ℓ.1) = r_in_c + (M_c - k) :=
    hdc_orig
  rw [fineBlock4D_eq_halfSite4D ℓ.1] at hdc_eq
  have hdbl_half : halfSite4D z_dbl = z₀ := halfSite4D_dblSite4D z₀
  have hup1 : siteInfDist z_dbl ℓ.1 ≤ 2 * (r_in_c + (M_c - k)) + 1 := by
    have h := siteInfDist_le_two_mul_halfSite4D_add_one z_dbl ℓ.1
    rwa [hdbl_half, hdc_eq] at h
  have hlow1 : 2 * (r_in_c + (M_c - k)) ≤ siteInfDist z_dbl ℓ.1 + 1 := by
    have h := two_mul_siteInfDist_halfSite4D_le_add_one z_dbl ℓ.1
    rwa [hdbl_half, hdc_eq] at h
  have hsh_step : siteInfDist ℓ.1 (shiftSite4D ℓ.1 ℓ.2) ≤ 1 :=
    siteInfDist_shiftSite4D_le_one_pasr ℓ.1 ℓ.2
  have hup2 : siteInfDist z_dbl (shiftSite4D ℓ.1 ℓ.2) ≤ 2 * (r_in_c + (M_c - k)) + 2 := by
    have htr := siteInfDist_triangle z_dbl ℓ.1 (shiftSite4D ℓ.1 ℓ.2)
    omega
  have hlow2 : 2 * (r_in_c + (M_c - k)) ≤ siteInfDist z_dbl (shiftSite4D ℓ.1 ℓ.2) + 2 := by
    have htr := siteInfDist_triangle z_dbl (shiftSite4D ℓ.1 ℓ.2) ℓ.1
    rw [siteInfDist_symm (shiftSite4D ℓ.1 ℓ.2) ℓ.1] at htr
    omega
  refine ⟨⟨(r_in_f + M_f) - siteInfDist z_dbl ℓ.1, by dsimp [r_in_f, M_f]; omega,
      by dsimp [r_in_f, M_f]; omega, ?_⟩,
    ⟨(r_in_f + M_f) - siteInfDist z_dbl (shiftSite4D ℓ.1 ℓ.2), by dsimp [r_in_f, M_f]; omega,
      by dsimp [r_in_f, M_f]; omega, ?_⟩⟩
  · unfold annulusBlockShell4D
    rw [ite_pos_pasr (by dsimp [r_in_f, M_f]; omega)]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [r_in_f, M_f]; omega
  · unfold annulusBlockShell4D
    rw [ite_pos_pasr (by dsimp [r_in_f, M_f]; omega)]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [r_in_f, M_f]; omega

/-- Lifts a regional super-coarse Lie-chart vector `y_c` on `N₀ ← Nc` into `Link4D Nc → G` so that
    `carrierOnto L (coarseChartGroupField4D ... y_c ℓ)` equals `blockFibreGroupField L N₀ Nc ...`
    identically across all 20 compact simple Lie families. -/
def coarseChartGroupField4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {N₀ Nc : Fin 4 → ℕ} [∀ μ, NeZero (N₀ μ)] [∀ μ, NeZero (Nc μ)]
    (hNc : ∀ μ : Fin 4, Nc μ = 2 * N₀ μ)
    (Λ_c : Finset (Site4D N₀))
    (W_bg_c : NonTreeIn4D N₀ Nc hNc Λ_c → G)
    (W_out_c : NonTreeOut4D N₀ Nc hNc Λ_c → G)
    (y_c : Fin (regBlockFibreDim L hNc Λ_c) → ℝ) : Link4D Nc → G := fun ℓ ↦
  Function.surjInv (surjective_carrierOnto L)
    (blockFibreGroupField L N₀ Nc
      (nonTreeBgToGroupField L (patchNonTree hNc Λ_c W_bg_c W_out_c))
      (embedRegChartVec L hNc Λ_c y_c) ℓ)

private lemma carrierOnto_coarseChartGroupField4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {N₀ Nc : Fin 4 → ℕ} [∀ μ, NeZero (N₀ μ)] [∀ μ, NeZero (Nc μ)]
    (hNc : ∀ μ : Fin 4, Nc μ = 2 * N₀ μ)
    (Λ_c : Finset (Site4D N₀))
    (W_bg_c : NonTreeIn4D N₀ Nc hNc Λ_c → G)
    (W_out_c : NonTreeOut4D N₀ Nc hNc Λ_c → G)
    (y_c : Fin (regBlockFibreDim L hNc Λ_c) → ℝ) :
    (fun ℓ ↦ carrierOnto L (coarseChartGroupField4D L hNc Λ_c W_bg_c W_out_c y_c ℓ)) =
      blockFibreGroupField L N₀ Nc
        (nonTreeBgToGroupField L (patchNonTree hNc Λ_c W_bg_c W_out_c))
        (embedRegChartVec L hNc Λ_c y_c) := by
  funext ℓ
  exact Function.surjInv_eq (surjective_carrierOnto L) _

private lemma abs_re_trace_mul_le_frob_mul_pasr {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    |(Matrix.trace (A * B)).re| ≤ frobNorm A * frobNorm B := by
  have heq : (Matrix.trace (A * B)).re = frobInner Aᴴ B := by
    unfold frobInner; rw [Matrix.conjTranspose_conjTranspose]
  rw [heq, ← frobNorm_conjTranspose A]
  by_cases hA0 : Aᴴ = 0
  · rw [hA0, frobNorm_zero, zero_mul]; unfold frobInner; simp
  · have hAp : 0 < frobNorm (Aᴴ) := frobNorm_pos_iff.mpr hA0
    let t : ℝ := frobInner (Aᴴ) B / frobNorm (Aᴴ) ^ 2
    have hnn : 0 ≤ frobInner (B - t • Aᴴ) (B - t • Aᴴ) := by
      rw [frobInner_self_eq_frobNorm_sq]; positivity
    rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
      frobInner_smul_left, frobInner_smul_left, frobInner_smul_right, frobInner_smul_right,
      frobInner_symm B (Aᴴ), frobInner_self_eq_frobNorm_sq,
      frobInner_self_eq_frobNorm_sq] at hnn
    have hsimp : frobNorm B ^ 2 - t * frobInner (Aᴴ) B -
          (t * frobInner (Aᴴ) B - t * (t * frobNorm (Aᴴ) ^ 2)) =
        frobNorm B ^ 2 - (frobInner (Aᴴ) B) ^ 2 / frobNorm (Aᴴ) ^ 2 := by
      dsimp [t]; field_simp [hAp.ne']; ring
    rw [hsimp] at hnn
    have hmul := mul_nonneg hnn (sq_nonneg (frobNorm (Aᴴ)))
    have hdiv : (frobNorm B ^ 2 - (frobInner (Aᴴ) B) ^ 2 / frobNorm (Aᴴ) ^ 2) *
          frobNorm (Aᴴ) ^ 2 =
        (frobNorm (Aᴴ) * frobNorm B) ^ 2 - (frobInner (Aᴴ) B) ^ 2 := by
      field_simp [hAp.ne']
    rw [hdiv] at hmul
    have hsq : |frobInner (Aᴴ) B| ^ 2 ≤ (frobNorm (Aᴴ) * frobNorm B) ^ 2 := by
      rw [sq_abs]; linarith
    have habs := sq_le_sq.mp hsq
    rwa [abs_abs, abs_of_nonneg (mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _))] at habs

/-- **`PASR3` (`stapledLinkKer_negLog_fineCoarse_mixedDiff_le`).**
    Exact partition-function cancellation in the fine-coarse mixed second difference of
    `-Real.log (stapledLinkKer ...)`: because `stapledLinkNorm` is independent of the coarse link
    variable `v`, `(-log K(U, v')) - (-log K(U, v)) = -(stapledLinkAct U v' - stapledLinkAct U v)`
    identically, yielding the strictly linear-in-`|a|` bilinear bound
    `|a| * (6 * δ₁ + 4 * δ₂) * frobNorm (v'.1.1 - v.1.1)` unconditionally for all `a ∈ ℝ`,
    `U, U'`, and `v, v'` with zero alignment premise and zero exponential factor. -/
theorem stapledLinkKer_negLog_fineCoarse_mixedDiff_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (a : ℝ) (ℓ : Link4D Nc)
    {U' U : Link4D Nf → carrierRange L} {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (h1 : ∀ e : Link4D Nf, fineBlock4D hNf e.1 = ℓ.1 →
      frobNorm ((U' e).1.1 - (U e).1.1) ≤ δ₁)
    (h2 : ∀ e : Link4D Nf, fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2 →
      frobNorm ((U' e).1.1 - (U e).1.1) ≤ δ₂)
    (v' v : carrierRange L) :
    let K := fun (Uf : Link4D Nf → carrierRange L) (vc : carrierRange L) ↦
      -Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a Uf ℓ vc)
    |((K U' v' - K U' v) - (K U v' - K U v))| ≤
      |a| * (6 * δ₁ + 4 * δ₂) * frobNorm (v'.1.1 - v.1.1) := by
  intro K
  have hs_c : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  have hcancel_Z : ∀ Uf : Link4D Nf → carrierRange L,
      K Uf v' - K Uf v =
        -(stapledLinkAct (matrixPlaq L) a Uf ℓ v' -
          stapledLinkAct (matrixPlaq L) a Uf ℓ v) := fun Uf ↦ by
    dsimp only [K]
    unfold stapledLinkKer
    rw [Real.log_div (Real.exp_pos _).ne' (stapledLinkNorm_pos (carrierRange L) hs_c a Uf ℓ).ne',
      Real.log_div (Real.exp_pos _).ne' (stapledLinkNorm_pos (carrierRange L) hs_c a Uf ℓ).ne',
      Real.log_exp, Real.log_exp]
    ring
  rw [hcancel_Z U', hcancel_Z U]
  have hpt : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      |((matrixPlaq L ((stapledPathHolonomy U' ℓ η σ)⁻¹ * v') -
            matrixPlaq L ((stapledPathHolonomy U' ℓ η σ)⁻¹ * v)) -
          (matrixPlaq L ((stapledPathHolonomy U ℓ η σ)⁻¹ * v') -
            matrixPlaq L ((stapledPathHolonomy U ℓ η σ)⁻¹ * v)))| ≤
        (6 * δ₁ + 4 * δ₂) * frobNorm (v'.1.1 - v.1.1) := by
    intro η hη σ
    unfold matrixPlaq charPlaq carrierRangeRep ContUnitaryRep.char
    dsimp only
    rw [← Complex.sub_re, ← Complex.sub_re, ← Complex.sub_re,
      ← Matrix.trace_sub, ← Matrix.trace_sub, ← Matrix.trace_sub]
    have hprod : ((((stapledPathHolonomy U' ℓ η σ)⁻¹ * v').1.1 -
          ((stapledPathHolonomy U' ℓ η σ)⁻¹ * v).1.1) -
        (((stapledPathHolonomy U ℓ η σ)⁻¹ * v').1.1 -
          ((stapledPathHolonomy U ℓ η σ)⁻¹ * v).1.1)) =
        (((stapledPathHolonomy U' ℓ η σ)⁻¹).1.1 - ((stapledPathHolonomy U ℓ η σ)⁻¹).1.1) *
          (v'.1.1 - v.1.1) := by
      change ((stapledPathHolonomy U' ℓ η σ)⁻¹.1.1 * v'.1.1 -
          (stapledPathHolonomy U' ℓ η σ)⁻¹.1.1 * v.1.1) -
        ((stapledPathHolonomy U ℓ η σ)⁻¹.1.1 * v'.1.1 -
          (stapledPathHolonomy U ℓ η σ)⁻¹.1.1 * v.1.1) = _
      noncomm_ring
    rw [hprod]
    refine (abs_re_trace_mul_le_frob_mul_pasr _ _).trans ?_
    have hinv : frobNorm (((stapledPathHolonomy U' ℓ η σ)⁻¹).1.1 -
        ((stapledPathHolonomy U ℓ η σ)⁻¹).1.1) =
        frobNorm ((stapledPathHolonomy U' ℓ η σ).1.1 -
          (stapledPathHolonomy U ℓ η σ).1.1) := by
      change frobNorm ((stapledPathHolonomy U' ℓ η σ).1.1ᴴ -
        (stapledPathHolonomy U ℓ η σ).1.1ᴴ) = _
      rw [← Matrix.conjTranspose_sub, frobNorm_conjTranspose]
    rw [hinv]
    exact mul_le_mul_of_nonneg_right
      (stapledPathHolonomy_frob_diff_le_pasr L hNf ℓ hδ₁ hδ₂ h1 h2 hη σ)
      (frobNorm_nonneg _)
  have h192 : (∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), (1 : ℝ)) = 192 := by
    have h8 : ∀ μ_ℓ : Fin 4, (faceOffsets4D μ_ℓ).card = 8 := by
      intro μ_ℓ; fin_cases μ_ℓ <;> decide
    have h24 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
    simp [Finset.sum_const, h8 ℓ.2, h24]; norm_num
  simp_rw [stapledLinkAct_def]
  have halg : (-(a / 192 * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          matrixPlaq L ((stapledPathHolonomy U' ℓ η σ)⁻¹ * v') -
        a / 192 * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          matrixPlaq L ((stapledPathHolonomy U' ℓ η σ)⁻¹ * v))) -
      (-(a / 192 * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          matrixPlaq L ((stapledPathHolonomy U ℓ η σ)⁻¹ * v') -
        a / 192 * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          matrixPlaq L ((stapledPathHolonomy U ℓ η σ)⁻¹ * v))) =
      -(a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        ((matrixPlaq L ((stapledPathHolonomy U' ℓ η σ)⁻¹ * v') -
            matrixPlaq L ((stapledPathHolonomy U' ℓ η σ)⁻¹ * v)) -
          (matrixPlaq L ((stapledPathHolonomy U ℓ η σ)⁻¹ * v') -
            matrixPlaq L ((stapledPathHolonomy U ℓ η σ)⁻¹ * v))) := by
    simp only [Finset.sum_sub_distrib]; ring
  rw [halg, abs_mul, abs_neg, abs_div, show |(192 : ℝ)| = 192 by norm_num]
  have hsum_le : |∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        ((matrixPlaq L ((stapledPathHolonomy U' ℓ η σ)⁻¹ * v') -
            matrixPlaq L ((stapledPathHolonomy U' ℓ η σ)⁻¹ * v)) -
          (matrixPlaq L ((stapledPathHolonomy U ℓ η σ)⁻¹ * v') -
            matrixPlaq L ((stapledPathHolonomy U ℓ η σ)⁻¹ * v)))| ≤
      192 * ((6 * δ₁ + 4 * δ₂) * frobNorm (v'.1.1 - v.1.1)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun η hη ↦
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun σ _ ↦ hpt η hη σ)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h192 ⊢
    have h192' : (#(faceOffsets4D ℓ.2) : ℝ) * (Fintype.card (Equiv.Perm (Fin 4)) : ℝ) = 192 := by
      linarith [h192]
    rw [← mul_assoc, h192']
  have hm : (|a| / 192) * |∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        ((matrixPlaq L ((stapledPathHolonomy U' ℓ η σ)⁻¹ * v') -
            matrixPlaq L ((stapledPathHolonomy U' ℓ η σ)⁻¹ * v)) -
          (matrixPlaq L ((stapledPathHolonomy U ℓ η σ)⁻¹ * v') -
            matrixPlaq L ((stapledPathHolonomy U ℓ η σ)⁻¹ * v)))| ≤
      (|a| / 192) * (192 * ((6 * δ₁ + 4 * δ₂) * frobNorm (v'.1.1 - v.1.1))) :=
    mul_le_mul_of_nonneg_left hsum_le (div_nonneg (abs_nonneg a) (by norm_num))
  linarith

private lemma puncturedFlatVec_reads_layerProj_pasr
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in M : ℕ) (H : Finset (Site4D Nc))
    (z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in M H) M) → ℝ)
    {k : ℕ} (hk : k ≤ M)
    (u : NonTreeIn4D Nc Nf hNf (puncturedShell4D z₀ r_in M H k)) :
    coordBlockSlice (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H)
        (fun i ↦ z (puncturedChartEquivFlatDim L hNf z₀ r_in M H i)))
      (nonTreeIndexEquiv Nc Nf u.1) =
    coordBlockSlice (flatLayerProj (puncturedShellDim4D L hNf z₀ r_in M H) M k z)
      (regNonTreeIndexEquiv hNf (puncturedShell4D z₀ r_in M H k) u) := by
  have hout_u : fineBlock4D hNf u.1.1.1 ∈ puncturedOuterShells4D z₀ r_in M H M := by
    refine Finset.mem_sdiff.mpr ⟨?_, (Finset.mem_sdiff.mp u.2).2⟩
    simp only [annulusOuterShells4D]
    exact Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), (Finset.mem_sdiff.mp u.2).1⟩
  have hmem_u : fineBlock4D hNf u.1.1.1 ∈ puncturedAnnulus4D z₀ r_in M H := by
    rw [← puncturedOuterShells4D_top z₀ r_in M H]; exact hout_u
  rw [coordBlockSlice_embedRegChartVec_in L hNf (puncturedAnnulus4D z₀ r_in M H) _ u.1 hmem_u]
  funext r
  rw [coordBlockSlice_annulusCoordPair_pasr, coordBlockSlice_annulusCoordPair_pasr]
  have hkey := puncturedOuterPairEquiv_reads_flatLayerProj L hNf z₀ r_in M H M z k hk
    u.1 u.2 hout_u r
  have hpair : puncturedChartEquivFlatDim L hNf z₀ r_in M H
      (annulusCoordPairEquiv4D L hNf (puncturedAnnulus4D z₀ r_in M H) (⟨u.1, hmem_u⟩, r)) =
      puncturedOuterPairToFlatEquiv L hNf z₀ r_in M H M (⟨u.1, hout_u⟩, r) := by
    dsimp [puncturedChartEquivFlatDim]
    rw [(annulusCoordPairEquiv4D L hNf (puncturedAnnulus4D z₀ r_in M H)).symm_apply_apply]
    rfl
  rw [hpair, hkey]

/-- **`PASR3` (`regStapledFineSlice_coarse_expLayerCross`).**
    Feeds the regional lattice fine-slice negative log-density `regStapledChartNegLogDensity` on
    `Λ_f = puncturedAnnulus4D (dblSite4D z₀) (2 * r_in_c - 2) (2 * M_c + 4) H_f` over super-coarse
    ring group `Λ_c = puncturedAnnulus4D z₀ r_in_c M_c H_c` (`2 ≤ r_in_c`, arbitrary frozen holes
    `H_f` and `H_c`) directly into `fiveShellWindow_integratedFineSlice_coarse_expLayerCross`
    (with exact `m_dir = 0` and partition-function-cancelled `L_ker = 60 * |a|`), proving that the
    integrated fine-slice free energy satisfies `ExpLayerCrossLipOn` on the super-coarse shells
    with geometric rate `ρ_f ^ 2 < 1`. -/
theorem regStapledFineSlice_coarse_expLayerCross
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {N₀ Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (N₀ μ)] [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNc : ∀ μ : Fin 4, Nc μ = 2 * N₀ μ)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D N₀) {r_in_c M_c : ℕ} (hr_in : 2 ≤ r_in_c)
    (H_c : Finset (Site4D N₀)) (H_f : Finset (Site4D Nc))
    {a β_f r_sf r_sc κ_f ℓ_f γ_f : ℝ}
    (hrsf_pos : 0 < r_sf)
    (hrsf_10 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 10)
    (hrsc_10 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sc ≤ 1 / 10)
    (hκ_f : 0 < κ_f) (hℓ_f : 0 ≤ ℓ_f) (hγ0 : 0 ≤ γ_f) (hγ1 : γ_f < 1)
    (W_bg_f : NonTreeIn4D Nc Nf hNf
      (puncturedAnnulus4D (dblSite4D (Nf := Nc) z₀) (2 * r_in_c - 2) (2 * M_c + 4) H_f) → G)
    (W_out_f : NonTreeOut4D Nc Nf hNf
      (puncturedAnnulus4D (dblSite4D (Nf := Nc) z₀) (2 * r_in_c - 2) (2 * M_c + 4) H_f) → G)
    (W_bg_c : NonTreeIn4D N₀ Nc hNc (puncturedAnnulus4D z₀ r_in_c M_c H_c) → G)
    (W_out_c : NonTreeOut4D N₀ Nc hNc (puncturedAnnulus4D z₀ r_in_c M_c H_c) → G)
    (hWf_sc :
      let Λ_f := puncturedAnnulus4D (dblSite4D (Nf := Nc) z₀) (2 * r_in_c - 2) (2 * M_c + 4) H_f
      let Λ_c := puncturedAnnulus4D z₀ r_in_c M_c H_c
      let D_f := puncturedShellDim4D L hNf (dblSite4D (Nf := Nc) z₀) (2 * r_in_c - 2)
        (2 * M_c + 4) H_f
      let D_c := puncturedShellDim4D L hNc z₀ r_in_c M_c H_c
      let e_f := puncturedChartEquivFlatDim L hNf (dblSite4D (Nf := Nc) z₀) (2 * r_in_c - 2)
        (2 * M_c + 4) H_f
      let e_c := puncturedChartEquivFlatDim L hNc z₀ r_in_c M_c H_c
      ∀ y : Fin (flatDim D_c M_c) → ℝ, (∀ idx, y idx ∈ Set.Icc (-r_sc) r_sc) →
        MidConvexOn (flatDim D_f (2 * M_c + 4)) (-r_sf) r_sf
          (fun u ↦ regStapledChartNegLogDensity L hNf Λ_f a β_f W_bg_f W_out_f
            (coarseChartGroupField4D L hNc Λ_c W_bg_c W_out_c (fun i ↦ y (e_c i)))
            (fun i ↦ u (e_f i))) κ_f)
    (hWf_X :
      let Λ_f := puncturedAnnulus4D (dblSite4D (Nf := Nc) z₀) (2 * r_in_c - 2) (2 * M_c + 4) H_f
      let Λ_c := puncturedAnnulus4D z₀ r_in_c M_c H_c
      let D_f := puncturedShellDim4D L hNf (dblSite4D (Nf := Nc) z₀) (2 * r_in_c - 2)
        (2 * M_c + 4) H_f
      let D_c := puncturedShellDim4D L hNc z₀ r_in_c M_c H_c
      let e_f := puncturedChartEquivFlatDim L hNf (dblSite4D (Nf := Nc) z₀) (2 * r_in_c - 2)
        (2 * M_c + 4) H_f
      let e_c := puncturedChartEquivFlatDim L hNc z₀ r_in_c M_c H_c
      ∀ y : Fin (flatDim D_c M_c) → ℝ, (∀ idx, y idx ∈ Set.Icc (-r_sc) r_sc) →
        ExpLayerCrossLipOn D_f (-r_sf) r_sf ℓ_f γ_f (2 * M_c + 4)
          (fun u ↦ regStapledChartNegLogDensity L hNf Λ_f a β_f W_bg_f W_out_f
            (coarseChartGroupField4D L hNc Λ_c W_bg_c W_out_c (fun i ↦ y (e_c i)))
            (fun i ↦ u (e_f i)))) :
    let Λ_f := puncturedAnnulus4D (dblSite4D (Nf := Nc) z₀) (2 * r_in_c - 2) (2 * M_c + 4) H_f
    let Λ_c := puncturedAnnulus4D z₀ r_in_c M_c H_c
    let D_f := puncturedShellDim4D L hNf (dblSite4D (Nf := Nc) z₀) (2 * r_in_c - 2)
      (2 * M_c + 4) H_f
    let D_c := puncturedShellDim4D L hNc z₀ r_in_c M_c H_c
    let e_f := puncturedChartEquivFlatDim L hNf (dblSite4D (Nf := Nc) z₀) (2 * r_in_c - 2)
      (2 * M_c + 4) H_f
    let e_c := puncturedChartEquivFlatDim L hNc z₀ r_in_c M_c H_c
    let N_st := expLayerMacroStep ((ℓ_f / (1 - γ_f ^ 2)) / κ_f) γ_f
    let ρ_f := (1 / 2 : ℝ) ^ (1 / (N_st : ℝ))
    let F_slice : (Fin (flatDim D_c M_c) → ℝ) → ℝ := fun y ↦
      boxFreeEnergy (flatDim D_f (2 * M_c + 4)) (-r_sf) r_sf
        (fun u ↦ regStapledChartNegLogDensity L hNf Λ_f a β_f W_bg_f W_out_f
          (coarseChartGroupField4D L hNc Λ_c W_bg_c W_out_c (fun i ↦ y (e_c i)))
          (fun i ↦ u (e_f i)))
    0 < ρ_f ^ 2 ∧ ρ_f ^ 2 < 1 ∧
    Continuous F_slice ∧
    ExpLayerCrossLipOn D_c (-r_sc) r_sc
      (2 * (60 * |a|) ^ 2 / (ρ_f ^ 2 * Real.sqrt (1 - γ_f ^ 2) * κ_f))
      (ρ_f ^ 2) M_c F_slice := by
  intro Λ_f Λ_c D_f D_c e_f e_c N_st ρ_f F_slice
  let Hc := carrierRange L
  let hCl := isClosed_carrierRange L
  let M_f := 2 * M_c + 4
  let z_dbl := dblSite4D (Nf := Nc) z₀
  let r_in_f := 2 * r_in_c - 2
  have hs_c : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  let V_bg_f := nonTreeBgToGroupField L (patchNonTree hNf Λ_f W_bg_f W_out_f)
  let V_bg_c := nonTreeBgToGroupField L (patchNonTree hNc Λ_c W_bg_c W_out_c)
  let Uf_of : (Fin (flatDim D_f M_f) → ℝ) → Link4D Nf → Hc := fun u ↦
    blockFibreGroupField L Nc Nf V_bg_f (embedRegChartVec L hNf Λ_f (fun i ↦ u (e_f i)))
  let Vc_of : (Fin (flatDim D_c M_c) → ℝ) → Link4D Nc → Hc := fun y ↦
    blockFibreGroupField L N₀ Nc V_bg_c (embedRegChartVec L hNc Λ_c (fun i ↦ y (e_c i)))
  let W_fine : (Fin (flatDim D_f M_f) → ℝ) → (Fin (flatDim D_c M_c) → ℝ) → ℝ := fun u y ↦
    regStapledChartNegLogDensity L hNf Λ_f a β_f W_bg_f W_out_f
      (coarseChartGroupField4D L hNc Λ_c W_bg_c W_out_c (fun i ↦ y (e_c i)))
      (fun i ↦ u (e_f i))
  have hWfine_diff_y : ∀ (u : Fin (flatDim D_f M_f) → ℝ) (y' y : Fin (flatDim D_c M_c) → ℝ),
      W_fine u y' - W_fine u y =
        ∑ ℓ : Link4D Nc,
          ((-Real.log (stapledLinkKer Hc (matrixPlaq L) a (Uf_of u) ℓ (Vc_of y' ℓ))) -
            (-Real.log (stapledLinkKer Hc (matrixPlaq L) a (Uf_of u) ℓ (Vc_of y ℓ)))) := by
    intro u y' y
    dsimp only [W_fine]
    unfold regStapledChartNegLogDensity stapledChartNegLogDensity
    rw [carrierOnto_coarseChartGroupField4D, carrierOnto_coarseChartGroupField4D]
    dsimp only [Uf_of, Vc_of, V_bg_f, V_bg_c]
    unfold stapledBlockKer
    rw [Real.log_prod fun ℓ _ ↦ (stapledLinkKer_pos Hc hs_c a (Uf_of u) ℓ (Vc_of y' ℓ)).ne',
      Real.log_prod fun ℓ _ ↦ (stapledLinkKer_pos Hc hs_c a (Uf_of u) ℓ (Vc_of y ℓ)).ne']
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  -- 1. Joint continuity of `W_fine`
  have hWf_c : Continuous fun p : (Fin (flatDim D_f M_f) → ℝ) × (Fin (flatDim D_c M_c) → ℝ) ↦
      W_fine p.1 p.2 := by
    have hbf_f : Continuous (blockFibreGroupField L Nc Nf V_bg_f) := by
      refine continuous_pi fun e ↦ ?_
      unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · simp_rw [dite_pos_pasr he]
        exact continuous_const.mul ((continuous_expEucl Hc hCl).comp
          ((EuclideanSpace.equiv (Fin (blockFibreLieDim L)) ℝ).symm.continuous.comp
            (continuous_pi fun _ ↦ continuous_apply _)))
      · simp_rw [dite_neg_pasr he]; exact continuous_const
    have hgrp_f_c : Continuous Uf_of :=
      hbf_f.comp ((embedRegChartVec_laws L hNf Λ_f).1.comp
        (continuous_pi fun i : Fin (regBlockFibreDim L hNf Λ_f) ↦
          (continuous_apply (e_f i) : Continuous fun u : Fin (flatDim D_f M_f) → ℝ ↦ u (e_f i))))
    have hbf_c : Continuous (blockFibreGroupField L N₀ Nc V_bg_c) := by
      refine continuous_pi fun ℓ ↦ ?_
      unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
      by_cases hℓ : ℓ ∉ treeLinkFinset (Nc := N₀) (Nf := Nc)
      · simp_rw [dite_pos_pasr hℓ]
        exact continuous_const.mul ((continuous_expEucl Hc hCl).comp
          ((EuclideanSpace.equiv (Fin (blockFibreLieDim L)) ℝ).symm.continuous.comp
            (continuous_pi fun _ ↦ continuous_apply _)))
      · simp_rw [dite_neg_pasr hℓ]; exact continuous_const
    have hgrp_c_c : Continuous Vc_of :=
      hbf_c.comp ((embedRegChartVec_laws L hNc Λ_c).1.comp
        (continuous_pi fun i : Fin (regBlockFibreDim L hNc Λ_c) ↦
          (continuous_apply (e_c i) : Continuous fun y : Fin (flatDim D_c M_c) → ℝ ↦ y (e_c i))))
    have heq_w : (fun p : (Fin (flatDim D_f M_f) → ℝ) × (Fin (flatDim D_c M_c) → ℝ) ↦
          W_fine p.1 p.2) =
        fun p ↦
          (-wilsonAction4D (matrixPlaq L) β_f (Uf_of p.1)) -
          (∑ ℓ : Link4D Nc, Real.log (stapledLinkKer Hc (matrixPlaq L) a (Uf_of p.1) ℓ
            (Vc_of p.2 ℓ))) -
          ∑ k : Fin (Fintype.card (NonTreeLink4D Nc Nf)),
            Real.log (max ((1 / 2 : ℝ) ^ (blockFibreLieDim L))
              (haarExpJacobian (chartToLie Hc hCl (WithLp.toLp 2
                (coordBlockSlice (embedRegChartVec L hNf Λ_f (fun i ↦ p.1 (e_f i))) k))))) := by
      funext p
      dsimp only [W_fine]
      unfold regStapledChartNegLogDensity stapledChartNegLogDensity
      rw [carrierOnto_coarseChartGroupField4D]
      dsimp only [Uf_of, Vc_of, V_bg_f, V_bg_c]
      unfold stapledBlockKer
      rw [Real.log_prod fun ℓ _ ↦ (stapledLinkKer_pos Hc hs_c a (Uf_of p.1) ℓ (Vc_of p.2 ℓ)).ne']
    rw [heq_w]
    have hU1 : Continuous fun p :
        (Fin (flatDim D_f M_f) → ℝ) × (Fin (flatDim D_c M_c) → ℝ) ↦ Uf_of p.1 :=
      hgrp_f_c.comp continuous_fst
    have hV2 : Continuous fun p :
        (Fin (flatDim D_f M_f) → ℝ) × (Fin (flatDim D_c M_c) → ℝ) ↦ Vc_of p.2 :=
      hgrp_c_c.comp continuous_snd
    have hw_c : Continuous fun p : (Fin (flatDim D_f M_f) → ℝ) × (Fin (flatDim D_c M_c) → ℝ) ↦
        -wilsonAction4D (matrixPlaq L) β_f (Uf_of p.1) := by
      unfold wilsonAction4D
      exact (continuous_const.mul (continuous_finsetSum _ fun q _ ↦
        hs_c.comp ((continuous_plaquetteHolonomy4D Hc q).comp hU1))).neg
    have hk_c : Continuous fun p : (Fin (flatDim D_f M_f) → ℝ) × (Fin (flatDim D_c M_c) → ℝ) ↦
        ∑ ℓ : Link4D Nc, Real.log (stapledLinkKer Hc (matrixPlaq L) a (Uf_of p.1) ℓ
          (Vc_of p.2 ℓ)) := by
      refine continuous_finsetSum _ fun ℓ _ ↦ ?_
      have hact_c : Continuous fun p :
          (Fin (flatDim D_f M_f) → ℝ) × (Fin (flatDim D_c M_c) → ℝ) ↦
          stapledLinkAct (matrixPlaq L) a (Uf_of p.1) ℓ (Vc_of p.2 ℓ) := by
        simp_rw [stapledLinkAct_def]
        exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
          continuous_finsetSum _ fun σ _ ↦
            hs_c.comp (((continuous_stapledPathHolonomy_pasr ℓ η σ).comp hU1).inv.mul
              ((continuous_apply ℓ).comp hV2)))
      have hnorm_c := (continuous_stapledLinkNorm Hc Nf Nc hs_c a ℓ).comp hU1
      unfold stapledLinkKer
      exact ((Real.continuous_exp.comp hact_c).div hnorm_c fun p ↦
        (stapledLinkNorm_pos Hc hs_c a (Uf_of p.1) ℓ).ne').log fun p ↦
        (stapledLinkKer_pos Hc hs_c a (Uf_of p.1) ℓ (Vc_of p.2 ℓ)).ne'
    have hj_c : Continuous fun p : (Fin (flatDim D_f M_f) → ℝ) × (Fin (flatDim D_c M_c) → ℝ) ↦
        ∑ k : Fin (Fintype.card (NonTreeLink4D Nc Nf)),
          Real.log (max ((1 / 2 : ℝ) ^ (blockFibreLieDim L))
            (haarExpJacobian (chartToLie Hc hCl (WithLp.toLp 2
              (coordBlockSlice (embedRegChartVec L hNf Λ_f (fun i ↦ p.1 (e_f i))) k))))) := by
      refine continuous_finsetSum _ fun k _ ↦ ?_
      have hsl_c : Continuous fun p :
          (Fin (flatDim D_f M_f) → ℝ) × (Fin (flatDim D_c M_c) → ℝ) ↦
          WithLp.toLp 2
            (coordBlockSlice (embedRegChartVec L hNf Λ_f (fun i ↦ p.1 (e_f i))) k) :=
        (EuclideanSpace.equiv (Fin (blockFibreLieDim L)) ℝ).symm.continuous.comp
          (continuous_pi fun r ↦ (continuous_apply _).comp
            ((embedRegChartVec_laws L hNf Λ_f).1.comp
              ((continuous_pi fun i ↦ continuous_apply (e_f i)).comp continuous_fst)))
      exact (continuous_const.max ((continuous_jacEucl Hc hCl).comp hsl_c)).log fun _ ↦
        ne_of_gt (lt_of_lt_of_le (pow_pos (by norm_num) _) (le_max_left _ _))
    exact (hw_c.sub hk_c).sub hj_c
  -- Helper characterizing `Vc_of` when a single super-coarse shell `k` is updated
  have hVc_off_shell : ∀ {k : ℕ} (hk : k ≤ M_c) (y : Fin (flatDim D_c M_c) → ℝ)
      (v : Fin (D_c k) → ℝ) (ℓ : Link4D Nc),
      fineBlock4D hNc ℓ.1 ∉ puncturedShell4D z₀ r_in_c M_c H_c k →
      Vc_of (flatLayerSet D_c M_c k y v) ℓ = Vc_of y ℓ := by
    intro k hk y v ℓ hnot
    dsimp only [Vc_of]
    unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases hnt : ℓ ∉ treeLinkFinset (Nc := N₀) (Nf := Nc)
    · rw [dite_pos_pasr hnt, dite_pos_pasr hnt]
      by_cases hmem_c : fineBlock4D hNc ℓ.1 ∈ Λ_c
      · have hout_c : fineBlock4D hNc ℓ.1 ∈ puncturedOuterShells4D z₀ r_in_c M_c H_c M_c :=
          (puncturedOuterShells4D_top z₀ r_in_c M_c H_c) ▸ hmem_c
        obtain ⟨k', hk'_mem, hsh'⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hout_c).1
        have hk'_le : k' ≤ M_c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk'_mem)
        have hsh_p' : fineBlock4D hNc ℓ.1 ∈ puncturedShell4D z₀ r_in_c M_c H_c k' :=
          Finset.mem_sdiff.mpr ⟨hsh', (Finset.mem_sdiff.mp hout_c).2⟩
        have hne : k' ≠ k := fun heq ↦ hnot (heq ▸ hsh_p')
        rw [puncturedFlatVec_reads_layerProj_pasr L hNc z₀ r_in_c M_c H_c
            (flatLayerSet D_c M_c k y v) hk'_le ⟨⟨ℓ, hnt⟩, hsh_p'⟩,
          puncturedFlatVec_reads_layerProj_pasr L hNc z₀ r_in_c M_c H_c y hk'_le
            ⟨⟨ℓ, hnt⟩, hsh_p'⟩,
          flatLayerProj_flatLayerSet_ne_pasr D_c M_c k' k hne y v]
      · rw [coordBlockSlice_embedRegChartVec_out L hNc Λ_c _ ⟨ℓ, hnt⟩ hmem_c,
          coordBlockSlice_embedRegChartVec_out L hNc Λ_c _ ⟨ℓ, hnt⟩ hmem_c]
    · rw [dite_neg_pasr hnt, dite_neg_pasr hnt]
  -- Helper characterizing `Uf_of` when a single fine shell `f` is updated
  have hUf_off_shell : ∀ {f : ℕ} (hf : f ≤ M_f) (u : Fin (flatDim D_f M_f) → ℝ)
      (w : Fin (D_f f) → ℝ) (e_fine : Link4D Nf),
      fineBlock4D hNf e_fine.1 ∉ annulusBlockShell4D z_dbl r_in_f M_f f →
      Uf_of (flatLayerSet D_f M_f f u w) e_fine = Uf_of u e_fine := by
    intro f hf u w e_fine hnot_full
    have hnot : fineBlock4D hNf e_fine.1 ∉ puncturedShell4D z_dbl r_in_f M_f H_f f :=
      fun hp ↦ hnot_full (Finset.sdiff_subset hp)
    dsimp only [Uf_of]
    unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases hnt : e_fine ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [dite_pos_pasr hnt, dite_pos_pasr hnt]
      by_cases hmem_f : fineBlock4D hNf e_fine.1 ∈ Λ_f
      · have hout_f : fineBlock4D hNf e_fine.1 ∈ puncturedOuterShells4D z_dbl r_in_f M_f H_f M_f :=
          (puncturedOuterShells4D_top z_dbl r_in_f M_f H_f) ▸ hmem_f
        obtain ⟨f', hf'_mem, hsh'⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hout_f).1
        have hf'_le : f' ≤ M_f := Nat.lt_succ_iff.mp (Finset.mem_range.mp hf'_mem)
        have hsh_p' : fineBlock4D hNf e_fine.1 ∈ puncturedShell4D z_dbl r_in_f M_f H_f f' :=
          Finset.mem_sdiff.mpr ⟨hsh', (Finset.mem_sdiff.mp hout_f).2⟩
        have hne : f' ≠ f := fun heq ↦ hnot (heq ▸ hsh_p')
        rw [puncturedFlatVec_reads_layerProj_pasr L hNf z_dbl r_in_f M_f H_f
            (flatLayerSet D_f M_f f u w) hf'_le ⟨⟨e_fine, hnt⟩, hsh_p'⟩,
          puncturedFlatVec_reads_layerProj_pasr L hNf z_dbl r_in_f M_f H_f u hf'_le
            ⟨⟨e_fine, hnt⟩, hsh_p'⟩,
          flatLayerProj_flatLayerSet_ne_pasr D_f M_f f' f hne u w]
      · rw [coordBlockSlice_embedRegChartVec_out L hNf Λ_f _ ⟨e_fine, hnt⟩ hmem_f,
          coordBlockSlice_embedRegChartVec_out L hNf Λ_f _ ⟨e_fine, hnt⟩ hmem_f]
    · rw [dite_neg_pasr hnt, dite_neg_pasr hnt]
  -- Apply the 5-shell window theorem with `m_dir = 0` and `L_ker = 60 * |a|`
  have hmain := fiveShellWindow_integratedFineSlice_coarse_expLayerCross
    (D_f := D_f) (D_c := D_c) (a_f := -r_sf) (b_f := r_sf) (a_c := -r_sc) (b_c := r_sc)
    (κ_f := κ_f) (ℓ_f := ℓ_f) (γ_f := γ_f) (L_ker := 60 * |a|) (m_dir := 0)
    (by linarith) hκ_f hℓ_f hγ0 hγ1 (by positivity) (M_f := M_f) (M_c := M_c) le_rfl
    (W_fine := W_fine) hWf_c hWf_sc hWf_X
    (fun k hk y hy v v' hv hv' ↦ ⟨fun f hf h_out5 u w ↦ ?_, fun u u' hu hu' ↦ ?_⟩)
    (fun I J hJI hIMc y _ u₁ u₂ _ _ v₁ v₂ _ _ u _ ↦ ?_)
  · simpa only [zero_add] using hmain
  · -- 5-shell locality: if `f < 2 * k ∨ 2 * k + 4 < f`, updating fine shell `f` does not move
    -- any coarse link `ℓ` whose super-coarse block lies in super-coarse shell `k`!
    rw [hWfine_diff_y, hWfine_diff_y]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    by_cases hsh_p : fineBlock4D hNc ℓ.1 ∈ puncturedShell4D z₀ r_in_c M_c H_c k
    · obtain ⟨⟨f₁, hlo₁, hhi₁, hsh₁⟩, ⟨f₂, hlo₂, hhi₂, hsh₂⟩⟩ :=
        latticeDoubledShell_fiveWindow_containment hNc z₀ hr_in hk ℓ (Finset.sdiff_subset hsh_p)
      have hne₁ : f₁ ≠ f := by omega
      have hne₂ : f₂ ≠ f := by omega
      have hdisj₁ := (concentricBlockAnnulus_biUnion_disjoint z_dbl r_in_f M_f).1 hne₁
      have hdisj₂ := (concentricBlockAnnulus_biUnion_disjoint z_dbl r_in_f M_f).1 hne₂
      have heq_ker : ∀ y₀ : Fin (flatDim D_c M_c) → ℝ,
          stapledLinkKer Hc (matrixPlaq L) a (Uf_of (flatLayerSet D_f M_f f u w)) ℓ (Vc_of y₀ ℓ) =
            stapledLinkKer Hc (matrixPlaq L) a (Uf_of u) ℓ (Vc_of y₀ ℓ) := fun y₀ ↦
        (stapledLinkKer_congr_pair Hc hNf (matrixPlaq L) a ℓ (fun e_fine he ↦ by
          refine hUf_off_shell hf u w e_fine ?_
          rcases he with h1 | h2
          · rw [h1]; exact Finset.disjoint_left.mp hdisj₁ hsh₁
          · rw [h2]; exact Finset.disjoint_left.mp hdisj₂ hsh₂) _).2.2
      rw [heq_ker (flatLayerSet D_c M_c k y v'), heq_ker (flatLayerSet D_c M_c k y v)]
    · rw [hVc_off_shell hk y v' ℓ hsh_p, hVc_off_shell hk y v ℓ hsh_p, sub_self, sub_self]
  · -- Partition-function-cancelled bilinear cross-Lipschitz bound `L_ker = 60 * |a|`!
    rw [hWfine_diff_y u' (flatLayerSet D_c M_c k y v') (flatLayerSet D_c M_c k y v),
      hWfine_diff_y u (flatLayerSet D_c M_c k y v') (flatLayerSet D_c M_c k y v),
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    -- Per-block Frobenius delta on `Λ_f` between `u'` and `u`
    let x_f' : Fin (regBlockFibreDim L hNf Λ_f) → ℝ := fun i ↦ u' (e_f i)
    let x_f : Fin (regBlockFibreDim L hNf Λ_f) → ℝ := fun i ↦ u (e_f i)
    let Δf : Site4D Nc → ℝ := fun z ↦
      (3 / 2 : ℝ) * Real.sqrt
        (∑ w_nt ∈ Finset.univ.filter
            (fun w_nt : NonTreeIn4D Nc Nf hNf Λ_f ↦ fineBlock4D hNf w_nt.1.1.1 = z),
          ∑ r : Fin (blockFibreLieDim L),
            (x_f' (annulusCoordPairEquiv4D L hNf Λ_f (w_nt, r)) -
              x_f (annulusCoordPairEquiv4D L hNf Λ_f (w_nt, r))) ^ 2)
    have hΔf_nn : ∀ z, 0 ≤ Δf z := fun z ↦ by dsimp [Δf]; positivity
    have hΔf_sq : (∑ z : Site4D Nc, (Δf z) ^ 2) =
        (9 / 4 : ℝ) * ∑ idx : Fin (flatDim D_f M_f), (u' idx - u idx) ^ 2 := by
      have hpt : ∀ z : Site4D Nc, (Δf z) ^ 2 =
          (9 / 4 : ℝ) * ∑ w_nt ∈ Finset.univ.filter
            (fun w_nt : NonTreeIn4D Nc Nf hNf Λ_f ↦ fineBlock4D hNf w_nt.1.1.1 = z),
            ∑ r : Fin (blockFibreLieDim L),
              (x_f' (annulusCoordPairEquiv4D L hNf Λ_f (w_nt, r)) -
                x_f (annulusCoordPairEquiv4D L hNf Λ_f (w_nt, r))) ^ 2 := fun z ↦ by
        dsimp only [Δf]
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; ring
      simp_rw [hpt, ← Finset.mul_sum]
      congr 1
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (NonTreeIn4D Nc Nf hNf Λ_f)))
        (t := (Finset.univ : Finset (Site4D Nc)))
        (g := fun w_nt ↦ fineBlock4D hNf w_nt.1.1.1)
        (fun _ _ ↦ Finset.mem_univ _)
        (f := fun w_nt ↦ ∑ r : Fin (blockFibreLieDim L),
          (x_f' (annulusCoordPairEquiv4D L hNf Λ_f (w_nt, r)) -
            x_f (annulusCoordPairEquiv4D L hNf Λ_f (w_nt, r))) ^ 2)
      change (∑ z ∈ Finset.univ, _) = _
      rw [hfib]
      change (∑ w_nt : NonTreeIn4D Nc Nf hNf Λ_f, _) = _
      rw [← Fintype.sum_prod_type (fun p ↦
          (x_f' (annulusCoordPairEquiv4D L hNf Λ_f p) -
            x_f (annulusCoordPairEquiv4D L hNf Λ_f p)) ^ 2),
        Equiv.sum_comp (annulusCoordPairEquiv4D L hNf Λ_f)
          (fun i ↦ (x_f' i - x_f i) ^ 2)]
      dsimp only [x_f', x_f]
      exact Equiv.sum_comp e_f (fun idx ↦ (u' idx - u idx) ^ 2)
    have hUf_diff : ∀ (z : Site4D Nc) (e_fine : Link4D Nf),
        fineBlock4D hNf e_fine.1 = z →
        frobNorm ((Uf_of u' e_fine).1.1 - (Uf_of u e_fine).1.1) ≤ Δf z := by
      intro z e_fine hez
      dsimp only [Uf_of]
      by_cases hnt : e_fine ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · by_cases hz_in : z ∈ Λ_f
        · have he_in : fineBlock4D hNf e_fine.1 ∈ Λ_f := hez ▸ hz_in
          let w₀ : NonTreeIn4D Nc Nf hNf Λ_f := ⟨⟨e_fine, hnt⟩, he_in⟩
          unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
          rw [dite_pos_pasr hnt, dite_pos_pasr hnt,
            coordBlockSlice_embedRegChartVec_in L hNf Λ_f x_f' ⟨e_fine, hnt⟩ he_in,
            coordBlockSlice_embedRegChartVec_in L hNf Λ_f x_f ⟨e_fine, hnt⟩ he_in]
          have hm : ((V_bg_f e_fine * expEucl Hc hCl (WithLp.toLp 2
                (coordBlockSlice x_f' (regNonTreeIndexEquiv hNf Λ_f w₀)))).1.1 -
              (V_bg_f e_fine * expEucl Hc hCl (WithLp.toLp 2
                (coordBlockSlice x_f (regNonTreeIndexEquiv hNf Λ_f w₀)))).1.1) =
              (V_bg_f e_fine).1.1 * ((expEucl Hc hCl (WithLp.toLp 2
                (coordBlockSlice x_f' (regNonTreeIndexEquiv hNf Λ_f w₀)))).1.1 -
              (expEucl Hc hCl (WithLp.toLp 2
                (coordBlockSlice x_f (regNonTreeIndexEquiv hNf Λ_f w₀)))).1.1) := by
            change (V_bg_f e_fine).1.1 * _ - (V_bg_f e_fine).1.1 * _ = _
            rw [← Matrix.mul_sub]
          rw [hm, frobNorm_unitary_mul_left_pasr (V_bg_f e_fine).1]
          have h10 : ∀ {x₀ : Fin (regBlockFibreDim L hNf Λ_f) → ℝ},
              (∀ i, x₀ i ∈ Set.Icc (-r_sf) r_sf) →
              ‖WithLp.toLp 2 (coordBlockSlice x₀ (regNonTreeIndexEquiv hNf Λ_f w₀))‖ ≤ 1 / 10 := by
            intro x₀ hx₀
            have hsq : ‖WithLp.toLp 2 (coordBlockSlice x₀ (regNonTreeIndexEquiv hNf Λ_f w₀))‖ ^ 2 ≤
                (Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
              refine (Finset.sum_le_sum (g := fun _ ↦ r_sf ^ 2) fun r _ ↦ ?_).trans_eq ?_
              · change (coordBlockSlice x₀ (regNonTreeIndexEquiv hNf Λ_f w₀) r) ^ 2 ≤ r_sf ^ 2
                rw [coordBlockSlice_annulusCoordPair_pasr]
                have b := hx₀ (annulusCoordPairEquiv4D L hNf Λ_f (w₀, r))
                nlinarith [b.1, b.2, hrsf_pos.le]
              · simp [Finset.sum_const, nsmul_eq_mul]
            have habs := sq_le_sq.mp hsq
            rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at habs
            exact habs.trans hrsf_10
          have hbi := (expEucl_biLipschitz_tenth Hc hCl
            (h10 fun i ↦ hu' (e_f i)) (h10 fun i ↦ hu (e_f i))).2
          refine hbi.trans ?_
          have hsq_single : ‖WithLp.toLp 2 (coordBlockSlice x_f'
                (regNonTreeIndexEquiv hNf Λ_f w₀)) -
              WithLp.toLp 2 (coordBlockSlice x_f (regNonTreeIndexEquiv hNf Λ_f w₀))‖ ≤
              Real.sqrt (∑ w_nt ∈ Finset.univ.filter
                (fun w_nt : NonTreeIn4D Nc Nf hNf Λ_f ↦ fineBlock4D hNf w_nt.1.1.1 = z),
                ∑ r : Fin (blockFibreLieDim L),
                  (x_f' (annulusCoordPairEquiv4D L hNf Λ_f (w_nt, r)) -
                    x_f (annulusCoordPairEquiv4D L hNf Λ_f (w_nt, r))) ^ 2) := by
            rw [← Real.sqrt_sq (norm_nonneg _)]
            refine Real.sqrt_le_sqrt ?_
            have h1 : ‖WithLp.toLp 2 (coordBlockSlice x_f'
                  (regNonTreeIndexEquiv hNf Λ_f w₀)) -
                WithLp.toLp 2 (coordBlockSlice x_f (regNonTreeIndexEquiv hNf Λ_f w₀))‖ ^ 2 =
                ∑ r : Fin (blockFibreLieDim L),
                  (x_f' (annulusCoordPairEquiv4D L hNf Λ_f (w₀, r)) -
                    x_f (annulusCoordPairEquiv4D L hNf Λ_f (w₀, r))) ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              change (coordBlockSlice x_f' _ r - coordBlockSlice x_f _ r) ^ 2 = _
              rw [coordBlockSlice_annulusCoordPair_pasr, coordBlockSlice_annulusCoordPair_pasr]
            rw [h1]
            exact Finset.single_le_sum
              (f := fun w_nt : NonTreeIn4D Nc Nf hNf Λ_f ↦
                ∑ r : Fin (blockFibreLieDim L),
                  (x_f' (annulusCoordPairEquiv4D L hNf Λ_f (w_nt, r)) -
                    x_f (annulusCoordPairEquiv4D L hNf Λ_f (w_nt, r))) ^ 2)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hez⟩)
          dsimp only [Δf]; linarith
        · have he_out : fineBlock4D hNf e_fine.1 ∉ Λ_f := hez ▸ hz_in
          rw [((embedRegChartVec_laws L hNf Λ_f).2.2.2.2.2 V_bg_f x_f' e_fine he_out).2,
            ((embedRegChartVec_laws L hNf Λ_f).2.2.2.2.2 V_bg_f x_f e_fine he_out).2,
            sub_self, frobNorm_zero]; exact hΔf_nn z
      · unfold blockFibreGroupField blockFibreEuclField extendTreeZero
        rw [dite_neg_pasr hnt, dite_neg_pasr hnt, sub_self, frobNorm_zero]; exact hΔf_nn z
    -- Coarse Frobenius delta `Δc ℓ` on super-coarse shell `k` between `v'` and `v`
    let Δc : Link4D Nc → ℝ := fun ℓ ↦
      if hnt : ℓ ∉ treeLinkFinset (Nc := N₀) (Nf := Nc) then
        if hsh : fineBlock4D hNc ℓ.1 ∈ puncturedShell4D z₀ r_in_c M_c H_c k then
          (3 / 2 : ℝ) * ‖WithLp.toLp 2 (coordBlockSlice v'
              (regNonTreeIndexEquiv hNc (puncturedShell4D z₀ r_in_c M_c H_c k) ⟨⟨ℓ, hnt⟩, hsh⟩)) -
            WithLp.toLp 2 (coordBlockSlice v
              (regNonTreeIndexEquiv hNc (puncturedShell4D z₀ r_in_c M_c H_c k) ⟨⟨ℓ, hnt⟩, hsh⟩))‖
        else 0
      else 0
    have hΔc_nn : ∀ ℓ, 0 ≤ Δc ℓ := fun ℓ ↦ by dsimp [Δc]; split_ifs <;> positivity
    have hΔc_sq : (∑ ℓ : Link4D Nc, (Δc ℓ) ^ 2) =
        (9 / 4 : ℝ) * ∑ i : Fin (D_c k), (v' i - v i) ^ 2 := by
      let S_ck := puncturedShell4D z₀ r_in_c M_c H_c k
      let eqvT := Equiv.sumCompl (fun ℓ : Link4D Nc ↦ ℓ ∉ treeLinkFinset (Nc := N₀) (Nf := Nc))
      rw [← eqvT.sum_comp, Fintype.sum_sum_type]
      have htr0 : (∑ t : { ℓ : Link4D Nc // ¬ ℓ ∉ treeLinkFinset (Nc := N₀) (Nf := Nc) },
          (Δc (eqvT (Sum.inr t))) ^ 2) = 0 :=
        Finset.sum_eq_zero fun t _ ↦ by
          dsimp only [Δc, eqvT, Equiv.sumCompl_apply_inr]
          rw [dite_neg_pasr t.2]; ring
      rw [htr0, add_zero]
      let eqvS := Equiv.sumCompl (fun w : NonTreeLink4D N₀ Nc ↦ fineBlock4D hNc w.1.1 ∈ S_ck)
      rw [← eqvS.sum_comp, Fintype.sum_sum_type]
      have ho0 : (∑ q : NonTreeOut4D N₀ Nc hNc S_ck,
          (Δc (eqvT (Sum.inl (eqvS (Sum.inr q))))) ^ 2) = 0 :=
        Finset.sum_eq_zero fun q _ ↦ by
          dsimp only [Δc, eqvT, eqvS, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
          rw [dite_pos_pasr q.1.2, dite_neg_pasr q.2]; ring
      rw [ho0, add_zero]
      have hin_eq : (∑ q : NonTreeIn4D N₀ Nc hNc S_ck,
          (Δc (eqvT (Sum.inl (eqvS (Sum.inl q))))) ^ 2) =
          (9 / 4 : ℝ) * ∑ p : NonTreeIn4D N₀ Nc hNc S_ck × Fin (blockFibreLieDim L),
            (v' (annulusCoordPairEquiv4D L hNc S_ck p) -
              v (annulusCoordPairEquiv4D L hNc S_ck p)) ^ 2 := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        dsimp only [Δc, eqvT, eqvS, Equiv.sumCompl_apply_inl]
        rw [dite_pos_pasr q.1.2, dite_pos_pasr q.2, mul_pow,
          EuclideanSpace.real_norm_sq_eq]
        congr 1
        norm_num
      rw [hin_eq,
        Equiv.sum_comp (annulusCoordPairEquiv4D L hNc S_ck) (fun i ↦ (v' i - v i) ^ 2)]
    have hVc_diff : ∀ ℓ : Link4D Nc,
        frobNorm ((Vc_of (flatLayerSet D_c M_c k y v') ℓ).1.1 -
          (Vc_of (flatLayerSet D_c M_c k y v) ℓ).1.1) ≤ Δc ℓ := fun ℓ ↦ by
      let S_ck := puncturedShell4D z₀ r_in_c M_c H_c k
      by_cases hnt : ℓ ∉ treeLinkFinset (Nc := N₀) (Nf := Nc)
      · by_cases hsh : fineBlock4D hNc ℓ.1 ∈ S_ck
        · dsimp only [Vc_of, Δc]
          rw [dite_pos_pasr hnt, dite_pos_pasr hsh]
          unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
          rw [dite_pos_pasr hnt, dite_pos_pasr hnt,
            puncturedFlatVec_reads_layerProj_pasr L hNc z₀ r_in_c M_c H_c
              (flatLayerSet D_c M_c k y v') hk ⟨⟨ℓ, hnt⟩, hsh⟩,
            puncturedFlatVec_reads_layerProj_pasr L hNc z₀ r_in_c M_c H_c
              (flatLayerSet D_c M_c k y v) hk ⟨⟨ℓ, hnt⟩, hsh⟩,
            flatLayerProj_flatLayerSet_eq_pasr D_c M_c k hk y v',
            flatLayerProj_flatLayerSet_eq_pasr D_c M_c k hk y v]
          have hm : ((V_bg_c ℓ * expEucl Hc hCl (WithLp.toLp 2
                (coordBlockSlice v' (regNonTreeIndexEquiv hNc S_ck ⟨⟨ℓ, hnt⟩, hsh⟩)))).1.1 -
              (V_bg_c ℓ * expEucl Hc hCl (WithLp.toLp 2
                (coordBlockSlice v (regNonTreeIndexEquiv hNc S_ck ⟨⟨ℓ, hnt⟩, hsh⟩)))).1.1) =
              (V_bg_c ℓ).1.1 * ((expEucl Hc hCl (WithLp.toLp 2
                (coordBlockSlice v' (regNonTreeIndexEquiv hNc S_ck ⟨⟨ℓ, hnt⟩, hsh⟩)))).1.1 -
              (expEucl Hc hCl (WithLp.toLp 2
                (coordBlockSlice v (regNonTreeIndexEquiv hNc S_ck ⟨⟨ℓ, hnt⟩, hsh⟩)))).1.1) := by
            change (V_bg_c ℓ).1.1 * _ - (V_bg_c ℓ).1.1 * _ = _
            rw [← Matrix.mul_sub]
          rw [hm, frobNorm_unitary_mul_left_pasr (V_bg_c ℓ).1]
          have h10c : ∀ {v₀ : Fin (D_c k) → ℝ}, (∀ i, v₀ i ∈ Set.Icc (-r_sc) r_sc) →
              ‖WithLp.toLp 2 (coordBlockSlice v₀
                (regNonTreeIndexEquiv hNc S_ck ⟨⟨ℓ, hnt⟩, hsh⟩))‖ ≤ 1 / 10 := by
            intro v₀ hv₀
            have hrsc_nn : 0 ≤ r_sc := by
              have b := hv₀ (annulusCoordPairEquiv4D L hNc S_ck
                (⟨⟨ℓ, hnt⟩, hsh⟩, ⟨0, lt_of_lt_of_le (by norm_num : 0 < 3)
                  (three_le_finrank_lieTangent L)⟩))
              linarith [b.1, b.2]
            have hsq : ‖WithLp.toLp 2 (coordBlockSlice v₀
                (regNonTreeIndexEquiv hNc S_ck ⟨⟨ℓ, hnt⟩, hsh⟩))‖ ^ 2 ≤
                (Real.sqrt (blockFibreLieDim L : ℝ) * r_sc) ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
              refine (Finset.sum_le_sum (g := fun _ ↦ r_sc ^ 2) fun r _ ↦ ?_).trans_eq ?_
              · change (coordBlockSlice v₀ _ r) ^ 2 ≤ r_sc ^ 2
                rw [coordBlockSlice_annulusCoordPair_pasr]
                have b := hv₀ (annulusCoordPairEquiv4D L hNc S_ck (⟨⟨ℓ, hnt⟩, hsh⟩, r))
                nlinarith [b.1, b.2, hrsc_nn]
              · simp [Finset.sum_const, nsmul_eq_mul]
            have habs := sq_le_sq.mp hsq
            rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at habs
            exact habs.trans hrsc_10
          exact (expEucl_biLipschitz_tenth Hc hCl (h10c hv') (h10c hv)).2
        · rw [hVc_off_shell hk y v' ℓ hsh, hVc_off_shell hk y v ℓ hsh, sub_self, frobNorm_zero]
          exact hΔc_nn ℓ
      · dsimp only [Vc_of, Δc]
        rw [dite_neg_pasr hnt]
        unfold blockFibreGroupField blockFibreEuclField extendTreeZero
        rw [dite_neg_pasr hnt, dite_neg_pasr hnt, sub_self, frobNorm_zero]
    -- Apply `stapledLinkKer_negLog_fineCoarse_mixedDiff_le` to each `ℓ` and sum by Cauchy-Schwarz
    have hlink_bd : ∀ ℓ : Link4D Nc,
        |(((-Real.log (stapledLinkKer Hc (matrixPlaq L) a (Uf_of u') ℓ
                (Vc_of (flatLayerSet D_c M_c k y v') ℓ))) -
              (-Real.log (stapledLinkKer Hc (matrixPlaq L) a (Uf_of u') ℓ
                (Vc_of (flatLayerSet D_c M_c k y v) ℓ)))) -
            ((-Real.log (stapledLinkKer Hc (matrixPlaq L) a (Uf_of u) ℓ
                (Vc_of (flatLayerSet D_c M_c k y v') ℓ))) -
              (-Real.log (stapledLinkKer Hc (matrixPlaq L) a (Uf_of u) ℓ
                (Vc_of (flatLayerSet D_c M_c k y v) ℓ)))))| ≤
          |a| * ((6 * Δf ℓ.1 + 4 * Δf (shiftSite4D ℓ.1 ℓ.2)) * Δc ℓ) := fun ℓ ↦ by
      have h1 := stapledLinkKer_negLog_fineCoarse_mixedDiff_le L hNf a ℓ
        (hΔf_nn ℓ.1) (hΔf_nn (shiftSite4D ℓ.1 ℓ.2))
        (hUf_diff ℓ.1) (hUf_diff (shiftSite4D ℓ.1 ℓ.2))
        (Vc_of (flatLayerSet D_c M_c k y v') ℓ) (Vc_of (flatLayerSet D_c M_c k y v) ℓ)
      refine h1.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hVc_diff ℓ)
          (by linarith [hΔf_nn ℓ.1, hΔf_nn (shiftSite4D ℓ.1 ℓ.2)]))
        (abs_nonneg a)
    refine (Finset.sum_le_sum fun ℓ _ ↦ hlink_bd ℓ).trans ?_
    rw [← Finset.mul_sum]
    have hshift_f : (∑ ℓ : Link4D Nc, (Δf ℓ.1) ^ 2) = 4 * ∑ z : Site4D Nc, (Δf z) ^ 2 ∧
        (∑ ℓ : Link4D Nc, (Δf (shiftSite4D ℓ.1 ℓ.2)) ^ 2) =
          4 * ∑ z : Site4D Nc, (Δf z) ^ 2 := by
      have hc4 : Fintype.card (Fin 4) = 4 := by decide
      refine ⟨?_, ?_⟩
      · rw [Fintype.sum_prod_type_right]
        simp only [Finset.sum_const, Finset.card_univ, hc4, nsmul_eq_mul, Nat.cast_ofNat]
      · rw [Fintype.sum_prod_type_right]
        have hbij : ∀ μ : Fin 4,
            (∑ z : Site4D Nc, (Δf (shiftSite4D z μ)) ^ 2) = ∑ z : Site4D Nc, (Δf z) ^ 2 :=
          fun μ ↦ by
            let eqv : Site4D Nc ≃ Site4D Nc :=
              { toFun := fun z ↦ shiftSite4D z μ
                invFun := fun z ↦ Function.update z μ (z μ - 1)
                left_inv := fun z ↦ by
                  funext ρ; by_cases h : ρ = μ
                  · subst h; simp [shiftSite4D]
                  · simp [shiftSite4D, h]
                right_inv := fun z ↦ by
                  funext ρ; by_cases h : ρ = μ
                  · subst h; simp [shiftSite4D]
                  · simp [shiftSite4D, h] }
            exact Equiv.sum_comp eqv (fun z ↦ (Δf z) ^ 2)
        simp_rw [hbij]
        simp only [Finset.sum_const, Finset.card_univ, hc4, nsmul_eq_mul, Nat.cast_ofNat]
    have hcs1 := finset_sum_mul_le_sqrt_mul_sqrt_pasr Finset.univ
      (fun ℓ : Link4D Nc ↦ Δc ℓ) (fun ℓ : Link4D Nc ↦ Δf ℓ.1)
      (fun ℓ _ ↦ hΔc_nn ℓ) (fun ℓ _ ↦ hΔf_nn ℓ.1)
    have hcs2 := finset_sum_mul_le_sqrt_mul_sqrt_pasr Finset.univ
      (fun ℓ : Link4D Nc ↦ Δc ℓ) (fun ℓ : Link4D Nc ↦ Δf (shiftSite4D ℓ.1 ℓ.2))
      (fun ℓ _ ↦ hΔc_nn ℓ) (fun ℓ _ ↦ hΔf_nn _)
    rw [hΔc_sq, hshift_f.1, hΔf_sq] at hcs1
    rw [hΔc_sq, hshift_f.2, hΔf_sq] at hcs2
    have hsq_c : Real.sqrt ((9 / 4 : ℝ) * ∑ i : Fin (D_c k), (v' i - v i) ^ 2) =
        (3 / 2 : ℝ) * Real.sqrt (∑ i : Fin (D_c k), (v' i - v i) ^ 2) := by
      have h1 : (9 / 4 : ℝ) * ∑ i : Fin (D_c k), (v' i - v i) ^ 2 =
          (3 / 2 : ℝ) ^ 2 * ∑ i : Fin (D_c k), (v' i - v i) ^ 2 := by ring
      rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hsq_f :
        Real.sqrt (4 * ((9 / 4 : ℝ) * ∑ idx : Fin (flatDim D_f M_f), (u' idx - u idx) ^ 2)) =
        3 * Real.sqrt (∑ idx : Fin (flatDim D_f M_f), (u' idx - u idx) ^ 2) := by
      have h1 : 4 * ((9 / 4 : ℝ) * ∑ idx : Fin (flatDim D_f M_f), (u' idx - u idx) ^ 2) =
          (3 : ℝ) ^ 2 * ∑ idx : Fin (flatDim D_f M_f), (u' idx - u idx) ^ 2 := by ring
      rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [hsq_c, hsq_f] at hcs1 hcs2
    have hlin_sum : (∑ ℓ : Link4D Nc, (6 * Δf ℓ.1 + 4 * Δf (shiftSite4D ℓ.1 ℓ.2)) * Δc ℓ) ≤
        60 * Real.sqrt (∑ i : Fin (D_c k), (v' i - v i) ^ 2) *
          Real.sqrt (∑ idx : Fin (flatDim D_f M_f), (u' idx - u idx) ^ 2) := by
      have hsp : (∑ ℓ : Link4D Nc, (6 * Δf ℓ.1 + 4 * Δf (shiftSite4D ℓ.1 ℓ.2)) * Δc ℓ) =
          6 * (∑ ℓ : Link4D Nc, Δc ℓ * Δf ℓ.1) +
            4 * (∑ ℓ : Link4D Nc, Δc ℓ * Δf (shiftSite4D ℓ.1 ℓ.2)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; ring
      rw [hsp]
      have hprod_nn : 0 ≤ Real.sqrt (∑ i : Fin (D_c k), (v' i - v i) ^ 2) *
          Real.sqrt (∑ idx : Fin (flatDim D_f M_f), (u' idx - u idx) ^ 2) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      linarith
    have hm := mul_le_mul_of_nonneg_left hlin_sum (abs_nonneg a)
    linarith
  · -- Direct super-coarse mixed second difference `m_dir = 0`: every coarse link `ℓ` belongs to at
    -- most one super-coarse shell (`I` vs `J` with `J < I`)!
    rw [hWfine_diff_y u (flatLayerSet D_c M_c I (flatLayerSet D_c M_c J y v₂) u₂)
        (flatLayerSet D_c M_c I (flatLayerSet D_c M_c J y v₂) u₁),
      hWfine_diff_y u (flatLayerSet D_c M_c I (flatLayerSet D_c M_c J y v₁) u₂)
        (flatLayerSet D_c M_c I (flatLayerSet D_c M_c J y v₁) u₁),
      ← Finset.sum_sub_distrib]
    have hzero_sum : (∑ ℓ : Link4D Nc,
        (((-Real.log (stapledLinkKer Hc (matrixPlaq L) a (Uf_of u) ℓ
              (Vc_of (flatLayerSet D_c M_c I (flatLayerSet D_c M_c J y v₂) u₂) ℓ))) -
            (-Real.log (stapledLinkKer Hc (matrixPlaq L) a (Uf_of u) ℓ
              (Vc_of (flatLayerSet D_c M_c I (flatLayerSet D_c M_c J y v₂) u₁) ℓ)))) -
          ((-Real.log (stapledLinkKer Hc (matrixPlaq L) a (Uf_of u) ℓ
              (Vc_of (flatLayerSet D_c M_c I (flatLayerSet D_c M_c J y v₁) u₂) ℓ))) -
            (-Real.log (stapledLinkKer Hc (matrixPlaq L) a (Uf_of u) ℓ
              (Vc_of (flatLayerSet D_c M_c I (flatLayerSet D_c M_c J y v₁) u₁) ℓ)))))) = 0 :=
      Finset.sum_eq_zero fun ℓ _ ↦ by
        by_cases hI : fineBlock4D hNc ℓ.1 ∈ puncturedShell4D z₀ r_in_c M_c H_c I
        · have hnotJ : fineBlock4D hNc ℓ.1 ∉ puncturedShell4D z₀ r_in_c M_c H_c J :=
            Finset.disjoint_left.mp (puncturedShell_disjoint z₀ r_in_c M_c H_c (ne_of_gt hJI)) hI
          have hc22 := flatLayerSet_comm_pasr D_c M_c I J (ne_of_gt hJI) y u₂ v₂
          have hc12 := flatLayerSet_comm_pasr D_c M_c I J (ne_of_gt hJI) y u₁ v₂
          have hc21 := flatLayerSet_comm_pasr D_c M_c I J (ne_of_gt hJI) y u₂ v₁
          have hc11 := flatLayerSet_comm_pasr D_c M_c I J (ne_of_gt hJI) y u₁ v₁
          rw [hc22, hc12, hc21, hc11,
            hVc_off_shell (hJI.le.trans hIMc) _ v₂ ℓ hnotJ,
            hVc_off_shell (hJI.le.trans hIMc) _ v₂ ℓ hnotJ,
            hVc_off_shell (hJI.le.trans hIMc) _ v₁ ℓ hnotJ,
            hVc_off_shell (hJI.le.trans hIMc) _ v₁ ℓ hnotJ, sub_self]
        · rw [hVc_off_shell hIMc _ u₂ ℓ hI, hVc_off_shell hIMc _ u₁ ℓ hI,
            hVc_off_shell hIMc _ u₂ ℓ hI, hVc_off_shell hIMc _ u₁ ℓ hI,
            sub_self, sub_self, sub_self]
    rw [hzero_sum, abs_zero]
    simp

end

end Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
