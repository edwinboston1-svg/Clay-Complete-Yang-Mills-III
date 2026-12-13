/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.StapledKernelUnderTheCoMovingMoveOfTheExitLinks4D
import Aperanton.SoftBlockClosedFormAndMismatchCarriesTheSlope4D
import Aperanton.CompactWindowColdGainFromOneColdBoxAboveTheWindow4D

/-!
# All-Rung Basis-Summed Stiffness, Co-Moving Adjoint Softening, and Soft-Tail Top-Window S2

## What this module proves, FROM which hypotheses, and on what domain

1. **Section 1 — All-rung basis-summed stiffness and stapled-alignment deficit identity at every
   positive continuous fine weight** (the deficit is `stapledLinkDeficit` of
   `IntegratedSliceSecondVariationAtEveryFineWeight4D`, read at the link value `V ℓ₀`;
   `sum_canonicalLieBasis_stapledFibrePair_sq_zero`,
   `sum_canonicalLieBasis_weighted_second_variation_zero`,
   `sum_canonicalLieBasis_freeEnergy_hessianTrace_le`):
   - **Proves (with zero hypotheses beyond continuity and strict positivity of the fine weight)**:
     at every rung of a
     coarsening pyramid (including the multi-rung effective weight at arbitrary depth where no bare
     plaquette term sits in the log-weight), summing the second-order pairing along the canonical
     orthonormal Lie basis equals minus the dimension ratio times the 192-path stapled alignment
     average, and the negated basis-summed second variation of the integrated-slice log-weight at
     time zero equals (k * a) minus (k / d) * a times the fibre mean of `stapledLinkDeficit`
     minus a^2 times the sum of basis fibre variances.
   - **Domain**: every compact connected simple Lie group in the matrix range of its carrier, every
     fine and coarse 4D boxes with nonzero sides, every coupling, every sharpness (non-negative for
     the deficit upper bound), every positive continuous fine weight, every coarse field and link.

2. **Section 2 — Non-abelian co-moving group-commutator formula, Schur adjoint Casimir coercivity,
   and 4D vs 5D band-crossing trichotomy** (`stapledLinkAct_exitMove_commutator`,
   `simpleLie_exists_noncommuting_basis_generator`, `bandStepDim`, `iterBandStepDim`,
   `fourDim_band_crossing_of_pos_decrement`, `abelian_zero_decrement_stalls_foil`,
   `fiveDim_doubling_diverges_foil`):
   - **Proves (with zero hypotheses beyond class-function trace invariance)**: under the co-moving
     exit move of Root 1004 evaluated at the co-moved coarse field, each of the 192 stapled paths
     reads the exact group commutator of the coarse turn against the far-cell intra-block
     transport; on every compact connected simple Lie group every nonzero Lie-algebra vector fails
     to commute with at least one canonical generator (separating simple Lie groups from abelian
     tori and finite groups); and the 2^(d - 4) dimensional recursion with positive adjoint
     decrement crosses zero in finite rungs in 4D while stalling at zero decrement (4D abelian
     foil) and diverging in 5D (5D non-abelian foil).
   - **Domain**: every group with a class function for the co-moving commutator identity; every
     compact connected simple Lie group for the generator non-commutativity theorem; real stiffness
     recursions across dimension.

3. **Section 3 — Unconditional base-cell oscillation on positive soft-tail + top-window ladders and
   direct S2 weld** (`softTailSharpness`, `softTailSharpness_pos`,
   `twoHundredFiftySix_mul_softAlpha_softTailSharpness_le`, `softTailTopWindowSeq`,
   `softTailPrefactor`, `softTailCutoffDepth`, `softTailUniformOscBound`,
   `baseCellsOsc_softTailTopWindow_unconditional`, `SoftTailTopWindowPinnedMismatchHyp`,
   `unboundedCold_of_softTailTopWindow_pinnedMismatch`,
   `oneColdBox_S2_of_softTailTopWindow_pinnedMismatch`):
   - **Proves**: constructs an explicit positive-sharpness soft-tail + arbitrary top-window
     sharpness schedule (`softTailTopWindowSeq`) satisfying 256 * softAlpha <= 1 / 2 on the low
     rungs while leaving the top window rungs completely free (e.g. chart sharpness), and proves
     base-cell oscillation unconditionally (one base cell, height- and coupling-independent bound
     `softTailUniformOscBound`) across every ladder height and every coupling. Welds this directly
     into Root 975 and Root 958: FROM `SoftTailTopWindowPinnedMismatchHyp` alone (with zero
     stiff-rung, band-count, or oscillation hypotheses), derives unbounded coldness and the one-box
     S2 entrance bound.
   - **Domain**: every compact second-countable Hausdorff topological group with continuous bounded
     plaquette function for `baseCellsOsc_softTailTopWindow_unconditional`; every compact connected
     simple Lie group with faithful carrier for the S2 weld.

## Its place in the library (2026-12-09)

The text was accepted by the kernel beside the library on 2026-12-09 (20:57 EST) and entered the
library the same day by hand. One change was made at entry: the module's own definition of the
misalignment of the stapled paths, its nonnegativity, its continuity and the bound of the
plaquette function by the dimension were removed, and every statement reads the library's one
definition, `stapledLinkDeficit L U ℓ₀ v` of
`IntegratedSliceSecondVariationAtEveryFineWeight4D`, at the link value `v = V ℓ₀`. The S2
statements of Section 3 are FROM the one named hypothesis `SoftTailTopWindowPinnedMismatchHyp`
(the mismatch of the pinned block of the plaquette sum between the half box and the full box, on
the soft-tail ladders, at most `ρ (k + 1)`); the count read from root 961 stays seven.

## Sections 4 to 6: the Haar identity of one coarse link, the floor of the misalignment at every
## rung, the expected softening (added in place 2026-12-09)

The text of these sections was written by the other session as a file of its own
(`HaarIBPAllRungStapledDeficitFloorAndSofteningS24D`, accepted by the kernel beside the library
on 2026-12-09 at 23:13 EST). It is entered HERE, in the module that holds the softening, with
its own copies of the misalignment, of its sign, of its continuity in the link value, of the
bound of the plaquette function and of the curve at time zero removed: every statement reads
`stapledLinkDeficit` and the lemmas of Section 1.

4. **Section 4 — the single-link Haar identity** (`wirePathForce`,
   `hasDerivAt_wirePathForce_oneParam`, `stapledLinkKer_haar_force_identity_along`,
   `stapledLinkKer_haar_basis_identity`, `stapledLinkDeficit_haar_zero_sharpness_eq_repDim`,
   `sum_wirePathForce_sq_le_two_mul_deficit`): the exact Schwinger-Dyson identity of the link
   kernel of one coarse link under the Haar measure of its link value, at every fixed fine
   field, every sharpness and every generator; summed over the canonical basis, the balance
   between the squared forces and the misalignment; the squared forces at most twice the
   misalignment at every point.
5. **Section 5 — the floor of the misalignment** (`stapledLinkKer_stapledLinkDeficit_floor`,
   `foil_unsubtracted_bessel_exceeds_contact`, `weighted_stapledBlockKer_marginal_link_eq`,
   `coarseSliceWeight`, `coarseSliceExpect`, `coarseSliceExpect_const`,
   `weighted_joint_stapledLinkDeficit_floor`): for `0 ≤ a`, at every fine field the mean of the
   misalignment under the link kernel is at least `k d / (k + 2 d a)`; the same floor for the
   joint mean over the fine and the coarse field under every positive continuous fine weight.
6. **Section 6 — the expected softening** (`sliceLinkHessianTrace`,
   `hasDerivAt_sliceLinkHessianTrace`, `sliceLinkHessianTrace_le_sub_deficit`,
   `expected_sliceLinkHessianTrace_softening_le`): the mean over the coarse field of the
   Hessian trace of the free energy of the integrated slice at one coarse link is below the
   contact value `k a` for `a > 0`, and at most half of it when `2 d a ≤ k`.

Domain of Sections 4 to 6: every compact connected simple Lie group in the matrix range of its
carrier, every pair of four-dimensional boxes with nonzero sides, every coupling, every positive
continuous fine weight; the floors at `0 ≤ a`, the softening at `0 < a`.
-/

set_option autoImplicit false

namespace Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS24D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.Klitys Aperanton.UnboundedCold Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimplyConnectedHeatKernelBridge4D Aperanton.SwapDefectEnlargement
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.ColdGainOneTargetWeakCoupling4D Aperanton.ColdGainWindowFormAndForwardStepJoin4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.FineFibreGaussianShift4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.IntegratedSliceStiffnessAtMostTheKernelContact4D
open Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D
open Aperanton.StapledKernelUnderTheCoMovingMoveOfTheExitLinks4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.PinnedBlockOscillationAlongTheRungs4D
open Aperanton.OneRungMarkovStepAndKernelRatioContraction4D
open Aperanton.SoftBlockOfRungsContractsThePinnedBlock4D
open Aperanton.SoftBlockClosedFormAndMismatchCarriesTheSlope4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.CompactCrossoverColdCarryingAndAllCoverUNB4D
open Aperanton.CompactWindowFreeLandingColdGainAndTwoStageWeld4D
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.CompactWindowColdGainFromOneColdBoxAboveTheWindow4D

noncomputable section

/-! ## Section 1 (`GCSA1`): All-Rung Basis-Summed Stiffness & Stapled Alignment Deficit -/

section AllRungBasisStiffness

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

private lemma softFibreMean_const_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) {κ : (Link4D N → G) → ℝ} (hκ : Continuous κ)
    (hκpos : ∀ U, 0 < κ U) (c : ℝ) :
    softFibreMean G s β κ (fun _ ↦ c) = c := by
  have hD : 0 < ymExpect4D G s β N κ := ymExpect4D_pos_of_pos hs β hκ hκpos
  unfold softFibreMean
  have h1 : (fun U : Link4D N → G ↦ κ U * c) = fun U ↦ c * κ U := funext fun _ ↦ mul_comm _ _
  rw [h1, WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N c κ,
    mul_div_cancel_right₀ c hD.ne']

private lemma softFibreMean_sub_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) {κ F₁ F₂ : (Link4D N → G) → ℝ} (hκ : Continuous κ)
    (h₁ : Continuous F₁) (h₂ : Continuous F₂) :
    softFibreMean G s β κ (fun U ↦ F₁ U - F₂ U) =
      softFibreMean G s β κ F₁ - softFibreMean G s β κ F₂ := by
  unfold softFibreMean
  have h1 : (fun U : Link4D N → G ↦ κ U * (F₁ U - F₂ U)) =
      fun U ↦ (κ * F₁) U - (κ * F₂) U := funext fun _ ↦ mul_sub _ _ _
  have hsub := WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N (hκ.mul h₁) (hκ.mul h₂)
  rw [h1, hsub, sub_div]
  rfl

private lemma softFibreMean_const_mul_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (β : ℝ) (κ F : (Link4D N → G) → ℝ) (c : ℝ) :
    softFibreMean G s β κ (fun U ↦ c * F U) = c * softFibreMean G s β κ F := by
  unfold softFibreMean
  have h1 : (fun U : Link4D N → G ↦ κ U * (c * F U)) = fun U ↦ c * (κ U * F U) :=
    funext fun _ ↦ by ring
  rw [h1, WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N c (fun U ↦ κ U * F U),
    mul_div_assoc]

private lemma softFibreMean_finset_sum_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) {κ : (Link4D N → G) → ℝ} (hκ : Continuous κ)
    {ι : Type*} (t : Finset ι) (F : ι → (Link4D N → G) → ℝ)
    (hF : ∀ i ∈ t, Continuous (F i)) :
    softFibreMean G s β κ (fun U ↦ ∑ i ∈ t, F i U) =
      ∑ i ∈ t, softFibreMean G s β κ (F i) := by
  unfold softFibreMean
  have h1 : (fun U : Link4D N → G ↦ κ U * ∑ i ∈ t, F i U) =
      fun U ↦ ∑ i ∈ t, κ U * F i U := funext fun _ ↦ Finset.mul_sum t _ _
  rw [h1, Peristrophe.ymExpect4D_sum hs β t (fun i U ↦ κ U * F i U)
    (fun i hi ↦ hκ.mul (hF i hi)), Finset.sum_div]

private lemma coarseCurve_zero_eq (L : IsCompactConnectedSimpleLieGroup G) {Nc : Fin 4 → ℕ}
    (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L) (X : rangeTangent L) :
    coarseCurve L ℓ₀ V X 0 = V := by
  unfold coarseCurve
  rw [oneParam_zero L X, mul_one, Function.update_eq_self]

/-- **`GCSA1a` (`sum_canonicalLieBasis_stapledFibrePair_sq_zero`).**
    Summing the second-order pairing `stapledFibrePair` at `t = 0` over `canonicalLieBasis L`
    contracts by `KF2` (`sqSum_canonical_eq`) to `-(lieDim L) + (lieDim L / L.repDim) *
    stapledLinkDeficit L U ℓ₀ (V ℓ₀)`. -/
theorem sum_canonicalLieBasis_stapledFibrePair_sq_zero
    (L : IsCompactConnectedSimpleLieGroup G) {Nf Nc : Fin 4 → ℕ}
    (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L)
    (U : Link4D Nf → carrierRange L) :
    (∑ i : Fin (lieDim L),
      stapledFibrePair L ℓ₀ V (canonicalLieBasis L i)
        ((canonicalLieBasis L i).1 * ((canonicalLieBasis L i).1 * 1)) 0 U) =
      -(lieDim L : ℝ) +
        ((lieDim L : ℝ) / (L.repDim : ℝ)) * stapledLinkDeficit L U ℓ₀ (V ℓ₀) := by
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hd_ne : (L.repDim : ℝ) ≠ 0 := by
    have h2 := L.hrepDim
    exact_mod_cast (by omega : L.repDim ≠ 0)
  have hterm : ∀ i : Fin (lieDim L),
      stapledFibrePair L ℓ₀ V (canonicalLieBasis L i)
        ((canonicalLieBasis L i).1 * ((canonicalLieBasis L i).1 * 1)) 0 U =
      (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D ℓ₀.2, ∑ σ : Equiv.Perm (Fin 4),
        trPair L ((canonicalLieBasis L i).1 * (canonicalLieBasis L i).1)
          ((stapledPathHolonomy U ℓ₀ η σ)⁻¹ * V ℓ₀) := by
    intro i
    unfold stapledFibrePair
    rw [oneParam_zero L (canonicalLieBasis L i), Matrix.mul_one]
    simp only [mul_one]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ η ∈ faceOffsets4D ℓ₀.2,
      (∑ i : Fin (lieDim L), ∑ σ : Equiv.Perm (Fin 4),
        trPair L ((canonicalLieBasis L i).1 * (canonicalLieBasis L i).1)
          ((stapledPathHolonomy U ℓ₀ η σ)⁻¹ * V ℓ₀)) =
      ∑ σ : Equiv.Perm (Fin 4),
        (-(lieDim L : ℝ) / (L.repDim : ℝ)) *
          matrixPlaq L ((stapledPathHolonomy U ℓ₀ η σ)⁻¹ * V ℓ₀) := by
    intro η _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hsq : (∑ i : Fin (lieDim L),
        (canonicalLieBasis L i).1 * (canonicalLieBasis L i).1) =
        sqSum (canonicalLieBasis L) := rfl
    rw [← trPair_sum, hsq, sqSum_canonical_eq L, trPair_smul, ← matrixPlaq_eq_trPair L]
  rw [Finset.sum_congr rfl hinner]
  unfold stapledLinkDeficit
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard_perm,
    card_faceOffsets4D ℓ₀.2, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [hd_ne]
  ring

/-- **`GCSA1b` (`sum_canonicalLieBasis_weighted_second_variation_zero`).**
    At **every** positive continuous fine weight `ω` (including multi-rung effective weights with
    zero bare plaquette term in `-log ω`), the negated basis-summed second variation of the
    integrated slice at `t = 0` equals `(lieDim L) * a` minus `(lieDim L / L.repDim) * a` times
    the fibre mean of `stapledLinkDeficit` minus `a^2` times the sum of basis fibre variances. -/
theorem sum_canonicalLieBasis_weighted_second_variation_zero
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (a β : ℝ) {ω : (Link4D Nf → carrierRange L) → ℝ} (hω : Continuous ω)
    (hωpos : ∀ U, 0 < ω U)
    (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L) :
    HasDerivAt
      (fun τ : ℝ ↦ ∑ i : Fin (lieDim L),
        -(a * softFibreMean (carrierRange L) (matrixPlaq L) β
          (fun U ↦ ω U *
            stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
              (coarseCurve L ℓ₀ V (canonicalLieBasis L i) τ))
          (stapledFibrePair L (Nf := Nf) ℓ₀ V (canonicalLieBasis L i)
            ((canonicalLieBasis L i).1 * 1) τ)))
      ((lieDim L : ℝ) * a -
        ((lieDim L : ℝ) / (L.repDim : ℝ)) * a *
          softFibreMean (carrierRange L) (matrixPlaq L) β
            (fun U ↦ ω U *
              stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
            (fun U ↦ stapledLinkDeficit L U ℓ₀ (V ℓ₀)) -
        a ^ 2 * ∑ i : Fin (lieDim L),
          softFibreVar (carrierRange L) (matrixPlaq L) β
            (fun U ↦ ω U *
              stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
            (stapledFibrePair L (Nf := Nf) ℓ₀ V (canonicalLieBasis L i)
              ((canonicalLieBasis L i).1 * 1) 0)) 0 := by
  have hs := continuous_matrixPlaq L
  set κ : (Link4D Nf → carrierRange L) → ℝ := fun U ↦
    ω U * stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V
  have hκc : Continuous κ :=
    hω.mul (continuous_stapledBlockKer_left (carrierRange L) (Nf := Nf) (Nc := Nc) hs a V)
  have hκpos : ∀ U, 0 < κ U := fun U ↦
    mul_pos (hωpos U) (stapledBlockKer_pos (carrierRange L) hs a U V)
  have hEach : ∀ i : Fin (lieDim L),
      HasDerivAt
        (fun τ : ℝ ↦ -(a * softFibreMean (carrierRange L) (matrixPlaq L) β
          (fun U ↦ ω U *
            stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
              (coarseCurve L ℓ₀ V (canonicalLieBasis L i) τ))
          (stapledFibrePair L (Nf := Nf) ℓ₀ V (canonicalLieBasis L i)
            ((canonicalLieBasis L i).1 * 1) τ)))
        (-(a * softFibreMean (carrierRange L) (matrixPlaq L) β κ
            (stapledFibrePair L (Nf := Nf) ℓ₀ V (canonicalLieBasis L i)
              ((canonicalLieBasis L i).1 * ((canonicalLieBasis L i).1 * 1)) 0) +
          a ^ 2 * softFibreVar (carrierRange L) (matrixPlaq L) β κ
            (stapledFibrePair L (Nf := Nf) ℓ₀ V (canonicalLieBasis L i)
              ((canonicalLieBasis L i).1 * 1) 0))) 0 := by
    intro i
    have hd := (hasDerivAt_weighted_stapled_first_variation_oneParam L (Nf := Nf) (Nc := Nc)
      a β hω hωpos ℓ₀ V (canonicalLieBasis L i) 0).neg
    rwa [coarseCurve_zero_eq L ℓ₀ V (canonicalLieBasis L i)] at hd
  have hsum_hd : HasDerivAt
      (fun τ : ℝ ↦ ∑ i : Fin (lieDim L),
        -(a * softFibreMean (carrierRange L) (matrixPlaq L) β
          (fun U ↦ ω U *
            stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
              (coarseCurve L ℓ₀ V (canonicalLieBasis L i) τ))
          (stapledFibrePair L (Nf := Nf) ℓ₀ V (canonicalLieBasis L i)
            ((canonicalLieBasis L i).1 * 1) τ)))
      (∑ i : Fin (lieDim L),
        -(a * softFibreMean (carrierRange L) (matrixPlaq L) β κ
            (stapledFibrePair L (Nf := Nf) ℓ₀ V (canonicalLieBasis L i)
              ((canonicalLieBasis L i).1 * ((canonicalLieBasis L i).1 * 1)) 0) +
          a ^ 2 * softFibreVar (carrierRange L) (matrixPlaq L) β κ
            (stapledFibrePair L (Nf := Nf) ℓ₀ V (canonicalLieBasis L i)
              ((canonicalLieBasis L i).1 * 1) 0))) 0 := by
    have hfn : (fun τ : ℝ ↦ ∑ i : Fin (lieDim L),
          -(a * softFibreMean (carrierRange L) (matrixPlaq L) β
            (fun U ↦ ω U *
              stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
                (coarseCurve L ℓ₀ V (canonicalLieBasis L i) τ))
            (stapledFibrePair L (Nf := Nf) ℓ₀ V (canonicalLieBasis L i)
              ((canonicalLieBasis L i).1 * 1) τ))) =
        ∑ i : Fin (lieDim L), fun τ : ℝ ↦
          -(a * softFibreMean (carrierRange L) (matrixPlaq L) β
            (fun U ↦ ω U *
              stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
                (coarseCurve L ℓ₀ V (canonicalLieBasis L i) τ))
            (stapledFibrePair L (Nf := Nf) ℓ₀ V (canonicalLieBasis L i)
              ((canonicalLieBasis L i).1 * 1) τ)) := by
      funext τ
      simp only [Finset.sum_apply]
    rw [hfn]
    exact HasDerivAt.sum fun i _ ↦ hEach i
  refine hsum_hd.congr_deriv ?_
  have hmean_sum : (∑ i : Fin (lieDim L),
      softFibreMean (carrierRange L) (matrixPlaq L) β κ
        (stapledFibrePair L (Nf := Nf) ℓ₀ V (canonicalLieBasis L i)
          ((canonicalLieBasis L i).1 * ((canonicalLieBasis L i).1 * 1)) 0)) =
      -(lieDim L : ℝ) +
        ((lieDim L : ℝ) / (L.repDim : ℝ)) *
          softFibreMean (carrierRange L) (matrixPlaq L) β κ
            (fun U ↦ stapledLinkDeficit L U ℓ₀ (V ℓ₀)) := by
    rw [← softFibreMean_finset_sum_eq hs β hκc Finset.univ _
      (fun i _ ↦ continuous_stapledFibrePair L (Nf := Nf) ℓ₀ V (canonicalLieBasis L i) _ 0)]
    have hpt : (fun U : Link4D Nf → carrierRange L ↦ ∑ i : Fin (lieDim L),
          stapledFibrePair L (Nf := Nf) ℓ₀ V (canonicalLieBasis L i)
            ((canonicalLieBasis L i).1 * ((canonicalLieBasis L i).1 * 1)) 0 U) =
        fun U ↦ ((lieDim L : ℝ) / (L.repDim : ℝ)) * stapledLinkDeficit L U ℓ₀ (V ℓ₀) -
          (lieDim L : ℝ) := by
      funext U
      rw [sum_canonicalLieBasis_stapledFibrePair_sq_zero L ℓ₀ V U]
      ring
    rw [hpt, softFibreMean_sub_eq hs β hκc
      (F₁ := fun U ↦ ((lieDim L : ℝ) / (L.repDim : ℝ)) * stapledLinkDeficit L U ℓ₀ (V ℓ₀))
      (F₂ := fun _ ↦ (lieDim L : ℝ))
      (continuous_const.mul (continuous_stapledLinkDeficit_left L (Nf := Nf) ℓ₀ (V ℓ₀)))
      continuous_const,
      softFibreMean_const_mul_eq β κ (fun U ↦ stapledLinkDeficit L U ℓ₀ (V ℓ₀)),
      softFibreMean_const_eq hs β hκc hκpos (lieDim L : ℝ)]
    ring
  simp only [neg_add_rev, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [hmean_sum]
  ring

/-- **`GCSA1c` (`sum_canonicalLieBasis_freeEnergy_hessianTrace_le`).**
    For `0 ≤ a`, dropping the non-negative variance sum lowers the single-link basis Hessian trace
    strictly below the contact bound `(lieDim L) * a` by `(lieDim L / L.repDim) * a` times the
    non-negative fibre mean of `stapledLinkDeficit`, at **every** rung weight `ω`. -/
theorem sum_canonicalLieBasis_freeEnergy_hessianTrace_le
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {a : ℝ} (ha : 0 ≤ a) (β : ℝ) {ω : (Link4D Nf → carrierRange L) → ℝ}
    (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L) :
    ∃ D_tr : ℝ,
      HasDerivAt
        (fun τ : ℝ ↦ ∑ i : Fin (lieDim L),
          -(a * softFibreMean (carrierRange L) (matrixPlaq L) β
            (fun U ↦ ω U *
              stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
                (coarseCurve L ℓ₀ V (canonicalLieBasis L i) τ))
            (stapledFibrePair L (Nf := Nf) ℓ₀ V (canonicalLieBasis L i)
              ((canonicalLieBasis L i).1 * 1) τ))) D_tr 0 ∧
      0 ≤ softFibreMean (carrierRange L) (matrixPlaq L) β
        (fun U ↦ ω U *
          stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
        (fun U ↦ stapledLinkDeficit L U ℓ₀ (V ℓ₀)) ∧
      D_tr ≤ (lieDim L : ℝ) * a -
        ((lieDim L : ℝ) / (L.repDim : ℝ)) * a *
          softFibreMean (carrierRange L) (matrixPlaq L) β
            (fun U ↦ ω U *
              stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
            (fun U ↦ stapledLinkDeficit L U ℓ₀ (V ℓ₀)) ∧
      D_tr ≤ (lieDim L : ℝ) * a := by
  have hs := continuous_matrixPlaq L
  set κ : (Link4D Nf → carrierRange L) → ℝ := fun U ↦
    ω U * stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V
  have hκc : Continuous κ :=
    hω.mul (continuous_stapledBlockKer_left (carrierRange L) (Nf := Nf) (Nc := Nc) hs a V)
  have hκpos : ∀ U, 0 < κ U := fun U ↦
    mul_pos (hωpos U) (stapledBlockKer_pos (carrierRange L) hs a U V)
  have hdef_nn : 0 ≤ softFibreMean (carrierRange L) (matrixPlaq L) β κ
      (fun U ↦ stapledLinkDeficit L U ℓ₀ (V ℓ₀)) := by
    unfold softFibreMean
    exact div_nonneg (WilsonTimeSymmetries4D.ymExpect4D_nonneg (carrierRange L) hs β Nf
      fun U ↦ mul_nonneg (hκpos U).le (stapledLinkDeficit_nonneg L U ℓ₀ (V ℓ₀)))
      (ymExpect4D_pos_of_pos hs β hκc hκpos).le
  have hvar_nn : 0 ≤ a ^ 2 * ∑ i : Fin (lieDim L),
      softFibreVar (carrierRange L) (matrixPlaq L) β κ
        (stapledFibrePair L (Nf := Nf) ℓ₀ V (canonicalLieBasis L i)
          ((canonicalLieBasis L i).1 * 1) 0) :=
    mul_nonneg (sq_nonneg a) (Finset.sum_nonneg fun i _ ↦
      softFibreVar_nonneg hs β hκc hκpos
        (continuous_stapledFibrePair L (Nf := Nf) ℓ₀ V (canonicalLieBasis L i) _ 0))
  have hdrop_nn : 0 ≤ ((lieDim L : ℝ) / (L.repDim : ℝ)) * a *
      softFibreMean (carrierRange L) (matrixPlaq L) β κ
        (fun U ↦ stapledLinkDeficit L U ℓ₀ (V ℓ₀)) :=
    mul_nonneg (mul_nonneg (by positivity) ha) hdef_nn
  refine ⟨_, sum_canonicalLieBasis_weighted_second_variation_zero L a β hω hωpos ℓ₀ V,
    hdef_nn, by linarith, by linarith⟩

end AllRungBasisStiffness

/-! ## Section 2 (`GCSA2`): Non-Abelian Co-Moving Commutator & Adjoint Band Crossing -/

/-- **`GCSA2a` (`stapledLinkAct_exitMove_commutator`).**
    Evaluating Root 1004's `stapledLinkAct_exitMove` at the co-moved coarse field `V ℓ * W ℓ`
    exposes the exact non-abelian group commutator `W ℓ * F * (W ℓ)⁻¹ * F⁻¹` against the far-cell
    intra-block transport `F = fwdTransPath U (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ`: identical to
    `1` when `W ℓ` commutes with `F` (abelian or central turns), and non-trivial otherwise. -/
theorem stapledLinkAct_exitMove_commutator {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : ∀ x y : G, s (x * y) = s (y * x)) (a : ℝ)
    (W V : Link4D Nc → G) (U : Link4D Nf → G) (ℓ : Link4D Nc) :
    stapledLinkAct s a (exitMove hNf W U) ℓ (V ℓ * W ℓ) =
      (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        s ((stapledPathHolonomy U ℓ η σ)⁻¹ *
          (V ℓ * (W ℓ *
            fwdTransPath U (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) η σ *
            (W ℓ)⁻¹ *
            (fwdTransPath U (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) η σ)⁻¹))) := by
  rw [stapledLinkAct_exitMove hNf hs a W U ℓ (V ℓ * W ℓ)]
  refine congrArg ((a / 192) * ·) (Finset.sum_congr rfl fun η _ ↦
    Finset.sum_congr rfl fun σ _ ↦ ?_)
  congr 2
  group

/-- **`GCSA2b` (`simpleLie_exists_noncommuting_basis_generator`).**
    On every compact connected simple Lie group `(G, L)`, strict Killing-Casimir positivity
    `0 < killingRatio L` forces every nonzero `X ∈ rangeTangent L` to have non-vanishing bracket
    `[e_i, X] ≠ 0` with at least one canonical orthonormal generator `e_i` (`PoC-1` vs Foil 1A
    abelian `adjointCasimirSq = 0` and finite-group `finrank = 0`). -/
theorem simpleLie_exists_noncommuting_basis_generator {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {X : Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hX_mem : X ∈ rangeTangent L) (hX_ne : X ≠ 0) :
    0 < killingRatio L * frobNorm X ^ 2 ∧
      ∃ i : Fin (Module.finrank ℝ (rangeTangent L)),
        (canonicalLieBasis L i).1 * X - X * (canonicalLieBasis L i).1 ≠ 0 := by
  have hk_pos : 0 < killingRatio L := killingRatio_pos L
  have hn_pos : 0 < frobNorm X := frobNorm_pos_iff.mpr hX_ne
  have hprod_pos : 0 < killingRatio L * frobNorm X ^ 2 :=
    mul_pos hk_pos (sq_pos_of_pos hn_pos)
  refine ⟨hprod_pos, ?_⟩
  have hcas := adjointCasimirSq_eq_killingRatio L (canonicalLieBasis L)
    (span_canonicalLieBasis L) hX_mem
  by_contra hall
  push Not at hall
  have hzero : adjointCasimirSq (canonicalLieBasis L) X = 0 := by
    unfold adjointCasimirSq
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hall i, frobNorm_zero, zero_pow two_ne_zero]
  rw [hzero] at hcas
  linarith

/-- One-step `d`-dimensional (`d ≥ 4`) effective stiffness recursion `2^(d - 4) * κ - δ_adj`
    (`PoC-2`). -/
def bandStepDim (d : ℕ) (δ_adj κ : ℝ) : ℝ :=
  ((2 : ℝ) ^ (d - 4)) * κ - δ_adj

/-- `n`-rung iterate of `bandStepDim d δ_adj` starting at `κ₀`. -/
def iterBandStepDim (d : ℕ) (δ_adj κ₀ : ℝ) : ℕ → ℝ
  | 0 => κ₀
  | n + 1 => bandStepDim d δ_adj (iterBandStepDim d δ_adj κ₀ n)

private lemma iterBandStepDim_four_eq (δ_adj κ₀ : ℝ) :
    ∀ n : ℕ, iterBandStepDim 4 δ_adj κ₀ n = κ₀ - (n : ℝ) * δ_adj
  | 0 => by simp [iterBandStepDim]
  | n + 1 => by
      simp only [iterBandStepDim, bandStepDim, Nat.sub_self, pow_zero, one_mul,
        iterBandStepDim_four_eq δ_adj κ₀ n, Nat.cast_add, Nat.cast_one]
      ring

/-- **`GCSA2c` (`fourDim_band_crossing_of_pos_decrement`).**
    In `d = 4` (`2^(4 - 4) = 1`), any positive non-abelian adjoint decrement `0 < δ_adj` drives
    `iterBandStepDim 4 δ_adj κ_hi` across `[κ_lo, κ_hi]` into `≤ κ_lo` in at most
    `⌈(κ_hi - κ_lo) / δ_adj⌉₊` rungs (`PoC-2` `4D SU(2)`). -/
theorem fourDim_band_crossing_of_pos_decrement {δ_adj : ℝ} (hδ : 0 < δ_adj)
    (κ_hi κ_lo : ℝ) :
    iterBandStepDim 4 δ_adj κ_hi (Nat.ceil ((κ_hi - κ_lo) / δ_adj)) ≤ κ_lo := by
  rw [iterBandStepDim_four_eq]
  have hceil : (κ_hi - κ_lo) / δ_adj ≤ (Nat.ceil ((κ_hi - κ_lo) / δ_adj) : ℝ) :=
    Nat.le_ceil _
  have hmul : κ_hi - κ_lo ≤ (Nat.ceil ((κ_hi - κ_lo) / δ_adj) : ℝ) * δ_adj :=
    (div_le_iff₀ hδ).mp hceil
  linarith

/-- **`GCSA2d` (`abelian_zero_decrement_stalls_foil`).**
    Foil 2A (`PoC-2` `4D U(1)`): in `d = 4` with zero adjoint decrement `δ_adj = 0`,
    `iterBandStepDim 4 0 κ₀ n = κ₀` stalls identically at `κ₀ > κ_lo` for every rung `n`. -/
theorem abelian_zero_decrement_stalls_foil (κ₀ : ℝ) (n : ℕ) :
    iterBandStepDim 4 0 κ₀ n = κ₀ := by
  rw [iterBandStepDim_four_eq, mul_zero, sub_zero]

/-- **`GCSA2e` (`fiveDim_doubling_diverges_foil`).**
    Foil 2B (`PoC-2` `5D SU(2)`): in `d = 5` (`2^(5 - 4) = 2`), whenever `δ_adj < κ₀`,
    `iterBandStepDim 5 δ_adj κ₀ n = 2^n * (κ₀ - δ_adj) + δ_adj` grows strictly above `κ₀` and never
    enters `(0, κ_lo]` for `κ_lo ≤ κ₀`. -/
theorem fiveDim_doubling_diverges_foil (δ_adj κ₀ : ℝ) :
    ∀ n : ℕ, iterBandStepDim 5 δ_adj κ₀ n = (2 : ℝ) ^ n * (κ₀ - δ_adj) + δ_adj
  | 0 => by simp [iterBandStepDim]
  | n + 1 => by
      simp only [iterBandStepDim, bandStepDim, show 5 - 4 = 1 by decide,
        fiveDim_doubling_diverges_foil δ_adj κ₀ n, pow_succ]
      ring

/-! ## Section 3 (`GCSA3`): Unconditional Soft-Tail + Top-Window `BaseCellsOscHyp` & S2 Weld -/

/-- Explicit strictly positive low-rung sharpness `1 / (4718592 * max b 1)` ensuring
    `256 * softAlpha (softTailSharpness b) b ≤ 1 / 2` for every `b ≥ 0`. -/
def softTailSharpness (b : ℝ) : ℝ :=
  1 / (4718592 * max b 1)

/-- `softTailSharpness b` is strictly positive for every `b : ℝ`. -/
theorem softTailSharpness_pos (b : ℝ) : 0 < softTailSharpness b := by
  unfold softTailSharpness
  have hm : 0 < max b 1 := lt_of_lt_of_le one_pos (le_max_right b 1)
  positivity

/-- **`GCSA3a` (`twoHundredFiftySix_mul_softAlpha_softTailSharpness_le`).**
    For every `0 ≤ b`, `softTailSharpness b` satisfies `0 ≤ softAlpha (softTailSharpness b) b`,
    `softAlpha (softTailSharpness b) b ≤ 1 / 512`, and
    `256 * softAlpha (softTailSharpness b) b ≤ 1 / 2`. -/
theorem twoHundredFiftySix_mul_softAlpha_softTailSharpness_le {b : ℝ} (hb : 0 ≤ b) :
    0 ≤ softAlpha (softTailSharpness b) b ∧
      softAlpha (softTailSharpness b) b ≤ 1 / 512 ∧
      256 * softAlpha (softTailSharpness b) b ≤ 1 / 2 := by
  have ha_pos : 0 < softTailSharpness b := softTailSharpness_pos b
  have hm_pos : 0 < max b 1 := lt_of_lt_of_le one_pos (le_max_right b 1)
  have hnn : 0 ≤ softAlpha (softTailSharpness b) b := by
    rw [softAlpha_eq]
    have hexp : Real.exp (-(8 * (softTailSharpness b * b))) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have : 0 ≤ 8 * (softTailSharpness b * b) := by positivity
      linarith
    linarith
  have hprod : softTailSharpness b * b ≤ 1 / 4718592 := by
    unfold softTailSharpness
    calc (1 / (4718592 * max b 1)) * b
        ≤ (1 / (4718592 * max b 1)) * max b 1 :=
          mul_le_mul_of_nonneg_left (le_max_left b 1) (by positivity)
      _ = 1 / 4718592 := by
          field_simp [hm_pos.ne']
  have hle : softAlpha (softTailSharpness b) b ≤ 1 / 512 := by
    have h1 := softAlpha_le (softTailSharpness b) b
    linarith
  exact ⟨hnn, hle, by linarith⟩

/-- Positive-sharpness soft-tail + arbitrary top-window sharpness schedule for a ladder of total
    height `r`: rung `0` carries `a_bot`, low rungs `1 ≤ i < r - J_band` carry
    `softTailSharpness b > 0`, and the top `J_band` rungs `r - J_band ≤ i` carry `a_top`. -/
def softTailTopWindowSeq (b : ℝ) (J_band : ℕ) (a_bot : ℝ) (a_top : ℕ → ℝ) (r : ℕ)
    (i : ℕ) : ℝ :=
  if i = 0 then a_bot
  else if i + J_band < r then softTailSharpness b
  else a_top (i + J_band - r)

/-- Closed-form prefactor of `softBlock_factor_le` at base sharpness `a_bot` and `1 - α ≥ 1 / 2`. -/
def softTailPrefactor (b a_bot : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] : ℝ :=
  8388608 * (∏ μ : Fin 4, (Nc μ : ℝ)) ^ 2 *
    ((Real.exp (2 * (|a_bot| * b) * (Fintype.card (Link4D Nc) : ℝ)) -
        Real.exp (-(2 * (|a_bot| * b) * (Fintype.card (Link4D Nc) : ℝ)))) /
      Real.exp (-(2 * (|a_bot| * b) * (Fintype.card (Link4D Nc) : ℝ))))

/-- Constructive low-block depth threshold `n₀ := ⌈max (softTailPrefactor b a_bot Nc) 1⌉₊`
    above which `16^(n + 2) * (1 - softLam^2) ≤ 1` holds via `n < 2^n`. -/
def softTailCutoffDepth (b a_bot : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] : ℕ :=
  Nat.ceil (max (softTailPrefactor b a_bot Nc) 1)

/-- Explicit `r, β, a_top`-independent base oscillation bound
    `12 * max b 0 * (∏ μ, Nc μ) * 16^(softTailCutoffDepth b a_bot Nc + 2 + J_band)`. -/
def softTailUniformOscBound (b : ℝ) (J_band : ℕ) (a_bot : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] : ℝ :=
  12 * max b 0 * (∏ μ : Fin 4, (Nc μ : ℝ)) *
    (16 : ℝ) ^ (softTailCutoffDepth b a_bot Nc + 2 + J_band)

private lemma prod_scaleBox4D_eq_pow16 (r : ℕ) (Nc : Fin 4 → ℕ) :
    (∏ μ : Fin 4, ((scaleBox4D r Nc μ : ℕ) : ℝ)) =
      (16 : ℝ) ^ r * ∏ μ : Fin 4, (Nc μ : ℝ) := by
  have h1 : ∀ μ : Fin 4, ((scaleBox4D r Nc μ : ℕ) : ℝ) = (2 : ℝ) ^ r * (Nc μ : ℝ) := by
    intro μ
    rw [scaleBox4D_apply]
    push_cast
    rfl
  simp_rw [h1]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h24 : ((2 : ℝ) ^ r) ^ 4 = (16 : ℝ) ^ r := by
    rw [← pow_mul, mul_comm r 4, pow_mul]
    norm_num
  rw [h24]

private lemma plaqSum_levelBlock_oscLe_of_bound {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r j : ℕ) :
    OscLe (levelBlock s aSeq β Nc r j (plaqSum s))
      (12 * b * (∏ μ : Fin 4, (Nc μ : ℝ)) * (16 : ℝ) ^ r) := by
  have hrange : ∀ U : Link4D (scaleBox4D r Nc) → G,
      -(6 * b * (∏ μ : Fin 4, (Nc μ : ℝ)) * (16 : ℝ) ^ r) ≤ plaqSum s U ∧
        plaqSum s U ≤ 6 * b * (∏ μ : Fin 4, (Nc μ : ℝ)) * (16 : ℝ) ^ r := by
    intro U
    have habs := abs_plaqSum_le (N := scaleBox4D r Nc) hb U
    rw [prod_scaleBox4D_eq_pow16 r Nc] at habs
    have hpair := abs_le.mp habs
    constructor <;> linarith [hpair.1, hpair.2]
  refine (levelBlock_oscLe_of_range hs aSeq β Nc r j (continuous_plaqSum hs) hrange).mono ?_
  linarith

/-- **`GCSA3b` (`baseCellsOsc_softTailTopWindow_unconditional`).**
    For every compact group `G`, continuous `s` with `|s g| ≤ b`, base box `Nc`, base sharpness
    `a_bot`, top-window depth `J_band`, and arbitrary top-window sharpnesses `a_top`,
    `BaseCellsOscHyp` holds **unconditionally** (`C = 1`, `K₀ = softTailUniformOscBound`) for
    **every** ladder height `r : ℕ` and **every** coupling `β : ℝ`. -/
theorem baseCellsOsc_softTailTopWindow_unconditional {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (J_band : ℕ) (a_bot : ℝ) (a_top : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) :
    BaseCellsOscHyp s (softTailTopWindowSeq b J_band a_bot a_top r) β Nc r
      (softTailUniformOscBound b J_band a_bot Nc) 1 := by
  have hb0 : 0 ≤ b := (abs_nonneg (s 1)).trans (hb 1)
  have hmax_b : max b 0 = b := max_eq_left hb0
  have hV_pos : 0 < ∏ μ : Fin 4, (Nc μ : ℝ) :=
    Finset.prod_pos fun μ _ ↦ Nat.cast_pos.mpr (NeZero.pos (Nc μ))
  set aSeq := softTailTopWindowSeq b J_band a_bot a_top r
  set n₀ := softTailCutoffDepth b a_bot Nc
  set K₀ := softTailUniformOscBound b J_band a_bot Nc
  refine ⟨Unit, inferInstance, fun _ ↦ plaqSum s, fun _ ↦ continuous_plaqSum hs,
    fun U ↦ by simp, by decide, fun _ ↦ ?_⟩
  by_cases hr : r < n₀ + 2 + J_band
  · refine (plaqSum_levelBlock_oscLe_of_bound hs hb aSeq β Nc r 0).mono ?_
    unfold K₀ softTailUniformOscBound
    rw [hmax_b]
    have hpow : (16 : ℝ) ^ r ≤ (16 : ℝ) ^ (n₀ + 2 + J_band) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt hr)
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  · have hr_ge : n₀ + 2 + J_band ≤ r := Nat.not_lt.mp hr
    set n : ℕ := r - (J_band + 2)
    have hn_ge : n₀ ≤ n := by omega
    have hr_eq : r = (n + 2) + J_band := by omega
    have hJ : n + 2 ≤ r := by omega
    have h1J : 1 < n + 2 := by omega
    obtain ⟨hα0, hα512, h256α⟩ := twoHundredFiftySix_mul_softAlpha_softTailSharpness_le hb0
    have hα_lt : softAlpha (softTailSharpness b) b < 1 := by linarith
    have hamax0 : 0 ≤ softTailSharpness b := (softTailSharpness_pos b).le
    have hamax : ∀ i, 1 ≤ i → i < n + 2 → |aSeq i| ≤ softTailSharpness b := by
      intro i hi1 hi2
      have hi0 : i ≠ 0 := by omega
      have hilt : i + J_band < r := by omega
      have ha_eq : aSeq i = softTailSharpness b := by
        dsimp [aSeq, softTailTopWindowSeq]
        rw [ite_eq_right hi0, ite_eq_left hilt]
      rw [ha_eq, abs_of_pos (softTailSharpness_pos b)]
    have hoscJ := plaqSum_levelBlock_oscLe_of_bound hs hb aSeq β Nc r (n + 2)
    have hsoft := levelBlock_zero_oscLe_of_softBlock hs hb aSeq β Nc r (n + 2) hJ h1J
      hamax0 hamax hα_lt (continuous_plaqSum hs) hoscJ
    refine hsoft.mono ?_
    have hfac := softBlock_factor_le hs hb aSeq Nc r n hJ hamax0 hamax hα_lt
    have ha0 : aSeq 0 = a_bot := by simp [aSeq, softTailTopWindowSeq]
    have hbotHi : botHi aSeq b Nc =
        Real.exp (2 * (|a_bot| * b) * (Fintype.card (Link4D Nc) : ℝ)) := by
      unfold botHi
      rw [ha0]
    have hbotLo : botLo aSeq b Nc =
        Real.exp (-(2 * (|a_bot| * b) * (Fintype.card (Link4D Nc) : ℝ))) := by
      unfold botLo
      rw [ha0]
    have hdiff_nn : 0 ≤ (botHi aSeq b Nc - botLo aSeq b Nc) / botLo aSeq b Nc := by
      apply div_nonneg _ (botLo_pos aSeq b Nc).le
      rw [hbotHi, hbotLo]
      have harg : -(2 * (|a_bot| * b) * (Fintype.card (Link4D Nc) : ℝ)) ≤
          2 * (|a_bot| * b) * (Fintype.card (Link4D Nc) : ℝ) := by
        have : 0 ≤ 2 * (|a_bot| * b) * (Fintype.card (Link4D Nc) : ℝ) := by positivity
        linarith
      linarith [Real.exp_le_exp.mpr harg]
    have hpre_eq : 2 * (4194304 * (∏ μ : Fin 4, (Nc μ : ℝ)) ^ 2 *
        ((botHi aSeq b Nc - botLo aSeq b Nc) / botLo aSeq b Nc)) =
        softTailPrefactor b a_bot Nc := by
      unfold softTailPrefactor
      rw [hbotHi, hbotLo]
      ring
    have h1sub : (1 / 2 : ℝ) ≤ 1 - softAlpha (softTailSharpness b) b := by linarith
    have hpow_half : (256 * softAlpha (softTailSharpness b) b) ^ n ≤ (1 / 2 : ℝ) ^ n :=
      pow_le_pow_left₀ (by positivity) h256α n
    have hfac_le_pre : (16 : ℝ) ^ (n + 2) *
        (1 - softLam aSeq b (softTailSharpness b) Nc r (n + 2) ^ 2) ≤
        softTailPrefactor b a_bot Nc * (1 / 2 : ℝ) ^ n := by
      have hA_nn : 0 ≤ 4194304 * (∏ μ : Fin 4, (Nc μ : ℝ)) ^ 2 *
          ((botHi aSeq b Nc - botLo aSeq b Nc) / botLo aSeq b Nc) := by positivity
      calc (16 : ℝ) ^ (n + 2) *
            (1 - softLam aSeq b (softTailSharpness b) Nc r (n + 2) ^ 2)
          ≤ 4194304 * (∏ μ : Fin 4, (Nc μ : ℝ)) ^ 2 *
              ((botHi aSeq b Nc - botLo aSeq b Nc) / botLo aSeq b Nc) *
              (256 * softAlpha (softTailSharpness b) b) ^ n /
              (1 - softAlpha (softTailSharpness b) b) := hfac
        _ ≤ 4194304 * (∏ μ : Fin 4, (Nc μ : ℝ)) ^ 2 *
              ((botHi aSeq b Nc - botLo aSeq b Nc) / botLo aSeq b Nc) *
              (256 * softAlpha (softTailSharpness b) b) ^ n / (1 / 2 : ℝ) := by
            refine div_le_div_of_nonneg_left ?_ (by norm_num) h1sub
            exact mul_nonneg hA_nn (pow_nonneg (by positivity) n)
        _ = (2 * (4194304 * (∏ μ : Fin 4, (Nc μ : ℝ)) ^ 2 *
              ((botHi aSeq b Nc - botLo aSeq b Nc) / botLo aSeq b Nc))) *
              (256 * softAlpha (softTailSharpness b) b) ^ n := by ring
        _ = softTailPrefactor b a_bot Nc * (256 * softAlpha (softTailSharpness b) b) ^ n := by
            rw [hpre_eq]
        _ ≤ softTailPrefactor b a_bot Nc * (1 / 2 : ℝ) ^ n := by
            have hpre_nn : 0 ≤ softTailPrefactor b a_bot Nc := by rw [← hpre_eq]; positivity
            exact mul_le_mul_of_nonneg_left hpow_half hpre_nn
    have hpre_pow_le_one : softTailPrefactor b a_bot Nc * (1 / 2 : ℝ) ^ n ≤ 1 := by
      have h1 : softTailPrefactor b a_bot Nc ≤ (n₀ : ℝ) :=
        (le_max_left _ 1).trans (Nat.le_ceil _)
      have h2 : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
      have h3 : (n : ℝ) < (2 : ℝ) ^ n := by
        have hlt : n < 2 ^ n := Nat.lt_two_pow_self
        exact_mod_cast hlt
      have hpow2_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hhalf_eq : (1 / 2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ := by
        rw [one_div, inv_pow]
      rw [hhalf_eq, ← div_eq_mul_inv, div_le_one hpow2_pos]
      linarith
    have hfac_le_one : (16 : ℝ) ^ (n + 2) *
        (1 - softLam aSeq b (softTailSharpness b) Nc r (n + 2) ^ 2) ≤ 1 :=
      hfac_le_pre.trans hpre_pow_le_one
    have hrew : (1 - softLam aSeq b (softTailSharpness b) Nc r (n + 2) ^ 2) *
          (12 * b * (∏ μ : Fin 4, (Nc μ : ℝ)) * (16 : ℝ) ^ r) =
        ((16 : ℝ) ^ (n + 2) *
          (1 - softLam aSeq b (softTailSharpness b) Nc r (n + 2) ^ 2)) *
          (12 * b * (∏ μ : Fin 4, (Nc μ : ℝ)) * (16 : ℝ) ^ J_band) := by
      rw [hr_eq, pow_add]
      ring
    rw [hrew]
    calc ((16 : ℝ) ^ (n + 2) *
            (1 - softLam aSeq b (softTailSharpness b) Nc r (n + 2) ^ 2)) *
            (12 * b * (∏ μ : Fin 4, (Nc μ : ℝ)) * (16 : ℝ) ^ J_band)
        ≤ 1 * (12 * b * (∏ μ : Fin 4, (Nc μ : ℝ)) * (16 : ℝ) ^ J_band) :=
          mul_le_mul_of_nonneg_right hfac_le_one (by positivity)
      _ ≤ K₀ := by
          rw [one_mul]
          unfold K₀ softTailUniformOscBound
          rw [hmax_b]
          have hpowJ : (16 : ℝ) ^ J_band ≤ (16 : ℝ) ^ (n₀ + 2 + J_band) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          exact mul_le_mul_of_nonneg_left hpowJ (by positivity)

/-- Single reference-field pinned-block mismatch hypothesis on the positive soft-tail + top-window
    ladders (`BaseCellsOscHyp`, stiff-rung `(A4)`, and band-count hypotheses completely removed). -/
def SoftTailTopWindowPinnedMismatchHyp (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : Prop :=
  ∃ (M_b : ℕ) (_ : NeZero M_b) (J_band : ℕ) (a_bot : ℝ) (ρ : ℝ),
    0 ≤ ρ ∧
    ∀ (k : ℕ) (β : ℝ),
      lastColdOf G L (2 ^ k * M_b) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M_b) ≤ 1 / 75 →
      ∃ (a_top_h a_top_f : ℕ → ℝ)
        (V₀_h : Link4D (boxHalf4D M_b) → G) (V₀_f : Link4D (boxFull4D M_b) → G),
        |2 * pinnedBlock L.carrier.wilsonPlaq
              (softTailTopWindowSeq (L.repDim : ℝ) J_band a_bot a_top_h k)
              β (boxHalf4D M_b) k (plaqSum L.carrier.wilsonPlaq) V₀_h -
            pinnedBlock L.carrier.wilsonPlaq
              (softTailTopWindowSeq (L.repDim : ℝ) J_band a_bot a_top_f k)
              β (boxFull4D M_b) k (plaqSum L.carrier.wilsonPlaq) V₀_f| ≤
          ρ * ((k : ℝ) + 1)

/-- **`GCSA3c` (`unboundedCold_of_softTailTopWindow_pinnedMismatch`).**
    Welds `baseCellsOsc_softTailTopWindow_unconditional` directly into Root 975's
    `unboundedCold_of_baseCells_osc`: `UnboundedCold` follows from
    `SoftTailTopWindowPinnedMismatchHyp` alone. -/
theorem unboundedCold_of_softTailTopWindow_pinnedMismatch (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hmis : SoftTailTopWindowPinnedMismatchHyp G L) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  obtain ⟨M_b, hMb, J_band, a_bot, ρ, hρ, hreg⟩ := hmis
  have hs := L.carrier.continuous_wilsonPlaq
  have hb : ∀ g : G, |L.carrier.wilsonPlaq g| ≤ (L.repDim : ℝ) := fun g ↦
    abs_charPlaq_le_dim G L.carrier.rep g
  have hd_pos : (0 : ℝ) < (L.repDim : ℝ) := by
    have h2 := L.hrepDim
    exact_mod_cast (by omega : 0 < L.repDim)
  set K_h := softTailUniformOscBound (L.repDim : ℝ) J_band a_bot (boxHalf4D M_b)
  set K_f := softTailUniformOscBound (L.repDim : ℝ) J_band a_bot (boxFull4D M_b)
  set K₀ := max K_h K_f
  have hKh_pos : 0 < K_h := by
    unfold K_h softTailUniformOscBound
    rw [max_eq_left hd_pos.le]
    have hV : 0 < ∏ μ : Fin 4, ((boxHalf4D M_b μ : ℕ) : ℝ) :=
      Finset.prod_pos fun μ _ ↦ Nat.cast_pos.mpr (NeZero.pos (boxHalf4D M_b μ))
    positivity
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le hKh_pos (le_max_left _ _)
  have hc_pos : 0 < ((1 : ℕ) + (1 : ℕ) / 2 : ℝ) * (2 * K₀) + ρ := by
    push_cast
    positivity
  refine unboundedCold_of_baseCells_osc L (M_b := M_b) (C_h := 1) (C_f := 1) (ρ := ρ)
    hK₀_pos.le hc_pos fun k β hβ hcold ↦ ?_
  obtain ⟨a_top_h, a_top_f, V₀_h, V₀_f, hsh⟩ := hreg k β hβ hcold
  obtain ⟨ι_h, hF_h, φ_h, hc_h, hs_h, hcard_h, ho_h⟩ :=
    baseCellsOsc_softTailTopWindow_unconditional hs hb J_band a_bot a_top_h β (boxHalf4D M_b) k
  obtain ⟨ι_f, hF_f, φ_f, hc_f, hs_f, hcard_f, ho_f⟩ :=
    baseCellsOsc_softTailTopWindow_unconditional hs hb J_band a_bot a_top_f β (boxFull4D M_b) k
  refine ⟨softTailTopWindowSeq (L.repDim : ℝ) J_band a_bot a_top_h k,
    softTailTopWindowSeq (L.repDim : ℝ) J_band a_bot a_top_f k, V₀_h, V₀_f,
    ⟨ι_h, hF_h, φ_h, hc_h, hs_h, hcard_h, fun c ↦ (ho_h c).mono (le_max_left _ _)⟩,
    ⟨ι_f, hF_f, φ_f, hc_f, hs_f, hcard_f, fun c ↦ (ho_f c).mono (le_max_right _ _)⟩,
    hsh⟩

/-- **`GCSA3d` (`oneColdBox_S2_of_softTailTopWindow_pinnedMismatch`).**
    Direct S2 entrance discharge from `SoftTailTopWindowPinnedMismatchHyp`: produces `N₁ > 0`
    with `uvTwoLoopEntranceThreshold F_sc L.repDim C_rem ≤ lastColdOf G L N₁`, inhabits
    `CompactWindowColdGainHyp`, and produces `m_anchor` with
    `uvTwoLoopEntranceThreshold F_sc L.repDim C_rem ≤ dyadicLastColdSchedule G L M₀ m_anchor`. -/
theorem oneColdBox_S2_of_softTailTopWindow_pinnedMismatch (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ}
    (F_sc : FaithfulGaugeCarrier G d)
    {M₀ : ℕ} (hM₀ : 0 < M₀) (C_rem : ℝ)
    (hmis : SoftTailTopWindowPinnedMismatchHyp G L) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
    (∃ N₁ : ℕ, 0 < N₁ ∧
      uvTwoLoopEntranceThreshold F_sc L.repDim C_rem ≤ lastColdOf G L N₁) ∧
    CompactWindowColdGainHyp L (dobrushinColdCeiling L.repDim)
      (uvTwoLoopEntranceThreshold F_sc L.repDim C_rem) ∧
    (∃ m_anchor : ℕ,
      uvTwoLoopEntranceThreshold F_sc L.repDim C_rem ≤
        dyadicLastColdSchedule G L M₀ m_anchor) := by
  have hunb := unboundedCold_of_softTailTopWindow_pinnedMismatch G L hmis
  set β_uv := uvTwoLoopEntranceThreshold F_sc L.repDim C_rem
  have htend_N := (unboundedCold_iff_tendsto_lastColdOf G L).mp hunb
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (tendsto_atTop.mp htend_N (β_uv + 1))
  set N₁ : ℕ := max 1 N₀
  have hN₁ : 0 < N₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 N₀)
  have hgt : β_uv < lastColdOf G L N₁ :=
    lt_of_lt_of_le (by linarith) (hN₀ N₁ (le_max_right 1 N₀))
  have hgain : CompactWindowColdGainHyp L (dobrushinColdCeiling L.repDim) β_uv :=
    compactWindowColdGain_dobrushin_uvEntrance_of_lastColdOf_gt L F_sc C_rem hN₁ hgt
  have htend_dyad : Tendsto (dyadicLastColdSchedule G L M₀) atTop atTop := by
    unfold dyadicLastColdSchedule
    have h2_ge : ∀ m : ℕ, m ≤ 2 ^ m * M₀ := fun m ↦
      (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.le_mul_of_pos_right _ hM₀)
    exact htend_N.comp (tendsto_atTop_mono h2_ge tendsto_id)
  obtain ⟨m_anchor, hm_anchor⟩ := (tendsto_atTop.mp htend_dyad β_uv).exists
  exact ⟨hunb, ⟨N₁, hN₁, hgt.le⟩, hgain, ⟨m_anchor, hm_anchor⟩⟩

/-! ## Sections 4 to 6 (`HIBP1`, `HIBP2`, `HIBP3`): the single-link Haar identity, the floor of
the misalignment at every rung, and the expected softening of the Hessian trace

The misalignment of the stapled paths of a coarse link is `stapledLinkDeficit L U ℓ₀ v` of
`IntegratedSliceSecondVariationAtEveryFineWeight4D`, as in Section 1. -/

open Aperanton.WilsonTimeSymmetries4D Aperanton.LieExpHaarJacobian4D

section SingleLinkHaarIBP

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Average 192-wire stapled trace pairing `Re Tr(A · Γ_{η,σ}(U)⁻¹ · v)` at fine configuration
    `U`, coarse bond `ℓ₀`, matrix `A`, and coarse link value `v`. -/
def wirePathForce (L : IsCompactConnectedSimpleLieGroup G) {Nf Nc : Fin 4 → ℕ}
    (U : Link4D Nf → carrierRange L) (ℓ₀ : Link4D Nc)
    (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (v : carrierRange L) : ℝ :=
  (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D ℓ₀.2, ∑ σ : Equiv.Perm (Fin 4),
    trPair L A ((stapledPathHolonomy U ℓ₀ η σ)⁻¹ * v)

private lemma wirePathForce_one_eq_sub_deficit (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → carrierRange L) (ℓ₀ : Link4D Nc)
    (v : carrierRange L) :
    wirePathForce L U ℓ₀ 1 v = (L.repDim : ℝ) - stapledLinkDeficit L U ℓ₀ v := by
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  unfold wirePathForce stapledLinkDeficit
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard_perm,
    card_faceOffsets4D ℓ₀.2, nsmul_eq_mul, ← matrixPlaq_eq_trPair L]
  ring

private lemma stapledLinkAct_eq_mul_wirePathForce_one (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (a : ℝ) (U : Link4D Nf → carrierRange L) (ℓ₀ : Link4D Nc)
    (v : carrierRange L) :
    stapledLinkAct (matrixPlaq L) a U ℓ₀ v = a * wirePathForce L U ℓ₀ 1 v := by
  rw [stapledLinkAct_def]
  unfold wirePathForce
  simp only [← matrixPlaq_eq_trPair L]
  ring

private lemma continuous_wirePathForce_right (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → carrierRange L) (ℓ₀ : Link4D Nc)
    (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) :
    Continuous (wirePathForce L U ℓ₀ A) := by
  unfold wirePathForce
  exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
    continuous_finsetSum _ fun σ _ ↦
      (continuous_trPair L A).comp (continuous_const.mul continuous_id))

private lemma abs_wirePathForce_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → carrierRange L) (ℓ₀ : Link4D Nc)
    (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (v : carrierRange L) :
    |wirePathForce L U ℓ₀ A v| ≤ entrySum A := by
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  unfold wirePathForce
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 192)]
  have hsum : |∑ η ∈ faceOffsets4D ℓ₀.2, ∑ σ : Equiv.Perm (Fin 4),
      trPair L A ((stapledPathHolonomy U ℓ₀ η σ)⁻¹ * v)| ≤ 192 * entrySum A := by
    calc |∑ η ∈ faceOffsets4D ℓ₀.2, ∑ σ : Equiv.Perm (Fin 4),
            trPair L A ((stapledPathHolonomy U ℓ₀ η σ)⁻¹ * v)|
        ≤ ∑ η ∈ faceOffsets4D ℓ₀.2, |∑ σ : Equiv.Perm (Fin 4),
            trPair L A ((stapledPathHolonomy U ℓ₀ η σ)⁻¹ * v)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ η ∈ faceOffsets4D ℓ₀.2, ∑ σ : Equiv.Perm (Fin 4),
            |trPair L A ((stapledPathHolonomy U ℓ₀ η σ)⁻¹ * v)| :=
          Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _η ∈ faceOffsets4D ℓ₀.2, ∑ _σ : Equiv.Perm (Fin 4), entrySum A :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ abs_trPair_le L A _
      _ = 192 * entrySum A := by
          simp only [Finset.sum_const, Finset.card_univ, hcard_perm, card_faceOffsets4D ℓ₀.2,
            nsmul_eq_mul]
          ring
  linarith

/-- **`HIBP1b` (`hasDerivAt_wirePathForce_oneParam`).**
    Right-translation derivative of `wirePathForce` along `v * oneParam L X t`. -/
theorem hasDerivAt_wirePathForce_oneParam (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → carrierRange L) (ℓ₀ : Link4D Nc)
    (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (X : rangeTangent L)
    (v : carrierRange L) (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ wirePathForce L U ℓ₀ A (v * oneParam L X t))
      (wirePathForce L U ℓ₀ (X.1 * A) (v * oneParam L X τ)) τ := by
  unfold wirePathForce
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ η ∈ faceOffsets4D ℓ₀.2, ∑ σ : Equiv.Perm (Fin 4),
        trPair L A ((stapledPathHolonomy U ℓ₀ η σ)⁻¹ * (v * oneParam L X t)))
      (∑ η ∈ faceOffsets4D ℓ₀.2, ∑ σ : Equiv.Perm (Fin 4),
        trPair L (X.1 * A) ((stapledPathHolonomy U ℓ₀ η σ)⁻¹ * (v * oneParam L X τ))) τ := by
    refine HasDerivAt.fun_sum fun η _ ↦ HasDerivAt.fun_sum fun σ _ ↦ ?_
    have hfn : (fun t : ℝ ↦ trPair L A ((stapledPathHolonomy U ℓ₀ η σ)⁻¹ * (v * oneParam L X t))) =
        fun t : ℝ ↦ trPair L A (((stapledPathHolonomy U ℓ₀ η σ)⁻¹ * v) * oneParam L X t) :=
      funext fun t ↦ by rw [mul_assoc]
    rw [hfn, ← mul_assoc]
    exact hasDerivAt_trPair L A ((stapledPathHolonomy U ℓ₀ η σ)⁻¹ * v) X τ
  exact HasDerivAt.const_mul (1 / 192 : ℝ) hsum

/-- **`HIBP1c` (`stapledLinkKer_haar_force_identity_along`).**
    Exact single-link Haar Schwinger-Dyson identity for `stapledLinkKer` at every fixed fine
    configuration `U`, coarse bond `ℓ₀`, sharpness `a`, and Lie-algebra vector `X`. -/
theorem stapledLinkKer_haar_force_identity_along (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → carrierRange L) (ℓ₀ : Link4D Nc)
    (a : ℝ) (X : rangeTangent L) :
    (∫ v : carrierRange L,
      stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v *
        (wirePathForce L U ℓ₀ (X.1 * X.1) v + a * (wirePathForce L U ℓ₀ X.1 v) ^ 2)
        ∂(probHaar (carrierRange L))) = 0 := by
  have hs := continuous_matrixPlaq L
  have hZ : 0 < stapledLinkNorm (carrierRange L) (matrixPlaq L) a U ℓ₀ :=
    stapledLinkNorm_pos (carrierRange L) hs a U ℓ₀
  let g : carrierRange L → ℝ := fun w ↦
    Real.exp (a * wirePathForce L U ℓ₀ 1 w) * wirePathForce L U ℓ₀ X.1 w
  have hg_c : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_wirePathForce_right L U ℓ₀ 1))).mul
      (continuous_wirePathForce_right L U ℓ₀ X.1)
  have hconst_int : ∀ τ : ℝ,
      (∫ v : carrierRange L, g (v * oneParam L X τ) ∂(probHaar (carrierRange L))) =
        ∫ w : carrierRange L, g w ∂(probHaar (carrierRange L)) := by
    intro τ
    have hmp : MeasurePreserving (fun v : carrierRange L ↦ v * oneParam L X τ)
        (probHaar (carrierRange L)) (probHaar (carrierRange L)) := by
      have hb := measurePreserving_bilateral_mul (carrierRange L) 1 (oneParam L X τ)
      simpa [one_mul] using hb
    have hsm : AEStronglyMeasurable g
        (Measure.map (fun v : carrierRange L ↦ v * oneParam L X τ)
          (probHaar (carrierRange L))) := by
      rw [hmp.map_eq]
      exact hg_c.aestronglyMeasurable
    have hmap := integral_map hmp.measurable.aemeasurable hsm
    rw [hmp.map_eq] at hmap
    exact hmap.symm
  have hderiv_zero : HasDerivAt
      (fun τ : ℝ ↦ ∫ v : carrierRange L, g (v * oneParam L X τ)
        ∂(probHaar (carrierRange L))) 0 0 := by
    have heq : (fun τ : ℝ ↦ ∫ v : carrierRange L, g (v * oneParam L X τ)
          ∂(probHaar (carrierRange L))) =
        fun _ ↦ ∫ w : carrierRange L, g w ∂(probHaar (carrierRange L)) :=
      funext hconst_int
    rw [heq]
    exact hasDerivAt_const 0 _
  let G' : ℝ → carrierRange L → ℝ := fun τ v ↦
    Real.exp (a * wirePathForce L U ℓ₀ 1 (v * oneParam L X τ)) *
      (wirePathForce L U ℓ₀ (X.1 * X.1) (v * oneParam L X τ) +
        a * (wirePathForce L U ℓ₀ X.1 (v * oneParam L X τ)) ^ 2)
  let K_bd : ℝ := Real.exp (|a| * entrySum (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) *
    (entrySum (X.1 * X.1) + |a| * (entrySum X.1) ^ 2)
  have hG'_meas0 : AEStronglyMeasurable (G' 0) (probHaar (carrierRange L)) := by
    have hc0 : Continuous (G' 0) := by
      dsimp only [G']
      have hrm : Continuous (fun v : carrierRange L ↦ v * oneParam L X 0) :=
        continuous_id.mul continuous_const
      exact ((Real.continuous_exp.comp (continuous_const.mul
        (continuous_wirePathForce_right L U ℓ₀ 1))).mul
        ((continuous_wirePathForce_right L U ℓ₀ (X.1 * X.1)).add
          (continuous_const.mul ((continuous_wirePathForce_right L U ℓ₀ X.1).pow 2)))).comp hrm
    exact hc0.aestronglyMeasurable
  have hG'_bound : ∀ (v : carrierRange L) (τ : ℝ), τ ∈ Metric.ball (0 : ℝ) 1 →
      ‖G' τ v‖ ≤ K_bd := by
    intro v τ _
    set w := v * oneParam L X τ
    have he1 : a * wirePathForce L U ℓ₀ 1 w ≤
        |a| * entrySum (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_wirePathForce_le L U ℓ₀ 1 w) (abs_nonneg a)
    have hexp_le : Real.exp (a * wirePathForce L U ℓ₀ 1 w) ≤
        Real.exp (|a| * entrySum (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) :=
      Real.exp_le_exp.mpr he1
    have h1_nn : 0 ≤ entrySum X.1 :=
      (abs_nonneg _).trans (abs_wirePathForce_le L U ℓ₀ X.1 w)
    have hsq_le : (wirePathForce L U ℓ₀ X.1 w) ^ 2 ≤ (entrySum X.1) ^ 2 := by
      rw [← sq_abs (wirePathForce L U ℓ₀ X.1 w)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_wirePathForce_le L U ℓ₀ X.1 w) 2
    have hinner : |wirePathForce L U ℓ₀ (X.1 * X.1) w + a * (wirePathForce L U ℓ₀ X.1 w) ^ 2| ≤
        entrySum (X.1 * X.1) + |a| * (entrySum X.1) ^ 2 := by
      refine (abs_add_le _ _).trans (add_le_add (abs_wirePathForce_le L U ℓ₀ (X.1 * X.1) w) ?_)
      rw [abs_mul, abs_of_nonneg (sq_nonneg (wirePathForce L U ℓ₀ X.1 w))]
      exact mul_le_mul_of_nonneg_left hsq_le (abs_nonneg a)
    dsimp only [G', K_bd]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hexp_le hinner (abs_nonneg _) (Real.exp_pos _).le
  have hG'_deriv : ∀ (v : carrierRange L) (τ : ℝ), τ ∈ Metric.ball (0 : ℝ) 1 →
      HasDerivAt (fun t : ℝ ↦ g (v * oneParam L X t)) (G' τ v) τ := by
    intro v τ _
    have hd_act : HasDerivAt
        (fun t : ℝ ↦ a * wirePathForce L U ℓ₀ 1 (v * oneParam L X t))
        (a * wirePathForce L U ℓ₀ X.1 (v * oneParam L X τ)) τ := by
      have h1 := hasDerivAt_wirePathForce_oneParam L U ℓ₀ 1 X v τ
      rw [Matrix.mul_one] at h1
      exact h1.const_mul a
    have hd_f := hasDerivAt_wirePathForce_oneParam L U ℓ₀ X.1 X v τ
    have hprod := hd_act.exp.fun_mul hd_f
    have hring : (Real.exp (a * wirePathForce L U ℓ₀ 1 (v * oneParam L X τ)) *
          (a * wirePathForce L U ℓ₀ X.1 (v * oneParam L X τ))) *
        wirePathForce L U ℓ₀ X.1 (v * oneParam L X τ) +
      Real.exp (a * wirePathForce L U ℓ₀ 1 (v * oneParam L X τ)) *
        wirePathForce L U ℓ₀ (X.1 * X.1) (v * oneParam L X τ) = G' τ v := by
      dsimp only [G']
      ring
    rwa [hring] at hprod
  have hg_tau_c : ∀ τ : ℝ, Continuous (fun v : carrierRange L ↦ g (v * oneParam L X τ)) :=
    fun τ ↦ hg_c.comp (continuous_id.mul continuous_const)
  have hleib := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := probHaar (carrierRange L))
    (F := fun (τ : ℝ) (v : carrierRange L) ↦ g (v * oneParam L X τ))
    (F' := G')
    (x₀ := (0 : ℝ)) (s := Metric.ball (0 : ℝ) 1) (bound := fun _ ↦ K_bd)
    (Metric.ball_mem_nhds 0 zero_lt_one)
    (Eventually.of_forall fun τ ↦ (hg_tau_c τ).aestronglyMeasurable)
    ((hg_tau_c 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hG'_meas0
    (Eventually.of_forall hG'_bound)
    (integrable_const K_bd)
    (Eventually.of_forall hG'_deriv)).2
  have hint_zero : (∫ v : carrierRange L, G' 0 v ∂(probHaar (carrierRange L))) = 0 :=
    hleib.unique hderiv_zero
  have hrew : (fun v : carrierRange L ↦
      stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v *
        (wirePathForce L U ℓ₀ (X.1 * X.1) v + a * (wirePathForce L U ℓ₀ X.1 v) ^ 2)) =
      fun v ↦ G' 0 v / stapledLinkNorm (carrierRange L) (matrixPlaq L) a U ℓ₀ := by
    funext v
    dsimp only [G']
    rw [oneParam_zero L X, mul_one]
    unfold stapledLinkKer
    rw [stapledLinkAct_eq_mul_wirePathForce_one L a U ℓ₀ v, div_mul_eq_mul_div]
  rw [hrew, integral_div, hint_zero, zero_div]

private lemma sum_canonicalLieBasis_wirePathForce_sq_eq (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → carrierRange L) (ℓ₀ : Link4D Nc)
    (v : carrierRange L) :
    (∑ i : Fin (lieDim L),
      wirePathForce L U ℓ₀ ((canonicalLieBasis L i).1 * (canonicalLieBasis L i).1) v) =
      -(lieDim L : ℝ) + ((lieDim L : ℝ) / (L.repDim : ℝ)) * stapledLinkDeficit L U ℓ₀ v := by
  have hd_ne : (L.repDim : ℝ) ≠ 0 := by
    have h2 := L.hrepDim
    exact_mod_cast (by omega : L.repDim ≠ 0)
  unfold wirePathForce
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ η ∈ faceOffsets4D ℓ₀.2,
      (∑ i : Fin (lieDim L), ∑ σ : Equiv.Perm (Fin 4),
        trPair L ((canonicalLieBasis L i).1 * (canonicalLieBasis L i).1)
          ((stapledPathHolonomy U ℓ₀ η σ)⁻¹ * v)) =
      ∑ σ : Equiv.Perm (Fin 4),
        (-(lieDim L : ℝ) / (L.repDim : ℝ)) *
          matrixPlaq L ((stapledPathHolonomy U ℓ₀ η σ)⁻¹ * v) := by
    intro η _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hsq : (∑ i : Fin (lieDim L),
        (canonicalLieBasis L i).1 * (canonicalLieBasis L i).1) =
        sqSum (canonicalLieBasis L) := rfl
    rw [← trPair_sum, hsq, sqSum_canonical_eq L, trPair_smul, ← matrixPlaq_eq_trPair L]
  rw [Finset.sum_congr rfl hinner]
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  unfold stapledLinkDeficit
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard_perm,
    card_faceOffsets4D ℓ₀.2, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [hd_ne]
  ring

/-- **`HIBP1d` (`stapledLinkKer_haar_basis_identity`).**
    Summing `stapledLinkKer_haar_force_identity_along` over `canonicalLieBasis L` yields the exact
    pointwise-in-`U` Casimir balance
    `a * ∑_i ∫ q_U F_i^2 + (k / d) * ∫ q_U D = k`. -/
theorem stapledLinkKer_haar_basis_identity (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → carrierRange L) (ℓ₀ : Link4D Nc) (a : ℝ) :
    a * (∑ i : Fin (lieDim L),
        ∫ v : carrierRange L,
          stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v *
            (wirePathForce L U ℓ₀ (canonicalLieBasis L i).1 v) ^ 2
            ∂(probHaar (carrierRange L))) +
      ((lieDim L : ℝ) / (L.repDim : ℝ)) *
        (∫ v : carrierRange L,
          stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v *
            stapledLinkDeficit L U ℓ₀ v ∂(probHaar (carrierRange L))) =
      (lieDim L : ℝ) := by
  have hs := continuous_matrixPlaq L
  have hq_c : Continuous (fun v : carrierRange L ↦
      stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v) := by
    unfold stapledLinkKer
    refine (Real.continuous_exp.comp ?_).div_const _
    have hfn : stapledLinkAct (matrixPlaq L) a U ℓ₀ =
        fun v ↦ a * wirePathForce L U ℓ₀ 1 v :=
      funext fun v ↦ stapledLinkAct_eq_mul_wirePathForce_one L a U ℓ₀ v
    rw [hfn]
    exact continuous_const.mul (continuous_wirePathForce_right L U ℓ₀ 1)
  have hzero : ∑ i : Fin (lieDim L),
      (∫ v : carrierRange L,
        stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v *
          (wirePathForce L U ℓ₀ ((canonicalLieBasis L i).1 * (canonicalLieBasis L i).1) v +
            a * (wirePathForce L U ℓ₀ (canonicalLieBasis L i).1 v) ^ 2)
          ∂(probHaar (carrierRange L))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ stapledLinkKer_haar_force_identity_along L U ℓ₀ a _
  have hsplit : ∀ i : Fin (lieDim L),
      (∫ v : carrierRange L,
        stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v *
          (wirePathForce L U ℓ₀ ((canonicalLieBasis L i).1 * (canonicalLieBasis L i).1) v +
            a * (wirePathForce L U ℓ₀ (canonicalLieBasis L i).1 v) ^ 2)
          ∂(probHaar (carrierRange L))) =
      (∫ v : carrierRange L,
        stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v *
          wirePathForce L U ℓ₀ ((canonicalLieBasis L i).1 * (canonicalLieBasis L i).1) v
          ∂(probHaar (carrierRange L))) +
      a * (∫ v : carrierRange L,
        stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v *
          (wirePathForce L U ℓ₀ (canonicalLieBasis L i).1 v) ^ 2
          ∂(probHaar (carrierRange L))) := by
    intro i
    have hc1 : Continuous (fun v : carrierRange L ↦
        stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v *
          wirePathForce L U ℓ₀ ((canonicalLieBasis L i).1 * (canonicalLieBasis L i).1) v) :=
      hq_c.mul (continuous_wirePathForce_right L U ℓ₀
        ((canonicalLieBasis L i).1 * (canonicalLieBasis L i).1))
    have hc2 : Continuous (fun v : carrierRange L ↦
        a * (stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v *
          (wirePathForce L U ℓ₀ (canonicalLieBasis L i).1 v) ^ 2)) :=
      continuous_const.mul (hq_c.mul ((continuous_wirePathForce_right L U ℓ₀
        (canonicalLieBasis L i).1).pow 2))
    have hfn : (fun v : carrierRange L ↦
        stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v *
          (wirePathForce L U ℓ₀ ((canonicalLieBasis L i).1 * (canonicalLieBasis L i).1) v +
            a * (wirePathForce L U ℓ₀ (canonicalLieBasis L i).1 v) ^ 2)) =
        fun v ↦ stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v *
          wirePathForce L U ℓ₀ ((canonicalLieBasis L i).1 * (canonicalLieBasis L i).1) v +
          a * (stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v *
            (wirePathForce L U ℓ₀ (canonicalLieBasis L i).1 v) ^ 2) :=
      funext fun _ ↦ by ring
    rw [hfn, integral_add
      (hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      integral_const_mul]
  rw [Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_add_distrib, ← Finset.mul_sum] at hzero
  have hcurv : (∑ i : Fin (lieDim L),
      ∫ v : carrierRange L,
        stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v *
          wirePathForce L U ℓ₀ ((canonicalLieBasis L i).1 * (canonicalLieBasis L i).1) v
          ∂(probHaar (carrierRange L))) =
      -(lieDim L : ℝ) +
        ((lieDim L : ℝ) / (L.repDim : ℝ)) *
          (∫ v : carrierRange L,
            stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v *
              stapledLinkDeficit L U ℓ₀ v ∂(probHaar (carrierRange L))) := by
    have hsum_int := MeasureTheory.integral_finsetSum Finset.univ
      (μ := probHaar (carrierRange L))
      (f := fun (i : Fin (lieDim L)) (v : carrierRange L) ↦
        stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v *
          wirePathForce L U ℓ₀ ((canonicalLieBasis L i).1 * (canonicalLieBasis L i).1) v)
      (fun i _ ↦
        (hq_c.mul (continuous_wirePathForce_right L U ℓ₀ _)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
    rw [← hsum_int]
    have hfn : (fun v : carrierRange L ↦ ∑ i : Fin (lieDim L),
        stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v *
          wirePathForce L U ℓ₀ ((canonicalLieBasis L i).1 * (canonicalLieBasis L i).1) v) =
        fun v ↦ (-(lieDim L : ℝ)) * stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v +
          ((lieDim L : ℝ) / (L.repDim : ℝ)) *
            (stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v *
              stapledLinkDeficit L U ℓ₀ v) := by
      funext v
      rw [← Finset.mul_sum, sum_canonicalLieBasis_wirePathForce_sq_eq L U ℓ₀ v]
      ring
    have hc_a : Continuous (fun v : carrierRange L ↦
        (-(lieDim L : ℝ)) * stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v) :=
      continuous_const.mul hq_c
    have hc_b : Continuous (fun v : carrierRange L ↦
        ((lieDim L : ℝ) / (L.repDim : ℝ)) *
          (stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v *
            stapledLinkDeficit L U ℓ₀ v)) :=
      continuous_const.mul (hq_c.mul (continuous_stapledLinkDeficit_right L U ℓ₀))
    rw [hfn, integral_add
      (hc_a.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hc_b.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      integral_const_mul, integral_const_mul,
      integral_stapledLinkKer (carrierRange L) hs a U ℓ₀, mul_one]
  linarith [hzero, hcurv]

/-- **`HIBP1e` (`stapledLinkDeficit_haar_zero_sharpness_eq_repDim`).**
    Degenerate `a = 0` check: for every fine configuration `U` and coarse bond `ℓ₀`, the Haar
    expectation of `stapledLinkDeficit` equals `L.repDim`. -/
theorem stapledLinkDeficit_haar_zero_sharpness_eq_repDim (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → carrierRange L) (ℓ₀ : Link4D Nc) :
    (∫ v : carrierRange L, stapledLinkDeficit L U ℓ₀ v ∂(probHaar (carrierRange L))) =
      (L.repDim : ℝ) := by
  have hk_pos : (0 : ℝ) < (lieDim L : ℝ) := by
    have h3 : 3 ≤ lieDim L := three_le_finrank_lieTangent L
    exact_mod_cast (by omega : 0 < lieDim L)
  have hd_pos : (0 : ℝ) < (L.repDim : ℝ) := by
    have h2 := L.hrepDim
    exact_mod_cast (by omega : 0 < L.repDim)
  have hker0 : ∀ v : carrierRange L,
      stapledLinkKer (carrierRange L) (matrixPlaq L) 0 U ℓ₀ v = 1 := by
    intro v
    have hact0 : ∀ w : carrierRange L, stapledLinkAct (matrixPlaq L) 0 U ℓ₀ w = 0 := fun w ↦ by
      rw [stapledLinkAct_eq_mul_wirePathForce_one L 0 U ℓ₀ w, zero_mul]
    have hnorm0 : stapledLinkNorm (carrierRange L) (matrixPlaq L) 0 U ℓ₀ = 1 := by
      unfold stapledLinkNorm
      simp_rw [hact0, Real.exp_zero]
      rw [integral_const, probReal_univ, one_smul]
    unfold stapledLinkKer
    rw [hact0 v, Real.exp_zero, hnorm0, div_one]
  have hid := stapledLinkKer_haar_basis_identity L U ℓ₀ 0
  rw [zero_mul, zero_add] at hid
  simp_rw [hker0, one_mul] at hid
  have hmul : (lieDim L : ℝ) *
      (∫ v : carrierRange L, stapledLinkDeficit L U ℓ₀ v ∂(probHaar (carrierRange L))) =
      (lieDim L : ℝ) * (L.repDim : ℝ) := by
    have h : ((lieDim L : ℝ) / (L.repDim : ℝ)) *
        (∫ v : carrierRange L, stapledLinkDeficit L U ℓ₀ v ∂(probHaar (carrierRange L))) *
        (L.repDim : ℝ) = (lieDim L : ℝ) * (L.repDim : ℝ) :=
      congrArg (fun x ↦ x * (L.repDim : ℝ)) hid
    have hcancel : ((lieDim L : ℝ) / (L.repDim : ℝ)) *
        (∫ v : carrierRange L, stapledLinkDeficit L U ℓ₀ v ∂(probHaar (carrierRange L))) *
        (L.repDim : ℝ) =
      (lieDim L : ℝ) *
        (∫ v : carrierRange L, stapledLinkDeficit L U ℓ₀ v ∂(probHaar (carrierRange L))) := by
      field_simp [hd_pos.ne']
    rwa [hcancel] at h
  exact mul_left_cancel₀ hk_pos.ne' hmul

/-- **`HIBP1f` (`sum_wirePathForce_sq_le_two_mul_deficit`).**
    Pointwise skew-Hermitian `I_d`-subtracted 192-wire Bessel bound: at every fine configuration
    `U`, coarse bond `ℓ₀`, and coarse link value `v`,
    `∑_i (wirePathForce L U ℓ₀ e_i v)^2 ≤ 2 * stapledLinkDeficit L U ℓ₀ v`. -/
theorem sum_wirePathForce_sq_le_two_mul_deficit (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → carrierRange L) (ℓ₀ : Link4D Nc)
    (v : carrierRange L) :
    (∑ i : Fin (lieDim L), (wirePathForce L U ℓ₀ (canonicalLieBasis L i).1 v) ^ 2) ≤
      2 * stapledLinkDeficit L U ℓ₀ v := by
  have hcard_perm : ((Finset.univ : Finset (Equiv.Perm (Fin 4))).card : ℝ) = 24 := by
    have hc : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
    rw [Finset.card_univ, hc]
    norm_num
  have hcard_off : ((faceOffsets4D ℓ₀.2).card : ℝ) = 8 := by
    rw [card_faceOffsets4D ℓ₀.2]
    norm_num
  have hcs_each : ∀ i : Fin (lieDim L),
      (wirePathForce L U ℓ₀ (canonicalLieBasis L i).1 v) ^ 2 ≤
        (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D ℓ₀.2, ∑ σ : Equiv.Perm (Fin 4),
          (trPair L (canonicalLieBasis L i).1 ((stapledPathHolonomy U ℓ₀ η σ)⁻¹ * v)) ^ 2 := by
    intro i
    unfold wirePathForce
    have h1 := sq_sum_le_card_mul_sum_sq (s := faceOffsets4D ℓ₀.2)
      (f := fun η ↦ ∑ σ : Equiv.Perm (Fin 4),
        trPair L (canonicalLieBasis L i).1 ((stapledPathHolonomy U ℓ₀ η σ)⁻¹ * v))
    rw [hcard_off] at h1
    have h2 : ∑ η ∈ faceOffsets4D ℓ₀.2,
          (∑ σ : Equiv.Perm (Fin 4),
            trPair L (canonicalLieBasis L i).1 ((stapledPathHolonomy U ℓ₀ η σ)⁻¹ * v)) ^ 2 ≤
        ∑ η ∈ faceOffsets4D ℓ₀.2, 24 * ∑ σ : Equiv.Perm (Fin 4),
          (trPair L (canonicalLieBasis L i).1 ((stapledPathHolonomy U ℓ₀ η σ)⁻¹ * v)) ^ 2 := by
      refine Finset.sum_le_sum fun η _ ↦ ?_
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Equiv.Perm (Fin 4))))
        (f := fun σ ↦ trPair L (canonicalLieBasis L i).1 ((stapledPathHolonomy U ℓ₀ η σ)⁻¹ * v))
      rwa [hcard_perm] at h
    rw [← Finset.mul_sum] at h2
    have h3 : (∑ η ∈ faceOffsets4D ℓ₀.2, ∑ σ : Equiv.Perm (Fin 4),
          trPair L (canonicalLieBasis L i).1 ((stapledPathHolonomy U ℓ₀ η σ)⁻¹ * v)) ^ 2 ≤
        192 * ∑ η ∈ faceOffsets4D ℓ₀.2, ∑ σ : Equiv.Perm (Fin 4),
          (trPair L (canonicalLieBasis L i).1 ((stapledPathHolonomy U ℓ₀ η σ)⁻¹ * v)) ^ 2 := by
      linarith [h1, h2]
    have hmul := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ (1 / 192 : ℝ) ^ 2)
    linarith [hmul]
  have hbessel_wire : ∀ (W : carrierRange L),
      (∑ i : Fin (lieDim L), (trPair L (canonicalLieBasis L i).1 W) ^ 2) ≤
        2 * ((L.repDim : ℝ) - matrixPlaq L W) := by
    intro W
    have hskew : ∀ i : Fin (lieDim L),
        trPair L (canonicalLieBasis L i).1 W =
          frobInner (canonicalLieBasis L i).1 (1 - W.1.1) := fun i ↦ by
      rw [frobInner_skew_one_sub (canonicalLieBasis L i).2.1]
      rfl
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [hskew i]]
    refine (bessel_frob (canonicalLieBasis L) (isFrobOrthonormal_canonicalLieBasis L) _).trans ?_
    have hdef := unitaryDefect_eq_half_frobNorm_sub_sq W.1
    have hud : unitaryDefect W.1 = (L.repDim : ℝ) - matrixPlaq L W := rfl
    rw [frobInner_self_eq_frobNorm_sq, ← hud, hdef]
    linarith
  calc (∑ i : Fin (lieDim L), (wirePathForce L U ℓ₀ (canonicalLieBasis L i).1 v) ^ 2)
      ≤ ∑ i : Fin (lieDim L), (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D ℓ₀.2,
          ∑ σ : Equiv.Perm (Fin 4),
            (trPair L (canonicalLieBasis L i).1 ((stapledPathHolonomy U ℓ₀ η σ)⁻¹ * v)) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hcs_each i
    _ = (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D ℓ₀.2, ∑ σ : Equiv.Perm (Fin 4),
          ∑ i : Fin (lieDim L),
            (trPair L (canonicalLieBasis L i).1 ((stapledPathHolonomy U ℓ₀ η σ)⁻¹ * v)) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun η _ ↦ ?_
        rw [Finset.sum_comm]
    _ ≤ (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D ℓ₀.2, ∑ σ : Equiv.Perm (Fin 4),
          2 * ((L.repDim : ℝ) - matrixPlaq L ((stapledPathHolonomy U ℓ₀ η σ)⁻¹ * v)) := by
        refine mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun η _ ↦ Finset.sum_le_sum fun σ _ ↦
            hbessel_wire ((stapledPathHolonomy U ℓ₀ η σ)⁻¹ * v))
          (by norm_num)
    _ = 2 * stapledLinkDeficit L U ℓ₀ v := by
        unfold stapledLinkDeficit
        simp only [← Finset.mul_sum]
        ring

end SingleLinkHaarIBP

/-! ## Section 2 (`HIBP2`): Universal Pointwise-in-`U` and All-Rung Stapled-Deficit Floors -/

section AllRungDeficitFloor

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **`HIBP2a` (`stapledLinkKer_stapledLinkDeficit_floor`).**
    At every non-negative sharpness `0 ≤ a`, every fine configuration `U`, and every coarse bond
    `ℓ₀`, the conditional expectation of `stapledLinkDeficit` under `stapledLinkKer` is bounded
    below by `(k * d) / (k + 2 * d * a) > 0`. -/
theorem stapledLinkKer_stapledLinkDeficit_floor (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → carrierRange L) (ℓ₀ : Link4D Nc)
    {a : ℝ} (ha : 0 ≤ a) :
    ((lieDim L : ℝ) * (L.repDim : ℝ)) /
        ((lieDim L : ℝ) + 2 * (L.repDim : ℝ) * a) ≤
      ∫ v : carrierRange L,
        stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v *
          stapledLinkDeficit L U ℓ₀ v ∂(probHaar (carrierRange L)) := by
  have hs := continuous_matrixPlaq L
  have hk_pos : (0 : ℝ) < (lieDim L : ℝ) := by
    have h3 : 3 ≤ lieDim L := three_le_finrank_lieTangent L
    exact_mod_cast (by omega : 0 < lieDim L)
  have hd_pos : (0 : ℝ) < (L.repDim : ℝ) := by
    have h2 := L.hrepDim
    exact_mod_cast (by omega : 0 < L.repDim)
  have hq_c : Continuous (fun v : carrierRange L ↦
      stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v) := by
    unfold stapledLinkKer
    refine (Real.continuous_exp.comp ?_).div_const _
    have hfn : stapledLinkAct (matrixPlaq L) a U ℓ₀ =
        fun v ↦ a * wirePathForce L U ℓ₀ 1 v :=
      funext fun v ↦ stapledLinkAct_eq_mul_wirePathForce_one L a U ℓ₀ v
    rw [hfn]
    exact continuous_const.mul (continuous_wirePathForce_right L U ℓ₀ 1)
  set D_int : ℝ := ∫ v : carrierRange L,
    stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v *
      stapledLinkDeficit L U ℓ₀ v ∂(probHaar (carrierRange L))
  have hF_le : (∑ i : Fin (lieDim L),
      ∫ v : carrierRange L,
        stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v *
          (wirePathForce L U ℓ₀ (canonicalLieBasis L i).1 v) ^ 2
          ∂(probHaar (carrierRange L))) ≤ 2 * D_int := by
    have hsum_int := MeasureTheory.integral_finsetSum Finset.univ
      (μ := probHaar (carrierRange L))
      (f := fun (i : Fin (lieDim L)) (v : carrierRange L) ↦
        stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v *
          (wirePathForce L U ℓ₀ (canonicalLieBasis L i).1 v) ^ 2)
      (fun i _ ↦
        (hq_c.mul
          ((continuous_wirePathForce_right L U ℓ₀ _).pow 2)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
    rw [← hsum_int]
    have h2D : 2 * D_int = ∫ v : carrierRange L,
        2 * (stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v *
          stapledLinkDeficit L U ℓ₀ v) ∂(probHaar (carrierRange L)) :=
      (integral_const_mul 2 _).symm
    rw [h2D]
    have hc_lhs : Continuous (fun v : carrierRange L ↦ ∑ i : Fin (lieDim L),
        stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v *
          (wirePathForce L U ℓ₀ (canonicalLieBasis L i).1 v) ^ 2) :=
      continuous_finsetSum _ fun i _ ↦
        hq_c.mul ((continuous_wirePathForce_right L U ℓ₀ _).pow 2)
    have hc_rhs : Continuous (fun v : carrierRange L ↦
        2 * (stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v *
          stapledLinkDeficit L U ℓ₀ v)) :=
      continuous_const.mul (hq_c.mul (continuous_stapledLinkDeficit_right L U ℓ₀))
    refine integral_mono
      (hc_lhs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hc_rhs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun v ↦ ?_
    rw [← Finset.mul_sum]
    have hq_pos : 0 ≤ stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v :=
      (stapledLinkKer_pos (carrierRange L) hs a U ℓ₀ v).le
    have hb := mul_le_mul_of_nonneg_left (sum_wirePathForce_sq_le_two_mul_deficit L U ℓ₀ v) hq_pos
    linarith [hb]
  have hid := stapledLinkKer_haar_basis_identity L U ℓ₀ a
  have haF : a * (∑ i : Fin (lieDim L),
      ∫ v : carrierRange L,
        stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v *
          (wirePathForce L U ℓ₀ (canonicalLieBasis L i).1 v) ^ 2
          ∂(probHaar (carrierRange L))) ≤ 2 * a * D_int := by
    have hm := mul_le_mul_of_nonneg_left hF_le ha
    linarith [hm]
  have hmain : (lieDim L : ℝ) ≤ (2 * a + (lieDim L : ℝ) / (L.repDim : ℝ)) * D_int := by
    linarith [hid, haF]
  have hden_pos : 0 < (lieDim L : ℝ) + 2 * (L.repDim : ℝ) * a := by positivity
  rw [div_le_iff₀ hden_pos]
  have hmul := mul_le_mul_of_nonneg_right hmain hd_pos.le
  have hrew : (2 * a + (lieDim L : ℝ) / (L.repDim : ℝ)) * D_int * (L.repDim : ℝ) =
      D_int * ((lieDim L : ℝ) + 2 * (L.repDim : ℝ) * a) := by
    field_simp [hd_pos.ne']
    ring
  linarith [hmul, hrew]

/-- **`HIBP2b` (`foil_unsubtracted_bessel_exceeds_contact`).**
    Foil 2A (`PoC-2`): without skew-Hermitian identity subtraction, the naive Frobenius ceiling
    `d * a ^ 2` strictly exceeds the contact stiffness `k * a` whenever `k / d < a`. -/
theorem foil_unsubtracted_bessel_exceeds_contact
    {k d a : ℝ} (hk : 0 ≤ k) (hd : 0 < d) (ha_gt : k / d < a) :
    k * a < d * a ^ 2 := by
  have ha_pos : 0 < a := lt_of_le_of_lt (div_nonneg hk hd.le) ha_gt
  have hk_lt : k < a * d := (div_lt_iff₀ hd).mp ha_gt
  have hmul := mul_lt_mul_of_pos_right hk_lt ha_pos
  linarith [hmul]

/-- **`HIBP2c` (`weighted_stapledBlockKer_marginal_link_eq`).**
    Single-link product-Haar marginalization of `stapledBlockKer`: integrating any continuous
    single-bond observable `g (V ℓ₀)` against `stapledBlockKer` over `linkHaar4D` collapses all
    other coarse bonds to `1` and returns the single-bond `stapledLinkKer` integral. -/
theorem weighted_stapledBlockKer_marginal_link_eq (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (a : ℝ) (U : Link4D Nf → carrierRange L) (ℓ₀ : Link4D Nc)
    {g : carrierRange L → ℝ} (hg : Continuous g) :
    (∫ V : Link4D Nc → carrierRange L,
      stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V * g (V ℓ₀)
        ∂(linkHaar4D (carrierRange L) Nc)) =
      ∫ v : carrierRange L,
        stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v * g v
          ∂(probHaar (carrierRange L)) := by
  have hs := continuous_matrixPlaq L
  have hker_c : ∀ ℓ : Link4D Nc,
      Continuous (fun v : carrierRange L ↦
        stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ v) := by
    intro ℓ
    unfold stapledLinkKer
    refine (Real.continuous_exp.comp ?_).div_const _
    have hfn : stapledLinkAct (matrixPlaq L) a U ℓ =
        fun v ↦ a * wirePathForce L U ℓ 1 v :=
      funext fun v ↦ stapledLinkAct_eq_mul_wirePathForce_one L a U ℓ v
    rw [hfn]
    exact continuous_const.mul (continuous_wirePathForce_right L U ℓ 1)
  let f : Link4D Nc → carrierRange L → ℝ := fun ℓ v ↦
    if ℓ = ℓ₀ then stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ v * g v
    else stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ v
  have hf_c : ∀ ℓ : Link4D Nc, Continuous (f ℓ) := by
    intro ℓ
    dsimp only [f]
    split_ifs
    · exact (hker_c ℓ).mul hg
    · exact hker_c ℓ
  have hprod_eq : ∀ V : Link4D Nc → carrierRange L,
      stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V * g (V ℓ₀) =
        ∏ ℓ : Link4D Nc, f ℓ (V ℓ) := by
    intro V
    unfold stapledBlockKer
    rw [Fintype.prod_eq_mul_prod_compl ℓ₀,
      Fintype.prod_eq_mul_prod_compl ℓ₀ (f := fun ℓ ↦ f ℓ (V ℓ))]
    have h0 : f ℓ₀ (V ℓ₀) =
        stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ (V ℓ₀) * g (V ℓ₀) := by
      simp [f]
    have hrest : (∏ ℓ ∈ ({ℓ₀}ᶜ : Finset (Link4D Nc)), f ℓ (V ℓ)) =
        ∏ ℓ ∈ ({ℓ₀}ᶜ : Finset (Link4D Nc)),
          stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ (V ℓ) := by
      refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
      have hne : ℓ ≠ ℓ₀ := by simpa using hℓ
      simp [f, hne]
    rw [h0, hrest]
    ring
  simp_rw [hprod_eq]
  unfold linkHaar4D
  rw [integral_fintype_pi_prod (probHaar (carrierRange L)) f hf_c,
    Fintype.prod_eq_mul_prod_compl ℓ₀]
  have h0_int : (∫ v : carrierRange L, f ℓ₀ v ∂(probHaar (carrierRange L))) =
      ∫ v : carrierRange L,
        stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v * g v
          ∂(probHaar (carrierRange L)) := by
    simp [f]
  have hrest_one : (∏ ℓ ∈ ({ℓ₀}ᶜ : Finset (Link4D Nc)),
      ∫ v : carrierRange L, f ℓ v ∂(probHaar (carrierRange L))) = 1 := by
    refine Finset.prod_eq_one fun ℓ hℓ ↦ ?_
    have hne : ℓ ≠ ℓ₀ := by simpa using hℓ
    simp only [f, hne, ↓reduceIte]
    exact integral_stapledLinkKer (carrierRange L) hs a U ℓ
  rw [h0_int, hrest_one, mul_one]

/-- Marginal coarse-field weight `E_{β}[ω(U) · stapledBlockKer(U, V)]` under fine weight `ω`. -/
def coarseSliceWeight (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (a β : ℝ) (ω : (Link4D Nf → carrierRange L) → ℝ)
    (V : Link4D Nc → carrierRange L) : ℝ :=
  ymExpect4D (carrierRange L) (matrixPlaq L) β Nf
    (fun U ↦ ω U * stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)

/-- Normalized coarse-field expectation under `coarseSliceWeight L a β ω`. -/
def coarseSliceExpect (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (a β : ℝ) (ω : (Link4D Nf → carrierRange L) → ℝ)
    (Φ : (Link4D Nc → carrierRange L) → ℝ) : ℝ :=
  (∫ V : Link4D Nc → carrierRange L,
    coarseSliceWeight L a β ω V * Φ V ∂(linkHaar4D (carrierRange L) Nc)) /
  ymExpect4D (carrierRange L) (matrixPlaq L) β Nf ω

private lemma coarseSliceWeight_pos (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (a β : ℝ) {ω : (Link4D Nf → carrierRange L) → ℝ} (hω : Continuous ω)
    (hωpos : ∀ U, 0 < ω U) (V : Link4D Nc → carrierRange L) :
    0 < coarseSliceWeight L a β ω V := by
  have hs := continuous_matrixPlaq L
  exact ymExpect4D_pos_of_pos hs β
    (hω.mul (continuous_stapledBlockKer_left (carrierRange L) (Nf := Nf) (Nc := Nc) hs a V))
    (fun U ↦ mul_pos (hωpos U) (stapledBlockKer_pos (carrierRange L) hs a U V))

private lemma continuous_ymExpect4D_param (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (β : ℝ) {F : (Link4D Nc → carrierRange L) → (Link4D Nf → carrierRange L) → ℝ}
    (hF : Continuous (fun p : (Link4D Nc → carrierRange L) × (Link4D Nf → carrierRange L) ↦
      F p.1 p.2)) :
    Continuous (fun V : Link4D Nc → carrierRange L ↦
      ymExpect4D (carrierRange L) (matrixPlaq L) β Nf (F V)) := by
  have hs := continuous_matrixPlaq L
  unfold ymExpect4D
  refine (continuous_integral_compact (linkHaar4D (carrierRange L) Nf)
    (fun V U ↦ wilsonBoltzmann4D (matrixPlaq L) β U * F V U) ?_).div_const _
  exact ((continuous_wilsonBoltzmann4D (carrierRange L) hs β).comp continuous_snd).mul hF

private lemma continuous_coarseSliceWeight (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (a β : ℝ) {ω : (Link4D Nf → carrierRange L) → ℝ} (hω : Continuous ω) :
    Continuous (coarseSliceWeight L (Nf := Nf) (Nc := Nc) a β ω) := by
  have hs := continuous_matrixPlaq L
  refine continuous_ymExpect4D_param L β ?_
  have hker := (continuous_stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) hs a).comp
    (continuous_snd.prodMk continuous_fst)
  exact (hω.comp continuous_snd).mul hker

private lemma integral_coarseSliceWeight_eq (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (a β : ℝ) {ω : (Link4D Nf → carrierRange L) → ℝ} (hω : Continuous ω) :
    (∫ V : Link4D Nc → carrierRange L,
      coarseSliceWeight L a β ω V ∂(linkHaar4D (carrierRange L) Nc)) =
      ymExpect4D (carrierRange L) (matrixPlaq L) β Nf ω := by
  have hs := continuous_matrixPlaq L
  unfold coarseSliceWeight ymExpect4D
  rw [integral_div]
  congr 1
  have hjoint_c : Continuous
      (Function.uncurry fun (U : Link4D Nf → carrierRange L) (V : Link4D Nc → carrierRange L) ↦
        wilsonBoltzmann4D (matrixPlaq L) β U *
          (ω U * stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc)
            (matrixPlaq L) a U V)) :=
    ((continuous_wilsonBoltzmann4D (carrierRange L) hs β).comp continuous_fst).mul
      ((hω.comp continuous_fst).mul
        (continuous_stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) hs a))
  have hint : Integrable
      (Function.uncurry fun (U : Link4D Nf → carrierRange L) (V : Link4D Nc → carrierRange L) ↦
        wilsonBoltzmann4D (matrixPlaq L) β U *
          (ω U * stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc)
            (matrixPlaq L) a U V))
      ((linkHaar4D (carrierRange L) Nf).prod (linkHaar4D (carrierRange L) Nc)) :=
    hjoint_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← MeasureTheory.integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
  change (∫ x : Link4D Nc → carrierRange L,
      wilsonBoltzmann4D (matrixPlaq L) β U *
        (ω U * stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc)
          (matrixPlaq L) a U x) ∂(linkHaar4D (carrierRange L) Nc)) =
    wilsonBoltzmann4D (matrixPlaq L) β U * ω U
  have hfn : (fun x : Link4D Nc → carrierRange L ↦
      wilsonBoltzmann4D (matrixPlaq L) β U *
        (ω U * stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc)
          (matrixPlaq L) a U x)) =
      fun x ↦ (wilsonBoltzmann4D (matrixPlaq L) β U * ω U) *
        stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U x :=
    funext fun _ ↦ by ring
  rw [hfn, integral_const_mul, integral_stapledBlockKer (carrierRange L) hs a U, mul_one]

/-- **`HIBP2d` (`coarseSliceExpect_const`).**
    `coarseSliceExpect` is a normalized probability expectation (`E[c] = c`). -/
theorem coarseSliceExpect_const (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (a β : ℝ) {ω : (Link4D Nf → carrierRange L) → ℝ} (hω : Continuous ω)
    (hωpos : ∀ U, 0 < ω U) (c : ℝ) :
    coarseSliceExpect L (Nf := Nf) (Nc := Nc) a β ω (fun _ ↦ c) = c := by
  have hs := continuous_matrixPlaq L
  have hZω : 0 < ymExpect4D (carrierRange L) (matrixPlaq L) β Nf ω :=
    ymExpect4D_pos_of_pos hs β hω hωpos
  unfold coarseSliceExpect
  have hfn : (fun V : Link4D Nc → carrierRange L ↦ coarseSliceWeight L a β ω V * c) =
      fun V ↦ c * coarseSliceWeight L a β ω V := funext fun _ ↦ mul_comm _ _
  rw [hfn, integral_const_mul, integral_coarseSliceWeight_eq L a β hω,
    mul_div_cancel_right₀ c hZω.ne']

private lemma continuous_stapledLinkDeficit_uv (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (ℓ₀ : Link4D Nc) :
    Continuous
      (fun p : (Link4D Nf → carrierRange L) × (Link4D Nc → carrierRange L) ↦
        stapledLinkDeficit L p.1 ℓ₀ (p.2 ℓ₀)) := by
  have hs := continuous_matrixPlaq L
  unfold stapledLinkDeficit
  refine continuous_const.mul (continuous_finsetSum _ fun η _ ↦
    continuous_finsetSum _ fun σ _ ↦ continuous_const.sub (hs.comp ?_))
  have hp_c : Continuous (fun U : Link4D Nf → carrierRange L ↦
      stapledPathHolonomy U ℓ₀ η σ) := by
    unfold stapledPathHolonomy fwdTransPath longTwoStep condStepHol
    have hc_step : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
        Continuous (fun U : Link4D Nf → carrierRange L ↦
          bif b then U (y, ν) else (1 : carrierRange L)) := by
      intro y ν b; cases b
      · exact continuous_const
      · exact continuous_apply (y, ν)
    exact (((((hc_step _ _ _).mul (hc_step _ _ _)).mul (hc_step _ _ _)).mul
      (hc_step _ _ _)).mul ((continuous_apply _).mul (continuous_apply _))).mul
      ((((hc_step _ _ _).mul (hc_step _ _ _)).mul (hc_step _ _ _)).mul
        (hc_step _ _ _)).inv
  exact ((hp_c.comp continuous_fst).inv).mul ((continuous_apply ℓ₀).comp continuous_snd)

private lemma continuous_stapledLinkKer_stapledLinkDeficit_int
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (a : ℝ) (ℓ₀ : Link4D Nc) :
    Continuous (fun U : Link4D Nf → carrierRange L ↦
      ∫ v : carrierRange L,
        stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v *
          stapledLinkDeficit L U ℓ₀ v ∂(probHaar (carrierRange L))) := by
  have hs := continuous_matrixPlaq L
  have hd1 : Continuous (fun p : (Link4D Nf → carrierRange L) × carrierRange L ↦
      stapledLinkDeficit L p.1 ℓ₀ p.2) := by
    unfold stapledLinkDeficit
    refine continuous_const.mul (continuous_finsetSum _ fun η _ ↦
      continuous_finsetSum _ fun σ _ ↦ continuous_const.sub (hs.comp ?_))
    have hp_c : Continuous (fun U : Link4D Nf → carrierRange L ↦
        stapledPathHolonomy U ℓ₀ η σ) := by
      unfold stapledPathHolonomy fwdTransPath longTwoStep condStepHol
      have hc_step : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
          Continuous (fun U : Link4D Nf → carrierRange L ↦
            bif b then U (y, ν) else (1 : carrierRange L)) := by
        intro y ν b; cases b
        · exact continuous_const
        · exact continuous_apply (y, ν)
      exact (((((hc_step _ _ _).mul (hc_step _ _ _)).mul (hc_step _ _ _)).mul
        (hc_step _ _ _)).mul ((continuous_apply _).mul (continuous_apply _))).mul
        ((((hc_step _ _ _).mul (hc_step _ _ _)).mul (hc_step _ _ _)).mul
          (hc_step _ _ _)).inv
    exact ((hp_c.comp continuous_fst).inv).mul continuous_snd
  have hact_c : Continuous (fun p : (Link4D Nf → carrierRange L) × carrierRange L ↦
      stapledLinkAct (matrixPlaq L) a p.1 ℓ₀ p.2) := by
    have hfn : (fun p : (Link4D Nf → carrierRange L) × carrierRange L ↦
        stapledLinkAct (matrixPlaq L) a p.1 ℓ₀ p.2) =
        fun p ↦ a * ((L.repDim : ℝ) - stapledLinkDeficit L p.1 ℓ₀ p.2) := by
      funext p
      rw [stapledLinkAct_eq_mul_wirePathForce_one L a p.1 ℓ₀ p.2,
        wirePathForce_one_eq_sub_deficit L p.1 ℓ₀ p.2]
    rw [hfn]
    exact continuous_const.mul (continuous_const.sub hd1)
  have hnorm_c : Continuous (fun p : (Link4D Nf → carrierRange L) × carrierRange L ↦
      stapledLinkNorm (carrierRange L) (matrixPlaq L) a p.1 ℓ₀) :=
    (CovariantStapledBlockGauge4D.continuous_stapledLinkNorm (carrierRange L) Nf Nc hs a
      ℓ₀).comp continuous_fst
  have hk1 : Continuous (fun p : (Link4D Nf → carrierRange L) × carrierRange L ↦
      stapledLinkKer (carrierRange L) (matrixPlaq L) a p.1 ℓ₀ p.2) := by
    unfold stapledLinkKer
    exact (Real.continuous_exp.comp hact_c).div hnorm_c
      (fun p ↦ (stapledLinkNorm_pos (carrierRange L) hs a p.1 ℓ₀).ne')
  exact continuous_integral_compact (probHaar (carrierRange L)) _ (hk1.mul hd1)

private lemma integral_ymExpect4D_stapledLinkDeficit_swap (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (a β : ℝ) {ω : (Link4D Nf → carrierRange L) → ℝ} (hω : Continuous ω)
    (ℓ₀ : Link4D Nc) :
    (∫ V : Link4D Nc → carrierRange L,
      ymExpect4D (carrierRange L) (matrixPlaq L) β Nf
        (fun U ↦ (ω U *
          stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V) *
          stapledLinkDeficit L U ℓ₀ (V ℓ₀)) ∂(linkHaar4D (carrierRange L) Nc)) =
      ymExpect4D (carrierRange L) (matrixPlaq L) β Nf
        (fun U ↦ ω U *
          ∫ v : carrierRange L,
            stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v *
              stapledLinkDeficit L U ℓ₀ v ∂(probHaar (carrierRange L))) := by
  have hs := continuous_matrixPlaq L
  have hfull_c : Continuous
      (Function.uncurry fun (U : Link4D Nf → carrierRange L) (V : Link4D Nc → carrierRange L) ↦
        wilsonBoltzmann4D (matrixPlaq L) β U *
          ((ω U * stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc)
              (matrixPlaq L) a U V) *
            stapledLinkDeficit L U ℓ₀ (V ℓ₀))) :=
    ((continuous_wilsonBoltzmann4D (carrierRange L) hs β).comp continuous_fst).mul
      (((hω.comp continuous_fst).mul
        (continuous_stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) hs a)).mul
        (continuous_stapledLinkDeficit_uv L (Nf := Nf) ℓ₀))
  unfold ymExpect4D
  rw [integral_div]
  congr 1
  have hInt : Integrable
      (Function.uncurry fun (U : Link4D Nf → carrierRange L) (V : Link4D Nc → carrierRange L) ↦
        wilsonBoltzmann4D (matrixPlaq L) β U *
          ((ω U * stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc)
              (matrixPlaq L) a U V) *
            stapledLinkDeficit L U ℓ₀ (V ℓ₀)))
      ((linkHaar4D (carrierRange L) Nf).prod (linkHaar4D (carrierRange L) Nc)) :=
    hfull_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← MeasureTheory.integral_integral_swap hInt]
  refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
  change (∫ V : Link4D Nc → carrierRange L,
      wilsonBoltzmann4D (matrixPlaq L) β U *
        ((ω U * stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc)
            (matrixPlaq L) a U V) *
          stapledLinkDeficit L U ℓ₀ (V ℓ₀)) ∂(linkHaar4D (carrierRange L) Nc)) =
    wilsonBoltzmann4D (matrixPlaq L) β U *
      (ω U * ∫ v : carrierRange L,
        stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v *
          stapledLinkDeficit L U ℓ₀ v ∂(probHaar (carrierRange L)))
  have hfn : (fun V : Link4D Nc → carrierRange L ↦
      wilsonBoltzmann4D (matrixPlaq L) β U *
        ((ω U * stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc)
            (matrixPlaq L) a U V) *
          stapledLinkDeficit L U ℓ₀ (V ℓ₀))) =
      fun V ↦ (wilsonBoltzmann4D (matrixPlaq L) β U * ω U) *
        (stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V *
          stapledLinkDeficit L U ℓ₀ (V ℓ₀)) :=
    funext fun _ ↦ by ring
  rw [hfn, integral_const_mul,
    weighted_stapledBlockKer_marginal_link_eq L a U ℓ₀
      (continuous_stapledLinkDeficit_right L U ℓ₀)]
  ring

/-- **`HIBP2e` (`weighted_joint_stapledLinkDeficit_floor`).**
    All-rung weighted joint stapled-deficit floor: for **every** positive continuous fine weight
    `ω` (at any coarsening rung, with zero bare plaquette hypothesis) and every `0 ≤ a`, the joint
    expectation of `stapledLinkDeficit` at any coarse bond `ℓ₀` is at least
    `(k * d) / (k + 2 * d * a)`. -/
theorem weighted_joint_stapledLinkDeficit_floor (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {a : ℝ} (ha : 0 ≤ a) (β : ℝ)
    {ω : (Link4D Nf → carrierRange L) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (ℓ₀ : Link4D Nc) :
    ((lieDim L : ℝ) * (L.repDim : ℝ)) /
        ((lieDim L : ℝ) + 2 * (L.repDim : ℝ) * a) ≤
      coarseSliceExpect L (Nf := Nf) (Nc := Nc) a β ω
        (fun V ↦ softFibreMean (carrierRange L) (matrixPlaq L) β
          (fun U ↦ ω U *
            stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
          (fun U ↦ stapledLinkDeficit L U ℓ₀ (V ℓ₀))) := by
  have hs := continuous_matrixPlaq L
  have hZω : 0 < ymExpect4D (carrierRange L) (matrixPlaq L) β Nf ω :=
    ymExpect4D_pos_of_pos hs β hω hωpos
  have hcancel : ∀ V : Link4D Nc → carrierRange L,
      coarseSliceWeight L a β ω V *
        softFibreMean (carrierRange L) (matrixPlaq L) β
          (fun U ↦ ω U *
            stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
          (fun U ↦ stapledLinkDeficit L U ℓ₀ (V ℓ₀)) =
      ymExpect4D (carrierRange L) (matrixPlaq L) β Nf
        (fun U ↦ (ω U *
          stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V) *
          stapledLinkDeficit L U ℓ₀ (V ℓ₀)) := by
    intro V
    unfold softFibreMean coarseSliceWeight
    exact mul_div_cancel₀ _ (coarseSliceWeight_pos L a β hω hωpos V).ne'
  unfold coarseSliceExpect
  simp_rw [hcancel]
  rw [integral_ymExpect4D_stapledLinkDeficit_swap L a β hω ℓ₀]
  set c_fl : ℝ := ((lieDim L : ℝ) * (L.repDim : ℝ)) /
    ((lieDim L : ℝ) + 2 * (L.repDim : ℝ) * a)
  have hinter_c := continuous_stapledLinkKer_stapledLinkDeficit_int L (Nf := Nf) a ℓ₀
  rw [le_div_iff₀ hZω]
  have hmono := WilsonTimeSymmetries4D.ymExpect4D_mono (carrierRange L) hs β Nf
    (F := fun U ↦ ω U * c_fl)
    (F' := fun U ↦ ω U * ∫ v : carrierRange L,
      stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v *
        stapledLinkDeficit L U ℓ₀ v ∂(probHaar (carrierRange L)))
    (hω.mul continuous_const) (hω.mul hinter_c)
    (fun U ↦ mul_le_mul_of_nonneg_left
      (stapledLinkKer_stapledLinkDeficit_floor L U ℓ₀ ha) (hωpos U).le)
  have hcm : ymExpect4D (carrierRange L) (matrixPlaq L) β Nf (fun U ↦ ω U * c_fl) =
      c_fl * ymExpect4D (carrierRange L) (matrixPlaq L) β Nf ω := by
    have hfn : (fun U : Link4D Nf → carrierRange L ↦ ω U * c_fl) = fun U ↦ c_fl * ω U :=
      funext fun _ ↦ mul_comm _ _
    rw [hfn, WilsonTimeSymmetries4D.ymExpect4D_const_mul (carrierRange L) (matrixPlaq L) β Nf
      c_fl ω]
  rwa [hcm] at hmono

end AllRungDeficitFloor

/-! ## Section 3 (`HIBP3`): All-Rung Expected Coarse Hessian-Trace Softening -/

section ExpectedHessianSoftening

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Negated basis-summed second variation (free-energy Hessian trace) of the integrated slice at
    coarse bond `ℓ₀` and coarse configuration `V` under arbitrary fine weight `ω`. -/
def sliceLinkHessianTrace (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (a β : ℝ) (ω : (Link4D Nf → carrierRange L) → ℝ)
    (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L) : ℝ :=
  - ∑ i : Fin (lieDim L),
    (a * softFibreMean (carrierRange L) (matrixPlaq L) β
        (fun U ↦ ω U *
          stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
        (stapledFibrePair L (Nf := Nf) ℓ₀ V (canonicalLieBasis L i)
          ((canonicalLieBasis L i).1 * ((canonicalLieBasis L i).1 * 1)) 0) +
      a ^ 2 * softFibreVar (carrierRange L) (matrixPlaq L) β
        (fun U ↦ ω U *
          stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
        (stapledFibrePair L (Nf := Nf) ℓ₀ V (canonicalLieBasis L i)
          ((canonicalLieBasis L i).1 * 1) 0))

/-- **`HIBP3a` (`hasDerivAt_sliceLinkHessianTrace`).**
    Identifies `sliceLinkHessianTrace` as the exact `τ = 0` derivative of the negated basis-summed
    first variation of `-log coarseSliceWeight`. -/
theorem hasDerivAt_sliceLinkHessianTrace (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (a β : ℝ) {ω : (Link4D Nf → carrierRange L) → ℝ} (hω : Continuous ω)
    (hωpos : ∀ U, 0 < ω U) (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L) :
    HasDerivAt
      (fun τ : ℝ ↦ ∑ i : Fin (lieDim L),
        -(a * softFibreMean (carrierRange L) (matrixPlaq L) β
          (fun U ↦ ω U *
            stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
              (coarseCurve L ℓ₀ V (canonicalLieBasis L i) τ))
          (stapledFibrePair L (Nf := Nf) ℓ₀ V (canonicalLieBasis L i)
            ((canonicalLieBasis L i).1 * 1) τ)))
      (sliceLinkHessianTrace L (Nf := Nf) (Nc := Nc) a β ω ℓ₀ V) 0 := by
  have hsum : HasDerivAt
      (fun τ : ℝ ↦ ∑ i : Fin (lieDim L),
        -(a * softFibreMean (carrierRange L) (matrixPlaq L) β
          (fun U ↦ ω U *
            stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
              (coarseCurve L ℓ₀ V (canonicalLieBasis L i) τ))
          (stapledFibrePair L (Nf := Nf) ℓ₀ V (canonicalLieBasis L i)
            ((canonicalLieBasis L i).1 * 1) τ)))
      (∑ i : Fin (lieDim L),
        -(a * softFibreMean (carrierRange L) (matrixPlaq L) β
            (fun U ↦ ω U *
              stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
            (stapledFibrePair L (Nf := Nf) ℓ₀ V (canonicalLieBasis L i)
              ((canonicalLieBasis L i).1 * ((canonicalLieBasis L i).1 * 1)) 0) +
          a ^ 2 * softFibreVar (carrierRange L) (matrixPlaq L) β
            (fun U ↦ ω U *
              stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
            (stapledFibrePair L (Nf := Nf) ℓ₀ V (canonicalLieBasis L i)
              ((canonicalLieBasis L i).1 * 1) 0))) 0 := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hd := (hasDerivAt_weighted_stapled_first_variation_oneParam L (Nf := Nf) (Nc := Nc)
      a β hω hωpos ℓ₀ V (canonicalLieBasis L i) 0).neg
    rwa [coarseCurve_zero_eq L ℓ₀ V (canonicalLieBasis L i)] at hd
  have hrew : (∑ i : Fin (lieDim L),
      -(a * softFibreMean (carrierRange L) (matrixPlaq L) β
          (fun U ↦ ω U *
            stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
          (stapledFibrePair L (Nf := Nf) ℓ₀ V (canonicalLieBasis L i)
            ((canonicalLieBasis L i).1 * ((canonicalLieBasis L i).1 * 1)) 0) +
        a ^ 2 * softFibreVar (carrierRange L) (matrixPlaq L) β
          (fun U ↦ ω U *
            stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
          (stapledFibrePair L (Nf := Nf) ℓ₀ V (canonicalLieBasis L i)
            ((canonicalLieBasis L i).1 * 1) 0))) =
      sliceLinkHessianTrace L (Nf := Nf) (Nc := Nc) a β ω ℓ₀ V := by
    unfold sliceLinkHessianTrace
    rw [Finset.sum_neg_distrib]
  rwa [hrew] at hsum

/-- **`HIBP3b` (`sliceLinkHessianTrace_le_sub_deficit`).**
    Pointwise-in-`V` Hessian-trace upper bound: dropping the non-negative basis fibre variances
    and applying `KF2` bounds `sliceLinkHessianTrace` by
    `k * a - (k / d) * a * softFibreMean ... (stapledLinkDeficit ... (V ℓ₀))`. -/
theorem sliceLinkHessianTrace_le_sub_deficit (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (a β : ℝ) {ω : (Link4D Nf → carrierRange L) → ℝ} (hω : Continuous ω)
    (hωpos : ∀ U, 0 < ω U) (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L) :
    sliceLinkHessianTrace L (Nf := Nf) (Nc := Nc) a β ω ℓ₀ V ≤
      (lieDim L : ℝ) * a -
        ((lieDim L : ℝ) / (L.repDim : ℝ)) * a *
          softFibreMean (carrierRange L) (matrixPlaq L) β
            (fun U ↦ ω U *
              stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
            (fun U ↦ stapledLinkDeficit L U ℓ₀ (V ℓ₀)) := by
  have hs := continuous_matrixPlaq L
  set κ : (Link4D Nf → carrierRange L) → ℝ := fun U ↦
    ω U * stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V
  have hκc : Continuous κ :=
    hω.mul (continuous_stapledBlockKer_left (carrierRange L) (Nf := Nf) (Nc := Nc) hs a V)
  have hκpos : ∀ U, 0 < κ U := fun U ↦
    mul_pos (hωpos U) (stapledBlockKer_pos (carrierRange L) hs a U V)
  have hD : 0 < ymExpect4D (carrierRange L) (matrixPlaq L) β Nf κ :=
    ymExpect4D_pos_of_pos hs β hκc hκpos
  have hvar_nn : 0 ≤ ∑ i : Fin (lieDim L),
      a ^ 2 * softFibreVar (carrierRange L) (matrixPlaq L) β κ
        (stapledFibrePair L (Nf := Nf) ℓ₀ V (canonicalLieBasis L i)
          ((canonicalLieBasis L i).1 * 1) 0) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg a)
      (softFibreVar_nonneg hs β hκc hκpos
        (continuous_stapledFibrePair L (Nf := Nf) ℓ₀ V (canonicalLieBasis L i)
          ((canonicalLieBasis L i).1 * 1) 0))
  have hpt : ∀ U : Link4D Nf → carrierRange L,
      (∑ i : Fin (lieDim L),
        stapledFibrePair L (Nf := Nf) ℓ₀ V (canonicalLieBasis L i)
          ((canonicalLieBasis L i).1 * ((canonicalLieBasis L i).1 * 1)) 0 U) =
      -(lieDim L : ℝ) +
        ((lieDim L : ℝ) / (L.repDim : ℝ)) * stapledLinkDeficit L U ℓ₀ (V ℓ₀) := by
    intro U
    have heq : ∀ i : Fin (lieDim L),
        stapledFibrePair L (Nf := Nf) ℓ₀ V (canonicalLieBasis L i)
          ((canonicalLieBasis L i).1 * ((canonicalLieBasis L i).1 * 1)) 0 U =
        wirePathForce L U ℓ₀ ((canonicalLieBasis L i).1 * (canonicalLieBasis L i).1) (V ℓ₀) := by
      intro i
      unfold stapledFibrePair wirePathForce
      rw [oneParam_zero L (canonicalLieBasis L i), Matrix.mul_one]
      simp only [mul_one]
    rw [Finset.sum_congr rfl fun i _ ↦ heq i]
    exact sum_canonicalLieBasis_wirePathForce_sq_eq L U ℓ₀ (V ℓ₀)
  have hdef_c : Continuous (fun U : Link4D Nf → carrierRange L ↦
      stapledLinkDeficit L U ℓ₀ (V ℓ₀)) := by
    have hfn : (fun U : Link4D Nf → carrierRange L ↦ stapledLinkDeficit L U ℓ₀ (V ℓ₀)) =
        fun U ↦ (L.repDim : ℝ) - stapledFibrePair L (Nf := Nf) ℓ₀ V 0 1 0 U := by
      funext U
      have h1 := wirePathForce_one_eq_sub_deficit L U ℓ₀ (V ℓ₀)
      have h2 : stapledFibrePair L (Nf := Nf) ℓ₀ V 0 1 0 U = wirePathForce L U ℓ₀ 1 (V ℓ₀) := by
        unfold stapledFibrePair wirePathForce
        rw [oneParam_zero L 0]
        simp only [mul_one]
      linarith [h1, h2]
    rw [hfn]
    exact continuous_const.sub (continuous_stapledFibrePair L (Nf := Nf) ℓ₀ V 0 1 0)
  have hsum_mean : (∑ i : Fin (lieDim L),
      softFibreMean (carrierRange L) (matrixPlaq L) β κ
        (stapledFibrePair L (Nf := Nf) ℓ₀ V (canonicalLieBasis L i)
          ((canonicalLieBasis L i).1 * ((canonicalLieBasis L i).1 * 1)) 0)) =
      -(lieDim L : ℝ) +
        ((lieDim L : ℝ) / (L.repDim : ℝ)) *
          softFibreMean (carrierRange L) (matrixPlaq L) β κ
            (fun U ↦ stapledLinkDeficit L U ℓ₀ (V ℓ₀)) := by
    unfold softFibreMean
    have hsum_ym := Peristrophe.ymExpect4D_sum hs β Finset.univ
      (fun (i : Fin (lieDim L)) (U : Link4D Nf → carrierRange L) ↦
        κ U * stapledFibrePair L (Nf := Nf) ℓ₀ V (canonicalLieBasis L i)
          ((canonicalLieBasis L i).1 * ((canonicalLieBasis L i).1 * 1)) 0 U)
      (fun i _ ↦ hκc.mul (continuous_stapledFibrePair L (Nf := Nf) ℓ₀ V
        (canonicalLieBasis L i) _ 0))
    rw [← Finset.sum_div, ← hsum_ym]
    have hfn : (fun U : Link4D Nf → carrierRange L ↦
        ∑ i : Fin (lieDim L), κ U *
          stapledFibrePair L (Nf := Nf) ℓ₀ V (canonicalLieBasis L i)
            ((canonicalLieBasis L i).1 * ((canonicalLieBasis L i).1 * 1)) 0 U) =
        fun U ↦ (-(lieDim L : ℝ)) * κ U +
          ((lieDim L : ℝ) / (L.repDim : ℝ)) * (κ U * stapledLinkDeficit L U ℓ₀ (V ℓ₀)) := by
      funext U
      rw [← Finset.mul_sum, hpt U]
      ring
    have hc_a : Continuous (fun U : Link4D Nf → carrierRange L ↦ (-(lieDim L : ℝ)) * κ U) :=
      continuous_const.mul hκc
    have hc_b : Continuous (fun U : Link4D Nf → carrierRange L ↦
        ((lieDim L : ℝ) / (L.repDim : ℝ)) * (κ U * stapledLinkDeficit L U ℓ₀ (V ℓ₀))) :=
      continuous_const.mul (hκc.mul hdef_c)
    rw [hfn,
      WilsonTimeSymmetries4D.ymExpect4D_add (carrierRange L) hs β Nf hc_a hc_b,
      WilsonTimeSymmetries4D.ymExpect4D_const_mul (carrierRange L) (matrixPlaq L) β Nf
        (-(lieDim L : ℝ)) κ,
      WilsonTimeSymmetries4D.ymExpect4D_const_mul (carrierRange L) (matrixPlaq L) β Nf
        ((lieDim L : ℝ) / (L.repDim : ℝ)) (fun U ↦ κ U * stapledLinkDeficit L U ℓ₀ (V ℓ₀)),
      add_div, mul_div_cancel_right₀ _ hD.ne', mul_div_assoc]
  unfold sliceLinkHessianTrace
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_mean]
  linarith [hvar_nn]

private lemma continuous_stapledFibrePair_joint_zero (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (ℓ₀ : Link4D Nc) (X : rangeTangent L)
    (M : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) :
    Continuous
      (fun p : (Link4D Nc → carrierRange L) × (Link4D Nf → carrierRange L) ↦
        stapledFibrePair L (Nf := Nf) ℓ₀ p.1 X M 0 p.2) := by
  unfold stapledFibrePair
  refine continuous_const.mul (continuous_finsetSum _ fun η _ ↦
    continuous_finsetSum _ fun σ _ ↦ (continuous_trPair L M).comp ?_)
  have hp_c : Continuous (fun U : Link4D Nf → carrierRange L ↦
      stapledPathHolonomy U ℓ₀ η σ) := by
    unfold stapledPathHolonomy fwdTransPath longTwoStep condStepHol
    have hc_step : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
        Continuous (fun U : Link4D Nf → carrierRange L ↦
          bif b then U (y, ν) else (1 : carrierRange L)) := by
      intro y ν b; cases b
      · exact continuous_const
      · exact continuous_apply (y, ν)
    exact (((((hc_step _ _ _).mul (hc_step _ _ _)).mul (hc_step _ _ _)).mul
      (hc_step _ _ _)).mul ((continuous_apply _).mul (continuous_apply _))).mul
      ((((hc_step _ _ _).mul (hc_step _ _ _)).mul (hc_step _ _ _)).mul
        (hc_step _ _ _)).inv
  exact (((hp_c.comp continuous_snd).inv).mul
    ((continuous_apply ℓ₀).comp continuous_fst)).mul continuous_const

private lemma continuous_softFibreMean_param (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (a β : ℝ) {ω : (Link4D Nf → carrierRange L) → ℝ} (hω : Continuous ω)
    (hωpos : ∀ U, 0 < ω U)
    {F : (Link4D Nc → carrierRange L) → (Link4D Nf → carrierRange L) → ℝ}
    (hF : Continuous (fun p : (Link4D Nc → carrierRange L) × (Link4D Nf → carrierRange L) ↦
      F p.1 p.2)) :
    Continuous (fun V : Link4D Nc → carrierRange L ↦
      softFibreMean (carrierRange L) (matrixPlaq L) β
        (fun U ↦ ω U *
          stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
        (F V)) := by
  have hs := continuous_matrixPlaq L
  have hden_c := continuous_coarseSliceWeight L (Nf := Nf) (Nc := Nc) a β hω
  have hnum_c : Continuous (fun V : Link4D Nc → carrierRange L ↦
      ymExpect4D (carrierRange L) (matrixPlaq L) β Nf
        (fun U ↦ (ω U *
          stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V) *
          F V U)) := by
    refine continuous_ymExpect4D_param L β ?_
    have hker := (continuous_stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) hs a).comp
      (continuous_snd.prodMk continuous_fst)
    exact ((hω.comp continuous_snd).mul hker).mul hF
  exact hnum_c.div hden_c (fun V ↦ (coarseSliceWeight_pos L a β hω hωpos V).ne')

private lemma continuous_sliceLinkHessianTrace (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (a β : ℝ) {ω : (Link4D Nf → carrierRange L) → ℝ} (hω : Continuous ω)
    (hωpos : ∀ U, 0 < ω U) (ℓ₀ : Link4D Nc) :
    Continuous (sliceLinkHessianTrace L (Nf := Nf) (Nc := Nc) a β ω ℓ₀) := by
  unfold sliceLinkHessianTrace softFibreVar
  refine Continuous.neg (continuous_finsetSum _ fun i _ ↦ ?_)
  have hc1 := continuous_softFibreMean_param L a β hω hωpos
    (F := fun V U ↦ stapledFibrePair L (Nf := Nf) ℓ₀ V (canonicalLieBasis L i)
      ((canonicalLieBasis L i).1 * ((canonicalLieBasis L i).1 * 1)) 0 U)
    (continuous_stapledFibrePair_joint_zero L ℓ₀ (canonicalLieBasis L i)
      ((canonicalLieBasis L i).1 * ((canonicalLieBasis L i).1 * 1)))
  have hj2 := continuous_stapledFibrePair_joint_zero L (Nf := Nf) ℓ₀ (canonicalLieBasis L i)
    ((canonicalLieBasis L i).1 * 1)
  have hc2 := continuous_softFibreMean_param L a β hω hωpos
    (F := fun V U ↦ (stapledFibrePair L (Nf := Nf) ℓ₀ V (canonicalLieBasis L i)
      ((canonicalLieBasis L i).1 * 1) 0 U) ^ 2)
    (hj2.pow 2)
  have hc3 := continuous_softFibreMean_param L a β hω hωpos
    (F := fun V U ↦ stapledFibrePair L (Nf := Nf) ℓ₀ V (canonicalLieBasis L i)
      ((canonicalLieBasis L i).1 * 1) 0 U)
    hj2
  exact (continuous_const.mul hc1).add (continuous_const.mul (hc2.sub (hc3.pow 2)))

/-- **`HIBP3c` (`expected_sliceLinkHessianTrace_softening_le`).**
    Universal all-rung expected coarse Hessian-trace softening: at **every** positive continuous
    fine weight `ω` (with zero bare plaquette hypothesis) and **every** `a > 0`, the coarse
    marginal expectation of `sliceLinkHessianTrace` at any coarse bond `ℓ₀` is bounded above by
    `(2 * d * k * a ^ 2) / (k + 2 * d * a) < k * a`, and by `(1 / 2) * (k * a)` whenever
    `2 * d * a ≤ k`. -/
theorem expected_sliceLinkHessianTrace_softening_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {a : ℝ} (ha : 0 < a) (β : ℝ)
    {ω : (Link4D Nf → carrierRange L) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (ℓ₀ : Link4D Nc) :
    coarseSliceExpect L (Nf := Nf) (Nc := Nc) a β ω
        (sliceLinkHessianTrace L (Nf := Nf) (Nc := Nc) a β ω ℓ₀) ≤
      (2 * (L.repDim : ℝ) * (lieDim L : ℝ) * a ^ 2) /
        ((lieDim L : ℝ) + 2 * (L.repDim : ℝ) * a) ∧
    (2 * (L.repDim : ℝ) * (lieDim L : ℝ) * a ^ 2) /
        ((lieDim L : ℝ) + 2 * (L.repDim : ℝ) * a) <
      (lieDim L : ℝ) * a ∧
    (2 * (L.repDim : ℝ) * a ≤ (lieDim L : ℝ) →
      coarseSliceExpect L (Nf := Nf) (Nc := Nc) a β ω
          (sliceLinkHessianTrace L (Nf := Nf) (Nc := Nc) a β ω ℓ₀) ≤
        (1 / 2 : ℝ) * ((lieDim L : ℝ) * a)) := by
  have hs := continuous_matrixPlaq L
  have hk_pos : (0 : ℝ) < (lieDim L : ℝ) := by
    have h3 : 3 ≤ lieDim L := three_le_finrank_lieTangent L
    exact_mod_cast (by omega : 0 < lieDim L)
  have hd_pos : (0 : ℝ) < (L.repDim : ℝ) := by
    have h2 := L.hrepDim
    exact_mod_cast (by omega : 0 < L.repDim)
  have hZω : 0 < ymExpect4D (carrierRange L) (matrixPlaq L) β Nf ω :=
    ymExpect4D_pos_of_pos hs β hω hωpos
  have hW_c := continuous_coarseSliceWeight L (Nf := Nf) (Nc := Nc) a β hω
  have hH_c := continuous_sliceLinkHessianTrace L (Nf := Nf) (Nc := Nc) a β hω hωpos ℓ₀
  have hD_mean_c : Continuous (fun V : Link4D Nc → carrierRange L ↦
      softFibreMean (carrierRange L) (matrixPlaq L) β
        (fun U ↦ ω U *
          stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
        (fun U ↦ stapledLinkDeficit L U ℓ₀ (V ℓ₀))) := by
    have hfn : (fun p : (Link4D Nc → carrierRange L) × (Link4D Nf → carrierRange L) ↦
        stapledLinkDeficit L p.2 ℓ₀ (p.1 ℓ₀)) =
        fun p ↦ (L.repDim : ℝ) - stapledFibrePair L (Nf := Nf) ℓ₀ p.1 0 1 0 p.2 := by
      funext p
      have h1 := wirePathForce_one_eq_sub_deficit L p.2 ℓ₀ (p.1 ℓ₀)
      have h2 : stapledFibrePair L (Nf := Nf) ℓ₀ p.1 0 1 0 p.2 =
          wirePathForce L p.2 ℓ₀ 1 (p.1 ℓ₀) := by
        unfold stapledFibrePair wirePathForce
        rw [oneParam_zero L 0]
        simp only [mul_one]
      linarith [h1, h2]
    refine continuous_softFibreMean_param L a β hω hωpos
      (F := fun V U ↦ stapledLinkDeficit L U ℓ₀ (V ℓ₀)) ?_
    rw [hfn]
    exact continuous_const.sub (continuous_stapledFibrePair_joint_zero L ℓ₀ 0 1)
  have hexp_le : coarseSliceExpect L (Nf := Nf) (Nc := Nc) a β ω
        (sliceLinkHessianTrace L (Nf := Nf) (Nc := Nc) a β ω ℓ₀) ≤
      (lieDim L : ℝ) * a -
        ((lieDim L : ℝ) / (L.repDim : ℝ)) * a *
          coarseSliceExpect L (Nf := Nf) (Nc := Nc) a β ω
            (fun V ↦ softFibreMean (carrierRange L) (matrixPlaq L) β
              (fun U ↦ ω U *
                stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
              (fun U ↦ stapledLinkDeficit L U ℓ₀ (V ℓ₀))) := by
    unfold coarseSliceExpect
    set rhs_fn : (Link4D Nc → carrierRange L) → ℝ := fun V ↦
      coarseSliceWeight L a β ω V *
        ((lieDim L : ℝ) * a -
          ((lieDim L : ℝ) / (L.repDim : ℝ)) * a *
            softFibreMean (carrierRange L) (matrixPlaq L) β
              (fun U ↦ ω U *
                stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
              (fun U ↦ stapledLinkDeficit L U ℓ₀ (V ℓ₀)))
    have hint_le :
        (∫ V : Link4D Nc → carrierRange L,
          coarseSliceWeight L a β ω V * sliceLinkHessianTrace L a β ω ℓ₀ V
            ∂(linkHaar4D (carrierRange L) Nc)) ≤
        ∫ V : Link4D Nc → carrierRange L, rhs_fn V ∂(linkHaar4D (carrierRange L) Nc) := by
      have hc_lhs : Continuous (fun V : Link4D Nc → carrierRange L ↦
          coarseSliceWeight L a β ω V * sliceLinkHessianTrace L a β ω ℓ₀ V) :=
        hW_c.mul hH_c
      have hc_rhs : Continuous rhs_fn :=
        hW_c.mul (continuous_const.sub (continuous_const.mul hD_mean_c))
      exact integral_mono
        (hc_lhs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hc_rhs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        fun V ↦ mul_le_mul_of_nonneg_left
          (sliceLinkHessianTrace_le_sub_deficit L a β hω hωpos ℓ₀ V)
          (coarseSliceWeight_pos L a β hω hωpos V).le
    have hint_eq :
        (∫ V : Link4D Nc → carrierRange L, rhs_fn V ∂(linkHaar4D (carrierRange L) Nc)) /
          ymExpect4D (carrierRange L) (matrixPlaq L) β Nf ω =
        (lieDim L : ℝ) * a -
          ((lieDim L : ℝ) / (L.repDim : ℝ)) * a *
            ((∫ V : Link4D Nc → carrierRange L,
              coarseSliceWeight L a β ω V *
                softFibreMean (carrierRange L) (matrixPlaq L) β
                  (fun U ↦ ω U *
                    stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
                  (fun U ↦ stapledLinkDeficit L U ℓ₀ (V ℓ₀))
                ∂(linkHaar4D (carrierRange L) Nc)) /
              ymExpect4D (carrierRange L) (matrixPlaq L) β Nf ω) := by
      have hfn : rhs_fn =
          fun V : Link4D Nc → carrierRange L ↦
            ((lieDim L : ℝ) * a) * coarseSliceWeight L a β ω V -
              (((lieDim L : ℝ) / (L.repDim : ℝ)) * a) *
                (coarseSliceWeight L a β ω V *
                  softFibreMean (carrierRange L) (matrixPlaq L) β
                    (fun U ↦ ω U *
                      stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
                    (fun U ↦ stapledLinkDeficit L U ℓ₀ (V ℓ₀))) :=
        funext fun _ ↦ by dsimp only [rhs_fn]; ring
      have hc_a : Continuous (fun V : Link4D Nc → carrierRange L ↦
          ((lieDim L : ℝ) * a) * coarseSliceWeight L a β ω V) :=
        continuous_const.mul hW_c
      have hc_b : Continuous (fun V : Link4D Nc → carrierRange L ↦
          (((lieDim L : ℝ) / (L.repDim : ℝ)) * a) *
            (coarseSliceWeight L a β ω V *
              softFibreMean (carrierRange L) (matrixPlaq L) β
                (fun U ↦ ω U *
                  stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
                (fun U ↦ stapledLinkDeficit L U ℓ₀ (V ℓ₀)))) :=
        continuous_const.mul (hW_c.mul hD_mean_c)
      rw [hfn, integral_sub
        (hc_a.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hc_b.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
        integral_const_mul, integral_const_mul, integral_coarseSliceWeight_eq L a β hω,
        sub_div, mul_div_cancel_right₀ _ hZω.ne', mul_div_assoc]
    exact (div_le_div_of_nonneg_right hint_le hZω.le).trans_eq hint_eq
  have hfloor := weighted_joint_stapledLinkDeficit_floor L (Nf := Nf) (Nc := Nc) ha.le β hω hωpos ℓ₀
  have hcoef_pos : 0 ≤ ((lieDim L : ℝ) / (L.repDim : ℝ)) * a := by positivity
  have hden_pos : 0 < (lieDim L : ℝ) + 2 * (L.repDim : ℝ) * a := by positivity
  have hupper : coarseSliceExpect L (Nf := Nf) (Nc := Nc) a β ω
        (sliceLinkHessianTrace L (Nf := Nf) (Nc := Nc) a β ω ℓ₀) ≤
      (2 * (L.repDim : ℝ) * (lieDim L : ℝ) * a ^ 2) /
        ((lieDim L : ℝ) + 2 * (L.repDim : ℝ) * a) := by
    have hmul := mul_le_mul_of_nonneg_left hfloor hcoef_pos
    have halg : (lieDim L : ℝ) * a -
        ((lieDim L : ℝ) / (L.repDim : ℝ)) * a *
          (((lieDim L : ℝ) * (L.repDim : ℝ)) /
            ((lieDim L : ℝ) + 2 * (L.repDim : ℝ) * a)) =
      (2 * (L.repDim : ℝ) * (lieDim L : ℝ) * a ^ 2) /
        ((lieDim L : ℝ) + 2 * (L.repDim : ℝ) * a) := by
      field_simp [hd_pos.ne', hden_pos.ne']
      ring
    linarith [hexp_le, hmul, halg]
  have hstrict : (2 * (L.repDim : ℝ) * (lieDim L : ℝ) * a ^ 2) /
        ((lieDim L : ℝ) + 2 * (L.repDim : ℝ) * a) <
      (lieDim L : ℝ) * a := by
    rw [div_lt_iff₀ hden_pos]
    have hka_pos : 0 < (lieDim L : ℝ) * a := mul_pos hk_pos ha
    nlinarith [mul_pos hk_pos hka_pos]
  refine ⟨hupper, hstrict, fun hsmall ↦ hupper.trans ?_⟩
  rw [div_le_iff₀ hden_pos]
  have hka_nn : 0 ≤ (lieDim L : ℝ) * a := (mul_pos hk_pos ha).le
  nlinarith [mul_le_mul_of_nonneg_left hsmall hka_nn]

end ExpectedHessianSoftening

end

end Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS24D
