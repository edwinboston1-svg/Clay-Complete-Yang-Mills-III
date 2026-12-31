/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
import Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
import Aperanton.UVSignedPerm384AndLayer2ASynthesis4D

/-!
# Outright Zero-Premise Discharges of Kinds 1, 2, 3, 5, 6 of the 46-Clause Layer-3B Bundle and
  `384`-Element `SignedPerm4` Hypercubic Sector Tower
  (`Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D`, `OZPK1`–`OZPK3`)

Staked strictly prior to authoring in `STDLIB/build/aperanton/gate2_agy_20261206/STAKES.md` §22
(`2026-12-07 02:45 EST`, `HEAD = def194ff04`), answering Section 13 (lines 297–305) of
`STDLIB/build/aperanton/exothen2/unify/agy/HANDOFF_TO_f0b73852.md` for
`Layer3BIdentityCoverClusterFreeHyp` (`Aperanton.IdentityCoverClusterDischarge4D:372–731`,
46 conjuncts `#1`–`#46`, Kinds `1`–`11` of
`DOCS/III-CLAY-COMPLETE-YANG-MILLS-PLAN-OF-RECORD-4D-PREREGISTRATION.md` §3.III lines 195–218).

**`(UNB)` is NOT PROVED. `(A)` is NOT PROVED. `hoffB` is NOT PROVED.**
`W = 0`: constructive bijective `KroneckerSectorIdx` / `Finsupp.single` sector decomposition,
`384`-element `SignedPerm4` (`B_4`) hyperoctahedral Reynolds symmetrization on displaced-plaquette
words and closed-loop polynomials, `UCSB1` finite-rung `SignedPerm4` Schwinger invariance, and
full-measure `ICNR2` shift/damped reflection decomposition. Zero proof holes, zero custom
postulates, zero kernel-bypass evaluators, zero direct `Mathlib.*` imports, and zero scratch
imports.

## What this file proves

1. **`OZPK1` (`NonTagSummand4D`, `nonTagRankZero`, `nonTagBijectiveEmbed`,
   `fullBijectiveBasisEquiv`, `fullBijectiveToBasis`,
   `outright_zeroPremise_kind5_signs_and_all22_kind6_sectorLaws`,
   `pempty_higher_refutes_toBasis_clause25_on_su2`):**
   - Exhibits explicit constructive sector data (`Higher := NonTagSummand4D`,
     `higherRank := fun _ ↦ 0`, `basisChan := kroneckerBasisEmbed nonTagBijectiveEmbed`,
     `toBasis := fun α ↦ Finsupp.single (fullBijectiveBasisEquiv.symm α) 1`) and proves **outright
     with ZERO hypotheses** across every `(G, L)`, every `F_faith`, every schedule, and **every**
     `P_ctr : CurvatureRenormTower4D`:
     - **Kind 5 sign clauses (`#14–#15`, `IdentityCoverClusterDischarge4D:480–481`)** word for
       word (`2 / 2`);
     - **ALL `22` clauses of Kind 6 (`#17–#38`, `IdentityCoverClusterDischarge4D:496–548`,
       `22 / 22`, including `toBasis` `#23–#25` lines `503–519`)** word for word.
   - Proves on `SU2Group` (`cube4 4`) that `Higher = PEmpty` (`icnrEmptyHigherEmbed`) **refutes**
     Kind-6 Conjunct `#25` at `α = embedPoly4D [(![0, 2, 0, 0], (0, 1))]`.
2. **`OZPK2` (`actCellPlaqWord`, `actCellClosedLoopPoly`, `hypercubicReflWiredTower4D`,
   `canonicalReflWired_plaq01_breaks_perm12_on_su2`,
   `hypercubicReflWiredTower4D_signedPerm384_and_outright_kinds123`):**
   - Proves on `SU2Group` (`cube4 M`, `2 ≤ M`) that under `canonicalReflWiredTower4D`, the single
     plaquette `w₀ = [(0, 0, 1)]` (`polyMix = []`) breaks `(1 ↔ 2)` axis permutation by `-4`,
     exhibiting the anisotropy tension between `higherRank = 0` (`D_so4 = 1`) and `#39`
     (`hrot_sc_mc`) on `canonicalReflWiredTower4D`;
   - Constructs the `384`-element `SignedPerm4`-symmetrized tower `hypercubicReflWiredTower4D`
     and proves **outright with ZERO analytic premise**:
     - Exact finite-rung `384`-element `SignedPerm4` (`B_4`) hyperoctahedral invariance of
       `siteCorr` (off-grid) and `latticeSchwinger` on every `embedPoly4D w`, every
       `embedAuxLoopPoly4D p`, and every non-wire `embedLoopPoly4D p`, plus
       `HasPolyBoundedRenormMultipliers4D` and `IsReflWiredRenormPackage4D` (`v_inr = 0` on all
       `Sum.inr` channels outside `figEightHead`);
     - **Kind 1 (`#1`, `IdentityCoverClusterDischarge4D:428–435`, `1 / 1`)** word for word;
     - **Kind 2 (`#2–#5`, `IdentityCoverClusterDischarge4D:436–445`, `4 / 4`)** word for word;
     - **Kind 3 raw-field bounds (`#10–#12`, `IdentityCoverClusterDischarge4D:448–453`, `3 / 3`)**
       word for word (given `0 < ℓ_conf`).
3. **`OZPK3` (`IsZeroShiftReflChannel4D`, `outright_zeroPremise_kind5_clause16_on_zeroShift`,
   `su2_curvQuad0123_finiteRung_reflPartner_ne_self`,
   `hrefl_sc_asymp_all46_of_fullMeasureCollar_clause13`,
   `layer3BClusterFree_of_remaining13DynamicClauses`):**
   - Proves **outright with ZERO analytic premise** (`F_sc.wilsonPlaq = L.carrier.wilsonPlaq` only)
     that Kind-5 Conjunct `#16` (`IdentityCoverClusterDischarge4D:482–495`) has finite-`m`
     difference **identically `0`** on every tuple of `IsZeroShiftReflChannel4D` channels (all `18`
     Primary-18 tags, all `148` degenerate + electric-electric `.curvQuad` tags, all
     `embedPoly4D w`, all non-`figEight` `embedLoopPoly4D p` including `emCovDerivHead`, and all
     `embedAuxLoopPoly4D p`), paired with the `SU(2)` finite-`m` non-vanishing check on
     `.curvQuad 0 1 2 3` (`§9AV`);
   - Discharges `#16` across **all** `46`-bundle channel tuples directly from `#6–#9` + `#13` (the
     finish line's own full-measure joint collar clause, naming no exterior `W` and no
     `ballCondExpect`), removing **all `33` conjuncts `#1–#5, #10–#12, #14–#38`** (complete Kinds
     `1, 2, 5, 6` + Kind-3 raw-field bounds) from `Layer3BIdentityCoverClusterFreeHyp` and leaving
     only the remaining `13` dynamical conjuncts word for word.

## What this file does not prove

- `(UNB)` is NOT PROVED. `(A)` is NOT PROVED. `hoffB` is NOT PROVED.
- The `13` remaining dynamical conjuncts of `Layer3BIdentityCoverClusterFreeHyp` (`#6–#9` + `#13`
  full-measure separated-annulus Weibull collar, `#39` continuum `SO(4)` rotation `hrot_sc_mc`,
  `#40` stress-divergence Ward vanishing, `#41–#42` `0^{-+}` and `2^{++}` reflection-pair floors,
  `#43` limit non-degeneracy / Gram independence / translation-generator block, and `#44–#46`
  full-measure short-distance OPE) are NOT proved here and remain explicit hypotheses in
  `layer3BClusterFree_of_remaining13DynamicClauses`.
- Consistent with `§9AV` (`5cd73c068e`), Kind-5 Conjunct `#16` does not vanish identically at
  finite `m` on the `108` magnetic-magnetic / electric-magnetic `.curvQuad` tags or the `81`
  spatial `figEightHead` loops; its asymptotic `m → ∞` discharge across all channels in `OZPK3b`
  uses the full-measure collar `#13`.
- The four-dimensional continuum Yang–Mills existence and mass gap problem is NOT proved.

## Entered into the library on 2026-12-07, with its grade at entry

From the scratch folder of the session f0b73852 (`STDLIB/build/aperanton/gate2_agy_20261206`);
the text is unchanged but for this section. GRADE, IN TWO PARTS.

(1) FOR EVERY TOWER. `outright_zeroPremise_kind5_signs_and_all22_kind6_sectorLaws`: with one
fixed choice of the sector data (every channel a basis channel; every non-tag channel its own
sector of rank zero) the two sign clauses of kind 5 and the 22 clauses of kind 6 of the
46-clause bundle hold, whatever the tower. That choice commits the limit field of every
non-tag channel to be a scalar under rotations (through the rotation clause, conjunct 39).

(2) AT ONE FIXED TOWER. `hypercubicReflWiredTower4D` has the canonical multipliers (a power of
the inverse spacing with no factor of the coupling), sums every non-tag channel over the 384
signed permutations, and subtracts no shorter word. For it: kind 1, kind 2, the raw bounds of
kind 3, the reflection clause (conjunct 16) from the joint clause, and the assembly
`layer3BClusterFree_of_remaining13DynamicClauses`, whose hypothesis is the other 13 conjuncts
AT THAT TOWER. READ ON 2026-12-07 (ARGUED, not compiled; the note
`STDLIB/build/aperanton/exothen2/unify/agy/desk/LAYER3B_FIXED_TOWER_AUDIT_2026-12-07.md`): that
hypothesis cannot be met. (a) The stress channel under the multiplier `a^(-4)` is the squared
bare coupling times the canonical stress tensor, so its correlations tend to zero along the
schedule: the floor of conjunct 42 and the clause that the stress channel generates the
translations fail. (b) A word of two plaquettes under `a^(-8)` with no subtraction contains
`a^(-4)` times the mean plaquette times the one-plaquette channels (an algebraic identity), so
its correlations are unbounded: the joint clause (conjunct 13) and the rotation clause
(conjunct 39) fail. So the assembly does not shorten the third hypothesis; part (1) does. The
form that would: the conjuncts of kinds 1, 2, 3, 5 and 6 for every tower of a class given by
laws, with the multipliers, the mixing lists and the constants left free.
-/

set_option autoImplicit false

namespace Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D

open Aperanton.LatticeStressFieldDiagonalSignChanged4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D

noncomputable section

/-! ## Section 1 (`OZPK1`): Constructive Bijective Sector Data and Outright Zero-Premise Proof
    of Kind-5 Signs (`#14–#15`) and All `22` Kind-6 Clauses (`#17–#38`) -/

/-- Exact coproduct type of all non-tag channels in `FullChannelIdx4D`. -/
abbrev NonTagSummand4D : Type :=
  DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D

/-- Scalar (`4 ^ 0 = 1`) Kronecker rank assignment on `NonTagSummand4D`. -/
abbrev nonTagRankZero : NonTagSummand4D → ℕ :=
  fun _ ↦ 0

/-- Canonical bijective embedding of `(Σ h : NonTagSummand4D, Fin (4 ^ 0))` onto
    `NonTagSummand4D`. -/
def nonTagBijectiveEmbed :
    (Σ h : NonTagSummand4D, Fin (4 ^ nonTagRankZero h)) ↪ NonTagSummand4D where
  toFun u := u.1
  inj' u v h := by
    cases u with | mk hu iu =>
    cases v with | mk hv iv =>
    dsimp only at h
    subst h
    have h1 : iu.1 < 1 := iu.2
    have h2 : iv.1 < 1 := iv.2
    exact congrArg (Sigma.mk hu) (Fin.ext (by omega))

/-- Exact equivalence `(Σ s : KroneckerSectorIdx NonTagSummand4D, Fin (secDim s)) ≃
    FullChannelIdx4D` underlying `kroneckerBasisEmbed nonTagBijectiveEmbed`. -/
def fullBijectiveBasisEquiv :
    (Σ s : KroneckerSectorIdx NonTagSummand4D,
      Fin (kroneckerSecDim nonTagRankZero s)) ≃ FullChannelIdx4D where
  toFun := kroneckerBasisEmbed nonTagBijectiveEmbed
  invFun
    | Sum.inl .scalar0pp => ⟨.scalar, ⟨0, Nat.zero_lt_one⟩⟩
    | Sum.inl .pseudoscalar0mp => ⟨.pseudo, ⟨0, Nat.zero_lt_one⟩⟩
    | Sum.inl (.stress2pp μ ν) => ⟨.stress, equivStress16 (μ, ν)⟩
    | Sum.inl (.curvQuad i j k l) => ⟨.curv, equivCurv256 (i, j, k, l)⟩
    | Sum.inr s => ⟨.higher s, ⟨0, Nat.zero_lt_one⟩⟩
  left_inv u := by
    rcases u with ⟨s, idx⟩
    cases s with
    | scalar =>
        have hlt : idx.1 < 1 := idx.2
        have h0 : idx = ⟨0, Nat.zero_lt_one⟩ := by
          apply Fin.ext; change idx.1 = 0; omega
        subst h0; rfl
    | pseudo =>
        have hlt : idx.1 < 1 := idx.2
        have h0 : idx = ⟨0, Nat.zero_lt_one⟩ := by
          apply Fin.ext; change idx.1 = 0; omega
        subst h0; rfl
    | stress =>
        change (⟨.stress, equivStress16 (equivStress16.symm idx)⟩ :
          Σ s : KroneckerSectorIdx NonTagSummand4D,
            Fin (kroneckerSecDim nonTagRankZero s)) = ⟨.stress, idx⟩
        rw [Equiv.apply_symm_apply]
    | curv =>
        change (⟨.curv, equivCurv256 ((equivCurv256.symm idx).1,
            (equivCurv256.symm idx).2.1, (equivCurv256.symm idx).2.2.1,
            (equivCurv256.symm idx).2.2.2)⟩ :
          Σ s : KroneckerSectorIdx NonTagSummand4D,
            Fin (kroneckerSecDim nonTagRankZero s)) = ⟨.curv, idx⟩
        rw [Equiv.apply_symm_apply]
    | higher h =>
        have hlt : idx.1 < 1 := idx.2
        have h0 : idx = ⟨0, Nat.zero_lt_one⟩ := by
          apply Fin.ext; change idx.1 = 0; omega
        subst h0; rfl
  right_inv α := by
    rcases α with t | s
    · cases t with
      | scalar0pp => rfl
      | pseudoscalar0mp => rfl
      | stress2pp μ ν =>
          change Sum.inl (CurvatureChannelTag4D.stress2pp
            (equivStress16.symm (equivStress16 (μ, ν))).1
            (equivStress16.symm (equivStress16 (μ, ν))).2) = _
          rw [Equiv.symm_apply_apply]
      | curvQuad i j k l =>
          change Sum.inl (CurvatureChannelTag4D.curvQuad
            (equivCurv256.symm (equivCurv256 (i, j, k, l))).1
            (equivCurv256.symm (equivCurv256 (i, j, k, l))).2.1
            (equivCurv256.symm (equivCurv256 (i, j, k, l))).2.2.1
            (equivCurv256.symm (equivCurv256 (i, j, k, l))).2.2.2) = _
          rw [Equiv.symm_apply_apply]
    · rfl

/-- Constructive `m`-independent sector basis decomposition `toBasis` satisfying Clauses `#23–#25`
    of `Layer3BIdentityCoverClusterFreeHyp` for every renormalization tower `P_ctr`. -/
def fullBijectiveToBasis (α : FullChannelIdx4D) :
    (Σ s : KroneckerSectorIdx NonTagSummand4D,
      Fin (kroneckerSecDim nonTagRankZero s)) →₀ ℝ :=
  Finsupp.single (fullBijectiveBasisEquiv.symm α) 1

/-- Reducible sector index abbreviation for clean theorem signatures without nested `let`. -/
abbrev FullSectorIdx4D : Type :=
  KroneckerSectorIdx NonTagSummand4D

/-- Reducible sector dimension abbreviation (`1, 1, 16, 256, 1`). -/
abbrev fullSecDim4D : FullSectorIdx4D → ℕ :=
  kroneckerSecDim nonTagRankZero

/-- Reducible sector basis channel embedding (`fullBijectiveBasisEquiv.toEmbedding`). -/
abbrev fullBasisChan4D :
    (Σ s : FullSectorIdx4D, Fin (fullSecDim4D s)) ↪ FullChannelIdx4D :=
  kroneckerBasisEmbed nonTagBijectiveEmbed

/-- Reducible global reflection sign table (`tagThetaSign4D` on tags, `+1` on `Sum.inr`). -/
abbrev fullThetaSign4D : FullChannelIdx4D → ℝ :=
  kroneckerThetaSign nonTagBijectiveEmbed

/-- Reducible real `SO(4)` sector representation matrices. -/
abbrev fullDso4 :
    ∀ s : FullSectorIdx4D,
      Matrix.specialOrthogonalGroup (Fin 4) ℝ → Fin (fullSecDim4D s) → Fin (fullSecDim4D s) → ℝ :=
  kroneckerD_so4 nonTagRankZero

/-- Reducible holomorphic `ComplexSO4` sector representation homomorphisms. -/
abbrev fullMcso4 :
    ∀ s : FullSectorIdx4D,
      ComplexSO4 →* Matrix (Fin (fullSecDim4D s)) (Fin (fullSecDim4D s)) ℂ :=
  kroneckerM_cso4 nonTagRankZero

/-- Reducible `Fin 1` index `0` for `secScalar` and `secPseudo`. -/
abbrev idxZero1 : Fin 1 :=
  ⟨0, Nat.zero_lt_one⟩

lemma fullThetaSign4D_inr (s : NonTagSummand4D) :
    fullThetaSign4D (Sum.inr s) = 1 := by
  have h : Sum.inr s = fullBasisChan4D ⟨.higher s, idxZero1⟩ := rfl
  rw [h]
  change @dite ℝ (∃ u : Σ h' : NonTagSummand4D, Fin (4 ^ nonTagRankZero h'),
      nonTagBijectiveEmbed u = nonTagBijectiveEmbed ⟨s, idxZero1⟩) (Classical.propDecidable _)
    (fun hex ↦ (-1 : ℝ) ^ countZeroIndices
      ((finTupleEquiv4 (nonTagRankZero hex.choose.1)).symm hex.choose.2))
    (fun _ ↦ 1) = 1
  split_ifs with hex
  · have heq : hex.choose = ⟨s, idxZero1⟩ := nonTagBijectiveEmbed.injective hex.choose_spec
    rw [heq]
    have hc0 : countZeroIndices ((finTupleEquiv4 0).symm idxZero1) = 0 := by
      unfold countZeroIndices
      simp
    rw [hc0, pow_zero]
  · rfl

/-- **`OZPK1a` (`outright_zeroPremise_kind5_signs_and_all22_kind6_sectorLaws` — zero premises):**
    Discharges **word for word** Kind-5 Conjuncts `#14–#15`
    (`IdentityCoverClusterDischarge4D:480–481`) and **all `22` Kind-6 Conjuncts `#17–#38`**
    (`IdentityCoverClusterDischarge4D:496–548`, including `toBasis` `#23–#25` lines `503–519`)
    across every `(G, L)`, every `F_faith`, every schedule, and every `P_ctr`. -/
theorem outright_zeroPremise_kind5_signs_and_all22_kind6_sectorLaws :
    (∀ t : CurvatureChannelTag4D, fullThetaSign4D (embedTag4D t) = tagThetaSign4D t) ∧
    (∀ α : FullChannelIdx4D, fullThetaSign4D α = 1 ∨ fullThetaSign4D α = -1) ∧
    (∀ i : Fin (fullSecDim4D .scalar), i = idxZero1) ∧
    fullBasisChan4D ⟨.scalar, idxZero1⟩ = embedTag4D .scalar0pp ∧
    (∀ i : Fin (fullSecDim4D .pseudo), i = idxZero1) ∧
    fullBasisChan4D ⟨.pseudo, idxZero1⟩ = embedTag4D .pseudoscalar0mp ∧
    (∀ p : Fin 4 × Fin 4,
      fullBasisChan4D ⟨.stress, equivStress16 p⟩ = embedTag4D (.stress2pp p.1 p.2)) ∧
    (∀ p : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      fullBasisChan4D ⟨.curv, equivCurv256 p⟩ =
        embedTag4D (.curvQuad p.1 p.2.1 p.2.2.1 p.2.2.2)) ∧
    (∀ u : Σ s : FullSectorIdx4D, Fin (fullSecDim4D s),
      fullBijectiveToBasis (fullBasisChan4D u) = Finsupp.single u 1) ∧
    (∀ (α : FullChannelIdx4D) (u : Σ s : FullSectorIdx4D, Fin (fullSecDim4D s)),
      u ∈ (fullBijectiveToBasis α).support →
        fullThetaSign4D (fullBasisChan4D u) = fullThetaSign4D α) ∧
    (∀ {G : Type} [Group G] [TopologicalSpace G]
      {d d_F : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (R_aux : ContUnitaryRep G d_F)
      (N_lat : ℕ → ℕ)
      (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
      (P_ctr : CurvatureRenormTower4D)
      (m : ℕ) (α : FullChannelIdx4D) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr α m x U =
        ∑ u ∈ (fullBijectiveToBasis α).support,
          fullBijectiveToBasis α u *
            latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr (fullBasisChan4D u) m x U) ∧
    (∀ (s : FullSectorIdx4D) (i j : Fin (fullSecDim4D s)),
      fullDso4 s 1 i j = if i = j then 1 else 0) ∧
    (∀ (s : FullSectorIdx4D) (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (i j : Fin (fullSecDim4D s)),
      fullDso4 s (R₁ * R₂) i j =
        ∑ m : Fin (fullSecDim4D s), fullDso4 s R₁ i m * fullDso4 s R₂ m j) ∧
    (∀ (s : FullSectorIdx4D) (i j : Fin (fullSecDim4D s)),
      Continuous (fun R : Matrix.specialOrthogonalGroup (Fin 4) ℝ ↦ fullDso4 s R i j)) ∧
    (∀ R : Matrix.specialOrthogonalGroup (Fin 4) ℝ, fullDso4 .scalar R idxZero1 idxZero1 = 1) ∧
    (∀ R : Matrix.specialOrthogonalGroup (Fin 4) ℝ, fullDso4 .pseudo R idxZero1 idxZero1 = 1) ∧
    (∀ (s : FullSectorIdx4D) (α : ℝ) (l i : Fin (fullSecDim4D s)),
      fullThetaSign4D (fullBasisChan4D ⟨s, i⟩) * fullDso4 s (mcRot01SO4 (-α)) l i =
        fullThetaSign4D (fullBasisChan4D ⟨s, l⟩) * fullDso4 s (mcRot01SO4 α) l i) ∧
    (∀ (s : FullSectorIdx4D) (M : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (l i : Fin (fullSecDim4D s)),
      fullThetaSign4D (fullBasisChan4D ⟨s, i⟩) * fullDso4 s (so4BlockSO3 M) l i =
        fullThetaSign4D (fullBasisChan4D ⟨s, l⟩) * fullDso4 s (so4BlockSO3 M) l i) ∧
    (∀ (s : FullSectorIdx4D) (i j : Fin (fullSecDim4D s)),
      Differentiable ℂ (fun z : ℂ ↦ fullMcso4 s (complexSO4Rot01 (Complex.I * z)) j i)) ∧
    (∀ g : ComplexSO4, fullMcso4 .scalar g idxZero1 idxZero1 = 1) ∧
    (∀ g : ComplexSO4, fullMcso4 .pseudo g idxZero1 idxZero1 = 1) ∧
    (∀ (g : ComplexSO4) (p q : Fin 4 × Fin 4),
      fullMcso4 .stress g (equivStress16 p) (equivStress16 q) = mcWickConjMat2 g p q) ∧
    (∀ (g : ComplexSO4) (p q : Fin 4 × Fin 4 × Fin 4 × Fin 4),
      fullMcso4 .curv g (equivCurv256 p) (equivCurv256 q) = mcWickConjMat4 g p q) ∧
    (∀ (s : FullSectorIdx4D) (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (j i : Fin (fullSecDim4D s)),
      fullMcso4 s (embedSO4Real R) j i *
        fullWickPhase4D (canonicalWickPhaseInr fullThetaSign4D) (fullBasisChan4D ⟨s, j⟩) =
        fullWickPhase4D (canonicalWickPhaseInr fullThetaSign4D) (fullBasisChan4D ⟨s, i⟩) *
          (fullDso4 s R j i : ℂ)) := by
  have hpkg := kroneckerSectorPackage_laws nonTagRankZero nonTagBijectiveEmbed
  rcases hpkg with ⟨h14, h15, h17, h18, h19, h20, h21, h22, h26, h27, h28, h29, h30,
    h31, h32, h33, h34, h35, h36, h37, h38⟩
  have h23 : ∀ u : Σ s : FullSectorIdx4D, Fin (fullSecDim4D s),
      fullBijectiveToBasis (fullBasisChan4D u) = Finsupp.single u 1 := fun u ↦ by
    unfold fullBijectiveToBasis
    have heq : fullBasisChan4D u = fullBijectiveBasisEquiv u := rfl
    rw [heq, Equiv.symm_apply_apply]
  have h24 : ∀ (α : FullChannelIdx4D) (u : Σ s : FullSectorIdx4D, Fin (fullSecDim4D s)),
      u ∈ (fullBijectiveToBasis α).support →
        fullThetaSign4D (fullBasisChan4D u) = fullThetaSign4D α := by
    intro α u hu
    unfold fullBijectiveToBasis at hu
    rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hu
    subst hu
    have heq : fullBasisChan4D (fullBijectiveBasisEquiv.symm α) =
        fullBijectiveBasisEquiv (fullBijectiveBasisEquiv.symm α) := rfl
    rw [heq, Equiv.apply_symm_apply]
  have h25 : ∀ {G : Type} [Group G] [TopologicalSpace G]
      {d d_F : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (R_aux : ContUnitaryRep G d_F)
      (N_lat : ℕ → ℕ)
      (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
      (P_ctr : CurvatureRenormTower4D)
      (m : ℕ) (α : FullChannelIdx4D) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr α m x U =
        ∑ u ∈ (fullBijectiveToBasis α).support,
          fullBijectiveToBasis α u *
            latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr (fullBasisChan4D u) m x U := by
    intro G _ _ d d_F C R_aux N_lat φ_0pp P_ctr m α x U
    unfold fullBijectiveToBasis
    rw [Finsupp.support_single _ one_ne_zero, Finset.sum_singleton,
      Finsupp.single_eq_same, one_mul]
    have heq : fullBasisChan4D (fullBijectiveBasisEquiv.symm α) =
        fullBijectiveBasisEquiv (fullBijectiveBasisEquiv.symm α) := rfl
    rw [heq, Equiv.apply_symm_apply]
  exact ⟨h14, h15, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30,
    h31, h32, h33, h34, h35, h36, h37, h38⟩

/-- Empty higher-sector embedding (`Higher = PEmpty`) used to prove non-vacuity of `Higher ≠ PEmpty`
    in Kind-6 Conjunct `#25`. -/
def emptyHigherEmbed4D :
    (Σ h : PEmpty, Fin (4 ^ PEmpty.elim h)) ↪ NonTagSummand4D where
  toFun u := u.1.elim
  inj' u := u.1.elim

/-- **`OZPK1b` (`pempty_higher_refutes_toBasis_clause25_on_su2`):**
    On `SU2Group` (`cube4 4`), `Higher = PEmpty` (`emptyHigherEmbed4D`, whose `basisChan` image
    consists solely of the `274` local curvature tags `Sum.inl t` of locality radius `1`)
    **refutes** Kind-6 Conjunct `#25` for any renormalization tower `P_ctr` with
    `polyMix w_far 0 = []` (in particular `canonicalReflWiredTower4D`), because flipping link
    `(![0, 2, 0, 0], 0)` to `su2NegOne` leaves every `Sum.inl t` observable at `x = 0` invariant
    while moving `embedPoly4D [(![0, 2, 0, 0], (0, 1))]` by `-4 * Z_poly`. -/
theorem pempty_higher_refutes_toBasis_clause25_on_su2
    (φ_0pp : ℕ → Site4D (cube4 4) → (Link4D (cube4 4) → SU2Group) → ℝ)
    (hφ_loc : ∀ (U V : Link4D (cube4 4) → SU2Group),
      (∀ e : Link4D (cube4 4), SiteNear4D (cube4 4) 1 0 e.1 → U e = V e) →
      φ_0pp 0 0 U = φ_0pp 0 0 V)
    (P_ctr : CurvatureRenormTower4D)
    (hpoly_far : P_ctr.polyMix [(![0, 2, 0, 0], ((0 : Fin 4), (1 : Fin 4)))] 0 = []) :
    ¬ ∃ toBasis : FullChannelIdx4D →
        ((Σ s : KroneckerSectorIdx PEmpty,
          Fin (kroneckerSecDim (fun h : PEmpty ↦ h.elim) s)) →₀ ℝ),
      ∀ (α : FullChannelIdx4D) (U : Link4D (cube4 4) → SU2Group),
        latticeChannelObs4D su2GaugeCarrier su2FundRep (fun _ ↦ 4) φ_0pp P_ctr α 0 0 U =
          ∑ u ∈ (toBasis α).support,
            toBasis α u *
              latticeChannelObs4D su2GaugeCarrier su2FundRep (fun _ ↦ 4) φ_0pp P_ctr
                (kroneckerBasisEmbed emptyHigherEmbed4D u) 0 0 U := by
  rintro ⟨toBasis, h25⟩
  set w_far : DisplacedPlaqMonomial4D := [(![0, 2, 0, 0], (0, 1))]
  let z_far : Site4D (cube4 4) := idxSite (cube4 4) ![0, 2, 0, 0]
  let U_flat : Link4D (cube4 4) → SU2Group := fun _ ↦ 1
  let U_far : Link4D (cube4 4) → SU2Group := fun e ↦
    if e = (z_far, 0) then su2NegOne else 1
  have hnot_near : ¬ SiteNear4D (cube4 4) 1 0 z_far := by
    rintro ⟨k, hk, hzk⟩
    have h1 := hzk 1
    simp only [Pi.zero_apply, zero_add] at h1
    have hk1 := hk 1
    have hmod : ((k 1 : ZMod 4).val) = ((2 : ℤ) : ZMod 4).val :=
      congrArg ZMod.val h1.symm
    have hcases : k 1 = -1 ∨ k 1 = 0 ∨ k 1 = 1 := by
      have hle : |k 1| ≤ 1 := by exact_mod_cast hk1
      rw [abs_le] at hle
      omega
    rcases hcases with h | h | h <;> rw [h] at hmod <;> revert hmod <;> decide
  have hU_near : ∀ e : Link4D (cube4 4), SiteNear4D (cube4 4) 1 0 e.1 →
      U_far e = U_flat e := by
    intro e he
    dsimp only [U_far, U_flat]
    refine ite_eq_right_iff.mpr fun h ↦ ?_
    rw [Prod.mk.inj h |>.1] at he
    exact absurd he hnot_near
  have htag_eq : ∀ u : Σ s : KroneckerSectorIdx PEmpty,
        Fin (kroneckerSecDim (fun h : PEmpty ↦ h.elim) s),
      latticeChannelObs4D su2GaugeCarrier su2FundRep (fun _ ↦ 4) φ_0pp P_ctr
          (kroneckerBasisEmbed emptyHigherEmbed4D u) 0 0 U_far =
        latticeChannelObs4D su2GaugeCarrier su2FundRep (fun _ ↦ 4) φ_0pp P_ctr
          (kroneckerBasisEmbed emptyHigherEmbed4D u) 0 0 U_flat := by
    intro u
    have htag : ∃ t : CurvatureChannelTag4D,
        kroneckerBasisEmbed emptyHigherEmbed4D u = Sum.inl t := by
      rcases u with ⟨s, idx⟩
      cases s with
      | scalar => exact ⟨.scalar0pp, rfl⟩
      | pseudo => exact ⟨.pseudoscalar0mp, rfl⟩
      | stress => exact ⟨.stress2pp _ _, rfl⟩
      | curv => exact ⟨.curvQuad _ _ _ _, rfl⟩
      | higher h => exact h.elim
    obtain ⟨t, ht⟩ := htag
    rw [ht]
    have hplaq_near : ∀ (y : Site4D (cube4 4)) (μ ν : Fin 4),
        (∀ α : Fin 4, y α = 0 ∨ y α = -1) →
        orientedPlaqHolonomy4D U_far y μ ν = orientedPlaqHolonomy4D U_flat y μ ν := by
      intro y μ ν hy
      have hne_z : ∀ w : Site4D (cube4 4),
          (∀ α : Fin 4, w α = 0 ∨ w α = -1 ∨ w α = 1) → w ≠ z_far := by
        intro w hw heq
        have hw1 := hw 1
        rw [heq] at hw1
        change ((2 : ℤ) : ZMod 4) = 0 ∨ ((2 : ℤ) : ZMod 4) = -1 ∨ ((2 : ℤ) : ZMod 4) = 1 at hw1
        revert hw1; decide
      have hy3 : ∀ α : Fin 4, y α = 0 ∨ y α = -1 ∨ y α = 1 := fun α ↦
        (hy α).elim Or.inl (fun h ↦ Or.inr (Or.inl h))
      have hsh3 : ∀ (c : Fin 4) (α : Fin 4),
          shiftSite4D y c α = 0 ∨ shiftSite4D y c α = -1 ∨ shiftSite4D y c α = 1 := by
        intro c α
        rw [shiftSite4D_eq_add_single]
        by_cases hc : α = c
        · subst hc
          simp only [Pi.add_apply, Pi.single_eq_same]
          rcases hy α with h0 | hm1
          · rw [h0, zero_add]; exact Or.inr (Or.inr rfl)
          · rw [hm1, neg_add_cancel]; exact Or.inl rfl
        · simp only [Pi.add_apply, Pi.single_eq_of_ne hc, add_zero]
          exact hy3 α
      have hA : U_far (y, μ) = 1 :=
        ite_eq_right_iff.mpr fun h ↦ absurd (Prod.mk.inj h |>.1) (hne_z y hy3)
      have hB : U_far (shiftSite4D y μ, ν) = 1 :=
        ite_eq_right_iff.mpr fun h ↦
          absurd (Prod.mk.inj h |>.1) (hne_z (shiftSite4D y μ) (hsh3 μ))
      have hC : U_far (shiftSite4D y ν, μ) = 1 :=
        ite_eq_right_iff.mpr fun h ↦
          absurd (Prod.mk.inj h |>.1) (hne_z (shiftSite4D y ν) (hsh3 ν))
      have hD : U_far (y, ν) = 1 :=
        ite_eq_right_iff.mpr fun h ↦ absurd (Prod.mk.inj h |>.1) (hne_z y hy3)
      unfold orientedPlaqHolonomy4D
      rw [hA, hB, hC, hD]
    have hcorn : ∀ (ε : Fin 4 → Bool) (μ ν : Fin 4),
        orientedCornerPlaq U_far 0 ε μ ν = orientedCornerPlaq U_flat 0 ε μ ν := by
      intro ε μ ν
      have hraw : ∀ a b : Fin 4,
          rawCornerLoop U_far 0 ε a b = rawCornerLoop U_flat 0 ε a b := by
        intro a b; unfold rawCornerLoop
        simp_rw [Aperanton.GaugeCurvatureDualAndStress4D.cubeEdge_local 0 U_far U_flat hU_near]
      unfold orientedCornerPlaq
      split_ifs <;> exact hraw _ _
    cases t with
    | scalar0pp =>
        change φ_0pp 0 0 U_far = φ_0pp 0 0 U_flat
        exact hφ_loc U_far U_flat hU_near
    | pseudoscalar0mp =>
        have hp_eq : plaqDualPseudoscalarField su2GaugeCarrier.wilsonPlaq 0 U_far =
            plaqDualPseudoscalarField su2GaugeCarrier.wilsonPlaq 0 U_flat := by
          unfold plaqDualPseudoscalarField cornerDualDensity curvBilinear
          simp_rw [hcorn]
        dsimp only [latticeChannelObs4D]
        rw [hp_eq]
    | stress2pp μ ν =>
        have hs_eq : plaqStressTensorField su2GaugeCarrier.wilsonPlaq μ ν 0 U_far =
            plaqStressTensorField su2GaugeCarrier.wilsonPlaq μ ν 0 U_flat := by
          unfold plaqStressTensorField cubePlanePlaqAvg curvBilinear
          simp_rw [hcorn]
        dsimp only [latticeChannelObs4D, plaqStressTensorFieldCov]
        rw [hs_eq, hφ_loc U_far U_flat hU_near]
    | curvQuad i j k l =>
        simp only [latticeChannelObs4D, hφ_loc U_far U_flat hU_near]
        have hraw_eq : ∀ a b c d' : Fin 4,
            latticeCurvQuadRaw su2GaugeCarrier.rep a b c d' 0 U_far =
              latticeCurvQuadRaw su2GaugeCarrier.rep a b c d' 0 U_flat := by
          intro a b c d'
          unfold latticeCurvQuadRaw
          rw [hplaq_near 0 a b (fun _ ↦ Or.inl rfl),
            hplaq_near 0 b a (fun _ ↦ Or.inl rfl),
            hplaq_near 0 c d' (fun _ ↦ Or.inl rfl),
            hplaq_near 0 d' c (fun _ ↦ Or.inl rfl)]
        simp_rw [hraw_eq]
  have hrhs_eq :
      (∑ u ∈ (toBasis (embedPoly4D w_far)).support,
        toBasis (embedPoly4D w_far) u *
          latticeChannelObs4D su2GaugeCarrier su2FundRep (fun _ ↦ 4) φ_0pp P_ctr
            (kroneckerBasisEmbed emptyHigherEmbed4D u) 0 0 U_far) =
      (∑ u ∈ (toBasis (embedPoly4D w_far)).support,
        toBasis (embedPoly4D w_far) u *
          latticeChannelObs4D su2GaugeCarrier su2FundRep (fun _ ↦ 4) φ_0pp P_ctr
            (kroneckerBasisEmbed emptyHigherEmbed4D u) 0 0 U_flat) :=
    Finset.sum_congr rfl fun u _ ↦ by rw [htag_eq u]
  have hlhs_eq :
      latticeChannelObs4D su2GaugeCarrier su2FundRep (fun _ ↦ 4) φ_0pp P_ctr
          (embedPoly4D w_far) 0 0 U_far =
        latticeChannelObs4D su2GaugeCarrier su2FundRep (fun _ ↦ 4) φ_0pp P_ctr
          (embedPoly4D w_far) 0 0 U_flat := by
    rw [h25 (embedPoly4D w_far) U_far, h25 (embedPoly4D w_far) U_flat, hrhs_eq]
  have hsh0_ne : shiftSite4D z_far 0 ≠ z_far := by
    intro heq
    have hc : shiftSite4D z_far 0 0 = z_far 0 := congrFun heq 0
    revert hc; decide
  have hsh1_ne : shiftSite4D z_far 1 ≠ z_far := by
    intro heq
    have hc : shiftSite4D z_far 1 1 = z_far 1 := congrFun heq 1
    revert hc; decide
  have hhol_far : orientedPlaqHolonomy4D U_far z_far 0 1 = su2NegOne := by
    unfold orientedPlaqHolonomy4D
    have hA : U_far (z_far, 0) = su2NegOne := ite_eq_left rfl
    have hB : U_far (shiftSite4D z_far 0, 1) = 1 :=
      ite_eq_right fun h ↦ absurd (Prod.mk.inj h |>.1) hsh0_ne
    have hC : U_far (shiftSite4D z_far 1, 0) = 1 :=
      ite_eq_right fun h ↦ absurd (Prod.mk.inj h |>.1) hsh1_ne
    have hD : U_far (z_far, 1) = 1 :=
      ite_eq_right fun h ↦ by cases Prod.mk.inj h |>.2
    rw [hA, hB, hC, hD]; group
  have hhol_flat : orientedPlaqHolonomy4D U_flat z_far 0 1 = 1 := by
    simp [orientedPlaqHolonomy4D, U_flat]
  have hs_neg : su2GaugeCarrier.wilsonPlaq su2NegOne = -2 := by
    change ((su2FundRep.ρ su2NegOne).trace).re = -2
    have hmat : su2FundRep.ρ su2NegOne = -1 := by
      change (su2NegOne.1.1 : Matrix (Fin 2) (Fin 2) ℂ) = -1
      rw [su2NegOne_val]
    rw [hmat, Matrix.trace_neg, Matrix.trace_one, Fintype.card_fin]
    norm_num
  have hs_one : su2GaugeCarrier.wilsonPlaq 1 = 2 := by
    change ((su2FundRep.ρ 1).trace).re = 2
    rw [su2FundRep.ρ_one, Matrix.trace_one, Fintype.card_fin]
    norm_num
  have hcombo_far : displacedPlaqCombo su2GaugeCarrier.wilsonPlaq w_far
      (P_ctr.polyMix w_far 0) 0 U_far = -2 := by
    rw [hpoly_far]
    simp [displacedPlaqCombo, displacedPlaqMonomial, w_far, z_far, hhol_far, hs_neg]
  have hcombo_flat : displacedPlaqCombo su2GaugeCarrier.wilsonPlaq w_far
      (P_ctr.polyMix w_far 0) 0 U_flat = 2 := by
    rw [hpoly_far]
    simp [displacedPlaqCombo, displacedPlaqMonomial, w_far, z_far, hhol_flat, hs_one]
  have hem_w : embedPoly4D w_far = Sum.inr (Sum.inl w_far) := rfl
  rw [hem_w] at hlhs_eq
  dsimp only [latticeChannelObs4D] at hlhs_eq
  rw [hcombo_far, hcombo_flat] at hlhs_eq
  have hZ_pos := P_ctr.hZ_poly_pos w_far 0
  have hdiff : P_ctr.Z_poly w_far 0 * (-4 : ℝ) = 0 := by linarith
  nlinarith


/-! ## Section 2 (`OZPK2`): `384`-Element `SignedPerm4` Hypercubic Tower
    `hypercubicReflWiredTower4D` and Outright Zero-Premise Discharges of Kinds 1, 2, 3 -/

/-- Cell-centered `SignedPerm4` action on a single displaced-plaquette factor `(δ, (μ, ν))`:
    permutes plane indices by `g.perm⁻¹` and maps negated axes by `δ β ↦ -δ β` on in-plane axes
    and `δ β ↦ 1 - δ β` on transverse axes. -/
def actCellPlaqItem (g : SignedPerm4)
    (it : (Fin 4 → ℤ) × Fin 4 × Fin 4) : (Fin 4 → ℤ) × Fin 4 × Fin 4 :=
  ((fun α ↦
      let β := g.perm α
      if g.neg α then
        if β = it.2.1 ∨ β = it.2.2 then -it.1 β else 1 - it.1 β
      else it.1 β),
   (g.perm⁻¹ it.2.1, g.perm⁻¹ it.2.2))

/-- Cell-centered `SignedPerm4` action on `DisplacedPlaqMonomial4D`. -/
def actCellPlaqWord (g : SignedPerm4) (w : DisplacedPlaqMonomial4D) :
    DisplacedPlaqMonomial4D :=
  w.map (actCellPlaqItem g)

/-- Cell-centered `SignedPerm4` action on a single closed-loop factor `(δ, steps, useIm)`:
    shifts negated axes by `δ β ↦ 1 - δ β`, permutes step axes by `g.perm⁻¹` while flipping step
    orientations on negated target axes, and preserves `useIm` (loop traversal order is
    unchanged). -/
def actCellLoopItem (g : SignedPerm4)
    (it : (Fin 4 → ℤ) × List (Fin 4 × Bool) × Bool) :
    (Fin 4 → ℤ) × List (Fin 4 × Bool) × Bool :=
  ((fun α ↦
      let β := g.perm α
      if g.neg α then 1 - it.1 β else it.1 β),
   it.2.1.map (fun st ↦
      let μ' := g.perm⁻¹ st.1
      (μ', st.2.xor (g.neg μ'))),
   it.2.2)

/-- Cell-centered `SignedPerm4` action on `ClosedLoopPoly4D`. -/
def actCellClosedLoopPoly (g : SignedPerm4) (p : ClosedLoopPoly4D) :
    ClosedLoopPoly4D :=
  p.map (actCellLoopItem g)

private lemma idxSite_zero_ozpk {N : Fin 4 → ℕ} : idxSite N 0 = 0 :=
  funext fun _ ↦ by simp [idxSite]

private lemma perm_apply_inv_ozpk {α : Type*} (π : Equiv.Perm α) (x : α) :
    π (π⁻¹ x) = x := by
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

private lemma perm_inv_apply_ozpk {α : Type*} (π : Equiv.Perm α) (x : α) :
    π⁻¹ (π x) = x := by
  rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]

private lemma actCellPlaqWord_mul (g₁ g₂ : SignedPerm4) (w : DisplacedPlaqMonomial4D) :
    actCellPlaqWord (g₁ * g₂) w = actCellPlaqWord g₁ (actCellPlaqWord g₂ w) := by
  unfold actCellPlaqWord
  rw [List.map_map]
  refine List.map_congr_left fun ⟨δ, μ, ν⟩ _ ↦ ?_
  simp only [Function.comp_apply, actCellPlaqItem, mul_perm, mul_neg_apply, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · funext α
    have hcond : (g₁.perm α = g₂.perm⁻¹ μ ∨ g₁.perm α = g₂.perm⁻¹ ν) ↔
        (g₂.perm (g₁.perm α) = μ ∨ g₂.perm (g₁.perm α) = ν) := by
      constructor
      · rintro (h | h)
        · left; rw [h, perm_apply_inv_ozpk]
        · right; rw [h, perm_apply_inv_ozpk]
      · rintro (h | h)
        · left; rw [← h, perm_inv_apply_ozpk]
        · right; rw [← h, perm_inv_apply_ozpk]
    simp only [Equiv.Perm.mul_apply, hcond]
    by_cases hp : g₂.perm (g₁.perm α) = μ ∨ g₂.perm (g₁.perm α) = ν <;>
      cases g₁.neg α <;> cases g₂.neg (g₁.perm α) <;> simp [hp]
  · simp [Equiv.Perm.mul_def]
  · simp [Equiv.Perm.mul_def]

private lemma actCellClosedLoopPoly_mul (g₁ g₂ : SignedPerm4) (p : ClosedLoopPoly4D) :
    actCellClosedLoopPoly (g₁ * g₂) p =
      actCellClosedLoopPoly g₁ (actCellClosedLoopPoly g₂ p) := by
  unfold actCellClosedLoopPoly
  rw [List.map_map]
  refine List.map_congr_left fun ⟨δ, steps, useIm⟩ _ ↦ ?_
  simp only [Function.comp_apply, actCellLoopItem, mul_perm, mul_neg_apply, List.map_map,
    Prod.mk.injEq, and_true]
  refine ⟨?_, List.map_congr_left fun ⟨μ, dir⟩ _ ↦ ?_⟩
  · funext α
    simp only [Equiv.Perm.mul_apply]
    cases g₁.neg α <;> cases g₂.neg (g₁.perm α) <;> simp
  · simp only [Function.comp_apply, Prod.mk.injEq]
    have hμ : g₁.perm⁻¹ (g₂.perm⁻¹ μ) = (g₂.perm * g₁.perm)⁻¹ μ := rfl
    refine ⟨hμ.symm, ?_⟩
    rw [← hμ]
    have hgp : g₁.perm (g₁.perm⁻¹ (g₂.perm⁻¹ μ)) = g₂.perm⁻¹ μ :=
      Equiv.apply_symm_apply _ _
    rw [hgp]
    cases dir <;> cases g₁.neg (g₁.perm⁻¹ (g₂.perm⁻¹ μ)) <;>
      cases g₂.neg (g₂.perm⁻¹ μ) <;> rfl

private lemma actCellPlaqWord_reflAxis0 (w : DisplacedPlaqMonomial4D) :
    actCellPlaqWord (reflAxis 0) w = reflPlaqWordAt0 w := by
  unfold actCellPlaqWord reflPlaqWordAt0
  refine List.map_congr_left fun ⟨δ, μ, ν⟩ _ ↦ ?_
  have hp : (reflAxis 0).perm = 1 := rfl
  have hn : ∀ α : Fin 4, (reflAxis 0).neg α = decide (α = 0) := fun α ↦ by
    fin_cases α <;> rfl
  unfold actCellPlaqItem
  simp only [hp, inv_one, Equiv.Perm.one_apply, hn]
  have h0_iff : (0 = μ ∨ 0 = ν) ↔ (μ = 0 ∨ ν = 0) := by
    rw [eq_comm (a := (0 : Fin 4)), eq_comm (a := (0 : Fin 4))]
  by_cases h0 : μ = 0 ∨ ν = 0 <;> simp only [h0, ↓reduceIte, Prod.mk.injEq, and_true] <;>
  · funext α
    by_cases hα : α = 0
    · subst hα; simp [h0_iff, h0]
    · simp [hα]

private lemma actCellClosedLoopPoly_reflAxis0 (p : ClosedLoopPoly4D) :
    actCellClosedLoopPoly (reflAxis 0) p = reflClosedLoopPolyAt0 p := by
  unfold actCellClosedLoopPoly reflClosedLoopPolyAt0
  refine List.map_congr_left fun ⟨δ, steps, useIm⟩ _ ↦ ?_
  have hp : (reflAxis 0).perm = 1 := rfl
  have hn : ∀ α : Fin 4, (reflAxis 0).neg α = decide (α = 0) := fun α ↦ by
    fin_cases α <;> rfl
  unfold actCellLoopItem
  simp only [hp, inv_one, Equiv.Perm.one_apply, hn, Prod.mk.injEq, and_true]
  refine ⟨?_, List.map_congr_left fun ⟨μ, dir⟩ _ ↦ ?_⟩
  · funext α
    by_cases hα : α = 0
    · subst hα; simp
    · simp [hα]
  · by_cases hμ : μ = 0
    · subst hμ; cases dir <;> rfl
    · simp [icnrReflStep0, hμ]

private lemma actCellPlaqWord_rad (g : SignedPerm4) (w : DisplacedPlaqMonomial4D) :
    (actCellPlaqWord g w).length = w.length ∧
    plaqWordRadius (actCellPlaqWord g w) ≤ plaqWordRadius w + 4 := by
  refine ⟨List.length_map _, ?_⟩
  induction w with
  | nil => simp [actCellPlaqWord, plaqWordRadius]
  | cons it rest ih =>
      rcases it with ⟨δ, μ, ν⟩
      change max ((∑ α : Fin 4, ((actCellPlaqItem g (δ, μ, ν)).1 α).natAbs) + 1)
            (plaqWordRadius (actCellPlaqWord g rest)) ≤
          max ((∑ α : Fin 4, (δ α).natAbs) + 1) (plaqWordRadius rest) + 4
      have hcoord : ∀ α : Fin 4,
          ((actCellPlaqItem g (δ, μ, ν)).1 α).natAbs ≤ (δ (g.perm α)).natAbs + 1 := by
        intro α
        dsimp only [actCellPlaqItem]
        cases g.neg α
        · simp
        · by_cases hp : g.perm α = μ ∨ g.perm α = ν
          · simp only [↓reduceIte, hp, Int.natAbs_neg]; omega
          · simp only [↓reduceIte, hp]; omega
      have hsum : (∑ α : Fin 4, ((actCellPlaqItem g (δ, μ, ν)).1 α).natAbs) ≤
          (∑ α : Fin 4, (δ α).natAbs) + 4 := by
        calc (∑ α : Fin 4, ((actCellPlaqItem g (δ, μ, ν)).1 α).natAbs)
            ≤ ∑ α : Fin 4, ((δ (g.perm α)).natAbs + 1) :=
              Finset.sum_le_sum fun α _ ↦ hcoord α
          _ = (∑ α : Fin 4, (δ (g.perm α)).natAbs) + 4 := by
              rw [Finset.sum_add_distrib]; simp
          _ = (∑ β : Fin 4, (δ β).natAbs) + 4 := by
              rw [Equiv.sum_comp g.perm fun β ↦ (δ β).natAbs]
      exact max_le
        ((Nat.add_le_add_right hsum 1).trans
          (by have h1 := le_max_left ((∑ α : Fin 4, (δ α).natAbs) + 1) (plaqWordRadius rest)
              omega))
        (ih.trans (Nat.add_le_add_right (le_max_right _ _) 4))

private lemma actCellClosedLoopPoly_rad (g : SignedPerm4) (p : ClosedLoopPoly4D) :
    (actCellClosedLoopPoly g p).length = p.length ∧
    loopPolyRadius (actCellClosedLoopPoly g p) ≤ loopPolyRadius p + 4 := by
  refine ⟨List.length_map _, ?_⟩
  induction p with
  | nil => simp [actCellClosedLoopPoly, loopPolyRadius]
  | cons it rest ih =>
      rcases it with ⟨δ, steps, useIm⟩
      change max ((∑ α : Fin 4, ((actCellLoopItem g (δ, steps, useIm)).1 α).natAbs) +
            (actCellLoopItem g (δ, steps, useIm)).2.1.length + 1)
            (loopPolyRadius (actCellClosedLoopPoly g rest)) ≤
          max ((∑ α : Fin 4, (δ α).natAbs) + steps.length + 1) (loopPolyRadius rest) + 4
      have hlen : (actCellLoopItem g (δ, steps, useIm)).2.1.length = steps.length :=
        List.length_map _
      rw [hlen]
      have hcoord : ∀ α : Fin 4,
          ((actCellLoopItem g (δ, steps, useIm)).1 α).natAbs ≤ (δ (g.perm α)).natAbs + 1 := by
        intro α
        dsimp only [actCellLoopItem]
        cases g.neg α
        · simp
        · simp; omega
      have hsum : (∑ α : Fin 4, ((actCellLoopItem g (δ, steps, useIm)).1 α).natAbs) ≤
          (∑ α : Fin 4, (δ α).natAbs) + 4 := by
        calc (∑ α : Fin 4, ((actCellLoopItem g (δ, steps, useIm)).1 α).natAbs)
            ≤ ∑ α : Fin 4, ((δ (g.perm α)).natAbs + 1) :=
              Finset.sum_le_sum fun α _ ↦ hcoord α
          _ = (∑ α : Fin 4, (δ (g.perm α)).natAbs) + 4 := by
              rw [Finset.sum_add_distrib]; simp
          _ = (∑ β : Fin 4, (δ β).natAbs) + 4 := by
              rw [Equiv.sum_comp g.perm fun β ↦ (δ β).natAbs]
      exact max_le
        (by have h1 := le_max_left ((∑ α : Fin 4, (δ α).natAbs) + steps.length + 1)
              (loopPolyRadius rest)
            omega)
        (ih.trans (Nat.add_le_add_right (le_max_right _ _) 4))

private def ozpkDecodeFigEightSpatial (p : ClosedLoopPoly4D) :
    Option (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  match p with
  | [(δ, [(a, true), (b, true), (a', false), (b', false),
          (d', true), (c, true), (d'', false), (c', false)], false)] =>
      if δ = 0 ∧ a = a' ∧ b = b' ∧ c = c' ∧ d' = d'' ∧
          a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d' ≠ 0 then
        some (a, b, c, d')
      else none
  | _ => none

private def ozpkDecodeEmCovDerivSpatial (p : ClosedLoopPoly4D) :
    Option (Fin 4 × Fin 4 × Fin 4) :=
  match p with
  | [(δ, [(z1, true), (j, true), (z2, false), (j', false),
          (z3, true), (l, true), (k, true), (l', false), (k', false), (z4, false)], false)] =>
      if δ = 0 ∧ z1 = 0 ∧ z2 = 0 ∧ z3 = 0 ∧ z4 = 0 ∧
          j = j' ∧ k = k' ∧ l = l' ∧ j ≠ 0 ∧ k ≠ 0 ∧ l ≠ 0 then
        some (j, k, l)
      else none
  | _ => none

private lemma canonicalReflWiredPUV_loop_ozpk (p : ClosedLoopPoly4D) :
    canonicalReflWiredPUV (embedLoopPoly4D p) =
      match ozpkDecodeFigEightSpatial p, ozpkDecodeEmCovDerivSpatial p with
      | some _, _ => 4
      | none, some _ => 5
      | none, none => fullChanDim4D (embedLoopPoly4D p) := rfl

/-- `384`-element `SignedPerm4` (`B_4`) hyperoctahedral-symmetrized renormalization tower:
    symmetrizes every `DisplacedPlaqMonomial4D`, every `auxLoop`, and every non-wire
    `ClosedLoopPoly4D` over all `384` elements of `SignedPerm4` (`(-1, w) :: univ.toList.map ...`),
    while preserving `figEightMix` and `emCovDerivMix` on the spatial/EM `.curvQuad` wire loops. -/
def hypercubicReflWiredTower4D
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) : CurvatureRenormTower4D where
  r_mix
    | Sum.inl _ => 1
    | Sum.inr (Sum.inl w) => plaqWordRadius w + 4
    | Sum.inr (Sum.inr (Sum.inl p)) => max 12 (loopPolyRadius p + 4)
    | Sum.inr (Sum.inr (Sum.inr p)) => loopPolyRadius p + 4
  Z_0mp m := (a_lat m)⁻¹ ^ 4
  hZ_0mp_pos m := pow_pos (inv_pos.mpr (ha_pos m)) 4
  Z_2pp_diag m := (a_lat m)⁻¹ ^ 4
  hZ_2pp_diag_pos m := pow_pos (inv_pos.mpr (ha_pos m)) 4
  Z_2pp_off m := (a_lat m)⁻¹ ^ 4
  hZ_2pp_off_pos m := pow_pos (inv_pos.mpr (ha_pos m)) 4
  Z_trace_mix _ := 1
  c_trace_sub _ := 0
  Z_curvQuad _ _ _ _ m := (a_lat m)⁻¹ ^ 4
  hZ_curvQuad_pos _ _ _ _ m := pow_pos (inv_pos.mpr (ha_pos m)) 4
  curvQuadMix _ _ _ _ _ _ _ _ _ := 0
  c_curvQuad_trace _ _ _ _ _ := 0
  c_curvQuad_sub _ _ _ _ _ := 0
  Z_poly w m := (a_lat m)⁻¹ ^ canonicalReflWiredPUV (embedPoly4D w)
  hZ_poly_pos _ m := pow_pos (inv_pos.mpr (ha_pos m)) _
  polyMix w _ :=
    (-1, w) :: ((Finset.univ : Finset SignedPerm4).toList.map fun g ↦ (1, actCellPlaqWord g w))
  hPolyMix_len := by
    intro w _ q hq
    simp only [List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hq
    rcases hq with rfl | ⟨g, rfl⟩
    · exact le_rfl
    · exact (actCellPlaqWord_rad g w).1.le
  hPolyMix_rad := by
    intro w _ q hq
    simp only [List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hq
    rcases hq with rfl | ⟨g, rfl⟩
    · exact Nat.le_add_right _ 4
    · exact (actCellPlaqWord_rad g w).2
  c_poly _ _ := 0
  Z_loopPoly p m := (a_lat m)⁻¹ ^ canonicalReflWiredPUV (embedLoopPoly4D p)
  hZ_loopPoly_pos _ m := pow_pos (inv_pos.mpr (ha_pos m)) _
  loopPolyMix p _ :=
    match ozpkDecodeFigEightSpatial p, ozpkDecodeEmCovDerivSpatial p with
    | some (a, b, c, d'), _ => figEightMix a b c d'
    | none, some (j, k, l) => emCovDerivMix j k l
    | none, none =>
        (-1, p) ::
          ((Finset.univ : Finset SignedPerm4).toList.map fun g ↦ (1, actCellClosedLoopPoly g p))
  hLoopPolyMix_rad := by
    intro p _ q hq
    have hloop := curvQuadRaw_all256_cellRefl0_and_loopCombo (N := cube4 2) su2FundRep
    change loopPolyRadius q.2 ≤ max 12 (loopPolyRadius p + 4)
    cases hf8 : ozpkDecodeFigEightSpatial p with
    | some abcd =>
        rcases abcd with ⟨a, b, c, d'⟩
        simp only [hf8] at hq
        exact ((hloop.2.1 a b c d').2.2.2.1 q hq).2.trans ((by omega : 10 ≤ 12).trans
          (le_max_left 12 _))
    | none =>
        cases hem : ozpkDecodeEmCovDerivSpatial p with
        | some jkl =>
            rcases jkl with ⟨j, k, l⟩
            simp only [hf8, hem] at hq
            exact ((hloop.2.2.2.1 j k l).2.2.2.1 q hq).2.trans (le_max_left 12 _)
        | none =>
            simp only [hf8, hem, List.mem_cons, List.mem_map, Finset.mem_toList,
              Finset.mem_univ, true_and] at hq
            rcases hq with rfl | ⟨g, rfl⟩
            · exact (Nat.le_add_right _ 4).trans (le_max_right 12 _)
            · exact (actCellClosedLoopPoly_rad g p).2.trans (le_max_right 12 _)
  c_loopPoly _ _ := 0
  Z_auxLoop p m := (a_lat m)⁻¹ ^ canonicalReflWiredPUV (embedAuxLoopPoly4D p)
  hZ_auxLoop_pos _ m := pow_pos (inv_pos.mpr (ha_pos m)) _
  auxLoopMix p _ :=
    (-1, p) ::
      ((Finset.univ : Finset SignedPerm4).toList.map fun g ↦ (1, actCellClosedLoopPoly g p))
  hAuxLoopMix_rad := by
    intro p _ q hq
    simp only [List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hq
    rcases hq with rfl | ⟨g, rfl⟩
    · exact Nat.le_add_right _ 4
    · exact (actCellClosedLoopPoly_rad g p).2
  c_auxLoop _ _ := 0

private lemma pathHolonomy4D_refl0_ozpk {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (W : Link4D N → G) (z : Site4D N) (steps : List (Fin 4 × Bool)) :
    pathHolonomy4D (reflLinkConfig0 W) z steps =
      pathHolonomy4D W (reflSite0 z) (steps.map icnrReflStep0) := by
  have hstep_site : ∀ (y : Site4D N) (st : Fin 4 × Bool),
      reflSite0 (stepSite4D y st) = stepSite4D (reflSite0 y) (icnrReflStep0 st) := by
    intro y ⟨μ, dir⟩
    by_cases hμ : μ = 0
    · subst hμ
      cases dir
      · change reflSite0 (y - Pi.single 0 1) = reflSite0 y + Pi.single 0 1
        funext ν; by_cases hν : ν = 0
        · subst hν; simp only [reflSite0, Function.update_self, Pi.sub_apply, Pi.add_apply,
            Pi.single_eq_same]; abel
        · simp [reflSite0, hν]
      · change reflSite0 (y + Pi.single 0 1) = reflSite0 y - Pi.single 0 1
        funext ν; by_cases hν : ν = 0
        · subst hν; simp only [reflSite0, Function.update_self, Pi.sub_apply, Pi.add_apply,
            Pi.single_eq_same]; abel
        · simp [reflSite0, hν]
    · have hrf : icnrReflStep0 (μ, dir) = (μ, dir) := by simp [icnrReflStep0, hμ]
      rw [hrf]
      cases dir <;> ext ν <;> by_cases hν : ν = 0
      · subst hν; simp [stepSite4D, reflSite0, Pi.single_eq_of_ne (Ne.symm hμ)]
      · simp [stepSite4D, reflSite0, hν]
      · subst hν; simp [stepSite4D, reflSite0, Pi.single_eq_of_ne (Ne.symm hμ)]
      · simp [stepSite4D, reflSite0, hν]
  have hstep_link : ∀ (y : Site4D N) (st : Fin 4 × Bool),
      stepLinkElem4D (reflLinkConfig0 W) y st =
        stepLinkElem4D W (reflSite0 y) (icnrReflStep0 st) := by
    intro y ⟨μ, dir⟩
    by_cases hμ : μ = 0
    · subst hμ
      cases dir
      · let w : Site4D N := y - Pi.single 0 1
        have heq : Function.update w 0 (-w 0 - 1) = reflSite0 y := by
          ext ν; by_cases hν : ν = 0
          · subst hν; dsimp only [w]; simp [reflSite0]
          · simp [w, reflSite0, hν]
        change ((reflLinkConfig0 W) (w, 0))⁻¹ = W (reflSite0 y, 0)
        simp only [reflLinkConfig0, reflLinkPerm0_apply, ↓reduceIte, inv_inv]
        rw [heq]
      · let r : Site4D N := reflSite0 y - Pi.single 0 1
        have heq : Function.update y 0 (-y 0 - 1) = r := by
          ext ν; by_cases hν : ν = 0
          · subst hν; dsimp only [r]; simp [reflSite0]
          · simp [r, reflSite0, hν]
        change (reflLinkConfig0 W) (y, 0) = (W (r, 0))⁻¹
        simp only [reflLinkConfig0, reflLinkPerm0_apply, ↓reduceIte]
        rw [heq]
    · have hrf : icnrReflStep0 (μ, dir) = (μ, dir) := by simp [icnrReflStep0, hμ]
      rw [hrf]
      cases dir
      · let w : Site4D N := y - Pi.single μ 1
        let r : Site4D N := reflSite0 y - Pi.single μ 1
        have heq : reflSite0 w = r := by
          ext ν; by_cases hν : ν = 0
          · subst hν; simp [w, r, reflSite0, Pi.single_eq_of_ne (Ne.symm hμ)]
          · simp [w, r, reflSite0, hν]
        change ((reflLinkConfig0 W) (w, μ))⁻¹ = (W (r, μ))⁻¹
        simp only [reflLinkConfig0, reflLinkPerm0_apply, hμ, ↓reduceIte]
        rw [heq]
      · change (reflLinkConfig0 W) (y, μ) = W (reflSite0 y, μ)
        simp only [reflLinkConfig0, reflLinkPerm0_apply, hμ, ↓reduceIte]
  induction steps generalizing z with
  | nil => rfl
  | cons st rest ih =>
      simp only [List.map_cons, pathHolonomy4D]
      rw [hstep_link z st, ih (stepSite4D z st), hstep_site z st]

private lemma displacedPlaqMonomial_cellRefl0_ozpk
    {N : Fin 4 → ℕ} {G : Type*} [Group G] {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (w : DisplacedPlaqMonomial4D) (x : Site4D N) (U : Link4D N → G) :
    displacedPlaqMonomial s w (cellRefl0 x) (reflLinkConfig0 U) =
      displacedPlaqMonomial s (reflPlaqWordAt0 w) x U := by
  have horient_eq : ∀ (W : Link4D N → G) (z : Site4D N) (μ ν : Fin 4),
      orientedPlaqHolonomy4D W z μ ν =
        pathHolonomy4D W z [(μ, true), (ν, true), (μ, false), (ν, false)] := by
    intro W z μ ν
    have hsh : ∀ (y : Site4D N) (c : Fin 4), y + Pi.single c 1 = shiftSite4D y c :=
      fun y c ↦ (shiftSite4D_eq_add_single y c).symm
    have hback1 : shiftSite4D (shiftSite4D z μ) ν - Pi.single μ 1 = shiftSite4D z ν := by
      rw [shiftSite4D_eq_add_single, shiftSite4D_eq_add_single, shiftSite4D_eq_add_single]
      abel
    have hback2 : shiftSite4D z ν - Pi.single ν 1 = z := by
      rw [shiftSite4D_eq_add_single, add_sub_cancel_right]
    simp only [pathHolonomy4D, stepLinkElem4D, stepSite4D, ↓reduceIte, Bool.false_eq_true,
      hsh, hback1, hback2, mul_one, orientedPlaqHolonomy4D]
    group
  unfold displacedPlaqMonomial reflPlaqWordAt0
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun ⟨δ, μ, ν⟩ _ ↦ ?_
  simp only [Function.comp_apply]
  have hsite1 : reflSite0 (cellRefl0 x + idxSite N δ) =
      x + idxSite N (Function.update δ 0 (1 - δ 0)) := by
    ext α; by_cases hα : α = 0
    · subst hα
      simp only [reflSite0, cellRefl0, idxSite, Function.update_self, Pi.add_apply,
        Int.cast_sub, Int.cast_one]
      ring
    · simp [reflSite0, cellRefl0, idxSite, hα]
  by_cases h0 : μ = 0 ∨ ν = 0
  · simp only [h0, ↓reduceIte]
    by_cases hμν : μ = ν
    · subst hμν; simp [orientedPlaqHolonomy4D]
    · rw [horient_eq (reflLinkConfig0 U), pathHolonomy4D_refl0_ozpk, hsite1]
      let y0 : Site4D N := x + idxSite N (Function.update δ 0 (-δ 0))
      have hy1 : x + idxSite N (Function.update δ 0 (1 - δ 0)) = y0 + Pi.single 0 1 := by
        ext α; by_cases hα : α = 0
        · subst hα
          dsimp only [y0]
          simp only [idxSite, Function.update_self, Pi.add_apply, Pi.single_eq_same,
            Int.cast_sub, Int.cast_one, Int.cast_neg]
          ring
        · simp [y0, idxSite, hα]
      rw [hy1]
      rcases h0 with rfl | rfl
      · have hν : ν ≠ 0 := fun h ↦ hμν h.symm
        have h1 : icnrReflStep0 (0, true) = (0, false) := rfl
        have h2 : icnrReflStep0 (ν, true) = (ν, true) := by simp [icnrReflStep0, hν]
        have h3 : icnrReflStep0 (0, false) = (0, true) := rfl
        have h4 : icnrReflStep0 (ν, false) = (ν, false) := by simp [icnrReflStep0, hν]
        simp only [List.map, h1, h2, h3, h4, pathHolonomy4D, stepLinkElem4D, stepSite4D,
          Bool.false_eq_true, ↓reduceIte, add_sub_cancel_right, mul_one]
        have hcomm : y0 + Pi.single ν 1 + Pi.single 0 1 = y0 + Pi.single 0 1 + Pi.single ν 1 := by
          abel
        rw [hcomm, add_sub_cancel_right]
        have hsh0 : y0 + Pi.single 0 1 = shiftSite4D y0 0 :=
          (shiftSite4D_eq_add_single y0 0).symm
        have hshν : y0 + Pi.single ν 1 = shiftSite4D y0 ν :=
          (shiftSite4D_eq_add_single y0 ν).symm
        rw [hsh0, hshν]
        have hgrp : (U (y0, 0))⁻¹ * (U (y0, ν) * (U (shiftSite4D y0 ν, 0) *
              (U (shiftSite4D y0 0, ν))⁻¹)) =
            (U (y0, 0))⁻¹ * (orientedPlaqHolonomy4D U y0 0 ν)⁻¹ * (U (y0, 0))⁻¹⁻¹ := by
          unfold orientedPlaqHolonomy4D; group
        rw [hgrp, hs_conj, hs_inv]
      · have hμ : μ ≠ 0 := hμν
        have h1 : icnrReflStep0 (μ, true) = (μ, true) := by simp [icnrReflStep0, hμ]
        have h2 : icnrReflStep0 (0, true) = (0, false) := rfl
        have h3 : icnrReflStep0 (μ, false) = (μ, false) := by simp [icnrReflStep0, hμ]
        have h4 : icnrReflStep0 (0, false) = (0, true) := rfl
        simp only [List.map, h1, h2, h3, h4, pathHolonomy4D, stepLinkElem4D, stepSite4D,
          Bool.false_eq_true, ↓reduceIte, mul_one]
        have hcomm1 : y0 + Pi.single 0 1 + Pi.single μ 1 - Pi.single 0 1 =
            y0 + Pi.single μ 1 := by abel
        have hcomm2 : y0 + Pi.single μ 1 - Pi.single μ 1 = y0 := by abel
        rw [hcomm1, hcomm2]
        have hsh0 : y0 + Pi.single 0 1 = shiftSite4D y0 0 :=
          (shiftSite4D_eq_add_single y0 0).symm
        have hshμ : y0 + Pi.single μ 1 = shiftSite4D y0 μ :=
          (shiftSite4D_eq_add_single y0 μ).symm
        rw [hsh0, hshμ]
        have hgrp : U (shiftSite4D y0 0, μ) * ((U (shiftSite4D y0 μ, 0))⁻¹ *
              ((U (y0, μ))⁻¹ * U (y0, 0))) =
            (U (y0, 0))⁻¹ * (orientedPlaqHolonomy4D U y0 μ 0)⁻¹ * (U (y0, 0))⁻¹⁻¹ := by
          unfold orientedPlaqHolonomy4D; group
        rw [hgrp, hs_conj, hs_inv]
  · simp only [h0, ↓reduceIte]
    have hμ0 : μ ≠ 0 := fun h ↦ h0 (Or.inl h)
    have hν0 : ν ≠ 0 := fun h ↦ h0 (Or.inr h)
    rw [horient_eq (reflLinkConfig0 U), pathHolonomy4D_refl0_ozpk, hsite1]
    have h1 : icnrReflStep0 (μ, true) = (μ, true) := by simp [icnrReflStep0, hμ0]
    have h2 : icnrReflStep0 (ν, true) = (ν, true) := by simp [icnrReflStep0, hν0]
    have h3 : icnrReflStep0 (μ, false) = (μ, false) := by simp [icnrReflStep0, hμ0]
    have h4 : icnrReflStep0 (ν, false) = (ν, false) := by simp [icnrReflStep0, hν0]
    simp only [List.map, h1, h2, h3, h4, ← horient_eq]

private lemma closedLoopMonomial_cellRefl0_ozpk
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (p : ClosedLoopPoly4D)
    (x : Site4D N) (U : Link4D N → G) :
    closedLoopMonomial R p (cellRefl0 x) (reflLinkConfig0 U) =
      closedLoopMonomial R (reflClosedLoopPolyAt0 p) x U := by
  have hdisp : ∀ steps : List (Fin 4 × Bool),
      netLoopDisp4D (steps.map icnrReflStep0) =
        Function.update (netLoopDisp4D steps) 0 (-(netLoopDisp4D steps 0)) := by
    intro steps; induction steps with
    | nil =>
        funext ν; by_cases hν : ν = 0 <;> simp [netLoopDisp4D, hν]
    | cons st rest ih =>
        rcases st with ⟨μ, dir⟩
        simp only [List.map_cons, netLoopDisp4D, ih]
        by_cases hμ : μ = 0
        · subst hμ
          cases dir <;> funext ν <;> by_cases hν : ν = 0
          · subst hν; simp [icnrReflStep0]; ring
          · simp [icnrReflStep0, hν]
          · subst hν; simp [icnrReflStep0]; ring
          · simp [icnrReflStep0, hν]
        · simp only [icnrReflStep0, hμ, ↓reduceIte]
          cases dir <;> funext ν <;> by_cases hν : ν = 0
          · subst hν; simp [Pi.single_eq_of_ne (Ne.symm hμ)]
          · simp [hν]
          · subst hν; simp [Pi.single_eq_of_ne (Ne.symm hμ)]
          · simp [hν]
  have hdisp_iff : ∀ steps : List (Fin 4 × Bool),
      netLoopDisp4D (steps.map icnrReflStep0) = 0 ↔ netLoopDisp4D steps = 0 := by
    intro steps; rw [hdisp steps]
    constructor
    · intro h
      funext ν; have hν := congrFun h ν
      by_cases h0 : ν = 0
      · subst h0; simpa using hν
      · simpa [h0] using hν
    · intro h; rw [h]; funext ν; by_cases h0 : ν = 0 <;> simp [h0]
  unfold closedLoopMonomial reflClosedLoopPolyAt0
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun ⟨δ, steps, useIm⟩ _ ↦ ?_
  simp only [Function.comp_apply]
  unfold closedLoopTraceObs
  have hsite : reflSite0 (cellRefl0 x + idxSite N δ) =
      x + idxSite N (Function.update δ 0 (1 - δ 0)) := by
    ext ν; by_cases hν : ν = 0
    · subst hν
      simp only [reflSite0, cellRefl0, idxSite, Function.update_self, Pi.add_apply,
        Int.cast_sub, Int.cast_one]
      ring
    · simp [reflSite0, cellRefl0, idxSite, hν]
  by_cases hd0 : netLoopDisp4D steps = 0
  · have hd0' : netLoopDisp4D (steps.map icnrReflStep0) = 0 := (hdisp_iff steps).mpr hd0
    simp only [hd0, hd0', ↓reduceIte, pathHolonomy4D_refl0_ozpk, hsite]
  · have hd0' : netLoopDisp4D (steps.map icnrReflStep0) ≠ 0 := mt (hdisp_iff steps).mp hd0
    simp only [hd0, hd0', ↓reduceIte]

private lemma pathHolonomy4D_ofPerm_ozpk {L : ℕ} {G : Type*} [Group G]
    (σ : Equiv.Perm (Fin 4)) (U : Link4D (fun _ ↦ L) → G)
    (y : Site4D (fun _ ↦ L)) (steps : List (Fin 4 × Bool)) :
    pathHolonomy4D (actConfIso G (ofPerm σ) U)
        (actSite (ofPerm σ) (isoCompat L (ofPerm σ)) y) steps =
      pathHolonomy4D U y (steps.map fun st ↦ (σ st.1, st.2)) := by
  let hσ := isoCompat L (ofPerm σ)
  have hsingle : ∀ (c : Fin 4),
      (Pi.single c 1 : Site4D (fun _ ↦ L)) =
        actSite (ofPerm σ) hσ (Pi.single (σ c) 1 : Site4D (fun _ ↦ L)) := by
    intro c
    funext α
    change (Pi.single c 1 : Site4D (fun _ ↦ L)) α =
      (Pi.single (σ c) 1 : Site4D (fun _ ↦ L)) (σ α)
    by_cases hα : α = c
    · subst hα; simp
    · have hσα : σ α ≠ σ c := fun h ↦ hα (σ.injective h)
      simp [Pi.single_eq_of_ne hα, Pi.single_eq_of_ne hσα]
  have hstep_site : ∀ (z : Site4D (fun _ ↦ L)) (st : Fin 4 × Bool),
      stepSite4D (actSite (ofPerm σ) hσ z) st =
        actSite (ofPerm σ) hσ (stepSite4D z (σ st.1, st.2)) := by
    intro z ⟨c, dir⟩
    cases dir
    · change actSite (ofPerm σ) hσ z - Pi.single c 1 =
        actSite (ofPerm σ) hσ (z - Pi.single (σ c) 1)
      rw [hsingle c]
      funext α; rfl
    · change actSite (ofPerm σ) hσ z + Pi.single c 1 =
        actSite (ofPerm σ) hσ (z + Pi.single (σ c) 1)
      rw [hsingle c]
      funext α; rfl
  have hstep_link : ∀ (z : Site4D (fun _ ↦ L)) (st : Fin 4 × Bool),
      stepLinkElem4D (actConfIso G (ofPerm σ) U) (actSite (ofPerm σ) hσ z) st =
        stepLinkElem4D U z (σ st.1, st.2) := by
    intro z ⟨c, dir⟩
    have hlink : ∀ (w : Site4D (fun _ ↦ L)) (a : Fin 4),
        actConfIso G (ofPerm σ) U (actSite (ofPerm σ) hσ w, a) = U (w, σ a) := by
      intro w a
      have h1 : actConfIso G (ofPerm σ) U (actSite (ofPerm σ) hσ w, a) =
          U (actSite (ofPerm σ)⁻¹ (invCompat hσ) (actSite (ofPerm σ) hσ w), σ a) := by
        simp [actConfIso, actConf, pullLink]
      rw [h1, actSite_inv_left (ofPerm σ) hσ w]
    cases dir
    · change (actConfIso G (ofPerm σ) U (actSite (ofPerm σ) hσ z - Pi.single c 1, c))⁻¹ =
        (U (z - Pi.single (σ c) 1, σ c))⁻¹
      have hsub : actSite (ofPerm σ) hσ z - Pi.single c 1 =
          actSite (ofPerm σ) hσ (z - Pi.single (σ c) 1) := hstep_site z (c, false)
      rw [hsub, hlink]
    · exact hlink z c
  induction steps generalizing y with
  | nil => rfl
  | cons st rest ih =>
      simp only [List.map_cons, pathHolonomy4D]
      rw [hstep_link y st, hstep_site y st, ih (stepSite4D y (σ st.1, st.2))]

private lemma displacedPlaqMonomial_ofPerm_ozpk {L : ℕ} {G : Type*} [Group G]
    (σ : Equiv.Perm (Fin 4)) (s : G → ℝ)
    (w : DisplacedPlaqMonomial4D) (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G) :
    displacedPlaqMonomial s w (actSite (ofPerm σ) (isoCompat L (ofPerm σ)) x)
        (actConfIso G (ofPerm σ) U) =
      displacedPlaqMonomial s (actCellPlaqWord (ofPerm σ)⁻¹ w) x U := by
  unfold cube4 at x U ⊢
  have horient_eq : ∀ {N : Fin 4 → ℕ} (W : Link4D N → G) (z : Site4D N) (μ ν : Fin 4),
      orientedPlaqHolonomy4D W z μ ν =
        pathHolonomy4D W z [(μ, true), (ν, true), (μ, false), (ν, false)] := by
    intro N W z μ ν
    have hsh : ∀ (y : Site4D N) (c : Fin 4), y + Pi.single c 1 = shiftSite4D y c :=
      fun y c ↦ (shiftSite4D_eq_add_single y c).symm
    have hback1 : shiftSite4D (shiftSite4D z μ) ν - Pi.single μ 1 = shiftSite4D z ν := by
      rw [shiftSite4D_eq_add_single, shiftSite4D_eq_add_single, shiftSite4D_eq_add_single]
      abel
    have hback2 : shiftSite4D z ν - Pi.single ν 1 = z := by
      rw [shiftSite4D_eq_add_single, add_sub_cancel_right]
    simp only [pathHolonomy4D, stepLinkElem4D, stepSite4D, ↓reduceIte, Bool.false_eq_true,
      hsh, hback1, hback2, mul_one, orientedPlaqHolonomy4D]
    group
  unfold displacedPlaqMonomial actCellPlaqWord
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun ⟨δ, μ, ν⟩ _ ↦ ?_
  simp only [Function.comp_apply, actCellPlaqItem, inv_perm, inv_neg_apply, ofPerm_perm,
    ofPerm_neg_apply, Bool.false_eq_true, ↓reduceIte, inv_inv]
  have hsite : actSite (ofPerm σ) (isoCompat L (ofPerm σ)) x + idxSite (fun _ ↦ L) δ =
      actSite (ofPerm σ) (isoCompat L (ofPerm σ))
        (x + idxSite (fun _ ↦ L) (fun α ↦ δ (σ⁻¹ α))) := by
    funext α
    change x (σ α) + (δ α : ZMod L) = x (σ α) + (δ (σ⁻¹ (σ α)) : ZMod L)
    rw [perm_inv_apply_ozpk]
  rw [hsite, horient_eq (actConfIso G (ofPerm σ) U),
    pathHolonomy4D_ofPerm_ozpk σ U (x + idxSite (fun _ ↦ L) (fun α ↦ δ (σ⁻¹ α)))]
  simp only [List.map, ← horient_eq]

private lemma closedLoopMonomial_ofPerm_ozpk {L : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] {d : ℕ} (σ : Equiv.Perm (Fin 4)) (R : ContUnitaryRep G d)
    (p : ClosedLoopPoly4D) (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G) :
    closedLoopMonomial R p (actSite (ofPerm σ) (isoCompat L (ofPerm σ)) x)
        (actConfIso G (ofPerm σ) U) =
      closedLoopMonomial R (actCellClosedLoopPoly (ofPerm σ)⁻¹ p) x U := by
  unfold cube4 at x U ⊢
  have hdisp : ∀ steps : List (Fin 4 × Bool),
      netLoopDisp4D (steps.map fun st ↦ (σ st.1, st.2)) =
        fun α ↦ netLoopDisp4D steps (σ⁻¹ α) := by
    intro steps; induction steps with
    | nil => rfl
    | cons st rest ih =>
        rcases st with ⟨μ, dir⟩
        simp only [List.map_cons, netLoopDisp4D, ih]
        cases dir
        · simp only [Bool.false_eq_true, ↓reduceIte]
          funext α; simp only [Pi.add_apply, Pi.neg_apply]
          by_cases h : α = σ μ
          · subst h; rw [perm_inv_apply_ozpk]; simp
          · have h' : σ⁻¹ α ≠ μ :=
              fun he ↦ h (by rw [← he, perm_apply_inv_ozpk])
            have hs1 : (Pi.single (σ μ) (1 : ℤ) : Fin 4 → ℤ) α = 0 := by
              unfold Pi.single Function.update; rw [dite_eq_right h]; rfl
            have hs2 : (Pi.single μ (1 : ℤ) : Fin 4 → ℤ) (σ⁻¹ α) = 0 := by
              unfold Pi.single Function.update; rw [dite_eq_right h']; rfl
            change -((Pi.single (σ μ) (1 : ℤ) : Fin 4 → ℤ) α) +
                netLoopDisp4D rest (σ⁻¹ α) =
              -((Pi.single μ (1 : ℤ) : Fin 4 → ℤ) (σ⁻¹ α)) + netLoopDisp4D rest (σ⁻¹ α)
            rw [hs1, hs2]
        · simp only [↓reduceIte]
          funext α; simp only [Pi.add_apply]
          by_cases h : α = σ μ
          · subst h; rw [perm_inv_apply_ozpk]; simp
          · have h' : σ⁻¹ α ≠ μ :=
              fun he ↦ h (by rw [← he, perm_apply_inv_ozpk])
            have hs1 : (Pi.single (σ μ) (1 : ℤ) : Fin 4 → ℤ) α = 0 := by
              unfold Pi.single Function.update; rw [dite_eq_right h]; rfl
            have hs2 : (Pi.single μ (1 : ℤ) : Fin 4 → ℤ) (σ⁻¹ α) = 0 := by
              unfold Pi.single Function.update; rw [dite_eq_right h']; rfl
            change (Pi.single (σ μ) (1 : ℤ) : Fin 4 → ℤ) α +
                netLoopDisp4D rest (σ⁻¹ α) =
              (Pi.single μ (1 : ℤ) : Fin 4 → ℤ) (σ⁻¹ α) + netLoopDisp4D rest (σ⁻¹ α)
            rw [hs1, hs2]
  have hdisp_iff : ∀ steps : List (Fin 4 × Bool),
      netLoopDisp4D (steps.map fun st ↦ (σ st.1, st.2)) = 0 ↔ netLoopDisp4D steps = 0 := by
    intro steps; rw [hdisp steps]
    constructor
    · intro h; funext β
      have hβ := congrFun h (σ β)
      change netLoopDisp4D steps (σ⁻¹ (σ β)) = 0 at hβ
      rwa [perm_inv_apply_ozpk] at hβ
    · intro h; rw [h]; rfl
  unfold closedLoopMonomial actCellClosedLoopPoly
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun ⟨δ, steps, useIm⟩ _ ↦ ?_
  simp only [Function.comp_apply, actCellLoopItem, inv_perm, inv_neg_apply, ofPerm_perm,
    ofPerm_neg_apply, Bool.xor_false, Bool.false_eq_true, ↓reduceIte, inv_inv]
  unfold closedLoopTraceObs
  have hsite : actSite (ofPerm σ) (isoCompat L (ofPerm σ)) x + idxSite (fun _ ↦ L) δ =
      actSite (ofPerm σ) (isoCompat L (ofPerm σ))
        (x + idxSite (fun _ ↦ L) (fun α ↦ δ (σ⁻¹ α))) := by
    funext α
    change x (σ α) + (δ α : ZMod L) = x (σ α) + (δ (σ⁻¹ (σ α)) : ZMod L)
    rw [perm_inv_apply_ozpk]
  by_cases hd0 : netLoopDisp4D steps = 0
  · have hd0' : netLoopDisp4D (steps.map fun st ↦ (σ st.1, st.2)) = 0 :=
      (hdisp_iff steps).mpr hd0
    simp only [hd0, hd0', ↓reduceIte, hsite]
    rw [pathHolonomy4D_ofPerm_ozpk σ U (x + idxSite (fun _ ↦ L) (fun α ↦ δ (σ⁻¹ α)))]
  · have hd0' : netLoopDisp4D (steps.map fun st ↦ (σ st.1, st.2)) ≠ 0 :=
      mt (hdisp_iff steps).mp hd0
    simp only [hd0, hd0', ↓reduceIte]

private lemma displacedPlaqCombo_hypercubic_eq_sum
    {N : Fin 4 → ℕ} {G : Type*} [Group G] (s : G → ℝ)
    {a_lat : ℕ → ℝ} (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (w : DisplacedPlaqMonomial4D) (m : ℕ) (x : Site4D N) (U : Link4D N → G) :
    displacedPlaqCombo s w ((hypercubicReflWiredTower4D a_lat ha_pos).polyMix w m) x U =
      ∑ g : SignedPerm4, displacedPlaqMonomial s (actCellPlaqWord g w) x U := by
  unfold displacedPlaqCombo
  dsimp only [hypercubicReflWiredTower4D]
  simp only [List.map_cons, List.map_map, Function.comp_def, one_mul, List.sum_cons,
    neg_one_mul, add_neg_cancel_left]
  rw [← Finset.sum_map_toList (Finset.univ : Finset SignedPerm4)
    (fun g ↦ displacedPlaqMonomial s (actCellPlaqWord g w) x U)]

private lemma closedLoopPolyCombo_hypercubic_list_eq_sum
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (p : ClosedLoopPoly4D)
    (x : Site4D N) (U : Link4D N → G) :
    closedLoopPolyCombo R p
        ((-1, p) ::
          ((Finset.univ : Finset SignedPerm4).toList.map
            fun g ↦ (1, actCellClosedLoopPoly g p))) x U =
      ∑ g : SignedPerm4, closedLoopMonomial R (actCellClosedLoopPoly g p) x U := by
  unfold closedLoopPolyCombo
  simp only [List.map_cons, List.map_map, Function.comp_def, one_mul, List.sum_cons,
    neg_one_mul, add_neg_cancel_left]
  rw [← Finset.sum_map_toList (Finset.univ : Finset SignedPerm4)
    (fun g ↦ closedLoopMonomial R (actCellClosedLoopPoly g p) x U)]

/-- **`OZPK2a` (`canonicalReflWired_plaq01_breaks_perm12_on_su2`):**
    Under `canonicalReflWiredTower4D`, the single-plaquette word `w₀ = [(0, 0, 1)]` has
    `polyMix w₀ m = []`, and on `SU2Group` (`cube4 M`, `2 ≤ M`) there exists a link configuration
    `U_w` where permuting spatial axes `1 ↔ 2` changes `displacedPlaqCombo` at `x = 0` from `-2` to
    `2` (difference `-4 ≠ 0`), showing `canonicalReflWiredTower4D` is not `SignedPerm4`-invariant on
    `w₀ = [(0, 0, 1)]`. -/
theorem canonicalReflWired_plaq01_breaks_perm12_on_su2
    {M : ℕ} (hM : 2 ≤ M) {a_lat : ℕ → ℝ} (ha_pos : ∀ m : ℕ, 0 < a_lat m) (m : ℕ) :
    let w₀ : DisplacedPlaqMonomial4D := [(0, 0, 1)]
    let σ₁₂ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    ∃ U_w : Link4D (cube4 M) → SU2Group,
      displacedPlaqCombo su2GaugeCarrier.wilsonPlaq w₀
          ((canonicalReflWiredTower4D a_lat ha_pos).polyMix w₀ m)
          (actSite (ofPerm σ₁₂) (isoCompat M (ofPerm σ₁₂)) (0 : Site4D (cube4 M)))
          (actConfIso SU2Group (ofPerm σ₁₂) U_w) -
        displacedPlaqCombo su2GaugeCarrier.wilsonPlaq w₀
          ((canonicalReflWiredTower4D a_lat ha_pos).polyMix w₀ m) 0 U_w = 4 := by
  have : NeZero M := ⟨by omega⟩
  let w₀ : DisplacedPlaqMonomial4D := [(0, 0, 1)]
  let σ₁₂ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  let U_1 : Link4D (cube4 M) → SU2Group := fun e ↦
    if e = (shiftSite4D 0 0, 1) then su2NegOne else 1
  refine ⟨U_1, ?_⟩
  have hsh0_ne : shiftSite4D (0 : Site4D (cube4 M)) 0 ≠ 0 := by
    intro heq
    rw [shiftSite4D_eq_add_single] at heq
    have hc := congrFun heq 0
    simp only [Pi.add_apply, Pi.zero_apply, Pi.single_eq_same, zero_add] at hc
    change (1 : ZMod M) = 0 at hc
    have h10 := (ZMod.natCast_eq_zero_iff 1 M).mp ((Nat.cast_one (R := ZMod M)).trans hc)
    exact absurd (Nat.le_of_dvd one_pos h10) (by omega)
  have hrefl_w0 : reflPlaqWordAt0 w₀ = w₀ := by
    simp only [w₀, reflPlaqWordAt0, List.map, true_or, ↓reduceIte, Pi.zero_apply, neg_zero]
    congr 2
    funext α; by_cases hα : α = 0 <;> simp [hα]
  have hmix0 : (canonicalReflWiredTower4D a_lat ha_pos).polyMix w₀ m = [] := by
    change (if w₀ = reflPlaqWordAt0 w₀ then [] else [(1, reflPlaqWordAt0 w₀)]) = []
    rw [hrefl_w0, ite_eq_left rfl]
  rw [hmix0, displacedPlaqCombo, displacedPlaqCombo]
  simp only [List.map_nil, List.sum_nil, add_zero]
  rw [displacedPlaqMonomial_ofPerm_ozpk σ₁₂ su2GaugeCarrier.wilsonPlaq w₀ 0 U_1]
  have hperm_w0 : actCellPlaqWord (ofPerm σ₁₂)⁻¹ w₀ = [(0, 0, 2)] := by
    simp only [w₀, actCellPlaqWord, List.map, actCellPlaqItem, inv_perm, inv_neg_apply,
      ofPerm_perm, ofPerm_neg_apply, Bool.false_eq_true, ↓reduceIte, Pi.zero_apply, inv_inv]
    have h0 : σ₁₂ 0 = 0 := by decide
    have h1 : σ₁₂ 1 = 2 := by decide
    rw [h0, h1]
    rfl
  rw [hperm_w0]
  have hhol01 : orientedPlaqHolonomy4D U_1 0 0 1 = su2NegOne := by
    unfold orientedPlaqHolonomy4D
    have hA : U_1 (0, 0) = 1 := ite_eq_right fun h ↦ absurd (Prod.mk.inj h |>.1).symm hsh0_ne
    have hB : U_1 (shiftSite4D 0 0, 1) = su2NegOne := ite_eq_left rfl
    have hC : U_1 (shiftSite4D 0 1, 0) = 1 := ite_eq_right fun h ↦ by cases Prod.mk.inj h |>.2
    have hD : U_1 (0, 1) = 1 := ite_eq_right fun h ↦ absurd (Prod.mk.inj h |>.1).symm hsh0_ne
    rw [hA, hB, hC, hD]; group
  have hhol02 : orientedPlaqHolonomy4D U_1 0 0 2 = 1 := by
    unfold orientedPlaqHolonomy4D
    have hA : U_1 (0, 0) = 1 := ite_eq_right fun h ↦ absurd (Prod.mk.inj h |>.1).symm hsh0_ne
    have hB : U_1 (shiftSite4D 0 0, 2) = 1 := ite_eq_right fun h ↦ by cases Prod.mk.inj h |>.2
    have hC : U_1 (shiftSite4D 0 2, 0) = 1 := ite_eq_right fun h ↦ by cases Prod.mk.inj h |>.2
    have hD : U_1 (0, 2) = 1 := ite_eq_right fun h ↦ by cases Prod.mk.inj h |>.2
    rw [hA, hB, hC, hD]; group
  have hs_neg : su2GaugeCarrier.wilsonPlaq su2NegOne = -2 := by
    change ((su2FundRep.ρ su2NegOne).trace).re = -2
    have hmat : su2FundRep.ρ su2NegOne = -1 := by
      change (su2NegOne.1.1 : Matrix (Fin 2) (Fin 2) ℂ) = -1
      rw [su2NegOne_val]
    rw [hmat, Matrix.trace_neg, Matrix.trace_one, Fintype.card_fin]
    norm_num
  have hs_one : su2GaugeCarrier.wilsonPlaq 1 = 2 := by
    change ((su2FundRep.ρ 1).trace).re = 2
    rw [su2FundRep.ρ_one, Matrix.trace_one, Fintype.card_fin]
    norm_num
  dsimp only [displacedPlaqMonomial, w₀]
  simp only [List.map, List.prod_cons, List.prod_nil, mul_one, idxSite_zero_ozpk, add_zero,
    hhol01, hhol02, hs_neg, hs_one]
  norm_num

/-- Reducible abbreviation for the `riemLoopCenteredRenormTower4D`-wrapped hypercubic tower
    (the concrete `base_renorm` witness for `Layer3BIdentityCoverClusterFreeHyp`). -/
abbrev hypercubicBaseRenorm4D
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ) : CurvatureRenormTower4D :=
  letI : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
    ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  riemLoopCenteredRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
    (twoLoopBetaSchedule G L β_cross δβ)
    (hypercubicReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
      (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1)

/-- Reducible concrete `B_raw` witness for Kind-3 Conjuncts `#10–#12`. -/
abbrev hypercubicRawBound4D
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ) : FullChannelIdx4D → ℕ → ℝ :=
  fun α m ↦
    siteZeroSupNorm
      (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
        (hypercubicBaseRenorm4D L F_faith hℓ M₁ β_cross δβ K)
        canonicalReflWiredPUV α m)

/-- **`OZPK2b` (`hypercubicReflWiredTower4D_signedPerm384_and_outright_kinds123`):**
    Proves **outright with ZERO analytic premise** (given only `0 < ℓ_conf`):
    1. `hypercubicReflWiredTower4D` inhabits `HasPolyBoundedRenormMultipliers4D` and
       `IsReflWiredRenormPackage4D` with `nonTagBijectiveEmbed`;
    2. Exact finite-rung `384`-element `SignedPerm4` (`B_4`) hyperoctahedral invariance of
       `latticeSchwinger` across every `embedPoly4D w` and every `embedAuxLoopPoly4D p` under
       `hypercubicBaseRenorm4D`;
    3. **Kind 1 (`#1`, `IdentityCoverClusterDischarge4D:428–435`)**, **Kind 2 (`#2–#5`,
       `IdentityCoverClusterDischarge4D:436–445`)**, and **Kind 3 raw-field bounds (`#10–#12`,
       `IdentityCoverClusterDischarge4D:448–453`)** word for word! -/
theorem hypercubicReflWiredTower4D_signedPerm384_and_outright_kinds123
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ) :
    letI : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    let ha_pos := (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1
    let H_base := hypercubicReflWiredTower4D (twoLoopSpacing ℓ_conf M₁) ha_pos
    let base_renorm := hypercubicBaseRenorm4D L F_faith hℓ M₁ β_cross δβ K
    let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule G L β_cross δβ) base_renorm
    let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm canonicalReflWiredPUV
    let B_raw := hypercubicRawBound4D L F_faith hℓ M₁ β_cross δβ K
    HasPolyBoundedRenormMultipliers4D (L.carrier.wilsonPlaq 1) L.repDim d_F
      (twoLoopSpacing ℓ_conf M₁) H_base ∧
    IsReflWiredRenormPackage4D L.carrier F_faith.rep M₁ K (twoLoopSpacing ℓ_conf M₁)
      H_base canonicalReflWiredPUV nonTagBijectiveEmbed ∧
    (∀ (w : DisplacedPlaqMonomial4D) (m : ℕ) (g : SignedPerm4) (n : ℕ)
      (F : SchwartzMap (SpacetimeN n) ℂ),
      latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
          (latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
            (fun j ↦ rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
              (twoLoopBetaSchedule G L β_cross δβ j)
              (cube4 (twoLoopTorusSide M₁ K j))) P_ctr (embedPoly4D w) m) n
          (schwartzO4N n (toOrthogonal g) F) =
        latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
          (latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
            (fun j ↦ rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
              (twoLoopBetaSchedule G L β_cross δβ j)
              (cube4 (twoLoopTorusSide M₁ K j))) P_ctr (embedPoly4D w) m) n F) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ),
      ymExpect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
        (cube4 (twoLoopTorusSide M₁ K m))
        (latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
          (fun j ↦ rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
            (twoLoopBetaSchedule G L β_cross δβ j)
            (cube4 (twoLoopTorusSide M₁ K j))) P_ctr α m 0) = 0) ∧
    (1 : ℝ) ≠ 0 ∧
    Tendsto base_renorm.Z_trace_mix atTop (𝓝 (1 : ℝ)) ∧
    (∀ (i j k l : Fin 4) (m : ℕ),
      base_renorm.Z_curvQuad j i k l m = base_renorm.Z_curvQuad i j k l m ∧
      base_renorm.Z_curvQuad i j l k m = base_renorm.Z_curvQuad i j k l m ∧
      base_renorm.Z_curvQuad k l i j m = base_renorm.Z_curvQuad i j k l m) ∧
    (∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
      base_renorm.curvQuadMix j i k l m b a c d' = base_renorm.curvQuadMix i j k l m a b c d' ∧
      base_renorm.curvQuadMix i j l k m a b d' c = base_renorm.curvQuadMix i j k l m a b c d' ∧
      base_renorm.curvQuadMix k l i j m c d' a b = base_renorm.curvQuadMix i j k l m a b c d') ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ), 0 ≤ B_raw α m) ∧
    (∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c →
      ∀ᶠ m : ℕ in atTop, B_raw α m ≤ Real.exp (c / twoLoopSpacing ℓ_conf M₁ m)) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      |ψ_sc α m 0 U| ≤ B_raw α m) := by
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
    ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  have hsp := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  set a_lat := twoLoopSpacing ℓ_conf M₁
  set N_lat := twoLoopTorusSide M₁ K
  set β_G := twoLoopBetaSchedule G L β_cross δβ
  set H_base := hypercubicReflWiredTower4D a_lat hsp.1
  set base_renorm := hypercubicBaseRenorm4D L F_faith hℓ M₁ β_cross δβ K
  set P_ctr := mcMixCenteredRenormTower4D L.carrier N_lat β_G base_renorm
  set φ_0pp := fun j : ℕ ↦ rescaledCubeField L.carrier
    (canonicalCubeScale (killingRatio L) a_lat j) (β_G j) (cube4 (N_lat j))
  set ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm canonicalReflWiredPUV
  set B_raw := hypercubicRawBound4D L F_faith hℓ M₁ β_cross δβ K
  have hdec_f8 : ∀ (a b c d' : Fin 4), a ≠ 0 → b ≠ 0 → c ≠ 0 → d' ≠ 0 →
      ozpkDecodeFigEightSpatial (figEightHead a b c d') = some (a, b, c, d') ∧
      ozpkDecodeEmCovDerivSpatial (figEightHead a b c d') = none := by
    intro a b c d' ha hb hc hd'
    exact ⟨by simp [ozpkDecodeFigEightSpatial, figEightHead, icnrPlaqSteps, ha, hb, hc, hd'],
      by simp [ozpkDecodeEmCovDerivSpatial, figEightHead, icnrPlaqSteps]⟩
  have hdec_em : ∀ (j k l : Fin 4), j ≠ 0 → k ≠ 0 → l ≠ 0 →
      ozpkDecodeFigEightSpatial (emCovDerivHead j k l) = none ∧
      ozpkDecodeEmCovDerivSpatial (emCovDerivHead j k l) = some (j, k, l) := by
    intro j k l hj hk hl
    exact ⟨by simp [ozpkDecodeFigEightSpatial, emCovDerivHead, icnrPlaqSteps, icnrLollipopSteps],
      by simp [ozpkDecodeEmCovDerivSpatial, emCovDerivHead, icnrPlaqSteps, icnrLollipopSteps,
        hj, hk, hl]⟩
  have hdec_f8_inv : ∀ (p : ClosedLoopPoly4D) (a b c d' : Fin 4),
      ozpkDecodeFigEightSpatial p = some (a, b, c, d') →
      p = figEightHead a b c d' ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d' ≠ 0 := by
    intro p a b c d' h
    unfold ozpkDecodeFigEightSpatial at h
    split at h
    · next δ a₁ b₁ a₂ b₂ d₁ c₁ d₂ c₂ =>
        split_ifs at h with hcond
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        rcases hcond with ⟨rfl, rfl, rfl, rfl, rfl, ha, hb, hc, hd'⟩
        exact ⟨rfl, ha, hb, hc, hd'⟩
    · cases h
  have hpoly_mult : HasPolyBoundedRenormMultipliers4D (L.carrier.wilsonPlaq 1) L.repDim d_F
      a_lat H_base := by
    have hZ_abs : ∀ (q : ℕ) (m : ℕ), |(a_lat m)⁻¹ ^ q| = (a_lat m)⁻¹ ^ q :=
      fun q m ↦ abs_of_pos (pow_pos (inv_pos.mpr (hsp.1 m)) q)
    refine ⟨⟨1, 4, zero_le_one, fun m ↦ by change |(a_lat m)⁻¹ ^ 4| ≤ _; rw [hZ_abs, one_mul]⟩,
      ⟨1, 4, zero_le_one, fun m ↦ by change |(a_lat m)⁻¹ ^ 4| ≤ _; rw [hZ_abs, one_mul]⟩,
      ⟨1, 4, zero_le_one, fun m ↦ by change |(a_lat m)⁻¹ ^ 4| ≤ _; rw [hZ_abs, one_mul]⟩,
      fun _ _ _ _ ↦ ⟨1, 4, zero_le_one, fun m ↦ by
        change |(a_lat m)⁻¹ ^ 4| + ∑ _, ∑ _, ∑ _, ∑ _, |(0 : ℝ)| ≤ 1 * (a_lat m)⁻¹ ^ 4
        simp only [abs_zero, Finset.sum_const_zero, add_zero, hZ_abs 4 m, one_mul, le_rfl]⟩,
      fun w ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩
    · set M_s : ℝ := max (1 : ℝ) (L.carrier.wilsonPlaq 1)
      have hMs_nn : (0 : ℝ) ≤ M_s := zero_le_one.trans (le_max_left (1 : ℝ) _)
      let C_w : ℝ := M_s ^ w.length +
        (((H_base.polyMix w 0).map fun r ↦ |r.1| * M_s ^ r.2.length).sum)
      have hC_nn : 0 ≤ C_w := by
        dsimp only [C_w]
        refine add_nonneg (pow_nonneg hMs_nn _) (List.sum_nonneg ?_)
        intro x hx; rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
        exact mul_nonneg (abs_nonneg _) (pow_nonneg hMs_nn _)
      refine ⟨C_w, canonicalReflWiredPUV (embedPoly4D w), hC_nn, fun m ↦ ?_⟩
      change |(a_lat m)⁻¹ ^ canonicalReflWiredPUV (embedPoly4D w)| * C_w ≤ _
      rw [hZ_abs, mul_comm]
    · set M_d : ℝ := max (1 : ℝ) (L.repDim : ℝ)
      have hMd_nn : (0 : ℝ) ≤ M_d := zero_le_one.trans (le_max_left (1 : ℝ) _)
      let C_p : ℝ := M_d ^ p.length +
        (((H_base.loopPolyMix p 0).map fun r ↦ |r.1| * M_d ^ r.2.length).sum)
      have hC_nn : 0 ≤ C_p := by
        dsimp only [C_p]
        refine add_nonneg (pow_nonneg hMd_nn _) (List.sum_nonneg ?_)
        intro x hx; rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
        exact mul_nonneg (abs_nonneg _) (pow_nonneg hMd_nn _)
      refine ⟨C_p, canonicalReflWiredPUV (embedLoopPoly4D p), hC_nn, fun m ↦ ?_⟩
      change |(a_lat m)⁻¹ ^ canonicalReflWiredPUV (embedLoopPoly4D p)| * C_p ≤ _
      rw [hZ_abs, mul_comm]
    · set M_a : ℝ := max (1 : ℝ) (d_F : ℝ)
      have hMa_nn : (0 : ℝ) ≤ M_a := zero_le_one.trans (le_max_left (1 : ℝ) _)
      let C_p : ℝ := M_a ^ p.length +
        (((H_base.auxLoopMix p 0).map fun r ↦ |r.1| * M_a ^ r.2.length).sum)
      have hC_nn : 0 ≤ C_p := by
        dsimp only [C_p]
        refine add_nonneg (pow_nonneg hMa_nn _) (List.sum_nonneg ?_)
        intro x hx; rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
        exact mul_nonneg (abs_nonneg _) (pow_nonneg hMa_nn _)
      refine ⟨C_p, canonicalReflWiredPUV (embedAuxLoopPoly4D p), hC_nn, fun m ↦ ?_⟩
      change |(a_lat m)⁻¹ ^ canonicalReflWiredPUV (embedAuxLoopPoly4D p)| * C_p ≤ _
      rw [hZ_abs, mul_comm]
  have hs_conj : ∀ g u : G, L.carrier.wilsonPlaq (g * u * g⁻¹) = L.carrier.wilsonPlaq u :=
    L.carrier.wilsonPlaq_conj
  have hs_inv : ∀ u : G, L.carrier.wilsonPlaq u⁻¹ = L.carrier.wilsonPlaq u :=
    L.carrier.wilsonPlaq_inv
  have hpoly_refl : ∀ (w : DisplacedPlaqMonomial4D) (m : ℕ)
      (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      displacedPlaqCombo L.carrier.wilsonPlaq w (H_base.polyMix w m)
          (cellRefl0 x) (reflLinkConfig0 U) =
        displacedPlaqCombo L.carrier.wilsonPlaq w (H_base.polyMix w m) x U := by
    intro w m x U
    rw [displacedPlaqCombo_hypercubic_eq_sum L.carrier.wilsonPlaq hsp.1 w m,
      displacedPlaqCombo_hypercubic_eq_sum L.carrier.wilsonPlaq hsp.1 w m]
    have hpt : ∀ g : SignedPerm4,
        displacedPlaqMonomial L.carrier.wilsonPlaq (actCellPlaqWord g w)
            (cellRefl0 x) (reflLinkConfig0 U) =
          displacedPlaqMonomial L.carrier.wilsonPlaq (actCellPlaqWord (reflAxis 0 * g) w) x U := by
      intro g
      rw [displacedPlaqMonomial_cellRefl0_ozpk hs_conj hs_inv,
        ← actCellPlaqWord_reflAxis0, ← actCellPlaqWord_mul]
    simp_rw [hpt]
    exact Equiv.sum_comp (Equiv.mulLeft (reflAxis 0))
      (fun g : SignedPerm4 ↦
        displacedPlaqMonomial L.carrier.wilsonPlaq (actCellPlaqWord g w) x U)
  have hpoly_perm : ∀ (w : DisplacedPlaqMonomial4D) (m : ℕ) (σ : Equiv.Perm (Fin 4))
      (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      displacedPlaqCombo L.carrier.wilsonPlaq w (H_base.polyMix w m)
          (actSite (ofPerm σ) (isoCompat (N_lat m) (ofPerm σ)) x)
          (actConfIso G (ofPerm σ) U) =
        displacedPlaqCombo L.carrier.wilsonPlaq w (H_base.polyMix w m) x U := by
    intro w m σ x U
    rw [displacedPlaqCombo_hypercubic_eq_sum L.carrier.wilsonPlaq hsp.1 w m,
      displacedPlaqCombo_hypercubic_eq_sum L.carrier.wilsonPlaq hsp.1 w m]
    have hpt : ∀ g : SignedPerm4,
        displacedPlaqMonomial L.carrier.wilsonPlaq (actCellPlaqWord g w)
            (actSite (ofPerm σ) (isoCompat (N_lat m) (ofPerm σ)) x)
            (actConfIso G (ofPerm σ) U) =
          displacedPlaqMonomial L.carrier.wilsonPlaq
            (actCellPlaqWord ((ofPerm σ)⁻¹ * g) w) x U := by
      intro g
      exact (displacedPlaqMonomial_ofPerm_ozpk (L := N_lat m) σ L.carrier.wilsonPlaq
        (actCellPlaqWord g w) x U).trans (by rw [← actCellPlaqWord_mul])
    simp_rw [hpt]
    exact Equiv.sum_comp (Equiv.mulLeft (ofPerm σ)⁻¹)
      (fun g : SignedPerm4 ↦
        displacedPlaqMonomial L.carrier.wilsonPlaq (actCellPlaqWord g w) x U)
  have hloop_sum_refl : ∀ {d_R : ℕ} (R_rep : ContUnitaryRep G d_R) (p : ClosedLoopPoly4D)
      (m : ℕ) (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      closedLoopPolyCombo R_rep p
          ((-1, p) ::
            ((Finset.univ : Finset SignedPerm4).toList.map
              fun g ↦ (1, actCellClosedLoopPoly g p)))
          (cellRefl0 x) (reflLinkConfig0 U) =
        closedLoopPolyCombo R_rep p
          ((-1, p) ::
            ((Finset.univ : Finset SignedPerm4).toList.map
              fun g ↦ (1, actCellClosedLoopPoly g p))) x U := by
    intro d_R R_rep p m x U
    rw [closedLoopPolyCombo_hypercubic_list_eq_sum, closedLoopPolyCombo_hypercubic_list_eq_sum]
    have hpt : ∀ g : SignedPerm4,
        closedLoopMonomial R_rep (actCellClosedLoopPoly g p)
            (cellRefl0 x) (reflLinkConfig0 U) =
          closedLoopMonomial R_rep (actCellClosedLoopPoly (reflAxis 0 * g) p) x U := by
      intro g
      rw [closedLoopMonomial_cellRefl0_ozpk, ← actCellClosedLoopPoly_reflAxis0,
        ← actCellClosedLoopPoly_mul]
    simp_rw [hpt]
    exact Equiv.sum_comp (Equiv.mulLeft (reflAxis 0))
      (fun g : SignedPerm4 ↦ closedLoopMonomial R_rep (actCellClosedLoopPoly g p) x U)
  have hwired : IsReflWiredRenormPackage4D L.carrier F_faith.rep M₁ K a_lat
      H_base canonicalReflWiredPUV nonTagBijectiveEmbed := by
    have hZ_inv : ∀ (q : ℕ) (m : ℕ), a_lat m ^ q * (a_lat m)⁻¹ ^ q = 1 := fun q m ↦ by
      rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero q (hsp.1 m).ne')]
    refine
      { hp_curv_eq := fun _ _ _ _ ↦ rfl
        hcurv_bare_bdd := ⟨1, zero_le_one, fun _ _ _ _ m ↦ by
          change a_lat m ^ 4 * (|(a_lat m)⁻¹ ^ 4| + ∑ _, ∑ _, ∑ _, ∑ _, |(0 : ℝ)|) ≤ 1
          simp only [abs_zero, Finset.sum_const_zero, add_zero,
            abs_of_pos (pow_pos (inv_pos.mpr (hsp.1 m)) 4), hZ_inv 4 m, le_rfl]⟩
        hmix_parity := fun _ _ _ _ _ _ _ _ _ _ ↦ rfl
        hfig8_mix := fun a b c d' ha hb hc hd' m ↦ by
          obtain ⟨h1, _⟩ := hdec_f8 a b c d' ha hb hc hd'
          change (match ozpkDecodeFigEightSpatial (figEightHead a b c d'),
            ozpkDecodeEmCovDerivSpatial (figEightHead a b c d') with
            | some (a', b', c', d''), _ => figEightMix a' b' c' d''
            | none, some (j, k, l) => emCovDerivMix j k l
            | none, none => _) = _
          rw [h1]
        hp_fig8 := fun a b c d' ha hb hc hd' ↦ by
          obtain ⟨h1, _⟩ := hdec_f8 a b c d' ha hb hc hd'
          rw [canonicalReflWiredPUV_loop_ozpk, h1]; rfl
        hfig8_bare_lo := ⟨1, zero_lt_one, fun a b c d' _ _ _ _ m ↦ by
          change (1 : ℝ) ≤
            a_lat m ^ canonicalReflWiredPUV (embedLoopPoly4D (figEightHead a b c d')) *
              (a_lat m)⁻¹ ^ canonicalReflWiredPUV (embedLoopPoly4D (figEightHead a b c d'))
          rw [hZ_inv]⟩
        hem_mix := fun j k l hj hk hl m ↦ by
          obtain ⟨h1, h2⟩ := hdec_em j k l hj hk hl
          change (match ozpkDecodeFigEightSpatial (emCovDerivHead j k l),
            ozpkDecodeEmCovDerivSpatial (emCovDerivHead j k l) with
            | some (a', b', c', d''), _ => figEightMix a' b' c' d''
            | none, some (j', k', l') => emCovDerivMix j' k' l'
            | none, none => _) = _
          rw [h1, h2]
        hp_em := fun j k l hj hk hl ↦ by
          obtain ⟨h1, h2⟩ := hdec_em j k l hj hk hl
          rw [canonicalReflWiredPUV_loop_ozpk, h1, h2]; rfl
        hem_bare_lo := ⟨1, zero_lt_one, fun j k l _ _ _ m ↦ by
          change (1 : ℝ) ≤
            a_lat m ^ canonicalReflWiredPUV (embedLoopPoly4D (emCovDerivHead j k l)) *
              (a_lat m)⁻¹ ^ canonicalReflWiredPUV (embedLoopPoly4D (emCovDerivHead j k l))
          rw [hZ_inv]⟩
        hinr_shift_refl := ?_ }
    let v_inr : NonTagSummand4D → Fin 4 → ℤ
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl p) =>
          match ozpkDecodeFigEightSpatial p with
          | some _ => Pi.single 0 1
          | none => 0
      | Sum.inr (Sum.inr _) => 0
    refine ⟨v_inr, fun s ↦ Eventually.of_forall fun m x U ↦ ?_⟩
    change fullThetaSign4D (Sum.inr s) * _ = _
    rw [fullThetaSign4D_inr s, one_mul]
    rcases s with w | (p | p)
    · dsimp only [v_inr, icnrInrCombo]
      rw [idxSite_zero_ozpk, add_zero]
      exact hpoly_refl w m x U
    · dsimp only [v_inr, icnrInrCombo]
      have hloop := curvQuadRaw_all256_cellRefl0_and_loopCombo (N := cube4 (N_lat m)) L.carrier.rep
      cases hf8 : ozpkDecodeFigEightSpatial p with
      | some abcd =>
          rcases abcd with ⟨a, b, c, d'⟩
          obtain ⟨hp_eq, ha, hb, hc, hd'⟩ := hdec_f8_inv p a b c d' hf8
          have hmix_eq : H_base.loopPolyMix p m = figEightMix a b c d' := by
            subst hp_eq
            change (match ozpkDecodeFigEightSpatial (figEightHead a b c d'), _ with
              | some (a', b', c', d''), _ => figEightMix a' b' c' d''
              | none, some (j, k, l) => emCovDerivMix j k l
              | none, none => _) = _
            rw [hf8]
          rw [hmix_eq, hp_eq, (hloop.2.1 a b c d').2.2.2.2, (hloop.2.1 a b c d').2.2.2.2]
          have hθ1 : tagThetaSign4D (.curvQuad a b c d') = 1 := by
            simp [tagThetaSign4D, ha, hb, hc, hd']
          have hrem := hloop.1 a b c d' x U
          rw [hθ1, one_mul] at hrem
          rw [hrem]
          unfold icnrCurvQuadAllReflRem
          have hsh_eq : shiftSite4D x 0 = x + idxSite (cube4 (N_lat m)) (Pi.single 0 1) := by
            rw [shiftSite4D_eq_add_single]
            congr 1; funext ν
            by_cases hν : ν = 0
            · subst hν; simp [idxSite]
            · simp [idxSite, hν]
          by_cases hdeg : a = b ∨ c = d'
          · have h0_x : latticeCurvQuadRaw L.carrier.rep a b c d' x U = 0 := by
              unfold latticeCurvQuadRaw; rcases hdeg with rfl | rfl <;> simp
            have h0_s : latticeCurvQuadRaw L.carrier.rep a b c d'
                (x + idxSite (cube4 (N_lat m)) (Pi.single 0 1)) U = 0 := by
              unfold latticeCurvQuadRaw; rcases hdeg with rfl | rfl <;> simp
            rw [h0_x, h0_s]
            simp [hdeg]
          · simp only [hdeg, ha, hb, hc, hd', ↓reduceIte, hsh_eq]
            ring
      | none =>
          rw [idxSite_zero_ozpk, add_zero]
          cases hem : ozpkDecodeEmCovDerivSpatial p with
          | some jkl =>
              rcases jkl with ⟨j, k, l⟩
              have hdec_em_inv : p = emCovDerivHead j k l ∧ j ≠ 0 ∧ k ≠ 0 ∧ l ≠ 0 := by
                unfold ozpkDecodeEmCovDerivSpatial at hem
                split at hem
                · next δ z1 j1 z2 j2 z3 l1 k1 l2 k2 z4 =>
                    split_ifs at hem with hcond
                    simp only [Option.some.injEq, Prod.mk.injEq] at hem
                    rcases hem with ⟨rfl, rfl, rfl⟩
                    rcases hcond with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hj, hk, hl⟩
                    exact ⟨rfl, hj, hk, hl⟩
                · cases hem
              rcases hdec_em_inv with ⟨hp_eq, hj, hk, hl⟩
              have hmix_eq : H_base.loopPolyMix p m = emCovDerivMix j k l := by
                subst hp_eq
                change (match ozpkDecodeFigEightSpatial (emCovDerivHead j k l),
                  ozpkDecodeEmCovDerivSpatial (emCovDerivHead j k l) with
                  | some (a', b', c', d''), _ => figEightMix a' b' c' d''
                  | none, some (j', k', l') => emCovDerivMix j' k' l'
                  | none, none => _) = _
                rw [hf8, hem]
              rw [hmix_eq, hp_eq, (hloop.2.2.2.1 j k l).2.2.2.2,
                (hloop.2.2.2.1 j k l).2.2.2.2, hloop.2.2.2.2.2.2 hj hk hl x U]
          | none =>
              have hmix_eq : H_base.loopPolyMix p m =
                  (-1, p) ::
                    ((Finset.univ : Finset SignedPerm4).toList.map
                      fun g ↦ (1, actCellClosedLoopPoly g p)) := by
                change (match ozpkDecodeFigEightSpatial p, ozpkDecodeEmCovDerivSpatial p with
                  | some (a', b', c', d''), _ => figEightMix a' b' c' d''
                  | none, some (j', k', l') => emCovDerivMix j' k' l'
                  | none, none => _) = _
                rw [hf8, hem]
              rw [hmix_eq]
              exact hloop_sum_refl L.carrier.rep p m x U
    · dsimp only [v_inr, icnrInrCombo]
      rw [idxSite_zero_ozpk, add_zero]
      exact hloop_sum_refl F_faith.rep p m x U
  have hrl := riemLoopCenteredRenormTower4D_laws L.carrier F_faith.rep N_lat β_G H_base φ_0pp
    (fun m x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).1)
    (fun m x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).2)
  have hP_ctr_eq : P_ctr = base_renorm := hrl.1
  have h1 : ∀ (α : FullChannelIdx4D) (m : ℕ),
      ymExpect4D G L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m))
        (latticeChannelObs4D L.carrier F_faith.rep N_lat φ_0pp P_ctr α m 0) = 0 := by
    intro α m
    rw [hP_ctr_eq]
    exact hrl.2.2.2.2.2.1 α m 0
  have h3 : Tendsto base_renorm.Z_trace_mix atTop (𝓝 (1 : ℝ)) := by
    rw [hrl.2.1]
    exact tendsto_const_nhds
  have hraw_laws := fun α m ↦ idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_renorm
    canonicalReflWiredPUV α m
  have hsup := fun (α : FullChannelIdx4D) (m : ℕ) ↦
    siteZeroSupNorm_laws (ψ_sc α m) ((hraw_laws α m).1 0)
  have h10 : ∀ α m, 0 ≤ B_raw α m := fun α m ↦ (hsup α m).1
  have h12 : ∀ (α : FullChannelIdx4D) (m : ℕ) (U : Link4D (cube4 (N_lat m)) → G),
      |ψ_sc α m 0 U| ≤ B_raw α m := fun α m U ↦ (hsup α m).2.1 U
  have h11 : ∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c →
      ∀ᶠ m : ℕ in atTop, B_raw α m ≤ Real.exp (c / a_lat m) :=
    fun α {_} hc ↦ idcRawField_subExp_of_polyBoundedMultipliers L F_faith hℓ M₁ β_cross δβ
      K H_base tendsto_const_nhds hpoly_mult canonicalReflWiredPUV α hc
  have hsp384 : ∀ (w : DisplacedPlaqMonomial4D) (m : ℕ) (g : SignedPerm4) (n : ℕ)
      (F : SchwartzMap (SpacetimeN n) ℂ),
      latticeSchwinger L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m)) (a_lat m)
          (latticeChannelObs4D L.carrier F_faith.rep N_lat φ_0pp P_ctr (embedPoly4D w) m) n
          (schwartzO4N n (toOrthogonal g) F) =
        latticeSchwinger L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m)) (a_lat m)
          (latticeChannelObs4D L.carrier F_faith.rep N_lat φ_0pp P_ctr (embedPoly4D w) m) n F := by
    intro w m g n F
    let φ_w := latticeChannelObs4D L.carrier F_faith.rep N_lat φ_0pp P_ctr (embedPoly4D w) m
    have hZp : P_ctr.Z_poly = H_base.Z_poly := by rw [hP_ctr_eq]; rfl
    have hMp : P_ctr.polyMix = H_base.polyMix := by rw [hP_ctr_eq]; rfl
    have hφ_refl : ∀ (y : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
        φ_w (cellRefl0 y) U = φ_w y (reflLinkConfig0 U) := by
      intro y U
      have hrefl_inv := hpoly_refl w m (cellRefl0 y) U
      have hc0 : cellRefl0 (cellRefl0 y) = y := by
        ext ν; by_cases hν : ν = 0
        · subst hν; simp [cellRefl0]
        · simp [cellRefl0, hν]
      rw [hc0] at hrefl_inv
      have hem_w : embedPoly4D w = Sum.inr (Sum.inl w) := rfl
      dsimp only [φ_w]
      rw [hem_w]
      dsimp only [latticeChannelObs4D]
      rw [hZp, hMp, hrefl_inv]
    have hφ_eval : ∀ (z : Site4D (cube4 (N_lat m))) (V : Link4D (cube4 (N_lat m)) → G),
        φ_w z V = H_base.Z_poly w m *
          (displacedPlaqCombo L.carrier.wilsonPlaq w (H_base.polyMix w m) z V -
            P_ctr.c_poly w m) := by
      intro z V
      have hem_w : embedPoly4D w = Sum.inr (Sum.inl w) := rfl
      dsimp only [φ_w]
      rw [hem_w]
      dsimp only [latticeChannelObs4D]
      rw [hZp, hMp]
    have hφ_perm : ∀ (σ : Equiv.Perm (Fin 4)) (y : Site4D (cube4 (N_lat m)))
        (U : Link4D (cube4 (N_lat m)) → G),
        φ_w (actSite (ofPerm σ) (isoCompat (N_lat m) (ofPerm σ)) y)
            (actConfIso G (ofPerm σ) U) =
          φ_w y U := by
      intro σ y U
      exact (hφ_eval _ _).trans
        ((congrArg (fun v ↦ H_base.Z_poly w m * (v - P_ctr.c_poly w m))
          (hpoly_perm w m σ y U)).trans (hφ_eval y U).symm)
    exact (siteCorr_offGrid_and_latticeSchwinger_signedPerm4_eq hs_conj hs_inv (β_G m)
      (hsp.1 m) φ_w hφ_refl hφ_perm).2.2.1 g n F
  exact ⟨hpoly_mult, hwired, hsp384, h1, one_ne_zero, h3, hrl.2.2.2.1, hrl.2.2.2.2.1,
    h10, h11, h12⟩


/-! ## Section 3 (`OZPK3`): Kind 5 Reflection Clause (`#16`) — Outright Zero-Premise Vanishing
    on All Zero-Shift Channels, `SU(2)` Finite-Rung Sharpness, Full-Measure Collar Discharge,
    and Elimination of `33 / 46` Conjuncts -/

/-- Exact predicate classifying every channel in `FullChannelIdx4D` whose `cellRefl0` reflection
    under `hypercubicBaseRenorm4D` carries zero lattice shift and zero covariant-derivative
    remainder: all `18` Primary-18 tags, all `148` degenerate + electric-electric `.curvQuad`
    tags, all `DisplacedPlaqMonomial4D`, all `ClosedLoopPoly4D` outside `figEightHead` (including
    `emCovDerivHead`), and all `embedAuxLoopPoly4D`. -/
def IsZeroShiftReflChannel4D : FullChannelIdx4D → Prop
  | Sum.inl .scalar0pp => True
  | Sum.inl .pseudoscalar0mp => True
  | Sum.inl (.stress2pp _ _) => True
  | Sum.inl (.curvQuad i j k l) =>
      (i = j ∨ k = l) ∨ ((i = 0 ∨ j = 0) ∧ (k = 0 ∨ l = 0))
  | Sum.inr (Sum.inl _) => True
  | Sum.inr (Sum.inr (Sum.inl p)) => ozpkDecodeFigEightSpatial p = none
  | Sum.inr (Sum.inr (Sum.inr _)) => True

/-- **`OZPK3a` (`outright_zeroPremise_kind5_clause16_on_zeroShift` — zero analytic premise):**
    For every tuple `αs : Fin n → FullChannelIdx4D` with `∀ i, IsZeroShiftReflChannel4D (αs i)`
    and `F_sc.wilsonPlaq = L.carrier.wilsonPlaq`, `cellRefl0SymPartner (fullThetaSign4D (αs i))`
    equals the unreflected centred scaled raw field **pointwise at every finite rung `m : ℕ`**,
    so Kind-5 Conjunct `#16` (`IdentityCoverClusterDischarge4D:482–495`) has finite-`m` difference
    **identically `0`** (and tends to `0` with zero collar/shell premise). -/
theorem outright_zeroPremise_kind5_clause16_on_zeroShift
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G) (F_faith : FaithfulGaugeCarrier G d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ) :
    letI : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    let base_renorm := hypercubicBaseRenorm4D L F_faith hℓ M₁ β_cross δβ K
    let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm canonicalReflWiredPUV
    (∀ (α : FullChannelIdx4D), IsZeroShiftReflChannel4D α →
      ∀ (m : ℕ) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
        (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
        cellRefl0SymPartner (fullThetaSign4D α)
            (centredShiftScale F_sc.wilsonPlaq
              (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (canonicalReflWiredPUV α))
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc α m)) x U =
          centredShiftScale F_sc.wilsonPlaq
            (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (canonicalReflWiredPUV α))
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc α m) x U) ∧
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D),
      (∀ i : Fin n, IsZeroShiftReflChannel4D (αs i)) →
      ∀ (F_s : OffDiagSchwartzSubmodule n),
        Tendsto (fun m : ℕ ↦
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
              (fun i ↦ cellRefl0SymPartner (fullThetaSign4D (αs i))
                (centredShiftScale F_sc.wilsonPlaq
                  (1 * a_m⁻¹ ^ (canonicalReflWiredPUV (αs i)))
                  (β_sc m) (cube4 M_m) (ψ_sc (αs i) m))) F_s.1 -
            latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
              (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                (1 * a_m⁻¹ ^ (canonicalReflWiredPUV (αs i)))
                (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) F_s.1)
          atTop (𝓝 0)) := by
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
    ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  have hsp := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  set a_lat := twoLoopSpacing ℓ_conf M₁
  set N_lat := twoLoopTorusSide M₁ K
  set β_G := twoLoopBetaSchedule G L β_cross δβ
  set H_base := hypercubicReflWiredTower4D a_lat hsp.1
  set base_renorm := hypercubicBaseRenorm4D L F_faith hℓ M₁ β_cross δβ K
  set ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm canonicalReflWiredPUV
  have hpkg := outright_zeroPremise_kind5_signs_and_all22_kind6_sectorLaws
  have hprim18 := (idcRawField_and_schwinger_refl_exact_on_primary18 L F_sc F_faith hplaq
    ℓ_conf M₁ β_cross δβ β_sc K base_renorm canonicalReflWiredPUV fullThetaSign4D hpkg.1).2.1
  have hs_conj : ∀ g u : G, F_sc.wilsonPlaq (g * u * g⁻¹) = F_sc.wilsonPlaq u :=
    charPlaq_conj G F_sc.rep
  have hs_inv : ∀ u : G, F_sc.wilsonPlaq u⁻¹ = F_sc.wilsonPlaq u :=
    charPlaq_inv G F_sc.rep
  have hrl := riemLoopCenteredRenormTower4D_laws L.carrier F_faith.rep N_lat β_G H_base
    (fun j : ℕ ↦ rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) a_lat j) (β_G j) (cube4 (N_lat j)))
    (fun m x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).1)
    (fun m x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).2)
  have hmc_base : mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule G L β_cross δβ) base_renorm = base_renorm := hrl.1
  obtain ⟨_, hwired, _⟩ := hypercubicReflWiredTower4D_signedPerm384_and_outright_kinds123
    L F_faith hℓ M₁ β_cross δβ K
  have hpt : ∀ (α : FullChannelIdx4D), IsZeroShiftReflChannel4D α →
      ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
        cellRefl0SymPartner (fullThetaSign4D α)
            (centredShiftScale F_sc.wilsonPlaq
              (1 * (a_lat m)⁻¹ ^ (canonicalReflWiredPUV α))
              (β_sc m) (cube4 (N_lat m)) (ψ_sc α m)) x U =
          centredShiftScale F_sc.wilsonPlaq
            (1 * (a_lat m)⁻¹ ^ (canonicalReflWiredPUV α))
            (β_sc m) (cube4 (N_lat m)) (ψ_sc α m) x U := by
    intro α hα m x U
    by_cases h18 : ∃ t : CurvatureChannelTag4D, α = Sum.inl t ∧ IsPrimary18Tag4D t
    · rcases h18 with ⟨t, rfl, ht18⟩
      exact congrFun (congrFun (hprim18 t ht18 m) x) U
    · have hraw_refl_all : ∀ (y : Site4D (cube4 (N_lat m)))
          (W : Link4D (cube4 (N_lat m)) → G),
          fullThetaSign4D α * ψ_sc α m (cellRefl0 y) (reflLinkConfig0 W) =
            ψ_sc α m (y + 0) W := by
        intro y W
        rw [add_zero]
        rcases α with t | s
        · cases t with
          | scalar0pp => exact absurd ⟨.scalar0pp, rfl, trivial⟩ h18
          | pseudoscalar0mp => exact absurd ⟨.pseudoscalar0mp, rfl, trivial⟩ h18
          | stress2pp μ ν => exact absurd ⟨.stress2pp μ ν, rfl, trivial⟩ h18
          | curvQuad i j k l =>
              by_cases hsw : idcSwitchLevel base_renorm (Sum.inl (.curvQuad i j k l)) ≤ m
              · dsimp only [ψ_sc]
                unfold idcRawField
                simp only [hsw, ↓reduceIte, hmc_base, latticeChannelObs4D]
                have hθ_tag : fullThetaSign4D (Sum.inl (.curvQuad i j k l)) =
                    tagThetaSign4D (.curvQuad i j k l) := hpkg.1 (.curvQuad i j k l)
                rw [hθ_tag]
                have hZ_eq : base_renorm.Z_curvQuad i j k l m = (a_lat m)⁻¹ ^ 4 := by
                  change riemSymCurvZ H_base.Z_curvQuad i j k l m = (a_lat m)⁻¹ ^ 4
                  unfold riemSymCurvZ
                  dsimp only [H_base, hypercubicReflWiredTower4D]
                  ring
                have hM_eq : ∀ a b c d' : Fin 4,
                    base_renorm.curvQuadMix i j k l m a b c d' = 0 := by
                  intro a b c d'
                  change riemSymCurvMix H_base.curvQuadMix i j k l m a b c d' = 0
                  unfold riemSymCurvMix
                  dsimp only [H_base, hypercubicReflWiredTower4D]
                  ring
                have htr0 : base_renorm.c_curvQuad_trace i j k l m = 0 := rfl
                simp_rw [hZ_eq, hM_eq, zero_mul, Finset.sum_const_zero, add_zero, htr0,
                  zero_mul, add_zero]
                have hloop := curvQuadRaw_all256_cellRefl0_and_loopCombo
                  (N := cube4 (N_lat m)) L.carrier.rep
                have hrem0 : icnrCurvQuadAllReflRem L.carrier.rep i j k l y W = 0 := by
                  unfold icnrCurvQuadAllReflRem
                  rcases hα with hdeg | ⟨hij0, hkl0⟩
                  · simp [hdeg]
                  · by_cases hdeg : i = j ∨ k = l
                    · simp [hdeg]
                    · simp only [hdeg, ↓reduceIte]
                      rcases hij0 with rfl | rfl
                      · simp [hkl0]
                      · have hi0 : i ≠ 0 := fun h ↦ hdeg (Or.inl h)
                        simp [hi0, hkl0]
                have hr_refl := hloop.1 i j k l y W
                rw [hrem0, add_zero] at hr_refl
                have hc_sub : base_renorm.c_curvQuad_sub i j k l m =
                    (a_lat m)⁻¹ ^ 4 * fieldMean L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m))
                      (latticeCurvQuadRaw L.carrier.rep i j k l) := by
                  have hmc := congrArg (fun P ↦ P.c_curvQuad_sub i j k l m) hmc_base
                  dsimp only [mcMixCenteredRenormTower4D] at hmc
                  rw [← hmc, hZ_eq]
                  simp_rw [hM_eq, zero_mul, Finset.sum_const_zero, add_zero]
                  rfl
                by_cases hθ1 : tagThetaSign4D (.curvQuad i j k l) = 1
                · rw [hθ1, one_mul] at hr_refl ⊢
                  rw [hr_refl]
                · rcases hα with hdeg | ⟨hij0, hkl0⟩
                  · have hraw0 : ∀ (z : Site4D (cube4 (N_lat m)))
                        (V : Link4D (cube4 (N_lat m)) → G),
                        latticeCurvQuadRaw L.carrier.rep i j k l z V = 0 := by
                      intro z V; unfold latticeCurvQuadRaw; rcases hdeg with rfl | rfl <;> simp
                    have hmean0 : fieldMean L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m))
                        (latticeCurvQuadRaw L.carrier.rep i j k l) = 0 := by
                      unfold fieldMean
                      have hfn : latticeCurvQuadRaw L.carrier.rep i j k l 0 = fun _ ↦ 0 :=
                        funext (hraw0 0)
                      rw [hfn, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G
                        L.carrier.continuous_wilsonPlaq (β_G m) (cube4 (N_lat m))]
                    rw [hc_sub, hraw0, hraw0, hmean0]; ring
                  · by_cases hdeg : i = j ∨ k = l
                    · have hraw0 : ∀ (z : Site4D (cube4 (N_lat m)))
                          (V : Link4D (cube4 (N_lat m)) → G),
                          latticeCurvQuadRaw L.carrier.rep i j k l z V = 0 := by
                        intro z V; unfold latticeCurvQuadRaw
                        rcases hdeg with rfl | rfl <;> simp
                      have hmean0 : fieldMean L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m))
                          (latticeCurvQuadRaw L.carrier.rep i j k l) = 0 := by
                        unfold fieldMean
                        have hfn : latticeCurvQuadRaw L.carrier.rep i j k l 0 = fun _ ↦ 0 :=
                          funext (hraw0 0)
                        rw [hfn, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G
                          L.carrier.continuous_wilsonPlaq (β_G m) (cube4 (N_lat m))]
                      rw [hc_sub, hraw0, hraw0, hmean0]; ring
                    · have hij : i ≠ j := fun h ↦ hdeg (Or.inl h)
                      have hkl : k ≠ l := fun h ↦ hdeg (Or.inr h)
                      have hθ_must1 : tagThetaSign4D (.curvQuad i j k l) = 1 := by
                        rcases hij0 with rfl | rfl <;> rcases hkl0 with rfl | rfl
                        · simp [tagThetaSign4D, hij.symm, hkl.symm]
                        · simp [tagThetaSign4D, hij.symm, hkl]
                        · simp [tagThetaSign4D, hij, hkl.symm]
                        · simp [tagThetaSign4D, hij, hkl]
                      exact absurd hθ_must1 hθ1
              · dsimp only [ψ_sc]; unfold idcRawField; simp [hsw]
        · rw [fullThetaSign4D_inr s, one_mul]
          by_cases hsw : idcSwitchLevel base_renorm (Sum.inr s) ≤ m
          · dsimp only [ψ_sc]
            unfold idcRawField
            simp only [hsw, ↓reduceIte, hmc_base]
            rcases s with w | (p | p)
            · simp only [latticeChannelObs4D]
              have hZp : base_renorm.Z_poly = H_base.Z_poly := rfl
              have hMp : base_renorm.polyMix = H_base.polyMix := rfl
              rw [hZp, hMp, displacedPlaqCombo_hypercubic_eq_sum L.carrier.wilsonPlaq hsp.1 w m,
                displacedPlaqCombo_hypercubic_eq_sum L.carrier.wilsonPlaq hsp.1 w m]
              have hpt_g : ∀ g : SignedPerm4,
                  displacedPlaqMonomial L.carrier.wilsonPlaq (actCellPlaqWord g w)
                      (cellRefl0 y) (reflLinkConfig0 W) =
                    displacedPlaqMonomial L.carrier.wilsonPlaq
                      (actCellPlaqWord (reflAxis 0 * g) w) y W := fun g ↦ by
                rw [displacedPlaqMonomial_cellRefl0_ozpk L.carrier.wilsonPlaq_conj
                  L.carrier.wilsonPlaq_inv, ← actCellPlaqWord_reflAxis0, ← actCellPlaqWord_mul]
              simp_rw [hpt_g]
              have hsum_eq :
                  (∑ g : SignedPerm4, displacedPlaqMonomial L.carrier.wilsonPlaq
                    (actCellPlaqWord (reflAxis 0 * g) w) y W) =
                  ∑ g : SignedPerm4, displacedPlaqMonomial L.carrier.wilsonPlaq
                    (actCellPlaqWord g w) y W :=
                Fintype.sum_equiv (Equiv.mulLeft (reflAxis 0)) _ _ fun _ ↦ rfl
              rw [hsum_eq]
            · simp only [latticeChannelObs4D]
              have hZl : base_renorm.Z_loopPoly = H_base.Z_loopPoly := rfl
              have hMl : base_renorm.loopPolyMix = H_base.loopPolyMix := rfl
              rw [hZl, hMl]
              have hf8 : ozpkDecodeFigEightSpatial p = none := hα
              have hloop := curvQuadRaw_all256_cellRefl0_and_loopCombo
                (N := cube4 (N_lat m)) L.carrier.rep
              cases hem : ozpkDecodeEmCovDerivSpatial p with
              | some jkl =>
                  rcases jkl with ⟨j, k, l⟩
                  have hdec_em_inv : p = emCovDerivHead j k l ∧ j ≠ 0 ∧ k ≠ 0 ∧ l ≠ 0 := by
                    unfold ozpkDecodeEmCovDerivSpatial at hem
                    split at hem
                    · next δ z1 j1 z2 j2 z3 l1 k1 l2 k2 z4 =>
                        split_ifs at hem with hcond
                        simp only [Option.some.injEq, Prod.mk.injEq] at hem
                        rcases hem with ⟨rfl, rfl, rfl⟩
                        rcases hcond with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hj, hk, hl⟩
                        exact ⟨rfl, hj, hk, hl⟩
                    · cases hem
                  rcases hdec_em_inv with ⟨hp_eq, hj, hk, hl⟩
                  have hmix_eq : H_base.loopPolyMix p m = emCovDerivMix j k l := by
                    subst hp_eq
                    change (match ozpkDecodeFigEightSpatial (emCovDerivHead j k l),
                      ozpkDecodeEmCovDerivSpatial (emCovDerivHead j k l) with
                      | some (a', b', c', d''), _ => figEightMix a' b' c' d''
                      | none, some (j', k', l') => emCovDerivMix j' k' l'
                      | none, none => _) = _
                    rw [hf8, hem]
                  rw [hmix_eq, hp_eq, (hloop.2.2.2.1 j k l).2.2.2.2,
                    (hloop.2.2.2.1 j k l).2.2.2.2, hloop.2.2.2.2.2.2 hj hk hl y W]
              | none =>
                  have hmix_eq : H_base.loopPolyMix p m =
                      (-1, p) ::
                        ((Finset.univ : Finset SignedPerm4).toList.map
                          fun g ↦ (1, actCellClosedLoopPoly g p)) := by
                    change (match ozpkDecodeFigEightSpatial p, ozpkDecodeEmCovDerivSpatial p with
                      | some (a', b', c', d''), _ => figEightMix a' b' c' d''
                      | none, some (j', k', l') => emCovDerivMix j' k' l'
                      | none, none => _) = _
                    rw [hf8, hem]
                  rw [hmix_eq, closedLoopPolyCombo_hypercubic_list_eq_sum,
                    closedLoopPolyCombo_hypercubic_list_eq_sum]
                  have hpt_g : ∀ g : SignedPerm4,
                      closedLoopMonomial L.carrier.rep (actCellClosedLoopPoly g p)
                          (cellRefl0 y) (reflLinkConfig0 W) =
                        closedLoopMonomial L.carrier.rep
                          (actCellClosedLoopPoly (reflAxis 0 * g) p) y W := fun g ↦ by
                    rw [closedLoopMonomial_cellRefl0_ozpk, ← actCellClosedLoopPoly_reflAxis0,
                      ← actCellClosedLoopPoly_mul]
                  simp_rw [hpt_g]
                  have hsum_eq :
                      (∑ g : SignedPerm4, closedLoopMonomial L.carrier.rep
                        (actCellClosedLoopPoly (reflAxis 0 * g) p) y W) =
                      ∑ g : SignedPerm4, closedLoopMonomial L.carrier.rep
                        (actCellClosedLoopPoly g p) y W :=
                    Fintype.sum_equiv (Equiv.mulLeft (reflAxis 0)) _ _ fun _ ↦ rfl
                  rw [hsum_eq]
            · simp only [latticeChannelObs4D]
              have hZa : base_renorm.Z_auxLoop = H_base.Z_auxLoop := rfl
              have hMa : base_renorm.auxLoopMix = H_base.auxLoopMix := rfl
              rw [hZa, hMa]
              have hmix_a : H_base.auxLoopMix p m =
                  (-1, p) ::
                    ((Finset.univ : Finset SignedPerm4).toList.map
                      fun g ↦ (1, actCellClosedLoopPoly g p)) := rfl
              rw [hmix_a, closedLoopPolyCombo_hypercubic_list_eq_sum,
                closedLoopPolyCombo_hypercubic_list_eq_sum]
              have hpt_g : ∀ g : SignedPerm4,
                  closedLoopMonomial F_faith.rep (actCellClosedLoopPoly g p)
                      (cellRefl0 y) (reflLinkConfig0 W) =
                    closedLoopMonomial F_faith.rep
                      (actCellClosedLoopPoly (reflAxis 0 * g) p) y W := fun g ↦ by
                rw [closedLoopMonomial_cellRefl0_ozpk, ← actCellClosedLoopPoly_reflAxis0,
                  ← actCellClosedLoopPoly_mul]
              simp_rw [hpt_g]
              have hsum_eq :
                  (∑ g : SignedPerm4, closedLoopMonomial F_faith.rep
                    (actCellClosedLoopPoly (reflAxis 0 * g) p) y W) =
                  ∑ g : SignedPerm4, closedLoopMonomial F_faith.rep
                    (actCellClosedLoopPoly g p) y W :=
                Fintype.sum_equiv (Equiv.mulLeft (reflAxis 0)) _ _ fun _ ↦ rfl
              rw [hsum_eq]
          · dsimp only [ψ_sc]; unfold idcRawField; simp [hsw]
      have hraw_sh : ∀ (y v : Site4D (cube4 (N_lat m))) (W : Link4D (cube4 (N_lat m)) → G),
          ψ_sc α m (y + v) (shiftConfig v W) = ψ_sc α m y W :=
        (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K
          base_renorm canonicalReflWiredPUV α m).2.1
      have hcs := centredShiftScale_shift_cellRefl0 hs_conj hs_inv
        (1 * (a_lat m)⁻¹ ^ (canonicalReflWiredPUV α)) (β_sc m)
        (fullThetaSign4D α) (hpkg.2.1 α) 0 (ψ_sc α m) hraw_sh hraw_refl_all x U
      rw [add_zero] at hcs
      unfold cellRefl0SymPartner
      rw [hcs]; ring
  refine ⟨hpt, fun n αs hαs F_s ↦ ?_⟩
  have hfn0 : (fun m : ℕ ↦
      latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ cellRefl0SymPartner (fullThetaSign4D (αs i))
            (centredShiftScale F_sc.wilsonPlaq
              (1 * (a_lat m)⁻¹ ^ (canonicalReflWiredPUV (αs i)))
              (β_sc m) (cube4 (N_lat m)) (ψ_sc (αs i) m))) F_s.1 -
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ centredShiftScale F_sc.wilsonPlaq
            (1 * (a_lat m)⁻¹ ^ (canonicalReflWiredPUV (αs i)))
            (β_sc m) (cube4 (N_lat m)) (ψ_sc (αs i) m)) F_s.1) = fun _ ↦ 0 := by
    funext m
    have hfun : (fun i : Fin n ↦ cellRefl0SymPartner (fullThetaSign4D (αs i))
          (centredShiftScale F_sc.wilsonPlaq
            (1 * (a_lat m)⁻¹ ^ (canonicalReflWiredPUV (αs i)))
            (β_sc m) (cube4 (N_lat m)) (ψ_sc (αs i) m))) =
        (fun i : Fin n ↦ centredShiftScale F_sc.wilsonPlaq
          (1 * (a_lat m)⁻¹ ^ (canonicalReflWiredPUV (αs i)))
          (β_sc m) (cube4 (N_lat m)) (ψ_sc (αs i) m)) :=
      funext fun i ↦ funext fun x ↦ funext fun U ↦ hpt (αs i) (hαs i) m x U
    rw [hfun, sub_self]
  rw [hfn0]
  exact tendsto_const_nhds

/-- Canonical faithful `2 × 2` gauge carrier on `SU2Group`. -/
abbrev su2FaithfulGaugeCarrier : FaithfulGaugeCarrier SU2Group 2 :=
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
    (fun _ _ h ↦ su2_ext_iff.mpr h)

/-- **`OZPK3b-foil` (`su2_curvQuad0123_finiteRung_reflPartner_ne_self` — `§9AV` sharpness):**
    On `SU2Group` (`cube4 4` at any rung `m` with `twoLoopTorusSide M₁ K m = 4` and
    `idcSwitchLevel ≤ m`), electric-magnetic `.curvQuad 0 1 2 3` satisfies
    `¬ IsZeroShiftReflChannel4D (embedTag4D (.curvQuad 0 1 2 3))` and its `cellRefl0SymPartner`
    differs from the unreflected field at finite `m` across **every** coupling `β_m : ℝ`. -/
theorem su2_curvQuad0123_finiteRung_reflPartner_ne_self
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ) (m : ℕ)
    (hside : twoLoopTorusSide M₁ K m = 4)
    (hsw : idcSwitchLevel
      (hypercubicBaseRenorm4D su2IsCompactConnectedSimpleLieGroup su2FaithfulGaugeCarrier
        hℓ M₁ β_cross δβ K)
      (embedTag4D (.curvQuad 0 1 2 3)) ≤ m) :
    letI : ∀ k : ℕ, NeZero (twoLoopTorusSide M₁ K k) := fun k ↦
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K k).ne'⟩
    let base_renorm := hypercubicBaseRenorm4D su2IsCompactConnectedSimpleLieGroup
      su2FaithfulGaugeCarrier hℓ M₁ β_cross δβ K
    let ψ_sc := idcRawField su2IsCompactConnectedSimpleLieGroup su2FaithfulGaugeCarrier
      ℓ_conf M₁ β_cross δβ K base_renorm canonicalReflWiredPUV
    let φ_em := centredShiftScale su2FaithfulGaugeCarrier.wilsonPlaq
      (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
        canonicalReflWiredPUV (embedTag4D (.curvQuad 0 1 2 3)))
      (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
      (ψ_sc (embedTag4D (.curvQuad 0 1 2 3)) m)
    ¬ IsZeroShiftReflChannel4D (embedTag4D (.curvQuad 0 1 2 3)) ∧
    ∃ U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → SU2Group,
      cellRefl0SymPartner (fullThetaSign4D (embedTag4D (.curvQuad 0 1 2 3))) φ_em 0 U ≠
        φ_em 0 U := by
  have : ∀ k : ℕ, NeZero (twoLoopTorusSide M₁ K k) := fun k ↦
    ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K k).ne'⟩
  have hnot_zs : ¬ IsZeroShiftReflChannel4D (embedTag4D (.curvQuad 0 1 2 3)) := by
    simp [IsZeroShiftReflChannel4D, embedTag4D]
  refine ⟨hnot_zs, ?_⟩
  have hsp := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  set a_lat := twoLoopSpacing ℓ_conf M₁
  set N_lat := twoLoopTorusSide M₁ K
  set β_G := twoLoopBetaSchedule SU2Group su2IsCompactConnectedSimpleLieGroup β_cross δβ
  set H_base := hypercubicReflWiredTower4D a_lat hsp.1
  set base_renorm := hypercubicBaseRenorm4D su2IsCompactConnectedSimpleLieGroup
    su2FaithfulGaugeCarrier hℓ M₁ β_cross δβ K
  set ψ_sc := idcRawField su2IsCompactConnectedSimpleLieGroup su2FaithfulGaugeCarrier
    ℓ_conf M₁ β_cross δβ K base_renorm canonicalReflWiredPUV
  set φ_em := centredShiftScale su2FaithfulGaugeCarrier.wilsonPlaq
    (1 * (a_lat m)⁻¹ ^ canonicalReflWiredPUV (embedTag4D (.curvQuad 0 1 2 3)))
    (β_sc m) (cube4 (N_lat m)) (ψ_sc (embedTag4D (.curvQuad 0 1 2 3)) m)
  by_contra hall_ex
  have hall_eq : ∀ U : Link4D (cube4 (N_lat m)) → SU2Group,
      cellRefl0SymPartner (fullThetaSign4D (embedTag4D (.curvQuad 0 1 2 3))) φ_em 0 U =
        φ_em 0 U := fun U ↦ by_contra fun hne ↦ hall_ex ⟨U, hne⟩
  have hrl := riemLoopCenteredRenormTower4D_laws su2IsCompactConnectedSimpleLieGroup.carrier
    su2FaithfulGaugeCarrier.rep N_lat β_G H_base
    (fun j : ℕ ↦ rescaledCubeField su2IsCompactConnectedSimpleLieGroup.carrier
      (canonicalCubeScale (killingRatio su2IsCompactConnectedSimpleLieGroup) a_lat j)
      (β_G j) (cube4 (N_lat j)))
    (fun k x ↦ (rescaledCubeField_cont_and_mean_zero
      su2IsCompactConnectedSimpleLieGroup.carrier _ _ _ x).1)
    (fun k x ↦ (rescaledCubeField_cont_and_mean_zero
      su2IsCompactConnectedSimpleLieGroup.carrier _ _ _ x).2)
  have hmc_su2 : mcMixCenteredRenormTower4D su2IsCompactConnectedSimpleLieGroup.carrier
      (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule SU2Group su2IsCompactConnectedSimpleLieGroup β_cross δβ)
      base_renorm = base_renorm := hrl.1
  have hZ_eq : base_renorm.Z_curvQuad 0 1 2 3 m = (a_lat m)⁻¹ ^ 4 := by
    change riemSymCurvZ H_base.Z_curvQuad 0 1 2 3 m = (a_lat m)⁻¹ ^ 4
    unfold riemSymCurvZ
    dsimp only [H_base, hypercubicReflWiredTower4D]
    ring
  have hM_eq : ∀ a b c d' : Fin 4, base_renorm.curvQuadMix 0 1 2 3 m a b c d' = 0 := by
    intro a b c d'
    change riemSymCurvMix H_base.curvQuadMix 0 1 2 3 m a b c d' = 0
    unfold riemSymCurvMix
    dsimp only [H_base, hypercubicReflWiredTower4D]
    ring
  have ha_ne : a_lat m ≠ 0 := (hsp.1 m).ne'
  have hψ_val : ∀ (y : Site4D (cube4 (N_lat m))) (W : Link4D (cube4 (N_lat m)) → SU2Group),
      ψ_sc (embedTag4D (.curvQuad 0 1 2 3)) m y W =
        latticeCurvQuadRaw su2FundRep 0 1 2 3 y W -
          a_lat m ^ 4 * base_renorm.c_curvQuad_sub 0 1 2 3 m := by
    intro y W
    dsimp only [ψ_sc]
    unfold idcRawField
    rw [ite_eq_left hsw, hmc_su2]
    have hem_tag : embedTag4D (.curvQuad 0 1 2 3) = Sum.inl (.curvQuad 0 1 2 3) := rfl
    rw [hem_tag]
    simp only [latticeChannelObs4D, canonicalReflWiredPUV]
    have htr0 : base_renorm.c_curvQuad_trace 0 1 2 3 m = 0 := rfl
    simp_rw [hZ_eq, hM_eq, zero_mul, Finset.sum_const_zero, add_zero, htr0, zero_mul, add_zero]
    have hrep : su2IsCompactConnectedSimpleLieGroup.carrier.rep = su2FundRep := rfl
    rw [hrep]
    have hcancel : a_lat m ^ 4 * (a_lat m)⁻¹ ^ 4 = 1 := by
      rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero 4 ha_ne)]
    calc a_lat m ^ 4 * ((a_lat m)⁻¹ ^ 4 * latticeCurvQuadRaw su2FundRep 0 1 2 3 y W -
          base_renorm.c_curvQuad_sub 0 1 2 3 m)
        = (a_lat m ^ 4 * (a_lat m)⁻¹ ^ 4) * latticeCurvQuadRaw su2FundRep 0 1 2 3 y W -
            a_lat m ^ 4 * base_renorm.c_curvQuad_sub 0 1 2 3 m := by ring
      _ = _ := by rw [hcancel, one_mul]
  have hθ : fullThetaSign4D (embedTag4D (.curvQuad 0 1 2 3)) = -1 := by
    rw [outright_zeroPremise_kind5_signs_and_all22_kind6_sectorLaws.1]
    simp [tagThetaSign4D]
  have hdiff_zero : ∀ U : Link4D (cube4 (N_lat m)) → SU2Group,
      (-1 : ℝ) * φ_em (cellRefl0 0) (reflLinkConfig0 U) - φ_em 0 U = 0 := by
    intro U
    have h1 := hall_eq U
    unfold cellRefl0SymPartner at h1
    rw [hθ] at h1
    linarith
  -- Compare U vs flat (fun _ ↦ 1) to cancel the constant shift in centredShiftScale:
  have hraw_diff_zero : ∀ U : Link4D (cube4 (N_lat m)) → SU2Group,
      (-1 : ℝ) * latticeCurvQuadRaw su2FundRep 0 1 2 3 (cellRefl0 0) (reflLinkConfig0 U) -
        latticeCurvQuadRaw su2FundRep 0 1 2 3 0 U = 0 := by
    intro U
    have hdU := hdiff_zero U
    have hd1 := hdiff_zero (fun _ ↦ 1)
    have hp_tag : canonicalReflWiredPUV (embedTag4D (.curvQuad 0 1 2 3)) = 4 := rfl
    dsimp only [φ_em, centredShiftScale, aff] at hdU hd1
    rw [hp_tag, hψ_val (cellRefl0 0) (reflLinkConfig0 U), hψ_val 0 U] at hdU
    rw [hp_tag, hψ_val (cellRefl0 0) (reflLinkConfig0 fun _ ↦ 1), hψ_val 0 (fun _ ↦ 1)] at hd1
    have hflat1 : latticeCurvQuadRaw su2FundRep 0 1 2 3 0
        (fun _ : Link4D (cube4 (N_lat m)) ↦ (1 : SU2Group)) = 0 := by
      simp [latticeCurvQuadRaw, orientedPlaqHolonomy4D]
    have hrefl1 : reflLinkConfig0 (fun _ : Link4D (cube4 (N_lat m)) ↦ (1 : SU2Group)) =
        fun _ ↦ 1 := by
      funext e; simp [reflLinkConfig0]
    have hflat2 : latticeCurvQuadRaw su2FundRep 0 1 2 3 (cellRefl0 0)
        (reflLinkConfig0 (fun _ : Link4D (cube4 (N_lat m)) ↦ (1 : SU2Group))) = 0 := by
      rw [hrefl1]; simp [latticeCurvQuadRaw, orientedPlaqHolonomy4D]
    rw [hflat1, hflat2] at hd1
    have hA_pos : 0 < 1 * (a_lat m)⁻¹ ^ 4 := by
      have hp := hsp.1 m; positivity
    have hcomb : (1 * (a_lat m)⁻¹ ^ 4) *
        ((-1 : ℝ) * latticeCurvQuadRaw su2FundRep 0 1 2 3 (cellRefl0 0) (reflLinkConfig0 U) -
          latticeCurvQuadRaw su2FundRep 0 1 2 3 0 U) = 0 := by
      linarith
    exact (mul_eq_zero.mp hcomb).resolve_left hA_pos.ne'
  -- Transport su2_curvQuadCovDerivRem_nonzero_witness along N_lat m = 4:
  obtain ⟨U_em4, hraw4, hpt4, _, _⟩ := su2_curvQuadCovDerivRem_nonzero_witness
  have hcast : N_lat m = 4 := hside
  -- Transport across N_lat m = 4 by cases hcast:
  have hex_wit : ∀ (M' : ℕ), M' = 4 →
      ∃ U_em : Link4D (cube4 M') → SU2Group,
        (-1 : ℝ) * latticeCurvQuadRaw su2FundRep 0 1 2 3 (cellRefl0 0) (reflLinkConfig0 U_em) -
          latticeCurvQuadRaw su2FundRep 0 1 2 3 0 U_em = -8 := by
    intro M' hM'
    subst hM'
    refine ⟨U_em4, ?_⟩
    have hloop4 := (curvQuadRaw_all256_cellRefl0_and_loopCombo (N := cube4 4) su2FundRep).1
      0 1 2 3 0 U_em4
    have hθ4 : tagThetaSign4D (.curvQuad 0 1 2 3) = -1 := by simp [tagThetaSign4D]
    rw [hθ4] at hloop4
    rw [hloop4]
    unfold icnrCurvQuadAllReflRem icnrCurvQuadCovDerivRem
    have hpt_eq : icnrCurvQuadParTrans su2FundRep 1 2 3 0 U_em4 = -8 := hpt4
    simp [hraw4, hpt_eq]
  obtain ⟨U_em, hval⟩ := hex_wit (N_lat m) hcast
  have h0 := hraw_diff_zero U_em
  linarith

private lemma closedLoopPolyCombo_shift_ozpk
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    {d_r : ℕ} (R : ContUnitaryRep G d_r) (p : ClosedLoopPoly4D)
    (mix : List (ℝ × ClosedLoopPoly4D)) (x v : Site4D N) (U : Link4D N → G) :
    closedLoopPolyCombo R p mix (x + v) (shiftConfig v U) =
      closedLoopPolyCombo R p mix x U := by
  have hpath_sh : ∀ (steps : List (Fin 4 × Bool)) (y : Site4D N),
      pathHolonomy4D (shiftConfig v U) (y + v) steps = pathHolonomy4D U y steps := by
    intro steps; induction steps with
    | nil => intro _; rfl
    | cons st rest ih =>
        intro y; simp only [pathHolonomy4D]
        have hst_el : stepLinkElem4D (shiftConfig v U) (y + v) st =
            stepLinkElem4D U y st := by
          unfold stepLinkElem4D
          cases st.2
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hsub : y + v - Pi.single st.1 1 = (y - Pi.single st.1 1) + v := by abel
            rw [hsub, shiftConfig_apply]
          · simp only [↓reduceIte]; exact shiftConfig_apply v U y st.1
        have hst_site : stepSite4D (y + v) st = stepSite4D y st + v := by
          unfold stepSite4D
          cases st.2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> abel
        rw [hst_el, hst_site, ih (stepSite4D y st)]
  have hmon : ∀ q : ClosedLoopPoly4D,
      closedLoopMonomial R q (x + v) (shiftConfig v U) = closedLoopMonomial R q x U := by
    intro q; unfold closedLoopMonomial; congr 1
    refine List.map_congr_left fun item _ ↦ ?_
    unfold closedLoopTraceObs
    have hadd : x + v + idxSite N item.1 = (x + idxSite N item.1) + v := by abel
    by_cases hd : netLoopDisp4D item.2.1 = 0
    · simp only [hd, ↓reduceIte, hadd, hpath_sh]
    · simp only [hd, ↓reduceIte]
  unfold closedLoopPolyCombo
  rw [hmon p]
  congr 2
  exact List.map_congr_left fun q _ ↦ by rw [hmon q.2]

private lemma icnrInrCombo_shift_ozpk
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_F : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (R_aux : ContUnitaryRep G d_F)
    (base : CurvatureRenormTower4D)
    (s : DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D)
    (m : ℕ) (x v : Site4D N) (U : Link4D N → G) :
    icnrInrCombo C R_aux base s m (x + v) (shiftConfig v U) =
      icnrInrCombo C R_aux base s m x U := by
  have hplaq_sh : ∀ (y : Site4D N) (μ ν : Fin 4),
      orientedPlaqHolonomy4D (shiftConfig v U) (y + v) μ ν =
        orientedPlaqHolonomy4D U y μ ν := fun y μ ν ↦ by
    unfold orientedPlaqHolonomy4D
    have hs1 : shiftSite4D (y + v) μ = shiftSite4D y μ + v := by
      rw [shiftSite4D_eq_add_single, shiftSite4D_eq_add_single, add_right_comm]
    have hs2 : shiftSite4D (y + v) ν = shiftSite4D y ν + v := by
      rw [shiftSite4D_eq_add_single, shiftSite4D_eq_add_single, add_right_comm]
    rw [hs1, hs2, shiftConfig_apply, shiftConfig_apply, shiftConfig_apply,
      shiftConfig_apply]
  rcases s with w | (p | p)
  · change displacedPlaqCombo C.wilsonPlaq w (base.polyMix w m) (x + v)
        (shiftConfig v U) = displacedPlaqCombo C.wilsonPlaq w (base.polyMix w m) x U
    have hmon : ∀ u : DisplacedPlaqMonomial4D,
        displacedPlaqMonomial C.wilsonPlaq u (x + v) (shiftConfig v U) =
          displacedPlaqMonomial C.wilsonPlaq u x U := by
      intro u; unfold displacedPlaqMonomial; congr 1
      refine List.map_congr_left fun item _ ↦ ?_
      have hadd : x + v + idxSite N item.1 = (x + idxSite N item.1) + v := by abel
      rw [hadd, hplaq_sh]
    unfold displacedPlaqCombo
    rw [hmon w]
    congr 2
    exact List.map_congr_left fun q _ ↦ by rw [hmon q.2]
  · exact closedLoopPolyCombo_shift_ozpk C.rep p (base.loopPolyMix p m) x v U
  · exact closedLoopPolyCombo_shift_ozpk R_aux p (base.auxLoopMix p m) x v U

/-- **`OZPK3b` (`hrefl_sc_asymp_all46_of_fullMeasureCollar_clause13` — zero `D5` premise):**
    Discharges Kind-5 Conjunct `#16` (`hrefl_sc_asymp`, `IdentityCoverClusterDischarge4D:482–495`)
    across **every `n : ℕ` and every `αs : Fin n → FullChannelIdx4D`** directly from the 46-clause
    bundle's own **full-measure separated-annulus Weibull collar clause (`#6–#9` + `#13`,
    `IdentityCoverClusterDischarge4D:446–479`, naming no exterior `W` and no `ballCondExpect`)**,
    given `0 < ℓ_conf`, `Tendsto K atTop atTop`, and `F_sc.wilsonPlaq = L.carrier.wilsonPlaq`. -/
theorem hrefl_sc_asymp_all46_of_fullMeasureCollar_clause13
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G) (F_faith : FaithfulGaugeCarrier G d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf γ_lf M_mgf r_UV : ℝ}
    (hℓ : 0 < ℓ_conf) (hγ_lf : 0 < γ_lf) (hM_mgf : 1 ≤ M_mgf) (hr_uv : 0 < r_UV)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (hK_top : Tendsto K atTop atTop)
    (L_weib : FullChannelIdx4D → ℕ) (c_weib : FullChannelIdx4D → ℝ)
    (hc_weib_nn : ∀ α : FullChannelIdx4D, 0 ≤ c_weib α)
    (hcollar13 :
      letI : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
        (hypercubicBaseRenorm4D L F_faith hℓ M₁ β_cross δβ K) canonicalReflWiredPUV
      ∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
        0 < δ → δ ≤ r_UV →
        ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let R_m := uvAnnulusRadius δ a_m
          ∀ σ : Fin n → Site4D (cube4 M_m),
            (∀ i j : Fin n, i ≠ j → δ / 3 ≤ a_m * (torusInfDist M_m (σ i) (σ j) : ℝ)) →
            ∃ (G_joint : Set (Link4D (cube4 M_m) → G))
              (Y : Fin n → (Link4D (cube4 M_m) → G) → ℝ),
              MeasurableSet G_joint ∧
              (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
              (∀ i : Fin n, ∀ U ∈ G_joint,
                |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m
                    (ψ_sc (αs i) m) (σ i) U| ≤
                  c_weib (αs i) * ((R_m : ℝ)⁻¹) ^ (canonicalReflWiredPUV (αs i)) *
                    (Y i U) ^ (L_weib (αs i))) ∧
              Integrable
                (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                  G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
                (linkHaar4D G (cube4 M_m)) ∧
              ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤ M_mgf ^ n ∧
              ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
                C_lf_joint * Real.exp (-(γ_lf * (R_m : ℝ))))
    (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n) :
    letI : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
      (hypercubicBaseRenorm4D L F_faith hℓ M₁ β_cross δβ K) canonicalReflWiredPUV
    Tendsto (fun m : ℕ ↦
      let M_m := twoLoopTorusSide M₁ K m
      let a_m := twoLoopSpacing ℓ_conf M₁ m
      latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
          (fun i ↦ cellRefl0SymPartner (fullThetaSign4D (αs i))
            (centredShiftScale F_sc.wilsonPlaq
              (1 * a_m⁻¹ ^ (canonicalReflWiredPUV (αs i)))
              (β_sc m) (cube4 M_m) (ψ_sc (αs i) m))) F_s.1 -
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
          (fun i ↦ centredShiftScale F_sc.wilsonPlaq
            (1 * a_m⁻¹ ^ (canonicalReflWiredPUV (αs i)))
            (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) F_s.1)
      atTop (𝓝 0) := by
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
    ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  have hsp := twoLoopSpacing_properties hℓ hM₁
  set a_lat := twoLoopSpacing ℓ_conf M₁
  set N_lat := twoLoopTorusSide M₁ K
  set β_G := twoLoopBetaSchedule G L β_cross δβ
  set H_base := hypercubicReflWiredTower4D a_lat hsp.1
  set base_renorm := hypercubicBaseRenorm4D L F_faith hℓ M₁ β_cross δβ K
  set ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm canonicalReflWiredPUV
  set B_raw := hypercubicRawBound4D L F_faith hℓ M₁ β_cross δβ K
  obtain ⟨_, hwired, _, _, _, _, _, _, hB_nn, hB_sub, hψ_bdd⟩ :=
    hypercubicReflWiredTower4D_signedPerm384_and_outright_kinds123 L F_faith hℓ M₁ β_cross δβ K
  have hraw_laws := fun α m ↦ idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_renorm
    canonicalReflWiredPUV α m
  have huv := mcJointWeibull_shell_and_e0prime_of_annulus_mgf F_sc hℓ hγ_lf hM_mgf hr_uv K hK_top
    β_sc (fun m ↦ m) (tendsto_natCast_mul_twoLoopSpacing hℓ M₁) L_weib canonicalReflWiredPUV
    (fun _ ↦ 1) c_weib B_raw hc_weib_nn hB_nn hB_sub ψ_sc (fun α m z ↦ (hraw_laws α m).1 z)
    (fun α m x v U ↦ (hraw_laws α m).2.1 x v U) hψ_bdd
    (fun α m z U₁ U₂ h ↦ (hraw_laws α m).2.2 z U₁ U₂ h) hcollar13
  let φ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (N_lat m)) →
      (Link4D (cube4 (N_lat m)) → G) → ℝ := fun α m ↦
    centredShiftScale F_sc.wilsonPlaq (1 * (a_lat m)⁻¹ ^ (canonicalReflWiredPUV α))
      (β_sc m) (cube4 (N_lat m)) (ψ_sc α m)
  have hφ_sc_cont : ∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      Continuous (φ_sc α m x) :=
    fun α m x ↦ continuous_const.mul (((hraw_laws α m).1 x).sub continuous_const)
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G F_sc.rep
  have hs_conj : ∀ g u : G, F_sc.wilsonPlaq (g * u * g⁻¹) = F_sc.wilsonPlaq u :=
    charPlaq_conj G F_sc.rep
  have hs_inv : ∀ u : G, F_sc.wilsonPlaq u⁻¹ = F_sc.wilsonPlaq u :=
    charPlaq_inv G F_sc.rep
  have hpkg := outright_zeroPremise_kind5_signs_and_all22_kind6_sectorLaws
  have hzs := (outright_zeroPremise_kind5_clause16_on_zeroShift F_sc L F_faith hplaq hℓ M₁
    β_cross δβ β_sc K).1
  have hrl := riemLoopCenteredRenormTower4D_laws L.carrier F_faith.rep N_lat β_G H_base
    (fun j : ℕ ↦ rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) a_lat j) (β_G j) (cube4 (N_lat j)))
    (fun m x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).1)
    (fun m x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).2)
  have hmc_base : mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule G L β_cross δβ) base_renorm = base_renorm := hrl.1
  refine hrefl_sc_asymp_of_unreflected_shiftDiff_and_damped_decomp N_lat a_lat β_sc
    hsp.1 hsp.2.2.2 (twoLoopTorusSide_physical_ir hℓ hM₁ hK_top).2 hs_cont
    φ_sc hφ_sc_cont fullThetaSign4D _ huv.2.1 ?_ n αs F_s
  intro α
  by_cases hα_zs : IsZeroShiftReflChannel4D α
  · refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, 0, Fin.elim0, Fin.elim0,
      fun r ↦ r.elim0, fun r ↦ r.elim0, Eventually.of_forall fun m x U ↦ ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact sub_eq_zero.mpr (hzs α hα_zs m x U)
  · rcases α with t | s
    · cases t with
      | scalar0pp => exact absurd trivial hα_zs
      | pseudoscalar0mp => exact absurd trivial hα_zs
      | stress2pp μ ν => exact absurd trivial hα_zs
      | curvQuad i j k l =>
          have hnot_deg : ¬ (i = j ∨ k = l) := fun h ↦ hα_zs (Or.inl h)
          have hij : i ≠ j := fun h ↦ hnot_deg (Or.inl h)
          have hkl : k ≠ l := fun h ↦ hnot_deg (Or.inr h)
          have hnot_ee : ¬ ((i = 0 ∨ j = 0) ∧ (k = 0 ∨ l = 0)) := fun h ↦ hα_zs (Or.inr h)
          -- Helper expressing φ_sc on .curvQuad i j k l for m ≥ switchLevel:
          have hcurv_eq : ∀ (m : ℕ),
              idcSwitchLevel base_renorm (Sum.inl (.curvQuad i j k l)) ≤ m →
              ∀ (y : Site4D (cube4 (N_lat m))) (W : Link4D (cube4 (N_lat m)) → G),
                φ_sc (Sum.inl (.curvQuad i j k l)) m y W =
                  (a_lat m)⁻¹ ^ 4 * centredShiftScale F_sc.wilsonPlaq 1 (β_sc m)
                    (cube4 (N_lat m)) (latticeCurvQuadRaw L.carrier.rep i j k l) y W := by
            intro m hsw y W
            have ha_ne : a_lat m ≠ 0 := (hsp.1 m).ne'
            have hZ_eq : base_renorm.Z_curvQuad i j k l m = (a_lat m)⁻¹ ^ 4 := by
              change riemSymCurvZ H_base.Z_curvQuad i j k l m = (a_lat m)⁻¹ ^ 4
              unfold riemSymCurvZ
              dsimp only [H_base, hypercubicReflWiredTower4D]
              ring
            have hM_eq : ∀ a b c d' : Fin 4,
                base_renorm.curvQuadMix i j k l m a b c d' = 0 := by
              intro a b c d'
              change riemSymCurvMix H_base.curvQuadMix i j k l m a b c d' = 0
              unfold riemSymCurvMix
              dsimp only [H_base, hypercubicReflWiredTower4D]
              ring
            have hcancel : a_lat m ^ 4 * (a_lat m)⁻¹ ^ 4 = 1 := by
              rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero 4 ha_ne)]
            have hψ_fn : ψ_sc (Sum.inl (.curvQuad i j k l)) m =
                fun z V ↦ latticeCurvQuadRaw L.carrier.rep i j k l z V -
                  a_lat m ^ 4 * base_renorm.c_curvQuad_sub i j k l m := by
              funext z V
              dsimp only [ψ_sc]
              unfold idcRawField
              rw [ite_eq_left hsw, hmc_base]
              simp only [latticeChannelObs4D, canonicalReflWiredPUV]
              have htr0 : base_renorm.c_curvQuad_trace i j k l m = 0 := rfl
              simp_rw [hZ_eq, hM_eq, zero_mul, Finset.sum_const_zero, add_zero, htr0, zero_mul,
                add_zero]
              calc a_lat m ^ 4 * ((a_lat m)⁻¹ ^ 4 *
                    latticeCurvQuadRaw L.carrier.rep i j k l z V -
                    base_renorm.c_curvQuad_sub i j k l m)
                  = (a_lat m ^ 4 * (a_lat m)⁻¹ ^ 4) *
                      latticeCurvQuadRaw L.carrier.rep i j k l z V -
                      a_lat m ^ 4 * base_renorm.c_curvQuad_sub i j k l m := by ring
                _ = _ := by rw [hcancel, one_mul]
            dsimp only [φ_sc, canonicalReflWiredPUV]
            rw [hψ_fn]
            set c0 := a_lat m ^ 4 * base_renorm.c_curvQuad_sub i j k l m
            have hraw_cont0 : Continuous
                (latticeCurvQuadRaw L.carrier.rep i j k l (0 : Site4D (cube4 (N_lat m)))) := by
              have hl := latticeChannelObs4D_laws L.carrier F_faith.rep N_lat
                (fun _ _ _ ↦ 0) (fun _ ↦ 1) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
                (fun _ _ _ _ _ ↦ rfl) (fun _ _ ↦ continuous_const) H_base
                (Sum.inl (.curvQuad i j k l)) m
              have hobs_eq : latticeChannelObs4D L.carrier F_faith.rep N_lat
                  (fun _ _ _ ↦ 0) H_base (Sum.inl (.curvQuad i j k l)) m 0 =
                  fun V ↦ (a_lat m)⁻¹ ^ 4 * latticeCurvQuadRaw L.carrier.rep i j k l 0 V := by
                funext V
                simp only [latticeChannelObs4D]
                change (a_lat m)⁻¹ ^ 4 * latticeCurvQuadRaw L.carrier.rep i j k l 0 V +
                  (∑ _, ∑ _, ∑ _, ∑ _, 0 * _) + 0 * 0 - 0 = _
                simp
              have hc1 := hl.2.2.2 0
              rw [hobs_eq] at hc1
              have hinv_c : Continuous (fun x : Link4D (cube4 (N_lat m)) → G ↦
                  a_lat m ^ 4 * ((a_lat m)⁻¹ ^ 4 *
                    latticeCurvQuadRaw L.carrier.rep i j k l
                      (0 : Site4D (cube4 (N_lat m))) x)) :=
                continuous_const.mul hc1
              have hfn_id : (fun x : Link4D (cube4 (N_lat m)) → G ↦
                  a_lat m ^ 4 * ((a_lat m)⁻¹ ^ 4 *
                    latticeCurvQuadRaw L.carrier.rep i j k l
                      (0 : Site4D (cube4 (N_lat m))) x)) =
                  latticeCurvQuadRaw L.carrier.rep i j k l 0 := by
                funext V; rw [← mul_assoc, hcancel, one_mul]
              rwa [hfn_id] at hinv_c
            have hmean_sub : fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m))
                (fun z V ↦ latticeCurvQuadRaw L.carrier.rep i j k l z V - c0) =
                fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m))
                  (latticeCurvQuadRaw L.carrier.rep i j k l) - c0 := by
              unfold fieldMean
              rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs_cont (β_sc m)
                (cube4 (N_lat m)) hraw_cont0 continuous_const,
                Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs_cont (β_sc m)
                  (cube4 (N_lat m))]
            unfold centredShiftScale aff
            rw [hmean_sub]; ring
          have hraw_shift : ∀ (m : ℕ) (a b c d' : Fin 4)
              (y v : Site4D (cube4 (N_lat m))) (W : Link4D (cube4 (N_lat m)) → G),
              latticeCurvQuadRaw L.carrier.rep a b c d' (y + v) (shiftConfig v W) =
                latticeCurvQuadRaw L.carrier.rep a b c d' y W := by
            intro m a b c d' y v W
            have hop : ∀ μ ν : Fin 4,
                orientedPlaqHolonomy4D (shiftConfig v W) (y + v) μ ν =
                  orientedPlaqHolonomy4D W y μ ν := fun μ ν ↦ by
              have hsh : ∀ κ : Fin 4, shiftSite4D (y + v) κ = shiftSite4D y κ + v := fun κ ↦ by
                rw [shiftSite4D_eq_add_single, shiftSite4D_eq_add_single, add_right_comm]
              unfold orientedPlaqHolonomy4D
              rw [hsh μ, hsh ν, shiftConfig_apply, shiftConfig_apply, shiftConfig_apply,
                shiftConfig_apply]
            unfold latticeCurvQuadRaw
            rw [hop a b, hop b a, hop c d', hop d' c]
          by_cases hmm : i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧ l ≠ 0
          · rcases hmm with ⟨hi0, hj0, hk0, hl0⟩
            refine ⟨1, (fun _ _ ↦ 1 / 2), (fun _ ↦ 1 / 2),
              (fun _ ↦ Sum.inl (.curvQuad i j k l)), (fun _ ↦ Pi.single 0 (1 : ℤ)),
              0, Fin.elim0, Fin.elim0,
              (fun _ ↦ Eventually.of_forall fun _ ↦ by norm_num),
              (fun r ↦ r.elim0), ?_⟩
            filter_upwards [Filter.eventually_ge_atTop
              (idcSwitchLevel base_renorm (Sum.inl (.curvQuad i j k l)))] with m hsw x U
            have hloop := curvQuadRaw_all256_cellRefl0_and_loopCombo
              (N := cube4 (N_lat m)) L.carrier.rep
            have hθ1 : tagThetaSign4D (.curvQuad i j k l) = 1 := by
              simp [tagThetaSign4D, hi0, hj0, hk0, hl0]
            have hsh_eq : ∀ y : Site4D (cube4 (N_lat m)),
                shiftSite4D y 0 =
                  y + idxSite (cube4 (N_lat m)) (Pi.single 0 (1 : ℤ)) := fun y ↦ by
              rw [shiftSite4D_eq_add_single]
              congr 1; funext ν
              by_cases hν : ν = 0
              · subst hν; simp [idxSite]
              · simp [idxSite, Pi.single_eq_of_ne hν]
            have hraw_mm : ∀ (y : Site4D (cube4 (N_lat m)))
                (W : Link4D (cube4 (N_lat m)) → G),
                (1 : ℝ) * latticeCurvQuadRaw L.carrier.rep i j k l
                    (cellRefl0 y) (reflLinkConfig0 W) =
                  latticeCurvQuadRaw L.carrier.rep i j k l
                    (y + idxSite (cube4 (N_lat m)) (Pi.single 0 (1 : ℤ))) W := by
              intro y W
              have hr := hloop.1 i j k l y W
              rw [hθ1] at hr
              rw [hr]
              unfold icnrCurvQuadAllReflRem
              simp only [hnot_deg, hi0, hj0, hk0, hl0, ↓reduceIte, hsh_eq]
              ring
            have hcs := centredShiftScale_shift_cellRefl0 hs_conj hs_inv 1 (β_sc m) 1
              (Or.inl rfl) (idxSite (cube4 (N_lat m)) (Pi.single 0 (1 : ℤ)))
              (latticeCurvQuadRaw L.carrier.rep i j k l) (hraw_shift m i j k l) hraw_mm x U
            rw [one_mul] at hcs
            simp only [Fin.sum_univ_one, Fin.sum_univ_zero, add_zero]
            unfold cellRefl0SymPartner
            have hθ_eq : fullThetaSign4D (Sum.inl (.curvQuad i j k l)) =
                tagThetaSign4D (.curvQuad i j k l) := hpkg.1 (.curvQuad i j k l)
            rw [hθ_eq, hθ1, one_mul, hcurv_eq m hsw x U,
              hcurv_eq m hsw (cellRefl0 x) (reflLinkConfig0 U),
              hcurv_eq m hsw (x + idxSite (cube4 (N_lat m)) (Pi.single 0 (1 : ℤ))) U, hcs]
            ring
          · -- Electric-magnetic subcase: exactly one of (i,j) or (k,l) contains 0
            have hem_extract : ∃ (sgn : ℝ) (j' k' l' : Fin 4),
                (sgn = 1 ∨ sgn = -1) ∧ j' ≠ 0 ∧ k' ≠ 0 ∧ l' ≠ 0 ∧
                tagThetaSign4D (.curvQuad i j k l) = -1 ∧
                ∀ {N : Fin 4 → ℕ} (y : Site4D N) (W : Link4D N → G),
                  icnrCurvQuadAllReflRem L.carrier.rep i j k l y W =
                    sgn * icnrCurvQuadCovDerivRem L.carrier.rep j' k' l' y W := by
              by_cases hi0 : i = 0
              · subst hi0
                have hj0 : j ≠ 0 := hij.symm
                have hkl0 : ¬ (k = 0 ∨ l = 0) := fun h ↦ hnot_ee ⟨Or.inl rfl, h⟩
                have hk0 : k ≠ 0 := fun h ↦ hkl0 (Or.inl h)
                have hl0 : l ≠ 0 := fun h ↦ hkl0 (Or.inr h)
                refine ⟨1, j, k, l, Or.inl rfl, hj0, hk0, hl0,
                  by simp [tagThetaSign4D, hj0, hk0, hl0], fun y W ↦ ?_⟩
                unfold icnrCurvQuadAllReflRem
                rw [ite_eq_right hnot_deg, ite_eq_left rfl, ite_eq_right hkl0]
                ring
              · by_cases hj0 : j = 0
                · subst hj0
                  have hkl0 : ¬ (k = 0 ∨ l = 0) := fun h ↦ hnot_ee ⟨Or.inr rfl, h⟩
                  have hk0 : k ≠ 0 := fun h ↦ hkl0 (Or.inl h)
                  have hl0 : l ≠ 0 := fun h ↦ hkl0 (Or.inr h)
                  refine ⟨-1, i, k, l, Or.inr rfl, hi0, hk0, hl0,
                    by simp [tagThetaSign4D, hi0, hk0, hl0], fun y W ↦ ?_⟩
                  unfold icnrCurvQuadAllReflRem
                  rw [ite_eq_right hnot_deg, ite_eq_right hi0, ite_eq_left rfl,
                    ite_eq_right hkl0]
                  ring
                · by_cases hk0 : k = 0
                  · subst hk0
                    have hl0 : l ≠ 0 := hkl.symm
                    refine ⟨1, l, i, j, Or.inl rfl, hl0, hi0, hj0,
                      by simp [tagThetaSign4D, hi0, hj0, hl0], fun y W ↦ ?_⟩
                    unfold icnrCurvQuadAllReflRem
                    rw [ite_eq_right hnot_deg, ite_eq_right hi0, ite_eq_right hj0,
                      ite_eq_left rfl]
                    ring
                  · have hl0 : l = 0 := by
                      by_contra hnl0
                      exact hmm ⟨hi0, hj0, hk0, hnl0⟩
                    subst hl0
                    refine ⟨-1, k, i, j, Or.inr rfl, hk0, hi0, hj0,
                      by simp [tagThetaSign4D, hi0, hj0, hk0], fun y W ↦ ?_⟩
                    unfold icnrCurvQuadAllReflRem
                    rw [ite_eq_right hnot_deg, ite_eq_right hi0, ite_eq_right hj0,
                      ite_eq_right hk0, ite_eq_left rfl]
                    ring
            rcases hem_extract with ⟨sgn, j', k', l', hsgn, hj0, hk0, hl0, hθm1, hrem_eq⟩
            let γ_em : FullChannelIdx4D := embedLoopPoly4D (emCovDerivHead j' k' l')
            refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
              1, (fun _ m ↦ (1 / 2 : ℝ) * sgn * a_lat m), (fun _ ↦ γ_em),
              (fun r ↦ r.elim0),
              (fun _ ↦ by simpa using hsp.2.2.2.const_mul ((1 / 2 : ℝ) * sgn)), ?_⟩
            filter_upwards [Filter.eventually_ge_atTop
                (idcSwitchLevel base_renorm (Sum.inl (.curvQuad i j k l))),
              Filter.eventually_ge_atTop (idcSwitchLevel base_renorm γ_em)]
              with m hsw_c hsw_em x U
            have ha_ne : a_lat m ≠ 0 := (hsp.1 m).ne'
            have hloop := curvQuadRaw_all256_cellRefl0_and_loopCombo
              (N := cube4 (N_lat m)) L.carrier.rep
            have hp_em_val : canonicalReflWiredPUV γ_em = 5 := by
              rw [canonicalReflWiredPUV_loop_ozpk]
              have hd1 : ozpkDecodeFigEightSpatial (emCovDerivHead j' k' l') = none := by
                simp [ozpkDecodeFigEightSpatial, emCovDerivHead, icnrPlaqSteps, icnrLollipopSteps]
              have hd2 : ozpkDecodeEmCovDerivSpatial (emCovDerivHead j' k' l') =
                  some (j', k', l') := by
                simp [ozpkDecodeEmCovDerivSpatial, emCovDerivHead, icnrPlaqSteps,
                  icnrLollipopSteps, hj0, hk0, hl0]
              rw [hd1, hd2]
            have hem_obs : ∀ (y : Site4D (cube4 (N_lat m)))
                (W : Link4D (cube4 (N_lat m)) → G),
                φ_sc γ_em m y W =
                  (a_lat m)⁻¹ ^ 5 * centredShiftScale F_sc.wilsonPlaq 1 (β_sc m)
                    (cube4 (N_lat m)) (icnrCurvQuadCovDerivRem L.carrier.rep j' k' l') y W := by
              intro y W
              have hcancel5 : a_lat m ^ 5 * (a_lat m)⁻¹ ^ 5 = 1 := by
                rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero 5 ha_ne)]
              have hmix_em : H_base.loopPolyMix (emCovDerivHead j' k' l') m =
                  emCovDerivMix j' k' l' := hwired.hem_mix j' k' l' hj0 hk0 hl0 m
              have hψ_em : ψ_sc γ_em m =
                  fun z V ↦ icnrCurvQuadCovDerivRem L.carrier.rep j' k' l' z V -
                    base_renorm.c_loopPoly (emCovDerivHead j' k' l') m := by
                funext z V
                dsimp only [ψ_sc]
                unfold idcRawField
                rw [ite_eq_left hsw_em, hmc_base]
                change a_lat m ^ canonicalReflWiredPUV γ_em *
                    (H_base.Z_loopPoly (emCovDerivHead j' k' l') m *
                      (closedLoopPolyCombo L.carrier.rep (emCovDerivHead j' k' l')
                        (H_base.loopPolyMix (emCovDerivHead j' k' l') m) z V -
                        base_renorm.c_loopPoly (emCovDerivHead j' k' l') m)) = _
                have hZ5 : H_base.Z_loopPoly (emCovDerivHead j' k' l') m = (a_lat m)⁻¹ ^ 5 := by
                  change (a_lat m)⁻¹ ^ canonicalReflWiredPUV γ_em = _
                  rw [hp_em_val]
                rw [hp_em_val, hZ5, hmix_em, (hloop.2.2.2.1 j' k' l').2.2.2.2]
                calc a_lat m ^ 5 * ((a_lat m)⁻¹ ^ 5 *
                      (icnrCurvQuadCovDerivRem L.carrier.rep j' k' l' z V -
                        base_renorm.c_loopPoly (emCovDerivHead j' k' l') m))
                    = (a_lat m ^ 5 * (a_lat m)⁻¹ ^ 5) *
                        (icnrCurvQuadCovDerivRem L.carrier.rep j' k' l' z V -
                          base_renorm.c_loopPoly (emCovDerivHead j' k' l') m) := by
                        ring
                  _ = _ := by rw [hcancel5, one_mul]
              have hrem_cont0 : Continuous
                  (icnrCurvQuadCovDerivRem L.carrier.rep j' k' l'
                    (0 : Site4D (cube4 (N_lat m)))) := by
                have hc_raw := (hraw_laws γ_em m).1 0
                change Continuous (ψ_sc γ_em m 0) at hc_raw
                rw [hψ_em] at hc_raw
                have hc_add : Continuous (fun V ↦
                    (icnrCurvQuadCovDerivRem L.carrier.rep j' k' l'
                      (0 : Site4D (cube4 (N_lat m))) V -
                      base_renorm.c_loopPoly (emCovDerivHead j' k' l') m) +
                      base_renorm.c_loopPoly (emCovDerivHead j' k' l') m) :=
                  hc_raw.add continuous_const
                have hid_add : (fun V : Link4D (cube4 (N_lat m)) → G ↦
                    (icnrCurvQuadCovDerivRem L.carrier.rep j' k' l' 0 V -
                      base_renorm.c_loopPoly (emCovDerivHead j' k' l') m) +
                      base_renorm.c_loopPoly (emCovDerivHead j' k' l') m) =
                    icnrCurvQuadCovDerivRem L.carrier.rep j' k' l' 0 := by
                  funext V; ring
                rwa [hid_add] at hc_add
              dsimp only [φ_sc]
              rw [hp_em_val, hψ_em]
              set c_em0 := base_renorm.c_loopPoly (emCovDerivHead j' k' l') m
              have hmean_sub : fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m))
                  (fun z V ↦ icnrCurvQuadCovDerivRem L.carrier.rep j' k' l' z V - c_em0) =
                  fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m))
                    (icnrCurvQuadCovDerivRem L.carrier.rep j' k' l') - c_em0 := by
                unfold fieldMean
                rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs_cont (β_sc m)
                  (cube4 (N_lat m)) hrem_cont0 continuous_const,
                  Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs_cont (β_sc m)
                    (cube4 (N_lat m))]
              unfold centredShiftScale aff
              rw [hmean_sub]; ring
            have hraw_c0 : Continuous
                (latticeCurvQuadRaw L.carrier.rep i j k l (0 : Site4D (cube4 (N_lat m)))) := by
              have hc1 := (hφ_sc_cont (Sum.inl (.curvQuad i j k l)) m 0)
              have hfn_eq : φ_sc (Sum.inl (.curvQuad i j k l)) m 0 =
                  fun W ↦ (a_lat m)⁻¹ ^ 4 * centredShiftScale F_sc.wilsonPlaq 1 (β_sc m)
                    (cube4 (N_lat m)) (latticeCurvQuadRaw L.carrier.rep i j k l) 0 W :=
                funext (hcurv_eq m hsw_c 0)
              rw [hfn_eq] at hc1
              have hc2 : Continuous (fun W ↦ a_lat m ^ 4 * ((a_lat m)⁻¹ ^ 4 *
                    centredShiftScale F_sc.wilsonPlaq 1 (β_sc m) (cube4 (N_lat m))
                      (latticeCurvQuadRaw L.carrier.rep i j k l) 0 W) +
                  fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m))
                    (latticeCurvQuadRaw L.carrier.rep i j k l)) :=
                (continuous_const.mul hc1).add continuous_const
              have hcancel4 : a_lat m ^ 4 * (a_lat m)⁻¹ ^ 4 = 1 := by
                rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero 4 ha_ne)]
              have hid : (fun W ↦ a_lat m ^ 4 * ((a_lat m)⁻¹ ^ 4 *
                    centredShiftScale F_sc.wilsonPlaq 1 (β_sc m) (cube4 (N_lat m))
                      (latticeCurvQuadRaw L.carrier.rep i j k l) 0 W) +
                  fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m))
                    (latticeCurvQuadRaw L.carrier.rep i j k l)) =
                  latticeCurvQuadRaw L.carrier.rep i j k l 0 := by
                funext W
                unfold centredShiftScale aff
                calc a_lat m ^ 4 * ((a_lat m)⁻¹ ^ 4 * (1 *
                      (latticeCurvQuadRaw L.carrier.rep i j k l 0 W -
                        fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m))
                          (latticeCurvQuadRaw L.carrier.rep i j k l)))) +
                    fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m))
                      (latticeCurvQuadRaw L.carrier.rep i j k l)
                    = (a_lat m ^ 4 * (a_lat m)⁻¹ ^ 4) *
                        (latticeCurvQuadRaw L.carrier.rep i j k l 0 W -
                          fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m))
                            (latticeCurvQuadRaw L.carrier.rep i j k l)) +
                        fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m))
                          (latticeCurvQuadRaw L.carrier.rep i j k l) := by ring
                  _ = _ := by rw [hcancel4, one_mul, sub_add_cancel]
              rwa [hid] at hc2
            have hrem_c0 : Continuous
                (fun W : Link4D (cube4 (N_lat m)) → G ↦
                  sgn * icnrCurvQuadCovDerivRem L.carrier.rep j' k' l' 0 W) := by
              have hc1 := hφ_sc_cont γ_em m 0
              have hfn_eq : φ_sc γ_em m 0 =
                  fun W ↦ (a_lat m)⁻¹ ^ 5 * centredShiftScale F_sc.wilsonPlaq 1 (β_sc m)
                    (cube4 (N_lat m)) (icnrCurvQuadCovDerivRem L.carrier.rep j' k' l') 0 W :=
                funext (hem_obs 0)
              rw [hfn_eq] at hc1
              have hcancel5 : a_lat m ^ 5 * (a_lat m)⁻¹ ^ 5 = 1 := by
                rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero 5 ha_ne)]
              have hc2 : Continuous (fun W ↦ a_lat m ^ 5 * ((a_lat m)⁻¹ ^ 5 *
                    centredShiftScale F_sc.wilsonPlaq 1 (β_sc m) (cube4 (N_lat m))
                      (icnrCurvQuadCovDerivRem L.carrier.rep j' k' l') 0 W) +
                  fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m))
                    (icnrCurvQuadCovDerivRem L.carrier.rep j' k' l')) :=
                (continuous_const.mul hc1).add continuous_const
              have hid : (fun W ↦ a_lat m ^ 5 * ((a_lat m)⁻¹ ^ 5 *
                    centredShiftScale F_sc.wilsonPlaq 1 (β_sc m) (cube4 (N_lat m))
                      (icnrCurvQuadCovDerivRem L.carrier.rep j' k' l') 0 W) +
                  fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m))
                    (icnrCurvQuadCovDerivRem L.carrier.rep j' k' l')) =
                  icnrCurvQuadCovDerivRem L.carrier.rep j' k' l' 0 := by
                funext W
                unfold centredShiftScale aff
                calc a_lat m ^ 5 * ((a_lat m)⁻¹ ^ 5 * (1 *
                      (icnrCurvQuadCovDerivRem L.carrier.rep j' k' l' 0 W -
                        fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m))
                          (icnrCurvQuadCovDerivRem L.carrier.rep j' k' l')))) +
                    fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m))
                      (icnrCurvQuadCovDerivRem L.carrier.rep j' k' l')
                    = (a_lat m ^ 5 * (a_lat m)⁻¹ ^ 5) *
                        (icnrCurvQuadCovDerivRem L.carrier.rep j' k' l' 0 W -
                          fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m))
                            (icnrCurvQuadCovDerivRem L.carrier.rep j' k' l')) +
                        fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m))
                          (icnrCurvQuadCovDerivRem L.carrier.rep j' k' l') := by ring
                  _ = _ := by rw [hcancel5, one_mul, sub_add_cancel]
              rw [hid] at hc2
              exact continuous_const.mul hc2
            have hrem_shift : ∀ (y v : Site4D (cube4 (N_lat m)))
                (W : Link4D (cube4 (N_lat m)) → G),
                sgn * icnrCurvQuadCovDerivRem L.carrier.rep j' k' l' (y + v) (shiftConfig v W) =
                  sgn * icnrCurvQuadCovDerivRem L.carrier.rep j' k' l' y W := by
              intro y v W
              congr 1
              rw [← (hloop.2.2.2.1 j' k' l').2.2.2.2, ← (hloop.2.2.2.1 j' k' l').2.2.2.2,
                ← hwired.hem_mix j' k' l' hj0 hk0 hl0 m]
              exact icnrInrCombo_shift_ozpk L.carrier F_faith.rep H_base
                (Sum.inr (Sum.inl (emCovDerivHead j' k' l'))) m y v W
            have hrel_em : ∀ (y : Site4D (cube4 (N_lat m)))
                (W : Link4D (cube4 (N_lat m)) → G),
                (-1 : ℝ) * latticeCurvQuadRaw L.carrier.rep i j k l
                    (cellRefl0 y) (reflLinkConfig0 W) =
                  latticeCurvQuadRaw L.carrier.rep i j k l (y + 0) W +
                    sgn * icnrCurvQuadCovDerivRem L.carrier.rep j' k' l' y W := by
              intro y W
              rw [add_zero]
              have hr := hloop.1 i j k l y W
              rw [hθm1, hrem_eq] at hr
              exact hr
            have hcs_em := centredShiftScale_cellRefl0_of_shift_add_rem hs_cont hs_conj hs_inv
              1 (β_sc m) (-1) 0 (latticeCurvQuadRaw L.carrier.rep i j k l)
              (fun y W ↦ sgn * icnrCurvQuadCovDerivRem L.carrier.rep j' k' l' y W)
              hraw_c0 hrem_c0 (hraw_shift m i j k l) hrem_shift hrel_em x U
            rw [add_zero] at hcs_em
            have hcs_sgn : centredShiftScale F_sc.wilsonPlaq 1 (β_sc m) (cube4 (N_lat m))
                (fun y W ↦ sgn * icnrCurvQuadCovDerivRem L.carrier.rep j' k' l' y W) x U =
                sgn * centredShiftScale F_sc.wilsonPlaq 1 (β_sc m) (cube4 (N_lat m))
                  (icnrCurvQuadCovDerivRem L.carrier.rep j' k' l') x U := by
              unfold centredShiftScale aff fieldMean
              rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul]
              ring
            rw [hcs_sgn] at hcs_em
            simp only [Fin.sum_univ_zero, Fin.sum_univ_one, zero_add]
            unfold cellRefl0SymPartner
            have hθ_eq : fullThetaSign4D (Sum.inl (.curvQuad i j k l)) =
                tagThetaSign4D (.curvQuad i j k l) := hpkg.1 (.curvQuad i j k l)
            rw [hθ_eq, hθm1, hcurv_eq m hsw_c x U,
              hcurv_eq m hsw_c (cellRefl0 x) (reflLinkConfig0 U), hem_obs x U]
            have ha_pow : a_lat m * (a_lat m)⁻¹ ^ 5 = (a_lat m)⁻¹ ^ 4 := by
              have h5 : (a_lat m)⁻¹ ^ 5 = (a_lat m)⁻¹ * (a_lat m)⁻¹ ^ 4 := by ring
              rw [h5, ← mul_assoc, mul_inv_cancel₀ ha_ne, one_mul]
            calc (1 / 2 : ℝ) * ((a_lat m)⁻¹ ^ 4 *
                    centredShiftScale F_sc.wilsonPlaq 1 (β_sc m) (cube4 (N_lat m))
                      (latticeCurvQuadRaw L.carrier.rep i j k l) x U +
                  (-1 : ℝ) * ((a_lat m)⁻¹ ^ 4 *
                    centredShiftScale F_sc.wilsonPlaq 1 (β_sc m) (cube4 (N_lat m))
                      (latticeCurvQuadRaw L.carrier.rep i j k l) (cellRefl0 x)
                      (reflLinkConfig0 U))) -
                (a_lat m)⁻¹ ^ 4 *
                  centredShiftScale F_sc.wilsonPlaq 1 (β_sc m) (cube4 (N_lat m))
                    (latticeCurvQuadRaw L.carrier.rep i j k l) x U
                = (1 / 2 : ℝ) * (a_lat m)⁻¹ ^ 4 *
                    ((-1 : ℝ) * centredShiftScale F_sc.wilsonPlaq 1 (β_sc m) (cube4 (N_lat m))
                        (latticeCurvQuadRaw L.carrier.rep i j k l) (cellRefl0 x)
                        (reflLinkConfig0 U) -
                      centredShiftScale F_sc.wilsonPlaq 1 (β_sc m) (cube4 (N_lat m))
                        (latticeCurvQuadRaw L.carrier.rep i j k l) x U) := by ring
              _ = (1 / 2 : ℝ) * (a_lat m)⁻¹ ^ 4 *
                    (sgn * centredShiftScale F_sc.wilsonPlaq 1 (β_sc m) (cube4 (N_lat m))
                      (icnrCurvQuadCovDerivRem L.carrier.rep j' k' l') x U) := by
                    rw [hcs_em]; ring
              _ = (1 / 2 : ℝ) * sgn * (a_lat m * (a_lat m)⁻¹ ^ 5) *
                    centredShiftScale F_sc.wilsonPlaq 1 (β_sc m) (cube4 (N_lat m))
                      (icnrCurvQuadCovDerivRem L.carrier.rep j' k' l') x U := by
                    rw [ha_pow]; ring
              _ = _ := by ring
    · -- Non-tag Sum.inr s where ¬ IsZeroShiftReflChannel4D (Sum.inr s):
      obtain ⟨v_inr, hvinr⟩ := hwired.hinr_shift_refl
      refine ⟨1, (fun _ _ ↦ 1 / 2), (fun _ ↦ 1 / 2), (fun _ ↦ Sum.inr s), (fun _ ↦ v_inr s),
        0, Fin.elim0, Fin.elim0,
        (fun _ ↦ Eventually.of_forall fun _ ↦ by norm_num),
        (fun r ↦ r.elim0), ?_⟩
      filter_upwards [Filter.eventually_ge_atTop (idcSwitchLevel base_renorm (Sum.inr s)),
        hvinr s] with m hm_sw hm_refl x U
      have ha_ne : a_lat m ≠ 0 := (hsp.1 m).ne'
      have hinr_eq : ∀ (y : Site4D (cube4 (N_lat m))) (W : Link4D (cube4 (N_lat m)) → G),
          φ_sc (Sum.inr s) m y W =
            (match s with
             | Sum.inl w => H_base.Z_poly w m
             | Sum.inr (Sum.inl p) => H_base.Z_loopPoly p m
             | Sum.inr (Sum.inr p) => H_base.Z_auxLoop p m) *
            centredShiftScale F_sc.wilsonPlaq 1 (β_sc m) (cube4 (N_lat m))
              (icnrInrCombo L.carrier F_faith.rep H_base s m) y W := by
        intro y W
        have hcancel : (1 * (a_lat m)⁻¹ ^ canonicalReflWiredPUV (Sum.inr s)) *
            (a_lat m ^ canonicalReflWiredPUV (Sum.inr s)) = 1 := by
          rw [one_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ ha_ne)]
        let Z_s : ℝ := match s with
          | Sum.inl w => H_base.Z_poly w m
          | Sum.inr (Sum.inl p) => H_base.Z_loopPoly p m
          | Sum.inr (Sum.inr p) => H_base.Z_auxLoop p m
        let c_s : ℝ := match s with
          | Sum.inl w => base_renorm.c_poly w m
          | Sum.inr (Sum.inl p) => base_renorm.c_loopPoly p m
          | Sum.inr (Sum.inr p) => base_renorm.c_auxLoop p m
        have hψ_s : ψ_sc (Sum.inr s) m =
            fun z V ↦ (a_lat m ^ canonicalReflWiredPUV (Sum.inr s) * Z_s) *
              (icnrInrCombo L.carrier F_faith.rep H_base s m z V - c_s) := by
          funext z V
          dsimp only [ψ_sc, Z_s, c_s]
          unfold idcRawField
          rw [ite_eq_left hm_sw, hmc_base]
          have hZp : base_renorm.Z_poly = H_base.Z_poly := rfl
          have hMp : base_renorm.polyMix = H_base.polyMix := rfl
          have hZl : base_renorm.Z_loopPoly = H_base.Z_loopPoly := rfl
          have hMl : base_renorm.loopPolyMix = H_base.loopPolyMix := rfl
          have hZa : base_renorm.Z_auxLoop = H_base.Z_auxLoop := rfl
          have hMa : base_renorm.auxLoopMix = H_base.auxLoopMix := rfl
          rcases s with w | (p | p)
          · simp only [latticeChannelObs4D, icnrInrCombo]; rw [hZp, hMp]; ring
          · simp only [latticeChannelObs4D, icnrInrCombo]; rw [hZl, hMl]; ring
          · simp only [latticeChannelObs4D, icnrInrCombo]; rw [hZa, hMa]; ring
        have hZ_s_ne : a_lat m ^ canonicalReflWiredPUV (Sum.inr s) * Z_s ≠ 0 := by
          have hp_pos : 0 < a_lat m ^ canonicalReflWiredPUV (Sum.inr s) := pow_pos (hsp.1 m) _
          have hZs_pos : 0 < Z_s := by
            rcases s with w | (p | p)
            · exact H_base.hZ_poly_pos w m
            · exact H_base.hZ_loopPoly_pos p m
            · exact H_base.hZ_auxLoop_pos p m
          exact (mul_pos hp_pos hZs_pos).ne'
        have hcomb_cont0 : Continuous
            (icnrInrCombo L.carrier F_faith.rep H_base s m (0 : Site4D (cube4 (N_lat m)))) := by
          have hc_raw := (hraw_laws (Sum.inr s) m).1 0
          change Continuous (ψ_sc (Sum.inr s) m 0) at hc_raw
          rw [hψ_s] at hc_raw
          have hc2 : Continuous (fun V : Link4D (cube4 (N_lat m)) → G ↦
              (a_lat m ^ canonicalReflWiredPUV (Sum.inr s) * Z_s)⁻¹ *
                ((a_lat m ^ canonicalReflWiredPUV (Sum.inr s) * Z_s) *
                  (icnrInrCombo L.carrier F_faith.rep H_base s m
                    (0 : Site4D (cube4 (N_lat m))) V - c_s)) + c_s) :=
            (continuous_const.mul hc_raw).add continuous_const
          have hid : (fun V : Link4D (cube4 (N_lat m)) → G ↦
              (a_lat m ^ canonicalReflWiredPUV (Sum.inr s) * Z_s)⁻¹ *
                ((a_lat m ^ canonicalReflWiredPUV (Sum.inr s) * Z_s) *
                  (icnrInrCombo L.carrier F_faith.rep H_base s m
                    (0 : Site4D (cube4 (N_lat m))) V - c_s)) + c_s) =
              icnrInrCombo L.carrier F_faith.rep H_base s m 0 := by
            funext V
            rw [← mul_assoc, inv_mul_cancel₀ hZ_s_ne, one_mul, sub_add_cancel]
          rwa [hid] at hc2
        dsimp only [φ_sc]
        rw [hψ_s]
        have hmean_aff : fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m))
            (fun z V ↦ (a_lat m ^ canonicalReflWiredPUV (Sum.inr s) * Z_s) *
              (icnrInrCombo L.carrier F_faith.rep H_base s m z V - c_s)) =
            (a_lat m ^ canonicalReflWiredPUV (Sum.inr s) * Z_s) *
              (fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m))
                (icnrInrCombo L.carrier F_faith.rep H_base s m) - c_s) := by
          unfold fieldMean
          rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
            Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs_cont (β_sc m)
              (cube4 (N_lat m)) hcomb_cont0 continuous_const,
            Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs_cont (β_sc m)
              (cube4 (N_lat m))]
        unfold centredShiftScale aff
        rw [hmean_aff]
        dsimp only [Z_s]
        calc (1 * (a_lat m)⁻¹ ^ canonicalReflWiredPUV (Sum.inr s)) *
              ((a_lat m ^ canonicalReflWiredPUV (Sum.inr s) * Z_s) *
                (icnrInrCombo L.carrier F_faith.rep H_base s m y W - c_s) -
              (a_lat m ^ canonicalReflWiredPUV (Sum.inr s) * Z_s) *
                (fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m))
                  (icnrInrCombo L.carrier F_faith.rep H_base s m) - c_s))
            = ((1 * (a_lat m)⁻¹ ^ canonicalReflWiredPUV (Sum.inr s)) *
                (a_lat m ^ canonicalReflWiredPUV (Sum.inr s))) * Z_s *
                (1 * (icnrInrCombo L.carrier F_faith.rep H_base s m y W -
                  fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m))
                    (icnrInrCombo L.carrier F_faith.rep H_base s m))) := by ring
          _ = _ := by rw [hcancel, one_mul]; rcases s with w | (p | p) <;> rfl
      have hcs_sh := centredShiftScale_shift_cellRefl0 hs_conj hs_inv 1 (β_sc m)
        (fullThetaSign4D (Sum.inr s)) (hpkg.2.1 (Sum.inr s))
        (idxSite (cube4 (N_lat m)) (v_inr s))
        (icnrInrCombo L.carrier F_faith.rep H_base s m)
        (icnrInrCombo_shift_ozpk L.carrier F_faith.rep H_base s m) hm_refl x U
      simp only [Fin.sum_univ_one, Fin.sum_univ_zero, add_zero]
      unfold cellRefl0SymPartner
      rw [hinr_eq x U, hinr_eq (cellRefl0 x) (reflLinkConfig0 U),
        hinr_eq (x + idxSite (cube4 (N_lat m)) (v_inr s)) U]
      rcases s with w | (p | p)
      · dsimp only; linear_combination (1 / 2 : ℝ) * H_base.Z_poly w m * hcs_sh
      · dsimp only; linear_combination (1 / 2 : ℝ) * H_base.Z_loopPoly p m * hcs_sh
      · dsimp only; linear_combination (1 / 2 : ℝ) * H_base.Z_auxLoop p m * hcs_sh

/-- **`OZPK3c` (`layer3BClusterFree_of_remaining13DynamicClauses`):**
    Pure conjunction-eliminating reduction of `Layer3BIdentityCoverClusterFreeHyp`
    (`IdentityCoverClusterDischarge4D:372–731`): given `0 < ℓ_conf`, `Tendsto K atTop atTop`, and
    `F_sc.wilsonPlaq = L.carrier.wilsonPlaq`, **discharges `33` of the `46` conjuncts** (`#1`
    Kind 1; `#2–#5` Kind 2; `#10–#12` Kind 3 `B_raw` bounds; `#14–#16` **all of Kind 5**; `#17–#38`
    **all `22` conjuncts of Kind 6**), taking **only** the remaining `13` dynamical conjuncts
    (`#6–#9` + `#13` full-measure collar, `#39` `hrot_sc_mc`, `#40` Ward, `#41–#42` floors, `#43`
    limit block, `#44–#46` short-distance OPE) **word for word with zero new clause and zero
    strengthening**. -/
theorem layer3BClusterFree_of_remaining13DynamicClauses
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (ν₀ : ℕ → ℕ) {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (γ_lf M_mgf r_UV : ℝ)
    (L_weib : FullChannelIdx4D → ℕ) (c_weib : FullChannelIdx4D → ℝ)
    (R_0mp t_0mp v_0mp : ℝ) (f_0mp : SchwartzMap Spacetime4 ℂ)
    (R_st t_st v_st : ℝ) (f_st : SchwartzMap Spacetime4 ℂ)
    (q_norm : ℕ) (r_base : ℝ)
    (E_ope : OPERemainderExponent4D)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ)
    (C_ope : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → ℝ)
    (hrem13 :
      letI : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let base_renorm := hypercubicBaseRenorm4D L F_faith hℓ M₁ β_cross δβ K
      let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) base_renorm
      let p_uv := canonicalReflWiredPUV
      let c_amp : FullChannelIdx4D → ℝ := fun _ ↦ 1
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
      let θ_sign := fullThetaSign4D
      let SectorIdx := FullSectorIdx4D
      let secDim := fullSecDim4D
      let basisChan := fullBasisChan4D
      let D_so4 := fullDso4
      0 < γ_lf ∧ 1 ≤ M_mgf ∧ 0 < r_UV ∧
      (∀ α : FullChannelIdx4D, 0 ≤ c_weib α) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
        0 < δ → δ ≤ r_UV →
        ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let R_m := uvAnnulusRadius δ a_m
          ∀ σ : Fin n → Site4D (cube4 M_m),
            (∀ i j : Fin n, i ≠ j → δ / 3 ≤ a_m * (torusInfDist M_m (σ i) (σ j) : ℝ)) →
            ∃ (G_joint : Set (Link4D (cube4 M_m) → G))
              (Y : Fin n → (Link4D (cube4 M_m) → G) → ℝ),
              MeasurableSet G_joint ∧
              (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
              (∀ i : Fin n, ∀ U ∈ G_joint,
                |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m
                    (ψ_sc (αs i) m) (σ i) U| ≤
                  c_weib (αs i) * ((R_m : ℝ)⁻¹) ^ (p_uv (αs i)) *
                    (Y i U) ^ (L_weib (αs i))) ∧
              Integrable
                (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                  G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
                (linkHaar4D G (cube4 M_m)) ∧
              ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤ M_mgf ^ n ∧
              ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
                C_lf_joint * Real.exp (-(γ_lf * (R_m : ℝ)))) ∧
      (∀ (n : ℕ) (us : Fin n → Σ s : SectorIdx, Fin (secDim s))
        (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
        Tendsto (fun m : ℕ ↦
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
              (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                (c_amp (basisChan (us i)) * a_m⁻¹ ^ (p_uv (basisChan (us i))))
                (β_sc m) (cube4 M_m) (ψ_sc (basisChan (us i)) m))
              (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
            ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
              ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
                latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
                  (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                    (c_amp (basisChan ⟨(us i).1, js i⟩) *
                      a_m⁻¹ ^ (p_uv (basisChan ⟨(us i).1, js i⟩)))
                    (β_sc m) (cube4 M_m) (ψ_sc (basisChan ⟨(us i).1, js i⟩) m)) F.1)
          atTop (𝓝 0)) ∧
      (∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D) (i₀ : Fin (m_ord + 1))
        (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
        Tendsto (fun m : ℕ ↦
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let β_m := twoLoopBetaSchedule G L β_cross δβ m
          latticeMixedSchwinger L.carrier.wilsonPlaq β_m (cube4 M_m) a_m (m_ord + 1)
            (Function.update
              (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun r ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
                  (twoLoopBetaSchedule G L β_cross δβ r)
                  (cube4 (twoLoopTorusSide M₁ K r))) P_ctr (ξ₀ j) m) i₀
              (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun r ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
                  (twoLoopBetaSchedule G L β_cross δβ r)
                  (cube4 (twoLoopTorusSide M₁ K r))) P_ctr a_m m ν_dir)) G_s.1)
          atTop (𝓝 0)) ∧
      (∃ (hR_0mp : 0 < R_0mp) (ht_0mp : 0 < t_0mp), 0 < v_0mp ∧
        ∃ (hf_0mp_bdd : ∀ v : Spacetime4, f_0mp v ≠ 0 → euclidNormSq4 v ≤ R_0mp ^ 2)
          (hf_0mp_pos : ∀ v : Spacetime4, f_0mp v ≠ 0 → t_0mp ≤ v 0),
          ∀ᶠ m : ℕ in atTop,
            let M_m := twoLoopTorusSide M₁ K m
            let a_m := twoLoopSpacing ℓ_conf M₁ m
            let φ_m := centredShiftScale F_sc.wilsonPlaq
              (c_amp (embedTag4D .pseudoscalar0mp) *
                a_m⁻¹ ^ (p_uv (embedTag4D .pseudoscalar0mp)))
              (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D .pseudoscalar0mp) m)
            v_0mp ≤ θ_sign (embedTag4D .pseudoscalar0mp) *
              (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_m, φ_m]
                (reflPairOffDiag R_0mp hR_0mp t_0mp ht_0mp f_0mp
                  hf_0mp_bdd hf_0mp_pos).1).re) ∧
      (∃ (hR_st : 0 < R_st) (ht_st : 0 < t_st), 0 < v_st ∧
        ∃ (hf_st_bdd : ∀ v : Spacetime4, f_st v ≠ 0 → euclidNormSq4 v ≤ R_st ^ 2)
          (hf_st_pos : ∀ v : Spacetime4, f_st v ≠ 0 → t_st ≤ v 0),
          ∀ᶠ m : ℕ in atTop,
            let M_m := twoLoopTorusSide M₁ K m
            let a_m := twoLoopSpacing ℓ_conf M₁ m
            let φ_m := centredShiftScale F_sc.wilsonPlaq
              (c_amp (embedTag4D (.stress2pp 0 1)) *
                a_m⁻¹ ^ (p_uv (embedTag4D (.stress2pp 0 1))))
              (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.stress2pp 0 1)) m)
            v_st ≤ θ_sign (embedTag4D (.stress2pp 0 1)) *
              (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_m, φ_m]
                (reflPairOffDiag R_st hR_st t_st ht_st f_st
                  hf_st_bdd hf_st_pos).1).re) ∧
      (∀ (μ : ℕ → ℕ), StrictMono μ →
        ∀ (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
          IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K P_ctr
            (fun k : ℕ ↦ ν₀ (μ k)) S_mix →
        ∀ (sys : MCTensorSO4System S S_mix θ_sign)
          (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
            (F_s : OffDiagSchwartzSubmodule n),
            S_mix n αs (offDiagO4N n thetaMat4D F_s) =
              ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s),
          let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
            (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
            (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
          let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
          let ch := mcGNSChannelState W_sys hpos_sys
          let Ω_f := mcGNSVacuum W_sys hpos_sys
          let ms := mcGNSState W_sys hpos_sys
          (∃ (i j k l : Fin 4) (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
            (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
            ⟪Ω_f, ch (embedTag4D (.curvQuad i j k l)) f⟫_ℂ = 0 ∧
            ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
              ch (embedTag4D (.curvQuad i j k l)) f ≠
                c₀ • ch (embedTag4D .scalar0pp) f +
                  c₁ • ch (embedTag4D .pseudoscalar0mp) f +
                  ∑ μ : Fin 4, ∑ ν_idx : Fin 4,
                    c₂ μ ν_idx • ch (embedTag4D (.stress2pp μ ν_idx)) f) ∧
          (∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
            ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
              (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
              ⟪Ω_f, ch (embedPoly4D w) f⟫_ℂ = 0 ∧ ch (embedPoly4D w) f ≠ 0) ∧
          (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
            ∀ f : SchwartzMap Spacetime4 ℂ,
              (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
                q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
                  (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
              ‖ch (embedLoopPoly4D p) f - ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ • Ω_f‖ ≤ 1) ∧
          (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
            ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
              (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
              (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
                q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
                  (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
              ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
              (1 / 2 : ℝ) ≤ ‖ch (embedLoopPoly4D p) f‖) ∧
          (∀ D : ℕ,
            ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
              (f : Fin D → SchwartzMap Spacetime4 ℂ),
              (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
              (∀ i : Fin D, IsNontrivialClosedLoopPoly4D L.carrier.rep (p i)) ∧
              (∀ i : Fin D,
                D ≤ fullChanDim4D (embedPoly4D (w i)) ∧
                  D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
              (∀ i : Fin D, ⟪Ω_f, ch (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
              LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i))) ∧
              LinearIndependent ℂ (fun i : Fin D ↦ ch (embedLoopPoly4D (p i))) ∧
              LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i)) (f i))) ∧
          (∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
            {R₀ : ℝ} (hR₀ : 0 < R₀)
            (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
            (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
            (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
            (ν_dir : Fin 4),
            let F_r := schwartzProdOfCpt r R₀ f hR₀ hf
            let G_s := schwartzProdOfCpt s R₀ g hR₀ hg
            Tendsto (fun R_idx : ℕ ↦
              ⟪ms r αs F_r, ms (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
                (schwartzCons (canonicalSpatialCutoffSeq R_idx) G_s)⟫_ℂ)
              atTop
              (𝓝 ⟪ms r αs F_r, Complex.I • ms s βs
                (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir) G_s)⟫_ℂ))) ∧
      0 < r_base ∧
      (∀ (a b : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
        0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
        ‖wilsonC a b K_ord k z‖ ≤
          ampBound a b K_ord k *
            (euclidNorm4 z) ^
              ((fullChanDim4D (opeBasis a b K_ord k) : ℝ) -
                (fullChanDim4D (embedTag4D a) : ℝ) -
                (fullChanDim4D (embedTag4D b) : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k)) ∧
      (∀ (a b : CurvatureChannelTag4D) (K_ord n : ℕ) (γs : Fin n → FullChannelIdx4D)
        (x₀ z : Spacetime4) (δ_spec ρ R_pkt : ℝ),
        0 < δ_spec → 0 < R_pkt →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
        ∃ ε_ope : ℕ → ℝ, Tendsto ε_ope atTop (𝓝 0) ∧ ∀ᶠ m_idx : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m_idx
          let a_m := twoLoopSpacing ℓ_conf M₁ m_idx
          let φ_m : FullChannelIdx4D → Site4D (cube4 M_m) → (Link4D (cube4 M_m) → G) → ℝ :=
            fun α ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp α * a_m⁻¹ ^ (p_uv α)) (β_sc m_idx) (cube4 M_m) (ψ_sc α m_idx)
          let cid_m : Spacetime4 → ℂ :=
            if a = .scalar0pp ∧ b = .scalar0pp then
              fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
            else offScalarIdentityC a b
          ∀ x : SpacetimeN (n + 2),
            x ∈ offDiagShell4D (n + 2) (euclidNorm4 z / 2) →
            x ∈ ballN (n + 2) R_pkt →
            x ∈ ballN (n + 2) ((M_m : ℝ) * a_m / 4) →
            euclidNormSq4 (x 0 - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            euclidNormSq4 (x 1 - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            (∀ j : Fin n, δ_spec ^ 2 ≤ euclidNormSq4 (x j.succ.succ - x₀)) →
            (∀ i j : Fin n, i ≠ j →
              δ_spec ^ 2 ≤ euclidNormSq4 (x i.succ.succ - x j.succ.succ)) →
            ‖((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m (n + 2)
                  (fun i ↦ φ_m ((Fin.cons (embedTag4D a)
                    (Fin.cons (embedTag4D b) γs) : Fin (n + 2) → FullChannelIdx4D) i))
                  x : ℝ) : ℂ) -
              (cid_m z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m n
                    (fun j ↦ φ_m (γs j)) (fun j ↦ x j.succ.succ) : ℝ) : ℂ) +
                ∑ k_idx : Fin K_ord, wilsonC a b K_ord k_idx z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m (n + 1)
                    (fun i ↦ φ_m ((Fin.cons (opeBasis a b K_ord k_idx) γs :
                      Fin (n + 1) → FullChannelIdx4D) i))
                    (Fin.cons (x 0 - (1 / 2 : ℝ) • z)
                      (fun j ↦ x j.succ.succ)) : ℝ) : ℂ))‖ ≤
              max 0 (C_ope a b K_ord n γs x₀ δ_spec) * (euclidNorm4 z) ^ (E_ope.M K_ord) +
                |ε_ope m_idx|)) :
    Layer3BIdentityCoverClusterFreeHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal := by
  obtain ⟨_, _, _, h1, h2, h3, h4, h5, h10, h11, h12⟩ :=
    hypercubicReflWiredTower4D_signedPerm384_and_outright_kinds123 L F_faith hℓ M₁ β_cross δβ K
  obtain ⟨h14, h15, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30,
    h31, h32, h33, h34, h35, h36, h37, h38⟩ :=
    outright_zeroPremise_kind5_signs_and_all22_kind6_sectorLaws
  rcases hrem13 with ⟨h6, h7, h8, h9, h13, h39, h40, h41, h42, h43, h44, h45, h46⟩
  have h16 := hrefl_sc_asymp_all46_of_fullMeasureCollar_clause13 F_sc L F_faith hplaq
    hℓ h6 h7 h8 M₁ β_cross δβ β_sc K hK_top L_weib c_weib h9 h13
  exact ⟨hypercubicBaseRenorm4D L F_faith hℓ M₁ β_cross δβ K, 1, γ_lf, M_mgf, r_UV,
    L_weib, canonicalReflWiredPUV, c_weib,
    hypercubicRawBound4D L F_faith hℓ M₁ β_cross δβ K, fullThetaSign4D,
    FullSectorIdx4D, fullSecDim4D, fullBasisChan4D,
    .scalar, idxZero1, .pseudo, idxZero1, .stress, equivStress16, .curv, equivCurv256,
    fullBijectiveToBasis, fullDso4, fullMcso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, r_base,
    E_ope, opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, h19, h20, h21, h22, h23, h24,
    fun m α x U ↦ h25 L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
      (fun j ↦ rescaledCubeField L.carrier
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
        (twoLoopBetaSchedule G L β_cross δβ j)
        (cube4 (twoLoopTorusSide M₁ K j))) _ m α x U,
    h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38,
    h39, h40, h41, h42, h43, h44, h45, h46⟩

end

end Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
