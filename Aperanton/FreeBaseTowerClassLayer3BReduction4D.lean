/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D

/-!
# Free-Base-Tower Class Reduction of the 46-Clause Layer-3B Bundle and Tuned Witness Inhabitation
  (`Aperanton.FreeBaseTowerClassLayer3BReduction4D`, `FBTC1`–`FBTC3`)

Staked strictly prior to authoring in `STDLIB/build/aperanton/gate2_agy_20261206/STAKES.md` §27
(`2026-12-07 12:55 EST`, `HEAD = 6a2acd9a36`), answering Section 15 (lines 387–398, *"THE FORM
THAT IS A STEP"*) of `STDLIB/build/aperanton/exothen2/unify/agy/HANDOFF_TO_f0b73852.md` and the
audit `STDLIB/build/aperanton/exothen2/unify/agy/desk/LAYER3B_FIXED_TOWER_AUDIT_2026-12-07.md`
for `Layer3BIdentityCoverClusterFreeHyp` (`Aperanton.IdentityCoverClusterDischarge4D:372–731`).

**`(UNB)` is NOT PROVED. `(A)` is NOT PROVED. `hoffB` is NOT PROVED.**

## What this file proves

1. **`FBTC1` (`kroneckerBijectiveBasisEquiv`, `kroneckerBijectiveToBasis`,
   `outright_kind5_signs_and_all22_kind6_of_kroneckerEquiv`, `freeBaseRenorm4D`,
   `freeBaseRawBound4D`, `freeBaseTower_outright_kinds123`,
   `hrefl_sc_asymp_freeBaseTower_of_fullMeasureCollar_clause13`):**
   - Generalizes Root 843 (`OZPK1a`) from scalar-only non-tag sectors (`nonTagRankZero`) to
     **every** Kronecker tensor-rank partition `(Higher : Type, higherRank : Higher -> Nat,
     higherEquiv : (Sigma h : Higher, Fin (4 ^ higherRank h)) ≃ NonTagSummand4D)`, proving Kind-5
     signs (`#14-#15`) and **all `22` clauses of Kind 6 (`#17-#38`)** outright with zero analytic
     premise while allowing non-tag channels to carry arbitrary `SO(4)` tensor ranks
     `higherRank h >= 0`;
   - Proves **Kind 1 (`#1`)**, **Kind 2 (`#2-#5`)**, and **Kind 3 raw-field bounds (`#10-#12`)**
     outright across **every** free base tower `b : CurvatureRenormTower4D` satisfying
     `HasPolyBoundedRenormMultipliers4D (L.carrier.wilsonPlaq 1) L.repDim d_F
     (twoLoopSpacing ell_conf M_1) b` and `Tendsto b.Z_trace_mix atTop (nhds z_tr)` (`z_tr != 0`),
     and **every** free UV exponent map `p_uv : FullChannelIdx4D -> Nat`;
   - Proves **Kind 5 (`#16`, `hrefl_sc_asymp`)** across **all `46`-bundle channel tuples** for
     **every** free `(b, z_tr, p_uv, Higher, higherRank, higherEmbed)` satisfying
     `IsReflWiredRenormPackage4D L.carrier F_faith.rep M_1 K (twoLoopSpacing ell_conf M_1) b p_uv
     higherEmbed`, directly from `#6-#9` + `#13` (full-measure separated-annulus Weibull collar,
     naming no `ballCondExpect` and no exterior `W`).

2. **`FBTC2` (`layer3BClusterFree_of_freeBaseTower_freePUV_and_kroneckerEquiv`,
   `layer3BClusterFree_of_freeBaseTowerClass_and_remaining13DynamicClauses`):**
   - Formalizes `HANDOFF_TO_f0b73852.md` §15 lines 387-398 verbatim: for **every** free base
     tower `b : CurvatureRenormTower4D`, **every** free `z_tr != 0`, **every** free
     `p_uv : FullChannelIdx4D -> Nat`, and **every** Kronecker tensor-rank equivalence
     `higherEquiv` (plus the rank-zero corollary at `fullBijectiveBasisEquiv`) satisfying the three
     laws `HasPolyBoundedRenormMultipliers4D`, `IsReflWiredRenormPackage4D`, and
     `Tendsto b.Z_trace_mix atTop (nhds z_tr)`, the `13` remaining dynamical conjuncts
     (`#6-#9, #13, #39-#46`) at `riemLoopCenteredRenormTower4D ... b` imply
     `Layer3BIdentityCoverClusterFreeHyp` with **zero strengthening** and **no fixed multipliers or
     fixed mixing lists**.

3. **`FBTC3` (`tunedHypercubicReflWiredTower4D`, `twoLoopBetaSchedule_polyBounded`,
   `tunedHypercubicReflWiredTower4D_trivial_fields_eq`,
   `tunedHypercubicReflWiredTower4D_classLaws_and_cellRefl0`):**
   - Constructs `tunedHypercubicReflWiredTower4D a_lat beta_G z_diag z_off z_tr polySub` where:
     (a) stress multipliers carry the coupling factor `beta_G m * (a_lat m)^(-4)` times arbitrary
         positive factors `z_diag m, z_off m` (`1 + O(1 / beta_m)`), and
     (b) plaquette-word mixing lists `polyMix w m` append arbitrary `SignedPerm4`-symmetrized
         lower-or-equal-word subtractions `polySub w m` (such as `-s_bar(m)` times single-plaquette
         orbits on `2`-plaquette words),
   - Proves **in Lean** that `twoLoopBetaSchedule` is polynomially bounded in `(twoLoopSpacing)^-1`
     whenever `delta_beta` is bounded above, and that `tunedHypercubicReflWiredTower4D` satisfies
     all three class laws of `FBTC2` (`HasPolyBoundedRenormMultipliers4D`,
     `IsReflWiredRenormPackage4D`, `Tendsto Z_trace_mix atTop (nhds z_tr_0)`), while recovering
     Root 843's `hypercubicReflWiredTower4D` identically at trivial tuning.

## What this file does not prove

- `(UNB)` is NOT PROVED. `(A)` is NOT PROVED. `hoffB` is NOT PROVED.
- **Sector-data disclosure (`HANDOFF_TO_f0b73852.md` §15 line 397–398)**:
  - In `layer3BClusterFree_of_freeBaseTower_freePUV_and_kroneckerEquiv`, `b`, `z_tr`, `p_uv`,
    `Higher : Type`, `higherRank : Higher -> Nat`, and the bijection
    `higherEquiv : (Sigma h : Higher, Fin (4 ^ higherRank h)) ≃ NonTagSummand4D` are **all free**,
    while the sector representation package is fixed to `KroneckerSectorIdx Higher`
    (`kroneckerD_so4 higherRank`, `kroneckerM_cso4 higherRank`) with single-channel basis map
    `toBasis alpha = Finsupp.single ((kroneckerBijectiveBasisEquiv higherEquiv).symm alpha) 1`
    (every channel in `FullChannelIdx4D` is one basis component of a rank-`higherRank h` tensor
    sector, rather than an `m`-dependent multi-channel linear combination in `toBasis`; because a
    free `higherEquiv` partitions all non-tag channels into complete Kronecker multiplets of
    `4 ^ higherRank h` channels, Conjunct `#39` asks a dynamical witness to arrange each word's
    continuum limit field as the named component of an `SO(4)` tensor field of rank
    `higherRank h`).
  - In `layer3BClusterFree_of_freeBaseTowerClass_and_remaining13DynamicClauses`, `(Higher,
    higherRank, higherEquiv)` is specialized to Root 843's `(NonTagSummand4D, nonTagRankZero,
    fullBijectiveBasisEquiv)` (`D_so4 = 1` on non-tag channels), while `b`, `z_tr`, and `p_uv`
    remain completely free.
- The `13` dynamical conjuncts (`#6-#9, #13, #39-#46`) are NOT proved for any concrete tower;
  `FBTC3` proves only that tuned `beta_m`-scaled, word-subtracted towers inhabit the `3`-law class
  of `FBTC2`, not that they satisfy `#6-#9, #13, #39-#46`.
- The four-dimensional continuum Yang–Mills existence and mass gap problem is NOT proved.

## Entered into the library on 2026-12-07, with its grade at entry

From the scratch folder of the session f0b73852 (`STDLIB/build/aperanton/gate2_agy_20261206`);
the text is unchanged but for this section. GRADE: A REDUCTION OF THE THIRD HYPOTHESIS' BUNDLE
WITH NO STRENGTHENING AND NO FIXED TOWER, the form named in the hand-off's section 15.

(1) FOR EVERY base tower `b`, every limit `z_tr ≠ 0`, every exponent map `p_uv` and every
partition of the non-tag channels into Kronecker multiplets (`Higher`, `higherRank`,
`higherEquiv`), under three laws (multipliers bounded by a power of the inverse spacing; the
reflection wiring; the limit of the trace mixing): conjuncts 1 to 5, 10 to 12 and 14 to 38 of
the 46-clause bundle hold at `riemLoopCenteredRenormTower4D … b`, and the bundle follows from
the other 13 conjuncts at those witnesses.

(2) THE CLASS IS NOT ROOT 843'S FIXED TOWER. `tunedHypercubicReflWiredTower4D` (stress
multipliers with the factor `β_G m` and free positive factors; mixing lists with symmetrized
subtractions of words no longer than the word) is proved to satisfy the three laws. So the two
obstructions read at root 843's tower (the audit note of 2026-12-07) do not stand against the
class.

WHAT IT IS NOT: a proof of any of the 13 dynamical conjuncts for any tower, or that the class
holds a tower that satisfies them. WHAT THE CLASS STILL FIXES: the sector package is the
Kronecker one (every channel is one component of one tensor multiplet; a free `higherEquiv`
arranges ALL non-tag channels in complete multiplets of `4 ^ rank`, and conjunct 39 then asks
each word's limit field to be the named component of a tensor field of that rank); the
reflection wiring pins the mixing lists of the figure-eight loops and of the electric-magnetic
heads and asks floors of their multipliers. The weld's side conditions on the bundle's own
parameters: `F_sc.wilsonPlaq = L.carrier.wilsonPlaq`, `Tendsto K atTop atTop`, `0 < ℓ_conf`.

After this module the third hypothesis reads: a tower of the class with 13 conjuncts (the
joint clause on separated annuli, the rotation clause, the Ward clause, the two floors, the
block asked of every limit, the bound and the expansion at short distance).
-/

set_option autoImplicit false

namespace Aperanton.FreeBaseTowerClassLayer3BReduction4D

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
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D

noncomputable section

/-! ## Section 1 (`FBTC1`): Arbitrary-Rank Bijective Kronecker Sector Laws, Generic Free-Tower
    Kinds 1–3 (`#1–#5, #10–#12`), and Full-Measure Collar Discharge of Kind 5 (`#16`) -/

/-- Full channel-basis equivalence `(Σ s : KroneckerSectorIdx Higher, Fin (secDim s)) ≃
    FullChannelIdx4D` attached to any non-tag Kronecker tensor-rank partition
    `higherEquiv : (Σ h : Higher, Fin (4 ^ higherRank h)) ≃ NonTagSummand4D`. -/
def kroneckerBijectiveBasisEquiv
    {Higher : Type} {higherRank : Higher → ℕ}
    (higherEquiv : (Σ h : Higher, Fin (4 ^ higherRank h)) ≃ NonTagSummand4D) :
    (Σ s : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank s)) ≃
      FullChannelIdx4D where
  toFun := kroneckerBasisEmbed higherEquiv.toEmbedding
  invFun
    | Sum.inl .scalar0pp => ⟨.scalar, idxZero1⟩
    | Sum.inl .pseudoscalar0mp => ⟨.pseudo, idxZero1⟩
    | Sum.inl (.stress2pp μ ν) => ⟨.stress, equivStress16 (μ, ν)⟩
    | Sum.inl (.curvQuad i j k l) => ⟨.curv, equivCurv256 (i, j, k, l)⟩
    | Sum.inr s =>
        let u := higherEquiv.symm s
        ⟨.higher u.1, u.2⟩
  left_inv u := by
    rcases u with ⟨s, idx⟩
    cases s with
    | scalar =>
        have hlt : idx.1 < 1 := idx.2
        have h0 : idx = idxZero1 := by apply Fin.ext; change idx.1 = 0; omega
        subst h0; rfl
    | pseudo =>
        have hlt : idx.1 < 1 := idx.2
        have h0 : idx = idxZero1 := by apply Fin.ext; change idx.1 = 0; omega
        subst h0; rfl
    | stress =>
        change (⟨.stress, equivStress16 (equivStress16.symm idx)⟩ :
          Σ s : KroneckerSectorIdx Higher,
            Fin (kroneckerSecDim higherRank s)) = ⟨.stress, idx⟩
        rw [Equiv.apply_symm_apply]
    | curv =>
        change (⟨.curv, equivCurv256 ((equivCurv256.symm idx).1,
            (equivCurv256.symm idx).2.1, (equivCurv256.symm idx).2.2.1,
            (equivCurv256.symm idx).2.2.2)⟩ :
          Σ s : KroneckerSectorIdx Higher,
            Fin (kroneckerSecDim higherRank s)) = ⟨.curv, idx⟩
        rw [Equiv.apply_symm_apply]
    | higher h =>
        change (let u := higherEquiv.symm (higherEquiv ⟨h, idx⟩);
          (⟨.higher u.1, u.2⟩ :
            Σ s : KroneckerSectorIdx Higher,
              Fin (kroneckerSecDim higherRank s))) = ⟨.higher h, idx⟩
        rw [Equiv.symm_apply_apply]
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
    · change Sum.inr (higherEquiv ⟨(higherEquiv.symm s).1, (higherEquiv.symm s).2⟩) =
        Sum.inr s
      have heta : (⟨(higherEquiv.symm s).1, (higherEquiv.symm s).2⟩ :
          Σ h : Higher, Fin (4 ^ higherRank h)) = higherEquiv.symm s := Sigma.eta _
      rw [heta, Equiv.apply_symm_apply]

/-- Single-channel basis decomposition `toBasis` associated to `kroneckerBijectiveBasisEquiv`. -/
def kroneckerBijectiveToBasis
    {Higher : Type} {higherRank : Higher → ℕ}
    (higherEquiv : (Σ h : Higher, Fin (4 ^ higherRank h)) ≃ NonTagSummand4D)
    (α : FullChannelIdx4D) :
    (Σ s : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank s)) →₀ ℝ :=
  Finsupp.single ((kroneckerBijectiveBasisEquiv higherEquiv).symm α) 1

/-- **`FBTC1a` (`outright_kind5_signs_and_all22_kind6_of_kroneckerEquiv`):**
    Discharges Kind-5 sign clauses (`#14-#15`) and **all `22` Kind-6 sector clauses (`#17-#38`)**
    for **every** Kronecker tensor-rank partition `higherEquiv` (allowing non-tag sectors of
    arbitrary `SO(4)` tensor ranks `higherRank h >= 0`) and **every** renormalization tower. -/
theorem outright_kind5_signs_and_all22_kind6_of_kroneckerEquiv
    {Higher : Type} (higherRank : Higher → ℕ)
    (higherEquiv : (Σ h : Higher, Fin (4 ^ higherRank h)) ≃ NonTagSummand4D) :
    let emb := higherEquiv.toEmbedding
    let θ_sign := kroneckerThetaSign emb
    let secDim := kroneckerSecDim higherRank
    let basisChan := kroneckerBasisEmbed emb
    let toBasis := kroneckerBijectiveToBasis higherEquiv
    let D_so4 := kroneckerD_so4 higherRank
    let M_cso4 := kroneckerM_cso4 higherRank
    (∀ t : CurvatureChannelTag4D, θ_sign (embedTag4D t) = tagThetaSign4D t) ∧
    (∀ α : FullChannelIdx4D, θ_sign α = 1 ∨ θ_sign α = -1) ∧
    (∀ i : Fin (secDim .scalar), i = idxZero1) ∧
    basisChan ⟨.scalar, idxZero1⟩ = embedTag4D .scalar0pp ∧
    (∀ i : Fin (secDim .pseudo), i = idxZero1) ∧
    basisChan ⟨.pseudo, idxZero1⟩ = embedTag4D .pseudoscalar0mp ∧
    (∀ p : Fin 4 × Fin 4,
      basisChan ⟨.stress, equivStress16 p⟩ = embedTag4D (.stress2pp p.1 p.2)) ∧
    (∀ p : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      basisChan ⟨.curv, equivCurv256 p⟩ =
        embedTag4D (.curvQuad p.1 p.2.1 p.2.2.1 p.2.2.2)) ∧
    (∀ u : Σ s : KroneckerSectorIdx Higher, Fin (secDim s),
      toBasis (basisChan u) = Finsupp.single u 1) ∧
    (∀ (α : FullChannelIdx4D) (u : Σ s : KroneckerSectorIdx Higher, Fin (secDim s)),
      u ∈ (toBasis α).support → θ_sign (basisChan u) = θ_sign α) ∧
    (∀ {G : Type} [Group G] [TopologicalSpace G]
      {d d_F : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
      (R_aux : ContUnitaryRep G d_F) (N_lat : ℕ → ℕ)
      (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) →
        (Link4D (cube4 (N_lat m)) → G) → ℝ)
      (P_ctr : CurvatureRenormTower4D)
      (m : ℕ) (α : FullChannelIdx4D) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr α m x U =
        ∑ u ∈ (toBasis α).support,
          toBasis α u *
            latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr (basisChan u) m x U) ∧
    (∀ (s : KroneckerSectorIdx Higher) (i j : Fin (secDim s)),
      D_so4 s 1 i j = if i = j then 1 else 0) ∧
    (∀ (s : KroneckerSectorIdx Higher)
      (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (i j : Fin (secDim s)),
      D_so4 s (R₁ * R₂) i j =
        ∑ m : Fin (secDim s), D_so4 s R₁ i m * D_so4 s R₂ m j) ∧
    (∀ (s : KroneckerSectorIdx Higher) (i j : Fin (secDim s)),
      Continuous (fun R : Matrix.specialOrthogonalGroup (Fin 4) ℝ ↦ D_so4 s R i j)) ∧
    (∀ R : Matrix.specialOrthogonalGroup (Fin 4) ℝ,
      D_so4 .scalar R idxZero1 idxZero1 = 1) ∧
    (∀ R : Matrix.specialOrthogonalGroup (Fin 4) ℝ,
      D_so4 .pseudo R idxZero1 idxZero1 = 1) ∧
    (∀ (s : KroneckerSectorIdx Higher) (α : ℝ) (l i : Fin (secDim s)),
      θ_sign (basisChan ⟨s, i⟩) * D_so4 s (mcRot01SO4 (-α)) l i =
        θ_sign (basisChan ⟨s, l⟩) * D_so4 s (mcRot01SO4 α) l i) ∧
    (∀ (s : KroneckerSectorIdx Higher)
      (M : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (l i : Fin (secDim s)),
      θ_sign (basisChan ⟨s, i⟩) * D_so4 s (so4BlockSO3 M) l i =
        θ_sign (basisChan ⟨s, l⟩) * D_so4 s (so4BlockSO3 M) l i) ∧
    (∀ (s : KroneckerSectorIdx Higher) (i j : Fin (secDim s)),
      Differentiable ℂ
        (fun z : ℂ ↦ M_cso4 s (complexSO4Rot01 (Complex.I * z)) j i)) ∧
    (∀ g : ComplexSO4, M_cso4 .scalar g idxZero1 idxZero1 = 1) ∧
    (∀ g : ComplexSO4, M_cso4 .pseudo g idxZero1 idxZero1 = 1) ∧
    (∀ (g : ComplexSO4) (p q : Fin 4 × Fin 4),
      M_cso4 .stress g (equivStress16 p) (equivStress16 q) = mcWickConjMat2 g p q) ∧
    (∀ (g : ComplexSO4) (p q : Fin 4 × Fin 4 × Fin 4 × Fin 4),
      M_cso4 .curv g (equivCurv256 p) (equivCurv256 q) = mcWickConjMat4 g p q) ∧
    (∀ (s : KroneckerSectorIdx Higher)
      (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (j i : Fin (secDim s)),
      M_cso4 s (embedSO4Real R) j i *
        fullWickPhase4D (canonicalWickPhaseInr θ_sign) (basisChan ⟨s, j⟩) =
        fullWickPhase4D (canonicalWickPhaseInr θ_sign) (basisChan ⟨s, i⟩) *
          (D_so4 s R j i : ℂ)) := by
  have hpkg := kroneckerSectorPackage_laws higherRank higherEquiv.toEmbedding
  rcases hpkg with ⟨h14, h15, h17, h18, h19, h20, h21, h22, h26, h27, h28, h29, h30,
    h31, h32, h33, h34, h35, h36, h37, h38⟩
  let eqv := kroneckerBijectiveBasisEquiv higherEquiv
  have h23 : ∀ u : Σ s : KroneckerSectorIdx Higher,
      Fin (kroneckerSecDim higherRank s),
      kroneckerBijectiveToBasis higherEquiv
        (kroneckerBasisEmbed higherEquiv.toEmbedding u) = Finsupp.single u 1 :=
    fun u ↦ by
      unfold kroneckerBijectiveToBasis
      have heq : kroneckerBasisEmbed higherEquiv.toEmbedding u = eqv u := rfl
      rw [heq, Equiv.symm_apply_apply]
  have h24 : ∀ (α : FullChannelIdx4D)
      (u : Σ s : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank s)),
      u ∈ (kroneckerBijectiveToBasis higherEquiv α).support →
        kroneckerThetaSign higherEquiv.toEmbedding
          (kroneckerBasisEmbed higherEquiv.toEmbedding u) =
        kroneckerThetaSign higherEquiv.toEmbedding α := by
    intro α u hu
    unfold kroneckerBijectiveToBasis at hu
    rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hu
    subst hu
    have heq : kroneckerBasisEmbed higherEquiv.toEmbedding (eqv.symm α) =
        eqv (eqv.symm α) := rfl
    rw [heq, Equiv.apply_symm_apply]
  have h25 : ∀ {G : Type} [Group G] [TopologicalSpace G]
      {d d_F : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
      (R_aux : ContUnitaryRep G d_F) (N_lat : ℕ → ℕ)
      (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) →
        (Link4D (cube4 (N_lat m)) → G) → ℝ)
      (P_ctr : CurvatureRenormTower4D)
      (m : ℕ) (α : FullChannelIdx4D) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr α m x U =
        ∑ u ∈ (kroneckerBijectiveToBasis higherEquiv α).support,
          kroneckerBijectiveToBasis higherEquiv α u *
            latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr
              (kroneckerBasisEmbed higherEquiv.toEmbedding u) m x U := by
    intro G _ _ d d_F C R_aux N_lat φ_0pp P_ctr m α x U
    unfold kroneckerBijectiveToBasis
    rw [Finsupp.support_single _ one_ne_zero, Finset.sum_singleton,
      Finsupp.single_eq_same, one_mul]
    have heq : kroneckerBasisEmbed higherEquiv.toEmbedding (eqv.symm α) =
        eqv (eqv.symm α) := rfl
    rw [heq, Equiv.apply_symm_apply]
  exact ⟨h14, h15, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29,
    h30, h31, h32, h33, h34, h35, h36, h37, h38⟩

/-- Reducible `riemLoopCenteredRenormTower4D` wrapper for an arbitrary free base tower `b`. -/
abbrev freeBaseRenorm4D
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ}
    (F_faith : FaithfulGaugeCarrier G d_F)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (b : CurvatureRenormTower4D) : CurvatureRenormTower4D :=
  letI : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
    ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  riemLoopCenteredRenormTower4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
    (twoLoopBetaSchedule G L β_cross δβ) b

/-- Reducible concrete `B_raw` envelope for an arbitrary free base tower `b` and free `p_uv`. -/
abbrev freeBaseRawBound4D
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ}
    (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (b : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ) :
    FullChannelIdx4D → ℕ → ℝ :=
  fun α m ↦
    letI : ∀ k : ℕ, NeZero (twoLoopTorusSide M₁ K k) := fun k ↦
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K k).ne'⟩
    siteZeroSupNorm
      (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv α m)

/-- **`FBTC1b` (`freeBaseTower_outright_kinds123`):**
    Discharges **Kind 1 (`#1`)**, **Kind 2 (`#2–#5`)**, and **Kind 3 raw-field bounds
    (`#10–#12`)** outright for **every** free base tower `b : CurvatureRenormTower4D`
    satisfying `HasPolyBoundedRenormMultipliers4D` and `Tendsto b.Z_trace_mix atTop (𝓝 z_tr)`
    (`z_tr ≠ 0`) and **every** free UV exponent map `p_uv : FullChannelIdx4D → ℕ`. -/
theorem freeBaseTower_outright_kinds123
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ}
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf z_tr : ℝ} (hℓ : 0 < ℓ_conf) (hz_ne : z_tr ≠ 0)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (b : CurvatureRenormTower4D)
    (hZ_tr : Tendsto b.Z_trace_mix atTop (𝓝 z_tr))
    (hpoly : HasPolyBoundedRenormMultipliers4D
      (L.carrier.wilsonPlaq 1) L.repDim d_F (twoLoopSpacing ℓ_conf M₁) b)
    (p_uv : FullChannelIdx4D → ℕ) :
    letI : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    let base_renorm := freeBaseRenorm4D L F_faith M₁ β_cross δβ K b
    let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule G L β_cross δβ) base_renorm
    let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
    let B_raw := freeBaseRawBound4D L F_faith ℓ_conf M₁ β_cross δβ K b p_uv
    (∀ (α : FullChannelIdx4D) (m : ℕ),
      ymExpect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
        (cube4 (twoLoopTorusSide M₁ K m))
        (latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
          (fun j ↦ rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
            (twoLoopBetaSchedule G L β_cross δβ j)
            (cube4 (twoLoopTorusSide M₁ K j))) P_ctr α m 0) = 0) ∧
    z_tr ≠ 0 ∧
    Tendsto base_renorm.Z_trace_mix atTop (𝓝 z_tr) ∧
    (∀ (i j k l : Fin 4) (m : ℕ),
      base_renorm.Z_curvQuad j i k l m = base_renorm.Z_curvQuad i j k l m ∧
      base_renorm.Z_curvQuad i j l k m = base_renorm.Z_curvQuad i j k l m ∧
      base_renorm.Z_curvQuad k l i j m = base_renorm.Z_curvQuad i j k l m) ∧
    (∀ (i j k l : Fin 4) (m : ℕ) (a' b' c' d' : Fin 4),
      base_renorm.curvQuadMix j i k l m b' a' c' d' =
        base_renorm.curvQuadMix i j k l m a' b' c' d' ∧
      base_renorm.curvQuadMix i j l k m a' b' d' c' =
        base_renorm.curvQuadMix i j k l m a' b' c' d' ∧
      base_renorm.curvQuadMix k l i j m c' d' a' b' =
        base_renorm.curvQuadMix i j k l m a' b' c' d') ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ), 0 ≤ B_raw α m) ∧
    (∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c →
      ∀ᶠ m : ℕ in atTop, B_raw α m ≤ Real.exp (c / twoLoopSpacing ℓ_conf M₁ m)) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      |ψ_sc α m 0 U| ≤ B_raw α m) := by
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
    ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  set a_lat := twoLoopSpacing ℓ_conf M₁
  set N_lat := twoLoopTorusSide M₁ K
  set β_G := twoLoopBetaSchedule G L β_cross δβ
  set base_renorm := freeBaseRenorm4D L F_faith M₁ β_cross δβ K b
  set P_ctr := mcMixCenteredRenormTower4D L.carrier N_lat β_G base_renorm
  set φ_0pp := fun j : ℕ ↦ rescaledCubeField L.carrier
    (canonicalCubeScale (killingRatio L) a_lat j) (β_G j) (cube4 (N_lat j))
  set ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
  set B_raw := freeBaseRawBound4D L F_faith ℓ_conf M₁ β_cross δβ K b p_uv
  have hrl := riemLoopCenteredRenormTower4D_laws L.carrier F_faith.rep N_lat β_G b
    φ_0pp (fun m x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).1)
    (fun m x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).2)
  have h1 : ∀ (α : FullChannelIdx4D) (m : ℕ),
      ymExpect4D G L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m))
        (latticeChannelObs4D L.carrier F_faith.rep N_lat φ_0pp P_ctr α m 0) = 0 := by
    intro α m
    have hP : P_ctr = base_renorm := hrl.1
    rw [hP]
    exact hrl.2.2.2.2.2.1 α m 0
  have h3 : Tendsto base_renorm.Z_trace_mix atTop (𝓝 z_tr) := by
    change Tendsto (riemLoopCenteredRenormTower4D L.carrier F_faith.rep N_lat β_G b).Z_trace_mix
      atTop (𝓝 z_tr)
    rw [hrl.2.1]
    exact hZ_tr
  have hraw_laws := fun α m ↦ idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K
    base_renorm p_uv α m
  have hsup := fun (α : FullChannelIdx4D) (m : ℕ) ↦
    siteZeroSupNorm_laws (ψ_sc α m) ((hraw_laws α m).1 0)
  have h10 : ∀ α m, 0 ≤ B_raw α m := fun α m ↦ (hsup α m).1
  have h12 : ∀ (α : FullChannelIdx4D) (m : ℕ) (U : Link4D (cube4 (N_lat m)) → G),
      |ψ_sc α m 0 U| ≤ B_raw α m := fun α m U ↦ (hsup α m).2.1 U
  have h11 : ∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c →
      ∀ᶠ m : ℕ in atTop, B_raw α m ≤ Real.exp (c / a_lat m) :=
    fun α {_} hc ↦ idcRawField_subExp_of_polyBoundedMultipliers L F_faith hℓ M₁
      β_cross δβ K b hZ_tr hpoly p_uv α hc
  exact ⟨h1, hz_ne, h3, hrl.2.2.2.1, hrl.2.2.2.2.1, h10, h11, h12⟩

private lemma closedLoopPolyCombo_shift_fbtc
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
            have hsub : y + v - Pi.single st.1 1 = (y - Pi.single st.1 1) + v := by
              abel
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

private lemma icnrInrCombo_shift_fbtc
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_F : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_F) (base : CurvatureRenormTower4D)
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
  · exact closedLoopPolyCombo_shift_fbtc C.rep p (base.loopPolyMix p m) x v U
  · exact closedLoopPolyCombo_shift_fbtc R_aux p (base.auxLoopMix p m) x v U

private lemma continuous_shiftConfig_fbtc
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (v : Site4D N) : Continuous (shiftConfig (G := G) v) := by
  refine continuous_pi fun e ↦ ?_
  have heq : (fun W : Link4D N → G ↦ shiftConfig v W e) =
      fun W ↦ W (e.1 - v, e.2) := funext fun W ↦ by
    have h := shiftConfig_apply v W (e.1 - v) e.2
    rwa [sub_add_cancel] at h
  rw [heq]
  exact continuous_apply _

private lemma continuous_latticeCurvQuadRaw_zero_fbtc
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_F : ℕ} (C_carr : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_F) (M : ℕ) [NeZero M] (a b c d' : Fin 4) :
    Continuous (latticeCurvQuadRaw C_carr.rep a b c d' (0 : Site4D (cube4 M))) := by
  let H1 := hypercubicReflWiredTower4D (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
  have hl := latticeChannelObs4D_laws C_carr R_aux (fun _ ↦ M)
    (fun _ _ _ ↦ 0) (fun _ ↦ 1) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ _ _ ↦ rfl) (fun _ _ ↦ continuous_const) H1
    (Sum.inl (.curvQuad a b c d')) 0
  have hobs : latticeChannelObs4D C_carr R_aux (fun _ ↦ M) (fun _ _ _ ↦ 0) H1
      (Sum.inl (.curvQuad a b c d')) 0 (0 : Site4D (cube4 M)) =
      latticeCurvQuadRaw C_carr.rep a b c d' 0 := by
    funext V
    simp only [latticeChannelObs4D]
    change (1 : ℝ)⁻¹ ^ 4 * latticeCurvQuadRaw C_carr.rep a b c d' 0 V +
      (∑ _, ∑ _, ∑ _, ∑ _, 0 * _) + 0 * 0 - 0 = _
    simp
  have hc0 := hl.2.2.2 0
  rwa [hobs] at hc0

private lemma continuous_icnrInrCombo_zero_fbtc
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_F : ℕ} (C_carr : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_F) (N_lat : ℕ → ℕ) [∀ m, NeZero (N_lat m)]
    (base : CurvatureRenormTower4D)
    (s : DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D) (m : ℕ) :
    Continuous (icnrInrCombo C_carr R_aux base s m (0 : Site4D (cube4 (N_lat m)))) := by
  have hl := latticeChannelObs4D_laws C_carr R_aux N_lat
    (fun _ _ _ ↦ 0) (fun _ ↦ 1) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ _ _ ↦ rfl) (fun _ _ ↦ continuous_const) base (Sum.inr s) m
  let Z_s : ℝ := match s with
    | Sum.inl w => base.Z_poly w m
    | Sum.inr (Sum.inl p) => base.Z_loopPoly p m
    | Sum.inr (Sum.inr p) => base.Z_auxLoop p m
  let c_s : ℝ := match s with
    | Sum.inl w => base.c_poly w m
    | Sum.inr (Sum.inl p) => base.c_loopPoly p m
    | Sum.inr (Sum.inr p) => base.c_auxLoop p m
  have hZ_ne : Z_s ≠ 0 := by
    rcases s with w | (p | p)
    · exact (base.hZ_poly_pos w m).ne'
    · exact (base.hZ_loopPoly_pos p m).ne'
    · exact (base.hZ_auxLoop_pos p m).ne'
  have hobs : latticeChannelObs4D C_carr R_aux N_lat (fun _ _ _ ↦ 0) base
      (Sum.inr s) m (0 : Site4D (cube4 (N_lat m))) =
      fun V ↦ Z_s * (icnrInrCombo C_carr R_aux base s m 0 V - c_s) := by
    funext V
    dsimp only [Z_s, c_s]
    rcases s with w | (p | p) <;> rfl
  have hc0 := hl.2.2.2 0
  rw [hobs] at hc0
  have hc1 : Continuous (fun V : Link4D (cube4 (N_lat m)) → G ↦
      Z_s⁻¹ * (Z_s * (icnrInrCombo C_carr R_aux base s m 0 V - c_s)) + c_s) :=
    (continuous_const.mul hc0).add continuous_const
  have hid : (fun V : Link4D (cube4 (N_lat m)) → G ↦
      Z_s⁻¹ * (Z_s * (icnrInrCombo C_carr R_aux base s m 0 V - c_s)) + c_s) =
      icnrInrCombo C_carr R_aux base s m 0 := by
    funext V
    rw [← mul_assoc, inv_mul_cancel₀ hZ_ne, one_mul, sub_add_cancel]
  rwa [hid] at hc1

private lemma centredShiftScale_affine_fbtc
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (A β c d_sub : ℝ)
    (f : Site4D N → (Link4D N → G) → ℝ) (hf0 : Continuous (f 0))
    (x : Site4D N) (U : Link4D N → G) :
    centredShiftScale s A β N (fun y W ↦ c * (f y W - d_sub)) x U =
      (A * c) * centredShiftScale s 1 β N f x U := by
  unfold centredShiftScale aff fieldMean
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N hf0 continuous_const,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N]
  ring

private lemma centredShiftScale_finsetSum_fbtc
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (A β d_sub : ℝ)
    {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (f : ι → Site4D N → (Link4D N → G) → ℝ)
    (hf0 : ∀ i ∈ S, Continuous (f i 0))
    (x : Site4D N) (U : Link4D N → G) :
    centredShiftScale s A β N (fun y W ↦ (∑ i ∈ S, w i * f i y W) - d_sub) x U =
      A * ∑ i ∈ S, w i * centredShiftScale s 1 β N (f i) x U := by
  unfold centredShiftScale aff fieldMean
  have hsum_c : Continuous (fun W : Link4D N → G ↦ ∑ i ∈ S, w i * f i 0 W) :=
    continuous_finsetSum S fun i hi ↦ continuous_const.mul (hf0 i hi)
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N hsum_c continuous_const,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N,
    Aperanton.Peristrophe.ymExpect4D_sum hs β S (fun i W ↦ w i * f i 0 W)
      (fun i hi ↦ continuous_const.mul (hf0 i hi))]
  have hmul_each : (∑ i ∈ S, ymExpect4D G s β N (fun W ↦ w i * f i 0 W)) =
      ∑ i ∈ S, w i * ymExpect4D G s β N (f i 0) :=
    Finset.sum_congr rfl fun i _ ↦
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (w i) (f i 0)
  rw [hmul_each]
  have hdiff : (∑ i ∈ S, w i * f i x U) - d_sub -
        ((∑ i ∈ S, w i * ymExpect4D G s β N (f i 0)) - d_sub) =
      ∑ i ∈ S, w i * (1 * (f i x U - ymExpect4D G s β N (f i 0))) := by
    have hsub_d : (∑ i ∈ S, w i * f i x U) - d_sub -
          ((∑ i ∈ S, w i * ymExpect4D G s β N (f i 0)) - d_sub) =
        (∑ i ∈ S, w i * f i x U) - ∑ i ∈ S, w i * ymExpect4D G s β N (f i 0) := by
      ring
    rw [hsub_d, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdiff]

private lemma tagThetaSign4D_curvQuad_symm_fbtc (i j k l : Fin 4) :
    tagThetaSign4D (.curvQuad j i k l) = tagThetaSign4D (.curvQuad i j k l) ∧
    tagThetaSign4D (.curvQuad i j l k) = tagThetaSign4D (.curvQuad i j k l) ∧
    tagThetaSign4D (.curvQuad k l i j) = tagThetaSign4D (.curvQuad i j k l) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [tagThetaSign4D] <;> ring

private lemma riemSymCurvMix_parity_zero_fbtc
    {M : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ →
      Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hpar : ∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
      tagThetaSign4D (.curvQuad a b c d') ≠ tagThetaSign4D (.curvQuad i j k l) →
        M i j k l m a b c d' = 0)
    (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4)
    (hne : tagThetaSign4D (.curvQuad a b c d') ≠ tagThetaSign4D (.curvQuad i j k l)) :
    riemSymCurvMix M i j k l m a b c d' = 0 := by
  have hL : ∀ p q r s : Fin 4,
      tagThetaSign4D (.curvQuad p q r s) = tagThetaSign4D (.curvQuad i j k l) →
      ∀ u v w z : Fin 4,
      tagThetaSign4D (.curvQuad u v w z) = tagThetaSign4D (.curvQuad a b c d') →
      M p q r s m u v w z = 0 := fun p q r s h1 u v w z h2 ↦
    hpar p q r s m u v w z (by rw [h1, h2]; exact hne)
  have sL1 := (tagThetaSign4D_curvQuad_symm_fbtc i j k l).1
  have sL2 := (tagThetaSign4D_curvQuad_symm_fbtc i j k l).2.1
  have sL3 := (tagThetaSign4D_curvQuad_symm_fbtc i j l k).1.trans sL2
  have sL4 := (tagThetaSign4D_curvQuad_symm_fbtc i j k l).2.2
  have sL5 := (tagThetaSign4D_curvQuad_symm_fbtc k l i j).1.trans sL4
  have sL6 := (tagThetaSign4D_curvQuad_symm_fbtc k l i j).2.1.trans sL4
  have sL7 := (tagThetaSign4D_curvQuad_symm_fbtc k l j i).1.trans sL6
  have sR1 := (tagThetaSign4D_curvQuad_symm_fbtc a b c d').1
  have sR2 := (tagThetaSign4D_curvQuad_symm_fbtc a b c d').2.1
  have sR3 := (tagThetaSign4D_curvQuad_symm_fbtc a b d' c).1.trans sR2
  have sR4 := (tagThetaSign4D_curvQuad_symm_fbtc a b c d').2.2
  have sR5 := (tagThetaSign4D_curvQuad_symm_fbtc c d' a b).1.trans sR4
  have sR6 := (tagThetaSign4D_curvQuad_symm_fbtc c d' a b).2.1.trans sR4
  have sR7 := (tagThetaSign4D_curvQuad_symm_fbtc c d' b a).1.trans sR6
  unfold riemSymCurvMix
  rw [hL i j k l rfl a b c d' rfl, hL j i k l sL1 b a c d' sR1,
    hL i j l k sL2 a b d' c sR2, hL j i l k sL3 b a d' c sR3,
    hL k l i j sL4 c d' a b sR4, hL l k i j sL5 d' c a b sR5,
    hL k l j i sL6 c d' b a sR6, hL l k j i sL7 d' c b a sR7]
  ring

private lemma riemSym_single_coeff_abs_le_fbtc
    {Z : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → ℝ}
    {M : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ →
      Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {a_m B_curv : ℝ} {p_c m : ℕ} (ha_nn : 0 ≤ a_m)
    (hbdd : ∀ a b c d' : Fin 4,
      a_m ^ p_c * (|Z a b c d' m| +
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
          |M a b c d' m i j k l|) ≤ B_curv)
    (i j k l a b c d' : Fin 4) :
    a_m ^ p_c *
      (|if (a, b, c, d') = (i, j, k, l) then riemSymCurvZ Z i j k l m else 0| +
        |riemSymCurvMix M i j k l m a b c d'|) ≤ 2 * B_curv := by
  have hZ_single : ∀ p q r s : Fin 4, a_m ^ p_c * |Z p q r s m| ≤ B_curv :=
    fun p q r s ↦ by
      have hsum_nn : 0 ≤ ∑ u : Fin 4, ∑ v : Fin 4, ∑ w : Fin 4, ∑ z : Fin 4,
          |M p q r s m u v w z| :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have h1 : a_m ^ p_c * |Z p q r s m| ≤
          a_m ^ p_c *
            (|Z p q r s m| + ∑ u, ∑ v, ∑ w, ∑ z, |M p q r s m u v w z|) :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg ha_nn p_c)
      exact h1.trans (hbdd p q r s)
  have hM_single : ∀ p q r s u v w z : Fin 4,
      a_m ^ p_c * |M p q r s m u v w z| ≤ B_curv := fun p q r s u v w z ↦ by
    have hle1 : |M p q r s m u v w z| ≤
        ∑ u', ∑ v', ∑ w', ∑ z', |M p q r s m u' v' w' z'| := by
      have s4 := Finset.single_le_sum (f := fun z' : Fin 4 ↦ |M p q r s m u v w z'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ z)
      have s3 := Finset.single_le_sum
        (f := fun w' : Fin 4 ↦ ∑ z', |M p q r s m u v w' z'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ w)
      have s2 := Finset.single_le_sum
        (f := fun v' : Fin 4 ↦ ∑ w', ∑ z', |M p q r s m u v' w' z'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ v)
      have s1 := Finset.single_le_sum
        (f := fun u' : Fin 4 ↦ ∑ v', ∑ w', ∑ z', |M p q r s m u' v' w' z'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ u)
      linarith
    have h1 : a_m ^ p_c * |M p q r s m u v w z| ≤
        a_m ^ p_c *
          (|Z p q r s m| + ∑ u', ∑ v', ∑ w', ∑ z', |M p q r s m u' v' w' z'|) :=
      mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (Z p q r s m)])
        (pow_nonneg ha_nn p_c)
    exact h1.trans (hbdd p q r s)
  have hZ_riem : a_m ^ p_c * |riemSymCurvZ Z i j k l m| ≤ B_curv := by
    unfold riemSymCurvZ
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    have h8 : |Z i j k l m + Z j i k l m + Z i j l k m + Z j i l k m +
        Z k l i j m + Z l k i j m + Z k l j i m + Z l k j i m| ≤
        |Z i j k l m| + |Z j i k l m| + |Z i j l k m| + |Z j i l k m| +
        |Z k l i j m| + |Z l k i j m| + |Z k l j i m| + |Z l k j i m| := by
      linarith [abs_add_le (Z i j k l m + Z j i k l m + Z i j l k m + Z j i l k m +
          Z k l i j m + Z l k i j m + Z k l j i m) (Z l k j i m),
        abs_add_le (Z i j k l m + Z j i k l m + Z i j l k m + Z j i l k m +
          Z k l i j m + Z l k i j m) (Z k l j i m),
        abs_add_le (Z i j k l m + Z j i k l m + Z i j l k m + Z j i l k m +
          Z k l i j m) (Z l k i j m),
        abs_add_le (Z i j k l m + Z j i k l m + Z i j l k m + Z j i l k m)
          (Z k l i j m),
        abs_add_le (Z i j k l m + Z j i k l m + Z i j l k m) (Z j i l k m),
        abs_add_le (Z i j k l m + Z j i k l m) (Z i j l k m),
        abs_add_le (Z i j k l m) (Z j i k l m)]
    have hm := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ a_m ^ p_c * (1 / 8))
    linarith [hZ_single i j k l, hZ_single j i k l, hZ_single i j l k,
      hZ_single j i l k, hZ_single k l i j, hZ_single l k i j,
      hZ_single k l j i, hZ_single l k j i]
  have hM_riem : a_m ^ p_c * |riemSymCurvMix M i j k l m a b c d'| ≤ B_curv := by
    unfold riemSymCurvMix
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    have h8 : |M i j k l m a b c d' + M j i k l m b a c d' +
        M i j l k m a b d' c + M j i l k m b a d' c +
        M k l i j m c d' a b + M l k i j m d' c a b +
        M k l j i m c d' b a + M l k j i m d' c b a| ≤
        |M i j k l m a b c d'| + |M j i k l m b a c d'| +
        |M i j l k m a b d' c| + |M j i l k m b a d' c| +
        |M k l i j m c d' a b| + |M l k i j m d' c a b| +
        |M k l j i m c d' b a| + |M l k j i m d' c b a| := by
      linarith [abs_add_le (M i j k l m a b c d' + M j i k l m b a c d' +
          M i j l k m a b d' c + M j i l k m b a d' c +
          M k l i j m c d' a b + M l k i j m d' c a b + M k l j i m c d' b a)
          (M l k j i m d' c b a),
        abs_add_le (M i j k l m a b c d' + M j i k l m b a c d' +
          M i j l k m a b d' c + M j i l k m b a d' c +
          M k l i j m c d' a b + M l k i j m d' c a b) (M k l j i m c d' b a),
        abs_add_le (M i j k l m a b c d' + M j i k l m b a c d' +
          M i j l k m a b d' c + M j i l k m b a d' c +
          M k l i j m c d' a b) (M l k i j m d' c a b),
        abs_add_le (M i j k l m a b c d' + M j i k l m b a c d' +
          M i j l k m a b d' c + M j i l k m b a d' c) (M k l i j m c d' a b),
        abs_add_le (M i j k l m a b c d' + M j i k l m b a c d' +
          M i j l k m a b d' c) (M j i l k m b a d' c),
        abs_add_le (M i j k l m a b c d' + M j i k l m b a c d')
          (M i j l k m a b d' c),
        abs_add_le (M i j k l m a b c d') (M j i k l m b a c d')]
    have hm := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ a_m ^ p_c * (1 / 8))
    linarith [hM_single i j k l a b c d', hM_single j i k l b a c d',
      hM_single i j l k a b d' c, hM_single j i l k b a d' c,
      hM_single k l i j c d' a b, hM_single l k i j d' c a b,
      hM_single k l j i c d' b a, hM_single l k j i d' c b a]
  have hZ_ite : a_m ^ p_c *
      |if (a, b, c, d') = (i, j, k, l) then riemSymCurvZ Z i j k l m else 0| ≤
      B_curv := by
    by_cases he : (a, b, c, d') = (i, j, k, l)
    · simp only [he, ↓reduceIte]; exact hZ_riem
    · simp only [he, ↓reduceIte, abs_zero, mul_zero]
      linarith [hZ_riem,
        mul_nonneg (pow_nonneg ha_nn p_c) (abs_nonneg (riemSymCurvZ Z i j k l m))]
  linarith

private lemma curvQuad_slot_decomp_fbtc
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_F : ℕ} (C_carr : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_F) (M₁ : ℕ) (K : ℕ → ℕ)
    [∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m)]
    (a_lat β_sc : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (ha_zero : Tendsto a_lat atTop (𝓝 0))
    {s_sc : G → ℝ} (hs_cont : Continuous s_sc)
    (hs_conj : ∀ g u : G, s_sc (g * u * g⁻¹) = s_sc u)
    (hs_inv : ∀ u : G, s_sc u⁻¹ = s_sc u)
    (base_renorm : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    {Higher : Type} {higherRank : Higher → ℕ}
    (higherEmbed : (Σ h : Higher, Fin (4 ^ higherRank h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D))
    (hwired : IsReflWiredRenormPackage4D C_carr R_aux M₁ K a_lat
      base_renorm p_uv higherEmbed)
    (θ_sign : FullChannelIdx4D → ℝ)
    (hθ_tag : ∀ t : CurvatureChannelTag4D, θ_sign (embedTag4D t) = tagThetaSign4D t)
    (φ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ)
    (swLevel : FullChannelIdx4D → ℕ)
    (hinr_obs_eq : ∀ (s : DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D)
      (m : ℕ), swLevel (Sum.inr s) ≤ m →
      ∀ (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
        (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
        φ_sc (Sum.inr s) m x U =
          (match s with
           | Sum.inl w => base_renorm.Z_poly w m
           | Sum.inr (Sum.inl p) => base_renorm.Z_loopPoly p m
           | Sum.inr (Sum.inr p) => base_renorm.Z_auxLoop p m) *
          centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (icnrInrCombo C_carr R_aux base_renorm s m) x U)
    (hcurv_obs_eq : ∀ (i j k l : Fin 4) (m : ℕ),
      swLevel (Sum.inl (.curvQuad i j k l)) ≤ m →
      ∀ (y : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
        (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
        φ_sc (Sum.inl (.curvQuad i j k l)) m y W =
          ∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
            ((if q = (i, j, k, l) then
                riemSymCurvZ base_renorm.Z_curvQuad i j k l m else 0) +
              riemSymCurvMix base_renorm.curvQuadMix i j k l m
                q.1 q.2.1 q.2.2.1 q.2.2.2) *
            centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2) y W)
    (i j k l : Fin 4) :
    ∃ (k_sh : ℕ) (c_sh : Fin k_sh → ℕ → ℝ) (B_sh : Fin k_sh → ℝ)
      (γ_sh : Fin k_sh → FullChannelIdx4D) (v_sh : Fin k_sh → Fin 4 → ℤ)
      (k_dm : ℕ) (c_dm : Fin k_dm → ℕ → ℝ) (γ_dm : Fin k_dm → FullChannelIdx4D),
      (∀ r : Fin k_sh, ∀ᶠ m : ℕ in atTop, |c_sh r m| ≤ B_sh r) ∧
      (∀ r : Fin k_dm, Tendsto (c_dm r) atTop (𝓝 0)) ∧
      (∀ᶠ m : ℕ in atTop,
        ∀ (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
          (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
          cellRefl0SymPartner (θ_sign (Sum.inl (.curvQuad i j k l)))
              (φ_sc (Sum.inl (.curvQuad i j k l)) m) x U -
            φ_sc (Sum.inl (.curvQuad i j k l)) m x U =
          (∑ r : Fin k_sh, c_sh r m *
            (φ_sc (γ_sh r) m
              (x + idxSite (cube4 (twoLoopTorusSide M₁ K m)) (v_sh r)) U -
              φ_sc (γ_sh r) m x U)) +
          ∑ r : Fin k_dm, c_dm r m * φ_sc (γ_dm r) m x U) := by
  obtain ⟨B_curv, hB_curv0, hcurv_bdd⟩ := hwired.hcurv_bare_bdd
  obtain ⟨c_fig8, hc_fig8_pos, hfig8_lo⟩ := hwired.hfig8_bare_lo
  obtain ⟨c_em, hc_em_pos, hem_lo⟩ := hwired.hem_bare_lo
  let p_c : ℕ := p_uv (embedTag4D (.curvQuad 0 1 2 3))
  let w_q : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → ℕ → ℝ := fun q m ↦
    (if q = (i, j, k, l) then riemSymCurvZ base_renorm.Z_curvQuad i j k l m else 0) +
      riemSymCurvMix base_renorm.curvQuadMix i j k l m q.1 q.2.1 q.2.2.1 q.2.2.2
  have hw_bdd : ∀ (q : Fin 4 × Fin 4 × Fin 4 × Fin 4) (m : ℕ),
      a_lat m ^ p_c * |w_q q m| ≤ 2 * B_curv := by
    intro q m
    have htri := abs_add_le
      (if q = (i, j, k, l) then riemSymCurvZ base_renorm.Z_curvQuad i j k l m else 0)
      (riemSymCurvMix base_renorm.curvQuadMix i j k l m q.1 q.2.1 q.2.2.1 q.2.2.2)
    have hm1 := mul_le_mul_of_nonneg_left htri (pow_nonneg (ha_pos m).le p_c)
    exact hm1.trans (riemSym_single_coeff_abs_le_fbtc (ha_pos m).le
      (fun a b c d' ↦ hcurv_bdd a b c d' m) i j k l q.1 q.2.1 q.2.2.1 q.2.2.2)
  have hw_par : ∀ (q : Fin 4 × Fin 4 × Fin 4 × Fin 4) (m : ℕ),
      w_q q m * θ_sign (Sum.inl (.curvQuad i j k l)) =
        w_q q m * tagThetaSign4D (.curvQuad q.1 q.2.1 q.2.2.1 q.2.2.2) := by
    intro q m
    have hθ_eq : θ_sign (Sum.inl (.curvQuad i j k l)) =
        tagThetaSign4D (.curvQuad i j k l) := hθ_tag (.curvQuad i j k l)
    rw [hθ_eq]
    by_cases hsame : tagThetaSign4D (.curvQuad q.1 q.2.1 q.2.2.1 q.2.2.2) =
        tagThetaSign4D (.curvQuad i j k l)
    · rw [hsame]
    · have hne_q : q ≠ (i, j, k, l) := by rintro rfl; exact hsame rfl
      have hmix0 := riemSymCurvMix_parity_zero_fbtc hwired.hmix_parity i j k l m
        q.1 q.2.1 q.2.2.1 q.2.2.2 hsame
      dsimp only [w_q]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_q, zero_add, hmix0,
        zero_mul, zero_mul]
  let isMM : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Prop := fun q ↦
    ¬ (q.1 = q.2.1 ∨ q.2.2.1 = q.2.2.2) ∧
      q.1 ≠ 0 ∧ q.2.1 ≠ 0 ∧ q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ 0
  let emSpec : (Fin 4 × Fin 4 × Fin 4 × Fin 4) →
      Option (ℝ × Fin 4 × Fin 4 × Fin 4) := fun q ↦
    let a := q.1; let b := q.2.1; let c := q.2.2.1; let d' := q.2.2.2
    if a = b ∨ c = d' then none
    else if a = 0 then
      if c = 0 ∨ d' = 0 then none else some (1, b, c, d')
    else if b = 0 then
      if c = 0 ∨ d' = 0 then none else some (-1, a, c, d')
    else if c = 0 then
      some (1, d', a, b)
    else if d' = 0 then
      some (-1, c, a, b)
    else none
  let γ_sh : Fin 256 → FullChannelIdx4D := fun r ↦
    let q := equivCurv256.symm r
    embedLoopPoly4D (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2)
  let v_sh : Fin 256 → Fin 4 → ℤ := fun _ ↦ Pi.single 0 1
  let c_sh : Fin 256 → ℕ → ℝ := fun r m ↦
    let q := equivCurv256.symm r
    @dite ℝ (isMM q) (Classical.propDecidable _)
      (fun _ ↦ (1 / 2 : ℝ) * w_q q m *
        (base_renorm.Z_loopPoly (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2) m)⁻¹)
      (fun _ ↦ 0)
  let B_sh : Fin 256 → ℝ := fun _ ↦ B_curv / c_fig8
  let γ_dm' : Fin 256 → FullChannelIdx4D := fun r ↦
    match emSpec (equivCurv256.symm r) with
    | some (_, j', k', l') => embedLoopPoly4D (emCovDerivHead j' k' l')
    | none => embedTag4D .scalar0pp
  let c_dm : Fin 256 → ℕ → ℝ := fun r m ↦
    let q := equivCurv256.symm r
    match emSpec q with
    | some (sgn, j', k', l') =>
        sgn * (1 / 2 : ℝ) * w_q q m *
          (base_renorm.Z_loopPoly (emCovDerivHead j' k' l') m)⁻¹
    | none => 0
  have hc_sh_bdd : ∀ r : Fin 256, ∀ᶠ m : ℕ in atTop, |c_sh r m| ≤ B_sh r := by
    intro r
    refine Eventually.of_forall fun m ↦ ?_
    dsimp only [c_sh, B_sh]
    set q := equivCurv256.symm r
    by_cases hmm : isMM q
    · simp only [hmm, ↓reduceDIte]
      have hlo := hfig8_lo q.1 q.2.1 q.2.2.1 q.2.2.2
        hmm.2.1 hmm.2.2.1 hmm.2.2.2.1 hmm.2.2.2.2 m
      rw [hwired.hp_fig8 q.1 q.2.1 q.2.2.1 q.2.2.2
        hmm.2.1 hmm.2.2.1 hmm.2.2.2.1 hmm.2.2.2.2] at hlo
      have hZ_pos :=
        base_renorm.hZ_loopPoly_pos (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2) m
      have ha_pow_pos : 0 < a_lat m ^ p_c := pow_pos (ha_pos m) p_c
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_inv, abs_of_pos hZ_pos]
      have h1 : (1 / 2 : ℝ) * |w_q q m| *
            (base_renorm.Z_loopPoly (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2) m)⁻¹ =
          ((1 / 2 : ℝ) * (a_lat m ^ p_c * |w_q q m|)) /
            (a_lat m ^ p_c *
              base_renorm.Z_loopPoly (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2) m) := by
        field_simp [ha_pow_pos.ne', hZ_pos.ne']
      rw [h1, div_le_div_iff₀ (hc_fig8_pos.trans_le hlo) hc_fig8_pos]
      have hw_m := hw_bdd q m
      nlinarith
    · simp only [hmm, ↓reduceDIte, abs_zero]
      exact div_nonneg hB_curv0 hc_fig8_pos.le
  have hemSpec_nz : ∀ (q : Fin 4 × Fin 4 × Fin 4 × Fin 4) (sgn : ℝ)
      (j' k' l' : Fin 4),
      emSpec q = some (sgn, j', k', l') →
      (|sgn| = 1) ∧ j' ≠ 0 ∧ k' ≠ 0 ∧ l' ≠ 0 := by
    intro q sgn j' k' l' hsp_eq
    dsimp only [emSpec] at hsp_eq
    by_cases hdeg : q.1 = q.2.1 ∨ q.2.2.1 = q.2.2.2
    · simp [hdeg] at hsp_eq
    · simp only [hdeg, ↓reduceIte] at hsp_eq
      have hab : q.1 ≠ q.2.1 := fun h ↦ hdeg (Or.inl h)
      have hcd : q.2.2.1 ≠ q.2.2.2 := fun h ↦ hdeg (Or.inr h)
      by_cases ha0 : q.1 = 0
      · simp only [ha0, ↓reduceIte] at hsp_eq
        by_cases hcd0 : q.2.2.1 = 0 ∨ q.2.2.2 = 0
        · simp [hcd0] at hsp_eq
        · simp only [hcd0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsp_eq
          rcases hsp_eq with ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨by norm_num, fun hb0 ↦ hab (ha0.trans hb0.symm),
            fun hc0 ↦ hcd0 (Or.inl hc0), fun hd0 ↦ hcd0 (Or.inr hd0)⟩
      · simp only [ha0, ↓reduceIte] at hsp_eq
        by_cases hb0 : q.2.1 = 0
        · simp only [hb0, ↓reduceIte] at hsp_eq
          by_cases hcd0 : q.2.2.1 = 0 ∨ q.2.2.2 = 0
          · simp [hcd0] at hsp_eq
          · simp only [hcd0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsp_eq
            rcases hsp_eq with ⟨rfl, rfl, rfl, rfl⟩
            exact ⟨by norm_num, ha0,
              fun hc0 ↦ hcd0 (Or.inl hc0), fun hd0 ↦ hcd0 (Or.inr hd0)⟩
        · simp only [hb0, ↓reduceIte] at hsp_eq
          by_cases hc0 : q.2.2.1 = 0
          · simp only [hc0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsp_eq
            rcases hsp_eq with ⟨rfl, rfl, rfl, rfl⟩
            exact ⟨by norm_num, fun hd0 ↦ hcd (hc0.trans hd0.symm), ha0, hb0⟩
          · simp only [hc0, ↓reduceIte] at hsp_eq
            by_cases hd0 : q.2.2.2 = 0
            · simp only [hd0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsp_eq
              rcases hsp_eq with ⟨rfl, rfl, rfl, rfl⟩
              exact ⟨by norm_num, hc0, ha0, hb0⟩
            · simp [hd0] at hsp_eq
  have hc_dm_zero : ∀ r : Fin 256, Tendsto (c_dm r) atTop (𝓝 0) := by
    intro r
    set q := equivCurv256.symm r
    cases hem_r : emSpec q with
    | none =>
        have h0 : c_dm r = fun _ ↦ 0 := funext fun _ ↦ by simp [c_dm, q, hem_r]
        rw [h0]; exact tendsto_const_nhds
    | some val =>
        rcases val with ⟨sgn, j', k', l'⟩
        obtain ⟨hsgn1, hj0, hk0, hl0⟩ := hemSpec_nz q sgn j' k' l' hem_r
        have hmaj : Tendsto (fun m : ℕ ↦ (B_curv / c_em) * a_lat m) atTop (𝓝 0) := by
          simpa using ha_zero.const_mul (B_curv / c_em)
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall fun m ↦ ?_) hmaj)
        dsimp only [c_dm]
        rw [show equivCurv256.symm r = q from rfl, hem_r, Real.norm_eq_abs]
        have hlo := hem_lo j' k' l' hj0 hk0 hl0 m
        rw [hwired.hp_em j' k' l' hj0 hk0 hl0, pow_succ'] at hlo
        have hZ_pos := base_renorm.hZ_loopPoly_pos (emCovDerivHead j' k' l') m
        have ha_pos_m := ha_pos m
        have ha_pow_pos : 0 < a_lat m ^ p_c := pow_pos ha_pos_m p_c
        rw [abs_mul, abs_mul, abs_mul, hsgn1, one_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_inv, abs_of_pos hZ_pos]
        have h1 : (1 / 2 : ℝ) * |w_q q m| *
              (base_renorm.Z_loopPoly (emCovDerivHead j' k' l') m)⁻¹ =
            (((1 / 2 : ℝ) * (a_lat m ^ p_c * |w_q q m|)) /
              (a_lat m * a_lat m ^ p_c *
                base_renorm.Z_loopPoly (emCovDerivHead j' k' l') m)) * a_lat m := by
          field_simp [ha_pos_m.ne', ha_pow_pos.ne', hZ_pos.ne']
        rw [h1]
        refine mul_le_mul_of_nonneg_right ?_ ha_pos_m.le
        change _ / (a_lat m * a_lat m ^ p_uv (embedTag4D (.curvQuad 0 1 2 3)) *
          base_renorm.Z_loopPoly (emCovDerivHead j' k' l') m) ≤ B_curv / c_em
        rw [div_le_div_iff₀ (hc_em_pos.trans_le hlo) hc_em_pos]
        have hw_m := hw_bdd q m
        nlinarith
  have hev_tag : ∀ᶠ m : ℕ in atTop, swLevel (Sum.inl (.curvQuad i j k l)) ≤ m :=
    Filter.eventually_ge_atTop _
  have hev_f8 : ∀ᶠ m : ℕ in atTop, ∀ a b c d' : Fin 4,
      swLevel (embedLoopPoly4D (figEightHead a b c d')) ≤ m :=
    Filter.eventually_all.mpr fun a ↦ Filter.eventually_all.mpr fun b ↦
      Filter.eventually_all.mpr fun c ↦ Filter.eventually_all.mpr fun d' ↦
        Filter.eventually_ge_atTop _
  have hev_em : ∀ᶠ m : ℕ in atTop, ∀ j' k' l' : Fin 4,
      swLevel (embedLoopPoly4D (emCovDerivHead j' k' l')) ≤ m :=
    Filter.eventually_all.mpr fun j' ↦ Filter.eventually_all.mpr fun k' ↦
      Filter.eventually_all.mpr fun l' ↦ Filter.eventually_ge_atTop _
  refine ⟨256, c_sh, B_sh, γ_sh, v_sh, 256, c_dm, γ_dm', hc_sh_bdd, hc_dm_zero, ?_⟩
  filter_upwards [hev_tag, hev_f8, hev_em] with m hsw_tag hsw_fig8 hsw_em x U
  have hφ_curv_exp := hcurv_obs_eq i j k l m hsw_tag
  have hloop_all := curvQuadRaw_all256_cellRefl0_and_loopCombo
    (N := cube4 (twoLoopTorusSide M₁ K m)) C_carr.rep
  have hcurv_c0 := fun a b c d' ↦ continuous_latticeCurvQuadRaw_zero_fbtc
    C_carr R_aux (twoLoopTorusSide M₁ K m) a b c d'
  have hrem_shift : ∀ (q : Fin 4 × Fin 4 × Fin 4 × Fin 4)
      (y v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      icnrCurvQuadAllReflRem C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2
        (y + v) (shiftConfig v W) =
      icnrCurvQuadAllReflRem C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 y W := by
    intro q y v W
    have hraw_sh : ∀ (a b c d' : Fin 4)
        (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
        latticeCurvQuadRaw C_carr.rep a b c d' (z + v) (shiftConfig v W) =
          latticeCurvQuadRaw C_carr.rep a b c d' z W := by
      intro a b c d' z
      rw [← (hloop_all.2.1 a b c d').2.2.2.2 (z + v) (shiftConfig v W),
        ← (hloop_all.2.1 a b c d').2.2.2.2 z W]
      exact closedLoopPolyCombo_shift_fbtc C_carr.rep
        (figEightHead a b c d') (figEightMix a b c d') z v W
    have hcov_sh : ∀ (j' k' l' : Fin 4)
        (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
        icnrCurvQuadCovDerivRem C_carr.rep j' k' l' (z + v) (shiftConfig v W) =
          icnrCurvQuadCovDerivRem C_carr.rep j' k' l' z W := by
      intro j' k' l' z
      rw [← (hloop_all.2.2.2.1 j' k' l').2.2.2.2 (z + v) (shiftConfig v W),
        ← (hloop_all.2.2.2.1 j' k' l').2.2.2.2 z W]
      exact closedLoopPolyCombo_shift_fbtc C_carr.rep
        (emCovDerivHead j' k' l') (emCovDerivMix j' k' l') z v W
    have hs0 : shiftSite4D (y + v) 0 = shiftSite4D y 0 + v := by
      rw [shiftSite4D_eq_add_single, shiftSite4D_eq_add_single, add_right_comm]
    unfold icnrCurvQuadAllReflRem
    by_cases h1 : q.1 = q.2.1 ∨ q.2.2.1 = q.2.2.2
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : q.1 = 0
      · simp only [h2, ↓reduceIte]
        by_cases h2b : q.2.2.1 = 0 ∨ q.2.2.2 = 0
        · simp [h2b]
        · simp only [h2b, ↓reduceIte]; exact hcov_sh _ _ _ y
      · simp only [h2, ↓reduceIte]
        by_cases h3 : q.2.1 = 0
        · simp only [h3, ↓reduceIte]
          by_cases h3b : q.2.2.1 = 0 ∨ q.2.2.2 = 0
          · simp [h3b]
          · simp only [h3b, ↓reduceIte, hcov_sh]
        · simp only [h3, ↓reduceIte]
          by_cases h4 : q.2.2.1 = 0
          · simp only [h4, ↓reduceIte]; exact hcov_sh _ _ _ y
          · simp only [h4, ↓reduceIte]
            by_cases h5 : q.2.2.2 = 0
            · simp only [h5, ↓reduceIte, hcov_sh]
            · simp only [h5, ↓reduceIte, hs0, hraw_sh]
  have hrem_cont0 : ∀ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      Continuous (icnrCurvQuadAllReflRem C_carr.rep
        q.1 q.2.1 q.2.2.1 q.2.2.2
        (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) := by
    intro q
    have hcov_c : ∀ {j' k' l' : Fin 4}, j' ≠ 0 → k' ≠ 0 → l' ≠ 0 →
        Continuous (icnrCurvQuadCovDerivRem C_carr.rep j' k' l'
          (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) := by
      intro j' k' l' hj' hk' hl'
      have heq : icnrCurvQuadCovDerivRem C_carr.rep j' k' l'
          (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m))) =
          icnrInrCombo C_carr R_aux base_renorm
            (Sum.inr (Sum.inl (emCovDerivHead j' k' l'))) m 0 := by
        funext U'
        dsimp only [icnrInrCombo]
        rw [hwired.hem_mix j' k' l' hj' hk' hl' m,
          (hloop_all.2.2.2.1 j' k' l').2.2.2.2 0 U']
      rw [heq]
      exact continuous_icnrInrCombo_zero_fbtc C_carr R_aux (twoLoopTorusSide M₁ K)
        base_renorm (Sum.inr (Sum.inl (emCovDerivHead j' k' l'))) m
    unfold icnrCurvQuadAllReflRem
    by_cases h1 : q.1 = q.2.1 ∨ q.2.2.1 = q.2.2.2
    · simp only [h1, ↓reduceIte]; exact continuous_const
    · simp only [h1, ↓reduceIte]
      have hab : q.1 ≠ q.2.1 := fun h ↦ h1 (Or.inl h)
      have hcd : q.2.2.1 ≠ q.2.2.2 := fun h ↦ h1 (Or.inr h)
      by_cases h2 : q.1 = 0
      · simp only [h2, ↓reduceIte]
        by_cases h2b : q.2.2.1 = 0 ∨ q.2.2.2 = 0
        · simp only [h2b, ↓reduceIte]; exact continuous_const
        · simp only [h2b, ↓reduceIte]
          exact hcov_c (fun hb ↦ hab (h2.trans hb.symm))
            (fun hc ↦ h2b (Or.inl hc)) (fun hd ↦ h2b (Or.inr hd))
      · simp only [h2, ↓reduceIte]
        by_cases h3 : q.2.1 = 0
        · simp only [h3, ↓reduceIte]
          by_cases h3b : q.2.2.1 = 0 ∨ q.2.2.2 = 0
          · simp only [h3b, ↓reduceIte]; exact continuous_const
          · simp only [h3b, ↓reduceIte]
            exact (hcov_c h2 (fun hc ↦ h3b (Or.inl hc))
              (fun hd ↦ h3b (Or.inr hd))).neg
        · simp only [h3, ↓reduceIte]
          by_cases h4 : q.2.2.1 = 0
          · simp only [h4, ↓reduceIte]
            exact hcov_c (fun hd ↦ hcd (h4.trans hd.symm)) h2 h3
          · simp only [h4, ↓reduceIte]
            by_cases h5 : q.2.2.2 = 0
            · simp only [h5, ↓reduceIte]; exact (hcov_c h4 h2 h3).neg
            · simp only [h5, ↓reduceIte]
              have hsh_c : Continuous
                  (fun W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
                    latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2
                      (shiftSite4D 0 0) W) := by
                have hraw_sh : ∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G,
                    latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2
                      (shiftSite4D 0 0) W =
                    latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2
                      0 (shiftConfig (-(shiftSite4D 0 0)) W) := by
                  intro W
                  rw [← (hloop_all.2.1 q.1 q.2.1 q.2.2.1 q.2.2.2).2.2.2.2 _ W,
                    ← (hloop_all.2.1 q.1 q.2.1 q.2.2.1 q.2.2.2).2.2.2.2 0 _]
                  have hs := closedLoopPolyCombo_shift_fbtc C_carr.rep
                    (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2)
                    (figEightMix q.1 q.2.1 q.2.2.1 q.2.2.2)
                    (shiftSite4D 0 0) (-(shiftSite4D 0 0)) W
                  rw [add_neg_cancel] at hs
                  exact hs.symm
                rw [funext hraw_sh]
                exact (hcurv_c0 q.1 q.2.1 q.2.2.1 q.2.2.2).comp
                  (continuous_shiftConfig_fbtc (-(shiftSite4D 0 0)))
              exact hsh_c.sub (hcurv_c0 q.1 q.2.1 q.2.2.1 q.2.2.2)
  have hpart_diff : cellRefl0SymPartner (θ_sign (Sum.inl (.curvQuad i j k l)))
        (φ_sc (Sum.inl (.curvQuad i j k l)) m) x U -
      φ_sc (Sum.inl (.curvQuad i j k l)) m x U =
      ∑ r : Fin 256,
        ((1 / 2 : ℝ) * w_q (equivCurv256.symm r) m) *
          centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (icnrCurvQuadAllReflRem C_carr.rep
              (equivCurv256.symm r).1 (equivCurv256.symm r).2.1
              (equivCurv256.symm r).2.2.1 (equivCurv256.symm r).2.2.2) x U := by
    unfold cellRefl0SymPartner
    rw [hφ_curv_exp x U, hφ_curv_exp (cellRefl0 x) (reflLinkConfig0 U)]
    have hmul_sum : θ_sign (Sum.inl (.curvQuad i j k l)) *
          (∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4, w_q q m *
            centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2)
              (cellRefl0 x) (reflLinkConfig0 U)) =
        ∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4, w_q q m *
          (tagThetaSign4D (.curvQuad q.1 q.2.1 q.2.2.1 q.2.2.2) *
            centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2)
              (cellRefl0 x) (reflLinkConfig0 U)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hpq := hw_par q m
      linear_combination
        centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2)
          (cellRefl0 x) (reflLinkConfig0 U) * hpq
    rw [hmul_sum]
    have hhalf_sub : (1 / 2 : ℝ) *
          ((∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4, w_q q m *
              centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2) x U) +
            (∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4, w_q q m *
              (tagThetaSign4D (.curvQuad q.1 q.2.1 q.2.2.1 q.2.2.2) *
                centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2)
                  (cellRefl0 x) (reflLinkConfig0 U)))) -
        (∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4, w_q q m *
          centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2) x U) =
        ∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4, ((1 / 2 : ℝ) * w_q q m) *
          (tagThetaSign4D (.curvQuad q.1 q.2.1 q.2.2.1 q.2.2.2) *
            centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2)
              (cellRefl0 x) (reflLinkConfig0 U) -
          centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2) x U) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hhalf_sub, ← Equiv.sum_comp equivCurv256.symm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    set q := equivCurv256.symm r
    have hraw_sh : ∀ (y v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
        (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
        latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2
          (y + v) (shiftConfig v W) =
        latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 y W := by
      intro y v W
      rw [← (hloop_all.2.1 q.1 q.2.1 q.2.2.1 q.2.2.2).2.2.2.2 (y + v) (shiftConfig v W),
        ← (hloop_all.2.1 q.1 q.2.1 q.2.2.1 q.2.2.2).2.2.2.2 y W]
      exact closedLoopPolyCombo_shift_fbtc C_carr.rep
        (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2)
        (figEightMix q.1 q.2.1 q.2.2.1 q.2.2.2) y v W
    have hcs_rel := centredShiftScale_cellRefl0_of_shift_add_rem hs_cont hs_conj hs_inv
      1 (β_sc m) (tagThetaSign4D (.curvQuad q.1 q.2.1 q.2.2.1 q.2.2.2)) 0
      (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2)
      (icnrCurvQuadAllReflRem C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2)
      (hcurv_c0 q.1 q.2.1 q.2.2.1 q.2.2.2) (hrem_cont0 q) hraw_sh (hrem_shift q)
      (fun y W ↦ by rw [add_zero]; exact hloop_all.1 q.1 q.2.1 q.2.2.1 q.2.2.2 y W)
      x U
    rw [add_zero] at hcs_rel
    rw [hcs_rel, add_sub_cancel_left]
  rw [hpart_diff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  set q := equivCurv256.symm r
  have hcs_zero : centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
      (fun _ _ ↦ (0 : ℝ)) x U = 0 := by
    unfold centredShiftScale aff fieldMean
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs_cont (β_sc m)
      (cube4 (twoLoopTorusSide M₁ K m)), sub_self, mul_zero]
  have hem_match : ∀ (sgn : ℝ) (j' k' l' : Fin 4),
      j' ≠ 0 → k' ≠ 0 → l' ≠ 0 →
      icnrCurvQuadAllReflRem (N := cube4 (twoLoopTorusSide M₁ K m))
          C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 =
        (fun y W ↦ sgn * icnrCurvQuadCovDerivRem C_carr.rep j' k' l' y W) →
      ((1 / 2 : ℝ) * w_q q m) *
        centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (icnrCurvQuadAllReflRem C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2) x U =
      (sgn * (1 / 2 : ℝ) * w_q q m *
        (base_renorm.Z_loopPoly (emCovDerivHead j' k' l') m)⁻¹) *
        φ_sc (embedLoopPoly4D (emCovDerivHead j' k' l')) m x U := by
    intro sgn j' k' l' hj' hk' hl' hrem_eq
    have hZ_ne := (base_renorm.hZ_loopPoly_pos (emCovDerivHead j' k' l') m).ne'
    have hobs_em := hinr_obs_eq (Sum.inr (Sum.inl (emCovDerivHead j' k' l'))) m
      (hsw_em j' k' l') x U
    have hcombo_eq : icnrInrCombo (N := cube4 (twoLoopTorusSide M₁ K m))
        C_carr R_aux base_renorm (Sum.inr (Sum.inl (emCovDerivHead j' k' l'))) m =
        icnrCurvQuadCovDerivRem C_carr.rep j' k' l' := by
      funext y W
      dsimp only [icnrInrCombo]
      rw [hwired.hem_mix j' k' l' hj' hk' hl' m]
      exact (hloop_all.2.2.2.1 j' k' l').2.2.2.2 y W
    rw [hcombo_eq] at hobs_em
    have hcov_c : Continuous (icnrCurvQuadCovDerivRem C_carr.rep j' k' l'
        (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) := by
      rw [← hcombo_eq]
      exact continuous_icnrInrCombo_zero_fbtc C_carr R_aux (twoLoopTorusSide M₁ K)
        base_renorm (Sum.inr (Sum.inl (emCovDerivHead j' k' l'))) m
    have hlin := centredShiftScale_affine_fbtc hs_cont 1 (β_sc m) sgn 0
      (icnrCurvQuadCovDerivRem C_carr.rep j' k' l') hcov_c x U
    simp only [sub_zero, one_mul] at hlin
    have hemb : embedLoopPoly4D (emCovDerivHead j' k' l') =
        Sum.inr (Sum.inr (Sum.inl (emCovDerivHead j' k' l'))) := rfl
    rw [hemb, hrem_eq, hlin, hobs_em]
    field_simp [hZ_ne]
  by_cases hdeg : q.1 = q.2.1 ∨ q.2.2.1 = q.2.2.2
  · have hmm_f : ¬ isMM q := fun hm ↦ hm.1 hdeg
    have hem_n : emSpec q = none := by
      unfold emSpec; dsimp only; exact ite_eq_left_iff.mpr fun h ↦ absurd hdeg h
    have hrem0 : icnrCurvQuadAllReflRem (N := cube4 (twoLoopTorusSide M₁ K m))
        C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 = fun _ _ ↦ 0 := by
      funext y W; unfold icnrCurvQuadAllReflRem
      exact ite_eq_left_iff.mpr fun h ↦ absurd hdeg h
    dsimp only [c_sh, c_dm]
    rw [show equivCurv256.symm r = q from rfl, hrem0, hcs_zero, mul_zero]
    simp [hmm_f, hem_n]
  · have hab : q.1 ≠ q.2.1 := fun h ↦ hdeg (Or.inl h)
    have hcd : q.2.2.1 ≠ q.2.2.2 := fun h ↦ hdeg (Or.inr h)
    by_cases ha0 : q.1 = 0
    · have hmm_f : ¬ isMM q := fun hm ↦ hm.2.1 ha0
      by_cases hcd0 : q.2.2.1 = 0 ∨ q.2.2.2 = 0
      · have hem_n : emSpec q = none := by
          unfold emSpec; dsimp only
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
          simp only [ha0, hcd0, ↓reduceIte]
        have hrem0 : icnrCurvQuadAllReflRem (N := cube4 (twoLoopTorusSide M₁ K m))
            C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 = fun _ _ ↦ 0 := by
          funext y W; unfold icnrCurvQuadAllReflRem
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
          simp only [ha0, hcd0, ↓reduceIte]
        dsimp only [c_sh, c_dm]
        rw [show equivCurv256.symm r = q from rfl, hrem0, hcs_zero, mul_zero]
        simp [hmm_f, hem_n]
      · have hem_s : emSpec q = some (1, q.2.1, q.2.2.1, q.2.2.2) := by
          unfold emSpec; dsimp only
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
          simp only [ha0, hcd0, ↓reduceIte]
        have hrem_e : icnrCurvQuadAllReflRem (N := cube4 (twoLoopTorusSide M₁ K m))
            C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 =
            fun y W ↦ 1 * icnrCurvQuadCovDerivRem C_carr.rep
              q.2.1 q.2.2.1 q.2.2.2 y W := by
          funext y W; unfold icnrCurvQuadAllReflRem
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
          simp only [ha0, hcd0, ↓reduceIte]; ring
        dsimp only [c_sh, c_dm, γ_dm']
        rw [show equivCurv256.symm r = q from rfl, hem_s]
        simp only [hmm_f, ↓reduceDIte, zero_mul, zero_add]
        exact hem_match 1 q.2.1 q.2.2.1 q.2.2.2
          (fun hb0 ↦ hab (ha0.trans hb0.symm))
          (fun hc0 ↦ hcd0 (Or.inl hc0)) (fun hd0 ↦ hcd0 (Or.inr hd0)) hrem_e
    · by_cases hb0 : q.2.1 = 0
      · have hmm_f : ¬ isMM q := fun hm ↦ hm.2.2.1 hb0
        by_cases hcd0 : q.2.2.1 = 0 ∨ q.2.2.2 = 0
        · have hem_n : emSpec q = none := by
            unfold emSpec; dsimp only
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
            simp only [ha0, hb0, hcd0, ↓reduceIte]
          have hrem0 : icnrCurvQuadAllReflRem (N := cube4 (twoLoopTorusSide M₁ K m))
              C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 = fun _ _ ↦ 0 := by
            funext y W; unfold icnrCurvQuadAllReflRem
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
            simp only [ha0, hb0, hcd0, ↓reduceIte]
          dsimp only [c_sh, c_dm]
          rw [show equivCurv256.symm r = q from rfl, hrem0, hcs_zero, mul_zero]
          simp [hmm_f, hem_n]
        · have hem_s : emSpec q = some (-1, q.1, q.2.2.1, q.2.2.2) := by
            unfold emSpec; dsimp only
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
            simp only [ha0, hb0, hcd0, ↓reduceIte]
          have hrem_e : icnrCurvQuadAllReflRem (N := cube4 (twoLoopTorusSide M₁ K m))
              C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 =
              fun y W ↦ (-1) * icnrCurvQuadCovDerivRem C_carr.rep
                q.1 q.2.2.1 q.2.2.2 y W := by
            funext y W; unfold icnrCurvQuadAllReflRem
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
            simp only [ha0, hb0, hcd0, ↓reduceIte]; ring
          dsimp only [c_sh, c_dm, γ_dm']
          rw [show equivCurv256.symm r = q from rfl, hem_s]
          simp only [hmm_f, ↓reduceDIte, zero_mul, zero_add]
          exact hem_match (-1) q.1 q.2.2.1 q.2.2.2 ha0
            (fun hc0 ↦ hcd0 (Or.inl hc0)) (fun hd0 ↦ hcd0 (Or.inr hd0)) hrem_e
      · by_cases hc0 : q.2.2.1 = 0
        · have hmm_f : ¬ isMM q := fun hm ↦ hm.2.2.2.1 hc0
          have hem_s : emSpec q = some (1, q.2.2.2, q.1, q.2.1) := by
            unfold emSpec; dsimp only
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
            simp only [ha0, hb0, hc0, ↓reduceIte]
          have hrem_e : icnrCurvQuadAllReflRem (N := cube4 (twoLoopTorusSide M₁ K m))
              C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 =
              fun y W ↦ 1 * icnrCurvQuadCovDerivRem C_carr.rep
                q.2.2.2 q.1 q.2.1 y W := by
            funext y W; unfold icnrCurvQuadAllReflRem
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
            simp only [ha0, hb0, hc0, ↓reduceIte]; ring
          dsimp only [c_sh, c_dm, γ_dm']
          rw [show equivCurv256.symm r = q from rfl, hem_s]
          simp only [hmm_f, ↓reduceDIte, zero_mul, zero_add]
          exact hem_match 1 q.2.2.2 q.1 q.2.1
            (fun hd0 ↦ hcd (hc0.trans hd0.symm)) ha0 hb0 hrem_e
        · by_cases hd0 : q.2.2.2 = 0
          · have hmm_f : ¬ isMM q := fun hm ↦ hm.2.2.2.2 hd0
            have hem_s : emSpec q = some (-1, q.2.2.1, q.1, q.2.1) := by
              unfold emSpec; dsimp only
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
              simp only [ha0, hb0, hc0, hd0, ↓reduceIte]
            have hrem_e : icnrCurvQuadAllReflRem (N := cube4 (twoLoopTorusSide M₁ K m))
                C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 =
                fun y W ↦ (-1) * icnrCurvQuadCovDerivRem C_carr.rep
                  q.2.2.1 q.1 q.2.1 y W := by
              funext y W; unfold icnrCurvQuadAllReflRem
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
              simp only [ha0, hb0, hc0, hd0, ↓reduceIte]; ring
            dsimp only [c_sh, c_dm, γ_dm']
            rw [show equivCurv256.symm r = q from rfl, hem_s]
            simp only [hmm_f, ↓reduceDIte, zero_mul, zero_add]
            exact hem_match (-1) q.2.2.1 q.1 q.2.1 hc0 ha0 hb0 hrem_e
          · have hmm_t : isMM q := ⟨hdeg, ha0, hb0, hc0, hd0⟩
            have hem_n : emSpec q = none := by
              unfold emSpec; dsimp only
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
              simp only [ha0, hb0, hc0, hd0, ↓reduceIte]
            have hZ_ne :=
              (base_renorm.hZ_loopPoly_pos
                (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2) m).ne'
            have hobs_f8 : ∀ y' W',
                φ_sc (embedLoopPoly4D
                  (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2)) m y' W' =
                base_renorm.Z_loopPoly (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2) m *
                  centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                    (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2) y' W' := by
              intro y' W'
              have ho := hinr_obs_eq
                (Sum.inr (Sum.inl (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2))) m
                (hsw_fig8 q.1 q.2.1 q.2.2.1 q.2.2.2) y' W'
              have hc_eq : icnrInrCombo (N := cube4 (twoLoopTorusSide M₁ K m))
                  C_carr R_aux base_renorm
                  (Sum.inr (Sum.inl (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2))) m =
                  latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 := by
                funext z' V'
                dsimp only [icnrInrCombo]
                rw [hwired.hfig8_mix q.1 q.2.1 q.2.2.1 q.2.2.2 ha0 hb0 hc0 hd0 m]
                exact (hloop_all.2.1 q.1 q.2.1 q.2.2.1 q.2.2.2).2.2.2.2 z' V'
              rw [hc_eq] at ho
              have hemb : embedLoopPoly4D (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2) =
                  Sum.inr (Sum.inr (Sum.inl (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2))) :=
                rfl
              rwa [hemb]
            have hrem_m : icnrCurvQuadAllReflRem (N := cube4 (twoLoopTorusSide M₁ K m))
                C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 = fun y W ↦
                latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2
                  (shiftSite4D y 0) W -
                latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 y W := by
              funext y W; unfold icnrCurvQuadAllReflRem
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
              simp only [ha0, hb0, hc0, hd0, ↓reduceIte]
            have hidx1 : x + idxSite (cube4 (twoLoopTorusSide M₁ K m)) (Pi.single 0 1) =
                shiftSite4D x 0 := by
              rw [shiftSite4D_eq_add_single]
              congr 1; funext ν
              by_cases hν : ν = 0
              · subst hν; simp [idxSite]
              · simp [idxSite, hν]
            have hcs_diff : centredShiftScale s_sc 1 (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))
                (icnrCurvQuadAllReflRem C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2) x U =
                centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2)
                  (shiftSite4D x 0) U -
                centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2) x U := by
              rw [hrem_m]
              unfold centredShiftScale aff fieldMean
              have hraw_sh : ∀ (y v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
                  (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
                  latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2
                    (y + v) (shiftConfig v W) =
                  latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 y W := by
                intro y v W
                rw [← (hloop_all.2.1 q.1 q.2.1 q.2.2.1 q.2.2.2).2.2.2.2
                    (y + v) (shiftConfig v W),
                  ← (hloop_all.2.1 q.1 q.2.1 q.2.2.1 q.2.2.2).2.2.2.2 y W]
                exact closedLoopPolyCombo_shift_fbtc C_carr.rep
                  (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2)
                  (figEightMix q.1 q.2.1 q.2.2.1 q.2.2.2) y v W
              have hsh_c : Continuous
                  (fun W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
                    latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2
                      (shiftSite4D 0 0) W) := by
                have heq0 : (fun W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
                    latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2
                      (shiftSite4D 0 0) W) =
                    fun W ↦ latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2
                      0 (shiftConfig (-(shiftSite4D 0 0)) W) := funext fun W ↦ by
                  have hs := hraw_sh (shiftSite4D 0 0) (-(shiftSite4D 0 0)) W
                  rw [add_neg_cancel] at hs; exact hs.symm
                rw [heq0]
                exact (hcurv_c0 q.1 q.2.1 q.2.2.1 q.2.2.2).comp
                  (continuous_shiftConfig_fbtc (-(shiftSite4D 0 0)))
              rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs_cont (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m)) hsh_c
                (hcurv_c0 q.1 q.2.1 q.2.2.1 q.2.2.2),
                ymExpect4D_site_const s_sc (β_sc m)
                  (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2)
                  hraw_sh (shiftSite4D 0 0)]
              ring
            dsimp only [c_sh, c_dm, γ_sh, v_sh]
            rw [show equivCurv256.symm r = q from rfl, hem_n]
            simp only [hmm_t, ↓reduceDIte, zero_mul, add_zero]
            rw [hidx1, hcs_diff, hobs_f8 (shiftSite4D x 0) U, hobs_f8 x U]
            field_simp [hZ_ne]

/-- **`FBTC1c` (`hrefl_sc_asymp_freeBaseTower_of_fullMeasureCollar_clause13`):**
    Discharges Kind-5 Conjunct `#16` (`hrefl_sc_asymp`,
    `IdentityCoverClusterDischarge4D:482–495`) across **every `n : ℕ` and every
    `αs : Fin n → FullChannelIdx4D`** for **every** free base tower `b : CurvatureRenormTower4D`
    and **every** free UV exponent map `p_uv : FullChannelIdx4D → ℕ` satisfying
    `HasPolyBoundedRenormMultipliers4D`, `IsReflWiredRenormPackage4D`, and
    `Tendsto b.Z_trace_mix atTop (𝓝 z_tr)`, directly from `#6–#9` + `#13` (full-measure
    separated-annulus Weibull collar, naming no exterior `W` and no `ballCondExpect`). -/
theorem hrefl_sc_asymp_freeBaseTower_of_fullMeasureCollar_clause13
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf z_tr γ_lf M_mgf r_UV : ℝ}
    (hℓ : 0 < ℓ_conf) (hγ_lf : 0 < γ_lf) (hM_mgf : 1 ≤ M_mgf) (hr_uv : 0 < r_UV)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (hK_top : Tendsto K atTop atTop)
    (b : CurvatureRenormTower4D)
    (hZ_tr_lim : Tendsto b.Z_trace_mix atTop (𝓝 z_tr))
    (hpoly : HasPolyBoundedRenormMultipliers4D
      (L.carrier.wilsonPlaq 1) L.repDim d_F (twoLoopSpacing ℓ_conf M₁) b)
    (L_weib p_uv : FullChannelIdx4D → ℕ)
    (c_weib : FullChannelIdx4D → ℝ)
    (hc_weib_nn : ∀ α : FullChannelIdx4D, 0 ≤ c_weib α)
    {Higher : Type} {higherRank : Higher → ℕ}
    (higherEmbed : (Σ h : Higher, Fin (4 ^ higherRank h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D))
    (hwired : IsReflWiredRenormPackage4D L.carrier F_faith.rep M₁ K
      (twoLoopSpacing ℓ_conf M₁) b p_uv higherEmbed)
    (hcollar13 :
      letI : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
      ∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
        0 < δ → δ ≤ r_UV →
        ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let R_m := uvAnnulusRadius δ a_m
          ∀ σ : Fin n → Site4D (cube4 M_m),
            (∀ i j : Fin n, i ≠ j →
              δ / 3 ≤ a_m * (torusInfDist M_m (σ i) (σ j) : ℝ)) →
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
                (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤
                  M_mgf ^ n ∧
              ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
                C_lf_joint * Real.exp (-(γ_lf * (R_m : ℝ))))
    (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n) :
    letI : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
    Tendsto (fun m : ℕ ↦
      let M_m := twoLoopTorusSide M₁ K m
      let a_m := twoLoopSpacing ℓ_conf M₁ m
      latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
          (fun i ↦ cellRefl0SymPartner (kroneckerThetaSign higherEmbed (αs i))
            (centredShiftScale F_sc.wilsonPlaq
              (1 * a_m⁻¹ ^ (p_uv (αs i)))
              (β_sc m) (cube4 M_m) (ψ_sc (αs i) m))) F_s.1 -
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
          (fun i ↦ centredShiftScale F_sc.wilsonPlaq
            (1 * a_m⁻¹ ^ (p_uv (αs i)))
            (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) F_s.1)
      atTop (𝓝 0) := by
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
    ⟨(twoLoopTorusSide_pos hM₁ K m).ne'⟩
  let N_lat := twoLoopTorusSide M₁ K
  let a_lat := twoLoopSpacing ℓ_conf M₁
  let β_G := twoLoopBetaSchedule G L β_cross δβ
  let base_rl := freeBaseRenorm4D L F_faith M₁ β_cross δβ K b
  let φ_0pp := fun j : ℕ ↦ rescaledCubeField L.carrier
    (canonicalCubeScale (killingRatio L) a_lat j) (β_G j) (cube4 (N_lat j))
  let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv
  let θ_sign := kroneckerThetaSign higherEmbed
  let B_raw : FullChannelIdx4D → ℕ → ℝ := fun α m ↦ siteZeroSupNorm (ψ_sc α m)
  have hsp := twoLoopSpacing_properties hℓ hM₁
  have hpkg := kroneckerSectorPackage_laws higherRank higherEmbed
  have hrl := riemLoopCenteredRenormTower4D_laws L.carrier F_faith.rep N_lat β_G b φ_0pp
    (fun m x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).1)
    (fun m x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).2)
  have hraw_laws := fun α m ↦ idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_rl
    p_uv α m
  have hsup := fun (α : FullChannelIdx4D) (m : ℕ) ↦
    siteZeroSupNorm_laws (ψ_sc α m) ((hraw_laws α m).1 0)
  have hB_nn : ∀ α m, 0 ≤ B_raw α m := fun α m ↦ (hsup α m).1
  have hψ_bdd : ∀ (α : FullChannelIdx4D) (m : ℕ) (U : Link4D (cube4 (N_lat m)) → G),
      |ψ_sc α m 0 U| ≤ B_raw α m := fun α m U ↦ (hsup α m).2.1 U
  have hB_sub : ∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c →
      ∀ᶠ m : ℕ in atTop, B_raw α m ≤ Real.exp (c / a_lat m) :=
    fun α {_} hc ↦ idcRawField_subExp_of_polyBoundedMultipliers L F_faith hℓ M₁
      β_cross δβ K b hZ_tr_lim hpoly p_uv α hc
  have huv := mcJointWeibull_shell_and_e0prime_of_annulus_mgf F_sc hℓ hγ_lf hM_mgf hr_uv
    K hK_top β_sc (fun m ↦ m) (tendsto_natCast_mul_twoLoopSpacing hℓ M₁) L_weib p_uv
    (fun _ ↦ 1) c_weib B_raw hc_weib_nn hB_nn hB_sub ψ_sc
    (fun α m z ↦ (hraw_laws α m).1 z)
    (fun α m x v U ↦ (hraw_laws α m).2.1 x v U) hψ_bdd
    (fun α m z U₁ U₂ h ↦ (hraw_laws α m).2.2 z U₁ U₂ h) hcollar13
  let φ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (N_lat m)) →
      (Link4D (cube4 (N_lat m)) → G) → ℝ := fun α m ↦
    centredShiftScale F_sc.wilsonPlaq (1 * (a_lat m)⁻¹ ^ (p_uv α))
      (β_sc m) (cube4 (N_lat m)) (ψ_sc α m)
  have hφ_sc_cont : ∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      Continuous (φ_sc α m x) :=
    fun α m x ↦ continuous_const.mul (((hraw_laws α m).1 x).sub continuous_const)
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G F_sc.rep
  have hs_conj : ∀ g u : G, F_sc.wilsonPlaq (g * u * g⁻¹) = F_sc.wilsonPlaq u :=
    charPlaq_conj G F_sc.rep
  have hs_inv : ∀ u : G, F_sc.wilsonPlaq u⁻¹ = F_sc.wilsonPlaq u :=
    charPlaq_inv G F_sc.rep
  have hprim18 := (idcRawField_and_schwinger_refl_exact_on_primary18 L F_sc F_faith
    hplaq ℓ_conf M₁ β_cross δβ β_sc K base_rl p_uv θ_sign hpkg.1).2.1
  have hinr_obs_eq : ∀ (s : DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D)
      (m : ℕ), idcSwitchLevel b (Sum.inr s) ≤ m →
      ∀ (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
        φ_sc (Sum.inr s) m x U =
          (match s with
           | Sum.inl w => b.Z_poly w m
           | Sum.inr (Sum.inl p) => b.Z_loopPoly p m
           | Sum.inr (Sum.inr p) => b.Z_auxLoop p m) *
          centredShiftScale F_sc.wilsonPlaq 1 (β_sc m) (cube4 (N_lat m))
            (icnrInrCombo L.carrier F_faith.rep b s m) x U := by
    intro s m hsw x U
    have hsw_rl : idcSwitchLevel base_rl (Sum.inr s) ≤ m := by
      change idcSwitchLevel
        (riemLoopCenteredRenormTower4D L.carrier F_faith.rep N_lat β_G b) (Sum.inr s) ≤ m
      rwa [hrl.2.2.1]
    have ha_ne : a_lat m ≠ 0 := (hsp.1 m).ne'
    have hcancel : (1 * (a_lat m)⁻¹ ^ p_uv (Sum.inr s)) *
        (a_lat m ^ p_uv (Sum.inr s)) = 1 := by
      rw [one_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ ha_ne)]
    dsimp only [φ_sc, ψ_sc]
    have hraw_eq : idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv (Sum.inr s) m =
        fun y W ↦
          (a_lat m ^ p_uv (Sum.inr s) *
            (match s with
             | Sum.inl w => b.Z_poly w m
             | Sum.inr (Sum.inl p) => b.Z_loopPoly p m
             | Sum.inr (Sum.inr p) => b.Z_auxLoop p m)) *
          (icnrInrCombo L.carrier F_faith.rep b s m y W -
            (match s with
             | Sum.inl w => base_rl.c_poly w m
             | Sum.inr (Sum.inl p) => base_rl.c_loopPoly p m
             | Sum.inr (Sum.inr p) => base_rl.c_auxLoop p m)) := by
      let P_rl := riemLoopCenteredRenormTower4D L.carrier F_faith.rep N_lat β_G b
      have hZp : P_rl.Z_poly = b.Z_poly := rfl
      have hMp : P_rl.polyMix = b.polyMix := rfl
      have hZl : P_rl.Z_loopPoly = b.Z_loopPoly := rfl
      have hMl : P_rl.loopPolyMix = b.loopPolyMix := rfl
      have hZa : P_rl.Z_auxLoop = b.Z_auxLoop := rfl
      have hMa : P_rl.auxLoopMix = b.auxLoopMix := rfl
      funext y W
      unfold idcRawField
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hsw_rl h]
      change a_lat m ^ p_uv (Sum.inr s) *
          latticeChannelObs4D L.carrier F_faith.rep N_lat _
            (mcMixCenteredRenormTower4D L.carrier N_lat β_G P_rl) (Sum.inr s) m y W = _
      rw [hrl.1]
      rcases s with w | (p | p)
      · simp only [latticeChannelObs4D, icnrInrCombo]; rw [hZp, hMp]; ring
      · simp only [latticeChannelObs4D, icnrInrCombo]; rw [hZl, hMl]; ring
      · simp only [latticeChannelObs4D, icnrInrCombo]; rw [hZa, hMa]; ring
    rw [hraw_eq, centredShiftScale_affine_fbtc hs_cont _ _ _ _
      (icnrInrCombo L.carrier F_faith.rep b s m)
      (continuous_icnrInrCombo_zero_fbtc L.carrier F_faith.rep N_lat b s m),
      ← mul_assoc, hcancel, one_mul]
  have hcurv_obs_eq : ∀ (i j k l : Fin 4) (m : ℕ),
      idcSwitchLevel b (Sum.inl (.curvQuad i j k l)) ≤ m →
      ∀ (y : Site4D (cube4 (N_lat m))) (W : Link4D (cube4 (N_lat m)) → G),
        φ_sc (Sum.inl (.curvQuad i j k l)) m y W =
          ∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
            ((if q = (i, j, k, l) then riemSymCurvZ b.Z_curvQuad i j k l m else 0) +
              riemSymCurvMix b.curvQuadMix i j k l m q.1 q.2.1 q.2.2.1 q.2.2.2) *
            centredShiftScale F_sc.wilsonPlaq 1 (β_sc m) (cube4 (N_lat m))
              (latticeCurvQuadRaw L.carrier.rep q.1 q.2.1 q.2.2.1 q.2.2.2) y W := by
    intro i j k l m hsw y W
    have hsw_rl : idcSwitchLevel base_rl (Sum.inl (.curvQuad i j k l)) ≤ m := by
      change idcSwitchLevel
        (riemLoopCenteredRenormTower4D L.carrier F_faith.rep N_lat β_G b)
        (Sum.inl (.curvQuad i j k l)) ≤ m
      rwa [hrl.2.2.1]
    have ha_ne : a_lat m ≠ 0 := (hsp.1 m).ne'
    have hcancel : (1 * (a_lat m)⁻¹ ^ p_uv (Sum.inl (.curvQuad i j k l))) *
        a_lat m ^ p_uv (Sum.inl (.curvQuad i j k l)) = 1 := by
      rw [one_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ ha_ne)]
    let w_q : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → ℝ := fun q ↦
      (if q = (i, j, k, l) then riemSymCurvZ b.Z_curvQuad i j k l m else 0) +
        riemSymCurvMix b.curvQuadMix i j k l m q.1 q.2.1 q.2.2.1 q.2.2.2
    have hraw_eq : ψ_sc (Sum.inl (.curvQuad i j k l)) m =
        fun z V ↦ (∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
            (a_lat m ^ p_uv (Sum.inl (.curvQuad i j k l)) * w_q q) *
            latticeCurvQuadRaw L.carrier.rep q.1 q.2.1 q.2.2.1 q.2.2.2 z V) -
          a_lat m ^ p_uv (Sum.inl (.curvQuad i j k l)) *
            base_rl.c_curvQuad_sub i j k l m := by
      funext z V
      dsimp only [ψ_sc]
      unfold idcRawField
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hsw_rl h]
      change a_lat m ^ p_uv (Sum.inl (.curvQuad i j k l)) *
          latticeChannelObs4D L.carrier F_faith.rep N_lat _
            (mcMixCenteredRenormTower4D L.carrier N_lat β_G
              (riemLoopCenteredRenormTower4D L.carrier F_faith.rep N_lat β_G b))
            (Sum.inl (.curvQuad i j k l)) m z V = _
      rw [hrl.1]
      simp only [latticeChannelObs4D]
      change a_lat m ^ p_uv (Sum.inl (.curvQuad i j k l)) *
          (riemSymCurvZ b.Z_curvQuad i j k l m *
            latticeCurvQuadRaw L.carrier.rep i j k l z V +
          (∑ a, ∑ b', ∑ c, ∑ d',
            riemSymCurvMix b.curvQuadMix i j k l m a b' c d' *
              latticeCurvQuadRaw L.carrier.rep a b' c d' z V) +
          0 * φ_0pp m z V - base_rl.c_curvQuad_sub i j k l m) = _
      rw [zero_mul, add_zero]
      have hprod_sum : (∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
            (a_lat m ^ p_uv (Sum.inl (.curvQuad i j k l)) * w_q q) *
            latticeCurvQuadRaw L.carrier.rep q.1 q.2.1 q.2.2.1 q.2.2.2 z V) =
          a_lat m ^ p_uv (Sum.inl (.curvQuad i j k l)) *
            (riemSymCurvZ b.Z_curvQuad i j k l m *
              latticeCurvQuadRaw L.carrier.rep i j k l z V +
            ∑ a, ∑ b', ∑ c, ∑ d',
              riemSymCurvMix b.curvQuadMix i j k l m a b' c d' *
                latticeCurvQuadRaw L.carrier.rep a b' c d' z V) := by
        have h1 : (∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
              (a_lat m ^ p_uv (Sum.inl (.curvQuad i j k l)) * w_q q) *
              latticeCurvQuadRaw L.carrier.rep q.1 q.2.1 q.2.2.1 q.2.2.2 z V) =
            a_lat m ^ p_uv (Sum.inl (.curvQuad i j k l)) *
              ∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4, w_q q *
                latticeCurvQuadRaw L.carrier.rep q.1 q.2.1 q.2.2.1 q.2.2.2 z V := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [h1]; congr 1
        dsimp only [w_q]
        simp_rw [add_mul, ite_mul, zero_mul]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (i, j, k, l)]
        simp only [Finset.mem_univ, ↓reduceIte]
        congr 1
        simp only [Fintype.sum_prod_type]
      rw [hprod_sum]; ring
    dsimp only [φ_sc]
    rw [hraw_eq, centredShiftScale_finsetSum_fbtc hs_cont _ _ _ Finset.univ _ _
      (fun q _ ↦ continuous_latticeCurvQuadRaw_zero_fbtc L.carrier F_faith.rep
        (N_lat m) q.1 q.2.1 q.2.2.1 q.2.2.2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← mul_assoc, ← mul_assoc, hcancel, one_mul]
  refine hrefl_sc_asymp_of_unreflected_shiftDiff_and_damped_decomp N_lat a_lat β_sc
    hsp.1 hsp.2.2.2 (twoLoopTorusSide_physical_ir hℓ hM₁ hK_top).2 hs_cont
    φ_sc hφ_sc_cont θ_sign _ huv.2.1 ?_ n αs F_s
  intro α
  rcases α with t | s
  · by_cases ht18 : IsPrimary18Tag4D t
    · refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, 0, Fin.elim0, Fin.elim0,
        fun r ↦ r.elim0, fun r ↦ r.elim0, Eventually.of_forall fun m x U ↦ ?_⟩
      have heq := congrFun (congrFun (hprim18 t ht18 m) x) U
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      exact sub_eq_zero.mpr heq
    · cases t with
      | scalar0pp => exact absurd trivial ht18
      | pseudoscalar0mp => exact absurd trivial ht18
      | stress2pp μ ν => exact absurd trivial ht18
      | curvQuad i j k l =>
          exact curvQuad_slot_decomp_fbtc L.carrier F_faith.rep M₁ K a_lat β_sc hsp.1
            hsp.2.2.2 hs_cont hs_conj hs_inv b p_uv higherEmbed hwired θ_sign
            hpkg.1 φ_sc (idcSwitchLevel b) hinr_obs_eq hcurv_obs_eq i j k l
  · obtain ⟨v_inr, hvinr⟩ := hwired.hinr_shift_refl
    refine ⟨1, (fun _ _ ↦ 1 / 2), (fun _ ↦ 1 / 2), (fun _ ↦ Sum.inr s),
      (fun _ ↦ v_inr s), 0, Fin.elim0, Fin.elim0,
      (fun _ ↦ Eventually.of_forall fun _ ↦ by norm_num),
      (fun r ↦ r.elim0), ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (idcSwitchLevel b (Sum.inr s)),
      hvinr s] with m hm_sw hm_refl x U
    have hZ_eq := hinr_obs_eq s m hm_sw
    have hcs_sh := centredShiftScale_shift_cellRefl0 hs_conj hs_inv 1 (β_sc m)
      (θ_sign (Sum.inr s)) (hpkg.2.1 (Sum.inr s))
      (idxSite (cube4 (N_lat m)) (v_inr s))
      (icnrInrCombo L.carrier F_faith.rep b s m)
      (icnrInrCombo_shift_fbtc L.carrier F_faith.rep b s m) hm_refl x U
    simp only [Fin.sum_univ_one, Fin.sum_univ_zero, add_zero]
    unfold cellRefl0SymPartner
    rw [hZ_eq x U, hZ_eq (cellRefl0 x) (reflLinkConfig0 U),
      hZ_eq (x + idxSite (cube4 (N_lat m)) (v_inr s)) U]
    rcases s with w | (p | p)
    · dsimp only; linear_combination (1 / 2 : ℝ) * b.Z_poly w m * hcs_sh
    · dsimp only; linear_combination (1 / 2 : ℝ) * b.Z_loopPoly p m * hcs_sh
    · dsimp only; linear_combination (1 / 2 : ℝ) * b.Z_auxLoop p m * hcs_sh


/-! ## Section 2 (`FBTC2`): Free-Base-Tower Class Reduction of `Layer3BIdentityCoverClusterFreeHyp`
    (`HANDOFF_TO_f0b73852.md` §15 Lines 387–398) -/

/-- **`FBTC2a` (`layer3BClusterFree_of_freeBaseTower_freePUV_and_kroneckerEquiv`):**
    General free-tower, free-`p_uv`, and free-tensor-rank reduction of
    `Layer3BIdentityCoverClusterFreeHyp`: for **every** base tower `b : CurvatureRenormTower4D`,
    **every** `z_tr ≠ 0`, **every** `p_uv : FullChannelIdx4D → ℕ`, and **every** Kronecker
    tensor-rank equivalence `higherEquiv : (Σ h : Higher, Fin (4 ^ higherRank h)) ≃
    NonTagSummand4D` satisfying `HasPolyBoundedRenormMultipliers4D`, `IsReflWiredRenormPackage4D`,
    and `Tendsto b.Z_trace_mix atTop (nhds z_tr)`, **discharges `33` of the `46` conjuncts**
    (`#1-#5, #10-#12, #14-#38`) from the remaining `13` dynamical conjuncts (`#6-#9, #13, #39-#46`)
    at `freeBaseRenorm4D L F_faith M_1 beta_cross delta_beta K b` with **zero strengthening**. -/
theorem layer3BClusterFree_of_freeBaseTower_freePUV_and_kroneckerEquiv
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf z_tr : ℝ} (hℓ : 0 < ℓ_conf) (hz_ne : z_tr ≠ 0)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ)
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (ν₀ : ℕ → ℕ) {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (b : CurvatureRenormTower4D)
    (hZ_tr : Tendsto b.Z_trace_mix atTop (𝓝 z_tr))
    (hpoly : HasPolyBoundedRenormMultipliers4D
      (L.carrier.wilsonPlaq 1) L.repDim d_F (twoLoopSpacing ℓ_conf M₁) b)
    (p_uv : FullChannelIdx4D → ℕ)
    {Higher : Type} (higherRank : Higher → ℕ)
    (higherEquiv : (Σ h : Higher, Fin (4 ^ higherRank h)) ≃ NonTagSummand4D)
    (hwired : IsReflWiredRenormPackage4D L.carrier F_faith.rep M₁ K
      (twoLoopSpacing ℓ_conf M₁) b p_uv higherEquiv.toEmbedding)
    (γ_lf M_mgf r_UV : ℝ)
    (L_weib : FullChannelIdx4D → ℕ) (c_weib : FullChannelIdx4D → ℝ)
    (R_0mp t_0mp v_0mp : ℝ) (f_0mp : SchwartzMap Spacetime4 ℂ)
    (R_st t_st v_st : ℝ) (f_st : SchwartzMap Spacetime4 ℂ)
    (q_norm : ℕ) (r_base : ℝ)
    (E_ope : OPERemainderExponent4D)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D →
      Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → ℝ)
    (C_ope : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → ℝ)
    (hrem13 :
      letI : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let base_renorm := freeBaseRenorm4D L F_faith M₁ β_cross δβ K b
      let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) base_renorm
      let c_amp : FullChannelIdx4D → ℝ := fun _ ↦ 1
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
      let θ_sign := kroneckerThetaSign higherEquiv.toEmbedding
      let SectorIdx := KroneckerSectorIdx Higher
      let secDim := kroneckerSecDim higherRank
      let basisChan := kroneckerBasisEmbed higherEquiv.toEmbedding
      let D_so4 := kroneckerD_so4 higherRank
      0 < γ_lf ∧ 1 ≤ M_mgf ∧ 0 < r_UV ∧
      (∀ α : FullChannelIdx4D, 0 ≤ c_weib α) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
        0 < δ → δ ≤ r_UV →
        ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let R_m := uvAnnulusRadius δ a_m
          ∀ σ : Fin n → Site4D (cube4 M_m),
            (∀ i j : Fin n, i ≠ j →
              δ / 3 ≤ a_m * (torusInfDist M_m (σ i) (σ j) : ℝ)) →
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
                (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤
                  M_mgf ^ n ∧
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
              (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2
                ![φ_m, φ_m]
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
              (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2
                ![φ_m, φ_m]
                (reflPairOffDiag R_st hR_st t_st ht_st f_st
                  hf_st_bdd hf_st_pos).1).re) ∧
      (∀ (μ : ℕ → ℕ), StrictMono μ →
        ∀ (S_mix : ∀ n : ℕ,
          (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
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
              ‖ch (embedLoopPoly4D p) f -
                ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ • Ω_f‖ ≤ 1) ∧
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
          (∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D)
            (βs : Fin s → FullChannelIdx4D) {R₀ : ℝ} (hR₀ : 0 < R₀)
            (f : Fin r → SchwartzMap Spacetime4 ℂ)
            (g : Fin s → SchwartzMap Spacetime4 ℂ)
            (hf : ∀ k : Fin r, ∀ v : Spacetime4,
              f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
            (hg : ∀ k : Fin s, ∀ v : Spacetime4,
              g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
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
      (∀ (a' b' : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
        0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
        ‖wilsonC a' b' K_ord k z‖ ≤
          ampBound a' b' K_ord k *
            (euclidNorm4 z) ^
              ((fullChanDim4D (opeBasis a' b' K_ord k) : ℝ) -
                (fullChanDim4D (embedTag4D a') : ℝ) -
                (fullChanDim4D (embedTag4D b') : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a' b' K_ord k)) ∧
      (∀ (a' b' : CurvatureChannelTag4D) (K_ord n : ℕ)
        (γs : Fin n → FullChannelIdx4D) (x₀ z : Spacetime4) (δ_spec ρ R_pkt : ℝ),
        0 < δ_spec → 0 < R_pkt →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
        ∃ ε_ope : ℕ → ℝ, Tendsto ε_ope atTop (𝓝 0) ∧ ∀ᶠ m_idx : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m_idx
          let a_m := twoLoopSpacing ℓ_conf M₁ m_idx
          let φ_m : FullChannelIdx4D → Site4D (cube4 M_m) →
              (Link4D (cube4 M_m) → G) → ℝ :=
            fun α ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp α * a_m⁻¹ ^ (p_uv α)) (β_sc m_idx) (cube4 M_m) (ψ_sc α m_idx)
          let cid_m : Spacetime4 → ℂ :=
            if a' = .scalar0pp ∧ b' = .scalar0pp then
              fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
            else offScalarIdentityC a' b'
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
                  (fun i ↦ φ_m ((Fin.cons (embedTag4D a')
                    (Fin.cons (embedTag4D b') γs) : Fin (n + 2) → FullChannelIdx4D) i))
                  x : ℝ) : ℂ) -
              (cid_m z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m n
                    (fun j ↦ φ_m (γs j)) (fun j ↦ x j.succ.succ) : ℝ) : ℂ) +
                ∑ k_idx : Fin K_ord, wilsonC a' b' K_ord k_idx z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m
                    (n + 1)
                    (fun i ↦ φ_m ((Fin.cons (opeBasis a' b' K_ord k_idx) γs :
                      Fin (n + 1) → FullChannelIdx4D) i))
                    (Fin.cons (x 0 - (1 / 2 : ℝ) • z)
                      (fun j ↦ x j.succ.succ)) : ℝ) : ℂ))‖ ≤
              max 0 (C_ope a' b' K_ord n γs x₀ δ_spec) *
                (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_ope m_idx|)) :
    Layer3BIdentityCoverClusterFreeHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal := by
  obtain ⟨h1, h2, h3, h4, h5, h10, h11, h12⟩ :=
    freeBaseTower_outright_kinds123 L F_faith hℓ hz_ne M₁ β_cross δβ K b hZ_tr hpoly p_uv
  obtain ⟨h14, h15, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29,
    h30, h31, h32, h33, h34, h35, h36, h37, h38⟩ :=
    outright_kind5_signs_and_all22_kind6_of_kroneckerEquiv higherRank higherEquiv
  rcases hrem13 with ⟨h6, h7, h8, h9, h13, h39, h40, h41, h42, h43, h44, h45, h46⟩
  have h16 := hrefl_sc_asymp_freeBaseTower_of_fullMeasureCollar_clause13 F_sc L F_faith
    hplaq hℓ h6 h7 h8 M₁ β_cross δβ β_sc K hK_top b hZ_tr hpoly L_weib p_uv c_weib h9
    higherEquiv.toEmbedding hwired h13
  exact ⟨freeBaseRenorm4D L F_faith M₁ β_cross δβ K b, z_tr, γ_lf, M_mgf, r_UV,
    L_weib, p_uv, c_weib,
    freeBaseRawBound4D L F_faith ℓ_conf M₁ β_cross δβ K b p_uv,
    kroneckerThetaSign higherEquiv.toEmbedding,
    KroneckerSectorIdx Higher, kroneckerSecDim higherRank,
    kroneckerBasisEmbed higherEquiv.toEmbedding,
    .scalar, idxZero1, .pseudo, idxZero1, .stress, equivStress16, .curv, equivCurv256,
    kroneckerBijectiveToBasis higherEquiv,
    kroneckerD_so4 higherRank, kroneckerM_cso4 higherRank,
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

/-- Canonical rank-zero equivalence `(Σ h : NonTagSummand4D, Fin (4 ^ 0)) ≃ NonTagSummand4D`
    matching `nonTagBijectiveEmbed` (`toEmbedding = nonTagBijectiveEmbed`). -/
def nonTagRankZeroEquiv :
    (Σ h : NonTagSummand4D, Fin (4 ^ nonTagRankZero h)) ≃ NonTagSummand4D where
  toFun u := u.1
  invFun s := ⟨s, idxZero1⟩
  left_inv u := by
    rcases u with ⟨s, idx⟩
    have hlt : idx.1 < 1 := idx.2
    have h0 : idx = idxZero1 := by apply Fin.ext; change idx.1 = 0; omega
    subst h0; rfl
  right_inv _ := rfl

/-- **`FBTC2b` (`layer3BClusterFree_of_freeBaseTowerClass_and_remaining13DynamicClauses`):**
    Rank-zero specialization of `FBTC2a` (`HANDOFF_TO_f0b73852.md` §15 lines 389–398):
    with sector data fixed to Root 843's `(FullSectorIdx4D, fullSecDim4D, fullBasisChan4D,
    fullBijectiveToBasis)` (`D_so4 = 1` on non-tag channels), leaves the base tower
    `b : CurvatureRenormTower4D`, the trace limit `z_tr ≠ 0`, and the UV exponent map `p_uv`
    **completely free**. -/
theorem layer3BClusterFree_of_freeBaseTowerClass_and_remaining13DynamicClauses
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf z_tr : ℝ} (hℓ : 0 < ℓ_conf) (hz_ne : z_tr ≠ 0)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ)
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (ν₀ : ℕ → ℕ) {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (b : CurvatureRenormTower4D)
    (hZ_tr : Tendsto b.Z_trace_mix atTop (𝓝 z_tr))
    (hpoly : HasPolyBoundedRenormMultipliers4D
      (L.carrier.wilsonPlaq 1) L.repDim d_F (twoLoopSpacing ℓ_conf M₁) b)
    (p_uv : FullChannelIdx4D → ℕ)
    (hwired : IsReflWiredRenormPackage4D L.carrier F_faith.rep M₁ K
      (twoLoopSpacing ℓ_conf M₁) b p_uv nonTagBijectiveEmbed)
    (γ_lf M_mgf r_UV : ℝ)
    (L_weib : FullChannelIdx4D → ℕ) (c_weib : FullChannelIdx4D → ℝ)
    (R_0mp t_0mp v_0mp : ℝ) (f_0mp : SchwartzMap Spacetime4 ℂ)
    (R_st t_st v_st : ℝ) (f_st : SchwartzMap Spacetime4 ℂ)
    (q_norm : ℕ) (r_base : ℝ)
    (E_ope : OPERemainderExponent4D)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D →
      Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → ℝ)
    (C_ope : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → ℝ)
    (hrem13 :
      letI : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let base_renorm := freeBaseRenorm4D L F_faith M₁ β_cross δβ K b
      let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) base_renorm
      let c_amp : FullChannelIdx4D → ℝ := fun _ ↦ 1
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
      let θ_sign := kroneckerThetaSign nonTagBijectiveEmbed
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
            (∀ i j : Fin n, i ≠ j →
              δ / 3 ≤ a_m * (torusInfDist M_m (σ i) (σ j) : ℝ)) →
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
                (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤
                  M_mgf ^ n ∧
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
              (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2
                ![φ_m, φ_m]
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
              (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2
                ![φ_m, φ_m]
                (reflPairOffDiag R_st hR_st t_st ht_st f_st
                  hf_st_bdd hf_st_pos).1).re) ∧
      (∀ (μ : ℕ → ℕ), StrictMono μ →
        ∀ (S_mix : ∀ n : ℕ,
          (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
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
              ‖ch (embedLoopPoly4D p) f -
                ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ • Ω_f‖ ≤ 1) ∧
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
          (∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D)
            (βs : Fin s → FullChannelIdx4D) {R₀ : ℝ} (hR₀ : 0 < R₀)
            (f : Fin r → SchwartzMap Spacetime4 ℂ)
            (g : Fin s → SchwartzMap Spacetime4 ℂ)
            (hf : ∀ k : Fin r, ∀ v : Spacetime4,
              f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
            (hg : ∀ k : Fin s, ∀ v : Spacetime4,
              g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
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
      (∀ (a' b' : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
        0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
        ‖wilsonC a' b' K_ord k z‖ ≤
          ampBound a' b' K_ord k *
            (euclidNorm4 z) ^
              ((fullChanDim4D (opeBasis a' b' K_ord k) : ℝ) -
                (fullChanDim4D (embedTag4D a') : ℝ) -
                (fullChanDim4D (embedTag4D b') : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a' b' K_ord k)) ∧
      (∀ (a' b' : CurvatureChannelTag4D) (K_ord n : ℕ)
        (γs : Fin n → FullChannelIdx4D) (x₀ z : Spacetime4) (δ_spec ρ R_pkt : ℝ),
        0 < δ_spec → 0 < R_pkt →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
        ∃ ε_ope : ℕ → ℝ, Tendsto ε_ope atTop (𝓝 0) ∧ ∀ᶠ m_idx : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m_idx
          let a_m := twoLoopSpacing ℓ_conf M₁ m_idx
          let φ_m : FullChannelIdx4D → Site4D (cube4 M_m) →
              (Link4D (cube4 M_m) → G) → ℝ :=
            fun α ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp α * a_m⁻¹ ^ (p_uv α)) (β_sc m_idx) (cube4 M_m) (ψ_sc α m_idx)
          let cid_m : Spacetime4 → ℂ :=
            if a' = .scalar0pp ∧ b' = .scalar0pp then
              fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
            else offScalarIdentityC a' b'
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
                  (fun i ↦ φ_m ((Fin.cons (embedTag4D a')
                    (Fin.cons (embedTag4D b') γs) : Fin (n + 2) → FullChannelIdx4D) i))
                  x : ℝ) : ℂ) -
              (cid_m z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m n
                    (fun j ↦ φ_m (γs j)) (fun j ↦ x j.succ.succ) : ℝ) : ℂ) +
                ∑ k_idx : Fin K_ord, wilsonC a' b' K_ord k_idx z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m
                    (n + 1)
                    (fun i ↦ φ_m ((Fin.cons (opeBasis a' b' K_ord k_idx) γs :
                      Fin (n + 1) → FullChannelIdx4D) i))
                    (Fin.cons (x 0 - (1 / 2 : ℝ) • z)
                      (fun j ↦ x j.succ.succ)) : ℝ) : ℂ))‖ ≤
              max 0 (C_ope a' b' K_ord n γs x₀ δ_spec) *
                (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_ope m_idx|)) :
    Layer3BIdentityCoverClusterFreeHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal :=
  layer3BClusterFree_of_freeBaseTower_freePUV_and_kroneckerEquiv F_sc L F_faith hplaq
    hℓ hz_ne M₁ β_cross δβ β_sc K hK_top ν₀ hC₀ S hlaws ho4 hreal b hZ_tr hpoly p_uv
    nonTagRankZero nonTagRankZeroEquiv hwired γ_lf M_mgf r_UV L_weib c_weib
    R_0mp t_0mp v_0mp f_0mp R_st t_st v_st f_st q_norm r_base E_ope opeBasis
    offScalarIdentityC wilsonC logPower ampBound C_ope hrem13


/-! ## Section 3 (`FBTC3`): Constructive Inhabitation of the Free-Tower Class by `β_m`-Scaled
    Stress Multipliers and `SignedPerm4`-Invariant Plaquette-Word Subtractions -/

private lemma actCellPlaqWord_rad_fbtc (g : SignedPerm4) (w : DisplacedPlaqMonomial4D) :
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
          (by have h1 := le_max_left ((∑ α : Fin 4, (δ α).natAbs) + 1)
                (plaqWordRadius rest)
              omega))
        (ih.trans (Nat.add_le_add_right (le_max_right _ _) 4))

/-- Filters a subtraction list `l` to words of length `≤ w.length` and locality radius
    `≤ plaqWordRadius w` (automatically satisfied by every lower-dimension single-plaquette
    subtraction `[(0, 0, 1)]` on any word `w` of length `≥ 1`). -/
def tunedPlaqSubValid (w : DisplacedPlaqMonomial4D)
    (l : List (ℝ × DisplacedPlaqMonomial4D)) : List (ℝ × DisplacedPlaqMonomial4D) :=
  l.filter fun r ↦ decide (r.2.length ≤ w.length ∧ plaqWordRadius r.2 ≤ plaqWordRadius w)

/-- Expands each `(c, u)` into its `384`-element `SignedPerm4` hyperoctahedral orbit sum
    `∑_{g ∈ SignedPerm4} c * actCellPlaqWord g u`. -/
def expandSignedPermPlaqList :
    List (ℝ × DisplacedPlaqMonomial4D) → List (ℝ × DisplacedPlaqMonomial4D)
  | [] => []
  | r :: rest =>
      ((Finset.univ : Finset SignedPerm4).toList.map
        fun g ↦ (r.1, actCellPlaqWord g r.2)) ++ expandSignedPermPlaqList rest

private lemma mem_expandSignedPermPlaqList
    {l : List (ℝ × DisplacedPlaqMonomial4D)} {q : ℝ × DisplacedPlaqMonomial4D}
    (hq : q ∈ expandSignedPermPlaqList l) :
    ∃ r ∈ l, ∃ g : SignedPerm4, q = (r.1, actCellPlaqWord g r.2) := by
  induction l with
  | nil => cases hq
  | cons r rest ih =>
      simp only [expandSignedPermPlaqList, List.mem_append, List.mem_map,
        Finset.mem_toList, Finset.mem_univ, true_and] at hq
      rcases hq with ⟨g, hg⟩ | hrest
      · exact ⟨r, List.mem_cons_self, g, hg.symm⟩
      · obtain ⟨r', hr', g, hq'⟩ := ih hrest
        exact ⟨r', List.mem_cons_of_mem r hr', g, hq'⟩

/-- **`FBTC3a` (`tunedHypercubicReflWiredTower4D`):**
    Tuned `SignedPerm4`-symmetrized renormalization tower answering `(a)` and `(b)` of
    `LAYER3B_FIXED_TOWER_AUDIT_2026-12-07.md`:
    - `Z_2pp_diag m = z_diag m * β_G m * (a_lat m)⁻¹ ^ 4` (`β_m`-scaled diagonal stress);
    - `Z_2pp_off m = z_off m * β_G m * (a_lat m)⁻¹ ^ 4` (`β_m`-scaled off-diagonal stress);
    - `Z_trace_mix m = z_tr m` (convergent trace-anomaly mixing factor);
    - `polyMix w m` appends `expandSignedPermPlaqList (tunedPlaqSubValid w (polySub w m))`
      (arbitrary `SignedPerm4`-symmetrized lower-dimension plaquette-word subtractions). -/
def tunedHypercubicReflWiredTower4D
    (a_lat β_G z_diag z_off z_tr : ℕ → ℝ)
    (polySub : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D))
    (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (hβ_pos : ∀ m : ℕ, 0 < β_G m)
    (hzd_pos : ∀ m : ℕ, 0 < z_diag m)
    (hzo_pos : ∀ m : ℕ, 0 < z_off m) : CurvatureRenormTower4D :=
  let H0 := hypercubicReflWiredTower4D a_lat ha_pos
  { r_mix := H0.r_mix
    Z_0mp := H0.Z_0mp
    hZ_0mp_pos := H0.hZ_0mp_pos
    Z_2pp_diag := fun m ↦ z_diag m * β_G m * (a_lat m)⁻¹ ^ 4
    hZ_2pp_diag_pos := fun m ↦
      mul_pos (mul_pos (hzd_pos m) (hβ_pos m)) (pow_pos (inv_pos.mpr (ha_pos m)) 4)
    Z_2pp_off := fun m ↦ z_off m * β_G m * (a_lat m)⁻¹ ^ 4
    hZ_2pp_off_pos := fun m ↦
      mul_pos (mul_pos (hzo_pos m) (hβ_pos m)) (pow_pos (inv_pos.mpr (ha_pos m)) 4)
    Z_trace_mix := z_tr
    c_trace_sub := H0.c_trace_sub
    Z_curvQuad := H0.Z_curvQuad
    hZ_curvQuad_pos := H0.hZ_curvQuad_pos
    curvQuadMix := H0.curvQuadMix
    c_curvQuad_trace := H0.c_curvQuad_trace
    c_curvQuad_sub := H0.c_curvQuad_sub
    Z_poly := H0.Z_poly
    hZ_poly_pos := H0.hZ_poly_pos
    polyMix := fun w m ↦
      H0.polyMix w m ++
        expandSignedPermPlaqList (tunedPlaqSubValid w (polySub w m))
    hPolyMix_len := fun w m q hq ↦ by
      rcases List.mem_append.mp hq with h0 | h1
      · exact H0.hPolyMix_len w m q h0
      · obtain ⟨r, hr, g, rfl⟩ := mem_expandSignedPermPlaqList h1
        have hval : r.2.length ≤ w.length ∧ plaqWordRadius r.2 ≤ plaqWordRadius w :=
          of_decide_eq_true (List.mem_filter.mp hr).2
        rw [(actCellPlaqWord_rad_fbtc g r.2).1]
        exact hval.1
    hPolyMix_rad := fun w m q hq ↦ by
      rcases List.mem_append.mp hq with h0 | h1
      · exact H0.hPolyMix_rad w m q h0
      · obtain ⟨r, hr, g, rfl⟩ := mem_expandSignedPermPlaqList h1
        have hval : r.2.length ≤ w.length ∧ plaqWordRadius r.2 ≤ plaqWordRadius w :=
          of_decide_eq_true (List.mem_filter.mp hr).2
        change plaqWordRadius (actCellPlaqWord g r.2) ≤ plaqWordRadius w + 4
        exact (actCellPlaqWord_rad_fbtc g r.2).2.trans
          (Nat.add_le_add_right hval.2 4)
    c_poly := H0.c_poly
    Z_loopPoly := H0.Z_loopPoly
    hZ_loopPoly_pos := H0.hZ_loopPoly_pos
    loopPolyMix := H0.loopPolyMix
    hLoopPolyMix_rad := H0.hLoopPolyMix_rad
    c_loopPoly := H0.c_loopPoly
    Z_auxLoop := H0.Z_auxLoop
    hZ_auxLoop_pos := H0.hZ_auxLoop_pos
    auxLoopMix := H0.auxLoopMix
    hAuxLoopMix_rad := H0.hAuxLoopMix_rad
    c_auxLoop := H0.c_auxLoop }

/-- Degenerate trivial-tuning bed: at `β_G = 1`, `z_diag = 1`, `z_off = 1`, `z_tr = 1`, and
    `polySub = []`, `tunedHypercubicReflWiredTower4D` coincides on all multipliers and mixing
    lists with Root 843's `hypercubicReflWiredTower4D`. -/
theorem tunedHypercubicReflWiredTower4D_trivial_fields_eq
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) :
    let T := tunedHypercubicReflWiredTower4D a_lat
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ _ ↦ [])
      ha_pos (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)
    let H0 := hypercubicReflWiredTower4D a_lat ha_pos
    T.Z_2pp_diag = H0.Z_2pp_diag ∧
    T.Z_2pp_off = H0.Z_2pp_off ∧
    T.Z_trace_mix = H0.Z_trace_mix ∧
    T.polyMix = H0.polyMix ∧
    T.loopPolyMix = H0.loopPolyMix ∧
    T.auxLoopMix = H0.auxLoopMix := by
  refine ⟨?_, ?_, rfl, ?_, rfl, rfl⟩
  · funext m; change (1 : ℝ) * 1 * (a_lat m)⁻¹ ^ 4 = (a_lat m)⁻¹ ^ 4; ring
  · funext m; change (1 : ℝ) * 1 * (a_lat m)⁻¹ ^ 4 = (a_lat m)⁻¹ ^ 4; ring
  · funext w m
    change (hypercubicReflWiredTower4D a_lat ha_pos).polyMix w m ++
      expandSignedPermPlaqList (tunedPlaqSubValid w []) = _
    simp [tunedPlaqSubValid, expandSignedPermPlaqList]

/-- **`FBTC3b` (`twoLoopBetaSchedule_polyBounded`):**
    Whenever `2 * oneLoopBetaSlope4D G L <= beta_cross`, `-oneLoopBetaSlope4D G L <= delta_beta m`,
    and `delta_beta m <= B_delta` (`0 <= B_delta`), `twoLoopBetaSchedule G L beta_cross delta_beta`
    is strictly positive and polynomially bounded in `(twoLoopSpacing ell_conf M_1 m)^(-1) ^ 1`
    across every rung `m : Nat`. -/
theorem twoLoopBetaSchedule_polyBounded
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf β_cross B_δ : ℝ} (hℓ : 0 < ℓ_conf) (hBδ : 0 ≤ B_δ)
    (M₁ : ℕ) [NeZero M₁] (δβ : ℕ → ℝ)
    (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_hi : ∀ m : ℕ, δβ m ≤ B_δ) :
    (∀ m : ℕ, 0 < twoLoopBetaSchedule G L β_cross δβ m) ∧
    ∃ (C_β : ℝ) (q_β : ℕ), 0 ≤ C_β ∧ ∀ m : ℕ,
      |twoLoopBetaSchedule G L β_cross δβ m| ≤
        C_β * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q_β := by
  obtain ⟨harg2, hpos, _⟩ := twoLoopBetaSchedule_pos_and_tendsto_atTop (G := G) (L := L)
    hβc hδ_lo
  refine ⟨hpos, ?_⟩
  set c₁ := oneLoopBetaSlope4D G L
  have hc₁ : 0 < c₁ := (oneLoopSlope_and_dyadicStep_pos G L).1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc1_log : 0 < c₁ * Real.log 2 := mul_pos hc₁ hlog2
  have hM1_ge1 : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast NeZero.pos M₁
  let C_raw : ℝ := 2 * β_cross + 2 * c₁ * Real.log 2 + B_δ
  have hCraw_nn : 0 ≤ C_raw := by dsimp [C_raw]; linarith
  refine ⟨C_raw * ℓ_conf, 1, mul_nonneg hCraw_nn hℓ.le, fun m ↦ ?_⟩
  rw [abs_of_pos (hpos m), pow_one]
  have hm_le_pow : (m : ℝ) + 1 ≤ (2 : ℝ) ^ m := by
    induction m with
    | zero => norm_num
    | succ k ih =>
        have hk1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        push_cast [pow_succ]
        linarith
  have ha_inv : 1 ≤ ℓ_conf * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ∧
      (m : ℝ) ≤ ℓ_conf * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ := by
    unfold twoLoopSpacing
    rw [inv_div, mul_div_cancel₀ _ hℓ.ne']
    unfold dyadicConfBase
    push_cast
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
    have hprod : (2 : ℝ) ^ m ≤ (M₁ : ℝ) * (2 : ℝ) ^ m := by nlinarith
    exact ⟨by linarith, by linarith⟩
  have harg_pos : 0 < β_cross / c₁ + (m : ℝ) * Real.log 2 :=
    lt_of_lt_of_le zero_lt_two (harg2 m)
  have hlog_le : Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) ≤
      β_cross / c₁ + (m : ℝ) * Real.log 2 := by
    linarith [Real.log_le_sub_one_of_pos harg_pos]
  have h2loop_le : c₁ * (51 / 121 : ℝ) *
        Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) ≤
      β_cross + (m : ℝ) * (c₁ * Real.log 2) := by
    have h51 : c₁ * (51 / 121 : ℝ) ≤ c₁ := by linarith
    have hlog_nn : 0 ≤ Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) :=
      (Real.log_pos (lt_of_lt_of_le one_lt_two (harg2 m))).le
    calc c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2)
        ≤ c₁ * Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) :=
          mul_le_mul_of_nonneg_right h51 hlog_nn
      _ ≤ c₁ * (β_cross / c₁ + (m : ℝ) * Real.log 2) :=
          mul_le_mul_of_nonneg_left hlog_le hc₁.le
      _ = β_cross + (m : ℝ) * (c₁ * Real.log 2) := by
          rw [mul_add, mul_div_cancel₀ _ hc₁.ne']; ring
  have hsched_le : twoLoopBetaSchedule G L β_cross δβ m ≤
      (2 * β_cross + B_δ) * 1 + (2 * c₁ * Real.log 2) * (m : ℝ) := by
    unfold twoLoopBetaSchedule
    dsimp only
    linarith [hδ_hi m]
  have hcoef1 : 0 ≤ 2 * β_cross + B_δ := by linarith
  have hcoef2 : 0 ≤ 2 * c₁ * Real.log 2 := by positivity
  calc twoLoopBetaSchedule G L β_cross δβ m
      ≤ (2 * β_cross + B_δ) * (ℓ_conf * (twoLoopSpacing ℓ_conf M₁ m)⁻¹) +
          (2 * c₁ * Real.log 2) * (ℓ_conf * (twoLoopSpacing ℓ_conf M₁ m)⁻¹) := by
        nlinarith [ha_inv.1, ha_inv.2]
    _ = (C_raw * ℓ_conf) * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ := by
        dsimp only [C_raw]; ring

private lemma sum_expandSignedPerm_combo_eq
    {N : Fin 4 → ℕ} {G : Type*} [Group G] (s : G → ℝ)
    {a_lat : ℕ → ℝ} (ha_pos : ∀ m : ℕ, 0 < a_lat m) (m : ℕ)
    (l : List (ℝ × DisplacedPlaqMonomial4D)) (x : Site4D N) (U : Link4D N → G) :
    ((expandSignedPermPlaqList l).map fun q ↦
      q.1 * displacedPlaqMonomial s q.2 x U).sum =
    (l.map fun r ↦ r.1 *
      displacedPlaqCombo s r.2
        ((hypercubicReflWiredTower4D a_lat ha_pos).polyMix r.2 m) x U).sum := by
  have horbit_eq : ∀ (c : ℝ) (u : DisplacedPlaqMonomial4D),
      ((((Finset.univ : Finset SignedPerm4).toList.map
          fun g ↦ (c, actCellPlaqWord g u)).map
        fun q ↦ q.1 * displacedPlaqMonomial s q.2 x U).sum) =
      c * displacedPlaqCombo s u
        ((hypercubicReflWiredTower4D a_lat ha_pos).polyMix u m) x U := by
    intro c u
    unfold displacedPlaqCombo
    dsimp only [hypercubicReflWiredTower4D]
    simp only [List.map_cons, List.map_map, Function.comp_def, one_mul, List.sum_cons,
      neg_one_mul, add_neg_cancel_left]
    have hmul : ∀ L_g : List SignedPerm4,
        (L_g.map fun g ↦ c * displacedPlaqMonomial s (actCellPlaqWord g u) x U).sum =
        c * (L_g.map fun g ↦ displacedPlaqMonomial s (actCellPlaqWord g u) x U).sum := by
      intro L_g; induction L_g with
      | nil => simp
      | cons g rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    exact hmul _
  induction l with
  | nil => rfl
  | cons r rest ih =>
      simp only [expandSignedPermPlaqList, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons, horbit_eq r.1 r.2, ih]

private lemma list_sum_map_const {α : Type*} (l : List α) (c : ℝ) :
    (l.map fun _ ↦ c).sum = (l.length : ℝ) * c := by
  induction l with
  | nil => simp
  | cons _ rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      push_cast
      ring

private lemma sum_abs_expandSignedPerm_le
    {M_s : ℝ} (hMs1 : 1 ≤ M_s) {w : DisplacedPlaqMonomial4D}
    (l : List (ℝ × DisplacedPlaqMonomial4D))
    (hlen : ∀ r ∈ l, r.2.length ≤ w.length) :
    (((expandSignedPermPlaqList l).map fun q ↦ |q.1| * M_s ^ q.2.length).sum) ≤
      384 * M_s ^ w.length * ((l.map fun r ↦ |r.1|).sum) := by
  have hcard384 : ((Finset.univ : Finset SignedPerm4).toList.length : ℝ) = 384 := by
    have hc : Fintype.card SignedPerm4 = 384 := by
      rw [Fintype.card_congr
        { toFun := fun g : SignedPerm4 ↦ (g.perm, g.neg)
          invFun := fun p ↦ ⟨p.1, p.2⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }]
      simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_pi,
        Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      decide
    rw [Finset.length_toList, Finset.card_univ, hc]
    norm_num
  induction l with
  | nil => simp [expandSignedPermPlaqList]
  | cons r rest ih =>
      simp only [expandSignedPermPlaqList, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons]
      have hr_len : r.2.length ≤ w.length := hlen r List.mem_cons_self
      have hpow_le : M_s ^ r.2.length ≤ M_s ^ w.length :=
        pow_le_pow_right₀ hMs1 hr_len
      have horb_le : ((((Finset.univ : Finset SignedPerm4).toList.map
              fun g ↦ (r.1, actCellPlaqWord g r.2)).map
            fun q ↦ |q.1| * M_s ^ q.2.length).sum) ≤
          384 * M_s ^ w.length * |r.1| := by
        have hmap_const : (((Finset.univ : Finset SignedPerm4).toList.map
              fun g ↦ (r.1, actCellPlaqWord g r.2)).map
            fun q ↦ |q.1| * M_s ^ q.2.length) =
            (Finset.univ : Finset SignedPerm4).toList.map
              (fun _ ↦ |r.1| * M_s ^ r.2.length) := by
          rw [List.map_map]
          refine List.map_congr_left fun g _ ↦ ?_
          dsimp only [Function.comp_apply]
          rw [(actCellPlaqWord_rad_fbtc g r.2).1]
        rw [hmap_const, list_sum_map_const, hcard384]
        have hm := mul_le_mul_of_nonneg_left hpow_le
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 384) (abs_nonneg r.1))
        linarith
      have ih' := ih fun r' hr' ↦ hlen r' (List.mem_cons_of_mem r hr')
      linarith

private lemma sum_abs_filter_le {α : Type*} (p : α → Bool) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) (l : List α) :
    (((l.filter p).map f).sum) ≤ ((l.map f).sum) := by
  induction l with
  | nil => simp
  | cons x rest ih =>
      simp only [List.filter, List.map_cons, List.sum_cons]
      cases p x
      · linarith [hf x]
      · simp only [List.map_cons, List.sum_cons]; linarith

private lemma perm_apply_inv_fbtc {α : Type*} (π : Equiv.Perm α) (x : α) :
    π (π⁻¹ x) = x := by
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

private lemma perm_inv_apply_fbtc {α : Type*} (π : Equiv.Perm α) (x : α) :
    π⁻¹ (π x) = x := by
  rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]

private lemma actCellPlaqWord_mul_fbtc (g₁ g₂ : SignedPerm4)
    (w : DisplacedPlaqMonomial4D) :
    actCellPlaqWord (g₁ * g₂) w = actCellPlaqWord g₁ (actCellPlaqWord g₂ w) := by
  unfold actCellPlaqWord
  rw [List.map_map]
  refine List.map_congr_left fun ⟨δ, μ, ν⟩ _ ↦ ?_
  simp only [Function.comp_apply, actCellPlaqItem, mul_perm, mul_neg_apply,
    Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · funext α
    have hcond : (g₁.perm α = g₂.perm⁻¹ μ ∨ g₁.perm α = g₂.perm⁻¹ ν) ↔
        (g₂.perm (g₁.perm α) = μ ∨ g₂.perm (g₁.perm α) = ν) := by
      constructor
      · rintro (h | h)
        · left; rw [h, perm_apply_inv_fbtc]
        · right; rw [h, perm_apply_inv_fbtc]
      · rintro (h | h)
        · left; rw [← h, perm_inv_apply_fbtc]
        · right; rw [← h, perm_inv_apply_fbtc]
    simp only [Equiv.Perm.mul_apply, hcond]
    by_cases hp : g₂.perm (g₁.perm α) = μ ∨ g₂.perm (g₁.perm α) = ν <;>
      cases g₁.neg α <;> cases g₂.neg (g₁.perm α) <;> simp [hp]
  · simp [Equiv.Perm.mul_def]
  · simp [Equiv.Perm.mul_def]

private lemma actCellPlaqWord_reflAxis0_fbtc (w : DisplacedPlaqMonomial4D) :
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
  by_cases h0 : μ = 0 ∨ ν = 0 <;>
    simp only [h0, ↓reduceIte, Prod.mk.injEq, and_true] <;>
  · funext α
    by_cases hα : α = 0
    · subst hα; simp [h0_iff, h0]
    · simp [hα]

private lemma pathHolonomy4D_refl0_fbtc {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (W : Link4D N → G) (z : Site4D N) (steps : List (Fin 4 × Bool)) :
    pathHolonomy4D (reflLinkConfig0 W) z steps =
      pathHolonomy4D W (reflSite0 z) (steps.map icnrReflStep0) := by
  have hstep_site : ∀ (y : Site4D N) (st : Fin 4 × Bool),
      reflSite0 (stepSite4D y st) =
        stepSite4D (reflSite0 y) (icnrReflStep0 st) := by
    intro y ⟨μ, dir⟩
    by_cases hμ : μ = 0
    · subst hμ
      cases dir
      · change reflSite0 (y - Pi.single 0 1) = reflSite0 y + Pi.single 0 1
        funext ν; by_cases hν : ν = 0
        · subst hν
          simp only [reflSite0, Function.update_self, Pi.sub_apply, Pi.add_apply,
            Pi.single_eq_same]
          abel
        · simp [reflSite0, hν]
      · change reflSite0 (y + Pi.single 0 1) = reflSite0 y - Pi.single 0 1
        funext ν; by_cases hν : ν = 0
        · subst hν
          simp only [reflSite0, Function.update_self, Pi.sub_apply, Pi.add_apply,
            Pi.single_eq_same]
          abel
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

private lemma displacedPlaqMonomial_cellRefl0_fbtc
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
    have hback1 : shiftSite4D (shiftSite4D z μ) ν - Pi.single μ 1 =
        shiftSite4D z ν := by
      rw [shiftSite4D_eq_add_single, shiftSite4D_eq_add_single,
        shiftSite4D_eq_add_single]
      abel
    have hback2 : shiftSite4D z ν - Pi.single ν 1 = z := by
      rw [shiftSite4D_eq_add_single, add_sub_cancel_right]
    simp only [pathHolonomy4D, stepLinkElem4D, stepSite4D, ↓reduceIte,
      Bool.false_eq_true, hsh, hback1, hback2, mul_one, orientedPlaqHolonomy4D]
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
    · rw [horient_eq (reflLinkConfig0 U), pathHolonomy4D_refl0_fbtc, hsite1]
      let y0 : Site4D N := x + idxSite N (Function.update δ 0 (-δ 0))
      have hy1 : x + idxSite N (Function.update δ 0 (1 - δ 0)) =
          y0 + Pi.single 0 1 := by
        ext α; by_cases hα : α = 0
        · subst hα
          dsimp only [y0]
          simp only [idxSite, Function.update_self, Pi.add_apply,
            Pi.single_eq_same, Int.cast_sub, Int.cast_one, Int.cast_neg]
          ring
        · simp [y0, idxSite, hα]
      rw [hy1]
      rcases h0 with rfl | rfl
      · have hν : ν ≠ 0 := fun h ↦ hμν h.symm
        have h1 : icnrReflStep0 (0, true) = (0, false) := rfl
        have h2 : icnrReflStep0 (ν, true) = (ν, true) := by simp [icnrReflStep0, hν]
        have h3 : icnrReflStep0 (0, false) = (0, true) := rfl
        have h4 : icnrReflStep0 (ν, false) = (ν, false) := by simp [icnrReflStep0, hν]
        simp only [List.map, h1, h2, h3, h4, pathHolonomy4D, stepLinkElem4D,
          stepSite4D, Bool.false_eq_true, ↓reduceIte, add_sub_cancel_right, mul_one]
        have hcomm : y0 + Pi.single ν 1 + Pi.single 0 1 =
            y0 + Pi.single 0 1 + Pi.single ν 1 := by abel
        rw [hcomm, add_sub_cancel_right]
        have hsh0 : y0 + Pi.single 0 1 = shiftSite4D y0 0 :=
          (shiftSite4D_eq_add_single y0 0).symm
        have hshν : y0 + Pi.single ν 1 = shiftSite4D y0 ν :=
          (shiftSite4D_eq_add_single y0 ν).symm
        rw [hsh0, hshν]
        have hgrp : (U (y0, 0))⁻¹ * (U (y0, ν) * (U (shiftSite4D y0 ν, 0) *
              (U (shiftSite4D y0 0, ν))⁻¹)) =
            (U (y0, 0))⁻¹ * (orientedPlaqHolonomy4D U y0 0 ν)⁻¹ *
              (U (y0, 0))⁻¹⁻¹ := by
          unfold orientedPlaqHolonomy4D; group
        rw [hgrp, hs_conj, hs_inv]
      · have hμ : μ ≠ 0 := hμν
        have h1 : icnrReflStep0 (μ, true) = (μ, true) := by simp [icnrReflStep0, hμ]
        have h2 : icnrReflStep0 (0, true) = (0, false) := rfl
        have h3 : icnrReflStep0 (μ, false) = (μ, false) := by simp [icnrReflStep0, hμ]
        have h4 : icnrReflStep0 (0, false) = (0, true) := rfl
        simp only [List.map, h1, h2, h3, h4, pathHolonomy4D, stepLinkElem4D,
          stepSite4D, Bool.false_eq_true, ↓reduceIte, mul_one]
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
            (U (y0, 0))⁻¹ * (orientedPlaqHolonomy4D U y0 μ 0)⁻¹ *
              (U (y0, 0))⁻¹⁻¹ := by
          unfold orientedPlaqHolonomy4D; group
        rw [hgrp, hs_conj, hs_inv]
  · simp only [h0, ↓reduceIte]
    have hμ0 : μ ≠ 0 := fun h ↦ h0 (Or.inl h)
    have hν0 : ν ≠ 0 := fun h ↦ h0 (Or.inr h)
    rw [horient_eq (reflLinkConfig0 U), pathHolonomy4D_refl0_fbtc, hsite1]
    have h1 : icnrReflStep0 (μ, true) = (μ, true) := by simp [icnrReflStep0, hμ0]
    have h2 : icnrReflStep0 (ν, true) = (ν, true) := by simp [icnrReflStep0, hν0]
    have h3 : icnrReflStep0 (μ, false) = (μ, false) := by simp [icnrReflStep0, hμ0]
    have h4 : icnrReflStep0 (ν, false) = (ν, false) := by simp [icnrReflStep0, hν0]
    simp only [List.map, h1, h2, h3, h4, ← horient_eq]

private lemma displacedPlaqCombo_hypercubic_cellRefl0_fbtc
    {N : Fin 4 → ℕ} {G : Type*} [Group G] {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u)
    {a_lat : ℕ → ℝ} (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (u : DisplacedPlaqMonomial4D) (m : ℕ) (x : Site4D N) (U : Link4D N → G) :
    displacedPlaqCombo s u ((hypercubicReflWiredTower4D a_lat ha_pos).polyMix u m)
        (cellRefl0 x) (reflLinkConfig0 U) =
      displacedPlaqCombo s u ((hypercubicReflWiredTower4D a_lat ha_pos).polyMix u m)
        x U := by
  have heq_sum : ∀ (y : Site4D N) (W : Link4D N → G),
      displacedPlaqCombo s u ((hypercubicReflWiredTower4D a_lat ha_pos).polyMix u m)
        y W =
      ∑ g : SignedPerm4, displacedPlaqMonomial s (actCellPlaqWord g u) y W := by
    intro y W
    unfold displacedPlaqCombo
    dsimp only [hypercubicReflWiredTower4D]
    simp only [List.map_cons, List.map_map, Function.comp_def, one_mul,
      List.sum_cons, neg_one_mul, add_neg_cancel_left]
    rw [← Finset.sum_map_toList (Finset.univ : Finset SignedPerm4)
      (fun g ↦ displacedPlaqMonomial s (actCellPlaqWord g u) y W)]
  rw [heq_sum, heq_sum]
  have hpt : ∀ g : SignedPerm4,
      displacedPlaqMonomial s (actCellPlaqWord g u)
          (cellRefl0 x) (reflLinkConfig0 U) =
        displacedPlaqMonomial s (actCellPlaqWord (reflAxis 0 * g) u) x U := by
    intro g
    rw [displacedPlaqMonomial_cellRefl0_fbtc hs_conj hs_inv,
      ← actCellPlaqWord_reflAxis0_fbtc, ← actCellPlaqWord_mul_fbtc]
  simp_rw [hpt]
  exact Equiv.sum_comp (Equiv.mulLeft (reflAxis 0))
    (fun g : SignedPerm4 ↦ displacedPlaqMonomial s (actCellPlaqWord g u) x U)

/-- **`FBTC3c` (`tunedHypercubicReflWiredTower4D_classLaws_and_cellRefl0`):**
    Certifies **in Lean** that `tunedHypercubicReflWiredTower4D` (carrying `β_m`-scaled stress
    multipliers and arbitrary `SignedPerm4`-symmetrized lower-dimension plaquette-word
    subtractions `polySub`) satisfies **all three hypotheses** of `FBTC2`
    (`HasPolyBoundedRenormMultipliers4D`, `IsReflWiredRenormPackage4D`, and
    `Tendsto Z_trace_mix atTop (nhds z_tr_0)`), retaining exact `cellRefl0` reflection invariance
    on every `displacedPlaqCombo`. -/
theorem tunedHypercubicReflWiredTower4D_classLaws_and_cellRefl0
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ}
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf z_tr₀ : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    (β_G z_diag z_off z_tr : ℕ → ℝ)
    (polySub : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D))
    (hβ_pos : ∀ m : ℕ, 0 < β_G m)
    (hzd_pos : ∀ m : ℕ, 0 < z_diag m)
    (hzo_pos : ∀ m : ℕ, 0 < z_off m)
    (hZ_tr : Tendsto z_tr atTop (𝓝 z_tr₀))
    (hβ_poly : ∃ (C_β : ℝ) (q_β : ℕ), 0 ≤ C_β ∧ ∀ m : ℕ,
      |β_G m| ≤ C_β * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q_β)
    (hzd_poly : ∃ (C_d : ℝ) (q_d : ℕ), 0 ≤ C_d ∧ ∀ m : ℕ,
      |z_diag m| ≤ C_d * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q_d)
    (hzo_poly : ∃ (C_o : ℝ) (q_o : ℕ), 0 ≤ C_o ∧ ∀ m : ℕ,
      |z_off m| ≤ C_o * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q_o)
    (hsub_poly : ∀ w : DisplacedPlaqMonomial4D,
      ∃ (C_s : ℝ) (q_s : ℕ), 0 ≤ C_s ∧ ∀ m : ℕ,
        (((polySub w m).map fun r ↦ |r.1|).sum) ≤
          C_s * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q_s) :
    letI : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    let ha_pos := (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1
    let T := tunedHypercubicReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
      β_G z_diag z_off z_tr polySub ha_pos hβ_pos hzd_pos hzo_pos
    HasPolyBoundedRenormMultipliers4D
      (L.carrier.wilsonPlaq 1) L.repDim d_F (twoLoopSpacing ℓ_conf M₁) T ∧
    IsReflWiredRenormPackage4D L.carrier F_faith.rep M₁ K
      (twoLoopSpacing ℓ_conf M₁) T canonicalReflWiredPUV nonTagBijectiveEmbed ∧
    Tendsto T.Z_trace_mix atTop (𝓝 z_tr₀) ∧
    (∀ (w : DisplacedPlaqMonomial4D) (m : ℕ)
      (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      displacedPlaqCombo L.carrier.wilsonPlaq w (T.polyMix w m)
          (cellRefl0 x) (reflLinkConfig0 U) =
        displacedPlaqCombo L.carrier.wilsonPlaq w (T.polyMix w m) x U) := by
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
    ⟨(twoLoopTorusSide_pos hM₁ K m).ne'⟩
  have hsp := twoLoopSpacing_properties hℓ hM₁
  set a_lat := twoLoopSpacing ℓ_conf M₁
  set H0 := hypercubicReflWiredTower4D a_lat hsp.1
  set T := tunedHypercubicReflWiredTower4D a_lat
    β_G z_diag z_off z_tr polySub hsp.1 hβ_pos hzd_pos hzo_pos
  obtain ⟨hpoly0, hwired0, _⟩ :=
    hypercubicReflWiredTower4D_signedPerm384_and_outright_kinds123 L F_faith hℓ M₁
      0 (fun _ ↦ 0) K
  have hM1_ge1 : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁
  have hone_le_inv : ∀ m : ℕ, 1 ≤ ℓ_conf * (a_lat m)⁻¹ := fun m ↦ by
    change 1 ≤ ℓ_conf * (twoLoopSpacing ℓ_conf M₁ m)⁻¹
    unfold twoLoopSpacing
    rw [inv_div, mul_div_cancel₀ _ hℓ.ne']
    unfold dyadicConfBase
    push_cast
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    nlinarith
  have hpow_le_inv : ∀ (q : ℕ) (m : ℕ), 1 ≤ ℓ_conf ^ q * (a_lat m)⁻¹ ^ q :=
    fun q m ↦ by
      rw [← mul_pow]
      exact one_le_pow₀ (hone_le_inv m)
  obtain ⟨C_β, q_β, hCβ_nn, hβ_bd⟩ := hβ_poly
  obtain ⟨C_d, q_d, hCd_nn, hzd_bd⟩ := hzd_poly
  obtain ⟨C_o, q_o, hCo_nn, hzo_bd⟩ := hzo_poly
  have hpoly_T : HasPolyBoundedRenormMultipliers4D
      (L.carrier.wilsonPlaq 1) L.repDim d_F a_lat T := by
    refine ⟨hpoly0.1, ?_, ?_, hpoly0.2.2.2.1, ?_,
      hpoly0.2.2.2.2.2.1, hpoly0.2.2.2.2.2.2⟩
    · refine ⟨C_d * C_β, q_d + q_β + 4, mul_nonneg hCd_nn hCβ_nn, fun m ↦ ?_⟩
      change |z_diag m * β_G m * (a_lat m)⁻¹ ^ 4| ≤ _
      have ha4_pos : 0 < (a_lat m)⁻¹ ^ 4 := pow_pos (inv_pos.mpr (hsp.1 m)) 4
      rw [abs_mul, abs_mul, abs_of_pos ha4_pos]
      have hm1 := mul_le_mul (hzd_bd m) (hβ_bd m) (abs_nonneg _)
        (mul_nonneg hCd_nn (pow_nonneg (inv_nonneg.mpr (hsp.1 m).le) q_d))
      have hm2 := mul_le_mul_of_nonneg_right hm1 ha4_pos.le
      have halg : (C_d * (a_lat m)⁻¹ ^ q_d) * (C_β * (a_lat m)⁻¹ ^ q_β) *
            (a_lat m)⁻¹ ^ 4 =
          (C_d * C_β) * (a_lat m)⁻¹ ^ (q_d + q_β + 4) := by
        rw [pow_add, pow_add]; ring
      linarith
    · refine ⟨C_o * C_β, q_o + q_β + 4, mul_nonneg hCo_nn hCβ_nn, fun m ↦ ?_⟩
      change |z_off m * β_G m * (a_lat m)⁻¹ ^ 4| ≤ _
      have ha4_pos : 0 < (a_lat m)⁻¹ ^ 4 := pow_pos (inv_pos.mpr (hsp.1 m)) 4
      rw [abs_mul, abs_mul, abs_of_pos ha4_pos]
      have hm1 := mul_le_mul (hzo_bd m) (hβ_bd m) (abs_nonneg _)
        (mul_nonneg hCo_nn (pow_nonneg (inv_nonneg.mpr (hsp.1 m).le) q_o))
      have hm2 := mul_le_mul_of_nonneg_right hm1 ha4_pos.le
      have halg : (C_o * (a_lat m)⁻¹ ^ q_o) * (C_β * (a_lat m)⁻¹ ^ q_β) *
            (a_lat m)⁻¹ ^ 4 =
          (C_o * C_β) * (a_lat m)⁻¹ ^ (q_o + q_β + 4) := by
        rw [pow_add, pow_add]; ring
      linarith
    · intro w
      obtain ⟨C_0, q_0, hC0_nn, h0_bd⟩ := hpoly0.2.2.2.2.1 w
      obtain ⟨C_s, q_s, hCs_nn, hs_bd⟩ := hsub_poly w
      let p_w : ℕ := canonicalReflWiredPUV (embedPoly4D w)
      set M_s : ℝ := max 1 (L.carrier.wilsonPlaq 1)
      have hMs1 : 1 ≤ M_s := le_max_left 1 _
      let C_tot : ℝ := C_0 * ℓ_conf ^ (p_w + q_s) +
        384 * M_s ^ w.length * C_s * ℓ_conf ^ q_0
      have hCtot_nn : 0 ≤ C_tot := by
        dsimp only [C_tot]
        have h1 : 0 ≤ M_s ^ w.length := pow_nonneg (zero_le_one.trans hMs1) _
        positivity
      refine ⟨C_tot, q_0 + p_w + q_s, hCtot_nn, fun m ↦ ?_⟩
      have hZ_abs : |T.Z_poly w m| = (a_lat m)⁻¹ ^ p_w :=
        abs_of_pos (pow_pos (inv_pos.mpr (hsp.1 m)) p_w)
      have hZ_nn : 0 ≤ (a_lat m)⁻¹ ^ p_w := (pow_pos (inv_pos.mpr (hsp.1 m)) p_w).le
      have hsplit : |T.Z_poly w m| *
            (M_s ^ w.length +
              (((T.polyMix w m).map fun q ↦ |q.1| * M_s ^ q.2.length).sum)) =
          |H0.Z_poly w m| *
            (M_s ^ w.length +
              (((H0.polyMix w m).map fun q ↦ |q.1| * M_s ^ q.2.length).sum)) +
          (a_lat m)⁻¹ ^ p_w *
            (((expandSignedPermPlaqList (tunedPlaqSubValid w (polySub w m))).map
              fun q ↦ |q.1| * M_s ^ q.2.length).sum) := by
        change |H0.Z_poly w m| *
            (M_s ^ w.length +
              ((((H0.polyMix w m ++
                expandSignedPermPlaqList (tunedPlaqSubValid w (polySub w m))).map
                  fun q ↦ |q.1| * M_s ^ q.2.length)).sum)) = _
        rw [List.map_append, List.sum_append]
        have hZH : |H0.Z_poly w m| = (a_lat m)⁻¹ ^ p_w := hZ_abs
        rw [hZH]
        ring
      rw [hsplit]
      have hlen_v : ∀ r ∈ tunedPlaqSubValid w (polySub w m),
          r.2.length ≤ w.length := fun r hr ↦
        (of_decide_eq_true (List.mem_filter.mp hr).2).1
      have hexp_le := sum_abs_expandSignedPerm_le hMs1
        (tunedPlaqSubValid w (polySub w m)) hlen_v
      have hfilt_le := sum_abs_filter_le
        (fun r : ℝ × DisplacedPlaqMonomial4D ↦
          decide (r.2.length ≤ w.length ∧ plaqWordRadius r.2 ≤ plaqWordRadius w))
        (fun r ↦ |r.1|) (fun r ↦ abs_nonneg r.1) (polySub w m)
      have hsub_le : (((expandSignedPermPlaqList
            (tunedPlaqSubValid w (polySub w m))).map
            fun q ↦ |q.1| * M_s ^ q.2.length).sum) ≤
          (384 * M_s ^ w.length * C_s) * (a_lat m)⁻¹ ^ q_s := by
        have h1 : 0 ≤ 384 * M_s ^ w.length :=
          mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans hMs1) _)
        have h2 := mul_le_mul_of_nonneg_left (hfilt_le.trans (hs_bd m)) h1
        have h3 := hexp_le.trans h2
        linarith
      have hterm1 : |H0.Z_poly w m| *
            (M_s ^ w.length +
              (((H0.polyMix w m).map fun q ↦ |q.1| * M_s ^ q.2.length).sum)) ≤
          (C_0 * ℓ_conf ^ (p_w + q_s)) * (a_lat m)⁻¹ ^ (q_0 + p_w + q_s) := by
        have hb0 := h0_bd m
        have hp1 := hpow_le_inv (p_w + q_s) m
        have hnn0 : 0 ≤ C_0 * (a_lat m)⁻¹ ^ q_0 :=
          mul_nonneg hC0_nn (pow_nonneg (inv_nonneg.mpr (hsp.1 m).le) q_0)
        have hm := mul_le_mul_of_nonneg_left hp1 hnn0
        rw [mul_one] at hm
        have halg : (C_0 * (a_lat m)⁻¹ ^ q_0) *
              (ℓ_conf ^ (p_w + q_s) * (a_lat m)⁻¹ ^ (p_w + q_s)) =
            (C_0 * ℓ_conf ^ (p_w + q_s)) * (a_lat m)⁻¹ ^ (q_0 + p_w + q_s) := by
          simp only [pow_add]; ring
        linarith
      have hterm2 : (a_lat m)⁻¹ ^ p_w *
            (((expandSignedPermPlaqList (tunedPlaqSubValid w (polySub w m))).map
              fun q ↦ |q.1| * M_s ^ q.2.length).sum) ≤
          (384 * M_s ^ w.length * C_s * ℓ_conf ^ q_0) *
            (a_lat m)⁻¹ ^ (q_0 + p_w + q_s) := by
        have hm1 := mul_le_mul_of_nonneg_left hsub_le hZ_nn
        have hp2 := hpow_le_inv q_0 m
        have hnn2 : 0 ≤ (a_lat m)⁻¹ ^ p_w *
            ((384 * M_s ^ w.length * C_s) * (a_lat m)⁻¹ ^ q_s) := by
          have h1 : 0 ≤ M_s ^ w.length := pow_nonneg (zero_le_one.trans hMs1) _
          have ha_pos : 0 < a_lat m := hsp.1 m
          positivity
        have hm2 := mul_le_mul_of_nonneg_left hp2 hnn2
        rw [mul_one] at hm2
        have halg : ((a_lat m)⁻¹ ^ p_w *
              ((384 * M_s ^ w.length * C_s) * (a_lat m)⁻¹ ^ q_s)) *
              (ℓ_conf ^ q_0 * (a_lat m)⁻¹ ^ q_0) =
            (384 * M_s ^ w.length * C_s * ℓ_conf ^ q_0) *
              (a_lat m)⁻¹ ^ (q_0 + p_w + q_s) := by
          rw [pow_add, pow_add]; ring
        linarith
      dsimp only [C_tot]
      linarith
  have hT_refl : ∀ (w : DisplacedPlaqMonomial4D) (m : ℕ)
      (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      displacedPlaqCombo L.carrier.wilsonPlaq w (T.polyMix w m)
          (cellRefl0 x) (reflLinkConfig0 U) =
        displacedPlaqCombo L.carrier.wilsonPlaq w (T.polyMix w m) x U := by
    intro w m x U
    let L_sub := tunedPlaqSubValid w (polySub w m)
    have hsplit_combo : ∀ (y : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
        (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
        displacedPlaqCombo L.carrier.wilsonPlaq w (T.polyMix w m) y W =
          displacedPlaqCombo L.carrier.wilsonPlaq w (H0.polyMix w m) y W +
            ((L_sub.map fun r ↦ r.1 *
              displacedPlaqCombo L.carrier.wilsonPlaq r.2
                (H0.polyMix r.2 m) y W).sum) := by
      intro y W
      change displacedPlaqMonomial L.carrier.wilsonPlaq w y W +
          (((H0.polyMix w m ++ expandSignedPermPlaqList L_sub).map
            fun q ↦ q.1 * displacedPlaqMonomial L.carrier.wilsonPlaq q.2 y W).sum) = _
      rw [List.map_append, List.sum_append, ← add_assoc,
        sum_expandSignedPerm_combo_eq L.carrier.wilsonPlaq hsp.1 m L_sub y W]
      rfl
    rw [hsplit_combo, hsplit_combo,
      displacedPlaqCombo_hypercubic_cellRefl0_fbtc L.carrier.wilsonPlaq_conj
        L.carrier.wilsonPlaq_inv hsp.1 w m x U]
    congr 2
    refine List.map_congr_left fun r _ ↦ ?_
    rw [displacedPlaqCombo_hypercubic_cellRefl0_fbtc L.carrier.wilsonPlaq_conj
      L.carrier.wilsonPlaq_inv hsp.1 r.2 m x U]
  obtain ⟨v0, hv0⟩ := hwired0.hinr_shift_refl
  let v_T : NonTagSummand4D → Fin 4 → ℤ
    | Sum.inl _ => 0
    | Sum.inr r => v0 (Sum.inr r)
  have hidx0 : ∀ {N : Fin 4 → ℕ}, idxSite N 0 = 0 :=
    funext fun _ ↦ by simp [idxSite]
  have hwired_T : IsReflWiredRenormPackage4D L.carrier F_faith.rep M₁ K a_lat
      T canonicalReflWiredPUV nonTagBijectiveEmbed :=
    { hp_curv_eq := hwired0.hp_curv_eq
      hcurv_bare_bdd := hwired0.hcurv_bare_bdd
      hmix_parity := hwired0.hmix_parity
      hfig8_mix := hwired0.hfig8_mix
      hp_fig8 := hwired0.hp_fig8
      hfig8_bare_lo := hwired0.hfig8_bare_lo
      hem_mix := hwired0.hem_mix
      hp_em := hwired0.hp_em
      hem_bare_lo := hwired0.hem_bare_lo
      hinr_shift_refl := ⟨v_T, fun s ↦ by
        rcases s with w | r
        · refine Eventually.of_forall fun m x U ↦ ?_
          change kroneckerThetaSign nonTagBijectiveEmbed (Sum.inr (Sum.inl w)) *
              displacedPlaqCombo L.carrier.wilsonPlaq w (T.polyMix w m)
                (cellRefl0 x) (reflLinkConfig0 U) =
            displacedPlaqCombo L.carrier.wilsonPlaq w (T.polyMix w m)
              (x + idxSite (cube4 (twoLoopTorusSide M₁ K m)) 0) U
          have hsgn : kroneckerThetaSign nonTagBijectiveEmbed (Sum.inr (Sum.inl w)) = 1 :=
            fullThetaSign4D_inr (Sum.inl w)
          rw [hsgn, one_mul, hidx0, add_zero]
          exact hT_refl w m x U
        · refine (hv0 (Sum.inr r)).mono fun m hm x U ↦ ?_
          have hic : ∀ (y : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
              (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
              icnrInrCombo L.carrier F_faith.rep T (Sum.inr r) m y W =
                icnrInrCombo L.carrier F_faith.rep H0 (Sum.inr r) m y W :=
            fun _ _ ↦ by rcases r with p | p <;> rfl
          dsimp only [v_T]
          rw [hic, hic]
          exact hm x U⟩ }
  exact ⟨hpoly_T, hwired_T, hZ_tr, hT_refl⟩

end

end Aperanton.FreeBaseTowerClassLayer3BReduction4D
