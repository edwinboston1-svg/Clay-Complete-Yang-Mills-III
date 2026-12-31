/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientContinuumUniversality4D
import Aperanton.UVShortDistanceAFAndAnnulus4D
import Aperanton.UVCompositeOperatorLocalization4D
import Aperanton.MultiChannelContinuumDischarges4D
import Aperanton.AllTwentySimpleFamiliesComplete4D

/-!
# Multi-Channel Universal-Cover Pullback, Discrete Stress IBP, and UV/OPE Transfer

Serves `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`,
Section 12 (`MCLU1`–`MCLU5`):

1. **Section 1 (`MCLU1`, Universal-Cover Pullback of `FullChannelIdx4D`, `cellRefl0SymPartner`,
   and Two-Sided `FaithfulGaugeCarrier` Dichotomy):**
   - `pullbackContUnitaryRep`, `pullbackGaugeCarrier`, `cellRefl0SymPartner`, and
     `pullbackFaithfulCarrierOfBij`.
   - `cover_pullback_latticeChannelObs4D_and_schwinger_eq` (`MCLU1a`, zero open hypotheses) and
     `cover_pullback_latticeChannelObs4D_gauge_inv` (`MCLU1a'`, zero open hypotheses):
     linkwise `reflLinkConfig0` commutation with `π_G`, exact pointwise pullback, `G_sc`-gauge
     invariance, and `π_G.ker` 1-cochain invariance of `latticeChannelObs4D` and
     `cellRefl0SymPartner` across all four summands of `FullChannelIdx4D`, and exact identity of
     `latticeMixedSiteCorr`, `latticeMixedSchwinger`, `ballCondExpect`, and `annulusCondCentred`.
   - `cover_faithfulPullback_dichotomy_and_su2_so3_foil` (`MCLU1b`, zero open hypotheses): proves
     that whenever `π_G.ker ≠ ⊥` (concretely `su2ToSO3 : SU2Group →* SONGroup 3`), no
     `FaithfulGaugeCarrier` on `G_sc` can pull back `F_faith.rep`, that non-surjective `1` refutes
     `IsSubspaceIrreducible` for `2 ≤ d`, and that bijective `π_G` lifts `F_faith` preserving
     `.c_R` and `Module.finrank ℝ` of `lieAlg`.

2. **Section 2 (`MCLU2`, Multi-Channel Linear-`n!` Shell Bounds, Factored `(E0')` Growth,
   Two-Bridge Cover-to-Quotient `latticeMixedSiteCorr` Transfer, and `cellRefl0` OS Transfer):**
   - `cover_multichannel_annulus_linear_factorial_and_e0prime` (`MCLU2a`),
     `faithful_self_multichannel_quotient_transfer_exact` (`MCLU2b-1`, zero open hypotheses),
     `twoBridge_multichannel_quotient_shell_and_schwinger_transfer` (`MCLU2b-2`), and
     `mixed_cellRefl0_schwinger_and_os_gap_transfer` (`MCLU2c`).

3. **Section 3 (`MCLU3`, Exact Smeared Discrete Integration by Parts for `latSymDivStressCov`,
   Continuum `hEuclid_div` Equivalence, and Cover-to-Quotient `SO(4, ℝ)` Tensor Restoration):**
   - `slotDirDerivOffDiag`, `symDiffSchwartz`, `symDiffSchwartz_apply`, and
     `latRenormSymDivStress`.
   - `integral_symDiffSchwartz_stress_eq_neg_latRenormSymDivStress` (`MCLU3a`, zero open
     hypotheses), `euclid_stress_ward_iff_lattice_symDivStress_tendsto_zero` (`MCLU3b`), and
     `multichannel_so4_schwinger_covariance_from_cover_defect` (`MCLU3c`).

4. **Section 4 (`MCLU4`, All-Channel GNS 1-Point Vacuum Orthogonality, Positive-Norm Reflection
   Excitations, `[1/2, 1]` Closed-Loop Rescaling, and Cover-to-Quotient Wilson OPE Transfer):**
   - `mcGNSChannelState_vac_orthog_and_pos_norm_from_lattice` (`MCLU4a`) and
     `continuum_wilson_ope_from_cover_and_lattice_ope` (`MCLU4b`).

5. **Section 5 (`MCLU5`, Master Layer-3B Subsequence, Parametric `c_AF` `JW-2`, and Synthesis
   Weld):**
   - `layer3B_multichannel_subseq_and_parametric_jw2` (`MCLU5a`) and
     `layer3B_clayComplete_of_multichannel_uv_and_glaser_bridge` (`MCLU5b`).

## Attribution (`W = 0`)

Wilson lattice gauge theory (1974), Hasenfratz–Hasenfratz 1-loop/2-loop lattice coupling shifts
(1980), Osterwalder–Seiler reflection positivity (1978), Symanzik / Caracciolo–Curci–Menotti–
Pelissetto lattice energy-momentum renormalization (1983/1989), and Wilson operator product
expansions (1969) carry `W = 0`. All 4D Lean 4 formalizations and cover-to-quotient multi-channel
discharges here are proved constructively from Mathlib foundations alone.

## What this file does not prove

- `MCLU2a`, `MCLU2b-2`, `MCLU2c`, `MCLU3b`, `MCLU3c`, `MCLU4a`, `MCLU4b`, `MCLU5a`, and `MCLU5b`
  take the non-abelian curved-background multiscale UV / polymer / operator-mixing inputs on the
  faithful cover `(G_sc, F_sc)` (single-origin thick-annulus moment bounds `hann_sc`, Bridge-I/II
  mixed shell differences for non-trivial central quotients or distinct representation pairs,
  asymptotic `cellRefl0` partner convergence, `SO(4)` rotational defect vanishing, operator-mixed
  `latRenormSymDivStress` Ward defect vanishing for `m ≥ 1`, positive two-point channel reflection
  floors, and finite-lattice short-distance OPE remainders) as explicit hypotheses; only `MCLU1a`,
  `MCLU1a'`, `MCLU1b`, `faithful_self_multichannel_quotient_transfer_exact`, and `MCLU3a` hold with
  zero open hypotheses on the finite-torus Wilson measure.
- `(UNB)` is not proved. The four-dimensional continuum gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelLatticeUVAndCover4D

open Aperanton.LatticeStressFieldDiagonalSignChanged4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagTimeGap
open Aperanton.LorentzForwardTube4D Aperanton.OSPoincareAndTube4D
open Aperanton.OSBoostForwardCone4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.OSRealTime
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.ClassicalSpAndSpinGroups4D
open Aperanton.AllTwentySimpleFamiliesComplete4D

export Aperanton.UVShortDistanceAFAndAnnulus4D (cAFCube twoPointRadialAF)
export Aperanton.QuotientContinuumUniversality4D (killingAmplitudeRatio sheetTamedCoverPlaq)

noncomputable section

/-! ## Section 1 (`MCLU1`): Universal-Cover Pullback of `FullChannelIdx4D`, `cellRefl0SymPartner`,
and Two-Sided `FaithfulGaugeCarrier` Dichotomy -/

/-- Pullback of a continuous finite-dimensional unitary representation `R : ContUnitaryRep G d`
    along any continuous group homomorphism `π_G : G_sc →* G` (`R_aux ∘ π_G`, used for auxiliary
    closed-loop channels `embedAuxLoopPoly4D` without requiring injectivity on `G_sc`). -/
def pullbackContUnitaryRep
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G] {d : ℕ}
    (π_G : G_sc →* G) (hπ_cont : Continuous π_G)
    (R : ContUnitaryRep G d) : ContUnitaryRep G_sc d where
  ρ u := R.ρ (π_G u)
  ρ_one := by rw [map_one, R.ρ_one]
  ρ_mul u v := by rw [map_mul, R.ρ_mul]
  ρ_unitary u := R.ρ_unitary (π_G u)
  ρ_cont i j := (R.ρ_cont i j).comp hπ_cont

/-- Pullback of a `CompactNonAbelianGaugeCarrier G d` along any continuous **surjective** group
    homomorphism `π_G : G_sc →* G`: surjectivity preserves `G`-invariant subspaces and hence
    `IsSubspaceIrreducible` without requiring `π_G` to have trivial kernel. -/
def pullbackGaugeCarrier
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G] {d : ℕ}
    (π_G : G_sc →* G) (hπ_cont : Continuous π_G)
    (hπ_surj : Function.Surjective π_G)
    (C : CompactNonAbelianGaugeCarrier G d) : CompactNonAbelianGaugeCarrier G_sc d where
  rep := pullbackContUnitaryRep π_G hπ_cont C.rep
  two_le_dim := C.two_le_dim
  subspace_irred := by
    refine ⟨C.subspace_irred.1, fun W hW ↦ C.subspace_irred.2 W fun g v hv ↦ ?_⟩
    obtain ⟨u, rfl⟩ := hπ_surj g
    exact hW u v hv

/-- Clover / site-reflection symmetrized lattice partner
    `(1 / 2) * (φ x U + θ * φ (cellRefl0 x) (reflLinkConfig0 U))`, judgmentally equal (`rfl`) to
    `MultiChannelGlaserBoostAndOPE4D.reflSymObs θ φ x U`. -/
def cellRefl0SymPartner
    {G : Type*} [Group G] {N : Fin 4 → ℕ}
    (θ : ℝ) (φ : Site4D N → (Link4D N → G) → ℝ)
    (x : Site4D N) (U : Link4D N → G) : ℝ :=
  (1 / 2 : ℝ) * (φ x U + θ * φ (cellRefl0 x) (reflLinkConfig0 U))

private lemma map_orientedPlaqHolonomy4D
    {G_sc G : Type*} [Group G_sc] [Group G] {N : Fin 4 → ℕ}
    (π_G : G_sc →* G) (U : Link4D N → G_sc) (y : Site4D N) (μ ν : Fin 4) :
    orientedPlaqHolonomy4D (fun e ↦ π_G (U e)) y μ ν =
      π_G (orientedPlaqHolonomy4D U y μ ν) := by
  unfold orientedPlaqHolonomy4D
  simp only [map_mul, map_inv]

private lemma map_stepLinkElem4D
    {G_sc G : Type*} [Group G_sc] [Group G] {N : Fin 4 → ℕ}
    (π_G : G_sc →* G) (U : Link4D N → G_sc) (y : Site4D N) (st : Fin 4 × Bool) :
    stepLinkElem4D (fun e ↦ π_G (U e)) y st = π_G (stepLinkElem4D U y st) := by
  unfold stepLinkElem4D
  split_ifs
  · rfl
  · exact (map_inv π_G _).symm

private lemma map_pathHolonomy4D
    {G_sc G : Type*} [Group G_sc] [Group G] {N : Fin 4 → ℕ}
    (π_G : G_sc →* G) (U : Link4D N → G_sc) (y : Site4D N) :
    ∀ steps : List (Fin 4 × Bool),
      pathHolonomy4D (fun e ↦ π_G (U e)) y steps = π_G (pathHolonomy4D U y steps)
  | [] => (map_one π_G).symm
  | st :: rest => by
      simp only [pathHolonomy4D]
      rw [map_stepLinkElem4D, map_pathHolonomy4D π_G U (stepSite4D y st) rest, map_mul]

private lemma map_cubeEdge
    {G_sc G : Type*} [Group G_sc] [Group G] {N : Fin 4 → ℕ}
    (π_G : G_sc →* G) (U : Link4D N → G_sc)
    (x : Site4D N) (ε : Fin 4 → Bool) (μ : Fin 4) :
    cubeEdge (fun e ↦ π_G (U e)) x ε μ = π_G (cubeEdge U x ε μ) := by
  unfold cubeEdge
  split_ifs
  · exact (map_inv π_G _).symm
  · rfl

private lemma map_orientedCornerPlaq
    {G_sc G : Type*} [Group G_sc] [Group G] {N : Fin 4 → ℕ}
    (π_G : G_sc →* G) (U : Link4D N → G_sc)
    (x : Site4D N) (ε : Fin 4 → Bool) (μ ν : Fin 4) :
    orientedCornerPlaq (fun e ↦ π_G (U e)) x ε μ ν =
      π_G (orientedCornerPlaq U x ε μ ν) := by
  unfold orientedCornerPlaq rawCornerLoop
  split_ifs
  · simp only [map_cubeEdge, map_mul]
  · simp only [map_cubeEdge, map_mul]

private lemma pullback_plaqDualPseudoscalarField
    {G_sc G : Type*} [Group G_sc] [Group G] {N : Fin 4 → ℕ}
    (π_G : G_sc →* G) (s : G → ℝ) (x : Site4D N) (U : Link4D N → G_sc) :
    plaqDualPseudoscalarField (s ∘ π_G) x U =
      plaqDualPseudoscalarField s x (fun e ↦ π_G (U e)) := by
  unfold plaqDualPseudoscalarField cornerDualDensity curvBilinear
  simp only [Function.comp_apply, map_one, map_orientedCornerPlaq, map_mul, map_inv]

private lemma pullback_plaqStressTensorFieldCov
    {G_sc G : Type*} [Group G_sc] [Group G] {N : Fin 4 → ℕ}
    (π_G : G_sc →* G) (s : G → ℝ) (μ ν : Fin 4) (x : Site4D N) (U : Link4D N → G_sc) :
    plaqStressTensorFieldCov (s ∘ π_G) μ ν x U =
      plaqStressTensorFieldCov s μ ν x (fun e ↦ π_G (U e)) := by
  unfold plaqStressTensorFieldCov plaqStressTensorField cubePlanePlaqAvg curvBilinear
  by_cases h : μ = ν <;>
    simp [h, Function.comp_apply, map_one, map_orientedCornerPlaq, map_mul, map_inv]

private lemma pullback_displacedPlaqCombo
    {G_sc G : Type*} [Group G_sc] [Group G] {N : Fin 4 → ℕ}
    (π_G : G_sc →* G) (s : G → ℝ) (w : DisplacedPlaqMonomial4D)
    (mix : List (ℝ × DisplacedPlaqMonomial4D)) (x : Site4D N) (U : Link4D N → G_sc) :
    displacedPlaqCombo (s ∘ π_G) w mix x U =
      displacedPlaqCombo s w mix x (fun e ↦ π_G (U e)) := by
  have hmon : ∀ v : DisplacedPlaqMonomial4D,
      displacedPlaqMonomial (s ∘ π_G) v x U =
        displacedPlaqMonomial s v x (fun e ↦ π_G (U e)) := fun v ↦ by
    unfold displacedPlaqMonomial
    congr 1
    refine List.map_congr_left fun item _ ↦ ?_
    simp only [Function.comp_apply, map_orientedPlaqHolonomy4D]
  unfold displacedPlaqCombo
  rw [hmon w]
  congr 2
  refine List.map_congr_left fun p _ ↦ ?_
  rw [hmon p.2]

private lemma pullback_closedLoopPolyCombo
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G] {d : ℕ} {N : Fin 4 → ℕ}
    (π_G : G_sc →* G) (hπ_cont : Continuous π_G) (R : ContUnitaryRep G d)
    (p : ClosedLoopPoly4D) (mix : List (ℝ × ClosedLoopPoly4D))
    (x : Site4D N) (U : Link4D N → G_sc) :
    closedLoopPolyCombo (pullbackContUnitaryRep π_G hπ_cont R) p mix x U =
      closedLoopPolyCombo R p mix x (fun e ↦ π_G (U e)) := by
  have htr : ∀ (δ : Fin 4 → ℤ) (steps : List (Fin 4 × Bool)) (useIm : Bool),
      closedLoopTraceObs (pullbackContUnitaryRep π_G hπ_cont R) δ steps useIm x U =
        closedLoopTraceObs R δ steps useIm x (fun e ↦ π_G (U e)) := fun δ steps useIm ↦ by
    unfold closedLoopTraceObs ContUnitaryRep.char pullbackContUnitaryRep
    simp only [map_pathHolonomy4D]
  have hmon : ∀ q : ClosedLoopPoly4D,
      closedLoopMonomial (pullbackContUnitaryRep π_G hπ_cont R) q x U =
        closedLoopMonomial R q x (fun e ↦ π_G (U e)) := fun q ↦ by
    unfold closedLoopMonomial
    congr 1
    exact List.map_congr_left fun item _ ↦ htr item.1 item.2.1 item.2.2
  unfold closedLoopPolyCombo
  rw [hmon p]
  congr 2
  refine List.map_congr_left fun q _ ↦ ?_
  rw [hmon q.2]

private lemma pullback_latticeCurvQuadRaw
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G] {d : ℕ} {N : Fin 4 → ℕ}
    (π_G : G_sc →* G) (hπ_cont : Continuous π_G) (R : ContUnitaryRep G d)
    (i j k l : Fin 4) (x : Site4D N) (U : Link4D N → G_sc) :
    latticeCurvQuadRaw (pullbackContUnitaryRep π_G hπ_cont R) i j k l x U =
      latticeCurvQuadRaw R i j k l x (fun e ↦ π_G (U e)) := by
  unfold latticeCurvQuadRaw pullbackContUnitaryRep
  simp only [map_orientedPlaqHolonomy4D]

private lemma continuous_orientedPlaqHolonomy4D_site
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {N : Fin 4 → ℕ} (y : Site4D N) (μ ν : Fin 4) :
    Continuous (fun U : Link4D N → G ↦ orientedPlaqHolonomy4D U y μ ν) := by
  unfold orientedPlaqHolonomy4D
  exact (((continuous_apply (y, μ)).mul (continuous_apply (shiftSite4D y μ, ν))).mul
    (continuous_apply (shiftSite4D y ν, μ)).inv).mul (continuous_apply (y, ν)).inv

private lemma continuous_latticeChannelObs4D_site
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ)
    (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hφ_cont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_0pp m x))
    (P : CurvatureRenormTower4D)
    (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (N_lat m))) :
    Continuous (latticeChannelObs4D C R_aux N_lat φ_0pp P α m x) := by
  have hcurv : ∀ i j k l : Fin 4, Continuous (latticeCurvQuadRaw C.rep i j k l x) := by
    intro i j k l
    have hplaq : ∀ μ ν : Fin 4,
        Continuous (fun U : Link4D (cube4 (N_lat m)) → G ↦
          C.rep.ρ (orientedPlaqHolonomy4D U x μ ν)) :=
      fun μ ν ↦ continuous_pi fun a ↦ continuous_pi fun b ↦
        (C.rep.ρ_cont a b).comp (continuous_orientedPlaqHolonomy4D_site x μ ν)
    have hmat := ((hplaq i j).sub (hplaq j i)).mul ((hplaq k l).sub (hplaq l k))
    unfold latticeCurvQuadRaw Matrix.trace Matrix.diag
    exact (Complex.continuous_re.comp
      (continuous_finsetSum _ fun a _ ↦
        ((continuous_apply a).comp ((continuous_apply a).comp hmat)))).neg
  have hdisp_mon : ∀ w : DisplacedPlaqMonomial4D,
      Continuous (displacedPlaqMonomial C.wilsonPlaq w x) := by
    intro w
    unfold displacedPlaqMonomial
    induction w with
    | nil => exact continuous_const
    | cons item rest ih =>
        simp only [List.map_cons, List.prod_cons]
        have hp : Continuous (fun U : Link4D (cube4 (N_lat m)) → G ↦
            C.wilsonPlaq (orientedPlaqHolonomy4D U (x + idxSite (cube4 (N_lat m)) item.1)
              item.2.1 item.2.2)) :=
          C.continuous_wilsonPlaq.comp
            (continuous_orientedPlaqHolonomy4D_site (x + idxSite (cube4 (N_lat m)) item.1)
              item.2.1 item.2.2)
        exact hp.mul ih
  have hpath : ∀ (y : Site4D (cube4 (N_lat m))) (steps : List (Fin 4 × Bool)),
      Continuous (fun U : Link4D (cube4 (N_lat m)) → G ↦ pathHolonomy4D U y steps) := by
    intro y steps
    induction steps generalizing y with
    | nil => exact continuous_const
    | cons st rest ih =>
        simp only [pathHolonomy4D]
        have hst : Continuous (fun U : Link4D (cube4 (N_lat m)) → G ↦ stepLinkElem4D U y st) := by
          unfold stepLinkElem4D
          split_ifs
          · exact continuous_apply _
          · exact (continuous_apply _).inv
        exact hst.mul (ih (stepSite4D y st))
  have hloop_mon : ∀ {d_r : ℕ} (R_r : ContUnitaryRep G d_r) (p : ClosedLoopPoly4D),
      Continuous (closedLoopMonomial R_r p x) := by
    intro d_r R_r p
    unfold closedLoopMonomial
    induction p with
    | nil => exact continuous_const
    | cons item rest ih =>
        simp only [List.map_cons, List.prod_cons]
        have htr : Continuous (closedLoopTraceObs R_r item.1 item.2.1 item.2.2 x) := by
          unfold closedLoopTraceObs ContUnitaryRep.char Matrix.trace Matrix.diag
          by_cases hd : netLoopDisp4D item.2.1 = 0
          · simp only [hd, ↓reduceIte]
            have hch : Continuous (fun U : Link4D (cube4 (N_lat m)) → G ↦
                ∑ a : Fin d_r, R_r.ρ (pathHolonomy4D U
                  (x + idxSite (cube4 (N_lat m)) item.1) item.2.1) a a) :=
              continuous_finsetSum _ fun a _ ↦
                (R_r.ρ_cont a a).comp (hpath _ item.2.1)
            by_cases hi : item.2.2 <;> simp only [hi, ↓reduceIte]
            · exact Complex.continuous_im.comp hch
            · exact Complex.continuous_re.comp hch
          · simp only [hd, ↓reduceIte]
            exact continuous_const
        exact htr.mul ih
  rcases α with t | w | p | p
  · cases t with
    | scalar0pp => exact hφ_cont m x
    | pseudoscalar0mp =>
        exact continuous_const.mul (continuous_plaqDualPseudoscalarField C.continuous_wilsonPlaq x)
    | stress2pp μ ν =>
        refine (continuous_const.mul
          (continuous_plaqStressTensorFieldCov C.continuous_wilsonPlaq μ ν x)).add ?_
        split_ifs
        · exact continuous_const.mul ((continuous_const.mul (hφ_cont m x)).sub continuous_const)
        · exact continuous_const
    | curvQuad i j k l =>
        refine (((continuous_const.mul (hcurv i j k l)).add ?_).add
          (continuous_const.mul (hφ_cont m x))).sub continuous_const
        exact continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
          continuous_finsetSum _ fun c _ ↦ continuous_finsetSum _ fun d' _ ↦
            continuous_const.mul (hcurv a b c d')
  · unfold latticeChannelObs4D displacedPlaqCombo
    refine continuous_const.mul (((hdisp_mon w).add ?_).sub continuous_const)
    induction P.polyMix w m with
    | nil => exact continuous_const
    | cons q qs ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (continuous_const.mul (hdisp_mon q.2)).add ih
  · unfold latticeChannelObs4D closedLoopPolyCombo
    refine continuous_const.mul (((hloop_mon C.rep p).add ?_).sub continuous_const)
    induction P.loopPolyMix p m with
    | nil => exact continuous_const
    | cons q qs ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (continuous_const.mul (hloop_mon C.rep q.2)).add ih
  · unfold latticeChannelObs4D closedLoopPolyCombo
    refine continuous_const.mul (((hloop_mon R_aux p).add ?_).sub continuous_const)
    induction P.auxLoopMix p m with
    | nil => exact continuous_const
    | cons q qs ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (continuous_const.mul (hloop_mon R_aux q.2)).add ih

/-- **`MCLU1a` (`cover_pullback_latticeChannelObs4D_and_schwinger_eq` — zero open hypotheses):**
    Along any continuous surjective group homomorphism `π_G : G_sc →* G`:
    1. `reflLinkConfig0` commutes linkwise with `π_G`;
    2. `latticeChannelObs4D` and `cellRefl0SymPartner` on `(pullbackGaugeCarrier π_G,
       pullbackContUnitaryRep π_G R_aux)` equal the exact pullbacks of their `(C, R_aux)`
       counterparts across all four summands of `FullChannelIdx4D`, and are strictly invariant
       under all `π_G.ker` 1-cochain shifts (`z e * U e` and `U e * z e`);
    3. `latticeMixedSiteCorr`, `latticeMixedSchwinger`, `ballCondExpect`, and
       `annulusCondCentred` on `(G_sc, C.wilsonPlaq ∘ π_G)` equal their `(G, C.wilsonPlaq)`
       counterparts identically at every finite torus size `N_lat m > 0`, spacing `a`, and `β`. -/
theorem cover_pullback_latticeChannelObs4D_and_schwinger_eq
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ}
    (π_G : G_sc →* G) (hπ_cont : Continuous π_G) (hπ_surj : Function.Surjective π_G)
    (C : CompactNonAbelianGaugeCarrier G d) (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hφ_cont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_0pp m x))
    (P : CurvatureRenormTower4D) (θ_sign : FullChannelIdx4D → ℝ) :
    let C_sc := pullbackGaugeCarrier π_G hπ_cont hπ_surj C
    let R_sc := pullbackContUnitaryRep π_G hπ_cont R_aux
    let φ_0pp_sc : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G_sc) → ℝ :=
      fun m x U ↦ φ_0pp m x (fun e ↦ π_G (U e))
    (∀ (m : ℕ) (U : Link4D (cube4 (N_lat m)) → G_sc),
      (fun e ↦ π_G (reflLinkConfig0 U e)) = reflLinkConfig0 (fun e ↦ π_G (U e))) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G_sc),
      latticeChannelObs4D C_sc R_sc N_lat φ_0pp_sc P α m x U =
        latticeChannelObs4D C R_aux N_lat φ_0pp P α m x (fun e ↦ π_G (U e))) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (z U : Link4D (cube4 (N_lat m)) → G_sc),
      (∀ e, z e ∈ π_G.ker) →
      latticeChannelObs4D C_sc R_sc N_lat φ_0pp_sc P α m x (fun e ↦ z e * U e) =
        latticeChannelObs4D C_sc R_sc N_lat φ_0pp_sc P α m x U ∧
      latticeChannelObs4D C_sc R_sc N_lat φ_0pp_sc P α m x (fun e ↦ U e * z e) =
        latticeChannelObs4D C_sc R_sc N_lat φ_0pp_sc P α m x U) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G_sc),
      cellRefl0SymPartner (θ_sign α)
          (latticeChannelObs4D C_sc R_sc N_lat φ_0pp_sc P α m) x U =
        cellRefl0SymPartner (θ_sign α)
          (latticeChannelObs4D C R_aux N_lat φ_0pp P α m) x (fun e ↦ π_G (U e))) ∧
    (∀ (m : ℕ) (β a : ℝ) (n : ℕ) (αs : Fin n → FullChannelIdx4D) (y : SpacetimeN n),
      latticeMixedSiteCorr C_sc.wilsonPlaq β (cube4 (N_lat m)) a n
          (fun i ↦ latticeChannelObs4D C_sc R_sc N_lat φ_0pp_sc P (αs i) m) y =
        latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat m)) a n
          (fun i ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (αs i) m) y) ∧
    (∀ (m : ℕ) (β a : ℝ) (n : ℕ) (αs : Fin n → FullChannelIdx4D)
      (F : SchwartzMap (SpacetimeN n) ℂ),
      latticeMixedSchwinger C_sc.wilsonPlaq β (cube4 (N_lat m)) a n
          (fun i ↦ latticeChannelObs4D C_sc R_sc N_lat φ_0pp_sc P (αs i) m) F =
        latticeMixedSchwinger C.wilsonPlaq β (cube4 (N_lat m)) a n
          (fun i ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (αs i) m) F) ∧
    (∀ (m r R : ℕ) (β : ℝ) (α : FullChannelIdx4D) (z : Site4D (cube4 (N_lat m)))
      (W : Link4D (cube4 (N_lat m)) → G_sc),
      ballCondExpect G_sc C_sc.wilsonPlaq β (N_lat m) r z
          (latticeChannelObs4D C_sc R_sc N_lat φ_0pp_sc P α m z) W =
        ballCondExpect G C.wilsonPlaq β (N_lat m) r z
          (latticeChannelObs4D C R_aux N_lat φ_0pp P α m z) (fun e ↦ π_G (W e)) ∧
      annulusCondCentred G_sc C_sc.wilsonPlaq β (N_lat m) R
          (latticeChannelObs4D C_sc R_sc N_lat φ_0pp_sc P α m) z W =
        annulusCondCentred G C.wilsonPlaq β (N_lat m) R
          (latticeChannelObs4D C R_aux N_lat φ_0pp P α m) z (fun e ↦ π_G (W e))) := by
  intro C_sc R_sc φ_0pp_sc
  have hs_eq : C_sc.wilsonPlaq = C.wilsonPlaq ∘ π_G := rfl
  have hrefl : ∀ (m : ℕ) (U : Link4D (cube4 (N_lat m)) → G_sc),
      (fun e ↦ π_G (reflLinkConfig0 U e)) = reflLinkConfig0 (fun e ↦ π_G (U e)) := by
    intro m U
    funext e
    unfold reflLinkConfig0
    by_cases h : e.2 = 0 <;> simp [h]
  have hobs : ∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G_sc),
      latticeChannelObs4D C_sc R_sc N_lat φ_0pp_sc P α m x U =
        latticeChannelObs4D C R_aux N_lat φ_0pp P α m x (fun e ↦ π_G (U e)) := by
    intro α m x U
    rcases α with t | w | p | p
    · cases t with
      | scalar0pp => rfl
      | pseudoscalar0mp =>
          simp only [latticeChannelObs4D, hs_eq, pullback_plaqDualPseudoscalarField]
      | stress2pp μ ν =>
          simp only [latticeChannelObs4D, hs_eq, pullback_plaqStressTensorFieldCov, φ_0pp_sc]
      | curvQuad i j k l =>
          have hrep : C_sc.rep = pullbackContUnitaryRep π_G hπ_cont C.rep := rfl
          simp only [latticeChannelObs4D, hrep, pullback_latticeCurvQuadRaw, φ_0pp_sc]
    · simp only [latticeChannelObs4D, hs_eq, pullback_displacedPlaqCombo]
    · have hrep : C_sc.rep = pullbackContUnitaryRep π_G hπ_cont C.rep := rfl
      simp only [latticeChannelObs4D, hrep, pullback_closedLoopPolyCombo]
    · simp only [latticeChannelObs4D, R_sc, pullback_closedLoopPolyCombo]
  have hcoch : ∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (z U : Link4D (cube4 (N_lat m)) → G_sc),
      (∀ e, z e ∈ π_G.ker) →
      latticeChannelObs4D C_sc R_sc N_lat φ_0pp_sc P α m x (fun e ↦ z e * U e) =
        latticeChannelObs4D C_sc R_sc N_lat φ_0pp_sc P α m x U ∧
      latticeChannelObs4D C_sc R_sc N_lat φ_0pp_sc P α m x (fun e ↦ U e * z e) =
        latticeChannelObs4D C_sc R_sc N_lat φ_0pp_sc P α m x U := by
    intro α m x z U hz
    have hL : (fun e ↦ π_G (z e * U e)) = fun e ↦ π_G (U e) := by
      funext e; rw [map_mul, MonoidHom.mem_ker.mp (hz e), one_mul]
    have hR : (fun e ↦ π_G (U e * z e)) = fun e ↦ π_G (U e) := by
      funext e; rw [map_mul, MonoidHom.mem_ker.mp (hz e), mul_one]
    rw [hobs, hobs, hobs, hL, hR]
    exact ⟨rfl, rfl⟩
  have hsym : ∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G_sc),
      cellRefl0SymPartner (θ_sign α)
          (latticeChannelObs4D C_sc R_sc N_lat φ_0pp_sc P α m) x U =
        cellRefl0SymPartner (θ_sign α)
          (latticeChannelObs4D C R_aux N_lat φ_0pp P α m) x (fun e ↦ π_G (U e)) := by
    intro α m x U
    unfold cellRefl0SymPartner
    rw [hobs, hobs, hrefl]
  have hcorr : ∀ (m : ℕ) (β a : ℝ) (n : ℕ) (αs : Fin n → FullChannelIdx4D) (y : SpacetimeN n),
      latticeMixedSiteCorr C_sc.wilsonPlaq β (cube4 (N_lat m)) a n
          (fun i ↦ latticeChannelObs4D C_sc R_sc N_lat φ_0pp_sc P (αs i) m) y =
        latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat m)) a n
          (fun i ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (αs i) m) y := by
    intro m β a n αs y
    unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
    have hcont_prod : Continuous (fun V : Link4D (cube4 (N_lat m)) → G ↦
        ∏ i : Fin n, latticeChannelObs4D C R_aux N_lat φ_0pp P (αs i) m
          (idxSite (cube4 (N_lat m)) (cellIdx a n y i)) V) :=
      continuous_finsetProd _ fun i _ ↦
        continuous_latticeChannelObs4D_site C R_aux N_lat φ_0pp hφ_cont P (αs i) m _
    have hexp := (ymExpect4D_pullback_of_continuous_surjective
      π_G hπ_cont hπ_surj C.continuous_wilsonPlaq β (cube4 (N_lat m))).2 _ hcont_prod
    rw [hexp, hs_eq]
    congr 1
    funext U
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact hobs (αs i) m (idxSite (cube4 (N_lat m)) (cellIdx a n y i)) U
  have hschw : ∀ (m : ℕ) (β a : ℝ) (n : ℕ) (αs : Fin n → FullChannelIdx4D)
      (F : SchwartzMap (SpacetimeN n) ℂ),
      latticeMixedSchwinger C_sc.wilsonPlaq β (cube4 (N_lat m)) a n
          (fun i ↦ latticeChannelObs4D C_sc R_sc N_lat φ_0pp_sc P (αs i) m) F =
        latticeMixedSchwinger C.wilsonPlaq β (cube4 (N_lat m)) a n
          (fun i ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (αs i) m) F := by
    intro m β a n αs F
    rw [latticeMixedSchwinger_apply_siteCorr, latticeMixedSchwinger_apply_siteCorr]
    congr 1
    funext y
    rw [hcorr m β a n αs y]
  have hhaar := probHaar_map_of_surjective π_G hπ_cont hπ_surj
  have hball : ∀ (m r R : ℕ) (β : ℝ) (α : FullChannelIdx4D) (z : Site4D (cube4 (N_lat m)))
      (W : Link4D (cube4 (N_lat m)) → G_sc),
      ballCondExpect G_sc C_sc.wilsonPlaq β (N_lat m) r z
          (latticeChannelObs4D C_sc R_sc N_lat φ_0pp_sc P α m z) W =
        ballCondExpect G C.wilsonPlaq β (N_lat m) r z
          (latticeChannelObs4D C R_aux N_lat φ_0pp P α m z) (fun e ↦ π_G (W e)) ∧
      annulusCondCentred G_sc C_sc.wilsonPlaq β (N_lat m) R
          (latticeChannelObs4D C_sc R_sc N_lat φ_0pp_sc P α m) z W =
        annulusCondCentred G C.wilsonPlaq β (N_lat m) R
          (latticeChannelObs4D C R_aux N_lat φ_0pp P α m) z (fun e ↦ π_G (W e)) := by
    intro m r R β α z W
    have hq := ballCondExpect_and_annulus_cover_pullback_eq
      π_G hπ_cont hhaar C.continuous_wilsonPlaq β (N_lat m) r R z W
    have h1 := hq.2.1 (continuous_latticeChannelObs4D_site C R_aux N_lat φ_0pp hφ_cont P α m z)
    have h2 := hq.2.2 (continuous_latticeChannelObs4D_site C R_aux N_lat φ_0pp hφ_cont P α m)
    have hf1 : (latticeChannelObs4D C_sc R_sc N_lat φ_0pp_sc P α m z) =
        fun U ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P α m z (fun e ↦ π_G (U e)) :=
      funext (hobs α m z)
    have hf2 : (latticeChannelObs4D C_sc R_sc N_lat φ_0pp_sc P α m) =
        fun x U ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P α m x (fun e ↦ π_G (U e)) := by
      funext x U; exact hobs α m x U
    rw [hs_eq, hf1, hf2]
    exact ⟨h1, h2⟩
  exact ⟨hrefl, hobs, hcoch, hsym, hcorr, hschw, hball⟩

/-- Pullback of a `FaithfulGaugeCarrier G d` along a continuous **bijective** group homomorphism
    `π_G : G_sc →* G` (i.e., `π_G.ker = ⊥`), preserving `.lieAlg`, `.c_R`, and `Module.finrank ℝ`
    judgmentally (`rfl`). -/
def pullbackFaithfulCarrierOfBij
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G] {d : ℕ}
    (π_G : G_sc →* G) (hπ_cont : Continuous π_G)
    (hπ_bij : Function.Bijective π_G)
    (F : FaithfulGaugeCarrier G d) : FaithfulGaugeCarrier G_sc d where
  rep := pullbackContUnitaryRep π_G hπ_cont F.rep
  two_le_dim := F.two_le_dim
  faithful _ _ h := hπ_bij.1 (F.faithful h)
  not_mul_comm hcomm := F.not_mul_comm fun g h ↦ by
    obtain ⟨u, rfl⟩ := hπ_bij.2 g
    obtain ⟨v, rfl⟩ := hπ_bij.2 h
    rw [← map_mul, hcomm u v, map_mul]
  invForm := F.invForm
  hForm_pos := F.hForm_pos
  hForm_inv u v w := F.hForm_inv (π_G u) v w
  lieAlg := F.lieAlg
  hLie_skew := F.hLie_skew
  hLie_brack := F.hLie_brack
  hLie_exp X hX t := by
    obtain ⟨g, hg⟩ := F.hLie_exp X hX t
    obtain ⟨u, rfl⟩ := hπ_bij.2 g
    exact ⟨u, hg⟩
  hLie_maximal X hsk hexp := F.hLie_maximal X hsk fun t ↦ by
    obtain ⟨u, hu⟩ := hexp t
    exact ⟨π_G u, hu⟩
  hLie_dim := F.hLie_dim
  c_R := F.c_R
  hc_R_pos := F.hc_R_pos
  hKilling_prop := F.hKilling_prop

/-- **`MCLU1b` (`cover_faithfulPullback_dichotomy_and_su2_so3_foil` — zero open hypotheses):**
    Two-sided dichotomy governing `FaithfulGaugeCarrier` vs `CompactNonAbelianGaugeCarrier`
    pullbacks along `π_G : G_sc →* G`:
    1. Whenever `∃ z : G_sc, z ≠ 1 ∧ π_G z = 1`, NO `F_pull : FaithfulGaugeCarrier G_sc d_F` can
       satisfy `∀ u, F_pull.rep.ρ u = F_faith.rep.ρ (π_G u)` — instantiated concretely on the
       universal cover `su2ToSO3 : SU2Group →* SONGroup 3` with `sonFaithfulGaugeCarrier 3`;
    2. Replacing surjective `π_G` by the non-surjective trivial homomorphism `1 : G_sc →* G`
       refutes `IsSubspaceIrreducible` for every `2 ≤ d`;
    3. Conversely, whenever `Function.Bijective π_G`, `pullbackFaithfulCarrierOfBij` lifts
       `F_faith` to `G_sc` preserving `.c_R` and `Module.finrank ℝ` of `lieAlg`. -/
theorem cover_faithfulPullback_dichotomy_and_su2_so3_foil :
    (∀ {G_sc G : Type} [Group G_sc] [TopologicalSpace G_sc]
      [Group G] [TopologicalSpace G] {d_F : ℕ}
      (π_G : G_sc →* G) (F_faith : FaithfulGaugeCarrier G d_F),
      (∃ z : G_sc, z ≠ 1 ∧ π_G z = 1) →
      ¬ ∃ F_pull : FaithfulGaugeCarrier G_sc d_F,
          ∀ u : G_sc, F_pull.rep.ρ u = F_faith.rep.ρ (π_G u)) ∧
    (¬ ∃ F_pull : FaithfulGaugeCarrier SU2Group 3,
        ∀ u : SU2Group,
          F_pull.rep.ρ u = (sonFaithfulGaugeCarrier 3 (by decide)).rep.ρ (su2ToSO3 u)) ∧
    (∀ {G_sc G : Type} [Group G_sc] [TopologicalSpace G_sc]
      [Group G] [TopologicalSpace G] {d : ℕ}
      (_hd : 2 ≤ d) (R : ContUnitaryRep G d),
      ¬ (pullbackContUnitaryRep (1 : G_sc →* G) continuous_const R).IsSubspaceIrreducible) ∧
    (∀ {G_sc G : Type} [Group G_sc] [TopologicalSpace G_sc]
      [Group G] [TopologicalSpace G] {d_F : ℕ}
      (π_G : G_sc →* G) (hπ_cont : Continuous π_G) (hπ_bij : Function.Bijective π_G)
      (F_faith : FaithfulGaugeCarrier G d_F),
      (pullbackFaithfulCarrierOfBij π_G hπ_cont hπ_bij F_faith).c_R = F_faith.c_R ∧
      Module.finrank ℝ (pullbackFaithfulCarrierOfBij π_G hπ_cont hπ_bij F_faith).lieAlg =
        Module.finrank ℝ F_faith.lieAlg) := by
  have hno_faith : ∀ {G_sc G : Type} [Group G_sc] [TopologicalSpace G_sc]
      [Group G] [TopologicalSpace G] {d_F : ℕ}
      (π_G : G_sc →* G) (F_faith : FaithfulGaugeCarrier G d_F),
      (∃ z : G_sc, z ≠ 1 ∧ π_G z = 1) →
      ¬ ∃ F_pull : FaithfulGaugeCarrier G_sc d_F,
          ∀ u : G_sc, F_pull.rep.ρ u = F_faith.rep.ρ (π_G u) := by
    intro G_sc G _ _ _ _ d_F π_G F_faith ⟨z, hz_ne, hz_ker⟩ ⟨F_pull, hpull⟩
    have heq : F_pull.rep.ρ z = F_pull.rep.ρ 1 := by
      rw [hpull z, hpull 1, hz_ker, map_one]
    exact hz_ne (F_pull.faithful heq)
  have hsu2_ker : ∃ z : SU2Group, z ≠ 1 ∧ su2ToSO3 z = 1 := by
    have hcard : 2 ≤ Nat.card su2ToSO3.ker := by
      rw [su2ToSO3_ker_eq_center, su2IsCompactConnectedSimpleLieGroup.hCenter_card]
      decide
    by_contra hnone
    push Not at hnone
    have hbot : su2ToSO3.ker = ⊥ := by
      ext z
      simp only [Subgroup.mem_bot]
      refine ⟨fun hz ↦ ?_, fun hz ↦ by rw [hz]; exact su2ToSO3.ker.one_mem⟩
      by_contra hne
      exact hnone z hne (MonoidHom.mem_ker.mp hz)
    rw [hbot, Subgroup.card_bot] at hcard
    omega
  have hno_triv : ∀ {G_sc G : Type} [Group G_sc] [TopologicalSpace G_sc]
      [Group G] [TopologicalSpace G] {d : ℕ}
      (_hd : 2 ≤ d) (R : ContUnitaryRep G d),
      ¬ (pullbackContUnitaryRep (1 : G_sc →* G) continuous_const R).IsSubspaceIrreducible := by
    intro G_sc G _ _ _ _ d hd R hirr
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    let e0 : Fin d → ℂ := Pi.single i0 1
    let e1 : Fin d → ℂ := Pi.single i1 1
    let W : Submodule ℂ (Fin d → ℂ) := Submodule.span ℂ {e0}
    have hinv : (pullbackContUnitaryRep (1 : G_sc →* G) continuous_const R).IsGInvariantSubspace
        W := by
      intro u v hv
      change R.ρ 1 *ᵥ v ∈ W
      rwa [R.ρ_one, Matrix.one_mulVec]
    rcases hirr.2 W hinv with hbot | htop
    · have he0_mem : e0 ∈ W := Submodule.subset_span (Set.mem_singleton e0)
      rw [hbot, Submodule.mem_bot] at he0_mem
      have h10 : (1 : ℂ) = 0 := by simpa [e0] using congrFun he0_mem i0
      exact one_ne_zero h10
    · have he1_mem : e1 ∈ W := by rw [htop]; trivial
      rw [Submodule.mem_span_singleton] at he1_mem
      obtain ⟨c, hc⟩ := he1_mem
      have hne01 : i0 ≠ i1 := fun h ↦ by have hv := congrArg Fin.val h; simp [i0, i1] at hv
      have hc0 : c = 0 := by
        have h := congrFun hc i0
        simpa [e0, e1, hne01] using h
      have hc1 : (1 : ℂ) = 0 := by
        have h := congrFun hc i1
        rw [hc0] at h
        simpa [e0, e1, hne01.symm] using h.symm
      exact one_ne_zero hc1
  exact ⟨hno_faith,
    hno_faith su2ToSO3 (sonFaithfulGaugeCarrier 3 (by decide)) hsu2_ker,
    hno_triv,
    fun _ _ _ _ ↦ ⟨rfl, rfl⟩⟩

/-! ## Section 2 (`MCLU2`): Multi-Channel Linear-`n!` Shell Bounds, Factored `(E0')` Growth,
Two-Bridge Cover-to-Quotient `latticeMixedSiteCorr` Transfer, and Asymptotic `cellRefl0` OS
Transfer -/

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.prod_insert ha]
      exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a t))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma prod_nonneg_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.prod_insert ha]
      exact mul_nonneg (hf a (Finset.mem_insert_self a t))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
        (prod_nonneg_real t f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

/-- **`MCLU2a` (`cover_multichannel_annulus_linear_factorial_and_e0prime`):**
    On any simply connected cover `[SimplyConnectedSpace G_sc]` with faithful carrier `F_sc` along
    `(twoLoopTorusSide M₁ K, twoLoopSpacing ℓ_conf M₁)`:
    1. Exhibits loop contractibility `∀ γ : Path (1 : G_sc) (1 : G_sc), Path.Homotopic γ refl`;
    2. Applies `UCOL3k` across ALL `n : ℕ` (including `n = 0`) and `αs : Fin n → FullChannelIdx4D`
       to establish uniform quarter-box linear-`n!` shell bounds;
    3. Deduces the factored `(E0')` continuum Schwinger growth law (`hShell_growth` with
       `p_chan = fullChanDim4D` and `1 ≤ C_chan α`) for any limit `S_mix` inheriting `+ 2` shell
       bounds (`+ 1` from `UCOL3k` plus `+ 1` from `QCUv4b`). -/
theorem cover_multichannel_annulus_linear_factorial_and_e0prime
    {G_sc : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (β_sc : ℕ → ℝ) (r_max : ℕ → ℕ)
    (hr_zero : Tendsto (fun m : ℕ ↦ (r_max m : ℝ) * twoLoopSpacing ℓ_conf M₁ m) atTop (𝓝 0))
    {κ : ℝ} (hκ : 0 < κ)
    (c_amp c_loc : FullChannelIdx4D → ℝ) (hc_loc : ∀ α : FullChannelIdx4D, 0 < c_loc α)
    (ψ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hψ_cont : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
      Continuous (ψ_sc α m z))
    (hψ_shift : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      ψ_sc α m (x + v) (shiftConfig v U) = ψ_sc α m x U)
    (hψ_loc : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) (r_max m) z e.1 → U₁ e = U₂ e) →
      ψ_sc α m z U₁ = ψ_sc α m z U₂)
    (hann_sc : ∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∃ C_span : ℝ, ∀ᶠ m : ℕ in atTop, ∀ i : Fin n,
        let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
        (c_loc (αs i) * ((R_m : ℝ)⁻¹) ^ (fullChanDim4D (αs i)))⁻¹ ^ n *
          ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦ |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m)
              (twoLoopTorusSide M₁ K m) R_m (ψ_sc (αs i) m) 0 U| ^ n) ≤
          (Nat.factorial n : ℝ) + C_span * Real.exp (-(κ * (R_m : ℝ)))) :
    let A_chan : FullChannelIdx4D → ℝ := fun α ↦
      max 1 (|c_amp α| * c_loc α * (24 : ℝ) ^ (fullChanDim4D α))
    let C_chan : FullChannelIdx4D → ℝ := fun α ↦ 3 * A_chan α
    let M_shell_sc : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ := fun n αs δ ↦
      (∏ i : Fin n, A_chan (αs i)) * (Nat.factorial n : ℝ) *
        δ ^ (-(∑ i : Fin n, (fullChanDim4D (αs i) : ℤ))) + 1
    (∀ γ : Path (1 : G_sc) (1 : G_sc), Path.Homotopic γ (Path.refl (1 : G_sc))) ∧
    (∀ α : FullChannelIdx4D, 1 ≤ C_chan α) ∧
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m) n
          (fun i ↦ centredShiftScale F_sc.wilsonPlaq
            (c_amp (αs i) * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (fullChanDim4D (αs i)))
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (αs i) m)) y| ≤
          M_shell_sc n αs δ) ∧
    (∀ (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
      (∀ (αs : Fin 0 → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule 0), S_mix 0 αs F = F.1 0) →
      (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∀ F : OffDiagSchwartzSubmodule n,
          (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
          ‖S_mix n αs F‖ ≤ max 0 (max 0 (M_shell_sc n αs δ) + 1) * ∫ x : SpacetimeN n, ‖F.1 x‖) →
      ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∀ F : OffDiagSchwartzSubmodule n,
          (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
          ‖S_mix n αs F‖ ≤
            (∏ i : Fin n, C_chan (αs i)) * (Nat.factorial n : ℝ) ^ 2 *
              (1 + δ ^ (-(∑ i : Fin n, (fullChanDim4D (αs i) : ℤ)))) *
              ∫ x : SpacetimeN n, ‖F.1 x‖) := by
  intro A_chan C_chan M_shell_sc
  have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have hs_cont : Continuous F_sc.wilsonPlaq := by
    unfold FaithfulGaugeCarrier.wilsonPlaq ContUnitaryRep.char Matrix.trace Matrix.diag
    exact Complex.continuous_re.comp (continuous_finsetSum _ fun i _ ↦ F_sc.rep.ρ_cont i i)
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₁ hK_top).2
  have ha₀ : 0 < ℓ_conf / (M₁ : ℝ) := div_pos hℓ (Nat.cast_pos.mpr hM₁)
  have ha_eq : ∀ m : ℕ, twoLoopSpacing ℓ_conf M₁ m = (ℓ_conf / (M₁ : ℝ)) / (2 : ℝ) ^ m := by
    intro m
    unfold twoLoopSpacing dyadicConfBase
    push_cast
    have hM₁_ne : (M₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM₁).ne'
    have h2_ne : ((2 : ℝ) ^ m) ≠ 0 := (pow_pos (zero_lt_two : (0 : ℝ) < 2) m).ne'
    field_simp [hM₁_ne, h2_ne]
  have hC_ge1 : ∀ α : FullChannelIdx4D, 1 ≤ C_chan α := fun α ↦ by
    have h1 : (1 : ℝ) ≤ A_chan α := le_max_left 1 _
    dsimp only [C_chan]
    linarith
  have hshell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m) n
          (fun i ↦ centredShiftScale F_sc.wilsonPlaq
            (c_amp (αs i) * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (fullChanDim4D (αs i)))
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (αs i) m)) y| ≤
          M_shell_sc n αs δ := by
    intro n αs δ hδ
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · refine Filter.Eventually.of_forall fun m y _ _ ↦ ?_
      have hcorr0 : latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) 0
          (fun i ↦ centredShiftScale F_sc.wilsonPlaq
            (c_amp (αs i) * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (fullChanDim4D (αs i)))
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (αs i) m)) y = 1 := by
        unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
        simpa using Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G_sc hs_cont (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m)) 1
      rw [hcorr0, abs_one]
      dsimp only [M_shell_sc]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty, Nat.factorial_zero,
        Nat.cast_one, neg_zero, zpow_zero, mul_one]
      linarith
    · obtain ⟨C_span, hev_ann⟩ := hann_sc n hn_pos αs hδ
      have hucol := latticeMixedSiteCorr_annulus_linear_factorial_shell_bound
        hs_cont (twoLoopTorusSide M₁ K) r_max ha₀ hκ (twoLoopSpacing ℓ_conf M₁) β_sc ha_eq
        hr_zero hIR hn_pos (fun i ↦ c_amp (αs i)) (fun i ↦ c_loc (αs i))
        (fun i ↦ hc_loc (αs i)) (fun i ↦ fullChanDim4D (αs i))
        (fun m i ↦ ψ_sc (αs i) m) (fun m i z ↦ hψ_cont (αs i) m z)
        (fun m i x v U ↦ hψ_shift (αs i) m x v U)
        (fun m i z U₁ U₂ hUV ↦ hψ_loc (αs i) m z U₁ U₂ hUV) hδ C_span hev_ann
      filter_upwards [hucol] with m hm y hy_sh hy_bl
      refine (hm y hy_sh hy_bl).trans ?_
      dsimp only [M_shell_sc]
      have hprod_le : (∏ i : Fin n, |c_amp (αs i)| * c_loc (αs i) *
          (24 : ℝ) ^ (fullChanDim4D (αs i))) ≤ ∏ i : Fin n, A_chan (αs i) :=
        prod_le_prod_real Finset.univ
          (fun i ↦ |c_amp (αs i)| * c_loc (αs i) * (24 : ℝ) ^ (fullChanDim4D (αs i)))
          (fun i ↦ A_chan (αs i))
          (fun i _ ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (hc_loc (αs i)).le)
            (pow_nonneg (by norm_num) _))
          (fun i _ ↦ le_max_right 1 _)
      have hfac_nn : 0 ≤ (Nat.factorial n : ℝ) *
          δ ^ (-(∑ i : Fin n, (fullChanDim4D (αs i) : ℤ))) :=
        mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg hδ.le _)
      have hmul := mul_le_mul_of_nonneg_right hprod_le hfac_nn
      linarith [hmul]
  refine ⟨fun γ ↦ SimplyConnectedSpace.paths_homotopic γ (Path.refl (1 : G_sc)),
    hC_ge1, hshell, ?_⟩
  intro S_mix hZero hBnd n αs δ hδ F hsupp
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [hZero αs F]
    have hint0 : (∫ x : SpacetimeN 0, ‖F.1 x‖) = ‖F.1 0‖ := by
      have hconst : (fun x : SpacetimeN 0 ↦ ‖F.1 x‖) = fun _ ↦ ‖F.1 0‖ :=
        funext fun x ↦ congrArg (fun z ↦ ‖F.1 z‖) (Subsingleton.elim x 0)
      rw [hconst, integral_const]
      have hvol1 : (volume : Measure (SpacetimeN 0)).real Set.univ = 1 := by
        change ((Measure.pi fun _ : Fin 0 ↦ (volume : Measure Spacetime4)) Set.univ).toReal = 1
        rw [Measure.pi_univ]
        simp
      rw [hvol1, one_smul]
    rw [hint0]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty, Nat.factorial_zero,
      Nat.cast_one, one_pow, neg_zero, zpow_zero, one_mul]
    nlinarith [norm_nonneg (F.1 0)]
  · have hb := hBnd n αs hδ F hsupp
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ ↦ norm_nonneg _))
    set P_A : ℝ := ∏ i : Fin n, A_chan (αs i)
    set D_z : ℤ := ∑ i : Fin n, (fullChanDim4D (αs i) : ℤ)
    have hPA_ge1 : 1 ≤ P_A :=
      one_le_prod_real Finset.univ (fun i ↦ A_chan (αs i)) (fun i _ ↦ le_max_left 1 _)
    have hfn_ge1 : (1 : ℝ) ≤ (Nat.factorial n : ℝ) := by
      exact_mod_cast Nat.factorial_pos n
    have hdz_nn : 0 ≤ δ ^ (-D_z) := zpow_nonneg hδ.le _
    have hPA_nn : 0 ≤ P_A := by linarith
    have hM_nn : 0 ≤ M_shell_sc n αs δ := by
      change 0 ≤ P_A * (Nat.factorial n : ℝ) * δ ^ (-D_z) + 1
      positivity
    have hmax_eq : max 0 (max 0 (M_shell_sc n αs δ) + 1) =
        P_A * (Nat.factorial n : ℝ) * δ ^ (-D_z) + 2 := by
      rw [max_eq_right hM_nn, max_eq_right (by linarith)]
      dsimp only [M_shell_sc, P_A, D_z]
      ring
    rw [hmax_eq]
    have hPC : (∏ i : Fin n, C_chan (αs i)) = (3 : ℝ) ^ n * P_A := by
      dsimp only [C_chan, P_A]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h3n_ge3 : (3 : ℝ) ≤ (3 : ℝ) ^ n := by
      calc (3 : ℝ) = (3 : ℝ) ^ 1 := (pow_one 3).symm
        _ ≤ (3 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn_pos
    have hPC_ge : 3 * P_A ≤ ∏ i : Fin n, C_chan (αs i) := by
      rw [hPC]
      exact mul_le_mul_of_nonneg_right h3n_ge3 (by linarith)
    have hfn_sq : (Nat.factorial n : ℝ) ≤ (Nat.factorial n : ℝ) ^ 2 := by nlinarith
    have hfn_sq_ge1 : (1 : ℝ) ≤ (Nat.factorial n : ℝ) ^ 2 := by nlinarith
    let B := P_A * (Nat.factorial n : ℝ) ^ 2
    have hB_ge1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le hPA_ge1 hfn_sq_ge1
    have h1 : P_A * (Nat.factorial n : ℝ) * δ ^ (-D_z) ≤ B * δ ^ (-D_z) := by
      dsimp only [B]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfn_sq (by linarith)) hdz_nn
    have h2 : B * δ ^ (-D_z) + 2 ≤ 3 * B * (1 + δ ^ (-D_z)) := by
      have hdist : 3 * B * (1 + δ ^ (-D_z)) = 3 * B + 3 * (B * δ ^ (-D_z)) := by ring
      have hbd_nn : 0 ≤ B * δ ^ (-D_z) := mul_nonneg (by linarith) hdz_nn
      linarith
    calc P_A * (Nat.factorial n : ℝ) * δ ^ (-D_z) + 2
        ≤ B * δ ^ (-D_z) + 2 := by linarith
      _ ≤ 3 * B * (1 + δ ^ (-D_z)) := h2
      _ = (3 * P_A) * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-D_z)) := by dsimp only [B]; ring
      _ ≤ (∏ i : Fin n, C_chan (αs i)) * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-D_z)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hPC_ge (by positivity)) (by positivity)

/-- **`MCLU2b-1` (`faithful_self_multichannel_quotient_transfer_exact` — zero open hypotheses):**
    Unconditional zero-defect multi-channel cover-to-quotient equivalence (`Δβ_1loop = 0`,
    `ε_seq = fun _ ↦ 0`) across all four summands of `FullChannelIdx4D` (including
    `embedAuxLoopPoly4D` for `F_faith.rep`) whenever `F_sc.wilsonPlaq = L.carrier.wilsonPlaq ∘ π_G`
    and `F_sc.c_R = killingRatio L`. -/
theorem faithful_self_multichannel_quotient_transfer_exact
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F d_sc : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) (hπ_cont : Continuous π_G) (hπ_surj : Function.Surjective π_G)
    (hplaq_eq : ∀ u : G_sc, F_sc.wilsonPlaq u = L.carrier.wilsonPlaq (π_G u))
    (hcR_eq : F_sc.c_R = killingRatio L)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_G : ℕ → ℝ) (P : CurvatureRenormTower4D) :
    let C_sc := pullbackGaugeCarrier π_G hπ_cont hπ_surj L.carrier
    let R_sc := pullbackContUnitaryRep π_G hπ_cont F_faith.rep
    let Z_G := fun m : ℕ ↦ canonicalCubeScale (killingRatio L) a_lat m
    let Z_sc := fun m : ℕ ↦ canonicalCubeScale F_sc.c_R a_lat m
    let φ_0pp_G : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ :=
      fun m ↦ rescaledCubeField L.carrier (Z_G m) (β_G m) (cube4 (N_lat m))
    let φ_0pp_sc : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G_sc) → ℝ :=
      fun m ↦ rescaledCubeField C_sc (Z_sc m) (β_G m) (cube4 (N_lat m))
    (∀ (m : ℕ) (n : ℕ) (αs : Fin n → FullChannelIdx4D) (y : SpacetimeN n),
      latticeMixedSiteCorr L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N_lat φ_0pp_G P (αs i) m) y -
        latticeMixedSiteCorr F_sc.wilsonPlaq (β_G m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ latticeChannelObs4D C_sc R_sc N_lat φ_0pp_sc P (αs i) m) y = 0) ∧
    (∀ (m : ℕ) (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : SchwartzMap (SpacetimeN n) ℂ),
      latticeMixedSchwinger L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N_lat φ_0pp_G P (αs i) m) F -
        latticeMixedSchwinger F_sc.wilsonPlaq (β_G m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ latticeChannelObs4D C_sc R_sc N_lat φ_0pp_sc P (αs i) m) F = 0) := by
  intro C_sc R_sc Z_G Z_sc φ_0pp_G φ_0pp_sc
  have hs_sc : F_sc.wilsonPlaq = C_sc.wilsonPlaq := funext hplaq_eq
  have hZ_eq : Z_sc = Z_G := by
    funext m; dsimp only [Z_sc, Z_G]; rw [hcR_eq]
  have hφ_cont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_0pp_G m x) := by
    intro m x
    unfold φ_0pp_G rescaledCubeField aff
    exact continuous_const.mul
      ((continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq x).sub continuous_const)
  have hφ_pull : φ_0pp_sc = fun m x U ↦ φ_0pp_G m x (fun e ↦ π_G (U e)) := by
    funext m x U
    dsimp only [φ_0pp_sc, φ_0pp_G]
    rw [hZ_eq]
    unfold rescaledCubeField aff fieldMean
    have hcube : plaqCubeCellField C_sc.wilsonPlaq x U =
        plaqCubeCellField L.carrier.wilsonPlaq x (fun e ↦ π_G (U e)) := by
      unfold plaqCubeCellField plaquetteHolonomy4D
      have hs : C_sc.wilsonPlaq = L.carrier.wilsonPlaq ∘ π_G := rfl
      simp only [hs, Function.comp_apply, map_one, map_mul, map_inv]
    have hcube0 : plaqCubeCellField C_sc.wilsonPlaq (0 : Site4D (cube4 (N_lat m))) =
        fun V ↦ plaqCubeCellField L.carrier.wilsonPlaq 0 (fun e ↦ π_G (V e)) := by
      funext V
      unfold plaqCubeCellField plaquetteHolonomy4D
      have hs : C_sc.wilsonPlaq = L.carrier.wilsonPlaq ∘ π_G := rfl
      simp only [hs, Function.comp_apply, map_one, map_mul, map_inv]
    have hmean : ymExpect4D G_sc C_sc.wilsonPlaq (β_G m) (cube4 (N_lat m))
        (plaqCubeCellField C_sc.wilsonPlaq 0) =
      ymExpect4D G L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m))
        (plaqCubeCellField L.carrier.wilsonPlaq 0) := by
      rw [hcube0]
      exact ((ymExpect4D_pullback_of_continuous_surjective π_G hπ_cont hπ_surj
        L.carrier.continuous_wilsonPlaq (β_G m) (cube4 (N_lat m))).2
        (plaqCubeCellField L.carrier.wilsonPlaq 0)
        (continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq 0)).symm
    rw [hcube, hmean]
  have hmclu1 := cover_pullback_latticeChannelObs4D_and_schwinger_eq
    π_G hπ_cont hπ_surj L.carrier F_faith.rep N_lat φ_0pp_G hφ_cont P (fun _ ↦ 1)
  refine ⟨fun m n αs y ↦ ?_, fun m n αs F ↦ ?_⟩
  · rw [hs_sc, hφ_pull, (hmclu1.2.2.2.2.1 m (β_G m) (a_lat m) n αs y), sub_self]
  · rw [hs_sc, hφ_pull, (hmclu1.2.2.2.2.2.1 m (β_G m) (a_lat m) n αs F), sub_self]

/-- **`MCLU2b-2` (`twoBridge_multichannel_quotient_shell_and_schwinger_transfer`):**
    Welds multi-channel Bridge I (`(G, s_G, β_G) ↔ (G_sc, s_tamed m, β_G)`, monopole/twist
    decoupling on `sheetTamedCoverPlaq`) and Bridge II (`(G_sc, s_tamed m, β_G) ↔ (G_sc, s_sc,
    β_sc)`, single-plaquette universality on `[SimplyConnectedSpace G_sc]`) into BOTH quarter-box
    `hM_shell` AND full off-diagonal `latticeMixedSchwinger` convergence along `StrictMono ν₀`. -/
theorem twoBridge_multichannel_quotient_shell_and_schwinger_transfer
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {ι : Type*}
    (s_G : G → ℝ) (s_tamed : ℕ → G_sc → ℝ) (s_sc : G_sc → ℝ)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat : ℕ → ℝ) (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_G β_sc : ℕ → ℝ)
    (φ_G : ι → ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (φ_tamed φ_sc : ι → ∀ m : ℕ,
      Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G_sc) → ℝ)
    (M_shell_sc : ∀ n : ℕ, (Fin n → ι) → ℝ → ℝ)
    (hM_shell_sc : ∀ (n : ℕ) (αs : Fin n → ι) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
        |latticeMixedSiteCorr s_sc (β_sc m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ_sc (αs i) m) y| ≤ M_shell_sc n αs δ)
    (hbridge1 : ∀ (n : ℕ) (αs : Fin n → ι) {δ : ℝ}, 0 < δ →
      ∃ ε₁ : ℕ → ℝ, Tendsto ε₁ atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
          |latticeMixedSiteCorr s_G (β_G m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ_G (αs i) m) y -
            latticeMixedSiteCorr (s_tamed m) (β_G m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ_tamed (αs i) m) y| ≤ ε₁ m)
    (hbridge2 : ∀ (n : ℕ) (αs : Fin n → ι) {δ : ℝ}, 0 < δ →
      ∃ ε₂ : ℕ → ℝ, Tendsto ε₂ atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
          |latticeMixedSiteCorr (s_tamed m) (β_G m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ_tamed (αs i) m) y -
            latticeMixedSiteCorr s_sc (β_sc m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ_sc (αs i) m) y| ≤ ε₂ m)
    {ν₀ : ℕ → ℕ} (hν₀ : StrictMono ν₀) :
    (∀ (n : ℕ) (αs : Fin n → ι) {δ : ℝ}, 0 < δ →
      ∀ᶠ k : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat (ν₀ k) : ℝ) * a_lat (ν₀ k) / 4) →
        |latticeMixedSiteCorr s_G (β_G (ν₀ k)) (cube4 (N_lat (ν₀ k))) (a_lat (ν₀ k)) n
          (fun i ↦ φ_G (αs i) (ν₀ k)) y| ≤ max 0 (M_shell_sc n αs δ) + 1) ∧
    (∀ (n : ℕ) (αs : Fin n → ι) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger s_G (β_G (ν₀ k)) (cube4 (N_lat (ν₀ k))) (a_lat (ν₀ k)) n
            (fun i ↦ φ_G (αs i) (ν₀ k)) F_s.1 -
          latticeMixedSchwinger s_sc (β_sc (ν₀ k)) (cube4 (N_lat (ν₀ k))) (a_lat (ν₀ k)) n
            (fun i ↦ φ_sc (αs i) (ν₀ k)) F_s.1)
        atTop (𝓝 0)) := by
  have hmixed_diff : ∀ (n : ℕ) (αs : Fin n → ι) {δ : ℝ}, 0 < δ →
      ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
          |latticeMixedSiteCorr s_G (β_G m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ_G (αs i) m) y -
            latticeMixedSiteCorr s_sc (β_sc m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ_sc (αs i) m) y| ≤ ε_seq m := by
    intro n αs δ hδ
    obtain ⟨ε₁, hε₁, hev₁⟩ := hbridge1 n αs hδ
    obtain ⟨ε₂, hε₂, hev₂⟩ := hbridge2 n αs hδ
    refine ⟨fun m ↦ ε₁ m + ε₂ m, by simpa using hε₁.add hε₂, ?_⟩
    filter_upwards [hev₁, hev₂] with m hm₁ hm₂ y hy_sh hy_bl
    set cG := latticeMixedSiteCorr s_G (β_G m) (cube4 (N_lat m)) (a_lat m) n
      (fun i ↦ φ_G (αs i) m) y
    set cT := latticeMixedSiteCorr (s_tamed m) (β_G m) (cube4 (N_lat m)) (a_lat m) n
      (fun i ↦ φ_tamed (αs i) m) y
    set cSc := latticeMixedSiteCorr s_sc (β_sc m) (cube4 (N_lat m)) (a_lat m) n
      (fun i ↦ φ_sc (αs i) m) y
    have htri : |cG - cSc| ≤ |cG - cT| + |cT - cSc| := by
      have hid : cG - cSc = (cG - cT) + (cT - cSc) := by ring
      rw [hid]
      exact abs_add_le _ _
    linarith [hm₁ y hy_sh hy_bl, hm₂ y hy_sh hy_bl]
  have hq := quotient_latticeMixed_shell_and_schwinger_transfer
    s_G s_sc N_lat a_lat hIR β_G β_sc φ_G φ_sc M_shell_sc hM_shell_sc hmixed_diff
  exact ⟨fun n αs {δ} hδ ↦ hν₀.tendsto_atTop.eventually (hq.1 n αs hδ),
    fun n αs F_s ↦ (hq.2 n αs F_s).comp hν₀.tendsto_atTop⟩

private lemma siteNear4D_reflLinkPerm0
    {N : Fin 4 → ℕ} {r : ℕ} {x : Site4D N} {e : Link4D N}
    (he : SiteNear4D N r (cellRefl0 x) e.1) :
    SiteNear4D N (r + 1) x (reflLinkPerm0 e).1 := by
  rcases he with ⟨k, hk, he_eq⟩
  by_cases hμ : e.2 = 0
  · refine ⟨Function.update k 0 (-k 0), fun ν ↦ ?_, fun ν ↦ ?_⟩
    · by_cases hν : ν = 0
      · subst hν
        simp only [Function.update_self, abs_neg]
        have h := hk 0
        omega
      · simp only [Function.update_of_ne hν]
        have h := hk ν
        omega
    · simp only [reflLinkPerm0_apply, hμ, ↓reduceIte]
      by_cases hν : ν = 0
      · subst hν
        have he0 := he_eq 0
        change -(e.1 0) - 1 = x 0 + ((-k 0 : ℤ) : ZMod (N 0))
        change e.1 0 = (-x 0 - 1) + ((k 0 : ℤ) : ZMod (N 0)) at he0
        rw [he0, Int.cast_neg]
        ring
      · have heν := he_eq ν
        simp only [cellRefl0, Function.update_of_ne hν] at heν ⊢
        exact heν
  · refine ⟨Function.update k 0 (1 - k 0), fun ν ↦ ?_, fun ν ↦ ?_⟩
    · by_cases hν : ν = 0
      · subst hν
        simp only [Function.update_self]
        have h := hk 0
        have habs : |1 - k 0| ≤ 1 + |k 0| := by simpa using abs_sub (1 : ℤ) (k 0)
        omega
      · simp only [Function.update_of_ne hν]
        have h := hk ν
        omega
    · simp only [reflLinkPerm0_apply, hμ, ↓reduceIte]
      by_cases hν : ν = 0
      · subst hν
        have he0 := he_eq 0
        change -(e.1 0) = x 0 + (((1 - k 0 : ℤ)) : ZMod (N 0))
        change e.1 0 = (-x 0 - 1) + ((k 0 : ℤ) : ZMod (N 0)) at he0
        rw [he0, Int.cast_sub, Int.cast_one]
        ring
      · have heν := he_eq ν
        simp only [reflSite0, cellRefl0, Function.update_of_ne hν] at heν ⊢
        exact heν

/-- **`MCLU2c` (`mixed_cellRefl0_schwinger_and_os_gap_transfer`):**
    1. Proves exact `cellRefl0` parity covariance (`φ_refl(cellRefl0 x, U) = θ * φ_refl(x, Θ_0 U)`),
       continuity, and `(r + 1)`-locality of `cellRefl0SymPartner`;
    2. Transfers asymptotic `cellRefl0SymPartner` Schwinger equivalence from `(G_sc, s_sc, β_sc)` to
       `(G, s_G, β_G)` along any subsequence `k`, proving `latticeMixedSchwinger ... φ_G_refl →
       S_mix`;
    3. Establishes `hmc_os : MCOffDiagOSHyp S_mix θ_sign` and
       `OSHasMassGap (mcOSData hmc_os) Δ_full` via `MCD2b-2` and `MCD3j`. -/
theorem mixed_cellRefl0_schwinger_and_os_gap_transfer
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (N_lat : ℕ → ℕ) [∀ k : ℕ, NeZero (N_lat k)] (hN_even : ∀ k : ℕ, Even (N_lat k))
    (a_lat β_G β_sc : ℕ → ℝ) (ha_pos : ∀ k : ℕ, 0 < a_lat k)
    (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun k : ℕ ↦ (N_lat k : ℝ) * a_lat k) atTop atTop)
    {s_G : G → ℝ} (hs_G : Continuous s_G)
    (hs_conj : ∀ g u : G, s_G (g * u * g⁻¹) = s_G u)
    (hs_inv : ∀ u : G, s_G u⁻¹ = s_G u)
    (s_sc : G_sc → ℝ)
    (φ_G : FullChannelIdx4D → ∀ k : ℕ, Site4D (cube4 (N_lat k)) →
      (Link4D (cube4 (N_lat k)) → G) → ℝ)
    (φ_sc : FullChannelIdx4D → ∀ k : ℕ, Site4D (cube4 (N_lat k)) →
      (Link4D (cube4 (N_lat k)) → G_sc) → ℝ)
    (r_chan : FullChannelIdx4D → ℕ → ℕ)
    (hr_zero : ∀ α : FullChannelIdx4D,
      Tendsto (fun k : ℕ ↦ (r_chan α k : ℝ) * a_lat k) atTop (𝓝 0))
    (hloc : ∀ (α : FullChannelIdx4D) (k : ℕ) (x : Site4D (cube4 (N_lat k)))
      (U V : Link4D (cube4 (N_lat k)) → G),
      (∀ e : Link4D (cube4 (N_lat k)),
        SiteNear4D (cube4 (N_lat k)) (r_chan α k) x e.1 → U e = V e) →
      φ_G α k x U = φ_G α k x V)
    (hcont : ∀ (α : FullChannelIdx4D) (k : ℕ) (x : Site4D (cube4 (N_lat k))),
      Continuous (φ_G α k x))
    (θ_sign : FullChannelIdx4D → ℝ)
    (hθ_sq : ∀ α : FullChannelIdx4D, θ_sign α * θ_sign α = 1)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix_G : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger s_G (β_G k) (cube4 (N_lat k)) (a_lat k) n
          (fun i ↦ φ_G (αs i) k) F.1) atTop (𝓝 (S_mix n αs F)))
    (hdiff_orig : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger s_G (β_G k) (cube4 (N_lat k)) (a_lat k) n
            (fun i ↦ φ_G (αs i) k) F.1 -
          latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) n
            (fun i ↦ φ_sc (αs i) k) F.1) atTop (𝓝 0))
    (hdiff_refl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger s_G (β_G k) (cube4 (N_lat k)) (a_lat k) n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ_G (αs i) k)) F.1 -
          latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ_sc (αs i) k)) F.1) atTop (𝓝 0))
    (hrefl_sc_asymp : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ_sc (αs i) k)) F.1 -
          latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) n
            (fun i ↦ φ_sc (αs i) k) F.1) atTop (𝓝 0))
    (hZero : ∀ (αs : Fin 0 → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule 0),
      S_mix 0 αs F = F.1 0)
    (hShift : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (a : Spacetime4)
      (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagShiftN n a F) = S_mix n αs F)
    (hShell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ → ∃ B : ℝ, 0 ≤ B ∧
      ∀ F : OffDiagSchwartzSubmodule n,
        (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
        ‖S_mix n αs F‖ ≤ B * ∫ x : SpacetimeN n, ‖F.1 x‖)
    {Δ_full δ_mesh : ℝ} (hΔ : 0 < Δ_full) (hδ_mesh : 0 < δ_mesh)
    (K_mesh : (MCPChain FullChannelIdx4D →₀ ℝ) → ℝ)
    (S_seq : ℕ → ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hS_seq_conv : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ S_seq k n αs F) atTop (𝓝 (S_mix n αs F)))
    (hgapE : ∀ (x : MCPChain FullChannelIdx4D →₀ ℝ) (n : ℕ), ∃ κ_m e_m : ℕ → ℝ,
      Tendsto κ_m atTop (𝓝 (K_mesh x)) ∧ Tendsto e_m atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop,
        |mcForm (S_seq k) θ_sign x (mcShiftLin ((n : ℝ) * δ_mesh) x) -
            (mcForm (S_seq k) θ_sign x (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2| ≤
          κ_m k * Real.exp (-Δ_full * ((n : ℝ) * δ_mesh)) + e_m k) :
    let φ_G_refl : FullChannelIdx4D → ∀ k : ℕ, Site4D (cube4 (N_lat k)) →
        (Link4D (cube4 (N_lat k)) → G) → ℝ :=
      fun α k ↦ cellRefl0SymPartner (θ_sign α) (φ_G α k)
    (∀ (α : FullChannelIdx4D) (k : ℕ) (x : Site4D (cube4 (N_lat k)))
      (U : Link4D (cube4 (N_lat k)) → G),
      φ_G_refl α k (cellRefl0 x) U = θ_sign α * φ_G_refl α k x (reflLinkConfig0 U)) ∧
    (∀ (α : FullChannelIdx4D) (k : ℕ) (x : Site4D (cube4 (N_lat k)))
      (U V : Link4D (cube4 (N_lat k)) → G),
      (∀ e : Link4D (cube4 (N_lat k)),
        SiteNear4D (cube4 (N_lat k)) (r_chan α k + 1) x e.1 → U e = V e) →
      φ_G_refl α k x U = φ_G_refl α k x V) ∧
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger s_G (β_G k) (cube4 (N_lat k)) (a_lat k) n
          (fun i ↦ φ_G_refl (αs i) k) F.1) atTop (𝓝 (S_mix n αs F))) ∧
    ∃ hmc_os : MCOffDiagOSHyp S_mix θ_sign,
      Aperanton.W4Bridge.OSHasMassGap (mcOSData hmc_os) Δ_full := by
  intro φ_G_refl
  have hcell : ∀ (α : FullChannelIdx4D) (k : ℕ) (x : Site4D (cube4 (N_lat k)))
      (U : Link4D (cube4 (N_lat k)) → G),
      φ_G_refl α k (cellRefl0 x) U = θ_sign α * φ_G_refl α k x (reflLinkConfig0 U) := by
    intro α k x U
    dsimp only [φ_G_refl, cellRefl0SymPartner]
    rw [cellRefl0_involutive, reflLinkConfig0_involutive]
    calc (1 / 2 : ℝ) * (φ_G α k (cellRefl0 x) U + θ_sign α * φ_G α k x (reflLinkConfig0 U))
        = (1 / 2 : ℝ) * ((θ_sign α * θ_sign α) * φ_G α k (cellRefl0 x) U +
            θ_sign α * φ_G α k x (reflLinkConfig0 U)) := by rw [hθ_sq α, one_mul]
      _ = θ_sign α * ((1 / 2 : ℝ) * (φ_G α k x (reflLinkConfig0 U) +
            θ_sign α * φ_G α k (cellRefl0 x) U)) := by ring
  have hloc_refl : ∀ (α : FullChannelIdx4D) (k : ℕ) (x : Site4D (cube4 (N_lat k)))
      (U V : Link4D (cube4 (N_lat k)) → G),
      (∀ e : Link4D (cube4 (N_lat k)),
        SiteNear4D (cube4 (N_lat k)) (r_chan α k + 1) x e.1 → U e = V e) →
      φ_G_refl α k x U = φ_G_refl α k x V := by
    intro α k x U V hUV
    dsimp only [φ_G_refl, cellRefl0SymPartner]
    have h1 : φ_G α k x U = φ_G α k x V :=
      hloc α k x U V fun e ⟨d, hd, he⟩ ↦
        hUV e ⟨d, fun μ ↦ (hd μ).trans (by omega), he⟩
    have h2 : φ_G α k (cellRefl0 x) (reflLinkConfig0 U) =
        φ_G α k (cellRefl0 x) (reflLinkConfig0 V) := by
      refine hloc α k (cellRefl0 x) (reflLinkConfig0 U) (reflLinkConfig0 V) fun e he ↦ ?_
      have hperm := hUV (reflLinkPerm0 e) (siteNear4D_reflLinkPerm0 he)
      unfold reflLinkConfig0
      by_cases hμ : e.2 = 0 <;> simp [hμ, hperm]
    rw [h1, h2]
  have hcont_refl : ∀ (α : FullChannelIdx4D) (k : ℕ) (x : Site4D (cube4 (N_lat k))),
      Continuous (φ_G_refl α k x) := by
    intro α k x
    have hrefl_cont : Continuous (reflLinkConfig0 :
        (Link4D (cube4 (N_lat k)) → G) → (Link4D (cube4 (N_lat k)) → G)) := by
      refine continuous_pi fun e ↦ ?_
      unfold reflLinkConfig0
      by_cases hμ : e.2 = 0 <;> simp only [hμ, ↓reduceIte]
      · exact (continuous_apply _).inv
      · exact continuous_apply _
    dsimp only [φ_G_refl, cellRefl0SymPartner]
    exact continuous_const.mul ((hcont α k x).add
      (continuous_const.mul ((hcont α k (cellRefl0 x)).comp hrefl_cont)))
  have hr1_zero : ∀ α : FullChannelIdx4D,
      Tendsto (fun k : ℕ ↦ ((r_chan α k + 1 : ℕ) : ℝ) * a_lat k) atTop (𝓝 0) := by
    intro α
    have hsum := (hr_zero α).add ha_zero
    rw [add_zero] at hsum
    exact hsum.congr fun k ↦ by push_cast; ring
  have hLat_refl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger s_G (β_G k) (cube4 (N_lat k)) (a_lat k) n
          (fun i ↦ φ_G_refl (αs i) k) F.1) atTop (𝓝 (S_mix n αs F)) := by
    intro n αs F
    have hd1 := hdiff_refl n αs F
    have hd2 := hrefl_sc_asymp n αs F
    have hd3 := (hdiff_orig n αs F).neg
    rw [neg_zero] at hd3
    have htel := ((hd1.add hd2).add hd3).add (hLat_mix_G n αs F)
    simp only [add_zero, zero_add] at htel
    exact htel.congr fun k ↦ by dsimp only [φ_G_refl]; ring
  let hmc_os := mcOffDiagOSHyp_of_lattice_cellRefl0 N_lat hN_even a_lat β_G ha_pos ha_zero hIR
    hs_G hs_conj hs_inv φ_G_refl (fun α k ↦ r_chan α k + 1) hr1_zero hloc_refl hcont_refl
    θ_sign hθ_sq hcell S_mix hLat_refl hZero hShift hShell
  exact ⟨hcell, hloc_refl, hLat_refl, hmc_os,
    mcOffDiag_hasMassGap_of_mesh_limit hmc_os S_seq hS_seq_conv hΔ hδ_mesh K_mesh hgapE⟩


/-! ### Bridge-7 Cover Gauge Invariance -/

/-- **`MCLU1a'` (`cover_pullback_latticeChannelObs4D_gauge_inv` — zero open hypotheses):**
    Along any continuous surjective group homomorphism `π_G : G_sc →* G`, every pulled-back
    multi-channel lattice observable `latticeChannelObs4D C_sc R_sc N_lat φ_0pp_sc P α m x` is
    strictly invariant under all `G_sc`-valued lattice gauge transformations `gaugeTransform4D g_sc`
    (and equals the `(G, C, R_aux)` observable on `π_G ∘ gaugeTransform4D g_sc U_sc`). -/
theorem cover_pullback_latticeChannelObs4D_gauge_inv
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ}
    (π_G : G_sc →* G) (hπ_cont : Continuous π_G) (hπ_surj : Function.Surjective π_G)
    (C : CompactNonAbelianGaugeCarrier G d) (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hφ_cont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_0pp m x))
    (hφ_gauge : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (g : Site4D (cube4 (N_lat m)) → G) (U : Link4D (cube4 (N_lat m)) → G),
      φ_0pp m x (gaugeTransform4D g U) = φ_0pp m x U)
    (P : CurvatureRenormTower4D) :
    let C_sc := pullbackGaugeCarrier π_G hπ_cont hπ_surj C
    let R_sc := pullbackContUnitaryRep π_G hπ_cont R_aux
    let φ_0pp_sc : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G_sc) → ℝ :=
      fun m x U ↦ φ_0pp m x (fun e ↦ π_G (U e))
    ∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (g_sc : Site4D (cube4 (N_lat m)) → G_sc) (U_sc : Link4D (cube4 (N_lat m)) → G_sc),
      latticeChannelObs4D C_sc R_sc N_lat φ_0pp_sc P α m x (gaugeTransform4D g_sc U_sc) =
        latticeChannelObs4D C_sc R_sc N_lat φ_0pp_sc P α m x U_sc ∧
      latticeChannelObs4D C R_aux N_lat φ_0pp P α m x
          (fun e ↦ π_G (gaugeTransform4D g_sc U_sc e)) =
        latticeChannelObs4D C R_aux N_lat φ_0pp P α m x (fun e ↦ π_G (U_sc e)) := by
  intro C_sc R_sc φ_0pp_sc α m x g_sc U_sc
  have hpull := (cover_pullback_latticeChannelObs4D_and_schwinger_eq
    π_G hπ_cont hπ_surj C R_aux N_lat φ_0pp hφ_cont P (fun _ ↦ 1)).2.1
  let g_G : Site4D (cube4 (N_lat m)) → G := fun y ↦ π_G (g_sc y)
  let U_G : Link4D (cube4 (N_lat m)) → G := fun e ↦ π_G (U_sc e)
  have hgt : (fun e ↦ π_G (gaugeTransform4D g_sc U_sc e)) = gaugeTransform4D g_G U_G := by
    funext e
    simp [g_G, U_G, gaugeTransform4D, map_mul, map_inv]
  have hgt_fun : gaugeTransform4D g_G U_G =
      fun e ↦ g_G e.1 * U_G e * (g_G (e.1 + Pi.single e.2 1))⁻¹ := by
    funext e
    simp only [gaugeTransform4D, shiftSite4D_eq_add_single]
  have hG_inv : latticeChannelObs4D C R_aux N_lat φ_0pp P α m x (gaugeTransform4D g_G U_G) =
      latticeChannelObs4D C R_aux N_lat φ_0pp P α m x U_G := by
    rcases α with t | (w | (p | p))
    · cases t with
      | scalar0pp => exact hφ_gauge m x g_G U_G
      | pseudoscalar0mp =>
          simp only [latticeChannelObs4D, hgt_fun, plaqDualPseudoscalarField_gauge_inv C x g_G U_G]
      | stress2pp μ ν =>
          simp only [latticeChannelObs4D, hφ_gauge m x g_G U_G]
          rw [hgt_fun, plaqStressTensorFieldCov_gauge_inv C μ ν x g_G U_G]
      | curvQuad i j k l =>
          simp only [latticeChannelObs4D, hφ_gauge m x g_G U_G,
            (latticeCurvQuadRaw_gauge_inv_and_symm C.rep _ _ _ _ x g_G U_G).1]
    · simp only [latticeChannelObs4D,
        displacedPlaqCombo_gauge_inv C.wilsonPlaq C.wilsonPlaq_conj w (P.polyMix w m) x g_G U_G]
    · simp only [latticeChannelObs4D,
        closedLoopPolyCombo_gauge_inv C.rep p (P.loopPolyMix p m) x g_G U_G]
    · simp only [latticeChannelObs4D,
        closedLoopPolyCombo_gauge_inv R_aux p (P.auxLoopMix p m) x g_G U_G]
  have h2 : latticeChannelObs4D C R_aux N_lat φ_0pp P α m x
      (fun e ↦ π_G (gaugeTransform4D g_sc U_sc e)) =
      latticeChannelObs4D C R_aux N_lat φ_0pp P α m x U_G := by
    rw [hgt, hG_inv]
  exact ⟨(hpull α m x (gaugeTransform4D g_sc U_sc)).trans (h2.trans (hpull α m x U_sc).symm), h2⟩

/-! ## Section 3 (`MCLU3`): Exact Smeared Discrete Integration by Parts for `latSymDivStressCov`,
Continuum `hEuclid_div` Equivalence, and Cover-to-Quotient `SO(4, ℝ)` Tensor Restoration -/

private lemma continuous_euclidNormSq4_mclu : Continuous euclidNormSq4 := by
  have heq : euclidNormSq4 = fun x : Spacetime4 ↦ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 :=
    funext euclidNormSq4_eq
  rw [heq]
  fun_prop

private lemma isOffDiagWithSep_dirDeriv
    {n : ℕ} {δ R : ℝ} {F : SchwartzMap (SpacetimeN n) ℂ}
    (hF : IsOffDiagWithSep n δ R F) (v : SpacetimeN n) :
    IsOffDiagWithSep n δ R (schwartzDirDerivCLM v F) := by
  rcases hF with ⟨hδ, hR, hsep⟩
  let K : Set (SpacetimeN n) :=
    (⋂ i : Fin n, {y : SpacetimeN n | euclidNormSq4 (y i) ≤ R ^ 2}) ∩
      (⋂ i : Fin n, ⋂ j : Fin n, {y : SpacetimeN n | i ≠ j → δ ^ 2 ≤ euclidNormSq4 (y i - y j)})
  have hK_closed : IsClosed K := by
    refine IsClosed.inter
      (isClosed_iInter fun i ↦
        isClosed_le (continuous_euclidNormSq4_mclu.comp (continuous_apply i)) continuous_const) ?_
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · have heq : {y : SpacetimeN n | i ≠ j → δ ^ 2 ≤ euclidNormSq4 (y i - y j)} =
          {y : SpacetimeN n | δ ^ 2 ≤ euclidNormSq4 (y i - y j)} := by
        ext y; simp [hij]
      rw [heq]
      exact isClosed_le continuous_const
        (continuous_euclidNormSq4_mclu.comp ((continuous_apply i).sub (continuous_apply j)))
  refine ⟨hδ, hR, fun x hx ↦ ?_⟩
  have hxK : x ∈ K := by
    by_contra hnot
    have hev : (F : SpacetimeN n → ℂ) =ᶠ[𝓝 x] (0 : SpacetimeN n → ℂ) := by
      filter_upwards [hK_closed.isOpen_compl.mem_nhds hnot] with y hy
      by_contra hne
      exact hy ⟨Set.mem_iInter.mpr (hsep y hne).1,
        Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mpr fun j hij ↦ (hsep y hne).2 i j hij⟩
    apply hx
    rw [schwartzDirDerivCLM_apply, hev.fderiv_eq]
    simp
  exact ⟨fun i ↦ Set.mem_iInter.mp hxK.1 i,
    fun i j hij ↦ Set.mem_iInter.mp (Set.mem_iInter.mp hxK.2 i) j hij⟩

/-- Off-diagonal slot-`i₀` directional derivative `∂_{x_{i₀}, u}` on `OffDiagSchwartzSubmodule n`,
    whose underlying `SchwartzMap` is judgmentally (`rfl`) equal to
    `(MultiChannelGlaserBoostAndOPE4D.offDiagSlotDirDeriv n i₀ u G_s).1`. -/
def slotDirDerivOffDiag (n : ℕ) (i₀ : Fin n) (u : Spacetime4) :
    OffDiagSchwartzSubmodule n →ₗ[ℂ] OffDiagSchwartzSubmodule n where
  toFun G_s :=
    ⟨schwartzDirDerivCLM (Function.update (0 : SpacetimeN n) i₀ u) G_s.1, by
      rcases G_s.2 with ⟨δ, R, hsep⟩
      exact ⟨δ, R, isOffDiagWithSep_dirDeriv hsep _⟩⟩
  map_add' G₁ G₂ := by ext x; simp
  map_smul' c G_s := by ext x; simp

/-- Centered finite-difference quotient `(2 * a)⁻¹ * (G(x + a e_{i₀, u}) - G(x - a e_{i₀, u}))`
    as a continuous `ℂ`-linear endomorphism of `SchwartzMap (SpacetimeN n) ℂ`. -/
def symDiffSchwartz (a : ℝ) (n : ℕ) (i₀ : Fin n) (u : Spacetime4) :
    SchwartzMap (SpacetimeN n) ℂ →L[ℂ] SchwartzMap (SpacetimeN n) ℂ :=
  ((2 * a : ℂ)⁻¹) •
    (SchwartzMap.compSubConstCLM ℂ (-(a • Function.update (0 : SpacetimeN n) i₀ u)) -
      SchwartzMap.compSubConstCLM ℂ (a • Function.update (0 : SpacetimeN n) i₀ u))

lemma symDiffSchwartz_apply (a : ℝ) (n : ℕ) (i₀ : Fin n) (u : Spacetime4)
    (G_fn : SchwartzMap (SpacetimeN n) ℂ) (x : SpacetimeN n) :
    symDiffSchwartz a n i₀ u G_fn x =
      ((2 * a : ℂ)⁻¹) *
        (G_fn (x + a • Function.update (0 : SpacetimeN n) i₀ u) -
          G_fn (x - a • Function.update (0 : SpacetimeN n) i₀ u)) := by
  unfold symDiffSchwartz
  simp [sub_neg_eq_add]

/-- Renormalized `a⁻¹`-rescaled symmetric lattice stress 4-divergence
    `(2 * a)⁻¹ * ∑_μ (T_{μν}^{\text{ren}}(x + e_μ, U) - T_{μν}^{\text{ren}}(x - e_μ, U))`. -/
def latRenormSymDivStress
    {G : Type*} [Group G] [TopologicalSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ)
    (φ_0pp : ∀ k : ℕ, Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ)
    (P : CurvatureRenormTower4D) (a : ℝ) (k : ℕ) (ν : Fin 4)
    (x : Site4D (cube4 (N_lat k))) (U : Link4D (cube4 (N_lat k)) → G) : ℝ :=
  (2 * a)⁻¹ * ∑ μ : Fin 4,
    (latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) k
        (x + Pi.single μ 1) U -
      latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) k
        (x - Pi.single μ 1) U)

private lemma continuous_latRenormSymDivStress
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ)
    (φ_0pp : ∀ k : ℕ, Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ)
    (hφ_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N_lat k))), Continuous (φ_0pp k x))
    (P : CurvatureRenormTower4D) (a : ℝ) (k : ℕ) (ν : Fin 4)
    (x : Site4D (cube4 (N_lat k))) :
    Continuous (latRenormSymDivStress C R_aux N_lat φ_0pp P a k ν x) := by
  have hst : ∀ (μ : Fin 4) (y : Site4D (cube4 (N_lat k))),
      Continuous (latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) k y) := by
    intro μ y
    refine (continuous_const.mul
      (continuous_plaqStressTensorFieldCov C.continuous_wilsonPlaq μ ν y)).add ?_
    split_ifs
    · exact continuous_const.mul ((continuous_const.mul (hφ_cont k y)).sub continuous_const)
    · exact continuous_const
  unfold latRenormSymDivStress
  exact continuous_const.mul
    (continuous_finsetSum _ fun μ _ ↦ (hst μ (x + Pi.single μ 1)).sub (hst μ (x - Pi.single μ 1)))

private lemma cellIdx_shift_slot_add
    {a : ℝ} (ha : 0 < a) (n : ℕ) (i₀ : Fin n) (μ : Fin 4) (x : SpacetimeN n) :
    cellIdx a n (x + a • Function.update (0 : SpacetimeN n) i₀ (basisVec4 μ)) =
      Function.update (cellIdx a n x) i₀ (cellIdx a n x i₀ + Pi.single μ 1) := by
  have ha_ne : a ≠ 0 := ha.ne'
  funext j α
  by_cases hj : j = i₀
  · subst hj
    simp only [cellIdx, Pi.add_apply, Pi.smul_apply, Function.update_self, smul_eq_mul]
    by_cases hα : α = μ
    · subst hα
      simp only [basisVec4, ↓reduceIte, mul_one, Pi.single_eq_same]
      have hdiv : (x j α + a) / a = x j α / a + 1 := by field_simp [ha_ne]
      rw [hdiv, Int.floor_add_one]
    · simp [basisVec4, hα]
  · simp [cellIdx, hj]

private lemma cellIdx_shift_slot_sub
    {a : ℝ} (ha : 0 < a) (n : ℕ) (i₀ : Fin n) (μ : Fin 4) (x : SpacetimeN n) :
    cellIdx a n (x - a • Function.update (0 : SpacetimeN n) i₀ (basisVec4 μ)) =
      Function.update (cellIdx a n x) i₀ (cellIdx a n x i₀ - Pi.single μ 1) := by
  have ha_ne : a ≠ 0 := ha.ne'
  funext j α
  by_cases hj : j = i₀
  · subst hj
    simp only [cellIdx, Pi.sub_apply, Pi.smul_apply, Function.update_self, smul_eq_mul]
    by_cases hα : α = μ
    · subst hα
      simp only [basisVec4, ↓reduceIte, mul_one, Pi.single_eq_same]
      have hdiv : (x j α - a) / a = x j α / a - 1 := by field_simp [ha_ne]
      rw [hdiv, Int.floor_sub_one]
    · simp [basisVec4, hα]
  · simp [cellIdx, hj]

private lemma integrable_schwartz_mul_mixedSiteCorr
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (n : ℕ) (φs : Fin n → Site4D N → (Link4D N → G) → ℝ)
    (F : SchwartzMap (SpacetimeN n) ℂ) :
    Integrable (fun y : SpacetimeN n ↦
      F y * ((latticeMixedSiteCorr s β N a n φs y : ℝ) : ℂ)) volume := by
  have hm : AEStronglyMeasurable
      (fun y : SpacetimeN n ↦ ((latticeMixedSiteCorr s β N a n φs y : ℝ) : ℂ)) volume :=
    (memLp_latticeMixedSiteCorr s β N a n φs).aestronglyMeasurable
  refine (F.integrable.bdd_mul (c := latticeMixedSiteCorrBound s β N n φs) hm
    (Filter.Eventually.of_forall fun y ↦ ?_)).congr
    (Filter.Eventually.of_forall fun y ↦ mul_comm _ _)
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact abs_latticeMixedSiteCorr_le s β N a n φs y

/-- **`MCLU3a` (`integral_symDiffSchwartz_stress_eq_neg_latRenormSymDivStress` — zero open
    hypotheses):**
    For every positive lattice spacing `0 < a`:
    1. Shifting slot `i₀` by `± a • basisVec4 μ` shifts `cellIdx a n x i₀` by `± Pi.single μ 1`;
    2. Under isotropic renormalization (`Z_2pp_diag = Z_2pp_off` and `Z_trace_mix = 0`),
       `latRenormSymDivStress` reduces identically to `a⁻¹ * Z_2pp_diag * latSymDivStressCov`;
    3. At `m = 0` (1-point expectation), `ymExpect4D` of `latRenormSymDivStress` vanishes
       identically across all `(k, β)` whenever `φ_0pp k` is translation-covariant;
    4. On `SpacetimeN (m + 1)`, pairing `symDiffSchwartz a (m + 1) i₀ (basisVec4 μ) G_fn` against
       `latticeMixedSchwinger` of `latticeChannelObs4D ... (.stress2pp μ ν)` sums over `μ : Fin 4`
       to `- latticeMixedSchwinger` of `latRenormSymDivStress` identically at every `(k, β)`. -/
theorem integral_symDiffSchwartz_stress_eq_neg_latRenormSymDivStress
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ k : ℕ, NeZero (N_lat k)]
    (φ_0pp : ∀ k : ℕ, Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ)
    (hφ_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N_lat k))), Continuous (φ_0pp k x))
    (P : CurvatureRenormTower4D)
    {a : ℝ} (ha : 0 < a) :
    (∀ (n : ℕ) (i₀ : Fin n) (μ : Fin 4) (x : SpacetimeN n),
      cellIdx a n (x + a • Function.update (0 : SpacetimeN n) i₀ (basisVec4 μ)) =
        Function.update (cellIdx a n x) i₀ (cellIdx a n x i₀ + Pi.single μ 1) ∧
      cellIdx a n (x - a • Function.update (0 : SpacetimeN n) i₀ (basisVec4 μ)) =
        Function.update (cellIdx a n x) i₀ (cellIdx a n x i₀ - Pi.single μ 1)) ∧
    (∀ (k : ℕ) (ν : Fin 4) (x : Site4D (cube4 (N_lat k)))
      (U : Link4D (cube4 (N_lat k)) → G),
      P.Z_2pp_diag k = P.Z_2pp_off k → P.Z_trace_mix k = 0 →
      latRenormSymDivStress C R_aux N_lat φ_0pp P a k ν x U =
        a⁻¹ * P.Z_2pp_diag k * latSymDivStressCov C.wilsonPlaq ν x U) ∧
    (∀ (k : ℕ) (β : ℝ) (ν : Fin 4) (x : Site4D (cube4 (N_lat k))),
      (∀ (y v : Site4D (cube4 (N_lat k))) (U : Link4D (cube4 (N_lat k)) → G),
        φ_0pp k (y + v) (shiftConfig v U) = φ_0pp k y U) →
      ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k))
        (latRenormSymDivStress C R_aux N_lat φ_0pp P a k ν x) = 0) ∧
    (∀ (k m : ℕ) (β : ℝ) (ξ₀ : Fin (m + 1) → FullChannelIdx4D)
      (i₀ : Fin (m + 1)) (ν : Fin 4) (G_fn : SchwartzMap (SpacetimeN (m + 1)) ℂ),
      (∑ μ : Fin 4,
        latticeMixedSchwinger C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1)
          (fun j ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P
            (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν)) j) k)
          (symDiffSchwartz a (m + 1) i₀ (basisVec4 μ) G_fn)) =
      -latticeMixedSchwinger C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1)
        (Function.update (fun j ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ₀ j) k) i₀
          (latRenormSymDivStress C R_aux N_lat φ_0pp P a k ν)) G_fn) := by
  have hcell : ∀ (n : ℕ) (i₀ : Fin n) (μ : Fin 4) (x : SpacetimeN n),
      cellIdx a n (x + a • Function.update (0 : SpacetimeN n) i₀ (basisVec4 μ)) =
        Function.update (cellIdx a n x) i₀ (cellIdx a n x i₀ + Pi.single μ 1) ∧
      cellIdx a n (x - a • Function.update (0 : SpacetimeN n) i₀ (basisVec4 μ)) =
        Function.update (cellIdx a n x) i₀ (cellIdx a n x i₀ - Pi.single μ 1) :=
    fun n i₀ μ x ↦ ⟨cellIdx_shift_slot_add ha n i₀ μ x, cellIdx_shift_slot_sub ha n i₀ μ x⟩
  have hiso : ∀ (k : ℕ) (ν : Fin 4) (x : Site4D (cube4 (N_lat k)))
      (U : Link4D (cube4 (N_lat k)) → G),
      P.Z_2pp_diag k = P.Z_2pp_off k → P.Z_trace_mix k = 0 →
      latRenormSymDivStress C R_aux N_lat φ_0pp P a k ν x U =
        a⁻¹ * P.Z_2pp_diag k * latSymDivStressCov C.wilsonPlaq ν x U := by
    intro k ν x U hZ htr
    unfold latRenormSymDivStress latSymDivStressCov latSymDiffStressCov shiftSite4DBack
    have hterm : ∀ μ : Fin 4,
        latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) k
            (x + Pi.single μ 1) U -
          latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) k
            (x - Pi.single μ 1) U =
        P.Z_2pp_diag k *
          (plaqStressTensorFieldCov C.wilsonPlaq ν μ (shiftSite4D x μ) U -
            plaqStressTensorFieldCov C.wilsonPlaq ν μ (x - Pi.single μ 1) U) := by
      intro μ
      simp only [latticeChannelObs4D, embedTag4D, Function.Embedding.inl_apply,
        ← hZ, ite_self, htr, zero_mul, zero_sub, shiftSite4D_eq_add_single]
      rw [plaqStressTensorFieldCov_symm C.wilsonPlaq C.wilsonPlaq_conj C.wilsonPlaq_inv μ ν,
        plaqStressTensorFieldCov_symm C.wilsonPlaq C.wilsonPlaq_conj C.wilsonPlaq_inv μ ν]
      by_cases hμν : μ = ν <;> simp [hμν] <;> ring
    simp_rw [hterm, ← Finset.mul_sum]
    ring
  have hm0 : ∀ (k : ℕ) (β : ℝ) (ν : Fin 4) (x : Site4D (cube4 (N_lat k))),
      (∀ (y v : Site4D (cube4 (N_lat k))) (U : Link4D (cube4 (N_lat k)) → G),
        φ_0pp k (y + v) (shiftConfig v U) = φ_0pp k y U) →
      ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k))
        (latRenormSymDivStress C R_aux N_lat φ_0pp P a k ν x) = 0 := by
    intro k β ν x hφ_sh
    have hst_cont : ∀ (μ : Fin 4) (y : Site4D (cube4 (N_lat k))),
        Continuous (latticeChannelObs4D C R_aux N_lat φ_0pp P
          (embedTag4D (.stress2pp μ ν)) k y) :=
      fun μ y ↦ continuous_latticeChannelObs4D_site C R_aux N_lat φ_0pp hφ_cont P
        (embedTag4D (.stress2pp μ ν)) k y
    have hst_sh : ∀ (μ : Fin 4) (y v : Site4D (cube4 (N_lat k)))
        (U : Link4D (cube4 (N_lat k)) → G),
        latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) k
          (y + v) (shiftConfig v U) =
        latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) k y U := by
      intro μ y v U
      simp only [latticeChannelObs4D, embedTag4D, Function.Embedding.inl_apply,
        plaqStressTensorFieldCov_shift, hφ_sh y v U]
    unfold latRenormSymDivStress
    have hc_mul := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G C.wilsonPlaq β
      (cube4 (N_lat k)) (2 * a)⁻¹
      (fun U ↦ ∑ μ : Fin 4,
        (latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) k
            (x + Pi.single μ 1) U -
          latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) k
            (x - Pi.single μ 1) U))
    have hf_sum := Aperanton.Peristrophe.ymExpect4D_sum C.continuous_wilsonPlaq β Finset.univ
      (fun μ U ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) k
          (x + Pi.single μ 1) U -
        latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) k
          (x - Pi.single μ 1) U)
      (fun μ _ ↦ (hst_cont μ (x + Pi.single μ 1)).sub (hst_cont μ (x - Pi.single μ 1)))
    rw [hc_mul, hf_sum]
    have hsum0 : (∑ μ : Fin 4, ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k))
        (fun U ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) k
            (x + Pi.single μ 1) U -
          latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) k
            (x - Pi.single μ 1) U)) = 0 := by
      refine Finset.sum_eq_zero fun μ _ ↦ ?_
      have hf_sub := Aperanton.Peristrophe.ymExpect4D_sub C.continuous_wilsonPlaq β
        (hst_cont μ (x + Pi.single μ 1)) (hst_cont μ (x - Pi.single μ 1))
      rw [hf_sub]
      have h1 : ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k))
          (latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) k
            (x + Pi.single μ 1)) =
          ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k))
            (latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) k x) := by
        rw [← ymExpect4D_shiftConfig (G := G) C.wilsonPlaq β (Pi.single μ 1)]
        congr 1; funext U; exact hst_sh μ x (Pi.single μ 1) U
      have h2 : ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k))
          (latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) k
            (x - Pi.single μ 1)) =
          ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k))
            (latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) k x) := by
        rw [← ymExpect4D_shiftConfig (G := G) C.wilsonPlaq β (-Pi.single μ 1)]
        congr 1; funext U
        rw [sub_eq_add_neg x (Pi.single μ 1)]
        exact hst_sh μ x (-Pi.single μ 1) U
      rw [h1, h2, sub_self]
    rw [hsum0, mul_zero]
  refine ⟨hcell, hiso, hm0, ?_⟩
  intro k m β ξ₀ i₀ ν G_fn
  let base_φ : Fin (m + 1) → Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ :=
    fun j ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ₀ j) k
  let T_obs : Fin 4 → Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ :=
    fun μ ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) k
  have hsingle_μ : ∀ μ : Fin 4,
      latticeMixedSchwinger C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1)
        (fun j ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P
          (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν)) j) k)
        (symDiffSchwartz a (m + 1) i₀ (basisVec4 μ) G_fn) =
      -((2 * a : ℂ)⁻¹) * ∫ y : SpacetimeN (m + 1), G_fn y *
        ((ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k)) (fun U ↦
          (T_obs μ (idxSite (cube4 (N_lat k)) (cellIdx a (m + 1) y i₀) + Pi.single μ 1) U -
            T_obs μ (idxSite (cube4 (N_lat k)) (cellIdx a (m + 1) y i₀) - Pi.single μ 1) U) *
            ∏ j ∈ Finset.univ.erase i₀,
              base_φ j (idxSite (cube4 (N_lat k)) (cellIdx a (m + 1) y j)) U) : ℝ) : ℂ) := by
    intro μ
    let φ_μ : Fin (m + 1) → Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ :=
      fun j ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P
        (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν)) j) k
    let e_μ : SpacetimeN (m + 1) := Function.update 0 i₀ (basisVec4 μ)
    let G_plus : SchwartzMap (SpacetimeN (m + 1)) ℂ :=
      SchwartzMap.compSubConstCLM ℂ (-(a • e_μ)) G_fn
    let G_minus : SchwartzMap (SpacetimeN (m + 1)) ℂ :=
      SchwartzMap.compSubConstCLM ℂ (a • e_μ) G_fn
    have hlin : symDiffSchwartz a (m + 1) i₀ (basisVec4 μ) G_fn =
        ((2 * a : ℂ)⁻¹) • (G_plus - G_minus) := rfl
    rw [hlin, map_smul, map_sub, smul_eq_mul,
      latticeMixedSchwinger_apply_siteCorr, latticeMixedSchwinger_apply_siteCorr]
    have hsub_plus : (∫ x : SpacetimeN (m + 1),
          G_plus x * ((latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_μ x :
            ℝ) : ℂ)) =
        ∫ y : SpacetimeN (m + 1),
          G_fn y * ((latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_μ
            (y - a • e_μ) : ℝ) : ℂ) := by
      have hc := integral_sub_right_eq_self
        (μ := (volume : Measure (SpacetimeN (m + 1))))
        (fun x : SpacetimeN (m + 1) ↦
          G_plus x * ((latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_μ x :
            ℝ) : ℂ)) (a • e_μ)
      rw [← hc]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      have hG : G_plus (y - a • e_μ) = G_fn y := by
        change G_fn ((y - a • e_μ) - -(a • e_μ)) = G_fn y
        simp
      rw [hG]
    have hsub_minus : (∫ x : SpacetimeN (m + 1),
          G_minus x * ((latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_μ x :
            ℝ) : ℂ)) =
        ∫ y : SpacetimeN (m + 1),
          G_fn y * ((latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_μ
            (y + a • e_μ) : ℝ) : ℂ) := by
      have hc := integral_add_right_eq_self
        (μ := (volume : Measure (SpacetimeN (m + 1))))
        (fun x : SpacetimeN (m + 1) ↦
          G_minus x * ((latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_μ x :
            ℝ) : ℂ)) (a • e_μ)
      rw [← hc]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      have hG : G_minus (y + a • e_μ) = G_fn y := by
        change G_fn ((y + a • e_μ) - a • e_μ) = G_fn y
        simp
      rw [hG]
    have hint1 : Integrable (fun y : SpacetimeN (m + 1) ↦
        G_fn y * ((latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_μ
          (y - a • e_μ) : ℝ) : ℂ)) volume := by
      have hm_sh : AEStronglyMeasurable (fun y : SpacetimeN (m + 1) ↦
          ((latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_μ
            (y - a • e_μ) : ℝ) : ℂ)) volume :=
        ((Complex.measurable_ofReal.comp
          (measurable_latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_μ)).comp
          (measurable_id.sub_const (a • e_μ))).aestronglyMeasurable
      refine (G_fn.integrable.bdd_mul
        (c := latticeMixedSiteCorrBound C.wilsonPlaq β (cube4 (N_lat k)) (m + 1) φ_μ) hm_sh
        (Eventually.of_forall fun y ↦ ?_)).congr (Eventually.of_forall fun y ↦ mul_comm _ _)
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_latticeMixedSiteCorr_le C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_μ _
    have hint2 : Integrable (fun y : SpacetimeN (m + 1) ↦
        G_fn y * ((latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_μ
          (y + a • e_μ) : ℝ) : ℂ)) volume := by
      have hm_sh : AEStronglyMeasurable (fun y : SpacetimeN (m + 1) ↦
          ((latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_μ
            (y + a • e_μ) : ℝ) : ℂ)) volume :=
        ((Complex.measurable_ofReal.comp
          (measurable_latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_μ)).comp
          (measurable_id.add_const (a • e_μ))).aestronglyMeasurable
      refine (G_fn.integrable.bdd_mul
        (c := latticeMixedSiteCorrBound C.wilsonPlaq β (cube4 (N_lat k)) (m + 1) φ_μ) hm_sh
        (Eventually.of_forall fun y ↦ ?_)).congr (Eventually.of_forall fun y ↦ mul_comm _ _)
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_latticeMixedSiteCorr_le C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_μ _
    rw [hsub_plus, hsub_minus, ← integral_sub hint1 hint2]
    have hcorr_diff : ∀ y : SpacetimeN (m + 1),
        latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_μ (y - a • e_μ) -
          latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_μ (y + a • e_μ) =
        -(ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k)) (fun U ↦
          (T_obs μ (idxSite (cube4 (N_lat k)) (cellIdx a (m + 1) y i₀) + Pi.single μ 1) U -
            T_obs μ (idxSite (cube4 (N_lat k)) (cellIdx a (m + 1) y i₀) - Pi.single μ 1) U) *
            ∏ j ∈ Finset.univ.erase i₀,
              base_φ j (idxSite (cube4 (N_lat k)) (cellIdx a (m + 1) y j)) U)) := by
      intro y
      unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
      rw [cellIdx_shift_slot_sub ha (m + 1) i₀ μ y, cellIdx_shift_slot_add ha (m + 1) i₀ μ y]
      have hidx_add : idxSite (cube4 (N_lat k)) (cellIdx a (m + 1) y i₀ + Pi.single μ 1) =
          idxSite (cube4 (N_lat k)) (cellIdx a (m + 1) y i₀) + Pi.single μ 1 := by
        funext α
        by_cases hα : α = μ
        · subst hα; simp [idxSite]
        · simp [idxSite, Pi.single_eq_of_ne hα]
      have hidx_sub : idxSite (cube4 (N_lat k)) (cellIdx a (m + 1) y i₀ - Pi.single μ 1) =
          idxSite (cube4 (N_lat k)) (cellIdx a (m + 1) y i₀) - Pi.single μ 1 := by
        funext α
        by_cases hα : α = μ
        · subst hα; simp [idxSite, sub_eq_add_neg]
        · simp [idxSite, Pi.single_eq_of_ne hα, sub_eq_add_neg]
      let z₀ := idxSite (cube4 (N_lat k)) (cellIdx a (m + 1) y i₀)
      let O_rest : (Link4D (cube4 (N_lat k)) → G) → ℝ := fun U ↦
        ∏ j ∈ Finset.univ.erase i₀,
          base_φ j (idxSite (cube4 (N_lat k)) (cellIdx a (m + 1) y j)) U
      have hO_cont : Continuous O_rest :=
        continuous_finsetProd _ fun j _ ↦
          continuous_latticeChannelObs4D_site C R_aux N_lat φ_0pp hφ_cont P (ξ₀ j) k
            (idxSite (cube4 (N_lat k)) (cellIdx a (m + 1) y j))
      have hp_sub : (fun U : Link4D (cube4 (N_lat k)) → G ↦
          ∏ j : Fin (m + 1), φ_μ j
            (idxSite (cube4 (N_lat k))
              (Function.update (cellIdx a (m + 1) y) i₀
                (cellIdx a (m + 1) y i₀ - Pi.single μ 1) j)) U) =
          fun U ↦ T_obs μ (z₀ - Pi.single μ 1) U * O_rest U := by
        funext U
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        congr 1
        · simp [φ_μ, T_obs, hidx_sub, z₀]
        · refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hj_ne : j ≠ i₀ := Finset.ne_of_mem_erase hj
          simp [φ_μ, base_φ, hj_ne]
      have hp_add : (fun U : Link4D (cube4 (N_lat k)) → G ↦
          ∏ j : Fin (m + 1), φ_μ j
            (idxSite (cube4 (N_lat k))
              (Function.update (cellIdx a (m + 1) y) i₀
                (cellIdx a (m + 1) y i₀ + Pi.single μ 1) j)) U) =
          fun U ↦ T_obs μ (z₀ + Pi.single μ 1) U * O_rest U := by
        funext U
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        congr 1
        · simp [φ_μ, T_obs, hidx_add, z₀]
        · refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hj_ne : j ≠ i₀ := Finset.ne_of_mem_erase hj
          simp [φ_μ, base_φ, hj_ne]
      have hc_add : Continuous (fun U : Link4D (cube4 (N_lat k)) → G ↦
          T_obs μ (z₀ + Pi.single μ 1) U * O_rest U) :=
        (continuous_latticeChannelObs4D_site C R_aux N_lat φ_0pp hφ_cont P
          (embedTag4D (.stress2pp μ ν)) k (z₀ + Pi.single μ 1)).mul hO_cont
      have hc_sub : Continuous (fun U : Link4D (cube4 (N_lat k)) → G ↦
          T_obs μ (z₀ - Pi.single μ 1) U * O_rest U) :=
        (continuous_latticeChannelObs4D_site C R_aux N_lat φ_0pp hφ_cont P
          (embedTag4D (.stress2pp μ ν)) k (z₀ - Pi.single μ 1)).mul hO_cont
      have hf_sub := Aperanton.Peristrophe.ymExpect4D_sub C.continuous_wilsonPlaq β hc_sub hc_add
      rw [hp_sub, hp_add, ← hf_sub]
      have hneg_fn : (fun U : Link4D (cube4 (N_lat k)) → G ↦
          T_obs μ (z₀ - Pi.single μ 1) U * O_rest U -
            T_obs μ (z₀ + Pi.single μ 1) U * O_rest U) =
          fun U ↦ -((T_obs μ (z₀ + Pi.single μ 1) U -
              T_obs μ (z₀ - Pi.single μ 1) U) * O_rest U) := by
        funext U; ring
      rw [hneg_fn, ymExpect4D_neg G C.wilsonPlaq β (cube4 (N_lat k))]
    have hint_eq : (∫ y : SpacetimeN (m + 1),
          G_fn y * ((latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_μ
              (y - a • e_μ) : ℝ) : ℂ) -
            G_fn y * ((latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_μ
              (y + a • e_μ) : ℝ) : ℂ)) =
        -∫ y : SpacetimeN (m + 1), G_fn y *
          ((ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k)) (fun U ↦
            (T_obs μ (idxSite (cube4 (N_lat k)) (cellIdx a (m + 1) y i₀) + Pi.single μ 1) U -
              T_obs μ (idxSite (cube4 (N_lat k)) (cellIdx a (m + 1) y i₀) - Pi.single μ 1) U) *
              ∏ j ∈ Finset.univ.erase i₀,
                base_φ j (idxSite (cube4 (N_lat k)) (cellIdx a (m + 1) y j)) U) : ℝ) : ℂ) := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      have h1 : G_fn y * ((latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_μ
              (y - a • e_μ) : ℝ) : ℂ) -
            G_fn y * ((latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_μ
              (y + a • e_μ) : ℝ) : ℂ) =
          G_fn y * (((latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_μ
              (y - a • e_μ) -
            latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_μ
              (y + a • e_μ) : ℝ)) : ℂ) := by
        push_cast; ring
      rw [h1, hcorr_diff y, Complex.ofReal_neg, mul_neg]
    rw [hint_eq]
    ring
  simp_rw [hsingle_μ, ← Finset.mul_sum]
  rw [latticeMixedSchwinger_apply_siteCorr]
  let φ_div := Function.update base_φ i₀ (latRenormSymDivStress C R_aux N_lat φ_0pp P a k ν)
  have hdiv_site : ∀ y : SpacetimeN (m + 1),
      latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_div y =
        (2 * a)⁻¹ * ∑ μ : Fin 4,
          ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k)) (fun U ↦
            (T_obs μ (idxSite (cube4 (N_lat k)) (cellIdx a (m + 1) y i₀) + Pi.single μ 1) U -
              T_obs μ (idxSite (cube4 (N_lat k)) (cellIdx a (m + 1) y i₀) - Pi.single μ 1) U) *
              ∏ j ∈ Finset.univ.erase i₀,
                base_φ j (idxSite (cube4 (N_lat k)) (cellIdx a (m + 1) y j)) U) := by
    intro y
    unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
    let z₀ := idxSite (cube4 (N_lat k)) (cellIdx a (m + 1) y i₀)
    let O_rest : (Link4D (cube4 (N_lat k)) → G) → ℝ := fun U ↦
      ∏ j ∈ Finset.univ.erase i₀,
        base_φ j (idxSite (cube4 (N_lat k)) (cellIdx a (m + 1) y j)) U
    have hO_cont : Continuous O_rest :=
      continuous_finsetProd _ fun j _ ↦
        continuous_latticeChannelObs4D_site C R_aux N_lat φ_0pp hφ_cont P (ξ₀ j) k
          (idxSite (cube4 (N_lat k)) (cellIdx a (m + 1) y j))
    have hprod_eq : (fun U : Link4D (cube4 (N_lat k)) → G ↦
        ∏ j : Fin (m + 1), φ_div j (idxSite (cube4 (N_lat k)) (cellIdx a (m + 1) y j)) U) =
        fun U ↦ (2 * a)⁻¹ * ∑ μ : Fin 4,
          (T_obs μ (z₀ + Pi.single μ 1) U - T_obs μ (z₀ - Pi.single μ 1) U) * O_rest U := by
      funext U
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      have h0 : φ_div i₀ z₀ U = latRenormSymDivStress C R_aux N_lat φ_0pp P a k ν z₀ U := by
        simp [φ_div]
      have hrest : (∏ j ∈ Finset.univ.erase i₀,
          φ_div j (idxSite (cube4 (N_lat k)) (cellIdx a (m + 1) y j)) U) = O_rest U :=
        Finset.prod_congr rfl fun j hj ↦ by simp [φ_div, Finset.ne_of_mem_erase hj]
      dsimp only [z₀] at h0 ⊢
      rw [h0, hrest]
      unfold latRenormSymDivStress
      rw [mul_assoc, Finset.sum_mul]
    have hc_mul := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G C.wilsonPlaq β
      (cube4 (N_lat k)) (2 * a)⁻¹
      (fun U ↦ ∑ μ : Fin 4,
        (T_obs μ (z₀ + Pi.single μ 1) U - T_obs μ (z₀ - Pi.single μ 1) U) * O_rest U)
    have hf_sum := Aperanton.Peristrophe.ymExpect4D_sum C.continuous_wilsonPlaq β Finset.univ
      (fun μ U ↦ (T_obs μ (z₀ + Pi.single μ 1) U - T_obs μ (z₀ - Pi.single μ 1) U) * O_rest U)
      (fun μ _ ↦ ((continuous_latticeChannelObs4D_site C R_aux N_lat φ_0pp hφ_cont P
        (embedTag4D (.stress2pp μ ν)) k (z₀ + Pi.single μ 1)).sub
        (continuous_latticeChannelObs4D_site C R_aux N_lat φ_0pp hφ_cont P
          (embedTag4D (.stress2pp μ ν)) k (z₀ - Pi.single μ 1))).mul hO_cont)
    rw [hprod_eq, hc_mul, hf_sum]
  have hterm_int : ∀ μ : Fin 4,
      Integrable (fun y : SpacetimeN (m + 1) ↦ G_fn y *
        ((ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k)) (fun U ↦
          (T_obs μ (idxSite (cube4 (N_lat k)) (cellIdx a (m + 1) y i₀) + Pi.single μ 1) U -
            T_obs μ (idxSite (cube4 (N_lat k)) (cellIdx a (m + 1) y i₀) - Pi.single μ 1) U) *
            ∏ j ∈ Finset.univ.erase i₀,
              base_φ j (idxSite (cube4 (N_lat k)) (cellIdx a (m + 1) y j)) U) : ℝ) : ℂ))
        volume := by
    intro μ
    let ψ_μ : Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ :=
      fun z U ↦ T_obs μ (z + Pi.single μ 1) U - T_obs μ (z - Pi.single μ 1) U
    have heq_fn : (fun y : SpacetimeN (m + 1) ↦ G_fn y *
        ((ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k)) (fun U ↦
          (T_obs μ (idxSite (cube4 (N_lat k)) (cellIdx a (m + 1) y i₀) + Pi.single μ 1) U -
            T_obs μ (idxSite (cube4 (N_lat k)) (cellIdx a (m + 1) y i₀) - Pi.single μ 1) U) *
            ∏ j ∈ Finset.univ.erase i₀,
              base_φ j (idxSite (cube4 (N_lat k)) (cellIdx a (m + 1) y j)) U) : ℝ) : ℂ)) =
        fun y ↦ G_fn y *
          ((latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1)
            (Function.update base_φ i₀ ψ_μ) y : ℝ) : ℂ) := by
      funext y
      congr 2
      unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
      congr 1
      funext U
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      simp only [Function.update_self, ψ_μ]
      congr 1
      exact Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
    rw [heq_fn]
    exact integrable_schwartz_mul_mixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) _ G_fn
  rw [← integral_finsetSum Finset.univ fun μ _ ↦ hterm_int μ]
  have hrhs : (∫ y : SpacetimeN (m + 1),
        G_fn y * ((latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_div y :
          ℝ) : ℂ)) =
      ((2 * a : ℂ)⁻¹) * ∫ y : SpacetimeN (m + 1),
        ∑ μ : Fin 4, G_fn y *
          ((ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k)) (fun U ↦
            (T_obs μ (idxSite (cube4 (N_lat k)) (cellIdx a (m + 1) y i₀) + Pi.single μ 1) U -
              T_obs μ (idxSite (cube4 (N_lat k)) (cellIdx a (m + 1) y i₀) - Pi.single μ 1) U) *
              ∏ j ∈ Finset.univ.erase i₀,
                base_φ j (idxSite (cube4 (N_lat k)) (cellIdx a (m + 1) y j)) U) : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [hdiv_site y]
    push_cast
    rw [← Finset.mul_sum]
    ring
  change -((2 * a : ℂ)⁻¹) * _ = -∫ y : SpacetimeN (m + 1),
    G_fn y * ((latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_div y : ℝ) : ℂ)
  rw [hrhs]
  ring

private lemma euclidNormSq4_add_le_two_mul (u v : Spacetime4) :
    euclidNormSq4 (u + v) ≤ 2 * euclidNormSq4 u + 2 * euclidNormSq4 v := by
  rw [euclidNormSq4_eq, euclidNormSq4_eq, euclidNormSq4_eq]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1),
    sq_nonneg (u 2 - v 2), sq_nonneg (u 3 - v 3)]

private lemma euclidNorm4_triangle (u v : Spacetime4) :
    euclidNorm4 (u + v) ≤ euclidNorm4 u + euclidNorm4 v := by
  unfold euclidNorm4
  have hu : 0 ≤ euclidNormSq4 u := by
    rw [euclidNormSq4_eq]; positivity
  have hv : 0 ≤ euclidNormSq4 v := by
    rw [euclidNormSq4_eq]; positivity
  have hcs : (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3) ^ 2 ≤
      euclidNormSq4 u * euclidNormSq4 v := by
    rw [euclidNormSq4_eq, euclidNormSq4_eq]
    nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0), sq_nonneg (u 0 * v 2 - u 2 * v 0),
      sq_nonneg (u 0 * v 3 - u 3 * v 0), sq_nonneg (u 1 * v 2 - u 2 * v 1),
      sq_nonneg (u 1 * v 3 - u 3 * v 1), sq_nonneg (u 2 * v 3 - u 3 * v 2)]
  have hprod : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 ≤
      Real.sqrt (euclidNormSq4 u) * Real.sqrt (euclidNormSq4 v) := by
    have hsq_rt : (Real.sqrt (euclidNormSq4 u) * Real.sqrt (euclidNormSq4 v)) ^ 2 =
        euclidNormSq4 u * euclidNormSq4 v := by
      rw [mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]
    rw [← hsq_rt] at hcs
    exact (abs_le_of_sq_le_sq' hcs (by positivity)).2
  have hexp : euclidNormSq4 (u + v) ≤
      (Real.sqrt (euclidNormSq4 u) + Real.sqrt (euclidNormSq4 v)) ^ 2 := by
    have h1 : (Real.sqrt (euclidNormSq4 u) + Real.sqrt (euclidNormSq4 v)) ^ 2 =
        euclidNormSq4 u + euclidNormSq4 v +
          2 * (Real.sqrt (euclidNormSq4 u) * Real.sqrt (euclidNormSq4 v)) := by
      nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv]
    rw [euclidNormSq4_eq, euclidNormSq4_eq] at hprod
    rw [h1, euclidNormSq4_eq, euclidNormSq4_eq, euclidNormSq4_eq]
    simp only [Pi.add_apply]
    nlinarith [hprod]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hexp⟩

private lemma euclidNorm4_neg (u : Spacetime4) : euclidNorm4 (-u) = euclidNorm4 u := by
  unfold euclidNorm4
  rw [euclidNormSq4_eq, euclidNormSq4_eq]
  simp

private lemma euclidNorm4_smul (c : ℝ) (u : Spacetime4) :
    euclidNorm4 (c • u) = |c| * euclidNorm4 u := by
  unfold euclidNorm4
  have hsq : euclidNormSq4 (c • u) = c ^ 2 * euclidNormSq4 u := by
    rw [euclidNormSq4_eq, euclidNormSq4_eq]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma euclidNorm4_basisVec4 (μ : Fin 4) : euclidNorm4 (basisVec4 μ) = 1 := by
  unfold euclidNorm4
  rw [euclidNormSq4_eq]
  fin_cases μ <;> simp [basisVec4]

private lemma symDiffSchwartz_supp_and_L1_tendsto
    {n : ℕ} (i₀ : Fin n) (μ : Fin 4) (G_s : OffDiagSchwartzSubmodule n)
    {δ R : ℝ} (hsep : IsOffDiagWithSep n δ R G_s.1) :
    (∀ {a : ℝ}, 0 < a → a ≤ min (δ / 4) R → ∀ x : SpacetimeN n,
      symDiffSchwartz a n i₀ (basisVec4 μ) G_s.1 x ≠ 0 →
        x ∈ offDiagShell4D n (δ / 2) ∧ x ∈ ballN n (2 * R) ∧
          x ∈ Metric.closedBall (0 : SpacetimeN n) (2 * R)) ∧
    (∀ x : SpacetimeN n,
      (slotDirDerivOffDiag n i₀ (basisVec4 μ) G_s).1 x ≠ 0 →
        x ∈ offDiagShell4D n (δ / 2) ∧ x ∈ ballN n (2 * R) ∧
          x ∈ Metric.closedBall (0 : SpacetimeN n) (2 * R)) ∧
    (∀ (a_lat : ℕ → ℝ), (∀ k : ℕ, 0 < a_lat k) → Tendsto a_lat atTop (𝓝 0) →
      Tendsto (fun k : ℕ ↦ ∫ x : SpacetimeN n,
        ‖symDiffSchwartz (a_lat k) n i₀ (basisVec4 μ) G_s.1 x -
          (slotDirDerivOffDiag n i₀ (basisVec4 μ) G_s).1 x‖) atTop (𝓝 0)) := by
  have hδ : 0 < δ := hsep.1
  have hR : 0 < R := hsep.2.1
  let e : SpacetimeN n := Function.update 0 i₀ (basisVec4 μ)
  have hball_to_closed : ∀ {x : SpacetimeN n}, x ∈ ballN n (2 * R) →
      x ∈ Metric.closedBall (0 : SpacetimeN n) (2 * R) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun α ↦ ?_
    have hi : euclidNormSq4 (x i) ≤ (2 * R) ^ 2 := hx i
    have hα : (x i α) ^ 2 ≤ euclidNormSq4 (x i) := by
      rw [euclidNormSq4_eq]
      fin_cases α
      · change (x i 0) ^ 2 ≤ _; nlinarith [sq_nonneg (x i 1), sq_nonneg (x i 2), sq_nonneg (x i 3)]
      · change (x i 1) ^ 2 ≤ _; nlinarith [sq_nonneg (x i 0), sq_nonneg (x i 2), sq_nonneg (x i 3)]
      · change (x i 2) ^ 2 ≤ _; nlinarith [sq_nonneg (x i 0), sq_nonneg (x i 1), sq_nonneg (x i 3)]
      · change (x i 3) ^ 2 ≤ _; nlinarith [sq_nonneg (x i 0), sq_nonneg (x i 1), sq_nonneg (x i 2)]
    rw [Real.norm_eq_abs]
    exact abs_le.mpr (abs_le_of_sq_le_sq' (hα.trans hi) (by positivity))
  have hshift_shell_ball : ∀ {s : ℝ}, |s| ≤ min (δ / 4) R → ∀ {x : SpacetimeN n},
      G_s.1 (x + s • e) ≠ 0 → x ∈ offDiagShell4D n (δ / 2) ∧ x ∈ ballN n (2 * R) := by
    intro s hs x hne
    have hsp := hsep.2.2 (x + s • e) hne
    have hs_δ : |s| ≤ δ / 4 := hs.trans (min_le_left _ _)
    have hs_R : |s| ≤ R := hs.trans (min_le_right _ _)
    have hse_norm : ∀ i : Fin n, euclidNorm4 ((s • e) i) ≤ |s| := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi
        simp only [e, Pi.smul_apply, Function.update_self, euclidNorm4_smul,
          euclidNorm4_basisVec4, mul_one, le_refl]
      · have h0 : (s • e) i = 0 := by simp [e, hi]
        rw [h0]
        unfold euclidNorm4
        rw [euclidNormSq4_eq]
        simp [abs_nonneg s]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · have h1 : δ ≤ euclidNorm4 ((x + s • e) i - (x + s • e) j) := by
        have hsq := hsp.2 i j hij
        unfold euclidNorm4
        exact (Real.le_sqrt hδ.le (by rw [euclidNormSq4_eq]; positivity)).mpr hsq
      have hdecomp : (x + s • e) i - (x + s • e) j =
          (x i - x j) + ((s • e) i + -((s • e) j)) := by
        ext α; simp [sub_eq_add_neg]; ring
      have htri1 := euclidNorm4_triangle (x i - x j) ((s • e) i + -((s • e) j))
      have htri2 := euclidNorm4_triangle ((s • e) i) (-((s • e) j))
      rw [← hdecomp] at htri1
      rw [euclidNorm4_neg] at htri2
      have hge : δ / 2 ≤ euclidNorm4 (x i - x j) := by
        linarith [h1, htri1, htri2, hse_norm i, hse_norm j, hs_δ]
      have hnn : 0 ≤ euclidNormSq4 (x i - x j) := by rw [euclidNormSq4_eq]; positivity
      have hsq := pow_le_pow_left₀ (by positivity) hge 2
      unfold euclidNorm4 at hsq
      rwa [Real.sq_sqrt hnn] at hsq
    · have h1 : euclidNorm4 ((x + s • e) i) ≤ R := by
        have hsq := hsp.1 i
        unfold euclidNorm4
        exact Real.sqrt_le_iff.mpr ⟨hR.le, hsq⟩
      have hdecomp : x i = (x + s • e) i + -((s • e) i) := by simp
      have htri := euclidNorm4_triangle ((x + s • e) i) (-((s • e) i))
      rw [← hdecomp, euclidNorm4_neg] at htri
      have hle : euclidNorm4 (x i) ≤ 2 * R := by linarith [htri, h1, hse_norm i, hs_R]
      have hnn : 0 ≤ euclidNormSq4 (x i) := by rw [euclidNormSq4_eq]; positivity
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
      rwa [Real.sq_sqrt hnn] at hsq
  have hsupp_sym : ∀ {a : ℝ}, 0 < a → a ≤ min (δ / 4) R → ∀ x : SpacetimeN n,
      symDiffSchwartz a n i₀ (basisVec4 μ) G_s.1 x ≠ 0 →
        x ∈ offDiagShell4D n (δ / 2) ∧ x ∈ ballN n (2 * R) ∧
          x ∈ Metric.closedBall (0 : SpacetimeN n) (2 * R) := by
    intro a ha0 ha_le x hx
    rw [symDiffSchwartz_apply] at hx
    have hdiff_ne : G_s.1 (x + a • e) - G_s.1 (x - a • e) ≠ 0 := right_ne_zero_of_mul hx
    have h1_or_2 : G_s.1 (x + a • e) ≠ 0 ∨ G_s.1 (x + (-a) • e) ≠ 0 := by
      by_contra hboth
      push Not at hboth
      rw [neg_smul, ← sub_eq_add_neg] at hboth
      exact hdiff_ne (by rw [hboth.1, hboth.2, sub_self])
    rcases h1_or_2 with h1 | h2
    · obtain ⟨hsh, hbl⟩ := hshift_shell_ball (by rwa [abs_of_pos ha0]) h1
      exact ⟨hsh, hbl, hball_to_closed hbl⟩
    · obtain ⟨hsh, hbl⟩ := hshift_shell_ball (by rw [abs_neg, abs_of_pos ha0]; exact ha_le) h2
      exact ⟨hsh, hbl, hball_to_closed hbl⟩
  have hsupp_dir : ∀ x : SpacetimeN n,
      (slotDirDerivOffDiag n i₀ (basisVec4 μ) G_s).1 x ≠ 0 →
        x ∈ offDiagShell4D n (δ / 2) ∧ x ∈ ballN n (2 * R) ∧
          x ∈ Metric.closedBall (0 : SpacetimeN n) (2 * R) := by
    intro x hx
    have hx' : (schwartzDirDerivCLM e G_s.1) x ≠ 0 := hx
    have hd := (isOffDiagWithSep_dirDeriv hsep e).2.2 x hx'
    have hsh : x ∈ offDiagShell4D n (δ / 2) :=
      offDiagShell4D_anti n (by positivity) (by linarith) hd.2
    have hbl : x ∈ ballN n (2 * R) := fun i ↦
      (hd.1 i).trans (pow_le_pow_left₀ hR.le (by linarith) 2)
    exact ⟨hsh, hbl, hball_to_closed hbl⟩
  refine ⟨hsupp_sym, hsupp_dir, ?_⟩
  intro a_lat ha_pos ha_zero
  let H' : SchwartzMap (SpacetimeN n) ℂ := schwartzDirDerivCLM e G_s.1
  have hslot_eq : (slotDirDerivOffDiag n i₀ (basisVec4 μ) G_s).1 = H' := rfl
  let H'' : SchwartzMap (SpacetimeN n) ℂ := schwartzDirDerivCLM e H'
  let C₂ : ℝ := SchwartzMap.seminorm ℂ 0 0 H''
  have hC₂_nn : 0 ≤ C₂ := apply_nonneg _ _
  have hH''_bd : ∀ z : SpacetimeN n, ‖H'' z‖ ≤ C₂ := fun z ↦
    SchwartzMap.norm_le_seminorm ℂ H'' z
  have hpt_diff : ∀ {a : ℝ}, 0 < a → ∀ x : SpacetimeN n,
      ‖symDiffSchwartz a n i₀ (basisVec4 μ) G_s.1 x - H' x‖ ≤ C₂ * a := by
    intro a ha x
    have hd1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ G_s.1 (x + s • e)) (H' (x + t • e)) t := by
      intro t
      have hf := ((G_s.1.smooth'.differentiable (by simp)) (x + t • e)).hasFDerivAt
      have hp : HasDerivAt (fun s : ℝ ↦ x + s • e) e t := by
        have h := ((hasDerivAt_id t).smul_const e).const_add x
        rwa [one_smul] at h
      exact hf.comp_hasDerivAt t hp
    have hd1_neg : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ G_s.1 (x - s • e)) (-H' (x - t • e)) t := by
      intro t
      have hf := ((G_s.1.smooth'.differentiable (by simp)) (x - t • e)).hasFDerivAt
      have hp : HasDerivAt (fun s : ℝ ↦ x - s • e) (-e) t := by
        have h := (hasDerivAt_const t x).sub ((hasDerivAt_id t).smul_const e)
        rwa [one_smul, zero_sub] at h
      have hc := hf.comp_hasDerivAt t hp
      rw [ContinuousLinearMap.map_neg] at hc
      exact hc
    have hd2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ H' (x + s • e)) (H'' (x + t • e)) t := by
      intro t
      have hf := ((H'.smooth'.differentiable (by simp)) (x + t • e)).hasFDerivAt
      have hp : HasDerivAt (fun s : ℝ ↦ x + s • e) e t := by
        have h := ((hasDerivAt_id t).smul_const e).const_add x
        rwa [one_smul] at h
      exact hf.comp_hasDerivAt t hp
    have hd2_neg : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ H' (x - s • e)) (-H'' (x - t • e)) t := by
      intro t
      have hf := ((H'.smooth'.differentiable (by simp)) (x - t • e)).hasFDerivAt
      have hp : HasDerivAt (fun s : ℝ ↦ x - s • e) (-e) t := by
        have h := (hasDerivAt_const t x).sub ((hasDerivAt_id t).smul_const e)
        rwa [one_smul, zero_sub] at h
      have hc := hf.comp_hasDerivAt t hp
      rw [ContinuousLinearMap.map_neg] at hc
      exact hc
    have hH'_lip_pos : ∀ {t : ℝ}, 0 ≤ t → t ≤ a → ‖H' (x + t • e) - H' x‖ ≤ C₂ * a := by
      intro t ht0 hta
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s : ℝ ↦ H' (x + s • e)) (C := C₂)
        (fun s _ ↦ (hd2 s).hasDerivWithinAt)
        (fun s _ ↦ hH''_bd (x + s • e))
        (convex_Icc 0 t) (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0)
      simp only [zero_smul, add_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht0] at hmv
      exact hmv.trans (mul_le_mul_of_nonneg_left hta hC₂_nn)
    have hH'_lip_neg : ∀ {t : ℝ}, 0 ≤ t → t ≤ a → ‖H' (x - t • e) - H' x‖ ≤ C₂ * a := by
      intro t ht0 hta
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s : ℝ ↦ H' (x - s • e)) (C := C₂)
        (fun s _ ↦ (hd2_neg s).hasDerivWithinAt)
        (fun s _ ↦ by rw [norm_neg]; exact hH''_bd (x - s • e))
        (convex_Icc 0 t) (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0)
      simp only [zero_smul, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht0] at hmv
      exact hmv.trans (mul_le_mul_of_nonneg_left hta hC₂_nn)
    let ψ : ℝ → ℂ := fun t ↦ G_s.1 (x + t • e) - G_s.1 (x - t • e) - (2 * (t : ℂ)) * H' x
    have hdψ : ∀ t ∈ Set.Icc 0 a,
        HasDerivWithinAt ψ ((H' (x + t • e) - H' x) + (H' (x - t • e) - H' x))
          (Set.Icc 0 a) t := by
      intro t _
      have hlin : HasDerivAt (fun s : ℝ ↦ (2 * (s : ℂ)) * H' x) (2 * H' x) t := by
        have hc : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
          have h := Complex.ofRealCLM.hasDerivAt (x := t)
          rwa [Complex.ofRealCLM_apply, Complex.ofReal_one] at h
        have hm := (hc.const_mul (2 : ℂ)).mul_const (H' x)
        rwa [mul_one] at hm
      have htot := ((hd1 t).sub (hd1_neg t)).sub hlin
      have hrew : H' (x + t • e) - -H' (x - t • e) - 2 * H' x =
          (H' (x + t • e) - H' x) + (H' (x - t • e) - H' x) := by ring
      rw [hrew] at htot
      exact htot.hasDerivWithinAt
    have hψ_mv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hdψ (C := 2 * C₂ * a)
      (fun t ht ↦ (norm_add_le _ _).trans (by
        linarith [hH'_lip_pos ht.1 ht.2, hH'_lip_neg ht.1 ht.2]))
      (convex_Icc 0 a) (Set.left_mem_Icc.mpr ha.le) (Set.right_mem_Icc.mpr ha.le)
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    rw [hψ0, sub_zero, sub_zero, Real.norm_eq_abs, abs_of_pos ha] at hψ_mv
    have hsym_eq : symDiffSchwartz a n i₀ (basisVec4 μ) G_s.1 x - H' x =
        ((2 * a : ℂ)⁻¹) * ψ a := by
      rw [symDiffSchwartz_apply]
      dsimp only [ψ, e]
      have ha_c : (2 * (a : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne')
      calc (2 * (a : ℂ))⁻¹ * (G_s.1 (x + a • Function.update (0 : SpacetimeN n) i₀ (basisVec4 μ)) -
              G_s.1 (x - a • Function.update (0 : SpacetimeN n) i₀ (basisVec4 μ))) - H' x
          = (2 * (a : ℂ))⁻¹ * (G_s.1 (x + a • Function.update (0 : SpacetimeN n) i₀ (basisVec4 μ)) -
              G_s.1 (x - a • Function.update (0 : SpacetimeN n) i₀ (basisVec4 μ))) -
            ((2 * (a : ℂ))⁻¹ * (2 * (a : ℂ))) * H' x := by rw [inv_mul_cancel₀ ha_c, one_mul]
        _ = (2 * (a : ℂ))⁻¹ * (G_s.1 (x + a • Function.update (0 : SpacetimeN n) i₀ (basisVec4 μ)) -
              G_s.1 (x - a • Function.update (0 : SpacetimeN n) i₀ (basisVec4 μ)) -
            2 * (a : ℂ) * H' x) := by ring
    rw [hsym_eq, norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ha]
    calc (2 * a)⁻¹ * ‖ψ a‖ ≤ (2 * a)⁻¹ * ((2 * C₂ * a) * a) :=
          mul_le_mul_of_nonneg_left hψ_mv (by positivity)
      _ = C₂ * a := by field_simp [ha.ne']
  let K_ball : Set (SpacetimeN n) := Metric.closedBall 0 (2 * R)
  have hK_meas : MeasurableSet K_ball := measurableSet_closedBall
  have hK_fin : volume K_ball < ⊤ := (isCompact_closedBall 0 (2 * R)).measure_lt_top
  let V_ball : ℝ := (volume K_ball).toReal
  have hV_nn : 0 ≤ V_ball := ENNReal.toReal_nonneg
  have hmaj_zero : Tendsto (fun k : ℕ ↦ (C₂ * V_ball) * a_lat k) atTop (𝓝 0) := by
    simpa using ha_zero.const_mul (C₂ * V_ball)
  simp_rw [hslot_eq]
  refine squeeze_zero' ?_ ?_ hmaj_zero
  · exact Filter.Eventually.of_forall fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _
  · have hev_a : ∀ᶠ k : ℕ in atTop, a_lat k ≤ min (δ / 4) R :=
      ha_zero.eventually (eventually_le_nhds (lt_min (by positivity) hR))
    filter_upwards [hev_a] with k hk_a
    have hpt_ind : ∀ x : SpacetimeN n,
        ‖symDiffSchwartz (a_lat k) n i₀ (basisVec4 μ) G_s.1 x - H' x‖ ≤
          K_ball.indicator (fun _ ↦ C₂ * a_lat k) x := by
      intro x
      by_cases hxK : x ∈ K_ball
      · rw [Set.indicator_of_mem hxK]
        exact hpt_diff (ha_pos k) x
      · rw [Set.indicator_of_notMem hxK]
        have hs0 : symDiffSchwartz (a_lat k) n i₀ (basisVec4 μ) G_s.1 x = 0 := by
          by_contra hne
          exact hxK (hsupp_sym (ha_pos k) hk_a x hne).2.2
        have hd0 : H' x = 0 := by
          by_contra hne
          have hne' : (slotDirDerivOffDiag n i₀ (basisVec4 μ) G_s).1 x ≠ 0 := by
            rwa [hslot_eq]
          exact hxK (hsupp_dir x hne').2.2
        rw [hs0, hd0, sub_self, norm_zero]
    have hint_diff : Integrable (fun x : SpacetimeN n ↦
        ‖symDiffSchwartz (a_lat k) n i₀ (basisVec4 μ) G_s.1 x - H' x‖) volume :=
      (symDiffSchwartz (a_lat k) n i₀ (basisVec4 μ) G_s.1 - H').integrable.norm
    have hint_ind : Integrable (K_ball.indicator fun _ : SpacetimeN n ↦ C₂ * a_lat k) volume :=
      (integrableOn_const hK_fin.ne).integrable_indicator hK_meas
    calc (∫ x : SpacetimeN n,
            ‖symDiffSchwartz (a_lat k) n i₀ (basisVec4 μ) G_s.1 x - H' x‖)
        ≤ ∫ x : SpacetimeN n, K_ball.indicator (fun _ ↦ C₂ * a_lat k) x :=
          integral_mono hint_diff hint_ind hpt_ind
      _ = (C₂ * V_ball) * a_lat k := by
          rw [integral_indicator hK_meas, setIntegral_const, Measure.real, smul_eq_mul]
          dsimp only [V_ball]
          ring

/-- **`MCLU3b` (`euclid_stress_ward_iff_lattice_symDivStress_tendsto_zero`):**
    Combines `MCLU3a` (`integral_symDiffSchwartz_stress_eq_neg_latRenormSymDivStress`) with
    compact-support `L¹` convergence `symDiffSchwartz (a_lat k) → slotDirDerivOffDiag` inside
    `offDiagShell4D (m + 1) (δ / 2) ∩ ballN (m + 1) (2 * R)` under `hM_shell` to establish:
    1. Exact convergence `- latticeMixedSchwinger ... latRenormSymDivStress → ∑_μ S_mix ...
       (slotDirDerivOffDiag ... (basisVec4 μ) G_s)`;
    2. The exact `↔` equivalence between lattice `latRenormSymDivStress` Schwinger vanishing and
       continuum Euclidean Ward conservation `hEuclid_div`;
    3. Cover-to-quotient transfer from `(G_sc, s_sc, β_sc)` to `(G, C.wilsonPlaq, β_G)`. -/
theorem euclid_stress_ward_iff_lattice_symDivStress_tendsto_zero
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (s_sc : G_sc → ℝ)
    (N_lat : ℕ → ℕ) [∀ k : ℕ, NeZero (N_lat k)]
    (a_lat β_G β_sc : ℕ → ℝ) (ha_pos : ∀ k : ℕ, 0 < a_lat k)
    (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun k : ℕ ↦ (N_lat k : ℝ) * a_lat k) atTop atTop)
    (φ_0pp : ∀ k : ℕ, Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ)
    (hφ_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N_lat k))), Continuous (φ_0pp k x))
    (P : CurvatureRenormTower4D)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger C.wilsonPlaq (β_G k) (cube4 (N_lat k)) (a_lat k) n
          (fun j ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (αs j) k) F_s.1)
        atTop (𝓝 (S_mix n αs F_s)))
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ k : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat k : ℝ) * a_lat k / 4) →
        |latticeMixedSiteCorr C.wilsonPlaq (β_G k) (cube4 (N_lat k)) (a_lat k) n
          (fun j ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (αs j) k) y| ≤ M_shell n αs δ)
    (m : ℕ) (ξ₀ : Fin (m + 1) → FullChannelIdx4D) (i₀ : Fin (m + 1)) (ν : Fin 4)
    (G_s : OffDiagSchwartzSubmodule (m + 1)) :
    (Tendsto (fun k : ℕ ↦
        -latticeMixedSchwinger C.wilsonPlaq (β_G k) (cube4 (N_lat k)) (a_lat k) (m + 1)
          (Function.update
            (fun j ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ₀ j) k) i₀
            (latRenormSymDivStress C R_aux N_lat φ_0pp P (a_lat k) k ν)) G_s.1)
        atTop
        (𝓝 (∑ μ : Fin 4,
          S_mix (m + 1) (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν)))
            (slotDirDerivOffDiag (m + 1) i₀ (basisVec4 μ) G_s)))) ∧
    (Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger C.wilsonPlaq (β_G k) (cube4 (N_lat k)) (a_lat k) (m + 1)
          (Function.update
            (fun j ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ₀ j) k) i₀
            (latRenormSymDivStress C R_aux N_lat φ_0pp P (a_lat k) k ν)) G_s.1)
        atTop (𝓝 0) ↔
      (∑ μ : Fin 4,
        S_mix (m + 1) (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν)))
          (slotDirDerivOffDiag (m + 1) i₀ (basisVec4 μ) G_s)) = 0) ∧
    (∀ (ψ_div_sc : ∀ k : ℕ, Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G_sc) → ℝ)
      (φ_sc : FullChannelIdx4D → ∀ k : ℕ,
        Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G_sc) → ℝ),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger C.wilsonPlaq (β_G k) (cube4 (N_lat k)) (a_lat k) (m + 1)
            (Function.update
              (fun j ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ₀ j) k) i₀
              (latRenormSymDivStress C R_aux N_lat φ_0pp P (a_lat k) k ν)) G_s.1 -
          latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) (m + 1)
            (Function.update (fun j ↦ φ_sc (ξ₀ j) k) i₀ (ψ_div_sc k)) G_s.1)
        atTop (𝓝 0) →
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) (m + 1)
          (Function.update (fun j ↦ φ_sc (ξ₀ j) k) i₀ (ψ_div_sc k)) G_s.1)
        atTop (𝓝 0) →
      (∑ μ : Fin 4,
        S_mix (m + 1) (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν)))
          (slotDirDerivOffDiag (m + 1) i₀ (basisVec4 μ) G_s)) = 0) := by
  obtain ⟨δ, R, hsep⟩ := G_s.2
  have hδ : 0 < δ := hsep.1
  have hR : 0 < R := hsep.2.1
  have hμ_tend : ∀ μ : Fin 4,
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger C.wilsonPlaq (β_G k) (cube4 (N_lat k)) (a_lat k) (m + 1)
          (fun j ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P
            (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν)) j) k)
          (symDiffSchwartz (a_lat k) (m + 1) i₀ (basisVec4 μ) G_s.1))
        atTop
        (𝓝 (S_mix (m + 1) (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν)))
          (slotDirDerivOffDiag (m + 1) i₀ (basisVec4 μ) G_s))) := by
    intro μ
    let ξ_μ := Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν))
    let D_Gs := slotDirDerivOffDiag (m + 1) i₀ (basisVec4 μ) G_s
    obtain ⟨hsupp_sym, hsupp_dir, hL1⟩ := symDiffSchwartz_supp_and_L1_tendsto i₀ μ G_s hsep
    have hdir_tend := hLat_mix (m + 1) ξ_μ D_Gs
    let B_μ : ℝ := max 0 (M_shell (m + 1) ξ_μ (δ / 2))
    have hB_nn : 0 ≤ B_μ := le_max_left _ _
    have hdiff_zero : Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger C.wilsonPlaq (β_G k) (cube4 (N_lat k)) (a_lat k) (m + 1)
          (fun j ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ_μ j) k)
          (symDiffSchwartz (a_lat k) (m + 1) i₀ (basisVec4 μ) G_s.1) -
        latticeMixedSchwinger C.wilsonPlaq (β_G k) (cube4 (N_lat k)) (a_lat k) (m + 1)
          (fun j ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ_μ j) k) D_Gs.1)
        atTop (𝓝 0) := by
      have hmaj : Tendsto (fun k : ℕ ↦ B_μ * ∫ x : SpacetimeN (m + 1),
          ‖symDiffSchwartz (a_lat k) (m + 1) i₀ (basisVec4 μ) G_s.1 x - D_Gs.1 x‖)
          atTop (𝓝 0) := by
        simpa using (hL1 a_lat ha_pos ha_zero).const_mul B_μ
      refine squeeze_zero_norm' ?_ hmaj
      have hev_a : ∀ᶠ k : ℕ in atTop, a_lat k ≤ min (δ / 4) R :=
        ha_zero.eventually (eventually_le_nhds (lt_min (by positivity) hR))
      have hev_IR : ∀ᶠ k : ℕ in atTop, 8 * R ≤ (N_lat k : ℝ) * a_lat k :=
        hIR.eventually (eventually_ge_atTop (8 * R))
      filter_upwards [hev_a, hev_IR, hM_shell (m + 1) ξ_μ (half_pos hδ)] with
        k hk_a hk_IR hk_sh
      rw [← map_sub, latticeMixedSchwinger_apply_siteCorr]
      let ΔF := symDiffSchwartz (a_lat k) (m + 1) i₀ (basisVec4 μ) G_s.1 - D_Gs.1
      have hpt_le : ∀ x : SpacetimeN (m + 1),
          ‖ΔF x * ((latticeMixedSiteCorr C.wilsonPlaq (β_G k) (cube4 (N_lat k)) (a_lat k)
            (m + 1) (fun j ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ_μ j) k) x : ℝ) : ℂ)‖ ≤
            B_μ * ‖ΔF x‖ := by
        intro x
        by_cases hx0 : ΔF x = 0
        · simp [hx0]
        · have hmem : x ∈ offDiagShell4D (m + 1) (δ / 2) ∧ x ∈ ballN (m + 1) (2 * R) := by
            by_cases h1 : symDiffSchwartz (a_lat k) (m + 1) i₀ (basisVec4 μ) G_s.1 x ≠ 0
            · exact ⟨(hsupp_sym (ha_pos k) hk_a x h1).1, (hsupp_sym (ha_pos k) hk_a x h1).2.1⟩
            · push Not at h1
              have h2 : D_Gs.1 x ≠ 0 := fun h0 ↦ hx0 (by simp [ΔF, h1, h0])
              exact ⟨(hsupp_dir x h2).1, (hsupp_dir x h2).2.1⟩
          have hx_qball : x ∈ ballN (m + 1) ((N_lat k : ℝ) * a_lat k / 4) := fun i ↦
            (hmem.2 i).trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
          have hcorr_le : |latticeMixedSiteCorr C.wilsonPlaq (β_G k) (cube4 (N_lat k)) (a_lat k)
              (m + 1) (fun j ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ_μ j) k) x| ≤ B_μ :=
            (hk_sh x hmem.1 hx_qball).trans (le_max_right 0 _)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right hcorr_le (norm_nonneg _)
      have hdom : Integrable (fun x : SpacetimeN (m + 1) ↦ B_μ * ‖ΔF x‖) volume :=
        ΔF.integrable.norm.const_mul B_μ
      calc ‖∫ x : SpacetimeN (m + 1), ΔF x *
              ((latticeMixedSiteCorr C.wilsonPlaq (β_G k) (cube4 (N_lat k)) (a_lat k)
                (m + 1) (fun j ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ_μ j) k) x :
                  ℝ) : ℂ)‖
          ≤ ∫ x : SpacetimeN (m + 1), B_μ * ‖ΔF x‖ :=
            norm_integral_le_of_norm_le hdom (Eventually.of_forall hpt_le)
        _ = B_μ * ∫ x : SpacetimeN (m + 1), ‖ΔF x‖ := integral_const_mul _ _
    have hadd := hdiff_zero.add hdir_tend
    rw [zero_add] at hadd
    exact hadd.congr fun k ↦ sub_add_cancel _ _
  have hsum_tend : Tendsto (fun k : ℕ ↦
      ∑ μ : Fin 4,
        latticeMixedSchwinger C.wilsonPlaq (β_G k) (cube4 (N_lat k)) (a_lat k) (m + 1)
          (fun j ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P
            (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν)) j) k)
          (symDiffSchwartz (a_lat k) (m + 1) i₀ (basisVec4 μ) G_s.1))
      atTop
      (𝓝 (∑ μ : Fin 4,
        S_mix (m + 1) (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν)))
          (slotDirDerivOffDiag (m + 1) i₀ (basisVec4 μ) G_s))) :=
    tendsto_finsetSum Finset.univ fun μ _ ↦ hμ_tend μ
  have hibp : ∀ k : ℕ,
      (∑ μ : Fin 4,
        latticeMixedSchwinger C.wilsonPlaq (β_G k) (cube4 (N_lat k)) (a_lat k) (m + 1)
          (fun j ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P
            (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν)) j) k)
          (symDiffSchwartz (a_lat k) (m + 1) i₀ (basisVec4 μ) G_s.1)) =
      -latticeMixedSchwinger C.wilsonPlaq (β_G k) (cube4 (N_lat k)) (a_lat k) (m + 1)
        (Function.update
          (fun j ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ₀ j) k) i₀
          (latRenormSymDivStress C R_aux N_lat φ_0pp P (a_lat k) k ν)) G_s.1 :=
    fun k ↦ (integral_symDiffSchwartz_stress_eq_neg_latRenormSymDivStress
      C R_aux N_lat φ_0pp hφ_cont P (ha_pos k)).2.2.2 k m (β_G k) ξ₀ i₀ ν G_s.1
  have hneg_tend := hsum_tend.congr hibp
  have hiff : Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger C.wilsonPlaq (β_G k) (cube4 (N_lat k)) (a_lat k) (m + 1)
          (Function.update
            (fun j ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ₀ j) k) i₀
            (latRenormSymDivStress C R_aux N_lat φ_0pp P (a_lat k) k ν)) G_s.1)
        atTop (𝓝 0) ↔
      (∑ μ : Fin 4,
        S_mix (m + 1) (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν)))
          (slotDirDerivOffDiag (m + 1) i₀ (basisVec4 μ) G_s)) = 0 := by
    constructor
    · intro h0
      have h0_neg := h0.neg
      rw [neg_zero] at h0_neg
      exact tendsto_nhds_unique hneg_tend h0_neg
    · intro hsum0
      have h := hneg_tend.neg
      rw [hsum0, neg_zero] at h
      exact h.congr fun k ↦ neg_neg _
  refine ⟨hneg_tend, hiff, ?_⟩
  intro ψ_div_sc φ_sc hdiff hsc_zero
  have hG_zero := hdiff.add hsc_zero
  rw [add_zero] at hG_zero
  exact hiff.mp (hG_zero.congr fun k ↦ sub_add_cancel _ _)

/-- **`MCLU3c` (`multichannel_so4_schwinger_covariance_from_cover_defect`):**
    Transfers asymptotic `SO(4, ℝ)` block-multiplet rotational covariance (`hSchwinger_so4_basis`
    of `MCTensorSO4System`) across arbitrary finite-dimensional block sectors `(SectorIdx, secDim,
    basisChan, D_so4)` from `(G_sc, s_sc, β_sc)` to `(G, s_G, β_G)` via `hmixed_schwinger_diff`. -/
theorem multichannel_so4_schwinger_covariance_from_cover_defect
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s_G : G → ℝ) (s_sc : G_sc → ℝ)
    (N_lat : ℕ → ℕ) [∀ k : ℕ, NeZero (N_lat k)]
    (a_lat β_G β_sc : ℕ → ℝ)
    (φ_G : FullChannelIdx4D → ∀ k : ℕ,
      Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ)
    (φ_sc : FullChannelIdx4D → ∀ k : ℕ,
      Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G_sc) → ℝ)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger s_G (β_G k) (cube4 (N_lat k)) (a_lat k) n
          (fun i ↦ φ_G (αs i) k) F.1) atTop (𝓝 (S_mix n αs F)))
    (hmixed_schwinger_diff : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
      (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger s_G (β_G k) (cube4 (N_lat k)) (a_lat k) n
            (fun i ↦ φ_G (αs i) k) F.1 -
          latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) n
            (fun i ↦ φ_sc (αs i) k) F.1) atTop (𝓝 0))
    {SectorIdx : Type*} (secDim : SectorIdx → ℕ)
    (basisChan : (Σ s : SectorIdx, Fin (secDim s)) ↪ FullChannelIdx4D)
    (D_so4 : ∀ s : SectorIdx,
      Matrix.specialOrthogonalGroup (Fin 4) ℝ → Fin (secDim s) → Fin (secDim s) → ℝ)
    (hrot_sc : ∀ (n : ℕ) (us : Fin n → Σ s : SectorIdx, Fin (secDim s))
      (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) n
            (fun i ↦ φ_sc (basisChan (us i)) k) (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
          ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
            ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
              latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) n
                (fun i ↦ φ_sc (basisChan ⟨(us i).1, js i⟩) k) F.1)
        atTop (𝓝 0)) :
    ∀ (n : ℕ) (us : Fin n → Σ s : SectorIdx, Fin (secDim s))
      (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S_mix n (fun i ↦ basisChan (us i)) (offDiagO4N n ⟨R.1, R.2.1⟩ F) =
        ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
          ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
            S_mix n (fun i ↦ basisChan ⟨(us i).1, js i⟩) F := by
  intro n us R F
  let F_rot := offDiagO4N n ⟨R.1, R.2.1⟩ F
  have hLHS_G := hLat_mix n (fun i ↦ basisChan (us i)) F_rot
  have hLHS_diff := hmixed_schwinger_diff n (fun i ↦ basisChan (us i)) F_rot
  have hLHS_sc : Tendsto (fun k : ℕ ↦
      latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) n
        (fun i ↦ φ_sc (basisChan (us i)) k) F_rot.1)
      atTop (𝓝 (S_mix n (fun i ↦ basisChan (us i)) F_rot)) := by
    have h := hLHS_G.sub hLHS_diff
    rw [sub_zero] at h
    exact h.congr fun k ↦ by ring
  have hRHS_sc : Tendsto (fun k : ℕ ↦
      ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
        ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
          latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) n
            (fun i ↦ φ_sc (basisChan ⟨(us i).1, js i⟩) k) F.1)
      atTop (𝓝 (∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
        ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
          S_mix n (fun i ↦ basisChan ⟨(us i).1, js i⟩) F)) := by
    refine tendsto_finsetSum Finset.univ fun js _ ↦ ?_
    have hG := hLat_mix n (fun i ↦ basisChan ⟨(us i).1, js i⟩) F
    have hd := hmixed_schwinger_diff n (fun i ↦ basisChan ⟨(us i).1, js i⟩) F
    have hsc := hG.sub hd
    rw [sub_zero] at hsc
    exact (hsc.congr fun k ↦ by ring).const_mul _
  have hsub_lim := hLHS_sc.sub hRHS_sc
  exact sub_eq_zero.mp (tendsto_nhds_unique hsub_lim (hrot_sc n us R F))

/-! ## Section 4 (`MCLU4`): All-Channel GNS 1-Point Vacuum Orthogonality, Positive-Norm Reflection
Excitations, `[1/2, 1]` Closed-Loop Rescaling, and Cover-to-Quotient Wilson OPE Transfer -/

private lemma timeVec_mem_forwardCone4D_mclu {t : ℝ} (ht : 0 < t) :
    (![t, 0, 0, 0] : Spacetime4) ∈ ForwardCone4D := by
  refine ⟨by simpa using ht, ?_⟩
  unfold minkowskiSq4
  simp [sq_pos_of_pos ht]

/-- **`MCLU4a` (`mcGNSChannelState_vac_orthog_and_pos_norm_from_lattice`):**
    1. Proves for every `α : FullChannelIdx4D` that asymptotic 1-point centering
       `ymExpect4D G s_G (β_G k) (cube4 (N_lat k)) (φ_G α k 0) → 0` under shift covariance forces
       `S_mix 1 ![α] = 0`, `tubeFn_mixed 0 ![α] = 0`, and `⟪Ω_f, ch α f⟫_ℂ = 0` for all `f`;
    2. Transfers cover reflection-pair 2-point positivity (`reflPairOffDiag`, `≥ v₀ > 0`) to
       `(G, s_G, β_G)` (`≥ v₀ / 2` eventually, `≥ v₀` on `S_mix 2 ![α, α]`), proving both
       `osEmbed (mcOSData hmc_os) ... ≠ 0` and (via `seamJoin` state-kernel factorization)
       compactly supported `ch α f_refl ≠ 0`;
    3. Pairs with `loopPoly_schwartz_ball_rescaling` (`MCD2c`) to construct `[1/2, 1]` rescaled
       closed-loop norms `α_loop p > 0`. -/
theorem mcGNSChannelState_vac_orthog_and_pos_norm_from_lattice
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s_G : G → ℝ) (s_sc : G_sc → ℝ)
    (N_lat : ℕ → ℕ) [∀ k : ℕ, NeZero (N_lat k)]
    (a_lat β_G β_sc : ℕ → ℝ)
    (φ_G : FullChannelIdx4D → ∀ k : ℕ,
      Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ)
    (hφ_shift : ∀ (α : FullChannelIdx4D) (k : ℕ)
      (x v : Site4D (cube4 (N_lat k))) (U : Link4D (cube4 (N_lat k)) → G),
      φ_G α k (x + v) (shiftConfig v U) = φ_G α k x U)
    (φ_sc : FullChannelIdx4D → ∀ k : ℕ,
      Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G_sc) → ℝ)
    (wickPhase_inr : (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D) → ℂ)
    (hw_norm : ∀ s, ‖wickPhase_inr s‖ = 1)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger s_G (β_G k) (cube4 (N_lat k)) (a_lat k) n
          (fun i ↦ φ_G (αs i) k) F_s.1) atTop (𝓝 (S_mix n αs F_s)))
    (hmixed_schwinger_diff : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger s_G (β_G k) (cube4 (N_lat k)) (a_lat k) n
            (fun i ↦ φ_G (αs i) k) F_s.1 -
          latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) n
            (fun i ↦ φ_sc (αs i) k) F_s.1) atTop (𝓝 0))
    (tubeFn_mixed : ∀ m : ℕ, (Fin (m + 1) → FullChannelIdx4D) → (Fin m → Fin 4 → ℂ) → ℂ)
    (hHolo : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      DifferentiableOn ℂ (tubeFn_mixed m αs) (ForwardTubeSet m))
    (hPoly : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      HasBoundedImTubePolyBound m (tubeFn_mixed m αs))
    (hBridge : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), F_s.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∏ i : Fin (m + 1), fullWickPhase4D wickPhase_inr (αs i)) * S_mix (m + 1) αs F_s =
        ∫ x : SpacetimeN (m + 1), F_s.1 x * tubeFn_mixed m αs (wickDiff m x))
    (hpos_W : MCBorchersPosDef (boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly))
    (θ_sign : FullChannelIdx4D → ℝ) (hθ_sq : ∀ α : FullChannelIdx4D, θ_sign α * θ_sign α = 1) :
    let W_mix := boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly
    let ch := mcGNSChannelState W_mix hpos_W
    let Ω_f := mcGNSVacuum W_mix hpos_W
    (∀ α : FullChannelIdx4D,
      Tendsto (fun k : ℕ ↦ ymExpect4D G s_G (β_G k) (cube4 (N_lat k)) (φ_G α k 0))
        atTop (𝓝 0) →
      (∀ F_s : OffDiagSchwartzSubmodule 1, S_mix 1 ![α] F_s = 0) ∧
      (∀ ζ : Fin 0 → Fin 4 → ℂ, tubeFn_mixed 0 ![α] ζ = 0) ∧
      (∀ f : SchwartzMap Spacetime4 ℂ, ⟪Ω_f, ch α f⟫_ℂ = 0)) ∧
    (∀ (α : FullChannelIdx4D) {R t₀ v₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀) (_hv₀ : 0 < v₀)
      (f : SchwartzMap Spacetime4 ℂ)
      (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
      (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0),
      let F₂ := reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos
      (∀ᶠ k : ℕ in atTop,
        v₀ ≤ θ_sign α *
          (latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) 2
            ![φ_sc α k, φ_sc α k] F₂.1).re) →
      (∀ᶠ k : ℕ in atTop,
        v₀ / 2 ≤ θ_sign α *
          (latticeMixedSchwinger s_G (β_G k) (cube4 (N_lat k)) (a_lat k) 2
            ![φ_G α k, φ_G α k] F₂.1).re) ∧
      v₀ ≤ θ_sign α * (S_mix 2 ![α, α] F₂).re ∧
      S_mix 2 ![α, α] F₂ ≠ 0 ∧
      (∀ {K_st : Type} [NormedAddCommGroup K_st] [InnerProductSpace ℂ K_st]
        (V₀ : (Fin 1 → Fin 4 → ℂ) → K_st),
        ((∀ (R' : ℝ) (_ : 0 < R') (f' : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f' v ≠ 0 → euclidNormSq4 v ≤ R' ^ 2) → ch α f' = 0) →
          ∀ ζ ∈ ForwardTubeSet 1, V₀ ζ = 0) →
        (∀ ζ₁ ∈ ForwardTubeSet 1, ∀ ζ₂ ∈ ForwardTubeSet 1,
          ⟪V₀ ζ₁, V₀ ζ₂⟫_ℂ = tubeFn_mixed 1 ![α, α] (seamJoin 0 0 ζ₁ ζ₂)) →
        Tendsto (fun k : ℕ ↦ ymExpect4D G s_G (β_G k) (cube4 (N_lat k)) (φ_G α k 0))
          atTop (𝓝 0) →
        ∃ (R' : ℝ) (_ : 0 < R') (f' : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f' v ≠ 0 → euclidNormSq4 v ≤ R' ^ 2) ∧
          ⟪Ω_f, ch α f'⟫_ℂ = 0 ∧ ch α f' ≠ 0)) ∧
    (∀ {d_rep : ℕ} (R_rep : ContUnitaryRep G d_rep) (q_norm : ℕ),
      (∀ p : ClosedLoopPoly4D,
        Tendsto (fun k : ℕ ↦
          ymExpect4D G s_G (β_G k) (cube4 (N_lat k)) (φ_G (embedLoopPoly4D p) k 0))
          atTop (𝓝 0)) →
      (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D R_rep p →
        ∃ C_up : ℝ, 0 < C_up ∧ ∀ f : SchwartzMap Spacetime4 ℂ,
          ‖ch (embedLoopPoly4D p) f‖ ≤ C_up *
            (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
              q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
                (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f) →
      (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D R_rep p →
        ∃ (R₀ : ℝ) (_ : 0 < R₀) (f₀ : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f₀ v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2) ∧
          ch (embedLoopPoly4D p) f₀ ≠ 0) →
      ∃ α_loop : ClosedLoopPoly4D → ℝ,
        (∀ p : ClosedLoopPoly4D, 0 < α_loop p) ∧
        (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D R_rep p →
          ∀ f : SchwartzMap Spacetime4 ℂ,
            (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
              q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
                (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
            ‖(α_loop p • ch (embedLoopPoly4D p)) f -
              ⟪Ω_f, (α_loop p • ch (embedLoopPoly4D p)) f⟫_ℂ • Ω_f‖ ≤ 1) ∧
        (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D R_rep p →
          ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
            (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
            (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
              q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
                (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
            ⟪Ω_f, (α_loop p • ch (embedLoopPoly4D p)) f⟫_ℂ = 0 ∧
            (1 / 2 : ℝ) ≤ ‖(α_loop p • ch (embedLoopPoly4D p)) f‖)) := by
  intro W_mix ch Ω_f
  have hvac_part : ∀ α : FullChannelIdx4D,
      Tendsto (fun k : ℕ ↦ ymExpect4D G s_G (β_G k) (cube4 (N_lat k)) (φ_G α k 0))
        atTop (𝓝 0) →
      (∀ F_s : OffDiagSchwartzSubmodule 1, S_mix 1 ![α] F_s = 0) ∧
      (∀ ζ : Fin 0 → Fin 4 → ℂ, tubeFn_mixed 0 ![α] ζ = 0) ∧
      (∀ f : SchwartzMap Spacetime4 ℂ, ⟪Ω_f, ch α f⟫_ℂ = 0) := by
    intro α hmean0
    have hS1_zero : ∀ F_s : OffDiagSchwartzSubmodule 1, S_mix 1 ![α] F_s = 0 := by
      intro F_s
      have hconst_site : ∀ (k : ℕ) (y : SpacetimeN 1),
          latticeMixedSiteCorr s_G (β_G k) (cube4 (N_lat k)) (a_lat k) 1
            (fun i ↦ φ_G (![α] i) k) y =
            ymExpect4D G s_G (β_G k) (cube4 (N_lat k)) (φ_G α k 0) := by
        intro k y
        unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
        simp only [Fin.prod_univ_one, Matrix.cons_val_zero]
        let z := idxSite (cube4 (N_lat k)) (cellIdx (a_lat k) 1 y 0)
        rw [← ymExpect4D_shiftConfig (G := G) s_G (β_G k) z (φ_G α k z)]
        congr 1; funext U
        have h := hφ_shift α k 0 z U
        rwa [zero_add] at h
      have hschw_eq : ∀ k : ℕ,
          latticeMixedSchwinger s_G (β_G k) (cube4 (N_lat k)) (a_lat k) 1
            (fun i ↦ φ_G (![α] i) k) F_s.1 =
          (∫ y : SpacetimeN 1, F_s.1 y) *
            ((ymExpect4D G s_G (β_G k) (cube4 (N_lat k)) (φ_G α k 0) : ℝ) : ℂ) := by
        intro k
        rw [latticeMixedSchwinger_apply_siteCorr]
        simp_rw [hconst_site k]
        exact integral_mul_const _ _
      have hc0 : Tendsto (fun k : ℕ ↦
          (∫ y : SpacetimeN 1, F_s.1 y) *
            ((ymExpect4D G s_G (β_G k) (cube4 (N_lat k)) (φ_G α k 0) : ℝ) : ℂ))
          atTop (𝓝 0) := by
        have h := ((Complex.continuous_ofReal.tendsto 0).comp hmean0).const_mul
          (∫ y : SpacetimeN 1, F_s.1 y)
        rwa [Complex.ofReal_zero, mul_zero] at h
      exact tendsto_nhds_unique (hLat_mix 1 ![α] F_s) (hc0.congr fun k ↦ (hschw_eq k).symm)
    have hT0_zero : ∀ ζ : Fin 0 → Fin 4 → ℂ, tubeFn_mixed 0 ![α] ζ = 0 := by
      intro ζ
      have hmem : ζ ∈ ForwardTubeSet 0 := fun j ↦ Fin.elim0 j
      refine eq_zero_on_forwardTubeSet_of_schwinger_bridge_zero (hHolo 0 ![α])
        (fun F_s {_} _ _ ↦ ?_) ζ hmem
      have hb := hBridge 0 ![α] F_s (fun _ _ j ↦ Fin.elim0 j)
      rw [hS1_zero F_s, mul_zero] at hb
      exact hb.symm
    have hW1_zero : ∀ H : SchwartzMap (SpacetimeN 1) ℂ, W_mix 1 ![α] H = 0 := by
      intro H
      have hbdry := (boundaryDistOfTubeMixed_zero_and_shift tubeFn_mixed hHolo hPoly).2.1
        0 ![α] timeAxisEta timeAxisEta_mem_forwardCone4D H
      have h0_ε : ∀ ε : ℝ,
          (∫ x : SpacetimeN 1,
            H x * tubeFn_mixed 0 ![α] (minkowskiTubeDiff 0 timeAxisEta ε x)) = 0 :=
        fun ε ↦ by simp_rw [hT0_zero _, mul_zero, integral_zero]
      simp_rw [h0_ε] at hbdry
      exact tendsto_nhds_unique hbdry tendsto_const_nhds
    refine ⟨hS1_zero, hT0_zero, fun f ↦ ?_⟩
    have hvac_eq : Ω_f = mcGNSState W_mix hpos_W 0 Fin.elim0 vacTest0 := by
      dsimp only [Ω_f]
      rw [mcGNSState_zero, vacTest0_apply, one_smul]
    change ⟪Ω_f, mcGNSState W_mix hpos_W 1 ![α]
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ onePtSpacetimeCLE f)⟫_ℂ = 0
    rw [hvac_eq, mcGNSState_inner_general]
    have hchan : Fin.append (fun k : Fin 0 ↦ Fin.elim0 (Fin.rev k)) ![α] = ![α] := by
      funext k; fin_cases k; rfl
    rw [hchan]
    exact hW1_zero _
  have hpos_part : ∀ (α : FullChannelIdx4D) {R t₀ v₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
      (hv₀ : 0 < v₀) (f : SchwartzMap Spacetime4 ℂ)
      (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
      (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0),
      let F₂ := reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos
      (∀ᶠ k : ℕ in atTop,
        v₀ ≤ θ_sign α *
          (latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) 2
            ![φ_sc α k, φ_sc α k] F₂.1).re) →
      (∀ᶠ k : ℕ in atTop,
        v₀ / 2 ≤ θ_sign α *
          (latticeMixedSchwinger s_G (β_G k) (cube4 (N_lat k)) (a_lat k) 2
            ![φ_G α k, φ_G α k] F₂.1).re) ∧
      v₀ ≤ θ_sign α * (S_mix 2 ![α, α] F₂).re ∧
      S_mix 2 ![α, α] F₂ ≠ 0 ∧
      (∀ {K_st : Type} [NormedAddCommGroup K_st] [InnerProductSpace ℂ K_st]
        (V₀ : (Fin 1 → Fin 4 → ℂ) → K_st),
        ((∀ (R' : ℝ) (_ : 0 < R') (f' : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f' v ≠ 0 → euclidNormSq4 v ≤ R' ^ 2) → ch α f' = 0) →
          ∀ ζ ∈ ForwardTubeSet 1, V₀ ζ = 0) →
        (∀ ζ₁ ∈ ForwardTubeSet 1, ∀ ζ₂ ∈ ForwardTubeSet 1,
          ⟪V₀ ζ₁, V₀ ζ₂⟫_ℂ = tubeFn_mixed 1 ![α, α] (seamJoin 0 0 ζ₁ ζ₂)) →
        Tendsto (fun k : ℕ ↦ ymExpect4D G s_G (β_G k) (cube4 (N_lat k)) (φ_G α k 0))
          atTop (𝓝 0) →
        ∃ (R' : ℝ) (_ : 0 < R') (f' : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f' v ≠ 0 → euclidNormSq4 v ≤ R' ^ 2) ∧
          ⟪Ω_f, ch α f'⟫_ℂ = 0 ∧ ch α f' ≠ 0) := by
    intro α R t₀ v₀ hR ht₀ hv₀ f hf_bdd hf_pos F₂ hev_sc
    have hchan_G : ∀ k : ℕ,
        latticeMixedSchwinger s_G (β_G k) (cube4 (N_lat k)) (a_lat k) 2
          (fun i ↦ φ_G (![α, α] i) k) F₂.1 =
        latticeMixedSchwinger s_G (β_G k) (cube4 (N_lat k)) (a_lat k) 2
          ![φ_G α k, φ_G α k] F₂.1 := by
      intro k; congr 2; funext i; fin_cases i <;> rfl
    have hchan_sc : ∀ k : ℕ,
        latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) 2
          (fun i ↦ φ_sc (![α, α] i) k) F₂.1 =
        latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) 2
          ![φ_sc α k, φ_sc α k] F₂.1 := by
      intro k; congr 2; funext i; fin_cases i <;> rfl
    have hd_re : Tendsto (fun k : ℕ ↦
        θ_sign α *
          ((latticeMixedSchwinger s_G (β_G k) (cube4 (N_lat k)) (a_lat k) 2
              ![φ_G α k, φ_G α k] F₂.1).re -
            (latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) 2
              ![φ_sc α k, φ_sc α k] F₂.1).re))
        atTop (𝓝 0) := by
      have hd := (Complex.continuous_re.tendsto 0).comp (hmixed_schwinger_diff 2 ![α, α] F₂)
      rw [Complex.zero_re] at hd
      have hm := hd.const_mul (θ_sign α)
      rw [mul_zero] at hm
      refine hm.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← Complex.sub_re, hchan_G k, hchan_sc k]
    have hev_G : ∀ᶠ k : ℕ in atTop,
        v₀ / 2 ≤ θ_sign α *
          (latticeMixedSchwinger s_G (β_G k) (cube4 (N_lat k)) (a_lat k) 2
            ![φ_G α k, φ_G α k] F₂.1).re := by
      have hev_d := hd_re.eventually (eventually_ge_nhds (neg_lt_zero.mpr (half_pos hv₀)))
      filter_upwards [hev_sc, hev_d] with k hk_sc hk_d
      linarith
    have hlim_G : Tendsto (fun k : ℕ ↦
        θ_sign α *
          (latticeMixedSchwinger s_G (β_G k) (cube4 (N_lat k)) (a_lat k) 2
            ![φ_G α k, φ_G α k] F₂.1).re)
        atTop (𝓝 (θ_sign α * (S_mix 2 ![α, α] F₂).re)) := by
      have h := ((Complex.continuous_re.tendsto _).comp (hLat_mix 2 ![α, α] F₂)).const_mul
        (θ_sign α)
      exact h.congr fun k ↦ by dsimp only [Function.comp_apply]; rw [hchan_G k]
    have hlim_sc : Tendsto (fun k : ℕ ↦
        θ_sign α *
          (latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) 2
            ![φ_sc α k, φ_sc α k] F₂.1).re)
        atTop (𝓝 (θ_sign α * (S_mix 2 ![α, α] F₂).re)) := by
      have h := hlim_G.sub hd_re
      rw [sub_zero] at h
      exact h.congr fun k ↦ by ring
    have hv₀_le : v₀ ≤ θ_sign α * (S_mix 2 ![α, α] F₂).re :=
      ge_of_tendsto hlim_sc hev_sc
    have hS2_ne : S_mix 2 ![α, α] F₂ ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re, mul_zero] at hv₀_le
      linarith
    refine ⟨hev_G, hv₀_le, hS2_ne, ?_⟩
    intro K_st _ _ V₀ hV₀_zero hseam hmean0
    have hvac := (hvac_part α hmean0).2.2
    by_contra hnone
    have hall_zero : ∀ (R' : ℝ) (_ : 0 < R') (f' : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f' v ≠ 0 → euclidNormSq4 v ≤ R' ^ 2) → ch α f' = 0 := by
      intro R' hR' f' hf'
      by_contra hne
      exact hnone ⟨R', hR', f', hf', hvac f', hne⟩
    have hV_zero := hV₀_zero hall_zero
    have hT1_zero : ∀ {w : Fin 1 → Fin 4 → ℂ}, w ∈ ForwardTubeSet 1 →
        tubeFn_mixed 1 ![α, α] w = 0 := by
      intro w hw
      let ε₀ : ℝ := coneGap4D (imVec4 (w 0)) / 4
      have hgap_w : 0 < coneGap4D (imVec4 (w 0)) := coneGap4D_pos (hw 0)
      have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
      let ζ₁ : Fin 1 → Fin 4 → ℂ := fun _ μ ↦ if μ = 0 then Complex.I * ((ε₀ : ℝ) : ℂ) else 0
      let ζ₂ : Fin 1 → Fin 4 → ℂ :=
        fun _ μ ↦ if μ = 0 then w 0 0 - Complex.I * ((ε₀ : ℝ) : ℂ) else w 0 μ
      have hζ₁ : ζ₁ ∈ ForwardTubeSet 1 := fun _ ↦ by
        have him : imVec4 (ζ₁ 0) = ![ε₀, 0, 0, 0] := by
          funext μ; fin_cases μ <;> simp [imVec4, ζ₁]
        change imVec4 (ζ₁ 0) ∈ ForwardCone4D
        rw [him]
        exact timeVec_mem_forwardCone4D_mclu hε₀
      have hζ₂ : ζ₂ ∈ ForwardTubeSet 1 := fun _ ↦ by
        change imVec4 (ζ₂ 0) ∈ ForwardCone4D
        have him0 : (ζ₂ 0 0).im = (w 0 0).im - ε₀ := by simp [ζ₂]
        have h1 : (ζ₂ 0 1).im = (w 0 1).im := by simp [ζ₂]
        have h2 : (ζ₂ 0 2).im = (w 0 2).im := by simp [ζ₂]
        have h3 : (ζ₂ 0 3).im = (w 0 3).im := by simp [ζ₂]
        have hsp_lt : Real.sqrt (((w 0 1).im) ^ 2 + ((w 0 2).im) ^ 2 + ((w 0 3).im) ^ 2) <
            (w 0 0).im - ε₀ := by
          dsimp only [ε₀]
          unfold coneGap4D imVec4 at hgap_w ⊢
          linarith
        have h0_pos : 0 < (w 0 0).im - ε₀ :=
          lt_of_le_of_lt (Real.sqrt_nonneg _) hsp_lt
        refine ⟨by simpa [imVec4, him0] using h0_pos, ?_⟩
        unfold minkowskiSq4 imVec4
        rw [him0, h1, h2, h3]
        have hsq := pow_lt_pow_left₀ hsp_lt (Real.sqrt_nonneg _) two_ne_zero
        rw [Real.sq_sqrt (by positivity)] at hsq
        linarith
      have hjoin : seamJoin 0 0 ζ₁ ζ₂ = w := by
        funext j μ; fin_cases j
        change seamJoin 0 0 ζ₁ ζ₂ 0 μ = w 0 μ
        have hs : seamJoin 0 0 ζ₁ ζ₂ 0 μ = ζ₂ 0 μ - star (ζ₁ 0 μ) := by unfold seamJoin; simp
        rw [hs]
        by_cases hμ : μ = 0 <;> simp [ζ₁, ζ₂, hμ]
      have hinn := hseam ζ₁ hζ₁ ζ₂ hζ₂
      rw [hjoin, hV_zero ζ₁ hζ₁, inner_zero_left] at hinn
      exact hinn.symm
    have hord₂ : ∀ x : SpacetimeN 2, F₂.1 x ≠ 0 → ∀ j : Fin 1, 0 < x j.succ 0 - x j.castSucc 0 := by
      intro x hx j; fin_cases j
      dsimp only [F₂, reflPairOffDiag] at hx
      rw [schwartzProdOfCpt_apply, Fin.prod_univ_two] at hx
      have hx0 : f (timeReflEquiv4 (x 0)) ≠ 0 := by
        intro h0
        apply left_ne_zero_of_mul hx
        change star (f (timeReflEquiv4 (x 0))) = 0
        rw [h0, star_zero]
      have hx1 : f (x 1) ≠ 0 := right_ne_zero_of_mul hx
      have h0_le : t₀ ≤ -(x 0 0) := by simpa [timeReflEquiv4] using hf_pos _ hx0
      have h1_le : t₀ ≤ x 1 0 := hf_pos (x 1) hx1
      change 0 < x 1 0 - x 0 0
      linarith
    have hb := hBridge 1 ![α, α] F₂ hord₂
    have hint0 : (∫ x : SpacetimeN 2, F₂.1 x * tubeFn_mixed 1 ![α, α] (wickDiff 1 x)) = 0 := by
      have hpt0 : ∀ x : SpacetimeN 2, F₂.1 x * tubeFn_mixed 1 ![α, α] (wickDiff 1 x) = 0 := by
        intro x
        by_cases hx : F₂.1 x = 0
        · simp [hx]
        · rw [hT1_zero (wickDiff_mem_forwardTubeSet (hord₂ x hx)), mul_zero]
      simp_rw [hpt0, integral_zero]
    rw [hint0] at hb
    have hw_ne : (∏ i : Fin 2, fullWickPhase4D wickPhase_inr (![α, α] i)) ≠ 0 := by
      rw [Fin.prod_univ_two]
      exact mul_ne_zero (fullWickPhase4D_norm_one_and_ne_zero hw_norm α).2
        (fullWickPhase4D_norm_one_and_ne_zero hw_norm α).2
    exact hS2_ne ((mul_eq_zero.mp hb).resolve_left hw_ne)
  have _ := hθ_sq
  refine ⟨hvac_part, hpos_part, ?_⟩
  intro d_rep R_rep q_norm hloop_mean h_bound h_excited
  have h_orth : ∀ (p : ClosedLoopPoly4D) (f : SchwartzMap Spacetime4 ℂ),
      ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ = 0 :=
    fun p ↦ (hvac_part (embedLoopPoly4D p) (hloop_mean p)).2.2
  have hW0 := (boundaryDistOfTubeMixed_zero_and_shift tubeFn_mixed hHolo hPoly).1
  exact loopPoly_schwartz_ball_rescaling R_rep Ω_f (mcGNSVacuum_norm W_mix hpos_W hW0)
    q_norm (fun p ↦ ch (embedLoopPoly4D p)) h_orth h_bound h_excited

/-- **`MCLU4b` (`continuum_wilson_ope_from_cover_and_lattice_ope`):**
    1. Proves under `4 * ρ ≤ euclidNorm4 z ≤ δ_spec / 2` that every `x` in the support of the
       short-distance product packet `F_ab` lies strictly inside `offDiagShell4D (n + 2)
       (euclidNorm4 z / 2)`;
    2. Proves exact `(killingAmplitudeRatio F_sc L)^2` scalar-identity covariance between
       intrinsic `(G_sc, F_sc)` and amplitude-matched `(G, L)` two-point radial kernels;
    3. Transfers finite-lattice short-distance Wilson OPE bounds from `(G_sc, F_sc.wilsonPlaq,
       β_sc)` to `(G, L.carrier.wilsonPlaq, β_G)` via `hmixed_schwinger_diff` and passes to
       `k → ∞` via `hLat_mix` to establish `hOPE_remainder` on `S_mix`. -/
theorem continuum_wilson_ope_from_cover_and_lattice_ope
    {E_ope : OPERemainderExponent4D}
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) [∀ k : ℕ, NeZero (N_lat k)]
    (a_lat β_G β_sc : ℕ → ℝ)
    (φ_G : FullChannelIdx4D → ∀ k : ℕ,
      Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ)
    (φ_sc : FullChannelIdx4D → ∀ k : ℕ,
      Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G_sc) → ℝ)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β_G k) (cube4 (N_lat k)) (a_lat k) n
          (fun i ↦ φ_G (αs i) k) F_s.1) atTop (𝓝 (S_mix n αs F_s)))
    (hmixed_schwinger_diff : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β_G k) (cube4 (N_lat k)) (a_lat k) n
            (fun i ↦ φ_G (αs i) k) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc k) (cube4 (N_lat k)) (a_lat k) n
            (fun i ↦ φ_sc (αs i) k) F_s.1) atTop (𝓝 0))
    (r_base : ℝ)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K : ℕ) → Fin K → FullChannelIdx4D)
    (cid_G : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K : ℕ) → Fin K → Spacetime4 → ℂ)
    (remConst : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → (Fin n → SchwartzMap Spacetime4 ℂ) → ℝ)
    (hOPE_lat_sc :
      ∀ (a b : CurvatureChannelTag4D) (K n : ℕ) (γs : Fin n → FullChannelIdx4D)
        (x₀ z : Spacetime4) (δ_spec ρ : ℝ)
        (f_left f_right : SchwartzMap Spacetime4 ℂ)
        (g : Fin n → SchwartzMap Spacetime4 ℂ)
        (F_ab : OffDiagSchwartzSubmodule (n + 2))
        (F_spec : OffDiagSchwartzSubmodule n)
        (F_center : OffDiagSchwartzSubmodule (n + 1)),
        0 < δ_spec →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K)) + 9) →
        (∀ u : Spacetime4, f_left u ≠ 0 →
          euclidNormSq4 (u - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
        (∀ v : Spacetime4, f_right v ≠ 0 →
          euclidNormSq4 (v - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
        (∀ (j : Fin n) (y : Spacetime4), g j y ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y - x₀)) →
        (∀ (i j : Fin n), i ≠ j → ∀ y₁ y₂ : Spacetime4,
          g i y₁ ≠ 0 → g j y₂ ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y₁ - y₂)) →
        (∀ x : SpacetimeN (n + 2),
          F_ab.1 x = f_left (x 0) * f_right (x 1) * ∏ j : Fin n, g j (x j.succ.succ)) →
        (∀ y : SpacetimeN n, F_spec.1 y = ∏ j : Fin n, g j (y j)) →
        (∀ y : SpacetimeN (n + 1),
          F_center.1 y = f_left (y 0 + (1 / 2 : ℝ) • z) * ∏ j : Fin n, g j (y j.succ)) →
        ∃ e_ope : ℕ → ℝ, Tendsto e_ope atTop (𝓝 0) ∧ ∀ᶠ m_idx : ℕ in atTop,
          ‖latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx)) (a_lat m_idx)
              (n + 2)
              (fun i ↦ φ_sc ((Fin.cons (embedTag4D a)
                (Fin.cons (embedTag4D b) γs) : Fin (n + 2) → FullChannelIdx4D) i) m_idx)
              F_ab.1 -
            (cid_G a b z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
                latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx))
                  (a_lat m_idx) n (fun i ↦ φ_sc (γs i) m_idx) F_spec.1 +
              ∑ k_idx : Fin K, wilsonC a b K k_idx z * (∫ v : Spacetime4, f_right v) *
                latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx))
                  (a_lat m_idx) (n + 1)
                  (fun i ↦ φ_sc ((Fin.cons (opeBasis a b K k_idx) γs :
                    Fin (n + 1) → FullChannelIdx4D) i) m_idx) F_center.1)‖ ≤
            remConst a b K n γs x₀ δ_spec g *
              ((∫ u : Spacetime4, ‖f_left u‖) * (∫ v : Spacetime4, ‖f_right v‖)) *
                (euclidNorm4 z) ^ (E_ope.M K) + e_ope m_idx) :
    (∀ (n : ℕ) (x₀ z : Spacetime4) (δ_spec ρ : ℝ)
      (f_left f_right : SchwartzMap Spacetime4 ℂ)
      (g : Fin n → SchwartzMap Spacetime4 ℂ)
      (F_ab : SchwartzMap (SpacetimeN (n + 2)) ℂ),
      0 < δ_spec → 0 < euclidNorm4 z → euclidNorm4 z ≤ δ_spec / 2 →
      0 < ρ → 4 * ρ ≤ euclidNorm4 z →
      (∀ u : Spacetime4, f_left u ≠ 0 →
        euclidNormSq4 (u - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
      (∀ v : Spacetime4, f_right v ≠ 0 →
        euclidNormSq4 (v - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
      (∀ (j : Fin n) (y : Spacetime4), g j y ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y - x₀)) →
      (∀ (i j : Fin n), i ≠ j → ∀ y₁ y₂ : Spacetime4,
        g i y₁ ≠ 0 → g j y₂ ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y₁ - y₂)) →
      (∀ x : SpacetimeN (n + 2),
        F_ab x = f_left (x 0) * f_right (x 1) * ∏ j : Fin n, g j (x j.succ.succ)) →
      ∀ x : SpacetimeN (n + 2), F_ab x ≠ 0 →
        x ∈ offDiagShell4D (n + 2) (euclidNorm4 z / 2)) ∧
    (∀ (c_AF_sc r : ℝ),
      ((killingAmplitudeRatio F_sc L : ℝ) ^ 2 : ℝ) * twoPointRadialAF c_AF_sc r =
        twoPointRadialAF ((killingAmplitudeRatio F_sc L) ^ 2 * c_AF_sc) r) ∧
    (∀ (a b : CurvatureChannelTag4D) (K n : ℕ) (γs : Fin n → FullChannelIdx4D)
      (x₀ z : Spacetime4) (δ_spec ρ : ℝ)
      (f_left f_right : SchwartzMap Spacetime4 ℂ)
      (g : Fin n → SchwartzMap Spacetime4 ℂ)
      (F_ab : OffDiagSchwartzSubmodule (n + 2))
      (F_spec : OffDiagSchwartzSubmodule n)
      (F_center : OffDiagSchwartzSubmodule (n + 1)),
      0 < δ_spec →
      0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
      0 < ρ → 4 * ρ ≤ euclidNorm4 z →
      ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K)) + 9) →
      (∀ u : Spacetime4, f_left u ≠ 0 →
        euclidNormSq4 (u - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
      (∀ v : Spacetime4, f_right v ≠ 0 →
        euclidNormSq4 (v - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
      (∀ (j : Fin n) (y : Spacetime4), g j y ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y - x₀)) →
      (∀ (i j : Fin n), i ≠ j → ∀ y₁ y₂ : Spacetime4,
        g i y₁ ≠ 0 → g j y₂ ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y₁ - y₂)) →
      (∀ x : SpacetimeN (n + 2),
        F_ab.1 x = f_left (x 0) * f_right (x 1) * ∏ j : Fin n, g j (x j.succ.succ)) →
      (∀ y : SpacetimeN n, F_spec.1 y = ∏ j : Fin n, g j (y j)) →
      (∀ y : SpacetimeN (n + 1),
        F_center.1 y = f_left (y 0 + (1 / 2 : ℝ) • z) * ∏ j : Fin n, g j (y j.succ)) →
      ‖S_mix (n + 2) (Fin.cons (embedTag4D a) (Fin.cons (embedTag4D b) γs)) F_ab -
        (cid_G a b z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
            S_mix n γs F_spec +
          ∑ k_idx : Fin K, wilsonC a b K k_idx z * (∫ v : Spacetime4, f_right v) *
            S_mix (n + 1) (Fin.cons (opeBasis a b K k_idx) γs) F_center)‖ ≤
        remConst a b K n γs x₀ δ_spec g *
          ((∫ u : Spacetime4, ‖f_left u‖) * (∫ v : Spacetime4, ‖f_right v‖)) *
            (euclidNorm4 z) ^ (E_ope.M K)) := by
  have hshell_supp : ∀ (n : ℕ) (x₀ z : Spacetime4) (δ_spec ρ : ℝ)
      (f_left f_right : SchwartzMap Spacetime4 ℂ)
      (g : Fin n → SchwartzMap Spacetime4 ℂ)
      (F_ab : SchwartzMap (SpacetimeN (n + 2)) ℂ),
      0 < δ_spec → 0 < euclidNorm4 z → euclidNorm4 z ≤ δ_spec / 2 →
      0 < ρ → 4 * ρ ≤ euclidNorm4 z →
      (∀ u : Spacetime4, f_left u ≠ 0 →
        euclidNormSq4 (u - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
      (∀ v : Spacetime4, f_right v ≠ 0 →
        euclidNormSq4 (v - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
      (∀ (j : Fin n) (y : Spacetime4), g j y ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y - x₀)) →
      (∀ (i j : Fin n), i ≠ j → ∀ y₁ y₂ : Spacetime4,
        g i y₁ ≠ 0 → g j y₂ ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y₁ - y₂)) →
      (∀ x : SpacetimeN (n + 2),
        F_ab x = f_left (x 0) * f_right (x 1) * ∏ j : Fin n, g j (x j.succ.succ)) →
      ∀ x : SpacetimeN (n + 2), F_ab x ≠ 0 →
        x ∈ offDiagShell4D (n + 2) (euclidNorm4 z / 2) := by
    intro n x₀ z δ_spec ρ f_left f_right g F_ab
      hδ_pos hz_pos hz_le hρ_pos h4ρ hfl hfr hg_ctr hg_sep hFab x hx p q hpq
    rw [hFab x] at hx
    have hfl_ne : f_left (x 0) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
    have hfr_ne : f_right (x 1) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
    have hprod_ne : (∏ j : Fin n, g j (x j.succ.succ)) ≠ 0 := right_ne_zero_of_mul hx
    have hg_ne : ∀ j : Fin n, g j (x j.succ.succ) ≠ 0 := fun j h0 ↦
      hprod_ne (Finset.prod_eq_zero (Finset.mem_univ j) h0)
    have hd0 : euclidNorm4 (x 0 - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ :=
      Real.sqrt_le_iff.mpr ⟨hρ_pos.le, hfl (x 0) hfl_ne⟩
    have hd1 : euclidNorm4 (x 1 - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ :=
      Real.sqrt_le_iff.mpr ⟨hρ_pos.le, hfr (x 1) hfr_ne⟩
    have hd0_x0 : euclidNorm4 (x 0 - x₀) ≤ (3 / 4 : ℝ) * euclidNorm4 z := by
      have hdec : x 0 - x₀ = (x 0 - (x₀ + (1 / 2 : ℝ) • z)) + (1 / 2 : ℝ) • z := by abel
      have htri := euclidNorm4_triangle (x 0 - (x₀ + (1 / 2 : ℝ) • z)) ((1 / 2 : ℝ) • z)
      rw [← hdec, euclidNorm4_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
      linarith
    have hd1_x0 : euclidNorm4 (x 1 - x₀) ≤ (3 / 4 : ℝ) * euclidNorm4 z := by
      have hdec : x 1 - x₀ = (x 1 - (x₀ - (1 / 2 : ℝ) • z)) + -((1 / 2 : ℝ) • z) := by
        ext μ; simp [Pi.smul_apply]; ring
      have htri := euclidNorm4_triangle (x 1 - (x₀ - (1 / 2 : ℝ) • z)) (-((1 / 2 : ℝ) • z))
      rw [← hdec, euclidNorm4_neg, euclidNorm4_smul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
      linarith
    have hge_norm : ∀ {u : Spacetime4}, euclidNorm4 z / 2 ≤ euclidNorm4 u →
        (euclidNorm4 z / 2) ^ 2 ≤ euclidNormSq4 u := by
      intro u hu
      have hnn : 0 ≤ euclidNormSq4 u := by rw [euclidNormSq4_eq]; positivity
      have hsq := pow_le_pow_left₀ (by positivity) hu 2
      unfold euclidNorm4 at hsq
      rwa [Real.sq_sqrt hnn] at hsq
    have h01 : euclidNorm4 z / 2 ≤ euclidNorm4 (x 0 - x 1) := by
      let d₀ : Spacetime4 := x 0 - (x₀ + (1 / 2 : ℝ) • z)
      let d₁ : Spacetime4 := x 1 - (x₀ - (1 / 2 : ℝ) • z)
      have hdec : z = (x 0 - x 1) + (-d₀ + d₁) := by
        ext μ; simp [d₀, d₁, Pi.smul_apply]; ring
      have htri1 := euclidNorm4_triangle (x 0 - x 1) (-d₀ + d₁)
      have htri2 := euclidNorm4_triangle (-d₀) d₁
      rw [← hdec] at htri1
      rw [euclidNorm4_neg] at htri2
      linarith [htri1, htri2, hd0, hd1, h4ρ]
    have h0j : ∀ j : Fin n, euclidNorm4 z / 2 ≤ euclidNorm4 (x j.succ.succ - x 0) := by
      intro j
      have hgj : δ_spec ≤ euclidNorm4 (x j.succ.succ - x₀) :=
        (Real.le_sqrt hδ_pos.le (by rw [euclidNormSq4_eq]; positivity)).mpr
          (hg_ctr j _ (hg_ne j))
      have hdec : x j.succ.succ - x₀ = (x j.succ.succ - x 0) + (x 0 - x₀) := by abel
      have htri := euclidNorm4_triangle (x j.succ.succ - x 0) (x 0 - x₀)
      rw [← hdec] at htri
      linarith
    have h1j : ∀ j : Fin n, euclidNorm4 z / 2 ≤ euclidNorm4 (x j.succ.succ - x 1) := by
      intro j
      have hgj : δ_spec ≤ euclidNorm4 (x j.succ.succ - x₀) :=
        (Real.le_sqrt hδ_pos.le (by rw [euclidNormSq4_eq]; positivity)).mpr
          (hg_ctr j _ (hg_ne j))
      have hdec : x j.succ.succ - x₀ = (x j.succ.succ - x 1) + (x 1 - x₀) := by abel
      have htri := euclidNorm4_triangle (x j.succ.succ - x 1) (x 1 - x₀)
      rw [← hdec] at htri
      linarith
    revert q hpq
    refine Fin.cases ?_ (fun p' ↦ Fin.cases ?_ (fun i ↦ ?_) p') p
    · intro q
      refine Fin.cases (fun h ↦ (h rfl).elim) (fun q' ↦ Fin.cases ?_ (fun j _ ↦ ?_) q') q
      · intro _; exact hge_norm h01
      · have hsym : x 0 - x j.succ.succ = -(x j.succ.succ - x 0) := by abel
        exact hge_norm (by rw [hsym, euclidNorm4_neg]; exact h0j j)
    · intro q
      have hs0 : (Fin.succ (0 : Fin (n + 1)) : Fin (n + 2)) = 1 := rfl
      refine Fin.cases ?_ (fun q' ↦ Fin.cases (fun h ↦ (h rfl).elim) (fun j _ ↦ ?_) q') q
      · intro _
        have hsym : x 1 - x 0 = -(x 0 - x 1) := by abel
        exact hge_norm (by rw [hs0, hsym, euclidNorm4_neg]; exact h01)
      · have hsym : x 1 - x j.succ.succ = -(x j.succ.succ - x 1) := by abel
        exact hge_norm (by rw [hs0, hsym, euclidNorm4_neg]; exact h1j j)
    · intro q
      refine Fin.cases ?_ (fun q' ↦ Fin.cases ?_ (fun j hij ↦ ?_) q') q
      · intro _; exact hge_norm (h0j i)
      · intro _; exact hge_norm (h1j i)
      · have hij' : i ≠ j := fun h ↦ hij (by rw [h])
        have hsep_ij := hg_sep i j hij' _ _ (hg_ne i) (hg_ne j)
        exact (pow_le_pow_left₀ (by positivity) (by linarith) 2).trans hsep_ij
  have hcov_rad : ∀ (c_AF_sc r : ℝ),
      ((killingAmplitudeRatio F_sc L : ℝ) ^ 2 : ℝ) * twoPointRadialAF c_AF_sc r =
        twoPointRadialAF ((killingAmplitudeRatio F_sc L) ^ 2 * c_AF_sc) r := by
    intro c_AF_sc r
    unfold twoPointRadialAF
    ring
  refine ⟨hshell_supp, hcov_rad, ?_⟩
  intro a b K n γs x₀ z δ_spec ρ f_left f_right g F_ab F_spec F_center
    hδ_pos hz_pos hz_le hρ_pos h4ρ hρ_pow hfl hfr hg_ctr hg_sep hFab hFsp hFctr
  obtain ⟨e_ope, he_zero, hev_ope⟩ := hOPE_lat_sc a b K n γs x₀ z δ_spec ρ
    f_left f_right g F_ab F_spec F_center
    hδ_pos hz_pos hz_le hρ_pos h4ρ hρ_pow hfl hfr hg_ctr hg_sep hFab hFsp hFctr
  let α_ab : Fin (n + 2) → FullChannelIdx4D :=
    Fin.cons (embedTag4D a) (Fin.cons (embedTag4D b) γs)
  let α_ctr : Fin K → Fin (n + 1) → FullChannelIdx4D := fun k_idx ↦
    Fin.cons (opeBasis a b K k_idx) γs
  have hconv_sc : ∀ {r : ℕ} (βs : Fin r → FullChannelIdx4D) (H_s : OffDiagSchwartzSubmodule r),
      Tendsto (fun m_idx : ℕ ↦
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx)) (a_lat m_idx) r
          (fun i ↦ φ_sc (βs i) m_idx) H_s.1)
        atTop (𝓝 (S_mix r βs H_s)) := by
    intro r βs H_s
    have h := (hLat_mix r βs H_s).sub (hmixed_schwinger_diff r βs H_s)
    rw [sub_zero] at h
    exact h.congr fun m_idx ↦ by ring
  have hLHS_norm : Tendsto (fun m_idx : ℕ ↦
      ‖latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx)) (a_lat m_idx)
          (n + 2) (fun i ↦ φ_sc (α_ab i) m_idx) F_ab.1 -
        (cid_G a b z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
            latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx))
              (a_lat m_idx) n (fun i ↦ φ_sc (γs i) m_idx) F_spec.1 +
          ∑ k_idx : Fin K, wilsonC a b K k_idx z * (∫ v : Spacetime4, f_right v) *
            latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m_idx) (cube4 (N_lat m_idx))
              (a_lat m_idx) (n + 1) (fun i ↦ φ_sc (α_ctr k_idx i) m_idx) F_center.1)‖)
      atTop
      (𝓝 ‖S_mix (n + 2) α_ab F_ab -
        (cid_G a b z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
            S_mix n γs F_spec +
          ∑ k_idx : Fin K, wilsonC a b K k_idx z * (∫ v : Spacetime4, f_right v) *
            S_mix (n + 1) (α_ctr k_idx) F_center)‖) := by
    refine Tendsto.norm (Tendsto.sub (hconv_sc α_ab F_ab) (Tendsto.add ?_ ?_))
    · exact (hconv_sc γs F_spec).const_mul _
    · exact tendsto_finsetSum Finset.univ fun k_idx _ ↦
        (hconv_sc (α_ctr k_idx) F_center).const_mul _
  let B_rem : ℝ := remConst a b K n γs x₀ δ_spec g *
    ((∫ u : Spacetime4, ‖f_left u‖) * (∫ v : Spacetime4, ‖f_right v‖)) *
      (euclidNorm4 z) ^ (E_ope.M K)
  have hRHS_lim : Tendsto (fun m_idx : ℕ ↦ B_rem + e_ope m_idx) atTop (𝓝 B_rem) := by
    have h := (tendsto_const_nhds (x := B_rem)).add he_zero
    rwa [add_zero] at h
  exact le_of_tendsto_of_tendsto hLHS_norm hRHS_lim hev_ope

/-! ## Section 5 (`MCLU5`): Master Layer-3B Subsequence, Parametric `c_AF` `JW-2`, and
Synthesis Weld -/

/-- **`MCLU5a` (`layer3B_multichannel_subseq_and_parametric_jw2`):**
    Refines any scalar convergent subsequence `ν₀` along `(twoLoopTorusSide M₁ K, twoLoopSpacing
    ℓ_conf M₁, twoLoopBetaSchedule G L β_cross δβ)` via `MCD2a` (`R_aux := F_faith.rep`) to a
    strictly increasing subsequence `ν' = ν₀ ∘ μ` on which:
    1. All multi-channel `latticeMixedSchwinger` distributions converge simultaneously to `S_mix`,
       preserving quarter-box `hM_shell`;
    2. Off-diagonal (`4 * δ ≤ r`) parametric `twoPointRadialAF c_AF` short-distance AF transfers
       to `ν'` for any `0 < c_AF` (in particular `cAFCube`), constructing both
       `GroundedYangMills4D G L` and `ShortDistanceAsymptoticFreedomClause4D G L core` (`JW-2`). -/
theorem layer3B_multichannel_subseq_and_parametric_jw2
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {ν₀ : ℕ → ℕ} (hν₀ : StrictMono ν₀)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (hconv_G : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
          (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
          (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
            (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
            (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) n F_s.1)
        atTop (𝓝 (S n F_s)))
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    {C_OS : ℝ} {q_OS : ℕ} (hEuclid : EuclideanFields S C_OS q_OS)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ)
    (hSchw1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x))
    (hUrs : ∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0)
    {c_AF : ℝ} (hc_AF : 0 < c_AF)
    (hLat_af_ν₀ : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
              (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
              (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
                (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
                (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε)
    (renorm : CurvatureRenormTower4D)
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ k : ℕ in atTop,
        ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n
            ((twoLoopTorusSide M₁ K (ν₀ k) : ℝ) * twoLoopSpacing ℓ_conf M₁ (ν₀ k) / 4) →
          |latticeMixedSiteCorr L.carrier.wilsonPlaq
            (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
            (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
            (twoLoopSpacing ℓ_conf M₁ (ν₀ k)) n
            (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep
              (fun j ↦ twoLoopTorusSide M₁ K (ν₀ j))
              (fun j ↦ rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ j))
                (twoLoopBetaSchedule G L β_cross δβ (ν₀ j))
                (cube4 (twoLoopTorusSide M₁ K (ν₀ j)))) renorm (αs i) k) y| ≤
            M_shell n αs δ) :
    let Λ_YM := transmutedLambdaYM G L ℓ_conf M₁ β_cross
    0 < Λ_YM ∧
    ∃ (μ : ℕ → ℕ), StrictMono μ ∧
      let ν' := fun k : ℕ ↦ ν₀ (μ k)
      let N'_lat := fun k : ℕ ↦ twoLoopTorusSide M₁ K (ν' k)
      let a'_lat := fun k : ℕ ↦ twoLoopSpacing ℓ_conf M₁ (ν' k)
      let β'_lat := fun k : ℕ ↦ twoLoopBetaSchedule G L β_cross δβ (ν' k)
      let Z'_lat := fun k : ℕ ↦ canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁)
        (ν' k)
      let φ'_lat : ∀ k : ℕ, Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ :=
        fun k ↦ rescaledCubeField L.carrier (Z'_lat k) (β'_lat k) (cube4 (N'_lat k))
      let renorm' := subseqRenormTower4D renorm μ
      StrictMono ν' ∧
      (∀ k : ℕ, 0 < N'_lat k) ∧
      (∀ k : ℕ, Even (N'_lat k)) ∧
      (∀ k : ℕ, 0 < a'_lat k) ∧
      Tendsto a'_lat atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (N'_lat k : ℝ) * a'_lat k) atTop atTop ∧
      (∀ k : ℕ, 0 < β'_lat k) ∧
      Tendsto β'_lat atTop atTop ∧
      (∃ (base : GroundedYangMills4D G L),
        base.N_lat = N'_lat ∧
        base.a_lat = a'_lat ∧
        base.β_lat = β'_lat ∧
        HEq base.φ_lat φ'_lat ∧
        Nonempty (ShortDistanceAsymptoticFreedomClause4D G L base.toGroundedYangMills4DCore)) ∧
      ∃ S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ,
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
          Tendsto (fun k : ℕ ↦
            latticeMixedSchwinger L.carrier.wilsonPlaq (β'_lat k) (cube4 (N'_lat k)) (a'_lat k) n
              (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_lat renorm' (αs i) k)
              F_s.1)
            atTop (𝓝 (S_mix n αs F_s))) ∧
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
          ∀ᶠ k : ℕ in atTop,
            ∀ y ∈ offDiagShell4D n δ,
              y ∈ ballN n ((N'_lat k : ℝ) * a'_lat k / 4) →
              |latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_lat k) (cube4 (N'_lat k)) (a'_lat k) n
                (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_lat renorm' (αs i) k)
                y| ≤ M_shell n αs δ) ∧
        (∀ n : ℕ, S_mix n (fun _ ↦ embedTag4D .scalar0pp) = S n) ∧
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (a : Spacetime4)
          (F_s : OffDiagSchwartzSubmodule n),
          S_mix n αs (offDiagShiftN n a F_s) = S_mix n αs F_s) ∧
        (∀ (αs : Fin 0 → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule 0),
          S_mix 0 αs F_s = F_s.1 0) ∧
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
          ∀ F_s : OffDiagSchwartzSubmodule n,
            (∀ x : SpacetimeN n, F_s.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
            ‖S_mix n αs F_s‖ ≤ max 0 (M_shell n αs δ) * ∫ x : SpacetimeN n, ‖F_s.1 x‖) := by
  obtain ⟨hΛ_pos, μ, hμ, hν', hN_pos, hN_even, ha_pos, ha_zero, hIR, hβ_pos, hβ_top,
    hgauge, hshift, hr_zero, hloc, hcont, h2loop, _h1loop, hLat_scal,
    ⟨S_mix, hLat_mix, hS_scal, hS_shift, hS_zero, hS_shell⟩⟩ :=
    exists_cantor_mixed_limit_along_twoLoop_subseq L F_faith.rep hℓ hβc hδ_lo hδ_zero K hK_top
      hν₀ S hconv_G renorm M_shell hM_shell
  let ν' := fun k : ℕ ↦ ν₀ (μ k)
  let N'_lat := fun k : ℕ ↦ twoLoopTorusSide M₁ K (ν' k)
  let a'_lat := fun k : ℕ ↦ twoLoopSpacing ℓ_conf M₁ (ν' k)
  let β'_lat := fun k : ℕ ↦ twoLoopBetaSchedule G L β_cross δβ (ν' k)
  let Z'_lat := fun k : ℕ ↦ canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν' k)
  let φ'_lat : ∀ k : ℕ, Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ :=
    fun k ↦ rescaledCubeField L.carrier (Z'_lat k) (β'_lat k) (cube4 (N'_lat k))
  let renorm' := subseqRenormTower4D renorm μ
  have hLat_af_ν' : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        have : NeZero (N'_lat k) := ⟨(hN_pos k).ne'⟩
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq (β'_lat k) (cube4 (N'_lat k)) (a'_lat k) (φ'_lat k) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε := by
    intro ε hε
    obtain ⟨r₀, hr₀, haf⟩ := hLat_af_ν₀ ε hε
    refine ⟨r₀, hr₀, fun r hr0 hr_le {δ} hδ h4δ ↦ ?_⟩
    exact hμ.tendsto_atTop.eventually (haf r hr0 hr_le hδ h4δ)
  let core := groundedCore_of_offDiagLimit N'_lat hN_pos a'_lat ha_pos ha_zero
    hIR β'_lat hβ_pos hβ_top φ'_lat hgauge hshift (fun _ ↦ 1) hr_zero hloc hcont
    S hLat_scal hC₀ hlaws ho4 hreal hEuclid hgap
  let jw2 := shortDistanceAF_of_offDiag_lattice_siteCorr_radialAF L N'_lat hN_pos a'_lat ha_pos
    ha_zero hIR β'_lat hβ_pos hβ_top φ'_lat hgauge hshift (fun _ ↦ 1) hr_zero hloc hcont
    S hLat_scal hC₀ hlaws ho4 hreal hEuclid hgap hSchw1_zero hΛ_pos hc_AF h2loop hLat_af_ν'
  let base : GroundedYangMills4D G L :=
    { core with
      hPos_variance := hEuclid.2.2.2.2.2.2.2
      hExcited_nonempty := onePoint_laplace_schwartz_excited hC₀ hlaws ho4 hreal
        hEuclid.2.2.2.2.2.2.2
      hUrsell4_ne_zero := hUrs }
  have hobs_subseq : ∀ (α : FullChannelIdx4D) (k : ℕ),
      latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_lat renorm' α k =
        latticeChannelObs4D L.carrier F_faith.rep
          (fun j ↦ twoLoopTorusSide M₁ K (ν₀ j))
          (fun j ↦ rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ j))
            (twoLoopBetaSchedule G L β_cross δβ (ν₀ j))
            (cube4 (twoLoopTorusSide M₁ K (ν₀ j)))) renorm α (μ k) := by
    intro α k
    rcases α with t | w | p | p
    · cases t <;> rfl
    · rfl
    · rfl
    · rfl
  have hM_shell_ν' : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ k : ℕ in atTop,
        ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((N'_lat k : ℝ) * a'_lat k / 4) →
          |latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_lat k) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_lat renorm' (αs i) k)
            y| ≤ M_shell n αs δ := by
    intro n αs δ hδ
    filter_upwards [hμ.tendsto_atTop.eventually (hM_shell n αs hδ)] with k hk y hy_sh hy_bl
    have hfun : (fun i : Fin n ↦
        latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_lat renorm' (αs i) k) =
        fun i ↦ latticeChannelObs4D L.carrier F_faith.rep
          (fun j ↦ twoLoopTorusSide M₁ K (ν₀ j))
          (fun j ↦ rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ j))
            (twoLoopBetaSchedule G L β_cross δβ (ν₀ j))
            (cube4 (twoLoopTorusSide M₁ K (ν₀ j)))) renorm (αs i) (μ k) :=
      funext fun i ↦ hobs_subseq (αs i) k
    rw [hfun]
    exact hk y hy_sh hy_bl
  exact ⟨hΛ_pos, μ, hμ, hν', hN_pos, hN_even, ha_pos, ha_zero, hIR, hβ_pos, hβ_top,
    ⟨base, rfl, rfl, rfl, HEq.rfl, ⟨jw2⟩⟩,
    ⟨S_mix, hLat_mix, hM_shell_ν', hS_scal, hS_shift, hS_zero, hS_shell⟩⟩

open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
  Aperanton.GroundedYangMillsSimplyConnected4D in
/-- **`MCLU5b` (`layer3B_clayComplete_of_multichannel_uv_and_glaser_bridge`):**
    Master Layer-3B synthesis theorem welding parametric `c_AF` (`4 * δ ≤ r`) `JW-2`
    (`twoPointRadialAF c_AF`), `reconstruct_jw1_and_cp10_with_wickPhase` (general unitary
    `wickPhase_inr`, compatible with `canonicalWickPhaseInr θ_sign`), unconditional
    `excited_scalar0pp_of_pos_variance`, unconditional `parity_orthog_of_lattice_reflAxis3_and_so3`,
    unconditional `wightman_stress_symm_of_lattice_origin`,
    `curvQuad_channelState_symmetries_of_renorm`, `quantum_trace_anomaly_of_renorm`,
    `stress00_nonzero_of_trace_anomaly`, `faithfulGaugeCarrier_finrank_lieAlg_eq_carrierRange`, and
    polymorphic Reeh–Schlieder `mk_jw3_rs` (`buildConservedStressTensorClause4D_reehSchlieder` with
    compact-support `hLocal_noether` and ZERO `hWeak_plateau` hypothesis) to inhabit both
    `ClayCompleteYangMills4D G L` and `ClayCompleteFaithfulYangMills4D G F_faith`. -/
theorem layer3B_clayComplete_of_multichannel_uv_and_glaser_bridge
    {E_ope : OPERemainderExponent4D}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {ν : ℕ → ℕ} (hν : StrictMono ν)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (hconv_G : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ (ν k))
          (cube4 (twoLoopTorusSide M₀ K (ν k)))
          (twoLoopSpacing ℓ_conf M₀ (ν k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k))
            (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₀ K (ν k)))) n F_s.1)
        atTop (𝓝 (S n F_s)))
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    {C_OS : ℝ} {q_OS : ℕ} (hEuclid : EuclideanFields S C_OS q_OS)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ)
    (hSchw1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x))
    (hUrs : ∃ T₀ : SeparatedTestQuadruple4D, ursellCumulant4 S T₀ ≠ 0)
    {c_AF : ℝ} (hc_AF : 0 < c_AF)
    (hLat_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq
            (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₀ K (ν k)))
            (twoLoopSpacing ℓ_conf M₀ (ν k))
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k))
              (twoLoopBetaSchedule G L β_cross δβ (ν k))
              (cube4 (twoLoopTorusSide M₀ K (ν k)))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε)
    (renorm : CurvatureRenormTower4D)
    (hc_sub_zero : ∀ k : ℕ, renorm.c_trace_sub k = 0)
    {z_tr : ℝ} (hz_tr_ne : z_tr ≠ 0)
    (hZ_tr_lim : Tendsto renorm.Z_trace_mix atTop (𝓝 z_tr))
    (hZ_curv_symm : ∀ (i j k l : Fin 4) (k_idx : ℕ),
      renorm.Z_curvQuad j i k l k_idx = renorm.Z_curvQuad i j k l k_idx ∧
      renorm.Z_curvQuad i j l k k_idx = renorm.Z_curvQuad i j k l k_idx ∧
      renorm.Z_curvQuad k l i j k_idx = renorm.Z_curvQuad i j k l k_idx)
    (hMix_zero : ∀ i j k l k_idx a b c d', renorm.curvQuadMix i j k l k_idx a b c d' = 0)
    (hTr_zero : ∀ i j k l k_idx, renorm.c_curvQuad_trace i j k l k_idx = 0)
    (hSub_zero : ∀ i j k l k_idx, renorm.c_curvQuad_sub i j k l k_idx = 0)
    (wickPhase_inr : DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D → ℂ)
    (hWickPhase_inr_norm : ∀ s, ‖wickPhase_inr s‖ = 1)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ (ν k))
          (cube4 (twoLoopTorusSide M₀ K (ν k)))
          (twoLoopSpacing ℓ_conf M₀ (ν k)) n
          (fun r ↦ latticeChannelObs4D L.carrier F_faith.rep
            (fun j ↦ twoLoopTorusSide M₀ K (ν j))
            (fun j ↦ rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν j))
              (twoLoopBetaSchedule G L β_cross δβ (ν j))
              (cube4 (twoLoopTorusSide M₀ K (ν j)))) renorm (αs r) k) F_s.1)
        atTop (𝓝 (S_mix n αs F_s)))
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ k : ℕ in atTop,
        ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((twoLoopTorusSide M₀ K (ν k) : ℝ) *
              twoLoopSpacing ℓ_conf M₀ (ν k) / 4) →
          |latticeMixedSiteCorr L.carrier.wilsonPlaq
            (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₀ K (ν k)))
            (twoLoopSpacing ℓ_conf M₀ (ν k)) n
            (fun r ↦ latticeChannelObs4D L.carrier F_faith.rep
              (fun j ↦ twoLoopTorusSide M₀ K (ν j))
              (fun j ↦ rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν j))
                (twoLoopBetaSchedule G L β_cross δβ (ν j))
                (cube4 (twoLoopTorusSide M₀ K (ν j)))) renorm (αs r) k) y| ≤
            M_shell n αs δ)
    (hSO3_sp : ∀ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (F_s : OffDiagSchwartzSubmodule 2),
      S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp]
        (offDiagO4N 2 (blockSO3Orthogonal R) F_s) =
      S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp] F_s)
    (tubeFn_mixed : ∀ m : ℕ, (Fin (m + 1) → FullChannelIdx4D) → (Fin m → Fin 4 → ℂ) → ℂ)
    (hTube_mixed_holo_on : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      DifferentiableOn ℂ (tubeFn_mixed m αs) (ForwardTubeSet m))
    (hTube_mixed_poly : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      HasBoundedImTubePolyBound m (tubeFn_mixed m αs))
    (hTube_scalar_eq : ∀ m : ℕ,
      tubeFn_mixed m (fun _ ↦ embedTag4D .scalar0pp) = tubeKernel hC₀ hlaws ho4 hreal m)
    (hTube_mixed_schwinger_bridge : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), F_s.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∏ i : Fin (m + 1), fullWickPhase4D wickPhase_inr (αs i)) * S_mix (m + 1) αs F_s =
        ∫ x : SpacetimeN (m + 1), F_s.1 x * tubeFn_mixed m αs (wickDiff m x))
    (hLocality_mixed : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
      (i : Fin n) (hi : i.1 + 1 < n) (F_s : SchwartzMap (SpacetimeN n) ℂ),
      (∀ x : SpacetimeN n, F_s x ≠ 0 → minkowskiSq4 (x i - x ⟨i.1 + 1, hi⟩) < 0) →
      boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly n
          (αs ∘ Equiv.swap i ⟨i.1 + 1, hi⟩)
          (schwartzPermN n (Equiv.swap i ⟨i.1 + 1, hi⟩) F_s) =
        boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly n αs F_s)
    (hPseudo_so4 : ∀ (m : ℕ) (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (x : SpacetimeN (m + 1)),
      (∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∀ j : Fin m, 0 < (o4EquivN (m + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.succ 0 -
          (o4EquivN (m + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.castSucc 0) →
      tubeFn_mixed m (fun _ ↦ embedTag4D .pseudoscalar0mp)
          (wickDiff m (o4EquivN (m + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x)) =
        tubeFn_mixed m (fun _ ↦ embedTag4D .pseudoscalar0mp) (wickDiff m x))
    (hStress_so4 : ∀ (n : ℕ) (γs : Fin n → FullChannelIdx4D),
      (∀ r : Fin n, γs r = embedTag4D .scalar0pp ∨ γs r = embedTag4D .pseudoscalar0mp) →
      ∀ (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (x : SpacetimeN (n + 1)),
        (∀ j : Fin n, 0 < x j.succ 0 - x j.castSucc 0) →
        (∀ j : Fin n, 0 < (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.succ 0 -
            (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.castSucc 0) →
        ∀ μ ν_idx : Fin 4,
          tubeFn_mixed n (Fin.cons (embedTag4D (.stress2pp μ ν_idx)) γs)
              (wickDiff n (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x)) =
            ∑ p : Fin 4 × Fin 4,
              wickConjMat2 (embedSO4Real R) p (μ, ν_idx) *
                tubeFn_mixed n (Fin.cons (embedTag4D (.stress2pp p.1 p.2)) γs) (wickDiff n x))
    (hCurv_so4 : ∀ (n : ℕ) (γs : Fin n → FullChannelIdx4D),
      (∀ r : Fin n, γs r = embedTag4D .scalar0pp ∨ γs r = embedTag4D .pseudoscalar0mp) →
      ∀ (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (x : SpacetimeN (n + 1)),
        (∀ j : Fin n, 0 < x j.succ 0 - x j.castSucc 0) →
        (∀ j : Fin n, 0 < (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.succ 0 -
            (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.castSucc 0) →
        ∀ i j k l : Fin 4,
          tubeFn_mixed n (Fin.cons (embedTag4D (.curvQuad i j k l)) γs)
              (wickDiff n (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x)) =
            ∑ p : Fin 4 × Fin 4 × Fin 4 × Fin 4,
              wickConjMat4 (embedSO4Real R) p (i, j, k, l) *
                tubeFn_mixed n
                  (Fin.cons (embedTag4D (.curvQuad p.1 p.2.1 p.2.2.1 p.2.2.2)) γs)
                  (wickDiff n x))
    (hpos_W : MCBorchersPosDef
      (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly))
    (L_alg : ProperOrthochronousLorentz4 →
      (MCBorchersAlg FullChannelIdx4D →ₗ[ℂ] MCBorchersAlg FullChannelIdx4D))
    (hL_one : L_alg 1 = LinearMap.id)
    (hL_mul : ∀ Λ₁ Λ₂ : ProperOrthochronousLorentz4,
      L_alg (Λ₁ * Λ₂) = (L_alg Λ₁).comp (L_alg Λ₂))
    (hL_vac : ∀ Λ : ProperOrthochronousLorentz4,
      L_alg Λ (DFinsupp.single ⟨0, Fin.elim0⟩ vacTest0) =
        DFinsupp.single ⟨0, Fin.elim0⟩ vacTest0)
    (hL_shift : ∀ (Λ : ProperOrthochronousLorentz4) (a : Spacetime4)
      (φ : MCBorchersAlg FullChannelIdx4D),
      L_alg Λ (mcBorchersShift a φ) = mcBorchersShift (Matrix.mulVec Λ.mat a) (L_alg Λ φ))
    (hL_form : ∀ (Λ : ProperOrthochronousLorentz4) (φ ψ : MCBorchersAlg FullChannelIdx4D),
      mcBorchersForm (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly)
          (L_alg Λ φ) (L_alg Λ ψ) =
        mcBorchersForm (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly)
          φ ψ)
    (hL_scalar : ∀ (Λ : ProperOrthochronousLorentz4) (n : ℕ) (F_s : SchwartzMap (SpacetimeN n) ℂ),
      L_alg Λ (DFinsupp.single ⟨n, fun _ ↦ embedTag4D .scalar0pp⟩ F_s) =
        DFinsupp.single ⟨n, fun _ ↦ embedTag4D .scalar0pp⟩ (schwartzLorentzN n Λ⁻¹ F_s))
    {Δ_full : ℝ} (hΔ_full_pos : 0 < Δ_full) (hΔ_full_le : Δ_full ≤ Δ)
    {θ_sign : FullChannelIdx4D → ℝ} (hmc_os : MCOffDiagOSHyp S_mix θ_sign)
    (hgap_mc : Aperanton.W4Bridge.OSHasMassGap (mcOSData hmc_os) Δ_full)
    (J_os : mcSeparableHilbert
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W →ₗᵢ[ℂ]
      Aperanton.OSRealTime.OSHilbertC (mcOSData hmc_os))
    (hJ_vac : J_os (mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W) =
      Aperanton.OSRealTime.osVacuumC (mcOSData hmc_os))
    (hJ_time : ∀ (t : ℝ) (v : mcSeparableHilbert
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W),
      J_os (mcGNSPoincare
          (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly)
          hpos_W
          (boundaryDistOfTubeMixed_zero_and_shift tubeFn_mixed hTube_mixed_holo_on
              hTube_mixed_poly).2.2
          L_alg hL_form ⟨![t, 0, 0, 0], 1⟩ v) =
        Aperanton.OSRealTime.osRealTime (mcOSData hmc_os) (-t) (J_os v))
    (hExcited_curvQuad_weyl :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∃ (i j k l : Fin 4) (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D (.curvQuad i j k l)) f⟫_ℂ = 0 ∧
        ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
          ch (embedTag4D (.curvQuad i j k l)) f ≠
            c₀ • ch (embedTag4D .scalar0pp) f +
              c₁ • ch (embedTag4D .pseudoscalar0mp) f +
              ∑ μ : Fin 4, ∑ ν_idx : Fin 4, c₂ μ ν_idx • ch (embedTag4D (.stress2pp μ ν_idx)) f)
    (hExcited_pseudoscalar0mp :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D .pseudoscalar0mp) f⟫_ℂ = 0 ∧
        ch (embedTag4D .pseudoscalar0mp) f ≠ 0)
    (hExcited_stress01 :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D (.stress2pp 0 1)) f⟫_ℂ = 0 ∧
        ch (embedTag4D (.stress2pp 0 1)) f ≠ 0)
    (hPoly_excited :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          ⟪Ω_f, ch (embedPoly4D w) f⟫_ℂ = 0 ∧
          ch (embedPoly4D w) f ≠ 0)
    (q_norm : ℕ)
    (hLoopPoly_norm_upper :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∀ f : SchwartzMap Spacetime4 ℂ,
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
          ‖ch (embedLoopPoly4D p) f - ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ • Ω_f‖ ≤ 1)
    (hLoopPoly_norm_lower :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
          ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
          (1 / 2 : ℝ) ≤ ‖ch (embedLoopPoly4D p) f‖)
    (hDim_filtration_unbounded :
      let ch := mcGNSChannelState
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      let Ω_f := mcGNSVacuum
        (boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly) hpos_W
      ∀ D : ℕ,
        ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
          (f : Fin D → SchwartzMap Spacetime4 ℂ),
          (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
          (∀ i : Fin D, IsNontrivialClosedLoopPoly4D L.carrier.rep (p i)) ∧
          (∀ i : Fin D,
            D ≤ fullChanDim4D (embedPoly4D (w i)) ∧ D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
          (∀ i : Fin D, ⟪Ω_f, ch (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedLoopPoly4D (p i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i)) (f i)))
    (hW_div : ∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
      (ν_dir : Fin 4) (F_r : SchwartzMap (SpacetimeN r) ℂ) (f : SchwartzMap Spacetime4 ℂ)
      (G_fn : SchwartzMap (SpacetimeN s) ℂ),
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) *
        boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly (r + (s + 1))
          (Fin.append (fun k : Fin r ↦ αs (Fin.rev k))
            (Fin.cons (embedTag4D (.stress2pp μ ν_dir)) βs))
          (schwartzStarRevProd r (s + 1) F_r
            (schwartzCons (schwartzDirDerivCLM (basisVec4 μ) f) G_fn))) = 0)
    (hLocal_noether :
      let W := boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly
      let ms := mcGNSState W hpos_W
      ∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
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
            (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir) G_s)⟫_ℂ))
    (mk_jw3_rs :
      ∀ {core : GroundedYangMills4DCore G L}
        (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
        (_cp10 : ForwardTubeHolomorphyClause4D G L core jw1),
        (∀ f₁ : OffDiagSchwartzSubmodule 1, core.schwinger 1 f₁ = 0) →
        (∀ (n : ℕ) (ξ : Fin n → jw1.ChannelIdx) (i₀ : Fin n) (a b : Fin 4),
          jw1.wightman_mixed n (Function.update ξ i₀ (jw1.embedTag (.stress2pp a b))) =
            jw1.wightman_mixed n (Function.update ξ i₀ (jw1.embedTag (.stress2pp b a)))) →
        (∀ (r s : ℕ) (αs : Fin r → jw1.ChannelIdx) (βs : Fin s → jw1.ChannelIdx)
          (ν_dir : Fin 4) (F_r : SchwartzMap (SpacetimeN r) ℂ) (f : SchwartzMap Spacetime4 ℂ)
          (G_fn : SchwartzMap (SpacetimeN s) ℂ),
          (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) *
            jw1.wightman_mixed (r + (s + 1))
              (Fin.append (fun k : Fin r ↦ αs (Fin.rev k))
                (Fin.cons (jw1.embedTag (.stress2pp μ ν_dir)) βs))
              (schwartzStarRevProd r (s + 1) F_r
                (schwartzCons (schwartzDirDerivCLM (basisVec4 μ) f) G_fn))) = 0) →
        ∀ {c_trace_anom : ℝ}, c_trace_anom ≠ 0 →
        (∀ f : SchwartzMap Spacetime4 ℂ,
          (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
            jw1.channelState (jw1.embedTag (.stress2pp μ μ)) f) =
            (c_trace_anom : ℂ) • jw1.channelState (jw1.embedTag .scalar0pp) f) →
        (∃ f : SchwartzMap Spacetime4 ℂ,
          jw1.channelState (jw1.embedTag (.stress2pp 0 0)) f ≠ 0) →
        (∀ (r s : ℕ) (αs : Fin r → jw1.ChannelIdx) (βs : Fin s → jw1.ChannelIdx)
          {R₀ : ℝ} (hR₀ : 0 < R₀)
          (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
          (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
          (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
          (ν_dir : Fin 4),
          let φ_g := jw1.mixedState r αs (schwartzProdOfCpt r R₀ f hR₀ hf)
          let ψ_g := jw1.mixedState s βs (schwartzProdOfCpt s R₀ g hR₀ hg)
          Tendsto (fun R_idx : ℕ ↦
            ⟪φ_g, stressBorchersOp jw1 0 ν_dir (canonicalSpatialCutoffSeq R_idx)
              ⟨ψ_g, mixedState_mem_D_borchers jw1 s βs _⟩⟫_ℂ)
            atTop (𝓝 ⟪φ_g, P_borchers jw1 ν_dir ⟨ψ_g, mixedState_mem_D_borchers jw1 s βs _⟩⟫_ℂ)) →
        ConservedContinuumStressTensorClause4D G L core jw1)
    (r_base : ℝ) (hr_base_pos : 0 < r_base)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ)
    (hWilsonC_power_log_bound :
      ∀ (a b : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
        0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
        ‖wilsonC a b K_ord k z‖ ≤
          ampBound a b K_ord k *
            (euclidNorm4 z) ^
              ((fullChanDim4D (opeBasis a b K_ord k) : ℝ) -
                (fullChanDim4D (embedTag4D a) : ℝ) -
                (fullChanDim4D (embedTag4D b) : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k))
    (remConst : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → (Fin n → SchwartzMap Spacetime4 ℂ) → ℝ)
    (hOPE_remainder :
      ∀ (a b : CurvatureChannelTag4D) (K_ord n : ℕ) (γs : Fin n → FullChannelIdx4D)
        (x₀ z : Spacetime4) (δ_spec ρ : ℝ)
        (f_left f_right : SchwartzMap Spacetime4 ℂ)
        (g : Fin n → SchwartzMap Spacetime4 ℂ)
        (F_ab : OffDiagSchwartzSubmodule (n + 2))
        (F_spec : OffDiagSchwartzSubmodule n)
        (F_center : OffDiagSchwartzSubmodule (n + 1)),
        0 < δ_spec →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
        (∀ u : Spacetime4, f_left u ≠ 0 →
          euclidNormSq4 (u - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
        (∀ v : Spacetime4, f_right v ≠ 0 →
          euclidNormSq4 (v - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
        (∀ (j : Fin n) (y : Spacetime4), g j y ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y - x₀)) →
        (∀ (i j : Fin n), i ≠ j → ∀ y₁ y₂ : Spacetime4,
          g i y₁ ≠ 0 → g j y₂ ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y₁ - y₂)) →
        (∀ x : SpacetimeN (n + 2),
          F_ab.1 x = f_left (x 0) * f_right (x 1) * ∏ j : Fin n, g j (x j.succ.succ)) →
        (∀ y : SpacetimeN n, F_spec.1 y = ∏ j : Fin n, g j (y j)) →
        (∀ y : SpacetimeN (n + 1),
          F_center.1 y = f_left (y 0 + (1 / 2 : ℝ) • z) * ∏ j : Fin n, g j (y j.succ)) →
        let cid : Spacetime4 → ℂ :=
          if a = .scalar0pp ∧ b = .scalar0pp then
            fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
          else offScalarIdentityC a b
        ‖S_mix (n + 2) (Fin.cons (embedTag4D a) (Fin.cons (embedTag4D b) γs)) F_ab -
          (cid z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
              S_mix n γs F_spec +
            ∑ k : Fin K_ord, wilsonC a b K_ord k z * (∫ v : Spacetime4, f_right v) *
              S_mix (n + 1) (Fin.cons (opeBasis a b K_ord k) γs) F_center)‖ ≤
          remConst a b K_ord n γs x₀ δ_spec g *
            ((∫ u : Spacetime4, ‖f_left u‖) * (∫ v : Spacetime4, ‖f_right v‖)) *
              (euclidNorm4 z) ^ (E_ope.M K_ord)) :
    Nonempty (ClayCompleteYangMills4D G L) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) := by
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  let N_sub := fun k : ℕ ↦ twoLoopTorusSide M₀ K (ν k)
  let a_sub := fun k : ℕ ↦ twoLoopSpacing ℓ_conf M₀ (ν k)
  let β_sub := fun k : ℕ ↦ twoLoopBetaSchedule G L β_cross δβ (ν k)
  let Z_sub := fun k : ℕ ↦ canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k)
  let φ_sub : ∀ k : ℕ, Site4D (cube4 (N_sub k)) → (Link4D (cube4 (N_sub k)) → G) → ℝ :=
    fun k ↦ rescaledCubeField L.carrier (Z_sub k) (β_sub k) (cube4 (N_sub k))
  have hN_pos : ∀ k : ℕ, 0 < N_sub k := fun k ↦ twoLoopTorusSide_pos hM₀ K (ν k)
  have : ∀ k : ℕ, NeZero (N_sub k) := fun k ↦ ⟨(hN_pos k).ne'⟩
  have ha_pos : ∀ k : ℕ, 0 < a_sub k := fun k ↦ (twoLoopSpacing_properties hℓ hM₀).1 (ν k)
  have ha_zero : Tendsto a_sub atTop (𝓝 0) :=
    (twoLoopSpacing_properties hℓ hM₀).2.2.2.comp hν.tendsto_atTop
  have hIR : Tendsto (fun k : ℕ ↦ (N_sub k : ℝ) * a_sub k) atTop atTop :=
    (twoLoopTorusSide_physical_ir hℓ hM₀ hK_top).2.comp hν.tendsto_atTop
  have hβ_pos : ∀ k : ℕ, 0 < β_sub k :=
    fun k ↦ (twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo).2.1 (ν k)
  have hβ_top : Tendsto β_sub atTop atTop :=
    (twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo).2.2.comp hν.tendsto_atTop
  have hφ_gauge : ∀ (k : ℕ) (x : Site4D (cube4 (N_sub k)))
      (g : Site4D (cube4 (N_sub k)) → G) (U : Link4D (cube4 (N_sub k)) → G),
      φ_sub k x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ_sub k x U :=
    fun k x g U ↦ by
      unfold φ_sub rescaledCubeField aff
      rw [plaqCubeCellField_gauge_inv L.carrier]
  have hφ_shift : ∀ (k : ℕ) (x v : Site4D (cube4 (N_sub k))) (U : Link4D (cube4 (N_sub k)) → G),
      φ_sub k (x + v) (shiftConfig v U) = φ_sub k x U :=
    fun k ↦ cov_aff _ _ (plaqCubeCellField_shift L.carrier.wilsonPlaq)
  have hr_zero : Tendsto (fun k : ℕ ↦ ((1 : ℕ) : ℝ) * a_sub k) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ha_zero
  have hφ_loc : ∀ (k : ℕ) (x : Site4D (cube4 (N_sub k))) (U V : Link4D (cube4 (N_sub k)) → G),
      (∀ e : Link4D (cube4 (N_sub k)), SiteNear4D (cube4 (N_sub k)) 1 x e.1 → U e = V e) →
      φ_sub k x U = φ_sub k x V :=
    fun k x U V hUV ↦ by
      unfold φ_sub rescaledCubeField aff
      rw [plaqCubeCellField_local L.carrier.wilsonPlaq x U V hUV]
  have hφ_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N_sub k))), Continuous (φ_sub k x) :=
    fun k x ↦ cont_aff _ _
      (fun y ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq y) x
  have hΛ_pos := transmutedLambdaYM_pos G L hℓ hM₀ β_cross
  have hTwoLoop := (twoLoopBetaSchedule_subseq_asymptotics G L hℓ hM₀ β_cross hδ_zero hν).1
  let core := groundedCore_of_offDiagLimit N_sub hN_pos a_sub ha_pos ha_zero hIR
    β_sub hβ_pos hβ_top φ_sub hφ_gauge hφ_shift (fun _ ↦ 1) hr_zero hφ_loc hφ_cont
    S hconv_G hC₀ hlaws ho4 hreal hEuclid hgap
  let base : GroundedYangMills4D G L :=
    { core with
      hPos_variance := hEuclid.2.2.2.2.2.2.2
      hExcited_nonempty := onePoint_laplace_schwartz_excited hC₀ hlaws ho4 hreal
        hEuclid.2.2.2.2.2.2.2
      hUrsell4_ne_zero := hUrs }
  let jw2_af := shortDistanceAF_of_offDiag_lattice_siteCorr_radialAF L N_sub hN_pos a_sub ha_pos
    ha_zero hIR β_sub hβ_pos hβ_top φ_sub hφ_gauge hφ_shift (fun _ ↦ 1) hr_zero hφ_loc hφ_cont
    S hconv_G hC₀ hlaws ho4 hreal hEuclid hgap hSchw1_zero hΛ_pos hc_AF hTwoLoop hLat_af
  have hCurv := curvQuad_channelState_symmetries_of_renorm L.carrier F_faith.rep N_sub a_sub β_sub
    φ_sub renorm hZ_curv_symm hMix_zero hTr_zero hSub_zero wickPhase_inr hWickPhase_inr_norm
    S_mix hLat_mix tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly hTube_mixed_schwinger_bridge
    hpos_W
  have hExc0pp := excited_scalar0pp_of_pos_variance hC₀ hlaws ho4 hreal hEuclid hSchw1_zero
    tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly hTube_scalar_eq hpos_W
  have hPar := parity_orthog_of_lattice_reflAxis3_and_so3 L.carrier F_faith.rep N_sub a_sub β_sub
    Z_sub ha_pos renorm wickPhase_inr S_mix hLat_mix hSO3_sp tubeFn_mixed hTube_mixed_holo_on
    hTube_mixed_poly hTube_mixed_schwinger_bridge hpos_W
  have hAnom := quantum_trace_anomaly_of_renorm L.carrier F_faith.rep N_sub a_sub β_sub φ_sub
    hφ_cont renorm hc_sub_zero hz_tr_ne hZ_tr_lim wickPhase_inr S_mix hLat_mix tubeFn_mixed
    hTube_mixed_holo_on hTube_mixed_poly hTube_mixed_schwinger_bridge hpos_W
  let pair := reconstruct_jw1_and_cp10_with_wickPhase L N_sub hN_pos a_sub ha_pos ha_zero hIR
    β_sub hβ_pos hβ_top φ_sub hφ_gauge hφ_shift (fun _ ↦ 1) hr_zero hφ_loc hφ_cont
    S hconv_G hC₀ hlaws ho4 hreal hEuclid hgap F_faith.rep renorm wickPhase_inr hWickPhase_inr_norm
    S_mix hLat_mix M_shell hM_shell tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly
    hTube_scalar_eq hTube_mixed_schwinger_bridge hLocality_mixed hPseudo_so4 hStress_so4 hCurv_so4
    hpos_W L_alg hL_one hL_mul hL_vac hL_shift hL_form hL_scalar hΔ_full_pos hΔ_full_le
    hmc_os hgap_mc J_os hJ_vac hJ_time hCurv.1 hCurv.2.1 hCurv.2.2 hExcited_curvQuad_weyl
    hPar hExc0pp hExcited_pseudoscalar0mp hExcited_stress01 hPoly_excited q_norm
    hLoopPoly_norm_upper hLoopPoly_norm_lower hDim_filtration_unbounded
  have hW_symm := wightman_stress_symm_of_lattice_origin L.carrier F_faith.rep N_sub a_sub β_sub
    φ_sub renorm wickPhase_inr S_mix hLat_mix tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly
    hTube_mixed_schwinger_bridge
  have hStress00_nonzero : ∃ f : SchwartzMap Spacetime4 ℂ,
      pair.1.channelState (pair.1.embedTag (.stress2pp 0 0)) f ≠ 0 :=
    stress00_nonzero_of_trace_anomaly pair.1 hAnom.1 hAnom.2
  have hSchw1_core : ∀ f₁ : OffDiagSchwartzSubmodule 1, core.schwinger 1 f₁ = 0 :=
    fun f₁ ↦ (hSchw1_zero f₁).trans (zero_mul _)
  have hNoether_pair :
      ∀ (r s : ℕ) (αs : Fin r → pair.1.ChannelIdx) (βs : Fin s → pair.1.ChannelIdx)
        {R₀ : ℝ} (hR₀ : 0 < R₀)
        (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
        (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (ν_dir : Fin 4),
        let φ_g := pair.1.mixedState r αs (schwartzProdOfCpt r R₀ f hR₀ hf)
        let ψ_g := pair.1.mixedState s βs (schwartzProdOfCpt s R₀ g hR₀ hg)
        Tendsto (fun R_idx : ℕ ↦
          ⟪φ_g, stressBorchersOp pair.1 0 ν_dir (canonicalSpatialCutoffSeq R_idx)
            ⟨ψ_g, mixedState_mem_D_borchers pair.1 s βs _⟩⟫_ℂ)
          atTop
          (𝓝 ⟪φ_g, P_borchers pair.1 ν_dir
            ⟨ψ_g, mixedState_mem_D_borchers pair.1 s βs _⟩⟫_ℂ) := by
    intro r s αs βs R₀ hR₀ f g hf hg ν_dir
    dsimp only
    simp_rw [stressBorchersOp_apply_mixedState, P_borchers_apply_mixedState]
    exact hLocal_noether r s αs βs hR₀ f g hf hg ν_dir
  let jw3 := mk_jw3_rs pair.1 pair.2 hSchw1_core hW_symm hW_div hAnom.1 hAnom.2
    hStress00_nonzero hNoether_pair
  let jw4 := reconstruct_jw4_from_wilson_ope (base := base) (jw1 := pair.1) (jw2 := jw2_af)
    r_base hr_base_pos opeBasis offScalarIdentityC wilsonC logPower ampBound
    hWilsonC_power_log_bound remConst hOPE_remainder
  let Q : ClayCompleteYangMills4D G L :=
    { toGroundedYangMills4D := base
      jw1_local_poly := pair.1
      jw2_asymptotic_freedom := jw2_af
      jw3_stress_tensor := jw3
      jw4_wilson_ope := jw4
      cp10_tube_holo := pair.2 }
  have hLieDim := faithfulGaugeCarrier_finrank_lieAlg_eq_carrierRange L F_faith
  exact ⟨⟨Q⟩,
    ⟨{ L := L
       clay := Q
       hLieDim_eq := hLieDim
       faithfulLoopChan := embedAuxLoopPoly4D
       Z_faithfulLoop := renorm.Z_auxLoop
       hZ_faithfulLoop_pos := renorm.hZ_auxLoop_pos
       faithfulLoopMix := renorm.auxLoopMix
       c_faithfulLoop := renorm.c_auxLoop
       hPin_faithfulLoop := fun _ _ _ _ ↦ rfl }⟩⟩


end
end Aperanton.MultiChannelLatticeUVAndCover4D
