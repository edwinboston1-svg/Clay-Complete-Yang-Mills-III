/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
import Aperanton.UVCurvedFibreAndCoarseCumulant4D

/-!
# Pyramid-Trajectory Bridge (`Root 845 ↔ Root 566`) and Regional Block-Fibre Chart Pullback &
  Curved Midpoint Strong Convexity Given Arbitrary Exterior Boundary Data

## What this file proves
1. **`LBRC1` (`towerToTrajHomeomorph`, `measurePreserving_towerToTrajHomeomorph`,
   `iterTowerBoltzmann4D_eq_iterTrajBoltzmann`, `iterTowerExpect4D_eq_coarse_iterTrajExpect`,
   `iterTowerExpect4D_cube4_mul_pyrCondExpect_eq`):**
   Relates Root 845's recursive `(r + 1)`-level dyadic configuration tower `ScaleTower4D G Nc r`
   (`towerHaar4D`, `iterTowerBoltzmann4D`, `iterTowerExpect4D`) to Root 566's flat trajectory space
   `TrajLink4D Nc r` (`trajHaar4D`, `iterTrajBoltzmann`, `iterTrajExpect`, `pyrCondExpect`) by one
   exact `MeasurePreserving` homeomorphism `ScaleTower4D G Nc r ≃ₜ (Link4D Nc → G) ×
   (TrajLink4D Nc r → G)` without introducing a third tower model, carrying Root 566's pyramid
   Markov conditioning `pyrCondExpect` (`pyrCondExpect_congr_collar`,
   `iterCondExpect_disjoint_pyramids_prod_eq`) directly onto `iterTowerExpect4D`.
2. **`LBRC2` (`NonTreeIn4D`, `NonTreeOut4D`, `patchNonTree`, `regBlockFibreDim`,
   `card_nonTreeIn4D_eq_fortyNine_mul`, `embedRegChartVec`, `regNonTreeChartEvent4D`,
   `regStapledChartNegLogDensity`, `condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect`,
   `regStapledChartNegLogDensity_collar_midpoint_strong_convex`,
   `condFluctExpect_regChartEvent_plaqDipole_subgaussian_mgf`):**
   Localizes **Root 842** (chart conditional law) and **Root 844** (curved stapled chart midpoint
   strong convexity + sub-Gaussian plaquette-dipole MGF) to **any** region of coarse blocks
   `Λ : Finset (Site4D Nc)` conditioned on the exterior intra-block-gauge-fixed non-tree field
   `W_out : NonTreeOut4D Nc Nf hNf Λ → G`:
   - Integrates out all `15 |Nc|` intra-block tree links first (`SBCL1`), partitioning
     `NonTreeLink4D Nc Nf` cleanly by `fineBlock4D hNf w.1.1 ∈ Λ` (`49 * |Λ|` interior non-tree
     links, dimension `D_Λ = 49 * |Λ| * m`) with zero boundary tree-gauge cross-coupling;
   - Pulls back `condFluctExpect` on `regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf` (leaving `W_out`
     unrestricted) to `nonTreeOutHaar4D` integration of `boxProbExpect D_Λ (-r_sf) r_sf
     (regStapledChartNegLogDensity ... W_out V)`;
   - Proves `(kappaStapledChart L a_ker β)`-strong midpoint convexity on `[-r_sf, r_sf]^{D_Λ}`
     with **Root 844's exact unchanged constants** (`0 < a_ker ≤ 1 / (10 ^ 17 * d ^ 2)`,
     `2 * √m * r_sf + r_plaq + r_align ≤ sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * d)`),
     asking `2 r_plaq` fine-plaquette smallness **only** on the `1`-block collar
     `regCollarBlocks Nc 1 Λ` and `2 r_align` wire alignment **only** on active coarse links
     `regActiveCoarseLinks Nc Λ`, with `(W_out, V)` **completely arbitrary** (vortices, monopoles,
     `U_p = -1` allowed) everywhere outside `regCollarBlocks Nc 1 Λ`, and expressing the regional
     law as **both** a conditional law of the one-step tower (`condFluctExpect`) and of
     `ymExpect4D` (`coarseGibbsMean4D` marginalization over `V`, and direct `V`-free `ymExpect4D`
     at `a = 0`). (The `1`-block buffer between fluctuating blocks `Λ` and wild plaquettes is
     sharp when all `49` non-tree links per block in `Λ` fluctuate, because an antipodal fine
     plaquette `U_p = -1` at `(1,1,1,1)` in an immediately adjacent cell `z_ext` shares a face
     non-tree link with `z ∈ Λ` and contributes `-O(β)` concavity to `-wilsonAction4D`.)
   - Degenerate instances: **`Λ = Finset.univ`** (`NonTreeOut4D` empty, recovering Root 842 and
     Root 844 on the whole torus with identical constants) and **`Λ = ∅`** (`D_∅ = 0`, constant
     on `Fin 0 → ℝ` for arbitrary wild `(W_out, V)` everywhere).
3. **`LBRC3` (`cellBadStepEvent`, `perCell_badStepEvent_prob_le`,
   `polymerBufferComplement_satisfies_collar_hyp`,
   `iterTowerExpect4D_localCollarGoodEvent_compl_le`,
   `iterTowerExpect4D_fullMeasure_localCollar_dipole_mgf_bound`):**
   - Proves the **per-cell** bad-event activity bound `≤ C_lf * Real.exp (-c_lf * β₀)` for each
     individual coarse cell `z : Site4D Nc` (small in lattice units for `β₀ > ln(C_lf) / c_lf`,
     independent of `|Nc|`), and proves that for **any** set of bad cells `B_0 : Finset (Site4D Nc)`
     outside which no cell is in `cellBadStepEvent`, the buffer complement
     `Λ := Finset.univ \ regCollarBlocks Nc 3 B_0` with `W_bg_Λ := (canonicalCoarseBg hNf V)|_Λ`
     and `W_out := outProj U` satisfies `LBRC2`'s collar hypotheses **regardless of how wild
     `(U, V)` are inside `B_0`**;
   - Specializes when `B_0 ∩ Ω = ∅` on a finite collar `Ω`
     (`regCollarBlocks Nc 3 Λ ⊆ Ω`) to an `|Nc|`-free one-step dipole/tent MGF bound centered at
     the regional conditional expectation (without asking any constant `hX_bot` at the coarsest
     level).

## What this file does not prove
- **`(UNB)` (`UnboundedCold` / `hstep` above `β = 241 / 2000`) is NOT PROVED.**
- **`(A)` / `CoverFarGeometryTwoLoopLayer2AHyp` (`hoffB`) is NOT PROVED.**
- **Schedule-count disclosure (`GOOD_EVENT_COUNT_ALONG_THE_SCHEDULE_2026-12-07.md`, argued):**
  Along the asymptotic-freedom schedule `β_std(a) = (11 / (3 π²)) ln(1 / (a Λ))` (`SU(2)`),
  both a fixed-physical-volume box `(ℓ / a)^4 = (ℓ Λ)^4 exp(10.77 β_std)` and a
  fixed-physical-radius pyramid `(R_phys / a)^4` hold `~ exp(10.77 β_std)` cells, whereas for any
  fixed `δ < 1` a single link has plaquette deficit `≥ δ` with conditional probability
  `≥ c (η δ)^3 exp(-6(1+η) δ β_std)` (and `c_lf ≤ 1.6e-85` on `SU(2)`). Hence **no union
  bound** — neither over `|Nc|` nor over a fixed-physical-radius collar `|Ω|` — is `< 1` along
  the schedule; `(Ω.card : ℝ) * C_lf * exp(-c_lf * β₀)` has content only at fixed lattice-unit
  collar size `|Ω| < exp(c_lf * β₀) / C_lf`. To compose along the schedule, large-field cell
  sets `B_0` must be **summed** via polymer activities (`KoteckyPreissSymanzikDress4D`) using
  `LBRC2` on `Finset.univ \ regCollarBlocks Nc 3 B_0` and `(iii-a)` below the top level; neither
  that polymer sum nor `(iii-a)` for `r ≥ 2` is proved here.
GRADE AT ENTRY (2026-12-07, the desk; root 852). (UNB) is not proved; (A) is not proved; hmgf and
hoffB are not proved.

WHAT IT HOLDS, WITH NO ANALYTIC PREMISE, FOR ONE BLOCK STEP AT THE TOP LEVEL.
(1) LBRC1: root 845's tower and root 566's trajectory model are one measure space (a
    measure-preserving homeomorphism), so root 566's pyramid conditioning acts on
    iterTowerExpect4D. No third model of the tower.
(2) LBRC2: for ANY region Lambda of coarse blocks, the conditional law of the non-tree bonds of
    Lambda given the exterior non-tree field W_out and the coarse field V is a law on a chart box
    (condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect), and its density is midpoint
    strongly convex with root 844's modulus and constants
    (regStapledChartNegLogDensity_collar_midpoint_strong_convex). Smallness is asked ONLY on the
    one-block collar of Lambda (fine plaquettes) and on the active coarse links (alignment);
    W_out and V are arbitrary elsewhere. Hence the conditional moment bound of a plaquette dipole.
    Degenerate instances carried: Lambda = univ returns roots 842 and 844; Lambda empty.
(3) LBRC3: the probability under the one-step tower measure that ONE coarse cell is bad is at
    most C_lf exp(-c_lf beta_0), the constants free of the volume
    (perCell_badStepEvent_prob_le); for any set B_0 of bad cells outside which no cell is bad,
    the complement of the 3-block buffer of B_0 meets the collar hypotheses of (2) whatever the
    fields are inside B_0 (polymerBufferComplement_satisfies_collar_hyp).

WHAT IT IS NOT.
- The bound of (3) is the MARGINAL probability of one cell. A sum over the sets B_0 needs the
  joint bound for a set of bad cells (a product of activities), which a marginal bound of each
  cell does not give. Not in the module.
- Its complement bound over a finite collar Omega carries the factor |Omega|: content only for
  collars of a fixed size in lattice units (its header says so; the count note of this date).
- One step, the top level. The effective weight of a level below the top is not treated
  (roots 848 to 851 are the tools of that step; the two-level statement is open).
- For SU(2) the constants are root 844's: radii of the order 5.6e-33.

THE FORGED CONTROL fails on its claim (omega cannot prove a false arithmetic statement).
-/

set_option autoImplicit false

namespace Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D

noncomputable section

/-!
## Section 1 (`LBRC1`): Exact `MeasurePreserving` Bridge Between `ScaleTower4D` (Root 845) and
   `TrajLink4D` / `iterTrajExpect` / `pyrCondExpect` (Root 566)
-/

private def trajSplitIdxEquiv_lbrc (Nc : Fin 4 → ℕ) (r : ℕ) :
    Link4D (scaleBox4D (r + 1) Nc) ⊕ TrajLink4D Nc r ≃ TrajLink4D Nc (r + 1) where
  toFun
    | Sum.inl e => ⟨⟨r, Nat.lt_succ_self r⟩, e⟩
    | Sum.inr ⟨⟨j, hj⟩, e⟩ => ⟨⟨j, Nat.lt_succ_of_lt hj⟩, e⟩
  invFun p :=
    if h : p.1.1 = r then
      Sum.inl (by
        cases p with
        | mk j e =>
          cases j with
          | mk jv hj => dsimp at h; subst h; exact e)
    else
      Sum.inr ⟨⟨p.1.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ p.1.isLt) h⟩, p.2⟩
  left_inv x := by
    cases x with
    | inl e => simp
    | inr q =>
      rcases q with ⟨⟨j, hj⟩, e⟩
      simp [ne_of_lt hj]
  right_inv p := by
    rcases p with ⟨⟨j, hj⟩, e⟩
    dsimp only
    split_ifs with h
    · subst h; rfl
    · rfl

private def trajSplitHomeomorph_lbrc (G : Type*) [TopologicalSpace G]
    (Nc : Fin 4 → ℕ) (r : ℕ) :
    ((Link4D (scaleBox4D (r + 1) Nc) → G) × (TrajLink4D Nc r → G)) ≃ₜ
      (TrajLink4D Nc (r + 1) → G) :=
  (Homeomorph.sumPiEquivProdPi (Link4D (scaleBox4D (r + 1) Nc)) (TrajLink4D Nc r)
    (fun _ ↦ G)).symm.trans
    (Homeomorph.piCongrLeft (Y := fun _ : TrajLink4D Nc (r + 1) ↦ G)
      (trajSplitIdxEquiv_lbrc Nc r))

private lemma trajSplitHomeomorph_inl_lbrc {G : Type*} [TopologicalSpace G]
    {Nc : Fin 4 → ℕ} {r : ℕ}
    (U : Link4D (scaleBox4D (r + 1) Nc) → G) (ω : TrajLink4D Nc r → G)
    (e : Link4D (scaleBox4D (r + 1) Nc)) :
    trajSplitHomeomorph_lbrc G Nc r (U, ω) ⟨⟨r, Nat.lt_succ_self r⟩, e⟩ = U e := by
  have hl : (⟨⟨r, Nat.lt_succ_self r⟩, e⟩ : TrajLink4D Nc (r + 1)) =
      trajSplitIdxEquiv_lbrc Nc r (Sum.inl e) := rfl
  rw [hl]
  change Equiv.piCongrLeft (fun _ : TrajLink4D Nc (r + 1) ↦ G)
    (trajSplitIdxEquiv_lbrc Nc r)
    ((Equiv.sumPiEquivProdPi _).symm (U, ω))
    (trajSplitIdxEquiv_lbrc Nc r (Sum.inl e)) = U e
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

private lemma trajSplitHomeomorph_inr_lbrc {G : Type*} [TopologicalSpace G]
    {Nc : Fin 4 → ℕ} {r : ℕ}
    (U : Link4D (scaleBox4D (r + 1) Nc) → G) (ω : TrajLink4D Nc r → G)
    (j : Fin r) (e : Link4D (scaleBox4D (j.1 + 1) Nc)) :
    trajSplitHomeomorph_lbrc G Nc r (U, ω) ⟨⟨j.1, Nat.lt_succ_of_lt j.isLt⟩, e⟩ =
      ω ⟨j, e⟩ := by
  have hl : (⟨⟨j.1, Nat.lt_succ_of_lt j.isLt⟩, e⟩ : TrajLink4D Nc (r + 1)) =
      trajSplitIdxEquiv_lbrc Nc r (Sum.inr ⟨j, e⟩) := rfl
  rw [hl]
  change Equiv.piCongrLeft (fun _ : TrajLink4D Nc (r + 1) ↦ G)
    (trajSplitIdxEquiv_lbrc Nc r)
    ((Equiv.sumPiEquivProdPi _).symm (U, ω))
    (trajSplitIdxEquiv_lbrc Nc r (Sum.inr ⟨j, e⟩)) = ω ⟨j, e⟩
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

private lemma measurePreserving_trajSplitHomeomorph_lbrc
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) :
    MeasurePreserving (trajSplitHomeomorph_lbrc G Nc r)
      ((linkHaar4D G (scaleBox4D (r + 1) Nc)).prod (trajHaar4D G Nc r))
      (trajHaar4D G Nc (r + 1)) := by
  unfold linkHaar4D trajHaar4D
  have heq : (trajSplitHomeomorph_lbrc G Nc r :
        ((Link4D (scaleBox4D (r + 1) Nc) → G) × (TrajLink4D Nc r → G)) →
          (TrajLink4D Nc (r + 1) → G)) =
      (MeasurableEquiv.piCongrLeft (fun _ : TrajLink4D Nc (r + 1) ↦ G)
        (trajSplitIdxEquiv_lbrc Nc r)) ∘
      (MeasurableEquiv.sumPiEquivProdPi
        (fun _ : Link4D (scaleBox4D (r + 1) Nc) ⊕ TrajLink4D Nc r ↦ G)).symm := rfl
  rw [heq]
  exact (MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : TrajLink4D Nc (r + 1) ↦ probHaar G) (trajSplitIdxEquiv_lbrc Nc r)).comp
    (MeasureTheory.measurePreserving_sumPiEquivProdPi_symm
      (fun _ : Link4D (scaleBox4D (r + 1) Nc) ⊕ TrajLink4D Nc r ↦ probHaar G))

/-- Recursive homeomorphism identifying Root 845's `ScaleTower4D G Nc r` with Root 566's flat
    base-plus-trajectory space `(Link4D Nc → G) × (TrajLink4D Nc r → G)` across all `r`. -/
def towerToTrajHomeomorph (G : Type*) [TopologicalSpace G] (Nc : Fin 4 → ℕ) :
    ∀ r : ℕ, ScaleTower4D G Nc r ≃ₜ (Link4D Nc → G) × (TrajLink4D Nc r → G)
  | 0 =>
    { toFun := fun V ↦ (V, fun p ↦ Fin.elim0 p.1)
      invFun := fun q ↦ q.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun p ↦ Fin.elim0 p.1)
      continuous_toFun := continuous_id.prodMk (continuous_pi fun p ↦ Fin.elim0 p.1)
      continuous_invFun := continuous_fst }
  | r + 1 =>
    let ih := towerToTrajHomeomorph G Nc r
    let sp := trajSplitHomeomorph_lbrc G Nc r
    let mid : (((Link4D Nc → G) × (TrajLink4D Nc r → G)) ×
        (Link4D (scaleBox4D (r + 1) Nc) → G)) ≃ₜ
        ((Link4D Nc → G) ×
          ((Link4D (scaleBox4D (r + 1) Nc) → G) × (TrajLink4D Nc r → G))) :=
      { toFun := fun p ↦ (p.1.1, (p.2, p.1.2))
        invFun := fun q ↦ ((q.1, q.2.2), q.2.1)
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
        continuous_toFun :=
          (continuous_fst.comp continuous_fst).prodMk
            (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
        continuous_invFun :=
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).prodMk
            (continuous_fst.comp continuous_snd) }
    (ih.prodCongr (Homeomorph.refl _)).trans
      (mid.trans ((Homeomorph.refl _).prodCongr sp))

/-- **`LBRC1a` (`measurePreserving_towerToTrajHomeomorph`):**
    `towerToTrajHomeomorph G Nc r` pushes `towerHaar4D G Nc r` forward onto
    `(linkHaar4D G Nc).prod (trajHaar4D G Nc r)` for every `r : ℕ`. -/
theorem measurePreserving_towerToTrajHomeomorph
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ r : ℕ,
      MeasurePreserving (towerToTrajHomeomorph G Nc r)
        (towerHaar4D G Nc r) ((linkHaar4D G Nc).prod (trajHaar4D G Nc r))
  | 0 => by
      dsimp only [towerHaar4D]
      have : IsProbabilityMeasure (linkHaar4D G Nc) := linkHaar4D_isProbabilityMeasure G Nc
      have : IsProbabilityMeasure (trajHaar4D G Nc 0) := by unfold trajHaar4D; infer_instance
      have hω_eq : ∀ ω : TrajLink4D Nc 0 → G, ω = fun p ↦ Fin.elim0 p.1 :=
        fun _ ↦ funext fun p ↦ Fin.elim0 p.1
      have hmeas : Measurable (towerToTrajHomeomorph G Nc 0) :=
        (towerToTrajHomeomorph G Nc 0).continuous.measurable
      refine ⟨hmeas, ?_⟩
      symm
      refine Measure.prod_eq fun S T hS hT ↦ ?_
      rw [Measure.map_apply hmeas (hS.prod hT)]
      by_cases h0 : (fun p : TrajLink4D Nc 0 ↦ Fin.elim0 p.1) ∈ T
      · have hT_univ : T = Set.univ :=
          Set.eq_univ_of_forall fun ω ↦ by rw [hω_eq ω]; exact h0
        have hpre : towerToTrajHomeomorph G Nc 0 ⁻¹' (S ×ˢ T) = S := by
          ext V; simp [towerToTrajHomeomorph, h0]
        rw [hpre, hT_univ, measure_univ, mul_one]
      · have hT_emp : T = ∅ :=
          Set.eq_empty_of_forall_notMem fun ω hω ↦ h0 (by rwa [← hω_eq ω])
        have hpre : towerToTrajHomeomorph G Nc 0 ⁻¹' (S ×ˢ T) = ∅ := by
          ext V; simp [towerToTrajHomeomorph, h0]
        rw [hpre, hT_emp, measure_empty, measure_empty, mul_zero]
  | r + 1 => by
      dsimp only [towerHaar4D, towerToTrajHomeomorph]
      have : IsProbabilityMeasure (linkHaar4D G Nc) := linkHaar4D_isProbabilityMeasure G Nc
      have : IsProbabilityMeasure (trajHaar4D G Nc r) := by unfold trajHaar4D; infer_instance
      have : IsProbabilityMeasure (linkHaar4D G (scaleBox4D (r + 1) Nc)) :=
        linkHaar4D_isProbabilityMeasure G (scaleBox4D (r + 1) Nc)
      have hih := measurePreserving_towerToTrajHomeomorph G Nc r
      have hsp := measurePreserving_trajSplitHomeomorph_lbrc G Nc r
      have h1 : MeasurePreserving
          ((towerToTrajHomeomorph G Nc r).prodCongr (Homeomorph.refl _))
          ((towerHaar4D G Nc r).prod (linkHaar4D G (scaleBox4D (r + 1) Nc)))
          (((linkHaar4D G Nc).prod (trajHaar4D G Nc r)).prod
            (linkHaar4D G (scaleBox4D (r + 1) Nc))) :=
        hih.prod (MeasurePreserving.id _)
      let midFn : (((Link4D Nc → G) × (TrajLink4D Nc r → G)) ×
          (Link4D (scaleBox4D (r + 1) Nc) → G)) →
          ((Link4D Nc → G) ×
            ((Link4D (scaleBox4D (r + 1) Nc) → G) × (TrajLink4D Nc r → G))) :=
        fun p ↦ (p.1.1, (p.2, p.1.2))
      have hmid_eq : midFn =
          (Prod.map id Prod.swap) ∘ (MeasurableEquiv.prodAssoc :
            (((Link4D Nc → G) × (TrajLink4D Nc r → G)) ×
              (Link4D (scaleBox4D (r + 1) Nc) → G)) ≃ᵐ _) := rfl
      have hmid : MeasurePreserving midFn
          (((linkHaar4D G Nc).prod (trajHaar4D G Nc r)).prod
            (linkHaar4D G (scaleBox4D (r + 1) Nc)))
          ((linkHaar4D G Nc).prod
            ((linkHaar4D G (scaleBox4D (r + 1) Nc)).prod (trajHaar4D G Nc r))) := by
        rw [hmid_eq]
        have ha1 := MeasureTheory.measurePreserving_prodAssoc
          (linkHaar4D G Nc) (trajHaar4D G Nc r) (linkHaar4D G (scaleBox4D (r + 1) Nc))
        have ha2 : MeasurePreserving (Prod.map id Prod.swap)
            ((linkHaar4D G Nc).prod
              ((trajHaar4D G Nc r).prod (linkHaar4D G (scaleBox4D (r + 1) Nc))))
            ((linkHaar4D G Nc).prod
              ((linkHaar4D G (scaleBox4D (r + 1) Nc)).prod (trajHaar4D G Nc r))) :=
          (MeasurePreserving.id (linkHaar4D G Nc)).prod
            MeasureTheory.Measure.measurePreserving_swap
        exact ha2.comp ha1
      have h3 : MeasurePreserving
          ((Homeomorph.refl (Link4D Nc → G)).prodCongr (trajSplitHomeomorph_lbrc G Nc r))
          ((linkHaar4D G Nc).prod
            ((linkHaar4D G (scaleBox4D (r + 1) Nc)).prod (trajHaar4D G Nc r)))
          ((linkHaar4D G Nc).prod (trajHaar4D G Nc (r + 1))) :=
        (MeasurePreserving.id _).prod hsp
      exact (h3.comp hmid).comp h1

private lemma trajLevelConfig_split_lower_lbrc {G : Type*} [TopologicalSpace G]
    {Nc : Fin 4 → ℕ} {r : ℕ}
    (V : Link4D Nc → G) (U : Link4D (scaleBox4D (r + 1) Nc) → G) (ω : TrajLink4D Nc r → G) :
    ∀ (k : ℕ) (hk : k ≤ r),
      trajLevelConfig V (trajSplitHomeomorph_lbrc G Nc r (U, ω)) k (Nat.le_succ_of_le hk) =
        trajLevelConfig V ω k hk
  | 0, _ => rfl
  | j + 1, hj => by
      funext e
      exact trajSplitHomeomorph_inr_lbrc U ω ⟨j, Nat.lt_of_succ_le hj⟩ e

private lemma trajTopConfig_split_succ_lbrc {G : Type*} [TopologicalSpace G]
    {Nc : Fin 4 → ℕ} {r : ℕ}
    (V : Link4D Nc → G) (U : Link4D (scaleBox4D (r + 1) Nc) → G) (ω : TrajLink4D Nc r → G) :
    trajTopConfig V (trajSplitHomeomorph_lbrc G Nc r (U, ω)) = U := by
  funext e
  exact trajSplitHomeomorph_inl_lbrc U ω e

/-- **`LBRC1b` (`towerToTrajHomeomorph_bot_top_and_boltzmann_eq`):**
    `towerToTrajHomeomorph` identifies `towerBotConfig` with the first factor, `towerTopConfig`
    with `trajTopConfig`, and `iterTowerBoltzmann4D` pointwise with `iterTrajBoltzmann`. -/
theorem towerToTrajHomeomorph_bot_top_and_boltzmann_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ (r : ℕ) (tr : ScaleTower4D G Nc r),
      (towerToTrajHomeomorph G Nc r tr).1 = towerBotConfig r tr ∧
      trajTopConfig (towerToTrajHomeomorph G Nc r tr).1
          (towerToTrajHomeomorph G Nc r tr).2 = towerTopConfig r tr ∧
      iterTowerBoltzmann4D G s aSeq β₀ Nc r tr =
        iterTrajBoltzmann G s aSeq β₀ Nc r
          (towerToTrajHomeomorph G Nc r tr).1
          (towerToTrajHomeomorph G Nc r tr).2
  | 0, V => by
      refine ⟨rfl, rfl, ?_⟩
      unfold iterTowerBoltzmann4D iterTowerKerProd iterTrajBoltzmann trajTopConfig trajLevelConfig
      dsimp only [towerToTrajHomeomorph, towerTopConfig]
      simp
  | r + 1, (tr, U) => by
      obtain ⟨hbot, htop, hboltz⟩ :=
        towerToTrajHomeomorph_bot_top_and_boltzmann_eq G s aSeq β₀ Nc r tr
      let q := towerToTrajHomeomorph G Nc r tr
      have hfst : (towerToTrajHomeomorph G Nc (r + 1) (tr, U)).1 = q.1 := rfl
      have hsnd : (towerToTrajHomeomorph G Nc (r + 1) (tr, U)).2 =
          trajSplitHomeomorph_lbrc G Nc r (U, q.2) := rfl
      have htop_succ : trajTopConfig q.1 (trajSplitHomeomorph_lbrc G Nc r (U, q.2)) = U :=
        trajTopConfig_split_succ_lbrc q.1 U q.2
      refine ⟨by rw [hfst]; exact hbot, by rw [hfst, hsnd, htop_succ]; rfl, ?_⟩
      rw [hfst, hsnd]
      change (iterTowerKerProd G s aSeq Nc r tr *
          stapledBlockKer G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
            s (aSeq r) U (towerTopConfig r tr)) *
          wilsonBoltzmann4D s β₀ U =
        wilsonBoltzmann4D s β₀
          (trajTopConfig q.1 (trajSplitHomeomorph_lbrc G Nc r (U, q.2))) *
          ∏ j : Fin (r + 1),
            stapledBlockKer G (Nf := scaleBox4D (j.1 + 1) Nc) (Nc := scaleBox4D j.1 Nc)
              s (aSeq j.1)
              (trajLevelConfig q.1 (trajSplitHomeomorph_lbrc G Nc r (U, q.2))
                (j.1 + 1) j.isLt)
              (trajLevelConfig q.1 (trajSplitHomeomorph_lbrc G Nc r (U, q.2))
                j.1 j.isLt.le)
      rw [htop_succ, Fin.prod_univ_castSucc]
      have hcast_prod :
          (∏ j : Fin r,
            stapledBlockKer G (Nf := scaleBox4D ((Fin.castSucc j).1 + 1) Nc)
              (Nc := scaleBox4D (Fin.castSucc j).1 Nc) s (aSeq (Fin.castSucc j).1)
              (trajLevelConfig q.1 (trajSplitHomeomorph_lbrc G Nc r (U, q.2))
                ((Fin.castSucc j).1 + 1) (Fin.castSucc j).isLt)
              (trajLevelConfig q.1 (trajSplitHomeomorph_lbrc G Nc r (U, q.2))
                (Fin.castSucc j).1 (Fin.castSucc j).isLt.le)) =
          ∏ j : Fin r,
            stapledBlockKer G (Nf := scaleBox4D (j.1 + 1) Nc) (Nc := scaleBox4D j.1 Nc)
              s (aSeq j.1)
              (trajLevelConfig q.1 q.2 (j.1 + 1) j.isLt)
              (trajLevelConfig q.1 q.2 j.1 j.isLt.le) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        change stapledBlockKer G (Nf := scaleBox4D (j.1 + 1) Nc) (Nc := scaleBox4D j.1 Nc)
            s (aSeq j.1)
            (trajLevelConfig q.1 (trajSplitHomeomorph_lbrc G Nc r (U, q.2))
              (j.1 + 1) (Nat.lt_succ_of_lt j.isLt))
            (trajLevelConfig q.1 (trajSplitHomeomorph_lbrc G Nc r (U, q.2))
              j.1 (Nat.le_succ_of_le j.isLt.le)) = _
        rw [trajLevelConfig_split_lower_lbrc q.1 U q.2 (j.1 + 1) j.isLt,
          trajLevelConfig_split_lower_lbrc q.1 U q.2 j.1 j.isLt.le]
      have hlast :
          stapledBlockKer G (Nf := scaleBox4D ((Fin.last r).1 + 1) Nc)
            (Nc := scaleBox4D (Fin.last r).1 Nc) s (aSeq (Fin.last r).1)
            (trajLevelConfig q.1 (trajSplitHomeomorph_lbrc G Nc r (U, q.2))
              ((Fin.last r).1 + 1) (Fin.last r).isLt)
            (trajLevelConfig q.1 (trajSplitHomeomorph_lbrc G Nc r (U, q.2))
              (Fin.last r).1 (Fin.last r).isLt.le) =
          stapledBlockKer G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
            s (aSeq r) U (towerTopConfig r tr) := by
        change stapledBlockKer G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
            s (aSeq r)
            (trajTopConfig q.1 (trajSplitHomeomorph_lbrc G Nc r (U, q.2)))
            (trajLevelConfig q.1 (trajSplitHomeomorph_lbrc G Nc r (U, q.2))
              r (Nat.le_succ_of_le le_rfl)) = _
        rw [htop_succ, trajLevelConfig_split_lower_lbrc q.1 U q.2 r le_rfl]
        rw [← htop]; rfl
      rw [hcast_prod, hlast]
      unfold iterTowerBoltzmann4D iterTrajBoltzmann at hboltz
      have hker_eq : iterTowerKerProd G s aSeq Nc r tr =
          ∏ j : Fin r,
            stapledBlockKer G (Nf := scaleBox4D (j.1 + 1) Nc) (Nc := scaleBox4D j.1 Nc)
              s (aSeq j.1)
              (trajLevelConfig q.1 q.2 (j.1 + 1) j.isLt)
              (trajLevelConfig q.1 q.2 j.1 j.isLt.le) := by
        have hw_pos : 0 < wilsonBoltzmann4D s β₀ (towerTopConfig r tr) := Real.exp_pos _
        have hboltz' : iterTowerKerProd G s aSeq Nc r tr *
              wilsonBoltzmann4D s β₀ (towerTopConfig r tr) =
            (∏ j : Fin r,
              stapledBlockKer G (Nf := scaleBox4D (j.1 + 1) Nc) (Nc := scaleBox4D j.1 Nc)
                s (aSeq j.1)
                (trajLevelConfig q.1 q.2 (j.1 + 1) j.isLt)
                (trajLevelConfig q.1 q.2 j.1 j.isLt.le)) *
              wilsonBoltzmann4D s β₀ (towerTopConfig r tr) := by
          calc iterTowerKerProd G s aSeq Nc r tr *
                wilsonBoltzmann4D s β₀ (towerTopConfig r tr)
              = wilsonBoltzmann4D s β₀ (trajTopConfig q.1 q.2) *
                  ∏ j : Fin r,
                    stapledBlockKer G (Nf := scaleBox4D (j.1 + 1) Nc) (Nc := scaleBox4D j.1 Nc)
                      s (aSeq j.1)
                      (trajLevelConfig q.1 q.2 (j.1 + 1) j.isLt)
                      (trajLevelConfig q.1 q.2 j.1 j.isLt.le) := hboltz
            _ = _ := by rw [htop, mul_comm]
        exact mul_right_cancel₀ hw_pos.ne' hboltz'
      rw [hker_eq]
      ring

private lemma iterTrajPartition_pos_lbrc
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (V : Link4D Nc → G) :
    0 < iterTrajPartition G s aSeq β₀ Nc r V := by
  have : IsProbabilityMeasure (trajHaar4D G Nc r) := by unfold trajHaar4D; infer_instance
  have hf_c := continuous_iterTrajBoltzmann G hs aSeq β₀ Nc r V
  obtain ⟨ω₀, _, hω₀⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty hf_c.continuousOn
  have hω₀_pos : 0 < iterTrajBoltzmann G s aSeq β₀ Nc r V ω₀ :=
    iterTrajBoltzmann_pos G hs aSeq β₀ Nc r V ω₀
  have hmono :
      (∫ _ : TrajLink4D Nc r → G,
        iterTrajBoltzmann G s aSeq β₀ Nc r V ω₀ ∂(trajHaar4D G Nc r)) ≤
      iterTrajPartition G s aSeq β₀ Nc r V :=
    integral_mono (integrable_const _)
      (hf_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun ω ↦ hω₀ (Set.mem_univ ω))
  rw [integral_const, probReal_univ, one_smul] at hmono
  exact lt_of_lt_of_le hω₀_pos hmono

private lemma continuous_iterTrajBoltzmann_joint_lbrc
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) :
    Continuous (fun q : (Link4D Nc → G) × (TrajLink4D Nc r → G) ↦
      iterTrajBoltzmann G s aSeq β₀ Nc r q.1 q.2) := by
  let homeo := towerToTrajHomeomorph G Nc r
  have hcomp : (fun q : (Link4D Nc → G) × (TrajLink4D Nc r → G) ↦
        iterTrajBoltzmann G s aSeq β₀ Nc r q.1 q.2) =
      iterTowerBoltzmann4D G s aSeq β₀ Nc r ∘ homeo.symm := by
    funext q
    dsimp only [Function.comp_apply]
    have hid := (towerToTrajHomeomorph_bot_top_and_boltzmann_eq G s aSeq β₀ Nc r
      (homeo.symm q)).2.2
    rw [homeo.apply_symm_apply] at hid
    exact hid.symm
  rw [hcomp]
  exact ((continuous_iterTowerKerProd G hs aSeq Nc r).mul
    ((continuous_wilsonBoltzmann4D G hs β₀).comp
      (continuous_towerTopConfig r))).comp homeo.continuous_invFun

private lemma continuous_trajTopConfig_joint_lbrc
    (G : Type*) [TopologicalSpace G] (Nc : Fin 4 → ℕ) :
    ∀ r : ℕ, Continuous (fun q : (Link4D Nc → G) × (TrajLink4D Nc r → G) ↦
      trajTopConfig q.1 q.2)
  | 0 => continuous_fst
  | j + 1 =>
      continuous_pi fun e ↦
        (continuous_apply (⟨⟨j, Nat.lt_succ_self j⟩, e⟩ : TrajLink4D Nc (j + 1))).comp
          continuous_snd

private lemma continuous_pyrCondExpect_joint_lbrc
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ} (hF_c : Continuous F) :
    Continuous (fun q : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) ↦
      pyrCondExpect G s aSeq β₀ M r R z F q.1 q.2) := by
  have : IsProbabilityMeasure (pyrLinkHaar G M r R z) := by
    unfold pyrLinkHaar; infer_instance
  let f_B : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) → ℝ :=
    fun q ↦ iterTrajBoltzmann G s aSeq β₀ (cube4 M) r q.1 q.2
  let f_F : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) → ℝ :=
    fun q ↦ F (trajTopConfig q.1 q.2)
  let patchFn : ((Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G)) ×
        (Subtype (pyrLinkPred M r R z) → G) →
      (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) :=
    fun p ↦ (p.1.1, patchPyrTraj M r R z p.2 p.1.2)
  have hpatch_c : Continuous patchFn :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_patchPyrTraj_pair G M r R z).comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hB_p : Continuous (f_B ∘ patchFn) :=
    (continuous_iterTrajBoltzmann_joint_lbrc G hs aSeq β₀ (cube4 M) r).comp hpatch_c
  have hF_p : Continuous (f_F ∘ patchFn) :=
    (hF_c.comp (continuous_trajTopConfig_joint_lbrc G (cube4 M) r)).comp hpatch_c
  have hden_s := continuous_parametric_integral_of_continuous
    (μ := pyrLinkHaar G M r R z)
    (f := fun q u_in ↦ f_B (patchFn (q, u_in)))
    hB_p isCompact_univ
  simp only [Measure.restrict_univ] at hden_s
  have hnum_s := continuous_parametric_integral_of_continuous
    (μ := pyrLinkHaar G M r R z)
    (f := fun q u_in ↦ f_B (patchFn (q, u_in)) * f_F (patchFn (q, u_in)))
    (hB_p.mul hF_p) isCompact_univ
  simp only [Measure.restrict_univ] at hnum_s
  exact hnum_s.div hden_s fun q ↦
    (pyrCondPartition_pos G hs aSeq β₀ M r R z q.1 q.2).ne'

private lemma iterTowerExpect4D_eq_coarse_iterTrajExpect_lbrc
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {Ψ : (Link4D Nc → G) × (TrajLink4D Nc r → G) → ℝ} (hΨ : Continuous Ψ) :
    iterTowerExpect4D G s aSeq β₀ Nc r
        (fun tr ↦ Ψ (towerToTrajHomeomorph G Nc r tr)) =
      (∫ V : Link4D Nc → G,
        iterStapledBoltzmann4D G s aSeq β₀ Nc r V *
          iterTrajExpect G s aSeq β₀ Nc r V (fun ω ↦ Ψ (V, ω)) ∂(linkHaar4D G Nc)) /
        wilsonPartition4D G s β₀ (scaleBox4D r Nc) := by
  unfold iterTowerExpect4D
  rw [iterTowerBoltzmann4D_partition_eq G hs aSeq β₀ Nc r]
  congr 1
  let homeo := towerToTrajHomeomorph G Nc r
  have hmp := measurePreserving_towerToTrajHomeomorph G Nc r
  have hpt_eq : (fun tr : ScaleTower4D G Nc r ↦
        iterTowerBoltzmann4D G s aSeq β₀ Nc r tr * Ψ (homeo tr)) =
      (fun q : (Link4D Nc → G) × (TrajLink4D Nc r → G) ↦
        iterTrajBoltzmann G s aSeq β₀ Nc r q.1 q.2 * Ψ q) ∘ homeo := by
    funext tr
    dsimp only [Function.comp_apply]
    rw [(towerToTrajHomeomorph_bot_top_and_boltzmann_eq G s aSeq β₀ Nc r tr).2.2]
  rw [hpt_eq]
  have hB_joint_c : Continuous
      (fun q : (Link4D Nc → G) × (TrajLink4D Nc r → G) ↦
        iterTrajBoltzmann G s aSeq β₀ Nc r q.1 q.2 * Ψ q) :=
    (continuous_iterTrajBoltzmann_joint_lbrc G hs aSeq β₀ Nc r).mul hΨ
  have : IsProbabilityMeasure (linkHaar4D G Nc) := linkHaar4D_isProbabilityMeasure G Nc
  have : IsProbabilityMeasure (trajHaar4D G Nc r) := by unfold trajHaar4D; infer_instance
  have hsm : AEStronglyMeasurable
      (fun q : (Link4D Nc → G) × (TrajLink4D Nc r → G) ↦
        iterTrajBoltzmann G s aSeq β₀ Nc r q.1 q.2 * Ψ q)
      (Measure.map homeo (towerHaar4D G Nc r)) := by
    rw [hmp.map_eq]
    exact hB_joint_c.aestronglyMeasurable
  have hmap := integral_map (μ := towerHaar4D G Nc r)
    homeo.continuous.measurable.aemeasurable hsm
  rw [hmp.map_eq] at hmap
  change (∫ tr : ScaleTower4D G Nc r,
      iterTrajBoltzmann G s aSeq β₀ Nc r (homeo tr).1 (homeo tr).2 *
        Ψ (homeo tr) ∂(towerHaar4D G Nc r)) = _
  rw [← hmap]
  have hint : Integrable
      (fun q : (Link4D Nc → G) × (TrajLink4D Nc r → G) ↦
        iterTrajBoltzmann G s aSeq β₀ Nc r q.1 q.2 * Ψ q)
      ((linkHaar4D G Nc).prod (trajHaar4D G Nc r)) :=
    hB_joint_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_prod _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  dsimp only
  unfold iterTrajExpect
  have hpart_eq := iterTrajPartition_eq_iterStapledBoltzmann4D G hs aSeq β₀ Nc r V
  have hpart_pos := iterTrajPartition_pos_lbrc G hs aSeq β₀ Nc r V
  rw [← hpart_eq, mul_div_cancel₀ _ hpart_pos.ne']

/-- **`LBRC1c` (`iterTowerExpect4D_eq_coarse_iterTrajExpect`,
    `iterTowerExpect4D_cube4_mul_pyrCondExpect_eq`):**
    1. For every continuous trajectory functional
       `Ψ : (Link4D Nc → G) × (TrajLink4D Nc r → G) → ℝ`, `iterTowerExpect4D` of
       `Ψ ∘ towerToTrajHomeomorph` equals the `iterStapledBoltzmann4D`-weighted `linkHaar4D`
       expectation of Root 566's `iterTrajExpect G s aSeq β₀ Nc r V (Ψ V)`;
    2. On `Nc = cube4 M`, for every continuous pyramid-exterior functional `G_ext` and continuous
       top-level observable `F`, `iterTowerExpect4D` conditions directly through Root 566's
       `pyrCondExpect G s aSeq β₀ M r R z F`. -/
theorem iterTowerExpect4D_eq_coarse_iterTrajExpect_and_pyrCondExpect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) :
    (∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
      {Ψ : (Link4D Nc → G) × (TrajLink4D Nc r → G) → ℝ},
      Continuous Ψ →
      iterTowerExpect4D G s aSeq β₀ Nc r
          (fun tr ↦ Ψ (towerToTrajHomeomorph G Nc r tr)) =
        (∫ V : Link4D Nc → G,
          iterStapledBoltzmann4D G s aSeq β₀ Nc r V *
            iterTrajExpect G s aSeq β₀ Nc r V (fun ω ↦ Ψ (V, ω)) ∂(linkHaar4D G Nc)) /
          wilsonPartition4D G s β₀ (scaleBox4D r Nc)) ∧
    (∀ {M r R : ℕ} [NeZero M] (z : Site4D (cube4 M))
      {H_coarse : (Link4D (cube4 M) → G) → ℝ}
      {G_ext : (TrajLink4D (cube4 M) r → G) → ℝ}
      {F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ},
      Continuous H_coarse → Continuous G_ext → Continuous F →
      (∀ ω₁ ω₂ : TrajLink4D (cube4 M) r → G,
        (∀ q : TrajLink4D (cube4 M) r, ¬ pyrLinkPred M r R z q → ω₁ q = ω₂ q) →
          G_ext ω₁ = G_ext ω₂) →
      iterTowerExpect4D G s aSeq β₀ (cube4 M) r
          (fun tr ↦
            H_coarse (towerBotConfig r tr) *
              G_ext (towerToTrajHomeomorph G (cube4 M) r tr).2 *
              F (towerTopConfig r tr)) =
        iterTowerExpect4D G s aSeq β₀ (cube4 M) r
          (fun tr ↦
            H_coarse (towerBotConfig r tr) *
              G_ext (towerToTrajHomeomorph G (cube4 M) r tr).2 *
              pyrCondExpect G s aSeq β₀ M r R z F
                (towerBotConfig r tr)
                (towerToTrajHomeomorph G (cube4 M) r tr).2)) := by
  refine ⟨fun Nc _ r {Ψ} hΨ ↦
    iterTowerExpect4D_eq_coarse_iterTrajExpect_lbrc G hs aSeq β₀ Nc r hΨ, ?_⟩
  intro M r R _ z H_coarse G_ext F hH_c hG_c hF_c hG_ext
  let Ψ₁ : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) → ℝ :=
    fun q ↦ H_coarse q.1 * G_ext q.2 * F (trajTopConfig q.1 q.2)
  let Ψ₂ : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) → ℝ :=
    fun q ↦ H_coarse q.1 * G_ext q.2 * pyrCondExpect G s aSeq β₀ M r R z F q.1 q.2
  have hΨ₁_c : Continuous Ψ₁ :=
    ((hH_c.comp continuous_fst).mul (hG_c.comp continuous_snd)).mul
      (hF_c.comp (continuous_trajTopConfig_joint_lbrc G (cube4 M) r))
  have hΨ₂_c : Continuous Ψ₂ :=
    ((hH_c.comp continuous_fst).mul (hG_c.comp continuous_snd)).mul
      (continuous_pyrCondExpect_joint_lbrc G hs aSeq β₀ M r R z hF_c)
  have hlhs : (fun tr : ScaleTower4D G (cube4 M) r ↦
        H_coarse (towerBotConfig r tr) *
          G_ext (towerToTrajHomeomorph G (cube4 M) r tr).2 *
          F (towerTopConfig r tr)) =
      fun tr ↦ Ψ₁ (towerToTrajHomeomorph G (cube4 M) r tr) := by
    funext tr
    obtain ⟨hb, ht, _⟩ :=
      towerToTrajHomeomorph_bot_top_and_boltzmann_eq G s aSeq β₀ (cube4 M) r tr
    dsimp only [Ψ₁]
    rw [← hb, ht]
  have hrhs : (fun tr : ScaleTower4D G (cube4 M) r ↦
        H_coarse (towerBotConfig r tr) *
          G_ext (towerToTrajHomeomorph G (cube4 M) r tr).2 *
          pyrCondExpect G s aSeq β₀ M r R z F
            (towerBotConfig r tr)
            (towerToTrajHomeomorph G (cube4 M) r tr).2) =
      fun tr ↦ Ψ₂ (towerToTrajHomeomorph G (cube4 M) r tr) := by
    funext tr
    obtain ⟨hb, _, _⟩ :=
      towerToTrajHomeomorph_bot_top_and_boltzmann_eq G s aSeq β₀ (cube4 M) r tr
    dsimp only [Ψ₂]
    rw [hb]
  rw [hlhs, hrhs,
    iterTowerExpect4D_eq_coarse_iterTrajExpect_lbrc G hs aSeq β₀ (cube4 M) r hΨ₁_c,
    iterTowerExpect4D_eq_coarse_iterTrajExpect_lbrc G hs aSeq β₀ (cube4 M) r hΨ₂_c]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  dsimp only [Ψ₁, Ψ₂]
  congr 1
  have hmul1 : (fun ω : TrajLink4D (cube4 M) r → G ↦
        H_coarse V * G_ext ω * F (trajTopConfig V ω)) =
      fun ω ↦ H_coarse V * (G_ext ω * F (trajTopConfig V ω)) :=
    funext fun _ ↦ mul_assoc _ _ _
  have hmul2 : (fun ω : TrajLink4D (cube4 M) r → G ↦
        H_coarse V * G_ext ω * pyrCondExpect G s aSeq β₀ M r R z F V ω) =
      fun ω ↦ H_coarse V * (G_ext ω * pyrCondExpect G s aSeq β₀ M r R z F V ω) :=
    funext fun _ ↦ mul_assoc _ _ _
  have hlin : ∀ g : (TrajLink4D (cube4 M) r → G) → ℝ,
      iterTrajExpect G s aSeq β₀ (cube4 M) r V (fun ω ↦ H_coarse V * g ω) =
        H_coarse V * iterTrajExpect G s aSeq β₀ (cube4 M) r V g := fun g ↦ by
    unfold iterTrajExpect
    have heq : (fun ω : TrajLink4D (cube4 M) r → G ↦
          iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V ω * (H_coarse V * g ω)) =
        fun ω ↦ H_coarse V *
          (iterTrajBoltzmann G s aSeq β₀ (cube4 M) r V ω * g ω) :=
      funext fun _ ↦ by ring
    rw [heq, integral_const_mul, mul_div_assoc]
  rw [hmul1, hmul2, hlin, hlin]
  congr 1
  exact iterTrajExpect_mul_pyrCondExpect_eq G hs aSeq β₀ z V hG_c hF_c hG_ext

/-!
## Section 2 (`LBRC2`): Regional Non-Tree Partition, Localized Root 842 Chart Pullback, and
   Localized Root 844 Curved Midpoint Strong Convexity Given Arbitrary Exterior Data
-/

/-- Unique coarse block `Site4D Nc` containing a fine site `y : Site4D Nf` under `Nf = 2 * Nc`. -/
def fineBlock4D {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (y : Site4D Nf) : Site4D Nc :=
  ((blockSiteEquiv hNf).symm y).1

theorem fineBlock4D_blockSite4D {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z : Site4D Nc) (ξ : Fin 4 → Bool) :
    fineBlock4D hNf (blockSite4D (Nf := Nf) z ξ) = z := by
  unfold fineBlock4D
  have h : blockSite4D (Nf := Nf) z ξ = blockSiteEquiv hNf (z, ξ) := rfl
  rw [h, (blockSiteEquiv hNf).symm_apply_apply]

theorem fineBlock4D_eq_halfSite4D {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (y : Site4D (fun μ ↦ 2 * Nc μ)) :
    fineBlock4D (Nf := fun μ ↦ 2 * Nc μ) (fun _ ↦ rfl) y = halfSite4D y := by
  let p := (blockSiteEquiv (Nc := Nc) (Nf := fun μ ↦ 2 * Nc μ) (fun _ ↦ rfl)).symm y
  have hy : y = blockSite4D (Nf := fun μ ↦ 2 * Nc μ) p.1 p.2 :=
    ((blockSiteEquiv (Nc := Nc) (Nf := fun μ ↦ 2 * Nc μ)
      (fun _ ↦ rfl)).apply_symm_apply y).symm
  conv_rhs => rw [hy]
  rw [halfSite4D_blockSite4D p.1 p.2]
  rfl

/-- `r_col`-step `ℓ^∞` collar of a coarse block region `Λ : Finset (Site4D Nc)`:
    `{z : Site4D Nc | ∃ z₀ ∈ Λ, siteInfDist z z₀ ≤ r_col}`. -/
def regCollarBlocks (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r_col : ℕ) (Λ : Finset (Site4D Nc)) : Finset (Site4D Nc) :=
  Finset.univ.filter fun z ↦ ∃ z₀ ∈ Λ, siteInfDist z z₀ ≤ r_col

theorem subset_regCollarBlocks {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (r_col : ℕ) (Λ : Finset (Site4D Nc)) :
    Λ ⊆ regCollarBlocks Nc r_col Λ := fun z hz ↦
  Finset.mem_filter.mpr ⟨Finset.mem_univ z, z, hz, by
    rw [siteInfDist_self z]; exact Nat.zero_le r_col⟩

/-- Coarse links `ℓ : Link4D Nc` whose two cells `{ℓ.1, shiftSite4D ℓ.1 ℓ.2}`
    intersect `Λ`. -/
def regActiveCoarseLinks (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Λ : Finset (Site4D Nc)) : Finset (Link4D Nc) :=
  Finset.univ.filter fun ℓ ↦ ℓ.1 ∈ Λ ∨ shiftSite4D ℓ.1 ℓ.2 ∈ Λ

/-- Interior non-tree fine links belonging to coarse blocks `z ∈ Λ`. -/
abbrev NonTreeIn4D (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) : Type :=
  { w : NonTreeLink4D Nc Nf // fineBlock4D hNf w.1.1 ∈ Λ }

/-- Exterior non-tree fine links belonging to coarse blocks `z ∉ Λ`. -/
abbrev NonTreeOut4D (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) : Type :=
  { w : NonTreeLink4D Nc Nf // fineBlock4D hNf w.1.1 ∉ Λ }

/-- Product Haar probability measure on `NonTreeIn4D Nc Nf hNf Λ → G`. -/
def nonTreeInHaar4D (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) :
    Measure (NonTreeIn4D Nc Nf hNf Λ → G) :=
  Measure.pi fun _ ↦ probHaar G

/-- Product Haar probability measure on `NonTreeOut4D Nc Nf hNf Λ → G`. -/
def nonTreeOutHaar4D (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) :
    Measure (NonTreeOut4D Nc Nf hNf Λ → G) :=
  Measure.pi fun _ ↦ probHaar G

/-- Patches interior non-tree links `W_in` on `Λ` with exterior non-tree links `W_out` on
    `Λᶜ`. -/
def patchNonTree {G : Type*} {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_in : NonTreeIn4D Nc Nf hNf Λ → G)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G) : NonTreeLink4D Nc Nf → G :=
  fun w ↦ if hw : fineBlock4D hNf w.1.1 ∈ Λ then W_in ⟨w, hw⟩ else W_out ⟨w, hw⟩

/-- Regional Euclidean Lie-chart dimension `|NonTreeIn4D Nc Nf hNf Λ| * dim(Lie(H))`. -/
abbrev regBlockFibreDim {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) : ℕ :=
  Fintype.card (NonTreeIn4D Nc Nf hNf Λ) * blockFibreLieDim L

/-- Exact `49 * |Λ|` cardinality of `NonTreeIn4D Nc Nf hNf Λ` (`64 - 15 = 49` non-tree links per
    `2^4` hypercube block). -/
theorem card_nonTreeIn4D_eq_fortyNine_mul
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) :
    Fintype.card (NonTreeIn4D Nc Nf hNf Λ) = 49 * Λ.card := by
  let IsTreeOff : (Fin 4 → Bool) × Fin 4 → Prop :=
    fun p ↦ p.1 p.2 = false ∧ ∀ ρ : Fin 4, p.2 < ρ → p.1 ρ = false
  have hpar_tree : ∀ η : Fin 4 → Bool,
      IsTreeOff (treeParentParity η, lastTrueAxis η) := by decide
  have hmem_iff : ∀ (z : Site4D Nc) (ξ : Fin 4 → Bool) (μ : Fin 4),
      ((blockSite4D (Nf := Nf) z ξ, μ) : Link4D Nf) ∈
        treeLinkFinset (Nc := Nc) (Nf := Nf) ↔ IsTreeOff (ξ, μ) := by
    intro z ξ μ
    constructor
    · intro htr
      unfold treeLinkFinset at htr
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp htr
      unfold intraBlockTreeLink at ht
      have hpair : (blockSiteEquiv hNf) (t.coarse, treeParentParity t.parity.1) =
          (blockSiteEquiv hNf) (z, ξ) ∧ lastTrueAxis t.parity.1 = μ :=
        Prod.mk.inj ht
      have hzx := (blockSiteEquiv hNf).injective hpair.1
      have hξ : treeParentParity t.parity.1 = ξ := congrArg Prod.snd hzx
      rw [← hξ, ← hpair.2]
      exact hpar_tree t.parity.1
    · intro hpred
      exact mem_treeLinkFinset_of_tail_false z (ξ := ξ) (μ := μ)
        (fun ρ hρ ↦ by
          rcases eq_or_lt_of_le hρ with rfl | hlt
          · exact hpred.1
          · exact hpred.2 ρ hlt)
  let CellNT := { p : (Fin 4 → Bool) × Fin 4 // ¬ IsTreeOff p }
  have hcard49 : Fintype.card CellNT = 49 := by decide
  let eqv : ({ z : Site4D Nc // z ∈ Λ } × CellNT) ≃ NonTreeIn4D Nc Nf hNf Λ :=
    { toFun := fun ⟨⟨z, hz⟩, ⟨⟨ξ, μ⟩, hnot⟩⟩ ↦
        ⟨⟨(blockSite4D (Nf := Nf) z ξ, μ), fun htr ↦ hnot ((hmem_iff z ξ μ).mp htr)⟩,
          by rw [fineBlock4D_blockSite4D]; exact hz⟩
      invFun := fun ⟨⟨⟨y, μ⟩, hnot_tr⟩, hz_in⟩ ↦
        let q := (blockSiteEquiv hNf).symm y
        (⟨q.1, hz_in⟩,
         ⟨(q.2, μ), fun hpred ↦ hnot_tr (by
            have hy : blockSite4D (Nf := Nf) q.1 q.2 = y :=
              (blockSiteEquiv hNf).apply_symm_apply y
            rw [← hy]
            exact (hmem_iff q.1 q.2 μ).mpr hpred)⟩)
      left_inv := fun ⟨⟨z, hz⟩, ⟨⟨ξ, μ⟩, hnot⟩⟩ ↦ by
        have hsymm : (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) z ξ) = (z, ξ) :=
          (blockSiteEquiv hNf).symm_apply_apply (z, ξ)
        apply Prod.ext
        · apply Subtype.ext; dsimp only; exact congrArg Prod.fst hsymm
        · apply Subtype.ext; apply Prod.ext
          · dsimp only; exact congrArg Prod.snd hsymm
          · rfl
      right_inv := fun ⟨⟨⟨y, μ⟩, _⟩, _⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · exact (blockSiteEquiv hNf).apply_symm_apply y
        · rfl }
  rw [← Fintype.card_congr eqv, Fintype.card_prod, hcard49, Fintype.card_coe, mul_comm]

/-- Canonical index equivalence `NonTreeIn4D Nc Nf hNf Λ ≃ Fin (Fintype.card ...)`. -/
def regNonTreeIndexEquiv {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) :
    NonTreeIn4D Nc Nf hNf Λ ≃ Fin (Fintype.card (NonTreeIn4D Nc Nf hNf Λ)) :=
  Fintype.equivFin (NonTreeIn4D Nc Nf hNf Λ)

/-- Zero-extended embedding `(Fin D_Λ → ℝ) → (Fin D → ℝ)` copying each interior
    `m`-slice of `x_Λ` onto its matching non-tree link in `Λ` and setting `0` on all exterior
    non-tree links in `Λᶜ`. -/
def embedRegChartVec {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ) :
    Fin (blockFibreDim L Nc Nf) → ℝ := fun idx ↦
  let m := blockFibreLieDim L
  have hm_pos : 0 < m := by
    have h3 : 3 ≤ Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L)) :=
      three_le_finrank_lieTangent L
    change 0 < Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L))
    omega
  let k : Fin (Fintype.card (NonTreeLink4D Nc Nf)) :=
    ⟨idx.1 / m, (Nat.div_lt_iff_lt_mul hm_pos).mpr idx.2⟩
  let j : Fin m := ⟨idx.1 % m, Nat.mod_lt idx.1 hm_pos⟩
  let w := (nonTreeIndexEquiv Nc Nf).symm k
  if hw : fineBlock4D hNf w.1.1 ∈ Λ then
    coordBlockSlice x_Λ (regNonTreeIndexEquiv hNf Λ ⟨w, hw⟩) j
  else 0

theorem coordBlockSlice_embedRegChartVec_in
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ)
    (w : NonTreeLink4D Nc Nf) (hw : fineBlock4D hNf w.1.1 ∈ Λ) :
    coordBlockSlice (embedRegChartVec L hNf Λ x_Λ) (nonTreeIndexEquiv Nc Nf w) =
      coordBlockSlice x_Λ (regNonTreeIndexEquiv hNf Λ ⟨w, hw⟩) := by
  have hm_pos : 0 < blockFibreLieDim L := by
    have h3 : 3 ≤ Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L)) :=
      three_le_finrank_lieTangent L
    change 0 < Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L))
    omega
  funext j
  let idx : Fin (blockFibreDim L Nc Nf) :=
    ⟨(nonTreeIndexEquiv Nc Nf w).1 * blockFibreLieDim L + j.1, by
      have hk : (nonTreeIndexEquiv Nc Nf w).1 + 1 ≤
          Fintype.card (NonTreeLink4D Nc Nf) := (nonTreeIndexEquiv Nc Nf w).2
      have hj : j.1 < blockFibreLieDim L := j.2
      have hmul := Nat.mul_le_mul_right (blockFibreLieDim L) hk
      change (nonTreeIndexEquiv Nc Nf w).1 * blockFibreLieDim L + j.1 <
        Fintype.card (NonTreeLink4D Nc Nf) * blockFibreLieDim L
      nlinarith⟩
  change embedRegChartVec L hNf Λ x_Λ idx =
    coordBlockSlice x_Λ (regNonTreeIndexEquiv hNf Λ ⟨w, hw⟩) j
  unfold embedRegChartVec
  dsimp only
  generalize hk_g :
    (⟨idx.1 / blockFibreLieDim L, _⟩ : Fin (Fintype.card (NonTreeLink4D Nc Nf))) = k_g
  have hk_val : k_g = nonTreeIndexEquiv Nc Nf w := by
    rw [← hk_g]; apply Fin.ext
    dsimp only [idx]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt j.2, Nat.zero_add]
  subst hk_val
  rw [(nonTreeIndexEquiv Nc Nf).symm_apply_apply w, dite_eq_left hw]
  congr 1
  apply Fin.ext
  dsimp only [idx]
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]

theorem coordBlockSlice_embedRegChartVec_out
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ)
    (w : NonTreeLink4D Nc Nf) (hw : fineBlock4D hNf w.1.1 ∉ Λ) :
    coordBlockSlice (embedRegChartVec L hNf Λ x_Λ) (nonTreeIndexEquiv Nc Nf w) = 0 := by
  have hm_pos : 0 < blockFibreLieDim L := by
    have h3 : 3 ≤ Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L)) :=
      three_le_finrank_lieTangent L
    change 0 < Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L))
    omega
  funext j
  let idx : Fin (blockFibreDim L Nc Nf) :=
    ⟨(nonTreeIndexEquiv Nc Nf w).1 * blockFibreLieDim L + j.1, by
      have hk : (nonTreeIndexEquiv Nc Nf w).1 + 1 ≤
          Fintype.card (NonTreeLink4D Nc Nf) := (nonTreeIndexEquiv Nc Nf w).2
      have hj : j.1 < blockFibreLieDim L := j.2
      have hmul := Nat.mul_le_mul_right (blockFibreLieDim L) hk
      change (nonTreeIndexEquiv Nc Nf w).1 * blockFibreLieDim L + j.1 <
        Fintype.card (NonTreeLink4D Nc Nf) * blockFibreLieDim L
      nlinarith⟩
  change embedRegChartVec L hNf Λ x_Λ idx = 0
  unfold embedRegChartVec
  dsimp only
  generalize hk_g :
    (⟨idx.1 / blockFibreLieDim L, _⟩ : Fin (Fintype.card (NonTreeLink4D Nc Nf))) = k_g
  have hk_val : k_g = nonTreeIndexEquiv Nc Nf w := by
    rw [← hk_g]; apply Fin.ext
    dsimp only [idx]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt j.2, Nat.zero_add]
  subst hk_val
  rw [(nonTreeIndexEquiv Nc Nf).symm_apply_apply w, dite_eq_right hw]

theorem embedRegChartVec_laws
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) :
    Continuous (embedRegChartVec L hNf Λ) ∧
    (∀ x_Λ y_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ,
      embedRegChartVec L hNf Λ (x_Λ + y_Λ) =
        embedRegChartVec L hNf Λ x_Λ + embedRegChartVec L hNf Λ y_Λ) ∧
    (∀ (c : ℝ) (x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ),
      embedRegChartVec L hNf Λ (c • x_Λ) = c • embedRegChartVec L hNf Λ x_Λ) ∧
    (∀ {r_sf : ℝ}, 0 ≤ r_sf →
      ∀ x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ,
        (∀ i, x_Λ i ∈ Set.Icc (-r_sf) r_sf) →
        ∀ i, embedRegChartVec L hNf Λ x_Λ i ∈ Set.Icc (-r_sf) r_sf) ∧
    (∀ v_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ,
      (∑ i : Fin (blockFibreDim L Nc Nf), (embedRegChartVec L hNf Λ v_Λ i) ^ 2) =
        ∑ i : Fin (regBlockFibreDim L hNf Λ), (v_Λ i) ^ 2) ∧
    (∀ (V_bg : Link4D Nf → carrierRange L)
      (v_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ) (e : Link4D Nf),
      fineBlock4D hNf e.1 ∉ Λ →
      blockFibreLieField L Nc Nf (embedRegChartVec L hNf Λ v_Λ) e = 0 ∧
      blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ v_Λ) e = V_bg e) := by
  let m := blockFibreLieDim L
  have hm_pos : 0 < m := by
    have h3 : 3 ≤ Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L)) :=
      three_le_finrank_lieTangent L
    change 0 < Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L))
    omega
  have hc : Continuous (embedRegChartVec L hNf Λ) := by
    refine continuous_pi fun idx ↦ ?_
    unfold embedRegChartVec coordBlockSlice
    dsimp only
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
  have hadd : ∀ x_Λ y_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ,
      embedRegChartVec L hNf Λ (x_Λ + y_Λ) =
        embedRegChartVec L hNf Λ x_Λ + embedRegChartVec L hNf Λ y_Λ := fun x_Λ y_Λ ↦ by
    funext idx
    change embedRegChartVec L hNf Λ (x_Λ + y_Λ) idx =
      embedRegChartVec L hNf Λ x_Λ idx + embedRegChartVec L hNf Λ y_Λ idx
    unfold embedRegChartVec coordBlockSlice
    dsimp only
    split_ifs
    · rfl
    · simp
  have hsmul : ∀ (c : ℝ) (x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ),
      embedRegChartVec L hNf Λ (c • x_Λ) = c • embedRegChartVec L hNf Λ x_Λ :=
    fun c x_Λ ↦ by
    funext idx
    change embedRegChartVec L hNf Λ (c • x_Λ) idx =
      c * embedRegChartVec L hNf Λ x_Λ idx
    unfold embedRegChartVec coordBlockSlice
    dsimp only
    split_ifs
    · rfl
    · simp
  have hbox : ∀ {r_sf : ℝ}, 0 ≤ r_sf →
      ∀ x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ,
        (∀ i, x_Λ i ∈ Set.Icc (-r_sf) r_sf) →
        ∀ i, embedRegChartVec L hNf Λ x_Λ i ∈ Set.Icc (-r_sf) r_sf :=
    fun {r_sf} hrsf x_Λ hx idx ↦ by
      unfold embedRegChartVec coordBlockSlice
      dsimp only
      split_ifs
      · exact hx _
      · exact ⟨by linarith, hrsf⟩
  let hpairEqv : ∀ K₀ : ℕ, Fin K₀ × Fin m ≃ Fin (K₀ * m) := fun K₀ ↦
    { toFun := fun p ↦ ⟨p.1.1 * m + p.2.1, by
        have hk : p.1.1 + 1 ≤ K₀ := p.1.2
        have hj : p.2.1 < m := p.2.2
        have hmul : (p.1.1 + 1) * m ≤ K₀ * m := Nat.mul_le_mul_right m hk
        nlinarith⟩
      invFun := fun idx ↦
        (⟨idx.1 / m, (Nat.div_lt_iff_lt_mul hm_pos).mpr idx.2⟩,
         ⟨idx.1 % m, Nat.mod_lt idx.1 hm_pos⟩)
      left_inv := fun ⟨k, j⟩ ↦ by
        apply Prod.ext <;> apply Fin.ext <;> dsimp only
        · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos,
            Nat.div_eq_of_lt j.2, Nat.zero_add]
        · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
      right_inv := fun idx ↦ by
        apply Fin.ext; dsimp only
        rw [Nat.mul_comm (idx.1 / m) m, Nat.div_add_mod] }
  have hnorm : ∀ v_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ,
      (∑ i : Fin (blockFibreDim L Nc Nf), (embedRegChartVec L hNf Λ v_Λ i) ^ 2) =
        ∑ i : Fin (regBlockFibreDim L hNf Λ), (v_Λ i) ^ 2 := fun v_Λ ↦ by
    let K := Fintype.card (NonTreeLink4D Nc Nf)
    let K_Λ := Fintype.card (NonTreeIn4D Nc Nf hNf Λ)
    have hlhs : (∑ i : Fin (blockFibreDim L Nc Nf), (embedRegChartVec L hNf Λ v_Λ i) ^ 2) =
        ∑ w : NonTreeLink4D Nc Nf, ∑ j : Fin m,
          (coordBlockSlice (embedRegChartVec L hNf Λ v_Λ)
            (nonTreeIndexEquiv Nc Nf w) j) ^ 2 := by
      rw [← Equiv.sum_comp (hpairEqv K)
        (fun i : Fin (K * m) ↦ (embedRegChartVec L hNf Λ v_Λ i) ^ 2),
        Fintype.sum_prod_type]
      exact (Equiv.sum_comp (nonTreeIndexEquiv Nc Nf)
        (fun k : Fin K ↦ ∑ j : Fin m,
          (coordBlockSlice (embedRegChartVec L hNf Λ v_Λ) k j) ^ 2)).symm
    have hrhs : (∑ i : Fin (regBlockFibreDim L hNf Λ), (v_Λ i) ^ 2) =
        ∑ u : NonTreeIn4D Nc Nf hNf Λ, ∑ j : Fin m,
          (coordBlockSlice v_Λ (regNonTreeIndexEquiv hNf Λ u) j) ^ 2 := by
      rw [← Equiv.sum_comp (hpairEqv K_Λ) (fun i : Fin (K_Λ * m) ↦ (v_Λ i) ^ 2),
        Fintype.sum_prod_type]
      exact (Equiv.sum_comp (regNonTreeIndexEquiv hNf Λ)
        (fun k : Fin K_Λ ↦ ∑ j : Fin m, (coordBlockSlice v_Λ k j) ^ 2)).symm
    rw [hlhs, hrhs]
    have hsplit : (∑ w : NonTreeLink4D Nc Nf, ∑ j : Fin m,
          (coordBlockSlice (embedRegChartVec L hNf Λ v_Λ)
            (nonTreeIndexEquiv Nc Nf w) j) ^ 2) =
        ∑ w : NonTreeLink4D Nc Nf,
          if hw : fineBlock4D hNf w.1.1 ∈ Λ then
            ∑ j : Fin m, (coordBlockSlice v_Λ (regNonTreeIndexEquiv hNf Λ ⟨w, hw⟩) j) ^ 2
          else 0 := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : fineBlock4D hNf w.1.1 ∈ Λ
      · rw [dite_eq_left hw, coordBlockSlice_embedRegChartVec_in L hNf Λ v_Λ w hw]
      · rw [dite_eq_right hw, coordBlockSlice_embedRegChartVec_out L hNf Λ v_Λ w hw]
        simp
    rw [hsplit]
    let eqvSplit := Equiv.sumCompl (fun w : NonTreeLink4D Nc Nf ↦ fineBlock4D hNf w.1.1 ∈ Λ)
    rw [← Equiv.sum_comp eqvSplit, Fintype.sum_sum_type]
    have h1 : (∑ u : NonTreeIn4D Nc Nf hNf Λ,
          if hw : fineBlock4D hNf (eqvSplit (Sum.inl u)).1.1 ∈ Λ then
            ∑ j : Fin m, (coordBlockSlice v_Λ
              (regNonTreeIndexEquiv hNf Λ ⟨eqvSplit (Sum.inl u), hw⟩) j) ^ 2
          else 0) =
        ∑ u : NonTreeIn4D Nc Nf hNf Λ,
          ∑ j : Fin m, (coordBlockSlice v_Λ (regNonTreeIndexEquiv hNf Λ u) j) ^ 2 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      change (if hw : fineBlock4D hNf u.1.1.1 ∈ Λ then
          ∑ j : Fin m, (coordBlockSlice v_Λ (regNonTreeIndexEquiv hNf Λ ⟨u.1, hw⟩) j) ^ 2
        else 0) = _
      rw [dite_eq_left u.2]
    have h2 : (∑ v : NonTreeOut4D Nc Nf hNf Λ,
          if hw : fineBlock4D hNf (eqvSplit (Sum.inr v)).1.1 ∈ Λ then
            ∑ j : Fin m, (coordBlockSlice v_Λ
              (regNonTreeIndexEquiv hNf Λ ⟨eqvSplit (Sum.inr v), hw⟩) j) ^ 2
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      change (if hw : fineBlock4D hNf v.1.1.1 ∈ Λ then
          ∑ j : Fin m, (coordBlockSlice v_Λ (regNonTreeIndexEquiv hNf Λ ⟨v.1, hw⟩) j) ^ 2
        else 0) = 0
      rw [dite_eq_right v.2]
    rw [h1, h2, add_zero]
  have hext : ∀ (V_bg : Link4D Nf → carrierRange L)
      (v_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ) (e : Link4D Nf),
      fineBlock4D hNf e.1 ∉ Λ →
      blockFibreLieField L Nc Nf (embedRegChartVec L hNf Λ v_Λ) e = 0 ∧
      blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ v_Λ) e = V_bg e :=
    fun V_bg v_Λ e hout ↦ by
      have heucl0 : blockFibreEuclField L Nc Nf (embedRegChartVec L hNf Λ v_Λ) e = 0 := by
        unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
        by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
        · rw [dite_eq_left he,
            coordBlockSlice_embedRegChartVec_out L hNf Λ v_Λ ⟨e, he⟩ hout]
          rfl
        · rw [dite_eq_right he]
      refine ⟨?_, ?_⟩
      · unfold blockFibreLieField
        rw [heucl0, map_zero]; rfl
      · unfold blockFibreGroupField
        rw [heucl0, expEucl_zero, mul_one]
  exact ⟨hc, hadd, hsmul, hbox, hnorm, hext⟩

/-- Regional intra-block-gauge-invariant Lie-chart event on `Link4D Nf → G`: asks Lie-cube chart
    membership around `W_bg_Λ` **only** on interior non-tree links `w ∈ NonTreeIn4D Nc Nf hNf Λ`
    (leaving exterior non-tree links `w ∉ Λ` completely unrestricted). -/
def regNonTreeChartEvent4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G) (r_sf : ℝ) : Set (Link4D Nf → G) :=
  { U : Link4D Nf → G |
    ∀ u : NonTreeIn4D Nc Nf hNf Λ,
      carrierOnto L (treeGaugeFixedNonTree hNf U u.1) ∈
        (fun g : carrierRange L ↦ carrierOnto L (W_bg_Λ u) * g) ''
          expCubeSet (carrierRange L) (isClosed_carrierRange L) r_sf }

/-- Regional curved chart negative log-density on `[-r_sf, r_sf]^{D_Λ}` conditioned on exterior
    non-tree configuration `W_out` and coarse field `V`: evaluates `stapledChartNegLogDensity` at
    the patched background `patchNonTree hNf Λ W_bg_Λ W_out` and zero-extended fluctuation
    `embedRegChartVec L hNf Λ x_Λ` (since exterior coordinates of `embedRegChartVec` are `0` where
    `log(max 2^{-m} (haarExpJacobian 0)) = log 1 = 0`, its Jacobian sum reduces identically to
    `NonTreeIn4D Nc Nf hNf Λ`). -/
def regStapledChartNegLogDensity
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (V : Link4D Nc → G)
    (x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ) : ℝ :=
  stapledChartNegLogDensity L Nc Nf a β (patchNonTree hNf Λ W_bg_Λ W_out) V
    (embedRegChartVec L hNf Λ x_Λ)

/-- Degenerate `Λ = Finset.univ` coincidence: `regNonTreeChartEvent4D` at `Λ = Finset.univ` is
    literally Root 842's global `nonTreeChartEvent4D`. -/
theorem regNonTreeChartEvent4D_univ_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (W_bg : NonTreeLink4D Nc Nf → G) (r_sf : ℝ) :
    regNonTreeChartEvent4D L hNf Finset.univ (fun u ↦ W_bg u.1) r_sf =
      nonTreeChartEvent4D L hNf W_bg r_sf := by
  ext U
  unfold regNonTreeChartEvent4D nonTreeChartEvent4D
  constructor
  · intro h w
    exact h ⟨w, Finset.mem_univ _⟩
  · intro h u
    exact h u.1

private lemma cubeIterIntegral_eq_boxIterIntegral_lbrc :
    ∀ (n : ℕ) (a b : ℝ) (f : (Fin n → ℝ) → ℝ),
      cubeIterIntegral n a b f = boxIterIntegral n a b f
  | 0, _, _, _ => rfl
  | d + 1, a, b, f => by
      simp only [cubeIterIntegral, boxIterIntegral]
      congr 1; funext x₀
      exact cubeIterIntegral_eq_boxIterIntegral_lbrc d a b (fun xs ↦ f (Fin.cons x₀ xs))

private lemma cont_boxIterIntegral_param_lbrc (P : Type*) [TopologicalSpace P] :
    ∀ (n : ℕ) (a b : ℝ) (h_j : P → (Fin n → ℝ) → ℝ),
      Continuous (Function.uncurry h_j) →
      Continuous (fun p : P ↦ boxIterIntegral n a b (h_j p))
  | 0, _, _, _, hhj => by
      dsimp only [boxIterIntegral]
      exact hhj.comp (Continuous.prodMk continuous_id
        (continuous_const : Continuous fun _ : P ↦ (Fin.elim0 : Fin 0 → ℝ)))
  | d + 1, a, b, h_j, hhj => by
      dsimp only [boxIterIntegral]
      let h_next : (P × ℝ) → (Fin d → ℝ) → ℝ :=
        fun q xs ↦ h_j q.1 (Fin.cons q.2 xs)
      have hh_next : Continuous (Function.uncurry h_next) := by
        refine hhj.comp (Continuous.prodMk (continuous_fst.comp continuous_fst) ?_)
        refine continuous_pi fun idx ↦ ?_
        refine Fin.cases ?_ (fun j ↦ ?_) idx
        · exact continuous_snd.comp continuous_fst
        · exact (continuous_apply j).comp continuous_snd
      have hstep : Continuous (fun q : P × ℝ ↦ boxIterIntegral d a b (h_next q)) :=
        cont_boxIterIntegral_param_lbrc (P × ℝ) d a b h_next hh_next
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (p : P) (t : ℝ) ↦
          boxIterIntegral d a b (fun xs ↦ h_j p (Fin.cons t xs)))
        hstep a b

private lemma boxIterIntegral_nonneg_lbrc :
    ∀ (n : ℕ) {a b : ℝ} (_hab : a ≤ b) {f : (Fin n → ℝ) → ℝ},
      (∀ x : Fin n → ℝ, 0 ≤ f x) → 0 ≤ boxIterIntegral n a b f
  | 0, _, _, _, _, hf => hf _
  | d + 1, _, _, hab, _, hf => by
      dsimp only [boxIterIntegral]
      exact intervalIntegral.integral_nonneg hab fun x₀ _ ↦
        boxIterIntegral_nonneg_lbrc d hab (fun xs ↦ hf (Fin.cons x₀ xs))

private lemma boxIterIntegral_pos_lbrc :
    ∀ (n : ℕ) {a b : ℝ} (_hab : a < b) {f : (Fin n → ℝ) → ℝ},
      Continuous f → (∀ x : Fin n → ℝ, 0 < f x) → 0 < boxIterIntegral n a b f
  | 0, _, _, _, _, _, hf_pos => hf_pos _
  | d + 1, a, b, hab, f, hf_c, hf_pos => by
      dsimp only [boxIterIntegral]
      let h_unc : (ℝ → (Fin d → ℝ) → ℝ) := fun x₀ xs ↦ f (Fin.cons x₀ xs)
      have hh_unc : Continuous (Function.uncurry h_unc) := by
        refine hf_c.comp (continuous_pi fun idx ↦ ?_)
        refine Fin.cases ?_ (fun j ↦ ?_) idx
        · exact continuous_fst
        · exact (continuous_apply j).comp continuous_snd
      have hg_c : Continuous (fun x₀ : ℝ ↦ boxIterIntegral d a b (h_unc x₀)) :=
        cont_boxIterIntegral_param_lbrc ℝ d a b h_unc hh_unc
      exact intervalIntegral.integral_pos hab hg_c.continuousOn
        (fun x₀ _ ↦ (boxIterIntegral_pos_lbrc d hab
          (hh_unc.comp (Continuous.prodMk
            (continuous_const : Continuous fun _ : Fin d → ℝ ↦ x₀) continuous_id))
          (fun xs ↦ hf_pos (Fin.cons x₀ xs))).le)
        ⟨a, Set.left_mem_Icc.mpr hab.le,
          boxIterIntegral_pos_lbrc d hab
            (hh_unc.comp (Continuous.prodMk
              (continuous_const : Continuous fun _ : Fin d → ℝ ↦ a) continuous_id))
            (fun xs ↦ hf_pos (Fin.cons a xs))⟩

private lemma boxIterIntegral_congr_on_lbrc :
    ∀ (n : ℕ) {a b : ℝ} (_hab : a ≤ b) {f g : (Fin n → ℝ) → ℝ},
      Continuous f → Continuous g →
      (∀ x : Fin n → ℝ, (∀ i : Fin n, x i ∈ Set.Icc a b) → f x = g x) →
      boxIterIntegral n a b f = boxIterIntegral n a b g
  | 0, _, _, _, _, _, _, _, hfg => hfg Fin.elim0 fun i ↦ i.elim0
  | d + 1, a, b, hab, f, g, hf, hg, hfg => by
      dsimp only [boxIterIntegral]
      refine intervalIntegral.integral_congr fun x₀ hx₀ ↦ ?_
      rw [Set.uIcc_of_le hab] at hx₀
      have hc_cons :
          Continuous (fun xs : Fin d → ℝ ↦ @Fin.cons d (fun _ ↦ ℝ) x₀ xs) := by
        refine continuous_pi fun i ↦ ?_
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · exact continuous_const
        · exact continuous_apply j
      refine boxIterIntegral_congr_on_lbrc d hab (hf.comp hc_cons) (hg.comp hc_cons)
        fun xs hxs ↦ hfg (Fin.cons x₀ xs) fun i ↦ ?_
      refine Fin.cases hx₀ (fun j ↦ hxs j) i

private lemma continuous_boxProbExpect_param_lbrc (P : Type*) [TopologicalSpace P]
    (D : ℕ) {a b : ℝ} (hab : a < b)
    (W_p φ_p : P → (Fin D → ℝ) → ℝ)
    (hW_c : Continuous (Function.uncurry W_p))
    (hφ_c : Continuous (Function.uncurry φ_p)) :
    Continuous (fun p : P ↦ boxProbExpect D a b (W_p p) (φ_p p)) := by
  unfold boxProbExpect
  have hexp_raw := Real.continuous_exp.comp hW_c.neg
  have hmul_raw := hφ_c.mul hexp_raw
  have hnum_c : Continuous (fun p : P ↦
      boxIterIntegral D a b (fun x ↦ φ_p p x * Real.exp (-W_p p x))) :=
    cont_boxIterIntegral_param_lbrc P D a b
      (fun p x ↦ φ_p p x * Real.exp (-W_p p x)) hmul_raw
  have hden_c : Continuous (fun p : P ↦
      boxIterIntegral D a b (fun x ↦ Real.exp (-W_p p x))) :=
    cont_boxIterIntegral_param_lbrc P D a b
      (fun p x ↦ Real.exp (-W_p p x)) hexp_raw
  refine hnum_c.div hden_c fun p ↦ ?_
  have hslice_raw := hexp_raw.comp
    ((continuous_const : Continuous fun _ : Fin D → ℝ ↦ p).prodMk continuous_id)
  exact (boxIterIntegral_pos_lbrc D hab
    (f := fun x ↦ Real.exp (-W_p p x)) hslice_raw fun _ ↦ Real.exp_pos _).ne'

private lemma exp_neg_regStapledChartNegLogDensity_on_box_lbrc
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (V : Link4D Nc → G)
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ)
    (hx_Λ : ∀ i : Fin (regBlockFibreDim L hNf Λ), x_Λ i ∈ Set.Icc (-r_sf) r_sf) :
    let H := carrierRange L
    let hCl := isClosed_carrierRange L
    let V_bg := nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)
    Real.exp (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V x_Λ) =
      stapledBlockKer H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
          (blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ x_Λ))
          (fun ℓ ↦ carrierOnto L (V ℓ)) *
        wilsonBoltzmann4D (matrixPlaq L) β
          (blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ x_Λ)) *
        ∏ k : Fin (Fintype.card (NonTreeIn4D Nc Nf hNf Λ)),
          haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x_Λ k))) := by
  intro H hCl V_bg
  let m := blockFibreLieDim L
  let K := Fintype.card (NonTreeLink4D Nc Nf)
  let K_Λ := Fintype.card (NonTreeIn4D Nc Nf hNf Λ)
  let D := blockFibreDim L Nc Nf
  let eqvIn := regNonTreeIndexEquiv hNf Λ
  let eqvNT := nonTreeIndexEquiv Nc Nf
  have hH_cont : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  obtain ⟨_, _, _, hemb_box, _, _⟩ := embedRegChartVec_laws L hNf Λ
  set x := embedRegChartVec L hNf Λ x_Λ
  have hx : ∀ i : Fin D, x i ∈ Set.Icc (-r_sf) r_sf := hemb_box hr_pos.le x_Λ hx_Λ
  have hnorm_k : ∀ k : Fin K,
      frobNorm (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k))).1 ≤ 1 / 10 := by
    intro k
    rw [frobNorm_chartToLie]
    have hsq : ‖WithLp.toLp 2 (coordBlockSlice x k)‖ ^ 2 ≤
        (Real.sqrt (m : ℝ) * r_sf) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
      calc ∑ i : Fin m, (coordBlockSlice x k i) ^ 2
          = ∑ i : Fin m, |coordBlockSlice x k i| ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
        _ ≤ ∑ _i : Fin m, r_sf ^ 2 :=
            Finset.sum_le_sum fun i _ ↦
              pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hx _)) 2
        _ = (m : ℝ) * r_sf ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) hr_pos.le)).2.trans
      (hr_lt.le.trans (haarChartRadius_le_tenth H hCl))
  unfold regStapledChartNegLogDensity stapledChartNegLogDensity
  dsimp only
  change Real.exp (-((-wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg x)) -
      Real.log (stapledBlockKer H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
        (blockFibreGroupField L Nc Nf V_bg x) (fun ℓ ↦ carrierOnto L (V ℓ))) -
      ∑ k : Fin K, Real.log (max ((1 / 2 : ℝ) ^ m)
        (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k))))))) = _
  have hsum_eq : (∑ k : Fin K, Real.log (max ((1 / 2 : ℝ) ^ m)
        (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k)))))) =
      ∑ k : Fin K, Real.log
        (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k)))) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [max_eq_right (inv_two_pow_le_haarExpJacobian (hnorm_k k))]
  rw [hsum_eq]
  set A_w := wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg x)
  set L_k := Real.log (stapledBlockKer H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
    (blockFibreGroupField L Nc Nf V_bg x) (fun ℓ ↦ carrierOnto L (V ℓ)))
  set S_j := ∑ k : Fin K, Real.log
    (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k))))
  have halg : -(-A_w - L_k - S_j) = L_k + A_w + S_j := by ring
  rw [halg, Real.exp_add, Real.exp_add,
    Real.exp_log (stapledBlockKer_pos H hH_cont a _ _), Real.exp_sum]
  unfold wilsonBoltzmann4D
  congr 1
  rw [Finset.prod_congr rfl (fun k _ ↦ Real.exp_log (haarExpJacobian_pos (hnorm_k k))),
    ← Equiv.prod_comp eqvNT
      (fun k : Fin K ↦
        haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k)))),
    ← Equiv.prod_comp eqvIn
      (fun k : Fin K_Λ ↦ haarExpJacobian
        (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x_Λ k))))]
  have hprod_split : (∏ w : NonTreeLink4D Nc Nf,
        haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x (eqvNT w))))) =
      ∏ w : NonTreeLink4D Nc Nf,
        if hw : fineBlock4D hNf w.1.1 ∈ Λ then
          haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice x_Λ (eqvIn ⟨w, hw⟩))))
        else 1 := by
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    by_cases hw : fineBlock4D hNf w.1.1 ∈ Λ
    · rw [dite_eq_left hw]
      dsimp only [x, eqvNT]
      rw [coordBlockSlice_embedRegChartVec_in L hNf Λ x_Λ w hw]
    · rw [dite_eq_right hw]
      dsimp only [x, eqvNT]
      rw [coordBlockSlice_embedRegChartVec_out L hNf Λ x_Λ w hw]
      have h0 : (WithLp.toLp 2 (0 : Fin m → ℝ)) = 0 := by ext j; rfl
      rw [h0, map_zero, haarExpJacobian_zero]
  rw [hprod_split]
  let eqvSplit := Equiv.sumCompl (fun w : NonTreeLink4D Nc Nf ↦ fineBlock4D hNf w.1.1 ∈ Λ)
  rw [← Equiv.prod_comp eqvSplit, Fintype.prod_sum_type]
  have hp1 : (∏ u : NonTreeIn4D Nc Nf hNf Λ,
        if hw : fineBlock4D hNf (eqvSplit (Sum.inl u)).1.1 ∈ Λ then
          haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice x_Λ (eqvIn ⟨eqvSplit (Sum.inl u), hw⟩))))
        else 1) =
      ∏ u : NonTreeIn4D Nc Nf hNf Λ,
        haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x_Λ (eqvIn u)))) := by
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    change (if hw : fineBlock4D hNf u.1.1.1 ∈ Λ then
        haarExpJacobian (chartToLie H hCl
          (WithLp.toLp 2 (coordBlockSlice x_Λ (eqvIn ⟨u.1, hw⟩))))
      else 1) = _
    rw [dite_eq_left u.2]
  have hp2 : (∏ v : NonTreeOut4D Nc Nf hNf Λ,
        if hw : fineBlock4D hNf (eqvSplit (Sum.inr v)).1.1 ∈ Λ then
          haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice x_Λ (eqvIn ⟨eqvSplit (Sum.inr v), hw⟩))))
        else 1) = 1 := by
    refine Finset.prod_eq_one fun v _ ↦ ?_
    change (if hw : fineBlock4D hNf v.1.1.1 ∈ Λ then
        haarExpJacobian (chartToLie H hCl
          (WithLp.toLp 2 (coordBlockSlice x_Λ (eqvIn ⟨v.1, hw⟩))))
      else 1) = 1
    rw [dite_eq_right v.2]
  rw [hp1, hp2, mul_one]

private lemma continuous_regBlockFibreGroupField_x_lbrc
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_bg : Link4D Nf → carrierRange L) :
    Continuous
      (fun x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦
        blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ x_Λ)) := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := blockFibreLieDim L
  let K := Fintype.card (NonTreeLink4D Nc Nf)
  let D := blockFibreDim L Nc Nf
  have hemb_c := (embedRegChartVec_laws L hNf Λ).1
  have hslice_all : ∀ k : Fin K,
      Continuous (fun x : Fin D → ℝ ↦ WithLp.toLp 2 (coordBlockSlice x k)) :=
    fun k ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_apply _)
  have hgrp_full_c : Continuous (blockFibreGroupField L Nc Nf V_bg) := by
    refine continuous_pi fun e ↦ ?_
    unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_eq_left he]
      exact continuous_const.mul
        ((continuous_expEucl H hCl).comp (hslice_all (nonTreeIndexEquiv Nc Nf ⟨e, he⟩)))
    · simp_rw [dite_eq_right he]; exact continuous_const
  exact hgrp_full_c.comp hemb_c

set_option maxHeartbeats 800000 in
-- Regional product-Haar / Lie-chart pullback exceeds the default 200,000-heartbeat `whnf` limit
-- under `mathlibStandardSet` (same post-elaboration `whnf` pass as Root 844 `TSCM2`).
/-- **`LBRC2a` (`condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect`):**
    Localized **Root 842** conditional chart law on any block region `Λ : Finset (Site4D Nc)` —
    stated simultaneously for the one-step conditional fluctuation law `condFluctExpect` and for
    `ymExpect4D` (`SBCL1` `coarseGibbsMean4D` marginalization over `V`):
    for every `W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G`, `0 < r_sf` with
    `√m * r_sf < haarChartRadius H hCl`, and continuous
    `Ψ_H : (NonTreeOut4D Nc Nf hNf Λ → G) → (Link4D Nf → carrierRange L) → ℝ`
    intra-block-gauge-invariant in its second argument, restricting `condFluctExpect` (and
    `ymExpect4D`) to `regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf` integrates out `W_in` on
    `[-r_sf, r_sf]^{D_Λ}` against `regStapledChartNegLogDensity ... W_out V` while averaging over
    `Z_box(W_out, V)` on `nonTreeOutHaar4D`. -/
theorem condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L)) :
    let H := carrierRange L
    let hCl := isClosed_carrierRange L
    let K_Λ := Fintype.card (NonTreeIn4D Nc Nf hNf Λ)
    let D_Λ := regBlockFibreDim L hNf Λ
    let G_reg := regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf
    let outProj : (Link4D Nf → G) → (NonTreeOut4D Nc Nf hNf Λ → G) :=
      fun U v ↦ treeGaugeFixedNonTree hNf U v.1
    let Z_box : (NonTreeOut4D Nc Nf hNf Λ → G) → (Link4D Nc → G) → ℝ :=
      fun W_out V ↦
        (haarChartConst H hCl) ^ K_Λ *
          boxIterIntegral D_Λ (-r_sf) r_sf
            (fun x_Λ ↦ Real.exp
              (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V x_Λ))
    MeasurableSet G_reg ∧
    Continuous outProj ∧
    (∀ (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (V : Link4D Nc → G),
      0 < Z_box W_out V ∧
      Continuous (regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V)) ∧
    (∀ {S_out : Set (NonTreeOut4D Nc Nf hNf Λ → G)}, MeasurableSet S_out →
      ∀ {Ψ_H : (NonTreeOut4D Nc Nf hNf Λ → G) → (Link4D Nf → H) → ℝ},
        Continuous (Function.uncurry Ψ_H) →
        (∀ (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (g : Site4D Nf → G),
          coarseGaugeOf (Nc := Nc) g = 1 →
          ∀ U : Link4D Nf → G,
            Ψ_H W_out (fun e ↦ carrierOnto L (gaugeTransform4D g U e)) =
              Ψ_H W_out (fun e ↦ carrierOnto L (U e))) →
        (∀ V : Link4D Nc → G,
          condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
              ((G_reg ∩ (outProj ⁻¹' S_out)).indicator
                fun U ↦ Ψ_H (outProj U) (fun e ↦ carrierOnto L (U e))) V =
            (∫ W_out in S_out,
              Z_box W_out V *
                boxProbExpect D_Λ (-r_sf) r_sf
                  (regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V)
                  (fun x_Λ ↦ Ψ_H W_out (blockFibreGroupField L Nc Nf
                    (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
                    (embedRegChartVec L hNf Λ x_Λ)))
              ∂(nonTreeOutHaar4D G Nc Nf hNf Λ)) /
              coarseBoltzmann4D G
                (stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a)
                L.carrier.wilsonPlaq β V) ∧
        ymExpect4D G L.carrier.wilsonPlaq β Nf
            ((G_reg ∩ (outProj ⁻¹' S_out)).indicator
              fun U ↦ Ψ_H (outProj U) (fun e ↦ carrierOnto L (U e))) =
          coarseGibbsMean4D G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
            (condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
              ((G_reg ∩ (outProj ⁻¹' S_out)).indicator
                fun U ↦ Ψ_H (outProj U) (fun e ↦ carrierOnto L (U e))))) := by
  intro H hCl K_Λ D_Λ G_reg outProj Z_box
  let m := blockFibreLieDim L
  have hlt : -r_sf < r_sf := by linarith
  have hs_cont : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hs_conj : ∀ h u : G, L.carrier.wilsonPlaq (h * u * h⁻¹) = L.carrier.wilsonPlaq u :=
    charPlaq_conj G L.carrier.rep
  have hH_cont : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  obtain ⟨hc_treeProj, htreeProj_inv, htreeProj_ext, _⟩ := treeGaugeFixedNonTree_props G hNf
  have houtProj_c : Continuous outProj :=
    continuous_pi fun v ↦ (continuous_apply v.1).comp hc_treeProj
  let eqvIn := regNonTreeIndexEquiv hNf Λ
  let ψ_in : (NonTreeIn4D Nc Nf hNf Λ → G) → (Fin K_Λ → H) :=
    fun W_in k ↦ carrierOnto L (W_in (eqvIn.symm k))
  have hψ_in_c : Continuous ψ_in :=
    continuous_pi fun k ↦ (continuous_carrierOnto L).comp (continuous_apply (eqvIn.symm k))
  have hψ_in_mp : MeasurePreserving ψ_in (nonTreeInHaar4D G Nc Nf hNf Λ)
      (Measure.pi fun _ : Fin K_Λ ↦ probHaar H) := by
    let ψ_1 : (NonTreeIn4D Nc Nf hNf Λ → G) → (NonTreeIn4D Nc Nf hNf Λ → H) :=
      fun W_in u ↦ carrierOnto L (W_in u)
    have hmp1 : MeasurePreserving ψ_1 (nonTreeInHaar4D G Nc Nf hNf Λ)
        (Measure.pi fun _ : NonTreeIn4D Nc Nf hNf Λ ↦ probHaar H) := by
      unfold nonTreeInHaar4D
      exact MeasureTheory.measurePreserving_pi _ _ fun _ ↦
        ⟨(continuous_carrierOnto L).measurable, probHaar_map_carrierOnto L⟩
    let me_k := MeasurableEquiv.piCongrLeft (fun _ : Fin K_Λ ↦ H) eqvIn
    have hmp2 : MeasurePreserving me_k
        (Measure.pi fun _ : NonTreeIn4D Nc Nf hNf Λ ↦ probHaar H)
        (Measure.pi fun _ : Fin K_Λ ↦ probHaar H) :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin K_Λ ↦ probHaar H) eqvIn
    have hcomp : me_k ∘ ψ_1 = ψ_in := by
      funext W_in k
      change (me_k (ψ_1 W_in)) k = carrierOnto L (W_in (eqvIn.symm k))
      have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin K_Λ ↦ H) eqvIn (ψ_1 W_in)
        (eqvIn.symm k)
      rwa [eqvIn.apply_symm_apply] at h
    simpa [hcomp] using hmp2.comp hmp1
  let U_bgK : Fin K_Λ → H := fun k ↦ carrierOnto L (W_bg_Λ (eqvIn.symm k))
  let S_K : Set (Fin K_Λ → H) :=
    { u : Fin K_Λ → H |
      ∀ k : Fin K_Λ, u k ∈ (fun g : H ↦ U_bgK k * g) '' expCubeSet H hCl r_sf }
  let S_in : Set (NonTreeIn4D Nc Nf hNf Λ → G) := ψ_in ⁻¹' S_K
  have hSK_m : MeasurableSet S_K :=
    (finPi_probHaar_leftMul_expCube_eq_cubeIterIntegral H hCl K_Λ U_bgK
      (F := fun _ ↦ 0) continuous_const hr_pos hr_lt).1
  have hSin_m : MeasurableSet S_in := hSK_m.preimage hψ_in_c.measurable
  let P_in : NonTreeLink4D Nc Nf → Prop := fun w ↦ fineBlock4D hNf w.1.1 ∈ Λ
  let me_nt := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : NonTreeLink4D Nc Nf ↦ G) P_in
  have hmp_nt : MeasurePreserving me_nt (nonTreeHaar4D G Nc Nf)
      ((nonTreeInHaar4D G Nc Nf hNf Λ).prod (nonTreeOutHaar4D G Nc Nf hNf Λ)) := by
    unfold nonTreeHaar4D nonTreeInHaar4D nonTreeOutHaar4D
    exact MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : NonTreeLink4D Nc Nf ↦ probHaar G) P_in
  have hme_nt_symm : ∀ p : (NonTreeIn4D Nc Nf hNf Λ → G) × (NonTreeOut4D Nc Nf hNf Λ → G),
      me_nt.symm p = patchNonTree hNf Λ p.1 p.2 := by
    rintro ⟨W_in, W_out⟩
    funext w
    by_cases hw : fineBlock4D hNf w.1.1 ∈ Λ
    · simp [me_nt, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
        patchNonTree, P_in, hw]
    · simp [me_nt, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
        patchNonTree, P_in, hw]
  have hGreg_inter_eq : ∀ S_out : Set (NonTreeOut4D Nc Nf hNf Λ → G),
      G_reg ∩ (outProj ⁻¹' S_out) =
        treeGaugeFixedNonTree hNf ⁻¹' (me_nt ⁻¹' (S_in ×ˢ S_out)) := fun S_out ↦ by
    ext U
    change ((∀ u : NonTreeIn4D Nc Nf hNf Λ,
        carrierOnto L (treeGaugeFixedNonTree hNf U u.1) ∈
          (fun g : H ↦ carrierOnto L (W_bg_Λ u) * g) '' expCubeSet H hCl r_sf) ∧
        outProj U ∈ S_out) ↔
      ((∀ k : Fin K_Λ,
        carrierOnto L (treeGaugeFixedNonTree hNf U (eqvIn.symm k).1) ∈
          (fun g : H ↦ carrierOnto L (W_bg_Λ (eqvIn.symm k)) * g) ''
            expCubeSet H hCl r_sf) ∧
        outProj U ∈ S_out)
    refine and_congr_left' ⟨fun h k ↦ h (eqvIn.symm k), fun h u ↦ ?_⟩
    have hu := h (eqvIn u)
    rwa [eqvIn.symm_apply_apply] at hu
  have hGreg_m : MeasurableSet G_reg := by
    have h1 : G_reg = G_reg ∩ (outProj ⁻¹' Set.univ) := (Set.inter_univ _).symm
    rw [h1, hGreg_inter_eq Set.univ]
    exact ((hSin_m.prod MeasurableSet.univ).preimage me_nt.measurable).preimage
      hc_treeProj.measurable
  obtain ⟨hemb_c, _, _, _, _, hemb_ext⟩ := embedRegChartVec_laws L hNf Λ
  have hWreg_c : ∀ (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (V : Link4D Nc → G),
      Continuous (regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V) :=
    fun W_out V ↦ by
      have hglob_c :=
        (condFluctExpect_and_ymExpect4D_chartEvent_eq_boxProbExpect L hNf a β
          (patchNonTree hNf Λ W_bg_Λ W_out) hr_pos hr_lt).2.1 V
      have hraw := hglob_c.comp hemb_c
      exact hraw
  have hexpW_c : ∀ (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (V : Link4D Nc → G),
      Continuous (fun x_Λ ↦
        Real.exp (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V x_Λ)) :=
    fun W_out V ↦ by
      have hraw := Real.continuous_exp.comp (hWreg_c W_out V).neg
      exact hraw
  have hZbox_pos : ∀ (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (V : Link4D Nc → G),
      0 < Z_box W_out V := fun W_out V ↦
    mul_pos (pow_pos (haarChartConst_pos H hCl) K_Λ)
      (boxIterIntegral_pos_lbrc D_Λ hlt (hexpW_c W_out V) fun _ ↦ Real.exp_pos _)
  refine ⟨hGreg_m, houtProj_c, fun W_out V ↦ ⟨hZbox_pos W_out V, hWreg_c W_out V⟩, ?_⟩
  intro S_out hSout_m Ψ_H hΨ_c hΨ_inv
  have hF_tup := houtProj_c.prodMk
    (continuous_pi fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e))
  have hF_raw := hΨ_c.comp hF_tup
  have hF_c : Continuous (fun U : Link4D Nf → G ↦
      Ψ_H (outProj U) (fun e ↦ carrierOnto L (U e))) := hF_raw
  have hym_tower := (ymExpect4D_indicator_eq_coarseGibbsMean_condFluctExpect
    (G := G) (Nf := Nf) (Nc := Nc) hs_cont a β
    (hGreg_m.inter (hSout_m.preimage houtProj_c.measurable)) hF_c).1
  refine ⟨fun V ↦ ?_, hym_tower⟩
  unfold condFluctExpect
  congr 1
  let Φ : (Link4D Nf → G) → ℝ := fun U ↦
    stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U V *
      wilsonBoltzmann4D L.carrier.wilsonPlaq β U *
      Ψ_H (outProj U) (fun e ↦ carrierOnto L (U e))
  have hΦ_cont : Continuous Φ :=
    ((continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs_cont a V).mul
      (continuous_wilsonBoltzmann4D G hs_cont β)).mul hF_c
  have hΦ_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, Φ (gaugeTransform4D g U) = Φ U := fun g hgc U ↦ by
    dsimp only [Φ]
    have hout_gt : outProj (gaugeTransform4D g U) = outProj U := by
      funext v; dsimp only [outProj]; rw [htreeProj_inv g hgc U]
    rw [stapledBlockKer_intraBlock_gauge_inv G hNf hs_cont hs_conj a hgc U V,
      wilsonBoltzmann4D_gauge_invariant L.carrier.wilsonPlaq hs_conj β g U,
      hout_gt, hΨ_inv (outProj U) g hgc U]
  let S_nt_reg := me_nt ⁻¹' (S_in ×ˢ S_out)
  have hSnt_reg_m : MeasurableSet S_nt_reg :=
    (hSin_m.prod hSout_m).preimage me_nt.measurable
  have hind_eq : (fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U V *
        wilsonBoltzmann4D L.carrier.wilsonPlaq β U *
        ((G_reg ∩ (outProj ⁻¹' S_out)).indicator
          (fun U' ↦ Ψ_H (outProj U') (fun e ↦ carrierOnto L (U' e))) U)) =
      (treeGaugeFixedNonTree hNf ⁻¹' S_nt_reg).indicator Φ := by
    rw [← hGreg_inter_eq S_out]
    funext U
    by_cases hU : U ∈ G_reg ∩ (outProj ⁻¹' S_out)
    · simp [Φ, Set.indicator_of_mem hU]
    · simp [Φ, Set.indicator_of_notMem hU]
  rw [hind_eq, integral_indicator (hSnt_reg_m.preimage hc_treeProj.measurable),
    (integral_linkHaar4D_treePreimage_eq_nonTree_integral G hNf hSnt_reg_m hΦ_cont hΦ_inv).2,
    ← integral_indicator hSnt_reg_m]
  -- Push `nonTreeHaar4D` forward via `me_nt` onto `nonTreeInHaar4D × nonTreeOutHaar4D`:
  have hc_patch : Continuous
      (fun p : (NonTreeIn4D Nc Nf hNf Λ → G) × (NonTreeOut4D Nc Nf hNf Λ → G) ↦
        extendTreeOne (patchNonTree hNf Λ p.1 p.2)) := by
    refine continuous_pi fun e ↦ ?_
    unfold extendTreeOne patchNonTree
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_eq_left he]
      by_cases hw : fineBlock4D hNf e.1 ∈ Λ
      · simp_rw [dite_eq_left hw]
        exact (continuous_apply (⟨⟨e, he⟩, hw⟩ : NonTreeIn4D Nc Nf hNf Λ)).comp
          continuous_fst
      · simp_rw [dite_eq_right hw]
        exact (continuous_apply (⟨⟨e, he⟩, hw⟩ : NonTreeOut4D Nc Nf hNf Λ)).comp
          continuous_snd
    · simp_rw [dite_eq_right he]; exact continuous_const
  let g_prod : (NonTreeIn4D Nc Nf hNf Λ → G) × (NonTreeOut4D Nc Nf hNf Λ → G) → ℝ :=
    (S_in ×ˢ S_out).indicator fun p ↦ Φ (extendTreeOne (patchNonTree hNf Λ p.1 p.2))
  have hpt_nt : ∀ W : NonTreeLink4D Nc Nf → G,
      S_nt_reg.indicator (fun W' ↦ Φ (extendTreeOne W')) W = g_prod (me_nt W) := fun W ↦ by
    have hpw : patchNonTree hNf Λ (me_nt W).1 (me_nt W).2 = W := by
      rw [← hme_nt_symm (me_nt W), me_nt.symm_apply_apply]
    by_cases hm : me_nt W ∈ S_in ×ˢ S_out
    · have hm' : W ∈ S_nt_reg := hm
      dsimp only [g_prod]
      rw [Set.indicator_of_mem hm', Set.indicator_of_mem hm, hpw]
    · have hm' : W ∉ S_nt_reg := hm
      dsimp only [g_prod]
      rw [Set.indicator_of_notMem hm', Set.indicator_of_notMem hm]
  simp_rw [hpt_nt]
  have : IsProbabilityMeasure (nonTreeInHaar4D G Nc Nf hNf Λ) := by
    unfold nonTreeInHaar4D; infer_instance
  have : IsProbabilityMeasure (nonTreeOutHaar4D G Nc Nf hNf Λ) := by
    unfold nonTreeOutHaar4D; infer_instance
  have hΦp_raw := hΦ_cont.comp hc_patch
  have hΦp_c : Continuous
      (fun p : (NonTreeIn4D Nc Nf hNf Λ → G) × (NonTreeOut4D Nc Nf hNf Λ → G) ↦
        Φ (extendTreeOne (patchNonTree hNf Λ p.1 p.2))) := hΦp_raw
  have hg_prod_m : Measurable g_prod :=
    hΦp_c.measurable.indicator (hSin_m.prod hSout_m)
  have hsm_nt : AEStronglyMeasurable g_prod (Measure.map me_nt (nonTreeHaar4D G Nc Nf)) := by
    rw [hmp_nt.map_eq]; exact hg_prod_m.aestronglyMeasurable
  have hmap_nt := integral_map (μ := nonTreeHaar4D G Nc Nf) me_nt.measurable.aemeasurable hsm_nt
  rw [hmp_nt.map_eq] at hmap_nt
  rw [← hmap_nt]
  have hint_prod : Integrable g_prod
      ((nonTreeInHaar4D G Nc Nf hNf Λ).prod (nonTreeOutHaar4D G Nc Nf hNf Λ)) :=
    (hΦp_c.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator (hSin_m.prod hSout_m)
  rw [MeasureTheory.integral_prod_symm _ hint_prod]
  have houter_ind : (∫ W_out, (∫ W_in, g_prod (W_in, W_out)
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ)) ∂(nonTreeOutHaar4D G Nc Nf hNf Λ)) =
      ∫ W_out in S_out,
        (∫ W_in, S_in.indicator
          (fun W_in' ↦ Φ (extendTreeOne (patchNonTree hNf Λ W_in' W_out))) W_in
          ∂(nonTreeInHaar4D G Nc Nf hNf Λ))
        ∂(nonTreeOutHaar4D G Nc Nf hNf Λ) := by
    rw [← integral_indicator hSout_m]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W_out ↦ ?_)
    by_cases hWo : W_out ∈ S_out
    · rw [Set.indicator_of_mem hWo]
      refine integral_congr_ae (Filter.Eventually.of_forall fun W_in ↦ ?_)
      dsimp only [g_prod]
      by_cases hWi : W_in ∈ S_in
      · have hp : (W_in, W_out) ∈ S_in ×ˢ S_out := ⟨hWi, hWo⟩
        rw [Set.indicator_of_mem hp, Set.indicator_of_mem hWi]
      · have hp : (W_in, W_out) ∉ S_in ×ˢ S_out := fun h ↦ hWi h.1
        rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hWi]
    · rw [Set.indicator_of_notMem hWo]
      dsimp only
      have h0 : (fun W_in ↦ g_prod (W_in, W_out)) = fun _ ↦ (0 : ℝ) := by
        funext W_in
        dsimp only [g_prod]
        have hp : (W_in, W_out) ∉ S_in ×ˢ S_out := fun h ↦ hWo h.2
        rw [Set.indicator_of_notMem hp]
      rw [h0, integral_zero]
  rw [houter_ind]
  refine setIntegral_congr_fun hSout_m fun W_out _ ↦ ?_
  -- Evaluate the `W_out` interior slice via `BIGS2b`:
  set W_bg := patchNonTree hNf Λ W_bg_Λ W_out
  set V_bg := nonTreeBgToGroupField L W_bg
  let liftIn : (Fin K_Λ → H) → (Link4D Nf → H) := fun u ↦
    extendTreeOne fun w : NonTreeLink4D Nc Nf ↦
      if hw : fineBlock4D hNf w.1.1 ∈ Λ then u (eqvIn ⟨w, hw⟩)
      else carrierOnto L (W_out ⟨w, hw⟩)
  have hliftIn_c : Continuous liftIn := by
    refine continuous_pi fun e ↦ ?_
    dsimp only [liftIn]
    unfold extendTreeOne
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_eq_left he]
      by_cases hw : fineBlock4D hNf e.1 ∈ Λ
      · simp_rw [dite_eq_left hw]; exact continuous_apply (eqvIn ⟨⟨e, he⟩, hw⟩)
      · simp_rw [dite_eq_right hw]; exact continuous_const
    · simp_rw [dite_eq_right he]; exact continuous_const
  have hΨ_wout_tup :=
    (continuous_const : Continuous fun _ : Link4D Nf → H ↦ W_out).prodMk continuous_id
  have hΨ_wout_raw := hΨ_c.comp hΨ_wout_tup
  have hΨ_wout_c : Continuous (fun U_H : Link4D Nf → H ↦ Ψ_H W_out U_H) := hΨ_wout_raw
  let F_K : (Fin K_Λ → H) → ℝ := fun u ↦
    stapledBlockKer H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a (liftIn u)
        (fun ℓ ↦ carrierOnto L (V ℓ)) *
      wilsonBoltzmann4D (matrixPlaq L) β (liftIn u) *
      Ψ_H W_out (liftIn u)
  have hFK_raw :=
    (((continuous_stapledBlockKer_left H (Nf := Nf) (Nc := Nc) hH_cont a
        (fun ℓ ↦ carrierOnto L (V ℓ))).comp hliftIn_c).mul
      ((continuous_wilsonBoltzmann4D H hH_cont β).comp hliftIn_c)).mul
      (hΨ_wout_c.comp hliftIn_c)
  have hFK_c : Continuous F_K := hFK_raw
  have hlift_onto : ∀ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
      (fun e : Link4D Nf ↦ carrierOnto L (extendTreeOne (patchNonTree hNf Λ W_in W_out) e)) =
        liftIn (ψ_in W_in) := fun W_in ↦ by
    funext e
    dsimp only [liftIn, ψ_in]
    unfold extendTreeOne patchNonTree
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [dite_eq_left he, dite_eq_left he]
      dsimp only
      by_cases hw : fineBlock4D hNf e.1 ∈ Λ
      · rw [dite_eq_left hw, dite_eq_left hw, eqvIn.symm_apply_apply]
      · rw [dite_eq_right hw, dite_eq_right hw]
    · rw [dite_eq_right he, dite_eq_right he, map_one]
  have hout_patch : ∀ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
      outProj (extendTreeOne (patchNonTree hNf Λ W_in W_out)) = W_out := fun W_in ↦ by
    funext v
    dsimp only [outProj]
    rw [htreeProj_ext (patchNonTree hNf Λ W_in W_out)]
    unfold patchNonTree
    rw [dite_eq_right v.2]
  have hwb_onto : ∀ U' : Link4D Nf → G,
      wilsonBoltzmann4D L.carrier.wilsonPlaq β U' =
        wilsonBoltzmann4D (matrixPlaq L) β (fun e ↦ carrierOnto L (U' e)) := fun U' ↦ by
    unfold wilsonBoltzmann4D wilsonAction4D
    refine congrArg Real.exp (congrArg (β * ·) ?_)
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    unfold plaquetteHolonomy4D
    have hhom : carrierOnto L
        (U' (p.1, p.2.1.1) * U' (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
          (U' (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹ * (U' (p.1, p.2.1.2))⁻¹) =
        carrierOnto L (U' (p.1, p.2.1.1)) *
          carrierOnto L (U' (shiftSite4D p.1 p.2.1.1, p.2.1.2)) *
          (carrierOnto L (U' (shiftSite4D p.1 p.2.1.2, p.2.1.1)))⁻¹ *
          (carrierOnto L (U' (p.1, p.2.1.2)))⁻¹ := by
      simp [map_mul, map_inv]
    rw [← hhom]; rfl
  have hΦ_eq_FK : ∀ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
      S_in.indicator (fun W_in' ↦ Φ (extendTreeOne (patchNonTree hNf Λ W_in' W_out))) W_in =
        S_K.indicator F_K (ψ_in W_in) := fun W_in ↦ by
    have hval : Φ (extendTreeOne (patchNonTree hNf Λ W_in W_out)) = F_K (ψ_in W_in) := by
      dsimp only [Φ, F_K]
      rw [stapledBlockKer_carrierOnto_eq L a (extendTreeOne (patchNonTree hNf Λ W_in W_out)) V,
        hwb_onto (extendTreeOne (patchNonTree hNf Λ W_in W_out)),
        hout_patch W_in, hlift_onto W_in]
    by_cases hm : ψ_in W_in ∈ S_K
    · have hm' : W_in ∈ S_in := hm
      rw [Set.indicator_of_mem hm', Set.indicator_of_mem hm, hval]
    · have hm' : W_in ∉ S_in := hm
      rw [Set.indicator_of_notMem hm', Set.indicator_of_notMem hm]
  simp_rw [hΦ_eq_FK]
  have hsm_K : AEStronglyMeasurable (S_K.indicator F_K)
      (Measure.map ψ_in (nonTreeInHaar4D G Nc Nf hNf Λ)) := by
    rw [hψ_in_mp.map_eq]
    exact (hFK_c.measurable.indicator hSK_m).aestronglyMeasurable
  have hmap_K := integral_map (μ := nonTreeInHaar4D G Nc Nf hNf Λ)
    hψ_in_mp.measurable.aemeasurable hsm_K
  rw [hψ_in_mp.map_eq] at hmap_K
  rw [← hmap_K, integral_indicator hSK_m]
  have hbigs2 := (finPi_probHaar_leftMul_expCube_eq_cubeIterIntegral H hCl K_Λ U_bgK
    hFK_c hr_pos hr_lt).2
  rw [hbigs2, cubeIterIntegral_eq_boxIterIntegral_lbrc]
  have hlift_x : ∀ x_Λ : Fin D_Λ → ℝ,
      liftIn (fun k : Fin K_Λ ↦ U_bgK k *
        expEucl H hCl (WithLp.toLp 2 (coordBlockSlice x_Λ k))) =
        blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ x_Λ) := fun x_Λ ↦ by
    funext e
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · by_cases hw : fineBlock4D hNf e.1 ∈ Λ
      · dsimp only [liftIn, U_bgK, V_bg, W_bg]
        unfold blockFibreGroupField nonTreeBgToGroupField blockFibreEuclField
          extendTreeOne extendTreeZero nonTreeVecToEucl patchNonTree
        rw [dite_eq_left he, dite_eq_left he, dite_eq_left he]
        dsimp only
        rw [dite_eq_left hw, dite_eq_left hw, eqvIn.symm_apply_apply,
          coordBlockSlice_embedRegChartVec_in L hNf Λ x_Λ ⟨e, he⟩ hw]
      · rw [(hemb_ext V_bg x_Λ e hw).2]
        dsimp only [liftIn, V_bg, W_bg]
        unfold nonTreeBgToGroupField extendTreeOne patchNonTree
        rw [dite_eq_left he, dite_eq_left he]
        dsimp only
        rw [dite_eq_right hw, dite_eq_right hw]
    · dsimp only [liftIn, V_bg]
      unfold blockFibreGroupField nonTreeBgToGroupField blockFibreEuclField
        extendTreeOne extendTreeZero
      rw [dite_eq_right he, dite_eq_right he, dite_eq_right he, expEucl_zero, mul_one]
  have hslice_in_c : ∀ k : Fin K_Λ,
      Continuous (fun x_Λ : Fin (K_Λ * m) → ℝ ↦ WithLp.toLp 2 (coordBlockSlice x_Λ k)) :=
    fun k ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_apply _)
  have hgrp_reg_c : Continuous
      (fun x_Λ : Fin D_Λ → ℝ ↦
        blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ x_Λ)) :=
    continuous_regBlockFibreGroupField_x_lbrc L hNf Λ V_bg
  have hint1_raw :=
    (hFK_c.comp (continuous_pi fun k ↦
      (continuous_const : Continuous fun _ : Fin D_Λ → ℝ ↦ U_bgK k).mul
        ((continuous_expEucl H hCl).comp (hslice_in_c k)))).mul
      (continuous_finsetProd Finset.univ fun k _ ↦
        (continuous_jacEucl H hCl).comp (hslice_in_c k))
  have hint1_c : Continuous (fun x_Λ : Fin D_Λ → ℝ ↦
      F_K (fun k ↦ U_bgK k * expEucl H hCl (WithLp.toLp 2 (coordBlockSlice x_Λ k))) *
        ∏ k : Fin K_Λ,
          haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x_Λ k)))) :=
    hint1_raw
  have hint2_raw := (hΨ_wout_c.comp hgrp_reg_c).mul (hexpW_c W_out V)
  have hint2_c : Continuous (fun x_Λ : Fin D_Λ → ℝ ↦
      Ψ_H W_out (blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ x_Λ)) *
        Real.exp (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V x_Λ)) :=
    hint2_raw
  have hnum_eq : boxIterIntegral D_Λ (-r_sf) r_sf
        (fun x_Λ : Fin D_Λ → ℝ ↦
          F_K (fun k ↦ U_bgK k * expEucl H hCl (WithLp.toLp 2 (coordBlockSlice x_Λ k))) *
            ∏ k : Fin K_Λ,
              haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x_Λ k)))) =
      boxIterIntegral D_Λ (-r_sf) r_sf
        (fun x_Λ : Fin D_Λ → ℝ ↦
          Ψ_H W_out (blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ x_Λ)) *
            Real.exp (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V x_Λ)) :=
    boxIterIntegral_congr_on_lbrc D_Λ hlt.le hint1_c hint2_c fun x_Λ hx_Λ ↦ by
      rw [exp_neg_regStapledChartNegLogDensity_on_box_lbrc L hNf Λ a β W_bg_Λ W_out V
        hr_pos hr_lt x_Λ hx_Λ]
      dsimp only [F_K]
      rw [hlift_x x_Λ]
      ring
  rw [hnum_eq]
  dsimp only [Z_box]
  unfold boxProbExpect
  have hden_pos : 0 < boxIterIntegral D_Λ (-r_sf) r_sf
      (fun x_Λ ↦ Real.exp (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V x_Λ)) :=
    boxIterIntegral_pos_lbrc D_Λ hlt (hexpW_c W_out V) fun _ ↦ Real.exp_pos _
  rw [mul_assoc, mul_div_cancel₀ _ hden_pos.ne']


/-!
## Section 2b (`LBRC2b`): Localized Root 844 Curved Midpoint Strong Convexity on
   `[-r_sf, r_sf]^{D_Λ}` Given `1`-Block Collar Smallness Only (Arbitrary Exterior Boundary
   Data Outside the Collar)
-/

section RegionalMidpointConvexityHelpers

private lemma ite_true_lbrc {α : Type*} (P : Prop) [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  simp only [h, ↓reduceIte]

private lemma ite_false_lbrc {α : Type*} (P : Prop) [Decidable P] (h : ¬P) (a b : α) :
    (if P then a else b) = b := by
  simp only [h, ↓reduceIte]

private lemma frobNorm_smul_real_lbrc {d : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (c • A) = |c| * frobNorm A := by
  have hsq : frobNorm (c • A) ^ 2 = (|c| * frobNorm A) ^ 2 := by
    rw [← frobInner_self_eq_frobNorm_sq, frobInner_smul_left, frobInner_smul_right,
      frobInner_self_eq_frobNorm_sq, mul_pow, sq_abs]; ring
  exact (sq_eq_sq₀ (frobNorm_nonneg _) (mul_nonneg (abs_nonneg _) (frobNorm_nonneg _))).mp hsq

private lemma abs_frobInner_le_mul_lbrc {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    |frobInner A B| ≤ frobNorm A * frobNorm B := by
  by_cases hA0 : A = 0
  · subst hA0; simp
  · have hAp : 0 < frobNorm A := frobNorm_pos_iff.mpr hA0
    let t : ℝ := frobInner A B / frobNorm A ^ 2
    have hnn : 0 ≤ frobInner (B - t • A) (B - t • A) := by
      rw [frobInner_self_eq_frobNorm_sq]; positivity
    rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
      frobInner_smul_left, frobInner_smul_left, frobInner_smul_right, frobInner_smul_right,
      frobInner_symm B A, frobInner_self_eq_frobNorm_sq,
      frobInner_self_eq_frobNorm_sq] at hnn
    have hsimp : frobNorm B ^ 2 - t * frobInner A B -
          (t * frobInner A B - t * (t * frobNorm A ^ 2)) =
        frobNorm B ^ 2 - (frobInner A B) ^ 2 / frobNorm A ^ 2 := by
      dsimp [t]; field_simp [hAp.ne']; ring
    rw [hsimp] at hnn
    have hmul := mul_nonneg hnn (sq_nonneg (frobNorm A))
    have hsq : |frobInner A B| ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
      rw [sq_abs]
      have hdiv : (frobNorm B ^ 2 - (frobInner A B) ^ 2 / frobNorm A ^ 2) *
            frobNorm A ^ 2 =
          (frobNorm A * frobNorm B) ^ 2 - (frobInner A B) ^ 2 := by
        field_simp [hAp.ne']
      linarith only [hmul, hdiv]
    nlinarith only [hsq, abs_nonneg (frobInner A B),
      mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)]

private lemma abs_re_trace_mul_unitary_le_lbrc {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) (u : unitaryGroup (Fin d) ℂ) :
    |(Matrix.trace (A * u.1)).re| ≤ Real.sqrt (d : ℝ) * frobNorm A := by
  have hfrob : (Matrix.trace (A * u.1)).re =
      frobInner (1 : Matrix (Fin d) (Fin d) ℂ) (A * u.1) := by
    unfold frobInner; rw [Matrix.conjTranspose_one, Matrix.one_mul]
  rw [hfrob]
  have hcs := abs_frobInner_le_mul_lbrc (1 : Matrix (Fin d) (Fin d) ℂ) (A * u.1)
  have h1 : frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) = Real.sqrt (d : ℝ) := by
    have hsq : frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) ^ 2 = (d : ℝ) := by
      rw [← frobInner_self_eq_frobNorm_sq]
      unfold frobInner
      rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin]
      exact Complex.natCast_re d
    rw [← hsq, Real.sqrt_sq (frobNorm_nonneg _)]
  rw [h1, frobNorm_unitary_mul_right A u] at hcs
  exact hcs

private lemma frobNorm_exp_mul_le_two_lbrc {d : ℕ}
    {X : Matrix (Fin d) (Fin d) ℂ} (hX : frobNorm X ≤ 1 / 4)
    (B : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (NormedSpace.exp X * B) ≤ 2 * frobNorm B ∧
    frobNorm (B * NormedSpace.exp X) ≤ 2 * frobNorm B := by
  have he : frobNorm (NormedSpace.exp X - 1) ≤ 1 :=
    (frobNorm_exp_sub_one_le (by linarith only [hX])).trans (by linarith only [hX])
  refine ⟨?_, ?_⟩
  · have hid : NormedSpace.exp X * B = (NormedSpace.exp X - 1) * B + B := by
      rw [Matrix.sub_mul, Matrix.one_mul, sub_add_cancel]
    rw [hid]
    have hm := (frobNorm_mul_le (NormedSpace.exp X - 1) B).trans
      (mul_le_mul_of_nonneg_right he (frobNorm_nonneg B))
    linarith only [hm, frobNorm_add_le ((NormedSpace.exp X - 1) * B) B]
  · have hid : B * NormedSpace.exp X = B * (NormedSpace.exp X - 1) + B := by
      rw [Matrix.mul_sub, Matrix.mul_one, sub_add_cancel]
    rw [hid]
    have hm := (frobNorm_mul_le B (NormedSpace.exp X - 1)).trans
      (mul_le_mul_of_nonneg_left he (frobNorm_nonneg B))
    linarith only [hm, frobNorm_add_le (B * (NormedSpace.exp X - 1)) B]

private lemma adIntegral_neg_right_lbrc {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) :
    adIntegral X (-Y) = -adIntegral X Y := by
  unfold adIntegral adKer
  have heq : (fun s : ℝ ↦ NormedSpace.exp (s • (-X)) * (-Y) * NormedSpace.exp (s • X)) =
      fun s ↦ -(NormedSpace.exp (s • (-X)) * Y * NormedSpace.exp (s • X)) := by
    funext s; rw [Matrix.mul_neg, Matrix.neg_mul]
  rw [heq, intervalIntegral.integral_neg]

private lemma frobNorm_adIntegral_sub_self_le_lbrc {d : ℕ}
    {X Y : Matrix (Fin d) (Fin d) ℂ} (hX : frobNorm X ≤ 1 / 10) :
    frobNorm (adIntegral X Y - Y) ≤ 6 * frobNorm X * frobNorm Y := by
  have hsub_eq : adIntegral X Y - Y = ∫ s in (0 : ℝ)..1, (adKer X Y s - Y) := by
    have hY_eq : Y = ∫ _s in (0 : ℝ)..1, Y := by
      rw [intervalIntegral.integral_const, sub_zero, one_smul]
    have hint := intervalIntegral.integral_sub (μ := volume)
      ((continuous_adKer X Y).intervalIntegrable 0 1)
      ((continuous_const : Continuous fun _ : ℝ ↦ Y).intervalIntegrable 0 1)
    rw [← hY_eq] at hint
    exact hint.symm
  rw [hsub_eq, frobNorm_eq_frob]
  have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
      ‖adKer X Y s - Y‖ ≤ 6 * frobNorm X * frobNorm Y := by
    intro s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hs_le1 : |s| ≤ 1 := by rw [abs_of_pos hs.1]; exact hs.2
    rw [← frobNorm_eq_frob]
    unfold adKer
    have hid : NormedSpace.exp (s • (-X)) * Y * NormedSpace.exp (s • X) - Y =
        ((NormedSpace.exp (s • (-X)) - 1) * Y) * NormedSpace.exp (s • X) +
          Y * (NormedSpace.exp (s • X) - 1) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
    rw [hid]
    have hsX : frobNorm (s • X) ≤ frobNorm X := by
      rw [frobNorm_smul_real_lbrc]
      exact mul_le_of_le_one_left (frobNorm_nonneg X) hs_le1
    have hsnX : frobNorm (s • (-X)) ≤ frobNorm X := by
      rw [frobNorm_smul_real_lbrc, frobNorm_neg]
      exact mul_le_of_le_one_left (frobNorm_nonneg X) hs_le1
    have he1 := (frobNorm_exp_sub_one_le (hsnX.trans (by linarith only [hX]))).trans
      (mul_le_mul_of_nonneg_left hsnX zero_le_two)
    have he2 := (frobNorm_exp_sub_one_le (hsX.trans (by linarith only [hX]))).trans
      (mul_le_mul_of_nonneg_left hsX zero_le_two)
    have hm1 : frobNorm (((NormedSpace.exp (s • (-X)) - 1) * Y) *
          NormedSpace.exp (s • X)) ≤ 4 * frobNorm X * frobNorm Y := by
      have hr := (frobNorm_exp_mul_le_two_lbrc (hsX.trans (by linarith only [hX]))
        ((NormedSpace.exp (s • (-X)) - 1) * Y)).2
      have hl := (frobNorm_mul_le _ Y).trans
        (mul_le_mul_of_nonneg_right he1 (frobNorm_nonneg Y))
      linarith only [hr, hl]
    have hm2 : frobNorm (Y * (NormedSpace.exp (s • X) - 1)) ≤
        2 * frobNorm X * frobNorm Y := by
      have h := (frobNorm_mul_le Y _).trans
        (mul_le_mul_of_nonneg_left he2 (frobNorm_nonneg Y))
      linarith only [h]
    linarith only [hm1, hm2, frobNorm_add_le
      (((NormedSpace.exp (s • (-X)) - 1) * Y) * NormedSpace.exp (s • X))
      (Y * (NormedSpace.exp (s • X) - 1))]
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rwa [sub_zero, abs_one, mul_one] at hn

private lemma exp_midpoint_first_and_second_diff_le_lbrc {d : ℕ}
    {M H : Matrix (Fin d) (Fin d) ℂ} {r : ℝ}
    (hr_le : r ≤ 1 / 10) (hMH : frobNorm M + frobNorm H ≤ r) :
    frobNorm ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) - NormedSpace.exp (M - H)) - H) ≤
      22 * r * frobNorm H ∧
    frobNorm ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) + NormedSpace.exp (M - H)) -
        NormedSpace.exp M - (1 / 2 : ℝ) • (H ^ 2)) ≤
      94 * r * frobNorm H ^ 2 := by
  have hM_nn := frobNorm_nonneg M
  have hH_nn := frobNorm_nonneg H
  have hM4 : frobNorm M ≤ 1 / 4 := by linarith only [hr_le, hMH, hH_nn]
  have hexpM_sub1 : frobNorm (NormedSpace.exp M - 1) ≤ 2 * r :=
    (frobNorm_exp_sub_one_le (by linarith only [hM4])).trans
      (by linarith only [hMH, hH_nn])
  have hodd_bound : ∀ {A B : Matrix (Fin d) (Fin d) ℂ},
      frobNorm A + frobNorm B ≤ r →
      frobNorm ((1 / 2 : ℝ) • (NormedSpace.exp (A + B) - NormedSpace.exp (A - B)) - B) ≤
        22 * r * frobNorm B := by
    intro A B hAB
    have hA_nn := frobNorm_nonneg A
    have hB_nn := frobNorm_nonneg B
    have hA10 : frobNorm A ≤ 1 / 10 := by linarith only [hr_le, hAB, hB_nn]
    have hB10 : frobNorm B ≤ 1 / 10 := by linarith only [hr_le, hAB, hA_nn]
    have hA4 : frobNorm A ≤ 1 / 4 := by linarith only [hA10]
    have hd_pos := exp_add_sub_first_order_le hA10 hB10
    have hnegB10 : frobNorm (-B) ≤ 1 / 10 := by rw [frobNorm_neg]; exact hB10
    have hd_neg := exp_add_sub_first_order_le hA10 hnegB10
    rw [frobNorm_neg] at hd_neg
    set R_p := NormedSpace.exp (-A) * NormedSpace.exp (A + B) - 1 - adIntegral A B
    set R_m := NormedSpace.exp (-A) * NormedSpace.exp (A + (-B)) - 1 - adIntegral A (-B)
    have hdiff_id : (1 / 2 : ℝ) • (NormedSpace.exp (A + B) - NormedSpace.exp (A - B)) - B =
        NormedSpace.exp A * ((1 / 2 : ℝ) • (R_p - R_m)) +
          NormedSpace.exp A * (adIntegral A B - B) +
          (NormedSpace.exp A - 1) * B := by
      have hp_eq : NormedSpace.exp (A + B) =
          NormedSpace.exp A * (1 + adIntegral A B + R_p) := by
        have h1 : 1 + adIntegral A B + R_p =
            NormedSpace.exp (-A) * NormedSpace.exp (A + B) := by
          dsimp only [R_p]; abel
        rw [h1, ← Matrix.mul_assoc, exp_mul_exp_neg A, Matrix.one_mul]
      have hm_eq : NormedSpace.exp (A - B) =
          NormedSpace.exp A * (1 - adIntegral A B + R_m) := by
        have h1 : 1 - adIntegral A B + R_m =
            NormedSpace.exp (-A) * NormedSpace.exp (A - B) := by
          dsimp only [R_m]
          rw [adIntegral_neg_right_lbrc, ← sub_eq_add_neg A B]; abel
        rw [h1, ← Matrix.mul_assoc, exp_mul_exp_neg A, Matrix.one_mul]
      rw [hp_eq, hm_eq]
      have hlin : (1 + adIntegral A B + R_p) - (1 - adIntegral A B + R_m) =
          (2 : ℝ) • adIntegral A B + (R_p - R_m) := by
        rw [two_smul]; abel
      rw [← Matrix.mul_sub, hlin, Matrix.mul_add, smul_add, ← Matrix.mul_smul, smul_smul]
      norm_num
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul]; abel
    rw [hdiff_id]
    have hR_le : frobNorm ((1 / 2 : ℝ) • (R_p - R_m)) ≤ 4 * frobNorm B ^ 2 := by
      rw [frobNorm_smul_real_lbrc, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith only [hd_pos, hd_neg, frobNorm_sub_le R_p R_m]
    have t1 : frobNorm (NormedSpace.exp A * ((1 / 2 : ℝ) • (R_p - R_m))) ≤
        8 * r * frobNorm B := by
      have hm := (frobNorm_exp_mul_le_two_lbrc hA4 _).1.trans
        (mul_le_mul_of_nonneg_left hR_le zero_le_two)
      have hBr : frobNorm B ≤ r := by linarith only [hAB, hA_nn]
      nlinarith only [hm, hBr, hB_nn]
    have t2 : frobNorm (NormedSpace.exp A * (adIntegral A B - B)) ≤
        12 * r * frobNorm B := by
      have hadB := frobNorm_adIntegral_sub_self_le_lbrc (Y := B) hA10
      have hm := (frobNorm_exp_mul_le_two_lbrc hA4 (adIntegral A B - B)).1.trans
        (mul_le_mul_of_nonneg_left hadB zero_le_two)
      have hAr : frobNorm A ≤ r := by linarith only [hAB, hB_nn]
      nlinarith only [hm, hAr, hB_nn]
    have t3 : frobNorm ((NormedSpace.exp A - 1) * B) ≤ 2 * r * frobNorm B := by
      have heA : frobNorm (NormedSpace.exp A - 1) ≤ 2 * r :=
        (frobNorm_exp_sub_one_le (by linarith only [hA4])).trans
          (by linarith only [hAB, hB_nn])
      exact (frobNorm_mul_le _ B).trans (mul_le_mul_of_nonneg_right heA hB_nn)
    have htri1 := frobNorm_add_le
      (NormedSpace.exp A * ((1 / 2 : ℝ) • (R_p - R_m)) +
        NormedSpace.exp A * (adIntegral A B - B))
      ((NormedSpace.exp A - 1) * B)
    have htri2 := frobNorm_add_le
      (NormedSpace.exp A * ((1 / 2 : ℝ) • (R_p - R_m)))
      (NormedSpace.exp A * (adIntegral A B - B))
    linarith only [t1, t2, t3, htri1, htri2]
  refine ⟨hodd_bound hMH, ?_⟩
  have hid_duhamel : NormedSpace.exp (-M) *
        ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) + NormedSpace.exp (M - H)) -
          NormedSpace.exp M) =
      ∫ s in (0 : ℝ)..1, NormedSpace.exp (s • (-M)) * H *
        ((1 / 2 : ℝ) • (NormedSpace.exp (s • (M + H)) -
          NormedSpace.exp (s • (M - H)))) := by
    have hp := exp_add_sub_first_order_eq M H
    have hm := exp_add_sub_first_order_eq M (-H)
    rw [adIntegral_neg_right_lbrc, sub_neg_eq_add, ← sub_eq_add_neg M H] at hm
    have hsum : NormedSpace.exp (-M) * (NormedSpace.exp (M + H) + NormedSpace.exp (M - H) -
          (2 : ℝ) • NormedSpace.exp M) =
        (NormedSpace.exp (-M) * NormedSpace.exp (M + H) - 1 - adIntegral M H) +
          (NormedSpace.exp (-M) * NormedSpace.exp (M - H) - 1 + adIntegral M H) := by
      have hexp_inv : NormedSpace.exp (-M) * NormedSpace.exp M = 1 := by
        have h := exp_mul_exp_neg (-M); rwa [neg_neg] at h
      rw [two_smul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add, hexp_inv]; abel
    have hsmul : NormedSpace.exp (-M) *
          ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) + NormedSpace.exp (M - H)) -
            NormedSpace.exp M) =
        (1 / 2 : ℝ) • (NormedSpace.exp (-M) *
          (NormedSpace.exp (M + H) + NormedSpace.exp (M - H) -
            (2 : ℝ) • NormedSpace.exp M)) := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul,
        smul_sub, smul_smul]; norm_num
    rw [hsmul, hsum, hp, hm]
    have hc1 : Continuous (fun s : ℝ ↦
        NormedSpace.exp (s • (-M)) * H *
          (NormedSpace.exp (s • (M + H)) - NormedSpace.exp (s • M))) :=
      ((continuous_exp_smul (-M)).mul continuous_const).mul
        ((continuous_exp_smul (M + H)).sub (continuous_exp_smul M))
    have hc2 : Continuous (fun s : ℝ ↦
        NormedSpace.exp (s • (-M)) * (-H) *
          (NormedSpace.exp (s • (M - H)) - NormedSpace.exp (s • M))) :=
      ((continuous_exp_smul (-M)).mul continuous_const).mul
        ((continuous_exp_smul (M - H)).sub (continuous_exp_smul M))
    have hint_eq := intervalIntegral.integral_add
      (hc1.intervalIntegrable (μ := volume) 0 1)
      (hc2.intervalIntegrable (μ := volume) 0 1)
    have hsmul_int := intervalIntegral.integral_smul (1 / 2 : ℝ)
      (fun s : ℝ ↦
        NormedSpace.exp (s • (-M)) * H *
            (NormedSpace.exp (s • (M + H)) - NormedSpace.exp (s • M)) +
          NormedSpace.exp (s • (-M)) * (-H) *
            (NormedSpace.exp (s • (M - H)) - NormedSpace.exp (s • M)))
      (a := 0) (b := 1) (μ := volume)
    rw [← hint_eq, ← hsmul_int]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul]
    congr 1; simp only [Matrix.mul_sub]; abel
  have hH2_int : (1 / 2 : ℝ) • (H ^ 2) = ∫ s in (0 : ℝ)..1, s • (H ^ 2) := by
    have hint : ∫ s in (0 : ℝ)..1, s = (1 / 2 : ℝ) := by
      have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := fun x ↦
        ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
        (continuous_id.intervalIntegrable 0 1)]; norm_num
    rw [intervalIntegral.integral_smul_const, hint]
  set Δ₂ := NormedSpace.exp (-M) *
    ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) + NormedSpace.exp (M - H)) -
      NormedSpace.exp M) - (1 / 2 : ℝ) • (H ^ 2)
  have hΔ₂_le : frobNorm Δ₂ ≤ 46 * r * frobNorm H ^ 2 := by
    dsimp only [Δ₂]
    rw [hid_duhamel, hH2_int]
    have hc_l : Continuous (fun s : ℝ ↦
        NormedSpace.exp (s • (-M)) * H *
          ((1 / 2 : ℝ) • (NormedSpace.exp (s • (M + H)) -
            NormedSpace.exp (s • (M - H))))) :=
      ((continuous_exp_smul (-M)).mul continuous_const).mul
        (((continuous_exp_smul (M + H)).sub
          (continuous_exp_smul (M - H))).const_smul (1 / 2 : ℝ))
    have hc_r : Continuous (fun s : ℝ ↦ s • (H ^ 2)) :=
      continuous_id.smul continuous_const
    rw [← intervalIntegral.integral_sub (hc_l.intervalIntegrable (μ := volume) 0 1)
      (hc_r.intervalIntegrable (μ := volume) 0 1), frobNorm_eq_frob]
    have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
        ‖NormedSpace.exp (s • (-M)) * H *
            ((1 / 2 : ℝ) • (NormedSpace.exp (s • (M + H)) -
              NormedSpace.exp (s • (M - H)))) - s • (H ^ 2)‖ ≤
          46 * r * frobNorm H ^ 2 := by
      intro s hs
      rw [Set.uIoc_of_le zero_le_one] at hs
      have hs0 : 0 ≤ s := hs.1.le
      have hs_abs : |s| ≤ 1 := by rw [abs_of_nonneg hs0]; exact hs.2
      rw [← frobNorm_eq_frob]
      set W_s := (1 / 2 : ℝ) • (NormedSpace.exp (s • M + s • H) -
        NormedSpace.exp (s • M - s • H))
      have hWs_eq : (1 / 2 : ℝ) • (NormedSpace.exp (s • (M + H)) -
          NormedSpace.exp (s • (M - H))) = W_s := by
        dsimp only [W_s]; rw [smul_add, smul_sub s M H]
      rw [hWs_eq]
      have hsMH : frobNorm (s • M) + frobNorm (s • H) ≤ r := by
        rw [frobNorm_smul_real_lbrc, frobNorm_smul_real_lbrc]
        nlinarith only [hs_abs, hMH, hM_nn, hH_nn]
      have hWs_sub : frobNorm (W_s - s • H) ≤ 22 * r * frobNorm H := by
        have hb := hodd_bound hsMH
        have hsH : frobNorm (s • H) ≤ frobNorm H := by
          rw [frobNorm_smul_real_lbrc]
          exact mul_le_of_le_one_left hH_nn hs_abs
        have hr_nn : 0 ≤ 22 * r := by linarith only [hMH, hM_nn, hH_nn]
        exact hb.trans (mul_le_mul_of_nonneg_left hsH hr_nn)
      have hid_s : NormedSpace.exp (s • (-M)) * H * W_s - s • (H ^ 2) =
          NormedSpace.exp (s • (-M)) * (H * (W_s - s • H)) +
            (NormedSpace.exp (s • (-M)) - 1) * (s • (H ^ 2)) := by
        have hH_s : H * (s • H) = s • (H ^ 2) := by rw [Matrix.mul_smul, sq]
        rw [Matrix.mul_sub, hH_s, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul,
          Matrix.mul_assoc]; abel
      rw [hid_s]
      have hsnM4 : frobNorm (s • (-M)) ≤ 1 / 4 := by
        rw [frobNorm_smul_real_lbrc, frobNorm_neg]
        nlinarith only [hs_abs, hM4, hM_nn]
      have hsnM_sub1 : frobNorm (NormedSpace.exp (s • (-M)) - 1) ≤ 2 * r := by
        refine (frobNorm_exp_sub_one_le (by linarith only [hsnM4])).trans ?_
        rw [frobNorm_smul_real_lbrc, frobNorm_neg]
        nlinarith only [hs_abs, hMH, hM_nn, hH_nn]
      have q1 : frobNorm (NormedSpace.exp (s • (-M)) * (H * (W_s - s • H))) ≤
          44 * r * frobNorm H ^ 2 := by
        have hm := (frobNorm_exp_mul_le_two_lbrc hsnM4 _).1.trans
          (mul_le_mul_of_nonneg_left ((frobNorm_mul_le H _).trans
            (mul_le_mul_of_nonneg_left hWs_sub hH_nn)) zero_le_two)
        exact hm.trans_eq (by ring)
      have q2 : frobNorm ((NormedSpace.exp (s • (-M)) - 1) * (s • (H ^ 2))) ≤
          2 * r * frobNorm H ^ 2 := by
        have hsH2 : frobNorm (s • (H ^ 2)) ≤ frobNorm H ^ 2 := by
          rw [frobNorm_smul_real_lbrc, sq, sq]
          exact (mul_le_of_le_one_left (frobNorm_nonneg _) hs_abs).trans
            (frobNorm_mul_le H H)
        have h2r_nn : 0 ≤ 2 * r := by linarith only [hMH, hM_nn, hH_nn]
        exact (frobNorm_mul_le _ _).trans
          ((mul_le_mul hsnM_sub1 hsH2 (frobNorm_nonneg _) h2r_nn).trans_eq (by ring))
      linarith only [q1, q2, frobNorm_add_le
        (NormedSpace.exp (s • (-M)) * (H * (W_s - s • H)))
        ((NormedSpace.exp (s • (-M)) - 1) * (s • (H ^ 2)))]
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rwa [sub_zero, abs_one, mul_one] at hn
  have hmul_id : (1 / 2 : ℝ) • (NormedSpace.exp (M + H) + NormedSpace.exp (M - H)) -
        NormedSpace.exp M - (1 / 2 : ℝ) • (H ^ 2) =
      NormedSpace.exp M * Δ₂ + (NormedSpace.exp M - 1) * ((1 / 2 : ℝ) • (H ^ 2)) := by
    dsimp only [Δ₂]
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, exp_mul_exp_neg M, Matrix.one_mul,
      Matrix.sub_mul, Matrix.one_mul]; abel
  rw [hmul_id]
  have m1 : frobNorm (NormedSpace.exp M * Δ₂) ≤ 92 * r * frobNorm H ^ 2 :=
    ((frobNorm_exp_mul_le_two_lbrc hM4 Δ₂).1.trans
      (mul_le_mul_of_nonneg_left hΔ₂_le zero_le_two)).trans_eq (by ring)
  have m2 : frobNorm ((NormedSpace.exp M - 1) * ((1 / 2 : ℝ) • (H ^ 2))) ≤
      2 * r * frobNorm H ^ 2 := by
    have hH2 : frobNorm ((1 / 2 : ℝ) • (H ^ 2)) ≤ frobNorm H ^ 2 := by
      rw [frobNorm_smul_real_lbrc, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
      have hm := frobNorm_mul_le H H
      have hnn := frobNorm_nonneg (H * H)
      have heq : frobNorm H * frobNorm H = frobNorm H ^ 2 := (sq _).symm
      linarith only [hm, hnn, heq]
    have h2r_nn : 0 ≤ 2 * r := by linarith only [hMH, hM_nn, hH_nn]
    exact (frobNorm_mul_le _ _).trans
      ((mul_le_mul hexpM_sub1 hH2 (frobNorm_nonneg _) h2r_nn).trans_eq (by ring))
  linarith only [m1, m2, frobNorm_add_le (NormedSpace.exp M * Δ₂)
    ((NormedSpace.exp M - 1) * ((1 / 2 : ℝ) • (H ^ 2)))]

private lemma prod_pair_midpoint_and_odd_diff_lbrc {d : ℕ}
    (Ap Am A0 Bp Bm B0 : Matrix (Fin d) (Fin d) ℂ) :
    (1 / 2 : ℝ) • (Ap * Bp - Am * Bm) =
      (A0 + ((1 / 2 : ℝ) • (Ap + Am) - A0)) * ((1 / 2 : ℝ) • (Bp - Bm)) +
        ((1 / 2 : ℝ) • (Ap - Am)) * (B0 + ((1 / 2 : ℝ) • (Bp + Bm) - B0)) ∧
    (1 / 2 : ℝ) • (Ap * Bp + Am * Bm) - A0 * B0 =
      ((1 / 2 : ℝ) • (Ap + Am) - A0) * B0 +
        A0 * ((1 / 2 : ℝ) • (Bp + Bm) - B0) +
        ((1 / 2 : ℝ) • (Ap + Am) - A0) * ((1 / 2 : ℝ) • (Bp + Bm) - B0) +
        ((1 / 2 : ℝ) • (Ap - Am)) * ((1 / 2 : ℝ) • (Bp - Bm)) := by
  set dA1 := (1 / 2 : ℝ) • (Ap - Am)
  set dA2 := (1 / 2 : ℝ) • (Ap + Am) - A0
  set dB1 := (1 / 2 : ℝ) • (Bp - Bm)
  set dB2 := (1 / 2 : ℝ) • (Bp + Bm) - B0
  have hAp : Ap = (A0 + dA2) + dA1 := by
    ext i j; dsimp only [dA1, dA2]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  have hAm : Am = (A0 + dA2) - dA1 := by
    ext i j; dsimp only [dA1, dA2]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  have hBp : Bp = (B0 + dB2) + dB1 := by
    ext i j; dsimp only [dB1, dB2]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  have hBm : Bm = (B0 + dB2) - dB1 := by
    ext i j; dsimp only [dB1, dB2]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  refine ⟨?_, ?_⟩ <;>
  · conv_lhs => rw [hAp, hAm, hBp, hBm]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
      smul_add, smul_sub]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring

private lemma frobNorm_conjTranspose_lbrc {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (Aᴴ) = frobNorm A := by
  have hsq : frobNorm (Aᴴ) ^ 2 = frobNorm A ^ 2 := by
    rw [← frobInner_self_eq_frobNorm_sq, ← frobInner_self_eq_frobNorm_sq]
    unfold frobInner
    rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
  exact (sq_eq_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp hsq

private lemma unitary_inv_val_eq_star_lbrc {d : ℕ} (u : unitaryGroup (Fin d) ℂ) :
    ((u⁻¹ : unitaryGroup (Fin d) ℂ).1 : Matrix (Fin d) (Fin d) ℂ) = (u.1)ᴴ := rfl

private lemma frobNorm_unitary_conj_lbrc {d : ℕ}
    (u : unitaryGroup (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (u.1 * A * ((u⁻¹ : unitaryGroup (Fin d) ℂ).1)) = frobNorm A := by
  rw [frobNorm_unitary_mul_right (u.1 * A) u⁻¹, frobNorm_unitary_mul_left u A]

private lemma frobNorm_unitary_inv_sub_one_lbrc {d : ℕ} (u : unitaryGroup (Fin d) ℂ) :
    frobNorm (((u⁻¹ : unitaryGroup (Fin d) ℂ).1) - 1) = frobNorm (u.1 - 1) := by
  have h : ((u⁻¹ : unitaryGroup (Fin d) ℂ).1) - 1 = (u.1 - 1)ᴴ := by
    rw [unitary_inv_val_eq_star_lbrc, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
  rw [h, frobNorm_conjTranspose_lbrc]

private def NormMidTuple_lbrc {d : ℕ} (r c0 c1 c2 cz B : ℝ)
    (Ep Em E0 K : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  Kᴴ = -K ∧
  frobNorm K ≤ B ∧
  frobNorm (E0 - 1) ≤ c0 * r ∧
  frobNorm ((1 / 2 : ℝ) • (Ep - Em) - K) ≤ c1 * r * B ∧
  ∃ Z : Matrix (Fin d) (Fin d) ℂ,
    Matrix.trace Z = 0 ∧
    frobNorm Z ≤ cz * B ^ 2 ∧
    frobNorm ((1 / 2 : ℝ) • (Ep + Em) - E0 - ((1 / 2 : ℝ) • (K ^ 2) + Z)) ≤
      c2 * r * B ^ 2

private lemma normMidTuple_one_lbrc {d : ℕ} {r c0 c1 c2 cz : ℝ} (hc0r : 0 ≤ c0 * r) :
    NormMidTuple_lbrc (d := d) r c0 c1 c2 cz 0 1 1 1 0 := by
  refine ⟨by rw [Matrix.conjTranspose_zero, neg_zero],
    by rw [frobNorm_zero],
    by rw [sub_self, frobNorm_zero]; exact hc0r,
    by simp [frobNorm_zero],
    0, Matrix.trace_zero (Fin d) ℂ, by simp [frobNorm_zero], ?_⟩
  have h0 : (1 / 2 : ℝ) • ((1 : Matrix (Fin d) (Fin d) ℂ) + 1) - 1 -
      ((1 / 2 : ℝ) • ((0 : Matrix (Fin d) (Fin d) ℂ) ^ 2) + 0) = 0 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      sq, Matrix.mul_zero, Complex.real_smul]
    push_cast; ring
  rw [h0, frobNorm_zero]; simp

private lemma normMidTuple_single_fwd_lbrc {d : ℕ}
    (P V : unitaryGroup (Fin d) ℂ)
    {M H : Matrix (Fin d) (Fin d) ℂ} {r : ℝ}
    (hr_le : r ≤ 1 / 10) (hH_sk : Hᴴ = -H) (hMH : frobNorm M + frobNorm H ≤ r) :
    let P' : unitaryGroup (Fin d) ℂ := P * V
    let c := fun A : Matrix (Fin d) (Fin d) ℂ ↦
      P'.1 * A * ((P'⁻¹ : unitaryGroup (Fin d) ℂ).1)
    P.1 * (V.1 * NormedSpace.exp (M + H)) = c (NormedSpace.exp (M + H)) * P'.1 ∧
    P.1 * (V.1 * NormedSpace.exp (M - H)) = c (NormedSpace.exp (M - H)) * P'.1 ∧
    P.1 * (V.1 * NormedSpace.exp M) = c (NormedSpace.exp M) * P'.1 ∧
    NormMidTuple_lbrc r 2 22 94 0 (frobNorm H)
      (c (NormedSpace.exp (M + H))) (c (NormedSpace.exp (M - H)))
      (c (NormedSpace.exp M)) (c H) := by
  intro P' c
  have hmul_id : ∀ A : Matrix (Fin d) (Fin d) ℂ, P.1 * (V.1 * A) = c A * P'.1 := fun A ↦ by
    dsimp only [c, P']
    have hinv : ((P * V)⁻¹ : unitaryGroup (Fin d) ℂ).1 * (P * V).1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel (P * V))
    calc P.1 * (V.1 * A)
        = (P * V).1 * A * 1 := by rw [Matrix.mul_one, ← Matrix.mul_assoc]; rfl
      _ = (P * V).1 * A * (((P * V)⁻¹ : unitaryGroup (Fin d) ℂ).1 * (P * V).1) := by rw [hinv]
      _ = ((P * V).1 * A * ((P * V)⁻¹ : unitaryGroup (Fin d) ℂ).1) * (P * V).1 := by
          simp only [Matrix.mul_assoc]
  obtain ⟨hd1, hd2⟩ := exp_midpoint_first_and_second_diff_le_lbrc hr_le hMH
  have hH_nn := frobNorm_nonneg H
  have hM4 : frobNorm M ≤ 1 / 4 := by linarith only [hr_le, hMH, hH_nn]
  have he0 : frobNorm (NormedSpace.exp M - 1) ≤ 2 * r :=
    (frobNorm_exp_sub_one_le (by linarith only [hM4])).trans (by linarith only [hMH, hH_nn])
  refine ⟨hmul_id _, hmul_id _, hmul_id _, ?_⟩
  have hK_sk : (c H)ᴴ = -c H := by
    dsimp only [c]
    rw [unitary_inv_val_eq_star_lbrc, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hH_sk]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have hK_norm : frobNorm (c H) ≤ frobNorm H := (frobNorm_unitary_conj_lbrc P' H).le
  have hc_sub1 : c (NormedSpace.exp M) - 1 = c (NormedSpace.exp M - 1) := by
    dsimp only [c]
    have h1 : P'.1 * ((P'⁻¹ : unitaryGroup (Fin d) ℂ).1) = 1 :=
      congrArg Subtype.val (mul_inv_cancel P')
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h1]
  have hc_d1 : (1 / 2 : ℝ) • (c (NormedSpace.exp (M + H)) - c (NormedSpace.exp (M - H))) - c H =
      c ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) - NormedSpace.exp (M - H)) - H) := by
    dsimp only [c]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hc_K2 : (c H) ^ 2 = c (H ^ 2) := by
    dsimp only [c]
    have hinv : ((P'⁻¹ : unitaryGroup (Fin d) ℂ).1) * P'.1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel P')
    calc (P'.1 * H * ((P'⁻¹ : unitaryGroup (Fin d) ℂ).1)) ^ 2
        = P'.1 * H * (((P'⁻¹ : unitaryGroup (Fin d) ℂ).1) * P'.1) * H *
            ((P'⁻¹ : unitaryGroup (Fin d) ℂ).1) := by
            rw [sq]; simp only [Matrix.mul_assoc]
      _ = P'.1 * (H ^ 2) * ((P'⁻¹ : unitaryGroup (Fin d) ℂ).1) := by
            rw [hinv, Matrix.mul_one, sq, Matrix.mul_assoc P'.1 H H]
  have hc_d2 : (1 / 2 : ℝ) • (c (NormedSpace.exp (M + H)) + c (NormedSpace.exp (M - H))) -
        c (NormedSpace.exp M) - ((1 / 2 : ℝ) • ((c H) ^ 2) + 0) =
      c ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) + NormedSpace.exp (M - H)) -
        NormedSpace.exp M - (1 / 2 : ℝ) • (H ^ 2)) := by
    rw [add_zero, hc_K2]
    dsimp only [c]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨hK_sk, hK_norm, ?_, ?_, 0, Matrix.trace_zero (Fin d) ℂ, by simp [frobNorm_zero], ?_⟩
  · rw [hc_sub1, frobNorm_unitary_conj_lbrc]; exact he0
  · rw [hc_d1, frobNorm_unitary_conj_lbrc]; exact hd1
  · rw [hc_d2, frobNorm_unitary_conj_lbrc]; exact hd2

private lemma normMidTuple_single_inv_lbrc {d : ℕ}
    (P V : unitaryGroup (Fin d) ℂ)
    {M H : Matrix (Fin d) (Fin d) ℂ} {r : ℝ}
    (hr_le : r ≤ 1 / 10) (hH_sk : Hᴴ = -H) (hMH : frobNorm M + frobNorm H ≤ r) :
    let P' : unitaryGroup (Fin d) ℂ := P * V⁻¹
    let c := fun A : Matrix (Fin d) (Fin d) ℂ ↦
      P.1 * A * ((P⁻¹ : unitaryGroup (Fin d) ℂ).1)
    P.1 * (NormedSpace.exp (-(M + H)) * ((V⁻¹ : unitaryGroup (Fin d) ℂ).1)) =
      c (NormedSpace.exp ((-M) + (-H))) * P'.1 ∧
    P.1 * (NormedSpace.exp (-(M - H)) * ((V⁻¹ : unitaryGroup (Fin d) ℂ).1)) =
      c (NormedSpace.exp ((-M) - (-H))) * P'.1 ∧
    P.1 * (NormedSpace.exp (-M) * ((V⁻¹ : unitaryGroup (Fin d) ℂ).1)) =
      c (NormedSpace.exp (-M)) * P'.1 ∧
    NormMidTuple_lbrc r 2 22 94 0 (frobNorm H)
      (c (NormedSpace.exp ((-M) + (-H)))) (c (NormedSpace.exp ((-M) - (-H))))
      (c (NormedSpace.exp (-M))) (c (-H)) := by
  intro P' c
  have hmul_id : ∀ A : Matrix (Fin d) (Fin d) ℂ,
      P.1 * (A * ((V⁻¹ : unitaryGroup (Fin d) ℂ).1)) = c A * P'.1 := fun A ↦ by
    dsimp only [c, P']
    have hinv : ((P⁻¹ : unitaryGroup (Fin d) ℂ).1) * P.1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel P)
    calc P.1 * (A * ((V⁻¹ : unitaryGroup (Fin d) ℂ).1))
        = P.1 * A * 1 * ((V⁻¹ : unitaryGroup (Fin d) ℂ).1) := by
            rw [Matrix.mul_one, Matrix.mul_assoc]
      _ = P.1 * A * (((P⁻¹ : unitaryGroup (Fin d) ℂ).1) * P.1) *
            ((V⁻¹ : unitaryGroup (Fin d) ℂ).1) := by rw [hinv]
      _ = (P.1 * A * ((P⁻¹ : unitaryGroup (Fin d) ℂ).1)) * (P * V⁻¹).1 := by
            simp only [Matrix.mul_assoc]; rfl
  have hnH_sk : (-H)ᴴ = -(-H) := by rw [Matrix.conjTranspose_neg, hH_sk]
  have hnMH : frobNorm (-M) + frobNorm (-H) ≤ r := by
    rwa [frobNorm_neg, frobNorm_neg]
  have hfwd := normMidTuple_single_fwd_lbrc P 1 hr_le hnH_sk hnMH
  have hP1 : P * (1 : unitaryGroup (Fin d) ℂ) = P := mul_one P
  have hp1 : -(M + H) = (-M) + (-H) := by abel
  have hm1 : -(M - H) = (-M) - (-H) := by abel
  refine ⟨by rw [hp1]; exact hmul_id _, by rw [hm1]; exact hmul_id _, hmul_id _, ?_⟩
  have hnt := hfwd.2.2.2
  rw [frobNorm_neg] at hnt
  simpa only [hP1] using hnt

private lemma normMidTuple_mul_lbrc {d : ℕ}
    {r c0 c1 c2 cz BA BB : ℝ}
    {Ap Am A0 KA Bp Bm B0 KB : Matrix (Fin d) (Fin d) ℂ}
    (hr_nn : 0 ≤ r) (hr1 : r ≤ 1)
    (hBA_nn : 0 ≤ BA) (hBB_nn : 0 ≤ BB) (hB_sum : BA + BB ≤ r)
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (_hc2 : 0 ≤ c2) (hcz : 0 ≤ cz)
    (hcap : (c0 + c1 + c2 + cz) * r ≤ 1)
    (hA : NormMidTuple_lbrc r c0 c1 c2 cz BA Ap Am A0 KA)
    (hB : NormMidTuple_lbrc r c0 c1 c2 cz BB Bp Bm B0 KB) :
    NormMidTuple_lbrc r (3 * c0) (c1 + 2 * c0 + 2 * cz + 4)
      (c2 + (cz + 2) * c0 + 3 * c1 + (cz + 2) ^ 2) (cz + 1) (BA + BB)
      (Ap * Bp) (Am * Bm) (A0 * B0) (KA + KB) := by
  rcases hA with ⟨hKA_sk, hKA_le, hA0, hdA1, ZA, hZA_tr, hZA_le, hdA2⟩
  rcases hB with ⟨hKB_sk, hKB_le, hB0, hdB1, ZB, hZB_tr, hZB_le, hdB2⟩
  have hc0r_le1 : c0 * r ≤ 1 := by nlinarith only [hr_nn, hc0, hc1, _hc2, hcz, hcap]
  have hc1r_le1 : c1 * r ≤ 1 := by nlinarith only [hr_nn, hc0, hc1, _hc2, hcz, hcap]
  have hc2r_le1 : c2 * r ≤ 1 := by nlinarith only [hr_nn, hc0, hc1, _hc2, hcz, hcap]
  have hcz2_nn : 0 ≤ cz + 2 := by linarith only [hcz]
  have hBA_le_r : BA ≤ r := by linarith only [hBB_nn, hB_sum]
  have hBB_le_r : BB ≤ r := by linarith only [hBA_nn, hB_sum]
  have hBA_le1 : BA ≤ 1 := hBA_le_r.trans hr1
  have hBB_le1 : BB ≤ 1 := hBB_le_r.trans hr1
  set dA1 := (1 / 2 : ℝ) • (Ap - Am)
  set dA2 := (1 / 2 : ℝ) • (Ap + Am) - A0
  set dB1 := (1 / 2 : ℝ) • (Bp - Bm)
  set dB2 := (1 / 2 : ℝ) • (Bp + Bm) - B0
  have hdA1_b : frobNorm dA1 ≤ 2 * BA := by
    have h := frobNorm_add_le (dA1 - KA) KA
    rw [sub_add_cancel] at h
    have h1 : c1 * r * BA ≤ BA := mul_le_of_le_one_left hBA_nn hc1r_le1
    linarith only [h, hdA1, hKA_le, h1]
  have hdB1_b : frobNorm dB1 ≤ 2 * BB := by
    have h := frobNorm_add_le (dB1 - KB) KB
    rw [sub_add_cancel] at h
    have h1 : c1 * r * BB ≤ BB := mul_le_of_le_one_left hBB_nn hc1r_le1
    linarith only [h, hdB1, hKB_le, h1]
  have hKA2_le : frobNorm ((1 / 2 : ℝ) • (KA ^ 2)) ≤ BA ^ 2 := by
    rw [frobNorm_smul_real_lbrc, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
    have hm := ((frobNorm_mul_le KA KA).trans
      (mul_le_mul hKA_le hKA_le (frobNorm_nonneg _) hBA_nn)).trans_eq (sq BA).symm
    have hnn := frobNorm_nonneg (KA * KA)
    linarith only [hm, hnn]
  have hKB2_le : frobNorm ((1 / 2 : ℝ) • (KB ^ 2)) ≤ BB ^ 2 := by
    rw [frobNorm_smul_real_lbrc, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
    have hm := ((frobNorm_mul_le KB KB).trans
      (mul_le_mul hKB_le hKB_le (frobNorm_nonneg _) hBB_nn)).trans_eq (sq BB).symm
    have hnn := frobNorm_nonneg (KB * KB)
    linarith only [hm, hnn]
  have hdA2_b : frobNorm dA2 ≤ (cz + 2) * BA ^ 2 := by
    have h1 := frobNorm_add_le (dA2 - ((1 / 2 : ℝ) • (KA ^ 2) + ZA))
      ((1 / 2 : ℝ) • (KA ^ 2) + ZA)
    rw [sub_add_cancel] at h1
    have h2 := frobNorm_add_le ((1 / 2 : ℝ) • (KA ^ 2)) ZA
    have h3 : c2 * r * BA ^ 2 ≤ BA ^ 2 := mul_le_of_le_one_left (sq_nonneg BA) hc2r_le1
    linarith only [h1, h2, hdA2, hKA2_le, hZA_le, h3]
  have hdB2_b : frobNorm dB2 ≤ (cz + 2) * BB ^ 2 := by
    have h1 := frobNorm_add_le (dB2 - ((1 / 2 : ℝ) • (KB ^ 2) + ZB))
      ((1 / 2 : ℝ) • (KB ^ 2) + ZB)
    rw [sub_add_cancel] at h1
    have h2 := frobNorm_add_le ((1 / 2 : ℝ) • (KB ^ 2)) ZB
    have h3 : c2 * r * BB ^ 2 ≤ BB ^ 2 := mul_le_of_le_one_left (sq_nonneg BB) hc2r_le1
    linarith only [h1, h2, hdB2, hKB2_le, hZB_le, h3]
  have hdA2_r : frobNorm dA2 ≤ (cz + 2) * r := by
    have hsq : BA ^ 2 ≤ r := by
      calc BA ^ 2 = BA * BA := sq BA
        _ ≤ 1 * r := mul_le_mul hBA_le1 hBA_le_r hBA_nn zero_le_one
        _ = r := one_mul r
    exact hdA2_b.trans (mul_le_mul_of_nonneg_left hsq hcz2_nn)
  have hdB2_r : frobNorm dB2 ≤ (cz + 2) * r := by
    have hsq : BB ^ 2 ≤ r := by
      calc BB ^ 2 = BB * BB := sq BB
        _ ≤ 1 * r := mul_le_mul hBB_le1 hBB_le_r hBB_nn zero_le_one
        _ = r := one_mul r
    exact hdB2_b.trans (mul_le_mul_of_nonneg_left hsq hcz2_nn)
  have hA0B0 : frobNorm (A0 * B0 - 1) ≤ (3 * c0) * r := by
    have hid : A0 * B0 - 1 = (A0 - 1) + (B0 - 1) + (A0 - 1) * (B0 - 1) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
    rw [hid]
    have hm := (frobNorm_mul_le (A0 - 1) (B0 - 1)).trans
      (mul_le_mul hA0 hB0 (frobNorm_nonneg _) (mul_nonneg hc0 hr_nn))
    have hcr2 : (c0 * r) * (c0 * r) ≤ c0 * r :=
      mul_le_of_le_one_left (mul_nonneg hc0 hr_nn) hc0r_le1
    have ht1 := frobNorm_add_le ((A0 - 1) + (B0 - 1)) ((A0 - 1) * (B0 - 1))
    have ht2 := frobNorm_add_le (A0 - 1) (B0 - 1)
    linarith only [hm, hcr2, ht1, ht2, hA0, hB0]
  obtain ⟨hp1, hp2⟩ := prod_pair_midpoint_and_odd_diff_lbrc Ap Am A0 Bp Bm B0
  refine ⟨by rw [Matrix.conjTranspose_add, hKA_sk, hKB_sk]; abel,
    (frobNorm_add_le KA KB).trans (add_le_add hKA_le hKB_le),
    hA0B0, ?_, ?_⟩
  · rw [hp1]
    have hid : (A0 + dA2) * dB1 + dA1 * (B0 + dB2) - (KA + KB) =
        (dA1 - KA) + (dB1 - KB) + (A0 - 1) * dB1 + dA2 * dB1 +
          dA1 * (B0 - 1) + dA1 * dB2 := by
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one]; abel
    rw [hid]
    have t3 : frobNorm ((A0 - 1) * dB1) ≤ 2 * c0 * r * BB :=
      ((frobNorm_mul_le _ _).trans
        (mul_le_mul hA0 hdB1_b (frobNorm_nonneg _) (mul_nonneg hc0 hr_nn))).trans_eq (by ring)
    have t4 : frobNorm (dA2 * dB1) ≤ (2 * cz + 4) * r * BB :=
      ((frobNorm_mul_le _ _).trans
        (mul_le_mul hdA2_r hdB1_b (frobNorm_nonneg _)
          (mul_nonneg hcz2_nn hr_nn))).trans_eq (by ring)
    have t5 : frobNorm (dA1 * (B0 - 1)) ≤ 2 * c0 * r * BA :=
      ((frobNorm_mul_le _ _).trans
        (mul_le_mul hdA1_b hB0 (frobNorm_nonneg _)
          (mul_nonneg zero_le_two hBA_nn))).trans_eq (by ring)
    have t6 : frobNorm (dA1 * dB2) ≤ (2 * cz + 4) * r * BA :=
      ((frobNorm_mul_le _ _).trans
        (mul_le_mul hdA1_b hdB2_r (frobNorm_nonneg _)
          (mul_nonneg zero_le_two hBA_nn))).trans_eq (by ring)
    have u1 := frobNorm_add_le
      ((dA1 - KA) + (dB1 - KB) + (A0 - 1) * dB1 + dA2 * dB1 + dA1 * (B0 - 1))
      (dA1 * dB2)
    have u2 := frobNorm_add_le
      ((dA1 - KA) + (dB1 - KB) + (A0 - 1) * dB1 + dA2 * dB1) (dA1 * (B0 - 1))
    have u3 := frobNorm_add_le ((dA1 - KA) + (dB1 - KB) + (A0 - 1) * dB1) (dA2 * dB1)
    have u4 := frobNorm_add_le ((dA1 - KA) + (dB1 - KB)) ((A0 - 1) * dB1)
    have u5 := frobNorm_add_le (dA1 - KA) (dB1 - KB)
    have hc_coef : 0 ≤ 2 * c0 + 2 * cz + 4 := by linarith only [hc0, hcz]
    have hrA : 0 ≤ (2 * c0 + 2 * cz + 4) * r * BA :=
      mul_nonneg (mul_nonneg hc_coef hr_nn) hBA_nn
    have hrB : 0 ≤ (2 * c0 + 2 * cz + 4) * r * BB :=
      mul_nonneg (mul_nonneg hc_coef hr_nn) hBB_nn
    have hsum_alg : (c1 + 2 * c0 + 2 * cz + 4) * r * (BA + BB) =
        c1 * r * BA + c1 * r * BB + (2 * c0 + 2 * cz + 4) * r * BA +
          (2 * c0 + 2 * cz + 4) * r * BB := by ring
    rw [hsum_alg]
    linarith only [u1, u2, u3, u4, u5, hdA1, hdB1, t3, t4, t5, t6, hrA, hrB]
  · set Z_AB := ZA + ZB + (1 / 2 : ℝ) • (KA * KB - KB * KA)
    have hZ_tr : Matrix.trace Z_AB = 0 := by
      dsimp only [Z_AB]
      rw [Matrix.trace_add, Matrix.trace_add, hZA_tr, hZB_tr, zero_add, zero_add,
        Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, smul_zero]
    have hcomm_le : frobNorm ((1 / 2 : ℝ) • (KA * KB - KB * KA)) ≤ 2 * BA * BB := by
      rw [frobNorm_smul_real_lbrc, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hs := frobNorm_sub_le (KA * KB) (KB * KA)
      have m1 := (frobNorm_mul_le KA KB).trans
        (mul_le_mul hKA_le hKB_le (frobNorm_nonneg _) hBA_nn)
      have m2 : frobNorm (KB * KA) ≤ BA * BB :=
        ((frobNorm_mul_le KB KA).trans
          (mul_le_mul hKB_le hKA_le (frobNorm_nonneg _) hBB_nn)).trans_eq (mul_comm BB BA)
      have hprod_nn := mul_nonneg hBA_nn hBB_nn
      linarith only [hs, m1, m2, hprod_nn]
    have hZ_le : frobNorm Z_AB ≤ (cz + 1) * (BA + BB) ^ 2 := by
      dsimp only [Z_AB]
      have h1 := frobNorm_add_le (ZA + ZB) ((1 / 2 : ℝ) • (KA * KB - KB * KA))
      have h2 := frobNorm_add_le ZA ZB
      have hcross : 0 ≤ cz * (2 * BA * BB) :=
        mul_nonneg hcz (mul_nonneg (mul_nonneg zero_le_two hBA_nn) hBB_nn)
      nlinarith only [h1, h2, hZA_le, hZB_le, hcomm_le, hcross, sq_nonneg BA, sq_nonneg BB]
    refine ⟨Z_AB, hZ_tr, hZ_le, ?_⟩
    rw [hp2]
    have hq_id : (1 / 2 : ℝ) • ((KA + KB) ^ 2) + Z_AB =
        ((1 / 2 : ℝ) • (KA ^ 2) + ZA) + ((1 / 2 : ℝ) • (KB ^ 2) + ZB) + KA * KB := by
      dsimp only [Z_AB]
      simp only [sq, Matrix.add_mul, Matrix.mul_add, smul_add, smul_sub]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
      push_cast; ring
    rw [hq_id]
    have hid : dA2 * B0 + A0 * dB2 + dA2 * dB2 + dA1 * dB1 -
          (((1 / 2 : ℝ) • (KA ^ 2) + ZA) + ((1 / 2 : ℝ) • (KB ^ 2) + ZB) + KA * KB) =
        (dA2 - ((1 / 2 : ℝ) • (KA ^ 2) + ZA)) + dA2 * (B0 - 1) +
          (dB2 - ((1 / 2 : ℝ) • (KB ^ 2) + ZB)) + (A0 - 1) * dB2 +
          dA2 * dB2 + (dA1 - KA) * dB1 + KA * (dB1 - KB) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
    rw [hid]
    set B2 := (BA + BB) ^ 2
    have hB2_le : BB ^ 2 ≤ B2 := by dsimp only [B2]; nlinarith only [hBA_nn, hBB_nn]
    have hAB_le : BA * BB ≤ B2 := by
      dsimp only [B2]; nlinarith only [hBA_nn, hBB_nn, sq_nonneg BA, sq_nonneg BB]
    have hsum_sq_le : BA ^ 2 + BB ^ 2 ≤ B2 := by
      dsimp only [B2]; nlinarith only [hBA_nn, hBB_nn]
    have s13 : frobNorm (dA2 - ((1 / 2 : ℝ) • (KA ^ 2) + ZA)) +
        frobNorm (dB2 - ((1 / 2 : ℝ) • (KB ^ 2) + ZB)) ≤ c2 * r * B2 := by
      have hm := mul_le_mul_of_nonneg_left hsum_sq_le (mul_nonneg _hc2 hr_nn)
      linarith only [hdA2, hdB2, hm]
    have s2 : frobNorm (dA2 * (B0 - 1)) ≤ (cz + 2) * c0 * r * BA ^ 2 :=
      ((frobNorm_mul_le _ _).trans
        (mul_le_mul hdA2_b hB0 (frobNorm_nonneg _)
          (mul_nonneg hcz2_nn (sq_nonneg BA)))).trans_eq (by ring)
    have s4 : frobNorm ((A0 - 1) * dB2) ≤ (cz + 2) * c0 * r * BB ^ 2 :=
      ((frobNorm_mul_le _ _).trans
        (mul_le_mul hA0 hdB2_b (frobNorm_nonneg _) (mul_nonneg hc0 hr_nn))).trans_eq (by ring)
    have s24 : frobNorm (dA2 * (B0 - 1)) + frobNorm ((A0 - 1) * dB2) ≤
        (cz + 2) * c0 * r * B2 := by
      have hm := mul_le_mul_of_nonneg_left hsum_sq_le
        (mul_nonneg (mul_nonneg hcz2_nn hc0) hr_nn)
      linarith only [s2, s4, hm]
    have s5 : frobNorm (dA2 * dB2) ≤ (cz + 2) ^ 2 * r * B2 :=
      (((frobNorm_mul_le _ _).trans
        (mul_le_mul hdA2_r hdB2_b (frobNorm_nonneg _)
          (mul_nonneg hcz2_nn hr_nn))).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hB2_le (mul_nonneg (sq_nonneg (cz + 2)) hr_nn))
    have s6 : frobNorm ((dA1 - KA) * dB1) ≤ 2 * c1 * r * B2 :=
      (((frobNorm_mul_le _ _).trans
        (mul_le_mul hdA1 hdB1_b (frobNorm_nonneg _)
          (mul_nonneg (mul_nonneg hc1 hr_nn) hBA_nn))).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hAB_le (mul_nonneg (mul_nonneg zero_le_two hc1) hr_nn))
    have s7 : frobNorm (KA * (dB1 - KB)) ≤ c1 * r * B2 :=
      (((frobNorm_mul_le _ _).trans
        (mul_le_mul hKA_le hdB1 (frobNorm_nonneg _) hBA_nn)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hAB_le (mul_nonneg hc1 hr_nn))
    have v1 := frobNorm_add_le
      ((dA2 - ((1 / 2 : ℝ) • (KA ^ 2) + ZA)) + dA2 * (B0 - 1) +
        (dB2 - ((1 / 2 : ℝ) • (KB ^ 2) + ZB)) + (A0 - 1) * dB2 +
        dA2 * dB2 + (dA1 - KA) * dB1) (KA * (dB1 - KB))
    have v2 := frobNorm_add_le
      ((dA2 - ((1 / 2 : ℝ) • (KA ^ 2) + ZA)) + dA2 * (B0 - 1) +
        (dB2 - ((1 / 2 : ℝ) • (KB ^ 2) + ZB)) + (A0 - 1) * dB2 + dA2 * dB2)
      ((dA1 - KA) * dB1)
    have v3 := frobNorm_add_le
      ((dA2 - ((1 / 2 : ℝ) • (KA ^ 2) + ZA)) + dA2 * (B0 - 1) +
        (dB2 - ((1 / 2 : ℝ) • (KB ^ 2) + ZB)) + (A0 - 1) * dB2) (dA2 * dB2)
    have v4 := frobNorm_add_le
      ((dA2 - ((1 / 2 : ℝ) • (KA ^ 2) + ZA)) + dA2 * (B0 - 1) +
        (dB2 - ((1 / 2 : ℝ) • (KB ^ 2) + ZB))) ((A0 - 1) * dB2)
    have v5 := frobNorm_add_le
      ((dA2 - ((1 / 2 : ℝ) • (KA ^ 2) + ZA)) + dA2 * (B0 - 1))
      (dB2 - ((1 / 2 : ℝ) • (KB ^ 2) + ZB))
    have v6 := frobNorm_add_le (dA2 - ((1 / 2 : ℝ) • (KA ^ 2) + ZA)) (dA2 * (B0 - 1))
    have halg : (c2 + (cz + 2) * c0 + 3 * c1 + (cz + 2) ^ 2) * r * B2 =
        c2 * r * B2 + (cz + 2) * c0 * r * B2 + (cz + 2) ^ 2 * r * B2 +
          2 * c1 * r * B2 + c1 * r * B2 := by ring
    rw [halg]
    linarith only [v1, v2, v3, v4, v5, v6, s13, s24, s5, s6, s7]

private lemma re_trace_of_normMidTuple_mul_near_one_lbrc {d : ℕ}
    {r r_loop c0 c1 c2 cz B : ℝ}
    {Ep Em E0 C_K : Matrix (Fin d) (Fin d) ℂ}
    (P_bg : unitaryGroup (Fin d) ℂ)
    (hB_nn : 0 ≤ B) (_hr_nn : 0 ≤ r) (_hc2 : 0 ≤ c2) (hc2r_le1 : c2 * r ≤ 1)
    (hP_bg : frobNorm (P_bg.1 - 1) ≤ 2 * r_loop)
    (hnt : NormMidTuple_lbrc r c0 c1 c2 cz B Ep Em E0 C_K) :
    ((Matrix.trace (Ep * P_bg.1)).re + (Matrix.trace (Em * P_bg.1)).re) / 2 -
        (Matrix.trace (E0 * P_bg.1)).re ≤
      -(1 / 2 : ℝ) * frobNorm C_K ^ 2 +
        (c2 * (d : ℝ) * r + 2 * (cz + 2) * r_loop) * B ^ 2 := by
  rcases hnt with ⟨hCK_sk, hCK_le, _, _, Z, hZ_tr, hZ_le, hd2⟩
  set dP2 := (1 / 2 : ℝ) • (Ep + Em) - E0
  have hlhs : ((Matrix.trace (Ep * P_bg.1)).re + (Matrix.trace (Em * P_bg.1)).re) / 2 -
      (Matrix.trace (E0 * P_bg.1)).re =
      (Matrix.trace dP2).re + (Matrix.trace (dP2 * (P_bg.1 - 1))).re := by
    have h1 : dP2 * P_bg.1 = (1 / 2 : ℝ) • (Ep * P_bg.1 + Em * P_bg.1) - E0 * P_bg.1 := by
      dsimp only [dP2]
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.add_mul]
    have h2 : dP2 * P_bg.1 = dP2 + dP2 * (P_bg.1 - 1) := by
      rw [Matrix.mul_sub, Matrix.mul_one, add_sub_cancel]
    have htr1 : (Matrix.trace (dP2 * P_bg.1)).re =
        ((Matrix.trace (Ep * P_bg.1)).re + (Matrix.trace (Em * P_bg.1)).re) / 2 -
          (Matrix.trace (E0 * P_bg.1)).re := by
      rw [h1, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
        Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]; ring
    rw [← htr1, h2, Matrix.trace_add, Complex.add_re]
  rw [hlhs]
  set Q_lead := (1 / 2 : ℝ) • (C_K ^ 2) + Z
  have htr_Q : (Matrix.trace Q_lead).re = -(1 / 2 : ℝ) * frobNorm C_K ^ 2 := by
    dsimp only [Q_lead]
    rw [Matrix.trace_add, hZ_tr, add_zero, Matrix.trace_smul]
    have hCK2 : C_K ^ 2 = -(C_Kᴴ * C_K) := by rw [sq, hCK_sk, Matrix.neg_mul, neg_neg]
    have htr_self : (Matrix.trace (C_Kᴴ * C_K)).re = frobNorm C_K ^ 2 := by
      rw [← frobInner_self_eq_frobNorm_sq]; rfl
    rw [hCK2, Matrix.trace_neg, smul_neg, Complex.neg_re, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, htr_self]
    ring
  have htr_rem1 : |(Matrix.trace (dP2 - Q_lead)).re| ≤ (d : ℝ) * (c2 * r * B ^ 2) := by
    have hrw : dP2 - Q_lead = (dP2 - Q_lead) * (1 : unitaryGroup (Fin d) ℂ).1 := by
      change _ = (dP2 - Q_lead) * 1; rw [Matrix.mul_one]
    have hle := abs_re_trace_mul_unitary_le_lbrc (dP2 - Q_lead) 1
    rw [← hrw] at hle
    have hsqrt_le : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · simp
      · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
        have hsq : Real.sqrt (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg d), sq]
          exact le_mul_of_one_le_left (Nat.cast_nonneg d) hd1
        exact (abs_le_of_sq_le_sq' hsq (Nat.cast_nonneg d)).2
    exact hle.trans ((mul_le_mul hsqrt_le hd2 (frobNorm_nonneg _) (Nat.cast_nonneg d)).trans_eq
      (by ring))
  have hdP2_norm : frobNorm dP2 ≤ (cz + 2) * B ^ 2 := by
    have hCK2_le : frobNorm ((1 / 2 : ℝ) • (C_K ^ 2)) ≤ B ^ 2 := by
      rw [frobNorm_smul_real_lbrc, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
      have hm := (frobNorm_mul_le C_K C_K).trans
        (mul_le_mul hCK_le hCK_le (frobNorm_nonneg _) hB_nn)
      linarith [frobNorm_nonneg (C_K * C_K), show B * B = B ^ 2 by ring]
    have h1 := frobNorm_add_le (dP2 - Q_lead) Q_lead
    rw [sub_add_cancel] at h1
    have h2 := frobNorm_add_le ((1 / 2 : ℝ) • (C_K ^ 2)) Z
    have h3 : c2 * r * B ^ 2 ≤ B ^ 2 := mul_le_of_le_one_left (sq_nonneg B) hc2r_le1
    linarith
  have htr_rem2 : |(Matrix.trace (dP2 * (P_bg.1 - 1))).re| ≤
      2 * (cz + 2) * r_loop * B ^ 2 := by
    have hfrob : (Matrix.trace (dP2 * (P_bg.1 - 1))).re = frobInner (dP2ᴴ) (P_bg.1 - 1) := by
      unfold frobInner; rw [Matrix.conjTranspose_conjTranspose]
    rw [hfrob]
    have hcs := abs_frobInner_le_mul_lbrc (dP2ᴴ) (P_bg.1 - 1)
    rw [frobNorm_conjTranspose_lbrc] at hcs
    have hcz_nn : 0 ≤ (cz + 2) * B ^ 2 :=
      (frobNorm_nonneg dP2).trans hdP2_norm
    exact hcs.trans ((mul_le_mul hdP2_norm hP_bg (frobNorm_nonneg _) hcz_nn).trans_eq (by ring))
  have hsplit : (Matrix.trace dP2).re =
      (Matrix.trace Q_lead).re + (Matrix.trace (dP2 - Q_lead)).re := by
    rw [← Complex.add_re, ← Matrix.trace_add, add_sub_cancel]
  rw [hsplit, htr_Q]
  have hb1 := (abs_le.mp htr_rem1).2
  have hb2 := (abs_le.mp htr_rem2).2
  have halg : (d : ℝ) * (c2 * r * B ^ 2) + 2 * (cz + 2) * r_loop * B ^ 2 =
      (c2 * (d : ℝ) * r + 2 * (cz + 2) * r_loop) * B ^ 2 := by ring
  linarith

private def MidpointBounded_lbrc {d : ℕ} (r0 B1 B2 : ℝ)
    (Mp Mm M0 : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  frobNorm (M0 - 1) ≤ r0 ∧
  frobNorm ((1 / 2 : ℝ) • (Mp - Mm)) ≤ B1 ∧
  frobNorm ((1 / 2 : ℝ) • (Mp + Mm) - M0) ≤ B2

private lemma midpointBounded_one_lbrc {d : ℕ} :
    MidpointBounded_lbrc (d := d) 0 0 0 1 1 1 := by
  refine ⟨by rw [sub_self, frobNorm_zero], by rw [sub_self, smul_zero, frobNorm_zero], ?_⟩
  have h0 : (1 / 2 : ℝ) • ((1 : Matrix (Fin d) (Fin d) ℂ) + 1) - 1 = 0 := by
    rw [← two_smul ℝ (1 : Matrix (Fin d) (Fin d) ℂ), smul_smul]; norm_num
  rw [h0, frobNorm_zero]

private lemma midpointBounded_mul_lbrc {d : ℕ}
    {rA B1A B2A rB B1B B2B : ℝ}
    {Ap Am A0 Bp Bm B0 : Matrix (Fin d) (Fin d) ℂ}
    (hrA1 : rA ≤ 1) (hB2A1 : B2A ≤ 1) (hrB1 : rB ≤ 1) (hB2B1 : B2B ≤ 1)
    (hA : MidpointBounded_lbrc rA B1A B2A Ap Am A0)
    (hB : MidpointBounded_lbrc rB B1B B2B Bp Bm B0) :
    MidpointBounded_lbrc (2 * (rA + rB)) (3 * (B1A + B1B))
      (3 * (B2A + B2B) + B1A * B1B) (Ap * Bp) (Am * Bm) (A0 * B0) := by
  rcases hA with ⟨hA0, hdA1, hdA2⟩
  rcases hB with ⟨hB0, hdB1, hdB2⟩
  have hrA_nn : 0 ≤ rA := (frobNorm_nonneg _).trans hA0
  have hrB_nn : 0 ≤ rB := (frobNorm_nonneg _).trans hB0
  have hB1A_nn : 0 ≤ B1A := (frobNorm_nonneg _).trans hdA1
  have hB2A_nn : 0 ≤ B2A := (frobNorm_nonneg _).trans hdA2
  have hB2B_nn : 0 ≤ B2B := (frobNorm_nonneg _).trans hdB2
  obtain ⟨hp1, hp2⟩ := prod_pair_midpoint_and_odd_diff_lbrc Ap Am A0 Bp Bm B0
  refine ⟨?_, ?_, ?_⟩
  · have hid : A0 * B0 - 1 = (A0 - 1) + (B0 - 1) + (A0 - 1) * (B0 - 1) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
    rw [hid]
    have hm := (frobNorm_mul_le (A0 - 1) (B0 - 1)).trans
      (mul_le_mul hA0 hB0 (frobNorm_nonneg _) hrA_nn)
    have ht1 := frobNorm_add_le ((A0 - 1) + (B0 - 1)) ((A0 - 1) * (B0 - 1))
    have ht2 := frobNorm_add_le (A0 - 1) (B0 - 1)
    nlinarith
  · rw [hp1]
    set dA2 := (1 / 2 : ℝ) • (Ap + Am) - A0
    set dB2 := (1 / 2 : ℝ) • (Bp + Bm) - B0
    have h1 : (A0 + dA2) * ((1 / 2 : ℝ) • (Bp - Bm)) =
        (1 / 2 : ℝ) • (Bp - Bm) + ((A0 - 1) + dA2) * ((1 / 2 : ℝ) • (Bp - Bm)) := by
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul]; abel
    have h2 : ((1 / 2 : ℝ) • (Ap - Am)) * (B0 + dB2) =
        (1 / 2 : ℝ) • (Ap - Am) + ((1 / 2 : ℝ) • (Ap - Am)) * ((B0 - 1) + dB2) := by
      simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one]; abel
    rw [h1, h2]
    have hnA : frobNorm ((A0 - 1) + dA2) ≤ 2 :=
      (frobNorm_add_le _ _).trans (by linarith)
    have hnB : frobNorm ((B0 - 1) + dB2) ≤ 2 :=
      (frobNorm_add_le _ _).trans (by linarith)
    have m1 := (frobNorm_mul_le ((A0 - 1) + dA2) ((1 / 2 : ℝ) • (Bp - Bm))).trans
      (mul_le_mul hnA hdB1 (frobNorm_nonneg _) zero_le_two)
    have m2 := (frobNorm_mul_le ((1 / 2 : ℝ) • (Ap - Am)) ((B0 - 1) + dB2)).trans
      (mul_le_mul hdA1 hnB (frobNorm_nonneg _) hB1A_nn)
    have t1 := frobNorm_add_le
      ((1 / 2 : ℝ) • (Bp - Bm) + ((A0 - 1) + dA2) * ((1 / 2 : ℝ) • (Bp - Bm)))
      ((1 / 2 : ℝ) • (Ap - Am) + ((1 / 2 : ℝ) • (Ap - Am)) * ((B0 - 1) + dB2))
    have t2 := frobNorm_add_le ((1 / 2 : ℝ) • (Bp - Bm))
      (((A0 - 1) + dA2) * ((1 / 2 : ℝ) • (Bp - Bm)))
    have t3 := frobNorm_add_le ((1 / 2 : ℝ) • (Ap - Am))
      (((1 / 2 : ℝ) • (Ap - Am)) * ((B0 - 1) + dB2))
    linarith
  · rw [hp2]
    set dA1 := (1 / 2 : ℝ) • (Ap - Am)
    set dA2 := (1 / 2 : ℝ) • (Ap + Am) - A0
    set dB1 := (1 / 2 : ℝ) • (Bp - Bm)
    set dB2 := (1 / 2 : ℝ) • (Bp + Bm) - B0
    have hid : dA2 * B0 + A0 * dB2 + dA2 * dB2 + dA1 * dB1 =
        dA2 + dA2 * (B0 - 1) + dB2 + (A0 - 1) * dB2 + dA2 * dB2 + dA1 * dB1 := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]; abel
    rw [hid]
    have m1 := (frobNorm_mul_le dA2 (B0 - 1)).trans
      (mul_le_mul hdA2 (hB0.trans hrB1) (frobNorm_nonneg _) hB2A_nn)
    have m2 := (frobNorm_mul_le (A0 - 1) dB2).trans
      (mul_le_mul (hA0.trans hrA1) hdB2 (frobNorm_nonneg _) zero_le_one)
    have m3 := (frobNorm_mul_le dA2 dB2).trans
      (mul_le_mul hdA2 (hdB2.trans hB2B1) (frobNorm_nonneg _) hB2A_nn)
    have m4 := (frobNorm_mul_le dA1 dB1).trans
      (mul_le_mul hdA1 hdB1 (frobNorm_nonneg _) hB1A_nn)
    have u1 := frobNorm_add_le
      (dA2 + dA2 * (B0 - 1) + dB2 + (A0 - 1) * dB2 + dA2 * dB2) (dA1 * dB1)
    have u2 := frobNorm_add_le (dA2 + dA2 * (B0 - 1) + dB2 + (A0 - 1) * dB2) (dA2 * dB2)
    have u3 := frobNorm_add_le (dA2 + dA2 * (B0 - 1) + dB2) ((A0 - 1) * dB2)
    have u4 := frobNorm_add_le (dA2 + dA2 * (B0 - 1)) dB2
    have u5 := frobNorm_add_le dA2 (dA2 * (B0 - 1))
    linarith

private lemma midpointBounded_unitary_conj_lbrc {d : ℕ}
    {rP B1P B2P B1G B2G : ℝ}
    (Pp Pm P0 Gp Gm G0 : unitaryGroup (Fin d) ℂ)
    (hB2G1 : B2G ≤ 1)
    (hP : MidpointBounded_lbrc rP B1P B2P Pp.1 Pm.1 P0.1)
    (hG1 : frobNorm ((1 / 2 : ℝ) • (Gp.1 - Gm.1)) ≤ B1G)
    (hG2 : frobNorm ((1 / 2 : ℝ) • (Gp.1 + Gm.1) - G0.1) ≤ B2G) :
    MidpointBounded_lbrc rP (B1P + 2 * (rP + B1P + B2P) * B1G)
      (2 * B2P + 4 * B1G * B1P + (5 * B2G + 2 * B1G ^ 2) * (rP + B1P + B2P))
      ((Gp⁻¹ * Pp * Gp).1) ((Gm⁻¹ * Pm * Gm).1) ((G0⁻¹ * P0 * G0).1) := by
  rcases hP with ⟨hP0, hdP1, hdP2⟩
  have hrP_nn : 0 ≤ rP := (frobNorm_nonneg _).trans hP0
  have hB1P_nn : 0 ≤ B1P := (frobNorm_nonneg _).trans hdP1
  have hB2P_nn : 0 ≤ B2P := (frobNorm_nonneg _).trans hdP2
  have hB1G_nn : 0 ≤ B1G := (frobNorm_nonneg _).trans hG1
  have hB2G_nn : 0 ≤ B2G := (frobNorm_nonneg _).trans hG2
  set Ap := Pp.1 - 1
  set Am := Pm.1 - 1
  set A0 := P0.1 - 1
  have hconj_sub1 : ∀ (g p : unitaryGroup (Fin d) ℂ),
      (g⁻¹ * p * g).1 - 1 = ((g⁻¹ : unitaryGroup (Fin d) ℂ).1) * (p.1 - 1) * g.1 :=
    fun g p ↦ by
      have hg : ((g⁻¹ : unitaryGroup (Fin d) ℂ).1) * g.1 = 1 :=
        congrArg Subtype.val (inv_mul_cancel g)
      change ((g⁻¹ : unitaryGroup (Fin d) ℂ).1) * p.1 * g.1 - 1 = _
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hg]
  have h0 : frobNorm ((G0⁻¹ * P0 * G0).1 - 1) ≤ rP := by
    rw [hconj_sub1 G0 P0, frobNorm_unitary_mul_right _ G0,
      frobNorm_unitary_mul_left G0⁻¹ (P0.1 - 1)]
    exact hP0
  set dA1 := (1 / 2 : ℝ) • (Ap - Am)
  set dA2 := (1 / 2 : ℝ) • (Ap + Am) - A0
  have hdA1_eq : dA1 = (1 / 2 : ℝ) • (Pp.1 - Pm.1) := by
    dsimp only [dA1, Ap, Am]; congr 1; abel
  have hdA2_eq : dA2 = (1 / 2 : ℝ) • (Pp.1 + Pm.1) - P0.1 := by
    dsimp only [dA2, Ap, Am, A0]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  have hdA1_le : frobNorm dA1 ≤ B1P := by rwa [hdA1_eq]
  have hdA2_le : frobNorm dA2 ≤ B2P := by rwa [hdA2_eq]
  have hAp_le : frobNorm Ap ≤ rP + B1P + B2P := by
    have hid : Ap = A0 + dA2 + dA1 := by
      ext i j; dsimp only [dA1, dA2]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
      push_cast; ring
    rw [hid]
    have t1 := frobNorm_add_le (A0 + dA2) dA1
    have t2 := frobNorm_add_le A0 dA2
    linarith
  have hAm_le : frobNorm Am ≤ rP + B1P + B2P := by
    have hid : Am = A0 + dA2 - dA1 := by
      ext i j; dsimp only [dA1, dA2]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
      push_cast; ring
    rw [hid]
    have t1 := frobNorm_sub_le (A0 + dA2) dA1
    have t2 := frobNorm_add_le A0 dA2
    linarith
  set Gp_i := ((Gp⁻¹ : unitaryGroup (Fin d) ℂ).1)
  set Gm_i := ((Gm⁻¹ : unitaryGroup (Fin d) ℂ).1)
  set G0_i := ((G0⁻¹ : unitaryGroup (Fin d) ℂ).1)
  set dG1 := (1 / 2 : ℝ) • (Gp.1 - Gm.1)
  set dG2 := (1 / 2 : ℝ) • (Gp.1 + Gm.1) - G0.1
  set dGi1 := (1 / 2 : ℝ) • (Gp_i - Gm_i)
  set dGi2 := (1 / 2 : ℝ) • (Gp_i + Gm_i) - G0_i
  have hdGi1_le : frobNorm dGi1 ≤ B1G := by
    have hid : dGi1 = dG1ᴴ := by
      dsimp only [dGi1, dG1, Gp_i, Gm_i]
      simp only [unitary_inv_val_eq_star_lbrc, Matrix.conjTranspose_smul, star_trivial,
        Matrix.conjTranspose_sub]
    rw [hid, frobNorm_conjTranspose_lbrc]; exact hG1
  have hdGi2_le : frobNorm dGi2 ≤ B2G := by
    have hid : dGi2 = dG2ᴴ := by
      dsimp only [dGi2, dG2, Gp_i, Gm_i, G0_i]
      simp only [unitary_inv_val_eq_star_lbrc, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_add]
    rw [hid, frobNorm_conjTranspose_lbrc]; exact hG2
  have hdiff_id : (1 / 2 : ℝ) • ((Gp⁻¹ * Pp * Gp).1 - (Gm⁻¹ * Pm * Gm).1) =
      dGi1 * Ap * Gp.1 + Gm_i * dA1 * Gp.1 + Gm_i * Am * dG1 := by
    have h1 : (Gp⁻¹ * Pp * Gp).1 - (Gm⁻¹ * Pm * Gm).1 =
        ((Gp⁻¹ * Pp * Gp).1 - 1) - ((Gm⁻¹ * Pm * Gm).1 - 1) := by abel
    rw [h1, hconj_sub1 Gp Pp, hconj_sub1 Gm Pm]
    dsimp only [Gp_i, Gm_i, Ap, Am, dGi1, dA1, dG1]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  have h1_bd : frobNorm ((1 / 2 : ℝ) • ((Gp⁻¹ * Pp * Gp).1 - (Gm⁻¹ * Pm * Gm).1)) ≤
      B1P + 2 * (rP + B1P + B2P) * B1G := by
    rw [hdiff_id]
    have n1 : frobNorm (dGi1 * Ap * Gp.1) ≤ (rP + B1P + B2P) * B1G := by
      rw [frobNorm_unitary_mul_right _ Gp]
      exact (frobNorm_mul_le dGi1 Ap).trans
        ((mul_le_mul hdGi1_le hAp_le (frobNorm_nonneg _) hB1G_nn).trans_eq (by ring))
    have n2 : frobNorm (Gm_i * dA1 * Gp.1) ≤ B1P := by
      rw [frobNorm_unitary_mul_right _ Gp, frobNorm_unitary_mul_left Gm⁻¹ dA1]
      exact hdA1_le
    have n3 : frobNorm (Gm_i * Am * dG1) ≤ (rP + B1P + B2P) * B1G := by
      rw [Matrix.mul_assoc, frobNorm_unitary_mul_left Gm⁻¹ (Am * dG1)]
      exact (frobNorm_mul_le Am dG1).trans
        (mul_le_mul hAm_le hG1 (frobNorm_nonneg _) (by linarith))
    have t1 := frobNorm_add_le (dGi1 * Ap * Gp.1 + Gm_i * dA1 * Gp.1) (Gm_i * Am * dG1)
    have t2 := frobNorm_add_le (dGi1 * Ap * Gp.1) (Gm_i * dA1 * Gp.1)
    linarith
  refine ⟨h0, h1_bd, ?_⟩
  have hmid_id : (1 / 2 : ℝ) • ((Gp⁻¹ * Pp * Gp).1 + (Gm⁻¹ * Pm * Gm).1) -
        (G0⁻¹ * P0 * G0).1 =
      (1 / 2 : ℝ) • ((Gp_i * Ap) * Gp.1 + (Gm_i * Am) * Gm.1) - (G0_i * A0) * G0.1 := by
    have heq : ∀ (g p : unitaryGroup (Fin d) ℂ),
        (g⁻¹ * p * g).1 = 1 + (((g⁻¹ : unitaryGroup (Fin d) ℂ).1) * (p.1 - 1)) * g.1 :=
      fun g p ↦ by rw [← hconj_sub1 g p, add_sub_cancel]
    rw [heq Gp Pp, heq Gm Pm, heq G0 P0]
    dsimp only [Gp_i, Gm_i, G0_i, Ap, Am, A0]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  rw [hmid_id]
  obtain ⟨hL1, hL2⟩ := prod_pair_midpoint_and_odd_diff_lbrc Gp_i Gm_i G0_i Ap Am A0
  obtain ⟨_, hR2⟩ := prod_pair_midpoint_and_odd_diff_lbrc
    (Gp_i * Ap) (Gm_i * Am) (G0_i * A0) Gp.1 Gm.1 G0.1
  rw [hR2]
  set dL1 := (1 / 2 : ℝ) • (Gp_i * Ap - Gm_i * Am)
  set dL2 := (1 / 2 : ℝ) • (Gp_i * Ap + Gm_i * Am) - G0_i * A0
  set S_P := rP + B1P + B2P
  have hSP_nn : 0 ≤ S_P := by dsimp only [S_P]; linarith
  have hdL1_le : frobNorm dL1 ≤ 2 * B1P + 2 * B1G * S_P := by
    rw [hL1]
    have p1 : frobNorm ((G0_i + dGi2) * dA1) ≤ 2 * B1P := by
      rw [Matrix.add_mul]
      have h1 := frobNorm_add_le (G0_i * dA1) (dGi2 * dA1)
      rw [frobNorm_unitary_mul_left G0⁻¹ dA1] at h1
      have h2 := (frobNorm_mul_le dGi2 dA1).trans
        (mul_le_mul (hdGi2_le.trans hB2G1) hdA1_le (frobNorm_nonneg _) zero_le_one)
      linarith only [h1, h2, hdA1_le]
    have p2 : frobNorm (dGi1 * (A0 + dA2)) ≤ 2 * B1G * S_P := by
      have hn : frobNorm (A0 + dA2) ≤ 2 * S_P := by
        have h := frobNorm_add_le A0 dA2; dsimp only [S_P]
        linarith only [h, hP0, hdA2_le, hrP_nn, hB1P_nn, hB2P_nn]
      exact (frobNorm_mul_le dGi1 (A0 + dA2)).trans
        ((mul_le_mul hdGi1_le hn (frobNorm_nonneg _) hB1G_nn).trans_eq (by ring))
    exact (frobNorm_add_le _ _).trans (add_le_add p1 p2)
  have hdL2_le : frobNorm dL2 ≤ B2P + B1G * B1P + 2 * B2G * S_P := by
    rw [hL2]
    have q1 : frobNorm (dGi2 * A0) ≤ B2G * S_P :=
      (frobNorm_mul_le dGi2 A0).trans
        (mul_le_mul hdGi2_le (by dsimp only [S_P]; linarith only [hP0, hB1P_nn, hB2P_nn])
          (frobNorm_nonneg _) hB2G_nn)
    have q2 : frobNorm (G0_i * dA2) ≤ B2P := by
      rw [frobNorm_unitary_mul_left G0⁻¹ dA2]; exact hdA2_le
    have q3 : frobNorm (dGi2 * dA2) ≤ B2G * S_P :=
      (frobNorm_mul_le dGi2 dA2).trans
        (mul_le_mul hdGi2_le (by dsimp only [S_P]; linarith only [hdA2_le, hrP_nn, hB1P_nn])
          (frobNorm_nonneg _) hB2G_nn)
    have q4 : frobNorm (dGi1 * dA1) ≤ B1G * B1P :=
      (frobNorm_mul_le dGi1 dA1).trans
        (mul_le_mul hdGi1_le hdA1_le (frobNorm_nonneg _) hB1G_nn)
    have u1 := frobNorm_add_le (dGi2 * A0 + G0_i * dA2 + dGi2 * dA2) (dGi1 * dA1)
    have u2 := frobNorm_add_le (dGi2 * A0 + G0_i * dA2) (dGi2 * dA2)
    have u3 := frobNorm_add_le (dGi2 * A0) (G0_i * dA2)
    linarith only [u1, u2, u3, q1, q2, q3, q4]
  have r1 : frobNorm (dL2 * G0.1) ≤ B2P + B1G * B1P + 2 * B2G * S_P := by
    rw [frobNorm_unitary_mul_right dL2 G0]; exact hdL2_le
  have r2 : frobNorm ((G0_i * A0) * dG2) ≤ B2G * S_P := by
    rw [Matrix.mul_assoc, frobNorm_unitary_mul_left G0⁻¹ (A0 * dG2)]
    exact (frobNorm_mul_le A0 dG2).trans
      ((mul_le_mul (by dsimp only [S_P]; linarith only [hP0, hB1P_nn, hB2P_nn]) hG2
        (frobNorm_nonneg _) hSP_nn).trans_eq (by ring))
  have r3 : frobNorm (dL2 * dG2) ≤ B2P + B1G * B1P + 2 * B2G * S_P :=
    (frobNorm_mul_le dL2 dG2).trans
      ((mul_le_mul hdL2_le (hG2.trans hB2G1) (frobNorm_nonneg _)
        (add_nonneg (add_nonneg hB2P_nn (mul_nonneg hB1G_nn hB1P_nn))
          (mul_nonneg (mul_nonneg zero_le_two hB2G_nn) hSP_nn))).trans_eq (mul_one _))
  have r4 : frobNorm (dL1 * dG1) ≤ 2 * B1G * B1P + 2 * B1G ^ 2 * S_P :=
    (frobNorm_mul_le dL1 dG1).trans
      ((mul_le_mul hdL1_le hG1 (frobNorm_nonneg _)
        (add_nonneg (mul_nonneg zero_le_two hB1P_nn)
          (mul_nonneg (mul_nonneg zero_le_two hB1G_nn) hSP_nn))).trans_eq (by ring))
  have v1 := frobNorm_add_le
    (dL2 * G0.1 + (G0_i * A0) * dG2 + dL2 * dG2) (dL1 * dG1)
  have v2 := frobNorm_add_le (dL2 * G0.1 + (G0_i * A0) * dG2) (dL2 * dG2)
  have v3 := frobNorm_add_le (dL2 * G0.1) ((G0_i * A0) * dG2)
  dsimp only [S_P] at r1 r2 r3 r4
  linarith only [v1, v2, v3, r1, r2, r3, r4]

private lemma normMidTuple_weaken_lbrc {d : ℕ}
    {r c0 c1 c2 cz B c0' c1' c2' cz' B' : ℝ}
    {Ep Em E0 K : Matrix (Fin d) (Fin d) ℂ}
    (hr : 0 ≤ r) (hc0 : c0 ≤ c0') (hc1 : c1 ≤ c1') (hc2 : c2 ≤ c2')
    (hcz : cz ≤ cz') (hc1'_nn : 0 ≤ c1') (hc2'_nn : 0 ≤ c2') (hcz'_nn : 0 ≤ cz')
    (hB : B ≤ B') (h : NormMidTuple_lbrc r c0 c1 c2 cz B Ep Em E0 K) :
    NormMidTuple_lbrc r c0' c1' c2' cz' B' Ep Em E0 K := by
  rcases h with ⟨hK_sk, hK_le, h0, hd1, Z, hZ_tr, hZ_le, hd2⟩
  have hB_nn : 0 ≤ B := (frobNorm_nonneg K).trans hK_le
  have hB2 : B ^ 2 ≤ B' ^ 2 := pow_le_pow_left₀ hB_nn hB 2
  refine ⟨hK_sk, hK_le.trans hB,
    h0.trans (mul_le_mul_of_nonneg_right hc0 hr),
    hd1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 hr) hB_nn).trans
      (mul_le_mul_of_nonneg_left hB (mul_nonneg hc1'_nn hr))),
    Z, hZ_tr,
    hZ_le.trans ((mul_le_mul_of_nonneg_right hcz (sq_nonneg B)).trans
      (mul_le_mul_of_nonneg_left hB2 hcz'_nn)),
    hd2.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2 hr)
      (sq_nonneg B)).trans (mul_le_mul_of_nonneg_left hB2 (mul_nonneg hc2'_nn hr)))⟩

private lemma midpointBounded_weaken_lbrc {d : ℕ}
    {r0 B1 B2 r0' B1' B2' : ℝ} {Mp Mm M0 : Matrix (Fin d) (Fin d) ℂ}
    (hr : r0 ≤ r0') (h1 : B1 ≤ B1') (h2 : B2 ≤ B2')
    (h : MidpointBounded_lbrc r0 B1 B2 Mp Mm M0) :
    MidpointBounded_lbrc r0' B1' B2' Mp Mm M0 :=
  ⟨h.1.trans hr, h.2.1.trans h1, h.2.2.trans h2⟩

private lemma prod_pair_d2_norm_le_lbrc {d : ℕ}
    {r c0 c1 c2 cz BP BQ : ℝ}
    {Pp Pm P0 KP ZP Qp Qm Q0 KQ ZQ : Matrix (Fin d) (Fin d) ℂ}
    (hr_nn : 0 ≤ r) (hr1 : r ≤ 1)
    (hBP_nn : 0 ≤ BP) (hBQ_nn : 0 ≤ BQ) (hBPQ : BP + BQ ≤ r)
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hcz : 0 ≤ cz)
    (hcap : (c0 + c1 + c2 + cz) * r ≤ 1)
    (hKP : frobNorm KP ≤ BP) (hP0 : frobNorm (P0 - 1) ≤ c0 * r)
    (hdP1 : frobNorm ((1 / 2 : ℝ) • (Pp - Pm) - KP) ≤ c1 * r * BP)
    (hZP : frobNorm ZP ≤ cz * BP ^ 2)
    (hdP2 : frobNorm ((1 / 2 : ℝ) • (Pp + Pm) - P0 - ((1 / 2 : ℝ) • (KP ^ 2) + ZP)) ≤
      c2 * r * BP ^ 2)
    (hKQ : frobNorm KQ ≤ BQ) (hQ0 : frobNorm (Q0 - 1) ≤ c0 * r)
    (hdQ1 : frobNorm ((1 / 2 : ℝ) • (Qp - Qm) - KQ) ≤ c1 * r * BQ)
    (hZQ : frobNorm ZQ ≤ cz * BQ ^ 2)
    (hdQ2 : frobNorm ((1 / 2 : ℝ) • (Qp + Qm) - Q0 - ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ)) ≤
      c2 * r * BQ ^ 2) :
    frobNorm ((1 / 2 : ℝ) • (Pp * Qp + Pm * Qm) - P0 * Q0 -
        ((1 / 2 : ℝ) • ((KP + KQ) ^ 2) +
          (ZP + ZQ + (1 / 2 : ℝ) • (KP * KQ - KQ * KP)))) ≤
      (c2 + (cz + 2) * c0 + 3 * c1 + (cz + 2) ^ 2) * r * (BP + BQ) ^ 2 := by
  obtain ⟨_, hp2⟩ := prod_pair_midpoint_and_odd_diff_lbrc Pp Pm P0 Qp Qm Q0
  rw [hp2]
  set dA1 := (1 / 2 : ℝ) • (Pp - Pm)
  set dA2 := (1 / 2 : ℝ) • (Pp + Pm) - P0
  set dB1 := (1 / 2 : ℝ) • (Qp - Qm)
  set dB2 := (1 / 2 : ℝ) • (Qp + Qm) - Q0
  have hc1r : c1 * r ≤ 1 := by nlinarith only [hr_nn, hc0, hc1, hc2, hcz, hcap]
  have hc2r : c2 * r ≤ 1 := by nlinarith only [hr_nn, hc0, hc1, hc2, hcz, hcap]
  have hcz2_nn : 0 ≤ cz + 2 := by linarith only [hcz]
  have hdA1_b : frobNorm dA1 ≤ 2 * BP := by
    have h := frobNorm_add_le (dA1 - KP) KP; rw [sub_add_cancel] at h
    have h1 := mul_le_of_le_one_left hBP_nn hc1r
    linarith only [h, hdP1, hKP, h1]
  have hdB1_b : frobNorm dB1 ≤ 2 * BQ := by
    have h := frobNorm_add_le (dB1 - KQ) KQ; rw [sub_add_cancel] at h
    have h1 := mul_le_of_le_one_left hBQ_nn hc1r
    linarith only [h, hdQ1, hKQ, h1]
  have hKP2 : frobNorm ((1 / 2 : ℝ) • (KP ^ 2)) ≤ BP ^ 2 := by
    rw [frobNorm_smul_real_lbrc, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
    have hm := ((frobNorm_mul_le KP KP).trans
      (mul_le_mul hKP hKP (frobNorm_nonneg _) hBP_nn)).trans_eq (sq BP).symm
    have hnn := frobNorm_nonneg (KP * KP)
    linarith only [hm, hnn]
  have hKQ2 : frobNorm ((1 / 2 : ℝ) • (KQ ^ 2)) ≤ BQ ^ 2 := by
    rw [frobNorm_smul_real_lbrc, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
    have hm := ((frobNorm_mul_le KQ KQ).trans
      (mul_le_mul hKQ hKQ (frobNorm_nonneg _) hBQ_nn)).trans_eq (sq BQ).symm
    have hnn := frobNorm_nonneg (KQ * KQ)
    linarith only [hm, hnn]
  have hdA2_b : frobNorm dA2 ≤ (cz + 2) * BP ^ 2 := by
    have h1 := frobNorm_add_le (dA2 - ((1 / 2 : ℝ) • (KP ^ 2) + ZP))
      ((1 / 2 : ℝ) • (KP ^ 2) + ZP)
    rw [sub_add_cancel] at h1
    have h2 := frobNorm_add_le ((1 / 2 : ℝ) • (KP ^ 2)) ZP
    have h3 := mul_le_of_le_one_left (sq_nonneg BP) hc2r
    linarith only [h1, h2, hdP2, hKP2, hZP, h3]
  have hdB2_b : frobNorm dB2 ≤ (cz + 2) * BQ ^ 2 := by
    have h1 := frobNorm_add_le (dB2 - ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ))
      ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ)
    rw [sub_add_cancel] at h1
    have h2 := frobNorm_add_le ((1 / 2 : ℝ) • (KQ ^ 2)) ZQ
    have h3 := mul_le_of_le_one_left (sq_nonneg BQ) hc2r
    linarith only [h1, h2, hdQ2, hKQ2, hZQ, h3]
  have hdA2_r : frobNorm dA2 ≤ (cz + 2) * r := by
    have hBPr : BP ≤ r := by linarith only [hBQ_nn, hBPQ]
    have hBP1 : BP ≤ 1 := hBPr.trans hr1
    have hsq : BP ^ 2 ≤ r := by
      calc BP ^ 2 = BP * BP := sq BP
        _ ≤ 1 * r := mul_le_mul hBP1 hBPr hBP_nn zero_le_one
        _ = r := one_mul r
    exact hdA2_b.trans (mul_le_mul_of_nonneg_left hsq hcz2_nn)
  have hq_id : (1 / 2 : ℝ) • ((KP + KQ) ^ 2) +
        (ZP + ZQ + (1 / 2 : ℝ) • (KP * KQ - KQ * KP)) =
      ((1 / 2 : ℝ) • (KP ^ 2) + ZP) + ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ) + KP * KQ := by
    simp only [sq, Matrix.add_mul, Matrix.mul_add, smul_add, smul_sub]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  rw [hq_id]
  have hid : dA2 * Q0 + P0 * dB2 + dA2 * dB2 + dA1 * dB1 -
        (((1 / 2 : ℝ) • (KP ^ 2) + ZP) + ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ) + KP * KQ) =
      (dA2 - ((1 / 2 : ℝ) • (KP ^ 2) + ZP)) + dA2 * (Q0 - 1) +
        (dB2 - ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ)) + (P0 - 1) * dB2 +
        dA2 * dB2 + (dA1 - KP) * dB1 + KP * (dB1 - KQ) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
  rw [hid]
  set B2s := (BP + BQ) ^ 2
  have hB2_le : BQ ^ 2 ≤ B2s := by dsimp only [B2s]; nlinarith only [hBP_nn, hBQ_nn]
  have hAB_le : BP * BQ ≤ B2s := by
    dsimp only [B2s]; nlinarith only [hBP_nn, hBQ_nn, sq_nonneg BP, sq_nonneg BQ]
  have hsum_sq : BP ^ 2 + BQ ^ 2 ≤ B2s := by dsimp only [B2s]; nlinarith only [hBP_nn, hBQ_nn]
  have s13 : frobNorm (dA2 - ((1 / 2 : ℝ) • (KP ^ 2) + ZP)) +
      frobNorm (dB2 - ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ)) ≤ c2 * r * B2s := by
    have hm := mul_le_mul_of_nonneg_left hsum_sq (mul_nonneg hc2 hr_nn)
    linarith only [hdP2, hdQ2, hm]
  have s2 : frobNorm (dA2 * (Q0 - 1)) ≤ (cz + 2) * c0 * r * BP ^ 2 :=
    ((frobNorm_mul_le _ _).trans
      (mul_le_mul hdA2_b hQ0 (frobNorm_nonneg _)
        (mul_nonneg hcz2_nn (sq_nonneg BP)))).trans_eq (by ring)
  have s4 : frobNorm ((P0 - 1) * dB2) ≤ (cz + 2) * c0 * r * BQ ^ 2 :=
    ((frobNorm_mul_le _ _).trans
      (mul_le_mul hP0 hdB2_b (frobNorm_nonneg _) (mul_nonneg hc0 hr_nn))).trans_eq (by ring)
  have s24 : frobNorm (dA2 * (Q0 - 1)) + frobNorm ((P0 - 1) * dB2) ≤
      (cz + 2) * c0 * r * B2s := by
    have hm := mul_le_mul_of_nonneg_left hsum_sq (mul_nonneg (mul_nonneg hcz2_nn hc0) hr_nn)
    linarith only [s2, s4, hm]
  have s5 : frobNorm (dA2 * dB2) ≤ (cz + 2) ^ 2 * r * B2s :=
    (((frobNorm_mul_le _ _).trans
      (mul_le_mul hdA2_r hdB2_b (frobNorm_nonneg _)
        (mul_nonneg hcz2_nn hr_nn))).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hB2_le (mul_nonneg (sq_nonneg (cz + 2)) hr_nn))
  have s6 : frobNorm ((dA1 - KP) * dB1) ≤ 2 * c1 * r * B2s :=
    (((frobNorm_mul_le _ _).trans
      (mul_le_mul hdP1 hdB1_b (frobNorm_nonneg _)
        (mul_nonneg (mul_nonneg hc1 hr_nn) hBP_nn))).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hAB_le (mul_nonneg (mul_nonneg zero_le_two hc1) hr_nn))
  have s7 : frobNorm (KP * (dB1 - KQ)) ≤ c1 * r * B2s :=
    (((frobNorm_mul_le _ _).trans
      (mul_le_mul hKP hdQ1 (frobNorm_nonneg _) hBP_nn)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hAB_le (mul_nonneg hc1 hr_nn))
  have v1 := frobNorm_add_le
    ((dA2 - ((1 / 2 : ℝ) • (KP ^ 2) + ZP)) + dA2 * (Q0 - 1) +
      (dB2 - ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ)) + (P0 - 1) * dB2 +
      dA2 * dB2 + (dA1 - KP) * dB1) (KP * (dB1 - KQ))
  have v2 := frobNorm_add_le
    ((dA2 - ((1 / 2 : ℝ) • (KP ^ 2) + ZP)) + dA2 * (Q0 - 1) +
      (dB2 - ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ)) + (P0 - 1) * dB2 + dA2 * dB2)
    ((dA1 - KP) * dB1)
  have v3 := frobNorm_add_le
    ((dA2 - ((1 / 2 : ℝ) • (KP ^ 2) + ZP)) + dA2 * (Q0 - 1) +
      (dB2 - ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ)) + (P0 - 1) * dB2) (dA2 * dB2)
  have v4 := frobNorm_add_le
    ((dA2 - ((1 / 2 : ℝ) • (KP ^ 2) + ZP)) + dA2 * (Q0 - 1) +
      (dB2 - ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ))) ((P0 - 1) * dB2)
  have v5 := frobNorm_add_le
    ((dA2 - ((1 / 2 : ℝ) • (KP ^ 2) + ZP)) + dA2 * (Q0 - 1))
    (dB2 - ((1 / 2 : ℝ) • (KQ ^ 2) + ZQ))
  have v6 := frobNorm_add_le (dA2 - ((1 / 2 : ℝ) • (KP ^ 2) + ZP)) (dA2 * (Q0 - 1))
  have halg : (c2 + (cz + 2) * c0 + 3 * c1 + (cz + 2) ^ 2) * r * B2s =
      c2 * r * B2s + (cz + 2) * c0 * r * B2s + (cz + 2) ^ 2 * r * B2s +
        2 * c1 * r * B2s + c1 * r * B2s := by ring
  rw [halg]
  linarith only [v1, v2, v3, v4, v5, v6, s13, s24, s5, s6, s7]

private lemma four_factor_rails_midpointBounded_lbrc {d : ℕ}
    {r r_loop B1 B2 B3 B4 : ℝ}
    {Ep1 Em1 E01 K1 Ep2 Em2 E02 K2 Ep3 Em3 E03 K3 Ep4 Em4 E04 K4 : Matrix (Fin d) (Fin d) ℂ}
    (P_bg : unitaryGroup (Fin d) ℂ)
    (hr_nn : 0 ≤ r) (hr_small : 400 * r ≤ 1)
    (hB_sum : B1 + B2 + B3 + B4 ≤ r)
    (hP_bg : frobNorm (P_bg.1 - 1) ≤ 2 * r_loop)
    (h1 : NormMidTuple_lbrc r 2 22 94 0 B1 Ep1 Em1 E01 K1)
    (h2 : NormMidTuple_lbrc r 2 22 94 0 B2 Ep2 Em2 E02 K2)
    (h3 : NormMidTuple_lbrc r 2 22 94 0 B3 Ep3 Em3 E03 K3)
    (h4 : NormMidTuple_lbrc r 2 22 94 0 B4 Ep4 Em4 E04 K4) :
    let B := B1 + B2 + B3 + B4
    let C_K := (K1 + K2) + (K3 + K4)
    NormMidTuple_lbrc r 18 48 285 2 B
      (((Ep1 * Ep2) * (Ep3 * Ep4))) (((Em1 * Em2) * (Em3 * Em4)))
      (((E01 * E02) * (E03 * E04))) C_K ∧
    MidpointBounded_lbrc (18 * r + 2 * r_loop) (frobNorm C_K + 48 * r * B)
      ((1 / 2 : ℝ) * frobNorm C_K ^ 2 + B * (2 * B2 + 2 * B4 + 2 * frobNorm C_K) +
        285 * r * B ^ 2)
      ((((Ep1 * Ep2) * (Ep3 * Ep4)) * P_bg.1))
      ((((Em1 * Em2) * (Em3 * Em4)) * P_bg.1))
      ((((E01 * E02) * (E03 * E04)) * P_bg.1)) := by
  have hB1_nn : 0 ≤ B1 := (frobNorm_nonneg K1).trans h1.2.1
  have hB2_nn : 0 ≤ B2 := (frobNorm_nonneg K2).trans h2.2.1
  have hB3_nn : 0 ≤ B3 := (frobNorm_nonneg K3).trans h3.2.1
  have hB4_nn : 0 ≤ B4 := (frobNorm_nonneg K4).trans h4.2.1
  have hr1 : r ≤ 1 := by linarith only [hr_nn, hr_small]
  have h12 : NormMidTuple_lbrc r 6 30 168 1 (B1 + B2)
      (Ep1 * Ep2) (Em1 * Em2) (E01 * E02) (K1 + K2) := by
    have h := normMidTuple_mul_lbrc hr_nn hr1 hB1_nn hB2_nn
      (by linarith only [hB_sum, hB3_nn, hB4_nn])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [hr_small]) h1 h2
    norm_num at h; exact h
  have h34 : NormMidTuple_lbrc r 6 30 168 1 (B3 + B4)
      (Ep3 * Ep4) (Em3 * Em4) (E03 * E04) (K3 + K4) := by
    have h := normMidTuple_mul_lbrc hr_nn hr1 hB3_nn hB4_nn
      (by linarith only [hB_sum, hB1_nn, hB2_nn])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [hr_small]) h3 h4
    norm_num at h; exact h
  have h1234 : NormMidTuple_lbrc r 18 48 285 2 ((B1 + B2) + (B3 + B4))
      ((Ep1 * Ep2) * (Ep3 * Ep4)) ((Em1 * Em2) * (Em3 * Em4))
      ((E01 * E02) * (E03 * E04)) ((K1 + K2) + (K3 + K4)) := by
    have h := normMidTuple_mul_lbrc hr_nn hr1 (add_nonneg hB1_nn hB2_nn) (add_nonneg hB3_nn hB4_nn)
      (by linarith only [hB_sum])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [hr_small]) h12 h34
    norm_num at h; exact h
  have hB_eq : (B1 + B2) + (B3 + B4) = B1 + B2 + B3 + B4 := by ring
  rw [hB_eq] at h1234
  refine ⟨h1234, ?_⟩
  set B := B1 + B2 + B3 + B4
  set C_K := (K1 + K2) + (K3 + K4)
  set Ep := (Ep1 * Ep2) * (Ep3 * Ep4)
  set Em := (Em1 * Em2) * (Em3 * Em4)
  set E0 := (E01 * E02) * (E03 * E04)
  have hm0 : frobNorm (E0 * P_bg.1 - 1) ≤ 18 * r + 2 * r_loop := by
    have hid : E0 * P_bg.1 - 1 = (E0 - 1) * P_bg.1 + (P_bg.1 - 1) := by
      rw [Matrix.sub_mul, Matrix.one_mul]; abel
    rw [hid]
    have ht := frobNorm_add_le ((E0 - 1) * P_bg.1) (P_bg.1 - 1)
    rw [frobNorm_unitary_mul_right (E0 - 1) P_bg] at ht
    have he0 := h1234.2.2.1
    linarith only [ht, he0, hP_bg]
  have hm1 : frobNorm ((1 / 2 : ℝ) • (Ep * P_bg.1 - Em * P_bg.1)) ≤
      frobNorm C_K + 48 * r * B := by
    have hid : (1 / 2 : ℝ) • (Ep * P_bg.1 - Em * P_bg.1) =
        ((1 / 2 : ℝ) • (Ep - Em)) * P_bg.1 := by
      rw [← Matrix.sub_mul, Matrix.smul_mul]
    rw [hid, frobNorm_unitary_mul_right _ P_bg]
    have ht := frobNorm_add_le ((1 / 2 : ℝ) • (Ep - Em) - C_K) C_K
    rw [sub_add_cancel] at ht
    have hd1 := h1234.2.2.2.1
    linarith only [ht, hd1]
  rcases h1 with ⟨_, hK1_le, hE01, hd11, Z1, _, hZ1_le, hd21⟩
  rcases h2 with ⟨_, hK2_le, hE02, hd12, Z2, _, hZ2_le, hd22⟩
  rcases h3 with ⟨_, hK3_le, hE03, hd13, Z3, _, hZ3_le, hd23⟩
  rcases h4 with ⟨_, hK4_le, hE04, hd14, Z4, _, hZ4_le, hd24⟩
  have hZ0 : ∀ {Z : Matrix (Fin d) (Fin d) ℂ} {Bv : ℝ},
      frobNorm Z ≤ 0 * Bv ^ 2 → Z = 0 := fun {Z Bv} h ↦ by
    rw [zero_mul, frobNorm_eq_frob] at h
    exact norm_le_zero_iff.mp h
  rw [hZ0 hZ1_le, add_zero] at hd21
  rw [hZ0 hZ2_le, add_zero] at hd22
  rw [hZ0 hZ3_le, add_zero] at hd23
  rw [hZ0 hZ4_le, add_zero] at hd24
  set ZA := (1 / 2 : ℝ) • (K1 * K2 - K2 * K1)
  have hZA_norm : frobNorm ZA ≤ 2 * B1 * B2 := by
    dsimp only [ZA]
    rw [frobNorm_smul_real_lbrc, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hs := frobNorm_sub_le (K1 * K2) (K2 * K1)
    have m1 := (frobNorm_mul_le K1 K2).trans
      (mul_le_mul hK1_le hK2_le (frobNorm_nonneg _) hB1_nn)
    have m2 : frobNorm (K2 * K1) ≤ B1 * B2 :=
      ((frobNorm_mul_le K2 K1).trans
        (mul_le_mul hK2_le hK1_le (frobNorm_nonneg _) hB2_nn)).trans_eq (mul_comm B2 B1)
    have hprod_nn := mul_nonneg hB1_nn hB2_nn
    linarith only [hs, m1, m2, hprod_nn]
  set ZB := (1 / 2 : ℝ) • (K3 * K4 - K4 * K3)
  have hZB_norm : frobNorm ZB ≤ 2 * B3 * B4 := by
    dsimp only [ZB]
    rw [frobNorm_smul_real_lbrc, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hs := frobNorm_sub_le (K3 * K4) (K4 * K3)
    have m1 := (frobNorm_mul_le K3 K4).trans
      (mul_le_mul hK3_le hK4_le (frobNorm_nonneg _) hB3_nn)
    have m2 : frobNorm (K4 * K3) ≤ B3 * B4 :=
      ((frobNorm_mul_le K4 K3).trans
        (mul_le_mul hK4_le hK3_le (frobNorm_nonneg _) hB4_nn)).trans_eq (mul_comm B4 B3)
    have hprod_nn := mul_nonneg hB3_nn hB4_nn
    linarith only [hs, m1, m2, hprod_nn]
  have hd2_A : frobNorm ((1 / 2 : ℝ) • (Ep1 * Ep2 + Em1 * Em2) - E01 * E02 -
      ((1 / 2 : ℝ) • ((K1 + K2) ^ 2) + ZA)) ≤ 168 * r * (B1 + B2) ^ 2 := by
    have h := prod_pair_d2_norm_le_lbrc (c0 := 2) (c1 := 22) (c2 := 94) (cz := 0)
      (ZP := 0) (ZQ := 0)
      hr_nn hr1 hB1_nn hB2_nn (by linarith only [hB_sum, hB3_nn, hB4_nn])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only [hr_small])
      hK1_le hE01 hd11 (by simp [frobNorm_zero]) (by simpa only [add_zero] using hd21)
      hK2_le hE02 hd12 (by simp [frobNorm_zero]) (by simpa only [add_zero] using hd22)
    have hm0 : (0 : Matrix (Fin d) (Fin d) ℂ) + 0 + ZA = ZA := by rw [add_zero, zero_add]
    have hc_eq : (94 + (0 + 2) * 2 + 3 * 22 + (0 + 2) ^ 2 : ℝ) = 168 := by norm_num
    rw [hm0, hc_eq] at h
    exact h
  have hd2_B : frobNorm ((1 / 2 : ℝ) • (Ep3 * Ep4 + Em3 * Em4) - E03 * E04 -
      ((1 / 2 : ℝ) • ((K3 + K4) ^ 2) + ZB)) ≤ 168 * r * (B3 + B4) ^ 2 := by
    have h := prod_pair_d2_norm_le_lbrc (c0 := 2) (c1 := 22) (c2 := 94) (cz := 0)
      (ZP := 0) (ZQ := 0)
      hr_nn hr1 hB3_nn hB4_nn (by linarith only [hB_sum, hB1_nn, hB2_nn])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only [hr_small])
      hK3_le hE03 hd13 (by simp [frobNorm_zero]) (by simpa only [add_zero] using hd23)
      hK4_le hE04 hd14 (by simp [frobNorm_zero]) (by simpa only [add_zero] using hd24)
    have hm0 : (0 : Matrix (Fin d) (Fin d) ℂ) + 0 + ZB = ZB := by rw [add_zero, zero_add]
    have hc_eq : (94 + (0 + 2) * 2 + 3 * 22 + (0 + 2) ^ 2 : ℝ) = 168 := by norm_num
    rw [hm0, hc_eq] at h
    exact h
  set Z_tot := ZA + ZB + (1 / 2 : ℝ) • ((K1 + K2) * (K3 + K4) - (K3 + K4) * (K1 + K2))
  have hZA_le_sq : frobNorm ZA ≤ 1 * (B1 + B2) ^ 2 := by
    nlinarith only [hZA_norm, sq_nonneg (B1 - B2)]
  have hZB_le_sq : frobNorm ZB ≤ 1 * (B3 + B4) ^ 2 := by
    nlinarith only [hZB_norm, sq_nonneg (B3 - B4)]
  have hd2_tot : frobNorm ((1 / 2 : ℝ) • (Ep + Em) - E0 -
      ((1 / 2 : ℝ) • (C_K ^ 2) + Z_tot)) ≤ 285 * r * B ^ 2 := by
    have h := prod_pair_d2_norm_le_lbrc (c0 := 6) (c1 := 30) (c2 := 168) (cz := 1)
      (ZP := ZA) (ZQ := ZB)
      hr_nn hr1 (add_nonneg hB1_nn hB2_nn) (add_nonneg hB3_nn hB4_nn) (by linarith only [hB_sum])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only [hr_small])
      h12.2.1 h12.2.2.1 h12.2.2.2.1 hZA_le_sq hd2_A
      h34.2.1 h34.2.2.1 h34.2.2.2.1 hZB_le_sq hd2_B
    simpa only [hB_eq,
      show (168 + (1 + 2) * 6 + 3 * 30 + (1 + 2) ^ 2 : ℝ) = 285 by norm_num] using h
  have hcomm_CK : (K1 + K2) * (K3 + K4) - (K3 + K4) * (K1 + K2) =
      (K1 + K2) * C_K - C_K * (K1 + K2) := by
    dsimp only [C_K]
    simp only [Matrix.mul_add, Matrix.add_mul]; abel
  have hZ_tot_norm : frobNorm Z_tot ≤ B * (2 * B2 + 2 * B4 + 2 * frobNorm C_K) := by
    dsimp only [Z_tot]
    rw [hcomm_CK]
    have hc_le : frobNorm ((1 / 2 : ℝ) • ((K1 + K2) * C_K - C_K * (K1 + K2))) ≤
        2 * (B1 + B2) * frobNorm C_K := by
      rw [frobNorm_smul_real_lbrc, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hs := frobNorm_sub_le ((K1 + K2) * C_K) (C_K * (K1 + K2))
      have h12_k := h12.2.1
      have m1 := (frobNorm_mul_le (K1 + K2) C_K).trans
        (mul_le_mul_of_nonneg_right h12_k (frobNorm_nonneg C_K))
      have m2 : frobNorm (C_K * (K1 + K2)) ≤ (B1 + B2) * frobNorm C_K :=
        ((frobNorm_mul_le C_K (K1 + K2)).trans
          (mul_le_mul_of_nonneg_left h12_k (frobNorm_nonneg C_K))).trans_eq (mul_comm _ _)
      have hprod_nn := mul_nonneg (add_nonneg hB1_nn hB2_nn) (frobNorm_nonneg C_K)
      linarith only [hs, m1, m2, hprod_nn]
    have t1 := frobNorm_add_le (ZA + ZB) ((1 / 2 : ℝ) • ((K1 + K2) * C_K - C_K * (K1 + K2)))
    have t2 := frobNorm_add_le ZA ZB
    have hCK_nn := frobNorm_nonneg C_K
    dsimp only [B]
    nlinarith only [t1, t2, hZA_norm, hZB_norm, hc_le, hB1_nn, hB2_nn, hB3_nn, hB4_nn, hCK_nn]
  have hm2 : frobNorm ((1 / 2 : ℝ) • (Ep * P_bg.1 + Em * P_bg.1) - E0 * P_bg.1) ≤
      (1 / 2 : ℝ) * frobNorm C_K ^ 2 + B * (2 * B2 + 2 * B4 + 2 * frobNorm C_K) +
        285 * r * B ^ 2 := by
    have hid : (1 / 2 : ℝ) • (Ep * P_bg.1 + Em * P_bg.1) - E0 * P_bg.1 =
        ((1 / 2 : ℝ) • (Ep + Em) - E0) * P_bg.1 := by
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.add_mul]
    rw [hid, frobNorm_unitary_mul_right _ P_bg]
    have hCK2_le : frobNorm ((1 / 2 : ℝ) • (C_K ^ 2)) ≤ (1 / 2 : ℝ) * frobNorm C_K ^ 2 := by
      rw [frobNorm_smul_real_lbrc, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        sq C_K, sq (frobNorm C_K)]
      exact mul_le_mul_of_nonneg_left (frobNorm_mul_le C_K C_K) (by norm_num)
    have u1 := frobNorm_add_le
      ((1 / 2 : ℝ) • (Ep + Em) - E0 - ((1 / 2 : ℝ) • (C_K ^ 2) + Z_tot))
      ((1 / 2 : ℝ) • (C_K ^ 2) + Z_tot)
    rw [sub_add_cancel] at u1
    have u2 := frobNorm_add_le ((1 / 2 : ℝ) • (C_K ^ 2)) Z_tot
    linarith only [u1, u2, hd2_tot, hCK2_le, hZ_tot_norm]
  exact ⟨hm0, hm1, hm2⟩

private lemma log_prob_integral_midpoint_ge_neg_sup_lbrc
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Ap Am A0 : Ω → ℝ} {M : ℝ}
    (hAp_c : Continuous Ap) (hAm_c : Continuous Am) (hA0_c : Continuous A0)
    (hpt : ∀ w : Ω, A0 w - (Ap w + Am w) / 2 ≤ M) :
    (Real.log (∫ w : Ω, Real.exp (Ap w) ∂μ) +
        Real.log (∫ w : Ω, Real.exp (Am w) ∂μ)) / 2 -
      Real.log (∫ w : Ω, Real.exp (A0 w) ∂μ) ≥ -M := by
  have hint : ∀ {g : Ω → ℝ}, Continuous g → Integrable (fun w ↦ Real.exp (g w)) μ :=
    fun {g} hg ↦ (Real.continuous_exp.comp hg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  set Ip := ∫ w : Ω, Real.exp (Ap w) ∂μ
  set Im := ∫ w : Ω, Real.exp (Am w) ∂μ
  set I0 := ∫ w : Ω, Real.exp (A0 w) ∂μ
  have hIp : 0 < Ip := integral_exp_pos (hint hAp_c)
  have hIm : 0 < Im := integral_exp_pos (hint hAm_c)
  have hI0 : 0 < I0 := integral_exp_pos (hint hA0_c)
  set c : ℝ := Real.sqrt (Im / Ip)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hIm hIp)
  have hc_sq : c ^ 2 = Im / Ip := Real.sq_sqrt (div_nonneg hIm.le hIp.le)
  have hgm_int : Integrable (fun w : Ω ↦ Real.exp ((Ap w + Am w) / 2)) μ :=
    hint ((hAp_c.add hAm_c).div_const 2)
  have hcs_pt : ∀ w : Ω,
      Real.exp ((Ap w + Am w) / 2) ≤
        (c / 2) * Real.exp (Ap w) + (1 / (2 * c)) * Real.exp (Am w) := fun w ↦ by
    set fp := Real.exp (Ap w / 2)
    set fm := Real.exp (Am w / 2)
    have hprod : Real.exp ((Ap w + Am w) / 2) = fp * fm := by
      dsimp only [fp, fm]; rw [← Real.exp_add]; congr 1; ring
    have hfp2 : Real.exp (Ap w) = fp ^ 2 := by
      dsimp only [fp]; rw [sq, ← Real.exp_add]; congr 1; ring
    have hfm2 : Real.exp (Am w) = fm ^ 2 := by
      dsimp only [fm]; rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hprod, hfp2, hfm2]
    have hsq_nn : 0 ≤ (c * fp - fm) ^ 2 := sq_nonneg _
    have hdiv := div_nonneg hsq_nn (mul_pos zero_lt_two hc_pos).le
    have halg : ((c * fp - fm) ^ 2) / (2 * c) =
        (c / 2) * fp ^ 2 + (1 / (2 * c)) * fm ^ 2 - fp * fm := by
      field_simp [hc_pos.ne']; ring
    linarith
  have hrhs_int : Integrable
      (fun w : Ω ↦ (c / 2) * Real.exp (Ap w) + (1 / (2 * c)) * Real.exp (Am w)) μ :=
    ((hint hAp_c).const_mul (c / 2)).add ((hint hAm_c).const_mul (1 / (2 * c)))
  have hcs_int := integral_mono hgm_int hrhs_int hcs_pt
  rw [integral_add ((hint hAp_c).const_mul _) ((hint hAm_c).const_mul _),
    integral_const_mul, integral_const_mul] at hcs_int
  have hgm_eval : (c / 2) * Ip + (1 / (2 * c)) * Im = Real.sqrt (Ip * Im) := by
    have h1 : (c / 2) * Ip + (1 / (2 * c)) * Im = ((c ^ 2 * Ip + Im) / (2 * c)) := by
      field_simp [hc_pos.ne']
    rw [h1, hc_sq]
    have h2 : (Im / Ip * Ip + Im) / (2 * c) = Im / c := by
      field_simp [hIp.ne', hc_pos.ne']; ring
    rw [h2]
    have hsq_eq : (Im / c) ^ 2 = Ip * Im := by
      rw [div_pow, hc_sq]; field_simp [hIp.ne', hIm.ne']
    rw [← hsq_eq, Real.sqrt_sq (div_pos hIm hc_pos).le]
  rw [hgm_eval] at hcs_int
  have hI0_le : I0 ≤ Real.exp M * Real.sqrt (Ip * Im) := by
    have hpt0 : ∀ w : Ω, Real.exp (A0 w) ≤ Real.exp M * Real.exp ((Ap w + Am w) / 2) :=
      fun w ↦ by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [hpt w])
    exact (integral_mono (hint hA0_c) (hgm_int.const_mul (Real.exp M)) hpt0).trans
      (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hcs_int (Real.exp_pos M).le)
  have hlog_le := Real.log_le_log hI0 hI0_le
  rw [Real.log_mul (Real.exp_pos M).ne' (Real.sqrt_pos.mpr (mul_pos hIp hIm)).ne',
    Real.log_exp, Real.log_sqrt (mul_pos hIp hIm).le,
    Real.log_mul hIp.ne' hIm.ne'] at hlog_le
  linarith

end RegionalMidpointConvexityHelpers

section RegionalCovariantPlaqAndStapledMidpoint

private lemma extendTreeOne_mem_tree_lbrc {G_grp : Type*} [One G_grp]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (W : NonTreeLink4D Nc Nf → G_grp) {e : Link4D Nf}
    (he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)) :
    extendTreeOne W e = 1 := by
  unfold extendTreeOne
  rw [dite_eq_right (not_not.mpr he)]

private def pqPairOfNe_lbrc {μ ν : Fin 4} (hne : μ ≠ ν) :
    { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } :=
  if h : μ < ν then ⟨(μ, ν), h⟩ else ⟨(ν, μ), lt_of_le_of_ne (not_lt.mp h) hne.symm⟩

private lemma shiftSite4D_blockSite4D_false_lbrc {Nc Nf : Fin 4 → ℕ}
    (x : Site4D Nc) {ξ : Fin 4 → Bool} {μ : Fin 4} (hξ : ξ μ = false) :
    shiftSite4D (blockSite4D (Nf := Nf) x ξ) μ =
      blockSite4D (Nf := Nf) x (Function.update ξ μ true) := by
  funext ρ
  by_cases hρ : ρ = μ
  · subst hρ
    simp [shiftSite4D, blockSite4D, fineOffset, boolStep, hξ]
  · simp [shiftSite4D, blockSite4D, fineOffset, hρ]

private lemma shift2_dblSite4D_lbrc {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nc) (μ : Fin 4) :
    shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) x) μ) μ =
      dblSite4D (Nf := Nf) (shiftSite4D x μ) := by
  funext ν
  by_cases hν : ν = μ
  · subst hν
    simp only [shiftSite4D, Function.update_self, dblSite4D]
    let s : ℕ := (x ν).val + 1
    have hval_add : (x ν + 1).val = s % Nc ν := by
      rcases eq_or_ne (Nc ν) 1 with h1 | hne1
      · have hx10 : (x ν + 1).val = 0 := by
          have := ZMod.val_lt (x ν + 1); omega
        rw [hx10, h1, Nat.mod_one]
      · have hpos_c : 0 < Nc ν := Nat.pos_of_ne_zero (NeZero.ne (Nc ν))
        have : Fact (1 < Nc ν) := ⟨by omega⟩
        rw [ZMod.val_add, ZMod.val_one]
    rw [hval_add]
    have hdiv : s % Nc ν + Nc ν * (s / Nc ν) = s := Nat.mod_add_div s (Nc ν)
    have hmul : 2 * (s % Nc ν) + Nf ν * (s / Nc ν) = 2 * (x ν).val + 2 := by
      rw [hNf ν]
      have h2 : 2 * (s % Nc ν) + 2 * Nc ν * (s / Nc ν) =
          2 * (s % Nc ν + Nc ν * (s / Nc ν)) := by ring
      rw [h2, hdiv]; dsimp [s]; ring
    have hcast := congrArg (fun k : ℕ ↦ (k : ZMod (Nf ν))) hmul
    push_cast at hcast ⊢
    rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
    linear_combination -hcast
  · simp [shiftSite4D, hν, dblSite4D]

private lemma shiftSite4D_blockSite4D_true_lbrc {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (x : Site4D Nc) {ξ : Fin 4 → Bool} {μ : Fin 4} (hξ : ξ μ = true) :
    shiftSite4D (blockSite4D (Nf := Nf) x ξ) μ =
      blockSite4D (Nf := Nf) (shiftSite4D x μ) (Function.update ξ μ false) := by
  let ξ0 := Function.update ξ μ false
  have h0 : ξ0 μ = false := Function.update_self μ false ξ
  have hup : Function.update ξ0 μ true = ξ := by
    funext ρ
    by_cases h : ρ = μ
    · subst h; simp [ξ0, hξ]
    · simp [ξ0, h]
  have h1 : blockSite4D (Nf := Nf) x ξ = shiftSite4D (blockSite4D (Nf := Nf) x ξ0) μ := by
    rw [shiftSite4D_blockSite4D_false_lbrc x h0, hup]
  rw [h1]
  unfold blockSite4D
  rw [Peristrophe.shiftSite4D_add, Peristrophe.shiftSite4D_add, shift2_dblSite4D_lbrc hNf x μ]

private lemma condStepSite_blockSite4D_false_lbrc {Nc Nf : Fin 4 → ℕ}
    (x : Site4D Nc) {ζ : Fin 4 → Bool} {ν : Fin 4} (b : Bool)
    (hb : b = true → ζ ν = false) :
    condStepSite (blockSite4D (Nf := Nf) x ζ) ν b =
      blockSite4D (Nf := Nf) x (Function.update ζ ν (b || ζ ν)) := by
  cases b
  · simp only [condStepSite, Bool.cond_false, Bool.false_or]
    congr 1; funext ρ
    by_cases h : ρ = ν
    · subst h; simp
    · simp [h]
  · simp only [condStepSite, Bool.cond_true, Bool.true_or]
    exact shiftSite4D_blockSite4D_false_lbrc x (hb rfl)

private lemma condStepSite_four_from_dbl_lbrc {Nc Nf : Fin 4 → ℕ}
    (x : Site4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    condStepSite
      (condStepSite
        (condStepSite
          (condStepSite (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0)))
          (σ 1) (η (σ 1)))
        (σ 2) (η (σ 2)))
      (σ 3) (η (σ 3)) = blockSite4D (Nf := Nf) x η := by
  have hstep : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      condStepSite y ν b = y + Pi.single ν (boolStep b : ZMod (Nf ν)) := fun y ν b ↦ by
    cases b
    · simp [condStepSite, boolStep]
    · funext ρ
      by_cases h : ρ = ν
      · subst h; simp [condStepSite, shiftSite4D, boolStep]
      · simp [condStepSite, shiftSite4D, Function.update_of_ne h, Pi.single_eq_of_ne h]
  simp only [hstep]
  have hsum : (∑ i : Fin 4, Pi.single (σ i) (boolStep (η (σ i)) : ZMod (Nf (σ i)))) =
      fineOffset (Nf := Nf) η := by
    rw [Equiv.sum_comp σ (fun ν : Fin 4 ↦ Pi.single ν (boolStep (η ν) : ZMod (Nf ν)))]
    funext ρ
    simp only [Finset.sum_apply, fineOffset]
    rw [Finset.sum_eq_single ρ]
    · simp
    · intro ν _ hν; exact Pi.single_eq_of_ne (Ne.symm hν) _
    · intro h; exact absurd (Finset.mem_univ ρ) h
  rw [Fin.sum_univ_four] at hsum
  unfold blockSite4D
  rw [← hsum]; abel

private lemma mem_blockPlaqFinset_lbrc {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    ((blockSite4D (Nf := Nf) x ξ, pq) : Plaquette4D Nf) ∈ blockPlaqFinset hNf x := by
  unfold blockPlaqFinset
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  have heq : (blockSiteEquiv hNf) (x, ξ) = blockSite4D (Nf := Nf) x ξ := rfl
  rw [← heq, Equiv.symm_apply_apply]

private lemma mem_blockLinkFinset_lbrc {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nc) (ξ : Fin 4 → Bool) (μ : Fin 4) :
    ((blockSite4D (Nf := Nf) x ξ, μ) : Link4D Nf) ∈ blockLinkFinset hNf x := by
  unfold blockLinkFinset
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  have heq : (blockSiteEquiv hNf) (x, ξ) = blockSite4D (Nf := Nf) x ξ := rfl
  rw [← heq, Equiv.symm_apply_apply]

private def covOrientedCurl_lbrc {d : ℕ} {Nf : Fin 4 → ℕ}
    (V_u : Link4D Nf → unitaryGroup (Fin d) ℂ)
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (y : Site4D Nf) (μ ν : Fin 4) : Matrix (Fin d) (Fin d) ℂ :=
  let e1 : Link4D Nf := (y, μ)
  let e2 : Link4D Nf := (shiftSite4D y μ, ν)
  let e3 : Link4D Nf := (shiftSite4D y ν, μ)
  let e4 : Link4D Nf := (y, ν)
  let P1 : unitaryGroup (Fin d) ℂ := 1 * V_u e1
  let P2 : unitaryGroup (Fin d) ℂ := P1 * V_u e2
  let P3 : unitaryGroup (Fin d) ℂ := P2 * (V_u e3)⁻¹
  (P1.1 * Hf e1 * ((P1⁻¹ : unitaryGroup (Fin d) ℂ).1) +
      P2.1 * Hf e2 * ((P2⁻¹ : unitaryGroup (Fin d) ℂ).1)) +
    (P2.1 * (-Hf e3) * ((P2⁻¹ : unitaryGroup (Fin d) ℂ).1) +
      P3.1 * (-Hf e4) * ((P3⁻¹ : unitaryGroup (Fin d) ℂ).1))

private def covPlaqCurl_lbrc {d : ℕ} {Nf : Fin 4 → ℕ}
    (V_u : Link4D Nf → unitaryGroup (Fin d) ℂ)
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (p : Plaquette4D Nf) : Matrix (Fin d) (Fin d) ℂ :=
  covOrientedCurl_lbrc V_u Hf p.1 p.2.1.1 p.2.1.2

private lemma frobNorm_covOrientedCurl_eq_lbrc {d : ℕ} {Nf : Fin 4 → ℕ}
    (V_u : Link4D Nf → unitaryGroup (Fin d) ℂ)
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (y : Site4D Nf) {μ ν : Fin 4} (hne : μ ≠ ν) :
    frobNorm (covOrientedCurl_lbrc V_u Hf y μ ν) =
      frobNorm (covPlaqCurl_lbrc V_u Hf (y, pqPairOfNe_lbrc hne)) := by
  unfold pqPairOfNe_lbrc
  by_cases h : μ < ν
  · rw [dite_eq_left h]; rfl
  · rw [dite_eq_right h]
    unfold covPlaqCurl_lbrc covOrientedCurl_lbrc
    dsimp only
    set V1 := V_u (y, μ)
    set V2 := V_u (shiftSite4D y μ, ν)
    set V3 := V_u (shiftSite4D y ν, μ)
    set V4 := V_u (y, ν)
    set Q : unitaryGroup (Fin d) ℂ := V4 * V3 * V2⁻¹ * V1⁻¹
    have hconj_mul : ∀ (g u : unitaryGroup (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ),
        g.1 * (u.1 * A * ((u⁻¹ : unitaryGroup (Fin d) ℂ).1)) *
          ((g⁻¹ : unitaryGroup (Fin d) ℂ).1) =
        (g * u).1 * A * (((g * u)⁻¹ : unitaryGroup (Fin d) ℂ).1) := fun g u A ↦ by
      have hi : ((g * u)⁻¹ : unitaryGroup (Fin d) ℂ).1 =
          ((u⁻¹ : unitaryGroup (Fin d) ℂ).1) * ((g⁻¹ : unitaryGroup (Fin d) ℂ).1) :=
        congrArg Subtype.val (_root_.mul_inv_rev g u)
      rw [hi]; simp only [Submonoid.coe_mul, Matrix.mul_assoc]
    have g1 : Q * (1 * V1) = ((1 * V4) * V3) * V2⁻¹ := by dsimp only [Q]; group
    have g2 : Q * ((1 * V1) * V2) = (1 * V4) * V3 := by dsimp only [Q]; group
    have g3 : Q * (((1 * V1) * V2) * V3⁻¹) = 1 * V4 := by dsimp only [Q]; group
    set L_mat := ((1 * V1).1 * Hf (y, μ) * (((1 * V1)⁻¹ : unitaryGroup (Fin d) ℂ).1) +
        ((1 * V1) * V2).1 * Hf (shiftSite4D y μ, ν) *
          ((((1 * V1) * V2)⁻¹ : unitaryGroup (Fin d) ℂ).1)) +
      (((1 * V1) * V2).1 * (-Hf (shiftSite4D y ν, μ)) *
          ((((1 * V1) * V2)⁻¹ : unitaryGroup (Fin d) ℂ).1) +
        (((1 * V1) * V2) * V3⁻¹).1 * (-Hf (y, ν)) *
          (((((1 * V1) * V2) * V3⁻¹)⁻¹ : unitaryGroup (Fin d) ℂ).1))
    set R_mat := ((1 * V4).1 * Hf (y, ν) * (((1 * V4)⁻¹ : unitaryGroup (Fin d) ℂ).1) +
        ((1 * V4) * V3).1 * Hf (shiftSite4D y ν, μ) *
          ((((1 * V4) * V3)⁻¹ : unitaryGroup (Fin d) ℂ).1)) +
      (((1 * V4) * V3).1 * (-Hf (shiftSite4D y μ, ν)) *
          ((((1 * V4) * V3)⁻¹ : unitaryGroup (Fin d) ℂ).1) +
        (((1 * V4) * V3) * V2⁻¹).1 * (-Hf (y, μ)) *
          (((((1 * V4) * V3) * V2⁻¹)⁻¹ : unitaryGroup (Fin d) ℂ).1))
    have hrel : R_mat = -(Q.1 * L_mat * ((Q⁻¹ : unitaryGroup (Fin d) ℂ).1)) := by
      dsimp only [L_mat, R_mat]
      simp only [Matrix.mul_add, Matrix.add_mul, hconj_mul, g1, g2, g3,
        Matrix.mul_neg, Matrix.neg_mul]
      abel
    rw [hrel, frobNorm_neg, frobNorm_unitary_conj_lbrc]

private lemma intraNonTree_sum_sq_le_covPlaq_lbrc {d : ℕ}
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {V_u : Link4D Nf → unitaryGroup (Fin d) ℂ}
    {Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ}
    (hV_tr : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), V_u e = 1)
    (hH_tr : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Hf e = 0)
    (x : Site4D Nc) :
    (∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4,
        if ξ μ = false then frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, μ)) ^ 2 else 0) ≤
      224 * (∑ q ∈ blockPlaqFinset hNf x, frobNorm (covPlaqCurl_lbrc V_u Hf q) ^ 2) := by
  set S_blk : ℝ := ∑ q ∈ blockPlaqFinset hNf x, frobNorm (covPlaqCurl_lbrc V_u Hf q) ^ 2
  have hS_nn : 0 ≤ S_blk := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set sS : ℝ := Real.sqrt S_blk
  have hsS_sq : sS ^ 2 = S_blk := Real.sq_sqrt hS_nn
  have hstep : ∀ {ξ : Fin 4 → Bool} {μ ν : Fin 4},
      ξ μ = false → μ < ν → (∀ ρ : Fin 4, ν < ρ → ξ ρ = false) →
      let ξ' := Function.update ξ ν false
      (ξ' μ = false ∧ ∀ ρ : Fin 4, ν ≤ ρ → ξ' ρ = false) ∧
      frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, μ) -
          Hf (blockSite4D (Nf := Nf) x ξ', μ)) ≤ sS := by
    intro ξ μ ν hξμ hμν habove ξ'
    have hne : μ ≠ ν := ne_of_lt hμν
    have hξ'μ : ξ' μ = false := by simp [ξ', hne, hξμ]
    have htail' : ∀ ρ : Fin 4, ν ≤ ρ → ξ' ρ = false := fun ρ hνρ ↦ by
      rcases eq_or_lt_of_le hνρ with rfl | hlt
      · simp [ξ']
      · simp [ξ', ne_of_gt hlt, habove ρ hlt]
    refine ⟨⟨hξ'μ, htail'⟩, ?_⟩
    by_cases hξν : ξ ν = true
    · set q : Plaquette4D Nf := (blockSite4D (Nf := Nf) x ξ', ⟨(μ, ν), hμν⟩)
      have hq_mem : q ∈ blockPlaqFinset hNf x :=
        mem_blockPlaqFinset_lbrc hNf x ξ' ⟨(μ, ν), hμν⟩
      have he4_tr : (blockSite4D (Nf := Nf) x ξ', ν) ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) :=
        mem_treeLinkFinset_of_tail_false x htail'
      have hsh_μ : shiftSite4D (blockSite4D (Nf := Nf) x ξ') μ =
          blockSite4D (Nf := Nf) x (Function.update ξ' μ true) :=
        shiftSite4D_blockSite4D_false_lbrc x hξ'μ
      have he2_tr : (shiftSite4D (blockSite4D (Nf := Nf) x ξ') μ, ν) ∈
          treeLinkFinset (Nc := Nc) (Nf := Nf) := by
        rw [hsh_μ]
        refine mem_treeLinkFinset_of_tail_false x fun ρ hνρ ↦ ?_
        have hρμ : ρ ≠ μ := ne_of_gt (lt_of_lt_of_le hμν hνρ)
        simp [hρμ, htail' ρ hνρ]
      have hsh_ν : shiftSite4D (blockSite4D (Nf := Nf) x ξ') ν =
          blockSite4D (Nf := Nf) x ξ := by
        rw [shiftSite4D_blockSite4D_false_lbrc x (by simp [ξ'])]
        congr 1; funext ρ
        by_cases h : ρ = ν
        · subst h; simp [ξ', hξν]
        · simp [ξ', h]
      have hcurl_eq : frobNorm (covPlaqCurl_lbrc V_u Hf q) =
          frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, μ) -
            Hf (blockSite4D (Nf := Nf) x ξ', μ)) := by
        unfold covPlaqCurl_lbrc covOrientedCurl_lbrc
        dsimp only [q]
        rw [hV_tr _ he2_tr, hH_tr _ he2_tr, hH_tr _ he4_tr, hsh_ν, mul_one, one_mul]
        set V1 := V_u (blockSite4D (Nf := Nf) x ξ', μ)
        have h0a : V1.1 * (0 : Matrix (Fin d) (Fin d) ℂ) *
            ((V1⁻¹ : unitaryGroup (Fin d) ℂ).1) = 0 := by
          rw [Matrix.mul_zero, Matrix.zero_mul]
        have h0b : (V1 * (V_u (blockSite4D (Nf := Nf) x ξ, μ))⁻¹).1 *
            (-0 : Matrix (Fin d) (Fin d) ℂ) *
            (((V1 * (V_u (blockSite4D (Nf := Nf) x ξ, μ))⁻¹)⁻¹ :
              unitaryGroup (Fin d) ℂ).1) = 0 := by
          rw [neg_zero, Matrix.mul_zero, Matrix.zero_mul]
        rw [h0a, h0b, add_zero, add_zero]
        have hsub : V1.1 * Hf (blockSite4D (Nf := Nf) x ξ', μ) *
              ((V1⁻¹ : unitaryGroup (Fin d) ℂ).1) +
            V1.1 * (-Hf (blockSite4D (Nf := Nf) x ξ, μ)) *
              ((V1⁻¹ : unitaryGroup (Fin d) ℂ).1) =
            V1.1 * (-(Hf (blockSite4D (Nf := Nf) x ξ, μ) -
              Hf (blockSite4D (Nf := Nf) x ξ', μ))) *
              ((V1⁻¹ : unitaryGroup (Fin d) ℂ).1) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul]; abel
        rw [hsub, frobNorm_unitary_conj_lbrc, frobNorm_neg]
      rw [← hcurl_eq]
      dsimp only [sS, S_blk]
      exact Real.le_sqrt_of_sq_le
        (Finset.single_le_sum
          (f := fun p : Plaquette4D Nf ↦ frobNorm (covPlaqCurl_lbrc V_u Hf p) ^ 2)
          (fun _ _ ↦ sq_nonneg _) hq_mem)
    · have hξν_f : ξ ν = false := Bool.eq_false_iff.mpr hξν
      have hξ'_eq : ξ' = ξ := by
        funext ρ
        by_cases h : ρ = ν
        · subst h; simp only [ξ', Function.update_self, hξν_f]
        · simp only [ξ', Function.update_of_ne h]
      rw [hξ'_eq, sub_self, frobNorm_zero]
      exact Real.sqrt_nonneg S_blk
  have hpt_ξ : ∀ ξ : Fin 4 → Bool,
      (∑ μ : Fin 4,
          if ξ μ = false then frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, μ)) ^ 2 else 0) ≤
        14 * S_blk := fun ξ ↦ by
    have h3 : (if ξ 3 = false then frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, 3)) ^ 2 else 0) =
        0 := by
      by_cases h : ξ 3 = false
      · rw [ite_true_lbrc _ h]
        have hz : Hf (blockSite4D (Nf := Nf) x ξ, 3) = 0 :=
          hH_tr _ (mem_treeLinkFinset_of_tail_false x fun ρ hρ ↦ by
            fin_cases ρ
            · exact absurd hρ (by decide)
            · exact absurd hρ (by decide)
            · exact absurd hρ (by decide)
            · exact h)
        rw [hz, frobNorm_zero, zero_pow two_ne_zero]
      · exact ite_false_lbrc _ h _ _
    have h2 : (if ξ 2 = false then frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, 2)) ^ 2 else 0) ≤
        S_blk := by
      by_cases h : ξ 2 = false
      · rw [ite_true_lbrc _ h]
        obtain ⟨⟨h3μ, h3t⟩, hb3⟩ := hstep h (ν := 3) (by decide) (fun _ hρ ↦ by omega)
        have hz : Hf (blockSite4D (Nf := Nf) x (Function.update ξ 3 false), 2) = 0 :=
          hH_tr _ (mem_treeLinkFinset_of_tail_false x fun ρ hρ ↦ by
            fin_cases ρ
            · exact absurd hρ (by decide)
            · exact absurd hρ (by decide)
            · exact h3μ
            · exact h3t 3 le_rfl)
        rw [hz, sub_zero] at hb3
        exact (pow_le_pow_left₀ (frobNorm_nonneg _) hb3 2).trans_eq hsS_sq
      · rw [ite_false_lbrc _ h]; exact hS_nn
    have h1 : (if ξ 1 = false then frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, 1)) ^ 2 else 0) ≤
        4 * S_blk := by
      by_cases h : ξ 1 = false
      · rw [ite_true_lbrc _ h]
        obtain ⟨⟨h3μ, h3t⟩, hb3⟩ := hstep h (ν := 3) (by decide) (fun _ hρ ↦ by omega)
        let ξ3 := Function.update ξ 3 false
        obtain ⟨⟨h2μ, h2t⟩, hb2⟩ := hstep (ξ := ξ3) h3μ (ν := 2) (by decide)
          (fun ρ hρ ↦ h3t ρ (by omega))
        have hz : Hf (blockSite4D (Nf := Nf) x (Function.update ξ3 2 false), 1) = 0 :=
          hH_tr _ (mem_treeLinkFinset_of_tail_false x fun ρ hρ ↦ by
            fin_cases ρ
            · exact absurd hρ (by decide)
            · exact h2μ
            · exact h2t 2 le_rfl
            · exact h2t 3 (by decide))
        rw [hz, sub_zero] at hb2
        have hn : frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, 1)) ≤ 2 * sS := by
          have ht := frobNorm_add_le
            (Hf (blockSite4D (Nf := Nf) x ξ, 1) - Hf (blockSite4D (Nf := Nf) x ξ3, 1))
            (Hf (blockSite4D (Nf := Nf) x ξ3, 1))
          rw [sub_add_cancel] at ht
          linarith only [ht, hb3, hb2]
        exact (pow_le_pow_left₀ (frobNorm_nonneg _) hn 2).trans_eq
          (by rw [mul_pow, hsS_sq]; ring)
      · rw [ite_false_lbrc _ h]; exact mul_nonneg (by norm_num) hS_nn
    have h0 : (if ξ 0 = false then frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, 0)) ^ 2 else 0) ≤
        9 * S_blk := by
      by_cases h : ξ 0 = false
      · rw [ite_true_lbrc _ h]
        obtain ⟨⟨h3μ, h3t⟩, hb3⟩ := hstep h (ν := 3) (by decide) (fun _ hρ ↦ by omega)
        let ξ3 := Function.update ξ 3 false
        obtain ⟨⟨h2μ, h2t⟩, hb2⟩ := hstep (ξ := ξ3) h3μ (ν := 2) (by decide)
          (fun ρ hρ ↦ h3t ρ (by omega))
        let ξ2 := Function.update ξ3 2 false
        obtain ⟨⟨h1μ, h1t⟩, hb1⟩ := hstep (ξ := ξ2) h2μ (ν := 1) (by decide)
          (fun ρ hρ ↦ h2t ρ (by omega))
        have hz : Hf (blockSite4D (Nf := Nf) x (Function.update ξ2 1 false), 0) = 0 :=
          hH_tr _ (mem_treeLinkFinset_of_tail_false x fun ρ _ ↦ by
            fin_cases ρ
            · exact h1μ
            · exact h1t 1 le_rfl
            · exact h1t 2 (by decide)
            · exact h1t 3 (by decide))
        rw [hz, sub_zero] at hb1
        have hn : frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, 0)) ≤ 3 * sS := by
          have t1 := frobNorm_add_le
            (Hf (blockSite4D (Nf := Nf) x ξ, 0) - Hf (blockSite4D (Nf := Nf) x ξ3, 0))
            (Hf (blockSite4D (Nf := Nf) x ξ3, 0))
          rw [sub_add_cancel] at t1
          have t2 := frobNorm_add_le
            (Hf (blockSite4D (Nf := Nf) x ξ3, 0) - Hf (blockSite4D (Nf := Nf) x ξ2, 0))
            (Hf (blockSite4D (Nf := Nf) x ξ2, 0))
          rw [sub_add_cancel] at t2
          linarith only [t1, t2, hb3, hb2, hb1]
        exact (pow_le_pow_left₀ (frobNorm_nonneg _) hn 2).trans_eq
          (by rw [mul_pow, hsS_sq]; ring)
      · rw [ite_false_lbrc _ h]; exact mul_nonneg (by norm_num) hS_nn
    rw [Fin.sum_univ_four]
    linarith only [h0, h1, h2, h3]
  have hcard16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  calc (∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4,
          if ξ μ = false then frobNorm (Hf (blockSite4D (Nf := Nf) x ξ, μ)) ^ 2 else 0)
      ≤ ∑ _ξ : Fin 4 → Bool, 14 * S_blk := Finset.sum_le_sum fun ξ _ ↦ hpt_ξ ξ
    _ = 224 * S_blk := by
        simp only [Finset.sum_const, Finset.card_univ, hcard16, nsmul_eq_mul]; ring

private def twoCellPlaqRms_lbrc {d : ℕ} {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V_u : Link4D Nf → unitaryGroup (Fin d) ℂ)
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ) (ℓ : Link4D Nc) : ℝ :=
  Real.sqrt ((∑ q ∈ blockPlaqFinset hNf ℓ.1, frobNorm (covPlaqCurl_lbrc V_u Hf q) ^ 2) +
    (∑ q ∈ blockPlaqFinset hNf (shiftSite4D ℓ.1 ℓ.2),
      frobNorm (covPlaqCurl_lbrc V_u Hf q) ^ 2))

private def twoCellLinkRms_lbrc {d : ℕ} {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ) (ℓ : Link4D Nc) : ℝ :=
  Real.sqrt ((∑ e ∈ blockLinkFinset hNf ℓ.1, frobNorm (Hf e) ^ 2) +
    (∑ e ∈ blockLinkFinset hNf (shiftSite4D ℓ.1 ℓ.2), frobNorm (Hf e) ^ 2))

private lemma twoCellRms_sum_sq_eq_lbrc {d : ℕ} {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V_u : Link4D Nf → unitaryGroup (Fin d) ℂ)
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ) :
    (∑ ℓ : Link4D Nc, (twoCellPlaqRms_lbrc hNf V_u Hf ℓ) ^ 2) =
      8 * (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl_lbrc V_u Hf p) ^ 2) ∧
    (∑ ℓ : Link4D Nc, (twoCellLinkRms_lbrc hNf Hf ℓ) ^ 2) =
      8 * (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) := by
  have hshift_bij : ∀ (μ : Fin 4) (f : Site4D Nc → ℝ),
      (∑ z : Site4D Nc, f (shiftSite4D z μ)) = ∑ z : Site4D Nc, f z := fun μ f ↦ by
    let eqv : Site4D Nc ≃ Site4D Nc :=
      { toFun := fun z ↦ shiftSite4D z μ
        invFun := fun z ↦ Function.update z μ (z μ - 1)
        left_inv := fun z ↦ by
          funext ρ
          by_cases h : ρ = μ
          · subst h; simp [shiftSite4D]
          · simp [shiftSite4D, h]
        right_inv := fun z ↦ by
          funext ρ
          by_cases h : ρ = μ
          · subst h; simp [shiftSite4D]
          · simp [shiftSite4D, h] }
    exact Equiv.sum_comp eqv f
  have hc4 : Fintype.card (Fin 4) = 4 := by decide
  have hplaq_part : (∑ z : Site4D Nc,
        ∑ q ∈ blockPlaqFinset hNf z, frobNorm (covPlaqCurl_lbrc V_u Hf q) ^ 2) =
      ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl_lbrc V_u Hf p) ^ 2 := by
    unfold blockPlaqFinset
    exact Finset.sum_fiberwise_of_maps_to
      (g := fun p : Plaquette4D Nf ↦ ((blockSiteEquiv hNf).symm p.1).1)
      (fun _ _ ↦ Finset.mem_univ _) (fun p ↦ frobNorm (covPlaqCurl_lbrc V_u Hf p) ^ 2)
  have hlink_part : (∑ z : Site4D Nc,
        ∑ e ∈ blockLinkFinset hNf z, frobNorm (Hf e) ^ 2) =
      ∑ e : Link4D Nf, frobNorm (Hf e) ^ 2 := by
    unfold blockLinkFinset
    exact Finset.sum_fiberwise_of_maps_to
      (g := fun e : Link4D Nf ↦ ((blockSiteEquiv hNf).symm e.1).1)
      (fun _ _ ↦ Finset.mem_univ _) (fun e ↦ frobNorm (Hf e) ^ 2)
  refine ⟨?_, ?_⟩
  · have hpt : ∀ ℓ : Link4D Nc, (twoCellPlaqRms_lbrc hNf V_u Hf ℓ) ^ 2 =
        (∑ q ∈ blockPlaqFinset hNf ℓ.1, frobNorm (covPlaqCurl_lbrc V_u Hf q) ^ 2) +
          (∑ q ∈ blockPlaqFinset hNf (shiftSite4D ℓ.1 ℓ.2),
            frobNorm (covPlaqCurl_lbrc V_u Hf q) ^ 2) := fun ℓ ↦
      Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    simp_rw [hpt]
    rw [Fintype.sum_prod_type_right]
    dsimp only
    simp_rw [Finset.sum_add_distrib,
      hshift_bij _ (fun z ↦
        ∑ q ∈ blockPlaqFinset hNf z, frobNorm (covPlaqCurl_lbrc V_u Hf q) ^ 2),
      hplaq_part]
    simp only [Finset.sum_const, Finset.card_univ, hc4, nsmul_eq_mul]
    ring
  · have hpt : ∀ ℓ : Link4D Nc, (twoCellLinkRms_lbrc hNf Hf ℓ) ^ 2 =
        (∑ e ∈ blockLinkFinset hNf ℓ.1, frobNorm (Hf e) ^ 2) +
          (∑ e ∈ blockLinkFinset hNf (shiftSite4D ℓ.1 ℓ.2),
            frobNorm (Hf e) ^ 2) := fun ℓ ↦
      Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    simp_rw [hpt]
    rw [Fintype.sum_prod_type_right]
    dsimp only
    simp_rw [Finset.sum_add_distrib,
      hshift_bij _ (fun z ↦ ∑ e ∈ blockLinkFinset hNf z, frobNorm (Hf e) ^ 2),
      hlink_part]
    simp only [Finset.sum_const, Finset.card_univ, hc4, nsmul_eq_mul]
    ring

private lemma blockFibreFields_basic_lbrc
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] :
    let m := blockFibreLieDim L
    let K := Fintype.card (NonTreeLink4D Nc Nf)
    (∀ (x y : Fin (K * m) → ℝ) (e : Link4D Nf),
      blockFibreLieField L Nc Nf (x + y) e =
        blockFibreLieField L Nc Nf x e + blockFibreLieField L Nc Nf y e) ∧
    (∀ (c : ℝ) (x : Fin (K * m) → ℝ) (e : Link4D Nf),
      blockFibreLieField L Nc Nf (c • x) e = c • blockFibreLieField L Nc Nf x e) ∧
    (∀ (x : Fin (K * m) → ℝ) (e : Link4D Nf),
      (blockFibreLieField L Nc Nf x e)ᴴ = -blockFibreLieField L Nc Nf x e) ∧
    (∀ (x : Fin (K * m) → ℝ) (e : Link4D Nf),
      e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) → blockFibreLieField L Nc Nf x e = 0) ∧
    (∀ (v : Fin (K * m) → ℝ),
      (∑ e : Link4D Nf, frobNorm (blockFibreLieField L Nc Nf v e) ^ 2) =
        ∑ idx : Fin (K * m), (v idx) ^ 2) := by
  intro m K
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  have hm_pos : 0 < m := by
    have h3 : 3 ≤ Module.finrank ℝ (lieTangent H hCl) := three_le_finrank_lieTangent L
    change 0 < Module.finrank ℝ (lieTangent H hCl); omega
  have he_add : ∀ (x y : Fin (K * m) → ℝ) (e : Link4D Nf),
      blockFibreEuclField L Nc Nf (x + y) e =
        blockFibreEuclField L Nc Nf x e + blockFibreEuclField L Nc Nf y e := fun x y e ↦ by
    unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp only [he]; ext j; rfl
    · simp [he]
  have he_smul : ∀ (c : ℝ) (x : Fin (K * m) → ℝ) (e : Link4D Nf),
      blockFibreEuclField L Nc Nf (c • x) e =
        c • blockFibreEuclField L Nc Nf x e := fun c x e ↦ by
    unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp only [he]; ext j; rfl
    · simp [he]
  refine ⟨fun x y e ↦ by unfold blockFibreLieField; rw [he_add, map_add]; rfl,
    fun c x e ↦ by unfold blockFibreLieField; rw [he_smul, map_smul]; rfl,
    fun x e ↦ lieTangent_skew (chartToLie H hCl _).2,
    fun x e he ↦ by
      unfold blockFibreLieField blockFibreEuclField
      rw [extendTreeZero_mem_tree _ he, map_zero]; rfl,
    fun v ↦ ?_⟩
  have hpt : ∀ e : Link4D Nf,
      frobNorm (blockFibreLieField L Nc Nf v e) = ‖blockFibreEuclField L Nc Nf v e‖ :=
    fun e ↦ frobNorm_chartToLie H hCl _
  simp_rw [hpt]
  unfold blockFibreEuclField
  rw [sum_norm_sq_extendTreeZero]
  unfold nonTreeVecToEucl
  rw [Equiv.sum_comp (nonTreeIndexEquiv Nc Nf)
    (fun k ↦ ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ^ 2)]
  have hpt_k : ∀ k : Fin K,
      ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ^ 2 = ∑ j : Fin m, (coordBlockSlice v k j) ^ 2 :=
    fun k ↦ EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (coordBlockSlice v k))
  simp_rw [hpt_k, ← Fintype.sum_prod_type']
  let pairEqv : Fin K × Fin m ≃ Fin (K * m) :=
    { toFun := fun p ↦ ⟨p.1.1 * m + p.2.1, by
        have hk : p.1.1 + 1 ≤ K := p.1.2
        have hj : p.2.1 < m := p.2.2
        have hmul : (p.1.1 + 1) * m ≤ K * m := Nat.mul_le_mul_right m hk
        nlinarith⟩
      invFun := fun idx ↦
        (⟨idx.1 / m, (Nat.div_lt_iff_lt_mul hm_pos).mpr idx.2⟩,
         ⟨idx.1 % m, Nat.mod_lt idx.1 hm_pos⟩)
      left_inv := fun ⟨k, j⟩ ↦ by
        apply Prod.ext <;> apply Fin.ext <;> dsimp only
        · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos,
            Nat.div_eq_of_lt j.2, Nat.zero_add]
        · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
      right_inv := fun idx ↦ by
        apply Fin.ext; dsimp only
        rw [Nat.mul_comm (idx.1 / m) m, Nat.div_add_mod] }
  exact Equiv.sum_comp pairEqv (fun idx ↦ (v idx) ^ 2)

private lemma link_normMidTuple_fwd_inv_lbrc {d : ℕ}
    (H : Subgroup (unitaryGroup (Fin d) ℂ)) {Nf : Fin 4 → ℕ}
    (V_bg Up Um U0 : Link4D Nf → H)
    (Mf Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    {r_sf_m : ℝ} (hr_sf_m_nn : 0 ≤ r_sf_m) (hr_le : 120 * r_sf_m ≤ 1 / 1000000)
    (hMH_norm : ∀ e, frobNorm (Mf e) + frobNorm (Hf e) ≤ r_sf_m)
    (hHf_skew : ∀ e, (Hf e)ᴴ = -Hf e)
    (hUp_val : ∀ e,
      (Up e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) ∧
      ((Up e)⁻¹).1.1 = NormedSpace.exp (-(Mf e + Hf e)) * ((V_bg e)⁻¹).1.1)
    (hUm_val : ∀ e,
      (Um e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e) ∧
      ((Um e)⁻¹).1.1 = NormedSpace.exp (-(Mf e - Hf e)) * ((V_bg e)⁻¹).1.1)
    (hU0_val : ∀ e,
      (U0 e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e) ∧
      ((U0 e)⁻¹).1.1 = NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1) :
    let V_u : Link4D Nf → unitaryGroup (Fin d) ℂ := fun e ↦ (V_bg e).1
    let r : ℝ := 120 * r_sf_m
    (∀ (P : unitaryGroup (Fin d) ℂ) (e : Link4D Nf),
      ∃ Ep Em E0 : Matrix (Fin d) (Fin d) ℂ,
        P.1 * (Up e).1.1 = Ep * (P * V_u e).1 ∧
        P.1 * (Um e).1.1 = Em * (P * V_u e).1 ∧
        P.1 * (U0 e).1.1 = E0 * (P * V_u e).1 ∧
        NormMidTuple_lbrc r 2 22 94 0 (frobNorm (Hf e)) Ep Em E0
          ((P * V_u e).1 * Hf e * (((P * V_u e)⁻¹ : unitaryGroup (Fin d) ℂ).1))) ∧
    (∀ (P : unitaryGroup (Fin d) ℂ) (e : Link4D Nf),
      ∃ Ep Em E0 : Matrix (Fin d) (Fin d) ℂ,
        P.1 * ((Up e)⁻¹).1.1 = Ep * (P * (V_u e)⁻¹).1 ∧
        P.1 * ((Um e)⁻¹).1.1 = Em * (P * (V_u e)⁻¹).1 ∧
        P.1 * ((U0 e)⁻¹).1.1 = E0 * (P * (V_u e)⁻¹).1 ∧
        NormMidTuple_lbrc r 2 22 94 0 (frobNorm (Hf e)) Ep Em E0
          (P.1 * (-Hf e) * ((P⁻¹ : unitaryGroup (Fin d) ℂ).1))) := by
  intro V_u r
  have hr10 : r ≤ 1 / 10 := by dsimp only [r]; linarith only [hr_le]
  refine ⟨fun P e ↦ ?_, fun P e ↦ ?_⟩
  · have hMH : frobNorm (Mf e) + frobNorm (Hf e) ≤ r :=
      (hMH_norm e).trans (by dsimp only [r]; linarith only [hr_sf_m_nn])
    obtain ⟨hp, hm, h0, hnt⟩ := normMidTuple_single_fwd_lbrc P (V_u e) hr10 (hHf_skew e) hMH
    refine ⟨_, _, _, ?_, ?_, ?_, hnt⟩
    · rw [(hUp_val e).1]; exact hp
    · rw [(hUm_val e).1]; exact hm
    · rw [(hU0_val e).1]; exact h0
  · have hMH : frobNorm (Mf e) + frobNorm (Hf e) ≤ r :=
      (hMH_norm e).trans (by dsimp only [r]; linarith only [hr_sf_m_nn])
    obtain ⟨hp, hm, h0, hnt⟩ := normMidTuple_single_inv_lbrc P (V_u e) hr10 (hHf_skew e) hMH
    refine ⟨_, _, _, ?_, ?_, ?_, hnt⟩
    · rw [(hUp_val e).2]; exact hp
    · rw [(hUm_val e).2]; exact hm
    · rw [(hU0_val e).2]; exact h0

/-- Localized `lassoPlaq_midpointBounded`: requires `2 * r_plaq` smallness of `V_bg` **only** on
    `blockPlaqFinset hNf ℓ.1` (`96` plaquettes of cell `ℓ.1`)! -/
private lemma lassoPlaq_midpointBounded_lbrc {d : ℕ}
    (H : Subgroup (unitaryGroup (Fin d) ℂ))
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V_bg Up Um U0 : Link4D Nf → H)
    (Mf Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    {r_sf_m r_plaq : ℝ} (hr_sf_m_nn : 0 ≤ r_sf_m)
    (hr_le : 120 * r_sf_m ≤ 1 / 1000000)
    (ℓ : Link4D Nc)
    (hplaq_cell : ∀ p ∈ blockPlaqFinset hNf ℓ.1,
      frobNorm ((plaquetteHolonomy4D V_bg p).1.1 - 1) ≤ 2 * r_plaq)
    (hV_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), (V_bg e).1 = 1)
    (hH_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Hf e = 0)
    (hMH_norm : ∀ e, frobNorm (Mf e) + frobNorm (Hf e) ≤ r_sf_m)
    (hHf_skew : ∀ e, (Hf e)ᴴ = -Hf e)
    (hUp_val : ∀ e,
      (Up e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) ∧
      ((Up e)⁻¹).1.1 = NormedSpace.exp (-(Mf e + Hf e)) * ((V_bg e)⁻¹).1.1)
    (hUm_val : ∀ e,
      (Um e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e) ∧
      ((Um e)⁻¹).1.1 = NormedSpace.exp (-(Mf e - Hf e)) * ((V_bg e)⁻¹).1.1)
    (hU0_val : ∀ e,
      (U0 e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e) ∧
      ((U0 e)⁻¹).1.1 = NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1) :
    let V_u : Link4D Nf → unitaryGroup (Fin d) ℂ := fun e ↦ (V_bg e).1
    let r : ℝ := 120 * r_sf_m
    let K_ℓ := twoCellPlaqRms_lbrc hNf V_u Hf ℓ
    let H_ℓ := twoCellLinkRms_lbrc hNf Hf ℓ
    10 * H_ℓ ≤ r ∧
    K_ℓ ≤ r ∧
    (∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
      frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ξ, ν)) ≤ H_ℓ) ∧
    (∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
      frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν)) ≤ H_ℓ) ∧
    (∀ (P : unitaryGroup (Fin d) ℂ) (y_s : Site4D Nf) (ν : Fin 4) (b : Bool),
      (b = true → frobNorm (Hf (y_s, ν)) ≤ H_ℓ) →
      ∃ Ep Em E0 K_s : Matrix (Fin d) (Fin d) ℂ,
        P.1 * (((condStepHol Up y_s ν b)⁻¹ : H).1.1) =
          Ep * (P * ((condStepHol V_u y_s ν b)⁻¹)).1 ∧
        P.1 * (((condStepHol Um y_s ν b)⁻¹ : H).1.1) =
          Em * (P * ((condStepHol V_u y_s ν b)⁻¹)).1 ∧
        P.1 * (((condStepHol U0 y_s ν b)⁻¹ : H).1.1) =
          E0 * (P * ((condStepHol V_u y_s ν b)⁻¹)).1 ∧
        NormMidTuple_lbrc r 2 22 94 0 H_ℓ Ep Em E0 K_s) ∧
    (∀ (Gp Gm G0 : H) (G_bg : unitaryGroup (Fin d) ℂ),
      (∃ Ep Em E0 KG : Matrix (Fin d) (Fin d) ℂ,
        Gp.1.1 = Ep * G_bg.1 ∧ Gm.1.1 = Em * G_bg.1 ∧ G0.1.1 = E0 * G_bg.1 ∧
        NormMidTuple_lbrc r 54 92 517 3 (5 * H_ℓ) Ep Em E0 KG) →
      frobNorm ((1 / 2 : ℝ) • (Gp.1.1 - Gm.1.1)) ≤ 10 * H_ℓ ∧
      frobNorm ((1 / 2 : ℝ) • (Gp.1.1 + Gm.1.1) - G0.1.1) ≤ 150 * H_ℓ ^ 2) ∧
    (∀ (ξ' : Fin 4 → Bool) {ν : Fin 4}, ℓ.2 ≠ ν → ξ' ν = false →
      let y' := blockSite4D (Nf := Nf) ℓ.1 ξ'
      MidpointBounded_lbrc (18 * r + 2 * r_plaq) (K_ℓ + 192 * r * H_ℓ)
        ((1 / 2 : ℝ) * K_ℓ ^ 2 + 248 * K_ℓ * H_ℓ + 4560 * r * H_ℓ ^ 2)
        ((orientedPlaqHol4D Up y' ℓ.2 ν).1.1)
        ((orientedPlaqHol4D Um y' ℓ.2 ν).1.1)
        ((orientedPlaqHol4D U0 y' ℓ.2 ν).1.1)) := by
  intro V_u r K_ℓ H_ℓ
  have hr_nn : 0 ≤ r := mul_nonneg (by norm_num) hr_sf_m_nn
  have hHf_le_r : ∀ e, frobNorm (Hf e) ≤ r_sf_m := fun e ↦ by
    have hm := hMH_norm e
    have hnn := frobNorm_nonneg (Mf e)
    linarith only [hm, hnn]
  obtain ⟨hsingle_fwd, hsingle_inv⟩ :=
    link_normMidTuple_fwd_inv_lbrc H V_bg Up Um U0 Mf Hf hr_sf_m_nn hr_le
      hMH_norm hHf_skew hUp_val hUm_val hU0_val
  have hK_nn : 0 ≤ K_ℓ := Real.sqrt_nonneg _
  have hH_nn : 0 ≤ H_ℓ := Real.sqrt_nonneg _
  have hH_link_z : ∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
      frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ξ, ν)) ≤ H_ℓ := fun ξ ν ↦ by
    dsimp only [H_ℓ, twoCellLinkRms_lbrc]
    apply Real.le_sqrt_of_sq_le
    refine le_add_of_le_of_nonneg
      (Finset.single_le_sum (f := fun e : Link4D Nf ↦ frobNorm (Hf e) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (mem_blockLinkFinset_lbrc hNf ℓ.1 ξ ν))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hH_link_z1 : ∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
      frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν)) ≤ H_ℓ :=
    fun ξ ν ↦ by
    dsimp only [H_ℓ, twoCellLinkRms_lbrc]
    apply Real.le_sqrt_of_sq_le
    refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.single_le_sum (f := fun e : Link4D Nf ↦ frobNorm (Hf e) ^ 2)
        (fun _ _ ↦ sq_nonneg _)
        (mem_blockLinkFinset_lbrc hNf (shiftSite4D ℓ.1 ℓ.2) ξ ν))
  have hH_intra_z : ∀ (ξ : Fin 4 → Bool) {ν : Fin 4}, ξ ν = false →
      frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ξ, ν)) ≤ 15 * K_ℓ := fun ξ {ν} hξν ↦ by
    have h1 := intraNonTree_sum_sq_le_covPlaq_lbrc hNf hV_tree hH_tree ℓ.1
    have hpt : frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ξ, ν)) ^ 2 ≤
        ∑ ζ : Fin 4 → Bool, ∑ ρ : Fin 4,
          if ζ ρ = false then frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ζ, ρ)) ^ 2 else 0 := by
      have ha1 : frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ξ, ν)) ^ 2 ≤
          ∑ ρ : Fin 4,
            if ξ ρ = false then
              frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ξ, ρ)) ^ 2
            else 0 := by
        have h := Finset.single_le_sum
          (f := fun ρ : Fin 4 ↦
            if ξ ρ = false then frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ξ, ρ)) ^ 2 else 0)
          (fun ρ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ ν)
        rwa [ite_true_lbrc _ hξν] at h
      exact ha1.trans (Finset.single_le_sum
        (f := fun ζ : Fin 4 → Bool ↦ ∑ ρ : Fin 4,
          if ζ ρ = false then frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ζ, ρ)) ^ 2 else 0)
        (fun ζ _ ↦ Finset.sum_nonneg fun ρ _ ↦ by
          split_ifs <;> positivity)
        (Finset.mem_univ ξ))
    have hK_sq : (∑ q ∈ blockPlaqFinset hNf ℓ.1, frobNorm (covPlaqCurl_lbrc V_u Hf q) ^ 2) ≤
        K_ℓ ^ 2 := by
      dsimp only [K_ℓ, twoCellPlaqRms_lbrc]
      rw [Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
      exact le_add_of_le_of_nonneg le_rfl (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h225 : frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ξ, ν)) ^ 2 ≤ (15 * K_ℓ) ^ 2 := by
      nlinarith only [hpt, h1, hK_sq, sq_nonneg K_ℓ]
    exact (abs_le_of_sq_le_sq' h225 (mul_nonneg (by norm_num) hK_nn)).2
  have hH_intra_z1 : ∀ (ξ : Fin 4 → Bool) {ν : Fin 4}, ξ ν = false →
      frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν)) ≤ 15 * K_ℓ :=
    fun ξ {ν} hξν ↦ by
      have h1 := intraNonTree_sum_sq_le_covPlaq_lbrc hNf hV_tree hH_tree (shiftSite4D ℓ.1 ℓ.2)
      have hpt : frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν)) ^ 2 ≤
          ∑ ζ : Fin 4 → Bool, ∑ ρ : Fin 4,
            if ζ ρ = false then
              frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ζ, ρ)) ^ 2
            else 0 := by
        have ha1 : frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν)) ^ 2 ≤
            ∑ ρ : Fin 4,
              if ξ ρ = false then
                frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ρ)) ^ 2
              else 0 := by
          have h := Finset.single_le_sum
            (f := fun ρ : Fin 4 ↦
              if ξ ρ = false then
                frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ρ)) ^ 2
              else 0)
            (fun ρ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ ν)
          rwa [ite_true_lbrc _ hξν] at h
        exact ha1.trans (Finset.single_le_sum
          (f := fun ζ : Fin 4 → Bool ↦ ∑ ρ : Fin 4,
            if ζ ρ = false then
              frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ζ, ρ)) ^ 2
            else 0)
          (fun ζ _ ↦ Finset.sum_nonneg fun ρ _ ↦ by
            split_ifs <;> positivity)
          (Finset.mem_univ ξ))
      have hK_sq : (∑ q ∈ blockPlaqFinset hNf (shiftSite4D ℓ.1 ℓ.2),
            frobNorm (covPlaqCurl_lbrc V_u Hf q) ^ 2) ≤ K_ℓ ^ 2 := by
        dsimp only [K_ℓ, twoCellPlaqRms_lbrc]
        rw [Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
        exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) le_rfl
      have h225 : frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν)) ^ 2 ≤
          (15 * K_ℓ) ^ 2 := by nlinarith only [hpt, h1, hK_sq, sq_nonneg K_ℓ]
      exact (abs_le_of_sq_le_sq' h225 (mul_nonneg (by norm_num) hK_nn)).2
  have h10H_le_r : 10 * H_ℓ ≤ r := by
    have hcard_blk : ∀ w : Site4D Nc, (blockLinkFinset hNf w).card ≤ 64 := fun w ↦ by
      let f : (Fin 4 → Bool) × Fin 4 → Link4D Nf :=
        fun p ↦ (blockSite4D (Nf := Nf) w p.1, p.2)
      have hsub : blockLinkFinset hNf w ⊆ Finset.univ.image f := fun e he ↦ by
        have hw : ((blockSiteEquiv hNf).symm e.1).1 = w := (Finset.mem_filter.mp he).2
        refine Finset.mem_image.mpr ⟨(((blockSiteEquiv hNf).symm e.1).2, e.2),
          Finset.mem_univ _, ?_⟩
        apply Prod.ext
        · change blockSite4D (Nf := Nf) w ((blockSiteEquiv hNf).symm e.1).2 = e.1
          rw [← hw]; exact (blockSiteEquiv hNf).apply_symm_apply e.1
        · rfl
      have hc : Fintype.card ((Fin 4 → Bool) × Fin 4) = 64 := by decide
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [hc]))
    have hsum_w : ∀ w : Site4D Nc,
        (∑ e ∈ blockLinkFinset hNf w, frobNorm (Hf e) ^ 2) ≤ 64 * r_sf_m ^ 2 := fun w ↦ by
      calc (∑ e ∈ blockLinkFinset hNf w, frobNorm (Hf e) ^ 2)
          ≤ ∑ _e ∈ blockLinkFinset hNf w, r_sf_m ^ 2 :=
            Finset.sum_le_sum fun e _ ↦ pow_le_pow_left₀ (frobNorm_nonneg _) (hHf_le_r e) 2
        _ = ((blockLinkFinset hNf w).card : ℝ) * r_sf_m ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 64 * r_sf_m ^ 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_blk w) (sq_nonneg _)
    have hsq : (10 * H_ℓ) ^ 2 ≤ r ^ 2 := by
      rw [mul_pow]
      dsimp only [H_ℓ, twoCellLinkRms_lbrc]
      rw [Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
      dsimp only [r]
      nlinarith only [hsum_w ℓ.1, hsum_w (shiftSite4D ℓ.1 ℓ.2), sq_nonneg r_sf_m]
    exact (abs_le_of_sq_le_sq' hsq hr_nn).2
  have hK_ℓ_le_r : K_ℓ ≤ r := by
    have hcov_le : ∀ q : Plaquette4D Nf, frobNorm (covPlaqCurl_lbrc V_u Hf q) ≤ 4 * r_sf_m :=
      fun q ↦ by
        unfold covPlaqCurl_lbrc covOrientedCurl_lbrc
        dsimp only
        have t1 := frobNorm_add_le
          ((1 * V_u (q.1, q.2.1.1)).1 * Hf (q.1, q.2.1.1) *
              (((1 * V_u (q.1, q.2.1.1))⁻¹ : unitaryGroup (Fin d) ℂ).1) +
            ((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2)).1 *
              Hf (shiftSite4D q.1 q.2.1.1, q.2.1.2) *
              ((((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2))⁻¹ :
                unitaryGroup (Fin d) ℂ).1))
          (((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2)).1 *
              (-Hf (shiftSite4D q.1 q.2.1.2, q.2.1.1)) *
              ((((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2))⁻¹ :
                unitaryGroup (Fin d) ℂ).1) +
            (((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2)) *
                (V_u (shiftSite4D q.1 q.2.1.2, q.2.1.1))⁻¹).1 * (-Hf (q.1, q.2.1.2)) *
              (((((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2)) *
                (V_u (shiftSite4D q.1 q.2.1.2, q.2.1.1))⁻¹)⁻¹ : unitaryGroup (Fin d) ℂ).1))
        have t2 := frobNorm_add_le
          ((1 * V_u (q.1, q.2.1.1)).1 * Hf (q.1, q.2.1.1) *
            (((1 * V_u (q.1, q.2.1.1))⁻¹ : unitaryGroup (Fin d) ℂ).1))
          (((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2)).1 *
            Hf (shiftSite4D q.1 q.2.1.1, q.2.1.2) *
            ((((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2))⁻¹ :
              unitaryGroup (Fin d) ℂ).1))
        have t3 := frobNorm_add_le
          (((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2)).1 *
            (-Hf (shiftSite4D q.1 q.2.1.2, q.2.1.1)) *
            ((((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2))⁻¹ :
              unitaryGroup (Fin d) ℂ).1))
          ((((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2)) *
              (V_u (shiftSite4D q.1 q.2.1.2, q.2.1.1))⁻¹).1 * (-Hf (q.1, q.2.1.2)) *
            (((((1 * V_u (q.1, q.2.1.1)) * V_u (shiftSite4D q.1 q.2.1.1, q.2.1.2)) *
              (V_u (shiftSite4D q.1 q.2.1.2, q.2.1.1))⁻¹)⁻¹ : unitaryGroup (Fin d) ℂ).1))
        simp only [frobNorm_unitary_conj_lbrc, frobNorm_neg] at t2 t3
        have b1 := hHf_le_r (q.1, q.2.1.1)
        have b2 := hHf_le_r (shiftSite4D q.1 q.2.1.1, q.2.1.2)
        have b3 := hHf_le_r (shiftSite4D q.1 q.2.1.2, q.2.1.1)
        have b4 := hHf_le_r (q.1, q.2.1.2)
        linarith only [t1, t2, t3, b1, b2, b3, b4]
    have hcard_pl : ∀ w : Site4D Nc, (blockPlaqFinset hNf w).card ≤ 96 := fun w ↦ by
      let f : (Fin 4 → Bool) × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } → Plaquette4D Nf :=
        fun p ↦ (blockSite4D (Nf := Nf) w p.1, p.2)
      have hsub : blockPlaqFinset hNf w ⊆ Finset.univ.image f := fun q hq ↦ by
        have hw : ((blockSiteEquiv hNf).symm q.1).1 = w := (Finset.mem_filter.mp hq).2
        refine Finset.mem_image.mpr ⟨(((blockSiteEquiv hNf).symm q.1).2, q.2),
          Finset.mem_univ _, ?_⟩
        apply Prod.ext
        · change blockSite4D (Nf := Nf) w ((blockSiteEquiv hNf).symm q.1).2 = q.1
          rw [← hw]; exact (blockSiteEquiv hNf).apply_symm_apply q.1
        · rfl
      have hc : Fintype.card ((Fin 4 → Bool) × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) = 96 :=
        by decide
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [hc]))
    have hsum_w : ∀ w : Site4D Nc,
        (∑ q ∈ blockPlaqFinset hNf w, frobNorm (covPlaqCurl_lbrc V_u Hf q) ^ 2) ≤
          96 * (4 * r_sf_m) ^ 2 := fun w ↦ by
      calc (∑ q ∈ blockPlaqFinset hNf w, frobNorm (covPlaqCurl_lbrc V_u Hf q) ^ 2)
          ≤ ∑ _q ∈ blockPlaqFinset hNf w, (4 * r_sf_m) ^ 2 :=
            Finset.sum_le_sum fun q _ ↦ pow_le_pow_left₀ (frobNorm_nonneg _) (hcov_le q) 2
        _ = ((blockPlaqFinset hNf w).card : ℝ) * (4 * r_sf_m) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 96 * (4 * r_sf_m) ^ 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_pl w) (sq_nonneg _)
    have hsq : K_ℓ ^ 2 ≤ r ^ 2 := by
      dsimp only [K_ℓ, twoCellPlaqRms_lbrc]
      rw [Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
      dsimp only [r]
      nlinarith only [hsum_w ℓ.1, hsum_w (shiftSite4D ℓ.1 ℓ.2), sq_nonneg r_sf_m]
    exact (abs_le_of_sq_le_sq' hsq hr_nn).2
  have hcond_inv : ∀ (P : unitaryGroup (Fin d) ℂ) (y_s : Site4D Nf) (ν : Fin 4) (b : Bool),
      (b = true → frobNorm (Hf (y_s, ν)) ≤ H_ℓ) →
      ∃ Ep Em E0 K_s : Matrix (Fin d) (Fin d) ℂ,
        P.1 * (((condStepHol Up y_s ν b)⁻¹ : H).1.1) =
          Ep * (P * ((condStepHol V_u y_s ν b)⁻¹)).1 ∧
        P.1 * (((condStepHol Um y_s ν b)⁻¹ : H).1.1) =
          Em * (P * ((condStepHol V_u y_s ν b)⁻¹)).1 ∧
        P.1 * (((condStepHol U0 y_s ν b)⁻¹ : H).1.1) =
          E0 * (P * ((condStepHol V_u y_s ν b)⁻¹)).1 ∧
        NormMidTuple_lbrc r 2 22 94 0 H_ℓ Ep Em E0 K_s :=
    fun P y_s ν b hb_le ↦ by
      cases b
      · refine ⟨1, 1, 1, 0, ?_, ?_, ?_,
          normMidTuple_weaken_lbrc hr_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) hH_nn
            (normMidTuple_one_lbrc (c0 := 2) (c1 := 22) (c2 := 94) (cz := 0)
              (mul_nonneg zero_le_two hr_nn))⟩ <;>
        · simp [condStepHol]
      · obtain ⟨Ep, Em, E0, hp, hm, h0, hnt⟩ := hsingle_inv P (y_s, ν)
        exact ⟨Ep, Em, E0, _, hp, hm, h0,
          normMidTuple_weaken_lbrc hr_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (hb_le rfl) hnt⟩
  have hG5_bounds : ∀ (Gp Gm G0 : H) (G_bg : unitaryGroup (Fin d) ℂ),
      (∃ Ep Em E0 KG : Matrix (Fin d) (Fin d) ℂ,
        Gp.1.1 = Ep * G_bg.1 ∧ Gm.1.1 = Em * G_bg.1 ∧ G0.1.1 = E0 * G_bg.1 ∧
        NormMidTuple_lbrc r 54 92 517 3 (5 * H_ℓ) Ep Em E0 KG) →
      frobNorm ((1 / 2 : ℝ) • (Gp.1.1 - Gm.1.1)) ≤ 10 * H_ℓ ∧
      frobNorm ((1 / 2 : ℝ) • (Gp.1.1 + Gm.1.1) - G0.1.1) ≤ 150 * H_ℓ ^ 2 :=
    fun Gp Gm G0 G_bg ⟨Ep, Em, E0, KG, hgp, hgm, hg0, hnt⟩ ↦ by
      rcases hnt with ⟨_, hKG, _, hd1, ZG, _, hZG, hd2⟩
      have h1 : (1 / 2 : ℝ) • (Gp.1.1 - Gm.1.1) = ((1 / 2 : ℝ) • (Ep - Em)) * G_bg.1 := by
        rw [hgp, hgm, ← Matrix.sub_mul, Matrix.smul_mul]
      have h2 : (1 / 2 : ℝ) • (Gp.1.1 + Gm.1.1) - G0.1.1 =
          ((1 / 2 : ℝ) • (Ep + Em) - E0) * G_bg.1 := by
        rw [hgp, hgm, hg0, ← Matrix.add_mul, ← Matrix.smul_mul, ← Matrix.sub_mul]
      rw [h1, h2, frobNorm_unitary_mul_right _ G_bg, frobNorm_unitary_mul_right _ G_bg]
      have h5H_nn : 0 ≤ 5 * H_ℓ := mul_nonneg (by norm_num) hH_nn
      refine ⟨?_, ?_⟩
      · have ht := frobNorm_add_le ((1 / 2 : ℝ) • (Ep - Em) - KG) KG
        rw [sub_add_cancel] at ht
        have h92 : 92 * r * (5 * H_ℓ) ≤ 5 * H_ℓ :=
          mul_le_of_le_one_left h5H_nn (by dsimp only [r] at *; linarith only [hr_le])
        linarith only [ht, hd1, hKG, h92]
      · have hKG2 : frobNorm ((1 / 2 : ℝ) • (KG ^ 2)) ≤ (5 * H_ℓ) ^ 2 := by
          rw [frobNorm_smul_real_lbrc, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
          have hm := ((frobNorm_mul_le KG KG).trans
            (mul_le_mul hKG hKG (frobNorm_nonneg _) h5H_nn)).trans_eq
              (by ring : (5 * H_ℓ) * (5 * H_ℓ) = (5 * H_ℓ) ^ 2)
          have hnn := frobNorm_nonneg (KG * KG)
          linarith only [hm, hnn]
        have u1 := frobNorm_add_le
          ((1 / 2 : ℝ) • (Ep + Em) - E0 - ((1 / 2 : ℝ) • (KG ^ 2) + ZG))
          ((1 / 2 : ℝ) • (KG ^ 2) + ZG)
        rw [sub_add_cancel] at u1
        have u2 := frobNorm_add_le ((1 / 2 : ℝ) • (KG ^ 2)) ZG
        have h517 : 517 * r * (5 * H_ℓ) ^ 2 ≤ (5 * H_ℓ) ^ 2 :=
          mul_le_of_le_one_left (sq_nonneg _) (by dsimp only [r] at *; linarith only [hr_le])
        nlinarith only [u1, u2, hd2, hKG2, hZG, h517, sq_nonneg H_ℓ]
  have hlasso_plaq_mb :
      ∀ (ξ' : Fin 4 → Bool) {ν : Fin 4} (hne : ℓ.2 ≠ ν) (hξ'ν : ξ' ν = false),
      let y' := blockSite4D (Nf := Nf) ℓ.1 ξ'
      MidpointBounded_lbrc (18 * r + 2 * r_plaq) (K_ℓ + 192 * r * H_ℓ)
        ((1 / 2 : ℝ) * K_ℓ ^ 2 + 248 * K_ℓ * H_ℓ + 4560 * r * H_ℓ ^ 2)
        ((orientedPlaqHol4D Up y' ℓ.2 ν).1.1)
        ((orientedPlaqHol4D Um y' ℓ.2 ν).1.1)
        ((orientedPlaqHol4D U0 y' ℓ.2 ν).1.1) :=
    fun ξ' {ν} hne hξ'ν ↦ by
      set μ := ℓ.2
      set y' := blockSite4D (Nf := Nf) ℓ.1 ξ'
      set e1 : Link4D Nf := (y', μ)
      set e2 : Link4D Nf := (shiftSite4D y' μ, ν)
      set e3 : Link4D Nf := (shiftSite4D y' ν, μ)
      set e4 : Link4D Nf := (y', ν)
      obtain ⟨Ep1, Em1, E01, hp1, hm1, h01, hnt1⟩ := hsingle_fwd 1 e1
      set P1 : unitaryGroup (Fin d) ℂ := 1 * V_u e1
      obtain ⟨Ep2, Em2, E02, hp2, hm2, h02, hnt2⟩ := hsingle_fwd P1 e2
      set P2 : unitaryGroup (Fin d) ℂ := P1 * V_u e2
      obtain ⟨Ep3, Em3, E03, hp3, hm3, h03, hnt3⟩ := hsingle_inv P2 e3
      set P3 : unitaryGroup (Fin d) ℂ := P2 * (V_u e3)⁻¹
      obtain ⟨Ep4, Em4, E04, hp4, hm4, h04, hnt4⟩ := hsingle_inv P3 e4
      set P_bg : unitaryGroup (Fin d) ℂ := P3 * (V_u e4)⁻¹
      have hprod_eq : ∀ (Uv : Link4D Nf → H) (E1v E2v E3v E4v : Matrix (Fin d) (Fin d) ℂ),
          (1 : unitaryGroup (Fin d) ℂ).1 * (Uv e1).1.1 = E1v * P1.1 →
          P1.1 * (Uv e2).1.1 = E2v * P2.1 →
          P2.1 * ((Uv e3)⁻¹).1.1 = E3v * P3.1 →
          P3.1 * ((Uv e4)⁻¹).1.1 = E4v * P_bg.1 →
          (orientedPlaqHol4D Uv y' μ ν).1.1 = ((E1v * E2v) * (E3v * E4v)) * P_bg.1 :=
        fun Uv E1v E2v E3v E4v g1 g2 g3 g4 ↦ by
          change (1 : Matrix (Fin d) (Fin d) ℂ) * (Uv e1).1.1 = E1v * P1.1 at g1
          rw [Matrix.one_mul] at g1
          change (((Uv e1).1.1 * (Uv e2).1.1) * ((Uv e3)⁻¹).1.1) * ((Uv e4)⁻¹).1.1 = _
          calc (((Uv e1).1.1 * (Uv e2).1.1) * ((Uv e3)⁻¹).1.1) * ((Uv e4)⁻¹).1.1
              = ((E1v * (P1.1 * (Uv e2).1.1)) * ((Uv e3)⁻¹).1.1) * ((Uv e4)⁻¹).1.1 := by
                  rw [g1, Matrix.mul_assoc E1v P1.1]
            _ = ((E1v * E2v) * (P2.1 * ((Uv e3)⁻¹).1.1)) * ((Uv e4)⁻¹).1.1 := by
                  rw [g2]; simp only [Matrix.mul_assoc]
            _ = ((E1v * E2v) * E3v) * (P3.1 * ((Uv e4)⁻¹).1.1) := by
                  rw [g3]; simp only [Matrix.mul_assoc]
            _ = ((E1v * E2v) * (E3v * E4v)) * P_bg.1 := by
                  rw [g4]; simp only [Matrix.mul_assoc]
      have hP_bg_eq : P_bg = (orientedPlaqHol4D V_bg y' μ ν).1 := by
        dsimp only [P_bg, P3, P2, P1, orientedPlaqHol4D, V_u, e1, e2, e3, e4]
        rw [one_mul]; rfl
      have hP_bg_norm : frobNorm (P_bg.1 - 1) ≤ 2 * r_plaq := by
        rw [hP_bg_eq]
        by_cases hlt : μ < ν
        · exact hplaq_cell (y', ⟨(μ, ν), hlt⟩)
            (mem_blockPlaqFinset_lbrc hNf ℓ.1 ξ' ⟨(μ, ν), hlt⟩)
        · have hgt : ν < μ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
          have hinv : orientedPlaqHol4D V_bg y' μ ν =
              (plaquetteHolonomy4D V_bg (y', ⟨(ν, μ), hgt⟩))⁻¹ := by
            unfold orientedPlaqHol4D plaquetteHolonomy4D; dsimp only; group
          rw [hinv]
          change frobNorm ((((plaquetteHolonomy4D V_bg (y', ⟨(ν, μ), hgt⟩)).1)⁻¹ :
            unitaryGroup (Fin d) ℂ).1 - 1) ≤ 2 * r_plaq
          rw [frobNorm_unitary_inv_sub_one_lbrc]
          exact hplaq_cell (y', ⟨(ν, μ), hgt⟩)
            (mem_blockPlaqFinset_lbrc hNf ℓ.1 ξ' ⟨(ν, μ), hgt⟩)
      have hB_sum : frobNorm (Hf e1) + frobNorm (Hf e2) +
          frobNorm (Hf e3) + frobNorm (Hf e4) ≤ r := by
        dsimp only [r]
        have b1 := hHf_le_r e1
        have b2 := hHf_le_r e2
        have b3 := hHf_le_r e3
        have b4 := hHf_le_r e4
        linarith only [b1, b2, b3, b4, hr_sf_m_nn]
      obtain ⟨_, hmb⟩ := four_factor_rails_midpointBounded_lbrc P_bg hr_nn
        (by dsimp only [r]; linarith only [hr_le]) hB_sum hP_bg_norm hnt1 hnt2 hnt3 hnt4
      rw [← hprod_eq Up _ _ _ _ hp1 hp2 hp3 hp4,
        ← hprod_eq Um _ _ _ _ hm1 hm2 hm3 hm4,
        ← hprod_eq U0 _ _ _ _ h01 h02 h03 h04] at hmb
      have hCK_le : frobNorm (covOrientedCurl_lbrc V_u Hf y' μ ν) ≤ K_ℓ := by
        rw [frobNorm_covOrientedCurl_eq_lbrc V_u Hf y' hne]
        dsimp only [K_ℓ, twoCellPlaqRms_lbrc]
        apply Real.le_sqrt_of_sq_le
        refine le_add_of_le_of_nonneg
          (Finset.single_le_sum
            (f := fun q : Plaquette4D Nf ↦ frobNorm (covPlaqCurl_lbrc V_u Hf q) ^ 2)
            (fun _ _ ↦ sq_nonneg _)
            (mem_blockPlaqFinset_lbrc hNf ℓ.1 ξ' (pqPairOfNe_lbrc hne)))
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hb1 : frobNorm (Hf e1) ≤ H_ℓ := hH_link_z ξ' μ
      have hb4 : frobNorm (Hf e4) ≤ H_ℓ := hH_link_z ξ' ν
      have hb4_K : frobNorm (Hf e4) ≤ 15 * K_ℓ := hH_intra_z ξ' hξ'ν
      have hb3 : frobNorm (Hf e3) ≤ H_ℓ := by
        dsimp only [e3, y']
        rw [shiftSite4D_blockSite4D_false_lbrc ℓ.1 hξ'ν]
        exact hH_link_z _ μ
      have hb2_both : frobNorm (Hf e2) ≤ H_ℓ ∧ frobNorm (Hf e2) ≤ 15 * K_ℓ := by
        dsimp only [e2, y']
        cases hξμ : ξ' μ
        · rw [shiftSite4D_blockSite4D_false_lbrc ℓ.1 hξμ]
          exact ⟨hH_link_z _ ν, hH_intra_z _ (by simp [hne.symm, hξ'ν])⟩
        · rw [shiftSite4D_blockSite4D_true_lbrc hNf ℓ.1 hξμ]
          exact ⟨hH_link_z1 _ ν, hH_intra_z1 _ (by simp [hne.symm, hξ'ν])⟩
      set B_p := frobNorm (Hf e1) + frobNorm (Hf e2) + frobNorm (Hf e3) + frobNorm (Hf e4)
      have hBp_nn : 0 ≤ B_p := by
        dsimp only [B_p]
        linarith only [frobNorm_nonneg (Hf e1), frobNorm_nonneg (Hf e2),
          frobNorm_nonneg (Hf e3), frobNorm_nonneg (Hf e4)]
      have hb2_H := hb2_both.1
      have hb2_K := hb2_both.2
      have hBp_le : B_p ≤ 4 * H_ℓ := by dsimp only [B_p]; linarith only [hb1, hb2_H, hb3, hb4]
      have hBp_sq : B_p ^ 2 ≤ 16 * H_ℓ ^ 2 :=
        (pow_le_pow_left₀ hBp_nn hBp_le 2).trans_eq (by ring)
      refine midpointBounded_weaken_lbrc le_rfl ?_ ?_ hmb
      · change frobNorm (covOrientedCurl_lbrc V_u Hf y' μ ν) + 48 * r * B_p ≤
          K_ℓ + 192 * r * H_ℓ
        nlinarith only [hCK_le, hBp_le, hr_nn]
      · change (1 / 2 : ℝ) * frobNorm (covOrientedCurl_lbrc V_u Hf y' μ ν) ^ 2 +
            B_p * (2 * frobNorm (Hf e2) + 2 * frobNorm (Hf e4) +
              2 * frobNorm (covOrientedCurl_lbrc V_u Hf y' μ ν)) +
            285 * r * B_p ^ 2 ≤
          (1 / 2 : ℝ) * K_ℓ ^ 2 + 248 * K_ℓ * H_ℓ + 4560 * r * H_ℓ ^ 2
        have hCK2 : frobNorm (covOrientedCurl_lbrc V_u Hf y' μ ν) ^ 2 ≤ K_ℓ ^ 2 :=
          pow_le_pow_left₀ (frobNorm_nonneg _) hCK_le 2
        have hrail : 2 * frobNorm (Hf e2) + 2 * frobNorm (Hf e4) +
            2 * frobNorm (covOrientedCurl_lbrc V_u Hf y' μ ν) ≤ 62 * K_ℓ := by
          linarith only [hb2_K, hb4_K, hCK_le]
        have hrail_nn : 0 ≤ 2 * frobNorm (Hf e2) + 2 * frobNorm (Hf e4) +
            2 * frobNorm (covOrientedCurl_lbrc V_u Hf y' μ ν) := by
          linarith only [frobNorm_nonneg (Hf e2), frobNorm_nonneg (Hf e4),
            frobNorm_nonneg (covOrientedCurl_lbrc V_u Hf y' μ ν)]
        have hm_rail := mul_le_mul hBp_le hrail hrail_nn (mul_nonneg (by norm_num) hH_nn)
        nlinarith only [hCK2, hm_rail, hBp_sq, hr_nn]
  exact ⟨h10H_le_r, hK_ℓ_le_r, hH_link_z, hH_link_z1, hcond_inv, hG5_bounds, hlasso_plaq_mb⟩

private lemma stapledRibbon_midpointBounded_lbrc {d : ℕ}
    (H : Subgroup (unitaryGroup (Fin d) ℂ))
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V_bg Up Um U0 : Link4D Nf → H)
    (Mf Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    {r_sf_m r_plaq : ℝ} (hr_sf_m_nn : 0 ≤ r_sf_m) (hrplaq : 0 ≤ r_plaq)
    (hρ_le : 120000 * r_sf_m + 10 * r_plaq ≤ 1 / 1000)
    (ℓ : Link4D Nc)
    (hplaq_cell : ∀ p ∈ blockPlaqFinset hNf ℓ.1,
      frobNorm ((plaquetteHolonomy4D V_bg p).1.1 - 1) ≤ 2 * r_plaq)
    (hV_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), (V_bg e).1 = 1)
    (hH_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Hf e = 0)
    (hMH_norm : ∀ e, frobNorm (Mf e) + frobNorm (Hf e) ≤ r_sf_m)
    (hHf_skew : ∀ e, (Hf e)ᴴ = -Hf e)
    (hUp_val : ∀ e,
      (Up e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) ∧
      ((Up e)⁻¹).1.1 = NormedSpace.exp (-(Mf e + Hf e)) * ((V_bg e)⁻¹).1.1)
    (hUm_val : ∀ e,
      (Um e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e) ∧
      ((Um e)⁻¹).1.1 = NormedSpace.exp (-(Mf e - Hf e)) * ((V_bg e)⁻¹).1.1)
    (hU0_val : ∀ e,
      (U0 e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e) ∧
      ((U0 e)⁻¹).1.1 = NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1)
    {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2) (σ : Equiv.Perm (Fin 4)) :
    let V_u : Link4D Nf → unitaryGroup (Fin d) ℂ := fun e ↦ (V_bg e).1
    let K_ℓ := twoCellPlaqRms_lbrc hNf V_u Hf ℓ
    let H_ℓ := twoCellLinkRms_lbrc hNf Hf ℓ
    let ρ := 120000 * r_sf_m + 10 * r_plaq
    MidpointBounded_lbrc (64 * ρ) (216 * K_ℓ + 4536 * ρ * H_ℓ)
      (1810 * K_ℓ ^ 2 + 116100 * K_ℓ * H_ℓ + 300000 * ρ * H_ℓ ^ 2)
      (((stapledPathHolonomy Up ℓ η σ)⁻¹ *
        longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1)
      (((stapledPathHolonomy Um ℓ η σ)⁻¹ *
        longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1)
      (((stapledPathHolonomy U0 ℓ η σ)⁻¹ *
        longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1) := by
  intro V_u K_ℓ H_ℓ ρ
  set r : ℝ := 120 * r_sf_m
  have hr_nn : 0 ≤ r := mul_nonneg (by norm_num) hr_sf_m_nn
  have hρ_eq : ρ = 1000 * r + 10 * r_plaq := by dsimp only [ρ, r]; ring
  have hρ_nn : 0 ≤ ρ := by rw [hρ_eq]; linarith only [hr_nn, hrplaq]
  have hr_le : r ≤ 1 / 1000000 := by linarith only [hρ_eq, hρ_le, hrplaq]
  have hK_nn : 0 ≤ K_ℓ := Real.sqrt_nonneg _
  have hH_nn : 0 ≤ H_ℓ := Real.sqrt_nonneg _
  obtain ⟨hsingle_fwd, _⟩ :=
    link_normMidTuple_fwd_inv_lbrc H V_bg Up Um U0 Mf Hf hr_sf_m_nn hr_le
      hMH_norm hHf_skew hUp_val hUm_val hU0_val
  obtain ⟨h10H_le_r, hK_ℓ_le_r, hH_link_z, hH_link_z1,
      hcond_inv, hG5_bounds, hlasso_plaq_mb⟩ :=
    lassoPlaq_midpointBounded_lbrc H hNf V_bg Up Um U0 Mf Hf hr_sf_m_nn hr_le
      ℓ hplaq_cell hV_tree hH_tree hMH_norm hHf_skew hUp_val hUm_val hU0_val
  have hημ : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
  have hb_ne : ∀ k : Fin 4, η (σ k) = true → σ k ≠ ℓ.2 := fun k hk h_eq ↦ by
    rw [h_eq, hημ] at hk; exact Bool.false_ne_true hk
  let ζ0 : Fin 4 → Bool := fun _ ↦ false
  let ζ1 : Fin 4 → Bool := Function.update ζ0 (σ 0) (η (σ 0) || ζ0 (σ 0))
  let ζ2 : Fin 4 → Bool := Function.update ζ1 (σ 1) (η (σ 1) || ζ1 (σ 1))
  let ζ3 : Fin 4 → Bool := Function.update ζ2 (σ 2) (η (σ 2) || ζ2 (σ 2))
  have hζ0_μ : ζ0 ℓ.2 = false := rfl
  have hζ1_μ : ζ1 ℓ.2 = false := by
    by_cases heq : ℓ.2 = σ 0
    · cases h : η (σ 0)
      · simp [ζ1, ζ0, heq, h]
      · exact absurd heq.symm (hb_ne 0 h)
    · simp [ζ1, ζ0, Function.update_of_ne heq]
  have hζ2_μ : ζ2 ℓ.2 = false := by
    by_cases heq : ℓ.2 = σ 1
    · cases h : η (σ 1)
      · rw [heq]; simp only [ζ2, Function.update_self, h, Bool.false_or]; rwa [← heq]
      · exact absurd heq.symm (hb_ne 1 h)
    · simp only [ζ2, Function.update_of_ne heq, hζ1_μ]
  have hζ3_μ : ζ3 ℓ.2 = false := by
    by_cases heq : ℓ.2 = σ 2
    · cases h : η (σ 2)
      · rw [heq]; simp only [ζ3, Function.update_self, h, Bool.false_or]; rwa [← heq]
      · exact absurd heq.symm (hb_ne 2 h)
    · simp only [ζ3, Function.update_of_ne heq, hζ2_μ]
  have h0_ν : η (σ 0) = true → ζ0 (σ 0) = false := fun _ ↦ rfl
  have h1_ν : η (σ 1) = true → ζ1 (σ 1) = false := fun _ ↦ by
    have hne : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    simp [ζ1, ζ0, hne]
  have h2_ν : η (σ 2) = true → ζ2 (σ 2) = false := fun _ ↦ by
    have hne21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    simp [ζ2, ζ1, ζ0, hne21, hne20]
  have h3_ν : η (σ 3) = true → ζ3 (σ 3) = false := fun _ ↦ by
    have hne32 : σ 3 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne31 : σ 3 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne30 : σ 3 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    simp [ζ3, ζ2, ζ1, ζ0, hne32, hne31, hne30]
  set y0 := dblSite4D (Nf := Nf) ℓ.1
  set y1 := condStepSite y0 (σ 0) (η (σ 0))
  set y2 := condStepSite y1 (σ 1) (η (σ 1))
  set y3 := condStepSite y2 (σ 2) (η (σ 2))
  set z0 := dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)
  set z1 := condStepSite z0 (σ 0) (η (σ 0))
  set z2 := condStepSite z1 (σ 1) (η (σ 1))
  set z3 := condStepSite z2 (σ 2) (η (σ 2))
  have hy0 : y0 = blockSite4D (Nf := Nf) ℓ.1 ζ0 := (blockSite4D_zeroParity ℓ.1).symm
  have hy1 : y1 = blockSite4D (Nf := Nf) ℓ.1 ζ1 := by
    dsimp only [y1]; rw [hy0]; exact condStepSite_blockSite4D_false_lbrc ℓ.1 _ h0_ν
  have hy2 : y2 = blockSite4D (Nf := Nf) ℓ.1 ζ2 := by
    dsimp only [y2]; rw [hy1]; exact condStepSite_blockSite4D_false_lbrc ℓ.1 _ h1_ν
  have hy3 : y3 = blockSite4D (Nf := Nf) ℓ.1 ζ3 := by
    dsimp only [y3]; rw [hy2]; exact condStepSite_blockSite4D_false_lbrc ℓ.1 _ h2_ν
  have hz0_b : z0 = blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ζ0 :=
    (blockSite4D_zeroParity _).symm
  have hz1_b : z1 = blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ζ1 := by
    dsimp only [z1]; rw [hz0_b]; exact condStepSite_blockSite4D_false_lbrc _ _ h0_ν
  have hz2_b : z2 = blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ζ2 := by
    dsimp only [z2]; rw [hz1_b]; exact condStepSite_blockSite4D_false_lbrc _ _ h1_ν
  have hz0 : z0 = shiftSite4D (shiftSite4D y0 ℓ.2) ℓ.2 :=
    (shift2_dblSite4D_lbrc hNf ℓ.1 ℓ.2).symm
  have hz_sh : ∀ {ya za : Site4D Nf} (ν : Fin 4) (b : Bool),
      (b = true → ν ≠ ℓ.2) → za = shiftSite4D (shiftSite4D ya ℓ.2) ℓ.2 →
      condStepSite za ν b = shiftSite4D (shiftSite4D (condStepSite ya ν b) ℓ.2) ℓ.2 :=
    fun {ya za} ν b hb hza ↦ by
      cases b
      · simp [condStepSite, hza]
      · simp only [condStepSite, Bool.cond_true, hza]
        have hne_μν : ℓ.2 ≠ ν := (hb rfl).symm
        rw [shiftSite4D_comm (shiftSite4D ya ℓ.2) hne_μν, shiftSite4D_comm ya hne_μν]
  have hz1 : z1 = shiftSite4D (shiftSite4D y1 ℓ.2) ℓ.2 :=
    hz_sh (σ 0) (η (σ 0)) (hb_ne 0) hz0
  have hz2 : z2 = shiftSite4D (shiftSite4D y2 ℓ.2) ℓ.2 :=
    hz_sh (σ 1) (η (σ 1)) (hb_ne 1) hz1
  have hz3 : z3 = shiftSite4D (shiftSite4D y3 ℓ.2) ℓ.2 :=
    hz_sh (σ 2) (η (σ 2)) (hb_ne 2) hz2
  let Ft : (Link4D Nf → H) → Fin 4 → H := fun Uv k ↦
    if k = 0 then 1
    else if k = 1 then condStepHol Uv z0 (σ 0) (η (σ 0))
    else if k = 2 then condStepHol Uv z0 (σ 0) (η (σ 0)) * condStepHol Uv z1 (σ 1) (η (σ 1))
    else condStepHol Uv z0 (σ 0) (η (σ 0)) * condStepHol Uv z1 (σ 1) (η (σ 1)) *
      condStepHol Uv z2 (σ 2) (η (σ 2))
  let Ft_u : Fin 4 → unitaryGroup (Fin d) ℂ := fun k ↦
    if k = 0 then 1
    else if k = 1 then condStepHol V_u z0 (σ 0) (η (σ 0))
    else if k = 2 then condStepHol V_u z0 (σ 0) (η (σ 0)) * condStepHol V_u z1 (σ 1) (η (σ 1))
    else condStepHol V_u z0 (σ 0) (η (σ 0)) * condStepHol V_u z1 (σ 1) (η (σ 1)) *
      condStepHol V_u z2 (σ 2) (η (σ 2))
  have hFt_inv_nt : ∀ (k : Fin 4) (P : unitaryGroup (Fin d) ℂ),
      ∃ Ep Em E0 K_ft : Matrix (Fin d) (Fin d) ℂ,
        P.1 * (((Ft Up k)⁻¹ : H).1.1) = Ep * (P * (Ft_u k)⁻¹).1 ∧
        P.1 * (((Ft Um k)⁻¹ : H).1.1) = Em * (P * (Ft_u k)⁻¹).1 ∧
        P.1 * (((Ft U0 k)⁻¹ : H).1.1) = E0 * (P * (Ft_u k)⁻¹).1 ∧
        NormMidTuple_lbrc r 18 48 285 2 (3 * H_ℓ) Ep Em E0 K_ft := fun k P ↦ by
    have hz0_le : η (σ 0) = true → frobNorm (Hf (z0, σ 0)) ≤ H_ℓ := fun _ ↦ by
      rw [hz0_b]; exact hH_link_z1 ζ0 (σ 0)
    have hz1_le : η (σ 1) = true → frobNorm (Hf (z1, σ 1)) ≤ H_ℓ := fun _ ↦ by
      rw [hz1_b]; exact hH_link_z1 ζ1 (σ 1)
    have hz2_le : η (σ 2) = true → frobNorm (Hf (z2, σ 2)) ≤ H_ℓ := fun _ ↦ by
      rw [hz2_b]; exact hH_link_z1 ζ2 (σ 2)
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by fin_cases k <;> decide) with
      rfl | rfl | rfl | rfl
    · refine ⟨1, 1, 1, 0, ?_, ?_, ?_,
        normMidTuple_weaken_lbrc hr_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (mul_nonneg (by norm_num) hH_nn)
          (normMidTuple_one_lbrc (c0 := 2) (c1 := 22) (c2 := 94) (cz := 0)
            (mul_nonneg zero_le_two hr_nn))⟩ <;>
      · simp [Ft, Ft_u]
    · simp only [Ft, Ft_u, Fin.reduceEq, ↓reduceIte]
      obtain ⟨Ep, Em, E0, Ks, hp, hm, h0, hnt⟩ := hcond_inv P z0 (σ 0) (η (σ 0)) hz0_le
      exact ⟨Ep, Em, E0, Ks, hp, hm, h0,
        normMidTuple_weaken_lbrc hr_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by linarith only [hH_nn]) hnt⟩
    · simp only [Ft, Ft_u, Fin.reduceEq, ↓reduceIte]
      obtain ⟨EpA, EmA, E0A, KA, hpA, hmA, h0A, hntA⟩ :=
        hcond_inv P z1 (σ 1) (η (σ 1)) hz1_le
      set PA := P * (condStepHol V_u z1 (σ 1) (η (σ 1)))⁻¹
      obtain ⟨EpB, EmB, E0B, KB, hpB, hmB, h0B, hntB⟩ :=
        hcond_inv PA z0 (σ 0) (η (σ 0)) hz0_le
      have h12 := normMidTuple_mul_lbrc hr_nn (by linarith only [hr_le]) hH_nn hH_nn
        (by linarith only [h10H_le_r, hH_nn])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by linarith only [hr_le]) hntA hntB
      have hmul_eq : ∀ (Uv : Link4D Nf → H) (EA EB : Matrix (Fin d) (Fin d) ℂ),
          P.1 * (((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1) = EA * PA.1 →
          PA.1 * (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1) =
            EB * (PA * (condStepHol V_u z0 (σ 0) (η (σ 0)))⁻¹).1 →
          P.1 * (((condStepHol Uv z0 (σ 0) (η (σ 0)) *
              condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1) =
            (EA * EB) * (P * (condStepHol V_u z0 (σ 0) (η (σ 0)) *
              condStepHol V_u z1 (σ 1) (η (σ 1)))⁻¹).1 :=
        fun Uv EA EB gA gB ↦ by
          have hinv_ft : (condStepHol Uv z0 (σ 0) (η (σ 0)) *
              condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ =
              (condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ *
                (condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ := _root_.mul_inv_rev _ _
          have hinv_u : (condStepHol V_u z0 (σ 0) (η (σ 0)) *
              condStepHol V_u z1 (σ 1) (η (σ 1)))⁻¹ =
              (condStepHol V_u z1 (σ 1) (η (σ 1)))⁻¹ *
                (condStepHol V_u z0 (σ 0) (η (σ 0)))⁻¹ := _root_.mul_inv_rev _ _
          rw [hinv_ft, hinv_u]
          change P.1 * ((((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1) *
            (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1)) = _
          rw [← Matrix.mul_assoc, gA, Matrix.mul_assoc EA PA.1, gB]
          simp only [PA, Submonoid.coe_mul, Matrix.mul_assoc]
      exact ⟨EpA * EpB, EmA * EmB, E0A * E0B, KA + KB,
        hmul_eq Up _ _ hpA hpB, hmul_eq Um _ _ hmA hmB, hmul_eq U0 _ _ h0A h0B,
        normMidTuple_weaken_lbrc hr_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by linarith only [hH_nn]) h12⟩
    · simp only [Ft, Ft_u, Fin.reduceEq, ↓reduceIte]
      obtain ⟨Ep1, Em1, E01, K1, hp1, hm1, h01, hnt1⟩ :=
        hcond_inv P z2 (σ 2) (η (σ 2)) hz2_le
      set P1 := P * (condStepHol V_u z2 (σ 2) (η (σ 2)))⁻¹
      obtain ⟨Ep2, Em2, E02, K2, hp2, hm2, h02, hnt2⟩ :=
        hcond_inv P1 z1 (σ 1) (η (σ 1)) hz1_le
      set P2 := P1 * (condStepHol V_u z1 (σ 1) (η (σ 1)))⁻¹
      obtain ⟨Ep3, Em3, E03, K3, hp3, hm3, h03, hnt3⟩ :=
        hcond_inv P2 z0 (σ 0) (η (σ 0)) hz0_le
      have h12 := normMidTuple_mul_lbrc hr_nn (by linarith only [hr_le]) hH_nn hH_nn
        (by linarith only [h10H_le_r, hH_nn])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by linarith only [hr_le]) hnt1 hnt2
      have h12w := normMidTuple_weaken_lbrc hr_nn (c0' := 6) (c1' := 30) (c2' := 168) (cz' := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) le_rfl h12
      have h3w := normMidTuple_weaken_lbrc hr_nn (c0' := 6) (c1' := 30) (c2' := 168) (cz' := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) le_rfl hnt3
      have h123 := normMidTuple_mul_lbrc hr_nn (by linarith only [hr_le])
        (add_nonneg hH_nn hH_nn) hH_nn
        (by linarith only [h10H_le_r, hH_nn])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by linarith only [hr_le]) h12w h3w
      have hmul_eq : ∀ (Uv : Link4D Nf → H) (E1 E2 E3 : Matrix (Fin d) (Fin d) ℂ),
          P.1 * (((condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹ : H).1.1) = E1 * P1.1 →
          P1.1 * (((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1) = E2 * P2.1 →
          P2.1 * (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1) =
            E3 * (P2 * (condStepHol V_u z0 (σ 0) (η (σ 0)))⁻¹).1 →
          P.1 * (((condStepHol Uv z0 (σ 0) (η (σ 0)) *
              condStepHol Uv z1 (σ 1) (η (σ 1)) *
              condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹ : H).1.1) =
            ((E1 * E2) * E3) * (P * (condStepHol V_u z0 (σ 0) (η (σ 0)) *
              condStepHol V_u z1 (σ 1) (η (σ 1)) *
              condStepHol V_u z2 (σ 2) (η (σ 2)))⁻¹).1 :=
        fun Uv E1 E2 E3 g1 g2 g3 ↦ by
          have hinv_ft : (condStepHol Uv z0 (σ 0) (η (σ 0)) *
              condStepHol Uv z1 (σ 1) (η (σ 1)) *
              condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹ =
              (condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹ *
                ((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ *
                  (condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹) := by group
          have hinv_u : (condStepHol V_u z0 (σ 0) (η (σ 0)) *
              condStepHol V_u z1 (σ 1) (η (σ 1)) *
              condStepHol V_u z2 (σ 2) (η (σ 2)))⁻¹ =
              (condStepHol V_u z2 (σ 2) (η (σ 2)))⁻¹ *
                ((condStepHol V_u z1 (σ 1) (η (σ 1)))⁻¹ *
                  (condStepHol V_u z0 (σ 0) (η (σ 0)))⁻¹) := by group
          rw [hinv_ft, hinv_u]
          change P.1 * ((((condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹ : H).1.1) *
            ((((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1) *
              (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1))) = _
          calc P.1 * ((((condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹ : H).1.1) *
                  ((((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1) *
                    (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1)))
              = E1 * ((P1.1 * (((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1)) *
                  (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1)) := by
                  simp only [← Matrix.mul_assoc]; rw [g1]
            _ = ((E1 * E2) * E3) * (P2 * (condStepHol V_u z0 (σ 0) (η (σ 0)))⁻¹).1 := by
                  rw [g2, Matrix.mul_assoc E2 P2.1, g3]; simp only [Matrix.mul_assoc]
            _ = _ := by
                  dsimp only [P2, P1]
                  simp only [Submonoid.coe_mul, Matrix.mul_assoc]
      exact ⟨(Ep1 * Ep2) * Ep3, (Em1 * Em2) * Em3, (E01 * E02) * E03, (K1 + K2) + K3,
        hmul_eq Up _ _ _ hp1 hp2 hp3, hmul_eq Um _ _ _ hm1 hm2 hm3,
        hmul_eq U0 _ _ _ h01 h02 h03,
        normMidTuple_weaken_lbrc hr_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by linarith only [hH_nn]) h123⟩
  have hstep_mb : ∀ (k : Fin 4) (ζk : Fin 4 → Bool) (yk zk : Site4D Nf),
      ζk ℓ.2 = false →
      (η (σ k) = true → ζk (σ k) = false) →
      yk = blockSite4D (Nf := Nf) ℓ.1 ζk →
      zk = shiftSite4D (shiftSite4D yk ℓ.2) ℓ.2 →
      let Lk := fun Uv : Link4D Nf → H ↦
        Ft Uv k *
          ((condStepHol Uv yk (σ k) (η (σ k)) *
              longTwoStep Uv (condStepSite yk (σ k) (η (σ k))) ℓ.2 *
              (condStepHol Uv zk (σ k) (η (σ k)))⁻¹)⁻¹ *
            longTwoStep Uv yk ℓ.2) *
          (Ft Uv k)⁻¹
      MidpointBounded_lbrc (4 * ρ) (6 * K_ℓ + 126 * ρ * H_ℓ)
        (8 * K_ℓ ^ 2 + 3220 * K_ℓ * H_ℓ + 7000 * ρ * H_ℓ ^ 2)
        ((Lk Up).1.1) ((Lk Um).1.1) ((Lk U0).1.1) :=
    fun k ζk yk zk hζk_μ hζk_ν hyk hzk ↦ by
      intro Lk
      have h4ρ : 0 ≤ 4 * ρ := mul_nonneg (by norm_num) hρ_nn
      have hB1_1 : 0 ≤ 6 * K_ℓ + 126 * ρ * H_ℓ :=
        add_nonneg (mul_nonneg (by norm_num) hK_nn)
          (mul_nonneg (mul_nonneg (by norm_num) hρ_nn) hH_nn)
      have hB2_1 : 0 ≤ 8 * K_ℓ ^ 2 + 3220 * K_ℓ * H_ℓ + 7000 * ρ * H_ℓ ^ 2 :=
        add_nonneg
          (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg K_ℓ))
            (mul_nonneg (mul_nonneg (by norm_num) hK_nn) hH_nn))
          (mul_nonneg (mul_nonneg (by norm_num) hρ_nn) (sq_nonneg H_ℓ))
      cases hflag : η (σ k)
      · have hLk1 : ∀ Uv : Link4D Nf → H, Lk Uv = 1 := fun Uv ↦ by
          dsimp only [Lk]
          have hl := lasso_two_step_wire_ratio_eq Uv yk (μ := ℓ.2) (ν := σ k) false
            (fun h ↦ Bool.noConfusion h)
          simp only [Bool.false_eq_true, ↓reduceIte] at hl
          rw [hzk, hflag, hl]; group
        rw [hLk1 Up, hLk1 Um, hLk1 U0]
        exact midpointBounded_weaken_lbrc h4ρ hB1_1 hB2_1 midpointBounded_one_lbrc
      · have hne_μ : ℓ.2 ≠ σ k := (hb_ne k hflag).symm
        have hLk_eq : ∀ Uv : Link4D Nf → H,
            Lk Uv =
              ((Uv (shiftSite4D yk ℓ.2, ℓ.2) * (Ft Uv k)⁻¹)⁻¹ *
                orientedPlaqHol4D Uv (shiftSite4D yk ℓ.2) ℓ.2 (σ k) *
                (Uv (shiftSite4D yk ℓ.2, ℓ.2) * (Ft Uv k)⁻¹)) *
              ((longTwoStep Uv yk ℓ.2 * (Ft Uv k)⁻¹)⁻¹ *
                orientedPlaqHol4D Uv yk ℓ.2 (σ k) *
                (longTwoStep Uv yk ℓ.2 * (Ft Uv k)⁻¹)) := fun Uv ↦ by
          dsimp only [Lk]
          have hl := lasso_two_step_wire_ratio_eq Uv yk (μ := ℓ.2) (ν := σ k) true
            (fun _ ↦ hne_μ.symm)
          simp only [↓reduceIte] at hl
          rw [hzk, hflag, hl]; group
        rw [hLk_eq Up, hLk_eq Um, hLk_eq U0]
        have hyk_sh : shiftSite4D yk ℓ.2 =
            blockSite4D (Nf := Nf) ℓ.1 (Function.update ζk ℓ.2 true) := by
          rw [hyk]; exact shiftSite4D_blockSite4D_false_lbrc ℓ.1 hζk_μ
        have hmb_P1 : MidpointBounded_lbrc (18 * r + 2 * r_plaq) (K_ℓ + 192 * r * H_ℓ)
            ((1 / 2 : ℝ) * K_ℓ ^ 2 + 248 * K_ℓ * H_ℓ + 4560 * r * H_ℓ ^ 2)
            ((orientedPlaqHol4D Up yk ℓ.2 (σ k)).1.1)
            ((orientedPlaqHol4D Um yk ℓ.2 (σ k)).1.1)
            ((orientedPlaqHol4D U0 yk ℓ.2 (σ k)).1.1) := by
          rw [hyk]; exact hlasso_plaq_mb ζk hne_μ (hζk_ν hflag)
        have hmb_P2 : MidpointBounded_lbrc (18 * r + 2 * r_plaq) (K_ℓ + 192 * r * H_ℓ)
            ((1 / 2 : ℝ) * K_ℓ ^ 2 + 248 * K_ℓ * H_ℓ + 4560 * r * H_ℓ ^ 2)
            ((orientedPlaqHol4D Up (shiftSite4D yk ℓ.2) ℓ.2 (σ k)).1.1)
            ((orientedPlaqHol4D Um (shiftSite4D yk ℓ.2) ℓ.2 (σ k)).1.1)
            ((orientedPlaqHol4D U0 (shiftSite4D yk ℓ.2) ℓ.2 (σ k)).1.1) := by
          rw [hyk_sh]
          exact hlasso_plaq_mb _ hne_μ (by simp [hne_μ.symm, hζk_ν hflag])
        have he_sh_le : frobNorm (Hf (shiftSite4D yk ℓ.2, ℓ.2)) ≤ H_ℓ := by
          rw [hyk_sh]; exact hH_link_z _ ℓ.2
        have he_yk_le : frobNorm (Hf (yk, ℓ.2)) ≤ H_ℓ := by
          rw [hyk]; exact hH_link_z _ ℓ.2
        obtain ⟨hG2_1, hG2_2⟩ :
            frobNorm ((1 / 2 : ℝ) •
              ((Up (shiftSite4D yk ℓ.2, ℓ.2) * (Ft Up k)⁻¹).1.1 -
                (Um (shiftSite4D yk ℓ.2, ℓ.2) * (Ft Um k)⁻¹).1.1)) ≤ 10 * H_ℓ ∧
            frobNorm ((1 / 2 : ℝ) •
              ((Up (shiftSite4D yk ℓ.2, ℓ.2) * (Ft Up k)⁻¹).1.1 +
                (Um (shiftSite4D yk ℓ.2, ℓ.2) * (Ft Um k)⁻¹).1.1) -
              (U0 (shiftSite4D yk ℓ.2, ℓ.2) * (Ft U0 k)⁻¹).1.1) ≤ 150 * H_ℓ ^ 2 := by
          obtain ⟨EpA, EmA, E0A, hpA, hmA, h0A, hntA⟩ :=
            hsingle_fwd 1 (shiftSite4D yk ℓ.2, ℓ.2)
          set PA := (1 : unitaryGroup (Fin d) ℂ) * V_u (shiftSite4D yk ℓ.2, ℓ.2)
          obtain ⟨EpB, EmB, E0B, KB, hpB, hmB, h0B, hntB⟩ := hFt_inv_nt k PA
          have hAw := normMidTuple_weaken_lbrc hr_nn (c0' := 18) (c1' := 48) (c2' := 285)
            (cz' := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) he_sh_le hntA
          have hAB := normMidTuple_mul_lbrc hr_nn (by linarith only [hr_le]) hH_nn
            (mul_nonneg (by norm_num) hH_nn)
            (by linarith only [h10H_le_r, hH_nn])
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by linarith only [hr_le]) hAw hntB
          refine hG5_bounds _ _ _ (PA * (Ft_u k)⁻¹)
            ⟨EpA * EpB, EmA * EmB, E0A * E0B, _, ?_, ?_, ?_,
              normMidTuple_weaken_lbrc hr_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by norm_num) (by norm_num) (by norm_num) (by linarith only [hH_nn]) hAB⟩
          · change (1 : Matrix (Fin d) (Fin d) ℂ) * _ = _ at hpA
            rw [Matrix.one_mul] at hpA
            change (Up (shiftSite4D yk ℓ.2, ℓ.2)).1.1 * (((Ft Up k)⁻¹ : H).1.1) = _
            rw [hpA, Matrix.mul_assoc EpA PA.1, hpB]; simp only [Matrix.mul_assoc]
          · change (1 : Matrix (Fin d) (Fin d) ℂ) * _ = _ at hmA
            rw [Matrix.one_mul] at hmA
            change (Um (shiftSite4D yk ℓ.2, ℓ.2)).1.1 * (((Ft Um k)⁻¹ : H).1.1) = _
            rw [hmA, Matrix.mul_assoc EmA PA.1, hmB]; simp only [Matrix.mul_assoc]
          · change (1 : Matrix (Fin d) (Fin d) ℂ) * _ = _ at h0A
            rw [Matrix.one_mul] at h0A
            change (U0 (shiftSite4D yk ℓ.2, ℓ.2)).1.1 * (((Ft U0 k)⁻¹ : H).1.1) = _
            rw [h0A, Matrix.mul_assoc E0A PA.1, h0B]; simp only [Matrix.mul_assoc]
        obtain ⟨hG1_1, hG1_2⟩ :
            frobNorm ((1 / 2 : ℝ) •
              ((longTwoStep Up yk ℓ.2 * (Ft Up k)⁻¹).1.1 -
                (longTwoStep Um yk ℓ.2 * (Ft Um k)⁻¹).1.1)) ≤ 10 * H_ℓ ∧
            frobNorm ((1 / 2 : ℝ) •
              ((longTwoStep Up yk ℓ.2 * (Ft Up k)⁻¹).1.1 +
                (longTwoStep Um yk ℓ.2 * (Ft Um k)⁻¹).1.1) -
              (longTwoStep U0 yk ℓ.2 * (Ft U0 k)⁻¹).1.1) ≤ 150 * H_ℓ ^ 2 := by
          obtain ⟨Ep1, Em1, E01, hp1, hm1, h01, hnt1⟩ := hsingle_fwd 1 (yk, ℓ.2)
          set P1 := (1 : unitaryGroup (Fin d) ℂ) * V_u (yk, ℓ.2)
          obtain ⟨Ep2, Em2, E02, hp2, hm2, h02, hnt2⟩ :=
            hsingle_fwd P1 (shiftSite4D yk ℓ.2, ℓ.2)
          set P2 := P1 * V_u (shiftSite4D yk ℓ.2, ℓ.2)
          obtain ⟨EpB, EmB, E0B, KB, hpB, hmB, h0B, hntB⟩ := hFt_inv_nt k P2
          have h1w := normMidTuple_weaken_lbrc hr_nn (c0' := 2) (c1' := 22) (c2' := 94) (cz' := 0)
            le_rfl le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) he_yk_le hnt1
          have h2w := normMidTuple_weaken_lbrc hr_nn (c0' := 2) (c1' := 22) (c2' := 94) (cz' := 0)
            le_rfl le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) he_sh_le hnt2
          have h12 := normMidTuple_mul_lbrc hr_nn (by linarith only [hr_le]) hH_nn hH_nn
            (by linarith only [h10H_le_r, hH_nn])
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by linarith only [hr_le]) h1w h2w
          have h12w := normMidTuple_weaken_lbrc hr_nn (c0' := 18) (c1' := 48) (c2' := 285)
            (cz' := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by linarith only [hH_nn])
            (B' := 2 * H_ℓ) h12
          have h12B := normMidTuple_mul_lbrc hr_nn (by linarith only [hr_le])
            (mul_nonneg zero_le_two hH_nn) (mul_nonneg (by norm_num) hH_nn)
            (by linarith only [h10H_le_r, hH_nn])
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by linarith only [hr_le]) h12w hntB
          refine hG5_bounds _ _ _ (P2 * (Ft_u k)⁻¹)
            ⟨(Ep1 * Ep2) * EpB, (Em1 * Em2) * EmB, (E01 * E02) * E0B, _, ?_, ?_, ?_,
              normMidTuple_weaken_lbrc hr_nn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by norm_num) (by norm_num) (by norm_num) (by linarith only [hH_nn]) h12B⟩
          · change (1 : Matrix (Fin d) (Fin d) ℂ) * _ = _ at hp1
            rw [Matrix.one_mul] at hp1
            change ((Up (yk, ℓ.2)).1.1 * (Up (shiftSite4D yk ℓ.2, ℓ.2)).1.1) *
              (((Ft Up k)⁻¹ : H).1.1) = _
            rw [hp1, Matrix.mul_assoc Ep1 P1.1, hp2]
            simp only [Matrix.mul_assoc]; rw [hpB]
          · change (1 : Matrix (Fin d) (Fin d) ℂ) * _ = _ at hm1
            rw [Matrix.one_mul] at hm1
            change ((Um (yk, ℓ.2)).1.1 * (Um (shiftSite4D yk ℓ.2, ℓ.2)).1.1) *
              (((Ft Um k)⁻¹ : H).1.1) = _
            rw [hm1, Matrix.mul_assoc Em1 P1.1, hm2]
            simp only [Matrix.mul_assoc]; rw [hmB]
          · change (1 : Matrix (Fin d) (Fin d) ℂ) * _ = _ at h01
            rw [Matrix.one_mul] at h01
            change ((U0 (yk, ℓ.2)).1.1 * (U0 (shiftSite4D yk ℓ.2, ℓ.2)).1.1) *
              (((Ft U0 k)⁻¹ : H).1.1) = _
            rw [h01, Matrix.mul_assoc E01 P1.1, h02]
            simp only [Matrix.mul_assoc]; rw [h0B]
        have hH_le_r : H_ℓ ≤ r := by linarith only [h10H_le_r, hH_nn]
        have h150_le1 : 150 * H_ℓ ^ 2 ≤ 1 := by
          nlinarith only [hH_le_r, hr_le, hH_nn]
        have hrH_le_r : r * H_ℓ ≤ r := mul_le_of_le_one_right hr_nn (hH_le_r.trans
          (by linarith only [hr_le]))
        have hKH_le_r : K_ℓ * H_ℓ ≤ r := by
          have hK1 : K_ℓ ≤ 1 := hK_ℓ_le_r.trans (by linarith only [hr_le])
          nlinarith only [hK1, hH_le_r, hK_nn, hH_nn]
        have hK2_le_r : K_ℓ ^ 2 ≤ r := by
          have hK1 : K_ℓ ≤ 1 := hK_ℓ_le_r.trans (by linarith only [hr_le])
          nlinarith only [hK1, hK_ℓ_le_r, hK_nn]
        have h4560_rH2 : 4560 * r * H_ℓ ^ 2 ≤ r := by
          have hH2 : 4560 * H_ℓ ^ 2 ≤ 1 := by nlinarith only [hH_le_r, hr_le, hH_nn]
          nlinarith only [hH2, hr_nn]
        have hSP_le_ρ : (18 * r + 2 * r_plaq) + (K_ℓ + 192 * r * H_ℓ) +
            ((1 / 2 : ℝ) * K_ℓ ^ 2 + 248 * K_ℓ * H_ℓ +
              4560 * r * H_ℓ ^ 2) ≤ ρ := by
          rw [hρ_eq]
          linarith only [hK_ℓ_le_r, hrH_le_r, hKH_le_r, hK2_le_r, h4560_rH2, hr_nn, hrplaq]
        have hconj_weaken : ∀ {Pp Pm P0 Gp Gm G0 : H},
            MidpointBounded_lbrc (18 * r + 2 * r_plaq) (K_ℓ + 192 * r * H_ℓ)
              ((1 / 2 : ℝ) * K_ℓ ^ 2 + 248 * K_ℓ * H_ℓ + 4560 * r * H_ℓ ^ 2)
              Pp.1.1 Pm.1.1 P0.1.1 →
            frobNorm ((1 / 2 : ℝ) • (Gp.1.1 - Gm.1.1)) ≤ 10 * H_ℓ →
            frobNorm ((1 / 2 : ℝ) • (Gp.1.1 + Gm.1.1) - G0.1.1) ≤ 150 * H_ℓ ^ 2 →
            MidpointBounded_lbrc ρ (K_ℓ + 21 * ρ * H_ℓ)
              (K_ℓ ^ 2 + 536 * K_ℓ * H_ℓ + 1000 * ρ * H_ℓ ^ 2)
              ((Gp⁻¹ * Pp * Gp).1.1) ((Gm⁻¹ * Pm * Gm).1.1) ((G0⁻¹ * P0 * G0).1.1) :=
          fun {Pp Pm P0 Gp Gm G0} hP hG1 hG2 ↦ by
            have hc := midpointBounded_unitary_conj_lbrc Pp.1 Pm.1 P0.1 Gp.1 Gm.1 G0.1
              h150_le1 hP hG1 hG2
            refine midpointBounded_weaken_lbrc
              (by rw [hρ_eq]; linarith only [hr_nn, hrplaq]) ?_ ?_ hc
            · have h192 : 192 * r ≤ ρ := by rw [hρ_eq]; linarith only [hr_nn, hrplaq]
              nlinarith only [hSP_le_ρ, h192, hH_nn]
            · have h5_nn : 0 ≤ 5 * (150 * H_ℓ ^ 2) + 2 * (10 * H_ℓ) ^ 2 := by
                nlinarith only [sq_nonneg H_ℓ]
              have hm_sp := mul_le_mul_of_nonneg_left hSP_le_ρ h5_nn
              have hr_ρH : 16800 * (r * H_ℓ ^ 2) ≤ 17 * (ρ * H_ℓ ^ 2) := by
                have hr_ρ : 16800 * r ≤ 17 * ρ := by
                  rw [hρ_eq]; linarith only [hr_nn, hrplaq]
                have hm := mul_le_mul_of_nonneg_right hr_ρ (sq_nonneg H_ℓ)
                have e1 : (16800 * r) * H_ℓ ^ 2 = 16800 * (r * H_ℓ ^ 2) := by ring
                have e2 : (17 * ρ) * H_ℓ ^ 2 = 17 * (ρ * H_ℓ ^ 2) := by ring
                rw [e1, e2] at hm
                exact hm
              have halg1 :
                  2 * ((1 / 2 : ℝ) * K_ℓ ^ 2 + 248 * K_ℓ * H_ℓ + 4560 * r * H_ℓ ^ 2) +
                    4 * (10 * H_ℓ) * (K_ℓ + 192 * r * H_ℓ) =
                    K_ℓ ^ 2 + 536 * (K_ℓ * H_ℓ) + 16800 * (r * H_ℓ ^ 2) := by ring
              have halg2 : (5 * (150 * H_ℓ ^ 2) + 2 * (10 * H_ℓ) ^ 2) * ρ =
                  950 * (ρ * H_ℓ ^ 2) := by ring
              have halg3 : K_ℓ ^ 2 + 536 * K_ℓ * H_ℓ + 1000 * ρ * H_ℓ ^ 2 =
                  K_ℓ ^ 2 + 536 * (K_ℓ * H_ℓ) + 1000 * (ρ * H_ℓ ^ 2) := by ring
              have hρH2_nn : 0 ≤ ρ * H_ℓ ^ 2 := mul_nonneg hρ_nn (sq_nonneg H_ℓ)
              linarith only [hm_sp, hr_ρH, halg1, halg2, halg3, hρH2_nn]
        have hc2 := hconj_weaken hmb_P2 hG2_1 hG2_2
        have hc1 := hconj_weaken hmb_P1 hG1_1 hG1_2
        have hB2_0_le1 : K_ℓ ^ 2 + 536 * K_ℓ * H_ℓ + 1000 * ρ * H_ℓ ^ 2 ≤ 1 := by
          have hρH2 : ρ * H_ℓ ^ 2 ≤ r := by
            have hH2 : H_ℓ ^ 2 ≤ r := by
              have hH1 : H_ℓ ≤ 1 := hH_le_r.trans (by linarith only [hr_le])
              nlinarith only [hH1, hH_le_r, hH_nn]
            nlinarith only [hρ_le, hH2, hρ_nn, sq_nonneg H_ℓ]
          linarith only [hK2_le_r, hKH_le_r, hρH2, hr_le]
        have hm12 := midpointBounded_mul_lbrc (by linarith only [hρ_le]) hB2_0_le1
          (by linarith only [hρ_le]) hB2_0_le1 hc2 hc1
        refine midpointBounded_weaken_lbrc (by linarith only [hρ_nn])
          (by linarith only [hK_nn, hρ_nn, hH_nn]) ?_ hm12
        nlinarith only [hρ_le, hρ_nn, sq_nonneg K_ℓ, sq_nonneg H_ℓ,
          mul_nonneg hK_nn hH_nn]
  have hL0 := hstep_mb 0 ζ0 y0 z0 hζ0_μ h0_ν hy0 hz0
  have hL1 := hstep_mb 1 ζ1 y1 z1 hζ1_μ h1_ν hy1 hz1
  have hL2 := hstep_mb 2 ζ2 y2 z2 hζ2_μ h2_ν hy2 hz2
  have hL3 := hstep_mb 3 ζ3 y3 z3 hζ3_μ h3_ν hy3 hz3
  have hH_le_r : H_ℓ ≤ r := by linarith only [h10H_le_r, hH_nn]
  have hK2_le_r : K_ℓ ^ 2 ≤ r := by
    have hK1 : K_ℓ ≤ 1 := hK_ℓ_le_r.trans (by linarith only [hr_le])
    nlinarith only [hK1, hK_ℓ_le_r, hK_nn]
  have hKH_le_r : K_ℓ * H_ℓ ≤ r := by
    have hK1 : K_ℓ ≤ 1 := hK_ℓ_le_r.trans (by linarith only [hr_le])
    nlinarith only [hK1, hH_le_r, hK_nn, hH_nn]
  have hρH2_le_r : ρ * H_ℓ ^ 2 ≤ r := by
    have hH2 : H_ℓ ^ 2 ≤ r := by
      have hH1 : H_ℓ ≤ 1 := hH_le_r.trans (by linarith only [hr_le])
      nlinarith only [hH1, hH_le_r, hH_nn]
    nlinarith only [hρ_le, hH2, hρ_nn, sq_nonneg H_ℓ]
  have hB2_1_le1 : 8 * K_ℓ ^ 2 + 3220 * K_ℓ * H_ℓ + 7000 * ρ * H_ℓ ^ 2 ≤ 1 := by
    linarith only [hK2_le_r, hKH_le_r, hρH2_le_r, hr_le]
  have h32_raw := midpointBounded_mul_lbrc (by linarith only [hρ_le]) hB2_1_le1
    (by linarith only [hρ_le]) hB2_1_le1 hL3 hL2
  have h10_raw := midpointBounded_mul_lbrc (by linarith only [hρ_le]) hB2_1_le1
    (by linarith only [hρ_le]) hB2_1_le1 hL1 hL0
  have hw2 : ∀ {Mp Mm M0 : Matrix (Fin d) (Fin d) ℂ},
      MidpointBounded_lbrc (2 * (4 * ρ + 4 * ρ))
        (3 * ((6 * K_ℓ + 126 * ρ * H_ℓ) + (6 * K_ℓ + 126 * ρ * H_ℓ)))
        (3 * ((8 * K_ℓ ^ 2 + 3220 * K_ℓ * H_ℓ + 7000 * ρ * H_ℓ ^ 2) +
            (8 * K_ℓ ^ 2 + 3220 * K_ℓ * H_ℓ + 7000 * ρ * H_ℓ ^ 2)) +
          (6 * K_ℓ + 126 * ρ * H_ℓ) * (6 * K_ℓ + 126 * ρ * H_ℓ)) Mp Mm M0 →
      MidpointBounded_lbrc (16 * ρ) (36 * K_ℓ + 756 * ρ * H_ℓ)
        (85 * K_ℓ ^ 2 + 19340 * K_ℓ * H_ℓ + 44000 * ρ * H_ℓ ^ 2) Mp Mm M0 :=
    fun h ↦ midpointBounded_weaken_lbrc (by linarith only [hρ_nn])
      (by linarith only [hK_nn, hρ_nn, hH_nn])
      (by nlinarith only [hρ_le, hρ_nn, sq_nonneg K_ℓ, sq_nonneg H_ℓ,
        mul_nonneg hK_nn hH_nn]) h
  have h32 := hw2 h32_raw
  have h10 := hw2 h10_raw
  have hB2_2_le1 : 85 * K_ℓ ^ 2 + 19340 * K_ℓ * H_ℓ + 44000 * ρ * H_ℓ ^ 2 ≤ 1 := by
    linarith only [hK2_le_r, hKH_le_r, hρH2_le_r, hr_le]
  have h3210_raw := midpointBounded_mul_lbrc (by linarith only [hρ_le]) hB2_2_le1
    (by linarith only [hρ_le]) hB2_2_le1 h32 h10
  have hρKH : ρ * (K_ℓ * H_ℓ) ≤ (1 / 1000 : ℝ) * (K_ℓ * H_ℓ) :=
    mul_le_mul_of_nonneg_right hρ_le (mul_nonneg hK_nn hH_nn)
  have hρ2H2 : ρ * (ρ * H_ℓ ^ 2) ≤ (1 / 1000 : ℝ) * (ρ * H_ℓ ^ 2) :=
    mul_le_mul_of_nonneg_right hρ_le (mul_nonneg hρ_nn (sq_nonneg H_ℓ))
  have h3210 := midpointBounded_weaken_lbrc (r0' := 64 * ρ)
    (B1' := 216 * K_ℓ + 4536 * ρ * H_ℓ)
    (B2' := 1810 * K_ℓ ^ 2 + 116100 * K_ℓ * H_ℓ + 300000 * ρ * H_ℓ ^ 2)
    (by linarith only [hρ_nn]) (by linarith only [hK_nn, hρ_nn, hH_nn])
    (by
      have hKH_nn := mul_nonneg hK_nn hH_nn
      have hρH2_nn := mul_nonneg hρ_nn (sq_nonneg H_ℓ)
      nlinarith only [hρKH, hρ2H2, sq_nonneg K_ℓ, hKH_nn, hρH2_nn])
    h3210_raw
  have htel_grp : ∀ Uv : Link4D Nf → H,
      (stapledPathHolonomy Uv ℓ η σ)⁻¹ * longTwoStep Uv y0 ℓ.2 =
        ((Ft Uv 3 *
            ((condStepHol Uv y3 (σ 3) (η (σ 3)) *
                longTwoStep Uv (condStepSite y3 (σ 3) (η (σ 3))) ℓ.2 *
                (condStepHol Uv z3 (σ 3) (η (σ 3)))⁻¹)⁻¹ *
              longTwoStep Uv y3 ℓ.2) * (Ft Uv 3)⁻¹) *
          (Ft Uv 2 *
            ((condStepHol Uv y2 (σ 2) (η (σ 2)) *
                longTwoStep Uv (condStepSite y2 (σ 2) (η (σ 2))) ℓ.2 *
                (condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹)⁻¹ *
              longTwoStep Uv y2 ℓ.2) * (Ft Uv 2)⁻¹)) *
        ((Ft Uv 1 *
            ((condStepHol Uv y1 (σ 1) (η (σ 1)) *
                longTwoStep Uv (condStepSite y1 (σ 1) (η (σ 1))) ℓ.2 *
                (condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹)⁻¹ *
              longTwoStep Uv y1 ℓ.2) * (Ft Uv 1)⁻¹) *
          (Ft Uv 0 *
            ((condStepHol Uv y0 (σ 0) (η (σ 0)) *
                longTwoStep Uv (condStepSite y0 (σ 0) (η (σ 0))) ℓ.2 *
                (condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹)⁻¹ *
              longTwoStep Uv y0 ℓ.2) * (Ft Uv 0)⁻¹)) := fun Uv ↦ by
    have hy4 : condStepSite y3 (σ 3) (η (σ 3)) = blockSite4D (Nf := Nf) ℓ.1 η :=
      condStepSite_four_from_dbl_lbrc ℓ.1 η σ
    unfold stapledPathHolonomy fwdTransPath
    simp only [Ft, Fin.reduceEq, ↓reduceIte]
    dsimp only [y0, y1, y2, y3, z0, z1, z2, z3] at hy4 ⊢
    rw [hy4]
    group
  have hmat_eq : ∀ Uv : Link4D Nf → H,
      (((stapledPathHolonomy Uv ℓ η σ)⁻¹ * longTwoStep Uv y0 ℓ.2).1.1) =
        (((Ft Uv 3 *
            ((condStepHol Uv y3 (σ 3) (η (σ 3)) *
                longTwoStep Uv (condStepSite y3 (σ 3) (η (σ 3))) ℓ.2 *
                (condStepHol Uv z3 (σ 3) (η (σ 3)))⁻¹)⁻¹ *
              longTwoStep Uv y3 ℓ.2) * (Ft Uv 3)⁻¹).1.1 *
          (Ft Uv 2 *
            ((condStepHol Uv y2 (σ 2) (η (σ 2)) *
                longTwoStep Uv (condStepSite y2 (σ 2) (η (σ 2))) ℓ.2 *
                (condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹)⁻¹ *
              longTwoStep Uv y2 ℓ.2) * (Ft Uv 2)⁻¹).1.1) *
        ((Ft Uv 1 *
            ((condStepHol Uv y1 (σ 1) (η (σ 1)) *
                longTwoStep Uv (condStepSite y1 (σ 1) (η (σ 1))) ℓ.2 *
                (condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹)⁻¹ *
              longTwoStep Uv y1 ℓ.2) * (Ft Uv 1)⁻¹).1.1 *
          (Ft Uv 0 *
            ((condStepHol Uv y0 (σ 0) (η (σ 0)) *
                longTwoStep Uv (condStepSite y0 (σ 0) (η (σ 0))) ℓ.2 *
                (condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹)⁻¹ *
              longTwoStep Uv y0 ℓ.2) * (Ft Uv 0)⁻¹).1.1)) := fun Uv ↦
    congrArg (fun g : H ↦ g.1.1) (htel_grp Uv)
  rwa [← hmat_eq Up, ← hmat_eq Um, ← hmat_eq U0] at h3210

private lemma log_stapledLinkNorm_localCell_midpoint_diff_le_lbrc
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (W_bg : NonTreeLink4D Nc Nf → G)
    {a r_sf r_plaq : ℝ} (ha : 0 ≤ a) (hrsf : 0 ≤ r_sf) (hrplaq : 0 ≤ r_plaq)
    (hr_small : 240000 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + 10 * r_plaq ≤ 1 / 1000)
    (x y : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (-r_sf) r_sf)
    (hy : ∀ i, y i ∈ Set.Icc (-r_sf) r_sf)
    (ℓ : Link4D Nc)
    (hplaq_cell : ∀ p ∈ blockPlaqFinset hNf ℓ.1,
      frobNorm ((plaquetteHolonomy4D (nonTreeBgToGroupField L W_bg) p).1.1 - 1) ≤
        2 * r_plaq) :
    let H := carrierRange L
    let d := L.repDim
    let V_bg := nonTreeBgToGroupField L W_bg
    let V_u : Link4D Nf → unitaryGroup (Fin d) ℂ := fun e ↦ (V_bg e).1
    let mid : Fin (blockFibreDim L Nc Nf) → ℝ := fun i ↦ (x i + y i) / 2
    let Up := blockFibreGroupField L Nc Nf V_bg x
    let Um := blockFibreGroupField L Nc Nf V_bg y
    let U0 := blockFibreGroupField L Nc Nf V_bg mid
    let Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ :=
      fun e ↦ (1 / 2 : ℝ) • blockFibreLieField L Nc Nf (x - y) e
    let K_ℓ := twoCellPlaqRms_lbrc hNf V_u Hf ℓ
    let H_ℓ := twoCellLinkRms_lbrc hNf Hf ℓ
    let ρ := 240000 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + 10 * r_plaq
    (Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Up ℓ) +
        Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Um ℓ)) / 2 -
      Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U0 ℓ) ≥
      -(a * Real.sqrt (d : ℝ) *
        (1810 * K_ℓ ^ 2 + 116100 * K_ℓ * H_ℓ + 300000 * ρ * H_ℓ ^ 2)) := by
  intro H d V_bg V_u mid Up Um U0 Hf K_ℓ H_ℓ ρ
  let hCl := isClosed_carrierRange L
  let m := blockFibreLieDim L
  let K := Fintype.card (NonTreeLink4D Nc Nf)
  obtain ⟨hf_add, hf_smul, hf_skew, hf_tree, _⟩ := blockFibreFields_basic_lbrc L Nc Nf
  have hV_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), (V_bg e).1 = 1 := fun e he ↦ by
    dsimp only [V_bg]; unfold nonTreeBgToGroupField
    rw [extendTreeOne_mem_tree_lbrc _ he]; rfl
  have hH_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Hf e = 0 := fun e he ↦ by
    dsimp only [Hf]; rw [hf_tree (x - y) e he, smul_zero]
  set r_sf_m : ℝ := 2 * Real.sqrt (m : ℝ) * r_sf
  have hr_sf_m_nn : 0 ≤ r_sf_m :=
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hrsf
  have hρ_eq : 120000 * r_sf_m + 10 * r_plaq = ρ := by dsimp only [ρ, r_sf_m]; ring
  have hmid_in : ∀ i, mid i ∈ Set.Icc (-r_sf) r_sf := fun i ↦
    ⟨by dsimp only [mid]; linarith [(hx i).1, (hy i).1],
     by dsimp only [mid]; linarith [(hx i).2, (hy i).2]⟩
  have hslice_norm : ∀ {v : Fin (K * m) → ℝ}, (∀ i, v i ∈ Set.Icc (-r_sf) r_sf) →
      ∀ k : Fin K, ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ≤ Real.sqrt (m : ℝ) * r_sf :=
    fun {v} hv k ↦ by
      have hsq : ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ^ 2 ≤
          (Real.sqrt (m : ℝ) * r_sf) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
        calc ∑ i : Fin m, (coordBlockSlice v k i) ^ 2
            = ∑ i : Fin m, |coordBlockSlice v k i| ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
          _ ≤ ∑ _i : Fin m, r_sf ^ 2 :=
              Finset.sum_le_sum fun i _ ↦
                pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hv _)) 2
          _ = (m : ℝ) * r_sf ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) hrsf)).2
  set Mf := blockFibreLieField L Nc Nf mid
  have hXp : ∀ e, blockFibreLieField L Nc Nf x e = Mf e + Hf e := fun e ↦ by
    dsimp only [Mf, Hf]
    have h1 : mid + (1 / 2 : ℝ) • (x - y) = x := by funext i; dsimp [mid]; ring
    rw [← hf_smul, ← hf_add, h1]
  have hXm : ∀ e, blockFibreLieField L Nc Nf y e = Mf e - Hf e := fun e ↦ by
    dsimp only [Mf, Hf]
    have h1 : mid + (-(1 / 2 : ℝ)) • (x - y) = y := by funext i; dsimp [mid]; ring
    have h2 : Mf e - (1 / 2 : ℝ) • blockFibreLieField L Nc Nf (x - y) e =
        blockFibreLieField L Nc Nf (mid + (-(1 / 2 : ℝ)) • (x - y)) e := by
      rw [hf_add, hf_smul, neg_smul]; abel
    rw [h2, h1]
  have hMH_norm : ∀ e, frobNorm (Mf e) + frobNorm (Hf e) ≤ r_sf_m := fun e ↦ by
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · unfold Mf Hf blockFibreLieField blockFibreEuclField extendTreeZero nonTreeVecToEucl
      rw [dite_eq_left he, dite_eq_left he]
      set k := nonTreeIndexEquiv Nc Nf ⟨e, he⟩
      rw [frobNorm_smul_real_lbrc, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        frobNorm_chartToLie, frobNorm_chartToLie]
      have hm_n := hslice_norm hmid_in k
      have hsub_eq : WithLp.toLp 2 (coordBlockSlice (x - y) k) =
          WithLp.toLp 2 (coordBlockSlice x k) - WithLp.toLp 2 (coordBlockSlice y k) := by
        ext j; rfl
      rw [hsub_eq]
      have hd_n := (norm_sub_le _ _).trans (add_le_add (hslice_norm hx k) (hslice_norm hy k))
      dsimp only [r_sf_m]; linarith only [hm_n, hd_n]
    · have hMf0 : Mf e = 0 := hf_tree mid e (not_not.mp he)
      have hHf0 : Hf e = 0 := hH_tree e (not_not.mp he)
      rw [hMf0, hHf0, frobNorm_zero, add_zero]
      exact hr_sf_m_nn
  have hHf_skew : ∀ e, (Hf e)ᴴ = -Hf e := fun e ↦ by
    dsimp only [Hf]
    rw [Matrix.conjTranspose_smul, star_trivial, hf_skew, smul_neg]
  have hlink_val : ∀ (v : Fin (K * m) → ℝ) (e : Link4D Nf),
      (blockFibreGroupField L Nc Nf V_bg v e).1.1 =
        (V_bg e).1.1 * NormedSpace.exp (blockFibreLieField L Nc Nf v e) ∧
      (((blockFibreGroupField L Nc Nf V_bg v e)⁻¹).1.1) =
        NormedSpace.exp (-blockFibreLieField L Nc Nf v e) * ((V_bg e)⁻¹).1.1 :=
    fun v e ↦ by
      refine ⟨rfl, ?_⟩
      have hinv_g : (blockFibreGroupField L Nc Nf V_bg v e)⁻¹ =
          (expEucl H hCl (blockFibreEuclField L Nc Nf v e))⁻¹ * (V_bg e)⁻¹ := by
        unfold blockFibreGroupField; exact mul_inv_rev _ _
      rw [hinv_g, ← expEucl_neg H hCl]
      change NormedSpace.exp (chartToLie H hCl (-blockFibreEuclField L Nc Nf v e)).1 *
        ((V_bg e)⁻¹).1.1 = _
      rw [map_neg]; rfl
  have hUp_val : ∀ e,
      (Up e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) ∧
      ((Up e)⁻¹).1.1 = NormedSpace.exp (-(Mf e + Hf e)) * ((V_bg e)⁻¹).1.1 :=
    fun e ↦ by rw [← hXp e]; exact hlink_val x e
  have hUm_val : ∀ e,
      (Um e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e) ∧
      ((Um e)⁻¹).1.1 = NormedSpace.exp (-(Mf e - Hf e)) * ((V_bg e)⁻¹).1.1 :=
    fun e ↦ by rw [← hXm e]; exact hlink_val y e
  have hU0_val : ∀ e,
      (U0 e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e) ∧
      ((U0 e)⁻¹).1.1 = NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1 :=
    fun e ↦ hlink_val mid e
  have hR_mb :
      ∀ {η : Fin 4 → Bool} (_hη : η ∈ faceOffsets4D ℓ.2) (σ : Equiv.Perm (Fin 4)),
      MidpointBounded_lbrc (64 * ρ) (216 * K_ℓ + 4536 * ρ * H_ℓ)
        (1810 * K_ℓ ^ 2 + 116100 * K_ℓ * H_ℓ + 300000 * ρ * H_ℓ ^ 2)
        (((stapledPathHolonomy Up ℓ η σ)⁻¹ *
          longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1)
        (((stapledPathHolonomy Um ℓ η σ)⁻¹ *
          longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1)
        (((stapledPathHolonomy U0 ℓ η σ)⁻¹ *
          longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1) :=
    fun {η} hη σ ↦ by
      have hmb := stapledRibbon_midpointBounded_lbrc H hNf V_bg Up Um U0 Mf Hf
        hr_sf_m_nn hrplaq (by rwa [hρ_eq]) ℓ hplaq_cell hV_tree hH_tree hMH_norm hHf_skew
        hUp_val hUm_val hU0_val hη σ
      dsimp only at hmb
      rwa [hρ_eq] at hmb
  have hnorm_shift : ∀ Uv : Link4D Nf → H,
      stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Uv ℓ =
        ∫ w : H, Real.exp ((a / 192) *
          ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            matrixPlaq L (((stapledPathHolonomy Uv ℓ η σ)⁻¹ *
              longTwoStep Uv (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) ∂(probHaar H) :=
    fun Uv ↦ by
      unfold stapledLinkNorm
      set g0 : H := longTwoStep Uv (dblSite4D (Nf := Nf) ℓ.1) ℓ.2
      have hmp := probHaar_mul_left H g0
      have hH_c : Continuous (matrixPlaq L) := continuous_matrixPlaq L
      have hf_c :
          Continuous (fun v : H ↦ Real.exp (stapledLinkAct (matrixPlaq L) a Uv ℓ v)) := by
        simp_rw [stapledLinkAct_def]
        exact Real.continuous_exp.comp (continuous_const.mul
          (continuous_finsetSum _ fun η _ ↦ continuous_finsetSum _ fun σ _ ↦
            hH_c.comp (continuous_const.mul continuous_id)))
      have hsm : AEStronglyMeasurable
          (fun v : H ↦ Real.exp (stapledLinkAct (matrixPlaq L) a Uv ℓ v))
          (Measure.map (fun w : H ↦ g0 * w) (probHaar H)) := by
        rw [hmp]; exact hf_c.measurable.aestronglyMeasurable
      have him := integral_map (measurable_const_mul g0).aemeasurable hsm
      rw [hmp] at him
      rw [him]
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      simp only [stapledLinkAct_def, mul_assoc]
  rw [hnorm_shift Up, hnorm_shift Um, hnorm_shift U0]
  have hH_c : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  have hA_cont : ∀ Uv : Link4D Nf → H, Continuous (fun w : H ↦ (a / 192) *
      ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        matrixPlaq L (((stapledPathHolonomy Uv ℓ η σ)⁻¹ *
          longTwoStep Uv (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) :=
    fun Uv ↦ continuous_const.mul (continuous_finsetSum _ fun η _ ↦
      continuous_finsetSum _ fun σ _ ↦ hH_c.comp (continuous_const.mul continuous_id))
  refine log_prob_integral_midpoint_ge_neg_sup_lbrc (probHaar H)
    (hA_cont Up) (hA_cont Um) (hA_cont U0) (fun w ↦ ?_)
  set B2_max : ℝ := 1810 * K_ℓ ^ 2 + 116100 * K_ℓ * H_ℓ + 300000 * ρ * H_ℓ ^ 2
  have hpt_path : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      matrixPlaq L (((stapledPathHolonomy U0 ℓ η σ)⁻¹ *
          longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w) -
        (matrixPlaq L (((stapledPathHolonomy Up ℓ η σ)⁻¹ *
            longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w) +
          matrixPlaq L (((stapledPathHolonomy Um ℓ η σ)⁻¹ *
            longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) / 2 ≤
        Real.sqrt (d : ℝ) * B2_max := fun η hη σ ↦ by
    set Rp := ((stapledPathHolonomy Up ℓ η σ)⁻¹ *
      longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1
    set Rm := ((stapledPathHolonomy Um ℓ η σ)⁻¹ *
      longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1
    set R0 := ((stapledPathHolonomy U0 ℓ η σ)⁻¹ *
      longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2).1.1
    have hdiff : matrixPlaq L (((stapledPathHolonomy U0 ℓ η σ)⁻¹ *
          longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w) -
        (matrixPlaq L (((stapledPathHolonomy Up ℓ η σ)⁻¹ *
            longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w) +
          matrixPlaq L (((stapledPathHolonomy Um ℓ η σ)⁻¹ *
            longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) / 2 =
        -(Matrix.trace (((1 / 2 : ℝ) • (Rp + Rm) - R0) * w.1.1)).re := by
      change (Matrix.trace (R0 * w.1.1)).re -
          ((Matrix.trace (Rp * w.1.1)).re + (Matrix.trace (Rm * w.1.1)).re) / 2 = _
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.add_mul,
        Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
        Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]; ring
    rw [hdiff]
    have htr := abs_re_trace_mul_unitary_le_lbrc ((1 / 2 : ℝ) • (Rp + Rm) - R0) w.1
    have hb2 := (hR_mb hη σ).2.2
    exact (neg_le_abs _).trans
      (htr.trans (mul_le_mul_of_nonneg_left hb2 (Real.sqrt_nonneg _)))
  have hcard_f : (faceOffsets4D ℓ.2).card = 8 := card_faceOffsets4D ℓ.2
  have hcard_p : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hsum_diff : (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        matrixPlaq L (((stapledPathHolonomy U0 ℓ η σ)⁻¹ *
          longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) -
      ((∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          matrixPlaq L (((stapledPathHolonomy Up ℓ η σ)⁻¹ *
            longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) +
        (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          matrixPlaq L (((stapledPathHolonomy Um ℓ η σ)⁻¹ *
            longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w))) / 2 ≤
      192 * (Real.sqrt (d : ℝ) * B2_max) := by
    have hlhs : (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          matrixPlaq L (((stapledPathHolonomy U0 ℓ η σ)⁻¹ *
            longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) -
        ((∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            matrixPlaq L (((stapledPathHolonomy Up ℓ η σ)⁻¹ *
              longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) +
          (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            matrixPlaq L (((stapledPathHolonomy Um ℓ η σ)⁻¹ *
              longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w))) / 2 =
        ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          (matrixPlaq L (((stapledPathHolonomy U0 ℓ η σ)⁻¹ *
              longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w) -
            (matrixPlaq L (((stapledPathHolonomy Up ℓ η σ)⁻¹ *
                longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w) +
              matrixPlaq L (((stapledPathHolonomy Um ℓ η σ)⁻¹ *
                longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) / 2) := by
      simp only [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
    rw [hlhs]
    exact (Finset.sum_le_sum fun η hη ↦
      Finset.sum_le_sum fun σ _ ↦ hpt_path η hη σ).trans_eq
        (by simp only [Finset.sum_const, Finset.card_univ, hcard_p, hcard_f, nsmul_eq_mul]; ring)
  have hrew : (a / 192) * (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        matrixPlaq L (((stapledPathHolonomy U0 ℓ η σ)⁻¹ *
          longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) -
      ((a / 192) * (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          matrixPlaq L (((stapledPathHolonomy Up ℓ η σ)⁻¹ *
            longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) +
        (a / 192) * (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          matrixPlaq L (((stapledPathHolonomy Um ℓ η σ)⁻¹ *
            longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w))) / 2 =
      (a / 192) * ((∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          matrixPlaq L (((stapledPathHolonomy U0 ℓ η σ)⁻¹ *
            longTwoStep U0 (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) -
        ((∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            matrixPlaq L (((stapledPathHolonomy Up ℓ η σ)⁻¹ *
              longTwoStep Up (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w)) +
          (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            matrixPlaq L (((stapledPathHolonomy Um ℓ η σ)⁻¹ *
              longTwoStep Um (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) * w))) / 2) := by ring
  rw [hrew]
  exact (mul_le_mul_of_nonneg_left hsum_diff (div_nonneg ha (by norm_num))).trans_eq (by ring)

private lemma stapledPathHolonomy_congr_twoCells_lbrc
    {H_grp : Type*} [Group H_grp]
    {Nc Nf : Fin 4 → ℕ}
    {U₁ U₂ : Link4D Nf → H_grp} (ℓ : Link4D Nc)
    (heq_z : ∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
      U₁ (blockSite4D (Nf := Nf) ℓ.1 ξ, ν) = U₂ (blockSite4D (Nf := Nf) ℓ.1 ξ, ν))
    (heq_z1 : ∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
      U₁ (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν) =
        U₂ (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν))
    {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2) (σ : Equiv.Perm (Fin 4)) :
    stapledPathHolonomy U₁ ℓ η σ = stapledPathHolonomy U₂ ℓ η σ := by
  have hημ : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
  have hfwd_eq : ∀ (w : Site4D Nc),
      (∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
        U₁ (blockSite4D (Nf := Nf) w ξ, ν) = U₂ (blockSite4D (Nf := Nf) w ξ, ν)) →
      fwdTransPath U₁ (dblSite4D (Nf := Nf) w) η σ =
        fwdTransPath U₂ (dblSite4D (Nf := Nf) w) η σ := fun w hw ↦ by
    let ζ0 : Fin 4 → Bool := fun _ ↦ false
    let ζ1 : Fin 4 → Bool := Function.update ζ0 (σ 0) (η (σ 0) || ζ0 (σ 0))
    let ζ2 : Fin 4 → Bool := Function.update ζ1 (σ 1) (η (σ 1) || ζ1 (σ 1))
    let ζ3 : Fin 4 → Bool := Function.update ζ2 (σ 2) (η (σ 2) || ζ2 (σ 2))
    have h1_ν : η (σ 1) = true → ζ1 (σ 1) = false := fun _ ↦ by
      have hne : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
      simp [ζ1, ζ0, hne]
    have h2_ν : η (σ 2) = true → ζ2 (σ 2) = false := fun _ ↦ by
      have hne21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
      have hne20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
      simp [ζ2, ζ1, ζ0, hne21, hne20]
    have hy0 : dblSite4D (Nf := Nf) w = blockSite4D (Nf := Nf) w ζ0 :=
      (blockSite4D_zeroParity w).symm
    have hs0 := condStepSite_blockSite4D_false_lbrc (Nf := Nf) w
      (ζ := ζ0) (ν := σ 0) (η (σ 0)) (fun _ ↦ rfl)
    have hs1 := condStepSite_blockSite4D_false_lbrc (Nf := Nf) w
      (ζ := ζ1) (ν := σ 1) (η (σ 1)) h1_ν
    have hs2 := condStepSite_blockSite4D_false_lbrc (Nf := Nf) w
      (ζ := ζ2) (ν := σ 2) (η (σ 2)) h2_ν
    have hcs : ∀ (ζ : Fin 4 → Bool) (ν : Fin 4) (b : Bool),
        condStepHol U₁ (blockSite4D (Nf := Nf) w ζ) ν b =
          condStepHol U₂ (blockSite4D (Nf := Nf) w ζ) ν b := fun ζ ν b ↦ by
      cases b
      · rfl
      · exact hw ζ ν
    unfold fwdTransPath; dsimp only
    rw [hy0, hs0, hs1, hs2, hcs, hcs, hcs, hcs]
  unfold stapledPathHolonomy longTwoStep
  rw [hfwd_eq ℓ.1 heq_z, hfwd_eq (shiftSite4D ℓ.1 ℓ.2) heq_z1,
    shiftSite4D_blockSite4D_false_lbrc ℓ.1 hημ, heq_z η ℓ.2,
    heq_z (Function.update η ℓ.2 true) ℓ.2]

private lemma sum_plaq_four_links_le_twentyFour_lbrc {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    (f : Link4D Nf → ℝ) (hf : ∀ e, 0 ≤ f e) :
    (∑ p : Plaquette4D Nf,
        (f (p.1, p.2.1.1) + f (shiftSite4D p.1 p.2.1.1, p.2.1.2) +
          f (shiftSite4D p.1 p.2.1.2, p.2.1.1) + f (p.1, p.2.1.2))) ≤
      24 * ∑ e : Link4D Nf, f e := by
  have hshift_sum : ∀ (μ ν : Fin 4),
      (∑ y : Site4D Nf, f (shiftSite4D y μ, ν)) = ∑ y : Site4D Nf, f (y, ν) :=
    fun μ ν ↦ by
    let eqv : Site4D Nf ≃ Site4D Nf :=
      { toFun := fun y ↦ shiftSite4D y μ
        invFun := fun y ↦ Function.update y μ (y μ - 1)
        left_inv := fun y ↦ by
          funext ρ
          by_cases h : ρ = μ
          · subst h; simp [shiftSite4D]
          · simp [shiftSite4D, h]
        right_inv := fun y ↦ by
          funext ρ
          by_cases h : ρ = μ
          · subst h; simp [shiftSite4D]
          · simp [shiftSite4D, h] }
    exact Equiv.sum_comp eqv (fun y ↦ f (y, ν))
  have hsingle_ax : ∀ (μ : Fin 4),
      (∑ y : Site4D Nf, f (y, μ)) ≤ ∑ e : Link4D Nf, f e := fun μ ↦ by
    rw [Fintype.sum_prod_type_right]
    exact Finset.single_le_sum (fun ν _ ↦ Finset.sum_nonneg fun y _ ↦ hf (y, ν))
      (Finset.mem_univ μ)
  rw [Fintype.sum_prod_type_right]
  have hplane : ∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      (∑ y : Site4D Nf,
          (f (y, pq.1.1) + f (shiftSite4D y pq.1.1, pq.1.2) +
            f (shiftSite4D y pq.1.2, pq.1.1) + f (y, pq.1.2))) ≤
        4 * ∑ e : Link4D Nf, f e := fun pq ↦ by
    simp only [Finset.sum_add_distrib, hshift_sum]
    linarith [hsingle_ax pq.1.1, hsingle_ax pq.1.2]
  have hc6 : Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } = 6 := by decide
  calc (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, ∑ y : Site4D Nf,
          (f (y, pq.1.1) + f (shiftSite4D y pq.1.1, pq.1.2) +
            f (shiftSite4D y pq.1.2, pq.1.1) + f (y, pq.1.2)))
      ≤ ∑ _pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, 4 * ∑ e : Link4D Nf, f e :=
        Finset.sum_le_sum fun pq _ ↦ hplane pq
    _ = 24 * ∑ e : Link4D Nf, f e := by
        simp only [Finset.sum_const, Finset.card_univ, hc6, nsmul_eq_mul]; ring

private lemma re_trace_inv_mul_eq_mul_inv_lbrc {d : ℕ} (g v : unitaryGroup (Fin d) ℂ) :
    (Matrix.trace ((g⁻¹ * v).1)).re =
      (Matrix.trace (g.1 * ((v⁻¹ : unitaryGroup (Fin d) ℂ).1))).re := by
  have h1 : ((g⁻¹ * v)⁻¹ : unitaryGroup (Fin d) ℂ) = v⁻¹ * g := by group
  have h2 : (Matrix.trace (((g⁻¹ * v)⁻¹ : unitaryGroup (Fin d) ℂ).1)).re =
      (Matrix.trace ((g⁻¹ * v).1)).re := by
    rw [unitary_inv_val_eq_star_lbrc, Matrix.trace_conjTranspose,
      Complex.star_def, Complex.conj_re]
  rw [← h2, h1]
  change (Matrix.trace (((v⁻¹ : unitaryGroup (Fin d) ℂ).1) * g.1)).re = _
  rw [Matrix.trace_mul_comm]

private def wire1Curl_lbrc {d : ℕ} {Nc Nf : Fin 4 → ℕ}
    (V_u : Link4D Nf → unitaryGroup (Fin d) ℂ)
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) : Matrix (Fin d) (Fin d) ℂ :=
  let e_in : Link4D Nf := (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2)
  let e_ex : Link4D Nf := (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2)
  let P1 := (1 : unitaryGroup (Fin d) ℂ) * V_u e_in
  let P2 := P1 * V_u e_ex
  P1.1 * Hf e_in * ((P1⁻¹ : unitaryGroup (Fin d) ℂ).1) +
    P2.1 * Hf e_ex * ((P2⁻¹ : unitaryGroup (Fin d) ℂ).1)

private lemma fwdTransPath_one_of_tree_one_lbrc {H_grp : Type*} [Group H_grp]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {Uv : Link4D Nf → H_grp}
    (htr_one : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Uv e = 1)
    (w : Site4D Nc) (η : Fin 4 → Bool) :
    fwdTransPath Uv (dblSite4D (Nf := Nf) w) η 1 = 1 := by
  let ζ0 : Fin 4 → Bool := fun _ ↦ false
  let ζ1 : Fin 4 → Bool := Function.update ζ0 0 (η 0 || ζ0 0)
  let ζ2 : Fin 4 → Bool := Function.update ζ1 1 (η 1 || ζ1 1)
  let ζ3 : Fin 4 → Bool := Function.update ζ2 2 (η 2 || ζ2 2)
  have hy0 : dblSite4D (Nf := Nf) w = blockSite4D (Nf := Nf) w ζ0 :=
    (blockSite4D_zeroParity w).symm
  have hs0 : condStepSite (blockSite4D (Nf := Nf) w ζ0) 0 (η 0) =
      blockSite4D (Nf := Nf) w ζ1 :=
    condStepSite_blockSite4D_false_lbrc w (η 0) (fun _ ↦ rfl)
  have hs1 : condStepSite (blockSite4D (Nf := Nf) w ζ1) 1 (η 1) =
      blockSite4D (Nf := Nf) w ζ2 :=
    condStepSite_blockSite4D_false_lbrc w (η 1)
      (fun _ ↦ Function.update_of_ne (by decide) _ _)
  have hs2 : condStepSite (blockSite4D (Nf := Nf) w ζ2) 2 (η 2) =
      blockSite4D (Nf := Nf) w ζ3 :=
    condStepSite_blockSite4D_false_lbrc w (η 2) (fun _ ↦ by
      dsimp [ζ2, ζ1, ζ0]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)])
  unfold fwdTransPath
  dsimp only [Equiv.Perm.coe_one, id_eq]
  rw [hy0, hs0, hs1, hs2]
  have c0 : condStepHol Uv (blockSite4D (Nf := Nf) w ζ0) 0 (η 0) = 1 := by
    cases η 0
    · rfl
    · exact htr_one _ (mem_treeLinkFinset_of_tail_false w fun _ _ ↦ rfl)
  have c1 : condStepHol Uv (blockSite4D (Nf := Nf) w ζ1) 1 (η 1) = 1 := by
    cases η 1
    · rfl
    · refine htr_one _ (mem_treeLinkFinset_of_tail_false w fun ρ hρ ↦ ?_)
      exact Function.update_of_ne
        (ne_of_gt (lt_of_lt_of_le (by decide : (0 : Fin 4) < 1) hρ)) _ _
  have c2 : condStepHol Uv (blockSite4D (Nf := Nf) w ζ2) 2 (η 2) = 1 := by
    cases η 2
    · rfl
    · refine htr_one _ (mem_treeLinkFinset_of_tail_false w fun ρ hρ ↦ ?_)
      have hr1 : ρ ≠ 1 := ne_of_gt (lt_of_lt_of_le (by decide : (1 : Fin 4) < 2) hρ)
      have hr0 : ρ ≠ 0 := ne_of_gt (lt_of_lt_of_le (by decide : (0 : Fin 4) < 2) hρ)
      dsimp [ζ2, ζ1, ζ0]
      rw [Function.update_of_ne hr1, Function.update_of_ne hr0]
  have c3 : condStepHol Uv (blockSite4D (Nf := Nf) w ζ3) 3 (η 3) = 1 := by
    cases η 3
    · rfl
    · refine htr_one _ (mem_treeLinkFinset_of_tail_false w fun ρ hρ ↦ ?_)
      have hr2 : ρ ≠ 2 := ne_of_gt (lt_of_lt_of_le (by decide : (2 : Fin 4) < 3) hρ)
      have hr1 : ρ ≠ 1 := ne_of_gt (lt_of_lt_of_le (by decide : (1 : Fin 4) < 3) hρ)
      have hr0 : ρ ≠ 0 := ne_of_gt (lt_of_lt_of_le (by decide : (0 : Fin 4) < 3) hρ)
      dsimp [ζ3, ζ2, ζ1, ζ0]
      rw [Function.update_of_ne hr2, Function.update_of_ne hr1, Function.update_of_ne hr0]
  rw [c0, c1, c2, c3]; group

private lemma fineBlock4D_shift_notMem_of_notMem_collar1_lbrc
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {y : Site4D Nf} (hy : fineBlock4D hNf y ∉ regCollarBlocks Nc 1 Λ) (ρ : Fin 4) :
    fineBlock4D hNf (shiftSite4D y ρ) ∉ Λ := by
  let q := (blockSiteEquiv hNf).symm y
  have hy_eq : y = blockSite4D (Nf := Nf) q.1 q.2 :=
    ((blockSiteEquiv hNf).apply_symm_apply y).symm
  have hq1 : fineBlock4D hNf y = q.1 := rfl
  rw [hy_eq]
  cases hξ : q.2 ρ
  · rw [shiftSite4D_blockSite4D_false_lbrc q.1 hξ, fineBlock4D_blockSite4D]
    intro hmem
    exact hy (subset_regCollarBlocks 1 Λ hmem)
  · rw [shiftSite4D_blockSite4D_true_lbrc hNf q.1 hξ, fineBlock4D_blockSite4D]
    intro hmem
    refine hy (Finset.mem_filter.mpr ⟨Finset.mem_univ q.1, shiftSite4D q.1 ρ, hmem, ?_⟩)
    exact siteInfDist_shiftSite4D_le_one q.1 ρ

private lemma wilsonAction4D_collar_midpoint_lbrc {d : ℕ}
    (H : Subgroup (unitaryGroup (Fin d) ℂ))
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_bg Up Um U0 : Link4D Nf → H)
    (Mf Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    {β r_sf_m r_plaq : ℝ} (hβ : 0 ≤ β) (hr_sf_m_nn : 0 ≤ r_sf_m) (hrplaq : 0 ≤ r_plaq)
    (hr_le : 120 * r_sf_m ≤ 1 / 1000000)
    (hplaq_collar : ∀ p : Plaquette4D Nf,
      fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
      frobNorm ((plaquetteHolonomy4D V_bg p).1.1 - 1) ≤ 2 * r_plaq)
    (hExt_eq : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ →
      Up e = V_bg e ∧ Um e = V_bg e ∧ U0 e = V_bg e ∧ Hf e = 0)
    (hMH_norm : ∀ e, frobNorm (Mf e) + frobNorm (Hf e) ≤ r_sf_m)
    (hHf_skew : ∀ e, (Hf e)ᴴ = -Hf e)
    (hUp_val : ∀ e,
      (Up e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) ∧
      ((Up e)⁻¹).1.1 = NormedSpace.exp (-(Mf e + Hf e)) * ((V_bg e)⁻¹).1.1)
    (hUm_val : ∀ e,
      (Um e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e) ∧
      ((Um e)⁻¹).1.1 = NormedSpace.exp (-(Mf e - Hf e)) * ((V_bg e)⁻¹).1.1)
    (hU0_val : ∀ e,
      (U0 e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e) ∧
      ((U0 e)⁻¹).1.1 = NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1) :
    let pl : H → ℝ := fun u ↦ (Matrix.trace u.1.1).re
    let V_u : Link4D Nf → unitaryGroup (Fin d) ℂ := fun e ↦ (V_bg e).1
    let r : ℝ := 120 * r_sf_m
    (-wilsonAction4D pl β U0) ≤
      ((-wilsonAction4D pl β Up) + (-wilsonAction4D pl β Um)) / 2 -
        (β / 2) * (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl_lbrc V_u Hf p) ^ 2) +
        96 * β * (285 * (d : ℝ) * r + 8 * r_plaq) *
          (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) := by
  intro pl V_u r
  have hr_nn : 0 ≤ r := mul_nonneg (by norm_num) hr_sf_m_nn
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hHf_le_r : ∀ e, frobNorm (Hf e) ≤ r_sf_m := fun e ↦ by
    have hm := hMH_norm e
    have hnn := frobNorm_nonneg (Mf e)
    linarith only [hm, hnn]
  obtain ⟨hsingle_fwd, hsingle_inv⟩ :=
    link_normMidTuple_fwd_inv_lbrc H V_bg Up Um U0 Mf Hf hr_sf_m_nn hr_le
      hMH_norm hHf_skew hUp_val hUm_val hU0_val
  have hplaq_pt : ∀ p : Plaquette4D Nf,
      (pl (plaquetteHolonomy4D Up p) + pl (plaquetteHolonomy4D Um p)) / 2 -
        pl (plaquetteHolonomy4D U0 p) ≤
      -(1 / 2 : ℝ) * frobNorm (covPlaqCurl_lbrc V_u Hf p) ^ 2 +
        4 * (285 * (d : ℝ) * r + 8 * r_plaq) *
          (frobNorm (Hf (p.1, p.2.1.1)) ^ 2 +
            frobNorm (Hf (shiftSite4D p.1 p.2.1.1, p.2.1.2)) ^ 2 +
            frobNorm (Hf (shiftSite4D p.1 p.2.1.2, p.2.1.1)) ^ 2 +
            frobNorm (Hf (p.1, p.2.1.2)) ^ 2) := fun p ↦ by
    set e1 : Link4D Nf := (p.1, p.2.1.1)
    set e2 : Link4D Nf := (shiftSite4D p.1 p.2.1.1, p.2.1.2)
    set e3 : Link4D Nf := (shiftSite4D p.1 p.2.1.2, p.2.1.1)
    set e4 : Link4D Nf := (p.1, p.2.1.2)
    by_cases hp_col : fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ
    · obtain ⟨Ep1, Em1, E01, hp1, hm1, h01, hnt1⟩ := hsingle_fwd 1 e1
      set P1 := (1 : unitaryGroup (Fin d) ℂ) * V_u e1
      obtain ⟨Ep2, Em2, E02, hp2, hm2, h02, hnt2⟩ := hsingle_fwd P1 e2
      set P2 := P1 * V_u e2
      obtain ⟨Ep3, Em3, E03, hp3, hm3, h03, hnt3⟩ := hsingle_inv P2 e3
      set P3 := P2 * (V_u e3)⁻¹
      obtain ⟨Ep4, Em4, E04, hp4, hm4, h04, hnt4⟩ := hsingle_inv P3 e4
      set P_bg : unitaryGroup (Fin d) ℂ := P3 * (V_u e4)⁻¹
      have hP_bg_eq : P_bg = (plaquetteHolonomy4D V_bg p).1 := by
        dsimp only [P_bg, P3, P2, P1, plaquetteHolonomy4D, V_u, e1, e2, e3, e4]
        rw [one_mul]; rfl
      have hB_sum : frobNorm (Hf e1) + frobNorm (Hf e2) +
          frobNorm (Hf e3) + frobNorm (Hf e4) ≤ r := by
        dsimp only [r]
        linarith only [hHf_le_r e1, hHf_le_r e2, hHf_le_r e3, hHf_le_r e4, hr_sf_m_nn]
      obtain ⟨h1234, _⟩ := four_factor_rails_midpointBounded_lbrc P_bg hr_nn
        (by dsimp only [r]; linarith only [hr_le]) hB_sum
        (by rw [hP_bg_eq]; exact hplaq_collar p hp_col)
        hnt1 hnt2 hnt3 hnt4
      have hprod_eq : ∀ (Uv : Link4D Nf → H) (E1v E2v E3v E4v : Matrix (Fin d) (Fin d) ℂ),
          (1 : unitaryGroup (Fin d) ℂ).1 * (Uv e1).1.1 = E1v * P1.1 →
          P1.1 * (Uv e2).1.1 = E2v * P2.1 →
          P2.1 * ((Uv e3)⁻¹).1.1 = E3v * P3.1 →
          P3.1 * ((Uv e4)⁻¹).1.1 = E4v * P_bg.1 →
          (plaquetteHolonomy4D Uv p).1.1 = ((E1v * E2v) * (E3v * E4v)) * P_bg.1 :=
        fun Uv E1v E2v E3v E4v g1 g2 g3 g4 ↦ by
          change (1 : Matrix (Fin d) (Fin d) ℂ) * (Uv e1).1.1 = E1v * P1.1 at g1
          rw [Matrix.one_mul] at g1
          change (((Uv e1).1.1 * (Uv e2).1.1) * ((Uv e3)⁻¹).1.1) * ((Uv e4)⁻¹).1.1 = _
          calc (((Uv e1).1.1 * (Uv e2).1.1) * ((Uv e3)⁻¹).1.1) * ((Uv e4)⁻¹).1.1
              = ((E1v * (P1.1 * (Uv e2).1.1)) * ((Uv e3)⁻¹).1.1) * ((Uv e4)⁻¹).1.1 := by
                  rw [g1, Matrix.mul_assoc E1v P1.1]
            _ = ((E1v * E2v) * (P2.1 * ((Uv e3)⁻¹).1.1)) * ((Uv e4)⁻¹).1.1 := by
                  rw [g2]; simp only [Matrix.mul_assoc]
            _ = ((E1v * E2v) * E3v) * (P3.1 * ((Uv e4)⁻¹).1.1) := by
                  rw [g3]; simp only [Matrix.mul_assoc]
            _ = ((E1v * E2v) * (E3v * E4v)) * P_bg.1 := by
                  rw [g4]; simp only [Matrix.mul_assoc]
      have htr := re_trace_of_normMidTuple_mul_near_one_lbrc P_bg
        (by linarith only [frobNorm_nonneg (Hf e1), frobNorm_nonneg (Hf e2),
          frobNorm_nonneg (Hf e3), frobNorm_nonneg (Hf e4)])
        hr_nn (by norm_num) (by dsimp only [r]; linarith only [hr_le])
        (by rw [hP_bg_eq]; exact hplaq_collar p hp_col) h1234
      rw [← hprod_eq Up _ _ _ _ hp1 hp2 hp3 hp4,
        ← hprod_eq Um _ _ _ _ hm1 hm2 hm3 hm4,
        ← hprod_eq U0 _ _ _ _ h01 h02 h03 h04] at htr
      set a1 := frobNorm (Hf e1)
      set a2 := frobNorm (Hf e2)
      set a3 := frobNorm (Hf e3)
      set a4 := frobNorm (Hf e4)
      have hcs4 : (a1 + a2 + a3 + a4) ^ 2 ≤ 4 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) := by
        nlinarith only [sq_nonneg (a1 - a2), sq_nonneg (a1 - a3), sq_nonneg (a1 - a4),
          sq_nonneg (a2 - a3), sq_nonneg (a2 - a4), sq_nonneg (a3 - a4)]
      have hc_nn : 0 ≤ 285 * (d : ℝ) * r + 2 * (2 + 2) * r_plaq :=
        add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd_nn) hr_nn)
          (mul_nonneg (by norm_num) hrplaq)
      have hm_cs := mul_le_mul_of_nonneg_left hcs4 hc_nn
      dsimp only [pl]
      change _ ≤ -(1 / 2 : ℝ) * frobNorm (covPlaqCurl_lbrc V_u Hf p) ^ 2 + _ at htr
      linarith only [htr, hm_cs]
    · have hp_out : fineBlock4D hNf p.1 ∉ Λ := fun hm ↦
        hp_col (subset_regCollarBlocks 1 Λ hm)
      obtain ⟨hp1, hm1, h01, hH1⟩ := hExt_eq e1 hp_out
      obtain ⟨hp2, hm2, h02, hH2⟩ :=
        hExt_eq e2 (fineBlock4D_shift_notMem_of_notMem_collar1_lbrc hNf Λ hp_col p.2.1.1)
      obtain ⟨hp3, hm3, h03, hH3⟩ :=
        hExt_eq e3 (fineBlock4D_shift_notMem_of_notMem_collar1_lbrc hNf Λ hp_col p.2.1.2)
      obtain ⟨hp4, hm4, h04, hH4⟩ := hExt_eq e4 hp_out
      have hpl_up : plaquetteHolonomy4D Up p = plaquetteHolonomy4D V_bg p := by
        unfold plaquetteHolonomy4D; dsimp only
        dsimp only [e1, e2, e3, e4] at hp1 hp2 hp3 hp4
        rw [hp1, hp2, hp3, hp4]
      have hpl_um : plaquetteHolonomy4D Um p = plaquetteHolonomy4D V_bg p := by
        unfold plaquetteHolonomy4D; dsimp only
        dsimp only [e1, e2, e3, e4] at hm1 hm2 hm3 hm4
        rw [hm1, hm2, hm3, hm4]
      have hpl_u0 : plaquetteHolonomy4D U0 p = plaquetteHolonomy4D V_bg p := by
        unfold plaquetteHolonomy4D; dsimp only
        dsimp only [e1, e2, e3, e4] at h01 h02 h03 h04
        rw [h01, h02, h03, h04]
      have hcurl0 : covPlaqCurl_lbrc V_u Hf p = 0 := by
        unfold covPlaqCurl_lbrc covOrientedCurl_lbrc
        dsimp only [e1, e2, e3, e4] at hH1 hH2 hH3 hH4
        simp [hH1, hH2, hH3, hH4]
      rw [hpl_up, hpl_um, hpl_u0, hcurl0, hH1, hH2, hH3, hH4, frobNorm_zero]
      linarith
  have hsum_pl := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ hplaq_pt p
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.mul_sum] at hsum_pl
  have h24 := sum_plaq_four_links_le_twentyFour_lbrc (fun e ↦ frobNorm (Hf e) ^ 2)
    (fun _ ↦ sq_nonneg _)
  have hc4_nn : 0 ≤ 4 * (285 * (d : ℝ) * r + 8 * r_plaq) :=
    mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd_nn) hr_nn)
        (mul_nonneg (by norm_num) hrplaq))
  have hm24 := mul_le_mul_of_nonneg_left h24 hc4_nn
  simp only [Finset.sum_add_distrib] at hm24
  have hm24_alg : 4 * (285 * (d : ℝ) * r + 8 * r_plaq) *
      (24 * ∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) =
      96 * (285 * (d : ℝ) * r + 8 * r_plaq) *
        (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) := by ring
  rw [hm24_alg] at hm24
  have hcomb : (∑ p : Plaquette4D Nf, pl (plaquetteHolonomy4D Up p) +
        ∑ p : Plaquette4D Nf, pl (plaquetteHolonomy4D Um p)) / 2 -
      ∑ p : Plaquette4D Nf, pl (plaquetteHolonomy4D U0 p) ≤
      -(1 / 2 : ℝ) * (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl_lbrc V_u Hf p) ^ 2) +
        96 * (285 * (d : ℝ) * r + 8 * r_plaq) *
          (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) := by linarith only [hsum_pl, hm24]
  have hmβ := mul_le_mul_of_nonneg_left hcomb hβ
  unfold wilsonAction4D
  linarith only [hmβ]

private lemma stapledLinkAct_active_midpoint_lbrc {d : ℕ}
    (H : Subgroup (unitaryGroup (Fin d) ℂ))
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_bg Up Um U0 : Link4D Nf → H) (VH : Link4D Nc → H)
    (Mf Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    {a r_sf_m r_align : ℝ} (ha_nn : 0 ≤ a) (hr_sf_m_nn : 0 ≤ r_sf_m) (hralign : 0 ≤ r_align)
    (hr_le : 120 * r_sf_m ≤ 1 / 1000000)
    (hV_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), V_bg e = 1)
    (hUp_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Up e = 1)
    (hUm_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Um e = 1)
    (hU0_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U0 e = 1)
    (halign_active : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
      ∀ (η : Fin 4 → Bool), η ∈ faceOffsets4D ℓ.2 →
      ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy V_bg ℓ η σ)⁻¹ * VH ℓ).1.1) - 1) ≤ 2 * r_align)
    (hExt_eq : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ →
      Up e = V_bg e ∧ Um e = V_bg e ∧ U0 e = V_bg e ∧ Hf e = 0)
    (hMH_norm : ∀ e, frobNorm (Mf e) + frobNorm (Hf e) ≤ r_sf_m)
    (hHf_skew : ∀ e, (Hf e)ᴴ = -Hf e)
    (hUp_val : ∀ e,
      (Up e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) ∧
      ((Up e)⁻¹).1.1 = NormedSpace.exp (-(Mf e + Hf e)) * ((V_bg e)⁻¹).1.1)
    (hUm_val : ∀ e,
      (Um e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e) ∧
      ((Um e)⁻¹).1.1 = NormedSpace.exp (-(Mf e - Hf e)) * ((V_bg e)⁻¹).1.1)
    (hU0_val : ∀ e,
      (U0 e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e) ∧
      ((U0 e)⁻¹).1.1 = NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1)
    (ℓ : Link4D Nc) :
    let pl : H → ℝ := fun u ↦ (Matrix.trace u.1.1).re
    let V_u : Link4D Nf → unitaryGroup (Fin d) ℂ := fun e ↦ (V_bg e).1
    let r : ℝ := 120 * r_sf_m
    (-stapledLinkAct pl a U0 ℓ (VH ℓ)) ≤
      ((-stapledLinkAct pl a Up ℓ (VH ℓ)) +
        (-stapledLinkAct pl a Um ℓ (VH ℓ))) / 2 -
      (a / 384) * (∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl_lbrc V_u Hf ℓ η) ^ 2) +
      100 * a * (1088 * (d : ℝ) * r + 12 * r_align) * (twoCellLinkRms_lbrc hNf Hf ℓ) ^ 2 := by
  intro pl V_u r
  have hr_nn : 0 ≤ r := mul_nonneg (by norm_num) hr_sf_m_nn
  by_cases hℓ_act : ℓ ∈ regActiveCoarseLinks Nc Λ
  · have hHf_le_r : ∀ e, frobNorm (Hf e) ≤ r_sf_m := fun e ↦ by
      have hm := hMH_norm e
      have hnn := frobNorm_nonneg (Mf e)
      linarith only [hm, hnn]
    obtain ⟨hsingle_fwd, hsingle_inv⟩ :=
      link_normMidTuple_fwd_inv_lbrc H V_bg Up Um U0 Mf Hf hr_sf_m_nn hr_le
        hMH_norm hHf_skew hUp_val hUm_val hU0_val
    set H_ℓ := twoCellLinkRms_lbrc hNf Hf ℓ
    have hH_nn : 0 ≤ H_ℓ := Real.sqrt_nonneg _
    have hcond_fwd_ℓ : ∀ (P : unitaryGroup (Fin d) ℂ)
        (y_s : Site4D Nf) (ν : Fin 4) (b : Bool),
        (b = true → frobNorm (Hf (y_s, ν)) ≤ H_ℓ) →
        ∃ Ep Em E0 K_s : Matrix (Fin d) (Fin d) ℂ,
          P.1 * ((condStepHol Up y_s ν b).1.1) = Ep * (P * condStepHol V_u y_s ν b).1 ∧
          P.1 * ((condStepHol Um y_s ν b).1.1) = Em * (P * condStepHol V_u y_s ν b).1 ∧
          P.1 * ((condStepHol U0 y_s ν b).1.1) = E0 * (P * condStepHol V_u y_s ν b).1 ∧
          NormMidTuple_lbrc r 2 22 94 0 H_ℓ Ep Em E0 K_s :=
      fun P y_s ν b hb_le ↦ by
        cases b
        · refine ⟨1, 1, 1, 0, ?_, ?_, ?_,
            normMidTuple_weaken_lbrc hr_nn (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) hH_nn
              (normMidTuple_one_lbrc (c0 := 2) (c1 := 22) (c2 := 94) (cz := 0)
                (mul_nonneg zero_le_two hr_nn))⟩ <;>
          · simp [condStepHol]
        · obtain ⟨Ep, Em, E0, hp, hm, h0, hnt⟩ := hsingle_fwd P (y_s, ν)
          exact ⟨Ep, Em, E0, _, hp, hm, h0,
            normMidTuple_weaken_lbrc hr_nn (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hb_le rfl) hnt⟩
    have hcond_inv_ℓ : ∀ (P : unitaryGroup (Fin d) ℂ)
        (y_s : Site4D Nf) (ν : Fin 4) (b : Bool),
        (b = true → frobNorm (Hf (y_s, ν)) ≤ H_ℓ) →
        ∃ Ep Em E0 K_s : Matrix (Fin d) (Fin d) ℂ,
          P.1 * (((condStepHol Up y_s ν b)⁻¹ : H).1.1) =
            Ep * (P * (condStepHol V_u y_s ν b)⁻¹).1 ∧
          P.1 * (((condStepHol Um y_s ν b)⁻¹ : H).1.1) =
            Em * (P * (condStepHol V_u y_s ν b)⁻¹).1 ∧
          P.1 * (((condStepHol U0 y_s ν b)⁻¹ : H).1.1) =
            E0 * (P * (condStepHol V_u y_s ν b)⁻¹).1 ∧
          NormMidTuple_lbrc r 2 22 94 0 H_ℓ Ep Em E0 K_s :=
      fun P y_s ν b hb_le ↦ by
        cases b
        · refine ⟨1, 1, 1, 0, ?_, ?_, ?_,
            normMidTuple_weaken_lbrc hr_nn (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) hH_nn
              (normMidTuple_one_lbrc (c0 := 2) (c1 := 22) (c2 := 94) (cz := 0)
                (mul_nonneg zero_le_two hr_nn))⟩ <;>
          · simp [condStepHol]
        · obtain ⟨Ep, Em, E0, hp, hm, h0, hnt⟩ := hsingle_inv P (y_s, ν)
          exact ⟨Ep, Em, E0, _, hp, hm, h0,
            normMidTuple_weaken_lbrc hr_nn (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hb_le rfl) hnt⟩
    have hH_z : ∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
        frobNorm (Hf (blockSite4D (Nf := Nf) ℓ.1 ξ, ν)) ≤ H_ℓ := fun ξ ν ↦ by
      dsimp only [H_ℓ, twoCellLinkRms_lbrc]
      apply Real.le_sqrt_of_sq_le
      exact le_add_of_le_of_nonneg
        (Finset.single_le_sum (f := fun e : Link4D Nf ↦ frobNorm (Hf e) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (mem_blockLinkFinset_lbrc hNf ℓ.1 ξ ν))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hH_z1 : ∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
        frobNorm (Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν)) ≤ H_ℓ :=
      fun ξ ν ↦ by
        dsimp only [H_ℓ, twoCellLinkRms_lbrc]
        apply Real.le_sqrt_of_sq_le
        exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.single_le_sum (f := fun e : Link4D Nf ↦ frobNorm (Hf e) ^ 2)
            (fun _ _ ↦ sq_nonneg _)
            (mem_blockLinkFinset_lbrc hNf (shiftSite4D ℓ.1 ℓ.2) ξ ν))
    have h10H_le_r : 10 * H_ℓ ≤ r := by
      have hcard_blk : ∀ w : Site4D Nc, (blockLinkFinset hNf w).card ≤ 64 := fun w ↦ by
        let f : (Fin 4 → Bool) × Fin 4 → Link4D Nf :=
          fun p ↦ (blockSite4D (Nf := Nf) w p.1, p.2)
        have hsub : blockLinkFinset hNf w ⊆ Finset.univ.image f := fun e he ↦ by
          have hw : ((blockSiteEquiv hNf).symm e.1).1 = w := (Finset.mem_filter.mp he).2
          refine Finset.mem_image.mpr ⟨(((blockSiteEquiv hNf).symm e.1).2, e.2),
            Finset.mem_univ _, ?_⟩
          apply Prod.ext
          · change blockSite4D (Nf := Nf) w ((blockSiteEquiv hNf).symm e.1).2 = e.1
            rw [← hw]; exact (blockSiteEquiv hNf).apply_symm_apply e.1
          · rfl
        have hc : Fintype.card ((Fin 4 → Bool) × Fin 4) = 64 := by decide
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [hc]))
      have hsum_w : ∀ w : Site4D Nc,
          (∑ e ∈ blockLinkFinset hNf w, frobNorm (Hf e) ^ 2) ≤ 64 * r_sf_m ^ 2 :=
        fun w ↦ by
        calc (∑ e ∈ blockLinkFinset hNf w, frobNorm (Hf e) ^ 2)
            ≤ ∑ _e ∈ blockLinkFinset hNf w, r_sf_m ^ 2 :=
              Finset.sum_le_sum fun e _ ↦ pow_le_pow_left₀ (frobNorm_nonneg _) (hHf_le_r e) 2
          _ = ((blockLinkFinset hNf w).card : ℝ) * r_sf_m ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 64 * r_sf_m ^ 2 :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_blk w) (sq_nonneg _)
      have hsq : (10 * H_ℓ) ^ 2 ≤ r ^ 2 := by
        rw [mul_pow]
        dsimp only [H_ℓ, twoCellLinkRms_lbrc]
        rw [Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
        dsimp only [r]
        nlinarith only [hsum_w ℓ.1, hsum_w (shiftSite4D ℓ.1 ℓ.2), sq_nonneg r_sf_m]
      exact (abs_le_of_sq_le_sq' hsq hr_nn).2
    have hpt_ησ : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        (pl ((stapledPathHolonomy Up ℓ η σ)⁻¹ * VH ℓ) +
            pl ((stapledPathHolonomy Um ℓ η σ)⁻¹ * VH ℓ)) / 2 -
          pl ((stapledPathHolonomy U0 ℓ η σ)⁻¹ * VH ℓ) ≤
        (if σ = 1 then -(1 / 2 : ℝ) * frobNorm (wire1Curl_lbrc V_u Hf ℓ η) ^ 2 else 0) +
          100 * (1088 * (d : ℝ) * r + 12 * r_align) * H_ℓ ^ 2 := fun η hη σ ↦ by
      have hημ : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
      have htr_eq : ∀ Uv : Link4D Nf → H,
          pl ((stapledPathHolonomy Uv ℓ η σ)⁻¹ * VH ℓ) =
            (Matrix.trace ((stapledPathHolonomy Uv ℓ η σ).1.1 *
              (((VH ℓ)⁻¹ : H).1.1))).re :=
        fun Uv ↦ re_trace_inv_mul_eq_mul_inv_lbrc (stapledPathHolonomy Uv ℓ η σ).1 (VH ℓ).1
      rw [htr_eq Up, htr_eq Um, htr_eq U0]
      set P_bg : unitaryGroup (Fin d) ℂ :=
        (stapledPathHolonomy V_bg ℓ η σ).1 * ((VH ℓ)⁻¹).1
      have hP_bg_norm : frobNorm (P_bg.1 - 1) ≤ 2 * r_align := by
        set W_u : unitaryGroup (Fin d) ℂ := (VH ℓ).1
        have hgrp : W_u⁻¹ * P_bg⁻¹ * (W_u⁻¹)⁻¹ =
            ((stapledPathHolonomy V_bg ℓ η σ)⁻¹ * VH ℓ).1 := by
          dsimp only [P_bg, W_u]
          simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
          group
        have hconj_id : (W_u⁻¹ : unitaryGroup (Fin d) ℂ).1 *
              (((P_bg⁻¹ : unitaryGroup (Fin d) ℂ).1) - 1) *
              (((W_u⁻¹)⁻¹ : unitaryGroup (Fin d) ℂ).1) =
            (((stapledPathHolonomy V_bg ℓ η σ)⁻¹ * VH ℓ).1.1) - 1 := by
          have hw1 : (W_u⁻¹ : unitaryGroup (Fin d) ℂ).1 *
              (((W_u⁻¹)⁻¹ : unitaryGroup (Fin d) ℂ).1) = 1 :=
            congrArg Subtype.val (mul_inv_cancel (W_u⁻¹))
          have hwm : (W_u⁻¹ : unitaryGroup (Fin d) ℂ).1 *
              (P_bg⁻¹ : unitaryGroup (Fin d) ℂ).1 *
              (((W_u⁻¹)⁻¹ : unitaryGroup (Fin d) ℂ).1) =
              (((stapledPathHolonomy V_bg ℓ η σ)⁻¹ * VH ℓ).1.1) := by
            rw [← hgrp]; rfl
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hwm, hw1]
        rw [← frobNorm_unitary_inv_sub_one_lbrc P_bg,
          ← frobNorm_unitary_conj_lbrc (W_u⁻¹)
            (((P_bg⁻¹ : unitaryGroup (Fin d) ℂ).1) - 1),
          hconj_id]
        exact halign_active ℓ hℓ_act η hη σ
      by_cases hσ1 : σ = 1
      · subst hσ1
        rw [ite_true_lbrc _ rfl]
        have hpath_up : stapledPathHolonomy Up ℓ η 1 =
            longTwoStep Up (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2 := by
          unfold stapledPathHolonomy
          rw [fwdTransPath_one_of_tree_one_lbrc hUp_tr1 ℓ.1 η,
            fwdTransPath_one_of_tree_one_lbrc hUp_tr1 (shiftSite4D ℓ.1 ℓ.2) η]; group
        have hpath_um : stapledPathHolonomy Um ℓ η 1 =
            longTwoStep Um (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2 := by
          unfold stapledPathHolonomy
          rw [fwdTransPath_one_of_tree_one_lbrc hUm_tr1 ℓ.1 η,
            fwdTransPath_one_of_tree_one_lbrc hUm_tr1 (shiftSite4D ℓ.1 ℓ.2) η]; group
        have hpath_u0 : stapledPathHolonomy U0 ℓ η 1 =
            longTwoStep U0 (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2 := by
          unfold stapledPathHolonomy
          rw [fwdTransPath_one_of_tree_one_lbrc hU0_tr1 ℓ.1 η,
            fwdTransPath_one_of_tree_one_lbrc hU0_tr1 (shiftSite4D ℓ.1 ℓ.2) η]; group
        have hpath_bg : stapledPathHolonomy V_bg ℓ η 1 =
            longTwoStep V_bg (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2 := by
          unfold stapledPathHolonomy
          rw [fwdTransPath_one_of_tree_one_lbrc hV_tr1 ℓ.1 η,
            fwdTransPath_one_of_tree_one_lbrc hV_tr1 (shiftSite4D ℓ.1 ℓ.2) η]; group
        rw [hpath_up, hpath_um, hpath_u0]
        set e_in : Link4D Nf := (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2)
        set e_ex : Link4D Nf := (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2)
        obtain ⟨Ep1, Em1, E01, hp1, hm1, h01, hnt1⟩ := hsingle_fwd 1 e_in
        set P1 := (1 : unitaryGroup (Fin d) ℂ) * V_u e_in
        obtain ⟨Ep2, Em2, E02, hp2, hm2, h02, hnt2⟩ := hsingle_fwd P1 e_ex
        have he_in_le : frobNorm (Hf e_in) ≤ H_ℓ := hH_z η ℓ.2
        have he_ex_le : frobNorm (Hf e_ex) ≤ H_ℓ := by
          dsimp only [e_ex]; rw [shiftSite4D_blockSite4D_false_lbrc ℓ.1 hημ]
          exact hH_z _ ℓ.2
        have h1w := normMidTuple_weaken_lbrc hr_nn (c0' := 2) (c1' := 22) (c2' := 94) (cz' := 0)
          le_rfl le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) he_in_le hnt1
        have h2w := normMidTuple_weaken_lbrc hr_nn (c0' := 2) (c1' := 22) (c2' := 94) (cz' := 0)
          le_rfl le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) he_ex_le hnt2
        have h12 := normMidTuple_mul_lbrc hr_nn (by dsimp only [r]; linarith only [hr_le])
          hH_nn hH_nn (by linarith only [h10H_le_r, hH_nn])
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by dsimp only [r]; linarith only [hr_le]) h1w h2w
        have h12w := normMidTuple_weaken_lbrc hr_nn (c0' := 162) (c1' := 210) (c2' := 1088)
          (cz' := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (B' := 10 * H_ℓ)
          (by linarith only [hH_nn]) h12
        have htr := re_trace_of_normMidTuple_mul_near_one_lbrc P_bg
          (mul_nonneg (by norm_num) hH_nn) hr_nn
          (by norm_num) (by dsimp only [r]; linarith only [hr_le]) hP_bg_norm h12w
        have hmul_eq : ∀ (Uv : Link4D Nf → H) (E1 E2 : Matrix (Fin d) (Fin d) ℂ),
            (1 : unitaryGroup (Fin d) ℂ).1 * (Uv e_in).1.1 = E1 * P1.1 →
            P1.1 * (Uv e_ex).1.1 = E2 * (P1 * V_u e_ex).1 →
            (longTwoStep Uv (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2).1.1 *
                (((VH ℓ)⁻¹ : H).1.1) = (E1 * E2) * P_bg.1 :=
          fun Uv E1 E2 g1 g2 ↦ by
            change (1 : Matrix (Fin d) (Fin d) ℂ) * _ = _ at g1
            rw [Matrix.one_mul] at g1
            change ((Uv e_in).1.1 * (Uv e_ex).1.1) * (((VH ℓ)⁻¹ : H).1.1) = _
            rw [g1, Matrix.mul_assoc E1 P1.1, g2]
            dsimp only [P_bg]; rw [hpath_bg]
            dsimp only [P1, V_u, longTwoStep, e_in, e_ex]
            rw [one_mul]; simp only [Matrix.mul_assoc]; rfl
        rw [← hmul_eq Up _ _ hp1 hp2, ← hmul_eq Um _ _ hm1 hm2,
          ← hmul_eq U0 _ _ h01 h02] at htr
        exact htr.trans_eq (by dsimp only [wire1Curl_lbrc, P1, e_in, e_ex]; ring)
      · rw [ite_false_lbrc _ hσ1, zero_add]
        let ζ0 : Fin 4 → Bool := fun _ ↦ false
        let ζ1 : Fin 4 → Bool := Function.update ζ0 (σ 0) (η (σ 0) || ζ0 (σ 0))
        let ζ2 : Fin 4 → Bool := Function.update ζ1 (σ 1) (η (σ 1) || ζ1 (σ 1))
        let ζ3 : Fin 4 → Bool := Function.update ζ2 (σ 2) (η (σ 2) || ζ2 (σ 2))
        have h1_ν : η (σ 1) = true → ζ1 (σ 1) = false := fun _ ↦ by
          have hne : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
          simp [ζ1, ζ0, hne]
        have h2_ν : η (σ 2) = true → ζ2 (σ 2) = false := fun _ ↦ by
          have hne21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
          have hne20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
          simp [ζ2, ζ1, ζ0, hne21, hne20]
        have hf4_fwd : ∀ (P : unitaryGroup (Fin d) ℂ),
            ∃ Ep Em E0 Kf : Matrix (Fin d) (Fin d) ℂ,
              P.1 * (fwdTransPath Up (dblSite4D (Nf := Nf) ℓ.1) η σ).1.1 =
                Ep * (P * (fwdTransPath V_bg (dblSite4D (Nf := Nf) ℓ.1) η σ).1).1 ∧
              P.1 * (fwdTransPath Um (dblSite4D (Nf := Nf) ℓ.1) η σ).1.1 =
                Em * (P * (fwdTransPath V_bg (dblSite4D (Nf := Nf) ℓ.1) η σ).1).1 ∧
              P.1 * (fwdTransPath U0 (dblSite4D (Nf := Nf) ℓ.1) η σ).1.1 =
                E0 * (P * (fwdTransPath V_bg (dblSite4D (Nf := Nf) ℓ.1) η σ).1).1 ∧
              NormMidTuple_lbrc r 18 48 285 2 (4 * H_ℓ) Ep Em E0 Kf := fun P ↦ by
          set y0 := dblSite4D (Nf := Nf) ℓ.1
          set y1 := condStepSite y0 (σ 0) (η (σ 0))
          set y2 := condStepSite y1 (σ 1) (η (σ 1))
          set y3 := condStepSite y2 (σ 2) (η (σ 2))
          have hy0 : y0 = blockSite4D (Nf := Nf) ℓ.1 ζ0 := (blockSite4D_zeroParity ℓ.1).symm
          have hy1 : y1 = blockSite4D (Nf := Nf) ℓ.1 ζ1 := by
            dsimp only [y1]; rw [hy0]
            exact condStepSite_blockSite4D_false_lbrc ℓ.1 _ (fun _ ↦ rfl)
          have hy2 : y2 = blockSite4D (Nf := Nf) ℓ.1 ζ2 := by
            dsimp only [y2]; rw [hy1]; exact condStepSite_blockSite4D_false_lbrc ℓ.1 _ h1_ν
          have hy3 : y3 = blockSite4D (Nf := Nf) ℓ.1 ζ3 := by
            dsimp only [y3]; rw [hy2]; exact condStepSite_blockSite4D_false_lbrc ℓ.1 _ h2_ν
          obtain ⟨Ep1, Em1, E01, K1, hp1, hm1, h01, hnt1⟩ :=
            hcond_fwd_ℓ P y0 (σ 0) (η (σ 0)) (fun _ ↦ by rw [hy0]; exact hH_z ζ0 _)
          set P1 := P * condStepHol V_u y0 (σ 0) (η (σ 0))
          obtain ⟨Ep2, Em2, E02, K2, hp2, hm2, h02, hnt2⟩ :=
            hcond_fwd_ℓ P1 y1 (σ 1) (η (σ 1)) (fun _ ↦ by rw [hy1]; exact hH_z ζ1 _)
          set P2 := P1 * condStepHol V_u y1 (σ 1) (η (σ 1))
          obtain ⟨Ep3, Em3, E03, K3, hp3, hm3, h03, hnt3⟩ :=
            hcond_fwd_ℓ P2 y2 (σ 2) (η (σ 2)) (fun _ ↦ by rw [hy2]; exact hH_z ζ2 _)
          set P3 := P2 * condStepHol V_u y2 (σ 2) (η (σ 2))
          obtain ⟨Ep4, Em4, E04, K4, hp4, hm4, h04, hnt4⟩ :=
            hcond_fwd_ℓ P3 y3 (σ 3) (η (σ 3)) (fun _ ↦ by rw [hy3]; exact hH_z ζ3 _)
          have h12 := normMidTuple_mul_lbrc hr_nn (by dsimp only [r]; linarith only [hr_le])
            hH_nn hH_nn (by linarith only [h10H_le_r, hH_nn])
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by dsimp only [r]; linarith only [hr_le]) hnt1 hnt2
          have h34 := normMidTuple_mul_lbrc hr_nn (by dsimp only [r]; linarith only [hr_le])
            hH_nn hH_nn (by linarith only [h10H_le_r, hH_nn])
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by dsimp only [r]; linarith only [hr_le]) hnt3 hnt4
          have h1234 := normMidTuple_mul_lbrc hr_nn (by dsimp only [r]; linarith only [hr_le])
            (add_nonneg hH_nn hH_nn) (add_nonneg hH_nn hH_nn)
            (by linarith only [h10H_le_r, hH_nn])
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by dsimp only [r]; linarith only [hr_le]) h12 h34
          have hmul_eq : ∀ (Uv : Link4D Nf → H) (E1 E2 E3 E4 : Matrix (Fin d) (Fin d) ℂ),
              P.1 * (condStepHol Uv y0 (σ 0) (η (σ 0))).1.1 = E1 * P1.1 →
              P1.1 * (condStepHol Uv y1 (σ 1) (η (σ 1))).1.1 = E2 * P2.1 →
              P2.1 * (condStepHol Uv y2 (σ 2) (η (σ 2))).1.1 = E3 * P3.1 →
              P3.1 * (condStepHol Uv y3 (σ 3) (η (σ 3))).1.1 =
                E4 * (P3 * condStepHol V_u y3 (σ 3) (η (σ 3))).1 →
              P.1 * (fwdTransPath Uv y0 η σ).1.1 =
                ((E1 * E2) * (E3 * E4)) * (P * (fwdTransPath V_bg y0 η σ).1).1 :=
            fun Uv E1 E2 E3 E4 g1 g2 g3 g4 ↦ by
              have hbg_u : (fwdTransPath V_bg y0 η σ).1 =
                  condStepHol V_u y0 (σ 0) (η (σ 0)) *
                    condStepHol V_u y1 (σ 1) (η (σ 1)) *
                    condStepHol V_u y2 (σ 2) (η (σ 2)) *
                    condStepHol V_u y3 (σ 3) (η (σ 3)) := by
                unfold fwdTransPath
                have hc : ∀ (ys : Site4D Nf) (ν : Fin 4) (b : Bool),
                    (condStepHol V_bg ys ν b).1 = condStepHol V_u ys ν b := fun ys ν b ↦ by
                  cases b <;> rfl
                change (condStepHol V_bg y0 (σ 0) (η (σ 0))).1 *
                  (condStepHol V_bg y1 (σ 1) (η (σ 1))).1 *
                  (condStepHol V_bg y2 (σ 2) (η (σ 2))).1 *
                  (condStepHol V_bg y3 (σ 3) (η (σ 3))).1 = _
                rw [hc, hc, hc, hc]
              rw [hbg_u]
              change P.1 * ((((condStepHol Uv y0 (σ 0) (η (σ 0))).1.1 *
                (condStepHol Uv y1 (σ 1) (η (σ 1))).1.1) *
                (condStepHol Uv y2 (σ 2) (η (σ 2))).1.1) *
                (condStepHol Uv y3 (σ 3) (η (σ 3))).1.1) = _
              calc P.1 * ((((condStepHol Uv y0 (σ 0) (η (σ 0))).1.1 *
                      (condStepHol Uv y1 (σ 1) (η (σ 1))).1.1) *
                      (condStepHol Uv y2 (σ 2) (η (σ 2))).1.1) *
                      (condStepHol Uv y3 (σ 3) (η (σ 3))).1.1)
                  = ((E1 * (P1.1 * (condStepHol Uv y1 (σ 1) (η (σ 1))).1.1)) *
                      (condStepHol Uv y2 (σ 2) (η (σ 2))).1.1) *
                      (condStepHol Uv y3 (σ 3) (η (σ 3))).1.1 := by
                      simp only [← Matrix.mul_assoc]; rw [g1]
                _ = ((E1 * E2) * (P2.1 * (condStepHol Uv y2 (σ 2) (η (σ 2))).1.1)) *
                      (condStepHol Uv y3 (σ 3) (η (σ 3))).1.1 := by
                      rw [g2]; simp only [Matrix.mul_assoc]
                _ = ((E1 * E2) * E3) * (P3.1 * (condStepHol Uv y3 (σ 3) (η (σ 3))).1.1) := by
                      rw [g3]; simp only [Matrix.mul_assoc]
                _ = _ := by
                      rw [g4]; dsimp only [P3, P2, P1]
                      simp only [Submonoid.coe_mul, Matrix.mul_assoc]
          exact ⟨(Ep1 * Ep2) * (Ep3 * Ep4), (Em1 * Em2) * (Em3 * Em4),
            (E01 * E02) * (E03 * E04), _,
            hmul_eq Up _ _ _ _ hp1 hp2 hp3 hp4,
            hmul_eq Um _ _ _ _ hm1 hm2 hm3 hm4,
            hmul_eq U0 _ _ _ _ h01 h02 h03 h04,
            normMidTuple_weaken_lbrc hr_nn (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by linarith only [hH_nn]) h1234⟩
        have hf4_inv : ∀ (P : unitaryGroup (Fin d) ℂ),
            ∃ Ep Em E0 Kf : Matrix (Fin d) (Fin d) ℂ,
              P.1 * (((fwdTransPath Up (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                η σ)⁻¹ : H).1.1) =
                Ep * (P * ((fwdTransPath V_bg (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                  η σ).1)⁻¹).1 ∧
              P.1 * (((fwdTransPath Um (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                η σ)⁻¹ : H).1.1) =
                Em * (P * ((fwdTransPath V_bg (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                  η σ).1)⁻¹).1 ∧
              P.1 * (((fwdTransPath U0 (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                η σ)⁻¹ : H).1.1) =
                E0 * (P * ((fwdTransPath V_bg (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                  η σ).1)⁻¹).1 ∧
              NormMidTuple_lbrc r 18 48 285 2 (4 * H_ℓ) Ep Em E0 Kf := fun P ↦ by
          set z0 := dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)
          set z1 := condStepSite z0 (σ 0) (η (σ 0))
          set z2 := condStepSite z1 (σ 1) (η (σ 1))
          set z3 := condStepSite z2 (σ 2) (η (σ 2))
          have hz0 : z0 = blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ζ0 :=
            (blockSite4D_zeroParity _).symm
          have hz1 : z1 = blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ζ1 := by
            dsimp only [z1]; rw [hz0]
            exact condStepSite_blockSite4D_false_lbrc _ _ (fun _ ↦ rfl)
          have hz2 : z2 = blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ζ2 := by
            dsimp only [z2]; rw [hz1]; exact condStepSite_blockSite4D_false_lbrc _ _ h1_ν
          have hz3 : z3 = blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ζ3 := by
            dsimp only [z3]; rw [hz2]; exact condStepSite_blockSite4D_false_lbrc _ _ h2_ν
          obtain ⟨Ep1, Em1, E01, K1, hp1, hm1, h01, hnt1⟩ :=
            hcond_inv_ℓ P z3 (σ 3) (η (σ 3)) (fun _ ↦ by rw [hz3]; exact hH_z1 ζ3 _)
          set P1 := P * (condStepHol V_u z3 (σ 3) (η (σ 3)))⁻¹
          obtain ⟨Ep2, Em2, E02, K2, hp2, hm2, h02, hnt2⟩ :=
            hcond_inv_ℓ P1 z2 (σ 2) (η (σ 2)) (fun _ ↦ by rw [hz2]; exact hH_z1 ζ2 _)
          set P2 := P1 * (condStepHol V_u z2 (σ 2) (η (σ 2)))⁻¹
          obtain ⟨Ep3, Em3, E03, K3, hp3, hm3, h03, hnt3⟩ :=
            hcond_inv_ℓ P2 z1 (σ 1) (η (σ 1)) (fun _ ↦ by rw [hz1]; exact hH_z1 ζ1 _)
          set P3 := P2 * (condStepHol V_u z1 (σ 1) (η (σ 1)))⁻¹
          obtain ⟨Ep4, Em4, E04, K4, hp4, hm4, h04, hnt4⟩ :=
            hcond_inv_ℓ P3 z0 (σ 0) (η (σ 0)) (fun _ ↦ by rw [hz0]; exact hH_z1 ζ0 _)
          have h12 := normMidTuple_mul_lbrc hr_nn (by dsimp only [r]; linarith only [hr_le])
            hH_nn hH_nn (by linarith only [h10H_le_r, hH_nn])
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by dsimp only [r]; linarith only [hr_le]) hnt1 hnt2
          have h34 := normMidTuple_mul_lbrc hr_nn (by dsimp only [r]; linarith only [hr_le])
            hH_nn hH_nn (by linarith only [h10H_le_r, hH_nn])
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by dsimp only [r]; linarith only [hr_le]) hnt3 hnt4
          have h1234 := normMidTuple_mul_lbrc hr_nn (by dsimp only [r]; linarith only [hr_le])
            (add_nonneg hH_nn hH_nn) (add_nonneg hH_nn hH_nn)
            (by linarith only [h10H_le_r, hH_nn])
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by dsimp only [r]; linarith only [hr_le]) h12 h34
          have hmul_eq : ∀ (Uv : Link4D Nf → H) (E1 E2 E3 E4 : Matrix (Fin d) (Fin d) ℂ),
              P.1 * (((condStepHol Uv z3 (σ 3) (η (σ 3)))⁻¹ : H).1.1) = E1 * P1.1 →
              P1.1 * (((condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹ : H).1.1) = E2 * P2.1 →
              P2.1 * (((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1) = E3 * P3.1 →
              P3.1 * (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1) =
                E4 * (P3 * (condStepHol V_u z0 (σ 0) (η (σ 0)))⁻¹).1 →
              P.1 * (((fwdTransPath Uv z0 η σ)⁻¹ : H).1.1) =
                ((E1 * E2) * (E3 * E4)) * (P * ((fwdTransPath V_bg z0 η σ).1)⁻¹).1 :=
            fun Uv E1 E2 E3 E4 g1 g2 g3 g4 ↦ by
              have hinv_uv : (fwdTransPath Uv z0 η σ)⁻¹ =
                  ((condStepHol Uv z3 (σ 3) (η (σ 3)))⁻¹ *
                    (condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹) *
                  ((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ *
                    (condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹) := by
                unfold fwdTransPath; dsimp only [z0, z1, z2, z3]; group
              have hinv_u : ((fwdTransPath V_bg z0 η σ).1)⁻¹ =
                  (condStepHol V_u z3 (σ 3) (η (σ 3)))⁻¹ *
                    (condStepHol V_u z2 (σ 2) (η (σ 2)))⁻¹ *
                    (condStepHol V_u z1 (σ 1) (η (σ 1)))⁻¹ *
                    (condStepHol V_u z0 (σ 0) (η (σ 0)))⁻¹ := by
                have hbg_u : (fwdTransPath V_bg z0 η σ).1 =
                    condStepHol V_u z0 (σ 0) (η (σ 0)) *
                      condStepHol V_u z1 (σ 1) (η (σ 1)) *
                      condStepHol V_u z2 (σ 2) (η (σ 2)) *
                      condStepHol V_u z3 (σ 3) (η (σ 3)) := by
                  unfold fwdTransPath
                  have hc : ∀ (ys : Site4D Nf) (ν : Fin 4) (b : Bool),
                      (condStepHol V_bg ys ν b).1 = condStepHol V_u ys ν b := fun ys ν b ↦ by
                    cases b <;> rfl
                  change (condStepHol V_bg z0 (σ 0) (η (σ 0))).1 *
                    (condStepHol V_bg z1 (σ 1) (η (σ 1))).1 *
                    (condStepHol V_bg z2 (σ 2) (η (σ 2))).1 *
                    (condStepHol V_bg z3 (σ 3) (η (σ 3))).1 = _
                  rw [hc, hc, hc, hc]
                rw [hbg_u]; group
              rw [hinv_uv, hinv_u]
              change P.1 * (((((condStepHol Uv z3 (σ 3) (η (σ 3)))⁻¹ : H).1.1) *
                (((condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹ : H).1.1)) *
                ((((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1) *
                  (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1))) = _
              calc P.1 * (((((condStepHol Uv z3 (σ 3) (η (σ 3)))⁻¹ : H).1.1) *
                      (((condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹ : H).1.1)) *
                      ((((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1) *
                        (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1)))
                  = (E1 * (P1.1 * (((condStepHol Uv z2 (σ 2) (η (σ 2)))⁻¹ : H).1.1))) *
                      ((((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1) *
                        (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1)) := by
                      simp only [← Matrix.mul_assoc]; rw [g1]
                _ = ((E1 * E2) *
                      (P2.1 * (((condStepHol Uv z1 (σ 1) (η (σ 1)))⁻¹ : H).1.1))) *
                      (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1) := by
                      rw [g2]; simp only [Matrix.mul_assoc]
                _ = (((E1 * E2) * E3) *
                      (P3.1 * (((condStepHol Uv z0 (σ 0) (η (σ 0)))⁻¹ : H).1.1))) := by
                      rw [g3]; simp only [Matrix.mul_assoc]
                _ = _ := by
                      rw [g4]; dsimp only [P3, P2, P1]
                      simp only [Submonoid.coe_mul, Matrix.mul_assoc]
          exact ⟨(Ep1 * Ep2) * (Ep3 * Ep4), (Em1 * Em2) * (Em3 * Em4),
            (E01 * E02) * (E03 * E04), _,
            hmul_eq Up _ _ _ _ hp1 hp2 hp3 hp4,
            hmul_eq Um _ _ _ _ hm1 hm2 hm3 hm4,
            hmul_eq U0 _ _ _ _ h01 h02 h03 h04,
            normMidTuple_weaken_lbrc hr_nn (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by linarith only [hH_nn]) h1234⟩
        obtain ⟨EpF, EmF, E0F, KF, hpF, hmF, h0F, hntF⟩ := hf4_fwd 1
        set PF := (1 : unitaryGroup (Fin d) ℂ) *
          (fwdTransPath V_bg (dblSite4D (Nf := Nf) ℓ.1) η σ).1
        set e_in : Link4D Nf := (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2)
        set e_ex : Link4D Nf := (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2)
        obtain ⟨Ep1, Em1, E01, hp1, hm1, h01, hnt1⟩ := hsingle_fwd PF e_in
        set P1 := PF * V_u e_in
        obtain ⟨Ep2, Em2, E02, hp2, hm2, h02, hnt2⟩ := hsingle_fwd P1 e_ex
        set PL := P1 * V_u e_ex
        obtain ⟨EpR, EmR, E0R, KR, hpR, hmR, h0R, hntR⟩ := hf4_inv PL
        have he_in_le : frobNorm (Hf e_in) ≤ H_ℓ := hH_z η ℓ.2
        have he_ex_le : frobNorm (Hf e_ex) ≤ H_ℓ := by
          dsimp only [e_ex]; rw [shiftSite4D_blockSite4D_false_lbrc ℓ.1 hημ]
          exact hH_z _ ℓ.2
        have h1w := normMidTuple_weaken_lbrc hr_nn (c0' := 2) (c1' := 22) (c2' := 94) (cz' := 0)
          le_rfl le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) he_in_le hnt1
        have h2w := normMidTuple_weaken_lbrc hr_nn (c0' := 2) (c1' := 22) (c2' := 94) (cz' := 0)
          le_rfl le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) he_ex_le hnt2
        have hL2 := normMidTuple_mul_lbrc hr_nn (by dsimp only [r]; linarith only [hr_le])
          hH_nn hH_nn (by linarith only [h10H_le_r, hH_nn])
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by dsimp only [r]; linarith only [hr_le]) h1w h2w
        have hLw := normMidTuple_weaken_lbrc hr_nn (c0' := 18) (c1' := 48) (c2' := 285) (cz' := 2)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) le_rfl hL2
        have hFL := normMidTuple_mul_lbrc hr_nn (by dsimp only [r]; linarith only [hr_le])
          (mul_nonneg (by norm_num) hH_nn) (add_nonneg hH_nn hH_nn)
          (by linarith only [h10H_le_r, hH_nn])
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by dsimp only [r]; linarith only [hr_le]) hntF hLw
        have hFLw := normMidTuple_weaken_lbrc hr_nn (c0' := 54) (c1' := 92) (c2' := 517) (cz' := 3)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) le_rfl hFL
        have hRw := normMidTuple_weaken_lbrc hr_nn (c0' := 54) (c1' := 92) (c2' := 517) (cz' := 3)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) le_rfl hntR
        have hFLR := normMidTuple_mul_lbrc hr_nn (by dsimp only [r]; linarith only [hr_le])
          (by linarith only [hH_nn]) (mul_nonneg (by norm_num) hH_nn)
          (by linarith only [h10H_le_r])
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by dsimp only [r]; linarith only [hr_le]) hFLw hRw
        have hFLRw := normMidTuple_weaken_lbrc hr_nn (c0' := 162) (c1' := 210) (c2' := 1088)
          (cz' := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (B' := 10 * H_ℓ)
          (by linarith only [hH_nn]) hFLR
        have htr := re_trace_of_normMidTuple_mul_near_one_lbrc P_bg
          (mul_nonneg (by norm_num) hH_nn) hr_nn
          (by norm_num) (by dsimp only [r]; linarith only [hr_le]) hP_bg_norm hFLRw
        have hmul_tot : ∀ (Uv : Link4D Nf → H)
            (EF E1 E2 ER : Matrix (Fin d) (Fin d) ℂ),
            (1 : unitaryGroup (Fin d) ℂ).1 *
              (fwdTransPath Uv (dblSite4D (Nf := Nf) ℓ.1) η σ).1.1 = EF * PF.1 →
            PF.1 * (Uv e_in).1.1 = E1 * P1.1 →
            P1.1 * (Uv e_ex).1.1 = E2 * PL.1 →
            PL.1 * (((fwdTransPath Uv (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
              η σ)⁻¹ : H).1.1) =
              ER * (PL * ((fwdTransPath V_bg (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                η σ).1)⁻¹).1 →
            (stapledPathHolonomy Uv ℓ η σ).1.1 * (((VH ℓ)⁻¹ : H).1.1) =
              ((EF * (E1 * E2)) * ER) * P_bg.1 :=
          fun Uv EF E1 E2 ER gF g1 g2 gR ↦ by
            change (1 : Matrix (Fin d) (Fin d) ℂ) * _ = _ at gF
            rw [Matrix.one_mul] at gF
            change (((fwdTransPath Uv (dblSite4D (Nf := Nf) ℓ.1) η σ).1.1 *
              ((Uv e_in).1.1 * (Uv e_ex).1.1)) *
              (((fwdTransPath Uv (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                η σ)⁻¹ : H).1.1)) * (((VH ℓ)⁻¹ : H).1.1) = _
            calc (((fwdTransPath Uv (dblSite4D (Nf := Nf) ℓ.1) η σ).1.1 *
                    ((Uv e_in).1.1 * (Uv e_ex).1.1)) *
                    (((fwdTransPath Uv (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                      η σ)⁻¹ : H).1.1)) * (((VH ℓ)⁻¹ : H).1.1)
                = ((EF * ((PF.1 * (Uv e_in).1.1) * (Uv e_ex).1.1)) *
                    (((fwdTransPath Uv (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                      η σ)⁻¹ : H).1.1)) * (((VH ℓ)⁻¹ : H).1.1) := by
                    rw [gF]; simp only [Matrix.mul_assoc]
              _ = ((EF * (E1 * E2)) *
                    (PL.1 * (((fwdTransPath Uv (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2))
                      η σ)⁻¹ : H).1.1))) * (((VH ℓ)⁻¹ : H).1.1) := by
                    rw [g1, Matrix.mul_assoc E1 P1.1, g2]; simp only [Matrix.mul_assoc]
              _ = _ := by
                    rw [gR]
                    dsimp only [P_bg, PL, P1, PF, V_u, e_in, e_ex]
                    unfold stapledPathHolonomy longTwoStep
                    simp only [one_mul, Subgroup.coe_mul, InvMemClass.coe_inv,
                      Submonoid.coe_mul, Matrix.mul_assoc]
        rw [← hmul_tot Up _ _ _ _ hpF hp1 hp2 hpR,
          ← hmul_tot Um _ _ _ _ hmF hm1 hm2 hmR,
          ← hmul_tot U0 _ _ _ _ h0F h01 h02 h0R] at htr
        have hCK_nn : 0 ≤ frobNorm ((KF + (((PF * V_u e_in).1 * Hf e_in *
            (((PF * V_u e_in)⁻¹ : unitaryGroup (Fin d) ℂ).1)) +
            ((P1 * V_u e_ex).1 * Hf e_ex *
              (((P1 * V_u e_ex)⁻¹ : unitaryGroup (Fin d) ℂ).1)))) + KR) ^ 2 := sq_nonneg _
        have hrew_tr : (1088 * (d : ℝ) * r + 2 * (4 + 2) * r_align) * (10 * H_ℓ) ^ 2 =
            100 * (1088 * (d : ℝ) * r + 12 * r_align) * H_ℓ ^ 2 := by ring
        rw [hrew_tr] at htr
        linarith only [htr, hCK_nn]
    have hcard_f : (faceOffsets4D ℓ.2).card = 8 := card_faceOffsets4D ℓ.2
    have hcard_p : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
    have hsum_192 : (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          ((pl ((stapledPathHolonomy Up ℓ η σ)⁻¹ * VH ℓ) +
            pl ((stapledPathHolonomy Um ℓ η σ)⁻¹ * VH ℓ)) / 2 -
            pl ((stapledPathHolonomy U0 ℓ η σ)⁻¹ * VH ℓ))) ≤
        -(1 / 2 : ℝ) *
            (∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl_lbrc V_u Hf ℓ η) ^ 2) +
          192 * (100 * (1088 * (d : ℝ) * r + 12 * r_align) * H_ℓ ^ 2) := by
      calc (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
              ((pl ((stapledPathHolonomy Up ℓ η σ)⁻¹ * VH ℓ) +
                pl ((stapledPathHolonomy Um ℓ η σ)⁻¹ * VH ℓ)) / 2 -
                pl ((stapledPathHolonomy U0 ℓ η σ)⁻¹ * VH ℓ)))
          ≤ ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
              ((if σ = 1 then
                  -(1 / 2 : ℝ) * frobNorm (wire1Curl_lbrc V_u Hf ℓ η) ^ 2
                else 0) +
                100 * (1088 * (d : ℝ) * r + 12 * r_align) * H_ℓ ^ 2) :=
            Finset.sum_le_sum fun η hη ↦ Finset.sum_le_sum fun σ _ ↦ hpt_ησ η hη σ
        _ = -(1 / 2 : ℝ) *
              (∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl_lbrc V_u Hf ℓ η) ^ 2) +
              192 * (100 * (1088 * (d : ℝ) * r + 12 * r_align) * H_ℓ ^ 2) := by
            simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
              ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, hcard_p, hcard_f,
              nsmul_eq_mul]
            ring
    have hm_a :=
      mul_le_mul_of_nonneg_left hsum_192 (div_nonneg ha_nn (by norm_num : (0 : ℝ) ≤ 192))
    simp only [stapledLinkAct_def]
    have hlhs_alg : (a / 192) * (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          ((pl ((stapledPathHolonomy Up ℓ η σ)⁻¹ * VH ℓ) +
            pl ((stapledPathHolonomy Um ℓ η σ)⁻¹ * VH ℓ)) / 2 -
            pl ((stapledPathHolonomy U0 ℓ η σ)⁻¹ * VH ℓ))) =
        ((a / 192) * (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            pl ((stapledPathHolonomy Up ℓ η σ)⁻¹ * VH ℓ)) +
          (a / 192) * (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            pl ((stapledPathHolonomy Um ℓ η σ)⁻¹ * VH ℓ))) / 2 -
        (a / 192) * (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          pl ((stapledPathHolonomy U0 ℓ η σ)⁻¹ * VH ℓ)) := by
      simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
      ring
    have hrhs_alg : (a / 192) *
        (-(1 / 2 : ℝ) *
            (∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl_lbrc V_u Hf ℓ η) ^ 2) +
          192 * (100 * (1088 * (d : ℝ) * r + 12 * r_align) * H_ℓ ^ 2)) =
        -(a / 384) * (∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl_lbrc V_u Hf ℓ η) ^ 2) +
          100 * a * (1088 * (d : ℝ) * r + 12 * r_align) * H_ℓ ^ 2 := by ring
    rw [hlhs_alg, hrhs_alg] at hm_a
    dsimp only [H_ℓ] at hm_a
    linarith only [hm_a]
  · have hnot : ¬ (ℓ.1 ∈ Λ ∨ shiftSite4D ℓ.1 ℓ.2 ∈ Λ) := fun hor ↦
      hℓ_act (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hor⟩)
    have hz_out : ℓ.1 ∉ Λ := fun h ↦ hnot (Or.inl h)
    have hz1_out : shiftSite4D ℓ.1 ℓ.2 ∉ Λ := fun h ↦ hnot (Or.inr h)
    have hcell_z : ∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
        Up (blockSite4D (Nf := Nf) ℓ.1 ξ, ν) = V_bg (blockSite4D (Nf := Nf) ℓ.1 ξ, ν) ∧
        Um (blockSite4D (Nf := Nf) ℓ.1 ξ, ν) = V_bg (blockSite4D (Nf := Nf) ℓ.1 ξ, ν) ∧
        U0 (blockSite4D (Nf := Nf) ℓ.1 ξ, ν) = V_bg (blockSite4D (Nf := Nf) ℓ.1 ξ, ν) ∧
        Hf (blockSite4D (Nf := Nf) ℓ.1 ξ, ν) = 0 := fun ξ ν ↦
      hExt_eq _ (by rw [fineBlock4D_blockSite4D]; exact hz_out)
    have hcell_z1 : ∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
        Up (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν) =
          V_bg (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν) ∧
        Um (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν) =
          V_bg (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν) ∧
        U0 (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν) =
          V_bg (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν) ∧
        Hf (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν) = 0 := fun ξ ν ↦
      hExt_eq _ (by rw [fineBlock4D_blockSite4D]; exact hz1_out)
    have hact_up : stapledLinkAct pl a Up ℓ (VH ℓ) = stapledLinkAct pl a V_bg ℓ (VH ℓ) := by
      simp only [stapledLinkAct_def]
      apply congrArg ((a / 192) * ·)
      refine Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [stapledPathHolonomy_congr_twoCells_lbrc ℓ (fun ξ ν ↦ (hcell_z ξ ν).1)
        (fun ξ ν ↦ (hcell_z1 ξ ν).1) hη σ]
    have hact_um : stapledLinkAct pl a Um ℓ (VH ℓ) = stapledLinkAct pl a V_bg ℓ (VH ℓ) := by
      simp only [stapledLinkAct_def]
      apply congrArg ((a / 192) * ·)
      refine Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [stapledPathHolonomy_congr_twoCells_lbrc ℓ (fun ξ ν ↦ (hcell_z ξ ν).2.1)
        (fun ξ ν ↦ (hcell_z1 ξ ν).2.1) hη σ]
    have hact_u0 : stapledLinkAct pl a U0 ℓ (VH ℓ) = stapledLinkAct pl a V_bg ℓ (VH ℓ) := by
      simp only [stapledLinkAct_def]
      apply congrArg ((a / 192) * ·)
      refine Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [stapledPathHolonomy_congr_twoCells_lbrc ℓ (fun ξ ν ↦ (hcell_z ξ ν).2.2.1)
        (fun ξ ν ↦ (hcell_z1 ξ ν).2.2.1) hη σ]
    have hwire0 : ∀ η ∈ faceOffsets4D ℓ.2,
        wire1Curl_lbrc V_u Hf ℓ η = 0 := fun η hη ↦ by
      have hημ : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
      unfold wire1Curl_lbrc; dsimp only
      rw [shiftSite4D_blockSite4D_false_lbrc ℓ.1 hημ, (hcell_z η ℓ.2).2.2.2,
        (hcell_z (Function.update η ℓ.2 true) ℓ.2).2.2.2]
      simp
    have hsum_w0 :
        (∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl_lbrc V_u Hf ℓ η) ^ 2) = 0 :=
      Finset.sum_eq_zero fun η hη ↦ by rw [hwire0 η hη, frobNorm_zero, zero_pow two_ne_zero]
    have hrem_nn : 0 ≤ 100 * a * (1088 * (d : ℝ) * r + 12 * r_align) *
        (twoCellLinkRms_lbrc hNf Hf ℓ) ^ 2 := by
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      positivity
    rw [hact_up, hact_um, hact_u0, hsum_w0]
    linarith

private lemma faceOffsets4D_sum_update_true_eq_lbrc
    (μ : Fin 4) (f : (Fin 4 → Bool) → ℝ) :
    (∑ ξ : Fin 4 → Bool, f ξ) =
      (∑ ξ : Fin 4 → Bool, if ξ μ = false then f ξ else 0) +
        ∑ η ∈ faceOffsets4D μ, f (Function.update η μ true) := by
  have hs_t : (∑ ξ : Fin 4 → Bool, if ξ μ = true then f ξ else 0) =
      ∑ η ∈ faceOffsets4D μ, f (Function.update η μ true) := by
    rw [← Finset.sum_filter]
    refine (Finset.sum_bij
      (fun (η : Fin 4 → Bool) _ ↦ Function.update η μ true)
      (fun η _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.update_self μ true η⟩)
      (fun η₁ h₁ η₂ h₂ heq ↦ by
        have h₁f : η₁ μ = false := (Finset.mem_filter.mp h₁).2
        have h₂f : η₂ μ = false := (Finset.mem_filter.mp h₂).2
        funext ρ
        by_cases h : ρ = μ
        · subst h; rw [h₁f, h₂f]
        · have hr := congrFun heq ρ
          simpa [h] using hr)
      (fun ξ hξ ↦ by
        have hξt : ξ μ = true := (Finset.mem_filter.mp hξ).2
        refine ⟨Function.update ξ μ false,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.update_self μ false ξ⟩, ?_⟩
        funext ρ
        by_cases h : ρ = μ
        · subst h; simp [hξt]
        · simp [h])
      (fun _ _ ↦ rfl)).symm
  rw [← hs_t, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  cases ξ μ <;> simp

private lemma exit_link_wire1_sq_le_lbrc {d : ℕ}
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_u : Link4D Nf → unitaryGroup (Fin d) ℂ)
    (Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (z : Site4D Nc) (μ : Fin 4) {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D μ) :
    frobNorm (Hf (blockSite4D (Nf := Nf) z (Function.update η μ true), μ)) ^ 2 ≤
      (3 / 2 : ℝ) * frobNorm (wire1Curl_lbrc V_u Hf (z, μ) η) ^ 2 +
        3 * frobNorm (Hf (blockSite4D (Nf := Nf) z η, μ)) ^ 2 := by
  have hημ : η μ = false := (Finset.mem_filter.mp hη).2
  set e_in : Link4D Nf := (blockSite4D (Nf := Nf) z η, μ)
  set e_ex : Link4D Nf := (blockSite4D (Nf := Nf) z (Function.update η μ true), μ)
  have hsh : shiftSite4D (blockSite4D (Nf := Nf) z η) μ =
      blockSite4D (Nf := Nf) z (Function.update η μ true) :=
    shiftSite4D_blockSite4D_false_lbrc z hημ
  set P1 := (1 : unitaryGroup (Fin d) ℂ) * V_u e_in
  set P2 := P1 * V_u e_ex
  have hwire_eq : wire1Curl_lbrc V_u Hf (z, μ) η =
      P1.1 * Hf e_in * ((P1⁻¹ : unitaryGroup (Fin d) ℂ).1) +
        P2.1 * Hf e_ex * ((P2⁻¹ : unitaryGroup (Fin d) ℂ).1) := by
    dsimp only [wire1Curl_lbrc, P1, P2, e_in, e_ex]; rw [hsh]
  have hn_ex : frobNorm (Hf e_ex) ≤
      frobNorm (wire1Curl_lbrc V_u Hf (z, μ) η) + frobNorm (Hf e_in) := by
    have h1 : frobNorm (Hf e_ex) =
        frobNorm (P2.1 * Hf e_ex * ((P2⁻¹ : unitaryGroup (Fin d) ℂ).1)) :=
      (frobNorm_unitary_conj_lbrc P2 (Hf e_ex)).symm
    have h2 : frobNorm (Hf e_in) =
        frobNorm (P1.1 * Hf e_in * ((P1⁻¹ : unitaryGroup (Fin d) ℂ).1)) :=
      (frobNorm_unitary_conj_lbrc P1 (Hf e_in)).symm
    have h3 : P2.1 * Hf e_ex * ((P2⁻¹ : unitaryGroup (Fin d) ℂ).1) =
        wire1Curl_lbrc V_u Hf (z, μ) η -
          P1.1 * Hf e_in * ((P1⁻¹ : unitaryGroup (Fin d) ℂ).1) := by
      rw [hwire_eq]; abel
    rw [h1, h2, h3]
    exact frobNorm_sub_le _ _
  have hsq := pow_le_pow_left₀ (frobNorm_nonneg _) hn_ex 2
  nlinarith only [hsq,
    sq_nonneg (frobNorm (wire1Curl_lbrc V_u Hf (z, μ) η) - 2 * frobNorm (Hf e_in))]

private lemma cell_nonTree_covPlaq_wire1_le_lbrc {d : ℕ}
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {V_u : Link4D Nf → unitaryGroup (Fin d) ℂ}
    {Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ}
    (hV_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), V_u e = 1)
    (hH_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Hf e = 0)
    (z : Site4D Nc) :
    (∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4,
        frobNorm (Hf (blockSite4D (Nf := Nf) z ξ, μ)) ^ 2) ≤
      896 * (∑ q ∈ blockPlaqFinset hNf z, frobNorm (covPlaqCurl_lbrc V_u Hf q) ^ 2) +
        (3 / 2 : ℝ) * (∑ μ : Fin 4, ∑ η ∈ faceOffsets4D μ,
          frobNorm (wire1Curl_lbrc V_u Hf (z, μ) η) ^ 2) := by
  let g : Fin 4 → (Fin 4 → Bool) → ℝ := fun μ ξ ↦
    frobNorm (Hf (blockSite4D (Nf := Nf) z ξ, μ)) ^ 2
  have hcomm_all : (∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4, g μ ξ) =
      ∑ μ : Fin 4, ∑ ξ : Fin 4 → Bool, g μ ξ := Finset.sum_comm
  have hcomm_in :
      (∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4, if ξ μ = false then g μ ξ else 0) =
        ∑ μ : Fin 4, ∑ ξ : Fin 4 → Bool, if ξ μ = false then g μ ξ else 0 :=
    Finset.sum_comm
  have hsplit : (∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4, g μ ξ) =
      (∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4, if ξ μ = false then g μ ξ else 0) +
        (∑ μ : Fin 4, ∑ η ∈ faceOffsets4D μ, g μ (Function.update η μ true)) := by
    rw [hcomm_all, hcomm_in, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ ↦ faceOffsets4D_sum_update_true_eq_lbrc μ (g μ)
  have hex_sum :
      (∑ μ : Fin 4, ∑ η ∈ faceOffsets4D μ, g μ (Function.update η μ true)) ≤
      (3 / 2 : ℝ) * (∑ μ : Fin 4, ∑ η ∈ faceOffsets4D μ,
          frobNorm (wire1Curl_lbrc V_u Hf (z, μ) η) ^ 2) +
        3 * (∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4, if ξ μ = false then g μ ξ else 0) := by
    have hle := Finset.sum_le_sum fun (μ : Fin 4) (_ : μ ∈ Finset.univ) ↦
      Finset.sum_le_sum fun η hη ↦ exit_link_wire1_sq_le_lbrc V_u Hf z μ hη
    have hfilt : (∑ μ : Fin 4, ∑ η ∈ faceOffsets4D μ, g μ η) =
        ∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4, if ξ μ = false then g μ ξ else 0 := by
      rw [hcomm_in]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      unfold faceOffsets4D; rw [Finset.sum_filter]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hle
    dsimp only [g] at hfilt ⊢
    rw [hfilt] at hle
    exact hle
  have hintra := intraNonTree_sum_sq_le_covPlaq_lbrc hNf hV_tree hH_tree z
  dsimp only [g] at hsplit hex_sum
  linarith only [hsplit, hex_sum, hintra]

private lemma nonTree_covPlaq_wire1_coercive_lbrc {d : ℕ}
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {V_u : Link4D Nf → unitaryGroup (Fin d) ℂ}
    {Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ}
    (hV_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), V_u e = 1)
    (hH_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Hf e = 0) :
    (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) ≤
      896 * (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl_lbrc V_u Hf p) ^ 2) +
        (3 / 2 : ℝ) * (∑ ℓ : Link4D Nc, ∑ η ∈ faceOffsets4D ℓ.2,
          frobNorm (wire1Curl_lbrc V_u Hf ℓ η) ^ 2) := by
  let linkBlkEqv : (Site4D Nc × (Fin 4 → Bool) × Fin 4) ≃ Link4D Nf :=
    { toFun := fun q ↦ (blockSite4D (Nf := Nf) q.1 q.2.1, q.2.2)
      invFun := fun e ↦
        (((blockSiteEquiv hNf).symm e.1).1, ((blockSiteEquiv hNf).symm e.1).2, e.2)
      left_inv := fun ⟨z, ξ, μ⟩ ↦ by
        have h : (blockSiteEquiv hNf) (z, ξ) = blockSite4D (Nf := Nf) z ξ := rfl
        simp [← h]
      right_inv := fun ⟨y_s, μ⟩ ↦ Prod.ext ((blockSiteEquiv hNf).right_inv y_s) rfl }
  have hlink_blk : (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) =
      ∑ z : Site4D Nc, ∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4,
        frobNorm (Hf (blockSite4D (Nf := Nf) z ξ, μ)) ^ 2 := by
    rw [← Equiv.sum_comp linkBlkEqv (fun e ↦ frobNorm (Hf e) ^ 2)]
    simp only [Fintype.sum_prod_type]; rfl
  have hplaq_blk : (∑ z : Site4D Nc,
        ∑ q ∈ blockPlaqFinset hNf z, frobNorm (covPlaqCurl_lbrc V_u Hf q) ^ 2) =
      ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl_lbrc V_u Hf p) ^ 2 := by
    unfold blockPlaqFinset
    exact Finset.sum_fiberwise_of_maps_to
      (g := fun p : Plaquette4D Nf ↦ ((blockSiteEquiv hNf).symm p.1).1)
      (fun _ _ ↦ Finset.mem_univ _) (fun p ↦ frobNorm (covPlaqCurl_lbrc V_u Hf p) ^ 2)
  rw [hlink_blk]
  have hsum_z := Finset.sum_le_sum fun (z : Site4D Nc) (_ : z ∈ Finset.univ) ↦
    cell_nonTree_covPlaq_wire1_le_lbrc hNf hV_tree hH_tree z
  refine hsum_z.trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hplaq_blk]
  congr 2
  exact (Fintype.sum_prod_type
    (fun ℓ : Site4D Nc × Fin 4 ↦
      ∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl_lbrc V_u Hf ℓ η) ^ 2)).symm

set_option maxHeartbeats 800000 in
-- Regional collar midpoint-convexity proof exceeds the default 200,000-heartbeat `whnf` limit
-- under `mathlibStandardSet` (same post-elaboration `whnf` pass as Root 844 `TSCM2`).
/-- **`LBRC2b` (`regStapledChartNegLogDensity_collar_midpoint_strong_convex`):**
    Localized **Root 844** curved single-block-step chart strong midpoint convexity on **any**
    coarse block region `Λ : Finset (Site4D Nc)` with **unchanged Root 844 constants**
    (`0 < a_ker ≤ 1 / (10 ^ 17 * d ^ 2)`, `10 ^ 12 * d`, `kappaStapledChart L a_ker β`):
    whenever the patched background `W_bg := patchNonTree hNf Λ W_bg_Λ W_out` satisfies
    `2 r_plaq`-smallness **only** on fine plaquettes in `regCollarBlocks Nc 1 Λ` and
    `2 r_align`-wire alignment **only** on coarse links `ℓ ∈ regActiveCoarseLinks Nc Λ`
    (allowing **arbitrary** vortices, monopoles, and antipodal plaquettes `U_p = -1` in `(W_out, V)`
    everywhere outside `regCollarBlocks Nc 1 Λ`!), `regStapledChartNegLogDensity` is
    `(kappaStapledChart L a_ker β)`-strongly midpoint-convex on `[-r_sf, r_sf]^{D_Λ}`. -/
theorem regStapledChartNegLogDensity_collar_midpoint_strong_convex
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (Λ : Finset (Site4D Nc))
        {a_ker β r_sf r_plaq r_align : ℝ}
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
        (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
        (V : Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 ≤ r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        (∀ p : Plaquette4D Nf,
          fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
          frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)) p).1.1 - 1) ≤
            2 * r_plaq) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
          ∀ (η : Fin 4 → Bool), η ∈ faceOffsets4D ℓ.2 →
          ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)) ℓ η σ)⁻¹ *
              carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        0 < kappaStapledChart L a_ker β ∧
        Continuous (regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg_Λ W_out V) ∧
        ∀ x_Λ y_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ,
          (∀ i, x_Λ i ∈ Set.Icc (-r_sf) r_sf) →
          (∀ i, y_Λ i ∈ Set.Icc (-r_sf) r_sf) →
          regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg_Λ W_out V
              (fun i ↦ (x_Λ i + y_Λ i) / 2) ≤
            (regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg_Λ W_out V x_Λ +
              regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg_Λ W_out V y_Λ) / 2 -
              (kappaStapledChart L a_ker β / 8) *
                ∑ i : Fin (regBlockFibreDim L hNf Λ), (x_Λ i - y_Λ i) ^ 2 := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := blockFibreLieDim L
  let d := L.repDim
  obtain ⟨r_jac, hr_jac_pos, hr_jac_le, hjac_conv⟩ :=
    negLog_haarExpJacobian_midpoint_convex L
  set r_0 : ℝ := min (r_jac / 2) (1 / 100)
  have hr_0_pos : 0 < r_0 := lt_min (half_pos hr_jac_pos) (by norm_num)
  have hr_0_lt_chart : r_0 < haarChartRadius H hCl :=
    lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le (half_lt_self hr_jac_pos) hr_jac_le)
  have hr_0_100 : r_0 ≤ 1 / 100 := min_le_right _ _
  refine ⟨r_0, hr_0_pos, hr_0_lt_chart, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf Λ a_ker β r_sf r_plaq r_align W_bg_Λ W_out V
    ha_pos ha_max hβ hrsf hrplaq hralign hrm_le hplaq_col halign_act hr_cap
  set K := Fintype.card (NonTreeLink4D Nc Nf)
  set D := blockFibreDim L Nc Nf
  set D_Λ := regBlockFibreDim L hNf Λ
  set a := a_ker * β
  set W_bg := patchNonTree hNf Λ W_bg_Λ W_out
  set V_bg := nonTreeBgToGroupField L W_bg
  obtain ⟨hemb_c, hemb_add, hemb_smul, hemb_box, hemb_norm, hemb_ext⟩ :=
    embedRegChartVec_laws L hNf Λ
  have ha_nn : 0 ≤ a := mul_nonneg ha_pos.le hβ
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast L.hrepDim
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hc_a_pos : 0 < sharpNonTreeCoercivityConst a_ker :=
    lt_min (by norm_num) (div_pos ha_pos (by norm_num))
  have ha_le1 : a_ker ≤ 1 / (4 * 10 ^ 17) := by
    have h1 : (4 : ℝ) * 10 ^ 17 ≤ 10 ^ 17 * (d : ℝ) ^ 2 := by nlinarith
    exact ha_max.trans (one_div_le_one_div_of_le (by norm_num) h1)
  have hc_a_eq : sharpNonTreeCoercivityConst a_ker = a_ker / 64 := by
    unfold sharpNonTreeCoercivityConst
    exact min_eq_right (by linarith)
  have hκ_pos : 0 < kappaStapledChart L a_ker β := by
    unfold kappaStapledChart
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (div_nonneg hβ (by norm_num)) hc_a_pos.le)
      (div_pos (killingRatio_pos L) (by norm_num))
  have hH_cont : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  have hslice_c : ∀ k : Fin K,
      Continuous (fun v : Fin D → ℝ ↦ WithLp.toLp 2 (coordBlockSlice v k)) :=
    fun k ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_apply _)
  have hgrp_c : Continuous (blockFibreGroupField L Nc Nf V_bg) := by
    refine continuous_pi fun e ↦ ?_
    unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_eq_left he]
      exact continuous_const.mul ((continuous_expEucl H hCl).comp
        (hslice_c (nonTreeIndexEquiv Nc Nf ⟨e, he⟩)))
    · simp_rw [dite_eq_right he]; exact continuous_const
  have hW_cont : Continuous (stapledChartNegLogDensity L Nc Nf a β W_bg V) := by
    unfold stapledChartNegLogDensity
    have hw_c : Continuous (fun v : Fin D → ℝ ↦
        -wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg v)) := by
      unfold wilsonAction4D
      exact (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
        hH_cont.comp ((continuous_plaquetteHolonomy4D H p).comp hgrp_c))).neg
    have hker_c : Continuous (fun v : Fin D → ℝ ↦
        Real.log (stapledBlockKer H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
          (blockFibreGroupField L Nc Nf V_bg v) (fun ℓ ↦ carrierOnto L (V ℓ)))) :=
      ((continuous_stapledBlockKer_left H (Nf := Nf) (Nc := Nc) hH_cont a
        (fun ℓ ↦ carrierOnto L (V ℓ))).comp hgrp_c).log
        (fun _ ↦ (stapledBlockKer_pos H hH_cont a _ _).ne')
    have hjac_c : Continuous (fun v : Fin D → ℝ ↦
        ∑ k : Fin K, Real.log (max ((1 / 2 : ℝ) ^ m)
          (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice v k)))))) :=
      continuous_finsetSum _ fun k _ ↦
        (continuous_const.max ((continuous_jacEucl H hCl).comp (hslice_c k))).log
          (fun _ ↦ (lt_of_lt_of_le (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) m)
            (le_max_left _ _)).ne')
    exact (hw_c.sub hker_c).sub hjac_c
  have hWreg_cont : Continuous (regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V) :=
    hW_cont.comp hemb_c
  refine ⟨hκ_pos, hWreg_cont, fun x_Λ y_Λ hx_Λ hy_Λ ↦ ?_⟩
  set x : Fin D → ℝ := embedRegChartVec L hNf Λ x_Λ
  set y : Fin D → ℝ := embedRegChartVec L hNf Λ y_Λ
  let mid_Λ : Fin D_Λ → ℝ := fun i ↦ (x_Λ i + y_Λ i) / 2
  let mid : Fin D → ℝ := fun i ↦ (x i + y i) / 2
  have hmid_eq : embedRegChartVec L hNf Λ mid_Λ = mid := by
    have h1 : mid_Λ = (1 / 2 : ℝ) • (x_Λ + y_Λ) := by funext i; dsimp [mid_Λ]; ring
    rw [h1, hemb_smul, hemb_add]
    funext i; dsimp [mid, x, y]; ring
  have hsub_eq_emb : x - y = embedRegChartVec L hNf Λ (x_Λ - y_Λ) := by
    have h1 : x_Λ - y_Λ = x_Λ + (-1 : ℝ) • y_Λ := by funext i; simp [sub_eq_add_neg]
    rw [h1, hemb_add, hemb_smul]
    funext i; dsimp [x, y]; ring
  have hdiff_norm_eq : (∑ i : Fin D, (x i - y i) ^ 2) =
      ∑ i : Fin D_Λ, (x_Λ i - y_Λ i) ^ 2 := by
    change (∑ i : Fin D, ((x - y) i) ^ 2) = ∑ i : Fin D_Λ, ((x_Λ - y_Λ) i) ^ 2
    rw [hsub_eq_emb, hemb_norm]
  have hx : ∀ i : Fin D, x i ∈ Set.Icc (-r_sf) r_sf := hemb_box hrsf x_Λ hx_Λ
  have hy : ∀ i : Fin D, y i ∈ Set.Icc (-r_sf) r_sf := hemb_box hrsf y_Λ hy_Λ
  have hmid_in : ∀ i, mid i ∈ Set.Icc (-r_sf) r_sf := fun i ↦
    ⟨by dsimp only [mid]; linarith [(hx i).1, (hy i).1],
     by dsimp only [mid]; linarith [(hx i).2, (hy i).2]⟩
  unfold regStapledChartNegLogDensity
  change stapledChartNegLogDensity L Nc Nf a β W_bg V (embedRegChartVec L hNf Λ mid_Λ) ≤
    (stapledChartNegLogDensity L Nc Nf a β W_bg V x +
      stapledChartNegLogDensity L Nc Nf a β W_bg V y) / 2 -
      (kappaStapledChart L a_ker β / 8) * ∑ i : Fin D_Λ, (x_Λ i - y_Λ i) ^ 2
  rw [hmid_eq, ← hdiff_norm_eq]
  have hslice_norm : ∀ {v : Fin D → ℝ}, (∀ i, v i ∈ Set.Icc (-r_sf) r_sf) →
      ∀ k : Fin K, ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ≤ Real.sqrt (m : ℝ) * r_sf :=
    fun {v} hv k ↦ by
      have hsq : ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ^ 2 ≤
          (Real.sqrt (m : ℝ) * r_sf) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
        calc ∑ i : Fin m, (coordBlockSlice v k i) ^ 2
            = ∑ i : Fin m, |coordBlockSlice v k i| ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
          _ ≤ ∑ _i : Fin m, r_sf ^ 2 :=
              Finset.sum_le_sum fun i _ ↦
                pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hv _)) 2
          _ = (m : ℝ) * r_sf ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) hrsf)).2
  set VH : Link4D Nc → H := fun ℓ ↦ carrierOnto L (V ℓ)
  have hW_expand : ∀ {v : Fin D → ℝ}, (∀ i, v i ∈ Set.Icc (-r_sf) r_sf) →
      stapledChartNegLogDensity L Nc Nf a β W_bg V v =
        (-wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg v)) +
          (∑ ℓ : Link4D Nc,
            (-stapledLinkAct (matrixPlaq L) a (blockFibreGroupField L Nc Nf V_bg v) ℓ (VH ℓ) +
              Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
                (blockFibreGroupField L Nc Nf V_bg v) ℓ))) +
          (∑ k : Fin K, (-Real.log (haarExpJacobian
            (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice v k)))))) :=
    fun {v} hv ↦ by
      unfold stapledChartNegLogDensity
      dsimp only
      have hlog_ker : Real.log (stapledBlockKer H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
            (blockFibreGroupField L Nc Nf V_bg v) VH) =
          ∑ ℓ : Link4D Nc,
            (stapledLinkAct (matrixPlaq L) a (blockFibreGroupField L Nc Nf V_bg v) ℓ (VH ℓ) -
              Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
                (blockFibreGroupField L Nc Nf V_bg v) ℓ)) := by
        unfold stapledBlockKer
        rw [Real.log_prod (fun ℓ _ ↦ (stapledLinkKer_pos H hH_cont a _ ℓ _).ne')]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        unfold stapledLinkKer
        rw [Real.log_div (Real.exp_pos _).ne' (stapledLinkNorm_pos H hH_cont a _ ℓ).ne',
          Real.log_exp]
      have hjac_eq : (∑ k : Fin K, Real.log (max ((1 / 2 : ℝ) ^ m)
            (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice v k)))))) =
          ∑ k : Fin K, Real.log (haarExpJacobian
            (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice v k)))) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hn : frobNorm (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice v k))).1 ≤
            1 / 10 := by
          rw [frobNorm_chartToLie]
          exact (hslice_norm hv k).trans (hrm_le.trans (by linarith only [hr_0_100]))
        rw [max_eq_right (inv_two_pow_le_haarExpJacobian hn)]
      rw [hlog_ker, hjac_eq, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
        Finset.sum_add_distrib, Finset.sum_neg_distrib]
      ring
  rw [hW_expand hmid_in, hW_expand hx, hW_expand hy]
  obtain ⟨hf_add, hf_smul, hf_skew, hf_tree, hf_parseval⟩ := blockFibreFields_basic_lbrc L Nc Nf
  have hjac_sum : (∑ k : Fin K,
        (-Real.log (haarExpJacobian (chartToLie H hCl
          (WithLp.toLp 2 (coordBlockSlice mid k)))))) ≤
      ((∑ k : Fin K, (-Real.log (haarExpJacobian (chartToLie H hCl
          (WithLp.toLp 2 (coordBlockSlice x k)))))) +
        (∑ k : Fin K, (-Real.log (haarExpJacobian (chartToLie H hCl
          (WithLp.toLp 2 (coordBlockSlice y k))))))) / 2 -
      (killingRatio L / 384) * ∑ i : Fin D, (x i - y i) ^ 2 := by
    have hm_pos : 0 < m := by
      have h3 : 3 ≤ Module.finrank ℝ (lieTangent H hCl) := three_le_finrank_lieTangent L
      change 0 < Module.finrank ℝ (lieTangent H hCl); omega
    let pairEqv : Fin K × Fin m ≃ Fin D :=
      { toFun := fun p ↦ ⟨p.1.1 * m + p.2.1, by
          have hk : p.1.1 + 1 ≤ K := p.1.2
          have hj : p.2.1 < m := p.2.2
          have hmul : (p.1.1 + 1) * m ≤ K * m := Nat.mul_le_mul_right m hk
          change p.1.1 * m + p.2.1 < K * m; nlinarith⟩
        invFun := fun idx ↦
          (⟨idx.1 / m, (Nat.div_lt_iff_lt_mul hm_pos).mpr idx.2⟩,
           ⟨idx.1 % m, Nat.mod_lt idx.1 hm_pos⟩)
        left_inv := fun ⟨k, j⟩ ↦ by
          apply Prod.ext <;> apply Fin.ext <;> dsimp only
          · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos,
              Nat.div_eq_of_lt j.2, Nat.zero_add]
          · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
        right_inv := fun idx ↦ by
          apply Fin.ext; dsimp only
          rw [Nat.mul_comm (idx.1 / m) m, Nat.div_add_mod] }
    have hpar : (∑ i : Fin D, (x i - y i) ^ 2) =
        ∑ k : Fin K, ‖WithLp.toLp 2 (coordBlockSlice (x - y) k)‖ ^ 2 := by
      have hpt : ∀ k : Fin K, ‖WithLp.toLp 2 (coordBlockSlice (x - y) k)‖ ^ 2 =
          ∑ j : Fin m, (coordBlockSlice (x - y) k j) ^ 2 :=
        fun k ↦ EuclideanSpace.real_norm_sq_eq _
      simp_rw [hpt, ← Fintype.sum_prod_type']
      exact (Equiv.sum_comp pairEqv (fun i : Fin D ↦ ((x - y) i) ^ 2)).symm
    have hdiff_le : (∑ k : Fin K,
          (-Real.log (haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice mid k)))))) -
        ((∑ k : Fin K, (-Real.log (haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice x k)))))) +
          (∑ k : Fin K, (-Real.log (haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice y k))))))) / 2 ≤
        -(killingRatio L / 384) * ∑ i : Fin D, (x i - y i) ^ 2 := by
      rw [hpar, ← Finset.sum_add_distrib, Finset.sum_div,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      set xk : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (coordBlockSlice x k)
      set yk : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (coordBlockSlice y k)
      have hmid_k : WithLp.toLp 2 (coordBlockSlice mid k) = (1 / 2 : ℝ) • (xk + yk) := by
        ext j; dsimp [mid, xk, yk, coordBlockSlice]; ring
      have hsub_k : WithLp.toLp 2 (coordBlockSlice (x - y) k) = xk - yk := by ext j; rfl
      rw [hmid_k, hsub_k]
      have hjk := hjac_conv xk yk
        ((hslice_norm hx k).trans (hrm_le.trans
          ((min_le_left _ _).trans (half_le_self hr_jac_pos.le))))
        ((hslice_norm hy k).trans (hrm_le.trans
          ((min_le_left _ _).trans (half_le_self hr_jac_pos.le))))
      linarith
    linarith
  set V_u : Link4D Nf → unitaryGroup (Fin d) ℂ := fun e ↦ (V_bg e).1
  set Up := blockFibreGroupField L Nc Nf V_bg x
  set Um := blockFibreGroupField L Nc Nf V_bg y
  set U0 := blockFibreGroupField L Nc Nf V_bg mid
  set Mf := blockFibreLieField L Nc Nf mid
  set Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ :=
    fun e ↦ (1 / 2 : ℝ) • blockFibreLieField L Nc Nf (x - y) e
  have hExt_eq : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ →
      Up e = V_bg e ∧ Um e = V_bg e ∧ U0 e = V_bg e ∧ Hf e = 0 := fun e hout ↦ by
    have hpx := (hemb_ext V_bg x_Λ e hout).2
    have hpy := (hemb_ext V_bg y_Λ e hout).2
    have hp0 : U0 e = V_bg e := by
      dsimp only [U0]; rw [← hmid_eq]; exact (hemb_ext V_bg mid_Λ e hout).2
    have hH0 : Hf e = 0 := by
      dsimp only [Hf]; rw [hsub_eq_emb, (hemb_ext V_bg (x_Λ - y_Λ) e hout).1, smul_zero]
    exact ⟨hpx, hpy, hp0, hH0⟩
  have hHf_parseval : (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) =
      (1 / 4 : ℝ) * ∑ i : Fin D, (x i - y i) ^ 2 := by
    have hpt : ∀ e : Link4D Nf, frobNorm (Hf e) ^ 2 =
        (1 / 4 : ℝ) * frobNorm (blockFibreLieField L Nc Nf (x - y) e) ^ 2 := fun e ↦ by
      dsimp only [Hf]
      rw [frobNorm_smul_real_lbrc, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
    simp_rw [hpt, ← Finset.mul_sum]
    rw [hf_parseval (x - y)]
    rfl
  set r_sf_m : ℝ := 2 * Real.sqrt (m : ℝ) * r_sf
  set r : ℝ := 120 * r_sf_m
  set ρ : ℝ := 240000 * Real.sqrt (m : ℝ) * r_sf + 10 * r_plaq
  have hr_sf_m_nn : 0 ≤ r_sf_m :=
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hrsf
  have hr_nn : 0 ≤ r := mul_nonneg (by norm_num) hr_sf_m_nn
  have hρ_eq : ρ = 1000 * r + 10 * r_plaq := by dsimp only [ρ, r, r_sf_m]; ring
  have hc_a_small : sharpNonTreeCoercivityConst a_ker ≤ 1 / (2 * 10 ^ 19) := by
    rw [hc_a_eq]; linarith only [ha_le1]
  have hcap_sum : r_sf_m + r_plaq + r_align ≤
      sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (d : ℝ)) := hr_cap
  have hd_cap : sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (d : ℝ)) ≤
      sharpNonTreeCoercivityConst a_ker / (2 * 10 ^ 12) :=
    div_le_div_of_nonneg_left hc_a_pos.le (by norm_num) (by linarith only [hd_ge2])
  have hρ_small : ρ ≤ 1 / 1000 := by
    have h1 : ρ ≤ 120000 * (r_sf_m + r_plaq + r_align) := by
      dsimp only [ρ, r_sf_m]; linarith only [hr_sf_m_nn, hrplaq, hralign]
    have h2 := (hcap_sum.trans hd_cap).trans
      (div_le_div_of_nonneg_right hc_a_small (by norm_num))
    linarith only [h1, h2]
  have hr_le : r ≤ 1 / 1000000 := by linarith only [hρ_eq, hρ_small, hrplaq]
  have hV_tr1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), V_bg e = 1 := fun e he ↦
    extendTreeOne_mem_tree_lbrc _ he
  have hV_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), V_u e = 1 := fun e he ↦ by
    dsimp only [V_u]; rw [hV_tr1 e he]; rfl
  have hUv_tree : ∀ (v : Fin D → ℝ), ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf),
      blockFibreGroupField L Nc Nf V_bg v e = 1 := fun v e he ↦ by
    unfold blockFibreGroupField blockFibreEuclField
    rw [hV_tr1 e he, extendTreeZero_mem_tree _ he, expEucl_zero, one_mul]
  have hH_tree : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Hf e = 0 := fun e he ↦ by
    dsimp only [Hf]; rw [hf_tree (x - y) e he, smul_zero]
  have hXp : ∀ e, blockFibreLieField L Nc Nf x e = Mf e + Hf e := fun e ↦ by
    dsimp only [Mf, Hf]
    have h1 : mid + (1 / 2 : ℝ) • (x - y) = x := by funext i; dsimp [mid]; ring
    rw [← hf_smul, ← hf_add, h1]
  have hXm : ∀ e, blockFibreLieField L Nc Nf y e = Mf e - Hf e := fun e ↦ by
    dsimp only [Mf, Hf]
    have h1 : mid + (-(1 / 2 : ℝ)) • (x - y) = y := by funext i; dsimp [mid]; ring
    have h2 : Mf e - (1 / 2 : ℝ) • blockFibreLieField L Nc Nf (x - y) e =
        blockFibreLieField L Nc Nf (mid + (-(1 / 2 : ℝ)) • (x - y)) e := by
      rw [hf_add, hf_smul, neg_smul]; abel
    rw [h2, h1]
  have hMH_norm : ∀ e, frobNorm (Mf e) + frobNorm (Hf e) ≤ r_sf_m := fun e ↦ by
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · unfold Mf Hf blockFibreLieField blockFibreEuclField extendTreeZero nonTreeVecToEucl
      rw [dite_eq_left he, dite_eq_left he]
      set k := nonTreeIndexEquiv Nc Nf ⟨e, he⟩
      rw [frobNorm_smul_real_lbrc, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        frobNorm_chartToLie, frobNorm_chartToLie]
      have hm_n := hslice_norm hmid_in k
      have hsub_k : WithLp.toLp 2 (coordBlockSlice (x - y) k) =
          WithLp.toLp 2 (coordBlockSlice x k) - WithLp.toLp 2 (coordBlockSlice y k) := by
        ext j; rfl
      rw [hsub_k]
      have hd_n := (norm_sub_le _ _).trans (add_le_add (hslice_norm hx k) (hslice_norm hy k))
      dsimp only [r_sf_m]; linarith only [hm_n, hd_n]
    · have hMf0 : Mf e = 0 := hf_tree mid e (not_not.mp he)
      have hHf0 : Hf e = 0 := hH_tree e (not_not.mp he)
      rw [hMf0, hHf0, frobNorm_zero, add_zero]
      exact hr_sf_m_nn
  have hHf_skew : ∀ e, (Hf e)ᴴ = -Hf e := fun e ↦ by
    dsimp only [Hf]
    rw [Matrix.conjTranspose_smul, star_trivial, hf_skew, smul_neg]
  have hlink_val : ∀ (v : Fin D → ℝ) (e : Link4D Nf),
      (blockFibreGroupField L Nc Nf V_bg v e).1.1 =
        (V_bg e).1.1 * NormedSpace.exp (blockFibreLieField L Nc Nf v e) ∧
      (((blockFibreGroupField L Nc Nf V_bg v e)⁻¹).1.1) =
        NormedSpace.exp (-blockFibreLieField L Nc Nf v e) * ((V_bg e)⁻¹).1.1 :=
    fun v e ↦ by
      refine ⟨rfl, ?_⟩
      have hinv_g : (blockFibreGroupField L Nc Nf V_bg v e)⁻¹ =
          (expEucl H hCl (blockFibreEuclField L Nc Nf v e))⁻¹ * (V_bg e)⁻¹ := by
        unfold blockFibreGroupField; exact mul_inv_rev _ _
      rw [hinv_g, ← expEucl_neg H hCl]
      change NormedSpace.exp (chartToLie H hCl (-blockFibreEuclField L Nc Nf v e)).1 *
        ((V_bg e)⁻¹).1.1 = _
      rw [map_neg]; rfl
  have hUp_val : ∀ e,
      (Up e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) ∧
      ((Up e)⁻¹).1.1 = NormedSpace.exp (-(Mf e + Hf e)) * ((V_bg e)⁻¹).1.1 :=
    fun e ↦ by rw [← hXp e]; exact hlink_val x e
  have hUm_val : ∀ e,
      (Um e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e) ∧
      ((Um e)⁻¹).1.1 = NormedSpace.exp (-(Mf e - Hf e)) * ((V_bg e)⁻¹).1.1 :=
    fun e ↦ by rw [← hXm e]; exact hlink_val y e
  have hU0_val : ∀ e,
      (U0 e).1.1 = (V_bg e).1.1 * NormedSpace.exp (Mf e) ∧
      ((U0 e)⁻¹).1.1 = NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1 :=
    fun e ↦ hlink_val mid e
  have hwil_mid := wilsonAction4D_collar_midpoint_lbrc H hNf Λ V_bg Up Um U0 Mf Hf hβ
    hr_sf_m_nn hrplaq hr_le hplaq_col hExt_eq hMH_norm hHf_skew hUp_val hUm_val hU0_val
  have hact_pt : ∀ ℓ : Link4D Nc,
      (-stapledLinkAct (matrixPlaq L) a U0 ℓ (VH ℓ)) ≤
        ((-stapledLinkAct (matrixPlaq L) a Up ℓ (VH ℓ)) +
          (-stapledLinkAct (matrixPlaq L) a Um ℓ (VH ℓ))) / 2 -
        (a / 384) * (∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl_lbrc V_u Hf ℓ η) ^ 2) +
        100 * a * (1088 * (d : ℝ) * r + 12 * r_align) * (twoCellLinkRms_lbrc hNf Hf ℓ) ^ 2 :=
    fun ℓ ↦ stapledLinkAct_active_midpoint_lbrc H hNf Λ V_bg Up Um U0 VH Mf Hf ha_nn
      hr_sf_m_nn hralign hr_le hV_tr1 (hUv_tree x) (hUv_tree y) (hUv_tree mid)
      halign_act hExt_eq hMH_norm hHf_skew hUp_val hUm_val hU0_val ℓ
  have hcoercive := nonTree_covPlaq_wire1_coercive_lbrc hNf hV_tree hH_tree
  obtain ⟨hK_rms_sum, hH_rms_sum⟩ := twoCellRms_sum_sq_eq_lbrc hNf V_u Hf
  have hsqrt_le_d : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
    have hsq : Real.sqrt (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by
      rw [Real.sq_sqrt hd_pos.le, sq]; nlinarith only [hd_ge2]
    exact (abs_le_of_sq_le_sq' hsq hd_pos.le).2
  have hnorm_pt : ∀ ℓ : Link4D Nc,
      Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U0 ℓ) ≤
        (Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Up ℓ) +
          Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Um ℓ)) / 2 +
        β * ((1810 * a_ker * (d : ℝ) + 1 / 64) * (twoCellPlaqRms_lbrc hNf V_u Hf ℓ) ^ 2 +
          (3 * 10 ^ 11 * (d : ℝ) ^ 2 * a_ker ^ 2 + 300000 * a_ker * (d : ℝ) * ρ) *
            (twoCellLinkRms_lbrc hNf Hf ℓ) ^ 2) := fun ℓ ↦ by
    set K_ℓ := twoCellPlaqRms_lbrc hNf V_u Hf ℓ
    set H_ℓ := twoCellLinkRms_lbrc hNf Hf ℓ
    have hK_nn : 0 ≤ K_ℓ := Real.sqrt_nonneg _
    have hH_nn : 0 ≤ H_ℓ := Real.sqrt_nonneg _
    have hρ_nn : 0 ≤ ρ := by rw [hρ_eq]; linarith only [hr_nn, hrplaq]
    by_cases hℓ_act : ℓ ∈ regActiveCoarseLinks Nc Λ
    · have hℓ1_col : ℓ.1 ∈ regCollarBlocks Nc 1 Λ := by
        rcases (Finset.mem_filter.mp hℓ_act).2 with h1 | h2
        · exact subset_regCollarBlocks 1 Λ h1
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ ℓ.1, shiftSite4D ℓ.1 ℓ.2, h2,
              siteInfDist_shiftSite4D_le_one ℓ.1 ℓ.2⟩
      have hplaq_cell : ∀ p ∈ blockPlaqFinset hNf ℓ.1,
          frobNorm ((plaquetteHolonomy4D V_bg p).1.1 - 1) ≤ 2 * r_plaq := fun p hp ↦ by
        have hfb : fineBlock4D hNf p.1 = ℓ.1 := (Finset.mem_filter.mp hp).2
        exact hplaq_col p (hfb ▸ hℓ1_col)
      have h1 := log_stapledLinkNorm_localCell_midpoint_diff_le_lbrc L hNf W_bg ha_nn hrsf
        hrplaq hρ_small x y hx hy ℓ hplaq_cell
      have hd_mono : a * Real.sqrt (d : ℝ) *
            (1810 * K_ℓ ^ 2 + 116100 * K_ℓ * H_ℓ + 300000 * ρ * H_ℓ ^ 2) ≤
          β * a_ker * (d : ℝ) *
            (1810 * K_ℓ ^ 2 + 116100 * K_ℓ * H_ℓ + 300000 * ρ * H_ℓ ^ 2) := by
        have hb_nn : 0 ≤ 1810 * K_ℓ ^ 2 + 116100 * K_ℓ * H_ℓ + 300000 * ρ * H_ℓ ^ 2 := by
          nlinarith only [sq_nonneg K_ℓ, sq_nonneg H_ℓ, mul_nonneg hK_nn hH_nn,
            mul_nonneg hρ_nn (sq_nonneg H_ℓ)]
        dsimp only [a]
        have hm := mul_le_mul_of_nonneg_left hsqrt_le_d ha_nn
        exact (mul_le_mul_of_nonneg_right hm hb_nn).trans_eq (by ring)
      have hyoung : a_ker * (d : ℝ) * (116100 * K_ℓ * H_ℓ) ≤
          (1 / 64 : ℝ) * K_ℓ ^ 2 + 3 * 10 ^ 11 * (d : ℝ) ^ 2 * a_ker ^ 2 * H_ℓ ^ 2 := by
        have hsq : 0 ≤ ((1 / 8 : ℝ) * K_ℓ - 464400 * (d : ℝ) * a_ker * H_ℓ) ^ 2 :=
          sq_nonneg _
        nlinarith only [hsq, sq_nonneg ((d : ℝ) * a_ker * H_ℓ)]
      have hβ_young := mul_le_mul_of_nonneg_left hyoung hβ
      linarith only [h1, hd_mono, hβ_young]
    · have hnot : ¬ (ℓ.1 ∈ Λ ∨ shiftSite4D ℓ.1 ℓ.2 ∈ Λ) := fun hor ↦
        hℓ_act (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hor⟩)
      have hz_out : ℓ.1 ∉ Λ := fun h ↦ hnot (Or.inl h)
      have hz1_out : shiftSite4D ℓ.1 ℓ.2 ∉ Λ := fun h ↦ hnot (Or.inr h)
      have hnorm_eq : ∀ Uv : Link4D Nf → H,
          (∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
            Uv (blockSite4D (Nf := Nf) ℓ.1 ξ, ν) =
              V_bg (blockSite4D (Nf := Nf) ℓ.1 ξ, ν)) →
          (∀ (ξ : Fin 4 → Bool) (ν : Fin 4),
            Uv (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν) =
              V_bg (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) ξ, ν)) →
          stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Uv ℓ =
            stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a V_bg ℓ :=
        fun Uv hz hz1 ↦ by
          unfold stapledLinkNorm
          refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
          simp only [stapledLinkAct_def]
          refine congrArg (fun x ↦ Real.exp ((a / 192) * x)) ?_
          refine Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [stapledPathHolonomy_congr_twoCells_lbrc ℓ hz hz1 hη σ]
      have hup_n := hnorm_eq Up
        (fun ξ ν ↦ (hExt_eq _ (by rw [fineBlock4D_blockSite4D]; exact hz_out)).1)
        (fun ξ ν ↦ (hExt_eq _ (by rw [fineBlock4D_blockSite4D]; exact hz1_out)).1)
      have hum_n := hnorm_eq Um
        (fun ξ ν ↦ (hExt_eq _ (by rw [fineBlock4D_blockSite4D]; exact hz_out)).2.1)
        (fun ξ ν ↦ (hExt_eq _ (by rw [fineBlock4D_blockSite4D]; exact hz1_out)).2.1)
      have hu0_n := hnorm_eq U0
        (fun ξ ν ↦ (hExt_eq _ (by rw [fineBlock4D_blockSite4D]; exact hz_out)).2.2.1)
        (fun ξ ν ↦ (hExt_eq _ (by rw [fineBlock4D_blockSite4D]; exact hz1_out)).2.2.1)
      have hrem_nn : 0 ≤ β * ((1810 * a_ker * (d : ℝ) + 1 / 64) * K_ℓ ^ 2 +
          (3 * 10 ^ 11 * (d : ℝ) ^ 2 * a_ker ^ 2 + 300000 * a_ker * (d : ℝ) * ρ) *
            H_ℓ ^ 2) := by
        have hp_pos := ha_pos.le
        have hd_nn := hd_pos.le
        positivity
      rw [hup_n, hum_n, hu0_n]
      linarith
  have hker_sum : (∑ ℓ : Link4D Nc,
        (-stapledLinkAct (matrixPlaq L) a U0 ℓ (VH ℓ) +
          Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U0 ℓ))) ≤
      ((∑ ℓ : Link4D Nc,
          (-stapledLinkAct (matrixPlaq L) a Up ℓ (VH ℓ) +
            Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Up ℓ))) +
        (∑ ℓ : Link4D Nc,
          (-stapledLinkAct (matrixPlaq L) a Um ℓ (VH ℓ) +
            Real.log (stapledLinkNorm H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a Um ℓ)))) / 2 -
      (a / 384) *
        (∑ ℓ : Link4D Nc, ∑ η ∈ faceOffsets4D ℓ.2,
          frobNorm (wire1Curl_lbrc V_u Hf ℓ η) ^ 2) +
      8 * β * (1810 * a_ker * (d : ℝ) + 1 / 64) *
        (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl_lbrc V_u Hf p) ^ 2) +
      8 * β * (100 * a_ker * (1088 * (d : ℝ) * r + 12 * r_align) +
        3 * 10 ^ 11 * (d : ℝ) ^ 2 * a_ker ^ 2 + 300000 * a_ker * (d : ℝ) * ρ) *
        (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) := by
    have hs := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.univ) ↦
      add_le_add (hact_pt ℓ) (hnorm_pt ℓ)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
      ← Finset.mul_sum] at hs
    rw [hK_rms_sum, hH_rms_sum] at hs
    simp only [Finset.sum_add_distrib]
    exact hs.trans_eq (by dsimp only [a]; ring)
  set S_P : ℝ := ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl_lbrc V_u Hf p) ^ 2
  set S_W : ℝ :=
    ∑ ℓ : Link4D Nc, ∑ η ∈ faceOffsets4D ℓ.2, frobNorm (wire1Curl_lbrc V_u Hf ℓ η) ^ 2
  set S_H : ℝ := ∑ e : Link4D Nf, frobNorm (Hf e) ^ 2
  have hSP_nn : 0 ≤ S_P := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSW_nn : 0 ≤ S_W := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSH_nn : 0 ≤ S_H := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set c_a := sharpNonTreeCoercivityConst a_ker
  have hco_β : (3 * c_a / 32) * β * S_H ≤
      (1 / 4 : ℝ) * β * S_P + (a / 384) * S_W := by
    have hc1 : c_a ≤ 1 / 364 := min_le_left _ _
    have hc2 : c_a ≤ a_ker / 64 := min_le_right _ _
    have hp_coef : (3 * c_a / 32) * 896 ≤ 1 / 4 := by linarith only [hc1]
    have hw_coef : (3 * c_a / 32) * (3 / 2 : ℝ) ≤ a_ker / 384 := by linarith only [hc2, ha_pos]
    have hca_β_nn : 0 ≤ (3 * c_a / 32) * β :=
      mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hc_a_pos.le) (by norm_num)) hβ
    have hm1 := mul_le_mul_of_nonneg_left hcoercive hca_β_nn
    have hm1_eq : ((3 * c_a / 32) * β) * (896 * S_P + (3 / 2 : ℝ) * S_W) =
        ((3 * c_a / 32) * 896 * β) * S_P + ((3 * c_a / 32) * (3 / 2 : ℝ) * β) * S_W := by ring
    rw [hm1_eq] at hm1
    have hm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp_coef hβ) hSP_nn
    have hm3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw_coef hβ) hSW_nn
    have hm3_eq : (a_ker / 384 * β) * S_W = (a / 384) * S_W := by dsimp only [a]; ring
    rw [hm3_eq] at hm3
    linarith only [hm1, hm2, hm3]
  have hpl_rem : 8 * (1810 * a_ker * (d : ℝ) + 1 / 64) ≤ 1 / 4 := by
    have had : a_ker * (d : ℝ) ≤ 1 / (2 * 10 ^ 17) := by
      have h2 := mul_le_mul_of_nonneg_right ha_max hd_pos.le
      have h3 : (d : ℝ) / (10 ^ 17 * (d : ℝ) ^ 2) ≤ 1 / (2 * 10 ^ 17) := by
        rw [div_le_div_iff₀ (mul_pos (by norm_num) (pow_pos hd_pos 2)) (by norm_num)]
        nlinarith only [hd_ge2]
      have heq :
          1 / (10 ^ 17 * (d : ℝ) ^ 2) * (d : ℝ) = (d : ℝ) / (10 ^ 17 * (d : ℝ) ^ 2) :=
        one_div_mul_eq_div _ _
      rw [heq] at h2
      exact h2.trans h3
    linarith only [had]
  have hpl_β :
      8 * β * (1810 * a_ker * (d : ℝ) + 1 / 64) * S_P ≤ (1 / 4 : ℝ) * β * S_P := by
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpl_rem hβ) hSP_nn
    linarith only [hm]
  have hlink_rem : 96 * (285 * (d : ℝ) * r + 8 * r_plaq) +
        8 * (100 * a_ker * (1088 * (d : ℝ) * r + 12 * r_align) +
          3 * 10 ^ 11 * (d : ℝ) ^ 2 * a_ker ^ 2 + 300000 * a_ker * (d : ℝ) * ρ) ≤
      c_a / 32 := by
    have ha_ms : a_ker ≤ 1 / 1000 := by linarith only [ha_le1]
    have hd_sum : (d : ℝ) * (r_sf_m + r_plaq + r_align) ≤ c_a / 10 ^ 12 := by
      have hm := mul_le_mul_of_nonneg_left hcap_sum hd_pos.le
      have heq : (d : ℝ) * (c_a / (10 ^ 12 * (d : ℝ))) = c_a / 10 ^ 12 := by
        field_simp [hd_pos.ne']
      rwa [heq] at hm
    have hsq_term : 8 * (3 * 10 ^ 11 * (d : ℝ) ^ 2 * a_ker ^ 2) ≤ c_a / 64 := by
      rw [hc_a_eq]
      have hm := mul_le_mul_of_nonneg_left ha_max (mul_nonneg ha_pos.le (sq_nonneg (d : ℝ)))
      have heq : a_ker * (d : ℝ) ^ 2 * (1 / (10 ^ 17 * (d : ℝ) ^ 2)) = a_ker / 10 ^ 17 := by
        field_simp [hd_pos.ne']
      rw [heq] at hm
      nlinarith only [hm, ha_pos]
    have hlin_term : 96 * (285 * (d : ℝ) * r + 8 * r_plaq) +
          8 * (100 * a_ker * (1088 * (d : ℝ) * r + 12 * r_align) +
            300000 * a_ker * (d : ℝ) * ρ) ≤
        c_a / 64 := by
      have h1 : 0 ≤ (d : ℝ) * r_sf_m := mul_nonneg hd_pos.le hr_sf_m_nn
      have h2 : 0 ≤ (d : ℝ) * r_plaq := mul_nonneg hd_pos.le hrplaq
      have h3 : 0 ≤ (d : ℝ) * r_align := mul_nonneg hd_pos.le hralign
      have ha_r : a_ker * ((d : ℝ) * r) ≤ (1 / 1000 : ℝ) * ((d : ℝ) * r) :=
        mul_le_mul_of_nonneg_right ha_ms (mul_nonneg hd_pos.le hr_nn)
      have ha_al : a_ker * r_align ≤ (d : ℝ) * r_align := by
        nlinarith only [ha_ms, hd_ge2, hralign]
      have hρ_nn : 0 ≤ ρ := by rw [hρ_eq]; linarith only [hr_nn, hrplaq]
      have ha_ρ : a_ker * (d : ℝ) * ρ ≤ (1 / 1000 : ℝ) * ((d : ℝ) * ρ) := by
        have h := mul_le_mul_of_nonneg_right ha_ms (mul_nonneg hd_pos.le hρ_nn)
        linarith only [h]
      have hplaq_d : r_plaq ≤ (d : ℝ) * r_plaq := by nlinarith only [hd_ge2, hrplaq]
      have hd_r : (d : ℝ) * r = 120 * ((d : ℝ) * r_sf_m) := by dsimp only [r]; ring
      have hd_ρ : (d : ℝ) * ρ = 120000 * ((d : ℝ) * r_sf_m) + 10 * ((d : ℝ) * r_plaq) := by
        calc (d : ℝ) * ρ
            = 1000 * ((d : ℝ) * r) + 10 * ((d : ℝ) * r_plaq) := by rw [hρ_eq]; ring
          _ = 120000 * ((d : ℝ) * r_sf_m) + 10 * ((d : ℝ) * r_plaq) := by rw [hd_r]; ring
      have hds_split : (d : ℝ) * r_sf_m + (d : ℝ) * r_plaq + (d : ℝ) * r_align ≤
          c_a / 10 ^ 12 := by linarith only [hd_sum]
      linarith only [ha_r, ha_al, ha_ρ, hplaq_d, hd_r, hd_ρ, hds_split, h1, h2, h3]
    linarith only [hsq_term, hlin_term]
  have hlink_β : (96 * β * (285 * (d : ℝ) * r + 8 * r_plaq) +
        8 * β * (100 * a_ker * (1088 * (d : ℝ) * r + 12 * r_align) +
          3 * 10 ^ 11 * (d : ℝ) ^ 2 * a_ker ^ 2 + 300000 * a_ker * (d : ℝ) * ρ)) * S_H ≤
      (c_a / 32) * β * S_H := by
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlink_rem hβ) hSH_nn
    linarith only [hm]
  have hκ_expand : (kappaStapledChart L a_ker β / 8) * (∑ i : Fin D, (x i - y i) ^ 2) =
      (c_a / 16) * β * S_H + (killingRatio L / 384) * (∑ i : Fin D, (x i - y i) ^ 2) := by
    unfold kappaStapledChart
    rw [hHf_parseval]
    dsimp only [c_a]
    ring
  have hwil_mid' :
      (-wilsonAction4D (matrixPlaq L) β U0) ≤
        ((-wilsonAction4D (matrixPlaq L) β Up) +
          (-wilsonAction4D (matrixPlaq L) β Um)) / 2 -
          (β / 2) * S_P +
          96 * β * (285 * (d : ℝ) * r + 8 * r_plaq) * S_H := hwil_mid
  rw [hκ_expand]
  linarith only [hjac_sum, hwil_mid', hker_sum, hco_β, hpl_β, hlink_β]

/-- Degenerate `Λ = ∅` constancy check (`2026-11-28` Rule): when `Λ = ∅`, `D_∅ = 0`,
    `embedRegChartVec L hNf ∅ x_∅ = 0`, and `regStapledChartNegLogDensity` is identically
    constant for arbitrary exterior `(W_out, V)`. -/
theorem regStapledChartNegLogDensity_empty_const
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (a β : ℝ)
    (W_bg_emp : NonTreeIn4D Nc Nf hNf ∅ → G)
    (W_out : NonTreeOut4D Nc Nf hNf ∅ → G)
    (V : Link4D Nc → G)
    (x_emp : Fin (regBlockFibreDim L hNf ∅) → ℝ) :
    regBlockFibreDim L hNf ∅ = 0 ∧
    regCollarBlocks Nc 1 ∅ = ∅ ∧
    regActiveCoarseLinks Nc ∅ = ∅ ∧
    regStapledChartNegLogDensity L hNf ∅ a β W_bg_emp W_out V x_emp =
      stapledChartNegLogDensity L Nc Nf a β (patchNonTree hNf ∅ W_bg_emp W_out) V 0 := by
  have hdim : regBlockFibreDim L hNf ∅ = 0 := by
    unfold regBlockFibreDim
    rw [card_nonTreeIn4D_eq_fortyNine_mul]; simp
  have hcol : regCollarBlocks Nc 1 ∅ = ∅ := by
    ext z; simp [regCollarBlocks]
  have hact : regActiveCoarseLinks Nc ∅ = ∅ := by
    ext ℓ; simp [regActiveCoarseLinks]
  have hemb0 : embedRegChartVec L hNf ∅ x_emp = 0 := by
    funext idx; unfold embedRegChartVec; simp
  refine ⟨hdim, hcol, hact, ?_⟩
  unfold regStapledChartNegLogDensity
  rw [hemb0]

end RegionalCovariantPlaqAndStapledMidpoint

/-!
## Section 2c (`LBRC2c`): Regional Conditional Dipole Center Continuity and Sub-Gaussian MGF Bound
   Under Both `condFluctExpect` and `ymExpect4D`
-/

/-- Regional chart-conditioned dipole center on `(W_bg_Λ, W_out, V)`, integrating out the interior
    fluctuations `x_Λ ∈ [-r_sf, r_sf]^{D_Λ}` of `curvedBlockFibrePlaqDipole` against
    `regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V`. -/
def regCondDipoleCenter
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β r_sf : ℝ)
    (W_p : Plaquette4D Nf → ℝ)
    (φ : Plaquette4D Nf → carrierRange L → ℝ)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (V : Link4D Nc → G) : ℝ :=
  boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
    (regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V)
    (fun x_Λ ↦ curvedBlockFibrePlaqDipole L Nc Nf
      (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
      W_p φ (embedRegChartVec L hNf Λ x_Λ))

private lemma boxIterIntegral_sub_lbrc :
    ∀ (n : ℕ) (a b : ℝ) (f₁ f₂ : (Fin n → ℝ) → ℝ),
      Continuous f₁ → Continuous f₂ →
      boxIterIntegral n a b (fun x ↦ f₁ x - f₂ x) =
        boxIterIntegral n a b f₁ - boxIterIntegral n a b f₂
  | 0, _, _, _, _, _, _ => rfl
  | d + 1, a, b, f₁, f₂, hc1, hc2 => by
      dsimp only [boxIterIntegral]
      have hcons_c : ∀ {f : (Fin (d + 1) → ℝ) → ℝ}, Continuous f →
          Continuous (Function.uncurry fun (x₀ : ℝ) (xs : Fin d → ℝ) ↦
            f (Fin.cons x₀ xs)) := fun {f} hc ↦ by
        refine hc.comp (continuous_pi fun idx ↦ ?_)
        refine Fin.cases ?_ (fun j ↦ ?_) idx
        · exact continuous_fst
        · exact (continuous_apply j).comp continuous_snd
      have hi1 : Continuous (fun x₀ : ℝ ↦
          boxIterIntegral d a b (fun xs ↦ f₁ (Fin.cons x₀ xs))) :=
        cont_boxIterIntegral_param_lbrc ℝ d a b
          (fun x₀ xs ↦ f₁ (Fin.cons x₀ xs)) (hcons_c hc1)
      have hi2 : Continuous (fun x₀ : ℝ ↦
          boxIterIntegral d a b (fun xs ↦ f₂ (Fin.cons x₀ xs))) :=
        cont_boxIterIntegral_param_lbrc ℝ d a b
          (fun x₀ xs ↦ f₂ (Fin.cons x₀ xs)) (hcons_c hc2)
      have hpt : (fun x₀ : ℝ ↦
            boxIterIntegral d a b
              (fun xs ↦ f₁ (Fin.cons x₀ xs) - f₂ (Fin.cons x₀ xs))) =
          fun x₀ ↦
            boxIterIntegral d a b (fun xs ↦ f₁ (Fin.cons x₀ xs)) -
            boxIterIntegral d a b (fun xs ↦ f₂ (Fin.cons x₀ xs)) := by
        funext x₀
        exact boxIterIntegral_sub_lbrc d a b _ _
          ((hcons_c hc1).comp (Continuous.prodMk
            (continuous_const : Continuous fun _ : Fin d → ℝ ↦ x₀) continuous_id))
          ((hcons_c hc2).comp (Continuous.prodMk
            (continuous_const : Continuous fun _ : Fin d → ℝ ↦ x₀) continuous_id))
      rw [hpt]
      exact intervalIntegral.integral_sub
        (hi1.intervalIntegrable _ _) (hi2.intervalIntegrable _ _)

private lemma boxIterIntegral_const_mul_lbrc :
    ∀ (n : ℕ) (a b c : ℝ) (f : (Fin n → ℝ) → ℝ),
      boxIterIntegral n a b (fun x ↦ c * f x) =
        c * boxIterIntegral n a b f
  | 0, _, _, _, _ => rfl
  | d + 1, a, b, c, f => by
      dsimp only [boxIterIntegral]
      simp_rw [boxIterIntegral_const_mul_lbrc d a b c]
      exact intervalIntegral.integral_const_mul c _

private lemma abs_boxProbExpect_le_lbrc (n : ℕ) {a b B : ℝ} (hab : a < b)
    {W g : (Fin n → ℝ) → ℝ} (hW : Continuous W) (hg : Continuous g)
    (hgb : ∀ x : Fin n → ℝ, |g x| ≤ B) :
    |boxProbExpect n a b W g| ≤ B := by
  unfold boxProbExpect
  let w : (Fin n → ℝ) → ℝ := fun x ↦ Real.exp (-W x)
  have hw_c : Continuous w := Real.continuous_exp.comp hW.neg
  have hden_pos : 0 < boxIterIntegral n a b w :=
    boxIterIntegral_pos_lbrc n hab hw_c (fun _ ↦ Real.exp_pos _)
  have hup : boxIterIntegral n a b (fun x ↦ g x * w x) ≤
      B * boxIterIntegral n a b w := by
    have hnn := boxIterIntegral_nonneg_lbrc n hab.le
      (f := fun x ↦ B * w x - g x * w x)
      (fun x ↦ by
        have hwn := (Real.exp_pos (-W x)).le
        have hle := (abs_le.mp (hgb x)).2
        nlinarith)
    rw [boxIterIntegral_sub_lbrc n a b (fun x ↦ B * w x) (fun x ↦ g x * w x)
      (continuous_const.mul hw_c) (hg.mul hw_c),
      boxIterIntegral_const_mul_lbrc n a b B w] at hnn
    linarith
  have hlo : -(B * boxIterIntegral n a b w) ≤
      boxIterIntegral n a b (fun x ↦ g x * w x) := by
    have hnn := boxIterIntegral_nonneg_lbrc n hab.le
      (f := fun x ↦ g x * w x - (-B) * w x)
      (fun x ↦ by
        have hwn := (Real.exp_pos (-W x)).le
        have hge := (abs_le.mp (hgb x)).1
        nlinarith)
    rw [boxIterIntegral_sub_lbrc n a b (fun x ↦ g x * w x) (fun x ↦ (-B) * w x)
      (hg.mul hw_c) (continuous_const.mul hw_c),
      boxIterIntegral_const_mul_lbrc n a b (-B) w] at hnn
    linarith
  rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  exact abs_le.mpr ⟨hlo, hup⟩

private lemma continuous_regBlockFibreGroupField_joint_lbrc
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) :
    Continuous
      (fun r : ((NonTreeIn4D Nc Nf hNf Λ → G) ×
          (NonTreeOut4D Nc Nf hNf Λ → G) × (Link4D Nc → G)) ×
          (Fin (regBlockFibreDim L hNf Λ) → ℝ) ↦
        blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ r.1.1 r.1.2.1))
          (embedRegChartVec L hNf Λ r.2)) := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let D_Λ := regBlockFibreDim L hNf Λ
  let D := blockFibreDim L Nc Nf
  let P := (NonTreeIn4D Nc Nf hNf Λ → G) ×
    (NonTreeOut4D Nc Nf hNf Λ → G) × (Link4D Nc → G)
  have hemb_c := (embedRegChartVec_laws L hNf Λ).1
  have hbg_c : Continuous (fun q : P ↦
      nonTreeBgToGroupField L (patchNonTree hNf Λ q.1 q.2.1)) := by
    refine continuous_pi fun e ↦ ?_
    unfold nonTreeBgToGroupField extendTreeOne patchNonTree
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_eq_left he]
      by_cases hw : fineBlock4D hNf e.1 ∈ Λ
      · simp_rw [dite_eq_left hw]
        exact (continuous_carrierOnto L).comp
          ((continuous_apply (⟨⟨e, he⟩, hw⟩ : NonTreeIn4D Nc Nf hNf Λ)).comp
            continuous_fst)
      · simp_rw [dite_eq_right hw]
        exact (continuous_carrierOnto L).comp
          ((continuous_apply (⟨⟨e, he⟩, hw⟩ : NonTreeOut4D Nc Nf hNf Λ)).comp
            (continuous_fst.comp continuous_snd))
    · simp_rw [dite_eq_right he]; exact continuous_const
  have hslice_c : ∀ k : Fin (Fintype.card (NonTreeLink4D Nc Nf)),
      Continuous (fun x : Fin D → ℝ ↦ WithLp.toLp 2 (coordBlockSlice x k)) :=
    fun k ↦ (EuclideanSpace.equiv (Fin (blockFibreLieDim L)) ℝ).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_apply _)
  refine continuous_pi fun e ↦ ?_
  by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · have heq : (fun r : P × (Fin D_Λ → ℝ) ↦
          blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ r.1.1 r.1.2.1))
            (embedRegChartVec L hNf Λ r.2) e) =
        fun r ↦ nonTreeBgToGroupField L (patchNonTree hNf Λ r.1.1 r.1.2.1) e *
          expEucl H hCl (WithLp.toLp 2
            (coordBlockSlice (embedRegChartVec L hNf Λ r.2)
              (nonTreeIndexEquiv Nc Nf ⟨e, he⟩))) := by
      funext r
      unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
      dsimp only; rw [dite_eq_left he]
    rw [heq]
    exact (((continuous_apply e).comp hbg_c).comp continuous_fst).mul
      ((continuous_expEucl H hCl).comp
        ((hslice_c _).comp (hemb_c.comp continuous_snd)))
  · have heq : (fun r : P × (Fin D_Λ → ℝ) ↦
          blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ r.1.1 r.1.2.1))
            (embedRegChartVec L hNf Λ r.2) e) =
        fun r ↦ nonTreeBgToGroupField L (patchNonTree hNf Λ r.1.1 r.1.2.1) e := by
      funext r
      unfold blockFibreGroupField blockFibreEuclField extendTreeZero
      rw [dite_eq_right he, expEucl_zero, mul_one]
    rw [heq]
    exact ((continuous_apply e).comp hbg_c).comp continuous_fst

private lemma continuous_regStapledChartNegLogDensity_joint_lbrc
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) :
    Continuous (Function.uncurry
      fun (q : (NonTreeIn4D Nc Nf hNf Λ → G) ×
          (NonTreeOut4D Nc Nf hNf Λ → G) × (Link4D Nc → G))
        (x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ) ↦
        regStapledChartNegLogDensity L hNf Λ a β q.1 q.2.1 q.2.2 x_Λ) := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let D_Λ := regBlockFibreDim L hNf Λ
  let D := blockFibreDim L Nc Nf
  let P := (NonTreeIn4D Nc Nf hNf Λ → G) ×
    (NonTreeOut4D Nc Nf hNf Λ → G) × (Link4D Nc → G)
  have hemb_c := (embedRegChartVec_laws L hNf Λ).1
  have hUx_c := continuous_regBlockFibreGroupField_joint_lbrc L hNf Λ
  have hmPlaq_c : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  have hslice_c : ∀ k : Fin (Fintype.card (NonTreeLink4D Nc Nf)),
      Continuous (fun x : Fin D → ℝ ↦ WithLp.toLp 2 (coordBlockSlice x k)) :=
    fun k ↦ (EuclideanSpace.equiv (Fin (blockFibreLieDim L)) ℝ).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_apply _)
  have hact_c : Continuous (fun r : P × (Fin D_Λ → ℝ) ↦
      wilsonAction4D (matrixPlaq L) β
        (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ r.1.1 r.1.2.1))
          (embedRegChartVec L hNf Λ r.2))) := by
    unfold wilsonAction4D
    exact continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      hmPlaq_c.comp ((continuous_plaquetteHolonomy4D H p).comp hUx_c))
  have hVc_c : Continuous (fun q : P ↦ fun ℓ : Link4D Nc ↦ carrierOnto L (q.2.2 ℓ)) :=
    continuous_pi fun ℓ ↦
      (continuous_carrierOnto L).comp
        ((continuous_apply ℓ).comp (continuous_snd.comp continuous_snd))
  have hker_c : Continuous (fun r : P × (Fin D_Λ → ℝ) ↦
      stapledBlockKer H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
        (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ r.1.1 r.1.2.1))
          (embedRegChartVec L hNf Λ r.2))
        (fun ℓ ↦ carrierOnto L (r.1.2.2 ℓ))) :=
    (CovariantStapledBlockGauge4D.continuous_stapledBlockKer H
      (Nf := Nf) (Nc := Nc) hmPlaq_c a).comp
      (hUx_c.prodMk (hVc_c.comp continuous_fst))
  have hjac_c : Continuous (fun r : P × (Fin D_Λ → ℝ) ↦
      ∑ k : Fin (Fintype.card (NonTreeLink4D Nc Nf)),
        Real.log (max ((1 / 2 : ℝ) ^ (blockFibreLieDim L))
          (haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice (embedRegChartVec L hNf Λ r.2) k)))))) :=
    continuous_finsetSum _ fun k _ ↦
      (continuous_const.max
        ((continuous_jacEucl H hCl).comp
          ((hslice_c k).comp (hemb_c.comp continuous_snd)))).log
        (fun _ ↦ (lt_of_lt_of_le
          (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) _) (le_max_left _ _)).ne')
  change Continuous (fun r : P × (Fin D_Λ → ℝ) ↦
    regStapledChartNegLogDensity L hNf Λ a β r.1.1 r.1.2.1 r.1.2.2 r.2)
  unfold regStapledChartNegLogDensity stapledChartNegLogDensity
  exact (hact_c.neg.sub
    (hker_c.log fun _ ↦ (stapledBlockKer_pos H hmPlaq_c a _ _).ne')).sub hjac_c

set_option maxHeartbeats 800000 in
-- Three-factor product topology + `boxProbExpect` continuity exceeds the default 200,000-heartbeat
-- `whnf` limit under `mathlibStandardSet`.
/-- Joint continuity and uniform boundedness of `regCondDipoleCenter` in `(W_bg_Λ, W_out, V)`. -/
theorem continuous_regCondDipoleCenter
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (a β : ℝ) {r_sf : ℝ} (hrsf : 0 < r_sf)
    (W_p : Plaquette4D Nf → ℝ)
    (φ : Plaquette4D Nf → carrierRange L → ℝ)
    (hφ_lip : ∀ p u v, |φ p u - φ p v| ≤ frobNorm (u.1.1 - v.1.1)) :
    Continuous
      (fun q : (NonTreeIn4D Nc Nf hNf Λ → G) ×
          (NonTreeOut4D Nc Nf hNf Λ → G) × (Link4D Nc → G) ↦
        regCondDipoleCenter L hNf Λ a β r_sf W_p φ q.1 q.2.1 q.2.2) ∧
    (∀ {M_φ : ℝ}, 0 ≤ M_φ → (∀ p u, |φ p u| ≤ M_φ) →
      ∀ W_bg_Λ W_out V,
        |regCondDipoleCenter L hNf Λ a β r_sf W_p φ W_bg_Λ W_out V| ≤
          M_φ * ∑ p : Plaquette4D Nf, |W_p p|) := by
  let H := carrierRange L
  let D_Λ := regBlockFibreDim L hNf Λ
  let P := (NonTreeIn4D Nc Nf hNf Λ → G) ×
    (NonTreeOut4D Nc Nf hNf Λ → G) × (Link4D Nc → G)
  have hφ_c : ∀ p : Plaquette4D Nf, Continuous (φ p) := fun p ↦ by
    rw [continuous_iff_continuousAt]; intro u₀
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    have hop : IsOpen {u : H | frobNorm (u.1.1 - u₀.1.1) < ε} := by
      have hc_fn : Continuous (fun u : H ↦ frobNorm (u.1.1 - u₀.1.1)) := by
        simp_rw [frobNorm_eq_frob]
        exact continuous_norm.comp
          ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const)
      exact isOpen_lt hc_fn continuous_const
    have hm0 : u₀ ∈ {u : H | frobNorm (u.1.1 - u₀.1.1) < ε} := by
      change frobNorm (u₀.1.1 - u₀.1.1) < ε; rw [sub_self, frobNorm_zero]; exact hε
    filter_upwards [hop.mem_nhds hm0] with u hu
    rw [Real.dist_eq]; exact lt_of_le_of_lt (hφ_lip p u u₀) hu
  have hUx_c := continuous_regBlockFibreGroupField_joint_lbrc L hNf Λ
  have hW_unc : Continuous (Function.uncurry
      fun (q : (NonTreeIn4D Nc Nf hNf Λ → G) ×
          (NonTreeOut4D Nc Nf hNf Λ → G) × (Link4D Nc → G)) ↦
        regStapledChartNegLogDensity L hNf Λ a β q.1 q.2.1 q.2.2) :=
    continuous_regStapledChartNegLogDensity_joint_lbrc L hNf Λ a β
  have hdip_unc : Continuous (Function.uncurry
      fun (q : (NonTreeIn4D Nc Nf hNf Λ → G) ×
          (NonTreeOut4D Nc Nf hNf Λ → G) × (Link4D Nc → G))
        (x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ) ↦
        curvedBlockFibrePlaqDipole L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ q.1 q.2.1))
          W_p φ (embedRegChartVec L hNf Λ x_Λ)) := by
    unfold Function.uncurry curvedBlockFibrePlaqDipole
    exact continuous_finsetSum _ fun p _ ↦
      continuous_const.mul ((hφ_c p).comp ((continuous_plaquetteHolonomy4D H p).comp hUx_c))
  have hlt : -r_sf < r_sf := by linarith
  have hc_center := continuous_boxProbExpect_param_lbrc
    ((NonTreeIn4D Nc Nf hNf Λ → G) × (NonTreeOut4D Nc Nf hNf Λ → G) × (Link4D Nc → G))
    (regBlockFibreDim L hNf Λ) hlt
    (fun q ↦ regStapledChartNegLogDensity L hNf Λ a β q.1 q.2.1 q.2.2)
    (fun q x_Λ ↦ curvedBlockFibrePlaqDipole L Nc Nf
      (nonTreeBgToGroupField L (patchNonTree hNf Λ q.1 q.2.1))
      W_p φ (embedRegChartVec L hNf Λ x_Λ))
    hW_unc hdip_unc
  constructor
  · exact hc_center
  · intro M_φ _hMφ hφ_bdd W_bg_Λ W_out V
    have h2 :=
      (continuous_const : Continuous fun _ : Fin D_Λ → ℝ ↦ (W_bg_Λ, (W_out, V))).prodMk
        continuous_id
    have hW_slice_raw := hW_unc.comp h2
    have hdip_slice_raw := hdip_unc.comp h2
    unfold regCondDipoleCenter
    refine abs_boxProbExpect_le_lbrc D_Λ hlt hW_slice_raw hdip_slice_raw (fun x_Λ ↦ ?_)
    unfold curvedBlockFibrePlaqDipole
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [abs_mul, mul_comm M_φ |W_p p|]
    exact mul_le_mul_of_nonneg_left (hφ_bdd p _) (abs_nonneg _)

set_option maxHeartbeats 800000 in
-- Regional chart sub-Gaussian MGF pullback exceeds the default 200,000-heartbeat `whnf` limit
-- under `mathlibStandardSet` (same post-elaboration `whnf` pass as Root 844 `TSCM2`).
/-- **`LBRC2c` (`condFluctExpect_regChartEvent_plaqDipole_subgaussian_mgf`):**
    Localized **Root 844 (`TSCM3`)** sub-Gaussian plaquette-dipole MGF bound on any coarse block
    region `Λ : Finset (Site4D Nc)` given **arbitrary** exterior data outside
    `regCollarBlocks Nc 1 Λ` — proved simultaneously for the one-step conditional fluctuation law
    `condFluctExpect` and for `ymExpect4D` (`SBCL1` `coarseGibbsMean4D` marginalization over `V`):
    for every measurable exterior event `S_out` whose configurations `W_out ∈ S_out` satisfy
    `1`-collar fine-plaquette smallness (`2 r_plaq`) and active-wire alignment (`2 r_align`),
    the MGF of `latticeCurvedPlaqDipole4D L W_p φ U - regCondDipoleCenter ... (outProj U) V`
    restricted to `G_reg ∩ (outProj ⁻¹' S_out)` is bounded by
    `condFluctExpect((G_reg ∩ (outProj ⁻¹' S_out)).indicator 1) V *
      exp((384 * ∑_p (W_p p)^2 / kappaStapledChart L a_ker β) * t^2)`. -/
theorem condFluctExpect_regChartEvent_plaqDipole_subgaussian_mgf
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (Λ : Finset (Site4D Nc))
        {a_ker β r_sf r_plaq r_align : ℝ}
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
        (V : Link4D Nc → G)
        {S_out : Set (NonTreeOut4D Nc Nf hNf Λ → G)}
        (W_p : Plaquette4D Nf → ℝ)
        (φ : Plaquette4D Nf → carrierRange L → ℝ),
        MeasurableSet S_out →
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        (∀ W_out ∈ S_out, ∀ p : Plaquette4D Nf,
          fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
          frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)) p).1.1 - 1) ≤
            2 * r_plaq) →
        (∀ W_out ∈ S_out, ∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
          ∀ (η : Fin 4 → Bool), η ∈ faceOffsets4D ℓ.2 →
          ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)) ℓ η σ)⁻¹ *
              carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        (∀ (p : Plaquette4D Nf) (h u : carrierRange L), φ p (h * u * h⁻¹) = φ p u) →
        (∀ (p : Plaquette4D Nf) (u v : carrierRange L),
          |φ p u - φ p v| ≤ frobNorm (u.1.1 - v.1.1)) →
        let G_reg := regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf
        let outProj : (Link4D Nf → G) → (NonTreeOut4D Nc Nf hNf Λ → G) :=
          fun U v ↦ treeGaugeFixedNonTree hNf U v.1
        (∀ t : ℝ,
          condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              ((G_reg ∩ (outProj ⁻¹' S_out)).indicator fun U ↦
                Real.exp (t * (latticeCurvedPlaqDipole4D L W_p φ U -
                  regCondDipoleCenter L hNf Λ (a_ker * β) β r_sf W_p φ W_bg_Λ
                    (outProj U) V))) V ≤
            condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                ((G_reg ∩ (outProj ⁻¹' S_out)).indicator fun _ ↦ (1 : ℝ)) V *
              Real.exp ((384 * (∑ p : Plaquette4D Nf, (W_p p) ^ 2) /
                kappaStapledChart L a_ker β) * t ^ 2)) ∧
        (∀ t : ℝ,
          ymExpect4D G L.carrier.wilsonPlaq β Nf
              ((G_reg ∩ (outProj ⁻¹' S_out)).indicator fun U ↦
                Real.exp (t * (latticeCurvedPlaqDipole4D L W_p φ U -
                  regCondDipoleCenter L hNf Λ (a_ker * β) β r_sf W_p φ W_bg_Λ
                    (outProj U) V))) =
            coarseGibbsMean4D G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              (condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                ((G_reg ∩ (outProj ⁻¹' S_out)).indicator fun U ↦
                  Real.exp (t * (latticeCurvedPlaqDipole4D L W_p φ U -
                    regCondDipoleCenter L hNf Λ (a_ker * β) β r_sf W_p φ W_bg_Λ
                      (outProj U) V))))) := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hconv_thm⟩ :=
    regStapledChartNegLogDensity_collar_midpoint_strong_convex L
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf Λ a_ker β r_sf r_plaq r_align W_bg_Λ V S_out W_p φ
    hSout_m ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hplaq_col halign_act
    hr_cap hφ_conj hφ_lip
  let H := carrierRange L
  let G_reg := regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf
  let D_Λ := regBlockFibreDim L hNf Λ
  let outProj : (Link4D Nf → G) → (NonTreeOut4D Nc Nf hNf Λ → G) :=
    fun U v ↦ treeGaugeFixedNonTree hNf U v.1
  have hr_lt_chart : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius H (isClosed_carrierRange L) :=
    lt_of_le_of_lt hrm_le hr_0_lt
  obtain ⟨_, _, hZbox_props, hfact⟩ :=
    condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Λ (a_ker * β) β W_bg_Λ
      hrsf_pos hr_lt_chart
  obtain ⟨hemb_c, hemb_add, hemb_smul, hemb_box, hemb_norm, _⟩ :=
    embedRegChartVec_laws L hNf Λ
  have hφ_c : ∀ p : Plaquette4D Nf, Continuous (φ p) := fun p ↦ by
    rw [continuous_iff_continuousAt]; intro u₀
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    have hop : IsOpen {u : H | frobNorm (u.1.1 - u₀.1.1) < ε} := by
      have hc_fn : Continuous (fun u : H ↦ frobNorm (u.1.1 - u₀.1.1)) := by
        simp_rw [frobNorm_eq_frob]
        exact continuous_norm.comp
          ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const)
      exact isOpen_lt hc_fn continuous_const
    have hm0 : u₀ ∈ {u : H | frobNorm (u.1.1 - u₀.1.1) < ε} := by
      change frobNorm (u₀.1.1 - u₀.1.1) < ε; rw [sub_self, frobNorm_zero]; exact hε
    filter_upwards [hop.mem_nhds hm0] with u hu
    rw [Real.dist_eq]; exact lt_of_le_of_lt (hφ_lip p u u₀) hu
  have hFdip_c : Continuous (fun U_H : Link4D Nf → H ↦
      ∑ p : Plaquette4D Nf, W_p p * φ p (plaquetteHolonomy4D U_H p)) :=
    continuous_finsetSum _ fun p _ ↦
      continuous_const.mul ((hφ_c p).comp (continuous_plaquetteHolonomy4D H p))
  have hFdip_inv : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G),
      (∑ p : Plaquette4D Nf,
          W_p p * φ p (plaquetteHolonomy4D (fun e ↦ carrierOnto L (gaugeTransform4D g U e)) p)) =
        ∑ p : Plaquette4D Nf,
          W_p p * φ p (plaquetteHolonomy4D (fun e ↦ carrierOnto L (U e)) p) := fun g U ↦ by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    refine congrArg (W_p p * ·) ?_
    let g_H : Site4D Nf → H := fun s ↦ carrierOnto L (g s)
    let U_H : Link4D Nf → H := fun e ↦ carrierOnto L (U e)
    have hgt : (fun e ↦ carrierOnto L (gaugeTransform4D g U e)) =
        gaugeTransform4D g_H U_H := by
      funext e; unfold gaugeTransform4D; simp [g_H, U_H]
    have hpl_gt : plaquetteHolonomy4D (gaugeTransform4D g_H U_H) p =
        g_H p.1 * plaquetteHolonomy4D U_H p * (g_H p.1)⁻¹ := by
      unfold plaquetteHolonomy4D gaugeTransform4D; dsimp only
      rw [shiftSite4D_comm p.1 (ne_of_lt p.2.2)]; group
    rw [hgt, hpl_gt]
    exact hφ_conj p (g_H p.1) (plaquetteHolonomy4D U_H p)
  have hEreg_tup :=
    ((continuous_const : Continuous fun _ : NonTreeOut4D Nc Nf hNf Λ → G ↦ W_bg_Λ).prodMk
      (continuous_id.prodMk
        (continuous_const : Continuous fun _ : NonTreeOut4D Nc Nf hNf Λ → G ↦ V)))
  have hEreg_raw :=
    (continuous_regCondDipoleCenter L hNf Λ (a_ker * β) β hrsf_pos W_p φ hφ_lip).1.comp
      hEreg_tup
  have hEreg_c : Continuous (fun W_out : NonTreeOut4D Nc Nf hNf Λ → G ↦
      regCondDipoleCenter L hNf Λ (a_ker * β) β r_sf W_p φ W_bg_Λ W_out V) := hEreg_raw
  let Ψ_exp : ℝ → (NonTreeOut4D Nc Nf hNf Λ → G) → (Link4D Nf → H) → ℝ :=
    fun t W_out U_H ↦
      Real.exp (t * ((∑ p : Plaquette4D Nf, W_p p * φ p (plaquetteHolonomy4D U_H p)) -
        regCondDipoleCenter L hNf Λ (a_ker * β) β r_sf W_p φ W_bg_Λ W_out V))
  have hΨ_c : ∀ t : ℝ, Continuous (Function.uncurry (Ψ_exp t)) := fun t ↦ by
    have hraw := Real.continuous_exp.comp
      ((continuous_const :
        Continuous fun _ : (NonTreeOut4D Nc Nf hNf Λ → G) × (Link4D Nf → H) ↦ t).mul
        ((hFdip_c.comp continuous_snd).sub (hEreg_c.comp continuous_fst)))
    exact hraw
  have hΨ_inv : ∀ (t : ℝ) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (g : Site4D Nf → G),
      coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G,
        Ψ_exp t W_out (fun e ↦ carrierOnto L (gaugeTransform4D g U e)) =
          Ψ_exp t W_out (fun e ↦ carrierOnto L (U e)) := fun t W_out g _ U ↦ by
    dsimp only [Ψ_exp]; rw [hFdip_inv g U]
  set S_W : ℝ := ∑ p : Plaquette4D Nf, (W_p p) ^ 2
  have hSW_nn : 0 ≤ S_W := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hL_sq : (Real.sqrt (384 * S_W)) ^ 2 = 384 * S_W :=
    Real.sq_sqrt (mul_nonneg (by norm_num) hSW_nn)
  have hlt : -r_sf < r_sf := by linarith
  have hr44 : Real.sqrt
      (lieDimSubgroup H (isClosed_carrierRange L) : ℝ) * r_sf ≤ 1 / 44 :=
    hrm_le.trans (hr_0_100.trans (by norm_num))
  refine ⟨fun t ↦ ?_, fun t ↦ (hfact hSout_m (hΨ_c t) (hΨ_inv t)).2⟩
  let Z_box : (NonTreeOut4D Nc Nf hNf Λ → G) → ℝ := fun W_out ↦
    (haarChartConst H (isClosed_carrierRange L)) ^ (Fintype.card (NonTreeIn4D Nc Nf hNf Λ)) *
      boxIterIntegral D_Λ (-r_sf) r_sf
        (fun x_Λ ↦ Real.exp
          (-regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg_Λ W_out V x_Λ))
  have hcf_exp := (hfact hSout_m (hΨ_c t) (hΨ_inv t)).1 V
  have hcf_one := (hfact hSout_m (Ψ_H := fun _ _ ↦ (1 : ℝ))
    (continuous_const : Continuous
      (Function.uncurry
        fun (_ : NonTreeOut4D Nc Nf hNf Λ → G) (_ : Link4D Nf → H) ↦ (1 : ℝ)))
    (fun _ _ _ _ ↦ rfl)).1 V
  have hbox_one : ∀ W_out : NonTreeOut4D Nc Nf hNf Λ → G,
      boxProbExpect D_Λ (-r_sf) r_sf
        (regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg_Λ W_out V)
        (fun _ ↦ (1 : ℝ)) = 1 := fun W_out ↦ by
    unfold boxProbExpect
    simp only [one_mul]
    have hexp_w := Real.continuous_exp.comp (hZbox_props W_out V).2.neg
    exact div_self (boxIterIntegral_pos_lbrc D_Λ hlt
      (f := fun x_Λ ↦
        Real.exp (-regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg_Λ W_out V x_Λ))
      hexp_w fun _ ↦ Real.exp_pos _).ne'
  have hcf_one' : condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
      ((G_reg ∩ (outProj ⁻¹' S_out)).indicator fun _ ↦ (1 : ℝ)) V =
      (∫ W_out in S_out, Z_box W_out ∂(nonTreeOutHaar4D G Nc Nf hNf Λ)) /
        coarseBoltzmann4D G
          (stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β))
          L.carrier.wilsonPlaq β V := by
    rw [hcf_one]
    refine congrArg (· / _) (setIntegral_congr_fun hSout_m fun W_out _ ↦ ?_)
    change Z_box W_out *
      boxProbExpect D_Λ (-r_sf) r_sf
        (regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg_Λ W_out V)
        (fun _ ↦ (1 : ℝ)) = Z_box W_out
    rw [hbox_one W_out, mul_one]
  change condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
      ((G_reg ∩ (outProj ⁻¹' S_out)).indicator fun U ↦
        Ψ_exp t (outProj U) (fun e ↦ carrierOnto L (U e))) V ≤ _
  rw [hcf_exp, hcf_one', div_mul_eq_mul_div, mul_comm _ (Real.exp _)]
  have hcb_pos : 0 < coarseBoltzmann4D G
      (stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β))
      L.carrier.wilsonPlaq β V :=
    (coarseBoltzmann4D_stapled_laws G (Nf := Nf) (Nc := Nc)
      L.carrier.continuous_wilsonPlaq (a_ker * β) β).2.1 V
  refine div_le_div_of_nonneg_right ?_ hcb_pos.le
  rw [← integral_const_mul]
  have hinj_out_c : Continuous
      (fun q : (NonTreeOut4D Nc Nf hNf Λ → G) × (Fin D_Λ → ℝ) ↦
        ((W_bg_Λ, (q.1, V)), q.2)) :=
    ((continuous_const :
      Continuous fun _ : (NonTreeOut4D Nc Nf hNf Λ → G) × (Fin D_Λ → ℝ) ↦ W_bg_Λ).prodMk
      (continuous_fst.prodMk
        (continuous_const :
          Continuous fun _ : (NonTreeOut4D Nc Nf hNf Λ → G) × (Fin D_Λ → ℝ) ↦ V))).prodMk
      continuous_snd
  have hgrp_out_raw := (continuous_regBlockFibreGroupField_joint_lbrc L hNf Λ).comp hinj_out_c
  have hgrp_out_c : Continuous (fun q : (NonTreeOut4D Nc Nf hNf Λ → G) × (Fin D_Λ → ℝ) ↦
      blockFibreGroupField L Nc Nf
        (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ q.1))
        (embedRegChartVec L hNf Λ q.2)) := hgrp_out_raw
  have hW_p2_raw :=
    (continuous_regStapledChartNegLogDensity_joint_lbrc L hNf Λ (a_ker * β) β).comp hinj_out_c
  have hW_p2 : Continuous (Function.uncurry
      fun (W_out : NonTreeOut4D Nc Nf hNf Λ → G) ↦
        regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg_Λ W_out V) := hW_p2_raw
  have hexpW_p2 := Real.continuous_exp.comp hW_p2.neg
  have hZbox_c : Continuous Z_box :=
    continuous_const.mul
      (cont_boxIterIntegral_param_lbrc (NonTreeOut4D Nc Nf hNf Λ → G) D_Λ (-r_sf) r_sf
        (fun W_out x_Λ ↦ Real.exp
          (-regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg_Λ W_out V x_Λ))
        hexpW_p2)
  have : IsProbabilityMeasure (nonTreeOutHaar4D G Nc Nf hNf Λ) := by
    unfold nonTreeOutHaar4D
    have : IsProbabilityMeasure (probHaar G) := ⟨probHaar_univ G⟩
    infer_instance
  let g_lhs : (NonTreeOut4D Nc Nf hNf Λ → G) → ℝ := fun W_out ↦
    Z_box W_out *
      boxProbExpect D_Λ (-r_sf) r_sf
        (regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg_Λ W_out V)
        (fun x_Λ ↦ Ψ_exp t W_out (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
          (embedRegChartVec L hNf Λ x_Λ)))
  have hΨ_grp_raw := (hΨ_c t).comp (continuous_fst.prodMk hgrp_out_c)
  have hg_lhs_c : Continuous g_lhs :=
    hZbox_c.mul (continuous_boxProbExpect_param_lbrc (NonTreeOut4D Nc Nf hNf Λ → G)
      D_Λ hlt
      (fun W_out ↦ regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg_Λ W_out V)
      (fun W_out x_Λ ↦ Ψ_exp t W_out (blockFibreGroupField L Nc Nf
        (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
        (embedRegChartVec L hNf Λ x_Λ)))
      hW_p2 hΨ_grp_raw)
  refine setIntegral_mono_on
    ((hg_lhs_c.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn)
    (((hZbox_c.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _).integrableOn)
    hSout_m fun W_out hW_out ↦ ?_
  dsimp only [g_lhs, Z_box]
  rw [mul_comm (Real.exp _)]
  refine mul_le_mul_of_nonneg_left ?_ (hZbox_props W_out V).1.le
  obtain ⟨hκ_pos, hWs_cont, hWs_sc⟩ :=
    hconv_thm hNf Λ W_bg_Λ W_out V ha_pos ha_max hβ hrsf_pos.le hrplaq hralign
      hrm_le (hplaq_col W_out hW_out) (halign_act W_out hW_out) hr_cap
  set V_bg := nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out)
  obtain ⟨hX_full_c, hX_full_lip⟩ :=
    curvedBlockFibrePlaqDipole_lipschitz_l2 L Nc Nf V_bg W_p φ hφ_lip hrsf_pos.le hr44
  let X_reg : (Fin D_Λ → ℝ) → ℝ := fun x_Λ ↦
    curvedBlockFibrePlaqDipole L Nc Nf V_bg W_p φ (embedRegChartVec L hNf Λ x_Λ)
  have hX_reg_c : Continuous X_reg := hX_full_c.comp hemb_c
  have hX_reg_lip : ∀ x_Λ y_Λ : Fin D_Λ → ℝ,
      (∀ i, x_Λ i ∈ Set.Icc (-r_sf) r_sf) →
      (∀ i, y_Λ i ∈ Set.Icc (-r_sf) r_sf) →
      |X_reg x_Λ - X_reg y_Λ| ≤
        Real.sqrt (384 * S_W) * Real.sqrt (∑ i : Fin D_Λ, (x_Λ i - y_Λ i) ^ 2) :=
    fun x_Λ y_Λ hx_Λ hy_Λ ↦ by
      have hl := hX_full_lip (embedRegChartVec L hNf Λ x_Λ) (embedRegChartVec L hNf Λ y_Λ)
        (hemb_box hrsf_pos.le x_Λ hx_Λ) (hemb_box hrsf_pos.le y_Λ hy_Λ)
      have hsub_emb : embedRegChartVec L hNf Λ x_Λ - embedRegChartVec L hNf Λ y_Λ =
          embedRegChartVec L hNf Λ (x_Λ - y_Λ) := by
        have h1 : x_Λ - y_Λ = x_Λ + (-1 : ℝ) • y_Λ := by funext i; simp [sub_eq_add_neg]
        rw [h1, hemb_add, hemb_smul]
        funext i; simp [sub_eq_add_neg]
      have hsq_eq : (∑ i : Fin (blockFibreDim L Nc Nf),
            (embedRegChartVec L hNf Λ x_Λ i - embedRegChartVec L hNf Λ y_Λ i) ^ 2) =
          ∑ i : Fin D_Λ, (x_Λ i - y_Λ i) ^ 2 := by
        change (∑ i, ((embedRegChartVec L hNf Λ x_Λ - embedRegChartVec L hNf Λ y_Λ) i) ^ 2) =
          ∑ i, ((x_Λ - y_Λ) i) ^ 2
        rw [hsub_emb, hemb_norm]
      rwa [hsq_eq] at hl
  have hm := (maurey_box_strong_midpoint_convex_subgaussian_mgf D_Λ hlt hκ_pos
    (Real.sqrt_nonneg _) hWs_cont hX_reg_c hWs_sc hX_reg_lip t).2
  rw [hL_sq] at hm
  have heq_t : 384 * S_W * t ^ 2 / kappaStapledChart L a_ker β =
      (384 * S_W / kappaStapledChart L a_ker β) * t ^ 2 := by ring
  rw [heq_t] at hm
  have hfun_eq : (fun x_Λ : Fin D_Λ → ℝ ↦
        Ψ_exp t W_out (blockFibreGroupField L Nc Nf V_bg (embedRegChartVec L hNf Λ x_Λ))) =
      fun x_Λ ↦ Real.exp (t * (X_reg x_Λ -
        boxProbExpect D_Λ (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf Λ (a_ker * β) β W_bg_Λ W_out V) X_reg)) := by
    funext x_Λ; rfl
  rwa [hfun_eq]


/-!
## Section 3 (`LBRC3`): Per-Cell Bad-Step Activity Bound, Polymer Buffer-Complement Collar Theorem,
   and Volume-Uniform (`|Nc|`-Free) Full-Measure Local-Collar Dipole MGF Bound
-/

/-- Per-cell bad-step event on `(Link4D Nc → G) × (Link4D Nf → G)` at coarse cell `z`:
    either one of the `96` fine plaquettes in `cellPlaqFinset z` has trace deficit `≥ δ_f`, or
    one of the `4` outgoing coarse links `(z, μ)` has wire misalignment deficit `≥ δ_w`. -/
def cellBadStepEvent
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (δ_f δ_w : ℝ) (z : Site4D Nc) :
    Set ((Link4D Nc → G) × (Link4D Nf → G)) :=
  { p |
    (∃ q ∈ cellPlaqFinset (Nf := Nf) z,
      δ_f ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D p.2 q)) ∨
    (∃ μ : Fin 4,
      δ_w ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq
        ((longTwoStep p.2 (dblSite4D z) μ)⁻¹ * p.1 (z, μ))) }

private lemma cellPlaqFinset_eq_blockPlaqFinset_lbrc
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z : Site4D Nc) :
    cellPlaqFinset (Nf := Nf) z = blockPlaqFinset hNf z := by
  ext p
  unfold cellPlaqFinset blockPlaqFinset
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨⟨ξ, pq⟩, rfl⟩
    exact mem_blockPlaqFinset_lbrc hNf z ξ pq |> Finset.mem_filter.mp |>.2
  · intro hz
    let ξ := ((blockSiteEquiv hNf).symm p.1).2
    refine ⟨(ξ, p.2), Prod.ext ?_ rfl⟩
    change blockSiteEquiv hNf (z, ξ) = p.1
    rw [← hz]
    exact (blockSiteEquiv hNf).apply_symm_apply p.1

private lemma mem_cellPlaqFinset_blockSite4D_lbrc
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    ((blockSite4D (Nf := Nf) z ξ, pq) : Plaquette4D Nf) ∈ cellPlaqFinset (Nf := Nf) z :=
  Finset.mem_image.mpr ⟨(ξ, pq), Finset.mem_univ _, rfl⟩

private lemma orientedPlaqHol4D_localCell_deficit_le_lbrc
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {U : Link4D Nf → G} {z : Site4D Nc} {δ_f : ℝ}
    (hU_cell : ∀ q ∈ cellPlaqFinset (Nf := Nf) z,
      (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q) ≤ δ_f)
    (ξ : Fin 4 → Bool) {μ ν : Fin 4} (hne : μ ≠ ν) :
    (d : ℝ) -
      charPlaq G R (orientedPlaqHol4D U (blockSite4D (Nf := Nf) z ξ) μ ν) ≤ δ_f := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let q₀ : Plaquette4D Nf := (blockSite4D (Nf := Nf) z ξ, ⟨(μ, ν), hlt⟩)
    have heq : orientedPlaqHol4D U (blockSite4D (Nf := Nf) z ξ) μ ν =
        plaquetteHolonomy4D U q₀ := rfl
    rw [heq]
    exact hU_cell q₀ (mem_cellPlaqFinset_blockSite4D_lbrc z ξ ⟨(μ, ν), hlt⟩)
  · let q₁ : Plaquette4D Nf := (blockSite4D (Nf := Nf) z ξ, ⟨(ν, μ), hgt⟩)
    have hinv : orientedPlaqHol4D U (blockSite4D (Nf := Nf) z ξ) μ ν =
        (plaquetteHolonomy4D U q₁)⁻¹ := by
      unfold orientedPlaqHol4D plaquetteHolonomy4D; dsimp only [q₁]; group
    rw [hinv, charPlaq_inv G R]
    exact hU_cell q₁ (mem_cellPlaqFinset_blockSite4D_lbrc z ξ ⟨(ν, μ), hgt⟩)

private lemma deficit_conj_eq_lbrc {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (h u : G) :
    (d : ℝ) - charPlaq G R (h * u * h⁻¹) = (d : ℝ) - charPlaq G R u := by
  rw [charPlaq_conj G R h u]

private lemma deficit_conj_inv_eq_lbrc {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (h u : G) :
    (d : ℝ) - charPlaq G R (h⁻¹ * u * h) = (d : ℝ) - charPlaq G R u := by
  have heq : h⁻¹ * u * h = h⁻¹ * u * (h⁻¹)⁻¹ := by group
  rw [heq, charPlaq_conj G R h⁻¹ u]

private lemma condStepSite_shift_shift_comm_lbrc {Nf : Fin 4 → ℕ}
    (y : Site4D Nf) (μ ν : Fin 4) (b : Bool) :
    condStepSite (shiftSite4D (shiftSite4D y μ) μ) ν b =
      shiftSite4D (shiftSite4D (condStepSite y ν b) μ) μ := by
  cases b
  · rfl
  · dsimp only [condStepSite, Bool.cond_true]
    funext α
    by_cases hμ : α = μ <;> by_cases hν : α = ν
    · subst hμ; subst hν; simp [shiftSite4D]
    · subst hμ; simp [shiftSite4D, hν]
    · subst hν; simp [shiftSite4D, hμ]
    · simp [shiftSite4D, hμ, hν]

/-- Single-cell localization of Root 847's `stapledPathHolonomy_corner_deficit_le`: comparing
    `stapledPathHolonomy U ℓ η σ` (`η ∈ faceOffsets4D ℓ.2`) against
    `longTwoStep U (dblSite4D ℓ.1) ℓ.2` reads **only** fine plaquettes in
    `cellPlaqFinset ℓ.1`! -/
private lemma stapledPathHolonomy_localCell_corner_deficit_le_lbrc
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {U : Link4D Nf → G} {δ_f : ℝ} (hδf : 0 ≤ δ_f)
    (ℓ : Link4D Nc)
    (hU_cell : ∀ q ∈ cellPlaqFinset (Nf := Nf) ℓ.1,
      (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q) ≤ δ_f)
    {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2)
    (σ : Equiv.Perm (Fin 4)) :
    (d : ℝ) - charPlaq G R
      ((stapledPathHolonomy U ℓ η σ)⁻¹ * longTwoStep U (dblSite4D ℓ.1) ℓ.2) ≤
      64 * δ_f := by
  have hημ : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
  have hstep_lasso : ∀ (ζ : Fin 4 → Bool) (_hζμ : ζ ℓ.2 = false)
      (P Q : G) (ν : Fin 4) (b : Bool),
      (b = true → ν ≠ ℓ.2) →
      let y := blockSite4D (Nf := Nf) ℓ.1 ζ
      let z := shiftSite4D (shiftSite4D y ℓ.2) ℓ.2
      let Γ_a := P * longTwoStep U y ℓ.2 * Q⁻¹
      let Γ_b := (P * condStepHol U y ν b) * longTwoStep U (condStepSite y ν b) ℓ.2 *
        (Q * condStepHol U z ν b)⁻¹
      (d : ℝ) - charPlaq G R (Γ_b⁻¹ * Γ_a) ≤ 4 * δ_f := by
    intro ζ hζμ P Q ν b hb_ne y z Γ_a Γ_b
    let W_A := longTwoStep U y ℓ.2
    let W_B := condStepHol U y ν b * longTwoStep U (condStepSite y ν b) ℓ.2 *
      (condStepHol U z ν b)⁻¹
    have hconj : Γ_b⁻¹ * Γ_a = Q * (W_B⁻¹ * W_A) * Q⁻¹ := by
      dsimp only [Γ_a, Γ_b, W_A, W_B]; group
    rw [hconj, deficit_conj_eq_lbrc R Q]
    have hlasso := lasso_two_step_wire_ratio_eq U y (μ := ℓ.2) (ν := ν) b hb_ne
    dsimp only at hlasso
    rw [hlasso]
    cases hb : b
    · simp only [Bool.false_eq_true, ↓reduceIte, charPlaq_one_dim, sub_self]; linarith
    · simp only [↓reduceIte]
      have hne : ℓ.2 ≠ ν := (hb_ne hb).symm
      have hm := deficit_mul_le R
        ((U (shiftSite4D y ℓ.2, ℓ.2))⁻¹ *
          orientedPlaqHol4D U (shiftSite4D y ℓ.2) ℓ.2 ν *
          U (shiftSite4D y ℓ.2, ℓ.2))
        (W_A⁻¹ * orientedPlaqHol4D U y ℓ.2 ν * W_A)
      rw [deficit_conj_inv_eq_lbrc R, deficit_conj_inv_eq_lbrc R] at hm
      have hsh_y : shiftSite4D y ℓ.2 =
          blockSite4D (Nf := Nf) ℓ.1 (Function.update ζ ℓ.2 true) :=
        shiftSite4D_blockSite4D_false_lbrc ℓ.1 hζμ
      have hp1 : (d : ℝ) -
          charPlaq G R (orientedPlaqHol4D U (shiftSite4D y ℓ.2) ℓ.2 ν) ≤ δ_f := by
        rw [hsh_y]
        exact orientedPlaqHol4D_localCell_deficit_le_lbrc R hU_cell _ hne
      have hp2 := orientedPlaqHol4D_localCell_deficit_le_lbrc R hU_cell ζ hne
      linarith
  let ζ0 : Fin 4 → Bool := fun _ ↦ false
  let ζ1 : Fin 4 → Bool := Function.update ζ0 (σ 0) (η (σ 0) || ζ0 (σ 0))
  let ζ2 : Fin 4 → Bool := Function.update ζ1 (σ 1) (η (σ 1) || ζ1 (σ 1))
  let ζ3 : Fin 4 → Bool := Function.update ζ2 (σ 2) (η (σ 2) || ζ2 (σ 2))
  have h1_ν : η (σ 1) = true → ζ1 (σ 1) = false := fun _ ↦ by
    have hne : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    simp [ζ1, ζ0, hne]
  have h2_ν : η (σ 2) = true → ζ2 (σ 2) = false := fun _ ↦ by
    have hne21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    simp [ζ2, ζ1, ζ0, hne21, hne20]
  have hζ0_μ : ζ0 ℓ.2 = false := rfl
  have hζ1_μ : ζ1 ℓ.2 = false := by
    dsimp only [ζ1]
    by_cases h : σ 0 = ℓ.2
    · rw [h, Function.update_self, hημ, hζ0_μ]; rfl
    · rw [Function.update_of_ne (Ne.symm h)]
  have hζ2_μ : ζ2 ℓ.2 = false := by
    dsimp only [ζ2]
    by_cases h : σ 1 = ℓ.2
    · rw [h, Function.update_self, hημ, hζ1_μ]; rfl
    · rw [Function.update_of_ne (Ne.symm h)]; exact hζ1_μ
  have hζ3_μ : ζ3 ℓ.2 = false := by
    dsimp only [ζ3]
    by_cases h : σ 2 = ℓ.2
    · rw [h, Function.update_self, hημ, hζ2_μ]; rfl
    · rw [Function.update_of_ne (Ne.symm h)]; exact hζ2_μ
  let y0 := dblSite4D (Nf := Nf) ℓ.1
  let y1 := condStepSite y0 (σ 0) (η (σ 0))
  let y2 := condStepSite y1 (σ 1) (η (σ 1))
  let y3 := condStepSite y2 (σ 2) (η (σ 2))
  let y4 := condStepSite y3 (σ 3) (η (σ 3))
  have hy0 : y0 = blockSite4D (Nf := Nf) ℓ.1 ζ0 := (blockSite4D_zeroParity ℓ.1).symm
  have hy1 : y1 = blockSite4D (Nf := Nf) ℓ.1 ζ1 := by
    dsimp only [y1]; rw [hy0]; exact condStepSite_blockSite4D_false_lbrc ℓ.1 _ (fun _ ↦ rfl)
  have hy2 : y2 = blockSite4D (Nf := Nf) ℓ.1 ζ2 := by
    dsimp only [y2]; rw [hy1]; exact condStepSite_blockSite4D_false_lbrc ℓ.1 _ h1_ν
  have hy3 : y3 = blockSite4D (Nf := Nf) ℓ.1 ζ3 := by
    dsimp only [y3]; rw [hy2]; exact condStepSite_blockSite4D_false_lbrc ℓ.1 _ h2_ν
  have hy4 : y4 = blockSite4D (Nf := Nf) ℓ.1 η := condStepSite_four_from_dbl_lbrc ℓ.1 η σ
  let z0 := dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)
  let z1 := condStepSite z0 (σ 0) (η (σ 0))
  let z2 := condStepSite z1 (σ 1) (η (σ 1))
  let z3 := condStepSite z2 (σ 2) (η (σ 2))
  have hz0 : z0 = shiftSite4D (shiftSite4D y0 ℓ.2) ℓ.2 :=
    (shift2_dblSite4D_lbrc hNf ℓ.1 ℓ.2).symm
  have hz1 : z1 = shiftSite4D (shiftSite4D y1 ℓ.2) ℓ.2 := by
    dsimp only [z1, y1]; rw [hz0, condStepSite_shift_shift_comm_lbrc]
  have hz2 : z2 = shiftSite4D (shiftSite4D y2 ℓ.2) ℓ.2 := by
    dsimp only [z2, y2]; rw [hz1, condStepSite_shift_shift_comm_lbrc]
  have hz3 : z3 = shiftSite4D (shiftSite4D y3 ℓ.2) ℓ.2 := by
    dsimp only [z3, y3]; rw [hz2, condStepSite_shift_shift_comm_lbrc]
  let c0 := condStepHol U y0 (σ 0) (η (σ 0))
  let c1 := condStepHol U y1 (σ 1) (η (σ 1))
  let c2 := condStepHol U y2 (σ 2) (η (σ 2))
  let c3 := condStepHol U y3 (σ 3) (η (σ 3))
  let d0 := condStepHol U z0 (σ 0) (η (σ 0))
  let d1 := condStepHol U z1 (σ 1) (η (σ 1))
  let d2 := condStepHol U z2 (σ 2) (η (σ 1 + 0) |> fun _ ↦ η (σ 2))
  have hd2_eq : d2 = condStepHol U z2 (σ 2) (η (σ 2)) := rfl
  let d3 := condStepHol U z3 (σ 3) (η (σ 3))
  let Γ0 := (1 : G) * longTwoStep U y0 ℓ.2 * (1 : G)⁻¹
  let Γ1 := ((1 : G) * c0) * longTwoStep U y1 ℓ.2 * ((1 : G) * d0)⁻¹
  let Γ2 := (((1 : G) * c0) * c1) * longTwoStep U y2 ℓ.2 * (((1 : G) * d0) * d1)⁻¹
  let Γ3 := ((((1 : G) * c0) * c1) * c2) * longTwoStep U y3 ℓ.2 *
    ((((1 : G) * d0) * d1) * condStepHol U z2 (σ 2) (η (σ 2)))⁻¹
  let Γ4 := (((((1 : G) * c0) * c1) * c2) * c3) * longTwoStep U y4 ℓ.2 *
    (((((1 : G) * d0) * d1) * condStepHol U z2 (σ 2) (η (σ 2))) * d3)⁻¹
  have hne_of_true : ∀ i : Fin 4, η (σ i) = true → σ i ≠ ℓ.2 := fun i hi heq ↦ by
    rw [heq, hημ] at hi; cases hi
  have hs0 : (d : ℝ) - charPlaq G R (Γ1⁻¹ * Γ0) ≤ 4 * δ_f := by
    have h := hstep_lasso ζ0 hζ0_μ 1 1 (σ 0) (η (σ 0)) (hne_of_true 0)
    dsimp only at h
    rw [← hy0, ← hz0] at h
    exact h
  have hs1 : (d : ℝ) - charPlaq G R (Γ2⁻¹ * Γ1) ≤ 4 * δ_f := by
    have h := hstep_lasso ζ1 hζ1_μ (1 * c0) (1 * d0) (σ 1) (η (σ 1)) (hne_of_true 1)
    dsimp only at h
    rw [← hy1, ← hz1] at h
    exact h
  have hs2 : (d : ℝ) - charPlaq G R (Γ3⁻¹ * Γ2) ≤ 4 * δ_f := by
    have h := hstep_lasso ζ2 hζ2_μ (1 * c0 * c1) (1 * d0 * d1) (σ 2) (η (σ 2)) (hne_of_true 2)
    dsimp only at h
    rw [← hy2, ← hz2] at h
    exact h
  have hs3 : (d : ℝ) - charPlaq G R (Γ4⁻¹ * Γ3) ≤ 4 * δ_f := by
    have h := hstep_lasso ζ3 hζ3_μ (1 * c0 * c1 * c2)
      (1 * d0 * d1 * condStepHol U z2 (σ 2) (η (σ 2))) (σ 3) (η (σ 3)) (hne_of_true 3)
    dsimp only at h
    rw [← hy3, ← hz3] at h
    exact h
  have hΓ4_eq : Γ4 = stapledPathHolonomy U ℓ η σ := by
    dsimp only [Γ4, c0, c1, c2, c3, d0, d1, d3]
    rw [hy4]
    unfold stapledPathHolonomy fwdTransPath
    dsimp only [y0, y1, y2, y3, z0, z1, z2, z3]
    group
  have htel : (stapledPathHolonomy U ℓ η σ)⁻¹ * longTwoStep U y0 ℓ.2 =
      ((Γ4⁻¹ * Γ3) * (Γ3⁻¹ * Γ2)) * ((Γ2⁻¹ * Γ1) * (Γ1⁻¹ * Γ0)) := by
    rw [← hΓ4_eq]; dsimp only [Γ0]; group
  rw [htel]
  have hm1 := deficit_mul_le R ((Γ4⁻¹ * Γ3) * (Γ3⁻¹ * Γ2))
    ((Γ2⁻¹ * Γ1) * (Γ1⁻¹ * Γ0))
  have hm2 := deficit_mul_le R (Γ4⁻¹ * Γ3) (Γ3⁻¹ * Γ2)
  have hm3 := deficit_mul_le R (Γ2⁻¹ * Γ1) (Γ1⁻¹ * Γ0)
  linarith

/-- Single-cell localization of Root 847's `stapledBlockKer_wire_misalignment_le`: requires `< δ_f`
    **only** on `q ∈ cellPlaqFinset ℓ.1` (zero global `fineSmallFieldEvent` premise!). -/
private lemma stapledBlockKer_localCell_wire_misalignment_le_lbrc
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker δ_f δ_w : ℝ} (ha : 0 < a_ker) (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (h512 : 512 * δ_f ≤ δ_w) :
    ∃ C_wire : ℝ, 0 < C_wire ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {β₀ : ℝ},
        1 ≤ β₀ →
        ∀ (ℓ : Link4D Nc) {U : Link4D Nf → G},
          (∀ q ∈ cellPlaqFinset (Nf := Nf) ℓ.1,
            (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U q) < δ_f) →
          (∫ V : Link4D Nc → G,
            stapledBlockKer G (Nf := Nf) (Nc := Nc)
              L.carrier.wilsonPlaq (a_ker * β₀) U V *
            { V' : Link4D Nc → G |
              δ_w ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq
                ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * V' ℓ) }.indicator
              (fun _ ↦ (1 : ℝ)) V
            ∂(linkHaar4D G Nc)) ≤
            C_wire * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀) := by
  obtain ⟨C_ball, hCb_pos, hball⟩ := simple_lie_ball_mass_ge L
  let m_L : ℕ := simpleLieDim L
  let c_w : ℝ := (1 / 8 : ℝ) * a_ker * δ_w
  have hcw_pos : 0 < c_w := by dsimp [c_w]; positivity
  let C_poly : ℝ := (m_L.factorial : ℝ) * (2 / c_w) ^ m_L
  have hCpoly_pos : 0 < C_poly := by
    dsimp [C_poly]
    have hf : (0 : ℝ) < (m_L.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m_L)
    positivity
  let C_wire : ℝ := (Real.exp 2 / C_ball) * (1 + a_ker) ^ m_L * C_poly
  have hCwire_pos : 0 < C_wire := by dsimp [C_wire]; positivity
  refine ⟨C_wire, hCwire_pos, fun {Nc Nf} _ _ hNf {β₀} hβ1 ℓ {U} hU_cell ↦ ?_⟩
  let s := L.carrier.wilsonPlaq
  let R := L.carrier.rep
  let d := L.repDim
  let a : ℝ := a_ker * β₀
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hs_cont : Continuous s := L.carrier.continuous_wilsonPlaq
  let L0 : G := longTwoStep U (dblSite4D (Nf := Nf) ℓ.1) ℓ.2
  let defU : G → ℝ := fun v ↦ (d : ℝ) - s (L0⁻¹ * v)
  have hdefU_c : Continuous defU :=
    continuous_const.sub (hs_cont.comp (continuous_const.mul continuous_id))
  let h_ch : G → ℝ := fun v ↦ Real.exp ((a / 2) * (defU v - δ_w))
  have hh_ch_c : Continuous h_ch :=
    Real.continuous_exp.comp (continuous_const.mul (hdefU_c.sub continuous_const))
  let E_bad : Set (Link4D Nc → G) := { V' | δ_w ≤ defU (V' ℓ) }
  have hEb_m : MeasurableSet E_bad :=
    isClosed_Ici.measurableSet.preimage (hdefU_c.comp (continuous_apply ℓ)).measurable
  have hK_c : Continuous (fun V : Link4D Nc → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) :=
    (CovariantStapledBlockGauge4D.continuous_stapledBlockKer G
      (Nf := Nf) (Nc := Nc) hs_cont a).comp
      ((continuous_const : Continuous fun _ : Link4D Nc → G ↦ U).prodMk continuous_id)
  have hint_lhs : Integrable
      (fun V : Link4D Nc → G ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
          E_bad.indicator (fun _ ↦ (1 : ℝ)) V)
      (linkHaar4D G Nc) := by
    have heq : (fun V : Link4D Nc → G ↦
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
            E_bad.indicator (fun _ ↦ (1 : ℝ)) V) =
        E_bad.indicator (fun V ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) := by
      funext V
      by_cases h : V ∈ E_bad
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    rw [heq]
    have : IsProbabilityMeasure (linkHaar4D G Nc) := linkHaar4D_isProbabilityMeasure G Nc
    exact (hK_c.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hEb_m
  have hint_rhs : Integrable
      (fun V : Link4D Nc → G ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * h_ch (V ℓ))
      (linkHaar4D G Nc) := by
    have : IsProbabilityMeasure (linkHaar4D G Nc) := linkHaar4D_isProbabilityMeasure G Nc
    exact (hK_c.mul (hh_ch_c.comp (continuous_apply ℓ))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hchern_le : (∫ V : Link4D Nc → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
          E_bad.indicator (fun _ ↦ (1 : ℝ)) V ∂(linkHaar4D G Nc)) ≤
      ∫ V : Link4D Nc → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * h_ch (V ℓ)
        ∂(linkHaar4D G Nc) := by
    refine integral_mono hint_lhs hint_rhs fun V ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (stapledBlockKer_pos G hs_cont a U V).le
    by_cases hV : V ∈ E_bad
    · rw [Set.indicator_of_mem hV]
      have hge0 : 0 ≤ (a / 2) * (defU (V ℓ) - δ_w) :=
        mul_nonneg (by linarith) (sub_nonneg.mpr hV)
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr hge0
    · rw [Set.indicator_of_notMem hV]; exact (Real.exp_pos _).le
  have hpi_eq : (∫ V : Link4D Nc → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * h_ch (V ℓ)
        ∂(linkHaar4D G Nc)) =
      ∫ v : G, stapledLinkKer G s a U ℓ v * h_ch v ∂(probHaar G) := by
    let f_fac : Link4D Nc → G → ℝ := fun ℓ' v ↦
      if ℓ' = ℓ then stapledLinkKer G s a U ℓ' v * h_ch v
      else stapledLinkKer G s a U ℓ' v
    have hfac_c : ∀ ℓ' : Link4D Nc, Continuous (f_fac ℓ') := fun ℓ' ↦ by
      have hact_c : Continuous (fun v : G ↦ stapledLinkAct s a U ℓ' v) := by
        have heq_a : (fun v : G ↦ stapledLinkAct s a U ℓ' v) =
            fun v ↦ (a / 192) * ∑ η ∈ faceOffsets4D ℓ'.2, ∑ σ : Equiv.Perm (Fin 4),
              s ((stapledPathHolonomy U ℓ' η σ)⁻¹ * v) :=
          funext (stapledLinkAct_def s a U ℓ')
        rw [heq_a]
        exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
          continuous_finsetSum _ fun σ _ ↦ hs_cont.comp (continuous_const.mul continuous_id))
      have hker_c : Continuous (fun v : G ↦ stapledLinkKer G s a U ℓ' v) :=
        (Real.continuous_exp.comp hact_c).div_const _
      dsimp only [f_fac]; split_ifs
      · exact hker_c.mul hh_ch_c
      · exact hker_c
    have hprod_pt : ∀ V : Link4D Nc → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * h_ch (V ℓ) =
          ∏ ℓ' : Link4D Nc, f_fac ℓ' (V ℓ') := fun V ↦ by
      unfold stapledBlockKer
      rw [← Finset.prod_erase_mul Finset.univ (fun ℓ' ↦ stapledLinkKer G s a U ℓ' (V ℓ'))
            (Finset.mem_univ ℓ),
        ← Finset.prod_erase_mul Finset.univ (fun ℓ' ↦ f_fac ℓ' (V ℓ'))
            (Finset.mem_univ ℓ)]
      have her : (∏ ℓ' ∈ Finset.univ.erase ℓ, f_fac ℓ' (V ℓ')) =
          ∏ ℓ' ∈ Finset.univ.erase ℓ, stapledLinkKer G s a U ℓ' (V ℓ') :=
        Finset.prod_congr rfl fun ℓ' hℓ' ↦ by
          simp [f_fac, (Finset.mem_erase.mp hℓ').1]
      rw [her]; dsimp only [f_fac]; simp only [↓reduceIte, mul_assoc]
    simp_rw [hprod_pt]
    unfold linkHaar4D
    have : IsProbabilityMeasure (probHaar G) := ⟨probHaar_univ G⟩
    rw [integral_fintype_pi_prod (probHaar G) f_fac hfac_c,
      ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ ℓ)]
    have her1 :
        (∏ ℓ' ∈ Finset.univ.erase ℓ, ∫ v : G, f_fac ℓ' v ∂(probHaar G)) = 1 :=
      Finset.prod_eq_one fun ℓ' hℓ' ↦ by
        have hfeq : f_fac ℓ' = fun v ↦ stapledLinkKer G s a U ℓ' v := by
          funext v; simp [f_fac, (Finset.mem_erase.mp hℓ').1]
        rw [hfeq]; exact integral_stapledLinkKer G hs_cont a U ℓ'
    rw [her1, one_mul]; congr 1; funext v; simp [f_fac]
  have hU_le : ∀ q ∈ cellPlaqFinset (Nf := Nf) ℓ.1,
      (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q) ≤ δ_f :=
    fun q hq ↦ (hU_cell q hq).le
  have hact_bds : ∀ v : G,
      a * (d : ℝ) - 128 * a * δ_f - 2 * a * defU v ≤ stapledLinkAct s a U ℓ v ∧
      stapledLinkAct s a U ℓ v ≤
        a * (d : ℝ) - (a / 2) * defU v + 64 * a * δ_f := fun v ↦ by
    rw [stapledLinkAct_def]
    have hcard_η : ((faceOffsets4D ℓ.2).card : ℝ) = 8 := by
      exact_mod_cast card_faceOffsets4D ℓ.2
    have hcard_σ : (Fintype.card (Equiv.Perm (Fin 4)) : ℝ) = 24 := by
      have hc : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
      exact_mod_cast hc
    have hlo_term : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        (d : ℝ) - 128 * δ_f - 2 * defU v ≤
          s ((stapledPathHolonomy U ℓ η σ)⁻¹ * v) := fun η hη σ ↦ by
      let Γ := stapledPathHolonomy U ℓ η σ
      have hl := stapledPathHolonomy_localCell_corner_deficit_le_lbrc R hNf hδf.le ℓ hU_le hη σ
      have hm := deficit_mul_le R (Γ⁻¹ * L0) (L0⁻¹ * v)
      have hprod : (Γ⁻¹ * L0) * (L0⁻¹ * v) = Γ⁻¹ * v := by group
      rw [hprod] at hm
      change (d : ℝ) - s (Γ⁻¹ * v) ≤ 2 * ((d : ℝ) - s (Γ⁻¹ * L0)) + 2 * defU v at hm
      change (d : ℝ) - s (Γ⁻¹ * L0) ≤ 64 * δ_f at hl
      linarith
    have hhi_term : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        s ((stapledPathHolonomy U ℓ η σ)⁻¹ * v) ≤
          (d : ℝ) - (1 / 2 : ℝ) * defU v + 64 * δ_f := fun η hη σ ↦ by
      let Γ := stapledPathHolonomy U ℓ η σ
      have hl := stapledPathHolonomy_localCell_corner_deficit_le_lbrc R hNf hδf.le ℓ hU_le hη σ
      have hinv : L0⁻¹ * Γ = (Γ⁻¹ * L0)⁻¹ := by group
      have hl' : (d : ℝ) - charPlaq G R (L0⁻¹ * Γ) ≤ 64 * δ_f := by
        rw [hinv, charPlaq_inv G R]; exact hl
      have hm := deficit_mul_le R (L0⁻¹ * Γ) (Γ⁻¹ * v)
      have hprod : (L0⁻¹ * Γ) * (Γ⁻¹ * v) = L0⁻¹ * v := by group
      rw [hprod] at hm
      change defU v ≤ 2 * ((d : ℝ) - charPlaq G R (L0⁻¹ * Γ)) +
        2 * ((d : ℝ) - s (Γ⁻¹ * v)) at hm
      linarith
    have hsum_lo : 192 * ((d : ℝ) - 128 * δ_f - 2 * defU v) ≤
        ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          s ((stapledPathHolonomy U ℓ η σ)⁻¹ * v) := by
      calc 192 * ((d : ℝ) - 128 * δ_f - 2 * defU v)
          = ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4),
              ((d : ℝ) - 128 * δ_f - 2 * defU v) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_η, hcard_σ]; ring
        _ ≤ _ := Finset.sum_le_sum fun η hη ↦
            Finset.sum_le_sum fun σ _ ↦ hlo_term η hη σ
    have hsum_hi : (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          s ((stapledPathHolonomy U ℓ η σ)⁻¹ * v)) ≤
        192 * ((d : ℝ) - (1 / 2 : ℝ) * defU v + 64 * δ_f) := by
      calc (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            s ((stapledPathHolonomy U ℓ η σ)⁻¹ * v))
          ≤ ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4),
              ((d : ℝ) - (1 / 2 : ℝ) * defU v + 64 * δ_f) :=
            Finset.sum_le_sum fun η hη ↦ Finset.sum_le_sum fun σ _ ↦ hhi_term η hη σ
        _ = 192 * ((d : ℝ) - (1 / 2 : ℝ) * defU v + 64 * δ_f) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_η, hcard_σ]; ring
    have ha192 : 0 ≤ a / 192 := by positivity
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hsum_lo ha192],
      by linarith [mul_le_mul_of_nonneg_left hsum_hi ha192]⟩
  let r_b : ℝ := (1 + a)⁻¹
  have hrb_pos : 0 < r_b := inv_pos.mpr (by linarith)
  have hrb_le1 : r_b ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hnorm_ge : C_ball * r_b ^ m_L * Real.exp (a * (d : ℝ) - 128 * a * δ_f - 2) ≤
      stapledLinkNorm G s a U ℓ := by
    unfold stapledLinkNorm
    have hmp : MeasurePreserving (fun g : G ↦ L0 * g) (probHaar G) (probHaar G) := by
      simpa only [mul_one] using measurePreserving_bilateral_mul G L0 1
    have hact_c : Continuous (fun v : G ↦ Real.exp (stapledLinkAct s a U ℓ v)) := by
      refine Real.continuous_exp.comp ?_
      have heq_a : stapledLinkAct s a U ℓ =
          fun v ↦ (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            s ((stapledPathHolonomy U ℓ η σ)⁻¹ * v) := funext (stapledLinkAct_def s a U ℓ)
      rw [heq_a]
      exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
        continuous_finsetSum _ fun σ _ ↦ hs_cont.comp (continuous_const.mul continuous_id))
    have hshift_int : (∫ v : G, Real.exp (stapledLinkAct s a U ℓ v) ∂(probHaar G)) =
        ∫ g : G, Real.exp (stapledLinkAct s a U ℓ (L0 * g)) ∂(probHaar G) := by
      have hsm : AEStronglyMeasurable (fun v : G ↦ Real.exp (stapledLinkAct s a U ℓ v))
          (Measure.map (fun g : G ↦ L0 * g) (probHaar G)) := by
        rw [hmp.map_eq]; exact hact_c.aestronglyMeasurable
      have hm := integral_map (μ := probHaar G) hmp.measurable.aemeasurable hsm
      rwa [hmp.map_eq] at hm
    rw [hshift_int]
    let B_b : Set G := { g : G | (d : ℝ) - s g < r_b ^ 2 }
    have hBb_m : MeasurableSet B_b :=
      (isOpen_lt (continuous_const.sub hs_cont) continuous_const).measurableSet
    have : IsProbabilityMeasure (probHaar G) := ⟨probHaar_univ G⟩
    have hint_g : Integrable (fun g : G ↦ Real.exp (stapledLinkAct s a U ℓ (L0 * g)))
        (probHaar G) :=
      (hact_c.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_ind : Integrable
        (B_b.indicator fun _ : G ↦ Real.exp (a * (d : ℝ) - 128 * a * δ_f - 2))
        (probHaar G) := (integrable_const _).indicator hBb_m
    have hpt_ge : ∀ g : G,
        B_b.indicator (fun _ : G ↦ Real.exp (a * (d : ℝ) - 128 * a * δ_f - 2)) g ≤
          Real.exp (stapledLinkAct s a U ℓ (L0 * g)) := fun g ↦ by
      by_cases hg : g ∈ B_b
      · rw [Set.indicator_of_mem hg]
        refine Real.exp_le_exp.mpr ?_
        have hlo := (hact_bds (L0 * g)).1
        have hdef_eq : defU (L0 * g) = (d : ℝ) - s g := by
          dsimp only [defU]; rw [inv_mul_cancel_left]
        rw [hdef_eq] at hlo
        have hsq_le : r_b ^ 2 ≤ r_b := by nlinarith
        have hdef_lt : (d : ℝ) - s g < r_b := lt_of_lt_of_le hg hsq_le
        have har_le : a * r_b ≤ 1 := by
          dsimp only [r_b]; rw [← div_eq_mul_inv]
          exact div_le_one_of_le₀ (by linarith) (by linarith)
        have h2a : 2 * a * ((d : ℝ) - s g) ≤ 2 := by nlinarith
        linarith
      · rw [Set.indicator_of_notMem hg]; exact (Real.exp_pos _).le
    have hmono := integral_mono hint_ind hint_g hpt_ge
    rw [MeasureTheory.integral_indicator_const _ hBb_m, smul_eq_mul,
      MeasureTheory.measureReal_def] at hmono
    exact (mul_le_mul_of_nonneg_right (hball r_b hrb_pos hrb_le1)
      (Real.exp_pos (a * (d : ℝ) - 128 * a * δ_f - 2)).le).trans hmono
  have hnum_le : (∫ v : G,
        Real.exp (stapledLinkAct s a U ℓ v) * h_ch v ∂(probHaar G)) ≤
      Real.exp (a * (d : ℝ) + 64 * a * δ_f - (a / 2) * δ_w) := by
    have : IsProbabilityMeasure (probHaar G) := ⟨probHaar_univ G⟩
    have hact_c : Continuous (fun v : G ↦ Real.exp (stapledLinkAct s a U ℓ v) * h_ch v) := by
      refine (Real.continuous_exp.comp ?_).mul hh_ch_c
      have heq_a : stapledLinkAct s a U ℓ =
          fun v ↦ (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            s ((stapledPathHolonomy U ℓ η σ)⁻¹ * v) := funext (stapledLinkAct_def s a U ℓ)
      rw [heq_a]
      exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
        continuous_finsetSum _ fun σ _ ↦ hs_cont.comp (continuous_const.mul continuous_id))
    have hint_n : Integrable
        (fun v : G ↦ Real.exp (stapledLinkAct s a U ℓ v) * h_ch v) (probHaar G) :=
      hact_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpt_n : ∀ v : G,
        Real.exp (stapledLinkAct s a U ℓ v) * h_ch v ≤
          Real.exp (a * (d : ℝ) + 64 * a * δ_f - (a / 2) * δ_w) := fun v ↦ by
      dsimp only [h_ch]; rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(hact_bds v).2])
    have hm := integral_mono hint_n (integrable_const _) hpt_n
    rwa [integral_const, probReal_univ, one_smul] at hm
  have hker_int_le : (∫ v : G, stapledLinkKer G s a U ℓ v * h_ch v ∂(probHaar G)) ≤
      C_wire * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀) := by
    have hrew_k : (fun v : G ↦ stapledLinkKer G s a U ℓ v * h_ch v) =
        fun v ↦ (Real.exp (stapledLinkAct s a U ℓ v) * h_ch v) /
          stapledLinkNorm G s a U ℓ := by funext v; unfold stapledLinkKer; ring
    rw [hrew_k, integral_div]
    have hden_lb_pos : 0 < C_ball * r_b ^ m_L *
        Real.exp (a * (d : ℝ) - 128 * a * δ_f - 2) := by positivity
    have hdiv1 : (∫ v : G, Real.exp (stapledLinkAct s a U ℓ v) * h_ch v ∂(probHaar G)) /
          stapledLinkNorm G s a U ℓ ≤
        Real.exp (a * (d : ℝ) + 64 * a * δ_f - (a / 2) * δ_w) /
          (C_ball * r_b ^ m_L * Real.exp (a * (d : ℝ) - 128 * a * δ_f - 2)) :=
      (div_le_div_of_nonneg_right hnum_le (stapledLinkNorm_pos G hs_cont a U ℓ).le).trans
        (div_le_div_of_nonneg_left (Real.exp_pos _).le hden_lb_pos hnorm_ge)
    have hdiv_simp : Real.exp (a * (d : ℝ) + 64 * a * δ_f - (a / 2) * δ_w) /
          (C_ball * r_b ^ m_L * Real.exp (a * (d : ℝ) - 128 * a * δ_f - 2)) =
        (Real.exp 2 / C_ball) * (1 + a) ^ m_L *
          Real.exp (192 * a * δ_f - (a / 2) * δ_w) := by
      dsimp only [r_b]; rw [inv_pow]
      have hexp_split : Real.exp (a * (d : ℝ) + 64 * a * δ_f - (a / 2) * δ_w) =
          Real.exp (a * (d : ℝ) - 128 * a * δ_f - 2) * Real.exp 2 *
            Real.exp (192 * a * δ_f - (a / 2) * δ_w) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [hexp_split]
      have hne_e : Real.exp (a * (d : ℝ) - 128 * a * δ_f - 2) ≠ 0 := (Real.exp_pos _).ne'
      have hne_p : (1 + a) ^ m_L ≠ 0 := pow_ne_zero m_L (by linarith)
      field_simp [hCb_pos.ne', hne_e, hne_p]
    rw [hdiv_simp] at hdiv1
    have hexp_rate : Real.exp (192 * a * δ_f - (a / 2) * δ_w) ≤ Real.exp (-(β₀ * c_w)) :=
      Real.exp_le_exp.mpr (by dsimp only [a, c_w]; nlinarith)
    have h1a_le : (1 + a) ^ m_L ≤ (1 + a_ker) ^ m_L * β₀ ^ m_L := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) (by dsimp only [a]; nlinarith) m_L
    have hpow_exp : β₀ ^ m_L * Real.exp (-(β₀ * c_w)) ≤
        C_poly * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀) := by
      have hx_nn : 0 ≤ (c_w / 2) * β₀ := by positivity
      have hterm : ((c_w / 2) * β₀) ^ m_L / (m_L.factorial : ℝ) ≤
          Real.exp ((c_w / 2) * β₀) := by
        have hsum := Real.sum_le_exp_of_nonneg hx_nn (m_L + 1)
        have hmem : m_L ∈ Finset.range (m_L + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_self m_L)
        have hle := Finset.single_le_sum (fun i _ ↦ by positivity :
          ∀ i ∈ Finset.range (m_L + 1),
            0 ≤ ((c_w / 2) * β₀) ^ i / (i.factorial : ℝ)) hmem
        linarith
      have hfac_pos : (0 : ℝ) < (m_L.factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos m_L)
      have hpow_le : (c_w / 2) ^ m_L * β₀ ^ m_L ≤
          (m_L.factorial : ℝ) * Real.exp ((c_w / 2) * β₀) := by
        rw [← mul_pow]; linarith [(div_le_iff₀ hfac_pos).mp hterm]
      have hcw2_pos : 0 < (c_w / 2) ^ m_L := pow_pos (by linarith) m_L
      have hβ_pow : β₀ ^ m_L ≤ C_poly * Real.exp ((c_w / 2) * β₀) := by
        have hinv : ((c_w / 2) ^ m_L)⁻¹ = (2 / c_w) ^ m_L := by rw [← inv_pow, inv_div]
        have hm := mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr hcw2_pos.le)
        rw [← mul_assoc, inv_mul_cancel₀ hcw2_pos.ne', one_mul, hinv] at hm
        dsimp only [C_poly]; linarith
      calc β₀ ^ m_L * Real.exp (-(β₀ * c_w))
          ≤ (C_poly * Real.exp ((c_w / 2) * β₀)) * Real.exp (-(β₀ * c_w)) :=
            mul_le_mul_of_nonneg_right hβ_pow (Real.exp_pos _).le
        _ = C_poly * (Real.exp ((c_w / 2) * β₀) * Real.exp (-(β₀ * c_w))) := by ring
        _ = C_poly * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀) := by
            rw [← Real.exp_add]; congr 2; dsimp only [c_w]; ring
    have hstep1 : (Real.exp 2 / C_ball) * (1 + a) ^ m_L *
          Real.exp (192 * a * δ_f - (a / 2) * δ_w) ≤
        (Real.exp 2 / C_ball) * ((1 + a_ker) ^ m_L * β₀ ^ m_L) *
          Real.exp (-(β₀ * c_w)) := by
      have hm1 := mul_le_mul h1a_le hexp_rate (Real.exp_pos _).le (by positivity)
      have hm2 := mul_le_mul_of_nonneg_left hm1
        (div_nonneg (Real.exp_pos 2).le hCb_pos.le)
      linarith
    have hstep2 : (Real.exp 2 / C_ball) * ((1 + a_ker) ^ m_L * β₀ ^ m_L) *
          Real.exp (-(β₀ * c_w)) ≤
        C_wire * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀) := by
      have hm := mul_le_mul_of_nonneg_left hpow_exp
        (by positivity : 0 ≤ (Real.exp 2 / C_ball) * (1 + a_ker) ^ m_L)
      dsimp only [C_wire]; linarith
    exact hdiv1.trans (hstep1.trans hstep2)
  rw [hpi_eq] at hchern_le
  exact hchern_le.trans hker_int_le

theorem measurableSet_cellBadStepEvent
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (δ_f δ_w : ℝ) (z : Site4D Nc) :
    MeasurableSet (cellBadStepEvent L hNf δ_f δ_w z) := by
  let s := L.carrier.wilsonPlaq
  have hs_c : Continuous s := L.carrier.continuous_wilsonPlaq
  have heq : cellBadStepEvent L hNf δ_f δ_w z =
      (⋃ q ∈ cellPlaqFinset (Nf := Nf) z,
        { p : (Link4D Nc → G) × (Link4D Nf → G) |
          δ_f ≤ (L.repDim : ℝ) - s (plaquetteHolonomy4D p.2 q) }) ∪
      (⋃ μ : Fin 4,
        { p : (Link4D Nc → G) × (Link4D Nf → G) |
          δ_w ≤ (L.repDim : ℝ) -
            s ((longTwoStep p.2 (dblSite4D z) μ)⁻¹ * p.1 (z, μ)) }) := by
    dsimp only [s]; ext p; simp [cellBadStepEvent]
  rw [heq]
  refine MeasurableSet.union (Finset.measurableSet_biUnion _ fun q _ ↦ ?_)
    (MeasurableSet.iUnion fun μ ↦ ?_)
  · have hc : Continuous (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
        (L.repDim : ℝ) - s (plaquetteHolonomy4D p.2 q)) :=
      continuous_const.sub (hs_c.comp ((continuous_plaquetteHolonomy4D G q).comp continuous_snd))
    exact isClosed_Ici.measurableSet.preimage hc.measurable
  · unfold longTwoStep
    let e1 : Link4D Nf := (dblSite4D (Nf := Nf) z, μ)
    let e2 : Link4D Nf := (shiftSite4D (dblSite4D (Nf := Nf) z) μ, μ)
    have hc : Continuous (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
        (L.repDim : ℝ) - s (((p.2 e1 * p.2 e2)⁻¹) * p.1 (z, μ))) :=
      continuous_const.sub (hs_c.comp
        ((((continuous_apply e1).comp continuous_snd).mul
          ((continuous_apply e2).comp continuous_snd)).inv.mul
          ((continuous_apply (z, μ)).comp continuous_fst)))
    exact isClosed_Ici.measurableSet.preimage hc.measurable

/-- **`LBRC3a` (`perCell_badStepEvent_prob_le`):**
    **`|Nc|`-free per-cell activity bound** (`HANDOFF` §19 polymer activity input): across every
    compact connected simple Lie group `(G, L)`, every `0 < a_ker`, and every `0 < δ_f, δ_w` with
    `512 * δ_f ≤ δ_w`, there exist `C_lf > 0` and `c_lf > 0` (depending only on
    `(G, L, a_ker, δ_f, δ_w)`, **strictly independent of `Nc` and `β₀`**!) such that for every
    base torus `Nc`, every `1 ≤ β₀`, and **every single coarse cell `z : Site4D Nc`**:
    `iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc 1
      ((cellBadStepEvent L (fun _ ↦ rfl) δ_f δ_w z).indicator fun _ ↦ 1) ≤
        C_lf * Real.exp (-c_lf * β₀)` (**zero `|Nc|` factor!**). -/
theorem perCell_badStepEvent_prob_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker δ_f δ_w : ℝ} (ha : 0 < a_ker) (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (h512 : 512 * δ_f ≤ δ_w) :
    ∃ C_lf c_lf : ℝ, 0 < C_lf ∧ 0 < c_lf ∧
      ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {β₀ : ℝ},
        1 ≤ β₀ →
        ∀ z : Site4D Nc,
          iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc 1
            ((cellBadStepEvent L (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) δ_f δ_w z).indicator
              fun _ ↦ (1 : ℝ)) ≤
            C_lf * Real.exp (-c_lf * β₀) := by
  obtain ⟨C_peierls, hCp_pos, hpeierls_cell⟩ := block2_largeField_wilsonProb4D_le L hδf
  obtain ⟨C_wire, hCw_pos, hwire_cell⟩ :=
    stapledBlockKer_localCell_wire_misalignment_le_lbrc L ha hδf hδw h512
  let C_lf : ℝ := C_peierls + 4 * C_wire
  let c_lf : ℝ := min (δ_f / 2) ((1 / 16 : ℝ) * a_ker * δ_w)
  have hClf_pos : 0 < C_lf := by dsimp [C_lf]; positivity
  have hclf_pos : 0 < c_lf := lt_min (by positivity) (by positivity)
  refine ⟨C_lf, c_lf, hClf_pos, hclf_pos, fun Nc _ {β₀} hβ1 z ↦ ?_⟩
  let Nf := scaleBox4D 1 Nc
  have hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ := fun _ ↦ rfl
  let s := L.carrier.wilsonPlaq
  let d := L.repDim
  let aSeq : ℕ → ℝ := fun _ ↦ a_ker * β₀
  have hs_cont : Continuous s := L.carrier.continuous_wilsonPlaq
  let E_z := cellBadStepEvent L hNf δ_f δ_w z
  have hEz_m : MeasurableSet E_z := measurableSet_cellBadStepEvent L hNf δ_f δ_w z
  let P_bad : Plaquette4D Nf → Set (Link4D Nf → G) := fun q ↦
    { U | δ_f ≤ (d : ℝ) - s (plaquetteHolonomy4D U q) }
  have hPbad_m : ∀ q : Plaquette4D Nf, MeasurableSet (P_bad q) := fun q ↦
    isClosed_Ici.measurableSet.preimage
      (continuous_const.sub (hs_cont.comp (continuous_plaquetteHolonomy4D G q))).measurable
  let S_cell_sf : Set (Link4D Nf → G) :=
    { U | ∀ q ∈ cellPlaqFinset (Nf := Nf) z, (d : ℝ) - s (plaquetteHolonomy4D U q) < δ_f }
  have hScell_m : MeasurableSet S_cell_sf := by
    have heq : S_cell_sf = ⋂ q ∈ cellPlaqFinset (Nf := Nf) z, (P_bad q)ᶜ := by
      ext U; simp [S_cell_sf, P_bad]
    rw [heq]; exact Finset.measurableSet_biInter _ fun q _ ↦ (hPbad_m q).compl
  let W_z : Fin 4 → Set ((Link4D Nc → G) × (Link4D Nf → G)) := fun μ ↦
    { p | p.2 ∈ S_cell_sf ∧
      δ_w ≤ (d : ℝ) - s ((longTwoStep p.2 (dblSite4D z) μ)⁻¹ * p.1 (z, μ)) }
  have hWz_m : ∀ μ : Fin 4, MeasurableSet (W_z μ) := fun μ ↦ by
    dsimp only [W_z]; unfold longTwoStep
    let e1 : Link4D Nf := (dblSite4D (Nf := Nf) z, μ)
    let e2 : Link4D Nf := (shiftSite4D (dblSite4D (Nf := Nf) z) μ, μ)
    have hc : Continuous (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
        (d : ℝ) - s (((p.2 e1 * p.2 e2)⁻¹) * p.1 (z, μ))) :=
      continuous_const.sub (hs_cont.comp
        ((((continuous_apply e1).comp continuous_snd).mul
          ((continuous_apply e2).comp continuous_snd)).inv.mul
          ((continuous_apply (z, μ)).comp continuous_fst)))
    exact (hScell_m.preimage measurable_snd).inter
      (isClosed_Ici.measurableSet.preimage hc.measurable)
  have hpt_cov : ∀ p : (Link4D Nc → G) × (Link4D Nf → G),
      E_z.indicator (fun _ ↦ (1 : ℝ)) p ≤
        (∑ q ∈ cellPlaqFinset (Nf := Nf) z, (P_bad q).indicator (fun _ ↦ (1 : ℝ)) p.2) +
          ∑ μ : Fin 4, (W_z μ).indicator (fun _ ↦ (1 : ℝ)) p := fun p ↦ by
    have hs1_nn : 0 ≤ ∑ q ∈ cellPlaqFinset (Nf := Nf) z,
        (P_bad q).indicator (fun _ ↦ (1 : ℝ)) p.2 :=
      Finset.sum_nonneg fun q _ ↦ by
        by_cases h : p.2 ∈ P_bad q
        · rw [Set.indicator_of_mem h]; exact zero_le_one
        · rw [Set.indicator_of_notMem h]
    have hs2_nn : 0 ≤ ∑ μ : Fin 4, (W_z μ).indicator (fun _ ↦ (1 : ℝ)) p :=
      Finset.sum_nonneg fun μ _ ↦ by
        by_cases h : p ∈ W_z μ
        · rw [Set.indicator_of_mem h]; exact zero_le_one
        · rw [Set.indicator_of_notMem h]
    by_cases hp : p ∈ E_z
    · rw [Set.indicator_of_mem hp]
      by_cases hU : p.2 ∈ S_cell_sf
      · rcases hp with ⟨q, hq, hdef⟩ | ⟨μ, hμ⟩
        · exact absurd hdef (not_le.mpr (hU q hq))
        · have hm0 : p ∈ W_z μ := ⟨hU, hμ⟩
          have h1 : (1 : ℝ) ≤ ∑ ν : Fin 4, (W_z ν).indicator (fun _ ↦ (1 : ℝ)) p := by
            have hs0 := Finset.single_le_sum
              (f := fun ν : Fin 4 ↦ (W_z ν).indicator (fun _ ↦ (1 : ℝ)) p)
              (fun ν _ ↦ by
                by_cases h : p ∈ W_z ν
                · rw [Set.indicator_of_mem h]; exact zero_le_one
                · rw [Set.indicator_of_notMem h])
              (Finset.mem_univ μ)
            rwa [Set.indicator_of_mem hm0] at hs0
          linarith
      · have hex : ∃ q ∈ cellPlaqFinset (Nf := Nf) z, p.2 ∈ P_bad q := by
          change ¬ ∀ q ∈ cellPlaqFinset (Nf := Nf) z,
            (d : ℝ) - s (plaquetteHolonomy4D p.2 q) < δ_f at hU
          simp only [not_forall, not_lt] at hU
          obtain ⟨q, hq, hge⟩ := hU
          exact ⟨q, hq, hge⟩
        obtain ⟨q₀, hq₀, hm0⟩ := hex
        have h1 : (1 : ℝ) ≤ ∑ q ∈ cellPlaqFinset (Nf := Nf) z,
            (P_bad q).indicator (fun _ ↦ (1 : ℝ)) p.2 := by
          have hs0 := Finset.single_le_sum
            (f := fun q ↦ (P_bad q).indicator (fun _ ↦ (1 : ℝ)) p.2)
            (fun q _ ↦ by
              by_cases h : p.2 ∈ P_bad q
              · rw [Set.indicator_of_mem h]; exact zero_le_one
              · rw [Set.indicator_of_notMem h])
            hq₀
          rwa [Set.indicator_of_mem hm0] at hs0
        linarith
    · rw [Set.indicator_of_notMem hp]; linarith
  have hB_c : Continuous (iterTowerBoltzmann4D G s aSeq β₀ Nc 1) :=
    (continuous_iterTowerKerProd G hs_cont aSeq Nc 1).mul
      ((continuous_wilsonBoltzmann4D G hs_cont β₀).comp (continuous_towerTopConfig 1))
  have : IsProbabilityMeasure (towerHaar4D G Nc 1) := instIsProbTowerHaar4D G Nc 1
  have hint_ind : ∀ {A : Set (ScaleTower4D G Nc 1)}, MeasurableSet A →
      Integrable (fun p : ScaleTower4D G Nc 1 ↦
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p * A.indicator (fun _ ↦ (1 : ℝ)) p)
        (towerHaar4D G Nc 1) := fun {A} hA ↦ by
    have heq : (fun p : ScaleTower4D G Nc 1 ↦
          iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p * A.indicator (fun _ ↦ (1 : ℝ)) p) =
        A.indicator (iterTowerBoltzmann4D G s aSeq β₀ Nc 1) := by
      funext p
      by_cases h : p ∈ A
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    rw [heq]
    exact (hB_c.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hA
  have hZ_pos : 0 < wilsonPartition4D G s β₀ Nf := wilsonPartition4D_pos G hs_cont β₀ Nf
  have hZ_eq := iterTowerBoltzmann4D_partition_eq G hs_cont aSeq β₀ Nc 1
  have hplaq_term : ∀ q ∈ cellPlaqFinset (Nf := Nf) z,
      (∫ p : ScaleTower4D G Nc 1,
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p *
          (Prod.snd ⁻¹' (P_bad q) : Set (ScaleTower4D G Nc 1)).indicator
            (fun _ ↦ (1 : ℝ)) p ∂(towerHaar4D G Nc 1)) =
      wilsonProb4D G s β₀ Nf (P_bad q) * wilsonPartition4D G s β₀ Nf := fun q _ ↦ by
    have hl := iterTowerExpect4D_indicator_topConfig_eq_ymExpect4D G hs_cont aSeq β₀ Nc 1
      (hPbad_m q) (continuous_const : Continuous fun _ : Link4D Nf → G ↦ (1 : ℝ))
    have hpre_eq : (fun p : ScaleTower4D G Nc 1 ↦
          (Prod.snd ⁻¹' (P_bad q) : Set (ScaleTower4D G Nc 1)).indicator
            (fun _ ↦ (1 : ℝ)) p) =
        fun tr ↦ (P_bad q).indicator (fun _ ↦ (1 : ℝ)) (towerTopConfig 1 tr) := by
      funext p
      have htop : towerTopConfig 1 p = p.2 := rfl
      rw [htop]
      by_cases h : p.2 ∈ P_bad q
      · have hp' : p ∈ (Prod.snd ⁻¹' (P_bad q) : Set (ScaleTower4D G Nc 1)) := h
        rw [Set.indicator_of_mem hp', Set.indicator_of_mem h]
      · have hp' : p ∉ (Prod.snd ⁻¹' (P_bad q) : Set (ScaleTower4D G Nc 1)) := h
        rw [Set.indicator_of_notMem hp', Set.indicator_of_notMem h]
    rw [← hpre_eq] at hl
    unfold iterTowerExpect4D at hl
    rw [hZ_eq] at hl
    have hnum_eq := (div_eq_iff hZ_pos.ne').mp hl
    rw [hnum_eq]
    congr 1
    unfold ymExpect4D wilsonProb4D
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    dsimp only
    by_cases h : U ∈ P_bad q
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
  have hwire_term : ∀ μ : Fin 4,
      (∫ p : ScaleTower4D G Nc 1,
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p *
          (W_z μ).indicator (fun _ ↦ (1 : ℝ)) p ∂(towerHaar4D G Nc 1)) ≤
        C_wire * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀) *
          wilsonPartition4D G s β₀ Nf := fun μ ↦ by
    have hint_w := hint_ind (hWz_m μ)
    let μ_c := linkHaar4D G Nc
    let μ_f := linkHaar4D G Nf
    change (∫ p : (Link4D Nc → G) × (Link4D Nf → G),
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p *
          (W_z μ).indicator (fun _ ↦ (1 : ℝ)) p ∂(μ_c.prod μ_f)) ≤ _
    change Integrable (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p *
          (W_z μ).indicator (fun _ ↦ (1 : ℝ)) p) (μ_c.prod μ_f) at hint_w
    rw [MeasureTheory.integral_prod_symm _ hint_w]
    have hslice_w : ∀ U : Link4D Nf → G,
        (∫ V : Link4D Nc → G,
          iterTowerBoltzmann4D G s aSeq β₀ Nc 1 (V, U) *
            (W_z μ).indicator (fun _ ↦ (1 : ℝ)) (V, U) ∂μ_c) ≤
          (C_wire * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀)) *
            wilsonBoltzmann4D s β₀ U := fun U ↦ by
      by_cases hU : U ∈ S_cell_sf
      · have hpt_V : (fun V : Link4D Nc → G ↦
              iterTowerBoltzmann4D G s aSeq β₀ Nc 1 (V, U) *
                (W_z μ).indicator (fun _ ↦ (1 : ℝ)) (V, U)) =
            fun V ↦ wilsonBoltzmann4D s β₀ U *
              (stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a_ker * β₀) U V *
                { V' : Link4D Nc → G |
                  δ_w ≤ (d : ℝ) -
                    s ((longTwoStep U (dblSite4D z) μ)⁻¹ * V' (z, μ)) }.indicator
                  (fun _ ↦ (1 : ℝ)) V) := by
          funext V
          change (1 * stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a_ker * β₀) U V) *
              wilsonBoltzmann4D s β₀ U * (W_z μ).indicator (fun _ ↦ (1 : ℝ)) (V, U) = _
          rw [one_mul]
          by_cases hV : δ_w ≤ (d : ℝ) - s ((longTwoStep U (dblSite4D z) μ)⁻¹ * V (z, μ))
          · have hm1 : (V, U) ∈ W_z μ := ⟨hU, hV⟩
            have hm2 : V ∈ { V' : Link4D Nc → G |
                δ_w ≤ (d : ℝ) - s ((longTwoStep U (dblSite4D z) μ)⁻¹ * V' (z, μ)) } := hV
            rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]; ring
          · have hm1 : (V, U) ∉ W_z μ := fun h ↦ hV h.2
            have hm2 : V ∉ { V' : Link4D Nc → G |
                δ_w ≤ (d : ℝ) - s ((longTwoStep U (dblSite4D z) μ)⁻¹ * V' (z, μ)) } := hV
            rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]; ring
        rw [hpt_V, integral_const_mul]
        have hw_u := hwire_cell hNf hβ1 (z, μ) hU
        exact (mul_le_mul_of_nonneg_left hw_u (Real.exp_pos _).le).trans_eq (mul_comm _ _)
      · have hzero : (fun V : Link4D Nc → G ↦
              iterTowerBoltzmann4D G s aSeq β₀ Nc 1 (V, U) *
                (W_z μ).indicator (fun _ ↦ (1 : ℝ)) (V, U)) = fun _ ↦ 0 := by
          funext V
          have hn : (V, U) ∉ W_z μ := fun h ↦ hU h.1
          rw [Set.indicator_of_notMem hn, mul_zero]
        rw [hzero, integral_zero]
        exact mul_nonneg (mul_nonneg hCw_pos.le (Real.exp_pos _).le) (Real.exp_pos _).le
    have : IsProbabilityMeasure μ_f := linkHaar4D_isProbabilityMeasure G Nf
    have hint_wb : Integrable
        (fun U : Link4D Nf → G ↦
          (C_wire * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀)) *
            wilsonBoltzmann4D s β₀ U) μ_f :=
      ((continuous_wilsonBoltzmann4D G hs_cont β₀).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul _
    have hmono := integral_mono hint_w.swap.integral_prod_left hint_wb hslice_w
    rwa [integral_const_mul] at hmono
  have hint_p_sum : Integrable
      (fun p : ScaleTower4D G Nc 1 ↦
        ∑ q ∈ cellPlaqFinset (Nf := Nf) z,
          iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p *
            (Prod.snd ⁻¹' (P_bad q) : Set (ScaleTower4D G Nc 1)).indicator
              (fun _ ↦ (1 : ℝ)) p)
      (towerHaar4D G Nc 1) :=
    MeasureTheory.integrable_finsetSum _ fun q _ ↦
      hint_ind ((hPbad_m q).preimage measurable_snd)
  have hint_w_sum : Integrable
      (fun p : ScaleTower4D G Nc 1 ↦
        ∑ μ : Fin 4,
          iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p *
            (W_z μ).indicator (fun _ ↦ (1 : ℝ)) p)
      (towerHaar4D G Nc 1) :=
    MeasureTheory.integrable_finsetSum _ fun μ _ ↦ hint_ind (hWz_m μ)
  have hmono_tot : (∫ p : ScaleTower4D G Nc 1,
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p *
          E_z.indicator (fun _ ↦ (1 : ℝ)) p ∂(towerHaar4D G Nc 1)) ≤
      (∑ q ∈ cellPlaqFinset (Nf := Nf) z,
        ∫ p : ScaleTower4D G Nc 1,
          iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p *
            (Prod.snd ⁻¹' (P_bad q) : Set (ScaleTower4D G Nc 1)).indicator
              (fun _ ↦ (1 : ℝ)) p ∂(towerHaar4D G Nc 1)) +
      (∑ μ : Fin 4,
        ∫ p : ScaleTower4D G Nc 1,
          iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p *
            (W_z μ).indicator (fun _ ↦ (1 : ℝ)) p ∂(towerHaar4D G Nc 1)) := by
    have hsum1_eq := MeasureTheory.integral_finsetSum (cellPlaqFinset (Nf := Nf) z)
      (f := fun q (p : ScaleTower4D G Nc 1) ↦
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p *
          (Prod.snd ⁻¹' (P_bad q) : Set (ScaleTower4D G Nc 1)).indicator
            (fun _ ↦ (1 : ℝ)) p)
      (fun q _ ↦ hint_ind ((hPbad_m q).preimage measurable_snd))
    have hsum2_eq := MeasureTheory.integral_finsetSum (Finset.univ : Finset (Fin 4))
      (f := fun μ (p : ScaleTower4D G Nc 1) ↦
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p *
          (W_z μ).indicator (fun _ ↦ (1 : ℝ)) p)
      (fun μ _ ↦ hint_ind (hWz_m μ))
    rw [← hsum1_eq, ← hsum2_eq, ← MeasureTheory.integral_add hint_p_sum hint_w_sum]
    refine integral_mono (hint_ind hEz_m) (hint_p_sum.add hint_w_sum) fun p ↦ ?_
    change iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p * E_z.indicator (fun _ ↦ (1 : ℝ)) p ≤
      (∑ q ∈ cellPlaqFinset (Nf := Nf) z,
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p *
          (Prod.snd ⁻¹' (P_bad q) : Set (ScaleTower4D G Nc 1)).indicator
            (fun _ ↦ (1 : ℝ)) p) +
      (∑ μ : Fin 4,
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p *
          (W_z μ).indicator (fun _ ↦ (1 : ℝ)) p)
    have hB_nn : 0 ≤ iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p :=
      (mul_pos (iterTowerKerProd_pos G hs_cont aSeq Nc 1 p) (Real.exp_pos _)).le
    have hpre_pt : ∀ q : Plaquette4D Nf,
        (Prod.snd ⁻¹' (P_bad q) : Set (ScaleTower4D G Nc 1)).indicator
          (fun _ ↦ (1 : ℝ)) p = (P_bad q).indicator (fun _ ↦ (1 : ℝ)) p.2 := fun q ↦ by
      by_cases h : p.2 ∈ P_bad q
      · have hp' : p ∈ (Prod.snd ⁻¹' (P_bad q) : Set (ScaleTower4D G Nc 1)) := h
        rw [Set.indicator_of_mem hp', Set.indicator_of_mem h]
      · have hp' : p ∉ (Prod.snd ⁻¹' (P_bad q) : Set (ScaleTower4D G Nc 1)) := h
        rw [Set.indicator_of_notMem hp', Set.indicator_of_notMem h]
    have hsum_q :
        (∑ q ∈ cellPlaqFinset (Nf := Nf) z,
          iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p *
            (Prod.snd ⁻¹' (P_bad q) : Set (ScaleTower4D G Nc 1)).indicator
              (fun _ ↦ (1 : ℝ)) p) =
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p *
          ∑ q ∈ cellPlaqFinset (Nf := Nf) z,
            (P_bad q).indicator (fun _ ↦ (1 : ℝ)) p.2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [hpre_pt q]
    rw [hsum_q, ← Finset.mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hpt_cov p) hB_nn
  have hsum_plaq_le : (∑ q ∈ cellPlaqFinset (Nf := Nf) z,
        ∫ p : ScaleTower4D G Nc 1,
          iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p *
            (Prod.snd ⁻¹' (P_bad q) : Set (ScaleTower4D G Nc 1)).indicator
              (fun _ ↦ (1 : ℝ)) p ∂(towerHaar4D G Nc 1)) ≤
      C_peierls * Real.exp (-(δ_f / 2) * β₀) * wilsonPartition4D G s β₀ Nf := by
    rw [Finset.sum_congr rfl hplaq_term, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hpeierls_cell hNf hβ1 z) hZ_pos.le
  have hsum_wire_le : (∑ μ : Fin 4,
        ∫ p : ScaleTower4D G Nc 1,
          iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p *
            (W_z μ).indicator (fun _ ↦ (1 : ℝ)) p ∂(towerHaar4D G Nc 1)) ≤
      4 * C_wire * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀) *
        wilsonPartition4D G s β₀ Nf := by
    have hc4 : Fintype.card (Fin 4) = 4 := by decide
    exact (Finset.sum_le_sum fun μ _ ↦ hwire_term μ).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, hc4, nsmul_eq_mul]; ring)
  have hexp_p : Real.exp (-(δ_f / 2) * β₀) ≤ Real.exp (-c_lf * β₀) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_left _ _)) (by linarith only [hβ1]))
  have hexp_w : Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀) ≤ Real.exp (-c_lf * β₀) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_right _ _)) (by linarith only [hβ1]))
  unfold iterTowerExpect4D
  rw [hZ_eq]
  refine (div_le_iff₀ hZ_pos).mpr ?_
  calc (∫ tr : ScaleTower4D G Nc 1,
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 tr *
          E_z.indicator (fun _ ↦ (1 : ℝ)) tr ∂(towerHaar4D G Nc 1))
      ≤ C_peierls * Real.exp (-(δ_f / 2) * β₀) * wilsonPartition4D G s β₀ Nf +
          4 * C_wire * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀) *
            wilsonPartition4D G s β₀ Nf :=
        hmono_tot.trans (add_le_add hsum_plaq_le hsum_wire_le)
    _ ≤ C_peierls * Real.exp (-c_lf * β₀) * wilsonPartition4D G s β₀ Nf +
          4 * C_wire * Real.exp (-c_lf * β₀) * wilsonPartition4D G s β₀ Nf :=
        add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_p hCp_pos.le) hZ_pos.le)
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_w (by positivity)) hZ_pos.le)
    _ = C_lf * Real.exp (-c_lf * β₀) * wilsonPartition4D G s β₀ Nf := by
        dsimp only [C_lf]; ring

/-- Exterior collar-alignment event `regExteriorCollarSet` on `NonTreeOut4D Nc Nf hNf Λ → G`:
    depends **only** on `(V, W_out)` (independent of interior `W_in`) and asks `LBRC2b`'s
    `1`-block collar smallness (`2 r_plaq`) and active-wire alignment (`2 r_align`) for
    `patchNonTree hNf Λ (canonicalCoarseBg hNf V|_Λ) W_out`. -/
def regExteriorCollarSet
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (r_plaq r_align : ℝ) (V : Link4D Nc → G) :
    Set (NonTreeOut4D Nc Nf hNf Λ → G) :=
  { W_out |
    (∀ p : Plaquette4D Nf,
      fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
      frobNorm ((plaquetteHolonomy4D
        (nonTreeBgToGroupField L
          (patchNonTree hNf Λ (fun u ↦ canonicalCoarseBg hNf V u.1) W_out))
        p).1.1 - 1) ≤ 2 * r_plaq) ∧
    (∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
      ∀ (η : Fin 4 → Bool), η ∈ faceOffsets4D ℓ.2 →
      ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy
          (nonTreeBgToGroupField L
            (patchNonTree hNf Λ (fun u ↦ canonicalCoarseBg hNf V u.1) W_out))
          ℓ η σ)⁻¹ * carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) }

/-- Regional patched chart-and-collar event on `(Link4D Nc → G) × (Link4D Nf → G)`:
    its `V`-section is identically `G_reg(V) ∩ (outProj ⁻¹' regExteriorCollarSet ... V)`. -/
def regPatchedCollarEvent
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (r_sf r_plaq r_align : ℝ) :
    Set ((Link4D Nc → G) × (Link4D Nf → G)) :=
  { p |
    p.2 ∈ regNonTreeChartEvent4D L hNf Λ (fun u ↦ canonicalCoarseBg hNf p.1 u.1) r_sf ∧
    (fun v : NonTreeOut4D Nc Nf hNf Λ ↦ treeGaugeFixedNonTree hNf p.2 v.1) ∈
      regExteriorCollarSet L hNf Λ r_plaq r_align p.1 }

private lemma frobNorm_unitary_mul_sub_mul_le_lbrc {d : ℕ}
    (A₁ A₂ B₁ B₂ : unitaryGroup (Fin d) ℂ) :
    frobNorm ((A₁ * A₂).1 - (B₁ * B₂).1) ≤
      frobNorm (A₁.1 - B₁.1) + frobNorm (A₂.1 - B₂.1) := by
  have hid : (A₁ * A₂).1 - (B₁ * B₂).1 =
      (A₁.1 - B₁.1) * A₂.1 + B₁.1 * (A₂.1 - B₂.1) := by
    change A₁.1 * A₂.1 - B₁.1 * B₂.1 = _
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [hid]
  have ht := frobNorm_add_le ((A₁.1 - B₁.1) * A₂.1) (B₁.1 * (A₂.1 - B₂.1))
  rwa [frobNorm_unitary_mul_right (A₁.1 - B₁.1) A₂,
    frobNorm_unitary_mul_left B₁ (A₂.1 - B₂.1)] at ht

private lemma frobNorm_unitary_inv_sub_inv_eq_lbrc {d : ℕ}
    (A B : unitaryGroup (Fin d) ℂ) :
    frobNorm (((A⁻¹ : unitaryGroup (Fin d) ℂ).1) - ((B⁻¹ : unitaryGroup (Fin d) ℂ).1)) =
      frobNorm (A.1 - B.1) := by
  have h : ((A⁻¹ : unitaryGroup (Fin d) ℂ).1) - ((B⁻¹ : unitaryGroup (Fin d) ℂ).1) =
      (A.1 - B.1)ᴴ := by
    rw [unitary_inv_val_eq_star_lbrc, unitary_inv_val_eq_star_lbrc, Matrix.conjTranspose_sub]
  rw [h, frobNorm_conjTranspose_lbrc]

private lemma mem_regCollarBlocks_succ_of_shift_lbrc
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {k : ℕ} {Λ : Finset (Site4D Nc)} {z : Site4D Nc}
    (hz : z ∈ regCollarBlocks Nc k Λ) (μ : Fin 4) :
    shiftSite4D z μ ∈ regCollarBlocks Nc (k + 1) Λ := by
  obtain ⟨_, z₀, hz₀, hdist⟩ := Finset.mem_filter.mp hz
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, z₀, hz₀, ?_⟩
  have htr := siteInfDist_triangle (shiftSite4D z μ) z z₀
  have h1 : siteInfDist (shiftSite4D z μ) z ≤ 1 := by
    rw [siteInfDist_symm]; exact siteInfDist_shiftSite4D_le_one z μ
  omega

private lemma regCollarBlocks_mono_lbrc
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (Λ : Finset (Site4D Nc)) :
    regCollarBlocks Nc k₁ Λ ⊆ regCollarBlocks Nc k₂ Λ := fun z hz ↦ by
  obtain ⟨_, z₀, hz₀, hdist⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, z₀, hz₀, hdist.trans hle⟩

/-- **`LBRC3b` (`polymerBufferComplement_satisfies_collar_hyp`):**
    **Polymer buffer-complement seam & collar theorem (`HANDOFF` §19):**
    1. For **any** large-field cell set `B_0 : Finset (Site4D Nc)`, the `3`-block buffered
       complement `Λ := Finset.univ \ regCollarBlocks Nc 3 B_0` satisfies
       `Disjoint (regCollarBlocks Nc 3 Λ) B_0` (`∀ w ∈ regCollarBlocks Nc 3 Λ, w ∉ B_0`);
    2. For **any** region `Λ : Finset (Site4D Nc)` and **any** pair `(V, U)` such that every cell
       `w ∈ regCollarBlocks Nc 3 Λ` satisfies `(V, U) ∉ cellBadStepEvent L hNf δ_f δ_w w`
       (**while `(V, U)` is completely arbitrary — vortices, monopoles, `U_p = -1` allowed — on
       every cell outside `regCollarBlocks Nc 3 Λ`, in particular on every `z_bad ∈ B_0`!**),
       `(V, U)` belongs to `regPatchedCollarEvent L hNf Λ r_sf r_plaq r_align` (so `U` lies in
       `regNonTreeChartEvent4D` around `canonicalCoarseBg hNf V|_Λ` and
       `patchNonTree hNf Λ (canonicalCoarseBg hNf V|_Λ) (outProj U)` satisfies `LBRC2b`'s
       `1`-collar `2 r_plaq`-smallness and active-link `2 r_align`-wire alignment!). -/
theorem polymerBufferComplement_satisfies_collar_hyp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    (∀ (B_0 : Finset (Site4D Nc))
      (w : Site4D Nc),
      w ∈ regCollarBlocks Nc 3 (Finset.univ \ regCollarBlocks Nc 3 B_0) →
      w ∉ B_0) ∧
    (∀ (Λ : Finset (Site4D Nc)) {δ_f δ_w r_sf r_plaq r_align : ℝ},
      0 < δ_f → 0 < δ_w →
      Real.sqrt (6112 * δ_f + 8 * δ_w) <
        frobLogRadius (carrierRange L) (isClosed_carrierRange L) →
      2 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_sf →
      7 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ 2 * r_plaq →
      5 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_align →
      ∀ {V : Link4D Nc → G} {U : Link4D Nf → G},
        (∀ w ∈ regCollarBlocks Nc 3 Λ, (V, U) ∉ cellBadStepEvent L hNf δ_f δ_w w) →
        (V, U) ∈ regPatchedCollarEvent L hNf Λ r_sf r_plaq r_align) := by
  refine ⟨fun B_0 w hw hB0 ↦ ?_,
    fun Λ {δ_f δ_w r_sf r_plaq r_align} hδf hδw hdel hrsf hrplaq hralign {V U} hgood ↦ ?_⟩
  · obtain ⟨_, z₀, hz₀, hdist⟩ := Finset.mem_filter.mp hw
    have hnot : z₀ ∉ regCollarBlocks Nc 3 B_0 := (Finset.mem_sdiff.mp hz₀).2
    refine hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ z₀, w, hB0, ?_⟩)
    rwa [siteInfDist_symm]
  · let R := L.carrier.rep
    let d := L.repDim
    let H := carrierRange L
    let hCl := isClosed_carrierRange L
    set ε_link : ℝ := Real.sqrt (6112 * δ_f + 8 * δ_w)
    have hε_nn : 0 ≤ ε_link := Real.sqrt_nonneg _
    let W_U := treeGaugeFixedNonTree hNf U
    let g_tr := intraBlockTreeGauge hNf U
    let U_tr := extendTreeOne W_U
    have hrec : gaugeTransform4D g_tr U = U_tr := (treeGaugeFixedNonTree_props G hNf).2.2.2 U
    have hg_zero : ∀ z : Site4D Nc, g_tr (dblSite4D (Nf := Nf) z) = 1 := fun z ↦ by
      unfold g_tr intraBlockTreeGauge fwdTransPath
      have h0 : ((blockSiteEquiv hNf).symm (dblSite4D (Nf := Nf) z)).2 = fun _ ↦ false := by
        have hblk : dblSite4D (Nf := Nf) z =
            (blockSiteEquiv hNf) (z, fun _ ↦ false) :=
          (blockSite4D_zeroParity z).symm
        rw [hblk, (blockSiteEquiv hNf).symm_apply_apply (z, fun _ ↦ false)]
      simp [h0, condStepHol]
    have hcell_plaq : ∀ {w : Site4D Nc}, w ∈ regCollarBlocks Nc 3 Λ →
        ∀ q ∈ cellPlaqFinset (Nf := Nf) w,
          (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q) ≤ δ_f ∧
          (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U_tr q) ≤ δ_f := fun {w} hw q hq ↦ by
      have hlt : (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q) < δ_f := by
        by_contra hge
        exact hgood w hw (Or.inl ⟨q, hq, not_lt.mp hge⟩)
      refine ⟨hlt.le, ?_⟩
      rw [← hrec, plaquetteHolonomy4D_gaugeTransform, charPlaq_conj G R]
      exact hlt.le
    have hcell_wire : ∀ {w : Site4D Nc}, w ∈ regCollarBlocks Nc 3 Λ →
        ∀ μ : Fin 4,
          (d : ℝ) - charPlaq G R ((longTwoStep U (dblSite4D w) μ)⁻¹ * V (w, μ)) < δ_w :=
      fun {w} hw μ ↦ by
        by_contra hge
        exact hgood w hw (Or.inr ⟨μ, not_lt.mp hge⟩)
    have hintra : ∀ {w : Site4D Nc}, w ∈ regCollarBlocks Nc 3 Λ →
        ∀ (ζ : Fin 4 → Bool) (ρ : Fin 4), ζ ρ = false →
          (d : ℝ) - charPlaq G R (U_tr (blockSite4D (Nf := Nf) w ζ, ρ)) ≤ 14 * δ_f :=
      fun {w} hw ζ ρ hζ ↦
        (intraBlock_nonTree_eq_plaq_prod_and_deficit_le R W_U w hζ).2 hδf.le
          (fun ζ' pq ↦
            (hcell_plaq hw _ (mem_cellPlaqFinset_blockSite4D_lbrc w ζ' pq)).2)
    have hfwd_def : ∀ {w : Site4D Nc}, w ∈ regCollarBlocks Nc 3 Λ →
        ∀ (η : Fin 4 → Bool),
          (d : ℝ) - charPlaq G R (fwdTransPath U_tr (dblSite4D (Nf := Nf) w) η 1) ≤
            224 * δ_f :=
      fun {w} hw η ↦ by
        let ζ0 : Fin 4 → Bool := fun _ ↦ false
        let ζ1 : Fin 4 → Bool := Function.update ζ0 0 (η 0 || ζ0 0)
        let ζ2 : Fin 4 → Bool := Function.update ζ1 1 (η 1 || ζ1 1)
        let ζ3 : Fin 4 → Bool := Function.update ζ2 2 (η 2 || ζ2 2)
        have h1_ν : η 1 = true → ζ1 1 = false := fun _ ↦ by
          simp only [ζ1, ζ0, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0)]
        have h2_ν : η 2 = true → ζ2 2 = false := fun _ ↦ by
          simp only [ζ2, ζ1, ζ0, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
            Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0)]
        have h3_ν : η 3 = true → ζ3 3 = false := fun _ ↦ by
          simp only [ζ3, ζ2, ζ1, ζ0, Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2),
            Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1),
            Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0)]
        have hy0 : dblSite4D (Nf := Nf) w = blockSite4D (Nf := Nf) w ζ0 :=
          (blockSite4D_zeroParity w).symm
        have hs0 := condStepSite_blockSite4D_false_lbrc (Nf := Nf) w
          (ζ := ζ0) (ν := 0) (η 0) (fun _ ↦ rfl)
        have hs1 := condStepSite_blockSite4D_false_lbrc (Nf := Nf) w
          (ζ := ζ1) (ν := 1) (η 1) h1_ν
        have hs2 := condStepSite_blockSite4D_false_lbrc (Nf := Nf) w
          (ζ := ζ2) (ν := 2) (η 2) h2_ν
        have hcs_le : ∀ (ζ : Fin 4 → Bool) (ν : Fin 4) (b : Bool),
            (b = true → ζ ν = false) →
            (d : ℝ) - charPlaq G R (condStepHol U_tr (blockSite4D (Nf := Nf) w ζ) ν b) ≤
              14 * δ_f := fun ζ ν b hb ↦ by
          cases b
          · simp only [condStepHol, Bool.cond_false, charPlaq_one_dim]; linarith
          · exact hintra hw ζ ν (hb rfl)
        unfold fwdTransPath; dsimp only [Equiv.Perm.coe_one, id_eq]
        rw [hy0, hs0, hs1, hs2]
        let c0 := condStepHol U_tr (blockSite4D (Nf := Nf) w ζ0) 0 (η 0)
        let c1 := condStepHol U_tr (blockSite4D (Nf := Nf) w ζ1) 1 (η 1)
        let c2 := condStepHol U_tr (blockSite4D (Nf := Nf) w ζ2) 2 (η 2)
        let c3 := condStepHol U_tr (blockSite4D (Nf := Nf) w ζ3) 3 (η 3)
        have hc0 := hcs_le ζ0 0 (η 0) (fun _ ↦ rfl)
        have hc1 := hcs_le ζ1 1 (η 1) h1_ν
        have hc2 := hcs_le ζ2 2 (η 2) h2_ν
        have hc3 := hcs_le ζ3 3 (η 3) h3_ν
        have hbal : c0 * c1 * c2 * c3 = (c0 * c1) * (c2 * c3) := by group
        change (d : ℝ) - charPlaq G R (c0 * c1 * c2 * c3) ≤ 224 * δ_f
        rw [hbal]
        linarith [deficit_mul_le R (c0 * c1) (c2 * c3), deficit_mul_le R c0 c1,
          deficit_mul_le R c2 c3]
    -- Local non-tree link bound on `regCollarBlocks Nc 2 Λ`:
    have hnt_rel_le : ∀ (w : NonTreeLink4D Nc Nf),
        fineBlock4D hNf w.1.1 ∈ regCollarBlocks Nc 2 Λ →
        frobNorm ((carrierOnto L ((canonicalCoarseBg hNf V w)⁻¹ * W_U w)).1.1 - 1) ≤ ε_link :=
      fun w hw2 ↦ by
        let q := (blockSiteEquiv hNf).symm w.1.1
        let z := q.1
        let ξ := q.2
        let μ := w.1.2
        have hz2 : z ∈ regCollarBlocks Nc 2 Λ := hw2
        have hz3 : z ∈ regCollarBlocks Nc 3 Λ :=
          regCollarBlocks_mono_lbrc (by decide : 2 ≤ 3) Λ hz2
        have hz1_3 : shiftSite4D z μ ∈ regCollarBlocks Nc 3 Λ :=
          mem_regCollarBlocks_succ_of_shift_lbrc hz2 μ
        have hw_eq : w.1 = (blockSite4D (Nf := Nf) z ξ, μ) :=
          Prod.ext ((blockSiteEquiv hNf).apply_symm_apply w.1.1).symm rfl
        have hWU_eq : W_U w = U_tr (blockSite4D (Nf := Nf) z ξ, μ) := by
          have hnot : (blockSite4D (Nf := Nf) z ξ, μ) ∉
              treeLinkFinset (Nc := Nc) (Nf := Nf) := by rw [← hw_eq]; exact w.2
          dsimp only [U_tr]; unfold extendTreeOne
          rw [dite_eq_left hnot]; congr 1; exact Subtype.ext hw_eq
        have hdef_rel : (d : ℝ) - charPlaq G R ((canonicalCoarseBg hNf V w)⁻¹ * W_U w) ≤
            3056 * δ_f + 4 * δ_w := by
          have hbg_w : canonicalCoarseBg hNf V w = bif ξ μ then V (z, μ) else 1 := rfl
          rw [hbg_w, hWU_eq]
          cases hξ : ξ μ
          · simp only [Bool.cond_false, inv_one, one_mul]
            linarith [hintra hz3 ξ μ hξ]
          · simp only [Bool.cond_true]
            let η := Function.update ξ μ false
            have hημ : η μ = false := Function.update_self μ false ξ
            have hη_mem : η ∈ faceOffsets4D μ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ η, hημ⟩
            have hupd_ξ : Function.update η μ true = ξ := by
              funext α
              by_cases hα : α = μ
              · subst hα; simp [hξ]
              · simp [η, hα]
            let A := U_tr (blockSite4D (Nf := Nf) z η, μ)
            let F1 := fwdTransPath U_tr (dblSite4D (Nf := Nf) z) η 1
            let F2 := fwdTransPath U_tr (dblSite4D (Nf := Nf) (shiftSite4D z μ)) η 1
            let Γ := stapledPathHolonomy U_tr (z, μ) η 1
            let L0 := longTwoStep U (dblSite4D (Nf := Nf) z) μ
            have hΓ_def : Γ = F1 * (A * U_tr (blockSite4D (Nf := Nf) z ξ, μ)) * F2⁻¹ := by
              dsimp only [Γ, F1, F2, A]; unfold stapledPathHolonomy longTwoStep; dsimp only
              rw [shiftSite4D_blockSite4D_false_lbrc z hημ, hupd_ξ]
            have hL0_tr : longTwoStep U_tr (dblSite4D (Nf := Nf) z) μ = L0 := by
              rw [← hrec]; unfold longTwoStep gaugeTransform4D
              rw [shift2_dblSite4D_lbrc hNf z μ, hg_zero z, hg_zero (shiftSite4D z μ)]
              dsimp only [L0]; unfold longTwoStep; group
            have hlasso := stapledPathHolonomy_localCell_corner_deficit_le_lbrc R hNf hδf.le
              (z, μ) (fun q' hq' ↦ (hcell_plaq hz3 q' hq').2) hη_mem 1
            dsimp only at hlasso; rw [hL0_tr] at hlasso
            have hL0Γ : (d : ℝ) - charPlaq G R (L0⁻¹ * Γ) ≤ 64 * δ_f := by
              have hinv : L0⁻¹ * Γ = (Γ⁻¹ * L0)⁻¹ := by group
              rw [hinv, charPlaq_inv G R]; exact hlasso
            have hVL0 : (d : ℝ) - charPlaq G R ((V (z, μ))⁻¹ * L0) < δ_w := by
              have hinv : (V (z, μ))⁻¹ * L0 = (L0⁻¹ * V (z, μ))⁻¹ := by group
              rw [hinv, charPlaq_inv G R]; exact hcell_wire hz3 μ
            have hA_le := hintra hz3 η μ hημ
            have hF1_le := hfwd_def hz3 η
            have hF2_le := hfwd_def hz1_3 η
            have hfactor : (V (z, μ))⁻¹ * U_tr (blockSite4D (Nf := Nf) z ξ, μ) =
                (((V (z, μ))⁻¹ * (A⁻¹ * F1⁻¹) * V (z, μ)) * ((V (z, μ))⁻¹ * L0)) *
                  ((L0⁻¹ * Γ) * F2) := by rw [hΓ_def]; group
            rw [hfactor]
            have hm_top := deficit_mul_le R
              (((V (z, μ))⁻¹ * (A⁻¹ * F1⁻¹) * V (z, μ)) * ((V (z, μ))⁻¹ * L0))
              ((L0⁻¹ * Γ) * F2)
            have hm_l := deficit_mul_le R
              ((V (z, μ))⁻¹ * (A⁻¹ * F1⁻¹) * V (z, μ)) ((V (z, μ))⁻¹ * L0)
            have hm_r := deficit_mul_le R (L0⁻¹ * Γ) F2
            rw [deficit_conj_inv_eq_lbrc R (V (z, μ)) (A⁻¹ * F1⁻¹)] at hm_l
            have hm_af := deficit_mul_le R A⁻¹ F1⁻¹
            rw [charPlaq_inv G R A, charPlaq_inv G R F1] at hm_af
            linarith
        have hid := two_wilsonPlaq_deficit_eq_frobNorm_sq L
          ((canonicalCoarseBg hNf V w)⁻¹ * W_U w)
        change 2 * ((d : ℝ) - charPlaq G R ((canonicalCoarseBg hNf V w)⁻¹ * W_U w)) = _ at hid
        have hsq : frobNorm
            ((carrierOnto L ((canonicalCoarseBg hNf V w)⁻¹ * W_U w)).1.1 - 1) ^ 2 ≤
            6112 * δ_f + 8 * δ_w := by linarith
        rw [← Real.sqrt_sq (frobNorm_nonneg _)]
        exact Real.sqrt_le_sqrt hsq
    -- 1. `U ∈ regNonTreeChartEvent4D`:
    have hU_chart : U ∈ regNonTreeChartEvent4D L hNf Λ
        (fun u ↦ canonicalCoarseBg hNf V u.1) r_sf := fun u ↦ by
      have hu2 : fineBlock4D hNf u.1.1.1 ∈ regCollarBlocks Nc 2 Λ :=
        subset_regCollarBlocks 2 Λ u.2
      have hfrob_le := hnt_rel_le u.1 hu2
      let g_rel : H := carrierOnto L ((canonicalCoarseBg hNf V u.1)⁻¹ * W_U u.1)
      obtain ⟨hlog_le, _, hexp_eq⟩ :=
        expEucl_logVec_of_lt_frobLogRadius H hCl (lt_of_le_of_lt hfrob_le hdel)
      let x_u := logVec H hCl g_rel
      have hx_norm : ‖x_u‖ ≤ r_sf :=
        (hlog_le.trans (mul_le_mul_of_nonneg_left hfrob_le zero_le_two)).trans hrsf
      have hx_cube : ∀ i : Fin (lieDimSubgroup H hCl),
          x_u.ofLp i ∈ Set.Icc (-r_sf) r_sf := fun i ↦ by
        have habs : |x_u.ofLp i| ≤ ‖x_u‖ := by
          simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x_u i)
        exact abs_le.mp (habs.trans hx_norm)
      refine ⟨expEucl H hCl x_u, ⟨x_u, hx_cube, rfl⟩, ?_⟩
      change carrierOnto L (canonicalCoarseBg hNf V u.1) * expEucl H hCl x_u =
        carrierOnto L (W_U u.1)
      rw [hexp_eq]
      change carrierOnto L (canonicalCoarseBg hNf V u.1) *
        carrierOnto L ((canonicalCoarseBg hNf V u.1)⁻¹ * W_U u.1) = _
      rw [map_mul, map_inv, mul_inv_cancel_left]
    -- 2. Compare `V_pat` and `V_can` on `regCollarBlocks Nc 2 Λ`:
    let W_pat := patchNonTree hNf Λ (fun u ↦ canonicalCoarseBg hNf V u.1)
      (fun v ↦ W_U v.1)
    let V_pat := nonTreeBgToGroupField L W_pat
    let V_can := nonTreeBgToGroupField L (canonicalCoarseBg hNf V)
    have hlink_diff : ∀ e : Link4D Nf,
        fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ →
        frobNorm ((V_pat e).1.1 - (V_can e).1.1) ≤ ε_link := fun e he2 ↦ by
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · by_cases hw : fineBlock4D hNf e.1 ∈ Λ
        · have heq : V_pat e = V_can e := by
            dsimp only [V_pat, V_can, W_pat]
            unfold nonTreeBgToGroupField extendTreeOne patchNonTree
            rw [dite_eq_left he, dite_eq_left he]; dsimp only
            rw [dite_eq_left hw]
          rw [heq, sub_self, frobNorm_zero]; exact hε_nn
        · have hpat_eq : V_pat e = carrierOnto L (W_U ⟨e, he⟩) := by
            dsimp only [V_pat, W_pat]
            unfold nonTreeBgToGroupField extendTreeOne patchNonTree
            rw [dite_eq_left he]; dsimp only
            rw [dite_eq_right hw]
          have hcan_eq : V_can e = carrierOnto L (canonicalCoarseBg hNf V ⟨e, he⟩) := by
            dsimp only [V_can]; unfold nonTreeBgToGroupField extendTreeOne
            rw [dite_eq_left he]
          rw [hpat_eq, hcan_eq]
          set g_c := carrierOnto L (canonicalCoarseBg hNf V ⟨e, he⟩)
          set g_u := carrierOnto L (W_U ⟨e, he⟩)
          have hmul_id : g_u.1.1 - g_c.1.1 =
              g_c.1.1 * ((g_c⁻¹ * g_u).1.1 - 1) := by
            have h1 : g_c.1.1 * ((g_c⁻¹ : H).1.1) = 1 :=
              congrArg (fun u : unitaryGroup (Fin d) ℂ ↦ u.1) (mul_inv_cancel g_c.1)
            change g_u.1.1 - g_c.1.1 = g_c.1.1 * (((g_c⁻¹ : H).1.1) * g_u.1.1 - 1)
            rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h1, Matrix.one_mul]
          rw [hmul_id, frobNorm_unitary_mul_left g_c.1]
          have hmap : g_c⁻¹ * g_u =
              carrierOnto L ((canonicalCoarseBg hNf V ⟨e, he⟩)⁻¹ * W_U ⟨e, he⟩) := by
            dsimp only [g_c, g_u]; rw [map_mul, map_inv]
          rw [hmap]
          exact hnt_rel_le ⟨e, he⟩ he2
      · have hp1 : V_pat e = 1 := extendTreeOne_mem_tree_lbrc _ (not_not.mp he)
        have hc1 : V_can e = 1 := extendTreeOne_mem_tree_lbrc _ (not_not.mp he)
        rw [hp1, hc1, sub_self, frobNorm_zero]; exact hε_nn
    -- 3. `1`-collar plaquette smallness (`2 * r_plaq`):
    have hplaq_pat : ∀ p : Plaquette4D Nf,
        fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
        frobNorm ((plaquetteHolonomy4D V_pat p).1.1 - 1) ≤ 2 * r_plaq := fun p hp1 ↦ by
      have hp2 : fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 2 Λ :=
        regCollarBlocks_mono_lbrc (by decide : 1 ≤ 2) Λ hp1
      have hsh_col2 : ∀ ρ : Fin 4,
          fineBlock4D hNf (shiftSite4D p.1 ρ) ∈ regCollarBlocks Nc 2 Λ := fun ρ ↦ by
        let q := (blockSiteEquiv hNf).symm p.1
        have hy_eq : p.1 = blockSite4D (Nf := Nf) q.1 q.2 :=
          ((blockSiteEquiv hNf).apply_symm_apply p.1).symm
        have hq1 : q.1 ∈ regCollarBlocks Nc 1 Λ := hp1
        rw [hy_eq]
        cases hξ : q.2 ρ
        · rw [shiftSite4D_blockSite4D_false_lbrc q.1 hξ, fineBlock4D_blockSite4D]
          exact regCollarBlocks_mono_lbrc (by decide : 1 ≤ 2) Λ hq1
        · rw [shiftSite4D_blockSite4D_true_lbrc hNf q.1 hξ, fineBlock4D_blockSite4D]
          exact mem_regCollarBlocks_succ_of_shift_lbrc hq1 ρ
      set e1 : Link4D Nf := (p.1, p.2.1.1)
      set e2 : Link4D Nf := (shiftSite4D p.1 p.2.1.1, p.2.1.2)
      set e3 : Link4D Nf := (shiftSite4D p.1 p.2.1.2, p.2.1.1)
      set e4 : Link4D Nf := (p.1, p.2.1.2)
      have hd1 := hlink_diff e1 hp2
      have hd2 := hlink_diff e2 (hsh_col2 p.2.1.1)
      have hd3 : frobNorm (((V_pat e3)⁻¹ : H).1.1 - ((V_can e3)⁻¹ : H).1.1) ≤ ε_link := by
        change frobNorm ((((V_pat e3).1)⁻¹ : unitaryGroup (Fin d) ℂ).1 -
          (((V_can e3).1)⁻¹ : unitaryGroup (Fin d) ℂ).1) ≤ ε_link
        rw [frobNorm_unitary_inv_sub_inv_eq_lbrc (V_pat e3).1 (V_can e3).1]
        exact hlink_diff e3 (hsh_col2 p.2.1.2)
      have hd4 : frobNorm (((V_pat e4)⁻¹ : H).1.1 - ((V_can e4)⁻¹ : H).1.1) ≤ ε_link := by
        change frobNorm ((((V_pat e4).1)⁻¹ : unitaryGroup (Fin d) ℂ).1 -
          (((V_can e4).1)⁻¹ : unitaryGroup (Fin d) ℂ).1) ≤ ε_link
        rw [frobNorm_unitary_inv_sub_inv_eq_lbrc (V_pat e4).1 (V_can e4).1]
        exact hlink_diff e4 hp2
      have htel4 : frobNorm ((plaquetteHolonomy4D V_pat p).1.1 -
            (plaquetteHolonomy4D V_can p).1.1) ≤ 4 * ε_link := by
        unfold plaquetteHolonomy4D; dsimp only
        have t1 := frobNorm_unitary_mul_sub_mul_le_lbrc
          ((V_pat e1 * V_pat e2 * (V_pat e3)⁻¹).1) (((V_pat e4)⁻¹).1)
          ((V_can e1 * V_can e2 * (V_can e3)⁻¹).1) (((V_can e4)⁻¹).1)
        have t2 := frobNorm_unitary_mul_sub_mul_le_lbrc
          ((V_pat e1 * V_pat e2).1) (((V_pat e3)⁻¹).1)
          ((V_can e1 * V_can e2).1) (((V_can e3)⁻¹).1)
        have t3 := frobNorm_unitary_mul_sub_mul_le_lbrc
          (V_pat e1).1 (V_pat e2).1 (V_can e1).1 (V_can e2).1
        have h12 : frobNorm ((V_pat e1 * V_pat e2).1.1 - (V_can e1 * V_can e2).1.1) ≤
            2 * ε_link := by
          refine t3.trans ?_
          linarith only [hd1, hd2]
        have h123 : frobNorm
            ((V_pat e1 * V_pat e2 * (V_pat e3)⁻¹).1.1 -
              (V_can e1 * V_can e2 * (V_can e3)⁻¹).1.1) ≤ 3 * ε_link := by
          refine t2.trans ?_
          linarith only [h12, hd3]
        refine t1.trans ?_
        linarith only [h123, hd4]
      -- Bound `frobNorm ((plaquetteHolonomy4D V_can p).1.1 - 1) ≤ 3 * ε_link`:
      have hcan_3ε : frobNorm ((plaquetteHolonomy4D V_can p).1.1 - 1) ≤ 3 * ε_link := by
        rw [canonicalCoarseBg_plaquetteHolonomy4D_cases L hNf V p]
        split_ifs with hc
        · let z := ((blockSiteEquiv hNf).symm p.1).1
          let μ := p.2.1.1
          let ν := p.2.1.2
          have hne : μ ≠ ν := ne_of_lt p.2.2
          have hne_symm : ν ≠ μ := hne.symm
          have hz1 : z ∈ regCollarBlocks Nc 1 Λ := hp1
          have hz3 : z ∈ regCollarBlocks Nc 3 Λ :=
            regCollarBlocks_mono_lbrc (by decide : 1 ≤ 3) Λ hz1
          have hzμ3 : shiftSite4D z μ ∈ regCollarBlocks Nc 3 Λ :=
            regCollarBlocks_mono_lbrc (by decide : 2 ≤ 3) Λ
              (mem_regCollarBlocks_succ_of_shift_lbrc hz1 μ)
          have hzν3 : shiftSite4D z ν ∈ regCollarBlocks Nc 3 Λ :=
            regCollarBlocks_mono_lbrc (by decide : 2 ≤ 3) Λ
              (mem_regCollarBlocks_succ_of_shift_lbrc hz1 ν)
          let x0 := dblSite4D (Nf := Nf) z
          let x2μ := dblSite4D (Nf := Nf) (shiftSite4D z μ)
          let x2ν := dblSite4D (Nf := Nf) (shiftSite4D z ν)
          have hx2μ := shift2_dblSite4D_lbrc hNf z μ
          have hx2ν := shift2_dblSite4D_lbrc hNf z ν
          let L1 := longTwoStep U x0 μ
          let L2 := longTwoStep U x2μ ν
          let L3 := longTwoStep U x2ν μ
          let L4 := longTwoStep U x0 ν
          let P22 := L1 * L2 * L3⁻¹ * L4⁻¹
          have hU_z : ∀ q' ∈ cellPlaqFinset (Nf := Nf) z,
              (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q') ≤ δ_f :=
            fun q' hq' ↦ (hcell_plaq hz3 q' hq').1
          have hP22_le : (d : ℝ) - charPlaq G R P22 ≤ 16 * δ_f := by
            let ζ0 : Fin 4 → Bool := fun _ ↦ false
            have hx0_b : x0 = blockSite4D (Nf := Nf) z ζ0 := (blockSite4D_zeroParity z).symm
            have hxμ_b : shiftSite4D x0 μ =
                blockSite4D (Nf := Nf) z (Function.update ζ0 μ true) := by
              rw [hx0_b]; exact shiftSite4D_blockSite4D_false_lbrc z rfl
            let xν := shiftSite4D x0 ν
            have hxν_b : xν = blockSite4D (Nf := Nf) z (Function.update ζ0 ν true) := by
              dsimp only [xν]; rw [hx0_b]; exact shiftSite4D_blockSite4D_false_lbrc z rfl
            have hxνμ_b : shiftSite4D xν μ =
                blockSite4D (Nf := Nf) z
                  (Function.update (Function.update ζ0 ν true) μ true) := by
              rw [hxν_b]
              exact shiftSite4D_blockSite4D_false_lbrc z (Function.update_of_ne hne _ _)
            let M := longTwoStep U xν μ
            have hcomm2 : shiftSite4D (shiftSite4D xν μ) μ = shiftSite4D x2μ ν := by
              dsimp only [x2μ]; rw [← hx2μ]
              exact (condStepSite_shift_shift_comm_lbrc x0 μ ν true).symm
            let Q1 := (U (x0, ν) * M * (U (x2μ, ν))⁻¹)⁻¹ * L1
            let Q2 := (U (xν, ν) * L3 * (U (shiftSite4D x2μ ν, ν))⁻¹)⁻¹ * M
            have hQ1 : (d : ℝ) - charPlaq G R Q1 ≤ 4 * δ_f := by
              have hl1 := lasso_two_step_wire_ratio_eq U x0 (μ := μ) (ν := ν) true
                (fun _ ↦ hne_symm)
              dsimp only [condStepSite, condStepHol, Bool.cond_true] at hl1
              rw [hx2μ] at hl1; simp only [↓reduceIte] at hl1
              change (d : ℝ) - charPlaq G R
                ((U (x0, ν) * longTwoStep U (shiftSite4D x0 ν) μ *
                  (U (x2μ, ν))⁻¹)⁻¹ * longTwoStep U x0 μ) ≤ 4 * δ_f
              rw [hl1]
              have hm := deficit_mul_le R
                ((U (shiftSite4D x0 μ, μ))⁻¹ * orientedPlaqHol4D U (shiftSite4D x0 μ) μ ν *
                  U (shiftSite4D x0 μ, μ))
                (L1⁻¹ * orientedPlaqHol4D U x0 μ ν * L1)
              rw [deficit_conj_inv_eq_lbrc R, deficit_conj_inv_eq_lbrc R] at hm
              have hp_a : (d : ℝ) - charPlaq G R
                  (orientedPlaqHol4D U (shiftSite4D x0 μ) μ ν) ≤ δ_f := by
                rw [hxμ_b]; exact orientedPlaqHol4D_localCell_deficit_le_lbrc R hU_z _ hne
              have hp_b : (d : ℝ) - charPlaq G R (orientedPlaqHol4D U x0 μ ν) ≤ δ_f := by
                rw [hx0_b]; exact orientedPlaqHol4D_localCell_deficit_le_lbrc R hU_z _ hne
              linarith
            have hQ2 : (d : ℝ) - charPlaq G R Q2 ≤ 4 * δ_f := by
              have hl2 := lasso_two_step_wire_ratio_eq U xν (μ := μ) (ν := ν) true
                (fun _ ↦ hne_symm)
              dsimp only [condStepSite, condStepHol, Bool.cond_true] at hl2
              rw [hx2ν, hcomm2] at hl2; simp only [↓reduceIte] at hl2
              change (d : ℝ) - charPlaq G R
                ((U (xν, ν) * longTwoStep U x2ν μ *
                  (U (shiftSite4D x2μ ν, ν))⁻¹)⁻¹ * longTwoStep U xν μ) ≤ 4 * δ_f
              rw [hl2]
              have hm := deficit_mul_le R
                ((U (shiftSite4D xν μ, μ))⁻¹ *
                  orientedPlaqHol4D U (shiftSite4D xν μ) μ ν *
                  U (shiftSite4D xν μ, μ))
                (M⁻¹ * orientedPlaqHol4D U xν μ ν * M)
              rw [deficit_conj_inv_eq_lbrc R, deficit_conj_inv_eq_lbrc R] at hm
              have hp_a : (d : ℝ) - charPlaq G R
                  (orientedPlaqHol4D U (shiftSite4D xν μ) μ ν) ≤ δ_f := by
                rw [hxνμ_b]; exact orientedPlaqHol4D_localCell_deficit_le_lbrc R hU_z _ hne
              have hp_b : (d : ℝ) - charPlaq G R (orientedPlaqHol4D U xν μ ν) ≤ δ_f := by
                rw [hxν_b]; exact orientedPlaqHol4D_localCell_deficit_le_lbrc R hU_z _ hne
              linarith
            have hP_id : L1⁻¹ * P22 * L1 =
                (U (x2μ, ν) * Q2 * (U (x2μ, ν))⁻¹) * Q1 := by
              dsimp only [P22, Q1, Q2, L2, L4, xν]; unfold longTwoStep; group
            rw [← deficit_conj_inv_eq_lbrc R L1 P22, hP_id]
            have hm := deficit_mul_le R (U (x2μ, ν) * Q2 * (U (x2μ, ν))⁻¹) Q1
            rw [deficit_conj_eq_lbrc R] at hm
            linarith
          let E1 := L1⁻¹ * V (z, μ)
          let E2 := L2⁻¹ * V (shiftSite4D z μ, ν)
          let E3 := L3⁻¹ * V (shiftSite4D z ν, μ)
          let E4 := L4⁻¹ * V (z, ν)
          have hE1 := hcell_wire hz3 μ
          have hE2 := hcell_wire hzμ3 ν
          have hE3 := hcell_wire hzν3 μ
          have hE4 := hcell_wire hz3 ν
          have hV_id : plaquetteHolonomy4D V (z, p.2) =
              ((L1 * E1 * L1⁻¹) * ((L1 * L2) * (E2 * E3⁻¹) * (L1 * L2)⁻¹)) *
                (P22 * (L4 * E4⁻¹ * L4⁻¹)) := by
            change V (z, μ) * V (shiftSite4D z μ, ν) *
                (V (shiftSite4D z ν, μ))⁻¹ * (V (z, ν))⁻¹ = _
            dsimp only [P22, E1, E2, E3, E4]; group
          have hdef_V : (d : ℝ) - charPlaq G R (plaquetteHolonomy4D V (z, p.2)) ≤
              64 * δ_f + 24 * δ_w := by
            rw [hV_id]
            have hm_top := deficit_mul_le R
              ((L1 * E1 * L1⁻¹) * ((L1 * L2) * (E2 * E3⁻¹) * (L1 * L2)⁻¹))
              (P22 * (L4 * E4⁻¹ * L4⁻¹))
            have hm_l := deficit_mul_le R
              (L1 * E1 * L1⁻¹) ((L1 * L2) * (E2 * E3⁻¹) * (L1 * L2)⁻¹)
            have hm_r := deficit_mul_le R P22 (L4 * E4⁻¹ * L4⁻¹)
            rw [deficit_conj_eq_lbrc R L1 E1,
              deficit_conj_eq_lbrc R (L1 * L2) (E2 * E3⁻¹)] at hm_l
            rw [deficit_conj_eq_lbrc R L4 E4⁻¹, charPlaq_inv G R E4] at hm_r
            have hm_23 := deficit_mul_le R E2 E3⁻¹
            rw [charPlaq_inv G R E3] at hm_23
            linarith
          have hid := two_wilsonPlaq_deficit_eq_frobNorm_sq L (plaquetteHolonomy4D V (z, p.2))
          change 2 * ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D V (z, p.2))) = _ at hid
          have hsq : frobNorm ((carrierOnto L (plaquetteHolonomy4D V (z, p.2))).1.1 - 1) ^ 2 ≤
              (3 * ε_link) ^ 2 := by
            rw [mul_pow]; dsimp only [ε_link]
            rw [Real.sq_sqrt (by positivity)]
            linarith
          exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
        · change frobNorm ((1 : Matrix _ _ ℂ) - 1) ≤ 3 * ε_link
          rw [sub_self, frobNorm_zero]; positivity
      have htri : frobNorm ((plaquetteHolonomy4D V_pat p).1.1 - 1) ≤
          frobNorm ((plaquetteHolonomy4D V_pat p).1.1 - (plaquetteHolonomy4D V_can p).1.1) +
            frobNorm ((plaquetteHolonomy4D V_can p).1.1 - 1) := by
        have h : (plaquetteHolonomy4D V_pat p).1.1 - 1 =
            ((plaquetteHolonomy4D V_pat p).1.1 - (plaquetteHolonomy4D V_can p).1.1) +
              ((plaquetteHolonomy4D V_can p).1.1 - 1) := by abel
        rw [h]; exact frobNorm_add_le _ _
      linarith only [htri, htel4, hcan_3ε, hrplaq]
    -- 4. Active coarse-link wire alignment (`2 * r_align`):
    have halign_pat : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
        ∀ (η : Fin 4 → Bool), η ∈ faceOffsets4D ℓ.2 →
        ∀ σ : Equiv.Perm (Fin 4),
          frobNorm ((((stapledPathHolonomy V_pat ℓ η σ)⁻¹ *
            carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align := fun ℓ hℓ η hη σ ↦ by
      have hημ : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
      have hboth_col2 : ℓ.1 ∈ regCollarBlocks Nc 2 Λ ∧
          shiftSite4D ℓ.1 ℓ.2 ∈ regCollarBlocks Nc 2 Λ := by
        rcases (Finset.mem_filter.mp hℓ).2 with h1 | h2
        · refine ⟨subset_regCollarBlocks 2 Λ h1,
            regCollarBlocks_mono_lbrc (by decide : 1 ≤ 2) Λ
              (mem_regCollarBlocks_succ_of_shift_lbrc (subset_regCollarBlocks 0 Λ h1) ℓ.2)⟩
        · have hℓ1 : ℓ.1 ∈ regCollarBlocks Nc 1 Λ :=
            Finset.mem_filter.mpr
              ⟨Finset.mem_univ ℓ.1, shiftSite4D ℓ.1 ℓ.2, h2,
                siteInfDist_shiftSite4D_le_one ℓ.1 ℓ.2⟩
          exact ⟨regCollarBlocks_mono_lbrc (by decide : 1 ≤ 2) Λ hℓ1,
            subset_regCollarBlocks 2 Λ h2⟩
      have hfwd_diff : ∀ {w : Site4D Nc}, w ∈ regCollarBlocks Nc 2 Λ →
          frobNorm ((fwdTransPath V_pat (dblSite4D (Nf := Nf) w) η σ).1.1 -
            (fwdTransPath V_can (dblSite4D (Nf := Nf) w) η σ).1.1) ≤ 4 * ε_link :=
        fun {w} hw2 ↦ by
          let ζ0 : Fin 4 → Bool := fun _ ↦ false
          let ζ1 : Fin 4 → Bool := Function.update ζ0 (σ 0) (η (σ 0) || ζ0 (σ 0))
          let ζ2 : Fin 4 → Bool := Function.update ζ1 (σ 1) (η (σ 1) || ζ1 (σ 1))
          let ζ3 : Fin 4 → Bool := Function.update ζ2 (σ 2) (η (σ 2) || ζ2 (σ 2))
          have h1_ν : η (σ 1) = true → ζ1 (σ 1) = false := fun _ ↦ by
            have hne : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
            simp [ζ1, ζ0, hne]
          have h2_ν : η (σ 2) = true → ζ2 (σ 2) = false := fun _ ↦ by
            have hne21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
            have hne20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
            simp [ζ2, ζ1, ζ0, hne21, hne20]
          have hy0 : dblSite4D (Nf := Nf) w = blockSite4D (Nf := Nf) w ζ0 :=
            (blockSite4D_zeroParity w).symm
          have hs0 := condStepSite_blockSite4D_false_lbrc (Nf := Nf) w
            (ζ := ζ0) (ν := σ 0) (η (σ 0)) (fun _ ↦ rfl)
          have hs1 := condStepSite_blockSite4D_false_lbrc (Nf := Nf) w
            (ζ := ζ1) (ν := σ 1) (η (σ 1)) h1_ν
          have hs2 := condStepSite_blockSite4D_false_lbrc (Nf := Nf) w
            (ζ := ζ2) (ν := σ 2) (η (σ 2)) h2_ν
          have hcs_d : ∀ (ζ : Fin 4 → Bool) (ν : Fin 4) (b : Bool),
              frobNorm ((condStepHol V_pat (blockSite4D (Nf := Nf) w ζ) ν b).1.1 -
                (condStepHol V_can (blockSite4D (Nf := Nf) w ζ) ν b).1.1) ≤ ε_link :=
            fun ζ ν b ↦ by
              cases b
              · simp only [condStepHol, Bool.cond_false, sub_self, frobNorm_zero]; exact hε_nn
              · exact hlink_diff (blockSite4D (Nf := Nf) w ζ, ν)
                  (by rw [fineBlock4D_blockSite4D]; exact hw2)
          unfold fwdTransPath; dsimp only; rw [hy0, hs0, hs1, hs2]
          set A1 := (condStepHol V_pat (blockSite4D (Nf := Nf) w ζ0) (σ 0) (η (σ 0))).1
          set A2 := (condStepHol V_pat (blockSite4D (Nf := Nf) w ζ1) (σ 1) (η (σ 1))).1
          set A3 := (condStepHol V_pat (blockSite4D (Nf := Nf) w ζ2) (σ 2) (η (σ 2))).1
          set A4 := (condStepHol V_pat (blockSite4D (Nf := Nf) w ζ3) (σ 3) (η (σ 3))).1
          set B1 := (condStepHol V_can (blockSite4D (Nf := Nf) w ζ0) (σ 0) (η (σ 0))).1
          set B2 := (condStepHol V_can (blockSite4D (Nf := Nf) w ζ1) (σ 1) (η (σ 1))).1
          set B3 := (condStepHol V_can (blockSite4D (Nf := Nf) w ζ2) (σ 2) (η (σ 2))).1
          set B4 := (condStepHol V_can (blockSite4D (Nf := Nf) w ζ3) (σ 3) (η (σ 3))).1
          have t1 := frobNorm_unitary_mul_sub_mul_le_lbrc (A1 * A2 * A3) A4 (B1 * B2 * B3) B4
          have t2 := frobNorm_unitary_mul_sub_mul_le_lbrc (A1 * A2) A3 (B1 * B2) B3
          have t3 := frobNorm_unitary_mul_sub_mul_le_lbrc A1 A2 B1 B2
          have d0 := hcs_d ζ0 (σ 0) (η (σ 0))
          have d1 := hcs_d ζ1 (σ 1) (η (σ 1))
          have d2 := hcs_d ζ2 (σ 2) (η (σ 2))
          have d3 := hcs_d ζ3 (σ 3) (η (σ 3))
          have h12 : frobNorm ((A1 * A2).1 - (B1 * B2).1) ≤ 2 * ε_link :=
            t3.trans (by linarith only [d0, d1])
          have h123 : frobNorm ((A1 * A2 * A3).1 - (B1 * B2 * B3).1) ≤ 3 * ε_link :=
            t2.trans (by linarith only [h12, d2])
          exact t1.trans (by linarith only [h123, d3])
      have hlong_diff : frobNorm
          ((longTwoStep V_pat (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2).1.1 -
            (longTwoStep V_can (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2).1.1) ≤ 2 * ε_link := by
        unfold longTwoStep
        rw [shiftSite4D_blockSite4D_false_lbrc ℓ.1 hημ]
        have d1 := hlink_diff (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2)
          (by rw [fineBlock4D_blockSite4D]; exact hboth_col2.1)
        have d2 := hlink_diff (blockSite4D (Nf := Nf) ℓ.1 (Function.update η ℓ.2 true), ℓ.2)
          (by rw [fineBlock4D_blockSite4D]; exact hboth_col2.1)
        exact (frobNorm_unitary_mul_sub_mul_le_lbrc _ _ _ _).trans (add_le_add d1 d2 |>.trans_eq
          (by ring))
      have hpath_diff : frobNorm ((stapledPathHolonomy V_pat ℓ η σ).1.1 -
            (stapledPathHolonomy V_can ℓ η σ).1.1) ≤ 10 * ε_link := by
        unfold stapledPathHolonomy
        set Fp := (fwdTransPath V_pat (dblSite4D (Nf := Nf) ℓ.1) η σ).1
        set Lp := (longTwoStep V_pat (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2).1
        set Rp :=
          ((fwdTransPath V_pat (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) η σ).1)⁻¹
        set Fc := (fwdTransPath V_can (dblSite4D (Nf := Nf) ℓ.1) η σ).1
        set Lc := (longTwoStep V_can (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2).1
        set Rc :=
          ((fwdTransPath V_can (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) η σ).1)⁻¹
        have t1 := frobNorm_unitary_mul_sub_mul_le_lbrc (Fp * Lp) Rp (Fc * Lc) Rc
        have t2 := frobNorm_unitary_mul_sub_mul_le_lbrc Fp Lp Fc Lc
        have dF := hfwd_diff hboth_col2.1
        have dR : frobNorm (Rp.1 - Rc.1) ≤ 4 * ε_link := by
          rw [frobNorm_unitary_inv_sub_inv_eq_lbrc]
          exact hfwd_diff hboth_col2.2
        have hFL : frobNorm ((Fp * Lp).1 - (Fc * Lc).1) ≤ 6 * ε_link :=
          t2.trans (by linarith only [dF, hlong_diff])
        exact t1.trans (by linarith only [hFL, dR])
      have hcan_eq : stapledPathHolonomy V_can ℓ η σ = carrierOnto L (V ℓ) :=
        (canonicalCoarseBg_stapledPathHolonomy_eq L hNf V ℓ hη σ).1
      rw [← hcan_eq]
      set Γp := stapledPathHolonomy V_pat ℓ η σ
      set Γc := stapledPathHolonomy V_can ℓ η σ
      have hid : ((Γp⁻¹ * Γc).1.1) - 1 = (((Γp⁻¹ : H).1.1)) * (Γc.1.1 - Γp.1.1) := by
        have h1 : (((Γp⁻¹ : H).1.1)) * Γp.1.1 = 1 :=
          congrArg (fun u : unitaryGroup (Fin d) ℂ ↦ u.1) (inv_mul_cancel Γp.1)
        change (((Γp⁻¹ : H).1.1)) * Γc.1.1 - 1 = _
        rw [Matrix.mul_sub, h1]
      rw [hid, frobNorm_unitary_mul_left (Γp⁻¹).1, ← neg_sub Γp.1.1 Γc.1.1, frobNorm_neg]
      linarith only [hpath_diff, hralign]
    exact ⟨hU_chart, hplaq_pat, halign_pat⟩

theorem measurableSet_regExteriorCollarSet
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (r_plaq r_align : ℝ) (V : Link4D Nc → G) :
    MeasurableSet (regExteriorCollarSet L hNf Λ r_plaq r_align V) := by
  let H := carrierRange L
  have hbg_c : Continuous (fun W_out : NonTreeOut4D Nc Nf hNf Λ → G ↦
      nonTreeBgToGroupField L
        (patchNonTree hNf Λ (fun u ↦ canonicalCoarseBg hNf V u.1) W_out)) := by
    refine continuous_pi fun e ↦ ?_
    unfold nonTreeBgToGroupField extendTreeOne patchNonTree
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_eq_left he]
      by_cases hw : fineBlock4D hNf e.1 ∈ Λ
      · simp_rw [dite_eq_left hw]; exact continuous_const
      · simp_rw [dite_eq_right hw]
        exact (continuous_carrierOnto L).comp
          (continuous_apply (⟨⟨e, he⟩, hw⟩ : NonTreeOut4D Nc Nf hNf Λ))
    · simp_rw [dite_eq_right he]; exact continuous_const
  have hfrob_c : ∀ {f : (NonTreeOut4D Nc Nf hNf Λ → G) → H},
      Continuous f →
      Continuous (fun x : NonTreeOut4D Nc Nf hNf Λ → G ↦ frobNorm ((f x).1.1 - 1)) :=
    fun {f} hf ↦ by
      simp_rw [frobNorm_eq_frob]
      exact continuous_norm.comp
        (((continuous_subtype_val.comp continuous_subtype_val).comp hf).sub continuous_const)
  have hcl : IsClosed (regExteriorCollarSet L hNf Λ r_plaq r_align V) := by
    have heq : regExteriorCollarSet L hNf Λ r_plaq r_align V =
        (⋂ p ∈ (Finset.univ.filter fun p : Plaquette4D Nf ↦
            fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ),
          { W_out | frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L
              (patchNonTree hNf Λ (fun u ↦ canonicalCoarseBg hNf V u.1) W_out))
            p).1.1 - 1) ≤ 2 * r_plaq }) ∩
        (⋂ ℓ ∈ regActiveCoarseLinks Nc Λ, ⋂ η ∈ faceOffsets4D ℓ.2,
          ⋂ σ : Equiv.Perm (Fin 4),
            { W_out | frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L
                (patchNonTree hNf Λ (fun u ↦ canonicalCoarseBg hNf V u.1) W_out))
              ℓ η σ)⁻¹ * carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align }) := by
      ext W_out; simp [regExteriorCollarSet]
    rw [heq]
    refine IsClosed.inter
      (isClosed_biInter fun p _ ↦
        isClosed_le (hfrob_c ((continuous_plaquetteHolonomy4D H p).comp hbg_c)) continuous_const)
      (isClosed_biInter fun ℓ _ ↦ isClosed_biInter fun η _ ↦ isClosed_iInter fun σ ↦ ?_)
    have hsp_c : Continuous (fun U_H : Link4D Nf → H ↦ stapledPathHolonomy U_H ℓ η σ) := by
      have hcs_c : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
          Continuous (fun U_H : Link4D Nf → H ↦ condStepHol U_H y ν b) := fun y ν b ↦ by
        cases b
        · exact continuous_const
        · exact continuous_apply (y, ν)
      have hfwd_c : ∀ y : Site4D Nf,
          Continuous (fun U_H : Link4D Nf → H ↦ fwdTransPath U_H y η σ) := fun y ↦ by
        unfold fwdTransPath
        exact (((hcs_c _ _ _).mul (hcs_c _ _ _)).mul (hcs_c _ _ _)).mul (hcs_c _ _ _)
      unfold stapledPathHolonomy longTwoStep
      exact ((hfwd_c _).mul ((continuous_apply _).mul (continuous_apply _))).mul (hfwd_c _).inv
    exact isClosed_le
      (hfrob_c (((hsp_c.comp hbg_c).inv).mul continuous_const)) continuous_const
  exact hcl.measurableSet

theorem measurableSet_regPatchedCollarEvent
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (r_sf r_plaq r_align : ℝ) :
    MeasurableSet (regPatchedCollarEvent L hNf Λ r_sf r_plaq r_align) := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := lieDimSubgroup H hCl
  let Pair := (Link4D Nc → G) × (Link4D Nf → G)
  have hbox_comp : IsCompact
      { x : EuclideanSpace ℝ (Fin m) |
        ∀ i : Fin m, x.ofLp i ∈ Set.Icc (-r_sf) r_sf } := by
    let e := EuclideanSpace.equiv (Fin m) ℝ
    have himg : { x : EuclideanSpace ℝ (Fin m) |
          ∀ i : Fin m, x.ofLp i ∈ Set.Icc (-r_sf) r_sf } =
        e.symm '' (Set.univ.pi fun _ : Fin m ↦ Set.Icc (-r_sf) r_sf) := by
      ext x
      exact ⟨fun hx ↦ ⟨e x, fun i _ ↦ hx i, e.symm_apply_apply x⟩,
        fun ⟨y, hy, hyeq⟩ i ↦ hyeq ▸ hy i (Set.mem_univ i)⟩
    rw [himg]; exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.symm.continuous
  have hcube_cl : IsClosed (expCubeSet H hCl r_sf) :=
    (hbox_comp.image (continuous_expEucl H hCl)).isClosed
  have hproj_c : Continuous (treeGaugeFixedNonTree (H_grp := G) hNf) :=
    (treeGaugeFixedNonTree_props G hNf).1
  have hcan_c : Continuous (canonicalCoarseBg (G := G) hNf) := continuous_canonicalCoarseBg hNf
  have hchart_cl : IsClosed
      { p : Pair |
        p.2 ∈ regNonTreeChartEvent4D L hNf Λ
          (fun u ↦ canonicalCoarseBg hNf p.1 u.1) r_sf } := by
    have heq : { p : Pair |
          p.2 ∈ regNonTreeChartEvent4D L hNf Λ
            (fun u ↦ canonicalCoarseBg hNf p.1 u.1) r_sf } =
        ⋂ u : NonTreeIn4D Nc Nf hNf Λ,
          (fun p : Pair ↦
            (carrierOnto L (canonicalCoarseBg hNf p.1 u.1))⁻¹ *
              carrierOnto L (treeGaugeFixedNonTree hNf p.2 u.1)) ⁻¹'
            expCubeSet H hCl r_sf := by
      ext p; simp only [Set.mem_iInter, Set.mem_preimage]
      refine forall_congr' fun u ↦ ⟨?_, ?_⟩
      · rintro ⟨g, hg, hmul⟩
        have hinv : (carrierOnto L (canonicalCoarseBg hNf p.1 u.1))⁻¹ *
            carrierOnto L (treeGaugeFixedNonTree hNf p.2 u.1) = g := by
          rw [← hmul, inv_mul_cancel_left]
        rwa [hinv]
      · intro hm; exact ⟨_, hm, mul_inv_cancel_left _ _⟩
    rw [heq]
    refine isClosed_iInter fun u ↦ hcube_cl.preimage ?_
    exact (((continuous_carrierOnto L).comp
      ((continuous_apply u.1).comp (hcan_c.comp continuous_fst))).inv).mul
      ((continuous_carrierOnto L).comp
        ((continuous_apply u.1).comp (hproj_c.comp continuous_snd)))
  have hbg_pair_c : Continuous (fun p : Pair ↦
      nonTreeBgToGroupField L
        (patchNonTree hNf Λ (fun u ↦ canonicalCoarseBg hNf p.1 u.1)
          (fun v ↦ treeGaugeFixedNonTree hNf p.2 v.1))) := by
    refine continuous_pi fun e ↦ ?_
    unfold nonTreeBgToGroupField extendTreeOne patchNonTree
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_eq_left he]
      by_cases hw : fineBlock4D hNf e.1 ∈ Λ
      · simp_rw [dite_eq_left hw]
        exact (continuous_carrierOnto L).comp
          ((continuous_apply (⟨e, he⟩ : NonTreeLink4D Nc Nf)).comp
            (hcan_c.comp continuous_fst))
      · simp_rw [dite_eq_right hw]
        exact (continuous_carrierOnto L).comp
          ((continuous_apply (⟨e, he⟩ : NonTreeLink4D Nc Nf)).comp
            (hproj_c.comp continuous_snd))
    · simp_rw [dite_eq_right he]; exact continuous_const
  have hfrob_c : ∀ {f : Pair → H},
      Continuous f → Continuous (fun p : Pair ↦ frobNorm ((f p).1.1 - 1)) := fun {f} hf ↦ by
    simp_rw [frobNorm_eq_frob]
    exact continuous_norm.comp
      (((continuous_subtype_val.comp continuous_subtype_val).comp hf).sub continuous_const)
  have hsp_c : ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      Continuous (fun U_H : Link4D Nf → H ↦ stapledPathHolonomy U_H ℓ η σ) :=
    fun ℓ η σ ↦ by
    have hcs_c : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
        Continuous (fun U_H : Link4D Nf → H ↦ condStepHol U_H y ν b) := fun y ν b ↦ by
      cases b
      · exact continuous_const
      · exact continuous_apply (y, ν)
    have hfwd_c : ∀ y : Site4D Nf,
        Continuous (fun U_H : Link4D Nf → H ↦ fwdTransPath U_H y η σ) := fun y ↦ by
      unfold fwdTransPath
      exact (((hcs_c _ _ _).mul (hcs_c _ _ _)).mul (hcs_c _ _ _)).mul (hcs_c _ _ _)
    unfold stapledPathHolonomy longTwoStep
    exact ((hfwd_c _).mul ((continuous_apply _).mul (continuous_apply _))).mul (hfwd_c _).inv
  have hout_cl : IsClosed
      { p : Pair |
        (fun v : NonTreeOut4D Nc Nf hNf Λ ↦ treeGaugeFixedNonTree hNf p.2 v.1) ∈
          regExteriorCollarSet L hNf Λ r_plaq r_align p.1 } := by
    have heq : { p : Pair |
          (fun v : NonTreeOut4D Nc Nf hNf Λ ↦ treeGaugeFixedNonTree hNf p.2 v.1) ∈
            regExteriorCollarSet L hNf Λ r_plaq r_align p.1 } =
        (⋂ q ∈ (Finset.univ.filter fun q : Plaquette4D Nf ↦
            fineBlock4D hNf q.1 ∈ regCollarBlocks Nc 1 Λ),
          { p : Pair | frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L
              (patchNonTree hNf Λ (fun u ↦ canonicalCoarseBg hNf p.1 u.1)
                (fun v ↦ treeGaugeFixedNonTree hNf p.2 v.1)))
            q).1.1 - 1) ≤ 2 * r_plaq }) ∩
        (⋂ ℓ ∈ regActiveCoarseLinks Nc Λ, ⋂ η ∈ faceOffsets4D ℓ.2,
          ⋂ σ : Equiv.Perm (Fin 4),
            { p : Pair | frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L
                (patchNonTree hNf Λ (fun u ↦ canonicalCoarseBg hNf p.1 u.1)
                  (fun v ↦ treeGaugeFixedNonTree hNf p.2 v.1)))
              ℓ η σ)⁻¹ * carrierOnto L (p.1 ℓ)).1.1) - 1) ≤ 2 * r_align }) := by
      ext p; simp [regExteriorCollarSet]
    rw [heq]
    exact IsClosed.inter
      (isClosed_biInter fun q _ ↦
        isClosed_le (hfrob_c ((continuous_plaquetteHolonomy4D H q).comp hbg_pair_c))
          continuous_const)
      (isClosed_biInter fun ℓ _ ↦ isClosed_biInter fun η _ ↦ isClosed_iInter fun σ ↦
        isClosed_le
          (hfrob_c ((((hsp_c ℓ η σ).comp hbg_pair_c).inv).mul
            ((continuous_carrierOnto L).comp ((continuous_apply ℓ).comp continuous_fst))))
          continuous_const)
  exact (hchart_cl.inter hout_cl).measurableSet

/-- **`LBRC3c` (`iterTowerExpect4D_localCollarGoodEvent_compl_le`):**
    Volume-uniform (`|Nc|`-free!) exponential suppression of `(regPatchedCollarEvent ...)ᶜ`
    proportional strictly to `((regCollarBlocks Nc 3 Λ).card : ℝ)`:
    `iterTowerExpect4D ... ((regPatchedCollarEvent ...)ᶜ.indicator 1) ≤
      ((regCollarBlocks Nc 3 Λ).card : ℝ) * C_lf * Real.exp (-c_lf * β₀)`! -/
theorem iterTowerExpect4D_localCollarGoodEvent_compl_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker δ_f δ_w : ℝ} (ha : 0 < a_ker) (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (h512 : 512 * δ_f ≤ δ_w) :
    ∃ C_lf c_lf : ℝ, 0 < C_lf ∧ 0 < c_lf ∧
      ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
        (Λ : Finset (Site4D Nc))
        {r_sf r_plaq r_align : ℝ},
        Real.sqrt (6112 * δ_f + 8 * δ_w) <
          frobLogRadius (carrierRange L) (isClosed_carrierRange L) →
        2 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_sf →
        7 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ 2 * r_plaq →
        5 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_align →
        ∀ {β₀ : ℝ}, 1 ≤ β₀ →
          iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc 1
            ((regPatchedCollarEvent L (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) Λ
              r_sf r_plaq r_align)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
            ((regCollarBlocks Nc 3 Λ).card : ℝ) * C_lf * Real.exp (-c_lf * β₀) := by
  obtain ⟨C_lf, c_lf, hClf_pos, hclf_pos, hcell⟩ :=
    perCell_badStepEvent_prob_le L ha hδf hδw h512
  refine ⟨C_lf, c_lf, hClf_pos, hclf_pos,
    fun Nc _ Λ {r_sf r_plaq r_align} hdel hrsf hrplaq hralign {β₀} hβ1 ↦ ?_⟩
  let Nf := scaleBox4D 1 Nc
  have hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ := fun _ ↦ rfl
  let s := L.carrier.wilsonPlaq
  let aSeq : ℕ → ℝ := fun _ ↦ a_ker * β₀
  have hs_cont : Continuous s := L.carrier.continuous_wilsonPlaq
  let E_pat := regPatchedCollarEvent L hNf Λ r_sf r_plaq r_align
  have hEp_m : MeasurableSet E_pat :=
    measurableSet_regPatchedCollarEvent L hNf Λ r_sf r_plaq r_align
  let Ω := regCollarBlocks Nc 3 Λ
  have hpt : ∀ p : ScaleTower4D G Nc 1,
      E_patᶜ.indicator (fun _ ↦ (1 : ℝ)) p ≤
        ∑ w ∈ Ω,
          (cellBadStepEvent L hNf δ_f δ_w w).indicator (fun _ ↦ (1 : ℝ)) p := fun p ↦ by
    have hsum_nn : 0 ≤ ∑ w ∈ Ω,
        (cellBadStepEvent L hNf δ_f δ_w w).indicator (fun _ ↦ (1 : ℝ)) p :=
      Finset.sum_nonneg fun w _ ↦ by
        by_cases h : p ∈ cellBadStepEvent L hNf δ_f δ_w w
        · rw [Set.indicator_of_mem h]; exact zero_le_one
        · rw [Set.indicator_of_notMem h]
    by_cases hp : p ∈ E_patᶜ
    · rw [Set.indicator_of_mem hp]
      have hex : ∃ w ∈ Ω, p ∈ cellBadStepEvent L hNf δ_f δ_w w := by
        by_contra hnone
        simp only [not_exists, not_and] at hnone
        exact hp ((polymerBufferComplement_satisfies_collar_hyp L hNf).2 Λ hδf hδw
          hdel hrsf hrplaq hralign hnone)
      obtain ⟨w₀, hw₀, hm₀⟩ := hex
      have hs0 := Finset.single_le_sum
        (f := fun w ↦ (cellBadStepEvent L hNf δ_f δ_w w).indicator (fun _ ↦ (1 : ℝ)) p)
        (fun w _ ↦ by
          by_cases h : p ∈ cellBadStepEvent L hNf δ_f δ_w w
          · rw [Set.indicator_of_mem h]; exact zero_le_one
          · rw [Set.indicator_of_notMem h])
        hw₀
      rwa [Set.indicator_of_mem hm₀] at hs0
    · rw [Set.indicator_of_notMem hp]; exact hsum_nn
  have hB_c : Continuous (iterTowerBoltzmann4D G s aSeq β₀ Nc 1) :=
    (continuous_iterTowerKerProd G hs_cont aSeq Nc 1).mul
      ((continuous_wilsonBoltzmann4D G hs_cont β₀).comp (continuous_towerTopConfig 1))
  have : IsProbabilityMeasure (towerHaar4D G Nc 1) := instIsProbTowerHaar4D G Nc 1
  have hint_ind : ∀ {A : Set (ScaleTower4D G Nc 1)}, MeasurableSet A →
      Integrable (fun p : ScaleTower4D G Nc 1 ↦
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p * A.indicator (fun _ ↦ (1 : ℝ)) p)
        (towerHaar4D G Nc 1) := fun {A} hA ↦ by
    have heq : (fun p : ScaleTower4D G Nc 1 ↦
          iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p * A.indicator (fun _ ↦ (1 : ℝ)) p) =
        A.indicator (iterTowerBoltzmann4D G s aSeq β₀ Nc 1) := by
      funext p
      by_cases h : p ∈ A
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    rw [heq]
    exact (hB_c.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hA
  have hZ_pos : 0 < ∫ tr : ScaleTower4D G Nc 1,
      iterTowerBoltzmann4D G s aSeq β₀ Nc 1 tr ∂(towerHaar4D G Nc 1) := by
    rw [iterTowerBoltzmann4D_partition_eq G hs_cont aSeq β₀ Nc 1]
    exact wilsonPartition4D_pos G hs_cont β₀ Nf
  have hle_sum : iterTowerExpect4D G s aSeq β₀ Nc 1 (E_patᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
      ∑ w ∈ Ω, iterTowerExpect4D G s aSeq β₀ Nc 1
        ((cellBadStepEvent L hNf δ_f δ_w w).indicator fun _ ↦ (1 : ℝ)) := by
    unfold iterTowerExpect4D
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    have hsum_ω := MeasureTheory.integral_finsetSum Ω
      (f := fun w (tr : ScaleTower4D G Nc 1) ↦
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 tr *
          (cellBadStepEvent L hNf δ_f δ_w w).indicator (fun _ ↦ (1 : ℝ)) tr)
      (fun w _ ↦ hint_ind (measurableSet_cellBadStepEvent L hNf δ_f δ_w w))
    rw [← hsum_ω]
    refine integral_mono (hint_ind hEp_m.compl)
      (MeasureTheory.integrable_finsetSum _
        fun w _ ↦ hint_ind (measurableSet_cellBadStepEvent L hNf δ_f δ_w w))
      fun p ↦ ?_
    dsimp only
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hpt p)
      (mul_pos (iterTowerKerProd_pos G hs_cont aSeq Nc 1 p) (Real.exp_pos _)).le
  exact hle_sum.trans
    ((Finset.sum_le_sum fun w _ ↦ hcell Nc hβ1 w).trans_eq
      (by simp only [Finset.sum_const, nsmul_eq_mul]; ring))

private lemma coarseBoltzmann4D_continuous_and_integral_lbrc
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs_cont : Continuous s)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (a β₀ : ℝ) :
    let Nf := scaleBox4D 1 Nc
    Continuous (coarseBoltzmann4D G
      (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β₀) ∧
    (∫ V : Link4D Nc → G,
      coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β₀ V
        ∂(linkHaar4D G Nc)) = wilsonPartition4D G s β₀ Nf := by
  intro Nf
  let μ_c := linkHaar4D G Nc
  let μ_f := linkHaar4D G Nf
  have : IsProbabilityMeasure μ_c := linkHaar4D_isProbabilityMeasure G Nc
  have : IsProbabilityMeasure μ_f := linkHaar4D_isProbabilityMeasure G Nf
  let g_k : (Link4D Nc → G) × (Link4D Nf → G) → ℝ := fun q ↦
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a q.2 q.1 * wilsonBoltzmann4D s β₀ q.2
  have hgk_c : Continuous g_k :=
    ((CovariantStapledBlockGauge4D.continuous_stapledBlockKer G hs_cont a).comp
      (continuous_snd.prodMk continuous_fst)).mul
      ((continuous_wilsonBoltzmann4D G hs_cont β₀).comp continuous_snd)
  have hcb_c : Continuous (coarseBoltzmann4D G
      (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β₀) := by
    unfold coarseBoltzmann4D
    obtain ⟨M_k, hMk⟩ := isCompact_univ.exists_bound_of_continuousOn hgk_c.continuousOn
    exact continuous_of_dominated
      (fun V ↦ (hgk_c.comp
        (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable)
      (fun V ↦ Eventually.of_forall fun U ↦ hMk (V, U) (Set.mem_univ _))
      (integrable_const M_k)
      (Eventually.of_forall fun U ↦
        hgk_c.comp (Continuous.prodMk continuous_id continuous_const))
  refine ⟨hcb_c, ?_⟩
  rw [← iterTowerBoltzmann4D_partition_eq G hs_cont (fun _ ↦ a) β₀ Nc 1]
  unfold coarseBoltzmann4D
  rw [← MeasureTheory.integral_prod _
    (hgk_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  change stapledBlockKer G s a p.2 p.1 * wilsonBoltzmann4D s β₀ p.2 =
    (1 * stapledBlockKer G s a p.2 p.1) * wilsonBoltzmann4D s β₀ p.2
  rw [one_mul]

private lemma iterTowerExpect4D_indicator_split_and_tail_le_lbrc
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs_cont : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {E_pat : Set (ScaleTower4D G Nc 1)} (hEp_m : MeasurableSet E_pat)
    {F_exp : ScaleTower4D G Nc 1 → ℝ} (hFexp_c : Continuous F_exp)
    {M_tail : ℝ} (hF_le : ∀ p ∈ E_patᶜ, F_exp p ≤ M_tail) :
    iterTowerExpect4D G s aSeq β₀ Nc 1 F_exp =
      iterTowerExpect4D G s aSeq β₀ Nc 1 (E_pat.indicator F_exp) +
        iterTowerExpect4D G s aSeq β₀ Nc 1 (E_patᶜ.indicator F_exp) ∧
    iterTowerExpect4D G s aSeq β₀ Nc 1 (E_patᶜ.indicator F_exp) ≤
      M_tail * iterTowerExpect4D G s aSeq β₀ Nc 1 (E_patᶜ.indicator fun _ ↦ (1 : ℝ)) := by
  have hB_c : Continuous (iterTowerBoltzmann4D G s aSeq β₀ Nc 1) :=
    (continuous_iterTowerKerProd G hs_cont aSeq Nc 1).mul
      ((continuous_wilsonBoltzmann4D G hs_cont β₀).comp (continuous_towerTopConfig 1))
  have : IsProbabilityMeasure (towerHaar4D G Nc 1) := instIsProbTowerHaar4D G Nc 1
  have hZ_pos : 0 < wilsonPartition4D G s β₀ (scaleBox4D 1 Nc) :=
    wilsonPartition4D_pos G hs_cont β₀ (scaleBox4D 1 Nc)
  have hZ_eq := iterTowerBoltzmann4D_partition_eq G hs_cont aSeq β₀ Nc 1
  have hi_good : Integrable (fun p : ScaleTower4D G Nc 1 ↦
      iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p * E_pat.indicator F_exp p)
      (towerHaar4D G Nc 1) := by
    have heq : (fun p : ScaleTower4D G Nc 1 ↦
          iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p * E_pat.indicator F_exp p) =
        E_pat.indicator (fun p ↦ iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p * F_exp p) := by
      funext p
      by_cases h : p ∈ E_pat
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    rw [heq]
    exact ((hB_c.mul hFexp_c).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hEp_m
  have hi_bad : Integrable (fun p : ScaleTower4D G Nc 1 ↦
      iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p * E_patᶜ.indicator F_exp p)
      (towerHaar4D G Nc 1) := by
    have heq : (fun p : ScaleTower4D G Nc 1 ↦
          iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p * E_patᶜ.indicator F_exp p) =
        E_patᶜ.indicator (fun p ↦ iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p * F_exp p) := by
      funext p
      by_cases h : p ∈ E_patᶜ
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    rw [heq]
    exact ((hB_c.mul hFexp_c).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hEp_m.compl
  refine ⟨?_, ?_⟩
  · unfold iterTowerExpect4D
    rw [← add_div]
    congr 1
    rw [← integral_add hi_good hi_bad]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    by_cases hp : p ∈ E_pat
    · have hnp : p ∉ E_patᶜ := fun hc ↦ hc hp
      rw [Set.indicator_of_mem hp, Set.indicator_of_notMem hnp, mul_zero, add_zero]
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_mem hp, mul_zero, zero_add]
  · unfold iterTowerExpect4D
    rw [hZ_eq, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    rw [← integral_const_mul]
    have hint2 : Integrable (fun p : ScaleTower4D G Nc 1 ↦
        M_tail * (iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p *
          E_patᶜ.indicator (fun _ ↦ (1 : ℝ)) p)) (towerHaar4D G Nc 1) := by
      have heq : (fun p : ScaleTower4D G Nc 1 ↦
            iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p *
              E_patᶜ.indicator (fun _ ↦ (1 : ℝ)) p) =
          E_patᶜ.indicator (iterTowerBoltzmann4D G s aSeq β₀ Nc 1) := by
        funext p
        by_cases h : p ∈ E_patᶜ
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
      have hi_b : Integrable (fun p : ScaleTower4D G Nc 1 ↦
          iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p *
            E_patᶜ.indicator (fun _ ↦ (1 : ℝ)) p) (towerHaar4D G Nc 1) := by
        rw [heq]
        exact (hB_c.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).indicator hEp_m.compl
      exact hi_b.const_mul _
    refine integral_mono hi_bad hint2 fun p ↦ ?_
    dsimp only
    have hB_nn : 0 ≤ iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p :=
      (mul_pos (iterTowerKerProd_pos G hs_cont aSeq Nc 1 p) (Real.exp_pos _)).le
    by_cases hp : p ∈ E_patᶜ
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, mul_one, mul_comm M_tail]
      exact mul_le_mul_of_nonneg_left (hF_le p hp) hB_nn
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, mul_zero, mul_zero]

set_option maxHeartbeats 800000 in
-- Full-measure local-collar dipole MGF weld exceeds the default 200,000-heartbeat `whnf` limit
-- under `mathlibStandardSet` (same post-elaboration `whnf` pass as Root 844 `TSCM2`).
/-- **`LBRC3d` (`iterTowerExpect4D_fullMeasure_localCollar_dipole_mgf_bound`):**
    **Volume-uniform (`|Nc|`-free!) unconditional full-measure** local-collar dipole MGF bound
    centered at `regCondDipoleCenter` (depends on `(V, outProj U)`, requiring **zero** constant-
    `hX_bot` assumption!): across all base tori `Nc`, all regions `Λ : Finset (Site4D Nc)`, all
    `1 ≤ β₀`, and all `M_φ`-bounded `1`-Lipschitz class observables `φ`, the full-measure MGF
    is bounded by the sub-Gaussian term
    `exp((384 * ∑_p (W_p p)^2 / kappaStapledChart L a_ker β₀) * t^2)` plus
    `((regCollarBlocks Nc 3 Λ).card : ℝ) * C_lf *
      exp(|t| * (2 * M_φ * ∑_p |W_p p|) - c_lf * β₀)` (**zero `|Nc|` factor anywhere!**). -/
theorem iterTowerExpect4D_fullMeasure_localCollar_dipole_mgf_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {a_ker δ_f δ_w r_sf : ℝ},
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 < δ_f → 0 < δ_w → 0 < r_sf →
        512 * δ_f ≤ δ_w →
        Real.sqrt (6112 * δ_f + 8 * δ_w) <
          frobLogRadius (carrierRange L) (isClosed_carrierRange L) →
        2 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_sf →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf +
            (17 / 2 : ℝ) * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        ∃ C_lf c_lf : ℝ, 0 < C_lf ∧ 0 < c_lf ∧
          ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
            (Λ : Finset (Site4D Nc))
            {β₀ M_φ : ℝ},
            1 ≤ β₀ → 0 ≤ M_φ →
            ∀ (W_p : Plaquette4D (scaleBox4D 1 Nc) → ℝ)
              (φ : Plaquette4D (scaleBox4D 1 Nc) → carrierRange L → ℝ),
              (∀ p h u, φ p (h * u * h⁻¹) = φ p u) →
              (∀ p u v, |φ p u - φ p v| ≤ frobNorm (u.1.1 - v.1.1)) →
              (∀ p u, |φ p u| ≤ M_φ) →
              let hNf : ∀ μ : Fin 4, scaleBox4D 1 Nc μ = 2 * Nc μ := fun _ ↦ rfl
              let outProj : (Link4D (scaleBox4D 1 Nc) → G) →
                  (NonTreeOut4D Nc (scaleBox4D 1 Nc) hNf Λ → G) :=
                fun U v ↦ treeGaugeFixedNonTree hNf U v.1
              ∀ t : ℝ,
                iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc 1
                    (fun p ↦ Real.exp (t *
                      (latticeCurvedPlaqDipole4D L W_p φ p.2 -
                        regCondDipoleCenter L hNf Λ (a_ker * β₀) β₀ r_sf W_p φ
                          (fun u ↦ canonicalCoarseBg hNf p.1 u.1)
                          (outProj p.2) p.1))) ≤
                  Real.exp ((384 * (∑ p : Plaquette4D (scaleBox4D 1 Nc), (W_p p) ^ 2) /
                    kappaStapledChart L a_ker β₀) * t ^ 2) +
                  ((regCollarBlocks Nc 3 Λ).card : ℝ) * C_lf *
                    Real.exp
                      (|t| * (2 * M_φ * ∑ p : Plaquette4D (scaleBox4D 1 Nc), |W_p p|) -
                        c_lf * β₀) := by
  obtain ⟨r_0, hr0_pos, hr0_lt, hr0_100, hmgf_reg⟩ :=
    condFluctExpect_regChartEvent_plaqDipole_subgaussian_mgf L
  refine ⟨r_0, hr0_pos, hr0_lt, hr0_100,
    fun {a_ker δ_f δ_w r_sf} ha ha_max hδf hδw hrsf h512 hdel hcov hrm hcap ↦ ?_⟩
  obtain ⟨C_lf, c_lf, hClf_pos, hclf_pos, hcompl⟩ :=
    iterTowerExpect4D_localCollarGoodEvent_compl_le L ha hδf hδw h512
  refine ⟨C_lf, c_lf, hClf_pos, hclf_pos,
    fun Nc _ Λ {β₀ M_φ} hβ1 hMφ W_p φ hφc hφl hφb ↦ ?_⟩
  let Nf := scaleBox4D 1 Nc
  have hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ := fun _ ↦ rfl
  intro _hNf outProj t
  set ε_link : ℝ := Real.sqrt (6112 * δ_f + 8 * δ_w)
  let r_plaq : ℝ := (7 / 2 : ℝ) * ε_link
  let r_align : ℝ := 5 * ε_link
  have hrplaq_nn : 0 ≤ r_plaq := by dsimp [r_plaq, ε_link]; positivity
  have hralign_nn : 0 ≤ r_align := by dsimp [r_align, ε_link]; positivity
  have hcap_reg : 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
      sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) := by
    dsimp only [r_plaq, r_align, ε_link]; linarith
  let s := L.carrier.wilsonPlaq
  let aSeq : ℕ → ℝ := fun _ ↦ a_ker * β₀
  have hs_cont : Continuous s := L.carrier.continuous_wilsonPlaq
  have hβ0_nn : 0 ≤ β₀ := by linarith only [hβ1]
  let E_pat := regPatchedCollarEvent L hNf Λ r_sf r_plaq r_align
  have hEp_m : MeasurableSet E_pat :=
    measurableSet_regPatchedCollarEvent L hNf Λ r_sf r_plaq r_align
  obtain ⟨hEreg_c, hEreg_bdd⟩ :=
    continuous_regCondDipoleCenter L hNf Λ (a_ker * β₀) β₀ hrsf W_p φ hφl
  have hφ_c : ∀ p : Plaquette4D Nf, Continuous (φ p) := fun p ↦ by
    rw [continuous_iff_continuousAt]; intro u₀
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    have hop : IsOpen {u : carrierRange L | frobNorm (u.1.1 - u₀.1.1) < ε} := by
      have hc_fn : Continuous (fun u : carrierRange L ↦ frobNorm (u.1.1 - u₀.1.1)) := by
        simp_rw [frobNorm_eq_frob]
        exact continuous_norm.comp
          ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const)
      exact isOpen_lt hc_fn continuous_const
    have hm0 : u₀ ∈ {u : carrierRange L | frobNorm (u.1.1 - u₀.1.1) < ε} := by
      change frobNorm (u₀.1.1 - u₀.1.1) < ε; rw [sub_self, frobNorm_zero]; exact hε
    filter_upwards [hop.mem_nhds hm0] with u hu
    rw [Real.dist_eq]; exact lt_of_le_of_lt (hφl p u u₀) hu
  have hdipU_c : Continuous (latticeCurvedPlaqDipole4D L W_p φ) := by
    unfold latticeCurvedPlaqDipole4D
    refine continuous_finsetSum _ fun p _ ↦ continuous_const.mul ((hφ_c p).comp ?_)
    have he_c : ∀ e : Link4D Nf, Continuous (fun U : Link4D Nf → G ↦ carrierOnto L (U e)) :=
      fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e)
    unfold plaquetteHolonomy4D; dsimp only
    exact (((he_c _).mul (he_c _)).mul (he_c _).inv).mul (he_c _).inv
  have hcan_in_c : Continuous (fun V : Link4D Nc → G ↦
      fun u : NonTreeIn4D Nc Nf hNf Λ ↦ canonicalCoarseBg hNf V u.1) :=
    continuous_pi fun u ↦ (continuous_apply u.1).comp (continuous_canonicalCoarseBg hNf)
  have hout_c : Continuous outProj :=
    continuous_pi fun v ↦ (continuous_apply v.1).comp (treeGaugeFixedNonTree_props G hNf).1
  let F_exp : ScaleTower4D G Nc 1 → ℝ := fun p ↦
    Real.exp (t * (latticeCurvedPlaqDipole4D L W_p φ p.2 -
      regCondDipoleCenter L hNf Λ (a_ker * β₀) β₀ r_sf W_p φ
        (fun u ↦ canonicalCoarseBg hNf p.1 u.1) (outProj p.2) p.1))
  have hE_tup := (hcan_in_c.comp continuous_fst).prodMk
    ((hout_c.comp continuous_snd).prodMk continuous_fst)
  have hE_pull := hEreg_c.comp hE_tup
  have hFexp_raw := Real.continuous_exp.comp
    ((continuous_const : Continuous fun _ : ScaleTower4D G Nc 1 ↦ t).mul
      ((hdipU_c.comp continuous_snd).sub hE_pull))
  have hFexp_c : Continuous F_exp := hFexp_raw
  have hB_c : Continuous (iterTowerBoltzmann4D G s aSeq β₀ Nc 1) :=
    (continuous_iterTowerKerProd G hs_cont aSeq Nc 1).mul
      ((continuous_wilsonBoltzmann4D G hs_cont β₀).comp (continuous_towerTopConfig 1))
  have : IsProbabilityMeasure (towerHaar4D G Nc 1) := instIsProbTowerHaar4D G Nc 1
  have hZ_pos : 0 < wilsonPartition4D G s β₀ Nf := wilsonPartition4D_pos G hs_cont β₀ Nf
  have hZ_eq := iterTowerBoltzmann4D_partition_eq G hs_cont aSeq β₀ Nc 1
  set M_sg : ℝ := Real.exp ((384 * (∑ p : Plaquette4D Nf, (W_p p) ^ 2) /
    kappaStapledChart L a_ker β₀) * t ^ 2)
  -- 1. Good-event sub-Gaussian slice bound via `LBRC2c`:
  have hgood_le : iterTowerExpect4D G s aSeq β₀ Nc 1 (E_pat.indicator F_exp) ≤ M_sg := by
    unfold iterTowerExpect4D
    rw [hZ_eq, div_le_iff₀ hZ_pos]
    let μ_c := linkHaar4D G Nc
    let μ_f := linkHaar4D G Nf
    have hint_g : Integrable (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p * E_pat.indicator F_exp p) (μ_c.prod μ_f) := by
      have heq : (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
            iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p * E_pat.indicator F_exp p) =
          E_pat.indicator (fun p ↦ iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p * F_exp p) := by
        funext p
        by_cases hp : p ∈ E_pat
        · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
        · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, mul_zero]
      rw [heq]
      change Integrable _ (towerHaar4D G Nc 1)
      exact ((hB_c.mul hFexp_c).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator hEp_m
    change (∫ p : (Link4D Nc → G) × (Link4D Nf → G),
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p *
          E_pat.indicator F_exp p ∂(μ_c.prod μ_f)) ≤
      M_sg * wilsonPartition4D G s β₀ Nf
    rw [MeasureTheory.integral_prod _ hint_g]
    have hV_slice : ∀ V : Link4D Nc → G,
        (∫ U : Link4D Nf → G,
          iterTowerBoltzmann4D G s aSeq β₀ Nc 1 (V, U) *
            E_pat.indicator F_exp (V, U) ∂μ_f) ≤
        M_sg * coarseBoltzmann4D G
          (stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a_ker * β₀)) s β₀ V := fun V ↦ by
      let W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G := fun u ↦ canonicalCoarseBg hNf V u.1
      let S_out := regExteriorCollarSet L hNf Λ r_plaq r_align V
      have hSout_m : MeasurableSet S_out :=
        measurableSet_regExteriorCollarSet L hNf Λ r_plaq r_align V
      let G_reg := regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf
      have hcb_pos : 0 < coarseBoltzmann4D G
          (stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a_ker * β₀)) s β₀ V :=
        (coarseBoltzmann4D_stapled_laws G (Nf := Nf) (Nc := Nc)
          hs_cont (a_ker * β₀) β₀).2.1 V
      have hcf_mgf := (hmgf_reg hNf Λ W_bg_Λ V W_p φ hSout_m ha ha_max hβ0_nn hrsf
        hrplaq_nn hralign_nn hrm (fun W_out hW ↦ hW.1) (fun W_out hW ↦ hW.2)
        hcap_reg hφc hφl).1 t
      have hP_le1 : condFluctExpect G (Nf := Nf) (Nc := Nc) s (a_ker * β₀) β₀
          ((G_reg ∩ (outProj ⁻¹' S_out)).indicator fun _ ↦ (1 : ℝ)) V ≤ 1 := by
        unfold condFluctExpect
        rw [div_le_one hcb_pos]
        unfold coarseBoltzmann4D
        have : IsProbabilityMeasure μ_f := linkHaar4D_isProbabilityMeasure G Nf
        have hker_u_raw :=
          ((CovariantStapledBlockGauge4D.continuous_stapledBlockKer G hs_cont (a_ker * β₀)).comp
            (continuous_id.prodMk
              (continuous_const : Continuous fun _ : Link4D Nf → G ↦ V))).mul
            (continuous_wilsonBoltzmann4D G hs_cont β₀)
        have hker_u_c : Continuous (fun U : Link4D Nf → G ↦
            stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a_ker * β₀) U V *
              wilsonBoltzmann4D s β₀ U) := hker_u_raw
        have hsec_m : MeasurableSet (G_reg ∩ (outProj ⁻¹' S_out)) := by
          have h1 := (condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Λ
            (a_ker * β₀) β₀ W_bg_Λ hrsf (lt_of_le_of_lt hrm hr0_lt)).1
          exact h1.inter (hSout_m.preimage hout_c.measurable)
        have hi_ind : Integrable (fun U : Link4D Nf → G ↦
            stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a_ker * β₀) U V *
              wilsonBoltzmann4D s β₀ U *
              (G_reg ∩ (outProj ⁻¹' S_out)).indicator (fun _ ↦ (1 : ℝ)) U) μ_f := by
          have heq : (fun U : Link4D Nf → G ↦
                stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a_ker * β₀) U V *
                  wilsonBoltzmann4D s β₀ U *
                  (G_reg ∩ (outProj ⁻¹' S_out)).indicator (fun _ ↦ (1 : ℝ)) U) =
              (G_reg ∩ (outProj ⁻¹' S_out)).indicator
                (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a_ker * β₀) U V *
                  wilsonBoltzmann4D s β₀ U) := by
            funext U
            by_cases h : U ∈ G_reg ∩ (outProj ⁻¹' S_out)
            · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
            · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
          rw [heq]
          exact (hker_u_c.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).indicator hsec_m
        refine integral_mono hi_ind
          (hker_u_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          fun U ↦ ?_
        have hkw_nn : 0 ≤ stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a_ker * β₀) U V *
            wilsonBoltzmann4D s β₀ U :=
          (mul_pos (stapledBlockKer_pos G hs_cont _ U V) (Real.exp_pos _)).le
        by_cases h : U ∈ G_reg ∩ (outProj ⁻¹' S_out)
        · rw [Set.indicator_of_mem h, mul_one]
        · rw [Set.indicator_of_notMem h, mul_zero]; exact hkw_nn
      have hcf_le : condFluctExpect G (Nf := Nf) (Nc := Nc) s (a_ker * β₀) β₀
          ((G_reg ∩ (outProj ⁻¹' S_out)).indicator fun U ↦ F_exp (V, U)) V ≤ M_sg :=
        hcf_mgf.trans (mul_le_of_le_one_left (Real.exp_pos _).le hP_le1)
      unfold condFluctExpect at hcf_le
      have hnum_le := (div_le_iff₀ hcb_pos).mp hcf_le
      have hpt_eq : (fun U : Link4D Nf → G ↦
            iterTowerBoltzmann4D G s aSeq β₀ Nc 1 (V, U) * E_pat.indicator F_exp (V, U)) =
          fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a_ker * β₀) U V *
            wilsonBoltzmann4D s β₀ U *
            (G_reg ∩ (outProj ⁻¹' S_out)).indicator (fun U' ↦ F_exp (V, U')) U := by
        funext U
        change (1 * stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a_ker * β₀) U V) *
          wilsonBoltzmann4D s β₀ U * E_pat.indicator F_exp (V, U) = _
        rw [one_mul]
        by_cases h : (V, U) ∈ E_pat
        · have h' : U ∈ G_reg ∩ (outProj ⁻¹' S_out) := h
          rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
        · have h' : U ∉ G_reg ∩ (outProj ⁻¹' S_out) := h
          rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h', mul_zero]
      rw [hpt_eq]
      exact hnum_le
    have : IsProbabilityMeasure μ_c := linkHaar4D_isProbabilityMeasure G Nc
    obtain ⟨hcb_c, hcb_int⟩ :=
      coarseBoltzmann4D_continuous_and_integral_lbrc hs_cont Nc (a_ker * β₀) β₀
    have hmono := integral_mono hint_g.integral_prod_left
      ((hcb_c.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul M_sg) hV_slice
    rw [integral_const_mul] at hmono
    rwa [hcb_int] at hmono
  -- 2. Complement tail bound (`|Nc|`-free):
  let B_obs : ℝ := 2 * M_φ * ∑ p : Plaquette4D Nf, |W_p p|
  have hdip_bdd : ∀ U : Link4D Nf → G,
      |latticeCurvedPlaqDipole4D L W_p φ U| ≤
        M_φ * ∑ p : Plaquette4D Nf, |W_p p| := fun U ↦ by
    unfold latticeCurvedPlaqDipole4D
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [abs_mul, mul_comm M_φ |W_p p|]
    exact mul_le_mul_of_nonneg_left (hφb p _) (abs_nonneg _)
  have hF_le : ∀ p ∈ E_patᶜ, F_exp p ≤ Real.exp (|t| * B_obs) := fun p _ ↦ by
    refine Real.exp_le_exp.mpr ?_
    have habs_diff : |latticeCurvedPlaqDipole4D L W_p φ p.2 -
        regCondDipoleCenter L hNf Λ (a_ker * β₀) β₀ r_sf W_p φ
          (fun u ↦ canonicalCoarseBg hNf p.1 u.1) (outProj p.2) p.1| ≤ B_obs := by
      have h1 := abs_sub (latticeCurvedPlaqDipole4D L W_p φ p.2)
        (regCondDipoleCenter L hNf Λ (a_ker * β₀) β₀ r_sf W_p φ
          (fun u ↦ canonicalCoarseBg hNf p.1 u.1) (outProj p.2) p.1)
      have h2 := hdip_bdd p.2
      have h3 := hEreg_bdd hMφ hφb (fun u ↦ canonicalCoarseBg hNf p.1 u.1) (outProj p.2) p.1
      dsimp only [B_obs]; linarith
    calc t * (latticeCurvedPlaqDipole4D L W_p φ p.2 -
            regCondDipoleCenter L hNf Λ (a_ker * β₀) β₀ r_sf W_p φ
              (fun u ↦ canonicalCoarseBg hNf p.1 u.1) (outProj p.2) p.1)
        ≤ |t * (latticeCurvedPlaqDipole4D L W_p φ p.2 -
            regCondDipoleCenter L hNf Λ (a_ker * β₀) β₀ r_sf W_p φ
              (fun u ↦ canonicalCoarseBg hNf p.1 u.1) (outProj p.2) p.1)| := le_abs_self _
      _ = |t| * |latticeCurvedPlaqDipole4D L W_p φ p.2 -
            regCondDipoleCenter L hNf Λ (a_ker * β₀) β₀ r_sf W_p φ
              (fun u ↦ canonicalCoarseBg hNf p.1 u.1) (outProj p.2) p.1| := abs_mul _ _
      _ ≤ |t| * B_obs := mul_le_mul_of_nonneg_left habs_diff (abs_nonneg t)
  obtain ⟨hsplit_full, htail_le⟩ :=
    iterTowerExpect4D_indicator_split_and_tail_le_lbrc hs_cont aSeq β₀ Nc hEp_m hFexp_c hF_le
  have hlf1 := hcompl Nc Λ (r_sf := r_sf) (r_plaq := r_plaq) (r_align := r_align)
    hdel hcov
    (by dsimp only [r_plaq, ε_link]; linarith)
    (by dsimp only [r_align, ε_link]; linarith)
    (β₀ := β₀) hβ1
  have hm_lf := mul_le_mul_of_nonneg_left hlf1 (Real.exp_pos (|t| * B_obs)).le
  have hexp_comb : Real.exp (|t| * B_obs) *
        (((regCollarBlocks Nc 3 Λ).card : ℝ) * C_lf * Real.exp (-c_lf * β₀)) =
      ((regCollarBlocks Nc 3 Λ).card : ℝ) * C_lf *
        Real.exp (|t| * B_obs - c_lf * β₀) := by
    have heq : Real.exp (|t| * B_obs - c_lf * β₀) =
        Real.exp (|t| * B_obs) * Real.exp (-c_lf * β₀) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [heq]; ring
  rw [hexp_comb] at hm_lf
  rw [hsplit_full]
  exact add_le_add hgood_le (htail_le.trans hm_lf)

end

end Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
