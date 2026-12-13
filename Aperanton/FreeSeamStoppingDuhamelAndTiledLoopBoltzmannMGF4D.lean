/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RegionConditionalExpectation4D
import Aperanton.RoughStoppingDomainStrongMarkov4D
import Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
import Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
import Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Free-Seam Stopping-Domain Duhamel Decoupling and Unsaturated 8-Face Collar Boltzmann MGF
(`Aperanton.FreeSeamStoppingDuhamelAndTiledLoopBoltzmannMGF4D`)

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md` and
`DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md` (`§9BK`,
`FSSD1`–`FSSD4`: eliminating the cold-wall expectation shift `hcw_shift` via free-seam `t = 0`
product decoupling and advancing `hext_mgf` via an unsaturated 8-face symmetric exterior collar
functional welded to `ReflectionPlaneGaussianDominationAndBianchi4D` and `SCHF1c`).

`W = 0` on classical Fubini product-measure factorization on compact Haar spaces, Leibniz
differentiation under the Haar integral, elementary convex exponential majorization, and
Fröhlich–Simon–Spencer reflection-plane Gaussian domination (`GD3b`/`GD3d`). Zero proof holes,
zero custom postulates, zero kernel-bypass evaluators, zero direct `Mathlib.*` imports.

## Core Mathematical Advances (`FSSD1`–`FSSD4`)

1. **Elimination of `hcw_shift` via Free-Seam `t = 0` Decoupling (`FSSD1`):**
   Interpolating between exterior `W_0 = 1` and `W_1 = W` leaves a cold-wall expectation shift
   `domCondExpect ... D Φ 1 - fieldMean` (`hcw_shift`). Instead, for any finite site domain `D`
   with strict interior link predicate `P := domIntLinkPred M D`, we partition `Plaquette4D` into
   `domIntPlaqs M D` (`plaqInside P`), `domExtPlaqs M D` (`¬ plaqReads P`), and `domSeamPlaqs M D`
   (`plaqReads P ∧ ¬ plaqInside P`, cardinality `≤ 6 * (4 * R + 1) ^ 4 ≤ 3750 * R ^ 4` whenever
   `D ⊆ B_{2R-1}(0)`), and interpolate the **seam coupling `t ∈ [0, 1]`** simultaneously in both
   `domSeamCondExpect` (`regionHaar` with fixed exterior `W`) and `fullSeamInterpExpect`
   (`linkHaar4D`). At `t = 0`, the interior and exterior Boltzmann factors decouple across
   `regionHaar × μ_out`, so whenever `Φ` reads only `P` (in particular `plaqCubeCellField s 0` for
   `2 ≤ R` and `B_{R-1}(0) ⊆ D`),
   `domSeamCondExpect G s β M D 0 Φ W = fullSeamInterpExpect G s β M D 0 Φ`
   identically for every exterior configuration `W` (`difference = 0`), eliminating `hcw_shift`
   with zero remainder.
2. **`hcw_shift`-Free `hmgf_shell` and All-20-Families `hoffB` Reduction (`FSSD2`):**
   Combining `FSSD1` with `RoughStoppingDomainStrongMarkov4D` (`SDSM1`–`SDSM3`) and
   `All20FamiliesSpanningCutSetAndHlfFreeHoffB4D` reduces `hmgf_shell` and `hoffB` across all `20`
   compact connected simple Lie families (`CompactSimpleGaugeFamily`) to the `W`-dependent
   free-seam covariance bounds on `domSeamCov` and `fullSeamCov` (`§9BK.4`) plus `hext_mgf` (and
   `hlf_span` for `hoffB`), with `hcw_shift` completely absent.
3. **Unsaturated 8-Face Symmetric Exterior Collar Functional & `GD3`/`SCHF1c` MGF Welds (`FSSD3`):**
   Per `§9BK.4` and the `2π`-wrapping / `12 d`-saturation audit (a single thin `R × R` Wilson loop
   wraps to `0` at `R ^ 2 * θ₀ ∈ 2π ℤ` and saturates at `2 d` for large UV-cone radii), we define
   `eightFaceExtFlux4D` summing `1 - plaqCubeCellField` across the `8` symmetric exterior unit
   4-cubes at `±(2 * R + 4) e_μ` (`ceiling = 96 * d * R ^ 4`, gauge-invariant, strictly exterior
   to `ballLinkPred M (2 * R) 0`, sensitive to opposite-face localized packets `W_opp`, composable
   with any covariant exterior smearing `S_ext`, and scaling as `≥ (4 / 3) * R ^ 4 * θ₀ ^ 2` with
   zero `2π` wrapping across all `R ≥ 1` and `θ₀ ∈ (0, π]` on `SDSM4`'s `U_unif`). Using
   `ReflectionPlaneGaussianDominationAndBianchi4D` (`GD3b`/`GD3d`), we prove unconditional MGF
   bounds `≤ exp 50` (`SU(2)`) and `≤ exp (25 * n ^ 2)` (`SU(n)`) across coupling radii
   `48 * c_tilt * R ^ 4 ≤ β`, and using `SCHF1c` (`EB2`, `evenCollarBandGoodEvent4D`) we prove an
   unconditional all-radii macroscopic-band exponential tail bound `≤ 1` eventually in `m` for
   every measurable exterior smearing `S_ext`, reducing `hext_mgf` (`M_ext = M_small + 1`) to the
   joint small-field event `roughSpanGoodEvent ∩ evenCollarBandGoodEvent4D`.
4. **Concrete `SU(2)` and `SU(3)` Verifications (`FSSD4`):**
   Unconditional `SU(2)` and `SU(3)` checks of exact `t = 0` free-seam decoupling, `exp 50` and
   `exp 225` coupling-radii MGF bounds, `U_unif` scaling, and `m = 8, R = 2` seam count `≤ 39366`.

## What this file does not prove (`Law 51`)

* `(UNB)` is not proved; `hoffB` is not proved; `hseq` and `hmgf` (`hmgf_shell`) are not proved.
* Neither the free-seam boundary covariance bounds (`hseam_dom`, `hseam_full`), nor the mesoscopic
  joint small-field MGF bound `M_small` above coupling radii, nor `hlf_span` inside this file, nor
  `52.8(2)`, `52.8(3)`, nor the four-dimensional continuum Yang–Mills mass gap
  (`CLAY_STATEMENT_4D`) is proved here.
-/

set_option autoImplicit false

namespace Aperanton.FreeSeamStoppingDuhamelAndTiledLoopBoltzmannMGF4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.ContinuumO4Restoration4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.AllCompactSimpleLieGroups
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.OffDiagOSDatum (ballN)
open Aperanton.CarrierSmallBallRate4D (charPlaq_one_dim)
open Aperanton.RegionConditionalExpectation4D
open Aperanton.RoughStoppingDomainStrongMarkov4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4D
open Aperanton.SUNCompactSimpleLieGroup4D

noncomputable section

/-!
## Section 1 (`FSSD1`): Three-Way Plaquette Partition and Exact Free-Seam `t = 0` Decoupling
(`hcw_shift = 0`)
-/

section FreeSeamPartitionAndDecoupling

/-- Decidability of `plaqInside Q` whenever `Q` is a decidable link predicate. -/
instance instDecidablePredPlaqInside {N : Fin 4 → ℕ} (Q : Link4D N → Prop) [DecidablePred Q] :
    DecidablePred (plaqInside Q) :=
  fun p ↦ by unfold plaqInside; infer_instance

/-- Strictly interior plaquettes of site domain `D`: all four boundary links satisfy
    `domIntLinkPred M D` (`plaqInside`). -/
def domIntPlaqs (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M))) :
    Finset (Plaquette4D (cube4 M)) :=
  Finset.univ.filter (plaqInside (domIntLinkPred M D))

/-- Strictly exterior plaquettes of site domain `D`: zero boundary links satisfy
    `domIntLinkPred M D` (`¬ plaqReads`). -/
def domExtPlaqs (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M))) :
    Finset (Plaquette4D (cube4 M)) :=
  Finset.univ.filter fun p ↦ ¬ plaqReads (domIntLinkPred M D) p

/-- Boundary seam plaquettes of site domain `D`: plaquettes reading at least one interior link
    (`plaqReads`) and at least one exterior link (`¬ plaqInside`). -/
def domSeamPlaqs (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M))) :
    Finset (Plaquette4D (cube4 M)) :=
  Finset.univ.filter fun p ↦
    plaqReads (domIntLinkPred M D) p ∧ ¬ plaqInside (domIntLinkPred M D) p

/-- Seam-interpolated Wilson Boltzmann weight at seam coupling `t : ℝ`, decoupling into pure
    interior × pure exterior factors at `t = 0` and recovering `wilsonBoltzmann4D` at `t = 1`. -/
def seamInterpBoltzmann {G : Type*} [Group G] (s : G → ℝ) (β : ℝ)
    (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M))) (t : ℝ)
    (U : Link4D (cube4 M) → G) : ℝ :=
  Real.exp (β * (∑ p ∈ domIntPlaqs M D, s (plaquetteHolonomy4D U p)) +
    β * (∑ p ∈ domExtPlaqs M D, s (plaquetteHolonomy4D U p)) +
    t * (β * (∑ p ∈ domSeamPlaqs M D, s (plaquetteHolonomy4D U p))))

/-- Conditional `t`-seam Gibbs expectation over `regionHaar G (cube4 M) (domIntLinkPred M D)` with
    exterior configuration `W` held fixed. -/
def domSeamCondExpect (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M)))
    (t : ℝ) (Φ : (Link4D (cube4 M) → G) → ℝ) (W : Link4D (cube4 M) → G) : ℝ :=
  (∫ u_in : Subtype (domIntLinkPred M D) → G,
      seamInterpBoltzmann s β M D t (patchDomLinks M D u_in W) *
        Φ (patchDomLinks M D u_in W) ∂(regionHaar G (cube4 M) (domIntLinkPred M D))) /
    (∫ u_in : Subtype (domIntLinkPred M D) → G,
      seamInterpBoltzmann s β M D t (patchDomLinks M D u_in W)
        ∂(regionHaar G (cube4 M) (domIntLinkPred M D)))

/-- Full-torus `t`-seam Gibbs expectation over `linkHaar4D G (cube4 M)`. -/
def fullSeamInterpExpect (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M)))
    (t : ℝ) (Φ : (Link4D (cube4 M) → G) → ℝ) : ℝ :=
  (∫ U : Link4D (cube4 M) → G, seamInterpBoltzmann s β M D t U * Φ U
      ∂(linkHaar4D G (cube4 M))) /
    (∫ U : Link4D (cube4 M) → G, seamInterpBoltzmann s β M D t U
      ∂(linkHaar4D G (cube4 M)))

/-- Connected covariance under the conditional `t`-seam Gibbs measure on `domIntLinkPred M D` with
    exterior `W` fixed. -/
def domSeamCov (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M)))
    (W : Link4D (cube4 M) → G) (t : ℝ)
    (Φ : (Link4D (cube4 M) → G) → ℝ)
    (ψ : (Subtype (domIntLinkPred M D) → G) → ℝ) : ℝ :=
  (∫ u_in : Subtype (domIntLinkPred M D) → G,
      seamInterpBoltzmann s β M D t (patchDomLinks M D u_in W) *
        (Φ (patchDomLinks M D u_in W) * ψ u_in)
      ∂(regionHaar G (cube4 M) (domIntLinkPred M D))) /
    (∫ u_in : Subtype (domIntLinkPred M D) → G,
      seamInterpBoltzmann s β M D t (patchDomLinks M D u_in W)
      ∂(regionHaar G (cube4 M) (domIntLinkPred M D))) -
  domSeamCondExpect G s β M D t Φ W *
    ((∫ u_in : Subtype (domIntLinkPred M D) → G,
        seamInterpBoltzmann s β M D t (patchDomLinks M D u_in W) * ψ u_in
        ∂(regionHaar G (cube4 M) (domIntLinkPred M D))) /
      (∫ u_in : Subtype (domIntLinkPred M D) → G,
        seamInterpBoltzmann s β M D t (patchDomLinks M D u_in W)
        ∂(regionHaar G (cube4 M) (domIntLinkPred M D))))

/-- Connected covariance under the full-torus `t`-seam Gibbs measure on `linkHaar4D G (cube4 M)`. -/
def fullSeamCov (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M)))
    (t : ℝ) (Φ Ψ : (Link4D (cube4 M) → G) → ℝ) : ℝ :=
  (∫ U : Link4D (cube4 M) → G, seamInterpBoltzmann s β M D t U * (Φ U * Ψ U)
      ∂(linkHaar4D G (cube4 M))) /
    (∫ U : Link4D (cube4 M) → G, seamInterpBoltzmann s β M D t U
      ∂(linkHaar4D G (cube4 M))) -
  fullSeamInterpExpect G s β M D t Φ * fullSeamInterpExpect G s β M D t Ψ

private lemma mem_domIntPlaqs_iff {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M)))
    (p : Plaquette4D (cube4 M)) :
    p ∈ domIntPlaqs M D ↔ plaqInside (domIntLinkPred M D) p := by
  unfold domIntPlaqs
  exact ⟨fun h ↦ (Finset.mem_filter.mp h).2,
    fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩⟩

private lemma mem_domExtPlaqs_iff {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M)))
    (p : Plaquette4D (cube4 M)) :
    p ∈ domExtPlaqs M D ↔ ¬ plaqReads (domIntLinkPred M D) p := by
  unfold domExtPlaqs
  exact ⟨fun h ↦ (Finset.mem_filter.mp h).2,
    fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩⟩

private lemma mem_domSeamPlaqs_iff {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M)))
    (p : Plaquette4D (cube4 M)) :
    p ∈ domSeamPlaqs M D ↔
      plaqReads (domIntLinkPred M D) p ∧ ¬ plaqInside (domIntLinkPred M D) p := by
  unfold domSeamPlaqs
  exact ⟨fun h ↦ (Finset.mem_filter.mp h).2,
    fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩⟩

private lemma plaqInside_imp_plaqReads {N : Fin 4 → ℕ} {Q : Link4D N → Prop}
    {p : Plaquette4D N} (h : plaqInside Q p) : plaqReads Q p :=
  Or.inl h.1

private lemma card_plaqPlane4D_fssd : Fintype.card PlaqPlane4D = 6 := by
  decide

private lemma torusCoordDist_self_fssd (M : ℕ) (u : ZMod M) :
    torusCoordDist M u u = 0 := by
  unfold torusCoordDist; simp

private lemma torusCoordDist_symm_fssd (M : ℕ) (u v : ZMod M) :
    torusCoordDist M u v = torusCoordDist M v u :=
  min_comm _ _

private lemma torusCoordDist_triangle_fssd {M : ℕ} [NeZero M] (a b c : ZMod M) :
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

private lemma torusInfDist_symm_fssd (M : ℕ) (x y : Site4D (cube4 M)) :
    torusInfDist M x y = torusInfDist M y x := by
  unfold torusInfDist
  exact Finset.sup_congr rfl fun μ _ ↦ torusCoordDist_symm_fssd M (x μ) (y μ)

private lemma torusInfDist_triangle_fssd {M : ℕ} [NeZero M] (x y z : Site4D (cube4 M)) :
    torusInfDist M x z ≤ torusInfDist M x y + torusInfDist M y z := by
  unfold torusInfDist
  refine Finset.sup_le fun μ _ ↦ ?_
  have ht := torusCoordDist_triangle_fssd (M := M) (x μ) (y μ) (z μ)
  have h1 : torusCoordDist M (x μ) (y μ) ≤
      Finset.univ.sup fun ν : Fin 4 ↦ torusCoordDist M (x ν) (y ν) :=
    Finset.le_sup (f := fun ν : Fin 4 ↦ torusCoordDist M (x ν) (y ν)) (Finset.mem_univ μ)
  have h2 : torusCoordDist M (y μ) (z μ) ≤
      Finset.univ.sup fun ν : Fin 4 ↦ torusCoordDist M (y ν) (z ν) :=
    Finset.le_sup (f := fun ν : Fin 4 ↦ torusCoordDist M (y ν) (z ν)) (Finset.mem_univ μ)
  omega

private lemma torusCoordDist_add_one_le_fssd {M : ℕ} [NeZero M] (a : ZMod M) :
    torusCoordDist M a (a + 1) ≤ 1 := by
  have h1 : torusInfDist M (fun _ : Fin 4 ↦ a) (shiftSite4D (fun _ : Fin 4 ↦ a) 0) ≤ 1 :=
    torusInfDist_shiftSite4D_le_one (fun _ : Fin 4 ↦ a) 0
  have hle : torusCoordDist M a (shiftSite4D (fun _ : Fin 4 ↦ a) 0 0) ≤
      torusInfDist M (fun _ : Fin 4 ↦ a) (shiftSite4D (fun _ : Fin 4 ↦ a) 0) :=
    Finset.le_sup (f := fun μ : Fin 4 ↦
      torusCoordDist M a (shiftSite4D (fun _ : Fin 4 ↦ a) 0 μ)) (Finset.mem_univ (0 : Fin 4))
  have hs : shiftSite4D (fun _ : Fin 4 ↦ a) 0 0 = a + 1 := by simp [shiftSite4D]
  rw [hs] at hle
  exact hle.trans h1

private lemma torusCoordDist_le_one_of_eq_or_succ_fssd {M : ℕ} [NeZero M] {a b : ZMod M}
    (h : a = b ∨ a = b + 1 ∨ b = a + 1) : torusCoordDist M a b ≤ 1 := by
  rcases h with rfl | rfl | rfl
  · exact (le_of_eq (torusCoordDist_self_fssd M _)).trans (Nat.zero_le 1)
  · exact (le_of_eq (torusCoordDist_symm_fssd M (b + 1) b)).trans
      (torusCoordDist_add_one_le_fssd b)
  · exact torusCoordDist_add_one_le_fssd a

private lemma linkInUnitCube4D_of_plaq_four {M : ℕ} (p : Plaquette4D (cube4 M)) :
    linkInUnitCube4D M p.1 (p.1, p.2.1.1) ∧
    linkInUnitCube4D M p.1 (shiftSite4D p.1 p.2.1.1, p.2.1.2) ∧
    linkInUnitCube4D M p.1 (shiftSite4D p.1 p.2.1.2, p.2.1.1) ∧
    linkInUnitCube4D M p.1 (p.1, p.2.1.2) := by
  have hab : p.2.1.1 ≠ p.2.1.2 := ne_of_lt p.2.2
  refine ⟨⟨rfl, fun _ _ ↦ Or.inl rfl⟩, ?_, ?_, ⟨rfl, fun _ _ ↦ Or.inl rfl⟩⟩
  · refine ⟨by simp [shiftSite4D, Function.update_of_ne hab.symm], fun ρ _ ↦ ?_⟩
    by_cases hρa : ρ = p.2.1.1
    · subst hρa; exact Or.inr (by simp [shiftSite4D])
    · exact Or.inl (by simp [shiftSite4D, Function.update_of_ne hρa])
  · refine ⟨by simp [shiftSite4D, Function.update_of_ne hab], fun ρ _ ↦ ?_⟩
    by_cases hρb : ρ = p.2.1.2
    · subst hρb; exact Or.inr (by simp [shiftSite4D])
    · exact Or.inl (by simp [shiftSite4D, Function.update_of_ne hρb])

private lemma linkInUnitCube4D_of_cubeFace_fssd {M : ℕ} (x : Site4D (cube4 M))
    (f : CubeFace4D) :
    linkInUnitCube4D M x (cubeShiftSite x f.1.1, f.1.2.1.1) ∧
    linkInUnitCube4D M x (shiftSite4D (cubeShiftSite x f.1.1) f.1.2.1.1, f.1.2.1.2) ∧
    linkInUnitCube4D M x (shiftSite4D (cubeShiftSite x f.1.1) f.1.2.1.2, f.1.2.1.1) ∧
    linkInUnitCube4D M x (cubeShiftSite x f.1.1, f.1.2.1.2) := by
  set y := cubeShiftSite x f.1.1
  set a := f.1.2.1.1
  set b := f.1.2.1.2
  have ha : f.1.1 a = false := f.2.1
  have hb : f.1.1 b = false := f.2.2
  have hab : a ≠ b := ne_of_lt f.1.2.2
  have hy_coord : ∀ ρ : Fin 4, y ρ = x ρ ∨ y ρ = x ρ + 1 := fun ρ ↦ by
    dsimp only [y]; rw [cubeShiftSite_apply]; cases f.1.1 ρ <;> simp
  have hya : y a = x a := by dsimp only [y]; rw [cubeShiftSite_apply, ha]; simp
  have hyb : y b = x b := by dsimp only [y]; rw [cubeShiftSite_apply, hb]; simp
  refine ⟨⟨hya, fun ρ _ ↦ hy_coord ρ⟩, ?_, ?_, ⟨hyb, fun ρ _ ↦ hy_coord ρ⟩⟩
  · refine ⟨by simp only [shiftSite4D, Function.update_of_ne hab.symm, hyb], fun ρ _ ↦ ?_⟩
    by_cases hρa : ρ = a
    · rw [hρa]; simp only [shiftSite4D, Function.update_self, hya]; exact Or.inr trivial
    · simp only [shiftSite4D, Function.update_of_ne hρa]; exact hy_coord ρ
  · refine ⟨by simp only [shiftSite4D, Function.update_of_ne hab, hya], fun ρ _ ↦ ?_⟩
    by_cases hρb : ρ = b
    · rw [hρb]; simp only [shiftSite4D, Function.update_self, hyb]; exact Or.inr trivial
    · simp only [shiftSite4D, Function.update_of_ne hρb]; exact hy_coord ρ

private lemma torusInfDist_le_one_of_linkInUnitCube4D_fssd {M : ℕ} [NeZero M]
    {x y : Site4D (cube4 M)} {e : Link4D (cube4 M)}
    (hx : linkInUnitCube4D M x e) (hy : linkInUnitCube4D M y e) :
    torusInfDist M x y ≤ 1 := by
  unfold torusInfDist
  refine Finset.sup_le fun ρ _ ↦ torusCoordDist_le_one_of_eq_or_succ_fssd ?_
  by_cases hρ : ρ = e.2
  · subst hρ; exact Or.inl (hx.1.symm.trans hy.1)
  · rcases hx.2 ρ hρ with hx0 | hx1 <;> rcases hy.2 ρ hρ with hy0 | hy1
    · exact Or.inl (hx0.symm.trans hy0)
    · exact Or.inr (Or.inl (hx0.symm.trans hy1))
    · exact Or.inr (Or.inr (hy0.symm.trans hx1))
    · exact Or.inl (by have h := hx1.symm.trans hy1; linear_combination h)

private lemma exists_ballCode_twoR_fssd {M R : ℕ} [NeZero M] {u : ZMod M}
    (hu : torusCoordDist M 0 u ≤ 2 * R) :
    ∃ c : Fin (4 * R + 1), (((c : ℕ) : ℤ) - ((2 * R : ℕ) : ℤ) : ZMod M) = u := by
  unfold torusCoordDist at hu
  rw [zero_sub, sub_zero] at hu
  rcases min_le_iff.mp hu with hneg | hpos
  · refine ⟨⟨2 * R - (-u).val, by omega⟩, ?_⟩
    have hsub : (((2 * R - (-u).val : ℕ) : ℤ) - ((2 * R : ℕ) : ℤ)) =
        -(((-u).val : ℕ) : ℤ) := by omega
    dsimp only
    rw [← Int.cast_sub, hsub, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, neg_neg]
  · refine ⟨⟨2 * R + u.val, by omega⟩, ?_⟩
    have hadd : (((2 * R + u.val : ℕ) : ℤ) - ((2 * R : ℕ) : ℤ)) = ((u.val : ℕ) : ℤ) := by omega
    dsimp only
    rw [← Int.cast_sub, hadd, Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma plaqCubeCellField_zero_patchDomLinks_eq_fssd {G : Type*} [Group G] (s : G → ℝ)
    {M R : ℕ} [NeZero M] (hR2 : 2 ≤ R) (D : Finset (Site4D (cube4 M)))
    (hinner : ∀ u : Site4D (cube4 M), torusInfDist M 0 u < R → u ∈ D)
    (u_in : Subtype (domIntLinkPred M D) → G)
    (W₁ W₂ : Link4D (cube4 M) → G) :
    plaqCubeCellField s 0 (patchDomLinks M D u_in W₁) =
      plaqCubeCellField s 0 (patchDomLinks M D u_in W₂) := by
  have hint_of_zero : ∀ e : Link4D (cube4 M), linkInUnitCube4D M 0 e → domIntLinkPred M D e :=
    fun e h0e x hnx hxe ↦ by
      have hd : torusInfDist M 0 x ≤ 1 := by
        rw [torusInfDist_symm_fssd]
        exact torusInfDist_le_one_of_linkInUnitCube4D_fssd hxe h0e
      exact hnx (hinner x (by omega))
  unfold plaqCubeCellField
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  obtain ⟨h1, h2, h3, h4⟩ := linkInUnitCube4D_of_cubeFace_fssd (0 : Site4D (cube4 M)) f
  have hi1 := hint_of_zero _ h1
  have hi2 := hint_of_zero _ h2
  have hi3 := hint_of_zero _ h3
  have hi4 := hint_of_zero _ h4
  congr 1
  unfold plaquetteHolonomy4D patchDomLinks
  simp only [hi1, hi2, hi3, hi4, ↓reduceDIte]

private lemma finset_sum_threeWay_plaq {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M)))
    (f : Plaquette4D (cube4 M) → ℝ) :
    ∑ p : Plaquette4D (cube4 M), f p =
      (∑ p ∈ domIntPlaqs M D, f p) +
        (∑ p ∈ domExtPlaqs M D, f p) +
        (∑ p ∈ domSeamPlaqs M D, f p) := by
  have hpt : ∀ p : Plaquette4D (cube4 M),
      f p = (if p ∈ domIntPlaqs M D then f p else 0) +
        (if p ∈ domExtPlaqs M D then f p else 0) +
        (if p ∈ domSeamPlaqs M D then f p else 0) := fun p ↦ by
    by_cases hin : p ∈ domIntPlaqs M D
    · have hp_in := (mem_domIntPlaqs_iff D p).mp hin
      have hp_rd := plaqInside_imp_plaqReads hp_in
      have hne_ext : p ∉ domExtPlaqs M D := fun hx ↦ (mem_domExtPlaqs_iff D p).mp hx hp_rd
      have hne_seam : p ∉ domSeamPlaqs M D := fun hs ↦ ((mem_domSeamPlaqs_iff D p).mp hs).2 hp_in
      simp only [hin, hne_ext, hne_seam, ↓reduceIte, add_zero]
    · have hnp_in : ¬ plaqInside (domIntLinkPred M D) p :=
        fun h ↦ hin ((mem_domIntPlaqs_iff D p).mpr h)
      by_cases hrd : plaqReads (domIntLinkPred M D) p
      · have hne_ext : p ∉ domExtPlaqs M D := fun hx ↦ (mem_domExtPlaqs_iff D p).mp hx hrd
        have hseam : p ∈ domSeamPlaqs M D := (mem_domSeamPlaqs_iff D p).mpr ⟨hrd, hnp_in⟩
        simp only [hin, hne_ext, hseam, ↓reduceIte, zero_add]
      · have hext : p ∈ domExtPlaqs M D := (mem_domExtPlaqs_iff D p).mpr hrd
        have hne_seam : p ∉ domSeamPlaqs M D := fun hs ↦ hrd ((mem_domSeamPlaqs_iff D p).mp hs).1
        simp only [hin, hext, hne_seam, ↓reduceIte, zero_add, add_zero]
  rw [Finset.sum_congr rfl fun p _ ↦ hpt p, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.univ_inter, Finset.univ_inter]

/-- **FSSD1a (`card_domSeamPlaqs_and_wilsonAction_threeWay_split`):**
    1. Exact three-way decomposition of `wilsonAction4D` into strictly interior (`domIntPlaqs`),
       strictly exterior (`domExtPlaqs`), and boundary seam (`domSeamPlaqs`) sums, with
       `seamInterpBoltzmann s β M D 1 U = wilsonBoltzmann4D s β U` for every `U`;
    2. Whenever `D ⊆ B_{2R-1}(0)` (`1 ≤ R`, `4 * R + 4 ≤ M`), every `p ∈ domSeamPlaqs M D`
       satisfies `p.1 ∈ D` and `torusInfDist M 0 p.1 ≤ 2 * R`, with `(domSeamPlaqs M D).card ≤
       6 * (4 * R + 1) ^ 4` and `(domSeamPlaqs M D).card ≤ 3750 * R ^ 4` (zero isoperimetric
       assumption);
    3. Whenever `2 ≤ R` and `B_{R-1}(0) ⊆ D`, every `p ∈ domSeamPlaqs M D` has `R - 1 ≤
       torusInfDist M 0 p.1`, and `plaqCubeCellField s 0` reads strictly inside
       `domIntLinkPred M D`. -/
theorem card_domSeamPlaqs_and_wilsonAction_threeWay_split
    {G : Type*} [Group G] {M R : ℕ} [NeZero M] (hR : 1 ≤ R) (hM : 4 * R + 4 ≤ M)
    (D : Finset (Site4D (cube4 M))) :
    ((∀ v ∈ D, torusInfDist M 0 v < 2 * R) →
      (∀ p ∈ domSeamPlaqs M D, p.1 ∈ D ∧ torusInfDist M 0 p.1 ≤ 2 * R) ∧
      (domSeamPlaqs M D).card ≤ 6 * (4 * R + 1) ^ 4 ∧
      (domSeamPlaqs M D).card ≤ 3750 * R ^ 4) ∧
    ((2 ≤ R → (∀ u : Site4D (cube4 M), torusInfDist M 0 u < R → u ∈ D) →
      (∀ p ∈ domSeamPlaqs M D, R - 1 ≤ torusInfDist M 0 p.1) ∧
      ∀ (s : G → ℝ) (u_in : Subtype (domIntLinkPred M D) → G)
        (W₁ W₂ : Link4D (cube4 M) → G),
        plaqCubeCellField s 0 (patchDomLinks M D u_in W₁) =
          plaqCubeCellField s 0 (patchDomLinks M D u_in W₂))) ∧
    (∀ (s : G → ℝ) (β : ℝ) (U : Link4D (cube4 M) → G),
      wilsonAction4D s β U =
        β * (∑ p ∈ domIntPlaqs M D, s (plaquetteHolonomy4D U p)) +
          β * (∑ p ∈ domExtPlaqs M D, s (plaquetteHolonomy4D U p)) +
          β * (∑ p ∈ domSeamPlaqs M D, s (plaquetteHolonomy4D U p)) ∧
      seamInterpBoltzmann s β M D 1 U = wilsonBoltzmann4D s β U) := by
  have _ := hM
  refine ⟨fun houter ↦ ?_, fun hR2 hinner ↦ ?_, fun s β U ↦ ?_⟩
  · have hp_out : ∀ p ∈ domSeamPlaqs M D, p.1 ∈ D ∧ torusInfDist M 0 p.1 ≤ 2 * R := fun p hp ↦ by
      obtain ⟨hrd, _⟩ := (mem_domSeamPlaqs_iff D p).mp hp
      obtain ⟨hc1, hc2, hc3, hc4⟩ := linkInUnitCube4D_of_plaq_four p
      have hp1_inD : p.1 ∈ D := by
        by_contra hnot
        rcases hrd with h1 | h2 | h3 | h4
        · exact h1 p.1 hnot hc1
        · exact h2 p.1 hnot hc2
        · exact h3 p.1 hnot hc3
        · exact h4 p.1 hnot hc4
      exact ⟨hp1_inD, (houter p.1 hp1_inD).le⟩
    let decodePlaq : ((Fin 4 → Fin (4 * R + 1)) × PlaqPlane4D) → Plaquette4D (cube4 M) :=
      fun c ↦ (fun μ ↦ (((c.1 μ : ℕ) : ℤ) - ((2 * R : ℕ) : ℤ) : ZMod M), c.2)
    have hsub : domSeamPlaqs M D ⊆ Finset.univ.image decodePlaq := fun p hp ↦ by
      have hd2R : torusInfDist M 0 p.1 ≤ 2 * R := (hp_out p hp).2
      have hcoord : ∀ μ : Fin 4,
          ∃ c : Fin (4 * R + 1), (((c : ℕ) : ℤ) - ((2 * R : ℕ) : ℤ) : ZMod M) = p.1 μ := fun μ ↦
        exists_ballCode_twoR_fssd ((Finset.le_sup (f := fun ν : Fin 4 ↦
          torusCoordDist M ((0 : Site4D (cube4 M)) ν) (p.1 ν)) (Finset.mem_univ μ)).trans hd2R)
      choose c0 hc0 using hcoord
      exact Finset.mem_image.mpr ⟨(c0, p.2), Finset.mem_univ _, Prod.ext (funext hc0) rfl⟩
    have hcard_code :
        Fintype.card ((Fin 4 → Fin (4 * R + 1)) × PlaqPlane4D) = 6 * (4 * R + 1) ^ 4 := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        card_plaqPlane4D_fssd, Nat.mul_comm]
    have hcard1 : (domSeamPlaqs M D).card ≤ 6 * (4 * R + 1) ^ 4 :=
      (Finset.card_le_card hsub).trans
        (Finset.card_image_le.trans (by rw [Finset.card_univ, hcard_code]))
    have h5R : (4 * R + 1) ^ 4 ≤ (5 * R) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have hcard2 : (domSeamPlaqs M D).card ≤ 3750 * R ^ 4 := by
      calc (domSeamPlaqs M D).card
          ≤ 6 * (4 * R + 1) ^ 4 := hcard1
        _ ≤ 6 * (5 * R) ^ 4 := Nat.mul_le_mul_left 6 h5R
        _ = 3750 * R ^ 4 := by ring
    exact ⟨hp_out, hcard1, hcard2⟩
  · refine ⟨fun p hp ↦ ?_, fun s u_in W₁ W₂ ↦
      plaqCubeCellField_zero_patchDomLinks_eq_fssd s hR2 D hinner u_in W₁ W₂⟩
    obtain ⟨_, hnp_in⟩ := (mem_domSeamPlaqs_iff D p).mp hp
    obtain ⟨hc1, hc2, hc3, hc4⟩ := linkInUnitCube4D_of_plaq_four p
    have hex_out : ∃ e : Link4D (cube4 M), linkInUnitCube4D M p.1 e ∧ ¬ domIntLinkPred M D e := by
      by_contra hall
      push Not at hall
      exact hnp_in ⟨hall _ hc1, hall _ hc2, hall _ hc3, hall _ hc4⟩
    obtain ⟨e₂, hc_p, he₂_out⟩ := hex_out
    simp only [domIntLinkPred, not_forall, not_not] at he₂_out
    obtain ⟨x, hx_notD, hx_cube⟩ := he₂_out
    have hx_geR : R ≤ torusInfDist M 0 x := by
      by_contra hlt
      exact hx_notD (hinner x (Nat.lt_of_not_le hlt))
    have hxp1 : torusInfDist M x p.1 ≤ 1 :=
      torusInfDist_le_one_of_linkInUnitCube4D_fssd hx_cube hc_p
    have htr := torusInfDist_triangle_fssd (M := M) 0 p.1 x
    rw [torusInfDist_symm_fssd M p.1 x] at htr
    omega
  · have hact : wilsonAction4D s β U =
        β * (∑ p ∈ domIntPlaqs M D, s (plaquetteHolonomy4D U p)) +
          β * (∑ p ∈ domExtPlaqs M D, s (plaquetteHolonomy4D U p)) +
          β * (∑ p ∈ domSeamPlaqs M D, s (plaquetteHolonomy4D U p)) := by
      unfold wilsonAction4D
      rw [finset_sum_threeWay_plaq D (fun p ↦ s (plaquetteHolonomy4D U p))]
      ring
    refine ⟨hact, ?_⟩
    unfold seamInterpBoltzmann wilsonBoltzmann4D
    rw [one_mul, hact]

private lemma patchDomLinks_eq_patchLinks {G : Type*} (M : ℕ) [NeZero M]
    (D : Finset (Site4D (cube4 M))) (u_in : Subtype (domIntLinkPred M D) → G)
    (W : Link4D (cube4 M) → G) :
    patchDomLinks M D u_in W = patchLinks (domIntLinkPred M D) u_in W :=
  rfl

private lemma continuous_patchDomLinks_uin_fssd {G : Type*} [TopologicalSpace G]
    (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M))) (W : Link4D (cube4 M) → G) :
    Continuous (fun u_in : Subtype (domIntLinkPred M D) → G ↦ patchDomLinks M D u_in W) := by
  simp_rw [patchDomLinks_eq_patchLinks]
  exact continuous_patchLinks_left (domIntLinkPred M D) W

private lemma continuous_seamInterpBoltzmann_full {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M))) (t : ℝ) :
    Continuous (seamInterpBoltzmann s β M D t) := by
  unfold seamInterpBoltzmann
  refine Real.continuous_exp.comp (((continuous_const.mul
    (continuous_finsetSum _ fun p _ ↦ hs.comp (continuous_plaquetteHolonomy4D G p))).add
    (continuous_const.mul
      (continuous_finsetSum _ fun p _ ↦ hs.comp (continuous_plaquetteHolonomy4D G p)))).add
    (continuous_const.mul (continuous_const.mul
      (continuous_finsetSum _ fun p _ ↦ hs.comp (continuous_plaquetteHolonomy4D G p)))))

private lemma prob_pos_integral_of_pos {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf_cont : Continuous f) (hf_pos : ∀ ω : Ω, 0 < f ω) :
    0 < ∫ ω : Ω, f ω ∂μ := by
  have hne : (Set.univ : Set Ω).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h1 : μ Set.univ = 1 := measure_univ
    rw [hemp, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨ω₀, _, hω₀⟩ := isCompact_univ.exists_isMinOn hne hf_cont.continuousOn
  have hmono : (∫ _ω : Ω, f ω₀ ∂μ) ≤ ∫ ω : Ω, f ω ∂μ :=
    integral_mono (integrable_const _)
      (hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun ω ↦ hω₀ (Set.mem_univ ω))
  rw [integral_const, probReal_univ, one_smul] at hmono
  exact lt_of_lt_of_le (hf_pos ω₀) hmono

private lemma hasDerivAt_weighted_exp_integral_fssd
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {g X : Ω → ℝ} (hg : Continuous g) (hX : Continuous X) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ u : Ω, g u * Real.exp (t * X u) ∂μ)
      (∫ u : Ω, g u * X u * Real.exp (t₀ * X u) ∂μ) t₀ := by
  obtain ⟨Bg, hBg⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨BX, hBX⟩ := isCompact_univ.exists_bound_of_continuousOn hX.continuousOn
  set Mg : ℝ := max Bg 0
  set MX : ℝ := max BX 0
  have hMg_nn : 0 ≤ Mg := le_max_right _ _
  have hMX_nn : 0 ≤ MX := le_max_right _ _
  have hg_b : ∀ u : Ω, |g u| ≤ Mg := fun u ↦
    (Real.norm_eq_abs _).symm.trans_le ((hBg u (Set.mem_univ u)).trans (le_max_left _ _))
  have hX_b : ∀ u : Ω, |X u| ≤ MX := fun u ↦
    (Real.norm_eq_abs _).symm.trans_le ((hBX u (Set.mem_univ u)).trans (le_max_left _ _))
  have hint : ∀ t : ℝ, Integrable (fun u : Ω ↦ g u * Real.exp (t * X u)) μ := fun t ↦
    (hg.mul (Real.continuous_exp.comp (continuous_const.mul hX))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hF_meas : ∀ᶠ t : ℝ in 𝓝 t₀,
      AEStronglyMeasurable (fun u : Ω ↦ g u * Real.exp (t * X u)) μ :=
    Eventually.of_forall fun t ↦ (hint t).aestronglyMeasurable
  have hF'_cont : Continuous (fun u : Ω ↦ g u * X u * Real.exp (t₀ * X u)) :=
    (hg.mul hX).mul (Real.continuous_exp.comp (continuous_const.mul hX))
  set C_dom : ℝ := Mg * MX * Real.exp ((|t₀| + 1) * MX)
  have h_bound : ∀ᵐ u : Ω ∂μ, ∀ t ∈ Metric.ball t₀ 1,
      ‖g u * X u * Real.exp (t * X u)‖ ≤ C_dom := by
    refine Eventually.of_forall fun u t ht ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have ht_abs : |t| ≤ |t₀| + 1 := by linarith [abs_sub_abs_le_abs_sub t t₀]
    have harg : t * X u ≤ (|t₀| + 1) * MX :=
      (le_abs_self _).trans ((abs_mul t (X u)).trans_le
        (mul_le_mul ht_abs (hX_b u) (abs_nonneg _) (by positivity)))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (mul_le_mul (hg_b u) (hX_b u) (abs_nonneg _) hMg_nn)
      (Real.exp_le_exp.mpr harg) (Real.exp_pos _).le (mul_nonneg hMg_nn hMX_nn)
  have h_diff : ∀ᵐ u : Ω ∂μ, ∀ t ∈ Metric.ball t₀ 1,
      HasDerivAt (fun r : ℝ ↦ g u * Real.exp (r * X u))
        (g u * X u * Real.exp (t * X u)) t := by
    refine Eventually.of_forall fun u t _ ↦ ?_
    have hlin : HasDerivAt (fun r : ℝ ↦ r * X u) (X u) t :=
      ((hasDerivAt_id t).mul_const (X u)).congr_deriv (one_mul _)
    exact (hlin.exp.const_mul (g u)).congr_deriv (by ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun (t : ℝ) (u : Ω) ↦ g u * Real.exp (t * X u))
    (F' := fun (t : ℝ) (u : Ω) ↦ g u * X u * Real.exp (t * X u))
    (x₀ := t₀) (bound := fun _ ↦ C_dom)
    (Metric.ball_mem_nhds t₀ one_pos)
    hF_meas (hint t₀) hF'_cont.aestronglyMeasurable h_bound (integrable_const C_dom) h_diff).2

private lemma continuous_weighted_exp_integral_fssd
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {g X : Ω → ℝ} (hg : Continuous g) (hX : Continuous X) :
    Continuous (fun t : ℝ ↦ ∫ u : Ω, g u * Real.exp (t * X u) ∂μ) :=
  continuous_iff_continuousAt.mpr fun t₀ ↦
    (hasDerivAt_weighted_exp_integral_fssd μ hg hX t₀).continuousAt

private def gibbsWt {Ω ι : Type*} (w0 : Ω → ℝ) (β : ℝ) (S : Finset ι)
    (ψ : ι → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  w0 ω * Real.exp (t * (β * ∑ i ∈ S, ψ i ω))

private def gibbsExpRatio {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (w0 φ : Ω → ℝ) (β : ℝ) (S : Finset ι) (ψ : ι → Ω → ℝ) (t : ℝ) : ℝ :=
  (∫ ω, gibbsWt w0 β S ψ t ω * φ ω ∂μ) / (∫ ω, gibbsWt w0 β S ψ t ω ∂μ)

private def gibbsCovTerm {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (w0 φ : Ω → ℝ) (β : ℝ) (S : Finset ι) (ψ : ι → Ω → ℝ) (t : ℝ) (i : ι) : ℝ :=
  (∫ ω, gibbsWt w0 β S ψ t ω * (φ ω * ψ i ω) ∂μ) / (∫ ω, gibbsWt w0 β S ψ t ω ∂μ) -
    gibbsExpRatio μ w0 φ β S ψ t *
      ((∫ ω, gibbsWt w0 β S ψ t ω * ψ i ω ∂μ) / (∫ ω, gibbsWt w0 β S ψ t ω ∂μ))

/-- Polymorphic Gibbs ratio Leibniz derivative, continuity of covariance summands, and `[0, 1]`
    FTC identity on any compact probability space `(Ω, μ)`. -/
private lemma gibbsExpRatio_ftc
    {Ω ι : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {w0 φ : Ω → ℝ} (hw0 : Continuous w0) (hw0_pos : ∀ ω : Ω, 0 < w0 ω)
    (hφ : Continuous φ) (β : ℝ) (S : Finset ι) (ψ : ι → Ω → ℝ)
    (hψ : ∀ i ∈ S, Continuous (ψ i)) :
    (∀ i ∈ S, Continuous (fun t : ℝ ↦ gibbsCovTerm μ w0 φ β S ψ t i)) ∧
    (∀ t₀ : ℝ, HasDerivAt (gibbsExpRatio μ w0 φ β S ψ)
      (β * ∑ i ∈ S, gibbsCovTerm μ w0 φ β S ψ t₀ i) t₀) ∧
    (gibbsExpRatio μ w0 φ β S ψ 1 - gibbsExpRatio μ w0 φ β S ψ 0 =
      ∫ t in (0 : ℝ)..1, (β * ∑ i ∈ S, gibbsCovTerm μ w0 φ β S ψ t i)) := by
  let wt := gibbsWt w0 β S ψ
  let E_t := gibbsExpRatio μ w0 φ β S ψ
  let cov_t := gibbsCovTerm μ w0 φ β S ψ
  let Δ : Ω → ℝ := fun ω ↦ ∑ i ∈ S, ψ i ω
  let X : Ω → ℝ := fun ω ↦ β * Δ ω
  have hΔ : Continuous Δ := continuous_finsetSum S fun i hi ↦ hψ i hi
  have hX : Continuous X := continuous_const.mul hΔ
  have hwt_cont : ∀ t : ℝ, Continuous (wt t) := fun t ↦
    hw0.mul (Real.continuous_exp.comp (continuous_const.mul hX))
  have hZ_pos : ∀ t : ℝ, 0 < ∫ ω, wt t ω ∂μ := fun t ↦
    prob_pos_integral_of_pos μ (hwt_cont t) fun ω ↦ mul_pos (hw0_pos ω) (Real.exp_pos _)
  have hZ_ne : ∀ t : ℝ, (∫ ω, wt t ω ∂μ) ≠ 0 := fun t ↦ (hZ_pos t).ne'
  have hZ_cont : Continuous (fun t : ℝ ↦ ∫ ω, wt t ω ∂μ) :=
    continuous_weighted_exp_integral_fssd μ hw0 hX
  have hNφ_cont : Continuous (fun t : ℝ ↦ ∫ ω, wt t ω * φ ω ∂μ) := by
    have heq : (fun t : ℝ ↦ ∫ ω, wt t ω * φ ω ∂μ) =
        fun t : ℝ ↦ ∫ ω, (w0 ω * φ ω) * Real.exp (t * X ω) ∂μ := by
      funext t; refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [wt, gibbsWt, X, Δ]; ring
    rw [heq]; exact continuous_weighted_exp_integral_fssd μ (hw0.mul hφ) hX
  have hcov_cont : ∀ i ∈ S, Continuous (fun t : ℝ ↦ cov_t t i) := fun i hi ↦ by
    have hNψ_cont : Continuous (fun t : ℝ ↦ ∫ ω, wt t ω * ψ i ω ∂μ) := by
      have heq : (fun t : ℝ ↦ ∫ ω, wt t ω * ψ i ω ∂μ) =
          fun t : ℝ ↦ ∫ ω, (w0 ω * ψ i ω) * Real.exp (t * X ω) ∂μ := by
        funext t; refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        dsimp only [wt, gibbsWt, X, Δ]; ring
      rw [heq]; exact continuous_weighted_exp_integral_fssd μ (hw0.mul (hψ i hi)) hX
    have hNφψ_cont : Continuous (fun t : ℝ ↦ ∫ ω, wt t ω * (φ ω * ψ i ω) ∂μ) := by
      have heq : (fun t : ℝ ↦ ∫ ω, wt t ω * (φ ω * ψ i ω) ∂μ) =
          fun t : ℝ ↦ ∫ ω, (w0 ω * (φ ω * ψ i ω)) * Real.exp (t * X ω) ∂μ := by
        funext t; refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        dsimp only [wt, gibbsWt, X, Δ]; ring
      rw [heq]; exact continuous_weighted_exp_integral_fssd μ (hw0.mul (hφ.mul (hψ i hi))) hX
    exact (hNφψ_cont.div hZ_cont hZ_ne).sub
      ((hNφ_cont.div hZ_cont hZ_ne).mul (hNψ_cont.div hZ_cont hZ_ne))
  have hderiv : ∀ t₀ : ℝ, HasDerivAt E_t (β * ∑ i ∈ S, cov_t t₀ i) t₀ := fun t₀ ↦ by
    have hN_eq : (fun t : ℝ ↦ ∫ ω, wt t ω * φ ω ∂μ) =
        fun t : ℝ ↦ ∫ ω, (w0 ω * φ ω) * Real.exp (t * X ω) ∂μ := by
      funext t; refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [wt, gibbsWt, X, Δ]; ring
    have hN_d : HasDerivAt (fun t : ℝ ↦ ∫ ω, wt t ω * φ ω ∂μ)
        (β * ∫ ω, wt t₀ ω * (φ ω * Δ ω) ∂μ) t₀ := by
      rw [hN_eq]
      refine (hasDerivAt_weighted_exp_integral_fssd μ (hw0.mul hφ) hX t₀).congr_deriv ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Pi.mul_apply, wt, gibbsWt, X, Δ]; ring
    have hZ_d : HasDerivAt (fun t : ℝ ↦ ∫ ω, wt t ω ∂μ)
        (β * ∫ ω, wt t₀ ω * Δ ω ∂μ) t₀ := by
      refine (hasDerivAt_weighted_exp_integral_fssd μ hw0 hX t₀).congr_deriv ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [wt, gibbsWt, X, Δ]; ring
    refine (hN_d.div hZ_d (hZ_ne t₀)).congr_deriv ?_
    have hint1 : ∀ i ∈ S, Integrable (fun ω ↦ wt t₀ ω * (φ ω * ψ i ω)) μ := fun i hi ↦
      ((hwt_cont t₀).mul (hφ.mul (hψ i hi))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : ∀ i ∈ S, Integrable (fun ω ↦ wt t₀ ω * ψ i ω) μ := fun i hi ↦
      ((hwt_cont t₀).mul (hψ i hi)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsum1 : (∫ ω, wt t₀ ω * (φ ω * Δ ω) ∂μ) =
        ∑ i ∈ S, ∫ ω, wt t₀ ω * (φ ω * ψ i ω) ∂μ := by
      have heq : (fun ω ↦ wt t₀ ω * (φ ω * Δ ω)) =
          fun ω ↦ ∑ i ∈ S, wt t₀ ω * (φ ω * ψ i ω) := by
        funext ω; dsimp only [Δ]; simp_rw [Finset.mul_sum]
      rw [heq, MeasureTheory.integral_finsetSum S hint1]
    have hsum2 : (∫ ω, wt t₀ ω * Δ ω ∂μ) =
        ∑ i ∈ S, ∫ ω, wt t₀ ω * ψ i ω ∂μ := by
      have heq : (fun ω ↦ wt t₀ ω * Δ ω) = fun ω ↦ ∑ i ∈ S, wt t₀ ω * ψ i ω := by
        funext ω; dsimp only [Δ]; simp_rw [Finset.mul_sum]
      rw [heq, MeasureTheory.integral_finsetSum S hint2]
    have hcov_sum : ∑ i ∈ S, cov_t t₀ i =
        (∫ ω, wt t₀ ω * (φ ω * Δ ω) ∂μ) / (∫ ω, wt t₀ ω ∂μ) -
          E_t t₀ * ((∫ ω, wt t₀ ω * Δ ω ∂μ) / (∫ ω, wt t₀ ω ∂μ)) := by
      dsimp only [cov_t, gibbsCovTerm, E_t, wt]
      rw [hsum1, hsum2, Finset.sum_div, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hcov_sum]
    dsimp only [E_t, gibbsExpRatio, wt]
    field_simp [hZ_ne t₀]
  refine ⟨hcov_cont, hderiv, ?_⟩
  have hf'_cont : Continuous (fun t : ℝ ↦ β * ∑ i ∈ S, cov_t t i) :=
    continuous_const.mul (continuous_finsetSum S fun i hi ↦ hcov_cont i hi)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := E_t) (f' := fun t : ℝ ↦ β * ∑ i ∈ S, cov_t t i)
    (a := 0) (b := 1) (fun t _ ↦ hderiv t) (hf'_cont.intervalIntegrable 0 1)).symm

/-- **FSSD1b (`freeSeam_zero_decoupling_and_exact_ftc_diff` — Eliminating `hcw_shift`):**
    1. **Exact `t = 1` endpoints:**
       `domSeamCondExpect G s β M D 1 Φ W = domCondExpect G s β M D Φ W`
       and `fullSeamInterpExpect G s β M D 1 Φ = ymExpect4D G s β (cube4 M) Φ`;
    2. **Exact `t = 0` free-seam decoupling (`hcw_shift = 0`):** whenever `Φ` reads only
       `domIntLinkPred M D` (`∀ u_in W₁ W₂, Φ (patchDomLinks M D u_in W₁) =
       Φ (patchDomLinks M D u_in W₂)`), for **every** exterior configuration `W`:
       `domSeamCondExpect G s β M D 0 Φ W = fullSeamInterpExpect G s β M D 0 Φ`
       (`domSeamCondExpect G s β M D 0 Φ W - fullSeamInterpExpect G s β M D 0 Φ = 0` identically);
    3. **Exact FTC difference & `sSup` covariance bound (`0 < β`):**
       `domCondExpect G s β M D Φ W - ymExpect4D G s β (cube4 M) Φ` equals
       `∫ t in (0 : ℝ)..1, (β * ∑ p ∈ domSeamPlaqs M D, (domSeamCov ... - fullSeamCov ...))`,
       and is bounded in absolute value by
       `β * ∑ p ∈ domSeamPlaqs M D, sSup ((fun t : ℝ ↦ |domSeamCov ...| + |fullSeamCov ...|) ''
       Set.Icc 0 1)`. -/
theorem freeSeam_zero_decoupling_and_exact_ftc_diff
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M)))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (W : Link4D (cube4 M) → G)
    (hΦ_int : ∀ (u_in : Subtype (domIntLinkPred M D) → G)
      (W₁ W₂ : Link4D (cube4 M) → G),
      Φ (patchDomLinks M D u_in W₁) = Φ (patchDomLinks M D u_in W₂)) :
    domSeamCondExpect G s β M D 1 Φ W = domCondExpect G s β M D Φ W ∧
    fullSeamInterpExpect G s β M D 1 Φ = ymExpect4D G s β (cube4 M) Φ ∧
    domSeamCondExpect G s β M D 0 Φ W = fullSeamInterpExpect G s β M D 0 Φ ∧
    domSeamCondExpect G s β M D 0 Φ W - fullSeamInterpExpect G s β M D 0 Φ = 0 ∧
    domCondExpect G s β M D Φ W - ymExpect4D G s β (cube4 M) Φ =
      (∫ t in (0 : ℝ)..1, (β * ∑ p ∈ domSeamPlaqs M D,
        (domSeamCov G s β M D W t Φ
            (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p)) -
          fullSeamCov G s β M D t Φ (fun U ↦ s (plaquetteHolonomy4D U p))))) ∧
    (0 < β →
      |domCondExpect G s β M D Φ W - ymExpect4D G s β (cube4 M) Φ| ≤
        β * ∑ p ∈ domSeamPlaqs M D,
          sSup ((fun t : ℝ ↦
            |domSeamCov G s β M D W t Φ
                (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p))| +
              |fullSeamCov G s β M D t Φ (fun U ↦ s (plaquetteHolonomy4D U p))|) ''
            Set.Icc 0 1)) := by
  have hboltz1 : ∀ U : Link4D (cube4 M) → G,
      seamInterpBoltzmann s β M D 1 U = wilsonBoltzmann4D s β U := fun U ↦ by
    unfold seamInterpBoltzmann wilsonBoltzmann4D wilsonAction4D
    rw [one_mul, finset_sum_threeWay_plaq D (fun p ↦ s (plaquetteHolonomy4D U p))]
    congr 1; ring
  have hend_dom1 : domSeamCondExpect G s β M D 1 Φ W = domCondExpect G s β M D Φ W := by
    unfold domSeamCondExpect domCondExpect regionHaar
    simp_rw [hboltz1]; rfl
  have hend_full1 : fullSeamInterpExpect G s β M D 1 Φ = ymExpect4D G s β (cube4 M) Φ := by
    unfold fullSeamInterpExpect ymExpect4D wilsonPartition4D
    simp_rw [hboltz1]
  -- Exact `t = 0` interior/exterior factorization
  let P := domIntLinkPred M D
  let μ_in := regionHaar G (cube4 M) P
  let wIn : (Subtype P → G) → ℝ := fun u_in ↦
    Real.exp (β * ∑ p ∈ domIntPlaqs M D,
      s (plaquetteHolonomy4D (patchDomLinks M D u_in 1) p))
  let wExt : (Link4D (cube4 M) → G) → ℝ := fun V ↦
    Real.exp (β * ∑ p ∈ domExtPlaqs M D, s (plaquetteHolonomy4D V p))
  have hwIn_cont : Continuous wIn :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      hs.comp ((continuous_plaquetteHolonomy4D G p).comp
        (continuous_patchDomLinks_uin_fssd M D 1))))
  have hseam0_patch : ∀ (u_in : Subtype P → G) (V : Link4D (cube4 M) → G),
      seamInterpBoltzmann s β M D 0 (patchDomLinks M D u_in V) = wIn u_in * wExt V := by
    intro u_in V
    have hint_eq : ∑ p ∈ domIntPlaqs M D, s (plaquetteHolonomy4D (patchDomLinks M D u_in V) p) =
        ∑ p ∈ domIntPlaqs M D, s (plaquetteHolonomy4D (patchDomLinks M D u_in 1) p) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_in := (mem_domIntPlaqs_iff D p).mp hp
      congr 1
      refine plaquetteHolonomy4D_congr_inside (Q := P) (fun e he ↦ ?_) hp_in
      dsimp only [P] at he
      unfold patchDomLinks
      simp only [he, ↓reduceDIte]
    have hext_eq : ∑ p ∈ domExtPlaqs M D, s (plaquetteHolonomy4D (patchDomLinks M D u_in V) p) =
        ∑ p ∈ domExtPlaqs M D, s (plaquetteHolonomy4D V p) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_ext := (mem_domExtPlaqs_iff D p).mp hp
      congr 1
      rw [patchDomLinks_eq_patchLinks]
      exact plaquetteHolonomy4D_patchLinks_of_not_reads P u_in V hp_ext
    unfold seamInterpBoltzmann
    rw [zero_mul, add_zero, hint_eq, hext_eq, Real.exp_add]
  have hZ_in_pos : 0 < ∫ u_in : Subtype P → G, wIn u_in ∂μ_in :=
    prob_pos_integral_of_pos μ_in hwIn_cont fun _ ↦ Real.exp_pos _
  set C₀ : ℝ := (∫ u_in : Subtype P → G, wIn u_in * Φ (patchDomLinks M D u_in 1) ∂μ_in) /
    (∫ u_in : Subtype P → G, wIn u_in ∂μ_in)
  have hdom0_eq_C0 : ∀ V : Link4D (cube4 M) → G, domSeamCondExpect G s β M D 0 Φ V = C₀ := by
    intro V
    have hwExt_ne : wExt V ≠ 0 := Real.exp_ne_zero _
    have hnum : (∫ u_in : Subtype P → G,
          seamInterpBoltzmann s β M D 0 (patchDomLinks M D u_in V) *
            Φ (patchDomLinks M D u_in V) ∂μ_in) =
        wExt V * ∫ u_in : Subtype P → G, wIn u_in * Φ (patchDomLinks M D u_in 1) ∂μ_in := by
      have hpt : (fun u_in : Subtype P → G ↦
            seamInterpBoltzmann s β M D 0 (patchDomLinks M D u_in V) *
              Φ (patchDomLinks M D u_in V)) =
          fun u_in ↦ wExt V * (wIn u_in * Φ (patchDomLinks M D u_in 1)) := by
        funext u_in
        rw [hseam0_patch u_in V, hΦ_int u_in V 1]
        ring
      rw [hpt, integral_const_mul]
    have hden : (∫ u_in : Subtype P → G,
          seamInterpBoltzmann s β M D 0 (patchDomLinks M D u_in V) ∂μ_in) =
        wExt V * ∫ u_in : Subtype P → G, wIn u_in ∂μ_in := by
      have hpt : (fun u_in : Subtype P → G ↦
            seamInterpBoltzmann s β M D 0 (patchDomLinks M D u_in V)) =
          fun u_in ↦ wExt V * wIn u_in := by
        funext u_in; rw [hseam0_patch u_in V, mul_comm]
      rw [hpt, integral_const_mul]
    unfold domSeamCondExpect
    rw [hnum, hden, mul_div_mul_left _ _ hwExt_ne]
  have hfull0_eq_C0 : fullSeamInterpExpect G s β M D 0 Φ = C₀ := by
    let me := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D (cube4 M) ↦ G) P
    let μ_out : Measure ({e : Link4D (cube4 M) // ¬ P e} → G) := Measure.pi (fun _ ↦ probHaar G)
    have _ : IsProbabilityMeasure μ_out :=
      inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ ↦ probHaar G))
    have hmp : MeasurePreserving me.symm (μ_in.prod μ_out) (linkHaar4D G (cube4 M)) := by
      dsimp only [μ_in, μ_out]
      unfold linkHaar4D regionHaar
      exact (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
        (fun _ : Link4D (cube4 M) ↦ probHaar G) P).symm
    let liftOut : ({e : Link4D (cube4 M) // ¬ P e} → G) → (Link4D (cube4 M) → G) :=
      fun w_out ↦ me.symm (fun _ ↦ 1, w_out)
    have hme_patch : ∀ (u_in : Subtype P → G) (w_out : {e : Link4D (cube4 M) // ¬ P e} → G),
        me.symm (u_in, w_out) = patchDomLinks M D u_in (liftOut w_out) := by
      intro u_in w_out; funext e
      by_cases he : domIntLinkPred M D e <;>
        simp [P, me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
          patchDomLinks, liftOut, he]
    have hsymm_cont : Continuous me.symm := by
      refine continuous_pi fun e ↦ ?_
      by_cases he : P e
      · have h1 : (fun p : (Subtype P → G) × ({e' // ¬ P e'} → G) ↦ me.symm p e) =
            fun p ↦ p.1 ⟨e, he⟩ := by
          funext p
          simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
        rw [h1]; exact (continuous_apply (⟨e, he⟩ : Subtype P)).comp continuous_fst
      · have h2 : (fun p : (Subtype P → G) × ({e' // ¬ P e'} → G) ↦ me.symm p e) =
            fun p ↦ p.2 ⟨e, he⟩ := by
          funext p
          simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
        rw [h2]; exact (continuous_apply (⟨e, he⟩ : {e' // ¬ P e'})).comp continuous_snd
    have hs0_cont := continuous_seamInterpBoltzmann_full (G := G) hs β M D 0
    have hZ0_pos : 0 < ∫ U : Link4D (cube4 M) → G,
        seamInterpBoltzmann s β M D 0 U ∂(linkHaar4D G (cube4 M)) :=
      prob_pos_integral_of_pos (linkHaar4D G (cube4 M)) hs0_cont fun _ ↦ Real.exp_pos _
    have hnum_eq_C0_den :
        (∫ U : Link4D (cube4 M) → G, seamInterpBoltzmann s β M D 0 U * Φ U
            ∂(linkHaar4D G (cube4 M))) =
          C₀ * ∫ U : Link4D (cube4 M) → G, seamInterpBoltzmann s β M D 0 U
            ∂(linkHaar4D G (cube4 M)) := by
      rw [← hmp.map_eq, me.symm.measurableEmbedding.integral_map,
        me.symm.measurableEmbedding.integral_map]
      have hint_L : Integrable (fun q ↦ seamInterpBoltzmann s β M D 0 (me.symm q) *
          Φ (me.symm q)) (μ_in.prod μ_out) :=
        ((hs0_cont.comp hsymm_cont).mul (hΦ.comp hsymm_cont)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint_R : Integrable (fun q ↦ seamInterpBoltzmann s β M D 0 (me.symm q))
          (μ_in.prod μ_out) :=
        (hs0_cont.comp hsymm_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [MeasureTheory.integral_prod_symm _ hint_L, MeasureTheory.integral_prod_symm _ hint_R,
        ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun w_out ↦ ?_)
      dsimp only
      have hslice := hdom0_eq_C0 (liftOut w_out)
      unfold domSeamCondExpect at hslice
      have hden_pos : 0 < ∫ u_in : Subtype P → G,
          seamInterpBoltzmann s β M D 0 (patchDomLinks M D u_in (liftOut w_out)) ∂μ_in :=
        prob_pos_integral_of_pos μ_in
          (hs0_cont.comp (continuous_patchDomLinks_uin_fssd M D (liftOut w_out)))
          fun _ ↦ Real.exp_pos _
      have hmul := (div_eq_iff hden_pos.ne').mp hslice
      simp_rw [hme_patch]
      exact hmul
    unfold fullSeamInterpExpect
    rw [hnum_eq_C0_den, mul_div_cancel_right₀ C₀ hZ0_pos.ne']
  have hdec0 : domSeamCondExpect G s β M D 0 Φ W = fullSeamInterpExpect G s β M D 0 Φ :=
    (hdom0_eq_C0 W).trans hfull0_eq_C0.symm
  -- Apply polymorphic FTC helper to `domSeamCondExpect` and `fullSeamInterpExpect`
  have hwt_dom : ∀ (t : ℝ) (u_in : Subtype P → G),
      seamInterpBoltzmann s β M D t (patchDomLinks M D u_in W) =
        seamInterpBoltzmann s β M D 0 (patchDomLinks M D u_in W) *
          Real.exp (t * (β * ∑ p ∈ domSeamPlaqs M D,
            s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p))) := fun t u_in ↦ by
    unfold seamInterpBoltzmann
    rw [zero_mul, add_zero, Real.exp_add]
  have hwt_full : ∀ (t : ℝ) (U : Link4D (cube4 M) → G),
      seamInterpBoltzmann s β M D t U =
        seamInterpBoltzmann s β M D 0 U *
          Real.exp (t * (β * ∑ p ∈ domSeamPlaqs M D, s (plaquetteHolonomy4D U p))) := fun t U ↦ by
    unfold seamInterpBoltzmann
    rw [zero_mul, add_zero, Real.exp_add]
  have hftc_dom := gibbsExpRatio_ftc μ_in
    (w0 := fun u_in ↦ seamInterpBoltzmann s β M D 0 (patchDomLinks M D u_in W))
    (φ := fun u_in ↦ Φ (patchDomLinks M D u_in W))
    ((continuous_seamInterpBoltzmann_full (G := G) hs β M D 0).comp
      (continuous_patchDomLinks_uin_fssd M D W))
    (fun _ ↦ Real.exp_pos _)
    (hΦ.comp (continuous_patchDomLinks_uin_fssd M D W))
    β (domSeamPlaqs M D)
    (fun p u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p))
    (fun p _ ↦ hs.comp ((continuous_plaquetteHolonomy4D G p).comp
      (continuous_patchDomLinks_uin_fssd M D W)))
  have hftc_full := gibbsExpRatio_ftc (linkHaar4D G (cube4 M))
    (w0 := seamInterpBoltzmann s β M D 0) (φ := Φ)
    (continuous_seamInterpBoltzmann_full (G := G) hs β M D 0)
    (fun _ ↦ Real.exp_pos _) hΦ β (domSeamPlaqs M D)
    (fun p U ↦ s (plaquetteHolonomy4D U p))
    (fun p _ ↦ hs.comp (continuous_plaquetteHolonomy4D G p))
  have hE_dom : ∀ t : ℝ,
      gibbsExpRatio μ_in (fun u_in ↦ seamInterpBoltzmann s β M D 0 (patchDomLinks M D u_in W))
        (fun u_in ↦ Φ (patchDomLinks M D u_in W)) β (domSeamPlaqs M D)
        (fun p u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p)) t =
      domSeamCondExpect G s β M D t Φ W := fun t ↦ by
    dsimp only [P] at hwt_dom
    dsimp only [P, μ_in]
    unfold gibbsExpRatio gibbsWt domSeamCondExpect
    simp_rw [← hwt_dom t]
  have hC_dom : ∀ (t : ℝ) (p : Plaquette4D (cube4 M)),
      gibbsCovTerm μ_in (fun u_in ↦ seamInterpBoltzmann s β M D 0 (patchDomLinks M D u_in W))
        (fun u_in ↦ Φ (patchDomLinks M D u_in W)) β (domSeamPlaqs M D)
        (fun p u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p)) t p =
      domSeamCov G s β M D W t Φ
        (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p)) := fun t p ↦ by
    unfold gibbsCovTerm
    rw [hE_dom t]
    dsimp only [P] at hwt_dom
    dsimp only [P, μ_in]
    unfold gibbsWt domSeamCov
    simp_rw [← hwt_dom t]
  have hE_full : ∀ t : ℝ,
      gibbsExpRatio (linkHaar4D G (cube4 M)) (seamInterpBoltzmann s β M D 0) Φ β
        (domSeamPlaqs M D) (fun p U ↦ s (plaquetteHolonomy4D U p)) t =
      fullSeamInterpExpect G s β M D t Φ := fun t ↦ by
    unfold gibbsExpRatio gibbsWt fullSeamInterpExpect
    simp_rw [← hwt_full t]
  have hC_full : ∀ (t : ℝ) (p : Plaquette4D (cube4 M)),
      gibbsCovTerm (linkHaar4D G (cube4 M)) (seamInterpBoltzmann s β M D 0) Φ β
        (domSeamPlaqs M D) (fun p U ↦ s (plaquetteHolonomy4D U p)) t p =
      fullSeamCov G s β M D t Φ (fun U ↦ s (plaquetteHolonomy4D U p)) := fun t p ↦ by
    unfold gibbsCovTerm
    rw [hE_full t]
    unfold gibbsWt fullSeamCov fullSeamInterpExpect
    simp_rw [← hwt_full t]
  simp only [hE_dom, hC_dom] at hftc_dom
  simp only [hE_full, hC_full] at hftc_full
  have hdiff_ftc : domCondExpect G s β M D Φ W - ymExpect4D G s β (cube4 M) Φ =
      ∫ t in (0 : ℝ)..1, (β * ∑ p ∈ domSeamPlaqs M D,
        (domSeamCov G s β M D W t Φ
            (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p)) -
          fullSeamCov G s β M D t Φ (fun U ↦ s (plaquetteHolonomy4D U p)))) := by
    have hsub : domCondExpect G s β M D Φ W - ymExpect4D G s β (cube4 M) Φ =
        (domSeamCondExpect G s β M D 1 Φ W - domSeamCondExpect G s β M D 0 Φ W) -
          (fullSeamInterpExpect G s β M D 1 Φ - fullSeamInterpExpect G s β M D 0 Φ) := by
      rw [hend_dom1, hend_full1, hdec0]; ring
    have hi_dom : IntervalIntegrable (fun t : ℝ ↦ β * ∑ p ∈ domSeamPlaqs M D,
        domSeamCov G s β M D W t Φ
          (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p))) volume 0 1 :=
      (continuous_const.mul (continuous_finsetSum _ fun p hp ↦
        hftc_dom.1 p hp)).intervalIntegrable 0 1
    have hi_full : IntervalIntegrable (fun t : ℝ ↦ β * ∑ p ∈ domSeamPlaqs M D,
        fullSeamCov G s β M D t Φ (fun U ↦ s (plaquetteHolonomy4D U p))) volume 0 1 :=
      (continuous_const.mul (continuous_finsetSum _ fun p hp ↦
        hftc_full.1 p hp)).intervalIntegrable 0 1
    rw [hsub, hftc_dom.2.2, hftc_full.2.2, ← intervalIntegral.integral_sub hi_dom hi_full]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine ⟨hend_dom1, hend_full1, hdec0, sub_eq_zero.mpr hdec0, hdiff_ftc, fun hβ ↦ ?_⟩
  rw [hdiff_ftc]
  set S_sup : ℝ := ∑ p ∈ domSeamPlaqs M D,
    sSup ((fun t : ℝ ↦
      |domSeamCov G s β M D W t Φ
          (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p))| +
        |fullSeamCov G s β M D t Φ (fun U ↦ s (plaquetteHolonomy4D U p))|) '' Set.Icc 0 1)
  have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖β * ∑ p ∈ domSeamPlaqs M D,
        (domSeamCov G s β M D W t Φ
            (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p)) -
          fullSeamCov G s β M D t Φ (fun U ↦ s (plaquetteHolonomy4D U p)))‖ ≤
        β * S_sup := fun t ht ↦ by
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := by
      have hu : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
      rw [← hu]; exact Set.uIoc_subset_uIcc ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hβ]
    refine mul_le_mul_of_nonneg_left ?_ hβ.le
    calc |∑ p ∈ domSeamPlaqs M D,
            (domSeamCov G s β M D W t Φ
                (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p)) -
              fullSeamCov G s β M D t Φ (fun U ↦ s (plaquetteHolonomy4D U p)))|
        ≤ ∑ p ∈ domSeamPlaqs M D,
            |domSeamCov G s β M D W t Φ
                (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p)) -
              fullSeamCov G s β M D t Φ (fun U ↦ s (plaquetteHolonomy4D U p))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ domSeamPlaqs M D,
            (|domSeamCov G s β M D W t Φ
                (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p))| +
              |fullSeamCov G s β M D t Φ (fun U ↦ s (plaquetteHolonomy4D U p))|) :=
          Finset.sum_le_sum fun p _ ↦ abs_sub _ _
      _ ≤ S_sup := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hcont_p : Continuous (fun r : ℝ ↦
              |domSeamCov G s β M D W r Φ
                  (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p))| +
                |fullSeamCov G s β M D r Φ (fun U ↦ s (plaquetteHolonomy4D U p))|) :=
            (hftc_dom.1 p hp).abs.add (hftc_full.1 p hp).abs
          have hbdd : BddAbove ((fun r : ℝ ↦
              |domSeamCov G s β M D W r Φ
                  (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p))| +
                |fullSeamCov G s β M D r Φ (fun U ↦ s (plaquetteHolonomy4D U p))|) ''
              Set.Icc 0 1) :=
            (isCompact_Icc.image hcont_p).bddAbove
          exact le_csSup hbdd (Set.mem_image_of_mem _ ht_icc)
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs] at hn
  have h10 : |(1 : ℝ) - 0| = 1 := by norm_num
  rw [h10, mul_one] at hn
  exact hn

end FreeSeamPartitionAndDecoupling


/-!
## Section 2 (`FSSD2`): `hcw_shift`-Free Stopping-Domain `hmgf_shell` and All-20-Families `hoffB`
Reduction
-/

section FreeSeamShellMGFAndHoffB

private lemma abs_domCondExpect_le_fssd
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M)))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    {B : ℝ} (hB : ∀ U, |Φ U| ≤ B) (W : Link4D (cube4 M) → G) :
    |domCondExpect G s β M D Φ W| ≤ B := by
  have heq : domCondExpect G s β M D Φ W =
      regionCondExpect G s β (domIntLinkPred M D) Φ W := rfl
  rw [heq]
  exact abs_regionCondExpect_le G hs β (domIntLinkPred M D) hΦ hB W

private lemma abs_stopCondCentred_le_two_fssd
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (β δ₀ : ℝ)
    {M : ℕ} [NeZero M] (z : Site4D (cube4 M)) (R : ℕ)
    (U : Link4D (cube4 M) → G) :
    |stopCondCentred G F.wilsonPlaq β δ₀ M z R (plaqCubeCellField F.wilsonPlaq) U| ≤ 2 := by
  have hs_cont : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hs1_pos : 0 < F.wilsonPlaq 1 := by
    change 0 < charPlaq G F.rep 1; rw [charPlaq_one_dim]
    exact Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F.two_le_dim)
  have habs_s : ∀ g : G, |F.wilsonPlaq g| ≤ F.wilsonPlaq 1 := fun g ↦ by
    change |charPlaq G F.rep g| ≤ charPlaq G F.rep 1; rw [charPlaq_one_dim]
    exact abs_charPlaq_le_dim G F.rep g
  have hB0 : ∀ V : Link4D (cube4 M) → G, |plaqCubeCellField F.wilsonPlaq 0 V| ≤ 1 :=
    abs_plaqCubeCellField_le F.wilsonPlaq habs_s hs1_pos 0
  have hBz : ∀ V : Link4D (cube4 M) → G, |plaqCubeCellField F.wilsonPlaq z V| ≤ 1 :=
    abs_plaqCubeCellField_le F.wilsonPlaq habs_s hs1_pos z
  have hμ : |fieldMean F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq)| ≤ 1 :=
    (Peristrophe.abs_ymExpect4D_le hs_cont β (plaqCubeCellField F.wilsonPlaq 0)
      continuous_const hB0).trans_eq
      (WilsonTimeSymmetries4D.ymExpect4D_const G hs_cont β (cube4 M) 1)
  have hd : |domCondExpect G F.wilsonPlaq β M (roughStopDom F.wilsonPlaq δ₀ M z R U)
      (plaqCubeCellField F.wilsonPlaq z) U| ≤ 1 :=
    abs_domCondExpect_le_fssd hs_cont β _ (continuous_plaqCubeCellField hs_cont z) hBz U
  unfold stopCondCentred
  calc |domCondExpect G F.wilsonPlaq β M (roughStopDom F.wilsonPlaq δ₀ M z R U)
          (plaqCubeCellField F.wilsonPlaq z) U -
        fieldMean F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq)|
      ≤ |domCondExpect G F.wilsonPlaq β M (roughStopDom F.wilsonPlaq δ₀ M z R U)
          (plaqCubeCellField F.wilsonPlaq z) U| +
        |fieldMean F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq)| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add hd hμ
    _ = 2 := by norm_num

private lemma measurable_stopCondCentred_fssd
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β δ₀ : ℝ)
    {M R : ℕ} [NeZero M] (hR : 1 ≤ R) (hM : 4 * R + 4 ≤ M)
    (z : Site4D (cube4 M))
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hψ_cont : Continuous (ψ z)) :
    Measurable (stopCondCentred G s β δ₀ M z R ψ) := by
  classical
  have hdom_cont : ∀ D : Finset (Site4D (cube4 M)), Continuous (domCondExpect G s β M D (ψ z)) :=
    fun D ↦ (continuous_regionCondExpect G hs β (domIntLinkPred M D) hψ_cont).2
  have h1 : (fun U ↦ domCondExpect G s β M (roughStopDom s δ₀ M z R U) (ψ z) U) =
      fun U ↦ ∑ D : Finset (Site4D (cube4 M)),
        ({V | roughStopDom s δ₀ M z R V = D}).indicator
          (domCondExpect G s β M D (ψ z)) U := funext fun U ↦ by
    rw [Finset.sum_eq_single (roughStopDom s δ₀ M z R U)]
    · have hmem : U ∈ {V : Link4D (cube4 M) → G |
          roughStopDom s δ₀ M z R V = roughStopDom s δ₀ M z R U} := rfl
      rw [Set.indicator_of_mem hmem]
    · intro D _ hne
      have hnot : U ∉ {V : Link4D (cube4 M) → G | roughStopDom s δ₀ M z R V = D} :=
        fun h ↦ hne (Eq.symm h)
      rw [Set.indicator_of_notMem hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hm : Measurable (fun U ↦ domCondExpect G s β M (roughStopDom s δ₀ M z R U) (ψ z) U) := by
    rw [h1]
    exact Finset.measurable_sum Finset.univ fun D _ ↦
      (hdom_cont D).measurable.indicator
        ((roughStopDom_stopping_and_shell_smallField hs δ₀ hR hM z).2.2.2.2.2.1 D)
  unfold stopCondCentred
  exact hm.sub measurable_const

private lemma ymExpect4D_indicator_le_of_pointwise_fssd
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    {E : Set (Link4D (cube4 M) → G)} (hE : MeasurableSet E)
    {f : (Link4D (cube4 M) → G) → ℝ} (hf_meas : Measurable f)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hf_nn : ∀ U ∈ E, 0 ≤ f U) (hf_le : ∀ U ∈ E, f U ≤ B) :
    ymExpect4D G s β (cube4 M) (E.indicator f) ≤ B := by
  have hBoltz_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
  have hZ_pos := wilsonPartition4D_pos G hs β (cube4 M)
  have hint_R : Integrable (fun U : Link4D (cube4 M) → G ↦ wilsonBoltzmann4D s β U * B)
      (linkHaar4D G (cube4 M)) :=
    (hBoltz_cont.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_L : Integrable (fun U : Link4D (cube4 M) → G ↦
      wilsonBoltzmann4D s β U * E.indicator f U) (linkHaar4D G (cube4 M)) := by
    refine hint_R.mono'
      (hBoltz_cont.aestronglyMeasurable.mul (hf_meas.indicator hE).aestronglyMeasurable)
      (Eventually.of_forall fun U ↦ ?_)
    have hw_pos := wilsonBoltzmann4D_pos s β U
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
    by_cases hU : U ∈ E
    · rw [Set.indicator_of_mem hU, abs_of_nonneg (hf_nn U hU)]
      exact mul_le_mul_of_nonneg_left (hf_le U hU) hw_pos.le
    · rw [Set.indicator_of_notMem hU, abs_zero, mul_zero]
      exact mul_nonneg hw_pos.le hB_nn
  have hmono : ymExpect4D G s β (cube4 M) (E.indicator f) ≤
      ymExpect4D G s β (cube4 M) (fun _ ↦ B) := by
    unfold ymExpect4D
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    refine integral_mono hint_L hint_R fun U ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (wilsonBoltzmann4D_pos s β U).le
    by_cases hU : U ∈ E
    · rw [Set.indicator_of_mem hU]; exact hf_le U hU
    · rw [Set.indicator_of_notMem hU]; exact hB_nn
  exact hmono.trans_eq (WilsonTimeSymmetries4D.ymExpect4D_const G hs β (cube4 M) B)

private lemma ymExpect4D_indicator_le_const_mul_indicator_fssd
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    {E : Set (Link4D (cube4 M) → G)} (hE : MeasurableSet E)
    {f g : (Link4D (cube4 M) → G) → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    {K B_g : ℝ} (hK_nn : 0 ≤ K) (hBg_nn : 0 ≤ B_g)
    (hf_nn : ∀ U ∈ E, 0 ≤ f U) (hg_nn : ∀ U ∈ E, 0 ≤ g U)
    (hg_le : ∀ U ∈ E, g U ≤ B_g) (hfg : ∀ U ∈ E, f U ≤ K * g U) :
    ymExpect4D G s β (cube4 M) (E.indicator f) ≤
      K * ymExpect4D G s β (cube4 M) (E.indicator g) := by
  have hBoltz_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
  have hZ_pos := wilsonPartition4D_pos G hs β (cube4 M)
  have hint_cap_g : Integrable (fun U : Link4D (cube4 M) → G ↦ wilsonBoltzmann4D s β U * B_g)
      (linkHaar4D G (cube4 M)) :=
    (hBoltz_cont.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_cap_f : Integrable (fun U : Link4D (cube4 M) → G ↦
      wilsonBoltzmann4D s β U * (K * B_g)) (linkHaar4D G (cube4 M)) :=
    (hBoltz_cont.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_g : Integrable (fun U : Link4D (cube4 M) → G ↦
      wilsonBoltzmann4D s β U * E.indicator g U) (linkHaar4D G (cube4 M)) := by
    refine hint_cap_g.mono'
      (hBoltz_cont.aestronglyMeasurable.mul (hg_meas.indicator hE).aestronglyMeasurable)
      (Eventually.of_forall fun U ↦ ?_)
    have hw_pos := wilsonBoltzmann4D_pos s β U
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
    by_cases hU : U ∈ E
    · rw [Set.indicator_of_mem hU, abs_of_nonneg (hg_nn U hU)]
      exact mul_le_mul_of_nonneg_left (hg_le U hU) hw_pos.le
    · rw [Set.indicator_of_notMem hU, abs_zero, mul_zero]
      exact mul_nonneg hw_pos.le hBg_nn
  have hint_f : Integrable (fun U : Link4D (cube4 M) → G ↦
      wilsonBoltzmann4D s β U * E.indicator f U) (linkHaar4D G (cube4 M)) := by
    refine hint_cap_f.mono'
      (hBoltz_cont.aestronglyMeasurable.mul (hf_meas.indicator hE).aestronglyMeasurable)
      (Eventually.of_forall fun U ↦ ?_)
    have hw_pos := wilsonBoltzmann4D_pos s β U
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
    by_cases hU : U ∈ E
    · rw [Set.indicator_of_mem hU, abs_of_nonneg (hf_nn U hU)]
      exact mul_le_mul_of_nonneg_left
        ((hfg U hU).trans (mul_le_mul_of_nonneg_left (hg_le U hU) hK_nn)) hw_pos.le
    · rw [Set.indicator_of_notMem hU, abs_zero, mul_zero]
      exact mul_nonneg hw_pos.le (mul_nonneg hK_nn hBg_nn)
  unfold ymExpect4D
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hZ_pos.le
  rw [← integral_const_mul]
  refine integral_mono hint_f (hint_g.const_mul K) fun U ↦ ?_
  have hw_nn := (wilsonBoltzmann4D_pos s β U).le
  by_cases hU : U ∈ E
  · simp only [Set.indicator_of_mem hU]
    have hm := mul_le_mul_of_nonneg_left (hfg U hU) hw_nn
    linarith
  · simp only [Set.indicator_of_notMem hU, mul_zero]; exact le_rfl

/-- **FSSD2a (`hmgf_shell_of_freeSeam_bdryCov_and_extMGF` — Zero `hcw_shift` Hypothesis):**
    Discharges `SDSM3`'s stopping-shell sub-exponential MGF premise `hmgf_shell` with explicit
    envelope `max (2 * M_ext) (Real.exp (2 * (F_sc.c_R * C_mgf)⁻¹ * (R₀ : ℝ) ^ 4))` (`1 ≤ R₀`,
    `1 ≤ M_ext`, `Tendsto β_sc atTop atTop`) **without** any `hcw_shift` assumption, from:
    1. Free-seam conditional covariance bound `|domSeamCov ...| ≤ C_dip / (β_sc m ^ 2 * R ^ 8) +
       (C_lin / (β_sc m * R ^ 8)) * Φ_ext m R W` on `roughSpanGoodEvent` (`R₀ < R`);
    2. Free-seam full-torus covariance bound `|fullSeamCov ...| ≤ C_dip / (β_sc m ^ 2 * R ^ 8) +
       (C_lin / (β_sc m * R ^ 8)) * Φ_ext m R W` on `roughSpanGoodEvent` (`R₀ < R`); and
    3. Integrated Boltzmann MGF bound `ymExpect4D (1_{roughSpanGoodEvent} *
       exp(((F_sc.c_R * C_mgf)⁻¹ * (7500 * C_lin)) * Φ_ext m R W)) ≤ M_ext` (`R₀ < R`). -/
theorem hmgf_shell_of_freeSeam_bdryCov_and_extMGF
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_mgf C_dip C_lin M_ext δ₀ δ_uv : ℝ} {R₀ : ℕ}
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf) (hC_dip : 0 ≤ C_dip)
    (hC_lin : 0 ≤ C_lin) (hM_ext : 1 ≤ M_ext)
    (_huv_pos : 0 < δ_uv) (hR₀ : 1 ≤ R₀)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (Φ_ext : ∀ m : ℕ, ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hΦ_ext_meas : ∀ (m R : ℕ), Measurable (Φ_ext m R))
    (hΦ_ext_nn : ∀ (m R : ℕ) (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      0 ≤ Φ_ext m R W)
    (hΦ_ext_one : ∀ (m R : ℕ), Φ_ext m R 1 = 0)
    (hΦ_ext_bdd : ∀ (m R : ℕ), ∃ B_ext : ℝ,
      ∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc, Φ_ext m R W ≤ B_ext)
    (hseam_dom : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      R₀ < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
      ∀ p ∈ domSeamPlaqs (twoLoopTorusSide M₁ K m)
        (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W),
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |domSeamCov G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
          (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) W t
          (plaqCubeCellField F_sc.wilsonPlaq 0)
          (fun u_in ↦ F_sc.wilsonPlaq (plaquetteHolonomy4D
            (patchDomLinks (twoLoopTorusSide M₁ K m)
              (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) u_in W) p))| ≤
          C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 8) +
            (C_lin / (β_sc m * (R : ℝ) ^ 8)) * Φ_ext m R W)
    (hseam_full : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      R₀ < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
      ∀ p ∈ domSeamPlaqs (twoLoopTorusSide M₁ K m)
        (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W),
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |fullSeamCov G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
          (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) t
          (plaqCubeCellField F_sc.wilsonPlaq 0)
          (fun U ↦ F_sc.wilsonPlaq (plaquetteHolonomy4D U p))| ≤
          C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 8) +
            (C_lin / (β_sc m * (R : ℝ) ^ 8)) * Φ_ext m R W)
    (hext_mgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      R₀ < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R)
          (fun W ↦ Real.exp (((F_sc.c_R * C_mgf)⁻¹ * (7500 * C_lin)) * Φ_ext m R W))) ≤ M_ext) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R)
          (fun U ↦ Real.exp (((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
            |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ (twoLoopTorusSide M₁ K m) 0 R
              (plaqCubeCellField F_sc.wilsonPlaq) U|))) ≤
        max (2 * M_ext) (Real.exp (2 * (F_sc.c_R * C_mgf)⁻¹ * (R₀ : ℝ) ^ 4)) := by
  have _ := hΦ_ext_one
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have hcR : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  have ha_props := twoLoopSpacing_properties hℓ hM₁_pos
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₁_pos hK_top).2
  have hev_box : ∀ᶠ m : ℕ in atTop,
      δ_uv / 4 + 4 * twoLoopSpacing ℓ_conf M₁ m ≤
        (twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m := by
    have h4a : Tendsto (fun m ↦ δ_uv / 4 + 4 * twoLoopSpacing ℓ_conf M₁ m)
        atTop (𝓝 (δ_uv / 4)) := by
      have ht := (tendsto_const_nhds (x := δ_uv / 4)).add (ha_props.2.2.2.const_mul 4)
      rwa [mul_zero, add_zero] at ht
    filter_upwards [h4a.eventually (eventually_le_nhds (by linarith : δ_uv / 4 < δ_uv / 4 + 1)),
      hIR.eventually (eventually_ge_atTop (δ_uv / 4 + 1))] with m h1 h2
    linarith
  set K_num : ℝ := (F_sc.c_R * C_mgf)⁻¹ * (7500 * C_dip)
  set c_tilt : ℝ := (F_sc.c_R * C_mgf)⁻¹ * (7500 * C_lin)
  have hinv_pos : 0 < (F_sc.c_R * C_mgf)⁻¹ := inv_pos.mpr (mul_pos hcR (by linarith))
  have hct_nn : 0 ≤ c_tilt := mul_nonneg hinv_pos.le (by positivity)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hev_rate : ∀ᶠ m : ℕ in atTop, K_num * (β_sc m)⁻¹ ≤ Real.log 2 := by
    have ht0 : Tendsto (fun m : ℕ ↦ K_num * (β_sc m)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_inv_atTop_zero.comp hβ_top).const_mul K_num
    exact ht0.eventually (eventually_le_nhds hlog2)
  set M_mgf : ℝ := max (2 * M_ext) (Real.exp (2 * (F_sc.c_R * C_mgf)⁻¹ * (R₀ : ℝ) ^ 4))
  have hM_nn : 0 ≤ M_mgf := (by linarith : (0 : ℝ) ≤ 2 * M_ext).trans (le_max_left _ _)
  filter_upwards [hβ_top.eventually_ge_atTop (1 : ℝ), hev_rate, hev_box,
    hseam_dom, hseam_full, hext_mgf]
    with m hβ1 hrate hbox hm_dom hm_full hm_ext R hR1 hRa
  set M_m := twoLoopTorusSide M₁ K m
  have _ : NeZero M_m := ⟨(twoLoopTorusSide_pos hM₁_pos K m).ne'⟩
  have hβ_pos : 0 < β_sc m := by linarith
  have h4R4 : 4 * R + 4 ≤ M_m := by
    have hmul : ((4 * R + 4 : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤
        (M_m : ℝ) * twoLoopSpacing ℓ_conf M₁ m := by
      push_cast; linarith
    exact_mod_cast le_of_mul_le_mul_right hmul (ha_props.1 m)
  have hsdsm := roughStopDom_stopping_and_shell_smallField hs_cont δ₀ hR1 h4R4
    (0 : Site4D (cube4 M_m))
  have hG_meas : MeasurableSet (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ M_m 0 R) :=
    hsdsm.2.2.2.2.1
  have hsc_meas : Measurable (stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ M_m 0 R
      (plaqCubeCellField F_sc.wilsonPlaq)) :=
    measurable_stopCondCentred_fssd hs_cont (β_sc m) δ₀ hR1 h4R4 0
      (plaqCubeCellField F_sc.wilsonPlaq) (continuous_plaqCubeCellField hs_cont 0)
  have hf_meas : Measurable (fun U : Link4D (cube4 M_m) → G_sc ↦
      Real.exp (((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
        |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ M_m 0 R
          (plaqCubeCellField F_sc.wilsonPlaq) U|)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hsc_meas.abs)
  rcases le_or_gt R R₀ with hR_le | hR_gt
  · refine ymExpect4D_indicator_le_of_pointwise_fssd hs_cont (β_sc m) hG_meas hf_meas hM_nn
      (fun U _ ↦ (Real.exp_pos _).le) fun W _ ↦ ?_
    have h2 := abs_stopCondCentred_le_two_fssd F_sc (β_sc m) δ₀ (0 : Site4D (cube4 M_m)) R W
    have hR4 : (R : ℝ) ^ 4 ≤ (R₀ : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg R) (Nat.cast_le.mpr hR_le) 4
    have hexp_arg : ((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
          |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ M_m 0 R
            (plaqCubeCellField F_sc.wilsonPlaq) W| ≤
        2 * (F_sc.c_R * C_mgf)⁻¹ * (R₀ : ℝ) ^ 4 := by
      have h1 : ((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
            |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ M_m 0 R
              (plaqCubeCellField F_sc.wilsonPlaq) W| ≤
          ((F_sc.c_R * C_mgf)⁻¹ * (R₀ : ℝ) ^ 4) * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hR4 hinv_pos.le) h2
          (abs_nonneg _) (mul_nonneg hinv_pos.le (pow_nonneg (Nat.cast_nonneg R₀) 4))
      linarith
    exact (Real.exp_le_exp.mpr hexp_arg).trans (le_max_right _ _)
  · have hR2 : 2 ≤ R := by omega
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨B_ext, hB_ext⟩ := hΦ_ext_bdd m R
    have hg_meas : Measurable (fun W : Link4D (cube4 M_m) → G_sc ↦
        Real.exp (c_tilt * Φ_ext m R W)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul (hΦ_ext_meas m R))
    have hpt_fg : ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ M_m 0 R,
        Real.exp (((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
          |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ M_m 0 R
            (plaqCubeCellField F_sc.wilsonPlaq) W|) ≤
          2 * Real.exp (c_tilt * Φ_ext m R W) := fun W hW ↦ by
      set D := roughStopDom F_sc.wilsonPlaq δ₀ M_m 0 R W
      obtain ⟨hinner, houter, _, _⟩ := hsdsm.2.2.2.1 W hW
      have hseam_info := card_domSeamPlaqs_and_wilsonAction_threeWay_split (G := G_sc) hR1 h4R4 D
      have hcard_r : ((domSeamPlaqs M_m D).card : ℝ) ≤ 3750 * (R : ℝ) ^ 4 := by
        exact_mod_cast (hseam_info.1 houter).2.2
      have hΦ_int : ∀ (u_in : Subtype (domIntLinkPred M_m D) → G_sc)
          (W₁ W₂ : Link4D (cube4 M_m) → G_sc),
          plaqCubeCellField F_sc.wilsonPlaq 0 (patchDomLinks M_m D u_in W₁) =
            plaqCubeCellField F_sc.wilsonPlaq 0 (patchDomLinks M_m D u_in W₂) :=
        fun u_in W₁ W₂ ↦ (hseam_info.2.1 hR2 hinner).2 F_sc.wilsonPlaq u_in W₁ W₂
      have hfssd := (freeSeam_zero_decoupling_and_exact_ftc_diff hs_cont (β_sc m) D
        (continuous_plaqCubeCellField hs_cont 0) W hΦ_int).2.2.2.2.2 hβ_pos
      set B_two : ℝ := 2 * (C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 8) +
        (C_lin / (β_sc m * (R : ℝ) ^ 8)) * Φ_ext m R W)
      have hΦ_nn : 0 ≤ Φ_ext m R W := hΦ_ext_nn m R W
      have hB_two_nn : 0 ≤ B_two := by
        dsimp only [B_two]
        have h1 : 0 ≤ C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 8) :=
          div_nonneg hC_dip (mul_nonneg (sq_nonneg _) (pow_nonneg hR_pos.le 8))
        have h2 : 0 ≤ (C_lin / (β_sc m * (R : ℝ) ^ 8)) * Φ_ext m R W :=
          mul_nonneg (div_nonneg hC_lin (mul_nonneg hβ_pos.le (pow_nonneg hR_pos.le 8))) hΦ_nn
        linarith
      have hsup_le : ∀ p ∈ domSeamPlaqs M_m D,
          sSup ((fun t : ℝ ↦
            |domSeamCov G_sc F_sc.wilsonPlaq (β_sc m) M_m D W t
                (plaqCubeCellField F_sc.wilsonPlaq 0)
                (fun u_in ↦ F_sc.wilsonPlaq (plaquetteHolonomy4D
                  (patchDomLinks M_m D u_in W) p))| +
              |fullSeamCov G_sc F_sc.wilsonPlaq (β_sc m) M_m D t
                (plaqCubeCellField F_sc.wilsonPlaq 0)
                (fun U ↦ F_sc.wilsonPlaq (plaquetteHolonomy4D U p))|) '' Set.Icc 0 1) ≤
            B_two := fun p hp ↦ by
        have hne : ((fun t : ℝ ↦
            |domSeamCov G_sc F_sc.wilsonPlaq (β_sc m) M_m D W t
                (plaqCubeCellField F_sc.wilsonPlaq 0)
                (fun u_in ↦ F_sc.wilsonPlaq (plaquetteHolonomy4D
                  (patchDomLinks M_m D u_in W) p))| +
              |fullSeamCov G_sc F_sc.wilsonPlaq (β_sc m) M_m D t
                (plaqCubeCellField F_sc.wilsonPlaq 0)
                (fun U ↦ F_sc.wilsonPlaq (plaquetteHolonomy4D U p))|) '' Set.Icc 0 1).Nonempty :=
          ⟨_, Set.mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one)⟩
        refine csSup_le hne ?_
        rintro _ ⟨t, ht, rfl⟩
        have hd1 := hm_dom R hR_gt hRa W hW p hp t ht
        have hf1 := hm_full R hR_gt hRa W hW p hp t ht
        dsimp only [B_two]
        linarith
      have htot : |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ M_m 0 R
            (plaqCubeCellField F_sc.wilsonPlaq) W| ≤
          (7500 * C_dip) / (β_sc m * (R : ℝ) ^ 4) +
            ((7500 * C_lin) / (R : ℝ) ^ 4) * Φ_ext m R W := by
        unfold stopCondCentred fieldMean
        calc |domCondExpect G_sc F_sc.wilsonPlaq (β_sc m) M_m D
                (plaqCubeCellField F_sc.wilsonPlaq 0) W -
              ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                (plaqCubeCellField F_sc.wilsonPlaq 0)|
            ≤ β_sc m * ∑ _p ∈ domSeamPlaqs M_m D, B_two :=
              hfssd.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsup_le) hβ_pos.le)
          _ = β_sc m * ((domSeamPlaqs M_m D).card : ℝ) * B_two := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
          _ ≤ β_sc m * (3750 * (R : ℝ) ^ 4) * B_two :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hcard_r hβ_pos.le) hB_two_nn
          _ = (7500 * C_dip) / (β_sc m * (R : ℝ) ^ 4) +
                ((7500 * C_lin) / (R : ℝ) ^ 4) * Φ_ext m R W := by
              dsimp only [B_two]
              field_simp [hβ_pos.ne', hR_pos.ne']
              ring
      have harg_le : ((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
            |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ M_m 0 R
              (plaqCubeCellField F_sc.wilsonPlaq) W| ≤
          Real.log 2 + c_tilt * Φ_ext m R W := by
        calc ((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
              |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ M_m 0 R
                (plaqCubeCellField F_sc.wilsonPlaq) W|
            ≤ ((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
                ((7500 * C_dip) / (β_sc m * (R : ℝ) ^ 4) +
                  ((7500 * C_lin) / (R : ℝ) ^ 4) * Φ_ext m R W) :=
              mul_le_mul_of_nonneg_left htot
                (mul_nonneg hinv_pos.le (pow_nonneg hR_pos.le 4))
          _ = K_num * (β_sc m)⁻¹ + c_tilt * Φ_ext m R W := by
              dsimp only [K_num, c_tilt]
              field_simp [hβ_pos.ne', hR_pos.ne']
          _ ≤ Real.log 2 + c_tilt * Φ_ext m R W := by linarith
      calc Real.exp (((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
              |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ M_m 0 R
                (plaqCubeCellField F_sc.wilsonPlaq) W|)
          ≤ Real.exp (Real.log 2 + c_tilt * Φ_ext m R W) := Real.exp_le_exp.mpr harg_le
        _ = 2 * Real.exp (c_tilt * Φ_ext m R W) := by
            rw [Real.exp_add, Real.exp_log zero_lt_two]
    have hdom := ymExpect4D_indicator_le_const_mul_indicator_fssd hs_cont (β_sc m)
      hG_meas hf_meas hg_meas (by norm_num : (0 : ℝ) ≤ 2)
      (Real.exp_pos (c_tilt * max B_ext 0)).le
      (fun U _ ↦ (Real.exp_pos _).le) (fun U _ ↦ (Real.exp_pos _).le)
      (fun U _ ↦ Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ((hB_ext U).trans (le_max_left _ _)) hct_nn))
      hpt_fg
    calc ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ M_m 0 R)
              (fun U ↦ Real.exp (((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
                |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ M_m 0 R
                  (plaqCubeCellField F_sc.wilsonPlaq) U|)))
        ≤ 2 * ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
            (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ M_m 0 R)
              (fun W ↦ Real.exp (c_tilt * Φ_ext m R W))) := hdom
      _ ≤ 2 * M_ext := mul_le_mul_of_nonneg_left (hm_ext R hR_gt hRa) (by norm_num)
      _ ≤ M_mgf := le_max_left _ _

/-- **FSSD2b (`hoffB_of_freeSeam_bdryCov_and_extMGF`):**
    Direct weld of `FSSD2a` into `RoughStoppingDomainStrongMarkov4D`'s `SDSM3`
    (`faithful_hoffB_of_stoppingDom_subexp_mgf_and_spanTail`), establishing both linear-`k!` and
    `(k!)²` quarter-box off-diagonal shell bounds `hoffB` on `faithfulRescaledCubeField F_sc`
    with **zero** `hcw_shift` hypothesis. -/
theorem hoffB_of_freeSeam_bdryCov_and_extMGF
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_mgf C_dip C_lin M_ext C_lf γ_lf δ₀ δ_uv : ℝ} {R₀ : ℕ}
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf) (hC_dip : 0 ≤ C_dip)
    (hC_lin : 0 ≤ C_lin) (hM_ext : 1 ≤ M_ext)
    (hC_lf : 0 ≤ C_lf) (hγ_lf : 0 < γ_lf)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1) (hR₀ : 1 ≤ R₀)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (Φ_ext : ∀ m : ℕ, ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hΦ_ext_meas : ∀ (m R : ℕ), Measurable (Φ_ext m R))
    (hΦ_ext_nn : ∀ (m R : ℕ) (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      0 ≤ Φ_ext m R W)
    (hΦ_ext_one : ∀ (m R : ℕ), Φ_ext m R 1 = 0)
    (hΦ_ext_bdd : ∀ (m R : ℕ), ∃ B_ext : ℝ,
      ∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc, Φ_ext m R W ≤ B_ext)
    (hseam_dom : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      R₀ < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
      ∀ p ∈ domSeamPlaqs (twoLoopTorusSide M₁ K m)
        (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W),
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |domSeamCov G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
          (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) W t
          (plaqCubeCellField F_sc.wilsonPlaq 0)
          (fun u_in ↦ F_sc.wilsonPlaq (plaquetteHolonomy4D
            (patchDomLinks (twoLoopTorusSide M₁ K m)
              (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) u_in W) p))| ≤
          C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 8) +
            (C_lin / (β_sc m * (R : ℝ) ^ 8)) * Φ_ext m R W)
    (hseam_full : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      R₀ < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ W ∈ roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
      ∀ p ∈ domSeamPlaqs (twoLoopTorusSide M₁ K m)
        (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W),
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |fullSeamCov G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
          (roughStopDom F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) t
          (plaqCubeCellField F_sc.wilsonPlaq 0)
          (fun U ↦ F_sc.wilsonPlaq (plaquetteHolonomy4D U p))| ≤
          C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 8) +
            (C_lin / (β_sc m * (R : ℝ) ^ 8)) * Φ_ext m R W)
    (hext_mgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      R₀ < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R)
          (fun W ↦ Real.exp (((F_sc.c_R * C_mgf)⁻¹ * (7500 * C_lin)) * Φ_ext m R W))) ≤ M_ext)
    (hlf_span : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀
          (twoLoopTorusSide M₁ K m) 0 R)ᶜ fun _ ↦ (1 : ℝ)) ≤
        C_lf * Real.exp (-(γ_lf * (R : ℝ)))) :
    ∃ C₀_F : ℝ,
      C₀_F = 2 * max (2 * M_ext) (Real.exp (2 * (F_sc.c_R * C_mgf)⁻¹ * (R₀ : ℝ) ^ 4)) *
        ((24 : ℝ) ^ 4 * C_mgf) * (1 + δ_uv ^ (-7 : ℤ)) ∧
      1 ≤ C₀_F ∧
      (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
            C₀_F ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
      (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
            C₀_F ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) := by
  have hM_mgf : 1 ≤ max (2 * M_ext) (Real.exp (2 * (F_sc.c_R * C_mgf)⁻¹ * (R₀ : ℝ) ^ 4)) :=
    (by linarith : (1 : ℝ) ≤ 2 * M_ext).trans (le_max_left _ _)
  have hmgf := hmgf_shell_of_freeSeam_bdryCov_and_extMGF
    F_sc hℓ hC_mgf hC_dip hC_lin hM_ext huv_pos hR₀ hK_top hβ_top
    Φ_ext hΦ_ext_meas hΦ_ext_nn hΦ_ext_one hΦ_ext_bdd hseam_dom hseam_full hext_mgf
  have hweld := faithful_hoffB_of_stoppingDom_subexp_mgf_and_spanTail
    F_sc hℓ hC_mgf hM_mgf hC_lf hγ_lf huv_pos huv_le1 hK_top β_sc hmgf hlf_span
  exact ⟨_, rfl, hweld.1, hweld.2.1, hweld.2.2⟩

/-- **FSSD2c (`all20_freeSeam_decoupling_and_hcwFree_hoffB`):**
    Instantiation across **all `20` compact connected simple Lie families**
    (`CompactSimpleGaugeFamily`): furnishes `(G_F, L_F, FC_F)` matching `tag.toCentralQuotientDatum`
    with:
    1. Unconditional `t = 0` free-seam decoupling (`domSeamCondExpect ... 0 ... W =
       fullSeamInterpExpect ... 0 ...`) for every `2 ≤ R`, `4 * R + 4 ≤ M`, `B_{R-1}(0) ⊆ D`, and
       every exterior `W`;
    2. `hcw_shift`-free stopping-domain `hoffB` reduction along `twoLoopSpacing` from the free-seam
       covariance bounds + `hext_mgf` + `hlf_span`. -/
theorem all20_freeSeam_decoupling_and_hcwFree_hoffB (tag : CompactSimpleGaugeFamily) :
    ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
      (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
      (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
      (L_F : IsCompactConnectedSimpleLieGroup G_F)
      (FC_F : FaithfulGaugeCarrier G_F tag.faithfulRepDim),
      L_F.quotientDatum = tag.toCentralQuotientDatum ∧
      (∀ (M R : ℕ) [NeZero M], 2 ≤ R → 4 * R + 4 ≤ M →
        ∀ (D : Finset (Site4D (cube4 M))),
          (∀ u : Site4D (cube4 M), torusInfDist M 0 u < R → u ∈ D) →
        ∀ (β : ℝ) (W : Link4D (cube4 M) → G_F),
          domSeamCondExpect G_F FC_F.wilsonPlaq β M D 0
              (plaqCubeCellField FC_F.wilsonPlaq 0) W =
            fullSeamInterpExpect G_F FC_F.wilsonPlaq β M D 0
              (plaqCubeCellField FC_F.wilsonPlaq 0)) ∧
      (∀ {ℓ_conf C_mgf C_dip C_lin M_ext C_lf γ_lf δ₀ δ_uv : ℝ} {R₀ : ℕ},
        0 < ℓ_conf → 1 ≤ C_mgf → 0 ≤ C_dip → 0 ≤ C_lin → 1 ≤ M_ext →
        0 ≤ C_lf → 0 < γ_lf → 0 < δ_uv → δ_uv ≤ 1 → 1 ≤ R₀ →
        ∀ {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ}, Tendsto K atTop atTop →
        ∀ {β_sc : ℕ → ℝ}, Tendsto β_sc atTop atTop →
        ∀ (Φ_ext : ∀ m : ℕ, ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_F) → ℝ),
          (∀ (m R : ℕ), Measurable (Φ_ext m R)) →
          (∀ (m R : ℕ) (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_F),
            0 ≤ Φ_ext m R W) →
          (∀ (m R : ℕ), Φ_ext m R 1 = 0) →
          (∀ (m R : ℕ), ∃ B_ext : ℝ,
            ∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_F, Φ_ext m R W ≤ B_ext) →
          (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
            R₀ < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
            ∀ W ∈ roughSpanGoodEvent FC_F.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
            ∀ p ∈ domSeamPlaqs (twoLoopTorusSide M₁ K m)
              (roughStopDom FC_F.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W),
            ∀ t ∈ Set.Icc (0 : ℝ) 1,
              |domSeamCov G_F FC_F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
                (roughStopDom FC_F.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) W t
                (plaqCubeCellField FC_F.wilsonPlaq 0)
                (fun u_in ↦ FC_F.wilsonPlaq (plaquetteHolonomy4D
                  (patchDomLinks (twoLoopTorusSide M₁ K m)
                    (roughStopDom FC_F.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W)
                      u_in W) p))| ≤
                C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 8) +
                  (C_lin / (β_sc m * (R : ℝ) ^ 8)) * Φ_ext m R W) →
          (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
            R₀ < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
            ∀ W ∈ roughSpanGoodEvent FC_F.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R,
            ∀ p ∈ domSeamPlaqs (twoLoopTorusSide M₁ K m)
              (roughStopDom FC_F.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W),
            ∀ t ∈ Set.Icc (0 : ℝ) 1,
              |fullSeamCov G_F FC_F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
                (roughStopDom FC_F.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R W) t
                (plaqCubeCellField FC_F.wilsonPlaq 0)
                (fun U ↦ FC_F.wilsonPlaq (plaquetteHolonomy4D U p))| ≤
                C_dip / ((β_sc m) ^ 2 * (R : ℝ) ^ 8) +
                  (C_lin / (β_sc m * (R : ℝ) ^ 8)) * Φ_ext m R W) →
          (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
            R₀ < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
            ymExpect4D G_F FC_F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (Set.indicator
                (roughSpanGoodEvent FC_F.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R)
                (fun W ↦ Real.exp (((FC_F.c_R * C_mgf)⁻¹ * (7500 * C_lin)) *
                  Φ_ext m R W))) ≤ M_ext) →
          (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
            1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
            ymExpect4D G_F FC_F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (Set.indicator (roughSpanGoodEvent FC_F.wilsonPlaq δ₀
                (twoLoopTorusSide M₁ K m) 0 R)ᶜ fun _ ↦ (1 : ℝ)) ≤
              C_lf * Real.exp (-(γ_lf * (R : ℝ)))) →
          ∃ C₀_F : ℝ, 1 ≤ C₀_F ∧
            ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
              ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
                y ∈ ballN k
                  ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
                |siteCorr FC_F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (twoLoopSpacing ℓ_conf M₁ m)
                  (faithfulRescaledCubeField FC_F
                    (canonicalCubeScale FC_F.c_R (twoLoopSpacing ℓ_conf M₁) m)
                    (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
                  C₀_F ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) := by
  obtain ⟨G_F, i1, i2, i3, i4, i5, i6, i7, i8, L_F, FC_F,
    _, _, _, _, _, _, _, _, _, _, _, hq, _, _, _, _, _⟩ :=
    all20_spanningCutSet_hlfFree_hoffB_and_twoLoop_synthesis tag
  let _ := i1; let _ := i2; let _ := i3; let _ := i4
  let _ := i5; let _ := i6; let _ := i7; let _ := i8
  have hs_cont : Continuous FC_F.wilsonPlaq := continuous_charPlaq G_F FC_F.rep
  refine ⟨G_F, i1, i2, i3, i4, i5, i6, i7, i8, L_F, FC_F, hq, ?_, ?_⟩
  · intro M R _ hR2 hM D hinner β W
    have hΦ_int : ∀ (u_in : Subtype (domIntLinkPred M D) → G_F)
        (W₁ W₂ : Link4D (cube4 M) → G_F),
        plaqCubeCellField FC_F.wilsonPlaq 0 (patchDomLinks M D u_in W₁) =
          plaqCubeCellField FC_F.wilsonPlaq 0 (patchDomLinks M D u_in W₂) := fun u_in W₁ W₂ ↦
      ((card_domSeamPlaqs_and_wilsonAction_threeWay_split (G := G_F) (by omega : 1 ≤ R) hM D).2.1
        hR2 hinner).2 FC_F.wilsonPlaq u_in W₁ W₂
    exact (freeSeam_zero_decoupling_and_exact_ftc_diff hs_cont β D
      (continuous_plaqCubeCellField hs_cont 0) W hΦ_int).2.2.1
  · intro ℓ_conf C_mgf C_dip C_lin M_ext C_lf γ_lf δ₀ δ_uv R₀
      hℓ hC_mgf hC_dip hC_lin hM_ext hC_lf hγ_lf huv_pos huv_le1 hR₀
      M₁ _ K hK_top β_sc hβ_top Φ_ext hΦ_meas hΦ_nn hΦ_one hΦ_bdd
      hseam_dom hseam_full hext_mgf hlf_span
    obtain ⟨C₀_F, _, h1, hlin, _⟩ := hoffB_of_freeSeam_bdryCov_and_extMGF
      FC_F hℓ hC_mgf hC_dip hC_lin hM_ext hC_lf hγ_lf huv_pos huv_le1 hR₀
      hK_top hβ_top Φ_ext hΦ_meas hΦ_nn hΦ_one hΦ_bdd
      hseam_dom hseam_full hext_mgf hlf_span
    exact ⟨C₀_F, h1, hlin⟩

end FreeSeamShellMGFAndHoffB


/-!
## Section 3 (`FSSD3`): Unsaturated 8-Face Symmetric Exterior Collar Functional and
`ReflectionPlaneGaussianDominationAndBianchi4D` + `SCHF1c` Boltzmann MGF Welds
-/

section EightFaceCollarAndBoltzmannMGF

/-- The `8` symmetric face-center anchor sites `±(2 * R + 4) e_μ` outside `B_{2R}(0)`. -/
def eightFaceCageSite (M R : ℕ) (sgn : Bool) (μ : Fin 4) : Site4D (cube4 M) :=
  fun ν ↦ if ν = μ then
    (if sgn then -(((2 * R + 4 : ℕ) : ZMod M)) else ((2 * R + 4 : ℕ) : ZMod M))
  else 0

/-- Unsaturated `R ^ 4`-scaled 8-face symmetric exterior collar deficit functional (`ceiling =
    96 * d * R ^ 4`, zero `2π` wrapping across all `R ≥ 1` and `θ₀ ∈ (0, π]` on `U_unif`, and
    composable with any covariant exterior smearing `S_ext`). -/
def eightFaceExtFlux4D {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (M R : ℕ) (U : Link4D (cube4 M) → G) : ℝ :=
  ((R : ℝ) ^ 4 / 4) * ∑ sgn : Bool, ∑ μ : Fin 4, ∑ f : CubeFace4D,
    ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U
      (cubeShiftSite (eightFaceCageSite M R sgn μ) f.1.1, f.1.2)))

private def su2OfSimple_fssd : FaithfulGaugeCarrier SU2Group 2 :=
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
    (fun _ _ h ↦ su2_ext_iff.mpr h)

/-- Canonical `d = 2` faithful gauge carrier on `SU2Group` whose `.rep` projects directly to
    `su2FundRep` (`fssdSU2FaithfulCarrier.wilsonPlaq = charPlaq SU2Group su2FundRep` by `rfl`). -/
def fssdSU2FaithfulCarrier : FaithfulGaugeCarrier SU2Group 2 where
  rep := su2FundRep
  two_le_dim := le_rfl
  faithful := fun _ _ h ↦ su2_ext_iff.mpr h
  not_mul_comm := su2GaugeCarrier.not_mul_comm
  invForm := su2OfSimple_fssd.invForm
  hForm_pos := su2OfSimple_fssd.hForm_pos
  hForm_inv := su2OfSimple_fssd.hForm_inv
  lieAlg := su2OfSimple_fssd.lieAlg
  hLie_skew := su2OfSimple_fssd.hLie_skew
  hLie_brack := su2OfSimple_fssd.hLie_brack
  hLie_exp := su2OfSimple_fssd.hLie_exp
  hLie_maximal := su2OfSimple_fssd.hLie_maximal
  hLie_dim := su2OfSimple_fssd.hLie_dim
  c_R := su2OfSimple_fssd.c_R
  hc_R_pos := su2OfSimple_fssd.hc_R_pos
  hKilling_prop := su2OfSimple_fssd.hKilling_prop

private lemma fssdSU2FaithfulCarrier_wilsonPlaq_eq :
    fssdSU2FaithfulCarrier.wilsonPlaq = charPlaq SU2Group su2FundRep := rfl

private lemma su2Carrier_wilsonPlaq_eq_fssd :
    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq =
      fssdSU2FaithfulCarrier.wilsonPlaq := rfl

private lemma sunFaithfulGaugeCarrier_wilsonPlaq_eq (n : ℕ) (hn : 2 ≤ n) :
    (sunFaithfulGaugeCarrier n hn).wilsonPlaq = charPlaq (SUNGroup n) (sunFundRep n) := rfl

private def thirdAxisPlaq (pq : PlaqPlane4D) : Fin 4 :=
  if pq.1.1 ≠ 0 ∧ pq.1.2 ≠ 0 then 0
  else if pq.1.1 ≠ 1 ∧ pq.1.2 ≠ 1 then 1 else 2

private lemma thirdAxisPlaq_aux : ∀ pq : PlaqPlane4D,
    thirdAxisPlaq pq ≠ pq.1.1 ∧ thirdAxisPlaq pq ≠ pq.1.2 := by
  decide

private lemma eightFaceExtFlux4D_eq_sum_cellDeficit
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (M R : ℕ) (U : Link4D (cube4 M) → G) :
    eightFaceExtFlux4D F M R U =
      (6 * (d : ℝ) * (R : ℝ) ^ 4) * ∑ sgn : Bool, ∑ μ : Fin 4,
        (1 - plaqCubeCellField F.wilsonPlaq (eightFaceCageSite M R sgn μ) U) := by
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  have hd_pos : (0 : ℝ) < (d : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F.two_le_dim)
  have h24d_ne : (24 * (d : ℝ)) ≠ 0 := by positivity
  have hsite : ∀ x : Site4D (cube4 M),
      ∑ f : CubeFace4D, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U
          (cubeShiftSite x f.1.1, f.1.2))) =
        (24 * (d : ℝ)) * (1 - plaqCubeCellField F.wilsonPlaq x U) := fun x ↦ by
    unfold plaqCubeCellField
    rw [hs1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_cubeFace4D,
      nsmul_eq_mul]
    push_cast
    field_simp [h24d_ne]
  unfold eightFaceExtFlux4D
  simp_rw [hsite]
  simp only [← Finset.mul_sum]
  ring

private lemma torusInfDist_eightFaceCageSite {M R : ℕ} [NeZero M]
    (hM : 8 * R + 12 ≤ M) (sgn : Bool) (μ : Fin 4) :
    torusInfDist M 0 (eightFaceCageSite M R sgn μ) = 2 * R + 4 := by
  set k : ℕ := 2 * R + 4
  have hk_pos : 0 < k := by omega
  have hk_lt : k < M := by omega
  have hv_pos : (((k : ℕ) : ZMod M)).val = k := ZMod.val_natCast_of_lt hk_lt
  have hv_neg : (-(((k : ℕ) : ZMod M))).val = M - k := by
    have hcast : ((M - k : ℕ) : ZMod M) = -((k : ℕ) : ZMod M) :=
      eq_neg_of_add_eq_zero_left
        (by rw [← Nat.cast_add, Nat.sub_add_cancel hk_lt.le, ZMod.natCast_self])
    rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
  have hd_pos : torusCoordDist M 0 ((k : ℕ) : ZMod M) = k := by
    unfold torusCoordDist
    rw [zero_sub, sub_zero, hv_neg, hv_pos, min_eq_right (by omega)]
  have hd_neg : torusCoordDist M 0 (-(((k : ℕ) : ZMod M))) = k := by
    unfold torusCoordDist
    rw [zero_sub, sub_zero, neg_neg, hv_pos, hv_neg, min_eq_left (by omega)]
  have hd_μ : torusCoordDist M 0 (eightFaceCageSite M R sgn μ μ) = k := by
    unfold eightFaceCageSite
    simp only [↓reduceIte]
    cases sgn
    · exact hd_pos
    · exact hd_neg
  refine le_antisymm ?_ ?_
  · unfold torusInfDist
    refine Finset.sup_le fun ν _ ↦ ?_
    change torusCoordDist M 0 (eightFaceCageSite M R sgn μ ν) ≤ k
    by_cases hν : ν = μ
    · subst hν; exact hd_μ.le
    · unfold eightFaceCageSite
      simp only [hν, ↓reduceIte]
      exact (torusCoordDist_self_fssd M 0).le.trans (Nat.zero_le k)
  · have hle : torusCoordDist M ((0 : Site4D (cube4 M)) μ) (eightFaceCageSite M R sgn μ μ) ≤
        torusInfDist M 0 (eightFaceCageSite M R sgn μ) :=
      Finset.le_sup (f := fun ν : Fin 4 ↦
        torusCoordDist M ((0 : Site4D (cube4 M)) ν) (eightFaceCageSite M R sgn μ ν))
        (Finset.mem_univ μ)
    exact hd_μ.symm.le.trans hle

/-- Elementary quartic Taylor bound `t ^ 2 / 3 ≤ 1 - Real.cos t` on `0 ≤ t ≤ 2`. -/
private lemma sq_div_three_le_one_sub_cos {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    t ^ 2 / 3 ≤ 1 - Real.cos t := by
  have h1_mono : MonotoneOn (fun x : ℝ ↦ x - Real.sin x) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_id.sub Real.continuous_sin).continuousOn
      (differentiable_id.sub Real.differentiable_sin).differentiableOn fun x _ ↦ ?_
    have hd : HasDerivAt (fun y : ℝ ↦ y - Real.sin y) (1 - Real.cos x) x :=
      (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)
    rw [hd.deriv]; linarith [Real.cos_le_one x]
  have h2_mono : MonotoneOn (fun x : ℝ ↦ Real.cos x - 1 + x ^ 2 / 2) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      ((Real.continuous_cos.sub continuous_const).add
        ((continuous_id.pow 2).div_const 2)).continuousOn
      ((Real.differentiable_cos.sub (differentiable_const 1)).add
        ((differentiable_id.pow 2).div_const 2)).differentiableOn fun x hx ↦ ?_
    have hx0 : 0 ≤ x := interior_subset hx
    have hxs := h1_mono (Set.mem_Ici.mpr le_rfl) hx0 hx0
    simp only [sub_zero, Real.sin_zero] at hxs
    have hd : HasDerivAt (fun y : ℝ ↦ Real.cos y - 1 + y ^ 2 / 2) (-Real.sin x + x) x := by
      have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x :=
        ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
      exact (((Real.hasDerivAt_cos x).sub
        (hasDerivAt_const x (1 : ℝ))).add hp).congr_deriv (by ring)
    rw [hd.deriv]; linarith
  have h3_mono : MonotoneOn (fun x : ℝ ↦ Real.sin x - x + x ^ 3 / 6) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      ((Real.continuous_sin.sub continuous_id).add
        ((continuous_id.pow 3).div_const 6)).continuousOn
      ((Real.differentiable_sin.sub differentiable_id).add
        ((differentiable_id.pow 3).div_const 6)).differentiableOn fun x hx ↦ ?_
    have hx0 : 0 ≤ x := interior_subset hx
    have hxc := h2_mono (Set.mem_Ici.mpr le_rfl) hx0 hx0
    simp only [Real.cos_zero, sub_self, zero_pow two_ne_zero, zero_div, add_zero] at hxc
    have hd : HasDerivAt (fun y : ℝ ↦ Real.sin y - y + y ^ 3 / 6)
        (Real.cos x - 1 + x ^ 2 / 2) x := by
      have hp : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 6) (x ^ 2 / 2) x :=
        ((hasDerivAt_pow 3 x).div_const 6).congr_deriv (by ring)
      exact ((Real.hasDerivAt_sin x).sub (hasDerivAt_id x)).add hp
    rw [hd.deriv]; linarith
  have h4_mono : MonotoneOn (fun x : ℝ ↦ 1 - Real.cos x - x ^ 2 / 2 + x ^ 4 / 24)
      (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (((continuous_const.sub Real.continuous_cos).sub ((continuous_id.pow 2).div_const 2)).add
        ((continuous_id.pow 4).div_const 24)).continuousOn
      ((((differentiable_const 1).sub Real.differentiable_cos).sub
        ((differentiable_id.pow 2).div_const 2)).add
        ((differentiable_id.pow 4).div_const 24)).differentiableOn fun x hx ↦ ?_
    have hx0 : 0 ≤ x := interior_subset hx
    have hxs3 := h3_mono (Set.mem_Ici.mpr le_rfl) hx0 hx0
    simp only [Real.sin_zero, sub_self, zero_pow (by decide : 3 ≠ 0), zero_div, add_zero] at hxs3
    have hd : HasDerivAt (fun y : ℝ ↦ 1 - Real.cos y - y ^ 2 / 2 + y ^ 4 / 24)
        (Real.sin x - x + x ^ 3 / 6) x := by
      have hp2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x :=
        ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
      have hp4 : HasDerivAt (fun y : ℝ ↦ y ^ 4 / 24) (x ^ 3 / 6) x :=
        ((hasDerivAt_pow 4 x).div_const 24).congr_deriv (by ring)
      exact ((((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)).sub
        hp2).add hp4).congr_deriv (by ring)
    rw [hd.deriv]; linarith
  have h4 := h4_mono (Set.mem_Ici.mpr le_rfl) ht0 ht0
  simp only [Real.cos_zero, sub_self, zero_pow two_ne_zero, zero_pow (by decide : 4 ≠ 0),
    zero_div, add_zero] at h4
  have ht_sq : t ^ 2 ≤ 4 := by nlinarith
  have ht4 : t ^ 4 ≤ 4 * t ^ 2 := by
    calc t ^ 4 = t ^ 2 * t ^ 2 := by ring
      _ ≤ 4 * t ^ 2 := mul_le_mul_of_nonneg_right ht_sq (sq_nonneg t)
  linarith

/-- **FSSD3a (`eightFaceExtFlux4D_gaugeInv_exterior_and_constField`):**
    1. Continuity, Borel measurability, `eightFaceExtFlux4D F M R 1 = 0`, and unsaturated ceiling
       `0 ≤ eightFaceExtFlux4D F M R U ≤ (96 * (d : ℝ)) * (R : ℝ) ^ 4`;
    2. Exact local `G^{Site4D (cube4 M)}` gauge invariance `eightFaceExtFlux4D F M R
       (gaugeTransform4D γ U) = eightFaceExtFlux4D F M R U`;
    3. For `1 ≤ R` and `8 * R + 12 ≤ M`: strict exteriority outside `ballLinkPred M (2 * R) 0` AND
       opposite-face `W_opp` detection at `eightFaceCageSite M R true 0 = -(2 * R + 4) e_0`;
    4. **Zero-`2π`-wrapping `§9BK.2` `U_unif` scaling across all `R ≥ 1` and `θ₀ ∈ (0, π]`:**
       on `cube4 (2 * m)` (`1 ≤ R`, `8 * R + 12 ≤ 2 * m`, `0 < δ₀ ≤ 2`, `0 < θ₀ ≤ π`,
       `(1 - cos θ₀) / 6 < δ₀`, `2 * π ≤ θ₀ * m`), there exists `U_unif ∈ roughSpanGoodEvent`
       satisfying `(4 / 3) * (R : ℝ) ^ 4 * θ₀ ^ 2 ≤ 16 * (R : ℝ) ^ 4 * (1 - Real.cos (θ₀ / 2)) ≤
       eightFaceExtFlux4D su2Carrier (2 * m) R U_unif`. -/
theorem eightFaceExtFlux4D_gaugeInv_exterior_and_constField
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (M R : ℕ) [NeZero M] :
    Continuous (eightFaceExtFlux4D F M R) ∧
    Measurable (eightFaceExtFlux4D F M R) ∧
    eightFaceExtFlux4D F M R 1 = 0 ∧
    (∀ U : Link4D (cube4 M) → G,
      0 ≤ eightFaceExtFlux4D F M R U ∧
      eightFaceExtFlux4D F M R U ≤ (96 * (d : ℝ)) * (R : ℝ) ^ 4) ∧
    (∀ (γ : Site4D (cube4 M) → G) (U : Link4D (cube4 M) → G),
      eightFaceExtFlux4D F M R (gaugeTransform4D γ U) = eightFaceExtFlux4D F M R U) ∧
    (1 ≤ R → 8 * R + 12 ≤ M →
      (∀ U₁ U₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (2 * R) 0 e → U₁ e = U₂ e) →
        eightFaceExtFlux4D F M R U₁ = eightFaceExtFlux4D F M R U₂) ∧
      (∀ W_opp : Link4D (cube4 M) → G,
        (6 * (d : ℝ) * (R : ℝ) ^ 4) *
          (1 - plaqCubeCellField F.wilsonPlaq (eightFaceCageSite M R true 0) W_opp) ≤
          eightFaceExtFlux4D F M R W_opp)) ∧
    (∀ {m : ℕ} [NeZero (2 * m)], 1 ≤ R → 8 * R + 12 ≤ 2 * m →
      ∀ {δ₀ θ₀ : ℝ}, 0 < δ₀ → δ₀ ≤ 2 → 0 < θ₀ → θ₀ ≤ Real.pi →
        (1 - Real.cos θ₀) / 6 < δ₀ → 2 * Real.pi ≤ θ₀ * (m : ℝ) →
      ∃ U_unif : Link4D (cube4 (2 * m)) → SU2Group,
        U_unif ∈ roughSpanGoodEvent su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          δ₀ (2 * m) 0 R ∧
        (4 / 3) * (R : ℝ) ^ 4 * θ₀ ^ 2 ≤
          16 * (R : ℝ) ^ 4 * (1 - Real.cos (θ₀ / 2)) ∧
        16 * (R : ℝ) ^ 4 * (1 - Real.cos (θ₀ / 2)) ≤
          eightFaceExtFlux4D fssdSU2FaithfulCarrier (2 * m) R U_unif) := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  have hd_pos : (0 : ℝ) < (d : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F.two_le_dim)
  have hs1_pos : 0 < F.wilsonPlaq 1 := by rw [hs1]; exact hd_pos
  have habs_s : ∀ g : G, |F.wilsonPlaq g| ≤ F.wilsonPlaq 1 := fun g ↦ by
    change |charPlaq G F.rep g| ≤ charPlaq G F.rep 1; rw [charPlaq_one_dim]
    exact abs_charPlaq_le_dim G F.rep g
  have hcont : Continuous (eightFaceExtFlux4D F M R) := by
    unfold eightFaceExtFlux4D
    exact continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
      continuous_finsetSum _ fun _ _ ↦ continuous_finsetSum _ fun _ _ ↦
        continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G _)))
  have hone : eightFaceExtFlux4D F M R 1 = 0 := by
    unfold eightFaceExtFlux4D
    have hhol1 : ∀ p : Plaquette4D (cube4 M),
        plaquetteHolonomy4D (1 : Link4D (cube4 M) → G) p = 1 := fun _ ↦ by
      unfold plaquetteHolonomy4D; simp
    simp_rw [hhol1, hs1, sub_self, Finset.sum_const_zero, mul_zero]
  have hcell_bounds : ∀ (x : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      0 ≤ 1 - plaqCubeCellField F.wilsonPlaq x U ∧
      1 - plaqCubeCellField F.wilsonPlaq x U ≤ 2 := fun x U ↦ by
    have habs := abs_plaqCubeCellField_le F.wilsonPlaq habs_s hs1_pos x U
    exact ⟨by linarith [le_of_abs_le habs], by linarith [neg_le_of_abs_le habs]⟩
  have hbounds : ∀ U : Link4D (cube4 M) → G,
      0 ≤ eightFaceExtFlux4D F M R U ∧
      eightFaceExtFlux4D F M R U ≤ (96 * (d : ℝ)) * (R : ℝ) ^ 4 := fun U ↦ by
    rw [eightFaceExtFlux4D_eq_sum_cellDeficit]
    have hc_nn : 0 ≤ 6 * (d : ℝ) * (R : ℝ) ^ 4 := by positivity
    have hnn : 0 ≤ ∑ sgn : Bool, ∑ μ : Fin 4,
        (1 - plaqCubeCellField F.wilsonPlaq (eightFaceCageSite M R sgn μ) U) :=
      Finset.sum_nonneg fun sgn _ ↦ Finset.sum_nonneg fun μ _ ↦
        (hcell_bounds (eightFaceCageSite M R sgn μ) U).1
    have hhi : (∑ sgn : Bool, ∑ μ : Fin 4,
        (1 - plaqCubeCellField F.wilsonPlaq (eightFaceCageSite M R sgn μ) U)) ≤ 16 := by
      calc (∑ sgn : Bool, ∑ μ : Fin 4,
              (1 - plaqCubeCellField F.wilsonPlaq (eightFaceCageSite M R sgn μ) U))
          ≤ ∑ _sgn : Bool, ∑ _μ : Fin 4, (2 : ℝ) :=
            Finset.sum_le_sum fun sgn _ ↦ Finset.sum_le_sum fun μ _ ↦
              (hcell_bounds (eightFaceCageSite M R sgn μ) U).2
        _ = 16 := by norm_num
    exact ⟨mul_nonneg hc_nn hnn,
      (mul_le_mul_of_nonneg_left hhi hc_nn).trans_eq (by ring)⟩
  have hgauge : ∀ (γ : Site4D (cube4 M) → G) (U : Link4D (cube4 M) → G),
      eightFaceExtFlux4D F M R (gaugeTransform4D γ U) = eightFaceExtFlux4D F M R U :=
    fun γ U ↦ by
      unfold eightFaceExtFlux4D
      have hp_inv : ∀ p : Plaquette4D (cube4 M),
          F.wilsonPlaq (plaquetteHolonomy4D (gaugeTransform4D γ U) p) =
            F.wilsonPlaq (plaquetteHolonomy4D U p) := fun p ↦ by
        have hhol : plaquetteHolonomy4D (gaugeTransform4D γ U) p =
            γ p.1 * plaquetteHolonomy4D U p * (γ p.1)⁻¹ :=
          plaquetteHolonomy4D_gaugeTransform γ U p
        rw [hhol]
        exact charPlaq_conj G F.rep (γ p.1) (plaquetteHolonomy4D U p)
      simp_rw [hp_inv]
  refine ⟨hcont, hcont.measurable, hone, hbounds, hgauge, fun _hR hM ↦ ⟨?_, ?_⟩, ?_⟩
  · intro U₁ U₂ hU
    unfold eightFaceExtFlux4D
    congr 1
    refine Finset.sum_congr rfl fun sgn _ ↦ Finset.sum_congr rfl fun μ _ ↦
      Finset.sum_congr rfl fun f _ ↦ ?_
    set x := eightFaceCageSite M R sgn μ
    have hx_d : torusInfDist M 0 x = 2 * R + 4 := torusInfDist_eightFaceCageSite hM sgn μ
    have hout_of_cube : ∀ e : Link4D (cube4 M), linkInUnitCube4D M x e →
        ¬ ballLinkPred M (2 * R) 0 e := fun e hxe hball ↦ by
      unfold ballLinkPred at hball
      have hxe_d : torusInfDist M x e.1 ≤ 1 :=
        torusInfDist_le_one_of_linkInUnitCube4D_fssd hxe ⟨rfl, fun _ _ ↦ Or.inl rfl⟩
      have htr := torusInfDist_triangle_fssd (M := M) 0 e.1 x
      rw [torusInfDist_symm_fssd M e.1 x] at htr
      omega
    obtain ⟨hc1, hc2, hc3, hc4⟩ := linkInUnitCube4D_of_cubeFace_fssd x f
    congr 2
    unfold plaquetteHolonomy4D
    dsimp only
    rw [hU _ (hout_of_cube _ hc1), hU _ (hout_of_cube _ hc2),
      hU _ (hout_of_cube _ hc3), hU _ (hout_of_cube _ hc4)]
  · intro W_opp
    rw [eightFaceExtFlux4D_eq_sum_cellDeficit]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : 1 - plaqCubeCellField F.wilsonPlaq (eightFaceCageSite M R true 0) W_opp ≤
        ∑ μ : Fin 4, (1 - plaqCubeCellField F.wilsonPlaq (eightFaceCageSite M R true μ) W_opp) :=
      Finset.single_le_sum
        (fun μ _ ↦ (hcell_bounds (eightFaceCageSite M R true μ) W_opp).1)
        (Finset.mem_univ (0 : Fin 4))
    have h2 : (∑ μ : Fin 4,
          (1 - plaqCubeCellField F.wilsonPlaq (eightFaceCageSite M R true μ) W_opp)) ≤
        ∑ sgn : Bool, ∑ μ : Fin 4,
          (1 - plaqCubeCellField F.wilsonPlaq (eightFaceCageSite M R sgn μ) W_opp) :=
      Finset.single_le_sum
        (fun sgn _ ↦ Finset.sum_nonneg fun μ _ ↦
          (hcell_bounds (eightFaceCageSite M R sgn μ) W_opp).1)
        (Finset.mem_univ true)
    exact h1.trans h2
  · intro m _ hR hM δ₀ θ₀ hδ0_pos hδ0_le2 hθ0_pos hθ0_le_pi hθ0_small h2pi_le
    have h4R4 : 4 * R + 4 ≤ 2 * m := by omega
    have hq_m : 1 ≤ m := by omega
    have hq1_small : (1 - Real.cos (((1 : ℕ) : ℝ) * Real.pi / (m : ℝ))) / 6 < δ₀ := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have harg_le : ((1 : ℕ) : ℝ) * Real.pi / (m : ℝ) ≤ θ₀ := by
        rw [Nat.cast_one, one_mul, div_le_iff₀ hm_pos]; linarith
      have hcos_ge : Real.cos θ₀ ≤ Real.cos (((1 : ℕ) : ℝ) * Real.pi / (m : ℝ)) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hθ0_le_pi harg_le
      linarith
    have hfoils := su2_stoppingDomain_vacuum_constField_and_roughRay_foils
      (m := m) (R := R) (q := 1) hR h4R4 (le_refl 1) hq_m hδ0_pos hδ0_le2 hq1_small
    obtain ⟨U_unif, hU_good, _, _, _, hU_floor⟩ :=
      hfoils.2.2.1 θ₀ hθ0_pos hθ0_le_pi hθ0_small h2pi_le
    refine ⟨U_unif, hU_good, ?_, ?_⟩
    · have hhalf_le2 : θ₀ / 2 ≤ 2 := by linarith [Real.pi_lt_four]
      have hcos_q := sq_div_three_le_one_sub_cos (by linarith : 0 ≤ θ₀ / 2) hhalf_le2
      have h16 : (4 / 3) * θ₀ ^ 2 ≤ 16 * (1 - Real.cos (θ₀ / 2)) := by linarith
      have hm := mul_le_mul_of_nonneg_left h16 (pow_nonneg (Nat.cast_nonneg R) 4)
      linarith
    · rw [eightFaceExtFlux4D_eq_sum_cellDeficit, ← su2Carrier_wilsonPlaq_eq_fssd]
      have hsum8 : 8 * ((1 - Real.cos (θ₀ / 2)) / 6) ≤
          ∑ sgn : Bool, ∑ μ : Fin 4,
            (1 - plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
              (eightFaceCageSite (2 * m) R sgn μ) U_unif) := by
        calc 8 * ((1 - Real.cos (θ₀ / 2)) / 6)
            = ∑ _sgn : Bool, ∑ _μ : Fin 4, ((1 - Real.cos (θ₀ / 2)) / 6) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool,
                Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
          _ ≤ ∑ sgn : Bool, ∑ μ : Fin 4,
                (1 - plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
                  (eightFaceCageSite (2 * m) R sgn μ) U_unif) :=
              Finset.sum_le_sum fun sgn _ ↦ Finset.sum_le_sum fun μ _ ↦
                hU_floor (eightFaceCageSite (2 * m) R sgn μ)
      have hm := mul_le_mul_of_nonneg_left hsum8
        (show (0 : ℝ) ≤ 6 * ((2 : ℕ) : ℝ) * (R : ℝ) ^ 4 by positivity)
      change 16 * (R : ℝ) ^ 4 * (1 - Real.cos (θ₀ / 2)) ≤
        (6 * ((2 : ℕ) : ℝ) * (R : ℝ) ^ 4) * ∑ sgn : Bool, ∑ μ : Fin 4,
          (1 - plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            (eightFaceCageSite (2 * m) R sgn μ) U_unif)
      push_cast at hm ⊢
      linarith

/-- Elementary finite-average Jensen inequality for `Real.exp` via `Real.add_one_le_exp`. -/
private lemma exp_avg_le_avg_exp_fssd {ι : Type*} [Fintype ι]
    (hcard : 0 < Fintype.card ι) (a : ι → ℝ) :
    Real.exp ((∑ i : ι, a i) / (Fintype.card ι : ℝ)) ≤
      (∑ i : ι, Real.exp (a i)) / (Fintype.card ι : ℝ) := by
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hcard
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = (∑ i : ι, a i) / (Fintype.card ι : ℝ) := ⟨_, rfl⟩
  rw [← hμ]
  have hmul : (Fintype.card ι : ℝ) * μ = ∑ i : ι, a i := by
    rw [hμ]; field_simp
  have hpt : ∀ i : ι, (a i - μ) + 1 ≤ Real.exp (a i) * Real.exp (-μ) := fun i ↦ by
    have h := Real.add_one_le_exp (a i - μ)
    rwa [sub_eq_add_neg, Real.exp_add] at h
  have hsum_le : ∑ i : ι, ((a i - μ) + 1) ≤ ∑ i : ι, Real.exp (a i) * Real.exp (-μ) :=
    Finset.sum_le_sum fun i _ ↦ hpt i
  have hlhs : ∑ i : ι, ((a i - μ) + 1) = (Fintype.card ι : ℝ) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    linarith
  rw [hlhs, ← Finset.sum_mul] at hsum_le
  rw [le_div_iff₀ hn_pos]
  have hm := mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos μ).le
  have hexp_cancel : Real.exp (-μ) * Real.exp μ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc Real.exp μ * (Fintype.card ι : ℝ) = (Fintype.card ι : ℝ) * Real.exp μ := mul_comm _ _
    _ ≤ (∑ i : ι, Real.exp (a i)) * Real.exp (-μ) * Real.exp μ := hm
    _ = (∑ i : ι, Real.exp (a i)) * (Real.exp (-μ) * Real.exp μ) := mul_assoc _ _ _
    _ = ∑ i : ι, Real.exp (a i) := by rw [hexp_cancel, mul_one]

/-- Polymorphic helper reducing the 8-face MGF to any single-plaquette MGF ceiling `B_plaq`. -/
private lemma eightFaceExtFlux4D_mgf_le_of_plaq_mgf
    {G₀ : Type*} [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀]
    [CompactSpace G₀] [T2Space G₀] [SecondCountableTopology G₀]
    [MeasurableSpace G₀] [BorelSpace G₀]
    {d₀ : ℕ} (F₀ : FaithfulGaugeCarrier G₀ d₀)
    {M₀ R₀' : ℕ} [NeZero M₀] {β c_tilt B_plaq : ℝ}
    (_hc : 0 ≤ c_tilt)
    (hplaq : ∀ p : Plaquette4D (cube4 M₀),
      ymExpect4D G₀ F₀.wilsonPlaq β (cube4 M₀)
        (fun W ↦ Real.exp ((48 * c_tilt * (R₀' : ℝ) ^ 4) *
          ((d₀ : ℝ) - F₀.wilsonPlaq (plaquetteHolonomy4D W p)))) ≤ B_plaq) :
    ymExpect4D G₀ F₀.wilsonPlaq β (cube4 M₀)
      (fun W ↦ Real.exp (c_tilt * eightFaceExtFlux4D F₀ M₀ R₀' W)) ≤ B_plaq := by
  have hcard192 : Fintype.card (Bool × Fin 4 × CubeFace4D) = 192 := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      card_cubeFace4D]
  have hcard192r : (Fintype.card (Bool × Fin 4 × CubeFace4D) : ℝ) = 192 := by
    rw [hcard192]; norm_num
  have hcard_pos : 0 < Fintype.card (Bool × Fin 4 × CubeFace4D) := by rw [hcard192]; norm_num
  have hs₀ : Continuous F₀.wilsonPlaq := continuous_charPlaq G₀ F₀.rep
  have hBoltz_cont := continuous_wilsonBoltzmann4D G₀ (N := cube4 M₀) hs₀ β
  have hZ_pos := wilsonPartition4D_pos G₀ hs₀ β (cube4 M₀)
  let pOf (w : Bool × Fin 4 × CubeFace4D) : Plaquette4D (cube4 M₀) :=
    (cubeShiftSite (eightFaceCageSite M₀ R₀' w.1 w.2.1) w.2.2.1.1, w.2.2.1.2)
  let termFn (w : Bool × Fin 4 × CubeFace4D) (W : Link4D (cube4 M₀) → G₀) : ℝ :=
    Real.exp ((48 * c_tilt * (R₀' : ℝ) ^ 4) *
      ((d₀ : ℝ) - F₀.wilsonPlaq (plaquetteHolonomy4D W (pOf w))))
  have hpt : ∀ W : Link4D (cube4 M₀) → G₀,
      Real.exp (c_tilt * eightFaceExtFlux4D F₀ M₀ R₀' W) ≤
        (∑ w : Bool × Fin 4 × CubeFace4D, termFn w W) / 192 := fun W ↦ by
    have havg_eq : (∑ w : Bool × Fin 4 × CubeFace4D,
          (48 * c_tilt * (R₀' : ℝ) ^ 4) *
            ((d₀ : ℝ) - F₀.wilsonPlaq (plaquetteHolonomy4D W (pOf w)))) /
          (Fintype.card (Bool × Fin 4 × CubeFace4D) : ℝ) =
        c_tilt * eightFaceExtFlux4D F₀ M₀ R₀' W := by
      rw [hcard192r, ← Finset.mul_sum]
      unfold eightFaceExtFlux4D
      simp only [Fintype.sum_prod_type, pOf]
      ring
    have hj := exp_avg_le_avg_exp_fssd hcard_pos (fun w : Bool × Fin 4 × CubeFace4D ↦
      (48 * c_tilt * (R₀' : ℝ) ^ 4) *
        ((d₀ : ℝ) - F₀.wilsonPlaq (plaquetteHolonomy4D W (pOf w))))
    rw [havg_eq, hcard192r] at hj
    exact hj
  have hflux_cont := (eightFaceExtFlux4D_gaugeInv_exterior_and_constField F₀ M₀ R₀').1
  have hterm_cont : ∀ w : Bool × Fin 4 × CubeFace4D, Continuous (termFn w) := fun w ↦
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub (hs₀.comp (continuous_plaquetteHolonomy4D G₀ (pOf w)))))
  have hint_L : Integrable (fun W : Link4D (cube4 M₀) → G₀ ↦
      wilsonBoltzmann4D F₀.wilsonPlaq β W *
        Real.exp (c_tilt * eightFaceExtFlux4D F₀ M₀ R₀' W)) (linkHaar4D G₀ (cube4 M₀)) :=
    (hBoltz_cont.mul (Real.continuous_exp.comp
      (continuous_const.mul hflux_cont))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_w : ∀ w : Bool × Fin 4 × CubeFace4D,
      Integrable (fun W : Link4D (cube4 M₀) → G₀ ↦
        wilsonBoltzmann4D F₀.wilsonPlaq β W * termFn w W) (linkHaar4D G₀ (cube4 M₀)) :=
    fun w ↦ (hBoltz_cont.mul (hterm_cont w)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_R : Integrable (fun W : Link4D (cube4 M₀) → G₀ ↦
      wilsonBoltzmann4D F₀.wilsonPlaq β W *
        ((∑ w : Bool × Fin 4 × CubeFace4D, termFn w W) / 192)) (linkHaar4D G₀ (cube4 M₀)) :=
    (hBoltz_cont.mul ((continuous_finsetSum _ fun w _ ↦
      hterm_cont w).div_const 192)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmono : ymExpect4D G₀ F₀.wilsonPlaq β (cube4 M₀)
        (fun W ↦ Real.exp (c_tilt * eightFaceExtFlux4D F₀ M₀ R₀' W)) ≤
      (∑ w : Bool × Fin 4 × CubeFace4D,
        ymExpect4D G₀ F₀.wilsonPlaq β (cube4 M₀) (termFn w)) / 192 := by
    unfold ymExpect4D
    have h1 : (∫ W, wilsonBoltzmann4D F₀.wilsonPlaq β W *
          Real.exp (c_tilt * eightFaceExtFlux4D F₀ M₀ R₀' W) ∂(linkHaar4D G₀ (cube4 M₀))) ≤
        ∫ W, wilsonBoltzmann4D F₀.wilsonPlaq β W *
          ((∑ w : Bool × Fin 4 × CubeFace4D, termFn w W) / 192) ∂(linkHaar4D G₀ (cube4 M₀)) :=
      integral_mono hint_L hint_R fun W ↦
        mul_le_mul_of_nonneg_left (hpt W) (wilsonBoltzmann4D_pos F₀.wilsonPlaq β W).le
    have h2 : (∫ W, wilsonBoltzmann4D F₀.wilsonPlaq β W *
          ((∑ w : Bool × Fin 4 × CubeFace4D, termFn w W) / 192) ∂(linkHaar4D G₀ (cube4 M₀))) =
        (∑ w : Bool × Fin 4 × CubeFace4D,
          ∫ W, wilsonBoltzmann4D F₀.wilsonPlaq β W * termFn w W
            ∂(linkHaar4D G₀ (cube4 M₀))) / 192 := by
      have heq : (fun W ↦ wilsonBoltzmann4D F₀.wilsonPlaq β W *
            ((∑ w : Bool × Fin 4 × CubeFace4D, termFn w W) / 192)) =
          fun W ↦ (∑ w : Bool × Fin 4 × CubeFace4D,
            wilsonBoltzmann4D F₀.wilsonPlaq β W * termFn w W) / 192 := by
        funext W; rw [← Finset.mul_sum]; ring
      rw [heq, integral_div, MeasureTheory.integral_finsetSum Finset.univ fun w _ ↦ hint_w w]
    have hdiv := div_le_div_of_nonneg_right h1 hZ_pos.le
    rw [h2, div_right_comm, Finset.sum_div] at hdiv
    exact hdiv
  calc ymExpect4D G₀ F₀.wilsonPlaq β (cube4 M₀)
          (fun W ↦ Real.exp (c_tilt * eightFaceExtFlux4D F₀ M₀ R₀' W))
      ≤ (∑ w : Bool × Fin 4 × CubeFace4D,
          ymExpect4D G₀ F₀.wilsonPlaq β (cube4 M₀) (termFn w)) / 192 := hmono
    _ ≤ (∑ _w : Bool × Fin 4 × CubeFace4D, B_plaq) / 192 :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ ↦ hplaq (pOf w)) (by norm_num)
    _ = B_plaq := by
        rw [Finset.sum_const, Finset.card_univ, hcard192, nsmul_eq_mul]
        ring

/-- Polymorphic `SCHF1c` (`EB2`) macroscopic-band exponential tail bound and joint small-field MGF
    split for `eightFaceExtFlux4D`. -/
private lemma eightFaceExtFlux4D_schf_tail_and_split
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf δ₀ δ_uv δ_band c_tilt M_small : ℝ} {R₀ : ℕ}
    (hℓ : 0 < ℓ_conf) (_huv_pos : 0 < δ_uv) (hδ_band : 0 < δ_band)
    (hc_tilt : 0 ≤ c_tilt) (_hM_small : 0 ≤ M_small)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (S_ext : ∀ m : ℕ, ℕ →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) →
        (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
    (hS_meas : ∀ (m R : ℕ), Measurable (S_ext m R)) :
    (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        ((evenCollarBandGoodEvent4D F δ_band (twoLoopTorusSide M₁ K m) R)ᶜ.indicator
          (fun W ↦ Real.exp (c_tilt *
            eightFaceExtFlux4D F (twoLoopTorusSide M₁ K m) R (S_ext m R W)))) ≤ 1) ∧
    ((∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      R₀ < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        ((roughSpanGoodEvent F.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R ∩
            evenCollarBandGoodEvent4D F δ_band (twoLoopTorusSide M₁ K m) R).indicator
          (fun W ↦ Real.exp (c_tilt *
            eightFaceExtFlux4D F (twoLoopTorusSide M₁ K m) R (S_ext m R W)))) ≤ M_small) →
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        R₀ < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
        ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          ((roughSpanGoodEvent F.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R).indicator
            (fun W ↦ Real.exp (c_tilt *
              eightFaceExtFlux4D F (twoLoopTorusSide M₁ K m) R (S_ext m R W)))) ≤
          M_small + 1) := by
  obtain ⟨C_rate, hC_pos, hEB2⟩ := evenCollarBandGoodEvent4D_compl_prob_le_evenBox (G := G) F
  set p_𝔤 : ℕ := 8 * Module.finrank ℝ F.lieAlg
  set E_c : ℝ := Real.exp (96 * (d : ℝ) * c_tilt)
  have hhalf_pos : 0 < δ_band / 2 := half_pos hδ_band
  have hzero : Tendsto (fun m : ℕ ↦
      E_c * (C_rate * (β_sc m) ^ p_𝔤 * Real.exp (-(β_sc m * δ_band)))) atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun m : ℕ ↦ Real.exp (-(δ_band / 2) * β_sc m)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hhalf_pos) hβ_top)
    set K_p : ℝ := E_c * C_rate * ((p_𝔤 : ℝ) / (δ_band / 2)) ^ p_𝔤
    have hmul0 : Tendsto (fun m : ℕ ↦ K_p * Real.exp (-(δ_band / 2) * β_sc m)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hexp0.const_mul K_p
    refine squeeze_zero' ?_ ?_ hmul0
    · filter_upwards [hβ_top.eventually_ge_atTop (0 : ℝ)] with m hm
      exact mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (mul_nonneg hC_pos.le (pow_nonneg hm p_𝔤)) (Real.exp_pos _).le)
    · filter_upwards [hβ_top.eventually_ge_atTop (0 : ℝ)] with m hm
      have hsplit : Real.exp (-(β_sc m * δ_band)) =
          Real.exp (-(δ_band / 2) * β_sc m) * Real.exp (-(δ_band / 2) * β_sc m) := by
        rw [← Real.exp_add]; congr 1; ring
      have hpow := Aperanton.LorentzForwardTube4D.pow_mul_exp_neg_le hhalf_pos hm p_𝔤
      rw [hsplit]
      calc E_c * (C_rate * (β_sc m) ^ p_𝔤 *
              (Real.exp (-(δ_band / 2) * β_sc m) * Real.exp (-(δ_band / 2) * β_sc m)))
          = E_c * C_rate * ((β_sc m) ^ p_𝔤 * Real.exp (-(δ_band / 2) * β_sc m)) *
              Real.exp (-(δ_band / 2) * β_sc m) := by ring
        _ ≤ K_p * Real.exp (-(δ_band / 2) * β_sc m) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow (mul_nonneg (Real.exp_pos _).le hC_pos.le))
              (Real.exp_pos _).le
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have ha_props := twoLoopSpacing_properties hℓ hM₁_pos
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₁_pos hK_top).2
  have hev_box8 : ∀ᶠ m : ℕ in atTop,
      δ_uv / 2 + 8 * twoLoopSpacing ℓ_conf M₁ m ≤
        (twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m := by
    have h8a : Tendsto (fun m ↦ δ_uv / 2 + 8 * twoLoopSpacing ℓ_conf M₁ m)
        atTop (𝓝 (δ_uv / 2)) := by
      have ht := (tendsto_const_nhds (x := δ_uv / 2)).add (ha_props.2.2.2.const_mul 8)
      rwa [mul_zero, add_zero] at ht
    filter_upwards [h8a.eventually (eventually_le_nhds (by linarith : δ_uv / 2 < δ_uv / 2 + 1)),
      hIR.eventually (eventually_ge_atTop (δ_uv / 2 + 1))] with m h1 h2
    linarith
  have hs_cont : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have htail : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        ((evenCollarBandGoodEvent4D F δ_band (twoLoopTorusSide M₁ K m) R)ᶜ.indicator
          (fun W ↦ Real.exp (c_tilt *
            eightFaceExtFlux4D F (twoLoopTorusSide M₁ K m) R (S_ext m R W)))) ≤ 1 := by
    filter_upwards [hβ_top.eventually_ge_atTop (1 : ℝ), hev_box8,
      hzero.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))]
      with m hβ1 hbox8 hbase_le1 R _hR1 hRa
    set M_m := twoLoopTorusSide M₁ K m
    have _ : NeZero M_m := ⟨(twoLoopTorusSide_pos hM₁_pos K m).ne'⟩
    have h8R8 : 8 * R + 8 ≤ M_m := by
      have hmul : ((8 * R + 8 : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤
          (M_m : ℝ) * twoLoopSpacing ℓ_conf M₁ m := by
        push_cast; linarith
      exact_mod_cast le_of_mul_le_mul_right hmul (ha_props.1 m)
    have h8info := eightFaceExtFlux4D_gaugeInv_exterior_and_constField F M_m R
    have hf_meas : Measurable (fun W : Link4D (cube4 M_m) → G ↦
        Real.exp (c_tilt * eightFaceExtFlux4D F M_m R (S_ext m R W))) :=
      Real.continuous_exp.measurable.comp
        (measurable_const.mul (h8info.2.1.comp (hS_meas m R)))
    have hE_compl_meas : MeasurableSet (evenCollarBandGoodEvent4D F δ_band M_m R)ᶜ :=
      (evenCollarBandGoodEvent4D_open_exterior_and_constField_excl F δ_band).2.1.compl
    have hpt_cap : ∀ W : Link4D (cube4 M_m) → G,
        Real.exp (c_tilt * eightFaceExtFlux4D F M_m R (S_ext m R W)) ≤
          E_c ^ (R ^ 4) * (1 : ℝ) := fun W ↦ by
      rw [mul_one, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hceil := (h8info.2.2.2.1 (S_ext m R W)).2
      have hm := mul_le_mul_of_nonneg_left hceil hc_tilt
      calc c_tilt * eightFaceExtFlux4D F M_m R (S_ext m R W)
          ≤ c_tilt * ((96 * (d : ℝ)) * (R : ℝ) ^ 4) := hm
        _ = ((R ^ 4 : ℕ) : ℝ) * (96 * (d : ℝ) * c_tilt) := by push_cast; ring
    have hmaj := ymExpect4D_indicator_le_const_mul_indicator_fssd hs_cont (β_sc m)
      hE_compl_meas hf_meas measurable_const (pow_nonneg (Real.exp_pos _).le _) zero_le_one
      (fun _ _ ↦ (Real.exp_pos _).le) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl)
      (fun W _ ↦ hpt_cap W)
    have heb2 := hEB2 (M := M_m) (n := 2 ^ K m * dyadicConfBase M₁ m)
      (δ_band := δ_band) rfl h8R8 hβ1
    set base_m : ℝ := E_c * (C_rate * (β_sc m) ^ p_𝔤 * Real.exp (-(β_sc m * δ_band)))
    have hbase_nn : 0 ≤ base_m := mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg hC_pos.le (pow_nonneg (by linarith) p_𝔤)) (Real.exp_pos _).le)
    calc ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
            ((evenCollarBandGoodEvent4D F δ_band M_m R)ᶜ.indicator
              (fun W ↦ Real.exp (c_tilt * eightFaceExtFlux4D F M_m R (S_ext m R W))))
        ≤ E_c ^ (R ^ 4) * ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
            ((evenCollarBandGoodEvent4D F δ_band M_m R)ᶜ.indicator fun _ ↦ (1 : ℝ)) := hmaj
      _ ≤ E_c ^ (R ^ 4) *
            (C_rate * (β_sc m) ^ p_𝔤 * Real.exp (-(β_sc m * δ_band))) ^ (R ^ 4) :=
          mul_le_mul_of_nonneg_left heb2 (pow_nonneg (Real.exp_pos _).le _)
      _ = base_m ^ (R ^ 4) := (mul_pow _ _ _).symm
      _ ≤ 1 ^ (R ^ 4) := pow_le_pow_left₀ hbase_nn hbase_le1 (R ^ 4)
      _ = 1 := one_pow _
  refine ⟨htail, fun hsmall ↦ ?_⟩
  filter_upwards [htail, hsmall, hev_box8] with m hm_tail hm_small hbox8 R hR_gt hRa
  set M_m := twoLoopTorusSide M₁ K m
  have _ : NeZero M_m := ⟨(twoLoopTorusSide_pos hM₁_pos K m).ne'⟩
  have hR1 : 1 ≤ R := by omega
  have h4R4 : 4 * R + 4 ≤ M_m := by
    have hmul : ((8 * R + 8 : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤
        (M_m : ℝ) * twoLoopSpacing ℓ_conf M₁ m := by
      push_cast; linarith
    have h8R8 : 8 * R + 8 ≤ M_m := by
      exact_mod_cast le_of_mul_le_mul_right hmul (ha_props.1 m)
    omega
  set E_span := roughSpanGoodEvent F.wilsonPlaq δ₀ M_m 0 R
  set E_band := evenCollarBandGoodEvent4D F δ_band M_m R
  let f_exp : (Link4D (cube4 M_m) → G) → ℝ := fun W ↦
    Real.exp (c_tilt * eightFaceExtFlux4D F M_m R (S_ext m R W))
  have h8info := eightFaceExtFlux4D_gaugeInv_exterior_and_constField F M_m R
  have hf_meas : Measurable f_exp :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (h8info.2.1.comp (hS_meas m R)))
  have hf_cap : ∀ W : Link4D (cube4 M_m) → G,
      f_exp W ≤ Real.exp (c_tilt * ((96 * (d : ℝ)) * (R : ℝ) ^ 4)) := fun W ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h8info.2.2.2.1 (S_ext m R W)).2 hc_tilt)
  have hE_span_meas : MeasurableSet E_span :=
    (roughStopDom_stopping_and_shell_smallField hs_cont δ₀ hR1 h4R4 0).2.2.2.2.1
  have hE_band_meas : MeasurableSet E_band :=
    (evenCollarBandGoodEvent4D_open_exterior_and_constField_excl F δ_band).2.1
  have hBoltz_cont := continuous_wilsonBoltzmann4D G (N := cube4 M_m) hs_cont (β_sc m)
  have hZ_pos := wilsonPartition4D_pos G hs_cont (β_sc m) (cube4 M_m)
  set B_cap : ℝ := Real.exp (c_tilt * ((96 * (d : ℝ)) * (R : ℝ) ^ 4))
  have hint_ind : ∀ {A : Set (Link4D (cube4 M_m) → G)}, MeasurableSet A →
      Integrable (fun W : Link4D (cube4 M_m) → G ↦
        wilsonBoltzmann4D F.wilsonPlaq (β_sc m) W * A.indicator f_exp W)
        (linkHaar4D G (cube4 M_m)) := fun {A} hA ↦ by
    have hc_cap : Continuous (fun W : Link4D (cube4 M_m) → G ↦
        wilsonBoltzmann4D F.wilsonPlaq (β_sc m) W * B_cap) :=
      hBoltz_cont.mul continuous_const
    refine (hc_cap.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).mono'
      (hBoltz_cont.aestronglyMeasurable.mul (hf_meas.indicator hA).aestronglyMeasurable)
      (Eventually.of_forall fun W ↦ ?_)
    have hw_pos := wilsonBoltzmann4D_pos F.wilsonPlaq (β_sc m) W
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
    by_cases hW : W ∈ A
    · rw [Set.indicator_of_mem hW, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hf_cap W) hw_pos.le
    · rw [Set.indicator_of_notMem hW, abs_zero, mul_zero]
      exact mul_nonneg hw_pos.le (Real.exp_pos _).le
  have hsplit_le : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m) (E_span.indicator f_exp) ≤
      ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m) ((E_span ∩ E_band).indicator f_exp) +
        ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m) (E_bandᶜ.indicator f_exp) := by
    unfold ymExpect4D
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    rw [← integral_add (hint_ind (hE_span_meas.inter hE_band_meas))
      (hint_ind hE_band_meas.compl)]
    refine integral_mono (hint_ind hE_span_meas)
      ((hint_ind (hE_span_meas.inter hE_band_meas)).add (hint_ind hE_band_meas.compl))
      fun W ↦ ?_
    change wilsonBoltzmann4D F.wilsonPlaq (β_sc m) W * E_span.indicator f_exp W ≤
      wilsonBoltzmann4D F.wilsonPlaq (β_sc m) W * (E_span ∩ E_band).indicator f_exp W +
        wilsonBoltzmann4D F.wilsonPlaq (β_sc m) W * E_bandᶜ.indicator f_exp W
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (wilsonBoltzmann4D_pos F.wilsonPlaq (β_sc m) W).le
    by_cases hWs : W ∈ E_span
    · by_cases hWb : W ∈ E_band
      · have hmem : W ∈ E_span ∩ E_band := ⟨hWs, hWb⟩
        have hnmem : W ∉ E_bandᶜ := fun hc ↦ hc hWb
        rw [Set.indicator_of_mem hWs, Set.indicator_of_mem hmem, Set.indicator_of_notMem hnmem,
          add_zero]
      · have hnmem : W ∉ E_span ∩ E_band := fun hi ↦ hWb hi.2
        have hcmem : W ∈ E_bandᶜ := hWb
        rw [Set.indicator_of_mem hWs, Set.indicator_of_notMem hnmem, Set.indicator_of_mem hcmem,
          zero_add]
    · rw [Set.indicator_of_notMem hWs]
      exact add_nonneg
        (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) W)
        (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) W)
  exact hsplit_le.trans (add_le_add (hm_small R hR_gt hRa) (hm_tail R hR1 hRa))

/-- **FSSD3b (`sun_eightFaceExtFlux_mgf_couplingRadii_and_schf_tail`):**
    1. **Unconditional `ReflectionPlaneGaussianDominationAndBianchi4D` (`GD3b`/`GD3d`) MGF bounds
       across coupling radii `48 * c_tilt * (R : ℝ) ^ 4 ≤ β` (`2 ≤ m`, `0 < β`, `0 ≤ c_tilt`):**
       - On `SU2Group`: `ymExpect4D ... (exp (c_tilt * eightFaceExtFlux4D fssdSU2FaithfulCarrier
         (2 * m) R W)) ≤ Real.exp 50`;
       - On `SUNGroup n` (`2 ≤ n`): `ymExpect4D ... (exp (c_tilt * eightFaceExtFlux4D
         (sunFaithfulGaugeCarrier n hn) (2 * m) R W)) ≤ Real.exp (25 * (n : ℝ) ^ 2)`;
    2. **Unconditional `SCHF1c` (`EB2`, `evenCollarBandGoodEvent4D`) all-radii macroscopic-band
       exponential tail bound + sharp `hext_mgf` reduction across all 20 families:**
       For every `FaithfulGaugeCarrier G d`, `0 < ℓ_conf`, `[NeZero M₁]`, `Tendsto K atTop atTop`,
       `Tendsto β_sc atTop atTop`, `0 < δ_uv`, `0 < δ_band`, `0 ≤ c_tilt`, and **every** measurable
       covariant exterior smearing `S_ext`:
       - Eventually in `m`, for **all** `1 ≤ R` with `(R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤
         δ_uv / 16`, `ymExpect4D ... ((evenCollarBandGoodEvent4D F δ_band M_m R)ᶜ.indicator
         (fun W ↦ exp (c_tilt * eightFaceExtFlux4D F M_m R (S_ext m R W)))) ≤ 1`;
       - Whenever the MGF on the joint small-field event `roughSpanGoodEvent ∩
         evenCollarBandGoodEvent4D` is bounded by `M_small` (`0 ≤ M_small`), `hext_mgf` holds with
         `M_ext = M_small + 1`. -/
theorem sun_eightFaceExtFlux_mgf_couplingRadii_and_schf_tail :
    (∀ {m R : ℕ} [NeZero (2 * m)], 2 ≤ m →
      ∀ {β c_tilt : ℝ}, 0 < β → 0 ≤ c_tilt → 48 * c_tilt * (R : ℝ) ^ 4 ≤ β →
        ymExpect4D SU2Group fssdSU2FaithfulCarrier.wilsonPlaq
            β (cube4 (2 * m))
            (fun W ↦ Real.exp (c_tilt *
              eightFaceExtFlux4D fssdSU2FaithfulCarrier (2 * m) R W)) ≤
          Real.exp 50) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n) {m R : ℕ} [NeZero (2 * m)], 2 ≤ m →
      ∀ {β c_tilt : ℝ}, 0 < β → 0 ≤ c_tilt → 48 * c_tilt * (R : ℝ) ^ 4 ≤ β →
        ymExpect4D (SUNGroup n) (sunFaithfulGaugeCarrier n hn).wilsonPlaq
            β (cube4 (2 * m))
            (fun W ↦ Real.exp (c_tilt * eightFaceExtFlux4D
              (sunFaithfulGaugeCarrier n hn) (2 * m) R W)) ≤
          Real.exp (25 * ((n : ℝ) ^ 2))) ∧
    (∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      {d : ℕ} (F : FaithfulGaugeCarrier G d)
      {ℓ_conf δ₀ δ_uv δ_band c_tilt M_small : ℝ} {R₀ : ℕ}
      (_hℓ : 0 < ℓ_conf) (_huv_pos : 0 < δ_uv) (_hδ_band : 0 < δ_band)
      (_hc_tilt : 0 ≤ c_tilt) (_hM_small : 0 ≤ M_small)
      {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (_hK_top : Tendsto K atTop atTop)
      {β_sc : ℕ → ℝ} (_hβ_top : Tendsto β_sc atTop atTop)
      (S_ext : ∀ m : ℕ, ℕ →
        (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) →
          (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
      (_hS_meas : ∀ (m R : ℕ), Measurable (S_ext m R)),
      (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
        ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          ((evenCollarBandGoodEvent4D F δ_band (twoLoopTorusSide M₁ K m) R)ᶜ.indicator
            (fun W ↦ Real.exp (c_tilt *
              eightFaceExtFlux4D F (twoLoopTorusSide M₁ K m) R (S_ext m R W)))) ≤ 1) ∧
      ((∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        R₀ < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
        ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          ((roughSpanGoodEvent F.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R ∩
              evenCollarBandGoodEvent4D F δ_band (twoLoopTorusSide M₁ K m) R).indicator
            (fun W ↦ Real.exp (c_tilt *
              eightFaceExtFlux4D F (twoLoopTorusSide M₁ K m) R (S_ext m R W)))) ≤ M_small) →
        ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
          R₀ < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            ((roughSpanGoodEvent F.wilsonPlaq δ₀ (twoLoopTorusSide M₁ K m) 0 R).indicator
              (fun W ↦ Real.exp (c_tilt *
                eightFaceExtFlux4D F (twoLoopTorusSide M₁ K m) R (S_ext m R W)))) ≤
            M_small + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m R _ hm2 β c_tilt hβ hc_nn hθβ
    refine eightFaceExtFlux4D_mgf_le_of_plaq_mgf fssdSU2FaithfulCarrier hc_nn fun p ↦ ?_
    rw [fssdSU2FaithfulCarrier_wilsonPlaq_eq]
    obtain ⟨hρ1, hρ2⟩ := thirdAxisPlaq_aux p.2
    have hgd := su2_exp_plaquette_deficit_le_exp50_4D p rfl hm2 rfl hm2
      (thirdAxisPlaq p.2) hρ1 hρ2 (by change 2 ≤ 2 * m; omega) hβ
      (mul_nonneg (mul_nonneg (by norm_num) hc_nn) (by positivity)) hθβ
    have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [h2] at hgd
    exact hgd
  · intro n hn m R _ hm2 β c_tilt hβ hc_nn hθβ
    refine eightFaceExtFlux4D_mgf_le_of_plaq_mgf (sunFaithfulGaugeCarrier n hn) hc_nn fun p ↦ ?_
    rw [sunFaithfulGaugeCarrier_wilsonPlaq_eq n hn]
    obtain ⟨hρ1, hρ2⟩ := thirdAxisPlaq_aux p.2
    exact sun_exp_plaquette_deficit_le_exp25nsq_4D n p rfl hm2 rfl hm2
      (thirdAxisPlaq p.2) hρ1 hρ2 (by change 2 ≤ 2 * m; omega) hβ
      (mul_nonneg (mul_nonneg (by norm_num) hc_nn) (by positivity)) hθβ
  · intro G _ _ _ _ _ _ _ _ d F ℓ_conf δ₀ δ_uv δ_band c_tilt M_small R₀
      hℓ huv_pos hδ_band hc_tilt hM_small M₁ _ K hK_top β_sc hβ_top S_ext hS_meas
    exact eightFaceExtFlux4D_schf_tail_and_split F hℓ huv_pos hδ_band hc_tilt hM_small
      hK_top hβ_top S_ext hS_meas

end EightFaceCollarAndBoltzmannMGF


/-!
## Section 4 (`FSSD4`): Concrete `SU(2)` and `SU(3)` Verifications
-/

section ConcreteSU2AndSU3Checks

/-- **FSSD4 (`su2_su3_freeSeam_decoupling_and_eightFace_checks`):**
    Rule 15.6 concrete unconditional verification on `SU2Group` and `SUNGroup 3` (`SU(3)`):
    1. **Exact `t = 0` free-seam decoupling (`difference = 0`) on `SU2Group` and `SUNGroup 3`:**
       for every `2 ≤ R`, `4 * R + 4 ≤ M`, `B_{R-1}(0) ⊆ D`, `β : ℝ`, and exterior `W`,
       `domSeamCondExpect ... 0 (plaqCubeCellField s 0) W - fullSeamInterpExpect ... 0
       (plaqCubeCellField s 0) = 0`;
    2. **Concrete coupling-radii Boltzmann MGF bounds (`48 * c_tilt * R ^ 4 ≤ β`):**
       `≤ Real.exp 50` on `SU2Group` and `≤ Real.exp 225` on `SUNGroup 3` (`25 * 3 ^ 2 = 225`);
    3. **Concrete `SU(2)` `U_unif` zero-wrapping lower bound + `m = 8, R = 2` seam count:**
       `(4 / 3) * (R : ℝ) ^ 4 * θ₀ ^ 2 ≤ eightFaceExtFlux4D fssdSU2FaithfulCarrier (2 * m) R
       U_unif`, and on `cube4 (2 * m)` with `m = 8, R = 2`,
       `(domSeamPlaqs (2 * m) D).card ≤ 39366 ≤ 60000`. -/
theorem su2_su3_freeSeam_decoupling_and_eightFace_checks :
    (∀ (M R : ℕ) [NeZero M], 2 ≤ R → 4 * R + 4 ≤ M →
      ∀ (D : Finset (Site4D (cube4 M))),
        (∀ u : Site4D (cube4 M), torusInfDist M 0 u < R → u ∈ D) →
      ∀ (β : ℝ) (W₂ : Link4D (cube4 M) → SU2Group) (W₃ : Link4D (cube4 M) → SUNGroup 3),
        domSeamCondExpect SU2Group fssdSU2FaithfulCarrier.wilsonPlaq
            β M D 0 (plaqCubeCellField fssdSU2FaithfulCarrier.wilsonPlaq 0)
            W₂ -
          fullSeamInterpExpect SU2Group fssdSU2FaithfulCarrier.wilsonPlaq
            β M D 0
            (plaqCubeCellField fssdSU2FaithfulCarrier.wilsonPlaq 0) = 0 ∧
        domSeamCondExpect (SUNGroup 3)
            (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq β M D 0
            (plaqCubeCellField (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq 0) W₃ -
          fullSeamInterpExpect (SUNGroup 3)
            (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq β M D 0
            (plaqCubeCellField (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq 0) = 0) ∧
    (∀ {m R : ℕ} [NeZero (2 * m)], 2 ≤ m →
      ∀ {β c_tilt : ℝ}, 0 < β → 0 ≤ c_tilt → 48 * c_tilt * (R : ℝ) ^ 4 ≤ β →
        ymExpect4D SU2Group fssdSU2FaithfulCarrier.wilsonPlaq
            β (cube4 (2 * m))
            (fun W ↦ Real.exp (c_tilt *
              eightFaceExtFlux4D fssdSU2FaithfulCarrier (2 * m) R W)) ≤ Real.exp 50 ∧
        ymExpect4D (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq
            β (cube4 (2 * m))
            (fun W ↦ Real.exp (c_tilt * eightFaceExtFlux4D
              (sunFaithfulGaugeCarrier 3 (by decide)) (2 * m) R W)) ≤ Real.exp 225) ∧
    (∀ {m R : ℕ} [NeZero (2 * m)], 1 ≤ R → 8 * R + 12 ≤ 2 * m →
      ∀ {δ₀ θ₀ : ℝ}, 0 < δ₀ → δ₀ ≤ 2 → 0 < θ₀ → θ₀ ≤ Real.pi →
        (1 - Real.cos θ₀) / 6 < δ₀ → 2 * Real.pi ≤ θ₀ * (m : ℝ) →
      ∃ U_unif : Link4D (cube4 (2 * m)) → SU2Group,
        U_unif ∈ roughSpanGoodEvent su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          δ₀ (2 * m) 0 R ∧
        (4 / 3) * (R : ℝ) ^ 4 * θ₀ ^ 2 ≤
          eightFaceExtFlux4D fssdSU2FaithfulCarrier (2 * m) R U_unif) ∧
    (∀ {m : ℕ} [NeZero (2 * m)], m = 8 → ∀ {δ₀ : ℝ}, 1 / 4 ≤ δ₀ → δ₀ ≤ 2 →
      (1 : Link4D (cube4 (2 * m)) → SU2Group) ∈
        roughSpanGoodEvent su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          δ₀ (2 * m) 0 2 ∧
      (domSeamPlaqs (2 * m)
        (roughStopDom su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq δ₀ (2 * m) 0 2
          (1 : Link4D (cube4 (2 * m)) → SU2Group))).card ≤ 39366 ∧
      (domSeamPlaqs (2 * m)
        (roughStopDom su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq δ₀ (2 * m) 0 2
          (1 : Link4D (cube4 (2 * m)) → SU2Group))).card ≤ 60000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M R _ hR2 hM D hinner β W₂ W₃
    have hseam_info2 := (card_domSeamPlaqs_and_wilsonAction_threeWay_split (G := SU2Group)
      (by omega : 1 ≤ R) hM D).2.1 hR2 hinner
    have hseam_info3 := (card_domSeamPlaqs_and_wilsonAction_threeWay_split (G := SUNGroup 3)
      (by omega : 1 ≤ R) hM D).2.1 hR2 hinner
    have hs2 : Continuous fssdSU2FaithfulCarrier.wilsonPlaq :=
      continuous_charPlaq SU2Group su2FundRep
    have hs3 : Continuous (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq :=
      continuous_charPlaq (SUNGroup 3) (sunFundRep 3)
    exact ⟨(freeSeam_zero_decoupling_and_exact_ftc_diff hs2 β D
        (continuous_plaqCubeCellField hs2 0) W₂
        (fun u_in U₁ U₂ ↦ hseam_info2.2 _ u_in U₁ U₂)).2.2.2.1,
      (freeSeam_zero_decoupling_and_exact_ftc_diff hs3 β D
        (continuous_plaqCubeCellField hs3 0) W₃
        (fun u_in U₁ U₂ ↦ hseam_info3.2 _ u_in U₁ U₂)).2.2.2.1⟩
  · intro m R _ hm2 β c_tilt hβ hc_nn hθβ
    have hgd := sun_eightFaceExtFlux_mgf_couplingRadii_and_schf_tail.{0}
    have hsu2 := hgd.1 hm2 hβ hc_nn hθβ
    have hsu3 := hgd.2.1 3 (by decide) hm2 hβ hc_nn hθβ
    have h225 : (25 : ℝ) * ((3 : ℕ) : ℝ) ^ 2 = 225 := by norm_num
    rw [h225] at hsu3
    exact ⟨hsu2, hsu3⟩
  · intro m R _ hR hM δ₀ θ₀ hδ0_pos hδ0_le2 hθ0_pos hθ0_le_pi hθ0_small h2pi_le
    obtain ⟨U_unif, hgood, h1, h2⟩ :=
      (eightFaceExtFlux4D_gaugeInv_exterior_and_constField fssdSU2FaithfulCarrier
        (2 * m) R).2.2.2.2.2.2 hR hM hδ0_pos hδ0_le2 hθ0_pos hθ0_le_pi hθ0_small h2pi_le
    exact ⟨U_unif, hgood, h1.trans h2⟩
  · intro m _ hm8 δ₀ hδ0_lo hδ0_hi
    have hδ0_pos : 0 < δ₀ := by linarith
    have h4R4 : 4 * 2 + 4 ≤ 2 * m := by omega
    have hq1 : 1 ≤ m := by omega
    have hcos_nn : 0 ≤ Real.cos (((1 : ℕ) : ℝ) * Real.pi / (m : ℝ)) := by
      rw [hm8]; push_cast
      refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
      · linarith [Real.pi_pos]
      · linarith [Real.pi_pos]
    have hsmall_mag : (1 - Real.cos (((1 : ℕ) : ℝ) * Real.pi / (m : ℝ))) / 6 < δ₀ := by
      linarith
    have hfoils := su2_stoppingDomain_vacuum_constField_and_roughRay_foils
      (m := m) (R := 2) (q := 1) (by decide) h4R4 (by decide) hq1
      hδ0_pos hδ0_hi hsmall_mag
    have hvac_good := hfoils.1.1
    have hs_cont : Continuous su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq :=
      continuous_charPlaq SU2Group su2FundRep
    have hsdsm := roughStopDom_stopping_and_shell_smallField hs_cont δ₀
      (by decide : 1 ≤ 2) h4R4 (0 : Site4D (cube4 (2 * m)))
    obtain ⟨_, houter, _, _⟩ :=
      hsdsm.2.2.2.1 (1 : Link4D (cube4 (2 * m)) → SU2Group) hvac_good
    have hseam := card_domSeamPlaqs_and_wilsonAction_threeWay_split (G := SU2Group)
      (M := 2 * m) (R := 2) (by decide) h4R4
      (roughStopDom su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq δ₀ (2 * m) 0 2
        (1 : Link4D (cube4 (2 * m)) → SU2Group))
    have hc1 := (hseam.1 houter).2.1
    have hc2 := (hseam.1 houter).2.2
    have hn1 : 6 * (4 * 2 + 1) ^ 4 = 39366 := by norm_num
    have hn2 : 3750 * 2 ^ 4 = 60000 := by norm_num
    exact ⟨hvac_good, hc1.trans_eq hn1, hc2.trans_eq hn2⟩

end ConcreteSU2AndSU3Checks
end
end Aperanton.FreeSeamStoppingDuhamelAndTiledLoopBoltzmannMGF4D
