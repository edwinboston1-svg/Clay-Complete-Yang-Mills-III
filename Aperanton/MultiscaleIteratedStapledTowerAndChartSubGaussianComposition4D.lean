/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVMultiscalePolymerDescent4D
import Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D

/-!
# Multiscale Iterated Stapled Tower, Effective-Weight Chart Pullback, and `r`-Step Sub-Gaussian
# Composition in 4D (`MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D`)

## What this file proves

This module formalizes sub-step `(iii)` of `HANDOFF_TO_f0b73852.md` §14 (line 337: *"the
composition over the scales"*), welding `Aperanton.UVMultiscalePolymerDescent4D` (`scaleBox4D`,
`stepStapledWeight`, `iterStapledWeight`, `iterStapledBoltzmann4D`, `iterCondExpect`) directly to
Module 20 (`SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D`) and Module 21
(`ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D`) across arbitrary dyadic RG step
counts `r : ℕ` with **zero** open analytic, moment, Herbst, or log-Sobolev premises:

1. **`MIST1` (`ScaleTower4D`, `towerHaar4D`, `iterTowerKerProd`, `iterTowerBoltzmann4D`,
   `iterTowerExpect4D`, `towerLevelWeight`, `weightCondFluctExpect`,
   `iterTowerBoltzmann4D_partition_eq`, `iterTowerExpect4D_indicator_topConfig_eq_ymExpect4D`,
   `towerLevelWeight_zero_eq_iterStapledBoltzmann4D`,
   `weightCondFluctExpect_wilsonBoltzmann_eq_condFluctExpect`,
   `iterTowerKerProd_zero_aSeq_eq_one`):**
   - Defines the recursive `(r + 1)`-level dyadic configuration trajectory space
     `ScaleTower4D G Nc r` (`0 ↦ (Link4D Nc → G)`,
     `r + 1 ↦ ScaleTower4D G Nc r × (Link4D (scaleBox4D (r + 1) Nc) → G)`) with product Haar
     measure `towerHaar4D G Nc r`, kernel product `iterTowerKerProd G s aSeq Nc r`, joint
     Boltzmann weight `iterTowerBoltzmann4D G s aSeq β₀ Nc r`, and joint expectation
     `iterTowerExpect4D G s aSeq β₀ Nc r`;
   - Proves exact partition preservation (`= wilsonPartition4D G s β₀ (scaleBox4D r Nc)`) and
     exact `ymExpect4D` lift for every measurable bare event `S` and continuous `F`:
     `iterTowerExpect4D G s aSeq β₀ Nc r (fun tr ↦ S.indicator F (towerTopConfig r tr)) =
     ymExpect4D G s β₀ (scaleBox4D r Nc) (S.indicator F)`;
   - Defines the cast-free intermediate effective Boltzmann tower `towerLevelWeight G s aSeq β₀
     Nc r k` (`termination_by r - k`), satisfying `towerLevelWeight ... r r =
     wilsonBoltzmann4D s β₀`, `towerLevelWeight ... r k = stepStapledWeight ...
     (towerLevelWeight ... r (k + 1))` for `k < r`, and
     `towerLevelWeight ... r 0 = iterStapledBoltzmann4D G s aSeq β₀ Nc r`, together with the
     generalized single-step conditional expectation `weightCondFluctExpect` (coinciding at
     `wilsonBoltzmann4D s β₀` with `condFluctExpect G s a β₀`) and degenerate `r = 0` and
     `aSeq = fun _ ↦ 0` (`iterTowerKerProd = 1`) beds.

2. **`MIST2` (`stepStapledWeight_carrierOnto_eq`, `iterStapledBoltzmann4D_carrierOnto_eq`,
   `towerLevelWeight_carrierOnto_eq`, `effStapledChartNegLogDensity`,
   `effStapledChartNegLogDensity_wilson_eq`,
   `weightCondFluctExpect_chartEvent_eq_boxProbExpect`):**
   - Proves across every compact connected simple Lie group `(G, L)` (with arbitrary center
     `Z(G)`) that `stepStapledWeight`, `iterStapledBoltzmann4D`, and `towerLevelWeight` at every
     intermediate RG scale `k ≤ r` factor **exactly** through `carrierOnto L : G →*
     carrierRange L`;
   - Generalizes Module 20 `SBCL2b` from bare `wilsonBoltzmann4D` to **every** continuous,
     strictly positive, intra-block-gauge-invariant effective weight
     `W_eff_H : (Link4D Nf → carrierRange L) → ℝ` (specifically including `towerLevelWeight` /
     `iterStapledBoltzmann4D` on `carrierRange L` at every intermediate RG scale `0 ≤ k < r`),
     pulling `weightCondFluctExpect` on `nonTreeChartEvent4D L hNf W_bg r_sf` back **with zero
     approximation error** to `boxProbExpect D (-r_sf) r_sf
     (effStapledChartNegLogDensity L Nc Nf a W_eff_H W_bg V)`, and proving exact identity at
     `W_eff_H = wilsonBoltzmann4D (matrixPlaq L) β` with `stapledChartNegLogDensity`.

3. **`MIST3` (`towerAllGoodEvent`, `iterTowerExpect4D_adapted_subgaussian_mgf_composition`,
   `ymExpect4D_multiscale_chart_largeField_mgf_split`,
   `dyadic_physical_tent_variance_sum_le`,
   `ymExpect4D_oneStep_toron_tent_small_large_mgf_bound`):**
   - Proves the exact `r`-step adapted sub-Gaussian MGF composition theorem on
     `ScaleTower4D G Nc r`: whenever each scale transition `k → k + 1` (`0 ≤ k < r`) obeys the
     one-step `weightCondFluctExpect` sub-Gaussian MGF bound with variance proxy `σ_sq k` on
     `E_step k`, the joint multiscale good event `towerAllGoodEvent E_step r` satisfies
     `iterTowerExpect4D G s aSeq β₀ Nc r ((towerAllGoodEvent E_step r).indicator fun tr ↦
     exp(t * (X r tr - X 0 (towerBotConfig r tr)))) ≤
     exp(((∑ k ∈ Finset.range r, σ_sq k) / 2) * t ^ 2)`;
   - Proves the exact `ymExpect4D` small-field / large-field MGF decomposition on
     `scaleBox4D r Nc`, isolating sub-step `(iv)` (`(towerAllGoodEvent E_step r)ᶜ`) cleanly;
   - Proves the `r`-independent 4D geometric variance sum for a fixed physical tent radius
     `1 ≤ R_phys` (`R_k = 2 ^ k * R_phys`):
     `∑ k ∈ Finset.range r, c_dip * (((2 ^ k * R_phys : ℕ) : ℝ) ^ 4)⁻¹ ≤
     (16 / 15 : ℝ) * (c_dip * ((R_phys : ℝ) ^ 4)⁻¹)` across **all** `r : ℕ`,
     and welds `r = 1` directly to Module 21's curved toron tent MGF theorem (`TSCM3b`).

## What this file does not prove

- `(UNB)` is NOT PROVED. `(A)` is NOT PROVED. `hoffB` is NOT PROVED.
- Scope and grading of each section (`HANDOFF_TO_f0b73852.md` §16):
  1. `MIST1` (the `(r + 1)`-level tower identities, `ymExpect4D` marginal lift,
     `towerLevelWeight ... r 0 = iterStapledBoltzmann4D`, and the degenerate `r = 0` and
     `aSeq = fun _ ↦ 0` beds) and `MIST2` (`carrierOnto` factorization and chart pullback onto
     `boxProbExpect` for an arbitrary positive intra-block-gauge-invariant effective weight
     `W_eff_H`) are **unconditional**.
  2. `MIST3a`–`MIST3b` (`r`-step adapted MGF composition and `ymExpect4D` small/large-field
     split) is a **conditional weld** onto `hstep_mgf` (asked **only on the good prefixes**
     `tr_k ∈ towerAllGoodEvent E_step k`). Two ingredients remain open for `r ≥ 2`:
     - `(iii-a)` midpoint strong convexity of `effStapledChartNegLogDensity` for intermediate
       effective weights `towerLevelWeight ... r (k + 1)` below the top level (`k + 1 < r`);
     - `(iii-b)` constructing the adapted tower `X k` of conditional tent means with chart
       Lipschitz bounds across `k ≤ r` (here `hX_cont` asks `Continuous (X k)` on the full
       space `ScaleTower4D G Nc k`, achieved at `r = 1` when `W_bg_fam` is defined continuously
       across all `V : Link4D Nc → G` so `boxProbExpect` extends `E_cond_fn` globally).
  3. `MIST3c` (`16 / 15` dyadic physical-tent variance sum) is exact geometric-series arithmetic.
  4. `MIST3d` (`r = 1` weld to Root 844) accepts a family `W_bg_fam V` over `G_coarse`; when
     specialized to a **single** fixed background (`W_bg_fam = const`, as in the antipodal-toron
     KAT), the aligned coarse set has radius `O(10^(-33))` (`<= 5.6e-33` for `SU(2)`, where
     `sharpNonTreeCoercivityConst a_ker = a_ker / 64`), so `(E_step1)ᶜ` carries almost the
     entire expectation unless `W_bg_fam V` varies over `fineSmallFieldEvent` and `(E_step1)ᶜ`
     is bounded (`(iv)`).
- The four-dimensional continuum Yang–Mills mass gap is NOT proved.

## Entered into the library on 2026-12-07, with its grade at entry

From the scratch folder of the session f0b73852 (`STDLIB/build/aperanton/gate2_agy_20261206`);
the text is unchanged but for this section. GRADE, BY PART (the section "What this file does
not prove" above says the same; the opening words "zero open analytic ... premises" hold for
the first two parts only).

(1) UNCONDITIONAL, ON `ymExpect4D`: the tower of block steps as ONE joint measure on the
product of the levels' configuration spaces (`iterTowerExpect4D`), whose partition function
and whose marginal at the finest level are Wilson's; and the effective weight of each level
(`towerLevelWeight`), Wilson's weight at the finest level and `iterStapledBoltzmann4D` at the
coarsest.

(2) UNCONDITIONAL: root 842's chart identity with ANY continuous positive weight that is
invariant under the gauge changes inside the blocks in the place of Wilson's
(`weightCondFluctExpect_chartEvent_eq_boxProbExpect`), hence at every level of the tower.

(3) A CONDITIONAL WELD: the composition `iterTowerExpect4D_adapted_subgaussian_mgf_composition`
and the split `ymExpect4D_multiscale_chart_largeField_mgf_split`. Their hypothesis `hstep_mgf`
is, at each level below the top, a bound of a conditional moment under that level's EFFECTIVE
weight. No module proves it below the top: it needs the convexity of
`effStapledChartNegLogDensity` for that weight and the observable's conditional means as a
continuous adapted family. The split also asks the family to be constant at the coarsest
level, which a bound uniform in `t` meets only if the conditional mean given the coarsest
field is that constant on the good coarse fields; the composition is centred at the coarsest
level's value and does not ask it.

(4) ARITHMETIC: `dyadic_physical_tent_variance_sum_le`, a geometric sum.

(5) THE ONE-STEP WELD to root 844 (`ymExpect4D_oneStep_toron_tent_small_large_mgf_bound`):
unconditional given a family of backgrounds aligned on an event of coarse fields; it bounds
the part on the good event and leaves the complement as a term, with no bound of it.

A second model of the same tower has been in the library since root 566 (`iterTrajExpect` of
`UVCurvedFibreAndCoarseCumulant4D`, a flat trajectory measure); no statement here relates
`iterTowerExpect4D` to it. Both are tied to `iterStapledBoltzmann4D`.
-/

set_option autoImplicit false

namespace Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D
open Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D

noncomputable section

/-!
## Section 1 (`MIST1`): Recursive `(r + 1)`-Scale Trajectory Space `ScaleTower4D`, Cast-Free
   Intermediate Effective Weights `towerLevelWeight`, and Exact `ymExpect4D` Marginal Lift
-/

/-- Recursive `(r + 1)`-level dyadic configuration space over base torus `Nc`:
    - `r = 0`: `Link4D Nc → G`
    - `r + 1`: `ScaleTower4D G Nc r × (Link4D (scaleBox4D (r + 1) Nc) → G)`. -/
abbrev ScaleTower4D (G : Type*) (Nc : Fin 4 → ℕ) (r : ℕ) : Type _ :=
  Nat.rec (motive := fun _ ↦ Type _) (Link4D Nc → G)
    (fun k ih ↦ ih × (Link4D (scaleBox4D (k + 1) Nc) → G)) r

@[reducible]
instance instTopScaleTower4D (G : Type*) [TopologicalSpace G]
    (Nc : Fin 4 → ℕ) (r : ℕ) : TopologicalSpace (ScaleTower4D G Nc r) :=
  Nat.rec (motive := fun k ↦ TopologicalSpace (ScaleTower4D G Nc k))
    Pi.topologicalSpace
    (fun k ih ↦ @instTopologicalSpaceProd (ScaleTower4D G Nc k)
      (Link4D (scaleBox4D (k + 1) Nc) → G) ih Pi.topologicalSpace) r

instance instT2ScaleTower4D (G : Type*) [TopologicalSpace G] [T2Space G] (Nc : Fin 4 → ℕ) :
    ∀ r : ℕ, T2Space (ScaleTower4D G Nc r)
  | 0 => by change @T2Space (Link4D Nc → G) Pi.topologicalSpace; infer_instance
  | r + 1 => by
      have := instT2ScaleTower4D G Nc r
      infer_instance

instance instCompactScaleTower4D (G : Type*) [TopologicalSpace G] [CompactSpace G]
    (Nc : Fin 4 → ℕ) : ∀ r : ℕ, CompactSpace (ScaleTower4D G Nc r)
  | 0 => by change @CompactSpace (Link4D Nc → G) Pi.topologicalSpace; infer_instance
  | r + 1 => by
      have := instCompactScaleTower4D G Nc r
      infer_instance

instance instSecondCountableScaleTower4D (G : Type*) [TopologicalSpace G]
    [SecondCountableTopology G] (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ r : ℕ, SecondCountableTopology (ScaleTower4D G Nc r)
  | 0 => by
      change @SecondCountableTopology (Link4D Nc → G) Pi.topologicalSpace
      infer_instance
  | r + 1 => by
      have := instSecondCountableScaleTower4D G Nc r
      infer_instance

@[reducible]
instance instMeasScaleTower4D (G : Type*) [MeasurableSpace G]
    (Nc : Fin 4 → ℕ) (r : ℕ) : MeasurableSpace (ScaleTower4D G Nc r) :=
  Nat.rec (motive := fun k ↦ MeasurableSpace (ScaleTower4D G Nc k))
    MeasurableSpace.pi
    (fun k ih ↦ @Prod.instMeasurableSpace (ScaleTower4D G Nc k)
      (Link4D (scaleBox4D (k + 1) Nc) → G) ih MeasurableSpace.pi) r

instance instBorelScaleTower4D (G : Type*) [TopologicalSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ r : ℕ, BorelSpace (ScaleTower4D G Nc r)
  | 0 => by
      change @BorelSpace (Link4D Nc → G) Pi.topologicalSpace MeasurableSpace.pi
      infer_instance
  | r + 1 => by
      have := instSecondCountableScaleTower4D G Nc r
      have := instBorelScaleTower4D G Nc r
      infer_instance

/-- Product Haar probability measure across all `r + 1` dyadic lattice levels of
    `ScaleTower4D G Nc r`. -/
def towerHaar4D (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ r : ℕ, Measure (ScaleTower4D G Nc r)
  | 0 => linkHaar4D G Nc
  | r + 1 => (towerHaar4D G Nc r).prod (linkHaar4D G (scaleBox4D (r + 1) Nc))

instance instIsProbTowerHaar4D (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ r : ℕ, IsProbabilityMeasure (towerHaar4D G Nc r)
  | 0 => linkHaar4D_isProbabilityMeasure G Nc
  | r + 1 => by
      dsimp only [towerHaar4D]
      have := instIsProbTowerHaar4D G Nc r
      have := linkHaar4D_isProbabilityMeasure G (scaleBox4D (r + 1) Nc)
      infer_instance

/-- Top (bare ultraviolet) configuration `Link4D (scaleBox4D r Nc) → G` of an `r`-step tower
    trajectory. -/
def towerTopConfig {G : Type*} {Nc : Fin 4 → ℕ} :
    ∀ r : ℕ, ScaleTower4D G Nc r → (Link4D (scaleBox4D r Nc) → G)
  | 0, V => V
  | _ + 1, p => p.2

/-- Bottom (base infrared) configuration `Link4D Nc → G` of an `r`-step tower trajectory. -/
def towerBotConfig {G : Type*} {Nc : Fin 4 → ℕ} :
    ∀ r : ℕ, ScaleTower4D G Nc r → (Link4D Nc → G)
  | 0, V => V
  | r + 1, p => towerBotConfig r p.1

theorem continuous_towerTopConfig {G : Type*} [TopologicalSpace G] {Nc : Fin 4 → ℕ} :
    ∀ r : ℕ, Continuous (towerTopConfig (G := G) (Nc := Nc) r)
  | 0 => continuous_id
  | _ + 1 => continuous_snd

theorem continuous_towerBotConfig {G : Type*} [TopologicalSpace G] {Nc : Fin 4 → ℕ} :
    ∀ r : ℕ, Continuous (towerBotConfig (G := G) (Nc := Nc) r)
  | 0 => continuous_id
  | r + 1 => (continuous_towerBotConfig r).comp continuous_fst

/-- Product of the `r` Markov transition kernels `stapledBlockKer G s (aSeq k) U_{k+1} U_k` along
    an `(r + 1)`-level configuration trajectory (`= 1` at `r = 0`). -/
def iterTowerKerProd (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ r : ℕ, ScaleTower4D G Nc r → ℝ
  | 0, _ => 1
  | r + 1, p =>
      iterTowerKerProd G s aSeq Nc r p.1 *
        stapledBlockKer G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
          s (aSeq r) p.2 (towerTopConfig r p.1)

/-- Joint unnormalized `(r + 1)`-level Boltzmann density on `ScaleTower4D G Nc r`: product of the
    `r` stapled Markov kernels times the bare UV Wilson weight `wilsonBoltzmann4D s β₀` at level
    `r`. -/
def iterTowerBoltzmann4D (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r : ℕ) (tr : ScaleTower4D G Nc r) : ℝ :=
  iterTowerKerProd G s aSeq Nc r tr * wilsonBoltzmann4D s β₀ (towerTopConfig r tr)

/-- Joint expectation on `ScaleTower4D G Nc r` under `iterTowerBoltzmann4D`. -/
def iterTowerExpect4D (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r : ℕ) (F : ScaleTower4D G Nc r → ℝ) : ℝ :=
  (∫ tr : ScaleTower4D G Nc r,
      iterTowerBoltzmann4D G s aSeq β₀ Nc r tr * F tr ∂(towerHaar4D G Nc r)) /
    (∫ tr : ScaleTower4D G Nc r,
      iterTowerBoltzmann4D G s aSeq β₀ Nc r tr ∂(towerHaar4D G Nc r))

theorem continuous_iterTowerKerProd (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ r : ℕ, Continuous (iterTowerKerProd G s aSeq Nc r)
  | 0 => continuous_const
  | r + 1 =>
      ((continuous_iterTowerKerProd G hs aSeq Nc r).comp continuous_fst).mul
        ((CovariantStapledBlockGauge4D.continuous_stapledBlockKer G
          (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc) hs (aSeq r)).comp
            (continuous_snd.prodMk ((continuous_towerTopConfig r).comp continuous_fst)))

theorem iterTowerKerProd_pos (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ (r : ℕ) (tr : ScaleTower4D G Nc r), 0 < iterTowerKerProd G s aSeq Nc r tr
  | 0, _ => zero_lt_one
  | r + 1, p =>
      mul_pos (iterTowerKerProd_pos G hs aSeq Nc r p.1)
        (stapledBlockKer_pos G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
          hs (aSeq r) p.2 (towerTopConfig r p.1))

/-- Degenerate `aSeq = fun _ ↦ 0` bed (`2026-11-28` rule): when every scale sharpness vanishes,
    `iterTowerKerProd` equals `1` identically across all `r : ℕ` and all trajectories `tr`. -/
theorem iterTowerKerProd_zero_aSeq_eq_one (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ (r : ℕ) (tr : ScaleTower4D G Nc r), iterTowerKerProd G s (fun _ ↦ 0) Nc r tr = 1
  | 0, _ => rfl
  | r + 1, p => by
      dsimp only [iterTowerKerProd]
      rw [iterTowerKerProd_zero_aSeq_eq_one G s Nc r p.1,
        stapledBlockKer_zero G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
          s p.2 (towerTopConfig r p.1),
        one_mul]

/-- Degenerate `r = 0` bed (`2026-11-28` rule): at `r = 0`, `iterTowerExpect4D` coincides
    identically with `ymExpect4D G s β₀ Nc`. -/
@[simp]
theorem iterTowerExpect4D_zero_eq_ymExpect4D (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (F : (Link4D Nc → G) → ℝ) :
    iterTowerExpect4D G s aSeq β₀ Nc 0 F = ymExpect4D G s β₀ Nc F := by
  unfold iterTowerExpect4D iterTowerBoltzmann4D ymExpect4D wilsonPartition4D
  change (∫ tr : Link4D Nc → G,
      (1 : ℝ) * wilsonBoltzmann4D s β₀ tr * F tr ∂linkHaar4D G Nc) /
    (∫ tr : Link4D Nc → G,
      (1 : ℝ) * wilsonBoltzmann4D s β₀ tr ∂linkHaar4D G Nc) = _
  simp only [one_mul]

private lemma integral_iterTowerKerProd_indicator_top (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ (r : ℕ) {S : Set (Link4D (scaleBox4D r Nc) → G)} (_hS : MeasurableSet S)
      {g : (Link4D (scaleBox4D r Nc) → G) → ℝ} (_hg : Continuous g),
      (∫ tr : ScaleTower4D G Nc r,
          iterTowerKerProd G s aSeq Nc r tr * S.indicator g (towerTopConfig r tr)
            ∂(towerHaar4D G Nc r)) =
        ∫ U : Link4D (scaleBox4D r Nc) → G,
          S.indicator g U ∂(linkHaar4D G (scaleBox4D r Nc))
  | 0, S, _, g, _ => by
      dsimp only [scaleBox4D] at S g ⊢
      change (∫ tr : Link4D Nc → G, (1 : ℝ) * S.indicator g tr ∂linkHaar4D G Nc) =
        ∫ U : Link4D Nc → G, S.indicator g U ∂linkHaar4D G Nc
      simp only [one_mul]
  | r + 1, S, hS, g, hg => by
      let P := ScaleTower4D G Nc r × (Link4D (scaleBox4D (r + 1) Nc) → G)
      let μ_r := towerHaar4D G Nc r
      let μ_u := linkHaar4D G (scaleBox4D (r + 1) Nc)
      change (∫ p : P,
          iterTowerKerProd G s aSeq Nc (r + 1) p * S.indicator g p.2
            ∂(μ_r.prod μ_u)) =
        ∫ U : Link4D (scaleBox4D (r + 1) Nc) → G, S.indicator g U ∂μ_u
      have hK_c : Continuous (fun p : P ↦ iterTowerKerProd G s aSeq Nc (r + 1) p) :=
        continuous_iterTowerKerProd G hs aSeq Nc (r + 1)
      have hprod_c : Continuous (fun p : P ↦
          iterTowerKerProd G s aSeq Nc (r + 1) p * g p.2) :=
        hK_c.mul (hg.comp continuous_snd)
      have hrew : (fun p : P ↦
            iterTowerKerProd G s aSeq Nc (r + 1) p * S.indicator g p.2) =
          (Prod.snd ⁻¹' S).indicator
            (fun p : P ↦ iterTowerKerProd G s aSeq Nc (r + 1) p * g p.2) := by
        funext p
        by_cases hp : p.2 ∈ S
        · have hp' : p ∈ (Prod.snd ⁻¹' S : Set P) := hp
          rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp']
        · have hp' : p ∉ (Prod.snd ⁻¹' S : Set P) := hp
          rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp', mul_zero]
      have hint : Integrable (fun p : P ↦
          iterTowerKerProd G s aSeq Nc (r + 1) p * S.indicator g p.2) (μ_r.prod μ_u) := by
        rw [hrew]
        exact (hprod_c.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).indicator (hS.preimage measurable_snd)
      rw [MeasureTheory.integral_prod_symm _ hint]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
      dsimp only
      have hmul_eq : (fun tr' : ScaleTower4D G Nc r ↦
            iterTowerKerProd G s aSeq Nc (r + 1) (tr', U) * S.indicator g U) =
          fun tr' ↦ (iterTowerKerProd G s aSeq Nc r tr' *
            Set.univ.indicator (fun V : Link4D (scaleBox4D r Nc) → G ↦
              stapledBlockKer G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
                s (aSeq r) U V) (towerTopConfig r tr')) * S.indicator g U := by
        funext tr'
        rw [Set.indicator_univ]
        rfl
      have hV_c : Continuous (fun V : Link4D (scaleBox4D r Nc) → G ↦
          stapledBlockKer G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
            s (aSeq r) U V) :=
        (CovariantStapledBlockGauge4D.continuous_stapledBlockKer G
          (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc) hs (aSeq r)).comp
          ((continuous_const :
            Continuous fun _ : Link4D (scaleBox4D r Nc) → G ↦ U).prodMk continuous_id)
      rw [hmul_eq, integral_mul_const,
        integral_iterTowerKerProd_indicator_top G hs aSeq Nc r MeasurableSet.univ hV_c]
      simp only [Set.indicator_univ,
        CovariantStapledBlockGauge4D.integral_stapledBlockKer G hs (aSeq r) U, one_mul]

/-- **`MIST1a` (`iterTowerBoltzmann4D_partition_eq`):**
    Exact `(r + 1)`-level tower partition preservation: integrating `iterTowerBoltzmann4D` over
    `towerHaar4D G Nc r` reproduces `wilsonPartition4D G s β₀ (scaleBox4D r Nc)` identically. -/
theorem iterTowerBoltzmann4D_partition_eq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) :
    (∫ tr : ScaleTower4D G Nc r,
        iterTowerBoltzmann4D G s aSeq β₀ Nc r tr ∂(towerHaar4D G Nc r)) =
      wilsonPartition4D G s β₀ (scaleBox4D r Nc) := by
  have h := integral_iterTowerKerProd_indicator_top G hs aSeq Nc r MeasurableSet.univ
    (continuous_wilsonBoltzmann4D G hs β₀)
  simp only [Set.indicator_univ] at h
  exact h

/-- **`MIST1b` (`iterTowerExpect4D_indicator_topConfig_eq_ymExpect4D`):**
    Exact `(r + 1)`-level tower lift of `ymExpect4D`: for every measurable bare UV event
    `S : Set (Link4D (scaleBox4D r Nc) → G)` (including `Set.univ`, small-field chart events, and
    large-field complements) and every continuous bare UV observable `F`, `iterTowerExpect4D` of
    `fun tr ↦ S.indicator F (towerTopConfig r tr)` equals
    `ymExpect4D G s β₀ (scaleBox4D r Nc) (S.indicator F)` with **zero** error. -/
theorem iterTowerExpect4D_indicator_topConfig_eq_ymExpect4D (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {S : Set (Link4D (scaleBox4D r Nc) → G)} (hS : MeasurableSet S)
    {F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hF : Continuous F) :
    iterTowerExpect4D G s aSeq β₀ Nc r (fun tr ↦ S.indicator F (towerTopConfig r tr)) =
      ymExpect4D G s β₀ (scaleBox4D r Nc) (S.indicator F) := by
  unfold iterTowerExpect4D ymExpect4D
  rw [iterTowerBoltzmann4D_partition_eq G hs aSeq β₀ Nc r]
  congr 1
  have hrew : (fun tr : ScaleTower4D G Nc r ↦
        iterTowerBoltzmann4D G s aSeq β₀ Nc r tr * S.indicator F (towerTopConfig r tr)) =
      fun tr ↦ iterTowerKerProd G s aSeq Nc r tr *
        S.indicator (fun U ↦ wilsonBoltzmann4D s β₀ U * F U) (towerTopConfig r tr) := by
    funext tr
    unfold iterTowerBoltzmann4D
    by_cases h : towerTopConfig r tr ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]; ring
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]; ring
  have hrew_u : (fun U : Link4D (scaleBox4D r Nc) → G ↦
        wilsonBoltzmann4D s β₀ U * S.indicator F U) =
      S.indicator (fun U ↦ wilsonBoltzmann4D s β₀ U * F U) := by
    funext U
    by_cases h : U ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
  rw [hrew, hrew_u]
  exact integral_iterTowerKerProd_indicator_top G hs aSeq Nc r hS
    ((continuous_wilsonBoltzmann4D G hs β₀).mul hF)

/-- Cast-free intermediate effective Boltzmann weight at scale `k` (`0 ≤ k ≤ r`) of an `r`-step
    dyadic tower, obtained by integrating out levels `k + 1 .. r` via `stepStapledWeight`. -/
def towerLevelWeight (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r k : ℕ) : (Link4D (scaleBox4D k Nc) → G) → ℝ :=
  if _hk : k < r then
    stepStapledWeight G (Nf := scaleBox4D (k + 1) Nc) (Nc := scaleBox4D k Nc)
      s (aSeq k) (towerLevelWeight G s aSeq β₀ Nc r (k + 1))
  else
    wilsonBoltzmann4D s β₀
termination_by r - k

theorem towerLevelWeight_top (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) :
    towerLevelWeight G s aSeq β₀ Nc r r = wilsonBoltzmann4D s β₀ := by
  rw [towerLevelWeight]
  simp

theorem towerLevelWeight_step (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {r k : ℕ} (hk : k < r) :
    towerLevelWeight G s aSeq β₀ Nc r k =
      stepStapledWeight G (Nf := scaleBox4D (k + 1) Nc) (Nc := scaleBox4D k Nc)
        s (aSeq k) (towerLevelWeight G s aSeq β₀ Nc r (k + 1)) := by
  conv_lhs => rw [towerLevelWeight]
  simp [hk]

theorem towerLevelWeight_props (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r k : ℕ) :
    Continuous (towerLevelWeight G s aSeq β₀ Nc r k) ∧
    (∀ V : Link4D (scaleBox4D k Nc) → G, 0 < towerLevelWeight G s aSeq β₀ Nc r k V) ∧
    (∀ (g_k : Site4D (scaleBox4D k Nc) → G) (V : Link4D (scaleBox4D k Nc) → G),
      towerLevelWeight G s aSeq β₀ Nc r k (gaugeTransform4D g_k V) =
        towerLevelWeight G s aSeq β₀ Nc r k V) := by
  by_cases hk : k < r
  · obtain ⟨hc1, hp1, hi1⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r (k + 1)
    rw [towerLevelWeight_step G s aSeq β₀ Nc hk]
    exact ⟨continuous_stepStapledWeight G hs (aSeq k) hc1,
      stepStapledWeight_pos G hs (aSeq k) hc1 hp1,
      stepStapledWeight_gauge_inv G (fun _ ↦ rfl) hs hs_conj (aSeq k) hi1⟩
  · have heq : towerLevelWeight G s aSeq β₀ Nc r k = wilsonBoltzmann4D s β₀ := by
      rw [towerLevelWeight]; simp [hk]
    rw [heq]
    exact ⟨continuous_wilsonBoltzmann4D G hs β₀,
      fun _ ↦ Real.exp_pos _,
      fun g_k V ↦ wilsonBoltzmann4D_gauge_invariant s hs_conj β₀ g_k V⟩
termination_by r - k

private lemma iterStapledWeight_towerLevelWeight_eq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (s : G → ℝ)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r k : ℕ) (hk : k ≤ r) :
    iterStapledWeight G s aSeq Nc k (towerLevelWeight G s aSeq β₀ Nc r k) =
      iterStapledBoltzmann4D G s aSeq β₀ Nc r := by
  by_cases hk_eq : k = r
  · subst hk_eq
    rw [towerLevelWeight_top G s aSeq β₀ Nc k]
    rfl
  · have hk_lt : k < r := Nat.lt_of_le_of_ne hk hk_eq
    have ih := iterStapledWeight_towerLevelWeight_eq G s aSeq β₀ Nc r (k + 1) hk_lt
    dsimp only [iterStapledWeight] at ih
    rw [← towerLevelWeight_step G s aSeq β₀ Nc hk_lt] at ih
    exact ih
termination_by r - k

/-- **`MIST1c` (`towerLevelWeight_zero_eq_iterStapledBoltzmann4D`):**
    Exact weld between `towerLevelWeight` and `iterStapledBoltzmann4D`:
    at `k = 0`, `towerLevelWeight G s aSeq β₀ Nc r 0` equals
    `iterStapledBoltzmann4D G s aSeq β₀ Nc r` identically across all `r : ℕ`. -/
theorem towerLevelWeight_zero_eq_iterStapledBoltzmann4D (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) :
    towerLevelWeight G s aSeq β₀ Nc r 0 = iterStapledBoltzmann4D G s aSeq β₀ Nc r :=
  iterStapledWeight_towerLevelWeight_eq G s aSeq β₀ Nc r 0 (Nat.zero_le r)

/-- Generalized single-step conditional fluctuation expectation for an arbitrary positive
    effective fine weight `W_eff : (Link4D Nf → G) → ℝ`. -/
def weightCondFluctExpect (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a : ℝ) (W_eff F : (Link4D Nf → G) → ℝ) (V : Link4D Nc → G) : ℝ :=
  stepStapledWeight G (Nf := Nf) (Nc := Nc) s a (fun U ↦ W_eff U * F U) V /
    stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W_eff V

/-- Exact coincidence of `weightCondFluctExpect` at `W_eff = wilsonBoltzmann4D s β` (in particular
    at the top UV step `k = r - 1` where `towerLevelWeight ... r r = wilsonBoltzmann4D s β₀`)
    with `CovariantStapledBlockGauge4D.condFluctExpect`. -/
theorem weightCondFluctExpect_wilsonBoltzmann_eq_condFluctExpect (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a β : ℝ) (F : (Link4D Nf → G) → ℝ) (V : Link4D Nc → G) :
    weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β) F V =
      condFluctExpect G (Nf := Nf) (Nc := Nc) s a β F V := by
  unfold weightCondFluctExpect condFluctExpect stepStapledWeight coarseBoltzmann4D
  simp only [mul_assoc]

/-!
## Section 2 (`MIST2`): `carrierOnto` Quotient Compatibility Across `r` Scales and Generalized
   Effective-Weight Chart Pullback Onto `boxProbExpect`
-/

/-- **`MIST2a` (`stepStapledWeight_carrierOnto_eq`, `iterStapledBoltzmann4D_carrierOnto_eq`,
   `towerLevelWeight_carrierOnto_eq`):**
   Across every compact connected simple Lie group `(G, L)` (allowing arbitrary center `Z(G)`) and
   every dyadic step count, `stepStapledWeight`, `iterStapledBoltzmann4D`, and `towerLevelWeight`
   factor **exactly** through `carrierOnto L : G →* carrierRange L`. -/
theorem stepStapledWeight_carrierOnto_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (a : ℝ) {W_H : (Link4D Nf → carrierRange L) → ℝ} (hW_H : Continuous W_H)
    (V : Link4D Nc → G) :
    stepStapledWeight G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
        (fun U ↦ W_H (fun e ↦ carrierOnto L (U e))) V =
      stepStapledWeight (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a W_H
        (fun ℓ ↦ carrierOnto L (V ℓ)) := by
  let H := carrierRange L
  let φ_f : (Link4D Nf → G) → (Link4D Nf → H) := fun U e ↦ carrierOnto L (U e)
  have hφ_c : Continuous φ_f :=
    continuous_pi fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e)
  have hφ_mp : MeasurePreserving φ_f (linkHaar4D G Nf) (linkHaar4D H Nf) := by
    unfold linkHaar4D
    exact MeasureTheory.measurePreserving_pi _ _ fun _ ↦
      ⟨(continuous_carrierOnto L).measurable, probHaar_map_carrierOnto L⟩
  unfold stepStapledWeight
  have hcongr : (fun U : Link4D Nf → G ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U V * W_H (φ_f U)) =
      fun U ↦ stapledBlockKer H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a (φ_f U)
        (fun ℓ ↦ carrierOnto L (V ℓ)) * W_H (φ_f U) := by
    funext U
    rw [stapledBlockKer_carrierOnto_eq L a U V]
  rw [hcongr]
  have hint_c : Continuous (fun U_H : Link4D Nf → H ↦
      stapledBlockKer H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U_H
        (fun ℓ ↦ carrierOnto L (V ℓ)) * W_H U_H) :=
    (CovariantStapledBlockGauge4D.continuous_stapledBlockKer_left H (Nf := Nf) (Nc := Nc)
      (continuous_matrixPlaq L) a _).mul hW_H
  have hsm : AEStronglyMeasurable
      (fun U_H : Link4D Nf → H ↦
        stapledBlockKer H (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U_H
          (fun ℓ ↦ carrierOnto L (V ℓ)) * W_H U_H)
      (Measure.map φ_f (linkHaar4D G Nf)) := by
    rw [hφ_mp.map_eq]
    exact hint_c.aestronglyMeasurable
  have hmap := integral_map hφ_c.measurable.aemeasurable hsm
  rw [hφ_mp.map_eq] at hmap
  exact hmap.symm

private lemma iterStapledWeight_carrierOnto_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ (m : ℕ) {W_H : (Link4D (scaleBox4D m Nc) → carrierRange L) → ℝ},
      Continuous W_H →
      ∀ V : Link4D Nc → G,
        iterStapledWeight G L.carrier.wilsonPlaq aSeq Nc m
            (fun U ↦ W_H (fun e ↦ carrierOnto L (U e))) V =
          iterStapledWeight (carrierRange L) (matrixPlaq L) aSeq Nc m W_H
            (fun ℓ ↦ carrierOnto L (V ℓ))
  | 0, _, _, _ => rfl
  | m + 1, W_H, hW_H, V => by
      unfold iterStapledWeight
      have hstep : stepStapledWeight G (Nf := scaleBox4D (m + 1) Nc) (Nc := scaleBox4D m Nc)
            L.carrier.wilsonPlaq (aSeq m) (fun U ↦ W_H (fun e ↦ carrierOnto L (U e))) =
          fun V_m ↦ stepStapledWeight (carrierRange L) (Nf := scaleBox4D (m + 1) Nc)
            (Nc := scaleBox4D m Nc) (matrixPlaq L) (aSeq m) W_H
              (fun ℓ ↦ carrierOnto L (V_m ℓ)) :=
        funext (stepStapledWeight_carrierOnto_eq L (aSeq m) hW_H)
      rw [hstep]
      exact iterStapledWeight_carrierOnto_eq L aSeq Nc m
        (continuous_stepStapledWeight (carrierRange L) (continuous_matrixPlaq L) (aSeq m) hW_H) V

private lemma wilsonBoltzmann4D_carrierOnto_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] (β₀ : ℝ) (U : Link4D Nf → G) :
    wilsonBoltzmann4D L.carrier.wilsonPlaq β₀ U =
      wilsonBoltzmann4D (matrixPlaq L) β₀ (fun e ↦ carrierOnto L (U e)) := by
  unfold wilsonBoltzmann4D wilsonAction4D
  congr 2
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  unfold plaquetteHolonomy4D
  dsimp only
  have h : carrierOnto L (U (p.1, p.2.1.1) * U (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
      (U (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹ * (U (p.1, p.2.1.2))⁻¹) =
      carrierOnto L (U (p.1, p.2.1.1)) * carrierOnto L (U (shiftSite4D p.1 p.2.1.1, p.2.1.2)) *
        (carrierOnto L (U (shiftSite4D p.1 p.2.1.2, p.2.1.1)))⁻¹ *
        (carrierOnto L (U (p.1, p.2.1.2)))⁻¹ := by
    simp only [map_mul, map_inv]
  rw [← h]
  rfl

theorem iterStapledBoltzmann4D_carrierOnto_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (m : ℕ) (V : Link4D Nc → G) :
    iterStapledBoltzmann4D G L.carrier.wilsonPlaq aSeq β₀ Nc m V =
      iterStapledBoltzmann4D (carrierRange L) (matrixPlaq L) aSeq β₀ Nc m
        (fun ℓ ↦ carrierOnto L (V ℓ)) := by
  unfold iterStapledBoltzmann4D
  have hwb : wilsonBoltzmann4D (N := scaleBox4D m Nc) L.carrier.wilsonPlaq β₀ =
      fun U ↦ wilsonBoltzmann4D (matrixPlaq L) β₀ (fun e ↦ carrierOnto L (U e)) :=
    funext (wilsonBoltzmann4D_carrierOnto_eq L β₀)
  rw [hwb]
  exact iterStapledWeight_carrierOnto_eq L aSeq Nc m
    (continuous_wilsonBoltzmann4D (carrierRange L) (continuous_matrixPlaq L) β₀) V

theorem towerLevelWeight_carrierOnto_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r k : ℕ) (V : Link4D (scaleBox4D k Nc) → G) :
    towerLevelWeight G L.carrier.wilsonPlaq aSeq β₀ Nc r k V =
      towerLevelWeight (carrierRange L) (matrixPlaq L) aSeq β₀ Nc r k
        (fun ℓ ↦ carrierOnto L (V ℓ)) := by
  by_cases hk : k < r
  · have ih : towerLevelWeight G L.carrier.wilsonPlaq aSeq β₀ Nc r (k + 1) =
        fun U ↦ towerLevelWeight (carrierRange L) (matrixPlaq L) aSeq β₀ Nc r (k + 1)
          (fun e ↦ carrierOnto L (U e)) :=
      funext (towerLevelWeight_carrierOnto_eq L aSeq β₀ Nc r (k + 1))
    have hc_H := (towerLevelWeight_props (carrierRange L) (continuous_matrixPlaq L)
      (fun h u ↦ by
        change (Matrix.trace ((h * u * h⁻¹).1.1)).re = (Matrix.trace u.1.1).re
        have hm : (h * u * h⁻¹).1.1 = (h.1.1 * u.1.1) * ((h⁻¹ : carrierRange L).1.1) := rfl
        have hi : ((h⁻¹ : carrierRange L).1.1) * h.1.1 = 1 :=
          congrArg (fun q : carrierRange L ↦ q.1.1) (inv_mul_cancel h)
        rw [hm, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hi, Matrix.one_mul])
      aSeq β₀ Nc r (k + 1)).1
    rw [towerLevelWeight_step G L.carrier.wilsonPlaq aSeq β₀ Nc hk,
      towerLevelWeight_step (carrierRange L) (matrixPlaq L) aSeq β₀ Nc hk, ih]
    exact stepStapledWeight_carrierOnto_eq L (aSeq k) hc_H V
  · have h1 : towerLevelWeight G L.carrier.wilsonPlaq aSeq β₀ Nc r k =
        wilsonBoltzmann4D L.carrier.wilsonPlaq β₀ := by
      rw [towerLevelWeight]; simp [hk]
    have h2 : towerLevelWeight (carrierRange L) (matrixPlaq L) aSeq β₀ Nc r k =
        wilsonBoltzmann4D (matrixPlaq L) β₀ := by
      rw [towerLevelWeight]; simp [hk]
    rw [h1, h2]
    exact wilsonBoltzmann4D_carrierOnto_eq L β₀ V
termination_by r - k

/-- Generalized effective-weight single-block-step chart negative log-density on `[-r_sf, r_sf]^D`
    for any positive effective weight `W_eff_H : (Link4D Nf → carrierRange L) → ℝ`. -/
def effStapledChartNegLogDensity
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (a : ℝ) (W_eff_H : (Link4D Nf → carrierRange L) → ℝ)
    (W_bg : NonTreeLink4D Nc Nf → G) (V : Link4D Nc → G)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) : ℝ :=
  (-Real.log (W_eff_H (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W_bg) x))) +
    stapledChartNegLogDensity L Nc Nf a 0 W_bg V x

/-- Exact coincidence bed (`2026-11-28` rule): when `W_eff_H = wilsonBoltzmann4D (matrixPlaq L) β`
    (the top UV step `k = r - 1`), `effStapledChartNegLogDensity` equals Module 20/21's
    `stapledChartNegLogDensity L Nc Nf a β W_bg V` identically at every `x ∈ ℝ^D`. -/
theorem effStapledChartNegLogDensity_wilson_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (a β : ℝ) (W_bg : NonTreeLink4D Nc Nf → G) (V : Link4D Nc → G)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    effStapledChartNegLogDensity L Nc Nf a (wilsonBoltzmann4D (matrixPlaq L) β) W_bg V x =
      stapledChartNegLogDensity L Nc Nf a β W_bg V x := by
  unfold effStapledChartNegLogDensity stapledChartNegLogDensity wilsonBoltzmann4D wilsonAction4D
  simp only [Real.log_exp, zero_mul, neg_zero]
  ring

private lemma cont_boxIterIntegral_param (m : ℕ) (a b : ℝ) :
    ∀ {P : Type*} [TopologicalSpace P] {h : P → (Fin m → ℝ) → ℝ},
      Continuous (Function.uncurry h) →
      Continuous (fun p : P ↦ boxIterIntegral m a b (h p)) := by
  induction m with
  | zero =>
      intro P _ h hh
      dsimp only [boxIterIntegral]
      exact hh.comp (Continuous.prodMk continuous_id continuous_const)
  | succ d ih =>
      intro P _ h hh
      dsimp only [boxIterIntegral]
      have hnext : Continuous (Function.uncurry
          (fun (q : P × ℝ) (xs : Fin d → ℝ) ↦ h q.1 (Fin.cons q.2 xs))) := by
        refine hh.comp (Continuous.prodMk (continuous_fst.comp continuous_fst) ?_)
        refine continuous_pi fun idx ↦ Fin.cases ?_ (fun j ↦ ?_) idx
        · exact continuous_snd.comp continuous_fst
        · exact (continuous_apply j).comp continuous_snd
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (ih hnext) a b

private lemma boxIterIntegral_pos_of_pos :
    ∀ (n : ℕ) {a b : ℝ}, a < b →
      ∀ {f : (Fin n → ℝ) → ℝ}, Continuous f → (∀ x, 0 < f x) →
        0 < boxIterIntegral n a b f
  | 0, _, _, _, _, _, hf_pos => hf_pos Fin.elim0
  | n + 1, a, b, hab, f, hf_c, hf_pos => by
      dsimp only [boxIterIntegral]
      let g : ℝ → ℝ := fun t ↦ boxIterIntegral n a b (fun xs ↦ f (Fin.cons t xs))
      have hg_pos : ∀ t : ℝ, 0 < g t := fun t ↦ by
        have hc_t : Continuous (fun xs : Fin n → ℝ ↦ f (Fin.cons t xs)) :=
          hf_c.comp (continuous_pi fun idx ↦
            Fin.cases continuous_const (fun j ↦ continuous_apply j) idx)
        exact boxIterIntegral_pos_of_pos n hab hc_t (fun xs ↦ hf_pos (Fin.cons t xs))
      have hg_c : Continuous g := by
        have h_unc : Continuous
            (Function.uncurry (fun (t : ℝ) (xs : Fin n → ℝ) ↦ f (Fin.cons t xs))) := by
          refine hf_c.comp (continuous_pi fun idx ↦ ?_)
          refine Fin.cases ?_ (fun j ↦ ?_) idx
          · exact continuous_fst
          · exact (continuous_apply j).comp continuous_snd
        exact cont_boxIterIntegral_param n a b h_unc
      have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab.le
      obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMinOn hne hg_c.continuousOn
      have hmin_le : ∀ t ∈ Set.Icc a b, g t₀ ≤ g t := fun t ht ↦ ht₀ ht
      rw [intervalIntegral.integral_of_le hab.le]
      have hint_g : IntegrableOn g (Set.Ioc a b) volume :=
        (hg_c.intervalIntegrable a b).1
      have hle_int : ∫ _t in Set.Ioc a b, g t₀ ≤ ∫ t in Set.Ioc a b, g t :=
        setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hint_g
          measurableSet_Ioc (fun t ht ↦ hmin_le t (Set.Ioc_subset_Icc_self ht))
      have hconst_pos : 0 < ∫ _t in Set.Ioc a b, g t₀ := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), smul_eq_mul]
        exact mul_pos (sub_pos.mpr hab) (hg_pos t₀)
      exact lt_of_lt_of_le hconst_pos hle_int

/-- **`MIST2b` (`weightCondFluctExpect_chartEvent_eq_boxProbExpect`):**
    Exact generalized effective-weight conditional chart pullback (valid at **every** intermediate
    RG scale `0 ≤ k < r` via `W_eff_H = towerLevelWeight (carrierRange L) (matrixPlaq L) ...`):
    for every continuous, strictly positive, intra-block-gauge-invariant
    `W_eff_H : (Link4D Nf → carrierRange L) → ℝ`, `weightCondFluctExpect` on
    `nonTreeChartEvent4D L hNf W_bg r_sf` factors **with zero approximation error** as
    `P_eff(G_chart | V) * boxProbExpect D (-r_sf) r_sf
    (effStapledChartNegLogDensity L Nc Nf a W_eff_H W_bg V) (...)` with `0 < P_eff ≤ 1`. -/
theorem weightCondFluctExpect_chartEvent_eq_boxProbExpect
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (a : ℝ) (W_bg : NonTreeLink4D Nc Nf → G)
    {W_eff_H : (Link4D Nf → carrierRange L) → ℝ}
    (hWeff_c : Continuous W_eff_H) (hWeff_pos : ∀ U_H, 0 < W_eff_H U_H)
    (hWeff_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G,
        W_eff_H (fun e ↦ carrierOnto L (gaugeTransform4D g U e)) =
          W_eff_H (fun e ↦ carrierOnto L (U e)))
    {r_sf : ℝ} (hr_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L)) :
    let G_chart := nonTreeChartEvent4D L hNf W_bg r_sf
    let D := blockFibreDim L Nc Nf
    let V_bg := nonTreeBgToGroupField L W_bg
    let W_eff : (Link4D Nf → G) → ℝ := fun U ↦ W_eff_H (fun e ↦ carrierOnto L (U e))
    (∀ V : Link4D Nc → G,
      Continuous (effStapledChartNegLogDensity L Nc Nf a W_eff_H W_bg V)) ∧
    (∀ V : Link4D Nc → G,
      0 < weightCondFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a W_eff
          (G_chart.indicator fun _ ↦ (1 : ℝ)) V ∧
        weightCondFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a W_eff
          (G_chart.indicator fun _ ↦ (1 : ℝ)) V ≤ 1) ∧
    (∀ {F_H : (Link4D Nf → carrierRange L) → ℝ},
      Continuous F_H →
      (∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
        ∀ U : Link4D Nf → G,
          F_H (fun e ↦ carrierOnto L (gaugeTransform4D g U e)) =
            F_H (fun e ↦ carrierOnto L (U e))) →
      ∀ V : Link4D Nc → G,
        weightCondFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a W_eff
            (G_chart.indicator fun U ↦ F_H (fun e ↦ carrierOnto L (U e))) V =
          weightCondFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a W_eff
              (G_chart.indicator fun _ ↦ (1 : ℝ)) V *
            boxProbExpect D (-r_sf) r_sf
              (effStapledChartNegLogDensity L Nc Nf a W_eff_H W_bg V)
              (fun x ↦ F_H (blockFibreGroupField L Nc Nf V_bg x))) := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := blockFibreLieDim L
  let K := Fintype.card (NonTreeLink4D Nc Nf)
  let D := blockFibreDim L Nc Nf
  let V_bg := nonTreeBgToGroupField L W_bg
  let G_chart := nonTreeChartEvent4D L hNf W_bg r_sf
  let W_eff : (Link4D Nf → G) → ℝ := fun U ↦ W_eff_H (fun e ↦ carrierOnto L (U e))
  have hs_cont : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hWeff_G_c : Continuous W_eff :=
    hWeff_c.comp (continuous_pi fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e))
  obtain ⟨hG_meas, hW0_c, hP0_bds, hfact0⟩ :=
    condFluctExpect_and_ymExpect4D_chartEvent_eq_boxProbExpect L hNf a 0 W_bg hr_pos hr_lt
  have hgrp_c : Continuous (blockFibreGroupField L Nc Nf V_bg) := by
    have hslice_c : ∀ k : Fin K,
        Continuous (fun x : Fin D → ℝ ↦ WithLp.toLp 2 (coordBlockSlice x k)) :=
      fun k ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
        (continuous_pi fun _ ↦ continuous_apply _)
    refine continuous_pi fun e ↦ ?_
    unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_eq_left he]
      exact continuous_const.mul ((continuous_expEucl H hCl).comp
        (hslice_c (nonTreeIndexEquiv Nc Nf ⟨e, he⟩)))
    · simp_rw [dite_eq_right he]; exact continuous_const
  have heff_c : ∀ V : Link4D Nc → G,
      Continuous (effStapledChartNegLogDensity L Nc Nf a W_eff_H W_bg V) := fun V ↦ by
    unfold effStapledChartNegLogDensity
    exact (((hWeff_c.comp hgrp_c).log (fun x ↦ (hWeff_pos _).ne')).neg).add (hW0_c V)
  have hcb0_pos : ∀ V : Link4D Nc → G,
      0 < coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a)
        L.carrier.wilsonPlaq 0 V :=
    (coarseBoltzmann4D_stapled_laws G hs_cont a 0).2.1
  have hstep_eq_cb0 : ∀ (f : (Link4D Nf → G) → ℝ) (V : Link4D Nc → G),
      stepStapledWeight G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a f V =
        coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a)
            L.carrier.wilsonPlaq 0 V *
          condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a 0 f V := fun f V ↦ by
    unfold condFluctExpect
    rw [mul_div_cancel₀ _ (hcb0_pos V).ne']
    unfold stepStapledWeight
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    dsimp only
    have hw0 : wilsonBoltzmann4D L.carrier.wilsonPlaq 0 U = 1 := by
      unfold wilsonBoltzmann4D wilsonAction4D; simp
    rw [hw0, mul_one]
  have hlt : -r_sf < r_sf := by linarith
  have hexp_eff : ∀ (V : Link4D Nc → G) (x : Fin D → ℝ),
      Real.exp (-effStapledChartNegLogDensity L Nc Nf a W_eff_H W_bg V x) =
        Real.exp (-stapledChartNegLogDensity L Nc Nf a 0 W_bg V x) *
          W_eff_H (blockFibreGroupField L Nc Nf V_bg x) := fun V x ↦ by
    unfold effStapledChartNegLogDensity
    have halg : -((-Real.log (W_eff_H (blockFibreGroupField L Nc Nf V_bg x))) +
        stapledChartNegLogDensity L Nc Nf a 0 W_bg V x) =
        (-stapledChartNegLogDensity L Nc Nf a 0 W_bg V x) +
          Real.log (W_eff_H (blockFibreGroupField L Nc Nf V_bg x)) := by ring
    rw [halg, Real.exp_add, Real.exp_log (hWeff_pos _)]
  have hnum_id : ∀ {F_H : (Link4D Nf → H) → ℝ}, Continuous F_H →
      (∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
        ∀ U : Link4D Nf → G,
          F_H (fun e ↦ carrierOnto L (gaugeTransform4D g U e)) =
            F_H (fun e ↦ carrierOnto L (U e))) →
      ∀ V : Link4D Nc → G,
        stepStapledWeight G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
            (fun U ↦ W_eff U *
              G_chart.indicator (fun U' ↦ F_H (fun e ↦ carrierOnto L (U' e))) U) V =
          coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a)
              L.carrier.wilsonPlaq 0 V *
            condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a 0
              (G_chart.indicator fun _ ↦ (1 : ℝ)) V *
            (boxIterIntegral D (-r_sf) r_sf
                (fun x ↦ F_H (blockFibreGroupField L Nc Nf V_bg x) *
                  Real.exp (-effStapledChartNegLogDensity L Nc Nf a W_eff_H W_bg V x)) /
              boxIterIntegral D (-r_sf) r_sf
                (fun x ↦ Real.exp (-stapledChartNegLogDensity L Nc Nf a 0 W_bg V x))) :=
    fun {F_H} hFH_c hFH_inv V ↦ by
      have hind_eq : (fun U : Link4D Nf → G ↦ W_eff U *
            G_chart.indicator (fun U' ↦ F_H (fun e ↦ carrierOnto L (U' e))) U) =
          G_chart.indicator
            (fun U ↦ (W_eff_H * F_H) (fun e ↦ carrierOnto L (U e))) := by
        funext U
        by_cases h : U ∈ G_chart
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]; rfl
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
      rw [hind_eq, hstep_eq_cb0]
      have hwf_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
          ∀ U : Link4D Nf → G,
            (W_eff_H * F_H) (fun e ↦ carrierOnto L (gaugeTransform4D g U e)) =
              (W_eff_H * F_H) (fun e ↦ carrierOnto L (U e)) := fun g hg U ↦ by
        change W_eff_H _ * F_H _ = W_eff_H _ * F_H _
        rw [hWeff_inv g hg U, hFH_inv g hg U]
      rw [(hfact0 (hWeff_c.mul hFH_c) hwf_inv).1 V]
      unfold boxProbExpect
      have hint_eq : (fun x : Fin D → ℝ ↦
            (fun x' ↦ (W_eff_H * F_H) (blockFibreGroupField L Nc Nf V_bg x')) x *
              Real.exp (-stapledChartNegLogDensity L Nc Nf a 0 W_bg V x)) =
          fun x ↦ F_H (blockFibreGroupField L Nc Nf V_bg x) *
            Real.exp (-effStapledChartNegLogDensity L Nc Nf a W_eff_H W_bg V x) := by
        funext x
        change (W_eff_H (blockFibreGroupField L Nc Nf V_bg x) *
            F_H (blockFibreGroupField L Nc Nf V_bg x)) *
          Real.exp (-stapledChartNegLogDensity L Nc Nf a 0 W_bg V x) = _
        rw [hexp_eff V x]; ring
      rw [hint_eq, ← mul_assoc]
  have hPeff_bds : ∀ V : Link4D Nc → G,
      0 < weightCondFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a W_eff
          (G_chart.indicator fun _ ↦ (1 : ℝ)) V ∧
        weightCondFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a W_eff
          (G_chart.indicator fun _ ↦ (1 : ℝ)) V ≤ 1 := fun V ↦ by
    have hden_pos : 0 < stepStapledWeight G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
        W_eff V :=
      stepStapledWeight_pos G hs_cont a hWeff_G_c (fun _ ↦ hWeff_pos _) V
    have hnum1 := hnum_id (F_H := fun _ ↦ (1 : ℝ)) continuous_const (fun _ _ _ ↦ rfl) V
    simp only [one_mul] at hnum1
    have hZ0_pos : 0 < boxIterIntegral D (-r_sf) r_sf
        (fun x ↦ Real.exp (-stapledChartNegLogDensity L Nc Nf a 0 W_bg V x)) :=
      boxIterIntegral_pos_of_pos D hlt (Real.continuous_exp.comp (hW0_c V).neg)
        (fun _ ↦ Real.exp_pos _)
    have hZeff_pos : 0 < boxIterIntegral D (-r_sf) r_sf
        (fun x ↦ Real.exp (-effStapledChartNegLogDensity L Nc Nf a W_eff_H W_bg V x)) :=
      boxIterIntegral_pos_of_pos D hlt (Real.continuous_exp.comp (heff_c V).neg)
        (fun _ ↦ Real.exp_pos _)
    have hnum_pos : 0 < stepStapledWeight G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
        (fun U ↦ W_eff U * G_chart.indicator (fun _ ↦ (1 : ℝ)) U) V := by
      rw [hnum1]
      exact mul_pos (mul_pos (hcb0_pos V) (hP0_bds V).1) (div_pos hZeff_pos hZ0_pos)
    have hnum_le_den : stepStapledWeight G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a
          (fun U ↦ W_eff U * G_chart.indicator (fun _ ↦ (1 : ℝ)) U) V ≤
        stepStapledWeight G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a W_eff V := by
      unfold stepStapledWeight
      have hcK := CovariantStapledBlockGauge4D.continuous_stapledBlockKer_left G
        (Nf := Nf) (Nc := Nc) hs_cont a V
      have hind_int : Integrable
          (fun U : Link4D Nf → G ↦
            stapledBlockKer G L.carrier.wilsonPlaq a U V *
              (W_eff U * G_chart.indicator (fun _ ↦ (1 : ℝ)) U))
          (linkHaar4D G Nf) := by
        have heq : (fun U : Link4D Nf → G ↦
              stapledBlockKer G L.carrier.wilsonPlaq a U V *
                (W_eff U * G_chart.indicator (fun _ ↦ (1 : ℝ)) U)) =
            G_chart.indicator
              (fun U ↦ stapledBlockKer G L.carrier.wilsonPlaq a U V * W_eff U) := by
          funext U
          by_cases h : U ∈ G_chart
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
          · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero, mul_zero]
        rw [heq]
        exact ((hcK.mul hWeff_G_c).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).indicator hG_meas
      have hfull_int : Integrable
          (fun U : Link4D Nf → G ↦ stapledBlockKer G L.carrier.wilsonPlaq a U V * W_eff U)
          (linkHaar4D G Nf) :=
        (hcK.mul hWeff_G_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      refine integral_mono hind_int hfull_int fun U ↦ ?_
      have hK_nn := (stapledBlockKer_pos G hs_cont a U V).le
      have hW_nn := (hWeff_pos (fun e ↦ carrierOnto L (U e))).le
      have hi_le : G_chart.indicator (fun _ ↦ (1 : ℝ)) U ≤ 1 := by
        by_cases h : U ∈ G_chart
        · rw [Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h]; exact zero_le_one
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hW_nn hi_le) hK_nn
    unfold weightCondFluctExpect
    exact ⟨div_pos hnum_pos hden_pos, (div_le_one hden_pos).mpr hnum_le_den⟩
  refine ⟨heff_c, hPeff_bds, fun {F_H} hFH_c hFH_inv V ↦ ?_⟩
  unfold weightCondFluctExpect boxProbExpect
  have hden_ne : stepStapledWeight G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a W_eff V ≠ 0 :=
    (stepStapledWeight_pos G hs_cont a hWeff_G_c (fun _ ↦ hWeff_pos _) V).ne'
  have hZ0_ne : boxIterIntegral D (-r_sf) r_sf
      (fun x ↦ Real.exp (-stapledChartNegLogDensity L Nc Nf a 0 W_bg V x)) ≠ 0 :=
    (boxIterIntegral_pos_of_pos D hlt (Real.continuous_exp.comp (hW0_c V).neg)
      (fun _ ↦ Real.exp_pos _)).ne'
  have hZeff_ne : boxIterIntegral D (-r_sf) r_sf
      (fun x ↦ Real.exp (-effStapledChartNegLogDensity L Nc Nf a W_eff_H W_bg V x)) ≠ 0 :=
    (boxIterIntegral_pos_of_pos D hlt (Real.continuous_exp.comp (heff_c V).neg)
      (fun _ ↦ Real.exp_pos _)).ne'
  have hnumF := hnum_id hFH_c hFH_inv V
  have hnum1 := hnum_id (F_H := fun _ ↦ (1 : ℝ)) continuous_const (fun _ _ _ ↦ rfl) V
  simp only [one_mul] at hnum1
  dsimp only [D, V_bg] at hZeff_ne hnumF hnum1 ⊢
  rw [hnumF, hnum1]
  have halg : ∀ (c a z0 ze d : ℝ), ze ≠ 0 →
      (c * (a / z0)) / d = ((c * (ze / z0)) / d) * (a / ze) := fun c a z0 ze d hze ↦ by
    rw [div_mul_div_comm,
      show (c * (ze / z0)) * a = (c * (a / z0)) * ze by ring,
      mul_div_mul_right _ _ hze]
  exact halg _ _ _ _ _ hZeff_ne

/-!
## Section 3 (`MIST3`): `r`-Step Adapted Sub-Gaussian MGF Composition, `ymExpect4D` Small/Large
   Field Isolation, `16⁻ᵏ` Physical-Tent Variance Sum, and `r = 1` Curved Toron Weld
-/

/-- Cumulative adapted `k`-scale good event on `ScaleTower4D G Nc k`:
    - `k = 0`: `Set.univ`
    - `k + 1`: `{ p | p.1 ∈ towerAllGoodEvent E_step k ∧ p ∈ E_step k }`. -/
def towerAllGoodEvent {G : Type*} {Nc : Fin 4 → ℕ}
    (E_step : ∀ j : ℕ, Set (ScaleTower4D G Nc (j + 1))) :
    ∀ k : ℕ, Set (ScaleTower4D G Nc k)
  | 0 => Set.univ
  | k + 1 => (Prod.fst ⁻¹' towerAllGoodEvent E_step k) ∩ E_step k

theorem measurableSet_towerAllGoodEvent {G : Type*} [MeasurableSpace G] {Nc : Fin 4 → ℕ}
    {E_step : ∀ j : ℕ, Set (ScaleTower4D G Nc (j + 1))} {r : ℕ}
    (hE : ∀ j < r, MeasurableSet (E_step j)) :
    ∀ k ≤ r, MeasurableSet (towerAllGoodEvent E_step k)
  | 0, _ => MeasurableSet.univ
  | k + 1, hk =>
      ((measurableSet_towerAllGoodEvent hE k (Nat.le_of_succ_le hk)).preimage
        measurable_fst).inter (hE k (Nat.lt_of_succ_le hk))

/-- **`MIST3a` (`iterTowerExpect4D_adapted_subgaussian_mgf_composition`):**
    Exact `r`-step adapted conditional sub-Gaussian MGF composition across `ScaleTower4D G Nc r`:
    for any adapted continuous observable family `X k : ScaleTower4D G Nc k → ℝ` (`k ≤ r`),
    any adapted measurable step events `E_step k : Set (ScaleTower4D G Nc (k + 1))` (`k < r`),
    and any variance schedule `σ_sq : ℕ → ℝ`, if at every scale `k < r` and every good prefix
    `tr_k ∈ towerAllGoodEvent E_step k` the one-step conditional MGF under
    `weightCondFluctExpect G s (aSeq k) (towerLevelWeight G s aSeq β₀ Nc r (k + 1))` on the fibre
    `{ U | (tr_k, U) ∈ E_step k }` is bounded by `exp((σ_sq k / 2) * t ^ 2)`, then across all `r`
    scales simultaneously:
    `iterTowerExpect4D G s aSeq β₀ Nc r ((towerAllGoodEvent E_step r).indicator fun tr ↦
      exp(t * (X r tr - X 0 (towerBotConfig r tr)))) ≤
      exp(((∑ k ∈ Finset.range r, σ_sq k) / 2) * t ^ 2)`. -/
theorem iterTowerExpect4D_adapted_subgaussian_mgf_composition
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (X : ∀ k : ℕ, ScaleTower4D G Nc k → ℝ)
    (E_step : ∀ k : ℕ, Set (ScaleTower4D G Nc (k + 1)))
    (σ_sq : ℕ → ℝ) (t : ℝ)
    (hX_cont : ∀ k ≤ r, Continuous (X k))
    (hE_meas : ∀ k < r, MeasurableSet (E_step k))
    (hstep_mgf : ∀ k (_hk : k < r) (tr_k : ScaleTower4D G Nc k),
      tr_k ∈ towerAllGoodEvent E_step k →
      weightCondFluctExpect G (Nf := scaleBox4D (k + 1) Nc) (Nc := scaleBox4D k Nc)
        s (aSeq k) (towerLevelWeight G s aSeq β₀ Nc r (k + 1))
        ({ U : Link4D (scaleBox4D (k + 1) Nc) → G | (tr_k, U) ∈ E_step k }.indicator
          fun U ↦ Real.exp (t * (X (k + 1) (tr_k, U) - X k tr_k)))
        (towerTopConfig k tr_k) ≤ Real.exp ((σ_sq k / 2) * t ^ 2)) :
    iterTowerExpect4D G s aSeq β₀ Nc r
        ((towerAllGoodEvent E_step r).indicator fun tr ↦
          Real.exp (t * (X r tr - X 0 (towerBotConfig r tr)))) ≤
      Real.exp (((∑ k ∈ Finset.range r, σ_sq k) / 2) * t ^ 2) := by
  have hind_bound : ∀ k ≤ r,
      (∫ tr_k : ScaleTower4D G Nc k,
          iterTowerKerProd G s aSeq Nc k tr_k *
            towerLevelWeight G s aSeq β₀ Nc r k (towerTopConfig k tr_k) *
            (towerAllGoodEvent E_step k).indicator
              (fun tr' ↦ Real.exp (t * (X k tr' - X 0 (towerBotConfig k tr')))) tr_k
            ∂(towerHaar4D G Nc k)) ≤
        Real.exp (((∑ j ∈ Finset.range k, σ_sq j) / 2) * t ^ 2) *
          wilsonPartition4D G s β₀ (scaleBox4D r Nc) := by
    intro k
    induction k with
    | zero =>
        intro _
        dsimp only [towerHaar4D, iterTowerKerProd,
          towerTopConfig, towerBotConfig, towerAllGoodEvent]
        simp only [Finset.range_zero, Finset.sum_empty, zero_div, zero_mul, Real.exp_zero,
          one_mul, Set.indicator_univ, sub_self, mul_zero, mul_one]
        rw [towerLevelWeight_zero_eq_iterStapledBoltzmann4D G s aSeq β₀ Nc r]
        change (∫ V : Link4D Nc → G,
            iterStapledBoltzmann4D G s aSeq β₀ Nc r V ∂linkHaar4D G Nc) ≤
          wilsonPartition4D G s β₀ (scaleBox4D r Nc)
        rw [iterStapledBoltzmann4D_partition_eq G hs aSeq β₀ Nc r]
    | succ k ih =>
        intro hk1
        dsimp only [towerHaar4D]
        let P_k := ScaleTower4D G Nc k × (Link4D (scaleBox4D (k + 1) Nc) → G)
        have hk_lt : k < r := Nat.lt_of_succ_le hk1
        have hk_le : k ≤ r := Nat.le_of_lt hk_lt
        let W_k := towerLevelWeight G s aSeq β₀ Nc r k
        let W_k1 := towerLevelWeight G s aSeq β₀ Nc r (k + 1)
        obtain ⟨hWk_c, hWk_pos, _⟩ :=
          towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r k
        obtain ⟨hWk1_c, hWk1_pos, _⟩ :=
          towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r (k + 1)
        have hWk_step : W_k = stepStapledWeight G (Nf := scaleBox4D (k + 1) Nc)
            (Nc := scaleBox4D k Nc) s (aSeq k) W_k1 :=
          towerLevelWeight_step G s aSeq β₀ Nc hk_lt
        let Φ_k : ScaleTower4D G Nc k → ℝ :=
          fun tr' ↦ Real.exp (t * (X k tr' - X 0 (towerBotConfig k tr')))
        let g_k : P_k → ℝ :=
          fun p ↦ Real.exp (t * (X (k + 1) p - X k p.1))
        have hΦ_c : Continuous Φ_k :=
          Real.continuous_exp.comp
            (continuous_const.mul ((hX_cont k hk_le).sub
              ((hX_cont 0 (Nat.zero_le r)).comp (continuous_towerBotConfig k))))
        have hfull_c : Continuous (fun p : P_k ↦
            iterTowerKerProd G s aSeq Nc (k + 1) p * W_k1 (towerTopConfig (k + 1) p) *
              Real.exp (t * (X (k + 1) p - X 0 (towerBotConfig (k + 1) p)))) :=
          ((continuous_iterTowerKerProd G hs aSeq Nc (k + 1)).mul
            (hWk1_c.comp (continuous_towerTopConfig (k + 1)))).mul
            (Real.continuous_exp.comp (continuous_const.mul
              ((hX_cont (k + 1) hk1).sub
                ((hX_cont 0 (Nat.zero_le r)).comp (continuous_towerBotConfig (k + 1))))))
        have hE_all1 : MeasurableSet (towerAllGoodEvent E_step (k + 1) : Set P_k) :=
          measurableSet_towerAllGoodEvent hE_meas (k + 1) hk1
        have hE_all0 : MeasurableSet (towerAllGoodEvent E_step k) :=
          measurableSet_towerAllGoodEvent hE_meas k hk_le
        have hint_p : Integrable (fun p : P_k ↦
            iterTowerKerProd G s aSeq Nc (k + 1) p * W_k1 (towerTopConfig (k + 1) p) *
              (towerAllGoodEvent E_step (k + 1) : Set P_k).indicator
                (fun q ↦ Real.exp (t * (X (k + 1) q - X 0 (towerBotConfig (k + 1) q)))) p)
            ((towerHaar4D G Nc k).prod (linkHaar4D G (scaleBox4D (k + 1) Nc))) := by
          have heq : (fun p : P_k ↦
                iterTowerKerProd G s aSeq Nc (k + 1) p * W_k1 (towerTopConfig (k + 1) p) *
                  (towerAllGoodEvent E_step (k + 1) : Set P_k).indicator
                    (fun q ↦ Real.exp (t * (X (k + 1) q - X 0 (towerBotConfig (k + 1) q)))) p) =
              (towerAllGoodEvent E_step (k + 1) : Set P_k).indicator
                (fun p ↦ iterTowerKerProd G s aSeq Nc (k + 1) p *
                  W_k1 (towerTopConfig (k + 1) p) *
                  Real.exp (t * (X (k + 1) p - X 0 (towerBotConfig (k + 1) p)))) := by
            funext p
            by_cases hp : p ∈ (towerAllGoodEvent E_step (k + 1) : Set P_k)
            · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
            · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, mul_zero]
          rw [heq]
          exact (hfull_c.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).indicator hE_all1
        rw [MeasureTheory.integral_prod _ hint_p]
        have hslice_le : ∀ tr_k : ScaleTower4D G Nc k,
            (∫ U : Link4D (scaleBox4D (k + 1) Nc) → G,
                iterTowerKerProd G s aSeq Nc (k + 1) (tr_k, U) * W_k1 U *
                  (towerAllGoodEvent E_step (k + 1)).indicator
                    (fun q ↦ Real.exp (t * (X (k + 1) q - X 0 (towerBotConfig (k + 1) q))))
                    (tr_k, U)
                ∂(linkHaar4D G (scaleBox4D (k + 1) Nc))) ≤
              (iterTowerKerProd G s aSeq Nc k tr_k * W_k (towerTopConfig k tr_k) *
                (towerAllGoodEvent E_step k).indicator Φ_k tr_k) *
                Real.exp ((σ_sq k / 2) * t ^ 2) := fun tr_k ↦ by
          by_cases htr : tr_k ∈ towerAllGoodEvent E_step k
          · rw [Set.indicator_of_mem htr]
            let S_fib : Set (Link4D (scaleBox4D (k + 1) Nc) → G) :=
              { U | (tr_k, U) ∈ E_step k }
            have hpt : (fun U : Link4D (scaleBox4D (k + 1) Nc) → G ↦
                  iterTowerKerProd G s aSeq Nc (k + 1) (tr_k, U) * W_k1 U *
                    (towerAllGoodEvent E_step (k + 1)).indicator
                      (fun q ↦ Real.exp (t * (X (k + 1) q - X 0 (towerBotConfig (k + 1) q))))
                      (tr_k, U)) =
                fun U ↦ (iterTowerKerProd G s aSeq Nc k tr_k * Φ_k tr_k) *
                  (stapledBlockKer G (Nf := scaleBox4D (k + 1) Nc) (Nc := scaleBox4D k Nc)
                    s (aSeq k) U (towerTopConfig k tr_k) *
                    (W_k1 U * S_fib.indicator (fun U' ↦ g_k (tr_k, U')) U)) := by
              funext U
              by_cases hU : (tr_k, U) ∈ E_step k
              · have hmem : (tr_k, U) ∈ towerAllGoodEvent E_step (k + 1) := ⟨htr, hU⟩
                have hUf : U ∈ S_fib := hU
                rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hUf]
                dsimp only [iterTowerKerProd, towerBotConfig, Φ_k, g_k]
                have hexp_split : Real.exp (t * (X (k + 1) (tr_k, U) -
                    X 0 (towerBotConfig k tr_k))) =
                    Real.exp (t * (X k tr_k - X 0 (towerBotConfig k tr_k))) *
                      Real.exp (t * (X (k + 1) (tr_k, U) - X k tr_k)) := by
                  rw [← Real.exp_add]; congr 1; ring
                rw [hexp_split]; ring
              · have hnmem : (tr_k, U) ∉ towerAllGoodEvent E_step (k + 1) :=
                  fun h ↦ hU h.2
                have hnUf : U ∉ S_fib := hU
                rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hnUf]
                ring
            rw [hpt, integral_const_mul]
            have hstep_id : (∫ U : Link4D (scaleBox4D (k + 1) Nc) → G,
                  stapledBlockKer G (Nf := scaleBox4D (k + 1) Nc) (Nc := scaleBox4D k Nc)
                    s (aSeq k) U (towerTopConfig k tr_k) *
                    (W_k1 U * S_fib.indicator (fun U' ↦ g_k (tr_k, U')) U)
                  ∂(linkHaar4D G (scaleBox4D (k + 1) Nc))) =
                W_k (towerTopConfig k tr_k) *
                  weightCondFluctExpect G (Nf := scaleBox4D (k + 1) Nc)
                    (Nc := scaleBox4D k Nc) s (aSeq k) W_k1
                    (S_fib.indicator fun U' ↦ g_k (tr_k, U')) (towerTopConfig k tr_k) := by
              unfold weightCondFluctExpect
              have hden_eq : stepStapledWeight G (Nf := scaleBox4D (k + 1) Nc)
                  (Nc := scaleBox4D k Nc) s (aSeq k) W_k1 (towerTopConfig k tr_k) =
                  W_k (towerTopConfig k tr_k) := by
                rw [hWk_step]
              rw [hden_eq, mul_div_cancel₀ _ (hWk_pos (towerTopConfig k tr_k)).ne']
              rfl
            rw [hstep_id]
            have hK_pos := iterTowerKerProd_pos G hs aSeq Nc k tr_k
            have hΦ_pos : 0 < Φ_k tr_k := Real.exp_pos _
            have hW_pos := hWk_pos (towerTopConfig k tr_k)
            have hm := mul_le_mul_of_nonneg_left (hstep_mgf k hk_lt tr_k htr)
              (mul_pos (mul_pos hK_pos hΦ_pos) hW_pos).le
            linarith [hm,
              show (iterTowerKerProd G s aSeq Nc k tr_k * Φ_k tr_k) *
                  (W_k (towerTopConfig k tr_k) *
                    weightCondFluctExpect G (Nf := scaleBox4D (k + 1) Nc)
                      (Nc := scaleBox4D k Nc) s (aSeq k) W_k1
                      (S_fib.indicator fun U' ↦ g_k (tr_k, U')) (towerTopConfig k tr_k)) =
                (iterTowerKerProd G s aSeq Nc k tr_k * Φ_k tr_k *
                  W_k (towerTopConfig k tr_k)) *
                  weightCondFluctExpect G (Nf := scaleBox4D (k + 1) Nc)
                    (Nc := scaleBox4D k Nc) s (aSeq k) W_k1
                    (S_fib.indicator fun U' ↦ g_k (tr_k, U')) (towerTopConfig k tr_k) by ring,
              show (iterTowerKerProd G s aSeq Nc k tr_k * Φ_k tr_k *
                  W_k (towerTopConfig k tr_k)) * Real.exp ((σ_sq k / 2) * t ^ 2) =
                (iterTowerKerProd G s aSeq Nc k tr_k * W_k (towerTopConfig k tr_k) *
                  Φ_k tr_k) * Real.exp ((σ_sq k / 2) * t ^ 2) by ring]
          · rw [Set.indicator_of_notMem htr, mul_zero, zero_mul]
            have hzero : (fun U : Link4D (scaleBox4D (k + 1) Nc) → G ↦
                  iterTowerKerProd G s aSeq Nc (k + 1) (tr_k, U) * W_k1 U *
                    (towerAllGoodEvent E_step (k + 1)).indicator
                      (fun q ↦ Real.exp (t * (X (k + 1) q - X 0 (towerBotConfig (k + 1) q))))
                      (tr_k, U)) = fun _ ↦ 0 := by
              funext U
              have hn : (tr_k, U) ∉ towerAllGoodEvent E_step (k + 1) := fun h ↦ htr h.1
              rw [Set.indicator_of_notMem hn, mul_zero]
            rw [hzero, integral_zero]
        have hint_lhs : Integrable (fun tr_k : ScaleTower4D G Nc k ↦
            ∫ U : Link4D (scaleBox4D (k + 1) Nc) → G,
              iterTowerKerProd G s aSeq Nc (k + 1) (tr_k, U) * W_k1 U *
                (towerAllGoodEvent E_step (k + 1)).indicator
                  (fun q ↦ Real.exp (t * (X (k + 1) q - X 0 (towerBotConfig (k + 1) q))))
                  (tr_k, U)
              ∂(linkHaar4D G (scaleBox4D (k + 1) Nc)))
            (towerHaar4D G Nc k) := hint_p.integral_prod_left
        have hint_rhs : Integrable (fun tr_k : ScaleTower4D G Nc k ↦
            (iterTowerKerProd G s aSeq Nc k tr_k * W_k (towerTopConfig k tr_k) *
              (towerAllGoodEvent E_step k).indicator Φ_k tr_k) *
              Real.exp ((σ_sq k / 2) * t ^ 2))
            (towerHaar4D G Nc k) := by
          have hc_base : Continuous (fun tr_k : ScaleTower4D G Nc k ↦
              iterTowerKerProd G s aSeq Nc k tr_k * W_k (towerTopConfig k tr_k) * Φ_k tr_k) :=
            ((continuous_iterTowerKerProd G hs aSeq Nc k).mul
              (hWk_c.comp (continuous_towerTopConfig k))).mul hΦ_c
          have heq_base : (fun tr_k : ScaleTower4D G Nc k ↦
                iterTowerKerProd G s aSeq Nc k tr_k * W_k (towerTopConfig k tr_k) *
                  (towerAllGoodEvent E_step k).indicator Φ_k tr_k) =
              (towerAllGoodEvent E_step k).indicator
                (fun tr_k ↦ iterTowerKerProd G s aSeq Nc k tr_k *
                  W_k (towerTopConfig k tr_k) * Φ_k tr_k) := by
            funext tr_k
            by_cases h : tr_k ∈ towerAllGoodEvent E_step k
            · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
            · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
          have hint_b : Integrable (fun tr_k : ScaleTower4D G Nc k ↦
              iterTowerKerProd G s aSeq Nc k tr_k * W_k (towerTopConfig k tr_k) *
                (towerAllGoodEvent E_step k).indicator Φ_k tr_k)
              (towerHaar4D G Nc k) := by
            rw [heq_base]
            exact (hc_base.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).indicator hE_all0
          exact hint_b.mul_const _
        have hmono := integral_mono hint_lhs hint_rhs hslice_le
        rw [integral_mul_const] at hmono
        have hih := mul_le_mul_of_nonneg_right (ih hk_le)
          (Real.exp_pos ((σ_sq k / 2) * t ^ 2)).le
        have hsum_exp : (Real.exp (((∑ j ∈ Finset.range k, σ_sq j) / 2) * t ^ 2) *
              wilsonPartition4D G s β₀ (scaleBox4D r Nc)) *
              Real.exp ((σ_sq k / 2) * t ^ 2) =
            Real.exp (((∑ j ∈ Finset.range (k + 1), σ_sq j) / 2) * t ^ 2) *
              wilsonPartition4D G s β₀ (scaleBox4D r Nc) := by
          rw [Finset.sum_range_succ]
          have hexp_eq : Real.exp (((∑ j ∈ Finset.range k, σ_sq j + σ_sq k) / 2) * t ^ 2) =
              Real.exp (((∑ j ∈ Finset.range k, σ_sq j) / 2) * t ^ 2) *
                Real.exp ((σ_sq k / 2) * t ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp_eq]; ring
        exact hmono.trans (hih.trans_eq hsum_exp)
  have htop := hind_bound r le_rfl
  rw [towerLevelWeight_top G s aSeq β₀ Nc r] at htop
  unfold iterTowerExpect4D
  rw [iterTowerBoltzmann4D_partition_eq G hs aSeq β₀ Nc r]
  have hZ_pos : 0 < wilsonPartition4D G s β₀ (scaleBox4D r Nc) :=
    wilsonPartition4D_pos G hs β₀ (scaleBox4D r Nc)
  exact (div_le_iff₀ hZ_pos).mpr htop

/-- **`MIST3b` (`ymExpect4D_multiscale_chart_largeField_mgf_split`):**
    Exact `r`-scale `ymExpect4D` small-field / large-field MGF decomposition on `scaleBox4D r Nc`,
    cleanly isolating `HANDOFF_TO_f0b73852.md` §14 sub-step `(iv)`
    (`(towerAllGoodEvent E_step r)ᶜ`): for any continuous bare UV observable
    `X_bare : (Link4D (scaleBox4D r Nc) → G) → ℝ` and any adapted tower `X` with
    `X r tr = X_bare (towerTopConfig r tr)` and constant base `X 0 = fun _ ↦ μ_0`,
    `ymExpect4D G s β₀ (scaleBox4D r Nc) (fun U ↦ exp(t * (X_bare U - μ_0))) ≤
      exp(((∑ k ∈ Finset.range r, σ_sq k) / 2) * t ^ 2) +
      iterTowerExpect4D G s aSeq β₀ Nc r ((towerAllGoodEvent E_step r)ᶜ.indicator fun tr ↦
        exp(t * (X_bare (towerTopConfig r tr) - μ_0)))`. -/
theorem ymExpect4D_multiscale_chart_largeField_mgf_split
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {X_bare : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hXbare_c : Continuous X_bare)
    (μ_0 : ℝ) (X : ∀ k : ℕ, ScaleTower4D G Nc k → ℝ)
    (E_step : ∀ k : ℕ, Set (ScaleTower4D G Nc (k + 1)))
    (σ_sq : ℕ → ℝ) (t : ℝ)
    (hX_cont : ∀ k ≤ r, Continuous (X k))
    (hX_top : ∀ tr : ScaleTower4D G Nc r, X r tr = X_bare (towerTopConfig r tr))
    (hX_bot : ∀ V₀ : Link4D Nc → G, X 0 V₀ = μ_0)
    (hE_meas : ∀ k < r, MeasurableSet (E_step k))
    (hstep_mgf : ∀ k (_hk : k < r) (tr_k : ScaleTower4D G Nc k),
      tr_k ∈ towerAllGoodEvent E_step k →
      weightCondFluctExpect G (Nf := scaleBox4D (k + 1) Nc) (Nc := scaleBox4D k Nc)
        s (aSeq k) (towerLevelWeight G s aSeq β₀ Nc r (k + 1))
        ({ U : Link4D (scaleBox4D (k + 1) Nc) → G | (tr_k, U) ∈ E_step k }.indicator
          fun U ↦ Real.exp (t * (X (k + 1) (tr_k, U) - X k tr_k)))
        (towerTopConfig k tr_k) ≤ Real.exp ((σ_sq k / 2) * t ^ 2)) :
    ymExpect4D G s β₀ (scaleBox4D r Nc) (fun U ↦ Real.exp (t * (X_bare U - μ_0))) ≤
      Real.exp (((∑ k ∈ Finset.range r, σ_sq k) / 2) * t ^ 2) +
        iterTowerExpect4D G s aSeq β₀ Nc r
          ((towerAllGoodEvent E_step r)ᶜ.indicator fun tr ↦
            Real.exp (t * (X_bare (towerTopConfig r tr) - μ_0))) := by
  let F_bare : (Link4D (scaleBox4D r Nc) → G) → ℝ :=
    fun U ↦ Real.exp (t * (X_bare U - μ_0))
  have hFbare_c : Continuous F_bare :=
    Real.continuous_exp.comp
      ((continuous_const : Continuous fun _ ↦ t).mul
        (hXbare_c.sub (continuous_const : Continuous fun _ ↦ μ_0)))
  have hlift := iterTowerExpect4D_indicator_topConfig_eq_ymExpect4D G hs aSeq β₀ Nc r
    (S := Set.univ) MeasurableSet.univ (F := F_bare) hFbare_c
  simp only [Set.indicator_univ, F_bare] at hlift
  rw [← hlift]
  let E_all := towerAllGoodEvent E_step r
  have hE_all_m : MeasurableSet E_all := measurableSet_towerAllGoodEvent hE_meas r le_rfl
  let F_tr : ScaleTower4D G Nc r → ℝ :=
    fun tr ↦ Real.exp (t * (X_bare (towerTopConfig r tr) - μ_0))
  have hB_c : Continuous (iterTowerBoltzmann4D G s aSeq β₀ Nc r) :=
    (continuous_iterTowerKerProd G hs aSeq Nc r).mul
      ((continuous_wilsonBoltzmann4D G hs β₀).comp (continuous_towerTopConfig r))
  have hF_c : Continuous F_tr :=
    Real.continuous_exp.comp
      (continuous_const.mul ((hXbare_c.comp (continuous_towerTopConfig r)).sub continuous_const))
  have hint_good : Integrable
      (fun tr : ScaleTower4D G Nc r ↦
        iterTowerBoltzmann4D G s aSeq β₀ Nc r tr * E_all.indicator F_tr tr)
      (towerHaar4D G Nc r) := by
    have heq : (fun tr : ScaleTower4D G Nc r ↦
          iterTowerBoltzmann4D G s aSeq β₀ Nc r tr * E_all.indicator F_tr tr) =
        E_all.indicator (fun tr ↦ iterTowerBoltzmann4D G s aSeq β₀ Nc r tr * F_tr tr) := by
      funext tr
      by_cases h : tr ∈ E_all
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    rw [heq]
    exact ((hB_c.mul hF_c).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hE_all_m
  have hint_bad : Integrable
      (fun tr : ScaleTower4D G Nc r ↦
        iterTowerBoltzmann4D G s aSeq β₀ Nc r tr * E_allᶜ.indicator F_tr tr)
      (towerHaar4D G Nc r) := by
    have heq : (fun tr : ScaleTower4D G Nc r ↦
          iterTowerBoltzmann4D G s aSeq β₀ Nc r tr * E_allᶜ.indicator F_tr tr) =
        E_allᶜ.indicator (fun tr ↦ iterTowerBoltzmann4D G s aSeq β₀ Nc r tr * F_tr tr) := by
      funext tr
      by_cases h : tr ∈ E_allᶜ
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    rw [heq]
    exact ((hB_c.mul hF_c).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hE_all_m.compl
  have hsplit : iterTowerExpect4D G s aSeq β₀ Nc r F_tr =
      iterTowerExpect4D G s aSeq β₀ Nc r (E_all.indicator F_tr) +
        iterTowerExpect4D G s aSeq β₀ Nc r (E_allᶜ.indicator F_tr) := by
    unfold iterTowerExpect4D
    rw [← add_div, ← integral_add hint_good hint_bad]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun tr ↦ ?_)
    dsimp only
    by_cases h : tr ∈ E_all
    · have hc : tr ∉ E_allᶜ := not_not.mpr h
      rw [Set.indicator_of_mem h, Set.indicator_of_notMem hc, mul_zero, add_zero]
    · have hc : tr ∈ E_allᶜ := h
      rw [Set.indicator_of_notMem h, Set.indicator_of_mem hc, mul_zero, zero_add]
  rw [hsplit]
  have hgood_eq : E_all.indicator F_tr =
      E_all.indicator (fun tr ↦ Real.exp (t * (X r tr - X 0 (towerBotConfig r tr)))) := by
    funext tr
    congr 1; funext tr'
    dsimp only [F_tr]
    rw [hX_top tr', hX_bot (towerBotConfig r tr')]
  rw [hgood_eq]
  exact add_le_add
    (iterTowerExpect4D_adapted_subgaussian_mgf_composition G hs hs_conj aSeq β₀ Nc r X E_step
      σ_sq t hX_cont hE_meas hstep_mgf) le_rfl

private lemma geom_sixteenth_sum_le :
    ∀ r : ℕ, (∑ k ∈ Finset.range r, ((1 / 16 : ℝ) ^ k)) ≤ 16 / 15
  | 0 => by simp; norm_num
  | r + 1 => by
      have h1 : (∑ k ∈ Finset.range (r + 1), ((1 / 16 : ℝ) ^ k)) =
          1 + (1 / 16 : ℝ) * ∑ k ∈ Finset.range r, ((1 / 16 : ℝ) ^ k) := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, pow_succ', Finset.mul_sum]
        ring
      have ih := geom_sixteenth_sum_le r
      linarith

/-- **`MIST3c` (`dyadic_physical_tent_variance_sum_le`):**
    Uniform `r`-independent 4D geometric variance sum for a smeared physical tent of base radius
    `1 ≤ R_phys`: at dyadic refinement level `k` (`scaleBox4D k Nc = 2^k Nc`), the same physical
    tent has lattice radius `R_k = 2^k * R_phys`, so Module 21's `c_dip * (R_k^4)⁻¹` variance
    proxies decay by `(1 / 16)^k` per scale and satisfy across **every** `r : ℕ`:
    `∑ k ∈ Finset.range r, c_dip * (((2 ^ k * R_phys : ℕ) : ℝ) ^ 4)⁻¹ ≤
      (16 / 15 : ℝ) * (c_dip * ((R_phys : ℝ) ^ 4)⁻¹)`. -/
theorem dyadic_physical_tent_variance_sum_le
    {c_dip : ℝ} (hc : 0 ≤ c_dip) {R_phys : ℕ} (hR : 1 ≤ R_phys) (r : ℕ) :
    (∑ k ∈ Finset.range r, c_dip * (((2 ^ k * R_phys : ℕ) : ℝ) ^ 4)⁻¹) ≤
      (16 / 15 : ℝ) * (c_dip * ((R_phys : ℝ) ^ 4)⁻¹) := by
  have hR_pos : (0 : ℝ) < (R_phys : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hR)
  have hterm : ∀ k : ℕ,
      c_dip * (((2 ^ k * R_phys : ℕ) : ℝ) ^ 4)⁻¹ =
        (c_dip * ((R_phys : ℝ) ^ 4)⁻¹) * ((1 / 16 : ℝ) ^ k) := fun k ↦ by
    push_cast
    rw [mul_pow, mul_inv, ← pow_mul, mul_comm k 4, pow_mul]
    have h24 : ((2 : ℝ) ^ 4)⁻¹ = (1 / 16 : ℝ) := by norm_num
    rw [← inv_pow, h24]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hcoef_nn : 0 ≤ c_dip * ((R_phys : ℝ) ^ 4)⁻¹ :=
    mul_nonneg hc (inv_nonneg.mpr (pow_nonneg hR_pos.le 4))
  exact (mul_le_mul_of_nonneg_left (geom_sixteenth_sum_le r) hcoef_nn).trans_eq (by ring)

/-- **`MIST3d` (`ymExpect4D_oneStep_toron_tent_small_large_mgf_bound`):**
    Degenerate `r = 1` weld (`2026-11-28` rule) directly connecting `MIST3b` to Module 21's
    `condFluctExpect_toron_chartEvent_tent_allRadius_mgf` (`TSCM3b`): across every compact
    connected simple Lie group `(G, L)`, every base torus `Nc`, every
    `0 < a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)`, every `0 ≤ β_min ≤ β₀`,
    every `1 ≤ R`, and every coarse-conditioned non-tree background family
    `W_bg_fam : (Link4D Nc → G) →
    NonTreeLink4D Nc (scaleBox4D 1 Nc) → G` that is `(r_plaq, r_align)`-aligned on an infrared
    coarse event `G_coarse : Set (Link4D Nc → G)` (with **zero** small-link restriction on
    `W_bg_fam`!), `ymExpect4D` of the conditionally centered tent dipole on `scaleBox4D 1 Nc` is
    bounded unconditionally by `exp(((c_dip * (R^4)⁻¹) / 2) * t ^ 2)` plus the `r = 1`
    multiscale large-field complement on `(towerAllGoodEvent E_step 1)ᶜ`. -/
theorem ymExpect4D_oneStep_toron_tent_small_large_mgf_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
        {a_ker β_min β₀ r_sf r_plaq r_align C_W : ℝ} {R : ℕ}
        (G_coarse : Set (Link4D Nc → G))
        (W_bg_fam : (Link4D Nc → G) → NonTreeLink4D Nc (scaleBox4D 1 Nc) → G)
        (W_tent : SiteZ4 → ℝ)
        (W_p : Plaquette4D (scaleBox4D 1 Nc) → ℝ)
        (φ : Plaquette4D (scaleBox4D 1 Nc) → carrierRange L → ℝ)
        (E_cond_fn : (Link4D Nc → G) → ℝ),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β_min → β_min ≤ β₀ →
        0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align → 0 < C_W → 1 ≤ R →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        MeasurableSet G_coarse →
        MeasurableSet
          { p : ScaleTower4D G Nc 1 |
            p.1 ∈ G_coarse ∧
            p.2 ∈ nonTreeChartEvent4D L (fun _ ↦ rfl) (W_bg_fam p.1) r_sf } →
        (∀ V ∈ G_coarse, ∀ p : Plaquette4D (scaleBox4D 1 Nc),
          frobNorm ((plaquetteHolonomy4D (nonTreeBgToGroupField L (W_bg_fam V)) p).1.1 - 1) ≤
            2 * r_plaq) →
        (∀ V ∈ G_coarse, ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool),
          η ∈ faceOffsets4D ℓ.2 →
          ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L (W_bg_fam V)) ℓ η σ)⁻¹ *
              carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        (∀ z ∈ boxZ4 (2 * R + 1), |W_tent z| ≤ C_W / ((R : ℝ) ^ 4)) →
        (∑ p : Plaquette4D (scaleBox4D 1 Nc), (W_p p) ^ 2) ≤
          6 * ∑ z ∈ boxZ4 (2 * R + 1), (W_tent z) ^ 2 →
        (∀ (p : Plaquette4D (scaleBox4D 1 Nc)) (h u : carrierRange L),
          φ p (h * u * h⁻¹) = φ p u) →
        (∀ (p : Plaquette4D (scaleBox4D 1 Nc)) (u v : carrierRange L),
          |φ p u - φ p v| ≤ frobNorm (u.1.1 - v.1.1)) →
        (∀ V ∈ G_coarse,
          E_cond_fn V =
            boxProbExpect (blockFibreDim L Nc (scaleBox4D 1 Nc)) (-r_sf) r_sf
              (stapledChartNegLogDensity L Nc (scaleBox4D 1 Nc) (a_ker * β₀) β₀
                (W_bg_fam V) V)
              (curvedBlockFibrePlaqDipole L Nc (scaleBox4D 1 Nc)
                (nonTreeBgToGroupField L (W_bg_fam V)) W_p φ)) →
        Continuous E_cond_fn →
        let E_step1 : Set (ScaleTower4D G Nc 1) :=
          { p | p.1 ∈ G_coarse ∧
            p.2 ∈ nonTreeChartEvent4D L (fun _ ↦ rfl) (W_bg_fam p.1) r_sf }
        let c_dip : ℝ := 11063808 * C_W ^ 2 / kappaStapledChart L a_ker β_min
        let aSeq : ℕ → ℝ := fun _ ↦ a_ker * β₀
        ∀ t : ℝ,
          iterTowerExpect4D G L.carrier.wilsonPlaq aSeq β₀ Nc 1
              (fun p ↦ Real.exp (t *
                (latticeCurvedPlaqDipole4D L W_p φ p.2 - E_cond_fn p.1))) ≤
            Real.exp (((c_dip * ((R : ℝ) ^ 4)⁻¹) / 2) * t ^ 2) +
              iterTowerExpect4D G L.carrier.wilsonPlaq aSeq β₀ Nc 1
                (E_step1ᶜ.indicator fun p ↦
                  Real.exp (t * (latticeCurvedPlaqDipole4D L W_p φ p.2 - E_cond_fn p.1))) := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, htent⟩ :=
    condFluctExpect_toron_chartEvent_tent_allRadius_mgf L
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc _ a_ker β_min β₀ r_sf r_plaq r_align C_W R G_coarse W_bg_fam W_tent W_p φ
    E_cond_fn ha_pos ha_max hβmin_nn hβ_ge hrsf hrplaq hralign hCW hR1 hrm_le _hGc_m hE1_m
    hplaq_bg halign_bg hr_cap hW_tent hWp_le hφ_conj hφ_lip hE_eq hE_cont
    E_step1 c_dip aSeq t
  let Nf := scaleBox4D 1 Nc
  have hs_cont : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hs_conj : ∀ h u : G, L.carrier.wilsonPlaq (h * u * h⁻¹) = L.carrier.wilsonPlaq u :=
    charPlaq_conj G L.carrier.rep
  have hφ_c : ∀ p : Plaquette4D Nf, Continuous (φ p) := fun p ↦ by
    rw [continuous_iff_continuousAt]
    intro u₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hop : IsOpen {u : carrierRange L | frobNorm (u.1.1 - u₀.1.1) < ε} := by
      have hc_fn : Continuous (fun u : carrierRange L ↦ frobNorm (u.1.1 - u₀.1.1)) := by
        simp_rw [frobNorm_eq_frob]
        exact continuous_norm.comp
          ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const)
      exact isOpen_lt hc_fn continuous_const
    have hm0 : u₀ ∈ {u : carrierRange L | frobNorm (u.1.1 - u₀.1.1) < ε} := by
      change frobNorm (u₀.1.1 - u₀.1.1) < ε; rw [sub_self, frobNorm_zero]; exact hε
    filter_upwards [hop.mem_nhds hm0] with u hu
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hφ_lip p u u₀) hu
  have hplaq_c : ∀ p : Plaquette4D Nf,
      Continuous (fun U : Link4D Nf → G ↦
        plaquetteHolonomy4D (fun e ↦ carrierOnto L (U e)) p) := fun p ↦ by
    have he_c : ∀ e : Link4D Nf, Continuous (fun U : Link4D Nf → G ↦ carrierOnto L (U e)) :=
      fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e)
    unfold plaquetteHolonomy4D; dsimp only
    exact (((he_c (p.1, p.2.1.1)).mul (he_c (shiftSite4D p.1 p.2.1.1, p.2.1.2))).mul
      (he_c (shiftSite4D p.1 p.2.1.2, p.2.1.1)).inv).mul (he_c (p.1, p.2.1.2)).inv
  have hdip_c : Continuous (latticeCurvedPlaqDipole4D L W_p φ) := by
    unfold latticeCurvedPlaqDipole4D
    exact continuous_finsetSum _ fun p _ ↦ continuous_const.mul ((hφ_c p).comp (hplaq_c p))
  let X : ∀ k : ℕ, ScaleTower4D G Nc k → ℝ
    | 0 => E_cond_fn
    | 1 => fun p ↦ latticeCurvedPlaqDipole4D L W_p φ p.2
    | _ + 2 => fun _ ↦ 0
  let E_step : ∀ k : ℕ, Set (ScaleTower4D G Nc (k + 1))
    | 0 => E_step1
    | _ + 1 => Set.univ
  have hX_c : ∀ k ≤ 1, Continuous (X k) := fun k hk ↦ by
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact hE_cont
    · exact hdip_c.comp (continuous_snd : Continuous
        (Prod.snd : ScaleTower4D G Nc 0 × (Link4D Nf → G) → (Link4D Nf → G)))
  have hE_m : ∀ k < 1, MeasurableSet (E_step k) := fun k hk ↦ by
    have hk0 : k = 0 := by omega
    subst hk0; exact hE1_m
  let σ_sq : ℕ → ℝ := fun _ ↦ c_dip * ((R : ℝ) ^ 4)⁻¹
  have hstep : ∀ k (_hk : k < 1) (tr_k : ScaleTower4D G Nc k),
      tr_k ∈ towerAllGoodEvent E_step k →
      weightCondFluctExpect G (Nf := scaleBox4D (k + 1) Nc) (Nc := scaleBox4D k Nc)
        L.carrier.wilsonPlaq (aSeq k)
        (towerLevelWeight G L.carrier.wilsonPlaq aSeq β₀ Nc 1 (k + 1))
        ({ U : Link4D (scaleBox4D (k + 1) Nc) → G | (tr_k, U) ∈ E_step k }.indicator
          fun U ↦ Real.exp (t * (X (k + 1) (tr_k, U) - X k tr_k)))
        (towerTopConfig k tr_k) ≤ Real.exp ((σ_sq k / 2) * t ^ 2) := by
    intro k hk V _
    have hk0 : k = 0 := by omega
    subst hk0
    rw [towerLevelWeight_top G L.carrier.wilsonPlaq aSeq β₀ Nc 1]
    change weightCondFluctExpect G (Nf := Nf) (Nc := Nc)
        L.carrier.wilsonPlaq (a_ker * β₀)
        (wilsonBoltzmann4D L.carrier.wilsonPlaq β₀)
        ({ U : Link4D Nf → G | (V, U) ∈ E_step1 }.indicator
          fun U ↦ Real.exp (t * (latticeCurvedPlaqDipole4D L W_p φ U - E_cond_fn V)))
        V ≤ Real.exp (((c_dip * ((R : ℝ) ^ 4)⁻¹) / 2) * t ^ 2)
    rw [weightCondFluctExpect_wilsonBoltzmann_eq_condFluctExpect]
    by_cases hV : V ∈ G_coarse
    · have hfib : { U : Link4D Nf → G | (V, U) ∈ E_step1 } =
          nonTreeChartEvent4D L (fun _ ↦ rfl) (W_bg_fam V) r_sf := by
        ext U
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hV, h⟩⟩
      rw [hfib, hE_eq V hV]
      exact (htent (fun _ ↦ rfl) (W_bg_fam V) V W_tent W_p φ
        ha_pos ha_max hβmin_nn hβ_ge hrsf hrplaq hralign hCW hR1 hrm_le
        (hplaq_bg V hV) (halign_bg V hV) hr_cap hW_tent hWp_le hφ_conj hφ_lip).2.1 t
    · have hfib : { U : Link4D Nf → G | (V, U) ∈ E_step1 } = ∅ := by
        ext U
        exact ⟨fun h ↦ False.elim (hV h.1), False.elim⟩
      rw [hfib, Set.indicator_empty]
      have h0 : condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β₀) β₀
          (fun _ ↦ (0 : ℝ)) V = 0 := by
        unfold condFluctExpect
        simp only [mul_zero, integral_zero, zero_div]
      rw [h0]
      exact (Real.exp_pos _).le
  have hcomp := iterTowerExpect4D_adapted_subgaussian_mgf_composition G hs_cont hs_conj
    aSeq β₀ Nc 1 X E_step σ_sq t hX_c hE_m hstep
  simp only [Finset.range_one, Finset.sum_singleton, σ_sq] at hcomp
  have hEall_eq : towerAllGoodEvent E_step 1 = E_step1 := by
    dsimp only [towerAllGoodEvent, E_step]
    rw [Set.preimage_univ, Set.univ_inter]
  rw [hEall_eq] at hcomp
  let F1 : ScaleTower4D G Nc 1 → ℝ :=
    fun p ↦ Real.exp (t * (latticeCurvedPlaqDipole4D L W_p φ p.2 - E_cond_fn p.1))
  have hB_c : Continuous (iterTowerBoltzmann4D G L.carrier.wilsonPlaq aSeq β₀ Nc 1) :=
    (continuous_iterTowerKerProd G hs_cont aSeq Nc 1).mul
      ((continuous_wilsonBoltzmann4D G hs_cont β₀).comp (continuous_towerTopConfig 1))
  have hF1_c : Continuous F1 :=
    Real.continuous_exp.comp
      (continuous_const.mul ((hdip_c.comp continuous_snd).sub (hE_cont.comp continuous_fst)))
  have : IsProbabilityMeasure (towerHaar4D G Nc 1) := instIsProbTowerHaar4D G Nc 1
  have hint_g : Integrable
      (fun p : ScaleTower4D G Nc 1 ↦
        iterTowerBoltzmann4D G L.carrier.wilsonPlaq aSeq β₀ Nc 1 p * E_step1.indicator F1 p)
      (towerHaar4D G Nc 1) := by
    have heq : (fun p : ScaleTower4D G Nc 1 ↦
          iterTowerBoltzmann4D G L.carrier.wilsonPlaq aSeq β₀ Nc 1 p *
            E_step1.indicator F1 p) =
        E_step1.indicator
          (fun p ↦ iterTowerBoltzmann4D G L.carrier.wilsonPlaq aSeq β₀ Nc 1 p * F1 p) := by
      funext p
      by_cases hp : p ∈ E_step1
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, mul_zero]
    rw [heq]
    exact ((hB_c.mul hF1_c).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hE1_m
  have hint_b : Integrable
      (fun p : ScaleTower4D G Nc 1 ↦
        iterTowerBoltzmann4D G L.carrier.wilsonPlaq aSeq β₀ Nc 1 p * E_step1ᶜ.indicator F1 p)
      (towerHaar4D G Nc 1) := by
    have heq : (fun p : ScaleTower4D G Nc 1 ↦
          iterTowerBoltzmann4D G L.carrier.wilsonPlaq aSeq β₀ Nc 1 p *
            E_step1ᶜ.indicator F1 p) =
        E_step1ᶜ.indicator
          (fun p ↦ iterTowerBoltzmann4D G L.carrier.wilsonPlaq aSeq β₀ Nc 1 p * F1 p) := by
      funext p
      by_cases hp : p ∈ E_step1ᶜ
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, mul_zero]
    rw [heq]
    exact ((hB_c.mul hF1_c).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hE1_m.compl
  have hsplit : iterTowerExpect4D G L.carrier.wilsonPlaq aSeq β₀ Nc 1 F1 =
      iterTowerExpect4D G L.carrier.wilsonPlaq aSeq β₀ Nc 1 (E_step1.indicator F1) +
        iterTowerExpect4D G L.carrier.wilsonPlaq aSeq β₀ Nc 1 (E_step1ᶜ.indicator F1) := by
    unfold iterTowerExpect4D
    rw [← add_div, ← integral_add hint_g hint_b]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    by_cases hp : p ∈ E_step1
    · have hpc : p ∉ E_step1ᶜ := not_not.mpr hp
      rw [Set.indicator_of_mem hp, Set.indicator_of_notMem hpc, mul_zero, add_zero]
    · have hpc : p ∈ E_step1ᶜ := hp
      rw [Set.indicator_of_notMem hp, Set.indicator_of_mem hpc, mul_zero, zero_add]
  rw [hsplit]
  exact add_le_add hcomp le_rfl

end

end Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
