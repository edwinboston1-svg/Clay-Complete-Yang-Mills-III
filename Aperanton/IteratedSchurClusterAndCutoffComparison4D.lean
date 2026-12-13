/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BlockedWeightSchurExtraction4D
import Aperanton.SharpSchurPolymerContraction4D
import Aperanton.CurvedSchurSaddlePushforward4D
import Aperanton.CoupledSchurExitAndDressedHeatBath4D
import Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
import Aperanton.UVMultiscalePolymerDescent4D
import Aperanton.CubicColdBoxEquivalence4D
import Aperanton.ClusterTraceInequality
import Aperanton.PolymerClusterWeld

/-!
# Cell-Custom Peierls Localization, Chebyshev `H^(-1/2)` White-Noise Cluster Bounds,
General-Amplitude Coupled `L¹` Exit, and Relative Two-Depth Cutoff Comparison
(`Aperanton.IteratedSchurClusterAndCutoffComparison4D`)

Serves `DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`,
Section 39, rows `ISCC1`–`ISCC4` (staked at `623efd154f` strictly before this file existed).

## Attribution & Candor (`W = 0` on classical tools)

Bałaban cell-localized Mayer Peierls decomposition, Bernstein–Chebyshev inverse-square-root
approximation, white-noise Kotecký–Preiss cluster bounds, and Wilsonian relative renormalization
trajectory comparison are classical (`W = 0`). Zero `sorry`, zero custom `axiom`, zero
`native_decide`, zero `decide +kernel`.

## What this file proves

1. **`ISCC1` (`cellCustomSmallFieldInd`, `cellCustomPolymerWeight`,
   `faithful_cellCustom_mayer_partition_and_peierls_le`,
   `twoLoop_global_union_diverges_of_slope_mul_lt_four`,
   `dyadic_wrapping_remainder_superexp_decay`):**
   Proves exact coarse-cell Mayer sum conservation recovering `stepStapledWeight` and, for every
   `F : FaithfulGaugeCarrier G d` (zero `IsSubspaceIrreducible`, covering `Spin(4k)` Dirac
   carriers), an `Nc`-uniform (`0` `|Site4D Nc|` factor) single-cell Peierls bound
   `≤ 96 * C_rate * β ^ (8 * dim 𝔤) * exp(-(β * δ))` (`1 ≤ β`), plus specialization outside
   `expBall`. Proves two-sidedly along `faithfulTwoLoopBetaSchedule F β_cross 0` that when
   `faithfulOneLoopSlope F * δ < 4` (certified explicitly on `SUNGroup 2` at `δ = 4` and
   `SUNGroup 3` at `δ = 6`), the global fine-torus union bound
   `|Site4D (dyadicTorusSeq N₀ s)| * exp(-(β_s * δ))` diverges to `+∞` as `s → ∞`, whereas
   torus-wrapping remainders (`span ≥ 2 ^ s * M₀`) decay super-exponentially as
   `≤ |Site4D N₀| * δ_max * exp(-κ * M₀ / 2 - 2 * s)` across all `s : ℕ` whenever
   `8 * log 2 ≤ κ * M₀`.
2. **`ISCC2` (`hermitianInvSqrt`, `hermitianInvSqrt_symm_and_sq_eq_inv`,
   `hermitianInvSqrt_chebyshev_exp_decay`, `nonTreeHessMat_invSqrt_sharp_decay`,
   `truncWhiteNoiseMap`, `whiteNoise_trunc_expect_mul_disjoint`, `localRangePolymerSystem`,
   `kp_localRange_pinned_banach_le`):**
   Defines `hermitianInvSqrt H hSymm` via spectral diagonalization, proving symmetry,
   `(H^(-1/2)) ^ 2 = H⁻¹`, and exact Demko–Moss–Smith Chebyshev off-diagonal decay at rate
   `demkoMossSmithRate c_lo c_hi` (`= 2 * sharpNonTreeCTRate a ≥ 1 / 150` at `aBlockUV` on
   `β • nonTreeHessMat Nc a`). Proves exact `Measure.pi` expectation factorization across
   `(2 * R_cut + 3)`-separated cell subsets (`mobiusClusterActivity = 0` on disconnected clusters)
   and `Nc`-uniform (`0` `|Site4D Nc|` factor) Kotecký–Preiss `0`-pinned Banach bounds.
3. **`ISCC3` (`InGeneralAmplitudeCoupledTube`, `GeneralAmplitudeFaithfulBall`,
   `generalAmplitudeTube_defect_close_to_dressed`,
   `generalAmplitudeFaithfulBall_two_sided_wilson_guard`,
   `multistep_reblock_routing_to_coupledL1`):**
   Defines the DAG-pure (`0` `ColdAt` / `defect` / `swapDefect4D` / `theoryDefect` tokens)
   general-amplitude (`0 ≤ B_Φ`) coupled `L¹` tube and faithful target ball, proving
   `4 * η_wrap + 8 * η_l1` defect closeness to `dressedSwapDefect4D`, two-sided bare-Wilson
   admission vs `ColdClassHotWilsonGuard4D` hot-Wilson exclusion for every `F` and `B_Φ ≥ 0`,
   and `m`-step `FCBM4a` + `SPLR4` (`shortPolymerToPatch4D`) routing with exponential wrapping
   tail bounds.
4. **`ISCC4` (`dressedSwapDefect4D_lipschitz_in_params`,
   `twoDepth_matched_exit_swapDefect_diff_le`, `finerDepth_cold_and_cubic_of_refDepth_cold`):**
   Proves coarse-only `32 * M₀ ^ 4` Lipschitz continuity of `dressedSwapDefect4D` and the
   **Relative Two-Depth Cutoff Comparison Theorem** (`Reading Log §49.1 & §50.1 Row 7`) comparing
   `swapDefect4D` at `2 ^ N * M₀` and `2 ^ K * M₀` with **zero `2 ^ (4 * N)` or `2 ^ (4 * K)`
   fine-volume factor**, transferring reference-depth coldness `≤ 1 / 160` at `K` to
   `swapDefect4D ≤ 1 / 80` and (`[SimplyConnectedSpace G]`) `cubicDefect ≤ 1 / 120` at
   `8 * (2 ^ N * M₀)`.

## What this file does not prove

* In `ISCC3` and `ISCC4`, the `m`-step / two-depth `CoupledL1SchurTheory` decompositions in
  `InGeneralAmplitudeCoupledTube` and the reference-depth `K` bound
  `swapDefect4D G F.wilsonPlaq T_K.β_bare (2 ^ K * M₀) ≤ 1 / 160` are explicit hypotheses;
  neither unconditional `m`-step nonlinear curved RG closure nor the finite-cutoff crossover
  bound `swapDefect4D ≤ 1 / 160` at depth `K` is proved here.
* `(UNB)` is not proved. The four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.IteratedSchurClusterAndCutoffComparison4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.IntraBlockHessianDecay4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.ColdClassHotWilsonGuard4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SharpSchurPolymerContraction4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.CubicColdBoxEquivalence4D

noncomputable section

private lemma dyadicTorusSeq_ne_zero_iscc {N₀ : Fin 4 → ℕ} [∀ μ, NeZero (N₀ μ)] :
    ∀ (k : ℕ) (μ : Fin 4), dyadicTorusSeq N₀ k μ ≠ 0
  | 0, μ => NeZero.ne (N₀ μ)
  | k + 1, μ => Nat.mul_ne_zero two_ne_zero (dyadicTorusSeq_ne_zero_iscc k μ)

instance (N₀ : Fin 4 → ℕ) [∀ μ, NeZero (N₀ μ)] (k : ℕ) (μ : Fin 4) :
    NeZero (dyadicTorusSeq N₀ k μ) :=
  ⟨dyadicTorusSeq_ne_zero_iscc k μ⟩

/-! ## Section 1 (`ISCC1`): Faithful Cell-Custom Mayer Peierls & `16^s` vs `2^s` Dichotomy -/

section ISCC1

private def cellCustomSmallFieldSet4D {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (δ : ℝ) (x : Site4D Nc) : Set (Link4D Nf → G) :=
  {U | ∀ p ∈ cellPlaqFinset (Nf := Nf) x, s 1 - s (plaquetteHolonomy4D U p) < δ}

private lemma isOpen_cellCustomSmallFieldSet4D {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (δ : ℝ) (x : Site4D Nc) :
    IsOpen (cellCustomSmallFieldSet4D (Nc := Nc) (Nf := Nf) s δ x) := by
  have heq : cellCustomSmallFieldSet4D (Nc := Nc) (Nf := Nf) s δ x =
      ⋂ p ∈ cellPlaqFinset (Nf := Nf) x, {U | s 1 - s (plaquetteHolonomy4D U p) < δ} := by
    ext U; simp [cellCustomSmallFieldSet4D]
  rw [heq]
  exact isOpen_biInter_finset fun p _ ↦
    isOpen_lt (continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G p)))
      continuous_const

/-- Coarse-cell `96`-plaquette custom-threshold small-field indicator (`1` if every fine plaquette
    in `cellPlaqFinset x` has `s 1 - s(U_p) < δ`, `0` otherwise). -/
def cellCustomSmallFieldInd {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (δ : ℝ) (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (x : Site4D Nc) (U : Link4D Nf → G) : ℝ := by
  classical
  exact (cellCustomSmallFieldSet4D (Nc := Nc) (Nf := Nf) s δ x).indicator (fun _ ↦ (1 : ℝ)) U

/-- Coarse-cell Mayer inclusion-exclusion block weight at arbitrary threshold `δ : ℝ` indexed by
    the exact subset `Λ : Finset (Site4D Nc)` of excited (`≥ δ`) coarse cells. -/
def cellCustomPolymerWeight
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (δ a : ℝ) (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (w : (Link4D Nf → G) → ℝ) (Λ : Finset (Site4D Nc)) (V : Link4D Nc → G) : ℝ :=
  ∫ U : Link4D Nf → G,
    ((∏ x ∈ Λᶜ, cellCustomSmallFieldInd s δ hNf x U) *
      (∏ x ∈ Λ, (1 - cellCustomSmallFieldInd s δ hNf x U))) *
      (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * w U)
    ∂(linkHaar4D G Nf)

private lemma mayer_subset_sum_eq_one {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℝ) :
    (∑ Λ : Finset α, (∏ x ∈ Λᶜ, p x) * (∏ x ∈ Λ, (1 - p x))) = 1 := by
  have hprod := Finset.prod_add (fun x : α ↦ 1 - p x) p Finset.univ
  have h1 : (∏ x ∈ (Finset.univ : Finset α), ((1 - p x) + p x)) = 1 :=
    Finset.prod_eq_one fun x _ ↦ by ring
  rw [h1] at hprod
  have hpow : (Finset.univ : Finset α).powerset = Finset.univ := by ext Λ; simp
  rw [hpow] at hprod
  calc (∑ Λ : Finset α, (∏ x ∈ Λᶜ, p x) * (∏ x ∈ Λ, (1 - p x)))
      = ∑ Λ : Finset α, (∏ x ∈ Λ, (1 - p x)) * (∏ x ∈ Finset.univ \ Λ, p x) := by
        refine Finset.sum_congr rfl fun Λ _ ↦ ?_
        have hc : Finset.univ \ Λ = Λᶜ := by ext x; simp
        rw [hc, mul_comm]
    _ = 1 := hprod.symm

private lemma card_cellPlaqFinset_le_96 {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (x : Site4D Nc) :
    (cellPlaqFinset (Nf := Nf) x).card ≤ 96 := by
  unfold cellPlaqFinset
  calc (Finset.univ.image _).card
      ≤ (Finset.univ : Finset ((Fin 4 → Bool) × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })).card :=
        Finset.card_image_le
    _ = 96 := by decide

private lemma wilsonProb4D_cellCustom_zero_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {C_rate : ℝ} (_hC_pos : 0 < C_rate)
    (hplaq_lf : ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ),
      (∀ μ, N μ = 2 * n μ) → ∀ {β : ℝ}, 1 ≤ β → ∀ (p : Plaquette4D N) (δ : ℝ),
        wilsonProb4D G F.wilsonPlaq β N
            {U | δ ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)} ≤
          C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(β * δ)))
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {β : ℝ} (hβ : 1 ≤ β)
    (δ : ℝ) (x : Site4D Nc) :
    wilsonProb4D G F.wilsonPlaq β Nf
        {U | cellCustomSmallFieldInd F.wilsonPlaq δ hNf x U = 0} ≤
      96 * C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(β * δ)) := by
  classical
  have hs_cont : Continuous F.wilsonPlaq := F.continuous_wilsonPlaq
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  let E_cell : Set (Link4D Nf → G) := {U | cellCustomSmallFieldInd F.wilsonPlaq δ hNf x U = 0}
  let E_p : Plaquette4D Nf → Set (Link4D Nf → G) :=
    fun p ↦ {U | δ ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)}
  have hEp_meas : ∀ p : Plaquette4D Nf, MeasurableSet (E_p p) := fun p ↦
    (isClosed_le continuous_const
      (continuous_const.sub (hs_cont.comp (continuous_plaquetteHolonomy4D G p)))).measurableSet
  have hEcell_eq :
      E_cell = (cellCustomSmallFieldSet4D (Nc := Nc) (Nf := Nf) F.wilsonPlaq δ x)ᶜ := by
    ext U
    simp only [E_cell, Set.mem_ofPred, Set.mem_compl_iff]
    unfold cellCustomSmallFieldInd
    by_cases hU : U ∈ cellCustomSmallFieldSet4D (Nc := Nc) (Nf := Nf) F.wilsonPlaq δ x <;>
      simp [hU]
  have hEcell_meas : MeasurableSet E_cell := by
    rw [hEcell_eq]
    exact (isOpen_cellCustomSmallFieldSet4D hs_cont δ x).measurableSet.compl
  have hsub : E_cell ⊆ ⋃ p ∈ cellPlaqFinset (Nf := Nf) x, E_p p := by
    intro U hU
    rw [hEcell_eq] at hU
    change ¬ ∀ p ∈ cellPlaqFinset (Nf := Nf) x,
      F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p) < δ at hU
    push Not at hU
    obtain ⟨p, hp_mem, hp_ge⟩ := hU
    rw [hs1] at hp_ge
    exact Set.mem_biUnion hp_mem hp_ge
  let wB : (Link4D Nf → G) → ℝ := wilsonBoltzmann4D F.wilsonPlaq β
  have hwB_int : Integrable wB (linkHaar4D G Nf) :=
    integrable_continuous_linkHaar4D G (continuous_wilsonBoltzmann4D G hs_cont β)
  have hpt_le : ∀ U : Link4D Nf → G,
      E_cell.indicator wB U ≤
        ∑ p ∈ cellPlaqFinset (Nf := Nf) x, (E_p p).indicator wB U := fun U ↦ by
    by_cases hU : U ∈ E_cell
    · rw [Set.indicator_of_mem hU]
      obtain ⟨p₀, hp₀_mem, hp₀⟩ := Set.mem_iUnion₂.mp (hsub hU)
      calc wB U = (E_p p₀).indicator wB U := (Set.indicator_of_mem hp₀ wB).symm
        _ ≤ ∑ p ∈ cellPlaqFinset (Nf := Nf) x, (E_p p).indicator wB U :=
            Finset.single_le_sum
              (fun p _ ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) U) hp₀_mem
    · rw [Set.indicator_of_notMem hU]
      exact Finset.sum_nonneg fun p _ ↦
        Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) U
  have hZ_pos : 0 < wilsonPartition4D G F.wilsonPlaq β Nf :=
    wilsonPartition4D_pos G hs_cont β Nf
  unfold wilsonProb4D
  have hint_le : (∫ U, E_cell.indicator wB U ∂(linkHaar4D G Nf)) ≤
      ∑ p ∈ cellPlaqFinset (Nf := Nf) x, ∫ U, (E_p p).indicator wB U ∂(linkHaar4D G Nf) :=
    (integral_mono (hwB_int.indicator hEcell_meas)
      (integrable_finsetSum _ fun p _ ↦ hwB_int.indicator (hEp_meas p)) hpt_le).trans_eq
      (MeasureTheory.integral_finsetSum _ fun p _ ↦ hwB_int.indicator (hEp_meas p))
  calc (∫ U, E_cell.indicator wB U ∂(linkHaar4D G Nf)) / wilsonPartition4D G F.wilsonPlaq β Nf
      ≤ (∑ p ∈ cellPlaqFinset (Nf := Nf) x,
          ∫ U, (E_p p).indicator wB U ∂(linkHaar4D G Nf)) /
          wilsonPartition4D G F.wilsonPlaq β Nf :=
        div_le_div_of_nonneg_right hint_le hZ_pos.le
    _ = ∑ p ∈ cellPlaqFinset (Nf := Nf) x, wilsonProb4D G F.wilsonPlaq β Nf (E_p p) :=
        Finset.sum_div _ _ _
    _ ≤ ∑ _p ∈ cellPlaqFinset (Nf := Nf) x,
          (C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(β * δ))) :=
        Finset.sum_le_sum fun p _ ↦ hplaq_lf Nc hNf hβ p δ
    _ ≤ 96 * C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(β * δ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hc96 : ((cellPlaqFinset (Nf := Nf) x).card : ℝ) ≤ 96 := by
          exact_mod_cast card_cellPlaqFinset_le_96 (Nf := Nf) x
        have hβ_pos : 0 < β := lt_of_lt_of_le one_pos hβ
        calc ((cellPlaqFinset (Nf := Nf) x).card : ℝ) *
              (C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(β * δ)))
            ≤ 96 * (C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(β * δ))) :=
              mul_le_mul_of_nonneg_right hc96 (by positivity)
          _ = 96 * C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(β * δ)) := by ring

/-- **`ISCC1a` (`faithful_cellCustom_mayer_partition_and_peierls_le`):**
    1. Exact coarse-cell Mayer sum conservation across all `Λ : Finset (Site4D Nc)` recovering
       `stepStapledWeight G F.wilsonPlaq a w V` without free remainders;
    2. `Nc`-uniform (`0` `|Site4D Nc|` factor) single-cell Peierls probability bound
       `≤ 96 * C_rate * β ^ (8 * dim 𝔤) * exp(-(β * δ))` for every `F : FaithfulGaugeCarrier G d`
       (zero `IsSubspaceIrreducible`, covering `Spin(4k)` Dirac carriers) on `Nf = 2 * Nc`;
    3. Exterior chart specialization outside `expBall (faithfulRange F) ... r` via `FCBM2c`. -/
theorem faithful_cellCustom_mayer_partition_and_peierls_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    ∃ C_rate : ℝ, 0 < C_rate ∧
      (∀ {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
          (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (δ a : ℝ)
          {w : (Link4D Nf → G) → ℝ}, Continuous w → ∀ (V : Link4D Nc → G),
        (∑ Λ : Finset (Site4D Nc),
            cellCustomPolymerWeight G F.wilsonPlaq δ a hNf w Λ V) =
          stepStapledWeight G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a w V) ∧
      (∀ {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
          (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {β : ℝ}, 1 ≤ β →
          ∀ (δ : ℝ) (x : Site4D Nc),
            wilsonProb4D G F.wilsonPlaq β Nf
                {U | cellCustomSmallFieldInd F.wilsonPlaq δ hNf x U = 0} ≤
              96 * C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(β * δ))) ∧
      (∀ {r : ℝ}, 0 < r →
          r ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F) →
        ∃ δ_p : ℝ, 0 < δ_p ∧
          ∀ {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
              (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {β : ℝ}, 1 ≤ β →
              ∀ (x : Site4D Nc),
                wilsonProb4D G F.wilsonPlaq β Nf
                    {U | ∃ p ∈ cellPlaqFinset (Nf := Nf) x,
                      faithfulOnto F (plaquetteHolonomy4D U p) ∉
                        expBall (faithfulRange F) (isClosed_faithfulRange F) r} ≤
                  96 * C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(β * δ_p))) := by
  obtain ⟨C_rate, hC_pos, hplaq_lf⟩ := faithful_plaquette_largeField_evenBox F
  have hs_cont : Continuous F.wilsonPlaq := F.continuous_wilsonPlaq
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  refine ⟨C_rate, hC_pos, ?_,
    fun {Nf Nc} _ _ hNf {β} hβ δ x ↦
      wilsonProb4D_cellCustom_zero_le G F hC_pos hplaq_lf hNf hβ δ x, ?_⟩
  · intro Nf Nc _ _ hNf δ a w hw V
    classical
    let base : (Link4D Nf → G) → ℝ :=
      fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a U V * w U
    have hbase_cont : Continuous base :=
      (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs_cont a V).mul hw
    have hbase_int : Integrable base (linkHaar4D G Nf) :=
      integrable_continuous_linkHaar4D G hbase_cont
    have hind_meas : ∀ x : Site4D Nc,
        Measurable (cellCustomSmallFieldInd F.wilsonPlaq δ hNf x) := fun x ↦ by
      unfold cellCustomSmallFieldInd
      exact measurable_const.indicator
        (isOpen_cellCustomSmallFieldSet4D hs_cont δ x).measurableSet
    have hterm_int : ∀ Λ : Finset (Site4D Nc),
        Integrable (fun U : Link4D Nf → G ↦
          ((∏ x ∈ Λᶜ, cellCustomSmallFieldInd F.wilsonPlaq δ hNf x U) *
            (∏ x ∈ Λ, (1 - cellCustomSmallFieldInd F.wilsonPlaq δ hNf x U))) * base U)
          (linkHaar4D G Nf) := fun Λ ↦ by
      have hm1 : Measurable (fun U ↦ ∏ x ∈ Λᶜ, cellCustomSmallFieldInd F.wilsonPlaq δ hNf x U) :=
        Finset.measurable_prod Λᶜ fun x _ ↦ hind_meas x
      have hm2 : Measurable (fun U ↦
          ∏ x ∈ Λ, (1 - cellCustomSmallFieldInd F.wilsonPlaq δ hNf x U)) :=
        Finset.measurable_prod Λ fun x _ ↦ measurable_const.sub (hind_meas x)
      refine hbase_int.bdd_mul (c := 1) (hm1.mul hm2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun U ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hb1 : |∏ x ∈ Λᶜ, cellCustomSmallFieldInd F.wilsonPlaq δ hNf x U| ≤ 1 := by
        rw [Finset.abs_prod]
        refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun x _ ↦ ?_
        unfold cellCustomSmallFieldInd
        by_cases h : U ∈ cellCustomSmallFieldSet4D (Nc := Nc) (Nf := Nf) F.wilsonPlaq δ x <;>
          simp [h]
      have hb2 : |∏ x ∈ Λ, (1 - cellCustomSmallFieldInd F.wilsonPlaq δ hNf x U)| ≤ 1 := by
        rw [Finset.abs_prod]
        refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun x _ ↦ ?_
        unfold cellCustomSmallFieldInd
        by_cases h : U ∈ cellCustomSmallFieldSet4D (Nc := Nc) (Nf := Nf) F.wilsonPlaq δ x <;>
          simp [h]
      nlinarith [abs_nonneg (∏ x ∈ Λᶜ, cellCustomSmallFieldInd F.wilsonPlaq δ hNf x U),
        abs_nonneg (∏ x ∈ Λ, (1 - cellCustomSmallFieldInd F.wilsonPlaq δ hNf x U))]
    unfold cellCustomPolymerWeight stepStapledWeight
    rw [← MeasureTheory.integral_finsetSum Finset.univ fun Λ _ ↦ hterm_int Λ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    dsimp only
    rw [← Finset.sum_mul, mayer_subset_sum_eq_one, one_mul]
  · intro r hr0 hr
    obtain ⟨δ_p, hδp_pos, hfloor⟩ := (faithful_peierls_deficit_floor_outside_expBall F hr0 hr).1
    refine ⟨δ_p, hδp_pos, fun {Nf Nc} _ _ hNf {β} hβ x ↦ ?_⟩
    classical
    let E_ext : Set (Link4D Nf → G) :=
      {U | ∃ p ∈ cellPlaqFinset (Nf := Nf) x,
        faithfulOnto F (plaquetteHolonomy4D U p) ∉
          expBall (faithfulRange F) (isClosed_faithfulRange F) r}
    let E_cell : Set (Link4D Nf → G) := {U | cellCustomSmallFieldInd F.wilsonPlaq δ_p hNf x U = 0}
    have hEext_eq : E_ext = ⋃ p ∈ cellPlaqFinset (Nf := Nf) x,
        (plaquetteHolonomy4D · p) ⁻¹'
          ((faithfulOnto F) ⁻¹' (expBall (faithfulRange F) (isClosed_faithfulRange F) r)ᶜ) := by
      ext U; simp [E_ext]
    have hEext_meas : MeasurableSet E_ext := by
      rw [hEext_eq]
      refine Finset.measurableSet_biUnion _ fun p _ ↦ ?_
      have ho := isOpen_expBall (faithfulRange F) (isClosed_faithfulRange F) hr
      exact ((ho.measurableSet.compl).preimage (continuous_faithfulOnto F).measurable).preimage
        (continuous_plaquetteHolonomy4D G p).measurable
    have hEcell_eq : E_cell =
        (cellCustomSmallFieldSet4D (Nc := Nc) (Nf := Nf) F.wilsonPlaq δ_p x)ᶜ := by
      ext U
      simp only [E_cell, Set.mem_ofPred, Set.mem_compl_iff]
      unfold cellCustomSmallFieldInd
      by_cases hU : U ∈ cellCustomSmallFieldSet4D (Nc := Nc) (Nf := Nf) F.wilsonPlaq δ_p x <;>
        simp [hU]
    have hEcell_meas : MeasurableSet E_cell := by
      rw [hEcell_eq]
      exact (isOpen_cellCustomSmallFieldSet4D hs_cont δ_p x).measurableSet.compl
    have hsub : E_ext ⊆ E_cell := by
      rintro U ⟨p, hp_mem, hp_out⟩
      rw [hEcell_eq, Set.mem_compl_iff]
      intro hall
      have hlt := hall p hp_mem
      rw [hs1] at hlt
      linarith [hfloor (plaquetteHolonomy4D U p) hp_out]
    have hZ_pos : 0 < wilsonPartition4D G F.wilsonPlaq β Nf :=
      wilsonPartition4D_pos G hs_cont β Nf
    have hwB_int : Integrable (wilsonBoltzmann4D F.wilsonPlaq β) (linkHaar4D G Nf) :=
      integrable_continuous_linkHaar4D G (continuous_wilsonBoltzmann4D G hs_cont β)
    have hprob_mono : wilsonProb4D G F.wilsonPlaq β Nf E_ext ≤
        wilsonProb4D G F.wilsonPlaq β Nf E_cell := by
      unfold wilsonProb4D
      refine div_le_div_of_nonneg_right ?_ hZ_pos.le
      exact integral_mono (hwB_int.indicator hEext_meas) (hwB_int.indicator hEcell_meas)
        fun U ↦ Set.indicator_le_indicator_of_subset hsub (fun _ ↦ (Real.exp_pos _).le) U
    exact hprob_mono.trans (wilsonProb4D_cellCustom_zero_le G F hC_pos hplaq_lf hNf hβ δ_p x)

private lemma frobInner_bessel_le {d k : ℕ}
    (e : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (horth : ∀ i j : Fin k, frobInner (e i) (e j) = if i = j then 1 else 0)
    (Z : Matrix (Fin d) (Fin d) ℂ) :
    (∑ i : Fin k, (frobInner (e i) Z) ^ 2) ≤ frobNorm Z ^ 2 := by
  let P : Matrix (Fin d) (Fin d) ℂ := ∑ i : Fin k, (frobInner (e i) Z) • e i
  have hPZ : frobInner P Z = ∑ i : Fin k, (frobInner (e i) Z) ^ 2 := by
    dsimp [P]
    rw [frobInner_sum_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [frobInner_smul_left, sq]
  have hPP : frobInner P P = ∑ i : Fin k, (frobInner (e i) Z) ^ 2 := by
    dsimp [P]
    rw [frobInner_sum_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [frobInner_smul_left, frobInner_sum_right]
    have hsum : (∑ j : Fin k, frobInner (e j) Z * frobInner (e i) (e j)) = frobInner (e i) Z := by
      rw [Finset.sum_eq_single i]
      · simp [horth]
      · intro j _ hji; simp [horth, Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum, sq]
  have hnn : 0 ≤ frobNorm (Z - P) ^ 2 := sq_nonneg _
  rw [← frobInner_self_eq_frobNorm_sq, frobInner_sub_left, frobInner_sub_right,
    frobInner_sub_right, frobInner_symm Z P, hPZ, hPP, frobInner_self_eq_frobNorm_sq] at hnn
  linarith

private lemma frobInner_single_re_im {d : ℕ} (r s : Fin d) (V : Matrix (Fin d) (Fin d) ℂ) :
    frobInner (Matrix.single r s (1 : ℂ)) V = (V r s).re ∧
      frobInner (Matrix.single r s Complex.I) V = (V r s).im := by
  rw [frobInner_apply_sum, frobInner_apply_sum]
  constructor
  · rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single s]
      · simp [Matrix.single]
      · intro b _ hbs; simp [Matrix.single, hbs.symm]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    · intro a _ har
      exact Finset.sum_eq_zero fun b _ ↦ by simp [Matrix.single, har.symm]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  · rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single s]
      · simp [Matrix.single]
      · intro b _ hbs; simp [Matrix.single, hbs.symm]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    · intro a _ har
      exact Finset.sum_eq_zero fun b _ ↦ by simp [Matrix.single, har.symm]
    · intro hr; exact absurd (Finset.mem_univ r) hr

private lemma frobInner_comm_skew_adj {d : ℕ}
    {W X : Matrix (Fin d) (Fin d) ℂ} (hW : Wᴴ = -W) (hX : Xᴴ = -X)
    (B : Matrix (Fin d) (Fin d) ℂ) :
    frobInner (W * X - X * W) B = -frobInner W (B * X - X * B) := by
  unfold frobInner
  have h1 : (W * X - X * W)ᴴ = X * W - W * X := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hW, hX]
    simp only [mul_neg, neg_mul, neg_neg]
  have ht1 : (X * W * B).trace = (W * (B * X)).trace := by
    rw [Matrix.mul_assoc X W B, Matrix.trace_mul_comm X (W * B), Matrix.mul_assoc W B X]
  have ht2 : (W * X * B).trace = (W * (X * B)).trace := by
    rw [Matrix.mul_assoc W X B]
  have htr : ((X * W - W * X) * B).trace = (W * (B * X - X * B)).trace := by
    rw [sub_mul, Matrix.trace_sub, ht1, ht2, mul_sub, Matrix.trace_sub]
  rw [h1, htr, hW, neg_mul, Matrix.trace_neg, Complex.neg_re, neg_neg]

private lemma single_comm_frobNorm_sq_sum_le {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    (∑ r : Fin d, ∑ s : Fin d,
        frobNorm (Matrix.single r s (1 : ℂ) * X - X * Matrix.single r s (1 : ℂ)) ^ 2) ≤
      2 * (d : ℝ) * frobNorm X ^ 2 := by
  have hL : ∀ r s : Fin d,
      frobNorm (Matrix.single r s (1 : ℂ) * X) ^ 2 =
        ∑ b : Fin d, Complex.normSq (X s b) := fun r s ↦ by
    rw [← frobInner_self_eq_frobNorm_sq, frobInner_apply_sum]
    rw [Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hent : (Matrix.single r s (1 : ℂ) * X) r b = X s b := by
        rw [Matrix.mul_apply, Finset.sum_eq_single s]
        · simp [Matrix.single]
        · intro k _ hks; simp [Matrix.single, hks.symm]
        · intro hs; exact absurd (Finset.mem_univ s) hs
      rw [hent]
      exact (Complex.normSq_apply (X s b)).symm
    · intro a _ har
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hent : (Matrix.single r s (1 : ℂ) * X) a b = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun k _ ↦ by simp [Matrix.single, har.symm]
      simp [hent]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hR : ∀ r s : Fin d,
      frobNorm (X * Matrix.single r s (1 : ℂ)) ^ 2 =
        ∑ a : Fin d, Complex.normSq (X a r) := fun r s ↦ by
    rw [← frobInner_self_eq_frobNorm_sq, frobInner_apply_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single s]
    · have hent : (X * Matrix.single r s (1 : ℂ)) a s = X a r := by
        rw [Matrix.mul_apply, Finset.sum_eq_single r]
        · simp [Matrix.single]
        · intro k _ hkr; simp [Matrix.single, hkr.symm]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      rw [hent]
      exact (Complex.normSq_apply (X a r)).symm
    · intro b _ hbs
      have hent : (X * Matrix.single r s (1 : ℂ)) a b = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun k _ ↦ by simp [Matrix.single, hbs.symm]
      simp [hent]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  have hcross : ∀ r s : Fin d,
      frobInner (Matrix.single r s (1 : ℂ) * X) (X * Matrix.single r s (1 : ℂ)) =
        (star (X s s) * X r r).re := fun r s ↦ by
    rw [frobInner_apply_sum]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single s]
      · have he1 : (Matrix.single r s (1 : ℂ) * X) r s = X s s := by
          rw [Matrix.mul_apply, Finset.sum_eq_single s]
          · simp [Matrix.single]
          · intro k _ hks; simp [Matrix.single, hks.symm]
          · intro hs; exact absurd (Finset.mem_univ s) hs
        have he2 : (X * Matrix.single r s (1 : ℂ)) r s = X r r := by
          rw [Matrix.mul_apply, Finset.sum_eq_single r]
          · simp [Matrix.single]
          · intro k _ hkr; simp [Matrix.single, hkr.symm]
          · intro hr; exact absurd (Finset.mem_univ r) hr
        rw [he1, he2]
        simp [Complex.mul_re]
      · intro b _ hbs
        have he2 : (X * Matrix.single r s (1 : ℂ)) r b = 0 := by
          rw [Matrix.mul_apply]
          exact Finset.sum_eq_zero fun k _ ↦ by simp [Matrix.single, hbs.symm]
        simp [he2]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    · intro a _ har
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have he1 : (Matrix.single r s (1 : ℂ) * X) a b = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun k _ ↦ by simp [Matrix.single, har.symm]
      simp [he1]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hexp : ∀ r s : Fin d,
      frobNorm (Matrix.single r s (1 : ℂ) * X - X * Matrix.single r s (1 : ℂ)) ^ 2 =
        (∑ b : Fin d, Complex.normSq (X s b)) + (∑ a : Fin d, Complex.normSq (X a r)) -
          2 * (star (X s s) * X r r).re := fun r s ↦ by
    rw [← frobInner_self_eq_frobNorm_sq, frobInner_sub_left, frobInner_sub_right,
      frobInner_sub_right, frobInner_symm (X * Matrix.single r s 1) (Matrix.single r s 1 * X),
      frobInner_self_eq_frobNorm_sq, frobInner_self_eq_frobNorm_sq, hL r s, hR r s, hcross r s]
    ring
  have hXsq : frobNorm X ^ 2 = ∑ a : Fin d, ∑ b : Fin d, Complex.normSq (X a b) := by
    rw [← frobInner_self_eq_frobNorm_sq, frobInner_apply_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      (Complex.normSq_apply (X a b)).symm
  have htr_nn : 0 ≤ ∑ r : Fin d, ∑ s : Fin d, (star (X s s) * X r r).re := by
    rw [Finset.sum_comm]
    have heq2 : (∑ s : Fin d, ∑ r : Fin d, (star (X s s) * X r r).re) =
        (star (∑ s : Fin d, X s s) * (∑ r : Fin d, X r r)).re := by
      simp_rw [← Complex.re_sum, ← Finset.mul_sum]
      rw [← Finset.sum_mul, ← star_sum]
    rw [heq2]
    set z := ∑ s : Fin d, X s s
    have hz : (star z * z).re = z.re * z.re + z.im * z.im := by
      simp [Complex.mul_re]
    rw [hz]
    exact add_nonneg (mul_self_nonneg z.re) (mul_self_nonneg z.im)
  simp_rw [hexp]
  have hsA : (∑ r : Fin d, ∑ s : Fin d, ∑ b : Fin d, Complex.normSq (X s b)) =
      (d : ℝ) * frobNorm X ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hXsq]
  have hsB : (∑ r : Fin d, ∑ s : Fin d, ∑ a : Fin d, Complex.normSq (X a r)) =
      (d : ℝ) * frobNorm X ^ 2 := by
    rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    rw [hXsq, Finset.sum_comm]
  have hsum_eq : (∑ r : Fin d, ∑ s : Fin d,
      ((∑ b : Fin d, Complex.normSq (X s b)) + (∑ a : Fin d, Complex.normSq (X a r)) -
        2 * (star (X s s) * X r r).re)) =
      2 * (d : ℝ) * frobNorm X ^ 2 -
        2 * (∑ r : Fin d, ∑ s : Fin d, (star (X s s) * X r r).re) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsA, hsB]; ring
  linarith

private lemma faithful_cR_le_four_mul_dim {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    F.c_R ≤ 4 * (d : ℝ) := by
  obtain ⟨e, horth, hspan⟩ := exists_frobOrthonormal_basis F.lieAlg
  have hpos_dim : 0 < Module.finrank ℝ F.lieAlg := lt_of_lt_of_le (by decide : 0 < 3) F.hLie_dim
  let i₀ : Fin (Module.finrank ℝ F.lieAlg) := ⟨0, hpos_dim⟩
  set X := (e i₀).1
  have hX_mem : X ∈ F.lieAlg := (e i₀).2
  have hX_norm : frobNorm X ^ 2 = 1 := by
    dsimp [X]; rw [horth.1 i₀, one_pow]
  have hk := F.hKilling_prop e hspan X hX_mem X hX_mem
  rw [killingBilinear_self_eq_adjointCasimirSq, frobInner_self_eq_frobNorm_sq, hX_norm,
    mul_one] at hk
  -- Express `adjointCasimirSq e X` over `{E_{r, s}, i E_{r, s}}` and apply Bessel's inequality:
  have hterm : ∀ i : Fin (Module.finrank ℝ F.lieAlg),
      frobNorm ((e i).1 * X - X * (e i).1) ^ 2 =
        ∑ r : Fin d, ∑ s : Fin d,
          ((frobInner (e i).1
              (Matrix.single r s (1 : ℂ) * X - X * Matrix.single r s (1 : ℂ))) ^ 2 +
            (frobInner (e i).1
              (Matrix.single r s Complex.I * X - X * Matrix.single r s Complex.I)) ^ 2) := by
    intro i
    set V := (e i).1 * X - X * (e i).1
    rw [← frobInner_self_eq_frobNorm_sq, frobInner_apply_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    obtain ⟨hre, him⟩ := frobInner_single_re_im r s V
    have hc1 := frobInner_comm_skew_adj (F.hLie_skew _ (e i).2) (F.hLie_skew _ hX_mem)
      (Matrix.single r s (1 : ℂ))
    have hc2 := frobInner_comm_skew_adj (F.hLie_skew _ (e i).2) (F.hLie_skew _ hX_mem)
      (Matrix.single r s Complex.I)
    have hre1 : (V r s).re =
        -frobInner (e i).1 (Matrix.single r s (1 : ℂ) * X - X * Matrix.single r s (1 : ℂ)) := by
      rw [← hre, frobInner_symm]
      exact hc1
    have him1 : (V r s).im =
        -frobInner (e i).1 (Matrix.single r s Complex.I * X - X * Matrix.single r s Complex.I) := by
      rw [← him, frobInner_symm]
      exact hc2
    rw [hre1, him1]
    ring
  have horth' : ∀ i j : Fin (Module.finrank ℝ F.lieAlg),
      frobInner (e i).1 (e j).1 = if i = j then 1 else 0 := fun i j ↦ by
    by_cases h : i = j
    · subst h; rw [frobInner_self_eq_frobNorm_sq, horth.1 i, one_pow]; simp
    · simp [h, horth.2 i j h]
  have hcas_le : adjointCasimirSq e X ≤ 4 * (d : ℝ) * frobNorm X ^ 2 := by
    unfold adjointCasimirSq
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hswap : (∑ r : Fin d, ∑ i : Fin (Module.finrank ℝ F.lieAlg), ∑ s : Fin d,
          ((frobInner (e i).1
              (Matrix.single r s (1 : ℂ) * X - X * Matrix.single r s (1 : ℂ))) ^ 2 +
            (frobInner (e i).1
              (Matrix.single r s Complex.I * X - X * Matrix.single r s Complex.I)) ^ 2)) =
        ∑ r : Fin d, ∑ s : Fin d, ∑ i : Fin (Module.finrank ℝ F.lieAlg),
          ((frobInner (e i).1
              (Matrix.single r s (1 : ℂ) * X - X * Matrix.single r s (1 : ℂ))) ^ 2 +
            (frobInner (e i).1
              (Matrix.single r s Complex.I * X - X * Matrix.single r s Complex.I)) ^ 2) :=
      Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
    rw [hswap]
    have hinner : ∀ r s : Fin d,
        (∑ i : Fin (Module.finrank ℝ F.lieAlg),
          ((frobInner (e i).1
              (Matrix.single r s (1 : ℂ) * X - X * Matrix.single r s (1 : ℂ))) ^ 2 +
            (frobInner (e i).1
              (Matrix.single r s Complex.I * X - X * Matrix.single r s Complex.I)) ^ 2)) ≤
          2 * frobNorm (Matrix.single r s (1 : ℂ) * X - X * Matrix.single r s (1 : ℂ)) ^ 2 := by
      intro r s
      rw [Finset.sum_add_distrib]
      have hb1 := frobInner_bessel_le (fun i ↦ (e i).1) horth'
        (Matrix.single r s (1 : ℂ) * X - X * Matrix.single r s (1 : ℂ))
      have hb2 := frobInner_bessel_le (fun i ↦ (e i).1) horth'
        (Matrix.single r s Complex.I * X - X * Matrix.single r s Complex.I)
      have hI_eq : Matrix.single r s Complex.I * X - X * Matrix.single r s Complex.I =
          Complex.I • (Matrix.single r s (1 : ℂ) * X - X * Matrix.single r s (1 : ℂ)) := by
        have hsI : Matrix.single r s Complex.I = Complex.I • Matrix.single r s (1 : ℂ) := by
          ext a b; by_cases h : a = r ∧ b = s <;> simp [Matrix.single, h]
        rw [hsI, smul_mul_assoc, mul_smul_comm, smul_sub]
      have hnI : frobNorm (Matrix.single r s Complex.I * X - X * Matrix.single r s Complex.I) ^ 2 =
          frobNorm (Matrix.single r s (1 : ℂ) * X - X * Matrix.single r s (1 : ℂ)) ^ 2 := by
        rw [hI_eq, ← frobInner_self_eq_frobNorm_sq, ← frobInner_self_eq_frobNorm_sq]
        unfold frobInner
        rw [Matrix.conjTranspose_smul, smul_mul_assoc, Matrix.mul_smul, smul_smul]
        have hII : star Complex.I * Complex.I = 1 := by simp
        rw [hII, one_smul]
      linarith
    calc (∑ r : Fin d, ∑ s : Fin d,
            ∑ i : Fin (Module.finrank ℝ F.lieAlg),
              ((frobInner (e i).1
                  (Matrix.single r s (1 : ℂ) * X - X * Matrix.single r s (1 : ℂ))) ^ 2 +
                (frobInner (e i).1
                  (Matrix.single r s Complex.I * X - X * Matrix.single r s Complex.I)) ^ 2))
        ≤ ∑ r : Fin d, ∑ s : Fin d,
            2 * frobNorm (Matrix.single r s (1 : ℂ) * X - X * Matrix.single r s (1 : ℂ)) ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ hinner r s
      _ = 2 * ∑ r : Fin d, ∑ s : Fin d,
            frobNorm (Matrix.single r s (1 : ℂ) * X - X * Matrix.single r s (1 : ℂ)) ^ 2 := by
          simp only [← Finset.mul_sum]
      _ ≤ 2 * (2 * (d : ℝ) * frobNorm X ^ 2) :=
          mul_le_mul_of_nonneg_left (single_comm_frobNorm_sq_sum_le X) two_pos.le
      _ = 4 * (d : ℝ) * frobNorm X ^ 2 := by ring
  rw [hX_norm, mul_one] at hcas_le
  linarith

private lemma sixteen_pow_eq_exp_four_log_two (s : ℕ) :
    (16 : ℝ) ^ s = Real.exp (4 * Real.log 2 * (s : ℝ)) := by
  have h16 : (16 : ℝ) = Real.exp (((4 : ℕ) : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log two_pos]
    norm_num
  rw [h16, ← Real.exp_nat_mul]
  push_cast; congr 1; ring

private lemma card_site4D_dyadicTorusSeq {N₀ : Fin 4 → ℕ} [∀ μ, NeZero (N₀ μ)] :
    ∀ s : ℕ, (Fintype.card (Site4D (dyadicTorusSeq N₀ s)) : ℝ) =
      (Fintype.card (Site4D N₀) : ℝ) * (16 : ℝ) ^ s
  | 0 => by
    change (Fintype.card (Site4D N₀) : ℝ) = (Fintype.card (Site4D N₀) : ℝ) * (16 : ℝ) ^ 0
    ring
  | s + 1 => by
    have hc : Fintype.card (Site4D (dyadicTorusSeq N₀ (s + 1))) =
        16 * Fintype.card (Site4D (dyadicTorusSeq N₀ s)) := by
      rw [card_site4D, card_site4D]
      simp only [Fin.prod_univ_four, dyadicTorusSeq, dyadicGrid]
      ring
    calc (Fintype.card (Site4D (dyadicTorusSeq N₀ (s + 1))) : ℝ)
        = 16 * (Fintype.card (Site4D (dyadicTorusSeq N₀ s)) : ℝ) := by exact_mod_cast hc
      _ = 16 * ((Fintype.card (Site4D N₀) : ℝ) * (16 : ℝ) ^ s) := by
          rw [card_site4D_dyadicTorusSeq s]
      _ = (Fintype.card (Site4D N₀) : ℝ) * (16 : ℝ) ^ (s + 1) := by rw [pow_succ]; ring

/-- **`ISCC1b` (`twoLoop_global_union_diverges_of_slope_mul_lt_four`):**
    1. Whenever `faithfulOneLoopSlope F * δ < 4` (`0 ≤ δ`, `2 * faithfulOneLoopSlope F ≤ β_cross`),
       `|Site4D (dyadicTorusSeq N₀ s)| * exp(-(faithfulTwoLoopBetaSchedule F β_cross 0 s * δ))`
       diverges to `+∞` as `s → ∞`, proving that global fine-torus `L¹` truncation (`16^s` union
       bound) cannot decay along the two-loop schedule;
    2. Certifies `faithfulOneLoopSlope F * (2 * d) < 4` explicitly on `SUNGroup 2` (`δ = 4`) and
       `SUNGroup 3` (`δ = 6`) — even at the global maximum plaquette deficit `2 * d`! -/
theorem twoLoop_global_union_diverges_of_slope_mul_lt_four :
    (∀ {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
        (N₀ : Fin 4 → ℕ) [∀ μ, NeZero (N₀ μ)]
        {β_cross δ : ℝ} (_hβc : 2 * faithfulOneLoopSlope F ≤ β_cross)
        (_hδ_nn : 0 ≤ δ) (_hsl : faithfulOneLoopSlope F * δ < 4),
      Tendsto (fun s : ℕ ↦
        (Fintype.card (Site4D (dyadicTorusSeq N₀ s)) : ℝ) *
          Real.exp (-(faithfulTwoLoopBetaSchedule F β_cross (fun _ ↦ 0) s * δ)))
        atTop atTop) ∧
    faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 (by decide)) * 4 < 4 ∧
    faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (by decide)) * 6 < 4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ d F N₀ _ β_cross δ hβc hδ_nn hsl
    set c₁ := faithfulOneLoopSlope F
    have hc₁_pos : 0 < c₁ := by
      unfold c₁ faithfulOneLoopSlope
      have := F.hc_R_pos; positivity
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hgap : 0 < 4 - c₁ * δ := by linarith
    set γ : ℝ := ((4 - c₁ * δ) / 2) * Real.log 2
    have hγ_pos : 0 < γ := mul_pos (half_pos hgap) hlog2_pos
    set K_log : ℝ := c₁ * (51 / 121 : ℝ) * δ + 1
    have hK_pos : 0 < K_log := by dsimp [K_log]; positivity
    set η : ℝ := ((4 - c₁ * δ) / 2) / K_log
    have hη_pos : 0 < η := div_pos (half_pos hgap) hK_pos
    have hcard_ge1 : (1 : ℝ) ≤ (Fintype.card (Site4D N₀) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Site4D N₀)
    set C₀ : ℝ := β_cross * δ + K_log * (η * (β_cross / c₁) + 1 / η)
    have hlower : ∀ s : ℕ,
        Real.exp (γ * (s : ℝ) - C₀) ≤
          (Fintype.card (Site4D (dyadicTorusSeq N₀ s)) : ℝ) *
            Real.exp (-(faithfulTwoLoopBetaSchedule F β_cross (fun _ ↦ 0) s * δ)) := fun s ↦ by
      rw [card_site4D_dyadicTorusSeq s]
      have h1 : Real.exp (4 * Real.log 2 * (s : ℝ)) *
          Real.exp (-(faithfulTwoLoopBetaSchedule F β_cross (fun _ ↦ 0) s * δ)) ≤
          (Fintype.card (Site4D N₀) : ℝ) * (16 : ℝ) ^ s *
            Real.exp (-(faithfulTwoLoopBetaSchedule F β_cross (fun _ ↦ 0) s * δ)) := by
        rw [sixteen_pow_eq_exp_four_log_two s, mul_assoc ((Fintype.card (Site4D N₀) : ℝ))]
        exact le_mul_of_one_le_left
          (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hcard_ge1
      refine (Real.exp_le_exp.mpr ?_).trans (by
        rwa [← Real.exp_add] at h1)
      set u : ℝ := β_cross / c₁ + (s : ℝ) * Real.log 2
      have hu_ge2 : 2 ≤ u := by
        dsimp [u]
        have h0 : 2 ≤ β_cross / c₁ := (le_div_iff₀ hc₁_pos).mpr hβc
        have hs0 : 0 ≤ (s : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg s) hlog2_pos.le
        linarith
      have hu_pos : 0 < u := lt_of_lt_of_le two_pos hu_ge2
      have hln_le : Real.log u ≤ 2 * Real.sqrt u := by
        have hsx : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
        have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
        have hl : Real.log u = 2 * Real.log (Real.sqrt u) := by
          calc Real.log u = Real.log (Real.sqrt u ^ 2) := by rw [hsq]
            _ = 2 * Real.log (Real.sqrt u) := by rw [Real.log_pow]; ring
        linarith [Real.log_le_sub_one_of_pos hsx]
      have hamgm : 2 * Real.sqrt u ≤ η * u + 1 / η := by
        have hsη : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη_pos
        have hsq_nn : 0 ≤ (Real.sqrt η * Real.sqrt u - 1 / Real.sqrt η) ^ 2 := sq_nonneg _
        have hinv_η : Real.sqrt η * (1 / Real.sqrt η) = 1 := mul_one_div_cancel hsη.ne'
        have hexp_sq : (Real.sqrt η * Real.sqrt u - 1 / Real.sqrt η) ^ 2 =
            η * u - 2 * Real.sqrt u + 1 / η := by
          calc (Real.sqrt η * Real.sqrt u - 1 / Real.sqrt η) ^ 2
              = Real.sqrt η ^ 2 * Real.sqrt u ^ 2 -
                  2 * (Real.sqrt η * (1 / Real.sqrt η)) * Real.sqrt u +
                  1 / Real.sqrt η ^ 2 := by ring
            _ = η * u - 2 * Real.sqrt u + 1 / η := by
                rw [Real.sq_sqrt hη_pos.le, Real.sq_sqrt hu_pos.le, hinv_η, mul_one]
        linarith
      have hln_pos : 0 ≤ Real.log u := (Real.log_pos (lt_of_lt_of_le one_lt_two hu_ge2)).le
      have hlog_term : c₁ * (51 / 121 : ℝ) * Real.log u * δ ≤
          K_log * (η * u + 1 / η) := by
        have hcoeff : c₁ * (51 / 121 : ℝ) * δ ≤ K_log := by dsimp [K_log]; linarith
        calc c₁ * (51 / 121 : ℝ) * Real.log u * δ
            = (c₁ * (51 / 121 : ℝ) * δ) * Real.log u := by ring
          _ ≤ K_log * Real.log u := mul_le_mul_of_nonneg_right hcoeff hln_pos
          _ ≤ K_log * (η * u + 1 / η) :=
              mul_le_mul_of_nonneg_left (hln_le.trans hamgm) hK_pos.le
      have hKη : K_log * η = (4 - c₁ * δ) / 2 := by
        dsimp [η]; exact mul_div_cancel₀ _ hK_pos.ne'
      have hB_def : faithfulTwoLoopBetaSchedule F β_cross (fun _ ↦ 0) s * δ =
          β_cross * δ + (s : ℝ) * (c₁ * δ * Real.log 2) +
            c₁ * (51 / 121 : ℝ) * Real.log u * δ := by
        unfold faithfulTwoLoopBetaSchedule
        dsimp only [c₁, u]
        ring
      rw [hB_def]
      have hK_expand : K_log * (η * u + 1 / η) =
          K_log * (η * (β_cross / c₁) + 1 / η) +
            ((4 - c₁ * δ) / 2) * Real.log 2 * (s : ℝ) := by
        dsimp [u]
        calc K_log * (η * (β_cross / c₁ + (s : ℝ) * Real.log 2) + 1 / η)
            = K_log * (η * (β_cross / c₁) + 1 / η) + (K_log * η) * Real.log 2 * (s : ℝ) := by ring
          _ = K_log * (η * (β_cross / c₁) + 1 / η) +
                ((4 - c₁ * δ) / 2) * Real.log 2 * (s : ℝ) := by rw [hKη]
      dsimp [γ, C₀]
      linarith [hlog_term, hK_expand]
    have hlin_top : Tendsto (fun s : ℕ ↦ γ * (s : ℝ) - C₀) atTop atTop :=
      Filter.tendsto_atTop_add_const_right atTop (-C₀)
        (tendsto_natCast_atTop_atTop.const_mul_atTop hγ_pos)
    exact Filter.tendsto_atTop_mono hlower (Real.tendsto_exp_atTop.comp hlin_top)
  · have hcR := faithful_cR_le_four_mul_dim (sunFaithfulGaugeCarrier 2 (by decide))
    norm_num at hcR
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
    unfold faithfulOneLoopSlope
    have hpos_den : (0 : ℝ) < 24 * Real.pi ^ 2 := by positivity
    have hrew : 11 / (24 * Real.pi ^ 2) * (sunFaithfulGaugeCarrier 2 (by decide)).c_R * 4 =
        (44 * (sunFaithfulGaugeCarrier 2 (by decide)).c_R) / (24 * Real.pi ^ 2) := by ring
    rw [hrew, div_lt_iff₀ hpos_den]
    nlinarith
  · have hcR := faithful_cR_le_four_mul_dim (sunFaithfulGaugeCarrier 3 (by decide))
    norm_num at hcR
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
    unfold faithfulOneLoopSlope
    have hpos_den : (0 : ℝ) < 24 * Real.pi ^ 2 := by positivity
    have hrew : 11 / (24 * Real.pi ^ 2) * (sunFaithfulGaugeCarrier 3 (by decide)).c_R * 6 =
        (66 * (sunFaithfulGaugeCarrier 3 (by decide)).c_R) / (24 * Real.pi ^ 2) := by ring
    rw [hrew, div_lt_iff₀ hpos_den]
    nlinarith

private lemma half_add_nat_le_two_pow : ∀ s : ℕ, (1 / 2 : ℝ) + (s : ℝ) ≤ (2 : ℝ) ^ s
  | 0 => by norm_num
  | s + 1 => by
    have ih := half_add_nat_le_two_pow s
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
    push_cast
    rw [pow_succ]
    linarith

/-- **`ISCC1c` (`dyadic_wrapping_remainder_superexp_decay`):**
    On `dyadicTorusSeq N₀ s`, whenever `8 * Real.log 2 ≤ κ * M₀` (`0 ≤ δ_max`), torus-wrapping
    remainders (`span ≥ 2 ^ s * M₀`) beat the `16 ^ s` fine-volume factor super-exponentially,
    satisfying `≤ |Site4D N₀| * δ_max * Real.exp (-κ * M₀ / 2 - 2 * s)` across all `s : ℕ`
    (discharging `FCBM4b`'s exponential `s`-decay without any `c₁ * δ > 4` requirement). -/
theorem dyadic_wrapping_remainder_superexp_decay
    (N₀ : Fin 4 → ℕ) [∀ μ, NeZero (N₀ μ)]
    {M₀ : ℕ} {κ δ_max : ℝ} (hδ : 0 ≤ δ_max)
    (hκM : 8 * Real.log 2 ≤ κ * (M₀ : ℝ)) (s : ℕ) :
    (Fintype.card (Site4D (dyadicTorusSeq N₀ s)) : ℝ) * δ_max *
        Real.exp (-κ * ((2 ^ s * M₀ : ℕ) : ℝ)) ≤
      (Fintype.card (Site4D N₀) : ℝ) * δ_max *
        Real.exp (-κ * (M₀ : ℝ) / 2 - 2 * (s : ℝ)) := by
  rw [card_site4D_dyadicTorusSeq s]
  have hrew : (Fintype.card (Site4D N₀) : ℝ) * (16 : ℝ) ^ s * δ_max *
      Real.exp (-κ * ((2 ^ s * M₀ : ℕ) : ℝ)) =
      (Fintype.card (Site4D N₀) : ℝ) * δ_max *
        (Real.exp (4 * Real.log 2 * (s : ℝ)) * Real.exp (-κ * ((2 ^ s * M₀ : ℕ) : ℝ))) := by
    rw [sixteen_pow_eq_exp_four_log_two s]; ring
  rw [hrew, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (mul_nonneg (Nat.cast_nonneg _) hδ)
  push_cast
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9; linarith
  have hκM_pos : 0 < κ * (M₀ : ℝ) := by linarith
  have hpow := half_add_nat_le_two_pow s
  have hmul : (κ * (M₀ : ℝ)) * (1 / 2 + (s : ℝ)) ≤ (κ * (M₀ : ℝ)) * (2 : ℝ) ^ s :=
    mul_le_mul_of_nonneg_left hpow hκM_pos.le
  have hκMs : 8 * Real.log 2 * (s : ℝ) ≤ κ * (M₀ : ℝ) * (s : ℝ) :=
    mul_le_mul_of_nonneg_right hκM (Nat.cast_nonneg s)
  nlinarith

end ISCC1

/-! ## Section 2 (`ISCC2`): Exact Chebyshev `H^(-1/2)` Decay & White-Noise Local KP Bound -/

section ISCC2

/-- Symmetric positive-definite matrix inverse square root defined via `ClusterTrace.spectral_data`
    orthogonal diagonalization (`U * diagonal (1 / √ev) * Uᵀ`). -/
def hermitianInvSqrt {I : Type*} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℝ) (hSymm : H.IsSymm) : Matrix I I ℝ :=
  let hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hSymm
  let U := Classical.choose (Aperanton.ClusterTrace.spectral_data H hH)
  U * Matrix.diagonal (fun i ↦ 1 / Real.sqrt (hH.eigenvalues i)) * Uᵀ

private lemma quadFormMat_orth_diag_iscc {I : Type*} [Fintype I] [DecidableEq I]
    {U : Matrix I I ℝ} (hUtU : Uᵀ * U = 1) (lam : I → ℝ) (u : I → ℝ) :
    quadFormMat (U * Matrix.diagonal lam * Uᵀ) (U.mulVec u) =
      ∑ i : I, lam i * (u i) ^ 2 := by
  unfold quadFormMat
  have hm : ∀ i : I,
      (∑ j : I, U.mulVec u i * (U * Matrix.diagonal lam * Uᵀ) i j * U.mulVec u j) =
        U.mulVec u i * ((U * Matrix.diagonal lam * Uᵀ).mulVec (U.mulVec u)) i := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hm]
  change dotProduct (U.mulVec u) ((U * Matrix.diagonal lam * Uᵀ).mulVec (U.mulVec u)) = _
  have hrhs : (U * Matrix.diagonal lam * Uᵀ).mulVec (U.mulVec u) =
      U.mulVec ((Matrix.diagonal lam).mulVec u) := by
    calc (U * Matrix.diagonal lam * Uᵀ).mulVec (U.mulVec u)
        = (U * Matrix.diagonal lam * (Uᵀ * U)).mulVec u := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = U.mulVec ((Matrix.diagonal lam).mulVec u) := by
            rw [hUtU, Matrix.mul_one, Matrix.mulVec_mulVec]
  rw [hrhs, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    hUtU, Matrix.one_mulVec]
  unfold dotProduct
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_diagonal]; ring

private lemma eigenvalues_mem_Icc_of_quadFormMat {I : Type*} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℝ} (hH : H.IsHermitian) {U : Matrix I I ℝ}
    (hUtU : Uᵀ * U = 1) (hspec : H = U * Matrix.diagonal hH.eigenvalues * Uᵀ)
    {c_lo c_hi : ℝ}
    (hco : ∀ v : I → ℝ, c_lo * (∑ i : I, (v i) ^ 2) ≤ quadFormMat H v)
    (hub : ∀ v : I → ℝ, quadFormMat H v ≤ c_hi * (∑ i : I, (v i) ^ 2))
    (i : I) :
    c_lo ≤ hH.eigenvalues i ∧ hH.eigenvalues i ≤ c_hi := by
  let ei : I → ℝ := Pi.single i 1
  have hnorm : (∑ j : I, (U.mulVec ei j) ^ 2) = 1 := by
    have hdp : (∑ j : I, (U.mulVec ei j) ^ 2) = dotProduct (U.mulVec ei) (U.mulVec ei) :=
      Finset.sum_congr rfl fun _ _ ↦ sq _
    rw [hdp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      hUtU, Matrix.one_mulVec]
    unfold dotProduct
    rw [Finset.sum_eq_single i]
    · simp [ei]
    · intro j _ hji; simp [ei, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hq : quadFormMat H (U.mulVec ei) = hH.eigenvalues i := by
    conv_lhs => arg 1; rw [hspec]
    rw [quadFormMat_orth_diag_iscc hUtU hH.eigenvalues ei, Finset.sum_eq_single i]
    · simp [ei]
    · intro j _ hji; simp [ei, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h1 := hco (U.mulVec ei)
  have h2 := hub (U.mulVec ei)
  rw [hnorm, mul_one, hq] at h1 h2
  exact ⟨h1, h2⟩

/-- **`ISCC2a` (`hermitianInvSqrt_symm_and_sq_eq_inv`):**
    For every coercive symmetric `H : Matrix I I ℝ` (`0 < c_lo`), `hermitianInvSqrt H hSymm` is
    symmetric and satisfies `hermitianInvSqrt H hSymm * hermitianInvSqrt H hSymm = H⁻¹` and
    `H * (hermitianInvSqrt H hSymm * hermitianInvSqrt H hSymm) = 1`. -/
theorem hermitianInvSqrt_symm_and_sq_eq_inv
    {I : Type*} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℝ) (hSymm : H.IsSymm)
    {c_lo : ℝ} (hc_lo : 0 < c_lo)
    (hco : ∀ v : I → ℝ, c_lo * (∑ i : I, (v i) ^ 2) ≤ quadFormMat H v) :
    (hermitianInvSqrt H hSymm).IsSymm ∧
      hermitianInvSqrt H hSymm * hermitianInvSqrt H hSymm = H⁻¹ ∧
      H * (hermitianInvSqrt H hSymm * hermitianInvSqrt H hSymm) = 1 := by
  let hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hSymm
  set U := Classical.choose (Aperanton.ClusterTrace.spectral_data H hH)
  obtain ⟨hUhU, hUUh, hspec0⟩ := Classical.choose_spec (Aperanton.ClusterTrace.spectral_data H hH)
  have hUt_eq : Uᴴ = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
  have hUtU : Uᵀ * U = 1 := hUt_eq ▸ hUhU
  have hUUt : U * Uᵀ = 1 := hUt_eq ▸ hUUh
  have hspec : H = U * Matrix.diagonal hH.eigenvalues * Uᵀ := hUt_eq ▸ hspec0
  have hev_pos : ∀ i : I, 0 < hH.eigenvalues i := fun i ↦ by
    let ei : I → ℝ := Pi.single i 1
    have hnorm : (∑ j : I, (U.mulVec ei j) ^ 2) = 1 := by
      have hdp : (∑ j : I, (U.mulVec ei j) ^ 2) = dotProduct (U.mulVec ei) (U.mulVec ei) :=
        Finset.sum_congr rfl fun _ _ ↦ sq _
      rw [hdp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        hUtU, Matrix.one_mulVec]
      unfold dotProduct
      rw [Finset.sum_eq_single i]
      · simp [ei]
      · intro j _ hji; simp [ei, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hq : quadFormMat H (U.mulVec ei) = hH.eigenvalues i := by
      conv_lhs => arg 1; rw [hspec]
      rw [quadFormMat_orth_diag_iscc hUtU hH.eigenvalues ei, Finset.sum_eq_single i]
      · simp [ei]
      · intro j _ hji; simp [ei, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h1 := hco (U.mulVec ei)
    rw [hnorm, mul_one, hq] at h1
    exact lt_of_lt_of_le hc_lo h1
  set D_half := Matrix.diagonal (fun i : I ↦ 1 / Real.sqrt (hH.eigenvalues i))
  set D_inv := Matrix.diagonal (fun i : I ↦ (hH.eigenvalues i)⁻¹)
  have hG_eq : hermitianInvSqrt H hSymm = U * D_half * Uᵀ := rfl
  have hG_symm : (hermitianInvSqrt H hSymm).IsSymm := by
    rw [Matrix.IsSymm, hG_eq, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hD_sq : D_half * D_half = D_inv := by
    dsimp [D_half, D_inv]
    rw [Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
    have hp := (hev_pos i).le
    rw [one_div, ← mul_inv, Real.mul_self_sqrt hp]
  have hsq : hermitianInvSqrt H hSymm * hermitianInvSqrt H hSymm = U * D_inv * Uᵀ := by
    rw [hG_eq]
    calc (U * D_half * Uᵀ) * (U * D_half * Uᵀ)
        = U * D_half * (Uᵀ * U) * D_half * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (D_half * D_half) * Uᵀ := by rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * D_inv * Uᵀ := by rw [hD_sq]
  have hright : H * (U * D_inv * Uᵀ) = 1 := by
    have hD_mul : Matrix.diagonal hH.eigenvalues * D_inv = 1 := by
      dsimp [D_inv]
      rw [Matrix.diagonal_mul_diagonal]
      have h1 : (fun i : I ↦ hH.eigenvalues i * (hH.eigenvalues i)⁻¹) = fun _ ↦ (1 : ℝ) :=
        funext fun i ↦ mul_inv_cancel₀ (hev_pos i).ne'
      rw [h1, Matrix.diagonal_one]
    calc H * (U * D_inv * Uᵀ)
        = U * Matrix.diagonal hH.eigenvalues * (Uᵀ * U) * D_inv * Uᵀ := by
            conv_lhs => arg 1; rw [hspec]
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal hH.eigenvalues * D_inv) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD_mul, Matrix.mul_one, hUUt]
  have hinv : U * D_inv * Uᵀ = H⁻¹ := (Matrix.inv_eq_right_inv hright).symm
  exact ⟨hG_symm, hsq.trans hinv, hsq ▸ hright⟩

private def cBinomSeq (n : ℕ) : ℝ :=
  (Nat.centralBinom n : ℝ) / (4 : ℝ) ^ n

private lemma cBinomSeq_nonneg_and_le_one (n : ℕ) : 0 ≤ cBinomSeq n ∧ cBinomSeq n ≤ 1 := by
  unfold cBinomSeq
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  exact_mod_cast Nat.centralBinom_le_four_pow n

private lemma cBinomSeq_succ_rec (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * cBinomSeq (n + 1) = ((n : ℝ) + 1 / 2) * cBinomSeq n := by
  have hnat : ((n + 1 : ℕ) : ℝ) * (Nat.centralBinom (n + 1) : ℝ) =
      2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold cBinomSeq
  rw [pow_succ, ← mul_div_assoc, hnat]
  have h4 : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  field_simp [h4.ne']
  ring

private lemma cBinomSeq_cauchy_eq_one :
    ∀ m : ℕ, (∑ j ∈ Finset.range (m + 1), cBinomSeq j * cBinomSeq (m - j)) = 1
  | 0 => by simp [cBinomSeq, Nat.centralBinom_zero]
  | m + 1 => by
    let A := ∑ j ∈ Finset.range (m + 2), cBinomSeq j * cBinomSeq (m + 1 - j)
    have hsplit : ((m + 1 : ℕ) : ℝ) * A =
        (∑ j ∈ Finset.range (m + 2), (j : ℝ) * cBinomSeq j * cBinomSeq (m + 1 - j)) +
          (∑ j ∈ Finset.range (m + 2),
            ((m + 1 - j : ℕ) : ℝ) * cBinomSeq j * cBinomSeq (m + 1 - j)) := by
      dsimp [A]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hcast : ((j : ℝ) + ((m + 1 - j : ℕ) : ℝ)) = ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_sub_of_le hj_le
      calc ((m + 1 : ℕ) : ℝ) * (cBinomSeq j * cBinomSeq (m + 1 - j))
          = ((j : ℝ) + ((m + 1 - j : ℕ) : ℝ)) * (cBinomSeq j * cBinomSeq (m + 1 - j)) := by
            rw [hcast]
        _ = (j : ℝ) * cBinomSeq j * cBinomSeq (m + 1 - j) +
              ((m + 1 - j : ℕ) : ℝ) * cBinomSeq j * cBinomSeq (m + 1 - j) := by ring
    have hrefl1 : (∑ j ∈ Finset.range (m + 2),
          ((m + 1 - j : ℕ) : ℝ) * cBinomSeq j * cBinomSeq (m + 1 - j)) =
        ∑ j ∈ Finset.range (m + 2), (j : ℝ) * cBinomSeq j * cBinomSeq (m + 1 - j) := by
      conv_lhs => rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub1 : m + 2 - 1 - j = m + 1 - j := by omega
      have hsub2 : m + 1 - (m + 1 - j) = j := by omega
      rw [hsub1, hsub2]; ring
    have hshift : (∑ j ∈ Finset.range (m + 2), (j : ℝ) * cBinomSeq j * cBinomSeq (m + 1 - j)) =
        ∑ k ∈ Finset.range (m + 1), ((k : ℝ) + 1 / 2) * cBinomSeq k * cBinomSeq (m - k) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsub : m + 1 - (k + 1) = m - k := by omega
      rw [hsub, cBinomSeq_succ_rec k]
    have hrefl2 : (∑ k ∈ Finset.range (m + 1),
          ((k : ℝ) + 1 / 2) * cBinomSeq k * cBinomSeq (m - k)) =
        ∑ k ∈ Finset.range (m + 1),
          (((m - k : ℕ) : ℝ) + 1 / 2) * cBinomSeq k * cBinomSeq (m - k) := by
      conv_rhs => rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h1 : m + 1 - 1 - k = m - k := by omega
      have h2 : m - (m - k) = k := by omega
      rw [h1, h2]; ring
    have htwo : 2 * (∑ k ∈ Finset.range (m + 1),
          ((k : ℝ) + 1 / 2) * cBinomSeq k * cBinomSeq (m - k)) =
        ((m + 1 : ℕ) : ℝ) *
          (∑ k ∈ Finset.range (m + 1), cBinomSeq k * cBinomSeq (m - k)) := by
      calc 2 * (∑ k ∈ Finset.range (m + 1), ((k : ℝ) + 1 / 2) * cBinomSeq k * cBinomSeq (m - k))
          = (∑ k ∈ Finset.range (m + 1), ((k : ℝ) + 1 / 2) * cBinomSeq k * cBinomSeq (m - k)) +
              (∑ k ∈ Finset.range (m + 1),
                (((m - k : ℕ) : ℝ) + 1 / 2) * cBinomSeq k * cBinomSeq (m - k)) := by
            rw [← hrefl2]; ring
        _ = ∑ k ∈ Finset.range (m + 1),
              (((k : ℝ) + ((m - k : ℕ) : ℝ) + 1) * (cBinomSeq k * cBinomSeq (m - k))) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ((m + 1 : ℕ) : ℝ) *
              (∑ k ∈ Finset.range (m + 1), cBinomSeq k * cBinomSeq (m - k)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hc : (k : ℝ) + ((m - k : ℕ) : ℝ) = (m : ℝ) := by
              exact_mod_cast Nat.add_sub_of_le hk_le
            rw [hc]; push_cast; ring
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have heq_mul : ((m + 1 : ℕ) : ℝ) * A = ((m + 1 : ℕ) : ℝ) * 1 := by
      rw [hsplit, hrefl1, hshift, ← two_mul, htwo, cBinomSeq_cauchy_eq_one m]
    exact mul_left_cancel₀ hm1_pos.ne' heq_mul

private def chebPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | n + 2 => 2 * Polynomial.X * chebPoly (n + 1) - chebPoly n

private lemma chebPoly_natDegree_le : ∀ n : ℕ, (chebPoly n).natDegree ≤ n
  | 0 => by simp [chebPoly]
  | 1 => by simp [chebPoly]
  | n + 2 => by
    unfold chebPoly
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · have h2x : (2 * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_mul_le).trans ?_
        simp
      exact Polynomial.natDegree_mul_le.trans
        (by have := chebPoly_natDegree_le (n + 1); omega)
    · have := chebPoly_natDegree_le n; omega

private lemma chebPoly_eval_cos : ∀ (n : ℕ) (θ : ℝ),
    (chebPoly n).eval (Real.cos θ) = Real.cos ((n : ℝ) * θ)
  | 0, θ => by simp [chebPoly]
  | 1, θ => by simp [chebPoly]
  | n + 2, θ => by
    unfold chebPoly
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      chebPoly_eval_cos (n + 1) θ, chebPoly_eval_cos n θ]
    have h1 : ((n + 2 : ℕ) : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    have h2 : (n : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    ring

private lemma matrix_pow_offDiag_eq_zero {I : Type*} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℝ} {dNat : I → I → ℕ}
    (hd_self : ∀ i : I, dNat i i = 0)
    (hd_tri : ∀ i j k : I, dNat i k ≤ dNat i j + dNat j k)
    (hrange : ∀ i j : I, 1 < dNat i j → H i j = 0) :
    ∀ (m : ℕ) (i j : I), m < dNat i j → (H ^ m) i j = 0
  | 0, i, j, hlt => by
    have hne : i ≠ j := fun h ↦ by subst h; rw [hd_self i] at hlt; omega
    simp [hne]
  | m + 1, i, j, hlt => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkj : 1 < dNat k j
    · rw [hrange k j hkj, mul_zero]
    · have hmk : m < dNat i k := by have := hd_tri i k j; omega
      rw [matrix_pow_offDiag_eq_zero hd_self hd_tri hrange m i k hmk, zero_mul]

private lemma matrix_orth_rows_cauchy {I : Type*} [Fintype I] [DecidableEq I]
    {U : Matrix I I ℝ} (hUUt : U * Uᵀ = 1)
    {g : I → ℝ} {M : ℝ} (hM_nn : 0 ≤ M) (hg : ∀ k : I, |g k| ≤ M) (i j : I) :
    |(U * Matrix.diagonal g * Uᵀ) i j| ≤ M := by
  have hrow_sq : ∀ r : I, (∑ k : I, (U r k) ^ 2) = 1 := fun r ↦ by
    have h1 := congrFun (congrFun hUUt r) r
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, ← sq] at h1
    exact h1
  have hent : (U * Matrix.diagonal g * Uᵀ) i j = ∑ k : I, g k * (U i k * U j k) := by
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp; ring
    · intro b _ hbk; simp [hbk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hent]
  have hprod_le : ∀ k : I, |U i k| * |U j k| ≤ ((U i k) ^ 2 + (U j k) ^ 2) / 2 := fun k ↦ by
    have hnn : 0 ≤ (|U i k| - |U j k|) ^ 2 := sq_nonneg _
    nlinarith [sq_abs (U i k), sq_abs (U j k)]
  calc |∑ k : I, g k * (U i k * U j k)|
      ≤ ∑ k : I, |g k * (U i k * U j k)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : I, |g k| * (|U i k| * |U j k|) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_mul]
    _ ≤ ∑ k : I, M * (((U i k) ^ 2 + (U j k) ^ 2) / 2) :=
        Finset.sum_le_sum fun k _ ↦
          mul_le_mul (hg k) (hprod_le k) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hM_nn
    _ = (M / 2) * ((∑ k : I, (U i k) ^ 2) + (∑ k : I, (U j k) ^ 2)) := by
        rw [← Finset.mul_sum]
        simp only [← Finset.sum_div, Finset.sum_add_distrib]
        ring
    _ = M := by rw [hrow_sq i, hrow_sq j]; ring

private lemma orth_diag_pow_eq {I : Type*} [Fintype I] [DecidableEq I]
    {U : Matrix I I ℝ} (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1) (lam : I → ℝ) :
    ∀ r : ℕ, (U * Matrix.diagonal lam * Uᵀ) ^ r = U * Matrix.diagonal (fun k ↦ (lam k) ^ r) * Uᵀ
  | 0 => by simp [Matrix.diagonal_one, hUUt]
  | r + 1 => by
    rw [pow_succ, orth_diag_pow_eq hUtU hUUt lam r]
    calc (U * Matrix.diagonal (fun k ↦ (lam k) ^ r) * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ)
        = U * Matrix.diagonal (fun k ↦ (lam k) ^ r) * (Uᵀ * U) * Matrix.diagonal lam * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun k ↦ (lam k) ^ r) * Matrix.diagonal lam) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun k ↦ (lam k) ^ (r + 1)) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            simp_rw [pow_succ]

private def chebXPoly (c_lo c_hi : ℝ) : Polynomial ℝ :=
  Polynomial.C ((c_hi + c_lo) / (c_hi - c_lo)) -
    Polynomial.C (2 / (c_hi - c_lo)) * Polynomial.X

private def chebTermPoly (q c_lo c_hi : ℝ) (m j : ℕ) : Polynomial ℝ :=
  Polynomial.C (cBinomSeq j * cBinomSeq (m - j) * q ^ m) *
    (chebPoly (Nat.dist j (m - j))).comp (chebXPoly c_lo c_hi)

private def chebInvSqrtPoly (S q c_lo c_hi : ℝ) (d : ℕ) : Polynomial ℝ :=
  Polynomial.C (1 / S) *
    ∑ m ∈ Finset.range d, ∑ j ∈ Finset.range (m + 1), chebTermPoly q c_lo c_hi m j

private lemma chebInvSqrtPoly_zero (S q c_lo c_hi : ℝ) :
    chebInvSqrtPoly S q c_lo c_hi 0 = 0 := by
  simp [chebInvSqrtPoly]

private lemma chebInvSqrtPoly_natDegree_lt (S q c_lo c_hi : ℝ) {d : ℕ} (hd1 : 1 ≤ d) :
    (chebInvSqrtPoly S q c_lo c_hi d).natDegree < d := by
  have hxPoly_deg : (chebXPoly c_lo c_hi).natDegree ≤ 1 := by
    unfold chebXPoly
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact Polynomial.natDegree_mul_le.trans (by simp)
  unfold chebInvSqrtPoly
  refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
  simp only [Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
  rw [Finset.fold_max_lt]
  refine ⟨hd1, fun m hm ↦ (Polynomial.natDegree_sum_le _ _).trans_lt ?_⟩
  have hm_lt : m < d := Finset.mem_range.mp hm
  rw [Finset.fold_max_lt]
  refine ⟨hd1, fun j hj ↦ ?_⟩
  have _hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  unfold chebTermPoly
  refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
  simp only [Polynomial.natDegree_C, zero_add]
  have hc_deg := Polynomial.natDegree_comp_le
    (p := chebPoly (Nat.dist j (m - j))) (q := chebXPoly c_lo c_hi)
  have hch := chebPoly_natDegree_le (Nat.dist j (m - j))
  have hdist_le : Nat.dist j (m - j) ≤ m := by unfold Nat.dist; omega
  have hmul_le : (chebPoly (Nat.dist j (m - j))).natDegree *
      (chebXPoly c_lo c_hi).natDegree ≤ m := by
    calc (chebPoly (Nat.dist j (m - j))).natDegree * (chebXPoly c_lo c_hi).natDegree
        ≤ Nat.dist j (m - j) * 1 := Nat.mul_le_mul hch hxPoly_deg
      _ ≤ m := by omega
  exact lt_of_le_of_lt hc_deg (lt_of_le_of_lt hmul_le hm_lt)

private lemma chebInvSqrtPoly_eval_eq (S q c_lo c_hi lam θ : ℝ) (d : ℕ)
    (hcos : Real.cos θ = (chebXPoly c_lo c_hi).eval lam) :
    (chebInvSqrtPoly S q c_lo c_hi d).eval lam =
      (1 / S) * ∑ m ∈ Finset.range d, ∑ j ∈ Finset.range (m + 1),
        cBinomSeq j * cBinomSeq (m - j) * q ^ m * Real.cos ((Nat.dist j (m - j) : ℝ) * θ) := by
  unfold chebInvSqrtPoly chebTermPoly
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
    Polynomial.eval_comp]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← hcos, chebPoly_eval_cos]

private lemma cheb_binomial_term_re (q θ : ℝ) {m j : ℕ} (hj_le : j ≤ m) :
    let z : ℂ := (q : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    (((cBinomSeq j : ℂ) * z ^ j) * ((cBinomSeq (m - j) : ℂ) * (star z) ^ (m - j))).re =
      cBinomSeq j * cBinomSeq (m - j) * q ^ m * Real.cos ((Nat.dist j (m - j) : ℝ) * θ) := by
  intro z
  have hzs : star z = (q : ℂ) * Complex.exp ((-(θ : ℂ)) * Complex.I) := by
    change (starRingEnd ℂ) ((q : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = _
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp [Complex.conj_ofReal]
  have hphase : z ^ j * (star z) ^ (m - j) =
      (q ^ m : ℂ) * Complex.exp (((((j : ℝ) - ((m - j : ℕ) : ℝ)) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [hzs]
    dsimp only [z]
    rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    calc ((q : ℂ) ^ j * Complex.exp ((j : ℂ) * ((θ : ℂ) * Complex.I))) *
          ((q : ℂ) ^ (m - j) * Complex.exp (((m - j : ℕ) : ℂ) * (-(θ : ℂ) * Complex.I)))
        = ((q : ℂ) ^ j * (q : ℂ) ^ (m - j)) *
            (Complex.exp ((j : ℂ) * ((θ : ℂ) * Complex.I)) *
              Complex.exp (((m - j : ℕ) : ℂ) * (-(θ : ℂ) * Complex.I))) := by ring
      _ = (q ^ m : ℂ) *
            Complex.exp (((((j : ℝ) - ((m - j : ℕ) : ℝ)) * θ : ℝ) : ℂ) * Complex.I) := by
          rw [← pow_add, Nat.add_sub_of_le hj_le, ← Complex.exp_add]
          push_cast; congr 2; ring
  have hcos_dist : Real.cos (((j : ℝ) - ((m - j : ℕ) : ℝ)) * θ) =
      Real.cos ((Nat.dist j (m - j) : ℝ) * θ) := by
    rcases le_total j (m - j) with hle | hge
    · have hd_eq : (Nat.dist j (m - j) : ℝ) = ((m - j : ℕ) : ℝ) - (j : ℝ) := by
        rw [Nat.dist_eq_sub_of_le hle, Nat.cast_sub hle]
      rw [hd_eq, ← Real.cos_neg]; congr 1; ring
    · have hd_eq : (Nat.dist j (m - j) : ℝ) = (j : ℝ) - ((m - j : ℕ) : ℝ) := by
        rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hge, Nat.cast_sub hge]
      rw [hd_eq]
  have hprod : ((cBinomSeq j : ℂ) * z ^ j) * ((cBinomSeq (m - j) : ℂ) * (star z) ^ (m - j)) =
      ((cBinomSeq j * cBinomSeq (m - j) * q ^ m : ℝ) : ℂ) *
        Complex.exp (((((j : ℝ) - ((m - j : ℕ) : ℝ)) * θ : ℝ) : ℂ) * Complex.I) := by
    calc ((cBinomSeq j : ℂ) * z ^ j) * ((cBinomSeq (m - j) : ℂ) * (star z) ^ (m - j))
        = (cBinomSeq j : ℂ) * (cBinomSeq (m - j) : ℂ) * (z ^ j * (star z) ^ (m - j)) := by ring
      _ = ((cBinomSeq j * cBinomSeq (m - j) * q ^ m : ℝ) : ℂ) *
            Complex.exp (((((j : ℝ) - ((m - j : ℕ) : ℝ)) * θ : ℝ) : ℂ) * Complex.I) := by
          rw [hphase]; push_cast; ring
  rw [hprod, Complex.exp_mul_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero, hcos_dist]

private def chebCoeffSeq (q θ : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1),
    cBinomSeq j * cBinomSeq (m - j) * q ^ m * Real.cos ((Nat.dist j (m - j) : ℝ) * θ)

private lemma cBinom_unitDisk_tsum_sq {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ (cBinomSeq n : ℂ) * z ^ n) ∧
    (∑' n : ℕ, (cBinomSeq n : ℂ) * z ^ n) *
      (∑' n : ℕ, (cBinomSeq n : ℂ) * z ^ n) = (1 - z)⁻¹ := by
  have hF_summ : Summable (fun n : ℕ ↦ (cBinomSeq n : ℂ) * z ^ n) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hz) fun n ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (cBinomSeq_nonneg_and_le_one n).1]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) n) (cBinomSeq_nonneg_and_le_one n).2
  refine ⟨hF_summ, ?_⟩
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hF_summ.norm hF_summ.norm]
  have hterm_eq : ∀ m : ℕ,
      (∑ j ∈ Finset.range (m + 1),
        ((cBinomSeq j : ℂ) * z ^ j) * ((cBinomSeq (m - j) : ℂ) * z ^ (m - j))) = z ^ m := by
    intro m
    have hz_pow : ∀ j ∈ Finset.range (m + 1),
        ((cBinomSeq j : ℂ) * z ^ j) * ((cBinomSeq (m - j) : ℂ) * z ^ (m - j)) =
          ((cBinomSeq j * cBinomSeq (m - j) : ℝ) : ℂ) * z ^ m := fun j hj ↦ by
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      push_cast
      calc ((cBinomSeq j : ℂ) * z ^ j) * ((cBinomSeq (m - j) : ℂ) * z ^ (m - j))
          = (cBinomSeq j : ℂ) * (cBinomSeq (m - j) : ℂ) * (z ^ j * z ^ (m - j)) := by ring
        _ = (cBinomSeq j : ℂ) * (cBinomSeq (m - j) : ℂ) * z ^ m := by
            rw [← pow_add, Nat.add_sub_of_le hj_le]
    rw [Finset.sum_congr rfl hz_pow, ← Finset.sum_mul]
    have hsum1 : (∑ j ∈ Finset.range (m + 1),
        ((cBinomSeq j * cBinomSeq (m - j) : ℝ) : ℂ)) = 1 := by
      exact_mod_cast cBinomSeq_cauchy_eq_one m
    rw [hsum1, one_mul]
  simp_rw [hterm_eq]
  exact tsum_geometric_of_norm_lt_one hz

private lemma chebCoeffSeq_abs_and_tsum {q : ℝ} (hq_pos : 0 < q) (hq_lt1 : q < 1) (θ : ℝ) :
    (∀ m : ℕ, |chebCoeffSeq q θ m| ≤ q ^ m) ∧
    Summable (chebCoeffSeq q θ) ∧
    (∑' m : ℕ, chebCoeffSeq q θ m) =
      ‖1 - (q : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖⁻¹ := by
  have hg_abs : ∀ m : ℕ, |chebCoeffSeq q θ m| ≤ q ^ m := fun m ↦ by
    unfold chebCoeffSeq
    calc |∑ j ∈ Finset.range (m + 1),
          cBinomSeq j * cBinomSeq (m - j) * q ^ m * Real.cos ((Nat.dist j (m - j) : ℝ) * θ)|
        ≤ ∑ j ∈ Finset.range (m + 1),
            |cBinomSeq j * cBinomSeq (m - j) * q ^ m *
              Real.cos ((Nat.dist j (m - j) : ℝ) * θ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (m + 1), cBinomSeq j * cBinomSeq (m - j) * q ^ m := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hnn : 0 ≤ cBinomSeq j * cBinomSeq (m - j) * q ^ m :=
            mul_nonneg (mul_nonneg (cBinomSeq_nonneg_and_le_one j).1
              (cBinomSeq_nonneg_and_le_one (m - j)).1) (pow_nonneg hq_pos.le m)
          rw [abs_mul, abs_of_nonneg hnn]
          exact mul_le_of_le_one_right hnn (Real.abs_cos_le_one _)
      _ = q ^ m := by rw [← Finset.sum_mul, cBinomSeq_cauchy_eq_one m, one_mul]
  have hg_summ : Summable (chebCoeffSeq q θ) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one hq_pos.le hq_lt1) fun m ↦ by
      rw [Real.norm_eq_abs]; exact hg_abs m
  refine ⟨hg_abs, hg_summ, ?_⟩
  let z : ℂ := (q : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz_norm : ‖z‖ = q := by
    dsimp [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq_pos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  obtain ⟨hF_summ, hfz_sq⟩ := cBinom_unitDisk_tsum_sq (hz_norm.trans_lt hq_lt1)
  obtain ⟨hFs_summ, _⟩ :=
    cBinom_unitDisk_tsum_sq (z := star z) (by rw [norm_star, hz_norm]; exact hq_lt1)
  set fz : ℂ := ∑' n : ℕ, (cBinomSeq n : ℂ) * z ^ n
  have hstar_fz : (∑' n : ℕ, (cBinomSeq n : ℂ) * (star z) ^ n) = star fz := by
    dsimp only [fz]
    rw [Complex.star_def, Complex.conj_tsum]
    exact tsum_congr fun n ↦ by simp [Complex.conj_ofReal]
  have hcau2 := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hF_summ.norm hFs_summ.norm
  rw [hstar_fz] at hcau2
  let C_m (m : ℕ) : ℂ :=
    ∑ j ∈ Finset.range (m + 1),
      ((cBinomSeq j : ℂ) * z ^ j) * ((cBinomSeq (m - j) : ℂ) * (star z) ^ (m - j))
  have hCm_summ : Summable C_m := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one hq_pos.le hq_lt1) fun m ↦ ?_
    dsimp [C_m]
    calc ‖∑ j ∈ Finset.range (m + 1),
          ((cBinomSeq j : ℂ) * z ^ j) * ((cBinomSeq (m - j) : ℂ) * (star z) ^ (m - j))‖
        ≤ ∑ j ∈ Finset.range (m + 1),
            ‖((cBinomSeq j : ℂ) * z ^ j) * ((cBinomSeq (m - j) : ℂ) * (star z) ^ (m - j))‖ :=
          norm_sum_le _ _
      _ = ∑ j ∈ Finset.range (m + 1), cBinomSeq j * cBinomSeq (m - j) * q ^ m := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_star, hz_norm,
            Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (cBinomSeq_nonneg_and_le_one j).1,
            Real.norm_of_nonneg (cBinomSeq_nonneg_and_le_one (m - j)).1]
          calc (cBinomSeq j * q ^ j) * (cBinomSeq (m - j) * q ^ (m - j))
              = cBinomSeq j * cBinomSeq (m - j) * (q ^ j * q ^ (m - j)) := by ring
            _ = cBinomSeq j * cBinomSeq (m - j) * q ^ m := by
                rw [← pow_add, Nat.add_sub_of_le hj_le]
      _ = q ^ m := by rw [← Finset.sum_mul, cBinomSeq_cauchy_eq_one m, one_mul]
  have hCm_re : ∀ m : ℕ, (C_m m).re = chebCoeffSeq q θ m := fun m ↦ by
    dsimp only [C_m, chebCoeffSeq]
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun j hj ↦
      cheb_binomial_term_re q θ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hre_sum := (Complex.reCLM.map_tsum hCm_summ).symm
  change (∑' m : ℕ, (C_m m).re) = (∑' m : ℕ, C_m m).re at hre_sum
  simp_rw [hCm_re] at hre_sum
  rw [hre_sum, ← hcau2]
  have hfzfzs : (fz * star fz).re = ‖fz‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.mul_re]
  have hmul_norm : ‖fz * fz‖ = ‖fz‖ ^ 2 := by rw [norm_mul, sq]
  rw [hfz_sq, norm_inv] at hmul_norm
  rw [hfzfzs, ← hmul_norm]

private lemma joukowski_norm_one_sub_sq {c_lo c_hi lam θ : ℝ}
    (hc_lo : 0 < c_lo) (hlt : c_lo < c_hi)
    (hcos : Real.cos θ = (chebXPoly c_lo c_hi).eval lam) :
    let S : ℝ := (Real.sqrt c_hi + Real.sqrt c_lo) / 2
    let q : ℝ := (Real.sqrt c_hi - Real.sqrt c_lo) / (Real.sqrt c_hi + Real.sqrt c_lo)
    ‖1 - (q : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 = lam / S ^ 2 := by
  intro S q
  have hc_hi : 0 < c_hi := lt_trans hc_lo hlt
  have hsc_lo : 0 < Real.sqrt c_lo := Real.sqrt_pos.mpr hc_lo
  have hsc_hi : 0 < Real.sqrt c_hi := Real.sqrt_pos.mpr hc_hi
  have hS_pos : 0 < S := by dsimp [S]; linarith
  set x : ℝ := (chebXPoly c_lo c_hi).eval lam
  have hx_eq : x = ((c_hi + c_lo) - 2 * lam) / (c_hi - c_lo) := by
    dsimp [x, chebXPoly]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hdiff_ne : c_hi - c_lo ≠ 0 := (sub_pos.mpr hlt).ne'
    field_simp [hdiff_ne]
  let z : ℂ := (q : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz_re_im : (1 - z).re = 1 - q * Real.cos θ ∧ (1 - z).im = -(q * Real.sin θ) := by
    dsimp [z]
    rw [Complex.exp_mul_I]
    simp [Complex.mul_re, Complex.mul_im,
      Complex.cos_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  change ‖1 - z‖ ^ 2 = lam / S ^ 2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hz_re_im.1, hz_re_im.2, ← sq, ← sq]
  have htrig : (1 - q * Real.cos θ) ^ 2 + (-(q * Real.sin θ)) ^ 2 =
      1 + q ^ 2 - 2 * q * x := by
    have hcs := Real.cos_sq_add_sin_sq θ
    calc (1 - q * Real.cos θ) ^ 2 + (-(q * Real.sin θ)) ^ 2
        = 1 - 2 * q * Real.cos θ + q ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = 1 + q ^ 2 - 2 * q * x := by rw [hcs, hcos]; ring
  rw [htrig, eq_div_iff (sq_pos_of_pos hS_pos).ne']
  have hsum_ne : Real.sqrt c_hi + Real.sqrt c_lo ≠ 0 := (add_pos hsc_hi hsc_lo).ne'
  have hS1 : S ^ 2 * (1 + q ^ 2) = (c_hi + c_lo) / 2 := by
    dsimp [S, q]
    field_simp [hsum_ne]
    nlinarith [Real.sq_sqrt hc_hi.le, Real.sq_sqrt hc_lo.le]
  have hS2 : S ^ 2 * (2 * q) = (c_hi - c_lo) / 2 := by
    dsimp [S, q]
    field_simp [hsum_ne]
    nlinarith [Real.sq_sqrt hc_hi.le, Real.sq_sqrt hc_lo.le]
  have hx_lin : ((c_hi + c_lo) / 2) - ((c_hi - c_lo) / 2) * x = lam := by
    rw [hx_eq]
    have hdiff_ne : c_hi - c_lo ≠ 0 := (sub_pos.mpr hlt).ne'
    field_simp [hdiff_ne]; ring
  linear_combination hS1 - x * hS2 + hx_lin

private lemma inv_sqrt_cheb_poly_approx {c_lo c_hi : ℝ}
    (hc_lo : 0 < c_lo) (hlt : c_lo < c_hi) (d : ℕ) :
    ∃ P : Polynomial ℝ,
      (d = 0 → P = 0) ∧
      (1 ≤ d → P.natDegree < d) ∧
      ∀ lam ∈ Set.Icc c_lo c_hi,
        |1 / Real.sqrt lam - P.eval lam| ≤
          (1 / Real.sqrt c_lo) * Real.exp (-demkoMossSmithRate c_lo c_hi * (d : ℝ)) := by
  have hc_hi : 0 < c_hi := lt_trans hc_lo hlt
  have hsc_lo : 0 < Real.sqrt c_lo := Real.sqrt_pos.mpr hc_lo
  have hsc_hi : 0 < Real.sqrt c_hi := Real.sqrt_pos.mpr hc_hi
  have hsc_lt : Real.sqrt c_lo < Real.sqrt c_hi := Real.sqrt_lt_sqrt hc_lo.le hlt
  set S : ℝ := (Real.sqrt c_hi + Real.sqrt c_lo) / 2
  set q : ℝ := (Real.sqrt c_hi - Real.sqrt c_lo) / (Real.sqrt c_hi + Real.sqrt c_lo)
  have hS_pos : 0 < S := by dsimp [S]; linarith
  have hq_pos : 0 < q := div_pos (by linarith) (by linarith)
  have hq_lt1 : q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hS1q : S * (1 - q) = Real.sqrt c_lo := by
    dsimp [S, q]
    have hsum_ne : Real.sqrt c_hi + Real.sqrt c_lo ≠ 0 := (add_pos hsc_hi hsc_lo).ne'
    field_simp [hsum_ne]; ring
  have hq_pow : q ^ d = Real.exp (-demkoMossSmithRate c_lo c_hi * (d : ℝ)) := by
    have hq_exp : q = Real.exp (-demkoMossSmithRate c_lo c_hi) := by
      unfold demkoMossSmithRate
      have hrat_pos : 0 < (Real.sqrt c_hi + Real.sqrt c_lo) /
          (Real.sqrt c_hi - Real.sqrt c_lo) :=
        div_pos (add_pos hsc_hi hsc_lo) (sub_pos.mpr hsc_lt)
      rw [Real.exp_neg, Real.exp_log hrat_pos, inv_div]
    rw [hq_exp, ← Real.exp_nat_mul]
    congr 1; ring
  refine ⟨chebInvSqrtPoly S q c_lo c_hi d,
    fun hd0 ↦ by subst hd0; exact chebInvSqrtPoly_zero S q c_lo c_hi,
    fun hd1 ↦ chebInvSqrtPoly_natDegree_lt S q c_lo c_hi hd1,
    fun lam ⟨hlam_lo, hlam_hi⟩ ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le hc_lo hlam_lo
  set x : ℝ := (chebXPoly c_lo c_hi).eval lam
  have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 := by
    have hx_eq : x = ((c_hi + c_lo) - 2 * lam) / (c_hi - c_lo) := by
      dsimp [x, chebXPoly]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have hdiff_ne : c_hi - c_lo ≠ 0 := (sub_pos.mpr hlt).ne'
      field_simp [hdiff_ne]
    rw [hx_eq]
    have hdiff_pos : 0 < c_hi - c_lo := sub_pos.mpr hlt
    exact ⟨(le_div_iff₀ hdiff_pos).mpr (by linarith),
      (div_le_iff₀ hdiff_pos).mpr (by linarith)⟩
  set θ : ℝ := Real.arccos x
  have hcos_θ : Real.cos θ = x := Real.cos_arccos hx_mem.1 hx_mem.2
  obtain ⟨hg_abs, hg_summ, hg_tsum0⟩ := chebCoeffSeq_abs_and_tsum hq_pos hq_lt1 θ
  have hone_sub_sq := joukowski_norm_one_sub_sq hc_lo hlt hcos_θ
  have hone_sub_eq : ‖1 - (q : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ =
      Real.sqrt lam / S := by
    have hnn_l : 0 ≤ ‖1 - (q : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := norm_nonneg _
    have hpos_r : 0 < Real.sqrt lam / S := div_pos (Real.sqrt_pos.mpr hlam_pos) hS_pos
    have hsq_r : (Real.sqrt lam / S) ^ 2 = lam / S ^ 2 := by
      rw [div_pow, Real.sq_sqrt hlam_pos.le]
    nlinarith [hone_sub_sq, hsq_r, hnn_l, hpos_r]
  have htsum_gm : (∑' m : ℕ, chebCoeffSeq q θ m) = S / Real.sqrt lam := by
    rw [hg_tsum0, hone_sub_eq, inv_div]
  have hP_eval : (chebInvSqrtPoly S q c_lo c_hi d).eval lam =
      (1 / S) * ∑ m ∈ Finset.range d, chebCoeffSeq q θ m :=
    chebInvSqrtPoly_eval_eq S q c_lo c_hi lam θ d hcos_θ
  have h1_sqrt : 1 / Real.sqrt lam = (1 / S) * ∑' m : ℕ, chebCoeffSeq q θ m := by
    rw [htsum_gm]; field_simp [hS_pos.ne']
  have hsplit_tsum := hg_summ.sum_add_tsum_nat_add d
  have hdiff : 1 / Real.sqrt lam - (chebInvSqrtPoly S q c_lo c_hi d).eval lam =
      (1 / S) * ∑' m : ℕ, chebCoeffSeq q θ (m + d) := by
    rw [h1_sqrt, hP_eval, ← hsplit_tsum]; ring
  rw [hdiff, abs_mul, abs_of_pos (one_div_pos.mpr hS_pos)]
  have htail_summ : Summable (fun m : ℕ ↦ chebCoeffSeq q θ (m + d)) :=
    hg_summ.comp_injective (add_left_injective d)
  have hmaj_summ : Summable (fun m : ℕ ↦ q ^ d * q ^ m) :=
    (summable_geometric_of_lt_one hq_pos.le hq_lt1).mul_left (q ^ d)
  have htail_le : |∑' m : ℕ, chebCoeffSeq q θ (m + d)| ≤ q ^ d / (1 - q) := by
    calc |∑' m : ℕ, chebCoeffSeq q θ (m + d)|
        ≤ ∑' m : ℕ, |chebCoeffSeq q θ (m + d)| := by
          simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm htail_summ.norm
      _ ≤ ∑' m : ℕ, (q ^ d * q ^ m) :=
          htail_summ.abs.tsum_le_tsum
            (fun m ↦ (hg_abs (m + d)).trans_eq (by rw [pow_add, mul_comm])) hmaj_summ
      _ = q ^ d * (1 - q)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt1]
      _ = q ^ d / (1 - q) := div_eq_mul_inv _ _
  calc (1 / S) * |∑' m : ℕ, chebCoeffSeq q θ (m + d)|
      ≤ (1 / S) * (q ^ d / (1 - q)) :=
        mul_le_mul_of_nonneg_left htail_le (one_div_pos.mpr hS_pos).le
    _ = q ^ d / (S * (1 - q)) := by
        rw [one_div_mul_eq_div, div_right_comm, div_div]
    _ = (1 / Real.sqrt c_lo) * Real.exp (-demkoMossSmithRate c_lo c_hi * (d : ℝ)) :=
        (congrArg₂ (· / ·) hq_pow hS1q).trans (one_div_mul_eq_div _ _).symm

/-- **`ISCC2b` (`hermitianInvSqrt_chebyshev_exp_decay`):**
    Exact Demko–Moss–Smith Chebyshev off-diagonal exponential decay of `hermitianInvSqrt H hSymm`
    for every coercive symmetric range-`1` matrix `H : Matrix I I ℝ`:
    `|(hermitianInvSqrt H hSymm) i j| ≤ (1 / √c_lo) * exp(-demkoMossSmithRate c_lo c_hi * d)`.
-/
theorem hermitianInvSqrt_chebyshev_exp_decay
    {I : Type*} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℝ) (hSymm : H.IsSymm)
    {c_lo c_hi : ℝ} (hc_lo : 0 < c_lo) (hle : c_lo ≤ c_hi)
    (hco : ∀ v : I → ℝ, c_lo * (∑ i : I, (v i) ^ 2) ≤ quadFormMat H v)
    (hub : ∀ v : I → ℝ, quadFormMat H v ≤ c_hi * (∑ i : I, (v i) ^ 2))
    (dNat : I → I → ℕ)
    (hd_self : ∀ i : I, dNat i i = 0)
    (hd_tri : ∀ i j k : I, dNat i k ≤ dNat i j + dNat j k)
    (hrange : ∀ i j : I, 1 < dNat i j → H i j = 0)
    (i j : I) :
    |(hermitianInvSqrt H hSymm) i j| ≤
      (1 / Real.sqrt c_lo) * Real.exp (-demkoMossSmithRate c_lo c_hi * (dNat i j : ℝ)) := by
  let hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hSymm
  set U := Classical.choose (Aperanton.ClusterTrace.spectral_data H hH)
  obtain ⟨hUhU, hUUh, hspec0⟩ := Classical.choose_spec (Aperanton.ClusterTrace.spectral_data H hH)
  have hUt_eq : Uᴴ = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
  have hUtU : Uᵀ * U = 1 := hUt_eq ▸ hUhU
  have hUUt : U * Uᵀ = 1 := hUt_eq ▸ hUUh
  have hspec : H = U * Matrix.diagonal hH.eigenvalues * Uᵀ := hUt_eq ▸ hspec0
  have hev_mem : ∀ k : I, hH.eigenvalues k ∈ Set.Icc c_lo c_hi :=
    fun k ↦ eigenvalues_mem_Icc_of_quadFormMat hH hUtU hspec hco hub k
  have hsc_lo : 0 < Real.sqrt c_lo := Real.sqrt_pos.mpr hc_lo
  have hG_eq : hermitianInvSqrt H hSymm =
      U * Matrix.diagonal (fun k ↦ 1 / Real.sqrt (hH.eigenvalues k)) * Uᵀ := rfl
  rcases eq_or_lt_of_le hle with rfl | hlt
  · have hev_const : (fun k : I ↦ 1 / Real.sqrt (hH.eigenvalues k)) =
        fun _ ↦ 1 / Real.sqrt c_lo := funext fun k ↦ by
      have hk_eq : hH.eigenvalues k = c_lo := le_antisymm (hev_mem k).2 (hev_mem k).1
      rw [hk_eq]
    have hscalar : hermitianInvSqrt H hSymm = (1 / Real.sqrt c_lo) • (1 : Matrix I I ℝ) := by
      rw [hG_eq, hev_const, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hUUt]
    rw [hscalar]
    by_cases hij : i = j
    · subst hij
      simp [hd_self i, abs_of_pos hsc_lo]
    · simp only [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero, abs_zero]
      positivity
  · obtain ⟨P, hP0, hPdeg, hP_err⟩ := inv_sqrt_cheb_poly_approx hc_lo hlt (dNat i j)
    let P_mat : Matrix I I ℝ := ∑ r ∈ Finset.range (dNat i j), (P.coeff r) • (H ^ r)
    have hPmat_ij : P_mat i j = 0 := by
      dsimp [P_mat]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [matrix_pow_offDiag_eq_zero hd_self hd_tri hrange r i j (Finset.mem_range.mp hr),
        mul_zero]
    have hP_sum_eval : ∀ x : ℝ, P.eval x = ∑ r ∈ Finset.range (dNat i j), P.coeff r * x ^ r := by
      intro x
      rcases Nat.eq_zero_or_pos (dNat i j) with hd0 | hd_pos
      · rw [hP0 hd0, hd0]; simp
      · rw [Polynomial.eval_eq_sum_range' (hPdeg hd_pos)]
    have hPmat_diag : P_mat = U * Matrix.diagonal (fun k ↦ P.eval (hH.eigenvalues k)) * Uᵀ := by
      dsimp [P_mat]
      have hterm : ∀ r : ℕ, (P.coeff r) • (H ^ r) =
          U * Matrix.diagonal (fun k ↦ P.coeff r * (hH.eigenvalues k) ^ r) * Uᵀ := fun r ↦ by
        conv_lhs => arg 2; arg 1; rw [hspec]
        rw [orth_diag_pow_eq hUtU hUUt hH.eigenvalues r]
        ext a b
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply,
          Matrix.transpose_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        by_cases hkl : l = k
        · subst hkl
          simp only [↓reduceIte]
          ring
        · simp [hkl]
      simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
      congr 2
      ext a b
      by_cases hab : a = b
      · subst hab; simp [Matrix.sum_apply, hP_sum_eval]
      · simp [Matrix.sum_apply, hab]
    have hdiff_diag : hermitianInvSqrt H hSymm - P_mat =
        U * Matrix.diagonal
          (fun k ↦ 1 / Real.sqrt (hH.eigenvalues k) - P.eval (hH.eigenvalues k)) * Uᵀ := by
      rw [hG_eq, hPmat_diag, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    have hij_eq : (hermitianInvSqrt H hSymm) i j =
        (hermitianInvSqrt H hSymm - P_mat) i j := by
      rw [Matrix.sub_apply, hPmat_ij, sub_zero]
    rw [hij_eq, hdiff_diag]
    exact matrix_orth_rows_cauchy hUUt (by positivity)
      (fun k ↦ hP_err (hH.eigenvalues k) (hev_mem k)) i j

private lemma nonTreeHessMat_isSymm_iscc {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (a β : ℝ) : (β • nonTreeHessMat Nc a).IsSymm := by
  have hH := nonTreeHessMat_isHermitian Nc a
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hH
  rw [Matrix.IsSymm, Matrix.transpose_smul, hH]

private lemma torusPairDist4D_self_and_tri {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] :
    (∀ x : Site4D Nc, torusPairDist4D x x = 0) ∧
      (∀ x y z : Site4D Nc, torusPairDist4D x z ≤ torusPairDist4D x y + torusPairDist4D y z) := by
  refine ⟨fun x ↦ ?_, fun x y z ↦ ?_⟩
  · unfold torusPairDist4D
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun μ _ ↦ by
      unfold torusTimeDist; rw [Nat.dist_self]; omega)
  · unfold torusPairDist4D
    refine Finset.sup_le fun μ _ ↦ ?_
    have htri := torusTimeDist_triangle (ZMod.val_lt (x μ)) (ZMod.val_lt (y μ)) (ZMod.val_lt (z μ))
    have h1 := Finset.le_sup (f := fun ρ : Fin 4 ↦ torusTimeDist (Nc ρ) (x ρ).val (y ρ).val)
      (Finset.mem_univ μ)
    have h2 := Finset.le_sup (f := fun ρ : Fin 4 ↦ torusTimeDist (Nc ρ) (y ρ).val (z ρ).val)
      (Finset.mem_univ μ)
    omega

/-- **`ISCC2c` (`nonTreeHessMat_invSqrt_sharp_decay`):**
    Specializes `ISCC2a`–`ISCC2b` to `β • nonTreeHessMat Nc a` (`0 < a`, `0 < β`), proving
    `(H^(-1/2)) ^ 2 = (β • nonTreeHessMat Nc a)⁻¹` and off-diagonal exponential decay at rate
    `2 * sharpNonTreeCTRate a` (`≥ 1 / 150` at `aBlockUV = 8`, `4 ×` faster than
    `sharpNonTreeCTRate aBlockUV / 2`). -/
theorem nonTreeHessMat_invSqrt_sharp_decay
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    let H := β • nonTreeHessMat Nc a
    let hSymm : H.IsSymm := nonTreeHessMat_isSymm_iscc a β
    (hermitianInvSqrt H hSymm).IsSymm ∧
    hermitianInvSqrt H hSymm * hermitianInvSqrt H hSymm = H⁻¹ ∧
    (∀ i j : Site4D Nc × CellNonTreeIdx,
      |(hermitianInvSqrt H hSymm) i j| ≤
        (1 / Real.sqrt (β * sharpNonTreeCoercivityConst a)) *
          Real.exp (-(2 * sharpNonTreeCTRate a) * (torusPairDist4D i.1 j.1 : ℝ))) ∧
    (1 / 150 : ℝ) ≤ 2 * sharpNonTreeCTRate aBlockUV := by
  intro H hSymm
  have hc_lo₀ : 0 < sharpNonTreeCoercivityConst a := lt_min (by norm_num) (by linarith)
  have hc_hi₀ : sharpNonTreeCoercivityConst a ≤ sharpNonTreeUpperConst a := by
    have h1 : sharpNonTreeCoercivityConst a ≤ 1 / 364 := min_le_left _ _
    have h2 : (24 : ℝ) ≤ sharpNonTreeUpperConst a := by
      unfold sharpNonTreeUpperConst; linarith
    linarith
  have hquad_smul : ∀ v : Site4D Nc × CellNonTreeIdx → ℝ,
      quadFormMat H v = β * quadFormMat (nonTreeHessMat Nc a) v := fun v ↦ by
    dsimp [H]; unfold quadFormMat
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.smul_apply]; ring
  have hco : ∀ v : Site4D Nc × CellNonTreeIdx → ℝ,
      (β * sharpNonTreeCoercivityConst a) * (∑ i, (v i) ^ 2) ≤ quadFormMat H v := fun v ↦ by
    rw [hquad_smul v, mul_assoc]
    exact mul_le_mul_of_nonneg_left (quadFormMat_nonTreeHessMat_ge_sharpCoercivity ha v) hβ.le
  have hub : ∀ v : Site4D Nc × CellNonTreeIdx → ℝ,
      quadFormMat H v ≤ (β * sharpNonTreeUpperConst a) * (∑ i, (v i) ^ 2) := fun v ↦ by
    rw [hquad_smul v, mul_assoc]
    exact mul_le_mul_of_nonneg_left (quadFormMat_nonTreeHessMat_le_sharpUpper ha.le v) hβ.le
  obtain ⟨hGs, hGsq, _⟩ := hermitianInvSqrt_symm_and_sq_eq_inv H hSymm (mul_pos hβ hc_lo₀) hco
  obtain ⟨hd_self, hd_tri⟩ := torusPairDist4D_self_and_tri (Nc := Nc)
  have hrange : ∀ i j : Site4D Nc × CellNonTreeIdx,
      1 < torusPairDist4D i.1 j.1 → H i j = 0 := fun i j hgt ↦ by
    have hcell_eq : cellInfDist Nc i j = (torusPairDist4D i.1 j.1 : ℝ) := rfl
    have hgt_r : (1 : ℝ) < cellInfDist Nc i j := by rw [hcell_eq]; exact_mod_cast hgt
    simp [H, nonTreeHessMat_range_one a i j hgt_r]
  have hdms_scale : demkoMossSmithRate (β * sharpNonTreeCoercivityConst a)
        (β * sharpNonTreeUpperConst a) = 2 * sharpNonTreeCTRate a := by
    unfold sharpNonTreeCTRate demkoMossSmithRate
    have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
    rw [Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le]
    have hrat : (Real.sqrt β * Real.sqrt (sharpNonTreeUpperConst a) +
          Real.sqrt β * Real.sqrt (sharpNonTreeCoercivityConst a)) /
        (Real.sqrt β * Real.sqrt (sharpNonTreeUpperConst a) -
          Real.sqrt β * Real.sqrt (sharpNonTreeCoercivityConst a)) =
        (Real.sqrt (sharpNonTreeUpperConst a) + Real.sqrt (sharpNonTreeCoercivityConst a)) /
          (Real.sqrt (sharpNonTreeUpperConst a) - Real.sqrt (sharpNonTreeCoercivityConst a)) := by
      rw [← mul_add, ← mul_sub, mul_div_mul_left _ _ hsβ.ne']
    rw [hrat]; ring
  refine ⟨hGs, hGsq, fun i j ↦ ?_, by linarith [sharpNonTreeCTRate_aBlockUV_ge.1]⟩
  have hdec := hermitianInvSqrt_chebyshev_exp_decay H hSymm
    (mul_pos hβ hc_lo₀) (mul_le_mul_of_nonneg_left hc_hi₀ hβ.le) hco hub
    (fun p q ↦ torusPairDist4D p.1 q.1)
    (fun p ↦ hd_self p.1) (fun p q r ↦ hd_tri p.1 q.1 r.1) hrange i j
  rwa [hdms_scale] at hdec

/-- `R_cut`-truncated white-noise linear operator summing `(G_mat i j) • ζ j` over fine cells
    within `torusPairDist4D i.1 j.1 ≤ R_cut`. -/
def truncWhiteNoiseMap {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G_mat : Matrix (Site4D Nc × CellNonTreeIdx) (Site4D Nc × CellNonTreeIdx) ℝ)
    (R_cut : ℕ) (ζ : Site4D Nc × CellNonTreeIdx → E) :
    Site4D Nc × CellNonTreeIdx → E :=
  fun i ↦ ∑ j ∈ Finset.univ.filter
    (fun j : Site4D Nc × CellNonTreeIdx ↦ torusPairDist4D i.1 j.1 ≤ R_cut),
      (G_mat i j) • ζ j

private lemma torusPairDist4D_symm_iscc {Nc : Fin 4 → ℕ} (x y : Site4D Nc) :
    torusPairDist4D y x = torusPairDist4D x y := by
  unfold torusPairDist4D
  refine Finset.sup_congr rfl fun μ _ ↦ ?_
  unfold torusTimeDist; rw [Nat.dist_comm]

private lemma mobius_disconnected_eq_zero {N : Fin 4 → ℕ} {G : Type*} [One G]
    (W : (Link4D N → G) → ℝ) (hW_pos : ∀ U, 0 < W U) (V : Link4D N → G)
    {Γ₁ Γ₂ : Finset (Site4D N)} (hne₁ : Γ₁.Nonempty) (hne₂ : Γ₂.Nonempty)
    (hdisj : Disjoint Γ₁ Γ₂)
    (hfact : ∀ A ∈ Γ₁.powerset, ∀ B ∈ Γ₂.powerset,
      W (pinLinksToSites (A ∪ B) V) * W (fun _ ↦ 1) =
        W (pinLinksToSites A V) * W (pinLinksToSites B V)) :
    mobiusClusterActivity W (Γ₁ ∪ Γ₂) V = 0 := by
  classical
  have hlog_add : ∀ A ∈ Γ₁.powerset, ∀ B ∈ Γ₂.powerset,
      Real.log (W (pinLinksToSites (A ∪ B) V) / W (fun _ ↦ 1)) =
        Real.log (W (pinLinksToSites A V) / W (fun _ ↦ 1)) +
          Real.log (W (pinLinksToSites B V) / W (fun _ ↦ 1)) := by
    intro A hA B hB
    have hW1 := hW_pos (fun _ ↦ 1)
    have hWA := hW_pos (pinLinksToSites A V)
    have hWB := hW_pos (pinLinksToSites B V)
    have hrat : W (pinLinksToSites (A ∪ B) V) / W (fun _ ↦ 1) =
        (W (pinLinksToSites A V) / W (fun _ ↦ 1)) *
          (W (pinLinksToSites B V) / W (fun _ ↦ 1)) := by
      have hf := hfact A hA B hB
      field_simp [hW1.ne']
      linarith
    rw [hrat, Real.log_mul (div_pos hWA hW1).ne' (div_pos hWB hW1).ne']
  unfold mobiusClusterActivity
  have hbij : (∑ S ∈ (Γ₁ ∪ Γ₂).powerset,
        (-1 : ℝ) ^ ((Γ₁ ∪ Γ₂).card - S.card) *
          Real.log (W (pinLinksToSites S V) / W (fun _ ↦ 1))) =
      ∑ p ∈ Γ₁.powerset ×ˢ Γ₂.powerset,
        ((-1 : ℝ) ^ (Γ₁.card - p.1.card) * (-1 : ℝ) ^ (Γ₂.card - p.2.card)) *
          (Real.log (W (pinLinksToSites p.1 V) / W (fun _ ↦ 1)) +
            Real.log (W (pinLinksToSites p.2 V) / W (fun _ ↦ 1))) := by
    refine Finset.sum_nbij' (fun S ↦ (S ∩ Γ₁, S ∩ Γ₂)) (fun p ↦ p.1 ∪ p.2)
      (fun S _ ↦ Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
          Finset.mem_powerset.mpr Finset.inter_subset_right⟩)
      (fun p hp ↦ by
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
        exact Finset.mem_powerset.mpr
          (Finset.union_subset ((Finset.mem_powerset.mp h1).trans Finset.subset_union_left)
            ((Finset.mem_powerset.mp h2).trans Finset.subset_union_right)))
      (fun S hS ↦ by
        rw [← Finset.inter_union_distrib_left]
        exact Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hS))
      (fun p hp ↦ by
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
        have hs1 := Finset.mem_powerset.mp h1
        have hs2 := Finset.mem_powerset.mp h2
        have hd1 : Disjoint p.2 Γ₁ := Disjoint.mono_left hs2 hdisj.symm
        have hd2 : Disjoint p.1 Γ₂ := Disjoint.mono_left hs1 hdisj
        refine Prod.ext ?_ ?_
        · ext x
          simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun hx ↦ hx.1.elim id fun h2x ↦
              False.elim (Finset.disjoint_left.mp hd1 h2x hx.2),
            fun hx ↦ ⟨Or.inl hx, hs1 hx⟩⟩
        · ext x
          simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun hx ↦ hx.1.elim
              (fun h1x ↦ False.elim (Finset.disjoint_left.mp hd2 h1x hx.2)) id,
            fun hx ↦ ⟨Or.inr hx, hs2 hx⟩⟩)
      (fun S hS ↦ ?_)
    have hsub := Finset.mem_powerset.mp hS
    have hS_eq : S = (S ∩ Γ₁) ∪ (S ∩ Γ₂) := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsub]
    have hd_inter : Disjoint (S ∩ Γ₁) (S ∩ Γ₂) :=
      hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hcard_u : (Γ₁ ∪ Γ₂).card = Γ₁.card + Γ₂.card := Finset.card_union_of_disjoint hdisj
    have hcard_S : S.card = (S ∩ Γ₁).card + (S ∩ Γ₂).card := by
      conv_lhs => rw [hS_eq]
      exact Finset.card_union_of_disjoint hd_inter
    have hc1 : (S ∩ Γ₁).card ≤ Γ₁.card := Finset.card_le_card Finset.inter_subset_right
    have hc2 : (S ∩ Γ₂).card ≤ Γ₂.card := Finset.card_le_card Finset.inter_subset_right
    have hexp_sub : (Γ₁ ∪ Γ₂).card - S.card =
        (Γ₁.card - (S ∩ Γ₁).card) + (Γ₂.card - (S ∩ Γ₂).card) := by omega
    rw [hexp_sub, pow_add]
    congr 1
    conv_lhs => rw [hS_eq]
    exact hlog_add (S ∩ Γ₁) (Finset.mem_powerset.mpr Finset.inter_subset_right)
      (S ∩ Γ₂) (Finset.mem_powerset.mpr Finset.inter_subset_right)
  rw [hbij, Finset.sum_product]
  have halt : ∀ U : Finset (Site4D N), U.Nonempty →
      (∑ A ∈ U.powerset, (-1 : ℝ) ^ (U.card - A.card)) = 0 := by
    intro U hne
    have hbij_c : (∑ A ∈ U.powerset, (-1 : ℝ) ^ (U.card - A.card)) =
        ∑ D ∈ U.powerset, (-1 : ℝ) ^ D.card := by
      refine Finset.sum_nbij' (fun A ↦ U \ A) (fun D ↦ U \ D)
        (fun A _ ↦ Finset.mem_powerset.mpr sdiff_subset)
        (fun D _ ↦ Finset.mem_powerset.mpr sdiff_subset)
        (fun A hA ↦ Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hA))
        (fun D hD ↦ Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hD))
        (fun A hA ↦ by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hA)])
    rw [hbij_c]
    obtain ⟨x₀, hx₀⟩ := hne
    let U' := U.erase x₀
    have hU_eq : U = insert x₀ U' := (Finset.insert_erase hx₀).symm
    have hx₀_not : x₀ ∉ U' := Finset.notMem_erase x₀ U
    rw [hU_eq, Finset.powerset_insert,
      Finset.sum_union (Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht2
        exact hx₀_not (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self x₀ u))),
      Finset.sum_image fun u₁ hu₁ u₂ hu₂ h ↦ by
        have ha1 : x₀ ∉ u₁ := fun hm ↦ hx₀_not (Finset.mem_powerset.mp hu₁ hm)
        have ha2 : x₀ ∉ u₂ := fun hm ↦ hx₀_not (Finset.mem_powerset.mp hu₂ hm)
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using congrArg (·.erase x₀) h]
    have hneg : (∑ u ∈ U'.powerset, (-1 : ℝ) ^ (insert x₀ u).card) =
        -(∑ u ∈ U'.powerset, (-1 : ℝ) ^ u.card) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hxu : x₀ ∉ u := fun hm ↦ hx₀_not (Finset.mem_powerset.mp hu hm)
      rw [Finset.card_insert_of_notMem hxu, pow_succ]; ring
    rw [hneg]; ring
  have hs1 := halt Γ₁ hne₁
  have hs2 := halt Γ₂ hne₂
  let sA (A : Finset (Site4D N)) : ℝ := (-1 : ℝ) ^ (Γ₁.card - A.card)
  let sB (B : Finset (Site4D N)) : ℝ := (-1 : ℝ) ^ (Γ₂.card - B.card)
  let lW (S : Finset (Site4D N)) : ℝ := Real.log (W (pinLinksToSites S V) / W (fun _ ↦ 1))
  have hsplit_sum :
      (∑ A ∈ Γ₁.powerset, ∑ B ∈ Γ₂.powerset, (sA A * sB B) * (lW A + lW B)) =
      (∑ A ∈ Γ₁.powerset, sA A * lW A) * (∑ B ∈ Γ₂.powerset, sB B) +
      (∑ A ∈ Γ₁.powerset, sA A) * (∑ B ∈ Γ₂.powerset, sB B * lW B) := by
    have hinner : ∀ A : Finset (Site4D N),
        (∑ B ∈ Γ₂.powerset, (sA A * sB B) * (lW A + lW B)) =
          (sA A * lW A) * (∑ B ∈ Γ₂.powerset, sB B) +
            sA A * (∑ B ∈ Γ₂.powerset, sB B * lW B) := fun A ↦ by
      have hr : ∀ B : Finset (Site4D N),
          (sA A * sB B) * (lW A + lW B) =
            (sA A * lW A) * sB B + sA A * (sB B * lW B) := fun _ ↦ by ring
      simp_rw [hr]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  change (∑ A ∈ Γ₁.powerset, ∑ B ∈ Γ₂.powerset, (sA A * sB B) * (lW A + lW B)) = 0
  rw [hsplit_sum]
  change (∑ A ∈ Γ₁.powerset, sA A * lW A) * (∑ B ∈ Γ₂.powerset, (-1 : ℝ) ^ (Γ₂.card - B.card)) +
      (∑ A ∈ Γ₁.powerset, (-1 : ℝ) ^ (Γ₁.card - A.card)) * (∑ B ∈ Γ₂.powerset, sB B * lW B) = 0
  rw [hs1, hs2, mul_zero, zero_mul, add_zero]

/-- **`ISCC2d` (`whiteNoise_trunc_expect_mul_disjoint`):**
    Under `Measure.pi (fun _ ↦ μ_E)` (`IsProbabilityMeasure μ_E`), range-`1` cell observables
    composed with `truncWhiteNoiseMap G_mat R_cut` factorize with **zero error** across any two
    `(2 * R_cut + 3)`-separated cell subsets `A, B : Finset (Site4D Nc)` (eliminating `|Site4D Nc|`
    volume amplification), and multiplicative factorization forces `mobiusClusterActivity = 0` on
    disconnected clusters. -/
theorem whiteNoise_trunc_expect_mul_disjoint
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {E : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E]
    (μ_E : Measure E) [IsProbabilityMeasure μ_E]
    (G_mat : Matrix (Site4D Nc × CellNonTreeIdx) (Site4D Nc × CellNonTreeIdx) ℝ)
    (R_cut : ℕ)
    {f : Site4D Nc → (Site4D Nc × CellNonTreeIdx → E) → ℝ}
    (hf_loc : ∀ (x : Site4D Nc) (φ₁ φ₂ : Site4D Nc × CellNonTreeIdx → E),
      (∀ i : Site4D Nc × CellNonTreeIdx, torusPairDist4D x i.1 ≤ 1 → φ₁ i = φ₂ i) →
        f x φ₁ = f x φ₂)
    (_hf_meas : ∀ x : Site4D Nc,
      Measurable (fun ζ : Site4D Nc × CellNonTreeIdx → E ↦
        f x (truncWhiteNoiseMap G_mat R_cut ζ)))
    {M : ℝ} (_hM : 0 ≤ M)
    (hf_bdd : ∀ (x : Site4D Nc) (ζ : Site4D Nc × CellNonTreeIdx → E),
      |f x (truncWhiteNoiseMap G_mat R_cut ζ)| ≤ M)
    {A B : Finset (Site4D Nc)}
    (hsep : ∀ x ∈ A, ∀ y ∈ B, 2 * R_cut + 3 ≤ torusPairDist4D x y) :
    (∫ ζ, (∏ z ∈ A ∪ B, f z (truncWhiteNoiseMap G_mat R_cut ζ))
        ∂(Measure.pi fun _ : Site4D Nc × CellNonTreeIdx ↦ μ_E)) =
      (∫ ζ, (∏ x ∈ A, f x (truncWhiteNoiseMap G_mat R_cut ζ))
          ∂(Measure.pi fun _ : Site4D Nc × CellNonTreeIdx ↦ μ_E)) *
        (∫ ζ, (∏ y ∈ B, f y (truncWhiteNoiseMap G_mat R_cut ζ))
          ∂(Measure.pi fun _ : Site4D Nc × CellNonTreeIdx ↦ μ_E)) ∧
    (∀ {G : Type} [One G] (W : (Link4D Nc → G) → ℝ), (∀ U, 0 < W U) →
      ∀ (V : Link4D Nc → G), A.Nonempty → B.Nonempty →
      (∀ A' ∈ A.powerset, ∀ B' ∈ B.powerset,
        W (pinLinksToSites (A' ∪ B') V) * W (fun _ ↦ 1) =
          W (pinLinksToSites A' V) * W (pinLinksToSites B' V)) →
      mobiusClusterActivity W (A ∪ B) V = 0) := by
  classical
  obtain ⟨hd_self, hd_tri⟩ := torusPairDist4D_self_and_tri (Nc := Nc)
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦ by
    have h := hsep x hxA x hxB
    rw [hd_self x] at h; omega
  refine ⟨?_, fun W hW V hA hB hfact ↦ mobius_disconnected_eq_zero W hW V hA hB hdisj hfact⟩
  let ι := Site4D Nc × CellNonTreeIdx
  let e₀ : E := 0
  let P_A : ι → Prop := fun j ↦ ∃ x ∈ A, torusPairDist4D x j.1 ≤ R_cut + 1
  let lift₁ : ({j : ι // P_A j} → E) → (ι → E) :=
    fun ζ₁ j ↦ if h : P_A j then ζ₁ ⟨j, h⟩ else e₀
  let lift₂ : ({j : ι // ¬ P_A j} → E) → (ι → E) :=
    fun ζ₂ j ↦ if h : P_A j then e₀ else ζ₂ ⟨j, h⟩
  have hlift₁_meas : Measurable lift₁ := measurable_pi_iff.mpr fun j ↦ by
    by_cases h : P_A j
    · simp only [lift₁, h, ↓reduceDIte]
      exact measurable_pi_apply (⟨j, h⟩ : {j : ι // P_A j})
    · simp only [lift₁, h, ↓reduceDIte]; exact measurable_const
  have hlift₂_meas : Measurable lift₂ := measurable_pi_iff.mpr fun j ↦ by
    by_cases h : P_A j
    · simp only [lift₂, h, ↓reduceDIte]; exact measurable_const
    · simp only [lift₂, h, ↓reduceDIte]
      exact measurable_pi_apply (⟨j, h⟩ : {j : ι // ¬ P_A j})
  let g : Site4D Nc → (ι → E) → ℝ := fun x ζ ↦ f x (truncWhiteNoiseMap G_mat R_cut ζ)
  let e_sp := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ E) P_A
  have hmp := MeasureTheory.measurePreserving_piEquivPiSubtypeProd (fun _ : ι ↦ μ_E) P_A
  let F_A : ({j : ι // P_A j} → E) → ℝ := fun ζ₁ ↦ ∏ x ∈ A, g x (lift₁ ζ₁)
  let F_B : ({j : ι // ¬ P_A j} → E) → ℝ := fun ζ₂ ↦ ∏ y ∈ B, g y (lift₂ ζ₂)
  have hgA_eq : ∀ (x : Site4D Nc), x ∈ A → ∀ ζ : ι → E,
      g x ζ = g x (lift₁ (e_sp ζ).1) := fun x hxA ζ ↦ by
    refine hf_loc x _ _ fun i hi ↦ ?_
    unfold truncWhiteNoiseMap
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : torusPairDist4D i.1 j.1 ≤ R_cut := (Finset.mem_filter.mp hj).2
    have hPA : P_A j := ⟨x, hxA, (hd_tri x i.1 j.1).trans (by omega)⟩
    have hl : lift₁ (e_sp ζ).1 j = ζ j := by
      simp [lift₁, hPA, e_sp, MeasurableEquiv.piEquivPiSubtypeProd]
    rw [hl]
  have hgB_eq : ∀ (y : Site4D Nc), y ∈ B → ∀ ζ : ι → E,
      g y ζ = g y (lift₂ (e_sp ζ).2) := fun y hyB ζ ↦ by
    refine hf_loc y _ _ fun i hi ↦ ?_
    unfold truncWhiteNoiseMap
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : torusPairDist4D i.1 j.1 ≤ R_cut := (Finset.mem_filter.mp hj).2
    have hnotPA : ¬ P_A j := by
      rintro ⟨x, hxA, hxj⟩
      have hyj : torusPairDist4D y j.1 ≤ R_cut + 1 := (hd_tri y i.1 j.1).trans (by omega)
      have hjy : torusPairDist4D j.1 y ≤ R_cut + 1 := by
        rwa [torusPairDist4D_symm_iscc y j.1]
      have hxy := (hd_tri x j.1 y).trans (Nat.add_le_add hxj hjy)
      have hge := hsep x hxA y hyB
      omega
    have hl : lift₂ (e_sp ζ).2 j = ζ j := by
      simp [lift₂, hnotPA, e_sp, MeasurableEquiv.piEquivPiSubtypeProd]
    rw [hl]
  have hFA_bdd : ∀ ζ₁, |F_A ζ₁| ≤ (max M 1) ^ A.card := fun ζ₁ ↦ by
    dsimp [F_A]
    rw [Finset.abs_prod]
    calc (∏ x ∈ A, |g x (lift₁ ζ₁)|)
        ≤ ∏ _x ∈ A, max M 1 := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
            fun x _ ↦ (hf_bdd x _).trans (le_max_left M 1)
      _ = (max M 1) ^ A.card := by rw [Finset.prod_const]
  have hFB_bdd : ∀ ζ₂, |F_B ζ₂| ≤ (max M 1) ^ B.card := fun ζ₂ ↦ by
    dsimp [F_B]
    rw [Finset.abs_prod]
    calc (∏ y ∈ B, |g y (lift₂ ζ₂)|)
        ≤ ∏ _y ∈ B, max M 1 := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
            fun y _ ↦ (hf_bdd y _).trans (le_max_left M 1)
      _ = (max M 1) ^ B.card := by rw [Finset.prod_const]
  set μ_pi := Measure.pi fun _ : ι ↦ μ_E
  set μ₁ := Measure.pi fun _ : {j : ι // P_A j} ↦ μ_E
  set μ₂ := Measure.pi fun _ : {j : ι // ¬ P_A j} ↦ μ_E
  have hint_prod :
      (∫ ζ, (F_A (e_sp ζ).1 * F_B (e_sp ζ).2) ∂μ_pi) =
        (∫ ζ₁, F_A ζ₁ ∂μ₁) * (∫ ζ₂, F_B ζ₂ ∂μ₂) := by
    have hcomp := hmp.integral_comp' (fun p : ({j : ι // P_A j} → E) × ({j : ι // ¬ P_A j} → E) ↦
      F_A p.1 * F_B p.2)
    exact hcomp.trans (MeasureTheory.integral_prod_mul F_A F_B)
  have hint_A : (∫ ζ, F_A (e_sp ζ).1 ∂μ_pi) = ∫ ζ₁, F_A ζ₁ ∂μ₁ := by
    have hcomp := hmp.integral_comp' (fun p : ({j : ι // P_A j} → E) × ({j : ι // ¬ P_A j} → E) ↦
      F_A p.1)
    have hm := MeasureTheory.integral_prod_mul (μ := μ₁) (ν := μ₂)
      F_A (fun _ : {j : ι // ¬ P_A j} → E ↦ (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, one_smul] at hm
    exact hcomp.trans hm
  have hint_B : (∫ ζ, F_B (e_sp ζ).2 ∂μ_pi) = ∫ ζ₂, F_B ζ₂ ∂μ₂ := by
    have hcomp := hmp.integral_comp' (fun p : ({j : ι // P_A j} → E) × ({j : ι // ¬ P_A j} → E) ↦
      F_B p.2)
    have hm := MeasureTheory.integral_prod_mul (μ := μ₁) (ν := μ₂)
      (fun _ : {j : ι // P_A j} → E ↦ (1 : ℝ)) F_B
    simp only [one_mul, integral_const, probReal_univ, one_smul] at hm
    exact hcomp.trans hm
  have hpt_AB : ∀ ζ : ι → E,
      (∏ z ∈ A ∪ B, g z ζ) = F_A (e_sp ζ).1 * F_B (e_sp ζ).2 := fun ζ ↦ by
    rw [Finset.prod_union hdisj]
    congr 1
    · exact Finset.prod_congr rfl fun x hx ↦ hgA_eq x hx ζ
    · exact Finset.prod_congr rfl fun y hy ↦ hgB_eq y hy ζ
  have hpt_A : ∀ ζ : ι → E, (∏ x ∈ A, g x ζ) = F_A (e_sp ζ).1 :=
    fun ζ ↦ Finset.prod_congr rfl fun x hx ↦ hgA_eq x hx ζ
  have hpt_B : ∀ ζ : ι → E, (∏ y ∈ B, g y ζ) = F_B (e_sp ζ).2 :=
    fun ζ ↦ Finset.prod_congr rfl fun y hy ↦ hgB_eq y hy ζ
  change (∫ ζ, (∏ z ∈ A ∪ B, g z ζ) ∂μ_pi) =
    (∫ ζ, (∏ x ∈ A, g x ζ) ∂μ_pi) * (∫ ζ, (∏ y ∈ B, g y ζ) ∂μ_pi)
  simp_rw [hpt_AB, hpt_A, hpt_B]
  rw [hint_prod, hint_A, hint_B]

/-- Concrete finite-range incompatibility `PolymerSystem` on `Finset (Site4D Nc)` with interaction
    range `L_int : ℕ` and Kotecký–Preiss size weight `a γ = α * γ.card`. -/
def localRangePolymerSystem (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (L_int : ℕ) (α : ℝ) (hα : 0 ≤ α) :
    PolymerSystem (Finset (Site4D Nc)) where
  incompat γ₀ := Finset.univ.filter fun γ ↦
    γ.Nonempty ∧ ∃ x ∈ γ₀, ∃ y ∈ γ, torusPairDist4D x y ≤ L_int
  a γ := α * (γ.card : ℝ)
  a_nonneg γ := mul_nonneg hα (Nat.cast_nonneg γ.card)

private lemma card_torusBall_le {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (x : Site4D Nc) (L_int : ℕ) :
    (Finset.univ.filter (fun y : Site4D Nc ↦ torusPairDist4D x y ≤ L_int)).card ≤
      (2 * L_int + 2) ^ 4 := by
  let stepCoord (μ : Fin 4) (s : Bool × Fin (L_int + 1)) : ZMod (Nc μ) :=
    if s.1 then x μ + (s.2.val : ZMod (Nc μ)) else x μ - (s.2.val : ZMod (Nc μ))
  let mapBox : (Fin 4 → Bool × Fin (L_int + 1)) → Site4D Nc :=
    fun f μ ↦ stepCoord μ (f μ)
  have hsub : Finset.univ.filter (fun y : Site4D Nc ↦ torusPairDist4D x y ≤ L_int) ⊆
      Finset.univ.image mapBox := by
    intro y hy
    have hdist : torusPairDist4D x y ≤ L_int := (Finset.mem_filter.mp hy).2
    have hcoord : ∀ μ : Fin 4, ∃ s : Bool × Fin (L_int + 1), y μ = stepCoord μ s := fun μ ↦ by
      have hm : torusTimeDist (Nc μ) (x μ).val (y μ).val ≤ L_int :=
        (Finset.le_sup (f := fun ρ : Fin 4 ↦ torusTimeDist (Nc ρ) (x ρ).val (y ρ).val)
          (Finset.mem_univ μ)).trans hdist
      have hx_lt := ZMod.val_lt (x μ)
      have hy_lt := ZMod.val_lt (y μ)
      unfold torusTimeDist Nat.dist at hm
      rcases le_total (x μ).val (y μ).val with hxy | hyx
      · rcases min_le_iff.mp hm with h1 | h2
        · have hd : (y μ).val - (x μ).val ≤ L_int := by omega
          refine ⟨(true, ⟨(y μ).val - (x μ).val, Nat.lt_succ_of_le hd⟩), ?_⟩
          dsimp [stepCoord]
          have hnat : (x μ).val + ((y μ).val - (x μ).val) = (y μ).val := by omega
          have hcast := congrArg (fun k : ℕ ↦ (k : ZMod (Nc μ))) hnat
          push_cast at hcast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hcast
          exact hcast.symm
        · have hd : (x μ).val + Nc μ - (y μ).val ≤ L_int := by omega
          refine ⟨(false, ⟨(x μ).val + Nc μ - (y μ).val, Nat.lt_succ_of_le hd⟩), ?_⟩
          dsimp [stepCoord]
          have hnat : (y μ).val + ((x μ).val + Nc μ - (y μ).val) = (x μ).val + Nc μ := by omega
          have hcast := congrArg (fun k : ℕ ↦ (k : ZMod (Nc μ))) hnat
          push_cast at hcast
          rw [ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hcast
          exact eq_sub_of_add_eq hcast
      · rcases min_le_iff.mp hm with h1 | h2
        · have hd : (x μ).val - (y μ).val ≤ L_int := by omega
          refine ⟨(false, ⟨(x μ).val - (y μ).val, Nat.lt_succ_of_le hd⟩), ?_⟩
          dsimp [stepCoord]
          have hnat : (y μ).val + ((x μ).val - (y μ).val) = (x μ).val := by omega
          have hcast := congrArg (fun k : ℕ ↦ (k : ZMod (Nc μ))) hnat
          push_cast at hcast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hcast
          exact eq_sub_of_add_eq hcast
        · have hd : (y μ).val + Nc μ - (x μ).val ≤ L_int := by omega
          refine ⟨(true, ⟨(y μ).val + Nc μ - (x μ).val, Nat.lt_succ_of_le hd⟩), ?_⟩
          dsimp [stepCoord]
          have hnat : (x μ).val + ((y μ).val + Nc μ - (x μ).val) = (y μ).val + Nc μ := by omega
          have hcast := congrArg (fun k : ℕ ↦ (k : ZMod (Nc μ))) hnat
          push_cast at hcast
          rw [ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hcast
          exact hcast.symm
    choose f hf using hcoord
    exact Finset.mem_image.mpr ⟨f, Finset.mem_univ f, (funext hf).symm⟩
  calc (Finset.univ.filter (fun y : Site4D Nc ↦ torusPairDist4D x y ≤ L_int)).card
      ≤ (Finset.univ.image mapBox).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin 4 → Bool × Fin (L_int + 1))).card := Finset.card_image_le
    _ = (2 * L_int + 2) ^ 4 := by
        rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
        congr 1

/-- **`ISCC2e` (`kp_localRange_pinned_banach_le`):**
    `Nc`-uniform (`0` `|Site4D Nc|` factor) Kotecký–Preiss convergence and `0`-pinned Banach bound
    on `localRangePolymerSystem Nc L_int α hα.le`: whenever every site-pinned polymer sum is
    `≤ ε_cell` and `(2 * L_int + 2) ^ 4 * ε_cell ≤ α`, `kp_pinned_depth_bound` holds for all
    `γ₀ : Finset (Site4D Nc)` and the `0`-pinned tree-graph activity satisfies
    `polymerBanachNorm κ (torusSpan4D Nc) K_pin ≤ ε_cell` uniformly in `Nc` and depth `k : ℕ`. -/
theorem kp_localRange_pinned_banach_le
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (L_int : ℕ) {α κ ε_cell : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hε : 0 ≤ ε_cell)
    (Φ : Finset (Site4D Nc) → ℂ)
    (hpin : ∀ y : Site4D Nc,
      (∑ γ ∈ Finset.univ.filter (fun γ : Finset (Site4D Nc) ↦ y ∈ γ),
        ‖Φ γ‖ * Real.exp (α * (γ.card : ℝ) + κ * (torusSpan4D Nc γ : ℝ))) ≤ ε_cell)
    (hsmall : ((2 * L_int + 2 : ℕ) : ℝ) ^ 4 * ε_cell ≤ α) :
    let P := localRangePolymerSystem Nc L_int α hα.le
    (∀ γ₀ : Finset (Site4D Nc),
      (∑ γ ∈ P.incompat γ₀, ‖Φ γ‖ * Real.exp (P.a γ)) ≤ P.a γ₀) ∧
    (∀ k : ℕ,
      let K_pin : Finset (Site4D Nc) → ℝ := fun γ ↦
        if (0 : Site4D Nc) ∈ γ then (1 / (γ.card : ℝ)) * kpMajorant P Φ k γ else 0
      polymerBanachNorm κ (torusSpan4D Nc) K_pin ≤ ε_cell) := by
  dsimp only
  let P := localRangePolymerSystem Nc L_int α hα.le
  have hKP : ∀ γ₀ : Finset (Site4D Nc),
      (∑ γ ∈ P.incompat γ₀, ‖Φ γ‖ * Real.exp (P.a γ)) ≤ P.a γ₀ := by
    intro γ₀
    let B_x (x : Site4D Nc) : Finset (Site4D Nc) :=
      Finset.univ.filter fun y : Site4D Nc ↦ torusPairDist4D x y ≤ L_int
    have hpt : ∀ γ ∈ P.incompat γ₀,
        ‖Φ γ‖ * Real.exp (P.a γ) ≤
          ∑ x ∈ γ₀, ∑ y ∈ B_x x,
            if y ∈ γ then ‖Φ γ‖ * Real.exp (P.a γ) else 0 := by
      intro γ hγ
      obtain ⟨_, x₀, hx₀, y₀, hy₀, hd₀⟩ := (Finset.mem_filter.mp hγ).2
      have hy₀_mem : y₀ ∈ B_x x₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ y₀, hd₀⟩
      have hterm_nn : ∀ y : Site4D Nc,
          0 ≤ (if y ∈ γ then ‖Φ γ‖ * Real.exp (P.a γ) else 0) := fun y ↦ by
        by_cases hy : y ∈ γ
        · simp only [hy, ↓reduceIte]; positivity
        · simp [hy]
      calc ‖Φ γ‖ * Real.exp (P.a γ)
          = (if y₀ ∈ γ then ‖Φ γ‖ * Real.exp (P.a γ) else 0) := by simp [hy₀]
        _ ≤ ∑ y ∈ B_x x₀, if y ∈ γ then ‖Φ γ‖ * Real.exp (P.a γ) else 0 :=
            Finset.single_le_sum
              (f := fun y ↦ if y ∈ γ then ‖Φ γ‖ * Real.exp (P.a γ) else 0)
              (fun y _ ↦ hterm_nn y) hy₀_mem
        _ ≤ ∑ x ∈ γ₀, ∑ y ∈ B_x x, if y ∈ γ then ‖Φ γ‖ * Real.exp (P.a γ) else 0 :=
            Finset.single_le_sum
              (f := fun x ↦ ∑ y ∈ B_x x, if y ∈ γ then ‖Φ γ‖ * Real.exp (P.a γ) else 0)
              (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hterm_nn y) hx₀
    have hy_sum : ∀ y : Site4D Nc,
        (∑ γ : Finset (Site4D Nc), if y ∈ γ then ‖Φ γ‖ * Real.exp (P.a γ) else 0) ≤ ε_cell := by
      intro y
      rw [← Finset.sum_filter]
      refine (Finset.sum_le_sum fun γ _ ↦ ?_).trans (hpin y)
      dsimp [P, localRangePolymerSystem]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      have hsp_nn : 0 ≤ κ * (torusSpan4D Nc γ : ℝ) := mul_nonneg hκ (Nat.cast_nonneg _)
      linarith
    calc (∑ γ ∈ P.incompat γ₀, ‖Φ γ‖ * Real.exp (P.a γ))
        ≤ ∑ γ ∈ P.incompat γ₀, ∑ x ∈ γ₀, ∑ y ∈ B_x x,
            if y ∈ γ then ‖Φ γ‖ * Real.exp (P.a γ) else 0 := Finset.sum_le_sum hpt
      _ ≤ ∑ γ : Finset (Site4D Nc), ∑ x ∈ γ₀, ∑ y ∈ B_x x,
            if y ∈ γ then ‖Φ γ‖ * Real.exp (P.a γ) else 0 :=
          Finset.sum_le_univ_sum_of_nonneg fun γ ↦
            Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ by
              by_cases hy : y ∈ γ
              · simp only [hy, ↓reduceIte]; positivity
              · simp [hy]
      _ = ∑ x ∈ γ₀, ∑ y ∈ B_x x, ∑ γ : Finset (Site4D Nc),
            if y ∈ γ then ‖Φ γ‖ * Real.exp (P.a γ) else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
      _ ≤ ∑ x ∈ γ₀, ∑ _y ∈ B_x x, ε_cell :=
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hy_sum y
      _ ≤ ∑ _x ∈ γ₀, α := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hc_le : ((B_x x).card : ℝ) ≤ ((2 * L_int + 2 : ℕ) : ℝ) ^ 4 := by
            have := card_torusBall_le x L_int
            exact_mod_cast this
          exact (mul_le_mul_of_nonneg_right hc_le hε).trans hsmall
      _ = P.a γ₀ := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          rfl
  refine ⟨hKP, fun k ↦ ?_⟩
  let K_pin : Finset (Site4D Nc) → ℝ := fun γ ↦
    if (0 : Site4D Nc) ∈ γ then (1 / (γ.card : ℝ)) * kpMajorant P Φ k γ else 0
  change polymerBanachNorm κ (torusSpan4D Nc) K_pin ≤ ε_cell
  unfold polymerBanachNorm
  have hterm : ∀ γ : Finset (Site4D Nc),
      |K_pin γ| * Real.exp (κ * (torusSpan4D Nc γ : ℝ)) ≤
        if (0 : Site4D Nc) ∈ γ then
          ‖Φ γ‖ * Real.exp (α * (γ.card : ℝ) + κ * (torusSpan4D Nc γ : ℝ))
        else 0 := by
    intro γ
    dsimp [K_pin]
    by_cases h0 : (0 : Site4D Nc) ∈ γ
    · simp only [h0, ↓reduceIte]
      have hcard_ge1 : (1 : ℝ) ≤ (γ.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨0, h0⟩
      have hinv_le1 : 1 / (γ.card : ℝ) ≤ 1 := div_le_self zero_le_one hcard_ge1
      have hmaj_nn := kpMajorant_nonneg P Φ k γ
      have hmaj_bd := kp_pinned_depth_bound P Φ hKP k γ
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (γ.card : ℝ)), abs_of_nonneg hmaj_nn]
      calc (1 / (γ.card : ℝ)) * kpMajorant P Φ k γ * Real.exp (κ * (torusSpan4D Nc γ : ℝ))
          ≤ 1 * (‖Φ γ‖ * Real.exp (P.a γ)) * Real.exp (κ * (torusSpan4D Nc γ : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            exact mul_le_mul hinv_le1 hmaj_bd hmaj_nn zero_le_one
        _ = ‖Φ γ‖ * Real.exp (α * (γ.card : ℝ) + κ * (torusSpan4D Nc γ : ℝ)) := by
            dsimp [P, localRangePolymerSystem]; rw [one_mul, mul_assoc, ← Real.exp_add]
    · simp [h0]
  calc (∑ γ : Finset (Site4D Nc), |K_pin γ| * Real.exp (κ * (torusSpan4D Nc γ : ℝ)))
      ≤ ∑ γ : Finset (Site4D Nc),
          if (0 : Site4D Nc) ∈ γ then
            ‖Φ γ‖ * Real.exp (α * (γ.card : ℝ) + κ * (torusSpan4D Nc γ : ℝ))
          else 0 := Finset.sum_le_sum fun γ _ ↦ hterm γ
    _ = ∑ γ ∈ Finset.univ.filter (fun γ : Finset (Site4D Nc) ↦ (0 : Site4D Nc) ∈ γ),
          ‖Φ γ‖ * Real.exp (α * (γ.card : ℝ) + κ * (torusSpan4D Nc γ : ℝ)) := by
        rw [← Finset.sum_filter]
    _ ≤ ε_cell := hpin 0

end ISCC2

/-! ## Section 3 (`ISCC3`): General-`B_Φ` Coupled `L¹` Tube, Hot-Wilson Guard, & `SPLR4` Routing -/

section ISCC3

private instance instNeZeroBoxHalfISCC (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxHalf4D L μ) := fun μ ↦
  Fin.cases inferInstance
    (fun i ↦ by fin_cases i <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩) μ

private instance instNeZeroBoxFullISCC (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxFull4D L μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

private lemma pos_and_abs_log_one_add_le_two_iscc {x : ℝ} (hx : |x| ≤ 1 / 2) :
    0 < 1 + x ∧ |Real.log (1 + x)| ≤ 2 * |x| := by
  have hx1 := (abs_le.mp hx).1
  have hx2 := (abs_le.mp hx).2
  have hpos : 0 < 1 + x := by linarith
  refine ⟨hpos, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hinv_le : (1 + 2 * |x|)⁻¹ ≤ 1 + x := by
      have hd : (0 : ℝ) < 1 + 2 * |x| := by positivity
      rw [inv_le_iff_one_le_mul₀' hd]
      have h1 : -|x| ≤ x := neg_abs_le x
      have h2 : -2 * |x| ^ 2 ≤ 2 * x * |x| := by nlinarith [abs_nonneg x, h1]
      nlinarith [abs_nonneg x, hx]
    have hexp : Real.exp (-(2 * |x|)) ≤ (1 + 2 * |x|)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (2 * |x|)])
    have hlog := Real.log_le_log (Real.exp_pos _) (hexp.trans hinv_le)
    rwa [Real.log_exp] at hlog
  · have hle : 1 + x ≤ Real.exp (2 * |x|) := by
      have h1 : 1 + x ≤ 1 + 2 * |x| := by linarith [le_abs_self x, abs_nonneg x]
      exact h1.trans (by linarith [Real.add_one_le_exp (2 * |x|)])
    have hlog := Real.log_le_log hpos hle
    rwa [Real.log_exp] at hlog

private lemma log_dressedPartition4D_add_rem_diff_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β c_rect : ℝ)
    {K R : (Link4D N → G) → ℝ} (hK : Continuous K) (hR : Continuous R)
    {ε : ℝ} (hR_bd : ∀ U : Link4D N → G, |R U| ≤ ε) :
    |Real.log (dressedPartition4D G s β c_rect N (fun U ↦ K U + R U)) -
        Real.log (dressedPartition4D G s β c_rect N K)| ≤ ε := by
  have hε_nn : 0 ≤ ε := (abs_nonneg _).trans (hR_bd (fun _ ↦ 1))
  have hBK_cont : Continuous (dressedBoltzmann4D s β c_rect K) :=
    (continuous_wilsonBoltzmann4D G hs β).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_symanzikRectAction4D hs)).add hK))
  have hBKR_cont : Continuous (dressedBoltzmann4D s β c_rect (fun U ↦ K U + R U)) :=
    (continuous_wilsonBoltzmann4D G hs β).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_symanzikRectAction4D hs)).add (hK.add hR)))
  have hZK_pos : 0 < dressedPartition4D G s β c_rect N K := by
    unfold dressedPartition4D
    obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hBK_cont.continuousOn
    calc (0 : ℝ) < dressedBoltzmann4D s β c_rect K u₀ := mul_pos (Real.exp_pos _) (Real.exp_pos _)
      _ = ∫ _ : Link4D N → G, dressedBoltzmann4D s β c_rect K u₀ ∂(linkHaar4D G N) := by simp
      _ ≤ ∫ U, dressedBoltzmann4D s β c_rect K U ∂(linkHaar4D G N) :=
          integral_mono (integrable_const _) (integrable_continuous_linkHaar4D G hBK_cont)
            fun U ↦ hu₀ (Set.mem_univ U)
  have hZKR_pos : 0 < dressedPartition4D G s β c_rect N (fun U ↦ K U + R U) := by
    unfold dressedPartition4D
    obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hBKR_cont.continuousOn
    calc (0 : ℝ) < dressedBoltzmann4D s β c_rect (fun U ↦ K U + R U) u₀ :=
          mul_pos (Real.exp_pos _) (Real.exp_pos _)
      _ = ∫ _ : Link4D N → G,
            dressedBoltzmann4D s β c_rect (fun U ↦ K U + R U) u₀ ∂(linkHaar4D G N) := by simp
      _ ≤ ∫ U, dressedBoltzmann4D s β c_rect (fun U ↦ K U + R U) U ∂(linkHaar4D G N) :=
          integral_mono (integrable_const _) (integrable_continuous_linkHaar4D G hBKR_cont)
            fun U ↦ hu₀ (Set.mem_univ U)
  have hpt : ∀ U : Link4D N → G,
      Real.exp (-ε) * dressedBoltzmann4D s β c_rect K U ≤
        dressedBoltzmann4D s β c_rect (fun U' ↦ K U' + R U') U ∧
      dressedBoltzmann4D s β c_rect (fun U' ↦ K U' + R U') U ≤
        Real.exp ε * dressedBoltzmann4D s β c_rect K U := fun U ↦ by
    unfold dressedBoltzmann4D symanzikPolymerTilt
    have hsplit : Real.exp (c_rect * symanzikRectAction4D s U + (K U + R U)) =
        Real.exp (R U) * Real.exp (c_rect * symanzikRectAction4D s U + K U) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have hbd := abs_le.mp (hR_bd U)
    have hw_nn : 0 ≤ wilsonBoltzmann4D s β U *
        Real.exp (c_rect * symanzikRectAction4D s U + K U) :=
      (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    constructor
    · calc Real.exp (-ε) * (wilsonBoltzmann4D s β U *
              Real.exp (c_rect * symanzikRectAction4D s U + K U))
          ≤ Real.exp (R U) * (wilsonBoltzmann4D s β U *
              Real.exp (c_rect * symanzikRectAction4D s U + K U)) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hbd.1) hw_nn
        _ = wilsonBoltzmann4D s β U *
              (Real.exp (R U) * Real.exp (c_rect * symanzikRectAction4D s U + K U)) := by ring
    · calc wilsonBoltzmann4D s β U *
              (Real.exp (R U) * Real.exp (c_rect * symanzikRectAction4D s U + K U))
          = Real.exp (R U) * (wilsonBoltzmann4D s β U *
              Real.exp (c_rect * symanzikRectAction4D s U + K U)) := by ring
        _ ≤ Real.exp ε * (wilsonBoltzmann4D s β U *
              Real.exp (c_rect * symanzikRectAction4D s U + K U)) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hbd.2) hw_nn
  have hlo : Real.exp (-ε) * dressedPartition4D G s β c_rect N K ≤
      dressedPartition4D G s β c_rect N (fun U ↦ K U + R U) := by
    unfold dressedPartition4D
    rw [← integral_const_mul]
    exact integral_mono ((integrable_continuous_linkHaar4D G hBK_cont).const_mul _)
      (integrable_continuous_linkHaar4D G hBKR_cont) fun U ↦ (hpt U).1
  have hhi : dressedPartition4D G s β c_rect N (fun U ↦ K U + R U) ≤
      Real.exp ε * dressedPartition4D G s β c_rect N K := by
    unfold dressedPartition4D
    rw [← integral_const_mul]
    exact integral_mono (integrable_continuous_linkHaar4D G hBKR_cont)
      ((integrable_continuous_linkHaar4D G hBK_cont).const_mul _) fun U ↦ (hpt U).2
  rw [abs_le]
  constructor
  · have hl := Real.log_le_log (mul_pos (Real.exp_pos _) hZK_pos) hlo
    rw [Real.log_mul (Real.exp_pos _).ne' hZK_pos.ne', Real.log_exp] at hl
    linarith
  · have hl := Real.log_le_log hZKR_pos hhi
    rw [Real.log_mul (Real.exp_pos _).ne' hZK_pos.ne', Real.log_exp] at hl
    linarith

/-- **`ISCC3` (`InGeneralAmplitudeCoupledTube`):**
    DAG-pure (`0` `ColdAt` / `defect` / `swapDefect4D` / `theoryDefect` tokens) general-amplitude
    coupled `L¹` tube on `CoupledL1SchurTheory G r₀ L_cur` allowing arbitrary patch amplitude
    `0 ≤ B_Φ` (accommodating `m ≥ 1` `Θ(β_eff)` Schur complements at `r₀ = 417`) and parametric
    wrapping / `L¹` remainder budgets `(η_wrap, η_l1)`. -/
structure InGeneralAmplitudeCoupledTube
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (r₀ : ℕ) (β_lo β_hi C_rect B_Φ η_wrap η_l1 : ℝ)
    {L_cur : ℕ} [NeZero L_cur] (T : CoupledL1SchurTheory G r₀ L_cur) : Prop where
  hβ_lo : β_lo ≤ T.β_eff
  hβ_hi : T.β_eff ≤ β_hi
  hrect_bd : |T.c_rect| ≤ C_rect
  hΦ_bd : ∀ p : PatchLinkIdx r₀ → G, |T.Φ_loc p| ≤ B_Φ
  hΦ_osc : Aperanton.Measure.OscBound T.Φ_loc (fun _ ↦ 2 * B_Φ)
  hRw_h_bd : ∀ U : Link4D (boxHalf4D L_cur) → G, |T.R_wrap_h U| ≤ η_wrap
  hRw_f_bd : ∀ V : Link4D (boxFull4D L_cur) → G, |T.R_wrap_f V| ≤ 2 * η_wrap
  hElf_h_l1 : ∫ U, |T.E_lf_h U| ∂(linkHaar4D G (boxHalf4D L_cur)) ≤
    η_l1 * (T.z_half * dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxHalf4D L_cur)
      (fun U' ↦ localPatchAction4D T.Φ_loc U' + T.R_wrap_h U'))
  hElf_f_l1 : ∫ V, |T.E_lf_f V| ∂(linkHaar4D G (boxFull4D L_cur)) ≤
    2 * η_l1 * (T.z_half ^ 2 *
      dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxFull4D L_cur)
        (fun V' ↦ localPatchAction4D T.Φ_loc V' + T.R_wrap_f V'))

/-- **`ISCC3` (`GeneralAmplitudeFaithfulBall`):**
    DAG-pure (`0` `ColdAt` / `defect` / `swapDefect4D` / `theoryDefect` tokens) faithful target
    ball for arbitrary `F : FaithfulGaugeCarrier G d` (`Spin(4k)` Dirac carriers included) and
    arbitrary patch ceiling `B_Φ`. -/
def GeneralAmplitudeFaithfulBall
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (β_lo β_hi C_rect B_Φ η_wrap η_l1 : ℝ) (M₀ : ℕ) [NeZero M₀] :
    Set (GradedBridgeReduction4D.SideTheory G) :=
  {S | ∃ T : CoupledL1SchurTheory G r₀ M₀,
    T.sideTheory = S ∧
    T.s_plaq = F.wilsonPlaq ∧
    InGeneralAmplitudeCoupledTube G r₀ β_lo β_hi C_rect B_Φ η_wrap η_l1 T}

/-- **`ISCC3a` (`generalAmplitudeTube_defect_close_to_dressed`):**
    For every `T : CoupledL1SchurTheory G r₀ M₀` in `InGeneralAmplitudeCoupledTube` with
    `0 ≤ η_wrap` and `0 ≤ η_l1 ≤ 1 / 4`, `theoryDefect G T.sideTheory M₀` lies within
    `4 * η_wrap + 8 * η_l1` of `dressedSwapDefect4D` (`≤ 1 / 160` at `(1 / 2560, 1 / 5120)`). -/
theorem generalAmplitudeTube_defect_close_to_dressed
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {r₀ : ℕ} {β_lo β_hi C_rect B_Φ η_wrap η_l1 : ℝ}
    (_hwrap_nn : 0 ≤ η_wrap) (_hl1_nn : 0 ≤ η_l1) (hl1_le : η_l1 ≤ 1 / 4)
    {M₀ : ℕ} [NeZero M₀]
    (T : CoupledL1SchurTheory G r₀ M₀)
    (htube : InGeneralAmplitudeCoupledTube G r₀ β_lo β_hi C_rect B_Φ η_wrap η_l1 T) :
    |GradedBridgeReduction4D.theoryDefect G T.sideTheory M₀ -
        dressedSwapDefect4D G T.s_plaq T.β_eff T.c_rect M₀
          (localPatchAction4D T.Φ_loc) (localPatchAction4D T.Φ_loc)| ≤
      4 * η_wrap + 8 * η_l1 ∧
    4 * (1 / 2560 : ℝ) + 8 * (1 / 5120 : ℝ) ≤ 1 / 160 := by
  refine ⟨?_, by norm_num⟩
  let Kh₀ : (Link4D (boxHalf4D M₀) → G) → ℝ :=
    fun U ↦ localPatchAction4D T.Φ_loc U + T.R_wrap_h U
  let Kf₀ : (Link4D (boxFull4D M₀) → G) → ℝ :=
    fun V ↦ localPatchAction4D T.Φ_loc V + T.R_wrap_f V
  have hKh₀_cont : Continuous Kh₀ :=
    (continuous_localPatchAction4D T.hΦ_cont).add T.hR_h_cont
  have hKf₀_cont : Continuous Kf₀ :=
    (continuous_localPatchAction4D T.hΦ_cont).add T.hR_f_cont
  have hBh_cont : Continuous (dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect Kh₀) :=
    (continuous_wilsonBoltzmann4D G T.hs_cont T.β_eff).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_symanzikRectAction4D T.hs_cont)).add hKh₀_cont))
  have hBf_cont : Continuous (dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect Kf₀) :=
    (continuous_wilsonBoltzmann4D G T.hs_cont T.β_eff).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_symanzikRectAction4D T.hs_cont)).add hKf₀_cont))
  set Z_h₀ := dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxHalf4D M₀) Kh₀
  set Z_f₀ := dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxFull4D M₀) Kf₀
  have hZh₀_pos : 0 < Z_h₀ := by
    unfold Z_h₀ dressedPartition4D
    obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hBh_cont.continuousOn
    calc (0 : ℝ) < dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect Kh₀ u₀ :=
          mul_pos (Real.exp_pos _) (Real.exp_pos _)
      _ = ∫ _ : Link4D (boxHalf4D M₀) → G,
            dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect Kh₀ u₀
            ∂(linkHaar4D G (boxHalf4D M₀)) := by simp
      _ ≤ ∫ U, dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect Kh₀ U
            ∂(linkHaar4D G (boxHalf4D M₀)) :=
          integral_mono (integrable_const _) (integrable_continuous_linkHaar4D G hBh_cont)
            fun U ↦ hu₀ (Set.mem_univ U)
  have hZf₀_pos : 0 < Z_f₀ := by
    unfold Z_f₀ dressedPartition4D
    obtain ⟨v₀, _, hv₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hBf_cont.continuousOn
    calc (0 : ℝ) < dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect Kf₀ v₀ :=
          mul_pos (Real.exp_pos _) (Real.exp_pos _)
      _ = ∫ _ : Link4D (boxFull4D M₀) → G,
            dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect Kf₀ v₀
            ∂(linkHaar4D G (boxFull4D M₀)) := by simp
      _ ≤ ∫ V, dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect Kf₀ V
            ∂(linkHaar4D G (boxFull4D M₀)) :=
          integral_mono (integrable_const _) (integrable_continuous_linkHaar4D G hBf_cont)
            fun V ↦ hv₀ (Set.mem_univ V)
  have hden_h : 0 < T.z_half * Z_h₀ := mul_pos T.hz_half_pos hZh₀_pos
  have hden_f : 0 < T.z_half ^ 2 * Z_f₀ := mul_pos (pow_pos T.hz_half_pos 2) hZf₀_pos
  set I_eh := ∫ U, T.E_lf_h U ∂(linkHaar4D G (boxHalf4D M₀))
  set I_ef := ∫ V, T.E_lf_f V ∂(linkHaar4D G (boxFull4D M₀))
  set θ_h : ℝ := I_eh / (T.z_half * Z_h₀)
  set θ_f : ℝ := I_ef / (T.z_half ^ 2 * Z_f₀)
  have hθh_abs : |θ_h| ≤ η_l1 := by
    dsimp [θ_h, I_eh]
    rw [abs_div, abs_of_pos hden_h, div_le_iff₀ hden_h]
    exact abs_integral_le_integral_abs.trans htube.hElf_h_l1
  have hθf_abs : |θ_f| ≤ 2 * η_l1 := by
    dsimp [θ_f, I_ef]
    rw [abs_div, abs_of_pos hden_f, div_le_iff₀ hden_f]
    exact abs_integral_le_integral_abs.trans htube.hElf_f_l1
  obtain ⟨h1θh_pos, hlog_θh⟩ :=
    pos_and_abs_log_one_add_le_two_iscc (hθh_abs.trans (by linarith))
  obtain ⟨h1θf_pos, hlog_θf⟩ :=
    pos_and_abs_log_one_add_le_two_iscc (hθf_abs.trans (by linarith))
  have hPh_int : (∫ U, (T.sideTheory M₀).half U ∂(linkHaar4D G (boxHalf4D M₀))) =
      T.z_half * ((1 + θ_h) * Z_h₀) := by
    have h1 : (∫ U, (T.sideTheory M₀).half U ∂(linkHaar4D G (boxHalf4D M₀))) =
        (∫ U, T.z_half * dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect Kh₀ U
          ∂(linkHaar4D G (boxHalf4D M₀))) + I_eh := by
      simp_rw [T.hdensity_half]
      exact integral_add (integrable_continuous_linkHaar4D G (continuous_const.mul hBh_cont))
        (integrable_continuous_linkHaar4D G T.hE_h_cont)
    rw [h1, integral_const_mul]
    change T.z_half * Z_h₀ + I_eh = T.z_half * ((1 + θ_h) * Z_h₀)
    have hθZ : θ_h * (T.z_half * Z_h₀) = I_eh := div_mul_cancel₀ I_eh hden_h.ne'
    linear_combination -hθZ
  have hPf_int : (∫ V, (T.sideTheory M₀).full V ∂(linkHaar4D G (boxFull4D M₀))) =
      T.z_half ^ 2 * ((1 + θ_f) * Z_f₀) := by
    have h1 : (∫ V, (T.sideTheory M₀).full V ∂(linkHaar4D G (boxFull4D M₀))) =
        (∫ V, T.z_half ^ 2 * dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect Kf₀ V
          ∂(linkHaar4D G (boxFull4D M₀))) + I_ef := by
      simp_rw [T.hdensity_full]
      exact integral_add (integrable_continuous_linkHaar4D G (continuous_const.mul hBf_cont))
        (integrable_continuous_linkHaar4D G T.hE_f_cont)
    rw [h1, integral_const_mul]
    change T.z_half ^ 2 * Z_f₀ + I_ef = T.z_half ^ 2 * ((1 + θ_f) * Z_f₀)
    have hθZ : θ_f * (T.z_half ^ 2 * Z_f₀) = I_ef := div_mul_cancel₀ I_ef hden_f.ne'
    linear_combination -hθZ
  have hdef_split : GradedBridgeReduction4D.theoryDefect G T.sideTheory M₀ =
      (2 * Real.log Z_h₀ - Real.log Z_f₀) + (2 * Real.log (1 + θ_h) - Real.log (1 + θ_f)) := by
    unfold GradedBridgeReduction4D.theoryDefect GradedBridgeReduction4D.pairDefect
    rw [hPh_int, hPf_int,
      Real.log_mul T.hz_half_pos.ne' (mul_pos h1θh_pos hZh₀_pos).ne',
      Real.log_mul h1θh_pos.ne' hZh₀_pos.ne',
      Real.log_mul (pow_pos T.hz_half_pos 2).ne' (mul_pos h1θf_pos hZf₀_pos).ne',
      Real.log_mul h1θf_pos.ne' hZf₀_pos.ne',
      Real.log_pow]
    push_cast; ring
  have hw_h := log_dressedPartition4D_add_rem_diff_le G (N := boxHalf4D M₀)
    T.hs_cont T.β_eff T.c_rect (continuous_localPatchAction4D T.hΦ_cont) T.hR_h_cont htube.hRw_h_bd
  have hw_f := log_dressedPartition4D_add_rem_diff_le G (N := boxFull4D M₀)
    T.hs_cont T.β_eff T.c_rect (continuous_localPatchAction4D T.hΦ_cont) T.hR_f_cont htube.hRw_f_bd
  change |Real.log Z_h₀ - _| ≤ η_wrap at hw_h
  change |Real.log Z_f₀ - _| ≤ 2 * η_wrap at hw_f
  rw [hdef_split]
  unfold dressedSwapDefect4D
  set Lh := Real.log (dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxHalf4D M₀)
    (localPatchAction4D T.Φ_loc))
  set Lf := Real.log (dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxFull4D M₀)
    (localPatchAction4D T.Φ_loc))
  have hrew : ((2 * Real.log Z_h₀ - Real.log Z_f₀) +
        (2 * Real.log (1 + θ_h) - Real.log (1 + θ_f))) - (2 * Lh - Lf) =
      2 * (Real.log Z_h₀ - Lh) - (Real.log Z_f₀ - Lf) +
        2 * Real.log (1 + θ_h) - Real.log (1 + θ_f) := by ring
  rw [hrew]
  have htri1 := abs_sub (2 * (Real.log Z_h₀ - Lh) - (Real.log Z_f₀ - Lf) +
    2 * Real.log (1 + θ_h)) (Real.log (1 + θ_f))
  have htri2 := abs_add_le (2 * (Real.log Z_h₀ - Lh) - (Real.log Z_f₀ - Lf))
    (2 * Real.log (1 + θ_h))
  have htri3 := abs_sub (2 * (Real.log Z_h₀ - Lh)) (Real.log Z_f₀ - Lf)
  have h2L : |2 * (Real.log Z_h₀ - Lh)| = 2 * |Real.log Z_h₀ - Lh| := by
    rw [abs_mul, abs_of_pos two_pos]
  have h2θ : |2 * Real.log (1 + θ_h)| = 2 * |Real.log (1 + θ_h)| := by
    rw [abs_mul, abs_of_pos two_pos]
  linarith [htri1, htri2, htri3, h2L, h2θ, hw_h, hw_f, hlog_θh, hlog_θf, hθh_abs, hθf_abs]

/-- **`ISCC3b` (`generalAmplitudeFaithfulBall_two_sided_wilson_guard`):**
    Two-sided `ColdClassHotWilsonGuard4D` certification on `GeneralAmplitudeFaithfulBall` across
    arbitrary `r₀ : ℕ`, `F : FaithfulGaugeCarrier G d` (`Spin(4k)` included), and arbitrary finite
    patch amplitude `0 ≤ B_Φ`:
    1. Bare Wilson at every `β ∈ [β_lo, β_hi]` (`0 ≤ β_lo`) belongs to the ball;
    2. `theoryDefect` is uniformly bounded above on the ball, and every bare Wilson theory above an
       explicit threshold `β_hot` is excluded! -/
theorem generalAmplitudeFaithfulBall_two_sided_wilson_guard
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) {β_lo β_hi C_rect B_Φ η_wrap η_l1 : ℝ}
    (hβ_lo0 : 0 ≤ β_lo) (hC_rect : 0 ≤ C_rect) (hB_Φ : 0 ≤ B_Φ)
    (hwrap_nn : 0 ≤ η_wrap) (hl1_nn : 0 ≤ η_l1) (hl1_le : η_l1 ≤ 1 / 4)
    (M₀ : ℕ) [NeZero M₀] :
    (∀ {β : ℝ}, β_lo ≤ β → β ≤ β_hi →
      GradedBridgeReduction4D.wilsonTheory G F.continuous_wilsonPlaq β ∈
        GeneralAmplitudeFaithfulBall G F r₀ β_lo β_hi C_rect B_Φ η_wrap η_l1 M₀) ∧
    (∃ β_hot : ℝ, ∀ β : ℝ, β_hot < β → 0 ≤ β →
      GradedBridgeReduction4D.wilsonTheory G F.continuous_wilsonPlaq β ∉
        GeneralAmplitudeFaithfulBall G F r₀ β_lo β_hi C_rect B_Φ η_wrap η_l1 M₀) := by
  refine ⟨fun {β} hlo hhi ↦ ?_, ?_⟩
  · let T₀ : CoupledL1SchurTheory G r₀ M₀ :=
      { sideTheory := GradedBridgeReduction4D.wilsonTheory G F.continuous_wilsonPlaq β
        β_eff := β
        c_rect := 0
        Φ_loc := 0
        hΦ_cont := continuous_const
        hΦ_gi := isPatchGaugeInvariant_zero
        s_plaq := F.wilsonPlaq
        hs_cont := F.continuous_wilsonPlaq
        β_bare := β
        hβ_bare := hβ_lo0.trans hlo
        sharpnesses := []
        hsharp_pos := by intro _ h; cases h
        hpush := rfl
        hside_pos := fun _ _ ↦ ⟨fun _ ↦ Real.exp_pos _, fun _ ↦ Real.exp_pos _⟩
        z_half := 1
        hz_half_pos := zero_lt_one
        R_wrap_h := 0
        R_wrap_f := 0
        E_lf_h := 0
        E_lf_f := 0
        hR_h_cont := continuous_const
        hR_f_cont := continuous_const
        hE_h_cont := continuous_const
        hE_f_cont := continuous_const
        hdensity_half := fun U ↦ by
          change wilsonBoltzmann4D F.wilsonPlaq β U = _
          unfold dressedBoltzmann4D symanzikPolymerTilt localPatchAction4D
          simp
        hdensity_full := fun V ↦ by
          change wilsonBoltzmann4D F.wilsonPlaq β V = _
          unfold dressedBoltzmann4D symanzikPolymerTilt localPatchAction4D
          simp }
    have hZh_nn : 0 ≤ dressedPartition4D G T₀.s_plaq T₀.β_eff T₀.c_rect (boxHalf4D M₀)
        (fun U' ↦ localPatchAction4D T₀.Φ_loc U' + T₀.R_wrap_h U') :=
      integral_nonneg fun _ ↦ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    have hZf_nn : 0 ≤ dressedPartition4D G T₀.s_plaq T₀.β_eff T₀.c_rect (boxFull4D M₀)
        (fun V' ↦ localPatchAction4D T₀.Φ_loc V' + T₀.R_wrap_f V') :=
      integral_nonneg fun _ ↦ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    refine ⟨T₀, rfl, rfl,
      { hβ_lo := hlo
        hβ_hi := hhi
        hrect_bd := by dsimp [T₀]; rw [abs_zero]; exact hC_rect
        hΦ_bd := fun _ ↦ by dsimp [T₀]; simp only [abs_zero]; exact hB_Φ
        hΦ_osc := fun _ _ _ _ ↦ by
          dsimp [T₀]; simp only [sub_self, abs_zero]; linarith
        hRw_h_bd := fun _ ↦ by dsimp [T₀]; simp only [abs_zero]; exact hwrap_nn
        hRw_f_bd := fun _ ↦ by dsimp [T₀]; simp only [abs_zero]; linarith
        hElf_h_l1 := by
          dsimp [T₀]; simp only [abs_zero, integral_zero]
          exact mul_nonneg hl1_nn (mul_nonneg zero_le_one hZh_nn)
        hElf_f_l1 := by
          dsimp [T₀]; simp only [abs_zero, integral_zero]
          exact mul_nonneg (by linarith) (mul_nonneg (by positivity) hZf_nn) }⟩
  · set b_max : ℝ := max |β_lo| |β_hi|
    have hb_max_nn : 0 ≤ b_max := (abs_nonneg _).trans (le_max_left _ _)
    let N_h : ℝ := (Fintype.card (Site4D (boxHalf4D M₀)) : ℝ)
    let N_f : ℝ := (Fintype.card (Site4D (boxFull4D M₀)) : ℝ)
    let P_h : ℝ := (Fintype.card (Plaquette4D (boxHalf4D M₀)) : ℝ)
    let P_f : ℝ := (Fintype.card (Plaquette4D (boxFull4D M₀)) : ℝ)
    let E_h : ℝ := b_max * P_h * (d : ℝ) + C_rect * (12 * N_h * (d : ℝ)) + N_h * B_Φ
    let E_f : ℝ := b_max * P_f * (d : ℝ) + C_rect * (12 * N_f * (d : ℝ)) + N_f * B_Φ
    let M_ceil : ℝ := 2 * E_h + E_f + (4 * η_wrap + 8 * η_l1)
    refine faithful_exists_threshold_wilsonTheory_notMem_of_defect_le F (M := M₀) (C := M_ceil) ?_
    rintro S ⟨T, rfl, hsT, htube⟩
    have hcl := (generalAmplitudeTube_defect_close_to_dressed G hwrap_nn hl1_nn hl1_le T htube).1
    have hβ_abs : |T.β_eff| ≤ b_max := by
      dsimp [b_max]
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le β_lo, le_max_left |β_lo| |β_hi|, htube.hβ_lo],
        by linarith [le_abs_self β_hi, le_max_right |β_lo| |β_hi|, htube.hβ_hi]⟩
    have hs_bd : ∀ g : G, |T.s_plaq g| ≤ (d : ℝ) := fun g ↦ by
      rw [hsT]; exact abs_charPlaq_le_dim G F.rep g
    have hplaq_bd : ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (U : Link4D N → G),
        |wilsonAction4D T.s_plaq T.β_eff U| ≤
          b_max * ((Fintype.card (Plaquette4D N) : ℝ) * (d : ℝ)) := by
      intro N _ U
      unfold wilsonAction4D
      rw [abs_mul]
      refine mul_le_mul hβ_abs ?_ (abs_nonneg _) hb_max_nn
      calc |∑ p : Plaquette4D N, T.s_plaq (plaquetteHolonomy4D U p)|
          ≤ ∑ p : Plaquette4D N, |T.s_plaq (plaquetteHolonomy4D U p)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : Plaquette4D N, (d : ℝ) := Finset.sum_le_sum fun _ _ ↦ hs_bd _
        _ = (Fintype.card (Plaquette4D N) : ℝ) * (d : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hrect_bd : ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (U : Link4D N → G),
        |T.c_rect * symanzikRectAction4D T.s_plaq U| ≤
          C_rect * (12 * (Fintype.card (Site4D N) : ℝ) * (d : ℝ)) := by
      intro N _ U
      rw [abs_mul, symanzikRectAction4D_eq_sum_rect1x2]
      refine mul_le_mul htube.hrect_bd ?_ (abs_nonneg _) hC_rect
      calc |∑ r : Rect1x2_4D N, T.s_plaq (rect1x2Holonomy4D U r.1 r.2.1.1 r.2.1.2)|
          ≤ ∑ r : Rect1x2_4D N, |T.s_plaq (rect1x2Holonomy4D U r.1 r.2.1.1 r.2.1.2)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r : Rect1x2_4D N, (d : ℝ) := Finset.sum_le_sum fun _ _ ↦ hs_bd _
        _ = 12 * (Fintype.card (Site4D N) : ℝ) * (d : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
              card_orderedDistinctAxes4D, nsmul_eq_mul]
            push_cast; ring
    have hloc_bd : ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (U : Link4D N → G),
        |localPatchAction4D T.Φ_loc U| ≤ (Fintype.card (Site4D N) : ℝ) * B_Φ := by
      intro N _ U
      unfold localPatchAction4D
      calc |∑ x : Site4D N, T.Φ_loc (patchAt4D r₀ U x)|
          ≤ ∑ x : Site4D N, |T.Φ_loc (patchAt4D r₀ U x)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x : Site4D N, B_Φ := Finset.sum_le_sum fun _ _ ↦ htube.hΦ_bd _
        _ = (Fintype.card (Site4D N) : ℝ) * B_Φ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hWh_c : Continuous (dressedBoltzmann4D (N := boxHalf4D M₀) T.s_plaq T.β_eff T.c_rect
        (localPatchAction4D T.Φ_loc)) :=
      (continuous_wilsonBoltzmann4D G T.hs_cont T.β_eff).mul
        (Real.continuous_exp.comp
          ((continuous_const.mul (continuous_symanzikRectAction4D T.hs_cont)).add
            (continuous_localPatchAction4D T.hΦ_cont)))
    have hWf_c : Continuous (dressedBoltzmann4D (N := boxFull4D M₀) T.s_plaq T.β_eff T.c_rect
        (localPatchAction4D T.Φ_loc)) :=
      (continuous_wilsonBoltzmann4D G T.hs_cont T.β_eff).mul
        (Real.continuous_exp.comp
          ((continuous_const.mul (continuous_symanzikRectAction4D T.hs_cont)).add
            (continuous_localPatchAction4D T.hΦ_cont)))
    have hZh_pos : 0 < dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxHalf4D M₀)
        (localPatchAction4D T.Φ_loc) := by
      unfold dressedPartition4D
      obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hWh_c.continuousOn
      calc (0 : ℝ) < dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect
            (localPatchAction4D T.Φ_loc) u₀ := mul_pos (Real.exp_pos _) (Real.exp_pos _)
        _ = ∫ _ : Link4D (boxHalf4D M₀) → G,
              dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect (localPatchAction4D T.Φ_loc) u₀
              ∂(linkHaar4D G (boxHalf4D M₀)) := by simp
        _ ≤ ∫ U, dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect (localPatchAction4D T.Φ_loc) U
              ∂(linkHaar4D G (boxHalf4D M₀)) :=
            integral_mono (integrable_const _) (integrable_continuous_linkHaar4D G hWh_c)
              fun U ↦ hu₀ (Set.mem_univ U)
    have hZh_le : dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxHalf4D M₀)
        (localPatchAction4D T.Φ_loc) ≤ Real.exp E_h := by
      unfold dressedPartition4D
      calc (∫ U, dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect (localPatchAction4D T.Φ_loc) U
            ∂(linkHaar4D G (boxHalf4D M₀)))
          ≤ ∫ _ : Link4D (boxHalf4D M₀) → G, Real.exp E_h ∂(linkHaar4D G (boxHalf4D M₀)) := by
            refine integral_mono (integrable_continuous_linkHaar4D G hWh_c) (integrable_const _)
              fun U ↦ ?_
            unfold dressedBoltzmann4D wilsonBoltzmann4D symanzikPolymerTilt
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have h1 := le_abs_self (wilsonAction4D T.s_plaq T.β_eff U)
            have h2 := le_abs_self (T.c_rect * symanzikRectAction4D T.s_plaq U)
            have h3 := le_abs_self (localPatchAction4D T.Φ_loc U)
            have hp := hplaq_bd U
            have hr := hrect_bd U
            have hl := hloc_bd U
            dsimp [E_h, P_h, N_h]
            linarith
        _ = Real.exp E_h := by simp
    have hZf_ge : Real.exp (-E_f) ≤ dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxFull4D M₀)
        (localPatchAction4D T.Φ_loc) := by
      unfold dressedPartition4D
      calc Real.exp (-E_f)
          = ∫ _ : Link4D (boxFull4D M₀) → G, Real.exp (-E_f) ∂(linkHaar4D G (boxFull4D M₀)) := by
            simp
        _ ≤ ∫ V, dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect (localPatchAction4D T.Φ_loc) V
              ∂(linkHaar4D G (boxFull4D M₀)) := by
            refine integral_mono (integrable_const _) (integrable_continuous_linkHaar4D G hWf_c)
              fun V ↦ ?_
            unfold dressedBoltzmann4D wilsonBoltzmann4D symanzikPolymerTilt
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have hp := (abs_le.mp (hplaq_bd V)).1
            have hr := (abs_le.mp (hrect_bd V)).1
            have hl := (abs_le.mp (hloc_bd V)).1
            dsimp [E_f, P_f, N_f]
            linarith
    have hlog_h : Real.log (dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxHalf4D M₀)
        (localPatchAction4D T.Φ_loc)) ≤ E_h := by
      rw [← Real.log_exp E_h]; exact Real.log_le_log hZh_pos hZh_le
    have hlog_f : -E_f ≤ Real.log (dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxFull4D M₀)
        (localPatchAction4D T.Φ_loc)) := by
      rw [← Real.log_exp (-E_f)]; exact Real.log_le_log (Real.exp_pos _) hZf_ge
    have hdressed_le : dressedSwapDefect4D G T.s_plaq T.β_eff T.c_rect M₀
        (localPatchAction4D T.Φ_loc) (localPatchAction4D T.Φ_loc) ≤ 2 * E_h + E_f := by
      unfold dressedSwapDefect4D; linarith
    dsimp [M_ceil]
    linarith [(abs_le.mp hcl).2]

/-- **`ISCC3c` (`multistep_reblock_routing_to_coupledL1`):**
    Combines `m`-step `FCBM4a` (`iterated_reblock_banach_le_two_sup`) at
    `sharpReblockPatchRadius = 417` with `SPLR4` (`shortPolymerToPatch4D_sum_eq`,
    `shortPolymerToPatch4D_sup_and_osc_le`) on `Nf μ = 2 * N₀ μ` (`3 * r₀ + 1 ≤ N₀ μ`):
    1. `polymerBanachNorm (sharpNonTreeCTRate aBlockUV / 2) (torusSpan4D N₀) (K_step 0) ≤ 2 * δ_max`
       across arbitrary `m : ℕ`;
    2. Every coarse-shift-covariant, patch-local polymer family `W` on `Site4D Nf` dominated by
       `K_step 1` decomposes with **zero dropped clusters** into `W ∅ V`,
       `localPatchAction4D (shortPolymerToPatch4D r₀ hNf W) V` (bounded in supremum by `B_Φ` and
       `OscBound ≤ 2 * B_Φ`), medium polymers (`r₀ + 1 ≤ span < L_wrap`), and wrapping tail
       (`L_wrap ≤ span`) bounded by
       `≤ 2 * δ_max * Real.exp (-(sharpNonTreeCTRate aBlockUV / 2) * L_wrap)` when
       `r₀ + 1 = sharpReblockPatchRadius`. -/
theorem multistep_reblock_routing_to_coupledL1
    {N₀ Nf : Fin 4 → ℕ} [∀ μ, NeZero (N₀ μ)] [∀ μ, NeZero (Nf μ)]
    {G : Type*} [One G] {r₀ : ℕ}
    (hN₀ : ∀ μ : Fin 4, 3 * r₀ + 1 ≤ N₀ μ)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * N₀ μ)
    (m : ℕ) {δ_max : ℝ} (hδ : 0 ≤ δ_max)
    (K_step : ∀ s : ℕ, Finset (Site4D (dyadicTorusSeq N₀ s)) → ℝ)
    (ΔK : ∀ s : ℕ, Finset (Site4D (dyadicTorusSeq N₀ s)) → ℝ)
    (hK_top : K_step m = 0)
    (hstep_pt : ∀ s : ℕ, s < m → ∀ Γ : Finset (Site4D (dyadicTorusSeq N₀ s)),
      |K_step s Γ - reblockPolymerActivity (fun _ ↦ rfl) sharpReblockPatchRadius
        (K_step (s + 1)) Γ| ≤ ΔK s Γ)
    (hΔ_bd : ∀ s : ℕ, s < m →
      polymerBanachNorm (sharpNonTreeCTRate aBlockUV / 2)
        (torusSpan4D (dyadicTorusSeq N₀ s)) (ΔK s) ≤ δ_max)
    (W : Finset (Site4D Nf) → (Link4D N₀ → G) → ℝ)
    (K_fine : Finset (Site4D Nf) → ℝ)
    (hWK : ∀ (γ : Finset (Site4D Nf)) (V : Link4D N₀ → G), |W γ V| ≤ |K_fine γ|)
    (hloc : ∀ (γ : Finset (Site4D Nf)) (V₁ V₂ : Link4D N₀ → G),
      (coarsePolymerProj hNf γ).Nonempty →
      torusSpan4D N₀ (coarsePolymerProj hNf γ) ≤ r₀ →
      patchAt4D r₀ V₁ (anchorSite4D r₀ (coarsePolymerProj hNf γ)) =
        patchAt4D r₀ V₂ (anchorSite4D r₀ (coarsePolymerProj hNf γ)) →
      W γ V₁ = W γ V₂)
    (hshift : ∀ (v : Site4D N₀) (γ : Finset (Site4D Nf)) (V : Link4D N₀ → G),
      W (equivShiftFinePolymer hNf v γ) V = W γ (fun e ↦ V (e.1 + v, e.2))) :
    let κ := sharpNonTreeCTRate aBlockUV / 2
    let Φ_loc := shortPolymerToPatch4D r₀ hNf W
    let B_Φ := shortAnchorNormBound r₀ hNf K_fine
    polymerBanachNorm κ (torusSpan4D N₀) (K_step 0) ≤ 2 * δ_max ∧
    0 ≤ B_Φ ∧
    (∀ p : PatchLinkIdx r₀ → G, |Φ_loc p| ≤ B_Φ) ∧
    Aperanton.Measure.OscBound Φ_loc (fun _ ↦ 2 * B_Φ) ∧
    (∀ V : Link4D N₀ → G,
      (∑ γ : Finset (Site4D Nf), W γ V) =
        W ∅ V + localPatchAction4D Φ_loc V +
          ∑ Γ_c : Finset (Site4D N₀),
            reblockPolymerActivity hNf (r₀ + 1) (fun γ ↦ W γ V) Γ_c) ∧
    (∀ L_wrap : ℕ,
      |∑ Γ_c ∈ Finset.univ.filter (fun Γ : Finset (Site4D N₀) ↦ L_wrap ≤ torusSpan4D N₀ Γ),
          K_step 0 Γ_c| ≤
        2 * δ_max * Real.exp (-κ * (L_wrap : ℝ))) := by
  intro κ Φ_loc B_Φ
  have hbanach := iterated_reblock_banach_le_two_sup m hδ K_step ΔK hK_top hstep_pt hΔ_bd
  obtain ⟨hB_nn, hsup, hosc, _, _⟩ := shortPolymerToPatch4D_sup_and_osc_le hN₀ hNf W K_fine hWK
  have hκ_pos : 0 < κ := by
    dsimp [κ]; linarith [sharpNonTreeCTRate_aBlockUV_ge.1]
  refine ⟨hbanach, hB_nn, hsup, hosc,
    fun V ↦ shortPolymerToPatch4D_sum_eq hN₀ hNf W hloc hshift V, fun L_wrap ↦ ?_⟩
  let S_wrap := Finset.univ.filter (fun Γ : Finset (Site4D N₀) ↦ L_wrap ≤ torusSpan4D N₀ Γ)
  have hexp_pos : 0 < Real.exp (κ * (L_wrap : ℝ)) := Real.exp_pos _
  have hterm : ∀ Γ_c ∈ S_wrap,
      |K_step 0 Γ_c| * Real.exp (κ * (L_wrap : ℝ)) ≤
        |K_step 0 Γ_c| * Real.exp (κ * (torusSpan4D N₀ Γ_c : ℝ)) := by
    intro Γ_c hΓ
    have hLw : (L_wrap : ℝ) ≤ (torusSpan4D N₀ Γ_c : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp hΓ).2
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hLw hκ_pos.le)) (abs_nonneg _)
  have hmul_le : |∑ Γ_c ∈ S_wrap, K_step 0 Γ_c| * Real.exp (κ * (L_wrap : ℝ)) ≤ 2 * δ_max := by
    calc |∑ Γ_c ∈ S_wrap, K_step 0 Γ_c| * Real.exp (κ * (L_wrap : ℝ))
        ≤ (∑ Γ_c ∈ S_wrap, |K_step 0 Γ_c|) * Real.exp (κ * (L_wrap : ℝ)) :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hexp_pos.le
      _ = ∑ Γ_c ∈ S_wrap, |K_step 0 Γ_c| * Real.exp (κ * (L_wrap : ℝ)) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ Γ_c ∈ S_wrap, |K_step 0 Γ_c| * Real.exp (κ * (torusSpan4D N₀ Γ_c : ℝ)) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ Γ_c : Finset (Site4D N₀),
            |K_step 0 Γ_c| * Real.exp (κ * (torusSpan4D N₀ Γ_c : ℝ)) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
      _ ≤ 2 * δ_max := hbanach
  calc |∑ Γ_c ∈ S_wrap, K_step 0 Γ_c|
      = (|∑ Γ_c ∈ S_wrap, K_step 0 Γ_c| * Real.exp (κ * (L_wrap : ℝ))) *
          Real.exp (-κ * (L_wrap : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ (2 * δ_max) * Real.exp (-κ * (L_wrap : ℝ)) :=
        mul_le_mul_of_nonneg_right hmul_le (Real.exp_pos _).le

end ISCC3

/-! ## Section 4 (`ISCC4`): Relative Two-Depth Cutoff Comparison Theorem (§49.1 & §50.1 Row 7) -/

section ISCC4

private lemma card_site4D_half_and_full (M₀ : ℕ) [NeZero M₀] :
    (Fintype.card (Site4D (boxHalf4D M₀)) : ℝ) = 8 * (M₀ : ℝ) ^ 4 ∧
      (Fintype.card (Site4D (boxFull4D M₀)) : ℝ) = 16 * (M₀ : ℝ) ^ 4 := by
  constructor
  · rw [card_site4D]
    push_cast
    simp [Fin.prod_univ_four, boxHalf4D]
    ring
  · rw [card_site4D]
    push_cast
    simp [Fin.prod_univ_four, boxFull4D]
    ring

private lemma card_plaquette4D_eq_six_site4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] :
    (Fintype.card (Plaquette4D N) : ℝ) = 6 * (Fintype.card (Site4D N) : ℝ) := by
  have hp6 : Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } = 6 := by decide
  have hprod : Fintype.card (Plaquette4D N) = 6 * Fintype.card (Site4D N) := by
    rw [Fintype.card_prod, hp6, mul_comm]
  exact_mod_cast hprod

/-- **`ISCC4a` (`dressedSwapDefect4D_lipschitz_in_params`):**
    Coarse-only `32 * M₀ ^ 4` Lipschitz continuity of `dressedSwapDefect4D` in `(β, c_rect, Φ)` at
    fixed coarse side `M₀ : ℕ [NeZero M₀]` (`|s g| ≤ b`, `|Φ₁ p - Φ₂ p| ≤ δ_Φ`). -/
theorem dressedSwapDefect4D_lipschitz_in_params
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {r₀ : ℕ} {s : G → ℝ} (hs : Continuous s)
    {b : ℝ} (hb : ∀ g : G, |s g| ≤ b)
    (β₁ c₁ β₂ c₂ : ℝ)
    {Φ₁ Φ₂ : (PatchLinkIdx r₀ → G) → ℝ}
    (hΦ₁ : Continuous Φ₁) (hΦ₂ : Continuous Φ₂)
    {δ_Φ : ℝ} (hδΦ : ∀ p : PatchLinkIdx r₀ → G, |Φ₁ p - Φ₂ p| ≤ δ_Φ)
    (M₀ : ℕ) [NeZero M₀] :
    |dressedSwapDefect4D G s β₁ c₁ M₀
          (localPatchAction4D Φ₁) (localPatchAction4D Φ₁) -
        dressedSwapDefect4D G s β₂ c₂ M₀
          (localPatchAction4D Φ₂) (localPatchAction4D Φ₂)| ≤
      32 * (M₀ : ℝ) ^ 4 * (6 * b * |β₁ - β₂| + 12 * b * |c₁ - c₂| + δ_Φ) := by
  have hb_nn : 0 ≤ b := (abs_nonneg _).trans (hb 1)
  have hδ_nn : 0 ≤ δ_Φ := (abs_nonneg _).trans (hδΦ (fun _ ↦ 1))
  set Δ_st : ℝ := 6 * b * |β₁ - β₂| + 12 * b * |c₁ - c₂| + δ_Φ
  have hΔ_nn : 0 ≤ Δ_st := by dsimp [Δ_st]; positivity
  -- Express `dressedBoltzmann4D s β₁ c₁ (localPatchAction4D Φ₁)` as `dressedBoltzmann4D s β₂ c₂`
  -- with an additive exponent shift `R_diff`!
  have hpart_diff : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      |Real.log (dressedPartition4D G s β₁ c₁ N (localPatchAction4D Φ₁)) -
          Real.log (dressedPartition4D G s β₂ c₂ N (localPatchAction4D Φ₂))| ≤
        (Fintype.card (Site4D N) : ℝ) * Δ_st := by
    intro N _
    let P_sum : (Link4D N → G) → ℝ := fun U ↦
      ∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)
    let R_diff : (Link4D N → G) → ℝ := fun U ↦
      (β₁ - β₂) * P_sum U + (c₁ - c₂) * symanzikRectAction4D s U +
        (localPatchAction4D Φ₁ U - localPatchAction4D Φ₂ U)
    have hplaqSum_cont : Continuous P_sum :=
      continuous_finsetSum _ fun p _ ↦ hs.comp (continuous_plaquetteHolonomy4D G p)
    have hR_cont : Continuous R_diff :=
      ((continuous_const.mul hplaqSum_cont).add
        (continuous_const.mul (continuous_symanzikRectAction4D hs))).add
        ((continuous_localPatchAction4D hΦ₁).sub (continuous_localPatchAction4D hΦ₂))
    have hZ_eq : dressedPartition4D G s β₁ c₁ N (localPatchAction4D Φ₁) =
        dressedPartition4D G s β₂ c₂ N (fun U ↦ localPatchAction4D Φ₂ U + R_diff U) := by
      unfold dressedPartition4D
      refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
      unfold dressedBoltzmann4D wilsonBoltzmann4D wilsonAction4D symanzikPolymerTilt
      dsimp only [R_diff, P_sum]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have hR_bd : ∀ U : Link4D N → G, |R_diff U| ≤ (Fintype.card (Site4D N) : ℝ) * Δ_st := by
      intro U
      dsimp [R_diff]
      have hp : |(β₁ - β₂) * P_sum U| ≤
          |β₁ - β₂| * (6 * (Fintype.card (Site4D N) : ℝ) * b) := by
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        dsimp [P_sum]
        calc |∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)|
            ≤ ∑ p : Plaquette4D N, |s (plaquetteHolonomy4D U p)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p : Plaquette4D N, b := Finset.sum_le_sum fun _ _ ↦ hb _
          _ = 6 * (Fintype.card (Site4D N) : ℝ) * b := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_plaquette4D_eq_six_site4D]
      have hr : |(c₁ - c₂) * symanzikRectAction4D s U| ≤
          |c₁ - c₂| * (12 * (Fintype.card (Site4D N) : ℝ) * b) := by
        rw [abs_mul, symanzikRectAction4D_eq_sum_rect1x2]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc |∑ r : Rect1x2_4D N, s (rect1x2Holonomy4D U r.1 r.2.1.1 r.2.1.2)|
            ≤ ∑ r : Rect1x2_4D N, |s (rect1x2Holonomy4D U r.1 r.2.1.1 r.2.1.2)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _r : Rect1x2_4D N, b := Finset.sum_le_sum fun _ _ ↦ hb _
          _ = 12 * (Fintype.card (Site4D N) : ℝ) * b := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
                card_orderedDistinctAxes4D, nsmul_eq_mul]
              push_cast; ring
      have hl : |localPatchAction4D Φ₁ U - localPatchAction4D Φ₂ U| ≤
          (Fintype.card (Site4D N) : ℝ) * δ_Φ := by
        unfold localPatchAction4D
        rw [← Finset.sum_sub_distrib]
        calc |∑ x : Site4D N, (Φ₁ (patchAt4D r₀ U x) - Φ₂ (patchAt4D r₀ U x))|
            ≤ ∑ x : Site4D N, |Φ₁ (patchAt4D r₀ U x) - Φ₂ (patchAt4D r₀ U x)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _x : Site4D N, δ_Φ := Finset.sum_le_sum fun _ _ ↦ hδΦ _
          _ = (Fintype.card (Site4D N) : ℝ) * δ_Φ := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have ht1 := abs_add_le ((β₁ - β₂) * P_sum U + (c₁ - c₂) * symanzikRectAction4D s U)
        (localPatchAction4D Φ₁ U - localPatchAction4D Φ₂ U)
      have ht2 := abs_add_le ((β₁ - β₂) * P_sum U) ((c₁ - c₂) * symanzikRectAction4D s U)
      dsimp [Δ_st]
      linarith [ht1, ht2, hp, hr, hl]
    rw [hZ_eq]
    exact log_dressedPartition4D_add_rem_diff_le G hs β₂ c₂
      (continuous_localPatchAction4D hΦ₂) hR_cont hR_bd
  have hh := hpart_diff (boxHalf4D M₀)
  have hf := hpart_diff (boxFull4D M₀)
  obtain ⟨hcard_h, hcard_f⟩ := card_site4D_half_and_full M₀
  rw [hcard_h] at hh
  rw [hcard_f] at hf
  unfold dressedSwapDefect4D
  set Lh₁ := Real.log (dressedPartition4D G s β₁ c₁ (boxHalf4D M₀) (localPatchAction4D Φ₁))
  set Lf₁ := Real.log (dressedPartition4D G s β₁ c₁ (boxFull4D M₀) (localPatchAction4D Φ₁))
  set Lh₂ := Real.log (dressedPartition4D G s β₂ c₂ (boxHalf4D M₀) (localPatchAction4D Φ₂))
  set Lf₂ := Real.log (dressedPartition4D G s β₂ c₂ (boxFull4D M₀) (localPatchAction4D Φ₂))
  have hrew : (2 * Lh₁ - Lf₁) - (2 * Lh₂ - Lf₂) = 2 * (Lh₁ - Lh₂) - (Lf₁ - Lf₂) := by ring
  rw [hrew]
  have htri := abs_sub (2 * (Lh₁ - Lh₂)) (Lf₁ - Lf₂)
  have h2L : |2 * (Lh₁ - Lh₂)| = 2 * |Lh₁ - Lh₂| := by rw [abs_mul, abs_of_pos two_pos]
  linarith [htri, h2L, hh, hf]

/-- **`ISCC4b` (`twoDepth_matched_exit_swapDefect_diff_le`):**
    **Relative Two-Depth Cutoff Comparison Theorem** (`Reading Log §49.1 & §50.1 Row 7`):
    compares `swapDefect4D G F.wilsonPlaq T_N.β_bare (2 ^ N * M₀)` and
    `swapDefect4D G F.wilsonPlaq T_K.β_bare (2 ^ K * M₀)` across any two blocking depths `N, K : ℕ`
    landing in `InGeneralAmplitudeCoupledTube` on the fixed coarse torus `M₀` with **zero
    `2 ^ (4 * N)` or `2 ^ (4 * K)` fine-volume factor**. -/
theorem twoDepth_matched_exit_swapDefect_diff_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {r₀ M₀ N K : ℕ} [NeZero M₀]
    {β_lo_N β_hi_N C_rect_N B_Φ_N η_wrap_N η_l1_N : ℝ}
    {β_lo_K β_hi_K C_rect_K B_Φ_K η_wrap_K η_l1_K δ_Φ : ℝ}
    (hwrap_N : 0 ≤ η_wrap_N) (hl1_N : 0 ≤ η_l1_N) (hl1_N_le : η_l1_N ≤ 1 / 4)
    (hwrap_K : 0 ≤ η_wrap_K) (hl1_K : 0 ≤ η_l1_K) (hl1_K_le : η_l1_K ≤ 1 / 4)
    (T_N T_K : CoupledL1SchurTheory G r₀ M₀)
    (hN_len : T_N.sharpnesses.length = N)
    (hK_len : T_K.sharpnesses.length = K)
    (hs_N : T_N.s_plaq = F.wilsonPlaq)
    (hs_K : T_K.s_plaq = F.wilsonPlaq)
    (htube_N : InGeneralAmplitudeCoupledTube G r₀ β_lo_N β_hi_N C_rect_N B_Φ_N η_wrap_N η_l1_N T_N)
    (htube_K : InGeneralAmplitudeCoupledTube G r₀ β_lo_K β_hi_K C_rect_K B_Φ_K η_wrap_K η_l1_K T_K)
    (hδΦ : ∀ p : PatchLinkIdx r₀ → G, |T_N.Φ_loc p - T_K.Φ_loc p| ≤ δ_Φ) :
    |swapDefect4D G F.wilsonPlaq T_N.β_bare (2 ^ N * M₀) -
        swapDefect4D G F.wilsonPlaq T_K.β_bare (2 ^ K * M₀)| ≤
      (4 * η_wrap_N + 8 * η_l1_N) + (4 * η_wrap_K + 8 * η_l1_K) +
        32 * (M₀ : ℝ) ^ 4 *
          (6 * (d : ℝ) * |T_N.β_eff - T_K.β_eff| +
            12 * (d : ℝ) * |T_N.c_rect - T_K.c_rect| + δ_Φ) := by
  let _ : NeZero (2 ^ T_N.sharpnesses.length * M₀) :=
    ⟨Nat.mul_ne_zero (pow_ne_zero _ two_ne_zero) (NeZero.ne M₀)⟩
  let _ : NeZero (2 ^ T_K.sharpnesses.length * M₀) :=
    ⟨Nat.mul_ne_zero (pow_ne_zero _ two_ne_zero) (NeZero.ne M₀)⟩
  have hdef_N : GradedBridgeReduction4D.theoryDefect G T_N.sideTheory M₀ =
      swapDefect4D G F.wilsonPlaq T_N.β_bare (2 ^ N * M₀) := by
    rw [T_N.hpush, GradedBridgeReduction4D.theoryDefect_blockAlong G T_N.hs_cont T_N.sharpnesses
      (GradedBridgeReduction4D.wilsonTheory G T_N.hs_cont T_N.β_bare) M₀,
      GradedBridgeReduction4D.theoryDefect_wilsonTheory G T_N.hs_cont T_N.hβ_bare
        (2 ^ T_N.sharpnesses.length * M₀), hs_N, hN_len]
  have hdef_K : GradedBridgeReduction4D.theoryDefect G T_K.sideTheory M₀ =
      swapDefect4D G F.wilsonPlaq T_K.β_bare (2 ^ K * M₀) := by
    rw [T_K.hpush, GradedBridgeReduction4D.theoryDefect_blockAlong G T_K.hs_cont T_K.sharpnesses
      (GradedBridgeReduction4D.wilsonTheory G T_K.hs_cont T_K.β_bare) M₀,
      GradedBridgeReduction4D.theoryDefect_wilsonTheory G T_K.hs_cont T_K.hβ_bare
        (2 ^ T_K.sharpnesses.length * M₀), hs_K, hK_len]
  have hcl_N :=
    (generalAmplitudeTube_defect_close_to_dressed G hwrap_N hl1_N hl1_N_le T_N htube_N).1
  have hcl_K :=
    (generalAmplitudeTube_defect_close_to_dressed G hwrap_K hl1_K hl1_K_le T_K htube_K).1
  rw [hdef_N, hs_N] at hcl_N
  rw [hdef_K, hs_K] at hcl_K
  have hlip := dressedSwapDefect4D_lipschitz_in_params G F.continuous_wilsonPlaq
    (abs_charPlaq_le_dim G F.rep) T_N.β_eff T_N.c_rect T_K.β_eff T_K.c_rect
    T_N.hΦ_cont T_K.hΦ_cont hδΦ M₀
  set SN := swapDefect4D G F.wilsonPlaq T_N.β_bare (2 ^ N * M₀)
  set SK := swapDefect4D G F.wilsonPlaq T_K.β_bare (2 ^ K * M₀)
  set DN := dressedSwapDefect4D G F.wilsonPlaq T_N.β_eff T_N.c_rect M₀
    (localPatchAction4D T_N.Φ_loc) (localPatchAction4D T_N.Φ_loc)
  set DK := dressedSwapDefect4D G F.wilsonPlaq T_K.β_eff T_K.c_rect M₀
    (localPatchAction4D T_K.Φ_loc) (localPatchAction4D T_K.Φ_loc)
  have hsplit : SN - SK = (SN - DN) + (DN - DK) - (SK - DK) := by ring
  rw [hsplit]
  have ht1 := abs_sub ((SN - DN) + (DN - DK)) (SK - DK)
  have ht2 := abs_add_le (SN - DN) (DN - DK)
  linarith [ht1, ht2, hcl_N, hcl_K, hlip]

/-- **`ISCC4c` (`finerDepth_cold_and_cubic_of_refDepth_cold`):**
    Transfers reference-depth coldness `swapDefect4D G F.wilsonPlaq T_K.β_bare (2 ^ K * M₀)`
    `≤ 1 / 160` across matched coarse exit budget `≤ 1 / 160` to `swapDefect4D ≤ 1 / 80` and
    (`[SimplyConnectedSpace G]`) `cubicDefect ≤ 1 / 120` at `8 * (2 ^ N * M₀)` for every depth `N`.
-/
theorem finerDepth_cold_and_cubic_of_refDepth_cold
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {r₀ M₀ N K : ℕ} [NeZero M₀]
    {β_lo_N β_hi_N C_rect_N B_Φ_N η_wrap_N η_l1_N : ℝ}
    {β_lo_K β_hi_K C_rect_K B_Φ_K η_wrap_K η_l1_K δ_Φ : ℝ}
    (hwrap_N : 0 ≤ η_wrap_N) (hl1_N : 0 ≤ η_l1_N) (hl1_N_le : η_l1_N ≤ 1 / 4)
    (hwrap_K : 0 ≤ η_wrap_K) (hl1_K : 0 ≤ η_l1_K) (hl1_K_le : η_l1_K ≤ 1 / 4)
    (T_N T_K : CoupledL1SchurTheory G r₀ M₀)
    (hN_len : T_N.sharpnesses.length = N)
    (hK_len : T_K.sharpnesses.length = K)
    (hs_N : T_N.s_plaq = F.wilsonPlaq)
    (hs_K : T_K.s_plaq = F.wilsonPlaq)
    (htube_N : InGeneralAmplitudeCoupledTube G r₀ β_lo_N β_hi_N C_rect_N B_Φ_N η_wrap_N η_l1_N T_N)
    (htube_K : InGeneralAmplitudeCoupledTube G r₀ β_lo_K β_hi_K C_rect_K B_Φ_K η_wrap_K η_l1_K T_K)
    (hδΦ : ∀ p : PatchLinkIdx r₀ → G, |T_N.Φ_loc p - T_K.Φ_loc p| ≤ δ_Φ)
    (href_cold : swapDefect4D G F.wilsonPlaq T_K.β_bare (2 ^ K * M₀) ≤ 1 / 160)
    (hbudget :
      (4 * η_wrap_N + 8 * η_l1_N) + (4 * η_wrap_K + 8 * η_l1_K) +
        32 * (M₀ : ℝ) ^ 4 *
          (6 * (d : ℝ) * |T_N.β_eff - T_K.β_eff| +
            12 * (d : ℝ) * |T_N.c_rect - T_K.c_rect| + δ_Φ) ≤ 1 / 160) :
    SimplyConnectedSpace (faithfulRange F) ∧
      swapDefect4D G F.wilsonPlaq T_N.β_bare (2 ^ N * M₀) ≤ 1 / 80 ∧
      cubicDefect G F.rep T_N.β_bare (8 * (2 ^ N * M₀)) ≤ 1 / 120 := by
  have hsc_range : SimplyConnectedSpace (faithfulRange F) :=
    (faithfulRange_haar_and_swapDefect_eq F).2.2.1 inferInstance
  have hdiff := twoDepth_matched_exit_swapDefect_diff_le G F
    hwrap_N hl1_N hl1_N_le hwrap_K hl1_K hl1_K_le T_N T_K hN_len hK_len hs_N hs_K
    htube_N htube_K hδΦ
  have hsw_N : swapDefect4D G F.wilsonPlaq T_N.β_bare (2 ^ N * M₀) ≤ 1 / 80 := by
    linarith [(abs_le.mp hdiff).2, href_cold, hbudget]
  have hpos_NM : 0 < 2 ^ N * M₀ :=
    Nat.mul_pos (pow_pos two_pos N) (Nat.pos_of_ne_zero (NeZero.ne M₀))
  have hplaq_eq : F.wilsonPlaq = charPlaq G F.rep := rfl
  rw [hplaq_eq] at hsw_N
  have hcub := (cubicDefect_eight_mul_le_bar_of_swapDefect_le_bar G F.rep T_N.hβ_bare
    hpos_NM hsw_N).1
  exact ⟨hsc_range, hsw_N, hcub⟩

end ISCC4

end

end Aperanton.IteratedSchurClusterAndCutoffComparison4D
