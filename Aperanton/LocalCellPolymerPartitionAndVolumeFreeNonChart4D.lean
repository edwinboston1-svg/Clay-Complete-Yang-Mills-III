import Aperanton.CoarseBlockBackgroundActionAndChartCutoff4D

set_option linter.style.header false

/-!
# Local Cell-by-Cell Polymer Partition, Local `Λᶜ` Chart-Ball Saturation,
# and Volume-Free Multi-Cell Non-Chart Peierls Bounds (`LCPP1`–`LCPP4`)

Preregistered in `DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`,
Section 61 (`c0a5517e48`), strictly before creating any file in `LEAN/`.
`W = 0` on classical Balaban local cell-by-cell large-field/small-field binomial-subset
partitions of unity, product-measure integration over pairwise-disjoint coarse links, and
Kotecký–Preiss cell-activity bounds.

## Contents

1. **`LCPP1`:** Exact `6`-plaquette coarse cell `coarseCellPlaqFinset`, `96`-plaquette fine cell
   `fineCellPlaqFinset`, `≤ 5`-cell forward neighborhood `cellShiftNbr`, local cell cutoffs
   `coarseCellSmallCutoff` / `fineCellSmallCutoff`, exact Balaban `2^{|Site4D Nc|}` polymer
   partition of unity `cellPolymerZoneWeight`, exact support localization on `Λ` (`∃ p, δ < D_p`)
   and `Λᶜ` (`∀ p, D_p < 2 * δ`), and **Local `Λᶜ` Chart-Ball Fine-Cutoff Saturation**
   (`local_chartPerturbed_fineCellSmallCutoff_eq_one`, zero global assumption on `V` or `ξ`).
2. **`LCPP2`:** Local cell chart event `cellInChart`, multi-cell non-chart region
   `multiCellNonChartRegion`, exact multi-link product factorization
   `integral_finset_link_prod_stapledBlockKer`, and **Volume-Free Multi-Cell Non-Chart Peierls
   Bound** (`stepStapledMultiCellNonChartTail_l1_le`):
   `≤ (4 * (haarBumpMass G F (r_w / 12))⁻¹ * exp(-(a₀ * r_w ^ 2 / 40))) ^ Ω.card * ∫ W_cut`,
   with **zero global torus volume factor `|Site4D Nc|`**.
3. **`LCPP3`:** Exact `2^{|Site4D Nc|}` chart/non-chart cell partition
   `stepStapledWeight = stepStapledChartPart + ∑ Ω ≠ ∅, stepStapledExactNonChartSector Ω` and
   direct wiring to the `Covariant §38` `UMCP3` volume-free multi-cell large-field Peierls bound
   (`umcp3_multiCell_polymer_peierls_to_fine_zone_l1_le`).
4. **`LCPP4`:** Volume-free local-region marginal non-chart bound
   `stepStapledRegionNonChartTail_l1_le` (`≤ |R| * q_nc * ∫ W_cut`, zero `|Site4D Nc|` factor)
   together with a **genuine measure-theoretic two-sided contrast** (`§62.5`-grade):
   explicit torus-independent `a₀_min(F, r_w, ε)` vs. the measure-theoretic `COUNTKILL` theorem on
   `linkHaar4D` proving that the global chart probability on `W = 1` decays as
   `≤ (1 - c_out) ^ (4 * |Site4D Nc|) → 0`.

## From which hypotheses

Each statement takes the hypotheses it names.  `LCPP2` and `LCPP3` bound the multi-cell
non-chart sectors for a fine weight `W_cut` whose support is small-field on the whole lattice.
`LCPP3b` takes the multi-cell Peierls inequality `UMCP3` as a hypothesis.  The Euclidean
small-field saddle integral on `Λᶜ` and a cluster expansion of `swapDefect4D` are not among the
statements of this file.

## Origin

A text of the working directory of 2026-11-26, the twelfth of a chain of seventeen texts:
folder `STDLIB/build/aperanton/exothen2/unify/integrate_2026-11-26/stack`, file
`LocalCellPolymerPartitionAndVolumeFreeNonChart4D.lean`.  As found it did not compile (36
errors on the repaired texts below it).  The repairs of 2026-12-14 are in proof bodies (the
scripts `chain_generic3.cjs`, `chain_generic4.cjs`, `chain_warnfix.cjs`, `chain12_fix1.cjs` to
`chain12_fix4.cjs`, folder `STDLIB/build/aperanton/exothen2/unify/hand_20261210b/chain`): the
step of a bit inside its cell and into the next cell with the conditional reduced, set
membership stated before an indicator is rewritten, beta before a case split under an
integral, functions given to `Set.indicator_of_mem`, `Finset.single_le_sum` and
`integral_integral_swap`, a majorant bound by a stated product in the place of a nonlinear
search, and the complement in the form of the statement.  Statements: the private
`repUnitary_lcpp` is a definition (as found it was written as a lemma, and its type is not a
proposition); the private `measurableSet_joint_exactCellNonChart_lcpp` takes
`[SecondCountableTopology G]` (as found the Borel sets of the product were not determined);
every other statement is as found.  `LCPP3a` and `LCPP4a` are compiled with a budget of 1600000
heartbeats.
-/

set_option autoImplicit false

namespace Aperanton.LocalCellPolymerPartitionAndVolumeFreeNonChart4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CarrierSmallBallRate4D Aperanton.DressedBlockedTheory4D
open Aperanton.LieExpHaarJacobian4D Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.BlockedWeightSchurExtraction4D Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.UVMultiscalePolymerDescent4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.CoarseSmallFieldCutoffAndPeierlsMismatch4D
open Aperanton.BalabanThreeZoneCutoffAndDressedAnnulus4D
open Aperanton.SymanzikRectDominationAndDressedCutoffRemoval4D
open Aperanton.NonTreeChartLocalizationAndSaddleSplit4D
open Aperanton.CoarseBlockBackgroundActionAndChartCutoff4D

noncomputable section

/-! ## Section 1 (`LCPP1`): Local Cell-by-Cell Partition of Unity & Local `Λᶜ` Cutoff Saturation -/

section LCPP1

/-- The `6` coarse plaquettes based at coarse site `x : Site4D Nc`. -/
def coarseCellPlaqFinset (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (x : Site4D Nc) :
    Finset (Plaquette4D Nc) :=
  Finset.univ.filter (fun p : Plaquette4D Nc ↦ p.1 = x)

/-- The `96` fine plaquettes based inside the `2⁴` fine block of coarse cell `x : Site4D Nc`
    (matching the cell plaquette set of `Covariant §38` `UMCP3`). -/
def fineCellPlaqFinset {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nc) :
    Finset (Plaquette4D Nf) :=
  Finset.univ.filter (fun p : Plaquette4D Nf ↦ ((blockSiteEquiv hNf).symm p.1).1 = x)

/-- The `≤ 5`-cell forward neighborhood of coarse cell `x`: `x` together with its `4` forward
    nearest-neighbor shifts `shiftSite4D x μ`. Every fine link of every fine plaquette in
    `fineCellPlaqFinset hNf x` has its base site in `cellShiftNbr x`. -/
def cellShiftNbr {Nc : Fin 4 → ℕ} (x : Site4D Nc) : Finset (Site4D Nc) :=
  insert x (Finset.univ.image (fun μ : Fin 4 ↦ shiftSite4D x μ))

/-- Local coarse-cell small-field cutoff: product of the continuous piecewise-linear cutoff over
    the `6` coarse plaquettes in `coarseCellPlaqFinset Nc x`. -/
def coarseCellSmallCutoff {G : Type*} [Group G] {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (δ : ℝ) (V : Link4D Nc → G) (x : Site4D Nc) : ℝ :=
  ∏ p ∈ coarseCellPlaqFinset Nc x,
    max (0 : ℝ) (min (1 : ℝ) (2 - (s 1 - s (plaquetteHolonomy4D V p)) / δ))

/-- Local fine-cell small-field cutoff: product of the continuous piecewise-linear cutoff over the
    `96` fine plaquettes in `fineCellPlaqFinset hNf x`. -/
def fineCellSmallCutoff {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (s : G → ℝ) (δ : ℝ) (U : Link4D Nf → G) (x : Site4D Nc) : ℝ :=
  ∏ p ∈ fineCellPlaqFinset hNf x,
    max (0 : ℝ) (min (1 : ℝ) (2 - (s 1 - s (plaquetteHolonomy4D U p)) / δ))

/-- Balaban local `Λ / Λᶜ` cell polymer zone weight for any cell cutoff `χ : Site4D Nc → ℝ`:
    `(∏ x ∈ Λ, (1 - χ x)) * (∏ x ∈ univ \ Λ, χ x)`. -/
def cellPolymerZoneWeight {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (χ : Site4D Nc → ℝ) (Λ : Finset (Site4D Nc)) : ℝ :=
  (∏ x ∈ Λ, (1 - χ x)) * (∏ x ∈ Finset.univ \ Λ, χ x)

private lemma plaqFactor_01_lcpp {G : Type*} [Group G] {N : Fin 4 → ℕ}
    (s : G → ℝ) (δ : ℝ) (U : Link4D N → G) (p : Plaquette4D N) :
    0 ≤ max (0 : ℝ) (min (1 : ℝ) (2 - (s 1 - s (plaquetteHolonomy4D U p)) / δ)) ∧
    max (0 : ℝ) (min (1 : ℝ) (2 - (s 1 - s (plaquetteHolonomy4D U p)) / δ)) ≤ 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩

private lemma prod_filter_fiber_eq_univ_lcpp {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (f : α → β) (g : α → ℝ) :
    (∏ b : β, ∏ a ∈ Finset.univ.filter (fun a ↦ f a = b), g a) = ∏ a : α, g a := by
  classical
  have hgen : ∀ s : Finset β,
      (∏ b ∈ s, ∏ a ∈ Finset.univ.filter (fun a ↦ f a = b), g a) =
        ∏ a ∈ Finset.univ.filter (fun a ↦ f a ∈ s), g a := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert b s hbs ih =>
      rw [Finset.prod_insert hbs, ih]
      have hdisj : Disjoint (Finset.univ.filter (fun a ↦ f a = b))
          (Finset.univ.filter (fun a ↦ f a ∈ s)) := by
        rw [Finset.disjoint_filter]
        intro a _ heq hmem
        exact hbs (heq ▸ hmem)
      rw [← Finset.prod_union hdisj]
      refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
      ext a
      simp [Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
  simpa using hgen Finset.univ

/-- **`LCPP1a` (`cellPolymerZoneWeight_partition_of_unity`):**
    Exact Balaban `2^{|Site4D Nc|}` cell-by-cell polymer partition of unity, fiberwise
    factorization of `coarseSmallFieldCutoff`, and exact support localization on both `Λ`
    (`∀ x ∈ Λ, ∃ p ∈ cell(x), δ < D_p`) and `Λᶜ` (`∀ x ∉ Λ, ∀ p ∈ cell(x), D_p < 2 * δ`). -/
theorem cellPolymerZoneWeight_partition_of_unity
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {δ : ℝ} (hδ : 0 < δ) :
    (∀ χ : Site4D Nc → ℝ, ∑ Λ : Finset (Site4D Nc), cellPolymerZoneWeight χ Λ = 1) ∧
    (∀ (χ : Site4D Nc → ℝ), (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) →
      ∀ Λ : Finset (Site4D Nc),
        0 ≤ cellPolymerZoneWeight χ Λ ∧ cellPolymerZoneWeight χ Λ ≤ 1) ∧
    (∀ V : Link4D Nc → G,
      (∏ x : Site4D Nc, coarseCellSmallCutoff F.wilsonPlaq δ V x) =
        coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ V) ∧
    (∀ U : Link4D Nf → G,
      (∏ x : Site4D Nc, fineCellSmallCutoff hNf F.wilsonPlaq δ U x) =
        coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ U) ∧
    (∀ (U : Link4D Nf → G) (Λ : Finset (Site4D Nc)),
      cellPolymerZoneWeight (fineCellSmallCutoff hNf F.wilsonPlaq δ U) Λ ≠ 0 →
      (∀ x ∈ Λ, ∃ p_f ∈ fineCellPlaqFinset hNf x,
        δ < (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p_f)) ∧
      (∀ x ∉ Λ, ∀ p_f ∈ fineCellPlaqFinset hNf x,
        (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p_f) < 2 * δ)) := by
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  refine ⟨fun χ ↦ ?_, fun χ hχ Λ ↦ ?_, fun V ↦ ?_, fun U ↦ ?_, fun U Λ hne ↦ ?_⟩
  · have h1 : (1 : ℝ) = ∏ x : Site4D Nc, ((1 - χ x) + χ x) := by
      refine (Finset.prod_eq_one fun x _ ↦ ?_).symm
      ring
    rw [h1, Finset.prod_add]
    have hpow : (Finset.univ : Finset (Site4D Nc)).powerset = Finset.univ := by
      ext Λ; simp
    rw [hpow]
    rfl
  · constructor
    · exact mul_nonneg
        (Finset.prod_nonneg fun x _ ↦ sub_nonneg.mpr (hχ x).2)
        (Finset.prod_nonneg fun x _ ↦ (hχ x).1)
    · have h1 : (∏ x ∈ Λ, (1 - χ x)) ≤ 1 :=
        Finset.prod_le_one₀ (fun x _ ↦ sub_nonneg.mpr (hχ x).2)
          (fun x _ ↦ by linarith [(hχ x).1])
      have h2 : (∏ x ∈ Finset.univ \ Λ, χ x) ≤ 1 :=
        Finset.prod_le_one₀ (fun x _ ↦ (hχ x).1) (fun x _ ↦ (hχ x).2)
      have h2_nn : 0 ≤ ∏ x ∈ Finset.univ \ Λ, χ x :=
        Finset.prod_nonneg fun x _ ↦ (hχ x).1
      calc (∏ x ∈ Λ, (1 - χ x)) * (∏ x ∈ Finset.univ \ Λ, χ x)
          ≤ 1 * 1 := mul_le_mul h1 h2 h2_nn zero_le_one
        _ = 1 := one_mul 1
  · unfold coarseCellSmallCutoff coarseCellPlaqFinset coarseSmallFieldCutoff
    exact prod_filter_fiber_eq_univ_lcpp (fun p : Plaquette4D Nc ↦ p.1) _
  · unfold fineCellSmallCutoff fineCellPlaqFinset coarseSmallFieldCutoff
    exact prod_filter_fiber_eq_univ_lcpp
      (fun p : Plaquette4D Nf ↦ ((blockSiteEquiv hNf).symm p.1).1) _
  · unfold cellPolymerZoneWeight at hne
    have hne1 : (∏ x ∈ Λ, (1 - fineCellSmallCutoff hNf F.wilsonPlaq δ U x)) ≠ 0 :=
      left_ne_zero_of_mul hne
    have hne2 : (∏ x ∈ Finset.univ \ Λ, fineCellSmallCutoff hNf F.wilsonPlaq δ U x) ≠ 0 :=
      right_ne_zero_of_mul hne
    constructor
    · intro x hx
      have hxne : 1 - fineCellSmallCutoff hNf F.wilsonPlaq δ U x ≠ 0 :=
        Finset.prod_ne_zero_iff.mp hne1 x hx
      by_contra hall
      have hle : ∀ p_f ∈ fineCellPlaqFinset hNf x,
          (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p_f) ≤ δ := fun p_f hp ↦ by
        by_contra hgt
        exact hall ⟨p_f, hp, lt_of_not_ge hgt⟩
      have hcell1 : fineCellSmallCutoff hNf F.wilsonPlaq δ U x = 1 := by
        unfold fineCellSmallCutoff
        refine Finset.prod_eq_one fun p_f hp ↦ ?_
        have hq : (F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p_f)) / δ ≤ 1 :=
          (div_le_one hδ).mpr (by rw [hs1]; exact hle p_f hp)
        rw [min_eq_left (by linarith)]
        exact max_eq_right zero_le_one
      exact hxne (by rw [hcell1, sub_self])
    · intro x hx p_f hp
      have hx_mem : x ∈ Finset.univ \ Λ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      have hxne : fineCellSmallCutoff hNf F.wilsonPlaq δ U x ≠ 0 :=
        Finset.prod_ne_zero_iff.mp hne2 x hx_mem
      have hpne : max (0 : ℝ) (min (1 : ℝ)
          (2 - (F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p_f)) / δ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mp hxne p_f hp
      by_contra hge
      have hge' : 2 * δ ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p_f) :=
        not_lt.mp hge
      have hq : 2 ≤ (F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p_f)) / δ :=
        (le_div_iff₀ hδ).mpr (by rw [hs1]; linarith)
      have hzero : max (0 : ℝ) (min (1 : ℝ)
          (2 - (F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p_f)) / δ)) = 0 :=
        max_eq_left ((min_le_right 1 _).trans (by linarith))
      exact hpne hzero

private def repUnitary_lcpp {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) : Matrix.unitaryGroup (Fin d) ℂ :=
  ⟨F.rep.ρ g, ⟨F.rep.ρ_conjTranspose_mul g, F.rep.ρ_unitary g⟩⟩

private lemma rep_inv_eq_lcpp {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) :
    F.rep.ρ g * F.rep.ρ g⁻¹ = 1 ∧ F.rep.ρ g⁻¹ * F.rep.ρ g = 1 :=
  ⟨by rw [← F.rep.ρ_mul, mul_inv_cancel, F.rep.ρ_one],
   by rw [← F.rep.ρ_mul, inv_mul_cancel, F.rep.ρ_one]⟩

private lemma frobNorm_rep_mul_left_lcpp {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (F.rep.ρ g * A) = frobNorm A :=
  frobNorm_unitary_mul_left (repUnitary_lcpp F g) A

private lemma frobNorm_rep_mul_right_lcpp {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (A : Matrix (Fin d) (Fin d) ℂ) (g : G) :
    frobNorm (A * F.rep.ρ g) = frobNorm A :=
  frobNorm_unitary_mul_right A (repUnitary_lcpp F g)

private lemma frobNorm_rep_sub_one_inv_lcpp {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) :
    frobNorm (F.rep.ρ g⁻¹ - 1) = frobNorm (F.rep.ρ g - 1) := by
  have heq : F.rep.ρ g * (F.rep.ρ g⁻¹ - 1) = 1 - F.rep.ρ g := by
    rw [mul_sub, mul_one, (rep_inv_eq_lcpp F g).1]
  rw [← frobNorm_rep_mul_left_lcpp F g (F.rep.ρ g⁻¹ - 1), heq, frobNorm_sub_rev]

private lemma frobNorm_rep_sub_one_conj_lcpp {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (h g : G) :
    frobNorm (F.rep.ρ (h * g * h⁻¹) - 1) = frobNorm (F.rep.ρ g - 1) := by
  have heq : F.rep.ρ (h * g * h⁻¹) - 1 = F.rep.ρ h * (F.rep.ρ g - 1) * F.rep.ρ h⁻¹ := by
    rw [F.rep.ρ_mul, F.rep.ρ_mul, mul_sub, sub_mul, mul_one, (rep_inv_eq_lcpp F h).1]
  rw [heq, frobNorm_rep_mul_right_lcpp F _ h⁻¹, frobNorm_rep_mul_left_lcpp F h _]

private lemma frobNorm_rep_sub_eq_lcpp {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g h : G) :
    frobNorm (F.rep.ρ g - F.rep.ρ h) = frobNorm (F.rep.ρ (h⁻¹ * g) - 1) := by
  have heq : F.rep.ρ h⁻¹ * (F.rep.ρ g - F.rep.ρ h) = F.rep.ρ (h⁻¹ * g) - 1 := by
    rw [mul_sub, ← F.rep.ρ_mul, (rep_inv_eq_lcpp F h).2]
  rw [← frobNorm_rep_mul_left_lcpp F h⁻¹ (F.rep.ρ g - F.rep.ρ h), heq]

private lemma frobNorm_prod4_diff_le_lcpp
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (v0 v1 v2 v3 w0 w1 w2 w3 : G) :
    frobNorm (F.rep.ρ (v0 * v1 * v2⁻¹ * v3⁻¹) - F.rep.ρ (w0 * w1 * w2⁻¹ * w3⁻¹)) ≤
      frobNorm (F.rep.ρ (w0⁻¹ * v0) - 1) + frobNorm (F.rep.ρ (w1⁻¹ * v1) - 1) +
        frobNorm (F.rep.ρ (w2⁻¹ * v2) - 1) + frobNorm (F.rep.ρ (w3⁻¹ * v3) - 1) := by
  have hstep : ∀ (a b c e : G),
      frobNorm (F.rep.ρ (a * b) - F.rep.ρ (c * e)) ≤
        frobNorm (F.rep.ρ a - F.rep.ρ c) + frobNorm (F.rep.ρ b - F.rep.ρ e) := by
    intro a b c e
    have heq : F.rep.ρ (a * b) - F.rep.ρ (c * e) =
        (F.rep.ρ a - F.rep.ρ c) * F.rep.ρ b + F.rep.ρ c * (F.rep.ρ b - F.rep.ρ e) := by
      rw [F.rep.ρ_mul, F.rep.ρ_mul, sub_mul, mul_sub]; abel
    rw [heq]
    have h1 := frobNorm_add_le ((F.rep.ρ a - F.rep.ρ c) * F.rep.ρ b)
      (F.rep.ρ c * (F.rep.ρ b - F.rep.ρ e))
    rw [frobNorm_rep_mul_right_lcpp F _ b, frobNorm_rep_mul_left_lcpp F c _] at h1
    exact h1
  have hinv_diff : ∀ (v w : G),
      frobNorm (F.rep.ρ v⁻¹ - F.rep.ρ w⁻¹) = frobNorm (F.rep.ρ (w⁻¹ * v) - 1) := by
    intro v w
    rw [frobNorm_rep_sub_eq_lcpp F v⁻¹ w⁻¹, inv_inv]
    have hconj : w * v⁻¹ = w * (w⁻¹ * v)⁻¹ * w⁻¹ := by group
    rw [hconj, frobNorm_rep_sub_one_conj_lcpp F, frobNorm_rep_sub_one_inv_lcpp F]
  have h1 := hstep (v0 * v1 * v2⁻¹) v3⁻¹ (w0 * w1 * w2⁻¹) w3⁻¹
  have h2 := hstep (v0 * v1) v2⁻¹ (w0 * w1) w2⁻¹
  have h3 := hstep v0 v1 w0 w1
  rw [frobNorm_rep_sub_eq_lcpp F v0 w0, frobNorm_rep_sub_eq_lcpp F v1 w1] at h3
  rw [hinv_diff v2 w2] at h2
  rw [hinv_diff v3 w3] at h1
  linarith

private lemma shiftSite4D_blockSite4D_cell_mem_nbr_lcpp {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4) :
    ((blockSiteEquiv hNf).symm (shiftSite4D (blockSite4D (Nf := Nf) x η) μ)).1 ∈
      cellShiftNbr x := by
  have hsh : ∃ (z : Site4D Nc) (η' : Fin 4 → Bool),
      z ∈ cellShiftNbr x ∧ shiftSite4D (blockSite4D (Nf := Nf) x η) μ = blockSite4D z η' := by
    cases hη : η μ
    · refine ⟨x, Function.update η μ true, Finset.mem_insert_self x _, ?_⟩
      funext ν
      by_cases h : ν = μ
      · subst h
        simp [shiftSite4D, blockSite4D, fineOffset, hη, boolStep]
      · simp [shiftSite4D, h, blockSite4D, fineOffset]
    · refine ⟨shiftSite4D x μ, Function.update η μ false,
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨μ, Finset.mem_univ μ, rfl⟩), ?_⟩
      funext ν
      by_cases h : ν = μ
      · subst h
        have hstep : ((2 * (x ν).val + 1 : ℕ) : ZMod (Nf ν)) + 1 =
            ((2 * ((x ν + 1 : ZMod (Nc ν)).val) : ℕ) : ZMod (Nf ν)) := by
          have hnc_pos : 0 < Nc ν := Nat.pos_of_ne_zero (NeZero.ne (Nc ν))
          have hval : (x ν).val < Nc ν := ZMod.val_lt (x ν)
          by_cases hwrap : (x ν).val + 1 = Nc ν
          · have hx1 : x ν + 1 = 0 := by
              have hcast : ((x ν).val + 1 : ZMod (Nc ν)) = (Nc ν : ZMod (Nc ν)) := by
                have hc := congrArg (Nat.cast : ℕ → ZMod (Nc ν)) hwrap
                push_cast at hc
                exact hc
              rw [ZMod.natCast_zmod_val] at hcast
              simpa using hcast
            rw [hx1, ZMod.val_zero, mul_zero, Nat.cast_zero]
            have h2 : 2 * (x ν).val + 1 + 1 = Nf ν := by rw [hNf ν]; omega
            have hcast : ((2 * (x ν).val + 1 : ℕ) : ZMod (Nf ν)) + 1 = (Nf ν : ZMod (Nf ν)) := by
              rw [← h2]; push_cast; ring
            rw [hcast, ZMod.natCast_self]
          · have hlt : (x ν).val + 1 < Nc ν := by omega
            have hx1 : (x ν + 1 : ZMod (Nc ν)).val = (x ν).val + 1 := by
              have heq : (x ν + 1 : ZMod (Nc ν)) = (((x ν).val + 1 : ℕ) : ZMod (Nc ν)) := by
                push_cast; rw [ZMod.natCast_zmod_val]
              rw [heq, ZMod.val_natCast_of_lt hlt]
            rw [hx1]; push_cast; ring
        have hl : shiftSite4D (blockSite4D (Nf := Nf) x η) ν ν =
            ((2 * (x ν).val + 1 : ℕ) : ZMod (Nf ν)) + 1 := by
          simp only [shiftSite4D, Function.update_self, blockSite4D, dblSite4D, fineOffset,
            Pi.add_apply, hη, boolStep, Bool.cond_true]
          push_cast
          ring
        have hr : blockSite4D (Nf := Nf) (shiftSite4D x ν) (Function.update η ν false) ν =
            ((2 * ((x ν + 1 : ZMod (Nc ν)).val) : ℕ) : ZMod (Nf ν)) := by
          simp only [blockSite4D, dblSite4D, fineOffset, Pi.add_apply, shiftSite4D,
            Function.update_self, boolStep, Bool.cond_false, Nat.cast_zero, add_zero]
        rw [hl, hr]; exact hstep
      · simp [shiftSite4D, h, blockSite4D, dblSite4D, fineOffset]
  rcases hsh with ⟨z, η', hz, heq⟩
  rw [heq]
  have hinv := (blockSiteEquiv hNf).left_inv (z, η')
  have h1 : ((blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) z η')).1 = z :=
    congrArg Prod.fst hinv
  rwa [h1]

/-- **`LCPP1b` (`local_chartPerturbed_fineCellSmallCutoff_eq_one`):**
    **Local `Λᶜ` Chart-Ball Fine-Cutoff Saturation** (upgrading `CBBC3` from global to local
    cell-by-cell with zero global assumption on `V` or `ξ`): for any single coarse cell `x`, if
    the `6` coarse plaquettes of `V` at `x` obey `D(V_{p_c}) ≤ δ_V` and the non-tree coordinates
    `ξ` obey `‖ξ (z, j)‖ < r_w` for all `z ∈ cellShiftNbr x` (`0 ≤ δ_V`, `0 < δ_f`,
    `0 < r_w ≤ 1 / 10`, `2 * δ_V + 64 * r_w ^ 2 ≤ δ_f`), then:
    (1) every fine plaquette `p_f ∈ fineCellPlaqFinset hNf x` of `chartPerturbedConfig F hNf V ξ`
        obeys `D(U_ξ_{p_f}) ≤ 2 * δ_V + 64 * r_w ^ 2`;
    (2) `fineCellSmallCutoff hNf F.wilsonPlaq δ_f (chartPerturbedConfig F hNf V ξ) x = 1`
        identically — even with arbitrary large fields outside `cellShiftNbr x`. -/
theorem local_chartPerturbed_fineCellSmallCutoff_eq_one
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V : Link4D Nc → G) (x : Site4D Nc)
    {δ_V δ_f r_w : ℝ} (hδV_nn : 0 ≤ δ_V) (hδf : 0 < δ_f)
    (hrw_pos : 0 < r_w) (hrw_10 : r_w ≤ 1 / 10) (hsat : 2 * δ_V + 64 * r_w ^ 2 ≤ δ_f)
    (hVx : ∀ p_c ∈ coarseCellPlaqFinset Nc x,
      (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ δ_V)
    (ξ : (Site4D Nc × CellNonTreeIdx) →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))))
    (hξx : ∀ z ∈ cellShiftNbr x, ∀ j : CellNonTreeIdx, ‖ξ (z, j)‖ < r_w) :
    (∀ p_f ∈ fineCellPlaqFinset hNf x,
      (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (chartPerturbedConfig F hNf V ξ) p_f) ≤
        2 * δ_V + 64 * r_w ^ 2) ∧
    fineCellSmallCutoff hNf F.wilsonPlaq δ_f (chartPerturbedConfig F hNf V ξ) x = 1 := by
  let H := faithfulRange F
  let hCl := isClosed_faithfulRange F
  let U_bg : Link4D Nf → G := extendTreeOne (coarseBlockBg hNf V)
  let U_ξ : Link4D Nf → G := chartPerturbedConfig F hNf V ξ
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  have hlink_local : ∀ e : Link4D Nf,
      ((blockSiteEquiv hNf).symm e.1).1 ∈ cellShiftNbr x →
      frobNorm (F.rep.ρ ((U_bg e)⁻¹ * U_ξ e) - 1) ≤ 2 * r_w := fun e he_nbr ↦ by
    dsimp only [U_bg, U_ξ, chartPerturbedConfig]
    unfold extendTreeOne
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [dite_eq_left he, dite_eq_left he, inv_mul_cancel_left]
      change frobNorm (F.rep.ρ ((faithfulHomeomorph F).symm
        (expEucl H hCl (ξ ((nonTreeCellEquiv hNf).symm ⟨e, he⟩)))) - 1) ≤ 2 * r_w
      set idx := (nonTreeCellEquiv hNf).symm ⟨e, he⟩
      have hidx_fst : idx.1 = ((blockSiteEquiv hNf).symm e.1).1 := rfl
      have hξ_lt : ‖ξ idx‖ < r_w := by
        have hmem : idx.1 ∈ cellShiftNbr x := by rw [hidx_fst]; exact he_nbr
        exact hξx idx.1 hmem idx.2
      have hv_10 : ‖ξ idx‖ ≤ 1 / 10 := hξ_lt.le.trans hrw_10
      have h0_10 : ‖(0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl)))‖ ≤ 1 / 10 := by
        rw [norm_zero]; norm_num
      have hlip := (expEucl_biLipschitz_tenth H hCl (x₁ := ξ idx) (x₂ := 0) hv_10 h0_10).2
      rw [sub_zero, expEucl_zero_mat H hCl] at hlip
      have hrep_eq : F.rep.ρ ((faithfulHomeomorph F).symm (expEucl H hCl (ξ idx))) =
          ((expEucl H hCl (ξ idx)).1 : Matrix (Fin d) (Fin d) ℂ) := by
        have happ := (faithfulHomeomorph F).apply_symm_apply (expEucl H hCl (ξ idx))
        exact congrArg (fun u : H ↦ (u.1 : Matrix (Fin d) (Fin d) ℂ)) happ
      rw [hrep_eq]
      exact hlip.trans (by linarith)
    · simp only [he, ↓reduceDIte, inv_one, mul_one, F.rep.ρ_one, sub_self, frobNorm_zero]
      linarith
  have hplaq_bd : ∀ p_f ∈ fineCellPlaqFinset hNf x,
      (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_ξ p_f) ≤ 2 * δ_V + 64 * r_w ^ 2 := by
    intro p_f hp_f
    have hx_eq : ((blockSiteEquiv hNf).symm p_f.1).1 = x := (Finset.mem_filter.mp hp_f).2
    rcases p_f with ⟨y, ⟨⟨μ, ν⟩, hlt⟩⟩
    dsimp only at hx_eq
    set p := (blockSiteEquiv hNf).symm y
    have hp1 : p.1 = x := hx_eq
    have hy : y = blockSite4D (Nf := Nf) x p.2 := by
      rw [← hp1]; exact ((blockSiteEquiv hNf).right_inv y).symm
    have hbg_plaq : frobNorm (F.rep.ρ (plaquetteHolonomy4D U_bg (y, ⟨(μ, ν), hlt⟩)) - 1) ≤
        Real.sqrt (2 * δ_V) := by
      rw [hy]
      dsimp only [U_bg]
      rw [coarseBlockBg_plaquetteHolonomy_eq hNf V x p.2 hlt]
      cases p.2 μ && p.2 ν
      · simp only [Bool.false_eq_true, ↓reduceIte, F.rep.ρ_one, sub_self, frobNorm_zero]
        exact Real.sqrt_nonneg _
      · simp only [↓reduceIte]
        have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F
          (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩))
        rw [hs1] at hid
        have hmem_c : (x, ⟨(μ, ν), hlt⟩) ∈ coarseCellPlaqFinset Nc x :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have hbd := hVx (x, ⟨(μ, ν), hlt⟩) hmem_c
        have hsq : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩)) - 1) ^ 2 ≤
            2 * δ_V := by linarith
        have hrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (frobNorm_nonneg _)] at hrt
    have hdiff : frobNorm (F.rep.ρ (plaquetteHolonomy4D U_ξ (y, ⟨(μ, ν), hlt⟩)) -
        F.rep.ρ (plaquetteHolonomy4D U_bg (y, ⟨(μ, ν), hlt⟩))) ≤ 8 * r_w := by
      unfold plaquetteHolonomy4D
      dsimp only
      have h4 := frobNorm_prod4_diff_le_lcpp F
        (U_ξ (y, μ)) (U_ξ (shiftSite4D y μ, ν)) (U_ξ (shiftSite4D y ν, μ)) (U_ξ (y, ν))
        (U_bg (y, μ)) (U_bg (shiftSite4D y μ, ν)) (U_bg (shiftSite4D y ν, μ)) (U_bg (y, ν))
      have hm_y : ((blockSiteEquiv hNf).symm y).1 ∈ cellShiftNbr x := by
        change p.1 ∈ cellShiftNbr x; rw [hp1]; exact Finset.mem_insert_self x _
      have hm_μ : ((blockSiteEquiv hNf).symm (shiftSite4D y μ)).1 ∈ cellShiftNbr x := by
        rw [hy]; exact shiftSite4D_blockSite4D_cell_mem_nbr_lcpp hNf x p.2 μ
      have hm_ν : ((blockSiteEquiv hNf).symm (shiftSite4D y ν)).1 ∈ cellShiftNbr x := by
        rw [hy]; exact shiftSite4D_blockSite4D_cell_mem_nbr_lcpp hNf x p.2 ν
      linarith [hlink_local (y, μ) hm_y, hlink_local (shiftSite4D y μ, ν) hm_μ,
        hlink_local (shiftSite4D y ν, μ) hm_ν, hlink_local (y, ν) hm_y]
    have htri : frobNorm (F.rep.ρ (plaquetteHolonomy4D U_ξ (y, ⟨(μ, ν), hlt⟩)) - 1) ≤
        Real.sqrt (2 * δ_V) + 8 * r_w := by
      have heq : F.rep.ρ (plaquetteHolonomy4D U_ξ (y, ⟨(μ, ν), hlt⟩)) - 1 =
          (F.rep.ρ (plaquetteHolonomy4D U_ξ (y, ⟨(μ, ν), hlt⟩)) -
            F.rep.ρ (plaquetteHolonomy4D U_bg (y, ⟨(μ, ν), hlt⟩))) +
          (F.rep.ρ (plaquetteHolonomy4D U_bg (y, ⟨(μ, ν), hlt⟩)) - 1) := by abel
      rw [heq]
      exact (frobNorm_add_le _ _).trans (by linarith)
    have hsq : frobNorm (F.rep.ρ (plaquetteHolonomy4D U_ξ (y, ⟨(μ, ν), hlt⟩)) - 1) ^ 2 ≤
        (Real.sqrt (2 * δ_V) + 8 * r_w) ^ 2 :=
      pow_le_pow_left₀ (frobNorm_nonneg _) htri 2
    have hsq2 : (Real.sqrt (2 * δ_V) + 8 * r_w) ^ 2 ≤
        2 * (Real.sqrt (2 * δ_V)) ^ 2 + 2 * (8 * r_w) ^ 2 := by
      nlinarith [sq_nonneg (Real.sqrt (2 * δ_V) - 8 * r_w)]
    have hrt_sq : (Real.sqrt (2 * δ_V)) ^ 2 = 2 * δ_V := Real.sq_sqrt (by positivity)
    have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F
      (plaquetteHolonomy4D U_ξ (y, ⟨(μ, ν), hlt⟩))
    rw [hs1] at hid
    nlinarith [hsq, hsq2, hrt_sq, hid]
  refine ⟨hplaq_bd, ?_⟩
  unfold fineCellSmallCutoff
  refine Finset.prod_eq_one fun p_f hp_f ↦ ?_
  have hdef := hplaq_bd p_f hp_f
  have hle_δf : F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U_ξ p_f) ≤ δ_f := by
    rw [hs1]; linarith
  have hq : (F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U_ξ p_f)) / δ_f ≤ 1 :=
    (div_le_one hδf).mpr hle_δf
  rw [min_eq_left (by linarith)]
  exact max_eq_right zero_le_one

end LCPP1

/-! ## Section 2 (`LCPP2`): Volume-Free Multi-Cell Non-Chart Peierls Bound (`q_nc ^ |Ω|`) -/

section LCPP2

/-- Local cell chart event: every one of the `49` non-tree fine bonds in coarse cell `x` lies
    inside `expBall (faithfulRange F) (isClosed_faithfulRange F) r_w` around
    `coarseBlockBg hNf V`. -/
def cellInChart
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (r_w : ℝ) (V : Link4D Nc → G) (W : NonTreeLink4D Nc Nf → G) (x : Site4D Nc) : Prop :=
  ∀ j : CellNonTreeIdx,
    faithfulOnto F ((coarseBlockBg hNf V (nonTreeCellEquiv hNf (x, j)))⁻¹ *
      W (nonTreeCellEquiv hNf (x, j))) ∈
      expBall (faithfulRange F) (isClosed_faithfulRange F) r_w

/-- Multi-cell non-chart region for a finite cell set `Ω : Finset (Site4D Nc)`: all non-tree fine
    configurations `W` for which EVERY cell `x ∈ Ω` leaves the local chart ball. -/
def multiCellNonChartRegion
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (r_w : ℝ) (Ω : Finset (Site4D Nc)) (V : Link4D Nc → G) :
    Set (NonTreeLink4D Nc Nf → G) :=
  { W | ∀ x ∈ Ω, ¬ cellInChart F hNf r_w V W x }

/-- Coarse pushforward restricted to the multi-cell non-chart region `multiCellNonChartRegion`. -/
def stepStapledMultiCellNonChartTail
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (a₀ : ℝ) (W_f : (Link4D Nf → G) → ℝ) (r_w : ℝ) (Ω : Finset (Site4D Nc))
    (V : Link4D Nc → G) : ℝ :=
  ∫ W in multiCellNonChartRegion F hNf r_w Ω V,
    stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (extendTreeOne W) V *
      W_f (extendTreeOne W) ∂(nonTreeHaar4D G Nc Nf)

private lemma continuous_extendTreeOne_lcpp {G : Type*} [One G] [TopologicalSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] :
    Continuous (extendTreeOne (G := G) (Nc := Nc) (Nf := Nf)) := by
  refine continuous_pi fun e ↦ ?_
  unfold extendTreeOne
  by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · simp only [he]
    exact continuous_apply (⟨e, he⟩ : NonTreeLink4D Nc Nf)
  · simp only [he, ↓reduceDIte]
    exact continuous_const

private lemma continuous_coarseBlockBg_eval_lcpp {G : Type*} [One G] [TopologicalSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (w : NonTreeLink4D Nc Nf) :
    Continuous (fun V : Link4D Nc → G ↦ coarseBlockBg hNf V w) := by
  cases hp : ((blockSiteEquiv hNf).symm w.1.1).2 w.1.2
  · have hfun : (fun V : Link4D Nc → G ↦ coarseBlockBg hNf V w) = fun _ ↦ (1 : G) := by
      funext V; unfold coarseBlockBg; simp [hp]
    rw [hfun]; exact continuous_const
  · have hfun : (fun V : Link4D Nc → G ↦ coarseBlockBg hNf V w) =
        fun V ↦ V (((blockSiteEquiv hNf).symm w.1.1).1, w.1.2) := by
      funext V; unfold coarseBlockBg; simp [hp]
    rw [hfun]; exact continuous_apply _

private lemma isOpen_joint_cellInChart_lcpp
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {r_w : ℝ}
    (hrw_le : r_w ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F))
    (x : Site4D Nc) :
    IsOpen { p : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) |
      cellInChart F hNf r_w p.1 p.2 x } := by
  have heq : { p : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) |
        cellInChart F hNf r_w p.1 p.2 x } =
      ⋂ j : CellNonTreeIdx,
        (fun p : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) ↦
          faithfulOnto F ((coarseBlockBg hNf p.1 (nonTreeCellEquiv hNf (x, j)))⁻¹ *
            p.2 (nonTreeCellEquiv hNf (x, j)))) ⁻¹'
          expBall (faithfulRange F) (isClosed_faithfulRange F) r_w := by
    ext ⟨V, W⟩
    simp [cellInChart]
  rw [heq]
  refine isOpen_iInter_of_finite fun j ↦ ?_
  have hcont : Continuous fun p : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) ↦
      faithfulOnto F ((coarseBlockBg hNf p.1 (nonTreeCellEquiv hNf (x, j)))⁻¹ *
        p.2 (nonTreeCellEquiv hNf (x, j))) :=
    (continuous_faithfulOnto F).comp
      ((((continuous_coarseBlockBg_eval_lcpp hNf (nonTreeCellEquiv hNf (x, j))).comp
        continuous_fst).inv).mul
        ((continuous_apply (nonTreeCellEquiv hNf (x, j))).comp continuous_snd))
  exact (isOpen_expBall (faithfulRange F) (isClosed_faithfulRange F) hrw_le).preimage hcont

private lemma isClosed_joint_multiCellNonChart_lcpp
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {r_w : ℝ}
    (hrw_le : r_w ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F))
    (Ω : Finset (Site4D Nc)) :
    IsClosed { p : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) |
      p.2 ∈ multiCellNonChartRegion F hNf r_w Ω p.1 } := by
  have heq : { p : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) |
        p.2 ∈ multiCellNonChartRegion F hNf r_w Ω p.1 } =
      ⋂ x ∈ Ω, { p : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) |
        cellInChart F hNf r_w p.1 p.2 x }ᶜ := by
    ext ⟨V, W⟩
    simp [multiCellNonChartRegion]
  rw [heq]
  exact isClosed_biInter fun x _ ↦
    (isOpen_joint_cellInChart_lcpp G F (Nf := Nf) hNf hrw_le x).isClosed_compl

private lemma continuous_rep_lcpp {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) : Continuous F.rep.ρ :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ F.rep.ρ_cont i j

/-- **`LCPP2a` (`integral_finset_link_prod_stapledBlockKer`):**
    Exact multi-link factorization of `stapledBlockKer` over ANY finite subset of coarse links
    `B : Finset (Link4D Nc)` via `integral_fintype_pi_prod` and `integral_stapledLinkKer = 1`. -/
theorem integral_finset_link_prod_stapledBlockKer
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a₀ : ℝ) (U : Link4D Nf → G)
    (B : Finset (Link4D Nc)) (φ : Link4D Nc → G → ℝ)
    (hφ : ∀ ℓ ∈ B, Continuous (φ ℓ)) :
    ∫ V : Link4D Nc → G,
      (∏ ℓ ∈ B, φ ℓ (V ℓ)) * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a₀ U V
        ∂(linkHaar4D G Nc) =
      ∏ ℓ ∈ B, ∫ v : G, φ ℓ v * stapledLinkKer G s a₀ U ℓ v ∂(probHaar G) := by
  classical
  let f : Link4D Nc → G → ℝ := fun ℓ v ↦
    if ℓ ∈ B then φ ℓ v * stapledLinkKer G s a₀ U ℓ v else stapledLinkKer G s a₀ U ℓ v
  have hker_cont : ∀ ℓ : Link4D Nc, Continuous (fun v : G ↦ stapledLinkKer G s a₀ U ℓ v) := by
    intro ℓ
    have hact_c : Continuous fun v : G ↦ stapledLinkAct s a₀ U ℓ v := by
      simp_rw [stapledLinkAct_def]
      exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
        continuous_finsetSum _ fun σ _ ↦ hs.comp (continuous_const.mul continuous_id))
    unfold stapledLinkKer
    exact (Real.continuous_exp.comp hact_c).div_const _
  have hf_cont : ∀ ℓ : Link4D Nc, Continuous (f ℓ) := fun ℓ ↦ by
    dsimp only [f]
    by_cases h : ℓ ∈ B
    · simp only [h, ↓reduceIte]; exact (hφ ℓ h).mul (hker_cont ℓ)
    · simp only [h, ↓reduceIte]; exact hker_cont ℓ
  have hprod_eq : ∀ V : Link4D Nc → G,
      (∏ ℓ ∈ B, φ ℓ (V ℓ)) * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a₀ U V =
        ∏ ℓ : Link4D Nc, f ℓ (V ℓ) := fun V ↦ by
    unfold stapledBlockKer
    rw [← Finset.prod_sdiff (Finset.subset_univ B),
      ← Finset.prod_sdiff (Finset.subset_univ B)]
    have h1 : (∏ ℓ ∈ B, φ ℓ (V ℓ)) * (∏ ℓ ∈ B, stapledLinkKer G s a₀ U ℓ (V ℓ)) =
        ∏ ℓ ∈ B, f ℓ (V ℓ) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
      dsimp only [f]; simp [hℓ]
    have h2 : ∏ ℓ ∈ Finset.univ \ B, stapledLinkKer G s a₀ U ℓ (V ℓ) =
        ∏ ℓ ∈ Finset.univ \ B, f ℓ (V ℓ) := by
      refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
      have hnot : ℓ ∉ B := (Finset.mem_sdiff.mp hℓ).2
      dsimp only [f]; simp [hnot]
    rw [mul_comm (∏ ℓ ∈ Finset.univ \ B, _), ← mul_assoc, h1, h2, mul_comm]
  simp_rw [hprod_eq]
  unfold linkHaar4D
  rw [integral_fintype_pi_prod (probHaar G) f hf_cont]
  rw [← Finset.prod_sdiff (Finset.subset_univ B)]
  have hB : (∏ ℓ ∈ B, ∫ v : G, f ℓ v ∂(probHaar G)) =
      ∏ ℓ ∈ B, ∫ v : G, φ ℓ v * stapledLinkKer G s a₀ U ℓ v ∂(probHaar G) := by
    refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only [f]; simp [hℓ]
  have hBc : (∏ ℓ ∈ Finset.univ \ B, ∫ v : G, f ℓ v ∂(probHaar G)) = 1 := by
    refine Finset.prod_eq_one fun ℓ hℓ ↦ ?_
    have hnot : ℓ ∉ B := (Finset.mem_sdiff.mp hℓ).2
    have heq : (fun v ↦ f ℓ v) = fun v ↦ stapledLinkKer G s a₀ U ℓ v := by
      funext v; dsimp only [f]; simp [hnot]
    rw [heq, CovariantStapledBlockGauge4D.integral_stapledLinkKer G hs a₀ U ℓ]
  rw [hB, hBc, one_mul]

/-- **`LCPP2b` (`stepStapledMultiCellNonChartTail_l1_le`):**
    **Volume-Free Multi-Cell Non-Chart Peierls Bound (ZERO global torus volume factor
    `|Site4D Nc|`):** because `NTCL2a`'s exit-bond mismatch for any non-chart cell `x ∈ Ω` fires
    on an outgoing coarse link `(x, μ)` originating at `x` itself (pairwise disjoint across
    `x ∈ Ω`, overlap degree `1`), integrating over `linkHaar4D G Nc` via `LCPP2a` yields
    `≤ (4 * (haarBumpMass G F (r_w / 12))⁻¹ * exp(-(a₀ * r_w ^ 2 / 40))) ^ Ω.card * ∫ W_cut`
    for EVERY `Ω : Finset (Site4D Nc)` on EVERY 4-torus of arbitrary size. -/
theorem stepStapledMultiCellNonChartTail_l1_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {a₀ δ_f r_w : ℝ} (ha₀ : 0 ≤ a₀) (hδ_f : 0 < δ_f)
    (hrw_pos : 0 < r_w) (hrw_le : r_w ≤ faithfulChartExtRadius F)
    (hsep : 144 * Real.sqrt δ_f ≤ r_w)
    {W_cut : (Link4D Nf → G) → ℝ} (hWcut_cont : Continuous W_cut) (hWcut_nn : ∀ U, 0 ≤ W_cut U)
    (hWcut_gi : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G),
      W_cut (gaugeTransform4D g U) = W_cut U)
    (hWcut_supp : ∀ U : Link4D Nf → G, W_cut U ≠ 0 →
      ∀ p_f : Plaquette4D Nf,
        F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p_f) ≤ 2 * δ_f)
    (Ω : Finset (Site4D Nc)) :
    ∫ V : Link4D Nc → G,
        stepStapledMultiCellNonChartTail G F hNf a₀ W_cut r_w Ω V ∂(linkHaar4D G Nc) ≤
      (4 * (haarBumpMass G F (r_w / 12))⁻¹ * Real.exp (-(a₀ * r_w ^ 2 / 40))) ^ Ω.card *
        ∫ U : Link4D Nf → G, W_cut U ∂(linkHaar4D G Nf) := by
  classical
  have hs := F.continuous_wilsonPlaq
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  have hrw_chart : r_w ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F) :=
    hrw_le.trans (faithfulChartExtRadius_spec F).2.1
  set r_b : ℝ := r_w / 12
  have hrb_pos : 0 < r_b := by dsimp only [r_b]; linarith
  set Δ_lo : ℝ := (35 / 96 : ℝ) * r_w
  set Δ_hi : ℝ := (3 / 8 : ℝ) * r_w
  have hΔ_gap : 0 < Δ_hi - Δ_lo := by dsimp only [Δ_lo, Δ_hi]; linarith
  have hs_sq : Real.sqrt δ_f ^ 2 = δ_f := Real.sq_sqrt hδ_f.le
  have hrt_f : Real.sqrt (2 * (2 * δ_f)) = 2 * Real.sqrt δ_f := by
    have h1 : 2 * (2 * δ_f) = (2 * Real.sqrt δ_f) ^ 2 := by nlinarith [hs_sq]
    rw [h1, Real.sqrt_sq (by positivity)]
  have hΔ_lo_ge : 6 * Real.sqrt (2 * (2 * δ_f)) ≤ Δ_lo := by
    rw [hrt_f]; dsimp only [Δ_lo]; linarith
  have hexp_le : -a₀ * ((Δ_lo - 6 * Real.sqrt (2 * (2 * δ_f))) ^ 2 / 2 -
      72 * (2 * δ_f) - r_b ^ 2) ≤ -(a₀ * r_w ^ 2 / 40) := by
    have hdiff_ge : (9 / 32 : ℝ) * r_w ≤ Δ_lo - 6 * Real.sqrt (2 * (2 * δ_f)) := by
      rw [hrt_f]; dsimp only [Δ_lo]; linarith
    have hsq_ge : ((9 / 32 : ℝ) * r_w) ^ 2 ≤ (Δ_lo - 6 * Real.sqrt (2 * (2 * δ_f))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiff_ge 2
    have hδ_le : 144 * δ_f ≤ (1 / 144 : ℝ) * r_w ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 144 * Real.sqrt δ_f) hsep 2
      nlinarith [hs_sq]
    have hnet : r_w ^ 2 / 40 ≤
        (Δ_lo - 6 * Real.sqrt (2 * (2 * δ_f))) ^ 2 / 2 - 72 * (2 * δ_f) - r_b ^ 2 := by
      dsimp only [r_b]; nlinarith [hsq_ge, hδ_le]
    nlinarith [ha₀, hnet]
  set C_tail : ℝ := (haarBumpMass G F r_b)⁻¹ * Real.exp (-(a₀ * r_w ^ 2 / 40))
  have hCtail_nn : 0 ≤ C_tail :=
    mul_nonneg (inv_nonneg.mpr (haarBumpMass_pos G F hrb_pos).le) (Real.exp_pos _).le
  let S_out : Set ((Link4D Nc → G) × (NonTreeLink4D Nc Nf → G)) :=
    { p | p.2 ∈ multiCellNonChartRegion F hNf r_w Ω p.1 }
  have hSout_meas : MeasurableSet S_out :=
    (isClosed_joint_multiCellNonChart_lcpp G F (Nf := Nf) hNf hrw_chart Ω).measurableSet
  let F_joint : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) → ℝ := fun p ↦
    stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (extendTreeOne p.2) p.1 *
      W_cut (extendTreeOne p.2)
  have hFj_cont : Continuous F_joint :=
    ((CovariantStapledBlockGauge4D.continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a₀).comp
      ((continuous_extendTreeOne_lcpp.comp continuous_snd).prodMk continuous_fst)).mul
      (hWcut_cont.comp (continuous_extendTreeOne_lcpp.comp continuous_snd))
  have hprod_int : Integrable (S_out.indicator F_joint)
      ((linkHaar4D G Nc).prod (nonTreeHaar4D G Nc Nf)) :=
    (hFj_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator
      hSout_meas
  have hlhs_eq : ∀ V : Link4D Nc → G,
      stepStapledMultiCellNonChartTail G F hNf a₀ W_cut r_w Ω V =
        ∫ W : NonTreeLink4D Nc Nf → G, S_out.indicator F_joint (V, W)
          ∂(nonTreeHaar4D G Nc Nf) := fun V ↦ by
    unfold stepStapledMultiCellNonChartTail
    have hS_V : MeasurableSet (multiCellNonChartRegion F hNf r_w Ω V) :=
      ((isClosed_joint_multiCellNonChart_lcpp G F (Nf := Nf) hNf hrw_chart Ω).preimage
        (continuous_const.prodMk continuous_id)).measurableSet
    rw [← MeasureTheory.integral_indicator hS_V]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
    dsimp only
    by_cases hmem : W ∈ multiCellNonChartRegion F hNf r_w Ω V
    · have hmem2 : (V, W) ∈ S_out := hmem
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem2]
    · have hmem2 : (V, W) ∉ S_out := hmem
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem2]
  -- Inner bound for each fixed non-tree `W` using `LCPP2a` on the pairwise-disjoint outgoing
  -- coarse links `(x, μ x)` (`x ∈ Ω`).
  have hinner : ∀ W : NonTreeLink4D Nc Nf → G,
      ∫ V : Link4D Nc → G, S_out.indicator F_joint (V, W) ∂(linkHaar4D G Nc) ≤
        (4 * C_tail) ^ Ω.card * W_cut (extendTreeOne W) := fun W ↦ by
    set U : Link4D Nf → G := extendTreeOne W
    by_cases hU0 : W_cut U = 0
    · have hzero : ∀ V : Link4D Nc → G, S_out.indicator F_joint (V, W) = 0 := fun V ↦ by
        by_cases hmem : (V, W) ∈ S_out
        · rw [Set.indicator_of_mem hmem]; dsimp only [F_joint, U]; rw [hU0, mul_zero]
        · rw [Set.indicator_of_notMem hmem]
      simp_rw [hzero]
      rw [MeasureTheory.integral_zero, hU0, mul_zero]
    · have hU_sm : ∀ p_f : Plaquette4D Nf,
          F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p_f) ≤ 2 * δ_f :=
        hWcut_supp U hU0
      let ψ : Link4D Nc → G → ℝ := fun ℓ v ↦
        max 0 (min 1 ((frobNorm (F.rep.ρ ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * v) - 1) -
          Δ_lo) / (Δ_hi - Δ_lo)))
      have hψ_cont : ∀ ℓ : Link4D Nc, Continuous (ψ ℓ) := fun ℓ ↦
        continuous_const.max (continuous_const.min
          (((continuous_frobNorm.comp
            (((continuous_rep_lcpp F).comp (continuous_const.mul continuous_id)).sub
              continuous_const)).sub continuous_const).div_const _))
      have hψ_01 : ∀ ℓ v, 0 ≤ ψ ℓ v ∧ ψ ℓ v ≤ 1 := fun ℓ v ↦
        ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
      have hψ_one : ∀ ℓ v, Δ_hi ≤
          frobNorm (F.rep.ρ ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * v) - 1) →
          ψ ℓ v = 1 := fun ℓ v hv ↦ by
        dsimp only [ψ]
        have hq : 1 ≤ (frobNorm (F.rep.ρ ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * v) - 1) -
            Δ_lo) / (Δ_hi - Δ_lo) := (one_le_div hΔ_gap).mpr (by linarith)
        rw [min_eq_left hq]; exact max_eq_right zero_le_one
      have hψ_zero : ∀ ℓ v,
          frobNorm (F.rep.ρ ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * v) - 1) ≤ Δ_lo →
          ψ ℓ v = 0 := fun ℓ v hv ↦ by
        dsimp only [ψ]
        have hq : (frobNorm (F.rep.ρ ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * v) - 1) -
            Δ_lo) / (Δ_hi - Δ_lo) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ_gap.le
        exact max_eq_left ((min_le_right 1 _).trans hq)
      have hlink_1d : ∀ ℓ : Link4D Nc,
          0 ≤ ∫ v : G, ψ ℓ v * stapledLinkKer G F.wilsonPlaq a₀ U ℓ v ∂(probHaar G) ∧
          ∫ v : G, ψ ℓ v * stapledLinkKer G F.wilsonPlaq a₀ U ℓ v ∂(probHaar G) ≤ C_tail := by
        intro ℓ
        have hker_c : Continuous fun v : G ↦ stapledLinkKer G F.wilsonPlaq a₀ U ℓ v := by
          have hact_c : Continuous fun v : G ↦ stapledLinkAct F.wilsonPlaq a₀ U ℓ v := by
            simp_rw [stapledLinkAct_def]
            exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
              continuous_finsetSum _ fun σ _ ↦ hs.comp (continuous_const.mul continuous_id))
          unfold stapledLinkKer
          exact (Real.continuous_exp.comp hact_c).div_const _
        constructor
        · exact MeasureTheory.integral_nonneg fun v ↦ mul_nonneg (hψ_01 ℓ v).1
            (CovariantStapledBlockGauge4D.stapledLinkKer_pos G hs a₀ U ℓ v).le
        · have hpt_v : ∀ v : G, ψ ℓ v * stapledLinkKer G F.wilsonPlaq a₀ U ℓ v ≤ C_tail :=
            fun v ↦ by
              by_cases hv :
                  Δ_lo ≤ frobNorm (F.rep.ρ ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * v) - 1)
              · have hker :=
                  stapledLinkKer_mismatch_le G F hNf ha₀ (by linarith) hrb_pos hΔ_lo_ge hU_sm ℓ hv
                have hker' : stapledLinkKer G F.wilsonPlaq a₀ U ℓ v ≤ C_tail :=
                  hker.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le)
                    (inv_nonneg.mpr (haarBumpMass_pos G F hrb_pos).le))
                calc ψ ℓ v * stapledLinkKer G F.wilsonPlaq a₀ U ℓ v
                    ≤ 1 * C_tail := mul_le_mul (hψ_01 ℓ v).2 hker'
                      (CovariantStapledBlockGauge4D.stapledLinkKer_pos G hs a₀ U ℓ v).le zero_le_one
                  _ = C_tail := one_mul C_tail
              · rw [hψ_zero ℓ v (lt_of_not_ge hv).le, zero_mul]
                exact hCtail_nn
          have hmono := MeasureTheory.integral_mono
            (continuous_integrable_probHaar ((hψ_cont ℓ).mul hker_c))
            (integrable_const C_tail) hpt_v
          rw [MeasureTheory.integral_const] at hmono
          simpa using hmono
      -- For every `V` and every cell `x ∈ Ω` outside the chart, `∑ μ, ψ (x, μ) (V (x, μ)) ≥ 1`.
      have hcell_ge1 : ∀ (V : Link4D Nc → G) (x : Site4D Nc),
          ¬ cellInChart F hNf r_w V W x →
          (1 : ℝ) ≤ ∑ μ : Fin 4, ψ (x, μ) (V (x, μ)) := fun V x hnot ↦ by
        have hex : ∃ j : CellNonTreeIdx,
            faithfulOnto F ((coarseBlockBg hNf V (nonTreeCellEquiv hNf (x, j)))⁻¹ *
              W (nonTreeCellEquiv hNf (x, j))) ∉
              expBall (faithfulRange F) (isClosed_faithfulRange F) r_w := by
          by_contra hall
          exact hnot fun j ↦ by
            by_contra hmem
            exact hall ⟨j, hmem⟩
        rcases hex with ⟨j, hj_out⟩
        set w := nonTreeCellEquiv hNf (x, j)
        have hfloor := (faithfulChartExtRadius_spec F).2.2 hrw_pos hrw_le
          ((coarseBlockBg hNf V w)⁻¹ * W w) hj_out
        have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F
          ((coarseBlockBg hNf V w)⁻¹ * W w)
        rw [hs1] at hid
        have hfn_lb : (1 / 2 : ℝ) * r_w ≤
            frobNorm (F.rep.ρ ((coarseBlockBg hNf V w)⁻¹ * W w) - 1) := by
          have hsq : ((1 / 2 : ℝ) * r_w) ^ 2 ≤
              frobNorm (F.rep.ρ ((coarseBlockBg hNf V w)⁻¹ * W w) - 1) ^ 2 := by nlinarith
          have h1 := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (frobNorm_nonneg _)] at h1
        have hloc := extendTreeOne_nonTree_vs_coarseBlockBg_frobNorm_le F hNf hU_sm V w
        set p := (blockSiteEquiv hNf).symm w.1.1
        set μ := w.1.2
        have hp1 : p.1 = x := by
          have hleft : ((nonTreeCellEquiv hNf).symm (nonTreeCellEquiv hNf (x, j))).1 = x :=
            congrArg Prod.fst ((nonTreeCellEquiv hNf).left_inv (x, j))
          exact hleft
        cases hp : p.2 μ
        · exfalso
          have hbd := hloc.1 hp
          rw [hrt_f] at hbd
          linarith [hsep]
        · have hbd := hloc.2 hp
          rw [hrt_f, hp1] at hbd
          have hmis : Δ_hi ≤
              frobNorm (F.rep.ρ ((longTwoStep U (dblSite4D x) μ)⁻¹ * V (x, μ)) - 1) := by
            dsimp only [Δ_hi]; linarith [hsep]
          have hψ1 : ψ (x, μ) (V (x, μ)) = 1 := hψ_one (x, μ) (V (x, μ)) hmis
          calc (1 : ℝ) = ψ (x, μ) (V (x, μ)) := hψ1.symm
            _ ≤ ∑ ν : Fin 4, ψ (x, ν) (V (x, ν)) :=
                Finset.single_le_sum (fun ν _ ↦ (hψ_01 (x, ν) (V (x, ν))).1) (Finset.mem_univ μ)
      -- Pointwise majorant over `V` by the product of local cell sums.
      have hV_ker_cont : Continuous fun V : Link4D Nc → G ↦
          stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ U V :=
        (CovariantStapledBlockGauge4D.continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs
          a₀).comp (continuous_const.prodMk continuous_id)
      let G_maj : (Link4D Nc → G) → ℝ := fun V ↦
        (∏ x ∈ Ω, ∑ μ : Fin 4, ψ (x, μ) (V (x, μ))) *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ U V
      have hGmaj_cont : Continuous G_maj :=
        (continuous_finsetProd Ω fun x _ ↦
          continuous_finsetSum Finset.univ fun μ _ ↦
            (hψ_cont (x, μ)).comp (continuous_apply (x, μ))).mul hV_ker_cont
      have hpt_V : ∀ V : Link4D Nc → G,
          S_out.indicator F_joint (V, W) ≤ W_cut U * G_maj V := fun V ↦ by
        have hk_nn := (CovariantStapledBlockGauge4D.stapledBlockKer_pos G hs a₀ U V).le
        have hprod_nn : 0 ≤ ∏ x ∈ Ω, ∑ μ : Fin 4, ψ (x, μ) (V (x, μ)) :=
          Finset.prod_nonneg fun x _ ↦ Finset.sum_nonneg fun μ _ ↦ (hψ_01 (x, μ) (V (x, μ))).1
        by_cases hmem : (V, W) ∈ S_out
        · rw [Set.indicator_of_mem hmem]
          have hprod_ge1 : (1 : ℝ) ≤ ∏ x ∈ Ω, ∑ μ : Fin 4, ψ (x, μ) (V (x, μ)) := by
            have h1 : (1 : ℝ) = ∏ _x ∈ Ω, (1 : ℝ) := (Finset.prod_const_one).symm
            rw [h1]
            exact prod_le_prod_real Ω _ _ (fun _ _ ↦ zero_le_one)
              (fun x hx ↦ hcell_ge1 V x (hmem x hx))
          have hkw : 0 ≤ W_cut U *
              stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ U V :=
            mul_nonneg (hWcut_nn U) hk_nn
          have h1 := mul_le_mul_of_nonneg_left hprod_ge1 hkw
          change stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ U V * W_cut U ≤
            W_cut U * ((∏ x ∈ Ω, ∑ μ : Fin 4, ψ (x, μ) (V (x, μ))) *
              stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ U V)
          linarith
        · rw [Set.indicator_of_notMem hmem]
          exact mul_nonneg (hWcut_nn U) (mul_nonneg hprod_nn hk_nn)
      have hI_S : Integrable (fun V : Link4D Nc → G ↦ S_out.indicator F_joint (V, W))
          (linkHaar4D G Nc) := by
        have hS_W : MeasurableSet { V : Link4D Nc → G | (V, W) ∈ S_out } :=
          ((isClosed_joint_multiCellNonChart_lcpp G F (Nf := Nf) hNf hrw_chart Ω).preimage
            (continuous_id.prodMk continuous_const)).measurableSet
        have heq : (fun V ↦ S_out.indicator F_joint (V, W)) =
            { V : Link4D Nc → G | (V, W) ∈ S_out }.indicator (fun V ↦ F_joint (V, W)) := by
          funext V
          by_cases h : (V, W) ∈ S_out
          · have h' : V ∈ { V : Link4D Nc → G | (V, W) ∈ S_out } := h
            rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
          · have h' : V ∉ { V : Link4D Nc → G | (V, W) ∈ S_out } := h
            rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
        rw [heq]
        exact (integrable_continuous_linkHaar4D G
          (hFj_cont.comp (continuous_id.prodMk continuous_const))).indicator hS_W
      have hI_G : Integrable (fun V : Link4D Nc → G ↦ W_cut U * G_maj V) (linkHaar4D G Nc) :=
        integrable_continuous_linkHaar4D G (continuous_const.mul hGmaj_cont)
      have hmono := MeasureTheory.integral_mono hI_S hI_G hpt_V
      rw [MeasureTheory.integral_const_mul] at hmono
      -- Expand `G_maj V = ∑ f : Ω → Fin 4, (∏ x : Ω, ψ (x, f x) (V (x, f x))) * K(U, V)`
      -- and evaluate each term via `LCPP2a` on the `Ω.card` distinct links `B_f`.
      have hexpand : ∀ V : Link4D Nc → G,
          G_maj V = ∑ f : { x // x ∈ Ω } → Fin 4,
            (∏ ℓ ∈ Finset.univ.image (fun x : { x // x ∈ Ω } ↦ (x.1, f x)), ψ ℓ (V ℓ)) *
              stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ U V := fun V ↦ by
        dsimp only [G_maj]
        rw [← Finset.sum_mul]
        congr 1
        have hattach : (∏ x ∈ Ω, ∑ μ : Fin 4, ψ (x, μ) (V (x, μ))) =
            ∏ x : { x // x ∈ Ω }, ∑ μ : Fin 4, ψ (x.1, μ) (V (x.1, μ)) :=
          (Finset.prod_coe_sort Ω (fun x ↦ ∑ μ : Fin 4, ψ (x, μ) (V (x, μ)))).symm
        rw [hattach, Fintype.prod_sum]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        have hinj : Function.Injective (fun x : { x // x ∈ Ω } ↦ (x.1, f x)) := fun a b hab ↦
          Subtype.ext (congrArg Prod.fst hab)
        rw [Finset.prod_image (fun a _ b _ hab ↦ hinj hab)]
      simp_rw [hexpand] at hmono
      have hterm_int : ∀ f : { x // x ∈ Ω } → Fin 4,
          Integrable (fun V : Link4D Nc → G ↦
            (∏ ℓ ∈ Finset.univ.image (fun x : { x // x ∈ Ω } ↦ (x.1, f x)), ψ ℓ (V ℓ)) *
              stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ U V)
            (linkHaar4D G Nc) := fun f ↦
        integrable_continuous_linkHaar4D G
          ((continuous_finsetProd _ fun ℓ _ ↦ (hψ_cont ℓ).comp (continuous_apply ℓ)).mul
            hV_ker_cont)
      rw [MeasureTheory.integral_finsetSum Finset.univ (fun f _ ↦ hterm_int f)] at hmono
      have hsum_le : (∑ f : { x // x ∈ Ω } → Fin 4,
          ∫ V : Link4D Nc → G,
            (∏ ℓ ∈ Finset.univ.image (fun x : { x // x ∈ Ω } ↦ (x.1, f x)), ψ ℓ (V ℓ)) *
              stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ U V
              ∂(linkHaar4D G Nc)) ≤ (4 * C_tail) ^ Ω.card := by
        have hterm_le : ∀ f : { x // x ∈ Ω } → Fin 4,
            ∫ V : Link4D Nc → G,
              (∏ ℓ ∈ Finset.univ.image (fun x : { x // x ∈ Ω } ↦ (x.1, f x)), ψ ℓ (V ℓ)) *
                stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ U V
                ∂(linkHaar4D G Nc) ≤ C_tail ^ Ω.card := fun f ↦ by
          set B := Finset.univ.image (fun x : { x // x ∈ Ω } ↦ (x.1, f x))
          rw [integral_finset_link_prod_stapledBlockKer G hs a₀ U B ψ (fun ℓ _ ↦ hψ_cont ℓ)]
          have hinj : Function.Injective (fun x : { x // x ∈ Ω } ↦ (x.1, f x)) := fun a b hab ↦
            Subtype.ext (congrArg Prod.fst hab)
          have hB_card : B.card = Ω.card := by
            dsimp only [B]
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
          calc (∏ ℓ ∈ B, ∫ v : G, ψ ℓ v * stapledLinkKer G F.wilsonPlaq a₀ U ℓ v ∂(probHaar G))
              ≤ ∏ _ℓ ∈ B, C_tail :=
                prod_le_prod_real B _ _ (fun ℓ _ ↦ (hlink_1d ℓ).1) (fun ℓ _ ↦ (hlink_1d ℓ).2)
            _ = C_tail ^ B.card := Finset.prod_const C_tail
            _ = C_tail ^ Ω.card := by rw [hB_card]
        calc (∑ f : { x // x ∈ Ω } → Fin 4,
                ∫ V : Link4D Nc → G,
                  (∏ ℓ ∈ Finset.univ.image (fun x : { x // x ∈ Ω } ↦ (x.1, f x)), ψ ℓ (V ℓ)) *
                    stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ U V
                    ∂(linkHaar4D G Nc))
            ≤ ∑ _f : { x // x ∈ Ω } → Fin 4, C_tail ^ Ω.card :=
              Finset.sum_le_sum fun f _ ↦ hterm_le f
          _ = (Fintype.card ({ x // x ∈ Ω } → Fin 4) : ℝ) * C_tail ^ Ω.card := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = (4 : ℝ) ^ Ω.card * C_tail ^ Ω.card := by
              have hcard : Fintype.card ({ x // x ∈ Ω } → Fin 4) = 4 ^ Ω.card := by
                rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
              rw [hcard]; push_cast; rfl
          _ = (4 * C_tail) ^ Ω.card := (mul_pow 4 C_tail Ω.card).symm
      calc ∫ V : Link4D Nc → G, S_out.indicator F_joint (V, W) ∂(linkHaar4D G Nc)
          ≤ W_cut U * (4 * C_tail) ^ Ω.card :=
            hmono.trans (mul_le_mul_of_nonneg_left hsum_le (hWcut_nn U))
        _ = (4 * C_tail) ^ Ω.card * W_cut U := mul_comm _ _
  -- Outer Fubini swap + `integral_linkHaar4D_eq_nonTree_integral`.
  simp_rw [hlhs_eq]
  rw [MeasureTheory.integral_integral_swap
    (f := fun (V : Link4D Nc → G) (W : NonTreeLink4D Nc Nf → G) ↦
      S_out.indicator F_joint (V, W)) hprod_int]
  have houter_cont : Continuous (fun W : NonTreeLink4D Nc Nf → G ↦
      (4 * C_tail) ^ Ω.card * W_cut (extendTreeOne W)) :=
    continuous_const.mul (hWcut_cont.comp continuous_extendTreeOne_lcpp)
  have houter_int : Integrable (fun W : NonTreeLink4D Nc Nf → G ↦
      (4 * C_tail) ^ Ω.card * W_cut (extendTreeOne W)) (nonTreeHaar4D G Nc Nf) :=
    houter_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfin := MeasureTheory.integral_mono hprod_int.integral_prod_right houter_int hinner
  rw [MeasureTheory.integral_const_mul] at hfin
  have hnt := CovariantStapledBlockGauge4D.integral_linkHaar4D_eq_nonTree_integral G
    (Nc := Nc) (Nf := Nf) hNf hWcut_cont (fun g _ U ↦ hWcut_gi g U)
  have hC : 4 * C_tail =
      4 * (haarBumpMass G F r_b)⁻¹ * Real.exp (-(a₀ * r_w ^ 2 / 40)) := by
    dsimp only [C_tail]; ring
  rw [← hnt, hC] at hfin
  exact hfin

end LCPP2

/-! ## Section 3 (`LCPP3`): Exact `2^{|Site4D Nc|}` Non-Chart Partition & `UMCP3` Wiring -/

section LCPP3

/-- Exact cell non-chart region for `Ω : Finset (Site4D Nc)`: cells in `Ω` leave the chart ball,
    while all cells outside `Ω` lie inside the chart ball. -/
def exactCellNonChartRegion
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (r_w : ℝ) (Ω : Finset (Site4D Nc)) (V : Link4D Nc → G) :
    Set (NonTreeLink4D Nc Nf → G) :=
  { W | (∀ x ∈ Ω, ¬ cellInChart F hNf r_w V W x) ∧ (∀ x ∉ Ω, cellInChart F hNf r_w V W x) }

/-- Exact `Ω`-sector of the stapled coarse pushforward (`W ∈ exactCellNonChartRegion Ω V`). -/
def stepStapledExactNonChartSector
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (a₀ : ℝ) (W_f : (Link4D Nf → G) → ℝ) (r_w : ℝ) (Ω : Finset (Site4D Nc))
    (V : Link4D Nc → G) : ℝ :=
  ∫ W in exactCellNonChartRegion F hNf r_w Ω V,
    stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (extendTreeOne W) V *
      W_f (extendTreeOne W) ∂(nonTreeHaar4D G Nc Nf)

private lemma measurableSet_joint_exactCellNonChart_lcpp
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {r_w : ℝ}
    (hrw_le : r_w ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F))
    (Ω : Finset (Site4D Nc)) :
    MeasurableSet { p : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) |
      p.2 ∈ exactCellNonChartRegion F hNf r_w Ω p.1 } := by
  have hNf_ne : ∀ μ : Fin 4, NeZero (Nf μ) := fun μ ↦
    ⟨by rw [hNf μ]; exact Nat.mul_ne_zero two_ne_zero (NeZero.ne (Nc μ))⟩
  have heq : { p : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) |
        p.2 ∈ exactCellNonChartRegion F hNf r_w Ω p.1 } =
      { p | p.2 ∈ multiCellNonChartRegion F hNf r_w Ω p.1 } ∩
      ⋂ x ∈ (Finset.univ \ Ω),
        { p : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) |
          cellInChart F hNf r_w p.1 p.2 x } := by
    ext ⟨V, W⟩
    simp [exactCellNonChartRegion, multiCellNonChartRegion]
  rw [heq]
  refine (isClosed_joint_multiCellNonChart_lcpp G F (Nf := Nf) hNf hrw_le Ω).measurableSet.inter ?_
  refine Finset.measurableSet_biInter _ fun x _ ↦ ?_
  exact (isOpen_joint_cellInChart_lcpp G F (Nf := Nf) hNf hrw_le x).measurableSet

private lemma nonTreeChartRegion_iff_forall_cellInChart_lcpp
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (r_w : ℝ) (V : Link4D Nc → G) (W : NonTreeLink4D Nc Nf → G) :
    W ∈ nonTreeChartRegion F hNf r_w V ↔ ∀ x : Site4D Nc, cellInChart F hNf r_w V W x := by
  constructor
  · intro hW x j
    exact hW (nonTreeCellEquiv hNf (x, j))
  · intro hall w
    have heq := (nonTreeCellEquiv hNf).apply_symm_apply w
    have h := hall ((nonTreeCellEquiv hNf).symm w).1 ((nonTreeCellEquiv hNf).symm w).2
    simpa [heq] using h

set_option maxHeartbeats 1600000 in
-- one long weld: the default budget of heartbeats ends inside its proof
/-- **`LCPP3a` (`stepStapledWeight_eq_chart_add_exactNonChart_sum`):**
    Exact `2^{|Site4D Nc|}` chart / non-chart cell decomposition of `stepStapledWeight`:
    1. `stepStapledWeight W_cut V = stepStapledChartPart W_cut V +
       ∑ Ω ∈ univ.erase ∅, stepStapledExactNonChartSector W_cut Ω V`;
    2. Every `Ω`-sector obeys `0 ≤ stepStapledExactNonChartSector W_cut Ω V ≤
       stepStapledMultiCellNonChartTail W_cut Ω V`;
    3. Every `Ω`-sector obeys the volume-free `L¹` bound
       `≤ (4 * (haarBumpMass G F (r_w / 12))⁻¹ * exp(-(a₀ * r_w ^ 2 / 40))) ^ Ω.card * ∫ W_cut`. -/
theorem stepStapledWeight_eq_chart_add_exactNonChart_sum
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {a₀ δ_f r_w : ℝ} (ha₀ : 0 ≤ a₀) (hδ_f : 0 < δ_f)
    (hrw_pos : 0 < r_w) (hrw_le : r_w ≤ faithfulChartExtRadius F)
    (hsep : 144 * Real.sqrt δ_f ≤ r_w)
    {W_cut : (Link4D Nf → G) → ℝ} (hWcut_cont : Continuous W_cut) (hWcut_nn : ∀ U, 0 ≤ W_cut U)
    (hWcut_gi : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G),
      W_cut (gaugeTransform4D g U) = W_cut U)
    (hWcut_supp : ∀ U : Link4D Nf → G, W_cut U ≠ 0 →
      ∀ p_f : Plaquette4D Nf,
        F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p_f) ≤ 2 * δ_f) :
    (∀ V : Link4D Nc → G,
      stepStapledWeight G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ W_cut V =
        stepStapledChartPart G F hNf a₀ W_cut r_w V +
          ∑ Ω ∈ (Finset.univ : Finset (Finset (Site4D Nc))).erase ∅,
            stepStapledExactNonChartSector G F hNf a₀ W_cut r_w Ω V) ∧
    (∀ (Ω : Finset (Site4D Nc)) (V : Link4D Nc → G),
      0 ≤ stepStapledExactNonChartSector G F hNf a₀ W_cut r_w Ω V ∧
      stepStapledExactNonChartSector G F hNf a₀ W_cut r_w Ω V ≤
        stepStapledMultiCellNonChartTail G F hNf a₀ W_cut r_w Ω V) ∧
    (∀ Ω : Finset (Site4D Nc),
      ∫ V : Link4D Nc → G,
          stepStapledExactNonChartSector G F hNf a₀ W_cut r_w Ω V ∂(linkHaar4D G Nc) ≤
        (4 * (haarBumpMass G F (r_w / 12))⁻¹ * Real.exp (-(a₀ * r_w ^ 2 / 40))) ^ Ω.card *
          ∫ U : Link4D Nf → G, W_cut U ∂(linkHaar4D G Nf)) := by
  classical
  have hs := F.continuous_wilsonPlaq
  have hrw_chart : r_w ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F) :=
    hrw_le.trans (faithfulChartExtRadius_spec F).2.1
  let F_joint : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) → ℝ := fun p ↦
    stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (extendTreeOne p.2) p.1 *
      W_cut (extendTreeOne p.2)
  have hFj_cont : Continuous F_joint :=
    ((CovariantStapledBlockGauge4D.continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a₀).comp
      ((continuous_extendTreeOne_lcpp.comp continuous_snd).prodMk continuous_fst)).mul
      (hWcut_cont.comp (continuous_extendTreeOne_lcpp.comp continuous_snd))
  have hFj_nn : ∀ p, 0 ≤ F_joint p := fun ⟨V, W⟩ ↦
    mul_nonneg (CovariantStapledBlockGauge4D.stapledBlockKer_pos G hs a₀ (extendTreeOne W) V).le
      (hWcut_nn (extendTreeOne W))
  have hmeas_ex_V : ∀ (Ω : Finset (Site4D Nc)) (V : Link4D Nc → G),
      MeasurableSet (exactCellNonChartRegion F hNf r_w Ω V) := fun Ω V ↦
    (measurableSet_joint_exactCellNonChart_lcpp G F (Nf := Nf) hNf hrw_chart Ω).preimage
      (continuous_const.prodMk continuous_id).measurable
  have hmeas_mc_V : ∀ (Ω : Finset (Site4D Nc)) (V : Link4D Nc → G),
      MeasurableSet (multiCellNonChartRegion F hNf r_w Ω V) := fun Ω V ↦
    ((isClosed_joint_multiCellNonChart_lcpp G F (Nf := Nf) hNf hrw_chart Ω).preimage
      (continuous_const.prodMk continuous_id)).measurableSet
  have hpw : ∀ (Ω : Finset (Site4D Nc)) (V : Link4D Nc → G),
      0 ≤ stepStapledExactNonChartSector G F hNf a₀ W_cut r_w Ω V ∧
      stepStapledExactNonChartSector G F hNf a₀ W_cut r_w Ω V ≤
        stepStapledMultiCellNonChartTail G F hNf a₀ W_cut r_w Ω V := fun Ω V ↦ by
    unfold stepStapledExactNonChartSector stepStapledMultiCellNonChartTail
    have hV_int : Integrable (fun W : NonTreeLink4D Nc Nf → G ↦ F_joint (V, W))
        (nonTreeHaar4D G Nc Nf) :=
      (hFj_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    constructor
    · exact MeasureTheory.integral_nonneg fun W ↦ hFj_nn (V, W)
    · rw [← MeasureTheory.integral_indicator (hmeas_ex_V Ω V),
        ← MeasureTheory.integral_indicator (hmeas_mc_V Ω V)]
      refine MeasureTheory.integral_mono (hV_int.indicator (hmeas_ex_V Ω V))
        (hV_int.indicator (hmeas_mc_V Ω V)) fun W ↦ ?_
      by_cases hmem : W ∈ exactCellNonChartRegion F hNf r_w Ω V
      · have hmc : W ∈ multiCellNonChartRegion F hNf r_w Ω V := hmem.1
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmc]
      · rw [Set.indicator_of_notMem hmem]
        exact Set.indicator_nonneg (fun W' _ ↦ hFj_nn (V, W')) W
  refine ⟨fun V ↦ ?_, hpw, fun Ω ↦ ?_⟩
  · rw [stepStapledWeight_eq_nonTreeChart_add_tail G F hNf a₀ hWcut_cont hWcut_gi hrw_pos
      hrw_chart V]
    congr 1
    unfold stepStapledNonChartTail
    have hS_out_V : MeasurableSet (nonTreeChartRegion F hNf r_w V)ᶜ := by
      have heq : (nonTreeChartRegion F hNf r_w V)ᶜ =
          ⋃ Ω ∈ (Finset.univ : Finset (Finset (Site4D Nc))).erase ∅,
            exactCellNonChartRegion F hNf r_w Ω V := by
        ext W
        simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ,
          and_true, nonTreeChartRegion_iff_forall_cellInChart_lcpp]
        constructor
        · intro hnot
          let Ω0 : Finset (Site4D Nc) :=
            Finset.univ.filter fun x ↦ ¬ cellInChart F hNf r_w V W x
          have hne0 : Ω0 ≠ ∅ := by
            intro hemp
            apply hnot
            intro x
            by_contra hnx
            have hmem : x ∈ Ω0 := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hnx⟩
            rw [hemp] at hmem
            exact Finset.notMem_empty x hmem
          refine ⟨Ω0, hne0, fun x hx ↦ (Finset.mem_filter.mp hx).2, fun x hx ↦ ?_⟩
          by_contra hnx
          exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hnx⟩)
        · rintro ⟨Ω, hne, h1, _⟩ hall
          obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          exact h1 x hx (hall x)
      rw [heq]
      exact Finset.measurableSet_biUnion _ fun Ω _ ↦ hmeas_ex_V Ω V
    have hV_int : Integrable (fun W : NonTreeLink4D Nc Nf → G ↦ F_joint (V, W))
        (nonTreeHaar4D G Nc Nf) :=
      (hFj_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← MeasureTheory.integral_indicator hS_out_V]
    have hsum_eq : ∀ Ω : Finset (Site4D Nc),
        stepStapledExactNonChartSector G F hNf a₀ W_cut r_w Ω V =
          ∫ W : NonTreeLink4D Nc Nf → G,
            (exactCellNonChartRegion F hNf r_w Ω V).indicator (fun W ↦ F_joint (V, W)) W
              ∂(nonTreeHaar4D G Nc Nf) := fun Ω ↦ by
      unfold stepStapledExactNonChartSector
      exact (MeasureTheory.integral_indicator (hmeas_ex_V Ω V)).symm
    simp_rw [hsum_eq]
    rw [← MeasureTheory.integral_finsetSum _ fun Ω _ ↦ hV_int.indicator (hmeas_ex_V Ω V)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
    let ΩW : Finset (Site4D Nc) := Finset.univ.filter fun x ↦ ¬ cellInChart F hNf r_w V W x
    have hmem_iff : ∀ Ω : Finset (Site4D Nc),
        W ∈ exactCellNonChartRegion F hNf r_w Ω V ↔ Ω = ΩW := fun Ω ↦ by
      constructor
      · intro ⟨h1, h2⟩
        ext x
        simp only [ΩW, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hx ↦ h1 x hx, fun hnx ↦ by by_contra hnot; exact hnx (h2 x hnot)⟩
      · rintro rfl
        refine ⟨fun x hx ↦ (Finset.mem_filter.mp hx).2, fun x hx ↦ ?_⟩
        by_contra hnx
        exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hnx⟩)
    by_cases hΩ0 : ΩW = ∅
    · have hin : W ∈ nonTreeChartRegion F hNf r_w V := by
        rw [nonTreeChartRegion_iff_forall_cellInChart_lcpp]
        intro x
        by_contra hnx
        have hm : x ∈ ΩW := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hnx⟩
        rw [hΩ0] at hm
        exact Finset.notMem_empty x hm
      rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hin)]
      symm
      refine Finset.sum_eq_zero fun Ω hΩ ↦ ?_
      have hne : Ω ≠ ΩW := by rw [hΩ0]; exact (Finset.mem_erase.mp hΩ).1
      exact Set.indicator_of_notMem (fun h ↦ hne ((hmem_iff Ω).mp h)) _
    · have hout : W ∈ (nonTreeChartRegion F hNf r_w V)ᶜ := by
        intro hin
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hΩ0
        have hnx := (Finset.mem_filter.mp hx).2
        exact hnx ((nonTreeChartRegion_iff_forall_cellInChart_lcpp F hNf r_w V W).mp hin x)
      rw [Set.indicator_of_mem hout]
      have hmem_er : ΩW ∈ (Finset.univ : Finset (Finset (Site4D Nc))).erase ∅ :=
        Finset.mem_erase.mpr ⟨hΩ0, Finset.mem_univ ΩW⟩
      beta_reduce
      rw [Finset.sum_eq_single ΩW]
      · exact (Set.indicator_of_mem ((hmem_iff ΩW).mpr rfl) (fun W ↦ F_joint (V, W))).symm
      · intro Ω _ hne
        exact Set.indicator_of_notMem (fun h ↦ hne ((hmem_iff Ω).mp h)) _
      · intro hnot; exact absurd hmem_er hnot
  · have hS_ex_joint : MeasurableSet
        { p : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) |
          p.2 ∈ exactCellNonChartRegion F hNf r_w Ω p.1 } :=
      measurableSet_joint_exactCellNonChart_lcpp G F (Nf := Nf) hNf hrw_chart Ω
    have hS_mc_joint : MeasurableSet
        { p : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) |
          p.2 ∈ multiCellNonChartRegion F hNf r_w Ω p.1 } :=
      (isClosed_joint_multiCellNonChart_lcpp G F (Nf := Nf) hNf hrw_chart Ω).measurableSet
    have hint_ex : Integrable (fun V : Link4D Nc → G ↦
        stepStapledExactNonChartSector G F hNf a₀ W_cut r_w Ω V) (linkHaar4D G Nc) := by
      have heq : (fun V ↦ stepStapledExactNonChartSector G F hNf a₀ W_cut r_w Ω V) =
          fun V ↦ ∫ W : NonTreeLink4D Nc Nf → G,
            { p : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) |
              p.2 ∈ exactCellNonChartRegion F hNf r_w Ω p.1 }.indicator F_joint (V, W)
              ∂(nonTreeHaar4D G Nc Nf) := by
        funext V
        unfold stepStapledExactNonChartSector
        rw [← MeasureTheory.integral_indicator (hmeas_ex_V Ω V)]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
        dsimp only
        by_cases h : W ∈ exactCellNonChartRegion F hNf r_w Ω V
        · have h2 : (V, W) ∈ { p : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) |
              p.2 ∈ exactCellNonChartRegion F hNf r_w Ω p.1 } := h
          rw [Set.indicator_of_mem h, Set.indicator_of_mem h2]
        · have h2 : (V, W) ∉ { p : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) |
              p.2 ∈ exactCellNonChartRegion F hNf r_w Ω p.1 } := h
          rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h2]
      rw [heq]
      exact ((hFj_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator hS_ex_joint).integral_prod_left
    have hint_mc : Integrable (fun V : Link4D Nc → G ↦
        stepStapledMultiCellNonChartTail G F hNf a₀ W_cut r_w Ω V) (linkHaar4D G Nc) := by
      have heq : (fun V ↦ stepStapledMultiCellNonChartTail G F hNf a₀ W_cut r_w Ω V) =
          fun V ↦ ∫ W : NonTreeLink4D Nc Nf → G,
            { p : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) |
              p.2 ∈ multiCellNonChartRegion F hNf r_w Ω p.1 }.indicator F_joint (V, W)
              ∂(nonTreeHaar4D G Nc Nf) := by
        funext V
        unfold stepStapledMultiCellNonChartTail
        rw [← MeasureTheory.integral_indicator (hmeas_mc_V Ω V)]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
        dsimp only
        by_cases h : W ∈ multiCellNonChartRegion F hNf r_w Ω V
        · have h2 : (V, W) ∈ { p : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) |
              p.2 ∈ multiCellNonChartRegion F hNf r_w Ω p.1 } := h
          rw [Set.indicator_of_mem h, Set.indicator_of_mem h2]
        · have h2 : (V, W) ∉ { p : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) |
              p.2 ∈ multiCellNonChartRegion F hNf r_w Ω p.1 } := h
          rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h2]
      rw [heq]
      exact ((hFj_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator hS_mc_joint).integral_prod_left
    exact (MeasureTheory.integral_mono hint_ex hint_mc (fun V ↦ (hpw Ω V).2)).trans
      (stepStapledMultiCellNonChartTail_l1_le G F hNf ha₀ hδ_f hrw_pos hrw_le hsep hWcut_cont
        hWcut_nn hWcut_gi hWcut_supp Ω)

/-- **`LCPP3b` (`umcp3_multiCell_polymer_peierls_to_fine_zone_l1_le`):**
    Direct wiring from the `Covariant §38` `UMCP3` volume-free multi-cell large-field Peierls
    signature (`∀ Λ, ∫_{∀ x ∈ Λ, ∃ p ∈ fineCellPlaqFinset x, δ_f ≤ D_p} B_f ≤
    exp(-(κ * Λ.card)) * ∫ B_f`) to every `Λ`-zone of the exact Balaban cell polymer partition
    `B_f = ∑ Λ, W_Λ` and its coarse stapled pushforward `stepStapledWeight W_Λ`, with **zero
    global torus volume factor `|Site4D Nc|`**. -/
theorem umcp3_multiCell_polymer_peierls_to_fine_zone_l1_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {a₀ δ_f κ : ℝ} (hδ_f : 0 < δ_f)
    {B_f : (Link4D Nf → G) → ℝ} (hBf_cont : Continuous B_f) (hBf_nn : ∀ U, 0 ≤ B_f U)
    (humcp : ∀ Λ : Finset (Site4D Nc),
      ∫ U in { U : Link4D Nf → G |
        ∀ x ∈ Λ, ∃ p_f ∈ fineCellPlaqFinset hNf x,
          δ_f ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p_f) },
        B_f U ∂(linkHaar4D G Nf) ≤
      Real.exp (-(κ * (Λ.card : ℝ))) * ∫ U : Link4D Nf → G, B_f U ∂(linkHaar4D G Nf)) :
    let W_zone : Finset (Site4D Nc) → (Link4D Nf → G) → ℝ := fun Λ U ↦
      cellPolymerZoneWeight (fineCellSmallCutoff hNf F.wilsonPlaq δ_f U) Λ * B_f U
    (∀ U : Link4D Nf → G, B_f U = ∑ Λ : Finset (Site4D Nc), W_zone Λ U) ∧
    (∀ Λ : Finset (Site4D Nc), Continuous (W_zone Λ) ∧ ∀ U, 0 ≤ W_zone Λ U) ∧
    (∀ Λ : Finset (Site4D Nc),
      ∫ V : Link4D Nc → G,
          stepStapledWeight G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (W_zone Λ) V
            ∂(linkHaar4D G Nc) =
        ∫ U : Link4D Nf → G, W_zone Λ U ∂(linkHaar4D G Nf)) ∧
    (∀ Λ : Finset (Site4D Nc),
      ∫ V : Link4D Nc → G,
          stepStapledWeight G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (W_zone Λ) V
            ∂(linkHaar4D G Nc) ≤
        Real.exp (-(κ * (Λ.card : ℝ))) *
          ∫ U : Link4D Nf → G, B_f U ∂(linkHaar4D G Nf)) := by
  dsimp only
  have hs := F.continuous_wilsonPlaq
  obtain ⟨hpart, h01_zone, _, _, hsupp_zone⟩ :=
    cellPolymerZoneWeight_partition_of_unity F hNf hδ_f
  have hplaq_cont : ∀ p_f : Plaquette4D Nf,
      Continuous (fun U : Link4D Nf → G ↦ plaquetteHolonomy4D U p_f) := fun p_f ↦ by
    rcases p_f with ⟨y, ⟨⟨μ, ν⟩, hlt⟩⟩
    unfold plaquetteHolonomy4D
    dsimp only
    exact (((continuous_apply (y, μ)).mul (continuous_apply (shiftSite4D y μ, ν))).mul
      (continuous_apply (shiftSite4D y ν, μ)).inv).mul (continuous_apply (y, ν)).inv
  have hcell_cont : ∀ x : Site4D Nc,
      Continuous (fun U : Link4D Nf → G ↦ fineCellSmallCutoff hNf F.wilsonPlaq δ_f U x) :=
    fun x ↦ continuous_finsetProd (fineCellPlaqFinset hNf x) fun p_f _ ↦
      continuous_const.max (continuous_const.min
        (continuous_const.sub ((continuous_const.sub (hs.comp (hplaq_cont p_f))).div_const δ_f)))
  have hcell_01 : ∀ (U : Link4D Nf → G) (x : Site4D Nc),
      0 ≤ fineCellSmallCutoff hNf F.wilsonPlaq δ_f U x ∧
      fineCellSmallCutoff hNf F.wilsonPlaq δ_f U x ≤ 1 := fun U x ↦ by
    unfold fineCellSmallCutoff
    exact ⟨Finset.prod_nonneg fun p_f _ ↦ (plaqFactor_01_lcpp F.wilsonPlaq δ_f U p_f).1,
      Finset.prod_le_one₀ (fun p_f _ ↦ (plaqFactor_01_lcpp F.wilsonPlaq δ_f U p_f).1)
        (fun p_f _ ↦ (plaqFactor_01_lcpp F.wilsonPlaq δ_f U p_f).2)⟩
  let W_zone : Finset (Site4D Nc) → (Link4D Nf → G) → ℝ := fun Λ U ↦
    cellPolymerZoneWeight (fineCellSmallCutoff hNf F.wilsonPlaq δ_f U) Λ * B_f U
  have hWz_cont : ∀ Λ : Finset (Site4D Nc), Continuous (W_zone Λ) := fun Λ ↦ by
    dsimp only [W_zone, cellPolymerZoneWeight]
    exact ((continuous_finsetProd Λ fun x _ ↦ continuous_const.sub (hcell_cont x)).mul
      (continuous_finsetProd (Finset.univ \ Λ) fun x _ ↦ hcell_cont x)).mul hBf_cont
  have hWz_nn : ∀ (Λ : Finset (Site4D Nc)) (U : Link4D Nf → G), 0 ≤ W_zone Λ U := fun Λ U ↦
    mul_nonneg (h01_zone (fineCellSmallCutoff hNf F.wilsonPlaq δ_f U) (hcell_01 U) Λ).1 (hBf_nn U)
  have hstep_eq : ∀ Λ : Finset (Site4D Nc),
      ∫ V : Link4D Nc → G,
          stepStapledWeight G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (W_zone Λ) V
            ∂(linkHaar4D G Nc) =
        ∫ U : Link4D Nf → G, W_zone Λ U ∂(linkHaar4D G Nf) := fun Λ ↦
    integral_stepStapledWeight G hs a₀ (hWz_cont Λ)
  refine ⟨fun U ↦ ?_, fun Λ ↦ ⟨hWz_cont Λ, hWz_nn Λ⟩, hstep_eq, fun Λ ↦ ?_⟩
  · rw [← Finset.sum_mul, hpart, one_mul]
  · rw [hstep_eq Λ]
    let E_Λ : Set (Link4D Nf → G) :=
      { U : Link4D Nf → G |
        ∀ x ∈ Λ, ∃ p_f ∈ fineCellPlaqFinset hNf x,
          δ_f ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p_f) }
    have hE_closed : IsClosed E_Λ := by
      have heq : E_Λ = ⋂ x ∈ Λ, ⋃ p_f ∈ fineCellPlaqFinset hNf x,
          { U : Link4D Nf → G | δ_f ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p_f) } := by
        ext U
        simp [E_Λ]
      rw [heq]
      refine isClosed_biInter fun x _ ↦
        (Finset.finite_toSet (fineCellPlaqFinset hNf x)).isClosed_biUnion fun p_f _ ↦ ?_
      exact isClosed_le continuous_const (continuous_const.sub (hs.comp (hplaq_cont p_f)))
    have hE_meas : MeasurableSet E_Λ := hE_closed.measurableSet
    have hpt : ∀ U : Link4D Nf → G, W_zone Λ U ≤ E_Λ.indicator B_f U := fun U ↦ by
      by_cases hz : cellPolymerZoneWeight (fineCellSmallCutoff hNf F.wilsonPlaq δ_f U) Λ = 0
      · dsimp only [W_zone]; rw [hz, zero_mul]
        exact Set.indicator_nonneg (fun u _ ↦ hBf_nn u) U
      · have hmem : U ∈ E_Λ := fun x hx ↦ by
          obtain ⟨p_f, hp_f, hlt⟩ := (hsupp_zone U Λ hz).1 x hx
          exact ⟨p_f, hp_f, hlt.le⟩
        rw [Set.indicator_of_mem hmem]
        have hle1 := (h01_zone (fineCellSmallCutoff hNf F.wilsonPlaq δ_f U) (hcell_01 U) Λ).2
        exact (mul_le_mul_of_nonneg_right hle1 (hBf_nn U)).trans_eq (one_mul _)
    have hmono := MeasureTheory.integral_mono
      (integrable_continuous_linkHaar4D G (hWz_cont Λ))
      ((integrable_continuous_linkHaar4D G hBf_cont).indicator hE_meas) hpt
    rw [MeasureTheory.integral_indicator hE_meas] at hmono
    exact hmono.trans (humcp Λ)

end LCPP3

/-! ## Section 4 (`LCPP4`): Volume-Free Local-Region Marginal & Measure-Theoretic `COUNTKILL` -/

section LCPP4

/-- Coarse pushforward restricted to the local-region non-chart event
    `{ W | ∃ x ∈ R, ¬ cellInChart F hNf r_w V W x }` for any fixed cell region `R`. -/
def stepStapledRegionNonChartTail
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (a₀ : ℝ) (W_f : (Link4D Nf → G) → ℝ) (r_w : ℝ) (R : Finset (Site4D Nc))
    (V : Link4D Nc → G) : ℝ :=
  ∫ W in { W : NonTreeLink4D Nc Nf → G | ∃ x ∈ R, ¬ cellInChart F hNf r_w V W x },
    stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (extendTreeOne W) V *
      W_f (extendTreeOne W) ∂(nonTreeHaar4D G Nc Nf)

set_option maxHeartbeats 1600000 in
-- one long weld: the default budget of heartbeats ends inside its proof
/-- **`LCPP4a` (`stepStapledRegionNonChartTail_l1_le`):**
    Volume-free local-region marginal bound: for ANY fixed finite cell region
    `R : Finset (Site4D Nc)` on an arbitrarily large 4-torus `Nc`,
    `∫ V, stepStapledRegionNonChartTail ... R V ≤ R.card * (4 * (haarBumpMass (r_w / 12))⁻¹ *
    exp(-(a₀ * r_w ^ 2 / 40))) * ∫ W_cut` — **zero global torus volume factor `|Site4D Nc|`**. -/
theorem stepStapledRegionNonChartTail_l1_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {a₀ δ_f r_w : ℝ} (ha₀ : 0 ≤ a₀) (hδ_f : 0 < δ_f)
    (hrw_pos : 0 < r_w) (hrw_le : r_w ≤ faithfulChartExtRadius F)
    (hsep : 144 * Real.sqrt δ_f ≤ r_w)
    {W_cut : (Link4D Nf → G) → ℝ} (hWcut_cont : Continuous W_cut) (hWcut_nn : ∀ U, 0 ≤ W_cut U)
    (hWcut_gi : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G),
      W_cut (gaugeTransform4D g U) = W_cut U)
    (hWcut_supp : ∀ U : Link4D Nf → G, W_cut U ≠ 0 →
      ∀ p_f : Plaquette4D Nf,
        F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p_f) ≤ 2 * δ_f)
    (R : Finset (Site4D Nc)) :
    ∫ V : Link4D Nc → G,
        stepStapledRegionNonChartTail G F hNf a₀ W_cut r_w R V ∂(linkHaar4D G Nc) ≤
      (R.card : ℝ) * (4 * (haarBumpMass G F (r_w / 12))⁻¹ * Real.exp (-(a₀ * r_w ^ 2 / 40))) *
        ∫ U : Link4D Nf → G, W_cut U ∂(linkHaar4D G Nf) := by
  classical
  have hs := F.continuous_wilsonPlaq
  have hrw_chart : r_w ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F) :=
    hrw_le.trans (faithfulChartExtRadius_spec F).2.1
  let F_joint : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) → ℝ := fun p ↦
    stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (extendTreeOne p.2) p.1 *
      W_cut (extendTreeOne p.2)
  have hFj_cont : Continuous F_joint :=
    ((CovariantStapledBlockGauge4D.continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a₀).comp
      ((continuous_extendTreeOne_lcpp.comp continuous_snd).prodMk continuous_fst)).mul
      (hWcut_cont.comp (continuous_extendTreeOne_lcpp.comp continuous_snd))
  have hFj_nn : ∀ p, 0 ≤ F_joint p := fun ⟨V, W⟩ ↦
    mul_nonneg (CovariantStapledBlockGauge4D.stapledBlockKer_pos G hs a₀ (extendTreeOne W) V).le
      (hWcut_nn (extendTreeOne W))
  let S_R : Set ((Link4D Nc → G) × (NonTreeLink4D Nc Nf → G)) :=
    { p | ∃ x ∈ R, ¬ cellInChart F hNf r_w p.1 p.2 x }
  have hSR_closed : IsClosed S_R := by
    have heq : S_R = ⋃ x ∈ R,
        { p : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) |
          cellInChart F hNf r_w p.1 p.2 x }ᶜ := by
      ext ⟨V, W⟩; simp [S_R]
    rw [heq]
    exact (Finset.finite_toSet R).isClosed_biUnion fun x _ ↦
      (isOpen_joint_cellInChart_lcpp G F (Nf := Nf) hNf hrw_chart x).isClosed_compl
  have hSR_V : ∀ V : Link4D Nc → G,
      MeasurableSet { W : NonTreeLink4D Nc Nf → G | ∃ x ∈ R, ¬ cellInChart F hNf r_w V W x } :=
    fun V ↦ (hSR_closed.preimage (continuous_const.prodMk continuous_id)).measurableSet
  have hSx_V : ∀ (x : Site4D Nc) (V : Link4D Nc → G),
      MeasurableSet (multiCellNonChartRegion F hNf r_w {x} V) := fun x V ↦
    ((isClosed_joint_multiCellNonChart_lcpp G F (Nf := Nf) hNf hrw_chart {x}).preimage
      (continuous_const.prodMk continuous_id)).measurableSet
  have hpt_V : ∀ V : Link4D Nc → G,
      stepStapledRegionNonChartTail G F hNf a₀ W_cut r_w R V ≤
        ∑ x ∈ R, stepStapledMultiCellNonChartTail G F hNf a₀ W_cut r_w {x} V := fun V ↦ by
    have hV_int : Integrable (fun W : NonTreeLink4D Nc Nf → G ↦ F_joint (V, W))
        (nonTreeHaar4D G Nc Nf) :=
      (hFj_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    unfold stepStapledRegionNonChartTail stepStapledMultiCellNonChartTail
    rw [← MeasureTheory.integral_indicator (hSR_V V)]
    have hsum_eq : (∑ x ∈ R, ∫ W in multiCellNonChartRegion F hNf r_w {x} V, F_joint (V, W)
        ∂(nonTreeHaar4D G Nc Nf)) =
        ∫ W : NonTreeLink4D Nc Nf → G,
          ∑ x ∈ R, (multiCellNonChartRegion F hNf r_w {x} V).indicator (fun W ↦ F_joint (V, W)) W
            ∂(nonTreeHaar4D G Nc Nf) := by
      rw [MeasureTheory.integral_finsetSum R fun x _ ↦ hV_int.indicator (hSx_V x V)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      exact (MeasureTheory.integral_indicator (hSx_V x V)).symm
    rw [hsum_eq]
    refine MeasureTheory.integral_mono (hV_int.indicator (hSR_V V))
      (integrable_finsetSum R fun x _ ↦ hV_int.indicator (hSx_V x V)) fun W ↦ ?_
    by_cases hmem : ∃ x ∈ R, ¬ cellInChart F hNf r_w V W x
    · rcases hmem with ⟨x0, hx0, hnx0⟩
      have hWin : W ∈ { W : NonTreeLink4D Nc Nf → G |
          ∃ x ∈ R, ¬ cellInChart F hNf r_w V W x } := ⟨x0, hx0, hnx0⟩
      rw [Set.indicator_of_mem hWin]
      have hx0_in : W ∈ multiCellNonChartRegion F hNf r_w {x0} V := by
        intro y hy
        rw [Finset.mem_singleton.mp hy]
        exact hnx0
      calc F_joint (V, W)
          = (multiCellNonChartRegion F hNf r_w {x0} V).indicator (fun W ↦ F_joint (V, W)) W :=
            (Set.indicator_of_mem hx0_in (fun W ↦ F_joint (V, W))).symm
        _ ≤ ∑ x ∈ R, (multiCellNonChartRegion F hNf r_w {x} V).indicator
              (fun W ↦ F_joint (V, W)) W :=
            Finset.single_le_sum
              (f := fun x ↦ (multiCellNonChartRegion F hNf r_w {x} V).indicator
                (fun W ↦ F_joint (V, W)) W)
              (fun x _ ↦ Set.indicator_nonneg (fun W' _ ↦ hFj_nn (V, W')) W) hx0
    · have hWout : W ∉ { W : NonTreeLink4D Nc Nf → G |
          ∃ x ∈ R, ¬ cellInChart F hNf r_w V W x } := hmem
      rw [Set.indicator_of_notMem hWout]
      exact Finset.sum_nonneg fun x _ ↦ Set.indicator_nonneg (fun W' _ ↦ hFj_nn (V, W')) W
  have hint_R : Integrable (fun V : Link4D Nc → G ↦
      stepStapledRegionNonChartTail G F hNf a₀ W_cut r_w R V) (linkHaar4D G Nc) := by
    have heq : (fun V ↦ stepStapledRegionNonChartTail G F hNf a₀ W_cut r_w R V) =
        fun V ↦ ∫ W : NonTreeLink4D Nc Nf → G, S_R.indicator F_joint (V, W)
          ∂(nonTreeHaar4D G Nc Nf) := by
      funext V
      unfold stepStapledRegionNonChartTail
      rw [← MeasureTheory.integral_indicator (hSR_V V)]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
      dsimp only
      by_cases h : ∃ x ∈ R, ¬ cellInChart F hNf r_w V W x
      · have h1 : W ∈ { W : NonTreeLink4D Nc Nf → G |
            ∃ x ∈ R, ¬ cellInChart F hNf r_w V W x } := h
        have h2 : (V, W) ∈ S_R := h
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h1 : W ∉ { W : NonTreeLink4D Nc Nf → G |
            ∃ x ∈ R, ¬ cellInChart F hNf r_w V W x } := h
        have h2 : (V, W) ∉ S_R := h
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    rw [heq]
    exact ((hFj_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hSR_closed.measurableSet).integral_prod_left
  have hint_x : ∀ x : Site4D Nc, Integrable (fun V : Link4D Nc → G ↦
      stepStapledMultiCellNonChartTail G F hNf a₀ W_cut r_w {x} V) (linkHaar4D G Nc) := fun x ↦ by
    have hSx_j :=
      (isClosed_joint_multiCellNonChart_lcpp G F (Nf := Nf) hNf hrw_chart {x}).measurableSet
    have heq : (fun V ↦ stepStapledMultiCellNonChartTail G F hNf a₀ W_cut r_w {x} V) =
        fun V ↦ ∫ W : NonTreeLink4D Nc Nf → G,
          { p : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) |
            p.2 ∈ multiCellNonChartRegion F hNf r_w {x} p.1 }.indicator F_joint (V, W)
            ∂(nonTreeHaar4D G Nc Nf) := by
      funext V
      unfold stepStapledMultiCellNonChartTail
      rw [← MeasureTheory.integral_indicator (hSx_V x V)]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
      dsimp only
      by_cases h : W ∈ multiCellNonChartRegion F hNf r_w {x} V
      · have h2 : (V, W) ∈ { p : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) |
            p.2 ∈ multiCellNonChartRegion F hNf r_w {x} p.1 } := h
        rw [Set.indicator_of_mem h, Set.indicator_of_mem h2]
      · have h2 : (V, W) ∉ { p : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) |
            p.2 ∈ multiCellNonChartRegion F hNf r_w {x} p.1 } := h
        rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h2]
    rw [heq]
    exact ((hFj_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hSx_j).integral_prod_left
  have hmono := MeasureTheory.integral_mono hint_R
    (integrable_finsetSum R fun x _ ↦ hint_x x) hpt_V
  rw [MeasureTheory.integral_finsetSum R fun x _ ↦ hint_x x] at hmono
  calc ∫ V : Link4D Nc → G,
          stepStapledRegionNonChartTail G F hNf a₀ W_cut r_w R V ∂(linkHaar4D G Nc)
      ≤ ∑ x ∈ R, ∫ V : Link4D Nc → G,
          stepStapledMultiCellNonChartTail G F hNf a₀ W_cut r_w {x} V ∂(linkHaar4D G Nc) := hmono
    _ ≤ ∑ _x ∈ R,
          (4 * (haarBumpMass G F (r_w / 12))⁻¹ * Real.exp (-(a₀ * r_w ^ 2 / 40))) ^ 1 *
            ∫ U : Link4D Nf → G, W_cut U ∂(linkHaar4D G Nf) := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        simpa [Finset.card_singleton] using
          stepStapledMultiCellNonChartTail_l1_le G F hNf ha₀ hδ_f hrw_pos hrw_le hsep
            hWcut_cont hWcut_nn hWcut_gi hWcut_supp {x}
    _ = (R.card : ℝ) * (4 * (haarBumpMass G F (r_w / 12))⁻¹ * Real.exp (-(a₀ * r_w ^ 2 / 40))) *
          ∫ U : Link4D Nf → G, W_cut U ∂(linkHaar4D G Nf) := by
        rw [Finset.sum_const, nsmul_eq_mul, pow_one]; ring

private lemma integral_fin_pi_prod_meas_lcpp {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    ∀ (n : ℕ) (f : Fin n → X → ℝ),
      (∫ x : Fin n → X, (∏ i : Fin n, f i (x i)) ∂(Measure.pi fun _ : Fin n ↦ μ)) =
        ∏ i : Fin n, ∫ y : X, f i y ∂μ
  | 0, f => by simp
  | n + 1, f => by
    let e : (Fin (n + 1) → X) ≃ᵐ X × (Fin n → X) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) 0
    have hmp : MeasurePreserving e
        (Measure.pi fun _ : Fin (n + 1) ↦ μ)
        (μ.prod (Measure.pi fun _ : Fin n ↦ μ)) :=
      MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0
    rw [← hmp.symm.map_eq, e.symm.measurableEmbedding.integral_map]
    let gtail : (Fin n → X) → ℝ := fun g ↦ ∏ j : Fin n, f j.succ (g j)
    have hfun : (fun p : X × (Fin n → X) ↦ ∏ i : Fin (n + 1), f i (e.symm p i)) =
        fun p : X × (Fin n → X) ↦ (f 0 p.1) * gtail p.2 := by
      ext ⟨y, g⟩
      rw [Fin.prod_univ_succ]
      simp [e, gtail, MeasurableEquiv.piFinSuccAbove]
    rw [hfun, MeasureTheory.integral_prod_mul (μ := μ) (ν := Measure.pi fun _ : Fin n ↦ μ)
        (f 0) gtail,
      integral_fin_pi_prod_meas_lcpp μ n (fun j ↦ f j.succ)]
    exact (Fin.prod_univ_succ (fun i : Fin (n + 1) ↦ ∫ y : X, f i y ∂μ)).symm

private lemma integral_fintype_pi_prod_meas_lcpp {ι X : Type*} [Fintype ι]
    [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : ι → X → ℝ) :
    (∫ x : ι → X, (∏ i : ι, f i (x i)) ∂(Measure.pi fun _ : ι ↦ μ)) =
      ∏ i : ι, ∫ y : X, f i y ∂μ := by
  classical
  let σ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let me : (Fin (Fintype.card ι) → X) ≃ᵐ (ι → X) :=
    MeasurableEquiv.piCongrLeft (fun _ : ι ↦ X) σ.symm
  have hmp : MeasurePreserving me
      (Measure.pi fun _ : Fin (Fintype.card ι) ↦ μ)
      (Measure.pi fun _ : ι ↦ μ) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : ι ↦ μ) σ.symm
  rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
  have hrew : (fun g : Fin (Fintype.card ι) → X ↦ ∏ i : ι, f i (me g i)) =
      fun g : Fin (Fintype.card ι) → X ↦ ∏ k : Fin (Fintype.card ι), f (σ.symm k) (g k) := by
    ext g
    rw [← σ.symm.prod_comp]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    change f (σ.symm k) (Equiv.piCongrLeft (fun _ : ι ↦ X) σ.symm g (σ.symm k)) = _
    rw [Equiv.piCongrLeft_apply_apply]
  rw [hrew, integral_fin_pi_prod_meas_lcpp μ (Fintype.card ι) (fun k ↦ f (σ.symm k)),
    ← σ.symm.prod_comp]

private lemma exitLink_allTrue_notMem_treeLinkFinset_lcpp
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nc) (μ : Fin 4) :
    (blockSite4D (Nf := Nf) x (fun _ ↦ true), μ) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) := by
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
  unfold intraBlockTreeLink at ht
  have hsite : (blockSiteEquiv hNf) (t.coarse, treeParentParity t.parity.1) =
      (blockSiteEquiv hNf) (x, fun _ ↦ true) := congrArg Prod.fst ht
  have hax : lastTrueAxis t.parity.1 = μ := congrArg Prod.snd ht
  have hpair := (blockSiteEquiv hNf).injective hsite
  have hpar : treeParentParity t.parity.1 = fun _ ↦ true := congrArg Prod.snd hpair
  have hfalse : (fun _ : Fin 4 ↦ true) μ = false := by
    rw [← hpar, ← hax]
    simp [treeParentParity]
  exact Bool.false_ne_true hfalse.symm

/-- **`LCPP4b` (`volumeFree_cellNonChart_threshold_and_measure_countkill`):**
    Genuine measure-theoretic two-sided contrast (`§62.5`-grade, not arithmetic):
    1. **Volume-free local activity threshold:** for every `0 < r_w` and every `0 < ε`, there
       exists a torus-independent `a₀_min ≥ 0` such that every `a₀ ≥ a₀_min` yields
       `4 * (haarBumpMass G F (r_w / 12))⁻¹ * exp(-(a₀ * r_w ^ 2 / 40)) ≤ ε` simultaneously on
       every 4-torus `Nc`;
    2. **Measure-theoretic `COUNTKILL` theorem on `linkHaar4D`:** on the flat fine configuration
       `W = 1`, for every 4-torus `Nc, Nf` (`hNf`), every `a₀`, every `0 < r_w ≤ haarChartRadius`,
       and every single-link exterior kernel mass lower bound `0 ≤ c_out ≤ 1`,
       the global chart probability obeys
       `∫_{1 ∈ nonTreeChartRegion V} stapledBlockKer G F.wilsonPlaq a₀ 1 V ∂(linkHaar4D G Nc) ≤
       (1 - c_out) ^ (4 * |Site4D Nc|)` and the global non-chart probability obeys
       `1 - (1 - c_out) ^ (4 * |Site4D Nc|) ≤
       ∫_{1 ∉ nonTreeChartRegion V} stapledBlockKer G F.wilsonPlaq a₀ 1 V ∂(linkHaar4D G Nc)`
       (approaching `1` exponentially fast in `|Site4D Nc|` at any fixed `(a₀, r_w)` with
       `c_out > 0`). -/
theorem volumeFree_cellNonChart_threshold_and_measure_countkill
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {r_w ε : ℝ} (hrw_pos : 0 < r_w)
    (hrw_le : r_w ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F))
    (hε : 0 < ε) :
    (∃ a₀_min : ℝ, 0 ≤ a₀_min ∧ ∀ a₀ : ℝ, a₀_min ≤ a₀ →
      4 * (haarBumpMass G F (r_w / 12))⁻¹ * Real.exp (-(a₀ * r_w ^ 2 / 40)) ≤ ε) ∧
    (∀ {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
      (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a₀ c_out : ℝ),
      0 ≤ c_out → c_out ≤ 1 →
      (∀ ℓ : Link4D Nc, c_out ≤
        ∫ v in { v : G | faithfulOnto F v⁻¹ ∉
            expBall (faithfulRange F) (isClosed_faithfulRange F) r_w },
          stapledLinkKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (fun _ ↦ 1) ℓ v ∂(probHaar G)) →
      ∫ V in { V : Link4D Nc → G |
          (fun _ : NonTreeLink4D Nc Nf ↦ (1 : G)) ∈ nonTreeChartRegion F hNf r_w V },
        stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (fun _ ↦ 1) V ∂(linkHaar4D G Nc) ≤
        (1 - c_out) ^ (4 * Fintype.card (Site4D Nc)) ∧
      1 - (1 - c_out) ^ (4 * Fintype.card (Site4D Nc)) ≤
      ∫ V in { V : Link4D Nc → G |
          (fun _ : NonTreeLink4D Nc Nf ↦ (1 : G)) ∉ nonTreeChartRegion F hNf r_w V },
        stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (fun _ ↦ 1) V
          ∂(linkHaar4D G Nc)) := by
  have hs := F.continuous_wilsonPlaq
  constructor
  · have hm_pos : 0 < haarBumpMass G F (r_w / 12) := haarBumpMass_pos G F (by linarith)
    set M : ℝ := 4 * (haarBumpMass G F (r_w / 12))⁻¹
    have hM_pos : 0 < M := mul_pos (by norm_num) (inv_pos.mpr hm_pos)
    refine ⟨max 0 (40 / r_w ^ 2 * Real.log (M / ε)), le_max_left _ _, fun a₀ ha₀ ↦ ?_⟩
    have ha1 : 40 / r_w ^ 2 * Real.log (M / ε) ≤ a₀ := (le_max_right _ _).trans ha₀
    have hrw2 : 0 < r_w ^ 2 := sq_pos_of_pos hrw_pos
    have harg : Real.log (M / ε) ≤ a₀ * r_w ^ 2 / 40 := by
      have hmul := mul_le_mul_of_nonneg_right ha1 (by positivity : (0 : ℝ) ≤ r_w ^ 2 / 40)
      have hsimp : 40 / r_w ^ 2 * Real.log (M / ε) * (r_w ^ 2 / 40) = Real.log (M / ε) := by
        field_simp
      linarith
    have hexp : Real.exp (-(a₀ * r_w ^ 2 / 40)) ≤ ε / M := by
      have h1 : -(a₀ * r_w ^ 2 / 40) ≤ Real.log (ε / M) := by
        rw [Real.log_div hε.ne' hM_pos.ne', Real.log_div hM_pos.ne' hε.ne'] at *
        linarith
      calc Real.exp (-(a₀ * r_w ^ 2 / 40))
          ≤ Real.exp (Real.log (ε / M)) := Real.exp_le_exp.mpr h1
        _ = ε / M := Real.exp_log (div_pos hε hM_pos)
    calc M * Real.exp (-(a₀ * r_w ^ 2 / 40))
        ≤ M * (ε / M) := mul_le_mul_of_nonneg_left hexp hM_pos.le
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'
  · intro Nf Nc _ _ hNf a₀ c_out _hc_nn _hc_le1 hcout
    let H := faithfulRange F
    let hCl := isClosed_faithfulRange F
    let U_in : Set G := { v : G | faithfulOnto F v⁻¹ ∈ expBall H hCl r_w }
    have hUin_open : IsOpen U_in :=
      (isOpen_expBall H hCl hrw_le).preimage ((continuous_faithfulOnto F).comp continuous_inv)
    have hUin_meas : MeasurableSet U_in := hUin_open.measurableSet
    let S_in : Set (Link4D Nc → G) :=
      { V : Link4D Nc → G |
        (fun _ : NonTreeLink4D Nc Nf ↦ (1 : G)) ∈ nonTreeChartRegion F hNf r_w V }
    have hSin_open : IsOpen S_in := by
      have heq : S_in = ⋂ w : NonTreeLink4D Nc Nf,
          (fun V : Link4D Nc → G ↦ faithfulOnto F (coarseBlockBg hNf V w)⁻¹) ⁻¹'
            expBall H hCl r_w := by
        ext V
        simp [S_in, nonTreeChartRegion]
        rfl
      rw [heq]
      refine isOpen_iInter_of_finite fun w ↦ ?_
      exact (isOpen_expBall H hCl hrw_le).preimage
        ((continuous_faithfulOnto F).comp (continuous_coarseBlockBg_eval_lcpp hNf w).inv)
    have hSin_meas : MeasurableSet S_in := hSin_open.measurableSet
    let Pi_in : Set (Link4D Nc → G) := Set.univ.pi (fun _ : Link4D Nc ↦ U_in)
    have hPi_meas : MeasurableSet Pi_in := MeasurableSet.univ_pi fun _ ↦ hUin_meas
    have hsub : S_in ⊆ Pi_in := fun V hV ℓ _ ↦ by
      rcases ℓ with ⟨x, μ⟩
      let w : NonTreeLink4D Nc Nf :=
        ⟨(blockSite4D (Nf := Nf) x (fun _ ↦ true), μ),
          exitLink_allTrue_notMem_treeLinkFinset_lcpp hNf x μ⟩
      have hw := hV w
      have hbg : coarseBlockBg hNf V w = V (x, μ) := by
        unfold coarseBlockBg
        have hinv : (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) x (fun _ ↦ true)) =
            (x, fun _ ↦ true) := (blockSiteEquiv hNf).left_inv (x, fun _ ↦ true)
        simp [w, hinv]
      simpa [U_in, hbg] using hw
    have hkerV_cont : Continuous fun V : Link4D Nc → G ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (fun _ ↦ 1) V :=
      (CovariantStapledBlockGauge4D.continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a₀).comp
        (continuous_const.prodMk continuous_id)
    have hkerV_int : Integrable (fun V : Link4D Nc → G ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (fun _ ↦ 1) V) (linkHaar4D G Nc) :=
      integrable_continuous_linkHaar4D G hkerV_cont
    have hkerV_nn : ∀ V : Link4D Nc → G,
        0 ≤ stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (fun _ ↦ 1) V := fun V ↦
      (CovariantStapledBlockGauge4D.stapledBlockKer_pos G hs a₀ (fun _ ↦ 1) V).le
    have hSin_le_Pi :
        ∫ V in S_in, stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (fun _ ↦ 1) V
            ∂(linkHaar4D G Nc) ≤
        ∫ V in Pi_in, stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (fun _ ↦ 1) V
            ∂(linkHaar4D G Nc) := by
      rw [← MeasureTheory.integral_indicator hSin_meas,
        ← MeasureTheory.integral_indicator hPi_meas]
      refine MeasureTheory.integral_mono (hkerV_int.indicator hSin_meas)
        (hkerV_int.indicator hPi_meas) fun V ↦ ?_
      by_cases h : V ∈ S_in
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hsub h)]
      · rw [Set.indicator_of_notMem h]
        exact Set.indicator_nonneg (fun u _ ↦ hkerV_nn u) V
    have hPi_eq :
        ∫ V in Pi_in, stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (fun _ ↦ 1) V
            ∂(linkHaar4D G Nc) =
        ∏ ℓ : Link4D Nc,
          ∫ v in U_in, stapledLinkKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (fun _ ↦ 1) ℓ v
            ∂(probHaar G) := by
      rw [← MeasureTheory.integral_indicator hPi_meas]
      have hfac : ∀ V : Link4D Nc → G,
          Pi_in.indicator (fun V ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀
            (fun _ ↦ 1) V) V =
          ∏ ℓ : Link4D Nc,
            U_in.indicator (fun v ↦ stapledLinkKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀
              (fun _ ↦ 1) ℓ v) (V ℓ) := fun V ↦ by
        by_cases hV : V ∈ Pi_in
        · rw [Set.indicator_of_mem hV]
          unfold stapledBlockKer
          refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
          exact (Set.indicator_of_mem (hV ℓ (Set.mem_univ ℓ)) _).symm
        · rw [Set.indicator_of_notMem hV]
          have hex : ∃ ℓ : Link4D Nc, V ℓ ∉ U_in := by
            by_contra hall
            exact hV fun ℓ _ ↦ by by_contra hnot; exact hall ⟨ℓ, hnot⟩
          rcases hex with ⟨ℓ0, hℓ0⟩
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ ℓ0) (Set.indicator_of_notMem hℓ0 _)
      simp_rw [hfac]
      unfold linkHaar4D
      rw [integral_fintype_pi_prod_meas_lcpp (probHaar G)]
      refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
      exact MeasureTheory.integral_indicator hUin_meas
    have hlink_in_le : ∀ ℓ : Link4D Nc,
        0 ≤ ∫ v in U_in, stapledLinkKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (fun _ ↦ 1) ℓ v
            ∂(probHaar G) ∧
        ∫ v in U_in, stapledLinkKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (fun _ ↦ 1) ℓ v
            ∂(probHaar G) ≤ 1 - c_out := fun ℓ ↦ by
      have hker_c : Continuous fun v : G ↦
          stapledLinkKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (fun _ ↦ 1) ℓ v := by
        have hact_c : Continuous fun v : G ↦
            stapledLinkAct (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (fun _ ↦ 1) ℓ v := by
          simp_rw [stapledLinkAct_def]
          exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
            continuous_finsetSum _ fun σ _ ↦ hs.comp (continuous_const.mul continuous_id))
        unfold stapledLinkKer
        exact (Real.continuous_exp.comp hact_c).div_const _
      have hint_v := continuous_integrable_probHaar hker_c
      have hsplit : (∫ v in U_in,
            stapledLinkKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (fun _ ↦ 1) ℓ v ∂(probHaar G)) +
          (∫ v in U_inᶜ,
            stapledLinkKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (fun _ ↦ 1) ℓ v ∂(probHaar G)) =
          1 := by
        rw [MeasureTheory.integral_add_compl hUin_meas hint_v,
          CovariantStapledBlockGauge4D.integral_stapledLinkKer G hs a₀ (fun _ ↦ 1) ℓ]
      have hcout_ℓ : c_out ≤ ∫ v in U_inᶜ,
          stapledLinkKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (fun _ ↦ 1) ℓ v ∂(probHaar G) :=
        hcout ℓ
      exact ⟨MeasureTheory.integral_nonneg fun v ↦
        (CovariantStapledBlockGauge4D.stapledLinkKer_pos G hs a₀ (fun _ ↦ 1) ℓ v).le,
        by linarith⟩
    have hPi_le :
        ∫ V in Pi_in, stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (fun _ ↦ 1) V
            ∂(linkHaar4D G Nc) ≤
        (1 - c_out) ^ (4 * Fintype.card (Site4D Nc)) := by
      rw [hPi_eq]
      have hcard : Fintype.card (Link4D Nc) = 4 * Fintype.card (Site4D Nc) := by
        unfold Link4D
        rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
      calc (∏ ℓ : Link4D Nc,
              ∫ v in U_in, stapledLinkKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (fun _ ↦ 1) ℓ v
                ∂(probHaar G))
          ≤ ∏ _ℓ : Link4D Nc, (1 - c_out) :=
            prod_le_prod_real Finset.univ _ _ (fun ℓ _ ↦ (hlink_in_le ℓ).1)
              (fun ℓ _ ↦ (hlink_in_le ℓ).2)
        _ = (1 - c_out) ^ Fintype.card (Link4D Nc) := by
            rw [Finset.prod_const, Finset.card_univ]
        _ = (1 - c_out) ^ (4 * Fintype.card (Site4D Nc)) := by rw [hcard]
    have hin_bound :
        ∫ V in S_in, stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (fun _ ↦ 1) V
            ∂(linkHaar4D G Nc) ≤
        (1 - c_out) ^ (4 * Fintype.card (Site4D Nc)) := hSin_le_Pi.trans hPi_le
    have htot1 : ∫ V : Link4D Nc → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (fun _ ↦ 1) V
          ∂(linkHaar4D G Nc) = 1 := by
      have h0 := integral_finset_link_prod_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a₀
        (fun _ ↦ 1) (∅ : Finset (Link4D Nc)) (fun _ _ ↦ (1 : ℝ))
        (fun _ h ↦ absurd h (Finset.notMem_empty _))
      simpa using h0
    have hsplit_V : (∫ V in S_in,
          stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (fun _ ↦ 1) V
            ∂(linkHaar4D G Nc)) +
        (∫ V in S_inᶜ,
          stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (fun _ ↦ 1) V
            ∂(linkHaar4D G Nc)) = 1 := by
      rw [MeasureTheory.integral_add_compl hSin_meas hkerV_int, htot1]
    have hcompl : (∫ V in { V : Link4D Nc → G |
          (fun _ : NonTreeLink4D Nc Nf ↦ (1 : G)) ∉ nonTreeChartRegion F hNf r_w V },
        stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (fun _ ↦ 1) V
          ∂(linkHaar4D G Nc)) =
        ∫ V in S_inᶜ,
          stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (fun _ ↦ 1) V
            ∂(linkHaar4D G Nc) := rfl
    refine ⟨hin_bound, ?_⟩
    rw [hcompl]
    linarith

end LCPP4

end
end Aperanton.LocalCellPolymerPartitionAndVolumeFreeNonChart4D
