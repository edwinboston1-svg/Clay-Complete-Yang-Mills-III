/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpacetimeBulkUnwrappingAndCutCovCompactUNB4D

/-!
# Middle-Slab Collar-Depth Filtration, Two-Slice Markov Shielding, and Transfer-Contraction `(UNB)`
  (`Aperanton.MiddleSlabCutTransferDecayAndCompactBandUNB4D`, `MSCT1`–`MSCT4`)

Welds `SBUC1`–`SBUC2` (`Aperanton.SpacetimeBulkUnwrappingAndCutCovCompactUNB4D`) with the exact
1D slice-chain Markov structure on `cons4 (m + 1) (spaceSides m)` (`0` `ArcHierarchy` per `§9CU`,
`0` uniform-exterior `2T` collars per `§9CO`–`§9CQ`, `0` `boxFull4D` in `MSCT1`–`MSCT3`, and
side-after-ceiling `FCCP4a` quantifier order per `§9CE` & `§9CQ.1`):

1. **`MSCT1` (`collarIntLinkPred`, `instDecidableCollarIntLinkPred`, `innerCylOrTwoSlicePred`,
   `patchCollarIntLinks`, `condExpCollarDepth`, `condExpCollarDepth_zero_and_tower`,
   `condExpCollarDepth_twoSlice_markov_locality`):**
   - Constructs the nested depth-`r` interior link filtration `collarIntLinkPred Ms m r` and thermal
     Gibbs conditional projection `condExpCollarDepth G s β Ms m r` on `cons4 (m + 1) Ms`, proving
     **unconditionally** (`0` open hypotheses) that `r = 0` coincides identically with `condExpCut`
     and that for all `r₁ ≤ r₂`, the **pointwise martingale tower law**
     `condExpCollarDepth ... r₁ (condExpCollarDepth ... r₂ Φ) W = condExpCollarDepth ... r₁ Φ W`
     holds everywhere (`condExpCut (condExpCollarDepth ... r Φ) = condExpCut Φ`).
   - Factors `wilsonBoltzmann4D s β (selfEquiv G Ms m x) = outerSeamWeight * innerCylWeight` for
     `2 * r ≤ m` and proves **exact two-slice Markov shielding** (`0` open hypotheses): for any
     observable `Φ` supported on `innerCylOrTwoSlicePred Ms m r` — and in particular for
     `middleHalfSlabAvgPlaq G s m hm` at **every** depth `r ≤ m / 4 - 1` (`4 ≤ m`) —
     `condExpCollarDepth G s β (spaceSides m) m r Φ W` depends **solely** on the two spatial slices
     `(sliceAt (timeOf m ⟨r, _⟩) W, sliceAt (timeOf m ⟨m - r, _⟩) W)`, cancelling `(bS 0, bS m, bC)`
     and all outer links identically!
2. **`MSCT2` (`collarDepth_pythagorean_telescope_and_iterated_contraction`,
   `defectSlope_le_of_collarTransfer_contraction_and_exp_damping`):**
   - Proves **unconditionally** (`0` open hypotheses) `L²(ymExpect4D)` orthogonality, the exact
     Pythagorean variance telescope `ymVar4D(E_d Φ) = ymVar4D(condExpCut Φ) +
     ∑ r ∈ range d, ymVar4D(E_{r+1} Φ - E_r Φ)`, and iterated `L²` transfer contraction
     `ymVar4D(condExpCut Φ) ≤ ρ ^ d * ymVar4D(E_d Φ) ≤ ρ ^ d * ymVar4D Φ` under step
     contraction `ρ`.
   - Proves `ymVar4D(middleHalfSlabAvgPlaq) ≤ 36 * b ^ 2` unconditionally (`|s g| ≤ b`), the damped
     `{swapDefect4D ≤ 1 / 75}` slope bound `defectSlope s β (m + 1) ≤ 32 * (m + 1)^4 * (√ρ)^d *
     √(ymVar4D middleHalfSlabAvgPlaq) * √(ymVar4D swapInner)`, and at `8 ≤ m`, `d = m / 4 - 1`,
     `ρ = exp(-2 * γ)` (`0 < γ`), exact volume-annihilation `(m + 1)^8 * exp(-2 * γ * d) ≤
     (65536 * exp(2 * γ) / γ^4)^2` via `CWCS2a`.
3. **`MSCT3` (`unboundedCold_of_compact_ceiling_collarTransfer_prod`,
   `unboundedCold_and_grounded_of_compact_ceiling_twoSlice_transfer_gap`):**
   - Side-after-ceiling `FCCP4a` (`J_B` chosen **after** `0 < B` on
     `[lastColdOf G L₀ (2 ^ k * M), B] ∩ {swapDefect4D ≤ 1 / 75}`) `(UNB)` and
     `GroundedYangMills4D` (`U1`) welds (`0` susceptibility hypothesis needed on
     `middleHalfSlabAvgPlaq`, and polynomial `(2 ^ k * M)^8` growth of `ymVar4D(swapInner)` absorbed
     by `exp(-2 * γ_B * (m / 4 - 1))`).
4. **`MSCT4` (`su2_and_su3_collarDepth_markov_and_beta_zero_vanishing_checks`):**
   - Unconditional `Rule 15.6` `SU2Group` and `SUNGroup 3` (`SU3Group`) checks (`condExpCollarDepth`
     `= condExpCut` at `r = 0`, two-slice Markov shielding of `middleHalfSlabAvgPlaq`, and exact
     vanishing `ymVar4D ... 0 ... (condExpCut ... middleHalfSlabAvgPlaq) = 0` at `β = 0`, `5 ≤ m`).

## Attribution & Freshness (`W = 0` on classical tools)

Finite-dimensional `L²` martingale orthogonality, Markov conditional independence of nearest-slice
Gibbs chains, `CWCS2a` (`Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D`), `FCCP4a`
(`Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D`), and `SBUC1`–`SBUC2`
(`Aperanton.SpacetimeBulkUnwrappingAndCutCovCompactUNB4D`) are composed directly (`W = 0`).

## What this file does not prove (Law 51 Candor)

* Compact-ceiling thermal two-slice `L²` transfer contraction (`ρ_B k` or `exp(-2 * γ_B)` with
  `0 < γ_B`) and `ymVar4D(swapInner)` bounds on `[lastColdOf, B] ∩ {swapDefect4D ≤ 1 / 75}` remain
  explicit conditional hypotheses in `MSCT3`.
* `(UNB)` is not proved; `hcold_sc` is not proved; `hoffB` is not proved; `hseq` and `hmgf` are not
  proved; `CLAY_STATEMENT_4D` remains `OPEN`; and the 4D continuum Yang–Mills mass gap is not
  proved.
-/

set_option autoImplicit false

namespace Aperanton.MiddleSlabCutTransferDecayAndCompactBandUNB4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.UnboundedCold
open Aperanton.SliceInsertionTrace4D Aperanton.BondMoveDecimation4D
open Aperanton.LayerBlockSplit4D Aperanton.LocalShiftUnwrapping4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.Klitys Aperanton.DefectSlopeLocalShift4D
open Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D
open Aperanton.MidpointLocalShiftUnwrapping4D
open Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SpacetimeBulkUnwrappingAndCutCovCompactUNB4D

attribute [local instance 20000]
  Aperanton.LatticeGaugeModel4D.instCompactSpaceSU2Group
  Aperanton.LatticeGaugeModel4D.instMeasurableSpaceSU2Group
  Aperanton.LatticeGaugeModel4D.instBorelSpaceSU2Group

noncomputable section

/-!
## Section 1 (`MSCT1`): Nested Collar-Depth Filtration, Pointwise Martingale Tower, & Exact
Two-Slice Markov Shielding (`0` Open Hypotheses)
-/

/-- Strict interior links at depth `r` from both ends `0` and `m` of `cons4 (m + 1) Ms`:
    spatial slice links `bS x j` with `r < j.val ∧ j.val + r < m` and interior temporal links
    `bI x j` with `r ≤ j.val ∧ j.val + r < m` (`False` on cut links `bC`).
    At `r = 0`, this coincides identically with `cutIntLinkPred Ms m`. -/
def collarIntLinkPred (Ms : Fin 3 → ℕ) (m r : ℕ) (e : Link4D (cons4 (m + 1) Ms)) : Prop :=
  match (selfLinkEquiv Ms m).symm e with
  | Sum.inl (j, _) => r < j.val ∧ j.val + r < m
  | Sum.inr (Sum.inl (j, _)) => r ≤ j.val ∧ j.val + r < m
  | Sum.inr (Sum.inr _) => False

/-- Decidability of `collarIntLinkPred Ms m r`. -/
instance instDecidableCollarIntLinkPred (Ms : Fin 3 → ℕ) (m r : ℕ) :
    DecidablePred (collarIntLinkPred Ms m r) := by
  intro e
  unfold collarIntLinkPred
  cases (selfLinkEquiv Ms m).symm e with
  | inl _ => exact instDecidableAnd
  | inr q =>
    cases q with
    | inl _ => exact instDecidableAnd
    | inr _ => exact instDecidableFalse

/-- Closed inner-cylinder link predicate at depth `r`: links strictly inside `collarIntLinkPred`
    together with the two bounding spatial slices `j.val = r` and `j.val = m - r` (`2 * r ≤ m`). -/
def innerCylOrTwoSlicePred (Ms : Fin 3 → ℕ) (m r : ℕ) (e : Link4D (cons4 (m + 1) Ms)) : Prop :=
  match (selfLinkEquiv Ms m).symm e with
  | Sum.inl (j, _) => r ≤ j.val ∧ j.val + r ≤ m
  | Sum.inr (Sum.inl (j, _)) => r ≤ j.val ∧ j.val + r < m
  | Sum.inr (Sum.inr _) => False

/-- Patches depth-`r` interior links `u_in` onto the depth-`r` exterior collar of `W`. -/
def patchCollarIntLinks {G : Type*} (Ms : Fin 3 → ℕ) (m r : ℕ)
    (u_in : Subtype (collarIntLinkPred Ms m r) → G)
    (W : Link4D (cons4 (m + 1) Ms) → G) : Link4D (cons4 (m + 1) Ms) → G :=
  fun e ↦ if he : collarIntLinkPred Ms m r e then u_in ⟨e, he⟩ else W e

/-- Exact Gibbs conditional expectation on `cons4 (m + 1) Ms` integrating out all links in
    `collarIntLinkPred Ms m r` and conditioning on the depth-`r` exterior collar. -/
def condExpCollarDepth (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (m r : ℕ)
    (Φ : (Link4D (cons4 (m + 1) Ms) → G) → ℝ)
    (W : Link4D (cons4 (m + 1) Ms) → G) : ℝ :=
  (∫ u_in : Subtype (collarIntLinkPred Ms m r) → G,
      wilsonBoltzmann4D s β (patchCollarIntLinks Ms m r u_in W) *
        Φ (patchCollarIntLinks Ms m r u_in W)
      ∂(Measure.pi fun _ : Subtype (collarIntLinkPred Ms m r) ↦ probHaar G)) /
    (∫ u_in : Subtype (collarIntLinkPred Ms m r) → G,
      wilsonBoltzmann4D s β (patchCollarIntLinks Ms m r u_in W)
      ∂(Measure.pi fun _ : Subtype (collarIntLinkPred Ms m r) ↦ probHaar G))

private lemma msct_collar_zero_iff (Ms : Fin 3 → ℕ) (m : ℕ) (e : Link4D (cons4 (m + 1) Ms)) :
    collarIntLinkPred Ms m 0 e ↔ cutIntLinkPred Ms m e := by
  unfold collarIntLinkPred cutIntLinkPred
  cases h : (selfLinkEquiv Ms m).symm e with
  | inl p =>
    rcases p with ⟨j, _⟩
    have hj_lt : j.val < m + 1 := j.isLt
    constructor
    · rintro ⟨h0, hm⟩
      refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
      · rw [heq] at h0; exact Nat.lt_irrefl 0 h0
      · rw [heq, Fin.val_last] at hm; omega
    · rintro ⟨hne0, hnem⟩
      have hv0 : j.val ≠ 0 := fun hv ↦ hne0 (Fin.ext hv)
      have hvm : j.val ≠ m := fun hv ↦ hnem (Fin.ext (by rw [Fin.val_last]; exact hv))
      omega
  | inr q =>
    cases q with
    | inl p =>
      rcases p with ⟨j, _⟩
      have hj_lt : j.val < m := j.isLt
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨Nat.zero_le _, by omega⟩⟩
    | inr _ => exact Iff.rfl

private lemma msct_collar_antitone {Ms : Fin 3 → ℕ} {m r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    {e : Link4D (cons4 (m + 1) Ms)} (h2 : collarIntLinkPred Ms m r₂ e) :
    collarIntLinkPred Ms m r₁ e := by
  unfold collarIntLinkPred at h2 ⊢
  cases hsym : (selfLinkEquiv Ms m).symm e with
  | inl p => rw [hsym] at h2; exact ⟨by omega, by omega⟩
  | inr q =>
    cases q with
    | inl p => rw [hsym] at h2; exact ⟨by omega, by omega⟩
    | inr _ => rw [hsym] at h2; exact h2

private lemma msct_continuous_condExpCollarDepth
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (m r : ℕ)
    {Φ : (Link4D (cons4 (m + 1) Ms) → G) → ℝ} (hΦ : Continuous Φ) :
    Continuous (condExpCollarDepth G s β Ms m r Φ) := by
  have _ : NeZero (m + 1) := ⟨(Nat.succ_pos m).ne'⟩
  let μ_in : Measure (Subtype (collarIntLinkPred Ms m r) → G) :=
    Measure.pi fun _ ↦ probHaar G
  have _ : IsProbabilityMeasure μ_in := by dsimp only [μ_in]; infer_instance
  have hpatch : Continuous (fun p : (Link4D (cons4 (m + 1) Ms) → G) ×
      (Subtype (collarIntLinkPred Ms m r) → G) ↦ patchCollarIntLinks Ms m r p.2 p.1) := by
    refine continuous_pi fun e ↦ ?_
    unfold patchCollarIntLinks
    by_cases he : collarIntLinkPred Ms m r e
    · simp only [he, ↓reduceDIte]
      exact (continuous_apply (⟨e, he⟩ : Subtype (collarIntLinkPred Ms m r))).comp continuous_snd
    · simp only [he, ↓reduceDIte]
      exact (continuous_apply e).comp continuous_fst
  have hB : Continuous (fun p : (Link4D (cons4 (m + 1) Ms) → G) ×
      (Subtype (collarIntLinkPred Ms m r) → G) ↦
        wilsonBoltzmann4D s β (patchCollarIntLinks Ms m r p.2 p.1)) :=
    (continuous_wilsonBoltzmann4D G hs β).comp hpatch
  have hden := continuous_parametric_integral_of_continuous (μ := μ_in)
    (f := fun W u_in ↦ wilsonBoltzmann4D s β (patchCollarIntLinks Ms m r u_in W)) hB isCompact_univ
  simp only [Measure.restrict_univ] at hden
  have hnum := continuous_parametric_integral_of_continuous (μ := μ_in)
    (f := fun W u_in ↦ wilsonBoltzmann4D s β (patchCollarIntLinks Ms m r u_in W) *
      Φ (patchCollarIntLinks Ms m r u_in W))
    (hB.mul (hΦ.comp hpatch)) isCompact_univ
  simp only [Measure.restrict_univ] at hnum
  have hZ_pos : ∀ W : Link4D (cons4 (m + 1) Ms) → G,
      0 < ∫ u_in, wilsonBoltzmann4D s β (patchCollarIntLinks Ms m r u_in W) ∂μ_in := fun W ↦ by
    have hf_cont : Continuous
        (fun u_in ↦ wilsonBoltzmann4D s β (patchCollarIntLinks Ms m r u_in W)) :=
      (continuous_wilsonBoltzmann4D G hs β).comp (continuous_pi fun e ↦ by
        unfold patchCollarIntLinks
        by_cases he : collarIntLinkPred Ms m r e
        · simp only [he, ↓reduceDIte]; exact continuous_apply _
        · simp only [he, ↓reduceDIte]; exact continuous_const)
    obtain ⟨u₀, _, hu₀⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
    have hmono : (∫ _u, wilsonBoltzmann4D s β (patchCollarIntLinks Ms m r u₀ W) ∂μ_in) ≤
        ∫ u_in, wilsonBoltzmann4D s β (patchCollarIntLinks Ms m r u_in W) ∂μ_in :=
      integral_mono (integrable_const _)
        (hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun u ↦ hu₀ (Set.mem_univ u))
    rw [integral_const, probReal_univ, one_smul] at hmono
    exact lt_of_lt_of_le (wilsonBoltzmann4D_pos s β _) hmono
  exact hnum.div hden fun W ↦ (hZ_pos W).ne'

private lemma msct_condExpCollarDepth_congr_ext
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (m r : ℕ)
    (Φ : (Link4D (cons4 (m + 1) Ms) → G) → ℝ)
    {U₁ U₂ : Link4D (cons4 (m + 1) Ms) → G}
    (h_ext : ∀ e : Link4D (cons4 (m + 1) Ms), ¬ collarIntLinkPred Ms m r e → U₁ e = U₂ e) :
    condExpCollarDepth G s β Ms m r Φ U₁ = condExpCollarDepth G s β Ms m r Φ U₂ := by
  have hp : ∀ u_in : Subtype (collarIntLinkPred Ms m r) → G,
      patchCollarIntLinks Ms m r u_in U₁ = patchCollarIntLinks Ms m r u_in U₂ := by
    intro u_in; funext e
    by_cases he : collarIntLinkPred Ms m r e
    · simp only [patchCollarIntLinks, he, ↓reduceDIte]
    · simp only [patchCollarIntLinks, he, ↓reduceDIte, h_ext e he]
  unfold condExpCollarDepth
  simp_rw [hp]

private lemma msct_ymExpect4D_mul_condExpCollarDepth_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (m r : ℕ)
    {G_out Φ : (Link4D (cons4 (m + 1) Ms) → G) → ℝ}
    (hG_cont : Continuous G_out) (hΦ_cont : Continuous Φ)
    (hG_out : ∀ U₁ U₂ : Link4D (cons4 (m + 1) Ms) → G,
      (∀ e : Link4D (cons4 (m + 1) Ms), ¬ collarIntLinkPred Ms m r e → U₁ e = U₂ e) →
      G_out U₁ = G_out U₂) :
    ymExpect4D G s β (cons4 (m + 1) Ms) (fun U ↦ G_out U * Φ U) =
      ymExpect4D G s β (cons4 (m + 1) Ms)
        (fun U ↦ G_out U * condExpCollarDepth G s β Ms m r Φ U) := by
  have _ : NeZero (m + 1) := ⟨(Nat.succ_pos m).ne'⟩
  unfold ymExpect4D
  congr 1
  let P := collarIntLinkPred Ms m r
  let me := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : Link4D (cons4 (m + 1) Ms) ↦ G) P
  let μ_in : Measure (Subtype P → G) := Measure.pi fun _ ↦ probHaar G
  let μ_out : Measure ({e : Link4D (cons4 (m + 1) Ms) // ¬ P e} → G) :=
    Measure.pi fun _ ↦ probHaar G
  have _ : IsProbabilityMeasure μ_in := by dsimp only [μ_in]; infer_instance
  have _ : IsProbabilityMeasure μ_out := by dsimp only [μ_out]; infer_instance
  have hmp : MeasurePreserving me.symm (μ_in.prod μ_out)
      (linkHaar4D G (cons4 (m + 1) Ms)) :=
    (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Link4D (cons4 (m + 1) Ms) ↦ probHaar G) P).symm
  let liftOut : ({e : Link4D (cons4 (m + 1) Ms) // ¬ P e} → G) →
      (Link4D (cons4 (m + 1) Ms) → G) :=
    fun w_out ↦ me.symm (fun _ ↦ 1, w_out)
  have hme_patch : ∀ (u_in : Subtype P → G)
      (w_out : {e : Link4D (cons4 (m + 1) Ms) // ¬ P e} → G),
      me.symm (u_in, w_out) = patchCollarIntLinks Ms m r u_in (liftOut w_out) := by
    intro u_in w_out; funext e
    by_cases he : P e <;>
      simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
        patchCollarIntLinks, liftOut, P, he]
  have hsymm_cont : Continuous me.symm := by
    refine continuous_pi fun e ↦ ?_
    by_cases he : P e
    · have h1 : (fun p : (Subtype P → G) × ({e' // ¬ P e'} → G) ↦ me.symm p e) =
          fun p ↦ p.1 ⟨e, he⟩ := by
        funext p; simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
      rw [h1]; exact (continuous_apply (⟨e, he⟩ : Subtype P)).comp continuous_fst
    · have h2 : (fun p : (Subtype P → G) × ({e' // ¬ P e'} → G) ↦ me.symm p e) =
          fun p ↦ p.2 ⟨e, he⟩ := by
        funext p; simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
      rw [h2]; exact (continuous_apply (⟨e, he⟩ : {e' // ¬ P e'})).comp continuous_snd
  have hcond_cont := msct_continuous_condExpCollarDepth hs β Ms m r hΦ_cont
  have hB_cont := continuous_wilsonBoltzmann4D G (N := cons4 (m + 1) Ms) hs β
  rw [← hmp.map_eq, me.symm.measurableEmbedding.integral_map,
    me.symm.measurableEmbedding.integral_map]
  have hint_L : Integrable (fun p ↦ wilsonBoltzmann4D s β (me.symm p) *
      (G_out (me.symm p) * Φ (me.symm p))) (μ_in.prod μ_out) :=
    ((hB_cont.comp hsymm_cont).mul ((hG_cont.comp hsymm_cont).mul
      (hΦ_cont.comp hsymm_cont))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_R : Integrable (fun p ↦ wilsonBoltzmann4D s β (me.symm p) *
      (G_out (me.symm p) * condExpCollarDepth G s β Ms m r Φ (me.symm p))) (μ_in.prod μ_out) :=
    ((hB_cont.comp hsymm_cont).mul ((hG_cont.comp hsymm_cont).mul
      (hcond_cont.comp hsymm_cont))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_prod_symm _ hint_L, MeasureTheory.integral_prod_symm _ hint_R]
  refine integral_congr_ae (Eventually.of_forall fun w_out ↦ ?_)
  dsimp only
  have hG_indep : ∀ u_in : Subtype P → G,
      G_out (me.symm (u_in, w_out)) = G_out (liftOut w_out) :=
    fun u_in ↦ hG_out _ _ fun e he ↦ by rw [hme_patch]; simp [patchCollarIntLinks, he]
  have hC_indep : ∀ u_in : Subtype P → G,
      condExpCollarDepth G s β Ms m r Φ (me.symm (u_in, w_out)) =
        condExpCollarDepth G s β Ms m r Φ (liftOut w_out) :=
    fun u_in ↦ msct_condExpCollarDepth_congr_ext s β Ms m r Φ fun e he ↦ by
      rw [hme_patch]; simp [patchCollarIntLinks, he]
  have hlhs_pull : (∫ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
        (G_out (me.symm (u_in, w_out)) * Φ (me.symm (u_in, w_out))) ∂μ_in) =
      G_out (liftOut w_out) *
        ∫ u_in, wilsonBoltzmann4D s β (patchCollarIntLinks Ms m r u_in (liftOut w_out)) *
          Φ (patchCollarIntLinks Ms m r u_in (liftOut w_out)) ∂μ_in := by
    have hpt : ∀ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
          (G_out (me.symm (u_in, w_out)) * Φ (me.symm (u_in, w_out))) =
        G_out (liftOut w_out) *
          (wilsonBoltzmann4D s β (patchCollarIntLinks Ms m r u_in (liftOut w_out)) *
            Φ (patchCollarIntLinks Ms m r u_in (liftOut w_out))) := fun u_in ↦ by
      rw [hG_indep u_in, hme_patch u_in w_out]; ring
    simp_rw [hpt, integral_const_mul]
  have hZ_ne : (∫ u_in, wilsonBoltzmann4D s β (patchCollarIntLinks Ms m r u_in (liftOut w_out))
      ∂μ_in) ≠ 0 := by
    have hf_cont : Continuous (fun u_in ↦
        wilsonBoltzmann4D s β (patchCollarIntLinks Ms m r u_in (liftOut w_out))) :=
      hB_cont.comp (continuous_pi fun e ↦ by
        unfold patchCollarIntLinks
        by_cases he : collarIntLinkPred Ms m r e
        · simp only [he, ↓reduceDIte]; exact continuous_apply _
        · simp only [he, ↓reduceDIte]; exact continuous_const)
    obtain ⟨u₀, _, hu₀⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
    have hmono : (∫ _u, wilsonBoltzmann4D s β
          (patchCollarIntLinks Ms m r u₀ (liftOut w_out)) ∂μ_in) ≤
        ∫ u_in, wilsonBoltzmann4D s β
          (patchCollarIntLinks Ms m r u_in (liftOut w_out)) ∂μ_in :=
      integral_mono (integrable_const _)
        (hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun u ↦ hu₀ (Set.mem_univ u))
    rw [integral_const, probReal_univ, one_smul] at hmono
    exact (lt_of_lt_of_le (wilsonBoltzmann4D_pos s β _) hmono).ne'
  have hrhs_pull : (∫ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
        (G_out (me.symm (u_in, w_out)) *
          condExpCollarDepth G s β Ms m r Φ (me.symm (u_in, w_out))) ∂μ_in) =
      (G_out (liftOut w_out) * condExpCollarDepth G s β Ms m r Φ (liftOut w_out)) *
        ∫ u_in, wilsonBoltzmann4D s β (patchCollarIntLinks Ms m r u_in (liftOut w_out)) ∂μ_in := by
    have hpt : ∀ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
          (G_out (me.symm (u_in, w_out)) *
            condExpCollarDepth G s β Ms m r Φ (me.symm (u_in, w_out))) =
        (G_out (liftOut w_out) * condExpCollarDepth G s β Ms m r Φ (liftOut w_out)) *
          wilsonBoltzmann4D s β (patchCollarIntLinks Ms m r u_in (liftOut w_out)) := fun u_in ↦ by
      rw [hG_indep u_in, hC_indep u_in, hme_patch u_in w_out]; ring
    simp_rw [hpt, integral_const_mul]
  rw [hlhs_pull, hrhs_pull]
  unfold condExpCollarDepth
  rw [mul_assoc, div_mul_cancel₀ _ hZ_ne]

private lemma msct_eq_zero_of_ymExpect4D_sq_eq_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {D : (Link4D N → G) → ℝ} (hD : Continuous D)
    (h0 : ymExpect4D G s β N (fun U ↦ D U * D U) = 0) (U : Link4D N → G) : D U = 0 := by
  have _ : (linkHaar4D G N).IsOpenPosMeasure := by unfold linkHaar4D; infer_instance
  have hwB := continuous_wilsonBoltzmann4D G (N := N) hs β
  have hZ := wilsonPartition4D_pos G hs β N
  have hf_cont : Continuous (fun V : Link4D N → G ↦ wilsonBoltzmann4D s β V * (D V * D V)) :=
    hwB.mul (hD.mul hD)
  have hf_nn : 0 ≤ fun V : Link4D N → G ↦ wilsonBoltzmann4D s β V * (D V * D V) :=
    fun V ↦ mul_nonneg (wilsonBoltzmann4D_pos s β V).le (mul_self_nonneg (D V))
  have hf_int : Integrable
      (fun V : Link4D N → G ↦ wilsonBoltzmann4D s β V * (D V * D V)) (linkHaar4D G N) :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnum : ∫ V, wilsonBoltzmann4D s β V * (D V * D V) ∂(linkHaar4D G N) = 0 := by
    unfold ymExpect4D at h0
    rcases div_eq_zero_iff.mp h0 with h | h
    · exact h
    · exact absurd h hZ.ne'
  have hae := (integral_eq_zero_iff_of_nonneg hf_nn hf_int).mp hnum
  have hzero := (hf_cont.ae_eq_iff_eq (linkHaar4D G N) continuous_zero).mp hae
  have hU : wilsonBoltzmann4D s β U * (D U * D U) = 0 := congrFun hzero U
  rcases mul_eq_zero.mp hU with h | h
  · exact absurd h (wilsonBoltzmann4D_pos s β U).ne'
  · exact mul_self_eq_zero.mp h

/-- **`MSCT1a` (`condExpCollarDepth_zero_and_tower`).**
    **Unconditional Base Match (`r = 0`) & Pointwise Martingale Tower Law (`0` Open Hypotheses):**
    For every continuous `s`, `β : ℝ`, `Ms`, `m`, and continuous `Φ`:
    1. `Continuous (condExpCollarDepth G s β Ms m r Φ)`;
    2. At `r = 0`, `condExpCollarDepth G s β Ms m 0 Φ W = condExpCut G s β Ms m Φ W` for all `W`;
    3. For all `r₁ ≤ r₂`, `condExpCollarDepth G s β Ms m r₁
       (condExpCollarDepth G s β Ms m r₂ Φ) W = condExpCollarDepth G s β Ms m r₁ Φ W` for all `W`
       (in particular `condExpCut ... (condExpCollarDepth ... r Φ) W = condExpCut ... Φ W`). -/
theorem condExpCollarDepth_zero_and_tower
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (m : ℕ)
    {Φ : (Link4D (cons4 (m + 1) Ms) → G) → ℝ} (hΦ : Continuous Φ) :
    (∀ r : ℕ, Continuous (condExpCollarDepth G s β Ms m r Φ)) ∧
    (∀ W : Link4D (cons4 (m + 1) Ms) → G,
      condExpCollarDepth G s β Ms m 0 Φ W = condExpCut G s β Ms m Φ W) ∧
    (∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → ∀ W : Link4D (cons4 (m + 1) Ms) → G,
      condExpCollarDepth G s β Ms m r₁
        (condExpCollarDepth G s β Ms m r₂ Φ) W =
        condExpCollarDepth G s β Ms m r₁ Φ W) ∧
    (∀ (r : ℕ) (W : Link4D (cons4 (m + 1) Ms) → G),
      condExpCut G s β Ms m (condExpCollarDepth G s β Ms m r Φ) W =
        condExpCut G s β Ms m Φ W) := by
  have _ : NeZero (m + 1) := ⟨(Nat.succ_pos m).ne'⟩
  have hzero : ∀ {Ψ : (Link4D (cons4 (m + 1) Ms) → G) → ℝ} (W : Link4D (cons4 (m + 1) Ms) → G),
      condExpCollarDepth G s β Ms m 0 Ψ W = condExpCut G s β Ms m Ψ W := by
    intro Ψ W
    let eqv0 : Subtype (collarIntLinkPred Ms m 0) ≃ Subtype (cutIntLinkPred Ms m) :=
      Equiv.subtypeEquivRight (msct_collar_zero_iff Ms m)
    let peqv : (Subtype (collarIntLinkPred Ms m 0) → G) ≃ᵐ
        (Subtype (cutIntLinkPred Ms m) → G) :=
      MeasurableEquiv.piCongrLeft (fun _ : Subtype (cutIntLinkPred Ms m) ↦ G) eqv0
    have hmp0 : MeasurePreserving peqv
        (Measure.pi fun _ : Subtype (collarIntLinkPred Ms m 0) ↦ probHaar G)
        (Measure.pi fun _ : Subtype (cutIntLinkPred Ms m) ↦ probHaar G) :=
      MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : Subtype (cutIntLinkPred Ms m) ↦ probHaar G) eqv0
    have hp_eq : ∀ u : Subtype (collarIntLinkPred Ms m 0) → G,
        patchCutIntLinks Ms m (peqv u) W = patchCollarIntLinks Ms m 0 u W := by
      intro u; funext e
      by_cases hc : cutIntLinkPred Ms m e
      · have hc0 : collarIntLinkPred Ms m 0 e := (msct_collar_zero_iff Ms m e).mpr hc
        simp only [patchCutIntLinks, hc, patchCollarIntLinks, hc0, ↓reduceDIte]
        have happ : peqv u (eqv0 ⟨e, hc0⟩) = u ⟨e, hc0⟩ :=
          Equiv.piCongrLeft_apply_apply (fun _ : Subtype (cutIntLinkPred Ms m) ↦ G) eqv0 u ⟨e, hc0⟩
        exact happ
      · have hc0 : ¬ collarIntLinkPred Ms m 0 e :=
          fun h0 ↦ hc ((msct_collar_zero_iff Ms m e).mp h0)
        simp only [patchCutIntLinks, hc, patchCollarIntLinks, hc0, ↓reduceDIte]
    unfold condExpCut condExpCollarDepth
    rw [← hmp0.integral_comp'
        (fun v ↦ wilsonBoltzmann4D s β (patchCutIntLinks Ms m v W) *
          Ψ (patchCutIntLinks Ms m v W)),
      ← hmp0.integral_comp'
        (fun v ↦ wilsonBoltzmann4D s β (patchCutIntLinks Ms m v W))]
    congr 1 <;> (refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_); dsimp; rw [hp_eq u])
  have htower : ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → ∀ W : Link4D (cons4 (m + 1) Ms) → G,
      condExpCollarDepth G s β Ms m r₁
        (condExpCollarDepth G s β Ms m r₂ Φ) W =
        condExpCollarDepth G s β Ms m r₁ Φ W := by
    intro r₁ r₂ hr W
    have hC2_cont := msct_continuous_condExpCollarDepth hs β Ms m r₂ hΦ
    have hC12_cont := msct_continuous_condExpCollarDepth hs β Ms m r₁ hC2_cont
    have hC1_cont := msct_continuous_condExpCollarDepth hs β Ms m r₁ hΦ
    set D : (Link4D (cons4 (m + 1) Ms) → G) → ℝ :=
      fun U ↦ condExpCollarDepth G s β Ms m r₁
          (condExpCollarDepth G s β Ms m r₂ Φ) U -
        condExpCollarDepth G s β Ms m r₁ Φ U
    have hD_cont : Continuous D := hC12_cont.sub hC1_cont
    have hD_r1 : ∀ U₁ U₂ : Link4D (cons4 (m + 1) Ms) → G,
        (∀ e, ¬ collarIntLinkPred Ms m r₁ e → U₁ e = U₂ e) → D U₁ = D U₂ := by
      intro U₁ U₂ hext
      dsimp only [D]
      rw [msct_condExpCollarDepth_congr_ext s β Ms m r₁ _ hext,
        msct_condExpCollarDepth_congr_ext s β Ms m r₁ _ hext]
    have hD_r2 : ∀ U₁ U₂ : Link4D (cons4 (m + 1) Ms) → G,
        (∀ e, ¬ collarIntLinkPred Ms m r₂ e → U₁ e = U₂ e) → D U₁ = D U₂ :=
      fun U₁ U₂ hext2 ↦ hD_r1 U₁ U₂ fun e hnot1 ↦
        hext2 e (fun h2 ↦ hnot1 (msct_collar_antitone hr h2))
    have hE1 : ymExpect4D G s β (cons4 (m + 1) Ms)
        (fun U ↦ D U * condExpCollarDepth G s β Ms m r₁
          (condExpCollarDepth G s β Ms m r₂ Φ) U) =
        ymExpect4D G s β (cons4 (m + 1) Ms) (fun U ↦ D U * Φ U) := by
      rw [← msct_ymExpect4D_mul_condExpCollarDepth_eq hs β Ms m r₁ hD_cont hC2_cont hD_r1,
        ← msct_ymExpect4D_mul_condExpCollarDepth_eq hs β Ms m r₂ hD_cont hΦ hD_r2]
    have hE2 : ymExpect4D G s β (cons4 (m + 1) Ms)
        (fun U ↦ D U * condExpCollarDepth G s β Ms m r₁ Φ U) =
        ymExpect4D G s β (cons4 (m + 1) Ms) (fun U ↦ D U * Φ U) := by
      rw [← msct_ymExpect4D_mul_condExpCollarDepth_eq hs β Ms m r₁ hD_cont hΦ hD_r1]
    have hsq0 : ymExpect4D G s β (cons4 (m + 1) Ms) (fun U ↦ D U * D U) = 0 := by
      have hrew : (fun U ↦ D U * D U) =
          fun U ↦ D U * condExpCollarDepth G s β Ms m r₁
              (condExpCollarDepth G s β Ms m r₂ Φ) U -
            D U * condExpCollarDepth G s β Ms m r₁ Φ U := by
        funext U; dsimp only [D]; ring
      rw [hrew,
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β _
          (F := fun U ↦ D U * condExpCollarDepth G s β Ms m r₁
            (condExpCollarDepth G s β Ms m r₂ Φ) U)
          (F' := fun U ↦ D U * condExpCollarDepth G s β Ms m r₁ Φ U)
          (hD_cont.mul hC12_cont) (hD_cont.mul hC1_cont),
        hE1, hE2, sub_self]
    exact sub_eq_zero.mp (msct_eq_zero_of_ymExpect4D_sq_eq_zero hs β _ hD_cont hsq0 W)
  refine ⟨fun r ↦ msct_continuous_condExpCollarDepth hs β Ms m r hΦ,
    fun W ↦ hzero W, fun hr W ↦ htower hr W, fun r W ↦ ?_⟩
  rw [← hzero W, ← hzero W]
  exact htower (Nat.zero_le r) W

private lemma msct_patch_eq_on_innerCylOrTwoSlice
    {G : Type*} {Ms : Fin 3 → ℕ} {m r : ℕ} (hr2 : 2 * r ≤ m)
    {W₁ W₂ : Link4D (cons4 (m + 1) Ms) → G}
    (hs_lo : sliceAt (timeOf m ⟨r, by omega⟩) W₁ = sliceAt (timeOf m ⟨r, by omega⟩) W₂)
    (hs_hi : sliceAt (timeOf m ⟨m - r, by omega⟩) W₁ = sliceAt (timeOf m ⟨m - r, by omega⟩) W₂)
    (u_in : Subtype (collarIntLinkPred Ms m r) → G)
    {e : Link4D (cons4 (m + 1) Ms)} (he : innerCylOrTwoSlicePred Ms m r e) :
    patchCollarIntLinks Ms m r u_in W₁ e = patchCollarIntLinks Ms m r u_in W₂ e := by
  by_cases hcol : collarIntLinkPred Ms m r e
  · simp only [patchCollarIntLinks, hcol, ↓reduceDIte]
  · simp only [patchCollarIntLinks, hcol, ↓reduceDIte]
    unfold innerCylOrTwoSlicePred at he
    unfold collarIntLinkPred at hcol
    cases hsym : (selfLinkEquiv Ms m).symm e with
    | inl p =>
      rcases p with ⟨j, e3⟩
      rw [hsym] at he hcol
      have he_eq : e = selfLinkEquiv Ms m (Sum.inl (j, e3)) := by
        rw [← hsym, Equiv.apply_symm_apply]
      have hj_cases : j.val = r ∨ j.val = m - r := by omega
      rcases hj_cases with hjr | hjmr
      · have hj_eq : j = ⟨r, by omega⟩ := Fin.ext hjr
        rw [he_eq, hj_eq, selfLinkEquiv_slice]
        exact congrFun hs_lo e3
      · have hj_eq : j = ⟨m - r, by omega⟩ := Fin.ext hjmr
        rw [he_eq, hj_eq, selfLinkEquiv_slice]
        exact congrFun hs_hi e3
    | inr q =>
      cases q with
      | inl p =>
        rw [hsym] at he hcol
        exact absurd he hcol
      | inr _ =>
        rw [hsym] at he
        exact False.elim he

private lemma msct_sitePlaqSum_congr_innerCylOrTwoSlice
    {G : Type*} [Group G] (s : G → ℝ) {Ms : Fin 3 → ℕ} {m r : ℕ}
    (j₀ : Fin m) (hj_lo : r ≤ j₀.val) (hj_hi : j₀.val + 1 + r ≤ m)
    (y : Site3D Ms)
    {U₁ U₂ : Link4D (cons4 (m + 1) Ms) → G}
    (h_eq : ∀ e : Link4D (cons4 (m + 1) Ms), innerCylOrTwoSlicePred Ms m r e → U₁ e = U₂ e) :
    sitePlaqSum G s (consSite4D (timeOf m j₀.castSucc) y) U₁ =
      sitePlaqSum G s (consSite4D (timeOf m j₀.castSucc) y) U₂ := by
  have h_bI : ∀ z : Site3D Ms,
      U₁ (consSite4D (timeOf m j₀.castSucc) z, 0) =
        U₂ (consSite4D (timeOf m j₀.castSucc) z, 0) := by
    intro z
    refine h_eq (selfLinkEquiv Ms m (Sum.inr (Sum.inl (j₀, z)))) ?_
    unfold innerCylOrTwoSlicePred
    rw [Equiv.symm_apply_apply]
    exact ⟨hj_lo, by omega⟩
  have h_bS_lo : ∀ e3 : Link3D Ms,
      U₁ (consSite4D (timeOf m j₀.castSucc) e3.1, Fin.succ e3.2) =
        U₂ (consSite4D (timeOf m j₀.castSucc) e3.1, Fin.succ e3.2) := by
    intro e3
    refine h_eq (selfLinkEquiv Ms m (Sum.inl (j₀.castSucc, e3))) ?_
    unfold innerCylOrTwoSlicePred
    rw [Equiv.symm_apply_apply]
    dsimp only
    rw [Fin.val_castSucc]
    exact ⟨hj_lo, by omega⟩
  have h_bS_hi : ∀ e3 : Link3D Ms,
      U₁ (consSite4D (timeOf m j₀.succ) e3.1, Fin.succ e3.2) =
        U₂ (consSite4D (timeOf m j₀.succ) e3.1, Fin.succ e3.2) := by
    intro e3
    refine h_eq (selfLinkEquiv Ms m (Sum.inl (j₀.succ, e3))) ?_
    unfold innerCylOrTwoSlicePred
    rw [Equiv.symm_apply_apply]
    dsimp only
    rw [Fin.val_succ]
    exact ⟨by omega, hj_hi⟩
  have hb_lo : ∀ (z : Site3D Ms) (c : Fin 3),
      U₁ (consSite4D (timeOf m j₀.castSucc) z, Fin.succ c) =
        U₂ (consSite4D (timeOf m j₀.castSucc) z, Fin.succ c) := fun z c ↦ h_bS_lo (z, c)
  have hb_hi : ∀ (z : Site3D Ms) (c : Fin 3),
      U₁ (consSite4D (timeOf m j₀.succ) z, Fin.succ c) =
        U₂ (consSite4D (timeOf m j₀.succ) z, Fin.succ c) := fun z c ↦ h_bS_hi (z, c)
  unfold sitePlaqSum
  refine Finset.sum_congr rfl fun pq _ ↦ congrArg s ?_
  obtain ⟨s_eq, rfl⟩ := planeSplitEquiv.surjective pq
  rcases s_eq with a | ⟨⟨a, b⟩, hab⟩
  · have hpq : planeSplitEquiv (Sum.inl a) = ⟨(0, Fin.succ a), Fin.succ_pos a⟩ := rfl
    rw [hpq]
    dsimp only [plaquetteHolonomy4D]
    rw [shiftSite4D_cons_zero, shiftSite4D_cons_succ, timeOf_castSucc_add_one,
      h_bI y, hb_hi y a, h_bI (shiftSite3D y a), hb_lo y a]
  · have hpq : planeSplitEquiv (Sum.inr ⟨(a, b), hab⟩) =
        ⟨(Fin.succ a, Fin.succ b), Fin.succ_lt_succ_iff.mpr hab⟩ := rfl
    rw [hpq]
    dsimp only [plaquetteHolonomy4D]
    rw [shiftSite4D_cons_succ, shiftSite4D_cons_succ,
      hb_lo y a, hb_lo (shiftSite3D y a) b, hb_lo (shiftSite3D y b) a, hb_lo y b]

/-- **`MSCT1b` (`condExpCollarDepth_twoSlice_markov_locality`).**
    **Exact Two-Slice Markov Shielding (`0` Open Hypotheses):**
    1. Whenever `2 * r ≤ m` and `Φ` depends only on `innerCylOrTwoSlicePred Ms m r`, if `W₁` and
       `W₂` agree on the two spatial slices `sliceAt (timeOf m ⟨r, _⟩)` and
       `sliceAt (timeOf m ⟨m - r, _⟩)`, then
       `condExpCollarDepth G s β Ms m r Φ W₁ = condExpCollarDepth G s β Ms m r Φ W₂`
       (all outer links and `(bS 0, bS m, bC)` cancel identically between numerator and
       denominator).
    2. For every `4 ≤ m` (`hm : 0 < m`) and `r ≤ m / 4 - 1`, `2 * r ≤ m` holds and
       `condExpCollarDepth G s β (spaceSides m) m r (middleHalfSlabAvgPlaq G s m hm)` depends
       **exclusively** on `(sliceAt (timeOf m ⟨r, _⟩) W, sliceAt (timeOf m ⟨m - r, _⟩) W)`. -/
theorem condExpCollarDepth_twoSlice_markov_locality
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {m r : ℕ}
    (hr2 : 2 * r ≤ m) :
    (∀ {Φ : (Link4D (cons4 (m + 1) Ms) → G) → ℝ},
      (∀ U₁ U₂ : Link4D (cons4 (m + 1) Ms) → G,
        (∀ e : Link4D (cons4 (m + 1) Ms), innerCylOrTwoSlicePred Ms m r e → U₁ e = U₂ e) →
        Φ U₁ = Φ U₂) →
      ∀ {W₁ W₂ : Link4D (cons4 (m + 1) Ms) → G},
        sliceAt (timeOf m ⟨r, by omega⟩) W₁ = sliceAt (timeOf m ⟨r, by omega⟩) W₂ →
        sliceAt (timeOf m ⟨m - r, by omega⟩) W₁ = sliceAt (timeOf m ⟨m - r, by omega⟩) W₂ →
        condExpCollarDepth G s β Ms m r Φ W₁ = condExpCollarDepth G s β Ms m r Φ W₂) ∧
    (4 ≤ m → ∀ (hm : 0 < m), r ≤ m / 4 - 1 →
      ∀ {W₁ W₂ : Link4D (cons4 (m + 1) (spaceSides m)) → G},
        sliceAt (timeOf m ⟨r, by omega⟩) W₁ = sliceAt (timeOf m ⟨r, by omega⟩) W₂ →
        sliceAt (timeOf m ⟨m - r, by omega⟩) W₁ = sliceAt (timeOf m ⟨m - r, by omega⟩) W₂ →
        condExpCollarDepth G s β (spaceSides m) m r (middleHalfSlabAvgPlaq G s m hm) W₁ =
          condExpCollarDepth G s β (spaceSides m) m r (middleHalfSlabAvgPlaq G s m hm) W₂) := by
  have hmarkov : ∀ {Ms' : Fin 3 → ℕ} [∀ a, NeZero (Ms' a)]
      {Φ : (Link4D (cons4 (m + 1) Ms') → G) → ℝ},
      (∀ U₁ U₂ : Link4D (cons4 (m + 1) Ms') → G,
        (∀ e : Link4D (cons4 (m + 1) Ms'), innerCylOrTwoSlicePred Ms' m r e → U₁ e = U₂ e) →
        Φ U₁ = Φ U₂) →
      ∀ {W₁ W₂ : Link4D (cons4 (m + 1) Ms') → G},
        sliceAt (timeOf m ⟨r, by omega⟩) W₁ = sliceAt (timeOf m ⟨r, by omega⟩) W₂ →
        sliceAt (timeOf m ⟨m - r, by omega⟩) W₁ = sliceAt (timeOf m ⟨m - r, by omega⟩) W₂ →
        condExpCollarDepth G s β Ms' m r Φ W₁ = condExpCollarDepth G s β Ms' m r Φ W₂ := by
    intro Ms' _ Φ hΦ_loc W₁ W₂ hs_lo hs_hi
    let Pt : Fin m → Prop := fun j ↦ r ≤ j.val ∧ j.val + r < m
    let Ps : Fin (m + 1) → Prop := fun j ↦ r < j.val ∧ j.val + r < m
    let _ : DecidablePred Pt := fun _ ↦ instDecidableAnd
    let _ : DecidablePred Ps := fun _ ↦ instDecidableAnd
    let innerW : Block G Ms' m → ℝ := fun x ↦
      (∏ j ∈ Finset.univ.filter Pt,
        tempW G (wilsonP s β) (bI x j) (bS x j.castSucc) (bS x j.succ)) *
        (∏ j ∈ Finset.univ.filter Ps, spatW G (wilsonP s β) (bS x j))
    let outerW : Block G Ms' m → ℝ := fun x ↦
      (∏ j ∈ Finset.univ.filter (fun j ↦ ¬ Pt j),
        tempW G (wilsonP s β) (bI x j) (bS x j.castSucc) (bS x j.succ)) *
      (∏ j ∈ Finset.univ.filter (fun j ↦ ¬ Ps j), spatW G (wilsonP s β) (bS x j)) *
      kSelf (wilsonP s β) x
    have hfact : ∀ W : Link4D (cons4 (m + 1) Ms') → G,
        ∀ u_in : Subtype (collarIntLinkPred Ms' m r) → G,
        wilsonBoltzmann4D s β (patchCollarIntLinks Ms' m r u_in W) =
          outerW ((selfEquiv G Ms' m).symm W) *
            innerW ((selfEquiv G Ms' m).symm (patchCollarIntLinks Ms' m r u_in W)) := by
      intro W u_in
      set U := patchCollarIntLinks Ms' m r u_in W
      set xU := (selfEquiv G Ms' m).symm U
      set xW := (selfEquiv G Ms' m).symm W
      have hU_eq : U = selfEquiv G Ms' m xU := (MeasurableEquiv.apply_symm_apply _ U).symm
      rw [hU_eq, wilsonBoltzmann4D_selfBlock s β Ms' m xU]
      unfold halfW
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ Pt,
        ← Finset.prod_filter_mul_prod_filter_not Finset.univ Ps]
      have hnot_bS : ∀ (j : Fin (m + 1)), ¬ Ps j → bS xU j = bS xW j := by
        intro j hj; funext e3
        change (selfEquiv G Ms' m).symm U (Sum.inl (j, e3)) =
          (selfEquiv G Ms' m).symm W (Sum.inl (j, e3))
        rw [selfEquiv_symm_apply, selfEquiv_symm_apply]
        have hnot : ¬ collarIntLinkPred Ms' m r (selfLinkEquiv Ms' m (Sum.inl (j, e3))) := by
          unfold collarIntLinkPred; rw [Equiv.symm_apply_apply]; exact hj
        simp only [U, patchCollarIntLinks, hnot, ↓reduceDIte]
      have hnot_bI : ∀ (j : Fin m), ¬ Pt j → bI xU j = bI xW j := by
        intro j hj; funext y
        change (selfEquiv G Ms' m).symm U (Sum.inr (Sum.inl (j, y))) =
          (selfEquiv G Ms' m).symm W (Sum.inr (Sum.inl (j, y)))
        rw [selfEquiv_symm_apply, selfEquiv_symm_apply]
        have hnot : ¬ collarIntLinkPred Ms' m r
            (selfLinkEquiv Ms' m (Sum.inr (Sum.inl (j, y)))) := by
          unfold collarIntLinkPred; rw [Equiv.symm_apply_apply]; exact hj
        simp only [U, patchCollarIntLinks, hnot, ↓reduceDIte]
      have hnot_bC : bC xU = bC xW := by
        funext y
        change (selfEquiv G Ms' m).symm U (Sum.inr (Sum.inr y)) =
          (selfEquiv G Ms' m).symm W (Sum.inr (Sum.inr y))
        rw [selfEquiv_symm_apply, selfEquiv_symm_apply]
        have hnot : ¬ collarIntLinkPred Ms' m r (selfLinkEquiv Ms' m (Sum.inr (Sum.inr y))) := by
          unfold collarIntLinkPred; rw [Equiv.symm_apply_apply]; exact id
        simp only [U, patchCollarIntLinks, hnot, ↓reduceDIte]
      have hT_out : (∏ j ∈ Finset.univ.filter (fun j ↦ ¬ Pt j),
          tempW G (wilsonP s β) (bI xU j) (bS xU j.castSucc) (bS xU j.succ)) =
          ∏ j ∈ Finset.univ.filter (fun j ↦ ¬ Pt j),
            tempW G (wilsonP s β) (bI xW j) (bS xW j.castSucc) (bS xW j.succ) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hnot_Pt : ¬ (r ≤ j.val ∧ j.val + r < m) := (Finset.mem_filter.mp hj).2
        have hcs : ¬ Ps j.castSucc := by dsimp [Ps]; omega
        have hsc : ¬ Ps j.succ := by dsimp [Ps]; omega
        rw [hnot_bI j hnot_Pt, hnot_bS j.castSucc hcs, hnot_bS j.succ hsc]
      have hS_out : (∏ j ∈ Finset.univ.filter (fun j ↦ ¬ Ps j), spatW G (wilsonP s β) (bS xU j)) =
          ∏ j ∈ Finset.univ.filter (fun j ↦ ¬ Ps j), spatW G (wilsonP s β) (bS xW j) :=
        Finset.prod_congr rfl fun j hj ↦ by rw [hnot_bS j (Finset.mem_filter.mp hj).2]
      have hk_out : kSelf (wilsonP s β) xU = kSelf (wilsonP s β) xW := by
        unfold kSelf
        have h0 : ¬ Ps 0 := by dsimp [Ps]; omega
        have hlast : ¬ Ps (Fin.last m) := by dsimp [Ps]; omega
        rw [hnot_bC, hnot_bS (Fin.last m) hlast, hnot_bS 0 h0]
      rw [hT_out, hS_out, hk_out]
      dsimp only [outerW, innerW]
      ring
    have hout_pos : ∀ W : Link4D (cons4 (m + 1) Ms') → G,
        0 < outerW ((selfEquiv G Ms' m).symm W) := by
      intro W
      dsimp only [outerW]
      refine mul_pos (mul_pos ?_ ?_) (kSelf_wilsonP_pos s β _)
      · refine Finset.prod_pos fun j _ ↦ ?_
        unfold tempW; exact Finset.prod_pos fun _ _ ↦ Real.exp_pos _
      · refine Finset.prod_pos fun j _ ↦ ?_
        unfold spatW; exact Finset.prod_pos fun _ _ ↦ Real.exp_pos _
    have hcancel : ∀ W : Link4D (cons4 (m + 1) Ms') → G,
        condExpCollarDepth G s β Ms' m r Φ W =
          (∫ u_in : Subtype (collarIntLinkPred Ms' m r) → G,
              innerW ((selfEquiv G Ms' m).symm (patchCollarIntLinks Ms' m r u_in W)) *
                Φ (patchCollarIntLinks Ms' m r u_in W)
              ∂(Measure.pi fun _ ↦ probHaar G)) /
            (∫ u_in : Subtype (collarIntLinkPred Ms' m r) → G,
              innerW ((selfEquiv G Ms' m).symm (patchCollarIntLinks Ms' m r u_in W))
              ∂(Measure.pi fun _ ↦ probHaar G)) := by
      intro W
      unfold condExpCollarDepth
      have hnum_eq : (fun u_in : Subtype (collarIntLinkPred Ms' m r) → G ↦
          wilsonBoltzmann4D s β (patchCollarIntLinks Ms' m r u_in W) *
            Φ (patchCollarIntLinks Ms' m r u_in W)) =
          fun u_in ↦ outerW ((selfEquiv G Ms' m).symm W) *
            (innerW ((selfEquiv G Ms' m).symm (patchCollarIntLinks Ms' m r u_in W)) *
              Φ (patchCollarIntLinks Ms' m r u_in W)) := by
        funext u_in; rw [hfact W u_in, mul_assoc]
      have hden_eq : (fun u_in : Subtype (collarIntLinkPred Ms' m r) → G ↦
          wilsonBoltzmann4D s β (patchCollarIntLinks Ms' m r u_in W)) =
          fun u_in ↦ outerW ((selfEquiv G Ms' m).symm W) *
            innerW ((selfEquiv G Ms' m).symm (patchCollarIntLinks Ms' m r u_in W)) :=
        funext (hfact W)
      rw [hnum_eq, hden_eq, integral_const_mul, integral_const_mul]
      exact mul_div_mul_left _ _ (hout_pos W).ne'
    rw [hcancel W₁, hcancel W₂]
    have hin_eq : ∀ u_in : Subtype (collarIntLinkPred Ms' m r) → G,
        innerW ((selfEquiv G Ms' m).symm (patchCollarIntLinks Ms' m r u_in W₁)) =
          innerW ((selfEquiv G Ms' m).symm (patchCollarIntLinks Ms' m r u_in W₂)) := by
      intro u_in
      have hp := fun {e} (he : innerCylOrTwoSlicePred Ms' m r e) ↦
        msct_patch_eq_on_innerCylOrTwoSlice hr2 hs_lo hs_hi u_in he
      dsimp only [innerW]
      congr 1
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        obtain ⟨hlo_j, hhi_j⟩ := (Finset.mem_filter.mp hj).2
        have hbI_eq : bI ((selfEquiv G Ms' m).symm (patchCollarIntLinks Ms' m r u_in W₁)) j =
            bI ((selfEquiv G Ms' m).symm (patchCollarIntLinks Ms' m r u_in W₂)) j := by
          funext y
          change (selfEquiv G Ms' m).symm _ (Sum.inr (Sum.inl (j, y))) =
            (selfEquiv G Ms' m).symm _ (Sum.inr (Sum.inl (j, y)))
          rw [selfEquiv_symm_apply, selfEquiv_symm_apply]
          refine hp ?_
          unfold innerCylOrTwoSlicePred; rw [Equiv.symm_apply_apply]; exact ⟨hlo_j, hhi_j⟩
        have hbS1_eq : bS ((selfEquiv G Ms' m).symm (patchCollarIntLinks Ms' m r u_in W₁))
            j.castSucc =
            bS ((selfEquiv G Ms' m).symm (patchCollarIntLinks Ms' m r u_in W₂)) j.castSucc := by
          funext e3
          change (selfEquiv G Ms' m).symm _ (Sum.inl (j.castSucc, e3)) =
            (selfEquiv G Ms' m).symm _ (Sum.inl (j.castSucc, e3))
          rw [selfEquiv_symm_apply, selfEquiv_symm_apply]
          refine hp ?_
          unfold innerCylOrTwoSlicePred
          rw [Equiv.symm_apply_apply]
          dsimp only
          rw [Fin.val_castSucc]
          exact ⟨hlo_j, by omega⟩
        have hbS2_eq : bS ((selfEquiv G Ms' m).symm (patchCollarIntLinks Ms' m r u_in W₁)) j.succ =
            bS ((selfEquiv G Ms' m).symm (patchCollarIntLinks Ms' m r u_in W₂)) j.succ := by
          funext e3
          change (selfEquiv G Ms' m).symm _ (Sum.inl (j.succ, e3)) =
            (selfEquiv G Ms' m).symm _ (Sum.inl (j.succ, e3))
          rw [selfEquiv_symm_apply, selfEquiv_symm_apply]
          refine hp ?_
          unfold innerCylOrTwoSlicePred
          rw [Equiv.symm_apply_apply]
          dsimp only
          rw [Fin.val_succ]
          exact ⟨by omega, by omega⟩
        rw [hbI_eq, hbS1_eq, hbS2_eq]
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        obtain ⟨hlo_j, hhi_j⟩ := (Finset.mem_filter.mp hj).2
        have hbS_eq : bS ((selfEquiv G Ms' m).symm (patchCollarIntLinks Ms' m r u_in W₁)) j =
            bS ((selfEquiv G Ms' m).symm (patchCollarIntLinks Ms' m r u_in W₂)) j := by
          funext e3
          change (selfEquiv G Ms' m).symm _ (Sum.inl (j, e3)) =
            (selfEquiv G Ms' m).symm _ (Sum.inl (j, e3))
          rw [selfEquiv_symm_apply, selfEquiv_symm_apply]
          refine hp ?_
          unfold innerCylOrTwoSlicePred
          rw [Equiv.symm_apply_apply]
          dsimp only
          exact ⟨by omega, by omega⟩
        rw [hbS_eq]
    have hΦ_eq : ∀ u_in : Subtype (collarIntLinkPred Ms' m r) → G,
        Φ (patchCollarIntLinks Ms' m r u_in W₁) = Φ (patchCollarIntLinks Ms' m r u_in W₂) :=
      fun u_in ↦ hΦ_loc _ _ fun _ he ↦ msct_patch_eq_on_innerCylOrTwoSlice hr2 hs_lo hs_hi u_in he
    congr 1
    · exact integral_congr_ae (Eventually.of_forall fun u_in ↦ by
        dsimp only; rw [hin_eq u_in, hΦ_eq u_in])
    · exact integral_congr_ae (Eventually.of_forall hin_eq)
  refine ⟨fun {_} hΦ_loc {_ _} hs_lo hs_hi ↦ hmarkov hΦ_loc hs_lo hs_hi,
    fun hm4 hm hr_mid {_ _} hs_lo hs_hi ↦ hmarkov (fun U₁ U₂ h_eq ↦ ?_) hs_lo hs_hi⟩
  unfold middleHalfSlabAvgPlaq
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  obtain ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hj).2
  exact msct_sitePlaqSum_congr_innerCylOrTwoSlice s j (by omega) (by omega) y h_eq

/-!
## Section 2 (`MSCT2`): Exact Pythagorean Variance Telescope, Iterated `L²` Slice-Transfer
Contraction `ρ ^ d`, & Exponentially Damped Sublevel Slope (`0` Open Hypotheses)
-/

private lemma msct_ymVar4D_nonneg
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {F : (Link4D N → G) → ℝ} (hF : Continuous F) :
    ymVar4D G s β N F = ymExpect4D G s β N (fun U ↦ (F U - ymExpect4D G s β N F) ^ 2) ∧
      0 ≤ ymVar4D G s β N F := by
  set mF := ymExpect4D G s β N F
  have hexp : (fun U : Link4D N → G ↦ (F U - mF) ^ 2) =
      fun U ↦ (F U * F U + (-2 * mF) * F U) + mF * mF := by
    funext U; ring
  have hvar : ymExpect4D G s β N (fun U ↦ (F U - mF) ^ 2) = ymVar4D G s β N F := by
    have hc1 : Continuous (fun U : Link4D N → G ↦ F U * F U + (-2 * mF) * F U) :=
      (hF.mul hF).add (continuous_const.mul hF)
    rw [hexp,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N
        (F := fun U ↦ F U * F U + (-2 * mF) * F U) (F' := fun _ ↦ mF * mF)
        hc1 continuous_const,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N
        (F := fun U ↦ F U * F U) (F' := fun U ↦ (-2 * mF) * F U)
        (hF.mul hF) (continuous_const.mul hF),
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (-2 * mF) _,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N (mF * mF)]
    unfold ymVar4D ymCov4D mF
    ring
  have hnn : 0 ≤ ymExpect4D G s β N (fun U ↦ (F U - mF) ^ 2) :=
    div_nonneg (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      (wilsonPartition4D_pos G hs β N).le
  exact ⟨hvar.symm, by rw [← hvar]; exact hnn⟩

/-- **`MSCT2a` (`collarDepth_pythagorean_telescope_and_iterated_contraction`).**
    **Exact `L²(ymExpect4D)` Orthogonality, Pythagorean Variance Telescope, & Multi-Step
    Slice-Transfer Contraction (`0` Open Hypotheses):**
    For every continuous `s`, `β : ℝ`, `Ms`, `m`, and continuous `Φ`:
    1. `ymExpect4D (condExpCollarDepth ... r Φ) = ymExpect4D Φ` and
       `0 ≤ ymVar4D (condExpCollarDepth ... r Φ) ≤ ymVar4D Φ`;
    2. For `r₁ ≤ r₂`, `ymCov4D (E_{r₁} Φ) (E_{r₂} Φ - E_{r₁} Φ) = 0` and
       `ymVar4D (E_{r₂} Φ) = ymVar4D (E_{r₁} Φ) + ymVar4D (E_{r₂} Φ - E_{r₁} Φ)`;
    3. Exact telescope (`d : ℕ`): `ymVar4D (E_d Φ) = ymVar4D (condExpCut Φ) +
       ∑ r ∈ Finset.range d, ymVar4D (E_{r + 1} Φ - E_r Φ)`;
    4. Multi-step `L²` contraction: if `0 ≤ ρ` and
       `∀ r < d, ymVar4D (E_r Φ) ≤ ρ * ymVar4D (E_{r + 1} Φ)`, then
       `ymVar4D (condExpCut Φ) ≤ ρ ^ d * ymVar4D (E_d Φ)` and
       `ymVar4D (condExpCut Φ) ≤ ρ ^ d * ymVar4D Φ`. -/
theorem collarDepth_pythagorean_telescope_and_iterated_contraction
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (m : ℕ)
    {Φ : (Link4D (cons4 (m + 1) Ms) → G) → ℝ} (hΦ : Continuous Φ) :
    (∀ r : ℕ,
      ymExpect4D G s β (cons4 (m + 1) Ms) (condExpCollarDepth G s β Ms m r Φ) =
        ymExpect4D G s β (cons4 (m + 1) Ms) Φ ∧
      0 ≤ ymVar4D G s β (cons4 (m + 1) Ms) (condExpCollarDepth G s β Ms m r Φ) ∧
      ymVar4D G s β (cons4 (m + 1) Ms) (condExpCollarDepth G s β Ms m r Φ) ≤
        ymVar4D G s β (cons4 (m + 1) Ms) Φ) ∧
    (∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ →
      ymCov4D G s β (cons4 (m + 1) Ms)
          (condExpCollarDepth G s β Ms m r₁ Φ)
          (fun U ↦ condExpCollarDepth G s β Ms m r₂ Φ U -
            condExpCollarDepth G s β Ms m r₁ Φ U) = 0 ∧
      ymVar4D G s β (cons4 (m + 1) Ms) (condExpCollarDepth G s β Ms m r₂ Φ) =
        ymVar4D G s β (cons4 (m + 1) Ms) (condExpCollarDepth G s β Ms m r₁ Φ) +
          ymVar4D G s β (cons4 (m + 1) Ms)
            (fun U ↦ condExpCollarDepth G s β Ms m r₂ Φ U -
              condExpCollarDepth G s β Ms m r₁ Φ U)) ∧
    (∀ d : ℕ,
      ymVar4D G s β (cons4 (m + 1) Ms) (condExpCollarDepth G s β Ms m d Φ) =
        ymVar4D G s β (cons4 (m + 1) Ms) (condExpCut G s β Ms m Φ) +
          ∑ r ∈ Finset.range d,
            ymVar4D G s β (cons4 (m + 1) Ms)
              (fun U ↦ condExpCollarDepth G s β Ms m (r + 1) Φ U -
                condExpCollarDepth G s β Ms m r Φ U)) ∧
    (∀ (d : ℕ) {ρ : ℝ}, 0 ≤ ρ →
      (∀ r : ℕ, r < d →
        ymVar4D G s β (cons4 (m + 1) Ms) (condExpCollarDepth G s β Ms m r Φ) ≤
          ρ * ymVar4D G s β (cons4 (m + 1) Ms) (condExpCollarDepth G s β Ms m (r + 1) Φ)) →
      ymVar4D G s β (cons4 (m + 1) Ms) (condExpCut G s β Ms m Φ) ≤
        ρ ^ d * ymVar4D G s β (cons4 (m + 1) Ms) (condExpCollarDepth G s β Ms m d Φ) ∧
      ymVar4D G s β (cons4 (m + 1) Ms) (condExpCut G s β Ms m Φ) ≤
        ρ ^ d * ymVar4D G s β (cons4 (m + 1) Ms) Φ) := by
  have _ : NeZero (m + 1) := ⟨(Nat.succ_pos m).ne'⟩
  have hmean : ∀ r : ℕ,
      ymExpect4D G s β (cons4 (m + 1) Ms) (condExpCollarDepth G s β Ms m r Φ) =
        ymExpect4D G s β (cons4 (m + 1) Ms) Φ := fun r ↦ by
    have h1 := msct_ymExpect4D_mul_condExpCollarDepth_eq hs β Ms m r
      (G_out := fun _ ↦ (1 : ℝ)) continuous_const hΦ (fun _ _ _ ↦ rfl)
    simpa only [one_mul] using h1.symm
  have hvar_top : ∀ r : ℕ,
      0 ≤ ymVar4D G s β (cons4 (m + 1) Ms) (condExpCollarDepth G s β Ms m r Φ) ∧
      ymVar4D G s β (cons4 (m + 1) Ms) (condExpCollarDepth G s β Ms m r Φ) ≤
        ymVar4D G s β (cons4 (m + 1) Ms) Φ := fun r ↦ by
    set Er := condExpCollarDepth G s β Ms m r Φ
    have hEr_cont := msct_continuous_condExpCollarDepth hs β Ms m r hΦ
    have hvEr := msct_ymVar4D_nonneg hs β hEr_cont
    have hprod : ymExpect4D G s β (cons4 (m + 1) Ms) (fun U ↦ Er U * Φ U) =
        ymExpect4D G s β (cons4 (m + 1) Ms) (fun U ↦ Er U * Er U) :=
      msct_ymExpect4D_mul_condExpCollarDepth_eq hs β Ms m r hEr_cont hΦ
        (fun _ _ hext ↦ msct_condExpCollarDepth_congr_ext s β Ms m r Φ hext)
    have hdiff_nn : 0 ≤ ymVar4D G s β (cons4 (m + 1) Ms) (fun U ↦ Φ U - Er U) :=
      (msct_ymVar4D_nonneg hs β (hΦ.sub hEr_cont)).2
    have hpyth : ymVar4D G s β (cons4 (m + 1) Ms) Φ =
        ymVar4D G s β (cons4 (m + 1) Ms) Er +
          ymVar4D G s β (cons4 (m + 1) Ms) (fun U ↦ Φ U - Er U) := by
      have hexp_sq : (fun U : Link4D (cons4 (m + 1) Ms) → G ↦ (Φ U - Er U) * (Φ U - Er U)) =
          fun U ↦ (Φ U * Φ U + (-2) * (Er U * Φ U)) + Er U * Er U := by
        funext U; ring
      have hexp_d := Peristrophe.ymExpect4D_sub hs β hΦ hEr_cont
      have hc1 : Continuous (fun U : Link4D (cons4 (m + 1) Ms) → G ↦
          Φ U * Φ U + (-2) * (Er U * Φ U)) :=
        (hΦ.mul hΦ).add (continuous_const.mul (hEr_cont.mul hΦ))
      unfold ymVar4D ymCov4D
      rw [hexp_sq, hexp_d, hmean r, sub_self, mul_zero, sub_zero,
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β _
          (F := fun U ↦ Φ U * Φ U + (-2) * (Er U * Φ U)) (F' := fun U ↦ Er U * Er U)
          hc1 (hEr_cont.mul hEr_cont),
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β _
          (F := fun U ↦ Φ U * Φ U) (F' := fun U ↦ (-2) * (Er U * Φ U))
          (hΦ.mul hΦ) (continuous_const.mul (hEr_cont.mul hΦ)),
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β _ (-2) _, hprod]
      ring
    exact ⟨hvEr.2, by linarith⟩
  have horth : ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ →
      ymCov4D G s β (cons4 (m + 1) Ms)
          (condExpCollarDepth G s β Ms m r₁ Φ)
          (fun U ↦ condExpCollarDepth G s β Ms m r₂ Φ U -
            condExpCollarDepth G s β Ms m r₁ Φ U) = 0 ∧
      ymVar4D G s β (cons4 (m + 1) Ms) (condExpCollarDepth G s β Ms m r₂ Φ) =
        ymVar4D G s β (cons4 (m + 1) Ms) (condExpCollarDepth G s β Ms m r₁ Φ) +
          ymVar4D G s β (cons4 (m + 1) Ms)
            (fun U ↦ condExpCollarDepth G s β Ms m r₂ Φ U -
              condExpCollarDepth G s β Ms m r₁ Φ U) := by
    intro r₁ r₂ hr
    set E1 := condExpCollarDepth G s β Ms m r₁ Φ
    set E2 := condExpCollarDepth G s β Ms m r₂ Φ
    have hE1_cont := msct_continuous_condExpCollarDepth hs β Ms m r₁ hΦ
    have hE2_cont := msct_continuous_condExpCollarDepth hs β Ms m r₂ hΦ
    have hE1_r1 : ∀ U₁ U₂ : Link4D (cons4 (m + 1) Ms) → G,
        (∀ e, ¬ collarIntLinkPred Ms m r₁ e → U₁ e = U₂ e) → E1 U₁ = E1 U₂ :=
      fun _ _ hext ↦ msct_condExpCollarDepth_congr_ext s β Ms m r₁ Φ hext
    have hE1_r2 : ∀ U₁ U₂ : Link4D (cons4 (m + 1) Ms) → G,
        (∀ e, ¬ collarIntLinkPred Ms m r₂ e → U₁ e = U₂ e) → E1 U₁ = E1 U₂ :=
      fun U₁ U₂ hext2 ↦ hE1_r1 U₁ U₂ fun e hnot1 ↦
        hext2 e (fun h2 ↦ hnot1 (msct_collar_antitone hr h2))
    have hprod12 : ymExpect4D G s β (cons4 (m + 1) Ms) (fun U ↦ E1 U * E2 U) =
        ymExpect4D G s β (cons4 (m + 1) Ms) (fun U ↦ E1 U * E1 U) := by
      rw [← msct_ymExpect4D_mul_condExpCollarDepth_eq hs β Ms m r₂ hE1_cont hΦ hE1_r2,
        msct_ymExpect4D_mul_condExpCollarDepth_eq hs β Ms m r₁ hE1_cont hΦ hE1_r1]
    have hexp_sub := Peristrophe.ymExpect4D_sub hs β hE2_cont hE1_cont
    have hcov0 : ymCov4D G s β (cons4 (m + 1) Ms) E1 (fun U ↦ E2 U - E1 U) = 0 := by
      have hmul_sub : (fun U ↦ E1 U * (E2 U - E1 U)) =
          fun U ↦ E1 U * E2 U - E1 U * E1 U := by funext U; ring
      unfold ymCov4D
      rw [hmul_sub,
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β _
          (F := fun U ↦ E1 U * E2 U) (F' := fun U ↦ E1 U * E1 U)
          (hE1_cont.mul hE2_cont) (hE1_cont.mul hE1_cont),
        hprod12, hexp_sub, hmean r₂, hmean r₁]
      ring
    have hpyth12 : ymVar4D G s β (cons4 (m + 1) Ms) E2 =
        ymVar4D G s β (cons4 (m + 1) Ms) E1 +
          ymVar4D G s β (cons4 (m + 1) Ms) (fun U ↦ E2 U - E1 U) := by
      have hsq_sub : (fun U ↦ (E2 U - E1 U) * (E2 U - E1 U)) =
          fun U ↦ (E2 U * E2 U + (-2) * (E1 U * E2 U)) + E1 U * E1 U := by funext U; ring
      have hc12 : Continuous (fun U : Link4D (cons4 (m + 1) Ms) → G ↦
          E2 U * E2 U + (-2) * (E1 U * E2 U)) :=
        (hE2_cont.mul hE2_cont).add (continuous_const.mul (hE1_cont.mul hE2_cont))
      unfold ymVar4D ymCov4D
      rw [hsq_sub, hexp_sub, hmean r₂, hmean r₁, sub_self, mul_zero, sub_zero,
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β _
          (F := fun U ↦ E2 U * E2 U + (-2) * (E1 U * E2 U)) (F' := fun U ↦ E1 U * E1 U)
          hc12 (hE1_cont.mul hE1_cont),
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β _
          (F := fun U ↦ E2 U * E2 U) (F' := fun U ↦ (-2) * (E1 U * E2 U))
          (hE2_cont.mul hE2_cont) (continuous_const.mul (hE1_cont.mul hE2_cont)),
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β _ (-2) _, hprod12]
      ring
    exact ⟨hcov0, hpyth12⟩
  have hzero_fn : condExpCollarDepth G s β Ms m 0 Φ = condExpCut G s β Ms m Φ :=
    funext (condExpCollarDepth_zero_and_tower hs β Ms m hΦ).2.1
  have htel : ∀ d : ℕ,
      ymVar4D G s β (cons4 (m + 1) Ms) (condExpCollarDepth G s β Ms m d Φ) =
        ymVar4D G s β (cons4 (m + 1) Ms) (condExpCut G s β Ms m Φ) +
          ∑ r ∈ Finset.range d,
            ymVar4D G s β (cons4 (m + 1) Ms)
              (fun U ↦ condExpCollarDepth G s β Ms m (r + 1) Φ U -
                condExpCollarDepth G s β Ms m r Φ U) := by
    intro d
    induction d with
    | zero => rw [hzero_fn, Finset.range_zero, Finset.sum_empty, add_zero]
    | succ j ih =>
      rw [Finset.sum_range_succ, (horth (Nat.le_succ j)).2, ih, add_assoc]
  refine ⟨fun r ↦ ⟨hmean r, (hvar_top r).1, (hvar_top r).2⟩,
    fun hr ↦ horth hr, htel, fun d {ρ} hρ hstep ↦ ?_⟩
  have hiter : ymVar4D G s β (cons4 (m + 1) Ms) (condExpCollarDepth G s β Ms m 0 Φ) ≤
      ρ ^ d * ymVar4D G s β (cons4 (m + 1) Ms) (condExpCollarDepth G s β Ms m d Φ) := by
    induction d with
    | zero => simp
    | succ j ih =>
      have hj_le := ih fun r hr ↦ hstep r (Nat.lt_succ_of_lt hr)
      have htop_j := hstep j (Nat.lt_succ_self j)
      calc ymVar4D G s β (cons4 (m + 1) Ms) (condExpCollarDepth G s β Ms m 0 Φ)
          ≤ ρ ^ j * ymVar4D G s β (cons4 (m + 1) Ms) (condExpCollarDepth G s β Ms m j Φ) := hj_le
        _ ≤ ρ ^ j * (ρ * ymVar4D G s β (cons4 (m + 1) Ms)
              (condExpCollarDepth G s β Ms m (j + 1) Φ)) :=
            mul_le_mul_of_nonneg_left htop_j (pow_nonneg hρ j)
        _ = ρ ^ (j + 1) * ymVar4D G s β (cons4 (m + 1) Ms)
              (condExpCollarDepth G s β Ms m (j + 1) Φ) := by rw [pow_succ]; ring
  rw [hzero_fn] at hiter
  exact ⟨hiter, hiter.trans (mul_le_mul_of_nonneg_left (hvar_top d).2 (pow_nonneg hρ d))⟩

/-- **`MSCT2b` (`defectSlope_le_of_collarTransfer_contraction_and_exp_damping`).**
    **Unconditional Susceptibility Ceiling, Transfer-Damped Sublevel Slope, & `(m + 1)^8`
    Exponential Annihilation (`0` Open Hypotheses):**
    1. Whenever `∀ g, |s g| ≤ b` and `0 < m`,
       `ymVar4D G s β (cons4 (m + 1) (spaceSides m)) (middleHalfSlabAvgPlaq G s m hm) ≤ 36 * b ^ 2`.
    2. Whenever `0 ≤ β`, `0 < m`, `swapDefect4D G s β (m + 1) ≤ 1 / 75`, `0 ≤ ρ`, and
       `∀ r < d, ymVar4D (E_r middleHalfSlabAvgPlaq) ≤ ρ * ymVar4D (E_{r+1} middleHalfSlabAvgPlaq)`:
       `defectSlope s β (m + 1) ≤ 32 * ((m + 1 : ℕ) : ℝ) ^ 4 * (Real.sqrt ρ) ^ d *
       Real.sqrt (ymVar4D ... middleHalfSlabAvgPlaq) * Real.sqrt (ymVar4D ... swapInner)`.
    3. For `8 ≤ m` (`d = m / 4 - 1`) and `0 < γ`,
       `((m + 1 : ℕ) : ℝ) ^ 8 * Real.exp (-2 * γ * ((m / 4 - 1 : ℕ) : ℝ)) ≤
       (65536 * Real.exp (2 * γ) / γ ^ 4) ^ 2`. -/
theorem defectSlope_le_of_collarTransfer_contraction_and_exp_damping
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β : ℝ) {m : ℕ} (hm : 0 < m) :
    (ymVar4D G s β (cons4 (m + 1) (spaceSides m)) (middleHalfSlabAvgPlaq G s m hm) ≤
      36 * b ^ 2) ∧
    (0 ≤ β → swapDefect4D G s β (m + 1) ≤ 1 / 75 →
      ∀ (d : ℕ) {ρ : ℝ}, 0 ≤ ρ →
        (∀ r : ℕ, r < d →
          ymVar4D G s β (cons4 (m + 1) (spaceSides m))
              (condExpCollarDepth G s β (spaceSides m) m r (middleHalfSlabAvgPlaq G s m hm)) ≤
            ρ * ymVar4D G s β (cons4 (m + 1) (spaceSides m))
              (condExpCollarDepth G s β (spaceSides m) m (r + 1)
                (middleHalfSlabAvgPlaq G s m hm))) →
        defectSlope (G := G) s β (m + 1) ≤
          32 * ((m + 1 : ℕ) : ℝ) ^ 4 * (Real.sqrt ρ) ^ d *
            Real.sqrt (ymVar4D G s β (cons4 (m + 1) (spaceSides m))
              (middleHalfSlabAvgPlaq G s m hm)) *
            Real.sqrt (ymVar4D G s β (cons4 (m + 1) (spaceSides m))
              (swapInner s β (spaceSides m) m))) ∧
    (8 ≤ m → ∀ {γ : ℝ}, 0 < γ →
      ((m + 1 : ℕ) : ℝ) ^ 8 * Real.exp (-2 * γ * ((m / 4 - 1 : ℕ) : ℝ)) ≤
        (65536 * Real.exp (2 * γ) / γ ^ 4) ^ 2) := by
  have _ : NeZero (m + 1) := ⟨(Nat.succ_pos m).ne'⟩
  have hb_nn : 0 ≤ b := (abs_nonneg _).trans (hb 1)
  have hmid_cont : Continuous (middleHalfSlabAvgPlaq G s m hm) :=
    continuous_const.mul (continuous_finsetSum _ fun j _ ↦
      continuous_finsetSum _ fun y _ ↦ continuous_sitePlaqSum G hs _)
  have hmid_bd : ∀ U : Link4D (cons4 (m + 1) (spaceSides m)) → G,
      |middleHalfSlabAvgPlaq G s m hm U| ≤ 6 * b := by
    intro U
    have hsite_bd : ∀ (j : Fin m) (y : Site3D (spaceSides m)),
        |sitePlaqSum G s (consSite4D (timeOf m j.castSucc) y) U| ≤ 6 * b := by
      intro j y
      unfold sitePlaqSum
      have hc6 : Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } = 6 := by decide
      calc |∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, _|
          ≤ ∑ pq, |s (plaquetteHolonomy4D U (_, pq))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, b := Finset.sum_le_sum fun _ _ ↦ hb _
        _ = 6 * b := by rw [Finset.sum_const, Finset.card_univ, hc6, nsmul_eq_mul]; norm_num
    have hmid_ne : (middleHalfSlabFinset m).Nonempty :=
      ⟨midpointFin m hm, (ymCov4D_midpoint_eq_bulkInteriorAvgPlaq hs β hm).1.1⟩
    set C_card : ℕ := (middleHalfSlabFinset m).card * Fintype.card (Site3D (spaceSides m))
    have hC_pos : (0 : ℝ) < (C_card : ℝ) := by
      have hp1 : 0 < (middleHalfSlabFinset m).card := hmid_ne.card_pos
      have hp2 : 0 < Fintype.card (Site3D (spaceSides m)) := Fintype.card_pos
      exact Nat.cast_pos.mpr (Nat.mul_pos hp1 hp2)
    unfold middleHalfSlabAvgPlaq
    rw [abs_mul, abs_inv, abs_of_pos hC_pos]
    have hsum_le : |∑ j ∈ middleHalfSlabFinset m, ∑ y : Site3D (spaceSides m),
        sitePlaqSum G s (consSite4D (timeOf m j.castSucc) y) U| ≤ (C_card : ℝ) * (6 * b) := by
      calc |∑ j ∈ middleHalfSlabFinset m, ∑ y : Site3D (spaceSides m), _|
          ≤ ∑ j ∈ middleHalfSlabFinset m, |∑ y : Site3D (spaceSides m), _| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ middleHalfSlabFinset m, ∑ y : Site3D (spaceSides m),
              |sitePlaqSum G s (consSite4D (timeOf m j.castSucc) y) U| :=
            Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ middleHalfSlabFinset m, ∑ _y : Site3D (spaceSides m), (6 * b) :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun y _ ↦ hsite_bd j y
        _ = (C_card : ℝ) * (6 * b) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C_card, Nat.cast_mul]
            ring
    calc ((C_card : ℝ))⁻¹ * |∑ j ∈ middleHalfSlabFinset m, _|
        ≤ ((C_card : ℝ))⁻¹ * ((C_card : ℝ) * (6 * b)) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hC_pos.le)
      _ = 6 * b := inv_mul_cancel_left₀ hC_pos.ne' (6 * b)
  have hvar_bd : ymVar4D G s β (cons4 (m + 1) (spaceSides m)) (middleHalfSlabAvgPlaq G s m hm) ≤
      36 * b ^ 2 := by
    have hZ := wilsonPartition4D_pos G hs β (cons4 (m + 1) (spaceSides m))
    have hsq_bd : ∀ U, (middleHalfSlabAvgPlaq G s m hm U) ^ 2 ≤ 36 * b ^ 2 := fun U ↦ by
      have habs : |middleHalfSlabAvgPlaq G s m hm U| ≤ |6 * b| :=
        (hmid_bd U).trans_eq (abs_of_nonneg (by positivity : 0 ≤ 6 * b)).symm
      exact (sq_le_sq.mpr habs).trans_eq (by ring)
    have hE2 : ymExpect4D G s β (cons4 (m + 1) (spaceSides m))
        (fun U ↦ middleHalfSlabAvgPlaq G s m hm U * middleHalfSlabAvgPlaq G s m hm U) ≤
        36 * b ^ 2 := by
      have hsub := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β
        (cons4 (m + 1) (spaceSides m)) (36 * b ^ 2)
      rw [← hsub]
      unfold ymExpect4D
      refine div_le_div_of_nonneg_right ?_ hZ.le
      refine integral_mono
        (((continuous_wilsonBoltzmann4D G hs β).mul
          (hmid_cont.mul hmid_cont)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (((continuous_wilsonBoltzmann4D G hs β).mul
          continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        fun U ↦ mul_le_mul_of_nonneg_left (by dsimp only; rw [← sq]; exact hsq_bd U)
          (wilsonBoltzmann4D_pos s β U).le
    unfold ymVar4D ymCov4D
    have hmean_sq : 0 ≤ ymExpect4D G s β (cons4 (m + 1) (spaceSides m))
        (middleHalfSlabAvgPlaq G s m hm) *
        ymExpect4D G s β (cons4 (m + 1) (spaceSides m)) (middleHalfSlabAvgPlaq G s m hm) :=
      mul_self_nonneg _
    linarith
  refine ⟨hvar_bd, fun hβ h75 d {ρ} hρ hstep ↦ ?_, fun hm8 {γ} hγ ↦ ?_⟩
  · have hsbuc := (defectSlope_le_of_middleHalfSlab_var_and_cutProj_var hs (β := β) hm).2 hβ h75
    have htel := (collarDepth_pythagorean_telescope_and_iterated_contraction
      hs β (spaceSides m) m hmid_cont).2.2.2 d hρ hstep
    have hvM_nn := (msct_ymVar4D_nonneg hs β hmid_cont).2
    have hrt_pow : ∀ n : ℕ, Real.sqrt (ρ ^ n) = (Real.sqrt ρ) ^ n := fun n ↦ by
      induction n with
      | zero => simp
      | succ j ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hρ j) ρ, ih, pow_succ]
    have hrt_cut : Real.sqrt (ymVar4D G s β (cons4 (m + 1) (spaceSides m))
          (condExpCut G s β (spaceSides m) m (middleHalfSlabAvgPlaq G s m hm))) ≤
        (Real.sqrt ρ) ^ d * Real.sqrt (ymVar4D G s β (cons4 (m + 1) (spaceSides m))
          (middleHalfSlabAvgPlaq G s m hm)) := by
      calc Real.sqrt (ymVar4D G s β (cons4 (m + 1) (spaceSides m))
              (condExpCut G s β (spaceSides m) m (middleHalfSlabAvgPlaq G s m hm)))
          ≤ Real.sqrt (ρ ^ d * ymVar4D G s β (cons4 (m + 1) (spaceSides m))
              (middleHalfSlabAvgPlaq G s m hm)) := Real.sqrt_le_sqrt htel.2
        _ = Real.sqrt (ρ ^ d) * Real.sqrt (ymVar4D G s β (cons4 (m + 1) (spaceSides m))
              (middleHalfSlabAvgPlaq G s m hm)) := Real.sqrt_mul (pow_nonneg hρ d) _
        _ = (Real.sqrt ρ) ^ d * Real.sqrt (ymVar4D G s β (cons4 (m + 1) (spaceSides m))
              (middleHalfSlabAvgPlaq G s m hm)) := by rw [hrt_pow d]
    calc defectSlope (G := G) s β (m + 1)
        ≤ 32 * ((m + 1 : ℕ) : ℝ) ^ 4 *
            Real.sqrt (ymVar4D G s β (cons4 (m + 1) (spaceSides m))
              (condExpCut G s β (spaceSides m) m (middleHalfSlabAvgPlaq G s m hm))) *
            Real.sqrt (ymVar4D G s β (cons4 (m + 1) (spaceSides m))
              (swapInner s β (spaceSides m) m)) := hsbuc.1
      _ ≤ 32 * ((m + 1 : ℕ) : ℝ) ^ 4 *
            ((Real.sqrt ρ) ^ d * Real.sqrt (ymVar4D G s β (cons4 (m + 1) (spaceSides m))
              (middleHalfSlabAvgPlaq G s m hm))) *
            Real.sqrt (ymVar4D G s β (cons4 (m + 1) (spaceSides m))
              (swapInner s β (spaceSides m) m)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrt_cut (by positivity)) (Real.sqrt_nonneg _)
      _ = 32 * ((m + 1 : ℕ) : ℝ) ^ 4 * (Real.sqrt ρ) ^ d *
            Real.sqrt (ymVar4D G s β (cons4 (m + 1) (spaceSides m))
              (middleHalfSlabAvgPlaq G s m hm)) *
            Real.sqrt (ymVar4D G s β (cons4 (m + 1) (spaceSides m))
              (swapInner s β (spaceSides m) m)) := by ring
  · set Lr : ℝ := ((m + 1 : ℕ) : ℝ)
    set dr : ℝ := ((m / 4 - 1 : ℕ) : ℝ)
    have hnat : m + 1 ≤ 4 * (m / 4 - 1) + 8 := by omega
    have hLr_le : Lr ≤ 4 * dr + 8 := by dsimp only [Lr, dr]; exact_mod_cast hnat
    have hexp_le : Real.exp (-γ * dr) ≤ Real.exp (2 * γ) * Real.exp (-(γ / 4) * Lr) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith
    have hcw := pow_four_mul_exp_neg_le (Nat.cast_nonneg (m + 1)) (by positivity : 0 < γ / 4)
    have hcw_simp : 256 / (γ / 4) ^ 4 = 65536 / γ ^ 4 := by ring
    rw [hcw_simp] at hcw
    have h4_bound : Lr ^ 4 * Real.exp (-γ * dr) ≤ 65536 * Real.exp (2 * γ) / γ ^ 4 := by
      calc Lr ^ 4 * Real.exp (-γ * dr)
          ≤ Lr ^ 4 * (Real.exp (2 * γ) * Real.exp (-(γ / 4) * Lr)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = Real.exp (2 * γ) * (Lr ^ 4 * Real.exp (-(γ / 4) * Lr)) := by ring
        _ ≤ Real.exp (2 * γ) * (65536 / γ ^ 4) :=
            mul_le_mul_of_nonneg_left hcw (Real.exp_pos _).le
        _ = 65536 * Real.exp (2 * γ) / γ ^ 4 := by ring
    have hsq_rew : Lr ^ 8 * Real.exp (-2 * γ * dr) = (Lr ^ 4 * Real.exp (-γ * dr)) ^ 2 := by
      rw [mul_pow, ← pow_mul, sq (Real.exp (-γ * dr)), ← Real.exp_add]
      congr 2; ring
    rw [hsq_rew]
    exact pow_le_pow_left₀ (by positivity) h4_bound 2

/-!
## Section 3 (`MSCT3`): Side-After-Ceiling `FCCP4a` Two-Slice Transfer Contraction Welds to
`(UNB)` & `GroundedYangMills4D`
-/

/-- **`MSCT3a` (`unboundedCold_of_compact_ceiling_collarTransfer_prod`).**
    **Side-After-Ceiling `FCCP4a` (`§9CE` & `§9CQ.1`-Safe) Collar-Transfer Variance-Product `(UNB)`
    Weld (`8 ≤ M`):**
    If for every compact coupling ceiling `0 < B`, there exist `J_B : Set ℕ`, `K_B : ℕ → ℝ`, and
    two-slice transfer contraction factors `ρ_B : ℕ → ℝ` (`0 ≤ ρ_B k`) such that on
    `[lastColdOf G L₀ (2 ^ k * M), B] ∩ {swapDefect4D ≤ 1 / 75}` (`k ∈ J_B`, `m + 1 = 2 ^ k * M`):
    - `∀ r < m / 4 - 1, ymVar4D (E_r middleHalfSlabAvgPlaq) ≤ ρ_B k *
      ymVar4D (E_{r+1} middleHalfSlabAvgPlaq)`, and
    - `(ρ_B k) ^ (m / 4 - 1) * ymVar4D(middleHalfSlabAvgPlaq) * ymVar4D(swapInner) ≤
      (K_B k / (32 * (2 ^ k * M)^4))^2`,
    with `∑_{j < n} J_B.indicator (1 / (1200 * K_B j)) → +∞`, then `UnboundedCold` holds. -/
theorem unboundedCold_of_compact_ceiling_collarTransfer_prod
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L₀ : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM8 : 8 ≤ M)
    (htrans : ∀ {B : ℝ}, 0 < B →
      ∃ (J_B : Set ℕ) (K_B ρ_B : ℕ → ℝ),
        (∀ k ∈ J_B, 0 < K_B k ∧ 0 ≤ ρ_B k) ∧
        (∀ (k : ℕ), k ∈ J_B → ∀ (m : ℕ) (hm : 0 < m) [NeZero (m + 1)],
          m + 1 = 2 ^ k * M →
          ∀ β : ℝ, lastColdOf G L₀ (2 ^ k * M) ≤ β → β ≤ B →
            swapDefect4D G L₀.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
            (∀ r : ℕ, r < m / 4 - 1 →
              ymVar4D G L₀.carrier.wilsonPlaq β (cons4 (m + 1) (spaceSides m))
                  (condExpCollarDepth G L₀.carrier.wilsonPlaq β (spaceSides m) m r
                    (middleHalfSlabAvgPlaq G L₀.carrier.wilsonPlaq m hm)) ≤
                ρ_B k * ymVar4D G L₀.carrier.wilsonPlaq β (cons4 (m + 1) (spaceSides m))
                  (condExpCollarDepth G L₀.carrier.wilsonPlaq β (spaceSides m) m (r + 1)
                    (middleHalfSlabAvgPlaq G L₀.carrier.wilsonPlaq m hm))) ∧
            (ρ_B k) ^ (m / 4 - 1) *
                ymVar4D G L₀.carrier.wilsonPlaq β (cons4 (m + 1) (spaceSides m))
                  (middleHalfSlabAvgPlaq G L₀.carrier.wilsonPlaq m hm) *
                ymVar4D G L₀.carrier.wilsonPlaq β (cons4 (m + 1) (spaceSides m))
                  (swapInner L₀.carrier.wilsonPlaq β (spaceSides m) m) ≤
              (K_B k / (32 * ((2 ^ k * M : ℕ) : ℝ) ^ 4)) ^ 2) ∧
        Tendsto (fun n : ℕ ↦
          ∑ j ∈ Finset.range n, J_B.indicator (fun j : ℕ ↦ 1 / (1200 * K_B j)) j)
          atTop atTop) :
    UnboundedCold (swapDefect4D G L₀.carrier.wilsonPlaq) := by
  have hM2 : 2 ≤ M := by omega
  have hs := L₀.carrier.continuous_wilsonPlaq
  refine (unboundedCold_of_compact_ceiling_middleSlab_cutCov L₀ hM2).1 fun {B} hB ↦ ?_
  obtain ⟨J_B, K_B, ρ_B, hKρ, hbd, hdiv⟩ := htrans hB
  refine ⟨J_B, K_B, fun k hk ↦ (hKρ k hk).1,
    fun k hk m hm _ hm_eq β hlo hhi h75 ↦ ?_, hdiv⟩
  obtain ⟨hstep, hprod⟩ := hbd k hk m hm hm_eq β hlo hhi h75
  have hmid_cont : Continuous (middleHalfSlabAvgPlaq G L₀.carrier.wilsonPlaq m hm) :=
    continuous_const.mul (continuous_finsetSum _ fun j _ ↦
      continuous_finsetSum _ fun y _ ↦ continuous_sitePlaqSum G hs _)
  have hsw_cont : Continuous (swapInner (G := G) L₀.carrier.wilsonPlaq β (spaceSides m) m) := by
    have hw : ∀ p, Continuous (wilsonP L₀.carrier.wilsonPlaq β p) :=
      fun _ ↦ Real.continuous_exp.comp (continuous_const.mul hs)
    have hsw : Continuous (fun p : (Link4D (cons4 (m + 1) (spaceSides m)) → G) ×
        (Link4D (cons4 (m + 1) (spaceSides m)) → G) ↦
          wilsonBoltzmann4D L₀.carrier.wilsonPlaq β p.2 *
            swapWeight L₀.carrier.wilsonPlaq β (spaceSides m) m p.1 p.2) := by
      refine ((continuous_wilsonBoltzmann4D G hs β).comp continuous_snd).mul ?_
      unfold swapWeight swapW
      have hs1 : Continuous (fun p : (Link4D (cons4 (m + 1) (spaceSides m)) → G) ×
          (Link4D (cons4 (m + 1) (spaceSides m)) → G) ↦
            (selfEquiv G (spaceSides m) m).symm p.1) :=
        (continuous_selfEquiv_symm G (spaceSides m) m).comp continuous_fst
      have hs2 : Continuous (fun p : (Link4D (cons4 (m + 1) (spaceSides m)) → G) ×
          (Link4D (cons4 (m + 1) (spaceSides m)) → G) ↦
            (selfEquiv G (spaceSides m) m).symm p.2) :=
        (continuous_selfEquiv_symm G (spaceSides m) m).comp continuous_snd
      exact ((continuous_kRaw hw).comp (hs1.prodMk hs2)).div
        (((continuous_kSelf hw).comp hs1).mul ((continuous_kSelf hw).comp hs2))
        (fun _ ↦ mul_ne_zero (kSelf_wilsonP_pos _ _ _).ne' (kSelf_wilsonP_pos _ _ _).ne')
    have hint := continuous_parametric_integral_of_continuous
      (μ := linkHaar4D G (cons4 (m + 1) (spaceSides m)))
      (f := fun U U' ↦ wilsonBoltzmann4D L₀.carrier.wilsonPlaq β U' *
        swapWeight L₀.carrier.wilsonPlaq β (spaceSides m) m U U')
      hsw isCompact_univ
    simp only [Measure.restrict_univ] at hint
    exact hint.div_const _
  have hv_sw_nn := (msct_ymVar4D_nonneg hs β hsw_cont).2
  have hcut_le := ((collarDepth_pythagorean_telescope_and_iterated_contraction
    hs β (spaceSides m) m hmid_cont).2.2.2 (m / 4 - 1) (hKρ k hk).2 hstep).2
  exact (mul_le_mul_of_nonneg_right hcut_le hv_sw_nn).trans hprod

/-- **`MSCT3b` (`unboundedCold_and_grounded_of_compact_ceiling_twoSlice_transfer_gap`).**
    **Side-After-Ceiling Exponential Two-Slice Transfer Gap `(UNB)` & `GroundedYangMills4D` Weld
    (`9 ≤ M`, Zero Susceptibility Hypothesis on `middleHalfSlabAvgPlaq`):**
    If for every compact ceiling `0 < B`, there exist `J_B : Set ℕ` with `J_B.Infinite`, a positive
    thermal two-slice transfer rate `0 < γ_B`, and `0 < C_sw` such that on
    `[lastColdOf G L₀ (2 ^ k * M), B] ∩ {swapDefect4D ≤ 1 / 75}` (`k ∈ J_B`, `m + 1 = 2 ^ k * M`):
    - `∀ r < m / 4 - 1, ymVar4D (E_r middleHalfSlabAvgPlaq) ≤ exp(-2 * γ_B) *
      ymVar4D (E_{r+1} middleHalfSlabAvgPlaq)`, and
    - `ymVar4D(swapInner) ≤ C_sw * ((2 ^ k * M : ℕ) : ℝ) ^ 8` (even growing as `L^8`!),
    then `UnboundedCold` holds (and welds directly with `U1` to `GroundedYangMills4D`). -/
theorem unboundedCold_and_grounded_of_compact_ceiling_twoSlice_transfer_gap
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L₀ : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM9 : 9 ≤ M)
    (hgap : ∀ {B : ℝ}, 0 < B →
      ∃ (J_B : Set ℕ) (γ_B C_sw : ℝ),
        J_B.Infinite ∧ 0 < γ_B ∧ 0 < C_sw ∧
        ∀ (k : ℕ), k ∈ J_B → ∀ (m : ℕ) (hm : 0 < m) [NeZero (m + 1)],
          m + 1 = 2 ^ k * M →
          ∀ β : ℝ, lastColdOf G L₀ (2 ^ k * M) ≤ β → β ≤ B →
            swapDefect4D G L₀.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
            (∀ r : ℕ, r < m / 4 - 1 →
              ymVar4D G L₀.carrier.wilsonPlaq β (cons4 (m + 1) (spaceSides m))
                  (condExpCollarDepth G L₀.carrier.wilsonPlaq β (spaceSides m) m r
                    (middleHalfSlabAvgPlaq G L₀.carrier.wilsonPlaq m hm)) ≤
                Real.exp (-2 * γ_B) *
                  ymVar4D G L₀.carrier.wilsonPlaq β (cons4 (m + 1) (spaceSides m))
                    (condExpCollarDepth G L₀.carrier.wilsonPlaq β (spaceSides m) m (r + 1)
                      (middleHalfSlabAvgPlaq G L₀.carrier.wilsonPlaq m hm))) ∧
            ymVar4D G L₀.carrier.wilsonPlaq β (cons4 (m + 1) (spaceSides m))
                (swapInner L₀.carrier.wilsonPlaq β (spaceSides m) m) ≤
              C_sw * ((2 ^ k * M : ℕ) : ℝ) ^ 8) :
    UnboundedCold (swapDefect4D G L₀.carrier.wilsonPlaq) ∧
    (∀ (hfaith : Function.Injective L₀.carrier.rep.ρ)
      {ℓ_conf : ℝ}, 0 < ℓ_conf → ∀ {M₀ : ℕ} [NeZero M₀],
      (∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
        CoverSpanningCutSetLayer2AHyp L₀
          (FaithfulGaugeCarrier.ofSimpleLieGroup L₀ hfaith)
          ℓ_conf M₀ K (dyadicLastColdSchedule G L₀ M₀)) →
      Nonempty (GroundedYangMills4D G L₀)) := by
  have hM8 : 8 ≤ M := by omega
  have hs := L₀.carrier.continuous_wilsonPlaq
  have hb_dim : ∀ g : G, |L₀.carrier.wilsonPlaq g| ≤ (L₀.repDim : ℝ) :=
    fun g ↦ abs_charPlaq_le_dim G L₀.carrier.rep g
  have hd_pos : (0 : ℝ) < (L₀.repDim : ℝ) := by
    have hge2 : 2 ≤ L₀.repDim := L₀.hrepDim
    exact_mod_cast (by omega : 0 < L₀.repDim)
  have hunb : UnboundedCold (swapDefect4D G L₀.carrier.wilsonPlaq) := by
    refine unboundedCold_of_compact_ceiling_collarTransfer_prod L₀ hM8 fun {B} hB ↦ ?_
    obtain ⟨J_B, γ_B, C_sw, hJ_inf, hγ_pos, hC_pos, hbd⟩ := hgap hB
    set E_cap : ℝ := 1048576 * Real.exp γ_B / γ_B ^ 4
    have hE_pos : 0 < E_cap := by positivity
    set K_const : ℝ := 32 * (6 * (L₀.repDim : ℝ)) * Real.sqrt C_sw * E_cap ^ 2
    have hK_pos : 0 < K_const := by positivity
    have hdiv_const : Tendsto (fun n : ℕ ↦
        ∑ j ∈ Finset.range n, J_B.indicator (fun _ : ℕ ↦ 1 / (1200 * K_const)) j)
        atTop atTop := by
      have hpos_c : (0 : ℝ) < 1 / (1200 * K_const) := by positivity
      refine tendsto_atTop.mpr fun A ↦ ?_
      obtain ⟨N_cnt, hN_cnt⟩ := exists_nat_gt (max A 0 / (1 / (1200 * K_const)))
      obtain ⟨S_fin, hS_sub, hS_card⟩ := hJ_inf.exists_subset_card_eq N_cnt
      obtain ⟨n_top, hn_top⟩ := S_fin.bddAbove
      refine eventually_atTop.mpr ⟨n_top + 1, fun n hn ↦ ?_⟩
      have hsub_range : S_fin ⊆ Finset.range n := by
        intro x hx
        exact Finset.mem_range.mpr (Nat.lt_of_le_of_lt (hn_top hx) (by omega))
      have hsum_ge : ∑ j ∈ S_fin, J_B.indicator (fun _ : ℕ ↦ 1 / (1200 * K_const)) j ≤
          ∑ j ∈ Finset.range n, J_B.indicator (fun _ : ℕ ↦ 1 / (1200 * K_const)) j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun j _ _ ↦
          Set.indicator_nonneg (fun _ _ ↦ hpos_c.le) j
      have hsum_eq : ∑ j ∈ S_fin, J_B.indicator (fun _ : ℕ ↦ 1 / (1200 * K_const)) j =
          (N_cnt : ℝ) * (1 / (1200 * K_const)) := by
        rw [Finset.sum_congr rfl fun j hj ↦ Set.indicator_of_mem (hS_sub hj) _,
          Finset.sum_const, hS_card, nsmul_eq_mul]
      have hA_lt : max A 0 < (N_cnt : ℝ) * (1 / (1200 * K_const)) :=
        (div_lt_iff₀ hpos_c).mp hN_cnt
      linarith [le_max_left A 0]
    refine ⟨J_B, fun _ ↦ K_const, fun _ ↦ Real.exp (-2 * γ_B),
      fun _ _ ↦ ⟨hK_pos, (Real.exp_pos _).le⟩,
      fun k hk m hm _ hm_eq β hlo hhi h75 ↦ ?_, hdiv_const⟩
    obtain ⟨hstep, hsw_bd⟩ := hbd k hk m hm hm_eq β hlo hhi h75
    refine ⟨hstep, ?_⟩
    have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 two_pos
    have hm8 : 8 ≤ m := by
      have hge9 : 9 ≤ 2 ^ k * M := le_trans hM9 (Nat.le_mul_of_pos_left M hpow1)
      omega
    have hdamp := defectSlope_le_of_collarTransfer_contraction_and_exp_damping hs hb_dim β hm
    have hvM_bd := hdamp.1
    have hexp_half := hdamp.2.2 hm8 (by positivity : 0 < γ_B / 2)
    have hexp_pow : (Real.exp (-2 * γ_B)) ^ (m / 4 - 1) =
        Real.exp (-2 * γ_B * ((m / 4 - 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp_pow]
    have hmul_vars : ymVar4D G L₀.carrier.wilsonPlaq β (cons4 (m + 1) (spaceSides m))
          (middleHalfSlabAvgPlaq G L₀.carrier.wilsonPlaq m hm) *
        ymVar4D G L₀.carrier.wilsonPlaq β (cons4 (m + 1) (spaceSides m))
          (swapInner L₀.carrier.wilsonPlaq β (spaceSides m) m) ≤
        (36 * (L₀.repDim : ℝ) ^ 2) * (C_sw * ((2 ^ k * M : ℕ) : ℝ) ^ 8) := by
      have hsw_cont : Continuous (swapInner (G := G) L₀.carrier.wilsonPlaq β (spaceSides m) m) := by
        have hw : ∀ p, Continuous (wilsonP L₀.carrier.wilsonPlaq β p) :=
          fun _ ↦ Real.continuous_exp.comp (continuous_const.mul hs)
        have hsw : Continuous (fun p : (Link4D (cons4 (m + 1) (spaceSides m)) → G) ×
            (Link4D (cons4 (m + 1) (spaceSides m)) → G) ↦
              wilsonBoltzmann4D L₀.carrier.wilsonPlaq β p.2 *
                swapWeight L₀.carrier.wilsonPlaq β (spaceSides m) m p.1 p.2) := by
          refine ((continuous_wilsonBoltzmann4D G hs β).comp continuous_snd).mul ?_
          unfold swapWeight swapW
          have hs1 : Continuous (fun p : (Link4D (cons4 (m + 1) (spaceSides m)) → G) ×
              (Link4D (cons4 (m + 1) (spaceSides m)) → G) ↦
                (selfEquiv G (spaceSides m) m).symm p.1) :=
            (continuous_selfEquiv_symm G (spaceSides m) m).comp continuous_fst
          have hs2 : Continuous (fun p : (Link4D (cons4 (m + 1) (spaceSides m)) → G) ×
              (Link4D (cons4 (m + 1) (spaceSides m)) → G) ↦
                (selfEquiv G (spaceSides m) m).symm p.2) :=
            (continuous_selfEquiv_symm G (spaceSides m) m).comp continuous_snd
          exact ((continuous_kRaw hw).comp (hs1.prodMk hs2)).div
            (((continuous_kSelf hw).comp hs1).mul ((continuous_kSelf hw).comp hs2))
            (fun _ ↦ mul_ne_zero (kSelf_wilsonP_pos _ _ _).ne' (kSelf_wilsonP_pos _ _ _).ne')
        have hint := continuous_parametric_integral_of_continuous
          (μ := linkHaar4D G (cons4 (m + 1) (spaceSides m)))
          (f := fun U U' ↦ wilsonBoltzmann4D L₀.carrier.wilsonPlaq β U' *
            swapWeight L₀.carrier.wilsonPlaq β (spaceSides m) m U U')
          hsw isCompact_univ
        simp only [Measure.restrict_univ] at hint
        exact hint.div_const _
      exact mul_le_mul hvM_bd hsw_bd (msct_ymVar4D_nonneg hs β hsw_cont).2 (by positivity)
    set Lr : ℝ := ((2 ^ k * M : ℕ) : ℝ)
    set dr : ℝ := ((m / 4 - 1 : ℕ) : ℝ)
    have hLr_pos : 0 < Lr := by
      have hp : 0 < 2 ^ k * M := by omega
      exact Nat.cast_pos.mpr hp
    have hm_cast : ((m + 1 : ℕ) : ℝ) = Lr := by dsimp only [Lr]; exact_mod_cast hm_eq
    have hhalf_simp : -2 * (γ_B / 2) * dr = -γ_B * dr := by ring
    have hcap_simp : 65536 * Real.exp (2 * (γ_B / 2)) / (γ_B / 2) ^ 4 = E_cap := by
      dsimp only [E_cap]
      have h2g : 2 * (γ_B / 2) = γ_B := by ring
      rw [h2g]
      field_simp [hγ_pos.ne']
      ring
    rw [hm_cast, hhalf_simp, hcap_simp] at hexp_half
    have hexp_16 : Lr ^ 16 * Real.exp (-2 * γ_B * dr) ≤ E_cap ^ 4 := by
      have hsq_lhs : Lr ^ 16 * Real.exp (-2 * γ_B * dr) =
          (Lr ^ 8 * Real.exp (-γ_B * dr)) ^ 2 := by
        rw [mul_pow, ← pow_mul, sq (Real.exp (-γ_B * dr)), ← Real.exp_add]
        congr 2; ring
      have hsq_rhs : E_cap ^ 4 = (E_cap ^ 2) ^ 2 := by ring
      rw [hsq_lhs, hsq_rhs]
      exact pow_le_pow_left₀ (by positivity) hexp_half 2
    have hexp_8_div : Lr ^ 8 * Real.exp (-2 * γ_B * dr) ≤ E_cap ^ 4 / Lr ^ 8 := by
      rw [le_div_iff₀ (pow_pos hLr_pos 8)]
      calc Lr ^ 8 * Real.exp (-2 * γ_B * dr) * Lr ^ 8
          = Lr ^ 16 * Real.exp (-2 * γ_B * dr) := by ring
        _ ≤ E_cap ^ 4 := hexp_16
    calc Real.exp (-2 * γ_B * dr) *
            ymVar4D G L₀.carrier.wilsonPlaq β (cons4 (m + 1) (spaceSides m))
              (middleHalfSlabAvgPlaq G L₀.carrier.wilsonPlaq m hm) *
            ymVar4D G L₀.carrier.wilsonPlaq β (cons4 (m + 1) (spaceSides m))
              (swapInner L₀.carrier.wilsonPlaq β (spaceSides m) m)
        = Real.exp (-2 * γ_B * dr) *
            (ymVar4D G L₀.carrier.wilsonPlaq β (cons4 (m + 1) (spaceSides m))
              (middleHalfSlabAvgPlaq G L₀.carrier.wilsonPlaq m hm) *
             ymVar4D G L₀.carrier.wilsonPlaq β (cons4 (m + 1) (spaceSides m))
              (swapInner L₀.carrier.wilsonPlaq β (spaceSides m) m)) := by ring
      _ ≤ Real.exp (-2 * γ_B * dr) * ((36 * (L₀.repDim : ℝ) ^ 2) * (C_sw * Lr ^ 8)) :=
          mul_le_mul_of_nonneg_left hmul_vars (Real.exp_pos _).le
      _ = (36 * (L₀.repDim : ℝ) ^ 2 * C_sw) * (Lr ^ 8 * Real.exp (-2 * γ_B * dr)) := by ring
      _ ≤ (36 * (L₀.repDim : ℝ) ^ 2 * C_sw) * (E_cap ^ 4 / Lr ^ 8) :=
          mul_le_mul_of_nonneg_left hexp_8_div (by positivity)
      _ = (K_const / (32 * Lr ^ 4)) ^ 2 := by
          dsimp only [K_const]
          have hsq_c : (Real.sqrt C_sw) ^ 2 = C_sw := Real.sq_sqrt hC_pos.le
          field_simp [hLr_pos.ne']
          rw [hsq_c]
          ring
  refine ⟨hunb, fun hfaith ℓ_conf hℓ M₀ _ h2A ↦
    groundedYangMills4D_of_unboundedCold_and_spanningCutSet_layer2A L₀ hfaith hℓ hunb h2A⟩

/-!
## Section 4 (`MSCT4`): `Rule 15.6` Concrete `SU(2)` & `SUNGroup 3` (`SU3Group`) Checks
(`0` Open Hypotheses)
-/

/-- **`MSCT4` (`su2_and_su3_collarDepth_markov_and_beta_zero_vanishing_checks`).**
    Unconditional `Rule 15.6` checks on `SU2Group` and `SUNGroup 3` (`SU3Group`) (`0` open
    hypotheses):
    1. On `SU2Group`, for all `4 ≤ m` (`hm : 0 < m`) and `r ≤ m / 4 - 1` (`hr2 : 2 * r ≤ m`),
       `condExpCollarDepth ... 0 = condExpCut` and `condExpCollarDepth ... r middleHalfSlabAvgPlaq`
       depends exclusively on `(sliceAt (timeOf m ⟨r, _⟩) W, sliceAt (timeOf m ⟨m - r, _⟩) W)`.
    2. At `β = 0` and `5 ≤ m` (`hm : 0 < m`), every link of `middleHalfSlabAvgPlaq` lies strictly
       inside `cutIntLinkPred (spaceSides m) m`, so `condExpCut ... 0 ... middleHalfSlabAvgPlaq`
       is **identically constant** and has **zero variance** (`ymVar4D = 0`) on both `SU2Group`
       and `SUNGroup 3` (`SU3Group`). -/
theorem su2_and_su3_collarDepth_markov_and_beta_zero_vanishing_checks :
    (∀ (β : ℝ) {m r : ℕ}, 4 ≤ m → ∀ (hm : 0 < m), r ≤ m / 4 - 1 → ∀ (hr2 : 2 * r ≤ m),
      (∀ W : Link4D (cons4 (m + 1) (spaceSides m)) → SU2Group,
        condExpCollarDepth SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
            (spaceSides m) m 0
            (middleHalfSlabAvgPlaq SU2Group
              su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm) W =
          condExpCut SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
            (spaceSides m) m
            (middleHalfSlabAvgPlaq SU2Group
              su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm) W) ∧
      (∀ {W₁ W₂ : Link4D (cons4 (m + 1) (spaceSides m)) → SU2Group},
        sliceAt (timeOf m ⟨r, by omega⟩) W₁ = sliceAt (timeOf m ⟨r, by omega⟩) W₂ →
        sliceAt (timeOf m ⟨m - r, by omega⟩) W₁ = sliceAt (timeOf m ⟨m - r, by omega⟩) W₂ →
        condExpCollarDepth SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
            (spaceSides m) m r
            (middleHalfSlabAvgPlaq SU2Group
              su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm) W₁ =
          condExpCollarDepth SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
            (spaceSides m) m r
            (middleHalfSlabAvgPlaq SU2Group
              su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm) W₂)) ∧
    (∀ {m : ℕ} [NeZero (m + 1)], 5 ≤ m → ∀ (hm : 0 < m),
      (∀ W₁ W₂ : Link4D (cons4 (m + 1) (spaceSides m)) → SU2Group,
        condExpCut SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0
            (spaceSides m) m
            (middleHalfSlabAvgPlaq SU2Group
              su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm) W₁ =
          condExpCut SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0
            (spaceSides m) m
            (middleHalfSlabAvgPlaq SU2Group
              su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm) W₂) ∧
      ymVar4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0
          (cons4 (m + 1) (spaceSides m))
          (condExpCut SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0
            (spaceSides m) m
            (middleHalfSlabAvgPlaq SU2Group
              su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm)) = 0 ∧
      ymVar4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0
          (cons4 (m + 1) (spaceSides m))
          (condExpCut SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0
            (spaceSides m) m
            (middleHalfSlabAvgPlaq SU3Group
              su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm)) = 0) := by
  have hgen0 : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      {s : G → ℝ} (hs : Continuous s) {m : ℕ} [NeZero (m + 1)] (hm5 : 5 ≤ m) (hm : 0 < m),
      (∀ W₁ W₂ : Link4D (cons4 (m + 1) (spaceSides m)) → G,
        condExpCut G s 0 (spaceSides m) m (middleHalfSlabAvgPlaq G s m hm) W₁ =
          condExpCut G s 0 (spaceSides m) m (middleHalfSlabAvgPlaq G s m hm) W₂) ∧
      ymVar4D G s 0 (cons4 (m + 1) (spaceSides m))
          (condExpCut G s 0 (spaceSides m) m (middleHalfSlabAvgPlaq G s m hm)) = 0 := by
    intro G _ _ _ _ _ _ _ _ s hs m _ hm5 hm
    have hB0 : ∀ U : Link4D (cons4 (m + 1) (spaceSides m)) → G,
        wilsonBoltzmann4D s 0 U = 1 := fun U ↦ by
      unfold wilsonBoltzmann4D wilsonAction4D
      simp
    have hconst : ∀ W₁ W₂ : Link4D (cons4 (m + 1) (spaceSides m)) → G,
        condExpCut G s 0 (spaceSides m) m (middleHalfSlabAvgPlaq G s m hm) W₁ =
          condExpCut G s 0 (spaceSides m) m (middleHalfSlabAvgPlaq G s m hm) W₂ := by
      intro W₁ W₂
      have hmid_eq : ∀ u_in : Subtype (cutIntLinkPred (spaceSides m) m) → G,
          middleHalfSlabAvgPlaq G s m hm (patchCutIntLinks (spaceSides m) m u_in W₁) =
            middleHalfSlabAvgPlaq G s m hm (patchCutIntLinks (spaceSides m) m u_in W₂) := by
        intro u_in
        unfold middleHalfSlabAvgPlaq
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        obtain ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hj).2
        have hj_gt0 : 0 < j.val := by omega
        have hj_ltm : j.val + 1 < m := by omega
        refine msct_sitePlaqSum_congr_innerCylOrTwoSlice (r := 1) s j (by omega) (by omega) y
          fun e he ↦ ?_
        have hcut : cutIntLinkPred (spaceSides m) m e := by
          refine (msct_collar_zero_iff (spaceSides m) m e).mp ?_
          unfold collarIntLinkPred
          unfold innerCylOrTwoSlicePred at he
          cases hsym : (selfLinkEquiv (spaceSides m) m).symm e with
          | inl p => rw [hsym] at he; exact ⟨by omega, by omega⟩
          | inr q =>
            cases q with
            | inl p => rw [hsym] at he; exact ⟨by omega, by omega⟩
            | inr _ => rw [hsym] at he; exact False.elim he
        simp only [patchCutIntLinks, hcut, ↓reduceDIte]
      unfold condExpCut
      simp_rw [hB0, one_mul, hmid_eq]
    refine ⟨hconst, ?_⟩
    set c₀ := condExpCut G s 0 (spaceSides m) m (middleHalfSlabAvgPlaq G s m hm) (fun _ ↦ 1)
    have hfn_c : condExpCut G s 0 (spaceSides m) m (middleHalfSlabAvgPlaq G s m hm) =
        fun _ ↦ c₀ := funext fun W ↦ hconst W (fun _ ↦ 1)
    unfold ymVar4D ymCov4D
    rw [hfn_c]
    simp [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs 0
      (cons4 (m + 1) (spaceSides m))]
  refine ⟨fun β {m r} hm4 hm hr hr2 ↦ ?_, fun {m} _ hm5 hm ↦ ?_⟩
  · have hs2 : Continuous su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq :=
      continuous_charPlaq SU2Group su2FundRep
    have hmid_cont : Continuous
        (middleHalfSlabAvgPlaq SU2Group
          su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq m hm) :=
      continuous_const.mul (continuous_finsetSum _ fun j _ ↦
        continuous_finsetSum _ fun y _ ↦ continuous_sitePlaqSum SU2Group hs2 _)
    exact ⟨(condExpCollarDepth_zero_and_tower hs2 β (spaceSides m) m hmid_cont).2.1,
      fun {_ _} hs_lo hs_hi ↦
        (condExpCollarDepth_twoSlice_markov_locality
          su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (spaceSides m) hr2).2
          hm4 hm hr hs_lo hs_hi⟩
  · have hs2 : Continuous su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq :=
      continuous_charPlaq SU2Group su2FundRep
    have hs3 : Continuous su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq :=
      continuous_charPlaq SU3Group su3FundRep
    have h2 := hgen0 SU2Group hs2 hm5 hm
    have h3 := hgen0 SU3Group hs3 hm5 hm
    exact ⟨h2.1, h2.2, h3.2⟩

end

end Aperanton.MiddleSlabCutTransferDecayAndCompactBandUNB4D
