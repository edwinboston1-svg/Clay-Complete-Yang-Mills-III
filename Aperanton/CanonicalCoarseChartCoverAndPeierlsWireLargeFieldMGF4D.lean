/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
import Aperanton.KoteckyPreissSymanzikDress4D
import Aperanton.SimpleLieSharpRateAndE8Group4D

/-!
# Canonical Coarse-Interpolated Chart Coverage and Unconditional Peierls + Wire Large-Field
# Suppression in 4D (`CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D`)

## What this file proves

This module formalizes the one-step (`r = 1`) realization of sub-step `(iv)` of
`HANDOFF_TO_f0b73852.md` §14 (line 337: *"the large fields"*), constructing the canonical
coarse-interpolated non-tree background family `canonicalCoarseBg hNf V` and proving **with zero
open analytic, moment, Herbst, or log-Sobolev premises** that:

1. **`CCPW1` (`canonicalCoarseBg`, `continuous_canonicalCoarseBg`, `canonicalCoarseBg_one_eq`,
   `canonicalCoarseBg_su2AntipodalToron_eq`, `canonicalCoarseBg_stapledPathHolonomy_eq`,
   `canonicalCoarseBg_plaquetteHolonomy4D_cases`,
   `canonicalCoarseBg_plaquette_frobNorm_le`,
   `canonicalCoarseChart_covers_smallPlaq_and_alignedWire`):**
   - For any doubled 4D torus `Nf = 2 * Nc` (`hNf : ∀ μ, Nf μ = 2 * Nc μ`) and any coarse
     configuration `V : Link4D Nc → G`, defines `canonicalCoarseBg hNf V :
     NonTreeLink4D Nc Nf → G` to equal `1` on all `17 |Nc|` intra-cell non-tree links
     (`ξ μ = false`) and `V (z, μ)` on all `32 |Nc|` cell-crossing links (`ξ μ = true`),
     recovering `1` at `V = 1` and `su2AntipodalToronBg` at `V = su2AntipodalToronCoarse`;
   - **Zero wire-alignment defect (`r_align = 0`) everywhere on `Link4D Nc → G`**: for **every**
     coarse configuration `V : Link4D Nc → G` (with zero smallness hypothesis on `V`), all `192`
     stapled wires `stapledPathHolonomy V_bg ℓ η σ` equal `carrierOnto L (V ℓ)` identically;
   - **Exact fine-plaquette inheritance**: every fine plaquette `p` of `V_bg` has holonomy `1`
     (`72 |Nc|` plaquettes) or `carrierOnto L (plaquetteHolonomy4D V (z, pq))` (`24 |Nc|`
     corner-crossing plaquettes), so `V ∈ fineSmallFieldEvent ... δ_c Nc` gives
     `frobNorm ((plaquetteHolonomy4D V_bg p).1.1 - 1) ≤ √(2 * δ_c)` on all `96 |Nc|` fine
     plaquettes;
   - **Single-chart coverage (`expEucl_logVec_of_lt_frobLogRadius`)**: whenever every fine
     plaquette of `U` has `wilsonPlaq` deficit `< δ_f` and every coarse link `ℓ` has corner-wire
     deficit `(L.repDim : ℝ) -
     L.carrier.wilsonPlaq ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * V ℓ) < δ_w`
     (with `√(6112 * δ_f + 8 * δ_w) < frobLogRadius` and
     `2 * √(6112 * δ_f + 8 * δ_w) ≤ r_sf`),
     **both** `V ∈ fineSmallFieldEvent ... (64 * δ_f + 24 * δ_w) Nc` **and**
     `U ∈ nonTreeChartEvent4D L hNf (canonicalCoarseBg hNf V) r_sf` hold automatically.

2. **`CCPW2` (`canonicalStepGoodEvent`, `stapledBlockKer_wire_misalignment_le`,
   `iterTowerExpect4D_canonicalStepGoodEvent_compl_le`):**
   - Proves across every compact connected simple Lie group `(G, L)`, every `0 < a_ker`, and every
     `0 < δ_f`, `0 < δ_w` with `512 * δ_f <= δ_w` that for fixed `U ∈ fineSmallFieldEvent
     L.carrier.wilsonPlaq L.repDim δ_f Nf` and fixed coarse link `ℓ`, the `stapledBlockKer`
     conditional probability of
     `{V | δ_w <= (L.repDim : ℝ) -
     L.carrier.wilsonPlaq ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * V ℓ)}`
     is bounded **pointwise in `U`** by
     `C_wire * Real.exp (-((1 / 16) * a_ker * δ_w) * β₀)` for all `1 <= β₀` (via a
     smooth Chernoff tilt, `integral_fintype_pi_prod`, and `simple_lie_ball_mass_ge` at radius
     `(1 + a_ker * β₀)⁻¹`, with **zero** residual `β₀^{dim}` factor);
   - Combines this with `UVD5e` (`coarseBoltzmannLargeField_peierls_and_smallField_swapDefect_le`)
     to prove that the **entire complement** `(canonicalStepGoodEvent L hNf δ_c r_sf)ᶜ` satisfies
     **with zero analytic premise**:
     `iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc 1
       ((canonicalStepGoodEvent L hNf δ_c r_sf)ᶜ.indicator fun _ ↦ 1) ≤
         ((∏ μ, Nc μ : ℕ) : ℝ) * C_lf * Real.exp (-c_lf * β₀)`.

3. **`CCPW3` (`canonicalCondTentCenter`, `continuous_canonicalCondTentCenter`,
   `iterTowerExpect4D_fullMeasure_canonical_tent_mgf_bound`):**
   - Proves global continuity and uniform `∑_p |W_p p| * M_φ` boundedness of the canonical
     chart-conditioned dipole center
     `canonicalCondTentCenter L hNf (a_ker * β₀) β₀ r_sf W_p φ` on all of
     `Link4D Nc → G`, and welds `CCPW1` + `CCPW2` + Module 22 `MIST3d` to establish an
     **unconditional full-measure** sub-Gaussian + exponential-large-field tent-dipole MGF bound
     directly on `iterTowerExpect4D` (with **no** indicator restriction on the LHS).

## What this file does not prove

- `(UNB)` is NOT PROVED. `(A)` is NOT PROVED. `hoffB` is NOT PROVED.
- **Quantitative `SU(2)` `c_lf` and non-uniformity in lattice volume (`HANDOFF` §17)**:
  because Root 844's one-step curved midpoint-convexity budget caps `r_sf` and `r_plaq` at
  `O(a_ker / (10^12 * d))` (`<= 5.6e-33` for `SU(2)` at `a_ker = 1 / (4 * 10^17) = 2.5e-18`),
  single-chart coverage (`2 * sqrt(6112 * delta_f + 8 * delta_w) <= r_sf`) ties the thresholds
  `delta_f` and `delta_w` to the squares of these `~1e-32` chart radii (`delta_f <= 1.3e-69`,
  `delta_w <= 1e-66`), giving
  `c_lf = min (delta_f / 2) ((1 / 16) * a_ker * delta_w) <= 1.6e-85` for `SU(2)`.
  Moreover, the complement bound `|Nc| * C_lf * exp(-c_lf * beta_0)` in `CCPW2`–`CCPW3` is a
  global union bound over all plaquettes and coarse links of the torus and **holds nothing
  uniformly in the lattice volume `|Nc|`**; replacing `|Nc|` by the observable's pyramid volume
  requires localizing Root 842 and Root 844 to a block region conditioned on the exterior field.
- **Single-step (`r = 1`) vs multiscale (`r ≥ 2`)**: `CCPW2`–`CCPW3` discharge the large-field
  complement unconditionally for `r = 1` (where the top weight is `wilsonBoltzmann4D`); extending
  both midpoint-convexity preservation and polymer large-field suppression to intermediate
  effective weights `towerLevelWeight` across `r ≥ 2` scales remains open.
- The four-dimensional continuum Yang–Mills mass gap is NOT proved.

## Entered into the library on 2026-12-07, with its grade at entry

From the scratch folder of the session f0b73852 (`STDLIB/build/aperanton/gate2_agy_20261206`);
the text is unchanged but for this section. GRADE: UNCONDITIONAL, on the tower measure of ONE
block step (hence on `ymExpect4D` through root 845's marginal identity).

(1) THE BACKGROUND BUILT FROM THE COARSE FIELD (`canonicalCoarseBg`): continuous in the coarse
field, exactly aligned with every stapled path for EVERY coarse field, its fine plaquettes
equal to `1` or to a coarse plaquette. It removes root 844's alignment hypothesis and turns its
hypothesis on the background's plaquettes into smallness of the coarse plaquettes.

(2) THE COVER: small fine plaquettes and aligned coarse wires put the pair of fields in the
chart event around that background.

(3) THE COMPLEMENT of the one-step good event is at most the number of coarse sites times
`C_lf * exp(-c_lf * β₀)`, and the moment of a tent under the full measure is at most the
sub-Gaussian term plus that complement term. For SU(2): `δ_f ≤ 1.3e-69`, `δ_w ≤ 1e-66`,
`c_lf ≤ 1.6e-85` (the header's numbers).

WHAT IT IS NOT (READ ON 2026-12-07; ARGUED, not compiled; the note
`STDLIB/build/aperanton/exothen2/unify/agy/desk/GOOD_EVENT_COUNT_ALONG_THE_SCHEDULE_2026-12-07.md`):
a statement with content on the boxes of the finish line's schedule. There the lattice's
volume is `exp(10.77 β_std)` times a constant, so the complement term is above 1 at every
coupling. The remedy named in the header above (the volume of the observable's pyramid in the
place of the lattice's) is not enough either: the pyramid of an observable of fixed physical
radius holds `(R/a)^4` fine cells, and some of them are large-field with a probability that
tends to one. The bound has content on boxes of the side at most `exp(c_lf * β₀ / 4)`, whose
physical size tends to zero. The form that can reach the second hypothesis sums the
large-field cells as polymers with a small activity per cell, and asks roots 842 and 844 of
the conditional law on a region of small-field cells given the field on its boundary.
-/

set_option autoImplicit false

namespace Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OneLoopBackgroundDetShift4D Aperanton.CarrierSmallBallRate4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.KoteckyPreissSymanzikDress4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D

noncomputable section

/-!
## Section 1 (`CCPW1`): Canonical Coarse-Interpolated Non-Tree Background `canonicalCoarseBg`,
   Zero Wire-Alignment Defect (`r_align = 0`), Fine-Plaquette Inheritance, and Single-Chart
   Coverage
-/

private lemma ite_true_ccpw {α : Type*} (P : Prop) [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  simp only [h, ↓reduceIte]

private lemma ite_false_ccpw {α : Type*} (P : Prop) [Decidable P] (h : ¬P) (a b : α) :
    (if P then a else b) = b := by
  simp only [h, ↓reduceIte]

/-- Public Frobenius log-chart radius `frobLogRadius H hClosed > 0` (`≤ 1 / 20`) inside which
    `logVec H hClosed` inverts `expEucl H hClosed` with bi-Lipschitz factor `2`. -/
def frobLogRadius {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))) : ℝ :=
  min (Classical.choose (exists_ball_subset_exp_lieTangent H hClosed)) (1 / 20)

theorem frobLogRadius_pos {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))) :
    0 < frobLogRadius H hClosed :=
  lt_min (Classical.choose_spec (exists_ball_subset_exp_lieTangent H hClosed)).1 (by norm_num)

theorem expEucl_logVec_of_lt_frobLogRadius {d : ℕ}
    (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))) {g : H}
    (hg : frobNorm ((g.1 : Matrix (Fin d) (Fin d) ℂ) - 1) < frobLogRadius H hClosed) :
    ‖logVec H hClosed g‖ ≤ 2 * frobNorm ((g.1 : Matrix (Fin d) (Fin d) ℂ) - 1) ∧
      ‖logVec H hClosed g‖ ≤ 1 / 10 ∧
      expEucl H hClosed (logVec H hClosed g) = g := by
  have hlt0 : frobNorm ((g.1 : Matrix (Fin d) (Fin d) ℂ) - 1) <
      Classical.choose (exists_ball_subset_exp_lieTangent H hClosed) :=
    hg.trans_le (min_le_left _ _)
  have hle20 : frobLogRadius H hClosed ≤ 1 / 20 := min_le_right _ _
  obtain ⟨P, hP, hP_le, hP_eq⟩ :=
    (Classical.choose_spec (exists_ball_subset_exp_lieTangent H hClosed)).2 g.1 g.2 hlt0
  let xP := (chartToLie H hClosed).symm ⟨P, hP⟩
  have hxP_norm : ‖xP‖ = frobNorm P := by
    have h := frobNorm_chartToLie H hClosed xP
    rw [(chartToLie H hClosed).apply_symm_apply] at h
    exact h.symm
  have hxP_tenth : ‖xP‖ ≤ 1 / 10 := by
    rw [hxP_norm]; linarith
  have hexp_xP : expEucl H hClosed xP = g := by
    apply Subtype.ext
    apply Subtype.ext
    have hg_mat : (g.1 : Matrix (Fin d) (Fin d) ℂ) = NormedSpace.exp P :=
      congrArg Subtype.val hP_eq
    rw [hg_mat]
    change NormedSpace.exp (chartToLie H hClosed xP).1 = NormedSpace.exp P
    exact congrArg (fun M ↦ NormedSpace.exp M)
      (congrArg Subtype.val ((chartToLie H hClosed).apply_symm_apply ⟨P, hP⟩))
  have hlog : logVec H hClosed g = xP := by
    rw [← hexp_xP, logVec_expEucl H hClosed hxP_tenth]
  rw [hlog, hxP_norm]
  exact ⟨hP_le, by rw [← hxP_norm]; exact hxP_tenth, hexp_xP⟩

/-- Canonical coarse-interpolated non-tree background on a doubled 4D torus `Nf = 2 * Nc`:
    places `1` on all `17 |Nc|` intra-cell non-tree links (`ξ μ = false`) and `V (z, μ)` on all
    `32 |Nc|` cell-crossing non-tree links (`ξ μ = true`), where `(z, ξ) = (blockSiteEquiv
    hNf).symm w.1.1` and `μ = w.1.2`. -/
def canonicalCoarseBg {G : Type*} [One G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V : Link4D Nc → G) : NonTreeLink4D Nc Nf → G :=
  fun w ↦
    let p := (blockSiteEquiv hNf).symm w.1.1
    bif p.2 w.1.2 then V (p.1, w.1.2) else 1

theorem continuous_canonicalCoarseBg {G : Type*} [One G] [TopologicalSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    Continuous (canonicalCoarseBg (G := G) hNf) := by
  refine continuous_pi fun w ↦ ?_
  unfold canonicalCoarseBg
  dsimp only
  cases ((blockSiteEquiv hNf).symm w.1.1).2 w.1.2
  · exact continuous_const
  · exact continuous_apply _

/-- Degenerate `V = 1` bed (`2026-11-28` rule): at the trivial coarse configuration `1`,
    `canonicalCoarseBg` reduces to the flat background `1` of Root 841. -/
@[simp]
theorem canonicalCoarseBg_one_eq {G : Type*} [One G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    canonicalCoarseBg hNf (fun _ : Link4D Nc ↦ (1 : G)) = fun _ ↦ 1 := by
  funext w
  unfold canonicalCoarseBg
  dsimp only
  cases ((blockSiteEquiv hNf).symm w.1.1).2 w.1.2 <;> rfl

private lemma blockSite4D_val_eq_ccpw {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z : Site4D Nc) (ξ : Fin 4 → Bool) (μ : Fin 4) :
    (blockSite4D (Nf := Nf) z ξ μ).val = 2 * (z μ).val + boolStep (ξ μ) := by
  have hlt_z : (z μ).val < Nc μ := ZMod.val_lt (z μ)
  have hb_le : boolStep (ξ μ) ≤ 1 := by cases ξ μ <;> decide
  have hlt_f : 2 * (z μ).val + boolStep (ξ μ) < Nf μ := by have := hNf μ; omega
  have hcast : blockSite4D (Nf := Nf) z ξ μ =
      ((2 * (z μ).val + boolStep (ξ μ) : ℕ) : ZMod (Nf μ)) := by
    simp [blockSite4D, dblSite4D, fineOffset, Nat.cast_add]
  rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_f]

/-- Non-flat center-toron bed (`2026-11-28` rule): at `su2AntipodalToronCoarse`,
    `canonicalCoarseBg` reproduces Module 21's antipodal `SU(2)` center-toron background
    `su2AntipodalToronBg` identically. -/
theorem canonicalCoarseBg_su2AntipodalToron_eq
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    canonicalCoarseBg hNf (su2AntipodalToronCoarse (Nc := Nc)) =
      su2AntipodalToronBg (Nc := Nc) (Nf := Nf) := by
  funext w
  unfold canonicalCoarseBg su2AntipodalToronCoarse su2AntipodalToronBg
  let p := (blockSiteEquiv hNf).symm w.1.1
  have hp_eq : blockSite4D (Nf := Nf) p.1 p.2 = w.1.1 :=
    (blockSiteEquiv hNf).apply_symm_apply w.1.1
  change (bif p.2 w.1.2 then (if w.1.2 = 0 then su2NegOne else 1) else 1) =
    if w.1.2 = 0 ∧ (w.1.1 0).val % 2 = 1 then su2NegOne else 1
  by_cases hμ0 : w.1.2 = 0
  · have hv0 := blockSite4D_val_eq_ccpw hNf p.1 p.2 0
    rw [hp_eq] at hv0
    rw [hμ0]
    cases hp0 : p.2 0
    · simp only [hp0, boolStep, Bool.cond_false, add_zero] at hv0 ⊢
      exact (ite_false_ccpw _ (fun h ↦ by have hm := h.2; rw [hv0] at hm; omega) _ _).symm
    · simp only [hp0, boolStep, Bool.cond_true] at hv0 ⊢
      exact (ite_true_ccpw _ ⟨trivial, by rw [hv0]; omega⟩ _ _).symm
  · rw [ite_false_ccpw _ hμ0, ite_false_ccpw _ (fun h ↦ hμ0 h.1)]
    cases p.2 w.1.2 <;> rfl

/-- Exact evaluation of `nonTreeBgToGroupField L (canonicalCoarseBg hNf V)` on every fine link
    `(blockSite4D z ξ, μ)` (tree and non-tree alike!). -/
theorem nonTreeBgToGroupField_canonicalCoarseBg_blockSite4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V : Link4D Nc → G) (z : Site4D Nc) (ξ : Fin 4 → Bool) (μ : Fin 4) :
    nonTreeBgToGroupField L (canonicalCoarseBg hNf V) (blockSite4D (Nf := Nf) z ξ, μ) =
      bif ξ μ then carrierOnto L (V (z, μ)) else 1 := by
  have hsymm : (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) z ξ) = (z, ξ) :=
    (blockSiteEquiv hNf).symm_apply_apply (z, ξ)
  unfold nonTreeBgToGroupField extendTreeOne
  cases hξ : ξ μ
  · by_cases hnot : (blockSite4D (Nf := Nf) z ξ, μ) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [dite_eq_left hnot]
      unfold canonicalCoarseBg
      dsimp only
      rw [hsymm]
      simp [hξ]
    · rw [dite_eq_right hnot]
      rfl
  · have hnot : (blockSite4D (Nf := Nf) z ξ, μ) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) :=
      not_mem_treeLinkFinset_of_exit hNf z hξ
    rw [dite_eq_left hnot]
    unfold canonicalCoarseBg
    dsimp only
    rw [hsymm]
    simp [hξ]

private lemma shiftSite4D_shiftSite4D_dblSite4D_ccpw
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nc) (μ : Fin 4) :
    shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) x) μ) μ =
      dblSite4D (Nf := Nf) (shiftSite4D x μ) := by
  funext ν
  by_cases hν : ν = μ
  · subst hν
    simp only [shiftSite4D, Function.update_self, dblSite4D]
    set s : ℕ := (x ν).val + 1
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
      rw [h2, hdiv]
      dsimp [s]; ring
    have hcast := congrArg (fun k : ℕ ↦ (k : ZMod (Nf ν))) hmul
    push_cast at hcast ⊢
    rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
    linear_combination -hcast
  · simp [shiftSite4D, hν, dblSite4D]

private lemma shiftSite4D_blockSite4D_false_ccpw {Nc Nf : Fin 4 → ℕ}
    (z : Site4D Nc) {ξ : Fin 4 → Bool} {ρ : Fin 4} (hξ : ξ ρ = false) :
    shiftSite4D (blockSite4D (Nf := Nf) z ξ) ρ =
      blockSite4D (Nf := Nf) z (Function.update ξ ρ true) := by
  funext α
  by_cases hα : α = ρ
  · subst hα
    simp [shiftSite4D, blockSite4D, fineOffset, boolStep, hξ]
  · simp [shiftSite4D, blockSite4D, fineOffset, hα]

private lemma shiftSite4D_blockSite4D_true_ccpw {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z : Site4D Nc) {ξ : Fin 4 → Bool} {ρ : Fin 4} (hξ : ξ ρ = true) :
    shiftSite4D (blockSite4D (Nf := Nf) z ξ) ρ =
      blockSite4D (Nf := Nf) (shiftSite4D z ρ) (Function.update ξ ρ false) := by
  have h1 := shiftSite4D_blockSite4D_false_ccpw (Nf := Nf) z
    (ξ := Function.update ξ ρ false) (ρ := ρ) (Function.update_self ρ false ξ)
  have hupd : Function.update (Function.update ξ ρ false) ρ true = ξ := by
    funext α
    by_cases hα : α = ρ
    · subst hα; simp [hξ]
    · simp [hα]
  rw [hupd] at h1
  rw [← h1]
  unfold blockSite4D
  rw [Peristrophe.shiftSite4D_add, Peristrophe.shiftSite4D_add,
    shiftSite4D_shiftSite4D_dblSite4D_ccpw hNf z ρ]

private lemma condStepSite_blockSite4D_false_ccpw {Nc Nf : Fin 4 → ℕ}
    (z : Site4D Nc) {ζ : Fin 4 → Bool} {ν : Fin 4} (b : Bool)
    (hb : b = true → ζ ν = false) :
    condStepSite (blockSite4D (Nf := Nf) z ζ) ν b =
      blockSite4D (Nf := Nf) z (Function.update ζ ν (b || ζ ν)) := by
  cases b
  · simp only [condStepSite, Bool.cond_false, Bool.false_or]
    have hupd : Function.update ζ ν (ζ ν) = ζ := Function.update_eq_self ν ζ
    rw [hupd]
  · simp only [condStepSite, Bool.cond_true, Bool.true_or]
    exact shiftSite4D_blockSite4D_false_ccpw z (hb rfl)

/-- **`CCPW1a` (`canonicalCoarseBg_stapledPathHolonomy_eq`):**
    **Zero wire-alignment defect (`r_align = 0`) everywhere on `Link4D Nc → G`**: for **every**
    coarse configuration `V : Link4D Nc → G` (with zero smallness hypothesis on `V`), every coarse
    link `ℓ : Link4D Nc`, every `η ∈ faceOffsets4D ℓ.2`, and every `σ : Equiv.Perm (Fin 4)`,
    `stapledPathHolonomy (nonTreeBgToGroupField L (canonicalCoarseBg hNf V)) ℓ η σ =
      carrierOnto L (V ℓ)` and its Frobenius alignment defect vanishes identically. -/
theorem canonicalCoarseBg_stapledPathHolonomy_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V : Link4D Nc → G) (ℓ : Link4D Nc) {η : Fin 4 → Bool}
    (hη : η ∈ faceOffsets4D ℓ.2) (σ : Equiv.Perm (Fin 4)) :
    let V_bg := nonTreeBgToGroupField L (canonicalCoarseBg hNf V)
    stapledPathHolonomy V_bg ℓ η σ = carrierOnto L (V ℓ) ∧
    frobNorm (((stapledPathHolonomy V_bg ℓ η σ)⁻¹ * carrierOnto L (V ℓ)).1.1 - 1) = 0 := by
  let V_bg := nonTreeBgToGroupField L (canonicalCoarseBg hNf V)
  have hfwd_one : ∀ (w : Site4D Nc),
      fwdTransPath V_bg (dblSite4D (Nf := Nf) w) η σ = 1 := fun w ↦ by
    let ζ0 : Fin 4 → Bool := fun _ ↦ false
    let ζ1 : Fin 4 → Bool := Function.update ζ0 (σ 0) (η (σ 0) || ζ0 (σ 0))
    let ζ2 : Fin 4 → Bool := Function.update ζ1 (σ 1) (η (σ 1) || ζ1 (σ 1))
    let ζ3 : Fin 4 → Bool := Function.update ζ2 (σ 2) (η (σ 2) || ζ2 (σ 2))
    have h1_ν : η (σ 1) = true → ζ1 (σ 1) = false := fun _ ↦ by
      have hne : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
      simp only [ζ1, ζ0, Function.update_of_ne hne]
    have h2_ν : η (σ 2) = true → ζ2 (σ 2) = false := fun _ ↦ by
      have hne21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
      have hne20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
      simp only [ζ2, ζ1, ζ0, Function.update_of_ne hne21, Function.update_of_ne hne20]
    have h3_ν : η (σ 3) = true → ζ3 (σ 3) = false := fun _ ↦ by
      have hne32 : σ 3 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
      have hne31 : σ 3 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
      have hne30 : σ 3 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
      simp only [ζ3, ζ2, ζ1, ζ0, Function.update_of_ne hne32,
        Function.update_of_ne hne31, Function.update_of_ne hne30]
    have hy0 : dblSite4D (Nf := Nf) w = blockSite4D (Nf := Nf) w ζ0 := by
      funext α; simp [blockSite4D, ζ0]
    have hs0 := condStepSite_blockSite4D_false_ccpw (Nf := Nf) w
      (ζ := ζ0) (ν := σ 0) (η (σ 0)) (fun _ ↦ rfl)
    have hs1 := condStepSite_blockSite4D_false_ccpw (Nf := Nf) w
      (ζ := ζ1) (ν := σ 1) (η (σ 1)) h1_ν
    have hs2 := condStepSite_blockSite4D_false_ccpw (Nf := Nf) w
      (ζ := ζ2) (ν := σ 2) (η (σ 2)) h2_ν
    have hstep1 : ∀ (ζ : Fin 4 → Bool) (ν : Fin 4) (b : Bool),
        (b = true → ζ ν = false) →
        condStepHol V_bg (blockSite4D (Nf := Nf) w ζ) ν b = 1 := fun ζ ν b hb ↦ by
      cases b
      · rfl
      · dsimp only [condStepHol, Bool.cond_true, V_bg]
        rw [nonTreeBgToGroupField_canonicalCoarseBg_blockSite4D L hNf V w ζ ν, hb rfl]
        rfl
    unfold fwdTransPath; dsimp only
    rw [hy0]
    have c0 := hstep1 ζ0 (σ 0) (η (σ 0)) (fun _ ↦ rfl)
    rw [hs0]
    have c1 := hstep1 ζ1 (σ 1) (η (σ 1)) h1_ν
    rw [hs1]
    have c2 := hstep1 ζ2 (σ 2) (η (σ 2)) h2_ν
    rw [hs2]
    have c3 := hstep1 ζ3 (σ 3) (η (σ 3)) h3_ν
    rw [c0, c1, c2, c3]; group
  have hημ : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
  have heq : stapledPathHolonomy V_bg ℓ η σ = carrierOnto L (V ℓ) := by
    unfold stapledPathHolonomy
    rw [hfwd_one ℓ.1, hfwd_one (shiftSite4D ℓ.1 ℓ.2), one_mul, inv_one, mul_one]
    unfold longTwoStep
    rw [shiftSite4D_blockSite4D_false_ccpw ℓ.1 hημ]
    dsimp only [V_bg]
    rw [nonTreeBgToGroupField_canonicalCoarseBg_blockSite4D L hNf V ℓ.1 η ℓ.2,
      nonTreeBgToGroupField_canonicalCoarseBg_blockSite4D L hNf V ℓ.1
        (Function.update η ℓ.2 true) ℓ.2,
      hημ, Function.update_self]
    simp
  refine ⟨heq, ?_⟩
  change frobNorm (((stapledPathHolonomy V_bg ℓ η σ)⁻¹ * carrierOnto L (V ℓ)).1.1 - 1) = 0
  rw [heq, inv_mul_cancel]
  change frobNorm ((1 : Matrix _ _ ℂ) - 1) = 0
  rw [sub_self, frobNorm_zero]

/-- **`CCPW1b` (`canonicalCoarseBg_plaquetteHolonomy4D_cases`):**
    Exact fine-plaquette inheritance of `canonicalCoarseBg`: on every fine plaquette `p`,
    writing `(z, ξ) = (blockSiteEquiv hNf).symm p.1`, the background plaquette holonomy equals
    `carrierOnto L (plaquetteHolonomy4D V (z, p.2))` on the `24 |Nc|` corner-crossing plaquettes
    (`ξ μ = true ∧ ξ ν = true`) and `1` on all remaining `72 |Nc|` fine plaquettes. -/
theorem canonicalCoarseBg_plaquetteHolonomy4D_cases
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V : Link4D Nc → G) (p : Plaquette4D Nf) :
    let q := (blockSiteEquiv hNf).symm p.1
    plaquetteHolonomy4D (nonTreeBgToGroupField L (canonicalCoarseBg hNf V)) p =
      if q.2 p.2.1.1 = true ∧ q.2 p.2.1.2 = true then
        carrierOnto L (plaquetteHolonomy4D V (q.1, p.2))
      else 1 := by
  let q := (blockSiteEquiv hNf).symm p.1
  let z := q.1
  let ξ := q.2
  let μ := p.2.1.1
  let ν := p.2.1.2
  have hne : μ ≠ ν := ne_of_lt p.2.2
  have hp1 : p.1 = blockSite4D (Nf := Nf) z ξ :=
    ((blockSiteEquiv hNf).apply_symm_apply p.1).symm
  let V_bg := nonTreeBgToGroupField L (canonicalCoarseBg hNf V)
  change plaquetteHolonomy4D V_bg (p.1, p.2) =
    if ξ μ = true ∧ ξ ν = true then carrierOnto L (plaquetteHolonomy4D V (z, p.2)) else 1
  rw [hp1]
  unfold plaquetteHolonomy4D
  dsimp only [V_bg]
  cases hμ : ξ μ <;> cases hν : ξ ν
  · rw [shiftSite4D_blockSite4D_false_ccpw z hμ, shiftSite4D_blockSite4D_false_ccpw z hν,
      nonTreeBgToGroupField_canonicalCoarseBg_blockSite4D L hNf V z ξ μ,
      nonTreeBgToGroupField_canonicalCoarseBg_blockSite4D L hNf V z
        (Function.update ξ μ true) ν,
      nonTreeBgToGroupField_canonicalCoarseBg_blockSite4D L hNf V z
        (Function.update ξ ν true) μ,
      nonTreeBgToGroupField_canonicalCoarseBg_blockSite4D L hNf V z ξ ν,
      Function.update_of_ne hne.symm, Function.update_of_ne hne, hμ, hν]
    simp
  · rw [shiftSite4D_blockSite4D_false_ccpw z hμ, shiftSite4D_blockSite4D_true_ccpw hNf z hν,
      nonTreeBgToGroupField_canonicalCoarseBg_blockSite4D L hNf V z ξ μ,
      nonTreeBgToGroupField_canonicalCoarseBg_blockSite4D L hNf V z
        (Function.update ξ μ true) ν,
      nonTreeBgToGroupField_canonicalCoarseBg_blockSite4D L hNf V (shiftSite4D z ν)
        (Function.update ξ ν false) μ,
      nonTreeBgToGroupField_canonicalCoarseBg_blockSite4D L hNf V z ξ ν,
      Function.update_of_ne hne.symm, Function.update_of_ne hne, hμ, hν]
    simp
  · rw [shiftSite4D_blockSite4D_true_ccpw hNf z hμ, shiftSite4D_blockSite4D_false_ccpw z hν,
      nonTreeBgToGroupField_canonicalCoarseBg_blockSite4D L hNf V z ξ μ,
      nonTreeBgToGroupField_canonicalCoarseBg_blockSite4D L hNf V (shiftSite4D z μ)
        (Function.update ξ μ false) ν,
      nonTreeBgToGroupField_canonicalCoarseBg_blockSite4D L hNf V z
        (Function.update ξ ν true) μ,
      nonTreeBgToGroupField_canonicalCoarseBg_blockSite4D L hNf V z ξ ν,
      Function.update_of_ne hne.symm, Function.update_of_ne hne, hμ, hν]
    simp
  · rw [shiftSite4D_blockSite4D_true_ccpw hNf z hμ, shiftSite4D_blockSite4D_true_ccpw hNf z hν,
      nonTreeBgToGroupField_canonicalCoarseBg_blockSite4D L hNf V z ξ μ,
      nonTreeBgToGroupField_canonicalCoarseBg_blockSite4D L hNf V (shiftSite4D z μ)
        (Function.update ξ μ false) ν,
      nonTreeBgToGroupField_canonicalCoarseBg_blockSite4D L hNf V (shiftSite4D z ν)
        (Function.update ξ ν false) μ,
      nonTreeBgToGroupField_canonicalCoarseBg_blockSite4D L hNf V z ξ ν,
      Function.update_of_ne hne.symm, Function.update_of_ne hne, hμ, hν]
    simp only [map_mul, map_inv]; rfl

/-- Uniform Frobenius small-plaquette bound on `canonicalCoarseBg hNf V` whenever
    `V ∈ fineSmallFieldEvent L.carrier.wilsonPlaq L.repDim δ_c Nc`. -/
theorem canonicalCoarseBg_plaquette_frobNorm_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {δ_c : ℝ} (_hδc : 0 ≤ δ_c) {V : Link4D Nc → G}
    (hV : V ∈ fineSmallFieldEvent L.carrier.wilsonPlaq L.repDim δ_c Nc)
    (p : Plaquette4D Nf) :
    frobNorm ((plaquetteHolonomy4D
      (nonTreeBgToGroupField L (canonicalCoarseBg hNf V)) p).1.1 - 1) ≤
      Real.sqrt (2 * δ_c) := by
  rw [canonicalCoarseBg_plaquetteHolonomy4D_cases L hNf V p]
  split_ifs with hc
  · have hdef_lt : (L.repDim : ℝ) - L.carrier.wilsonPlaq
        (plaquetteHolonomy4D V (((blockSiteEquiv hNf).symm p.1).1, p.2)) < δ_c :=
      hV (((blockSiteEquiv hNf).symm p.1).1, p.2)
    have hid := two_wilsonPlaq_deficit_eq_frobNorm_sq L
      (plaquetteHolonomy4D V (((blockSiteEquiv hNf).symm p.1).1, p.2))
    have hsq : frobNorm (((carrierOnto L
        (plaquetteHolonomy4D V (((blockSiteEquiv hNf).symm p.1).1, p.2))).1.1) - 1) ^ 2 ≤
        2 * δ_c := by linarith
    rw [← Real.sqrt_sq (frobNorm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  · change frobNorm ((1 : Matrix _ _ ℂ) - 1) ≤ Real.sqrt (2 * δ_c)
    rw [sub_self, frobNorm_zero]
    exact Real.sqrt_nonneg (2 * δ_c)

private lemma orientedPlaqHol4D_deficit_le_ccpw {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {Nf : Fin 4 → ℕ} {U : Link4D Nf → G} {δ_f : ℝ}
    (hU : ∀ p : Plaquette4D Nf, (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p) ≤ δ_f)
    (y : Site4D Nf) {μ ν : Fin 4} (hne : μ ≠ ν) :
    (d : ℝ) - charPlaq G R (orientedPlaqHol4D U y μ ν) ≤ δ_f := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hU (y, ⟨(μ, ν), hlt⟩)
  · have hinv : orientedPlaqHol4D U y μ ν =
        (plaquetteHolonomy4D U (y, ⟨(ν, μ), hgt⟩))⁻¹ := by
      unfold orientedPlaqHol4D plaquetteHolonomy4D; dsimp only; group
    rw [hinv, charPlaq_inv G R]
    exact hU (y, ⟨(ν, μ), hgt⟩)

private lemma deficit_conj_eq_ccpw {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (h u : G) :
    (d : ℝ) - charPlaq G R (h * u * h⁻¹) = (d : ℝ) - charPlaq G R u := by
  rw [charPlaq_conj G R h u]

private lemma deficit_conj_inv_eq_ccpw {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (h u : G) :
    (d : ℝ) - charPlaq G R (h⁻¹ * u * h) = (d : ℝ) - charPlaq G R u := by
  have heq : h⁻¹ * u * h = h⁻¹ * u * (h⁻¹)⁻¹ := by group
  rw [heq, charPlaq_conj G R h⁻¹ u]

private lemma condStepSite_shift_shift_comm_ccpw {Nf : Fin 4 → ℕ}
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

/-- Universal `192`-path non-abelian surface-lasso comparison: whenever every fine plaquette of `U`
    has `charPlaq` deficit `<= delta_f` (`0 <= delta_f`), every stapled wire
    `stapledPathHolonomy U l eta sigma` (`eta in faceOffsets4D l.2`) differs from the corner 2-step
    wire `longTwoStep U (dblSite4D l.1) l.2` by trace deficit at most `64 * delta_f`. -/
theorem stapledPathHolonomy_corner_deficit_le
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {U : Link4D Nf → G} {δ_f : ℝ} (hδf : 0 ≤ δ_f)
    (hU : ∀ p : Plaquette4D Nf, (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p) ≤ δ_f)
    (ℓ : Link4D Nc) {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2)
    (σ : Equiv.Perm (Fin 4)) :
    (d : ℝ) - charPlaq G R
      ((stapledPathHolonomy U ℓ η σ)⁻¹ * longTwoStep U (dblSite4D ℓ.1) ℓ.2) ≤
      64 * δ_f := by
  have hημ : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
  have hstep_lasso : ∀ (y : Site4D Nf) (P Q : G) (ν : Fin 4) (b : Bool),
      (b = true → ν ≠ ℓ.2) →
      let z := shiftSite4D (shiftSite4D y ℓ.2) ℓ.2
      let Γ_a := P * longTwoStep U y ℓ.2 * Q⁻¹
      let Γ_b := (P * condStepHol U y ν b) * longTwoStep U (condStepSite y ν b) ℓ.2 *
        (Q * condStepHol U z ν b)⁻¹
      (d : ℝ) - charPlaq G R (Γ_b⁻¹ * Γ_a) ≤ 4 * δ_f := by
    intro y P Q ν b hb_ne z Γ_a Γ_b
    let W_A := longTwoStep U y ℓ.2
    let W_B := condStepHol U y ν b * longTwoStep U (condStepSite y ν b) ℓ.2 *
      (condStepHol U z ν b)⁻¹
    have hconj : Γ_b⁻¹ * Γ_a = Q * (W_B⁻¹ * W_A) * Q⁻¹ := by
      dsimp only [Γ_a, Γ_b, W_A, W_B]; group
    rw [hconj, deficit_conj_eq_ccpw R Q]
    have hlasso := lasso_two_step_wire_ratio_eq U y (μ := ℓ.2) (ν := ν) b hb_ne
    dsimp only at hlasso
    rw [hlasso]
    cases hb : b
    · simp only [Bool.false_eq_true, ↓reduceIte, charPlaq_one_dim, sub_self]
      linarith
    · simp only [↓reduceIte]
      have hne : ℓ.2 ≠ ν := (hb_ne hb).symm
      have hm := deficit_mul_le R
        ((U (shiftSite4D y ℓ.2, ℓ.2))⁻¹ *
          orientedPlaqHol4D U (shiftSite4D y ℓ.2) ℓ.2 ν *
          U (shiftSite4D y ℓ.2, ℓ.2))
        (W_A⁻¹ * orientedPlaqHol4D U y ℓ.2 ν * W_A)
      rw [deficit_conj_inv_eq_ccpw R, deficit_conj_inv_eq_ccpw R] at hm
      have hp1 := orientedPlaqHol4D_deficit_le_ccpw R hU (shiftSite4D y ℓ.2) hne
      have hp2 := orientedPlaqHol4D_deficit_le_ccpw R hU y hne
      linarith
  let y0 := dblSite4D (Nf := Nf) ℓ.1
  let y1 := condStepSite y0 (σ 0) (η (σ 0))
  let y2 := condStepSite y1 (σ 1) (η (σ 1))
  let y3 := condStepSite y2 (σ 2) (η (σ 2))
  let y4 := condStepSite y3 (σ 3) (η (σ 3))
  let z0 := dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)
  let z1 := condStepSite z0 (σ 0) (η (σ 0))
  let z2 := condStepSite z1 (σ 1) (η (σ 1))
  let z3 := condStepSite z2 (σ 2) (η (σ 2))
  have hz0 : z0 = shiftSite4D (shiftSite4D y0 ℓ.2) ℓ.2 :=
    (shiftSite4D_shiftSite4D_dblSite4D_ccpw hNf ℓ.1 ℓ.2).symm
  have hz1 : z1 = shiftSite4D (shiftSite4D y1 ℓ.2) ℓ.2 := by
    dsimp only [z1, y1]; rw [hz0, condStepSite_shift_shift_comm_ccpw]
  have hz2 : z2 = shiftSite4D (shiftSite4D y2 ℓ.2) ℓ.2 := by
    dsimp only [z2, y2]; rw [hz1, condStepSite_shift_shift_comm_ccpw]
  have hz3 : z3 = shiftSite4D (shiftSite4D y3 ℓ.2) ℓ.2 := by
    dsimp only [z3, y3]; rw [hz2, condStepSite_shift_shift_comm_ccpw]
  have hsh_add : ∀ (w : Site4D Nf) (ν : Fin 4),
      shiftSite4D w ν = w + Pi.single ν 1 := fun w ν ↦ by
    funext ρ
    by_cases h : ρ = ν
    · subst h; simp [shiftSite4D]
    · unfold shiftSite4D
      rw [Function.update_of_ne h, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
  have hcs_add : ∀ (w : Site4D Nf) (ν : Fin 4) (b : Bool),
      condStepSite w ν b = w + Pi.single ν (boolStep b : ZMod (Nf ν)) := fun w ν b ↦ by
    cases b
    · simp [condStepSite, boolStep]
    · simp [condStepSite, boolStep, hsh_add]
  have hy4 : y4 = blockSite4D (Nf := Nf) ℓ.1 η := by
    dsimp only [y4, y3, y2, y1, y0, blockSite4D]
    simp only [hcs_add]
    have hsum : (∑ i : Fin 4,
          Pi.single (σ i) (boolStep (η (σ i)) : ZMod (Nf (σ i)))) =
        fineOffset (Nf := Nf) η := by
      rw [Equiv.sum_comp σ
        (fun ν : Fin 4 ↦ Pi.single ν (boolStep (η ν) : ZMod (Nf ν)))]
      funext ρ
      simp only [Finset.sum_apply, fineOffset]
      rw [Finset.sum_eq_single ρ]
      · simp
      · intro ν _ hν; exact Pi.single_eq_of_ne (Ne.symm hν) _
      · intro h; exact absurd (Finset.mem_univ ρ) h
    rw [Fin.sum_univ_four] at hsum
    rw [← hsum]
    abel
  let c0 := condStepHol U y0 (σ 0) (η (σ 0))
  let c1 := condStepHol U y1 (σ 1) (η (σ 1))
  let c2 := condStepHol U y2 (σ 2) (η (σ 2))
  let c3 := condStepHol U y3 (σ 3) (η (σ 3))
  let d0 := condStepHol U z0 (σ 0) (η (σ 0))
  let d1 := condStepHol U z1 (σ 1) (η (σ 1))
  let d2 := condStepHol U z2 (σ 2) (η (σ 2))
  let d3 := condStepHol U z3 (σ 3) (η (σ 3))
  let Γ0 := (1 : G) * longTwoStep U y0 ℓ.2 * (1 : G)⁻¹
  let Γ1 := ((1 : G) * c0) * longTwoStep U y1 ℓ.2 * ((1 : G) * d0)⁻¹
  let Γ2 := (((1 : G) * c0) * c1) * longTwoStep U y2 ℓ.2 * (((1 : G) * d0) * d1)⁻¹
  let Γ3 := ((((1 : G) * c0) * c1) * c2) * longTwoStep U y3 ℓ.2 *
    ((((1 : G) * d0) * d1) * d2)⁻¹
  let Γ4 := (((((1 : G) * c0) * c1) * c2) * c3) * longTwoStep U y4 ℓ.2 *
    (((((1 : G) * d0) * d1) * d2) * d3)⁻¹
  have hne_of_true : ∀ i : Fin 4, η (σ i) = true → σ i ≠ ℓ.2 := fun i hi heq ↦ by
    rw [heq, hημ] at hi; cases hi
  have hs0 : (d : ℝ) - charPlaq G R (Γ1⁻¹ * Γ0) ≤ 4 * δ_f := by
    have h := hstep_lasso y0 1 1 (σ 0) (η (σ 0)) (hne_of_true 0)
    dsimp only at h
    rw [← hz0] at h
    exact h
  have hs1 : (d : ℝ) - charPlaq G R (Γ2⁻¹ * Γ1) ≤ 4 * δ_f := by
    have h := hstep_lasso y1 (1 * c0) (1 * d0) (σ 1) (η (σ 1)) (hne_of_true 1)
    dsimp only at h
    rw [← hz1] at h
    exact h
  have hs2 : (d : ℝ) - charPlaq G R (Γ3⁻¹ * Γ2) ≤ 4 * δ_f := by
    have h := hstep_lasso y2 (1 * c0 * c1) (1 * d0 * d1) (σ 2) (η (σ 2)) (hne_of_true 2)
    dsimp only at h
    rw [← hz2] at h
    exact h
  have hs3 : (d : ℝ) - charPlaq G R (Γ4⁻¹ * Γ3) ≤ 4 * δ_f := by
    have h := hstep_lasso y3 (1 * c0 * c1 * c2) (1 * d0 * d1 * d2)
      (σ 3) (η (σ 3)) (hne_of_true 3)
    dsimp only at h
    rw [← hz3] at h
    exact h
  have hΓ4_eq : Γ4 = stapledPathHolonomy U ℓ η σ := by
    dsimp only [Γ4, c0, c1, c2, c3, d0, d1, d2, d3]
    rw [hy4]
    unfold stapledPathHolonomy fwdTransPath
    dsimp only [y0, y1, y2, y3, z0, z1, z2, z3]
    group
  have htel : (stapledPathHolonomy U ℓ η σ)⁻¹ * longTwoStep U y0 ℓ.2 =
      ((Γ4⁻¹ * Γ3) * (Γ3⁻¹ * Γ2)) * ((Γ2⁻¹ * Γ1) * (Γ1⁻¹ * Γ0)) := by
    rw [← hΓ4_eq]
    dsimp only [Γ0]
    group
  rw [htel]
  have hm1 := deficit_mul_le R ((Γ4⁻¹ * Γ3) * (Γ3⁻¹ * Γ2))
    ((Γ2⁻¹ * Γ1) * (Γ1⁻¹ * Γ0))
  have hm2 := deficit_mul_le R (Γ4⁻¹ * Γ3) (Γ3⁻¹ * Γ2)
  have hm3 := deficit_mul_le R (Γ2⁻¹ * Γ1) (Γ1⁻¹ * Γ0)
  linarith

/-- Canonical one-step small-field good event on `(Link4D Nc → G) × (Link4D Nf → G)`:
    `V ∈ fineSmallFieldEvent ... δ_c Nc` and
    `U ∈ nonTreeChartEvent4D L hNf (canonicalCoarseBg hNf V) r_sf`. -/
def canonicalStepGoodEvent
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (δ_c r_sf : ℝ) : Set ((Link4D Nc → G) × (Link4D Nf → G)) :=
  { p | p.1 ∈ fineSmallFieldEvent L.carrier.wilsonPlaq L.repDim δ_c Nc ∧
    p.2 ∈ nonTreeChartEvent4D L hNf (canonicalCoarseBg hNf p.1) r_sf }

theorem measurableSet_canonicalStepGoodEvent
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (δ_c r_sf : ℝ) :
    MeasurableSet (canonicalStepGoodEvent L hNf δ_c r_sf) := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := lieDimSubgroup H hCl
  have hGc_m : MeasurableSet
      (fineSmallFieldEvent L.carrier.wilsonPlaq L.repDim δ_c Nc) :=
    (isOpen_fineSmallFieldEvent L.carrier.continuous_wilsonPlaq
      L.repDim δ_c Nc).measurableSet
  have hbox_comp : IsCompact
      { x : EuclideanSpace ℝ (Fin m) |
        ∀ i : Fin m, x.ofLp i ∈ Set.Icc (-r_sf) r_sf } := by
    let e := EuclideanSpace.equiv (Fin m) ℝ
    have himg : { x : EuclideanSpace ℝ (Fin m) |
          ∀ i : Fin m, x.ofLp i ∈ Set.Icc (-r_sf) r_sf } =
        e.symm '' (Set.univ.pi fun _ : Fin m ↦ Set.Icc (-r_sf) r_sf) := by
      ext x
      constructor
      · intro hx
        refine ⟨e x, fun i _ ↦ hx i, e.symm_apply_apply x⟩
      · rintro ⟨y, hy, rfl⟩ i
        exact hy i (Set.mem_univ i)
    rw [himg]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.symm.continuous
  have hcube_cl : IsClosed (expCubeSet H hCl r_sf) :=
    (hbox_comp.image (continuous_expEucl H hCl)).isClosed
  have hproj_c : Continuous (treeGaugeFixedNonTree (H_grp := G) hNf) :=
    (treeGaugeFixedNonTree_props G hNf).1
  have hbg_c : Continuous (canonicalCoarseBg (G := G) hNf) :=
    continuous_canonicalCoarseBg hNf
  have hchart_cl : IsClosed
      { p : (Link4D Nc → G) × (Link4D Nf → G) |
        p.2 ∈ nonTreeChartEvent4D L hNf (canonicalCoarseBg hNf p.1) r_sf } := by
    have heq : { p : (Link4D Nc → G) × (Link4D Nf → G) |
          p.2 ∈ nonTreeChartEvent4D L hNf (canonicalCoarseBg hNf p.1) r_sf } =
        ⋂ w : NonTreeLink4D Nc Nf,
          (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
            (carrierOnto L (canonicalCoarseBg hNf p.1 w))⁻¹ *
              carrierOnto L (treeGaugeFixedNonTree hNf p.2 w)) ⁻¹'
            expCubeSet H hCl r_sf := by
      ext p
      simp only [Set.mem_iInter, Set.mem_preimage]
      change (∀ w : NonTreeLink4D Nc Nf,
          carrierOnto L (treeGaugeFixedNonTree hNf p.2 w) ∈
            (fun g : H ↦ carrierOnto L (canonicalCoarseBg hNf p.1 w) * g) ''
              expCubeSet H hCl r_sf) ↔ _
      refine forall_congr' fun w ↦ ⟨?_, ?_⟩
      · rintro ⟨g, hg, hmul⟩
        have hinv : (carrierOnto L (canonicalCoarseBg hNf p.1 w))⁻¹ *
            carrierOnto L (treeGaugeFixedNonTree hNf p.2 w) = g := by
          rw [← hmul, inv_mul_cancel_left]
        rwa [hinv]
      · intro hmem
        refine ⟨_, hmem, mul_inv_cancel_left _ _⟩
    rw [heq]
    refine isClosed_iInter fun w ↦ hcube_cl.preimage ?_
    exact (((continuous_carrierOnto L).comp
      ((continuous_apply w).comp (hbg_c.comp continuous_fst))).inv).mul
      ((continuous_carrierOnto L).comp
        ((continuous_apply w).comp (hproj_c.comp continuous_snd)))
  exact (hGc_m.preimage measurable_fst).inter hchart_cl.measurableSet

/-- **`CCPW1c` (`canonicalCoarseChart_covers_smallPlaq_and_alignedWire`):**
    Single-chart coverage of every fine-small-plaquette, corner-wire-aligned pair `(V, U)`:
    whenever `U ∈ fineSmallFieldEvent L.carrier.wilsonPlaq L.repDim δ_f Nf` and every coarse link
    `ℓ : Link4D Nc` satisfies `(L.repDim : ℝ) -
    L.carrier.wilsonPlaq ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * V ℓ) < δ_w`
    (with `√(6112 * δ_f + 8 * δ_w) < frobLogRadius`,
    `2 * √(6112 * δ_f + 8 * δ_w) ≤ r_sf`, and
    `64 * δ_f + 24 * δ_w ≤ δ_c`), the pair `(V, U)` lies automatically in
    `canonicalStepGoodEvent L hNf δ_c r_sf`! -/
theorem canonicalCoarseChart_covers_smallPlaq_and_alignedWire
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {δ_f δ_w δ_c r_sf : ℝ} (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (hdel : Real.sqrt (6112 * δ_f + 8 * δ_w) <
      frobLogRadius (carrierRange L) (isClosed_carrierRange L))
    (hrsf : 2 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_sf)
    (hδc : 64 * δ_f + 24 * δ_w ≤ δ_c)
    {V : Link4D Nc → G} {U : Link4D Nf → G}
    (hU : U ∈ fineSmallFieldEvent L.carrier.wilsonPlaq L.repDim δ_f Nf)
    (hwire : ∀ ℓ : Link4D Nc,
      (L.repDim : ℝ) - L.carrier.wilsonPlaq
        ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * V ℓ) < δ_w) :
    (V, U) ∈ canonicalStepGoodEvent L hNf δ_c r_sf := by
  let R := L.carrier.rep
  let d := L.repDim
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  have hU_le : ∀ p : Plaquette4D Nf,
      (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p) ≤ δ_f :=
    fun p ↦ (hU p).le
  have hV_small : V ∈ fineSmallFieldEvent L.carrier.wilsonPlaq d δ_c Nc := by
    intro pc
    let z := pc.1
    let μ := pc.2.1.1
    let ν := pc.2.1.2
    have hne : μ ≠ ν := ne_of_lt pc.2.2
    have hne_symm : ν ≠ μ := hne.symm
    let x0 := dblSite4D (Nf := Nf) z
    let x2μ := dblSite4D (Nf := Nf) (shiftSite4D z μ)
    let x2ν := dblSite4D (Nf := Nf) (shiftSite4D z ν)
    have hx2μ : shiftSite4D (shiftSite4D x0 μ) μ = x2μ :=
      shiftSite4D_shiftSite4D_dblSite4D_ccpw hNf z μ
    have hx2ν : shiftSite4D (shiftSite4D x0 ν) ν = x2ν :=
      shiftSite4D_shiftSite4D_dblSite4D_ccpw hNf z ν
    let L1 := longTwoStep U x0 μ
    let L2 := longTwoStep U x2μ ν
    let L3 := longTwoStep U x2ν μ
    let L4 := longTwoStep U x0 ν
    let P22 := L1 * L2 * L3⁻¹ * L4⁻¹
    have hP22_le : (d : ℝ) - charPlaq G R P22 ≤ 16 * δ_f := by
      let xν := shiftSite4D x0 ν
      let M := longTwoStep U xν μ
      have hcomm2 : shiftSite4D (shiftSite4D xν μ) μ = shiftSite4D x2μ ν := by
        rw [← hx2μ]
        have h := condStepSite_shift_shift_comm_ccpw x0 μ ν true
        dsimp only [condStepSite, Bool.cond_true] at h
        exact h.symm
      let Q1 := (U (x0, ν) * M * (U (x2μ, ν))⁻¹)⁻¹ * L1
      let Q2 := (U (xν, ν) * L3 * (U (shiftSite4D x2μ ν, ν))⁻¹)⁻¹ * M
      have hQ1 : (d : ℝ) - charPlaq G R Q1 ≤ 4 * δ_f := by
        have hl1 := lasso_two_step_wire_ratio_eq U x0 (μ := μ) (ν := ν) true
          (fun _ ↦ hne_symm)
        dsimp only [condStepSite, condStepHol, Bool.cond_true] at hl1
        rw [hx2μ] at hl1
        simp only [↓reduceIte] at hl1
        change (d : ℝ) - charPlaq G R
          ((U (x0, ν) * longTwoStep U (shiftSite4D x0 ν) μ *
            (U (x2μ, ν))⁻¹)⁻¹ * longTwoStep U x0 μ) ≤ 4 * δ_f
        rw [hl1]
        have hm := deficit_mul_le R
          ((U (shiftSite4D x0 μ, μ))⁻¹ * orientedPlaqHol4D U (shiftSite4D x0 μ) μ ν *
            U (shiftSite4D x0 μ, μ))
          (L1⁻¹ * orientedPlaqHol4D U x0 μ ν * L1)
        rw [deficit_conj_inv_eq_ccpw R, deficit_conj_inv_eq_ccpw R] at hm
        have hp1 := orientedPlaqHol4D_deficit_le_ccpw R hU_le (shiftSite4D x0 μ) hne
        have hp2 := orientedPlaqHol4D_deficit_le_ccpw R hU_le x0 hne
        linarith
      have hQ2 : (d : ℝ) - charPlaq G R Q2 ≤ 4 * δ_f := by
        have hl2 := lasso_two_step_wire_ratio_eq U xν (μ := μ) (ν := ν) true
          (fun _ ↦ hne_symm)
        dsimp only [condStepSite, condStepHol, Bool.cond_true] at hl2
        rw [hx2ν, hcomm2] at hl2
        simp only [↓reduceIte] at hl2
        change (d : ℝ) - charPlaq G R
          ((U (xν, ν) * longTwoStep U x2ν μ *
            (U (shiftSite4D x2μ ν, ν))⁻¹)⁻¹ * longTwoStep U xν μ) ≤ 4 * δ_f
        rw [hl2]
        have hm := deficit_mul_le R
          ((U (shiftSite4D xν μ, μ))⁻¹ * orientedPlaqHol4D U (shiftSite4D xν μ) μ ν *
            U (shiftSite4D xν μ, μ))
          (M⁻¹ * orientedPlaqHol4D U xν μ ν * M)
        rw [deficit_conj_inv_eq_ccpw R, deficit_conj_inv_eq_ccpw R] at hm
        have hp1 := orientedPlaqHol4D_deficit_le_ccpw R hU_le (shiftSite4D xν μ) hne
        have hp2 := orientedPlaqHol4D_deficit_le_ccpw R hU_le xν hne
        linarith
      have hP_id : L1⁻¹ * P22 * L1 =
          (U (x2μ, ν) * Q2 * (U (x2μ, ν))⁻¹) * Q1 := by
        dsimp only [P22, Q1, Q2, L2, L4, xν]
        unfold longTwoStep
        group
      rw [← deficit_conj_inv_eq_ccpw R L1 P22, hP_id]
      have hm := deficit_mul_le R (U (x2μ, ν) * Q2 * (U (x2μ, ν))⁻¹) Q1
      rw [deficit_conj_eq_ccpw R] at hm
      linarith
    let E1 := L1⁻¹ * V (z, μ)
    let E2 := L2⁻¹ * V (shiftSite4D z μ, ν)
    let E3 := L3⁻¹ * V (shiftSite4D z ν, μ)
    let E4 := L4⁻¹ * V (z, ν)
    have hE1 : (d : ℝ) - charPlaq G R E1 < δ_w := hwire (z, μ)
    have hE2 : (d : ℝ) - charPlaq G R E2 < δ_w := hwire (shiftSite4D z μ, ν)
    have hE3 : (d : ℝ) - charPlaq G R E3 < δ_w := hwire (shiftSite4D z ν, μ)
    have hE4 : (d : ℝ) - charPlaq G R E4 < δ_w := hwire (z, ν)
    have hV_id : plaquetteHolonomy4D V pc =
        ((L1 * E1 * L1⁻¹) * ((L1 * L2) * (E2 * E3⁻¹) * (L1 * L2)⁻¹)) *
          (P22 * (L4 * E4⁻¹ * L4⁻¹)) := by
      change V (z, μ) * V (shiftSite4D z μ, ν) *
          (V (shiftSite4D z ν, μ))⁻¹ * (V (z, ν))⁻¹ = _
      dsimp only [P22, E1, E2, E3, E4]
      group
    change (d : ℝ) - charPlaq G R (plaquetteHolonomy4D V pc) < δ_c
    rw [hV_id]
    have hm_top := deficit_mul_le R
      ((L1 * E1 * L1⁻¹) * ((L1 * L2) * (E2 * E3⁻¹) * (L1 * L2)⁻¹))
      (P22 * (L4 * E4⁻¹ * L4⁻¹))
    have hm_l := deficit_mul_le R
      (L1 * E1 * L1⁻¹) ((L1 * L2) * (E2 * E3⁻¹) * (L1 * L2)⁻¹)
    have hm_r := deficit_mul_le R P22 (L4 * E4⁻¹ * L4⁻¹)
    rw [deficit_conj_eq_ccpw R L1 E1,
      deficit_conj_eq_ccpw R (L1 * L2) (E2 * E3⁻¹)] at hm_l
    rw [deficit_conj_eq_ccpw R L4 E4⁻¹, charPlaq_inv G R E4] at hm_r
    have hm_23 := deficit_mul_le R E2 E3⁻¹
    rw [charPlaq_inv G R E3] at hm_23
    linarith
  refine ⟨hV_small, ?_⟩
  intro w
  let W_U := treeGaugeFixedNonTree hNf U
  let g_tr := intraBlockTreeGauge hNf U
  let U_tr := extendTreeOne W_U
  have hrec : gaugeTransform4D g_tr U = U_tr :=
    (treeGaugeFixedNonTree_props G hNf).2.2.2 U
  have hg_zero : ∀ z : Site4D Nc, g_tr (dblSite4D (Nf := Nf) z) = 1 := by
    intro z
    unfold g_tr intraBlockTreeGauge fwdTransPath
    have h0 : ((blockSiteEquiv hNf).symm (dblSite4D (Nf := Nf) z)).2 = fun _ ↦ false := by
      have hblk : dblSite4D (Nf := Nf) z = blockSite4D (Nf := Nf) z (fun _ ↦ false) := by
        funext α; simp [blockSite4D]
      have hsymm : (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) z (fun _ ↦ false)) =
          (z, fun _ ↦ false) := (blockSiteEquiv hNf).symm_apply_apply (z, fun _ ↦ false)
      rw [hblk, hsymm]
    simp [h0, condStepHol]
  have hUtr_plaq : ∀ p : Plaquette4D Nf,
      (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U_tr p) ≤ δ_f := fun p ↦ by
    rw [← hrec, plaquetteHolonomy4D_gaugeTransform, charPlaq_conj G R]
    exact hU_le p
  have hintra : ∀ (z : Site4D Nc) (ζ : Fin 4 → Bool) (ρ : Fin 4),
      ζ ρ = false →
      (d : ℝ) - charPlaq G R (U_tr (blockSite4D (Nf := Nf) z ζ, ρ)) ≤ 14 * δ_f :=
    fun z ζ ρ hζ ↦
      (intraBlock_nonTree_eq_plaq_prod_and_deficit_le R W_U z hζ).2 hδf.le
        (fun ζ' pq ↦ hUtr_plaq (blockSite4D (Nf := Nf) z ζ', pq))
  have hfwd_def : ∀ (z : Site4D Nc) (η : Fin 4 → Bool),
      (d : ℝ) - charPlaq G R (fwdTransPath U_tr (dblSite4D (Nf := Nf) z) η 1) ≤
        224 * δ_f := fun z η ↦ by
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
    have hy0 : dblSite4D (Nf := Nf) z = blockSite4D (Nf := Nf) z ζ0 := by
      funext α; simp [blockSite4D, ζ0]
    have hs0 := condStepSite_blockSite4D_false_ccpw (Nf := Nf) z
      (ζ := ζ0) (ν := 0) (η 0) (fun _ ↦ rfl)
    have hs1 := condStepSite_blockSite4D_false_ccpw (Nf := Nf) z
      (ζ := ζ1) (ν := 1) (η 1) h1_ν
    have hs2 := condStepSite_blockSite4D_false_ccpw (Nf := Nf) z
      (ζ := ζ2) (ν := 2) (η 2) h2_ν
    have hcs_le : ∀ (ζ : Fin 4 → Bool) (ν : Fin 4) (b : Bool),
        (b = true → ζ ν = false) →
        (d : ℝ) - charPlaq G R (condStepHol U_tr (blockSite4D (Nf := Nf) z ζ) ν b) ≤
          14 * δ_f := fun ζ ν b hb ↦ by
      cases b
      · simp only [condStepHol, Bool.cond_false, charPlaq_one_dim]; linarith
      · exact hintra z ζ ν (hb rfl)
    unfold fwdTransPath
    dsimp only [Equiv.Perm.coe_one, id_eq]
    rw [hy0, hs0, hs1, hs2]
    let c0 := condStepHol U_tr (blockSite4D (Nf := Nf) z ζ0) 0 (η 0)
    let c1 := condStepHol U_tr (blockSite4D (Nf := Nf) z ζ1) 1 (η 1)
    let c2 := condStepHol U_tr (blockSite4D (Nf := Nf) z ζ2) 2 (η 2)
    let c3 := condStepHol U_tr (blockSite4D (Nf := Nf) z ζ3) 3 (η 3)
    have hc0 := hcs_le ζ0 0 (η 0) (fun _ ↦ rfl)
    have hc1 := hcs_le ζ1 1 (η 1) h1_ν
    have hc2 := hcs_le ζ2 2 (η 2) h2_ν
    have hc3 := hcs_le ζ3 3 (η 3) h3_ν
    have hbal : c0 * c1 * c2 * c3 = (c0 * c1) * (c2 * c3) := by group
    change (d : ℝ) - charPlaq G R (c0 * c1 * c2 * c3) ≤ 224 * δ_f
    rw [hbal]
    have hm1 := deficit_mul_le R (c0 * c1) (c2 * c3)
    have hm2 := deficit_mul_le R c0 c1
    have hm3 := deficit_mul_le R c2 c3
    linarith
  let p := (blockSiteEquiv hNf).symm w.1.1
  let z := p.1
  let ξ := p.2
  let μ := w.1.2
  have hw_eq : w.1 = (blockSite4D (Nf := Nf) z ξ, μ) :=
    Prod.ext ((blockSiteEquiv hNf).apply_symm_apply w.1.1).symm rfl
  have hWU_eq : W_U w = U_tr (blockSite4D (Nf := Nf) z ξ, μ) := by
    have hnot : (blockSite4D (Nf := Nf) z ξ, μ) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) := by
      rw [← hw_eq]; exact w.2
    dsimp only [U_tr]
    unfold extendTreeOne
    rw [dite_eq_left hnot]
    congr 1
    exact Subtype.ext hw_eq
  let W_bg := canonicalCoarseBg hNf V
  have hdef_rel : (d : ℝ) - charPlaq G R ((W_bg w)⁻¹ * W_U w) ≤
      3056 * δ_f + 4 * δ_w := by
    have hbg_w : W_bg w = bif ξ μ then V (z, μ) else 1 := rfl
    rw [hbg_w, hWU_eq]
    cases hξ : ξ μ
    · simp only [Bool.cond_false, inv_one, one_mul]
      have h14 := hintra z ξ μ hξ
      linarith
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
        dsimp only [Γ, F1, F2, A]
        unfold stapledPathHolonomy longTwoStep
        dsimp only
        rw [shiftSite4D_blockSite4D_false_ccpw z hημ, hupd_ξ]
      have hL0_tr : longTwoStep U_tr (dblSite4D (Nf := Nf) z) μ = L0 := by
        rw [← hrec]
        unfold longTwoStep gaugeTransform4D
        have hx2 : shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) z) μ) μ =
            dblSite4D (Nf := Nf) (shiftSite4D z μ) :=
          shiftSite4D_shiftSite4D_dblSite4D_ccpw hNf z μ
        have hg1 := hg_zero z
        have hg2 := hg_zero (shiftSite4D z μ)
        rw [hx2, hg1, hg2]
        dsimp only [L0]
        unfold longTwoStep
        group
      have hlasso := stapledPathHolonomy_corner_deficit_le R hNf hδf.le hUtr_plaq
        (z, μ) hη_mem 1
      dsimp only at hlasso
      rw [hL0_tr] at hlasso
      have hL0Γ : (d : ℝ) - charPlaq G R (L0⁻¹ * Γ) ≤ 64 * δ_f := by
        have hinv : L0⁻¹ * Γ = (Γ⁻¹ * L0)⁻¹ := by group
        rw [hinv, charPlaq_inv G R]
        exact hlasso
      have hVL0 : (d : ℝ) - charPlaq G R ((V (z, μ))⁻¹ * L0) < δ_w := by
        have hinv : (V (z, μ))⁻¹ * L0 = (L0⁻¹ * V (z, μ))⁻¹ := by group
        rw [hinv, charPlaq_inv G R]
        exact hwire (z, μ)
      have hA_le : (d : ℝ) - charPlaq G R A ≤ 14 * δ_f := hintra z η μ hημ
      have hF1_le : (d : ℝ) - charPlaq G R F1 ≤ 224 * δ_f := hfwd_def z η
      have hF2_le : (d : ℝ) - charPlaq G R F2 ≤ 224 * δ_f := hfwd_def (shiftSite4D z μ) η
      have hfactor : (V (z, μ))⁻¹ * U_tr (blockSite4D (Nf := Nf) z ξ, μ) =
          (((V (z, μ))⁻¹ * (A⁻¹ * F1⁻¹) * V (z, μ)) * ((V (z, μ))⁻¹ * L0)) *
            ((L0⁻¹ * Γ) * F2) := by
        rw [hΓ_def]
        group
      rw [hfactor]
      have hm_top := deficit_mul_le R
        (((V (z, μ))⁻¹ * (A⁻¹ * F1⁻¹) * V (z, μ)) * ((V (z, μ))⁻¹ * L0))
        ((L0⁻¹ * Γ) * F2)
      have hm_l := deficit_mul_le R
        ((V (z, μ))⁻¹ * (A⁻¹ * F1⁻¹) * V (z, μ)) ((V (z, μ))⁻¹ * L0)
      have hm_r := deficit_mul_le R (L0⁻¹ * Γ) F2
      rw [deficit_conj_inv_eq_ccpw R (V (z, μ)) (A⁻¹ * F1⁻¹)] at hm_l
      have hm_af := deficit_mul_le R A⁻¹ F1⁻¹
      rw [charPlaq_inv G R A, charPlaq_inv G R F1] at hm_af
      linarith
  let g_rel : H := carrierOnto L ((W_bg w)⁻¹ * W_U w)
  have hfrob_sq : frobNorm (g_rel.1.1 - 1) ^ 2 ≤ 6112 * δ_f + 8 * δ_w := by
    have hid := two_wilsonPlaq_deficit_eq_frobNorm_sq L ((W_bg w)⁻¹ * W_U w)
    change 2 * ((d : ℝ) - charPlaq G R ((W_bg w)⁻¹ * W_U w)) =
      frobNorm (g_rel.1.1 - 1) ^ 2 at hid
    linarith
  have hfrob_le : frobNorm (g_rel.1.1 - 1) ≤ Real.sqrt (6112 * δ_f + 8 * δ_w) := by
    rw [← Real.sqrt_sq (frobNorm_nonneg _)]
    exact Real.sqrt_le_sqrt hfrob_sq
  obtain ⟨hlog_le, _, hexp_eq⟩ :=
    expEucl_logVec_of_lt_frobLogRadius H hCl (lt_of_le_of_lt hfrob_le hdel)
  let x_w := logVec H hCl g_rel
  have hx_norm : ‖x_w‖ ≤ r_sf := by
    calc ‖x_w‖ ≤ 2 * frobNorm (g_rel.1.1 - 1) := hlog_le
      _ ≤ 2 * Real.sqrt (6112 * δ_f + 8 * δ_w) := by linarith
      _ ≤ r_sf := hrsf
  have hx_cube : ∀ i : Fin (lieDimSubgroup H hCl),
      x_w.ofLp i ∈ Set.Icc (-r_sf) r_sf := fun i ↦ by
    have habs : |x_w.ofLp i| ≤ ‖x_w‖ := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x_w i)
    have hle : |x_w.ofLp i| ≤ r_sf := habs.trans hx_norm
    exact ⟨(abs_le.mp hle).1, (abs_le.mp hle).2⟩
  refine ⟨expEucl H hCl x_w, ⟨x_w, hx_cube, rfl⟩, ?_⟩
  change carrierOnto L (W_bg w) * expEucl H hCl x_w = carrierOnto L (W_U w)
  rw [hexp_eq]
  dsimp only [g_rel]
  rw [map_mul, map_inv, mul_inv_cancel_left]

/-!
## Section 2 (`CCPW2`): Single-Link `stapledLinkKer` Wire-Misalignment Exponential Bound and
   Unconditional Peierls + Wire Suppression of `(canonicalStepGoodEvent)ᶜ`
-/

/-- **`CCPW2a` (`stapledBlockKer_wire_misalignment_le`):**
    Pointwise-in-`U` single-link `stapledBlockKer` wire-misalignment bound: across every compact
    connected simple Lie group `(G, L)`, every `0 < a_ker`, and every `0 < δ_f, δ_w` with
    `512 * δ_f ≤ δ_w`, there exists `C_wire > 0` (depending only on `(G, L, a_ker, δ_w)`,
    independent of `Nc`, `β₀`, and `U`) such that for every doubled torus `Nf = 2 * Nc`, every
    `1 <= β₀`, every `U ∈ fineSmallFieldEvent L.carrier.wilsonPlaq L.repDim δ_f Nf`, and every
    coarse link `ℓ : Link4D Nc`, the `stapledBlockKer` probability of
    `{V | δ_w <= (L.repDim : ℝ) -
    L.carrier.wilsonPlaq ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * V ℓ)}` is at most
    `C_wire * Real.exp (-((1 / 16) * a_ker * δ_w) * β₀)`. -/
theorem stapledBlockKer_wire_misalignment_le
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
        ∀ {U : Link4D Nf → G},
          U ∈ fineSmallFieldEvent L.carrier.wilsonPlaq L.repDim δ_f Nf →
          ∀ ℓ : Link4D Nc,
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
  refine ⟨C_wire, hCwire_pos, fun {Nc Nf} _ _ hNf {β₀} hβ1 {U} hU ℓ ↦ ?_⟩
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
  have hdef_nn : ∀ g : G, 0 ≤ (d : ℝ) - s g := fun g ↦ by
    have hid := two_wilsonPlaq_deficit_eq_frobNorm_sq L g
    have hnn := sq_nonneg (frobNorm ((carrierOnto L g).1.1 - 1))
    linarith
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
    have hK_nn := (stapledBlockKer_pos G hs_cont a U V).le
    refine mul_le_mul_of_nonneg_left ?_ hK_nn
    by_cases hV : V ∈ E_bad
    · rw [Set.indicator_of_mem hV]
      have hge0 : 0 ≤ (a / 2) * (defU (V ℓ) - δ_w) :=
        mul_nonneg (by linarith) (sub_nonneg.mpr hV)
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr hge0
    · rw [Set.indicator_of_notMem hV]
      exact (Real.exp_pos _).le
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
      dsimp only [f_fac]
      split_ifs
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
          ∏ ℓ' ∈ Finset.univ.erase ℓ, stapledLinkKer G s a U ℓ' (V ℓ') := by
        refine Finset.prod_congr rfl fun ℓ' hℓ' ↦ ?_
        have hne : ℓ' ≠ ℓ := (Finset.mem_erase.mp hℓ').1
        simp [f_fac, hne]
      rw [her]
      dsimp only [f_fac]
      simp only [↓reduceIte, mul_assoc]
    simp_rw [hprod_pt]
    unfold linkHaar4D
    have : IsProbabilityMeasure (probHaar G) := ⟨probHaar_univ G⟩
    rw [integral_fintype_pi_prod (probHaar G) f_fac hfac_c,
      ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ ℓ)]
    have her1 :
        (∏ ℓ' ∈ Finset.univ.erase ℓ, ∫ v : G, f_fac ℓ' v ∂(probHaar G)) = 1 := by
      refine Finset.prod_eq_one fun ℓ' hℓ' ↦ ?_
      have hne : ℓ' ≠ ℓ := (Finset.mem_erase.mp hℓ').1
      have hfeq : f_fac ℓ' = fun v ↦ stapledLinkKer G s a U ℓ' v := by
        funext v; simp [f_fac, hne]
      rw [hfeq]
      exact integral_stapledLinkKer G hs_cont a U ℓ'
    rw [her1, one_mul]
    congr 1; funext v; simp [f_fac]
  have hU_le : ∀ p : Plaquette4D Nf,
      (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p) ≤ δ_f :=
    fun p ↦ (hU p).le
  have hact_bds : ∀ v : G,
      a * (d : ℝ) - 128 * a * δ_f - 2 * a * defU v ≤ stapledLinkAct s a U ℓ v ∧
      stapledLinkAct s a U ℓ v ≤
        a * (d : ℝ) - (a / 2) * defU v + 64 * a * δ_f := fun v ↦ by
    rw [stapledLinkAct_def]
    have hcard_η : ((faceOffsets4D ℓ.2).card : ℝ) = 8 := by
      exact_mod_cast card_faceOffsets4D ℓ.2
    have hcard_σ : (Fintype.card (Equiv.Perm (Fin 4)) : ℝ) = 24 := by
      have hc : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by
        rw [Fintype.card_perm, Fintype.card_fin]; decide
      exact_mod_cast hc
    have hlo_term : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        (d : ℝ) - 128 * δ_f - 2 * defU v ≤
          s ((stapledPathHolonomy U ℓ η σ)⁻¹ * v) := fun η hη σ ↦ by
      let Γ := stapledPathHolonomy U ℓ η σ
      have hl := stapledPathHolonomy_corner_deficit_le R hNf hδf.le hU_le ℓ hη σ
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
      have hl := stapledPathHolonomy_corner_deficit_le R hNf hδf.le hU_le ℓ hη σ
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
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_η, hcard_σ]
            ring
        _ ≤ _ := Finset.sum_le_sum fun η hη ↦
            Finset.sum_le_sum fun σ _ ↦ hlo_term η hη σ
    have hsum_hi : (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          s ((stapledPathHolonomy U ℓ η σ)⁻¹ * v)) ≤
        192 * ((d : ℝ) - (1 / 2 : ℝ) * defU v + 64 * δ_f) := by
      calc (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            s ((stapledPathHolonomy U ℓ η σ)⁻¹ * v))
          ≤ ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4),
              ((d : ℝ) - (1 / 2 : ℝ) * defU v + 64 * δ_f) :=
            Finset.sum_le_sum fun η hη ↦
              Finset.sum_le_sum fun σ _ ↦ hhi_term η hη σ
        _ = 192 * ((d : ℝ) - (1 / 2 : ℝ) * defU v + 64 * δ_f) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_η, hcard_σ]
            ring
    have ha192 : 0 ≤ a / 192 := by positivity
    constructor
    · have hm := mul_le_mul_of_nonneg_left hsum_lo ha192
      linarith
    · have hm := mul_le_mul_of_nonneg_left hsum_hi ha192
      linarith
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
            s ((stapledPathHolonomy U ℓ η σ)⁻¹ * v) :=
        funext (stapledLinkAct_def s a U ℓ)
      rw [heq_a]
      exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
        continuous_finsetSum _ fun σ _ ↦ hs_cont.comp (continuous_const.mul continuous_id))
    have hshift_int : (∫ v : G, Real.exp (stapledLinkAct s a U ℓ v) ∂(probHaar G)) =
        ∫ g : G, Real.exp (stapledLinkAct s a U ℓ (L0 * g)) ∂(probHaar G) := by
      have hsm : AEStronglyMeasurable (fun v : G ↦ Real.exp (stapledLinkAct s a U ℓ v))
          (Measure.map (fun g : G ↦ L0 * g) (probHaar G)) := by
        rw [hmp.map_eq]
        exact hact_c.aestronglyMeasurable
      have hm := integral_map (μ := probHaar G) hmp.measurable.aemeasurable hsm
      rw [hmp.map_eq] at hm
      exact hm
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
        (probHaar G) :=
      (integrable_const _).indicator hBb_m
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
          dsimp only [r_b]
          rw [← div_eq_mul_inv]
          exact div_le_one_of_le₀ (by linarith) (by linarith)
        have h2a : 2 * a * ((d : ℝ) - s g) ≤ 2 := by nlinarith
        linarith
      · rw [Set.indicator_of_notMem hg]
        exact (Real.exp_pos _).le
    have hmono := integral_mono hint_ind hint_g hpt_ge
    rw [MeasureTheory.integral_indicator_const _ hBb_m, smul_eq_mul,
      MeasureTheory.measureReal_def] at hmono
    have hbm := hball r_b hrb_pos hrb_le1
    have hmul_bm := mul_le_mul_of_nonneg_right hbm
      (Real.exp_pos (a * (d : ℝ) - 128 * a * δ_f - 2)).le
    exact hmul_bm.trans hmono
  have hnum_le : (∫ v : G,
        Real.exp (stapledLinkAct s a U ℓ v) * h_ch v ∂(probHaar G)) ≤
      Real.exp (a * (d : ℝ) + 64 * a * δ_f - (a / 2) * δ_w) := by
    have : IsProbabilityMeasure (probHaar G) := ⟨probHaar_univ G⟩
    have hact_c : Continuous (fun v : G ↦ Real.exp (stapledLinkAct s a U ℓ v) * h_ch v) := by
      refine (Real.continuous_exp.comp ?_).mul hh_ch_c
      have heq_a : stapledLinkAct s a U ℓ =
          fun v ↦ (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            s ((stapledPathHolonomy U ℓ η σ)⁻¹ * v) :=
        funext (stapledLinkAct_def s a U ℓ)
      rw [heq_a]
      exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
        continuous_finsetSum _ fun σ _ ↦ hs_cont.comp (continuous_const.mul continuous_id))
    have hint_n : Integrable (fun v : G ↦ Real.exp (stapledLinkAct s a U ℓ v) * h_ch v)
        (probHaar G) :=
      hact_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpt_n : ∀ v : G,
        Real.exp (stapledLinkAct s a U ℓ v) * h_ch v ≤
          Real.exp (a * (d : ℝ) + 64 * a * δ_f - (a / 2) * δ_w) := fun v ↦ by
      dsimp only [h_ch]
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hhi := (hact_bds v).2
      linarith
    have hm := integral_mono hint_n (integrable_const _) hpt_n
    rw [integral_const, probReal_univ, one_smul] at hm
    exact hm
  have hker_int_le : (∫ v : G, stapledLinkKer G s a U ℓ v * h_ch v ∂(probHaar G)) ≤
      C_wire * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀) := by
    have hrew_k : (fun v : G ↦ stapledLinkKer G s a U ℓ v * h_ch v) =
        fun v ↦ (Real.exp (stapledLinkAct s a U ℓ v) * h_ch v) /
          stapledLinkNorm G s a U ℓ := by
      funext v; unfold stapledLinkKer; ring
    rw [hrew_k, integral_div]
    have hden_lb_pos : 0 < C_ball * r_b ^ m_L *
        Real.exp (a * (d : ℝ) - 128 * a * δ_f - 2) := by positivity
    have hdiv1 : (∫ v : G, Real.exp (stapledLinkAct s a U ℓ v) * h_ch v ∂(probHaar G)) /
          stapledLinkNorm G s a U ℓ ≤
        Real.exp (a * (d : ℝ) + 64 * a * δ_f - (a / 2) * δ_w) /
          (C_ball * r_b ^ m_L * Real.exp (a * (d : ℝ) - 128 * a * δ_f - 2)) := by
      have h1 := div_le_div_of_nonneg_right hnum_le (stapledLinkNorm_pos G hs_cont a U ℓ).le
      have h2 := div_le_div_of_nonneg_left
        (Real.exp_pos (a * (d : ℝ) + 64 * a * δ_f - (a / 2) * δ_w)).le hden_lb_pos hnorm_ge
      exact h1.trans h2
    have hdiv_simp : Real.exp (a * (d : ℝ) + 64 * a * δ_f - (a / 2) * δ_w) /
          (C_ball * r_b ^ m_L * Real.exp (a * (d : ℝ) - 128 * a * δ_f - 2)) =
        (Real.exp 2 / C_ball) * (1 + a) ^ m_L *
          Real.exp (192 * a * δ_f - (a / 2) * δ_w) := by
      dsimp only [r_b]
      rw [inv_pow]
      have hexp_split : Real.exp (a * (d : ℝ) + 64 * a * δ_f - (a / 2) * δ_w) =
          Real.exp (a * (d : ℝ) - 128 * a * δ_f - 2) * Real.exp 2 *
            Real.exp (192 * a * δ_f - (a / 2) * δ_w) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [hexp_split]
      have hne_e : Real.exp (a * (d : ℝ) - 128 * a * δ_f - 2) ≠ 0 := (Real.exp_pos _).ne'
      have hne_p : (1 + a) ^ m_L ≠ 0 := pow_ne_zero m_L (by linarith)
      field_simp [hCb_pos.ne', hne_e, hne_p]
    rw [hdiv_simp] at hdiv1
    have hexp_rate : Real.exp (192 * a * δ_f - (a / 2) * δ_w) ≤
        Real.exp (-(β₀ * c_w)) := by
      refine Real.exp_le_exp.mpr ?_
      dsimp only [a, c_w]
      nlinarith
    have h1a_le : (1 + a) ^ m_L ≤ (1 + a_ker) ^ m_L * β₀ ^ m_L := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by linarith) ?_ m_L
      dsimp only [a]
      nlinarith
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
        rw [← mul_pow]
        have hm := (div_le_iff₀ hfac_pos).mp hterm
        linarith
      have hcw2_pos : 0 < (c_w / 2) ^ m_L := pow_pos (by linarith) m_L
      have hβ_pow : β₀ ^ m_L ≤ C_poly * Real.exp ((c_w / 2) * β₀) := by
        have hinv : ((c_w / 2) ^ m_L)⁻¹ = (2 / c_w) ^ m_L := by
          rw [← inv_pow, inv_div]
        have hm := mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr hcw2_pos.le)
        rw [← mul_assoc, inv_mul_cancel₀ hcw2_pos.ne', one_mul, hinv] at hm
        dsimp only [C_poly]
        linarith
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
      have hc0 : 0 ≤ Real.exp 2 / C_ball := by positivity
      have hm1 := mul_le_mul h1a_le hexp_rate (Real.exp_pos _).le (by positivity)
      have hm2 := mul_le_mul_of_nonneg_left hm1 hc0
      linarith
    have hstep2 : (Real.exp 2 / C_ball) * ((1 + a_ker) ^ m_L * β₀ ^ m_L) *
          Real.exp (-(β₀ * c_w)) ≤
        C_wire * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀) := by
      have hc0 : 0 ≤ (Real.exp 2 / C_ball) * (1 + a_ker) ^ m_L := by positivity
      have hm := mul_le_mul_of_nonneg_left hpow_exp hc0
      dsimp only [C_wire]
      linarith
    exact hdiv1.trans (hstep1.trans hstep2)
  rw [hpi_eq] at hchern_le
  exact hchern_le.trans hker_int_le

/-- **`CCPW2b` (`iterTowerExpect4D_canonicalStepGoodEvent_compl_le`):**
    Unconditional Peierls + single-link wire exponential suppression of the entire one-step
    large-field complement `(canonicalStepGoodEvent L hNf δ_c r_sf)ᶜ`: across every compact
    connected simple Lie group `(G, L)`, every `0 < a_ker`, and every `0 < delta_f, delta_w` with
    `512 * delta_f <= delta_w`, there exist `C_lf > 0` and `c_lf > 0` (independent of `Nc`,
    `beta_0`, `delta_c`, and `r_sf`) such that across all base tori `Nc` and all `1 <= beta_0`:
    `iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc 1
      ((canonicalStepGoodEvent L hNf δ_c r_sf)ᶜ.indicator fun _ ↦ 1) ≤
        ((∏ μ, Nc μ : ℕ) : ℝ) * C_lf * Real.exp (-c_lf * β₀)`. -/
theorem iterTowerExpect4D_canonicalStepGoodEvent_compl_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker δ_f δ_w : ℝ} (ha : 0 < a_ker) (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (h512 : 512 * δ_f ≤ δ_w) :
    ∃ C_lf c_lf : ℝ, 0 < C_lf ∧ 0 < c_lf ∧
      ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {δ_c r_sf : ℝ},
        Real.sqrt (6112 * δ_f + 8 * δ_w) <
          frobLogRadius (carrierRange L) (isClosed_carrierRange L) →
        2 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_sf →
        64 * δ_f + 24 * δ_w ≤ δ_c →
        ∀ {β₀ : ℝ}, 1 ≤ β₀ →
          iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc 1
            ((canonicalStepGoodEvent L (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl)
              δ_c r_sf)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
            ((∏ μ : Fin 4, Nc μ : ℕ) : ℝ) * C_lf * Real.exp (-c_lf * β₀) := by
  obtain ⟨C_peierls, hCp_pos, hpeierls, _⟩ :=
    coarseBoltzmannLargeField_peierls_and_smallField_swapDefect_le G L hδf
  obtain ⟨C_wire, hCw_pos, hwire⟩ :=
    stapledBlockKer_wire_misalignment_le L ha hδf hδw h512
  let C_lf : ℝ := C_peierls + 4 * C_wire
  let c_lf : ℝ := min (δ_f / 2) ((1 / 16 : ℝ) * a_ker * δ_w)
  have hClf_pos : 0 < C_lf := by dsimp [C_lf]; positivity
  have hclf_pos : 0 < c_lf := lt_min (by positivity) (by positivity)
  refine ⟨C_lf, c_lf, hClf_pos, hclf_pos,
    fun Nc _ {δ_c r_sf} hdel hrsf hδc {β₀} hβ1 ↦ ?_⟩
  let Nf := scaleBox4D 1 Nc
  have hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ := fun _ ↦ rfl
  let s := L.carrier.wilsonPlaq
  let d := L.repDim
  let aSeq : ℕ → ℝ := fun _ ↦ a_ker * β₀
  have hs_cont : Continuous s := L.carrier.continuous_wilsonPlaq
  let E_good := canonicalStepGoodEvent L hNf δ_c r_sf
  have hEg_m : MeasurableSet E_good :=
    measurableSet_canonicalStepGoodEvent L hNf δ_c r_sf
  let S_sf := fineSmallFieldEvent s d δ_f Nf
  let S_lf := fineLargeFieldEvent s d δ_f Nf
  have hSsf_m : MeasurableSet S_sf :=
    (isOpen_fineSmallFieldEvent hs_cont d δ_f Nf).measurableSet
  let W_bad : Link4D Nc → Set ((Link4D Nc → G) × (Link4D Nf → G)) := fun ℓ ↦
    { p | p.2 ∈ S_sf ∧
      δ_w ≤ (d : ℝ) - s ((longTwoStep p.2 (dblSite4D ℓ.1) ℓ.2)⁻¹ * p.1 ℓ) }
  have hWbad_m : ∀ ℓ : Link4D Nc, MeasurableSet (W_bad ℓ) := fun ℓ ↦ by
    have hc : Continuous (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
        (d : ℝ) - s ((longTwoStep p.2 (dblSite4D ℓ.1) ℓ.2)⁻¹ * p.1 ℓ)) := by
      unfold longTwoStep
      let e1 : Link4D Nf := (dblSite4D (Nf := Nf) ℓ.1, ℓ.2)
      let e2 : Link4D Nf := (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2, ℓ.2)
      exact continuous_const.sub (hs_cont.comp
        ((((continuous_apply e1).comp continuous_snd).mul
          ((continuous_apply e2).comp continuous_snd)).inv.mul
          ((continuous_apply ℓ).comp continuous_fst)))
    exact (hSsf_m.preimage measurable_snd).inter
      (isClosed_Ici.measurableSet.preimage hc.measurable)
  have hpt_cov : ∀ p : (Link4D Nc → G) × (Link4D Nf → G),
      E_goodᶜ.indicator (fun _ ↦ (1 : ℝ)) p ≤
        S_lf.indicator (fun _ ↦ (1 : ℝ)) p.2 +
          ∑ ℓ : Link4D Nc, (W_bad ℓ).indicator (fun _ ↦ (1 : ℝ)) p := fun p ↦ by
    have hsum_nn : 0 ≤ ∑ ℓ : Link4D Nc, (W_bad ℓ).indicator (fun _ ↦ (1 : ℝ)) p := by
      refine Finset.sum_nonneg fun ℓ _ ↦ ?_
      by_cases h : p ∈ W_bad ℓ
      · rw [Set.indicator_of_mem h]; exact zero_le_one
      · rw [Set.indicator_of_notMem h]
    have hlf_nn : 0 ≤ S_lf.indicator (fun _ ↦ (1 : ℝ)) p.2 := by
      by_cases h : p.2 ∈ S_lf
      · rw [Set.indicator_of_mem h]; exact zero_le_one
      · rw [Set.indicator_of_notMem h]
    by_cases hp : p ∈ E_goodᶜ
    · rw [Set.indicator_of_mem hp]
      by_cases hU : p.2 ∈ S_sf
      · have hnot_all : ¬ ∀ ℓ : Link4D Nc,
            (d : ℝ) - s ((longTwoStep p.2 (dblSite4D ℓ.1) ℓ.2)⁻¹ * p.1 ℓ) < δ_w := by
          intro hall
          exact hp (canonicalCoarseChart_covers_smallPlaq_and_alignedWire
            L hNf hδf hδw hdel hrsf hδc hU hall)
        simp only [not_forall, not_lt] at hnot_all
        obtain ⟨ℓ₀, hℓ₀⟩ := hnot_all
        have hm0 : p ∈ W_bad ℓ₀ := ⟨hU, hℓ₀⟩
        have hle_sum : (1 : ℝ) ≤
            ∑ ℓ : Link4D Nc, (W_bad ℓ).indicator (fun _ ↦ (1 : ℝ)) p := by
          have hs0 := Finset.single_le_sum
            (f := fun ℓ : Link4D Nc ↦ (W_bad ℓ).indicator (fun _ ↦ (1 : ℝ)) p)
            (fun ℓ _ ↦ by
              by_cases h : p ∈ W_bad ℓ
              · rw [Set.indicator_of_mem h]; exact zero_le_one
              · rw [Set.indicator_of_notMem h])
            (Finset.mem_univ ℓ₀)
          rwa [Set.indicator_of_mem hm0] at hs0
        linarith
      · have hUlf : p.2 ∈ S_lf := hU
        rw [Set.indicator_of_mem hUlf]
        linarith
    · rw [Set.indicator_of_notMem hp]
      linarith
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
  have hpeierls_term : (∫ p : ScaleTower4D G Nc 1,
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p *
          (Prod.snd ⁻¹' S_lf : Set (ScaleTower4D G Nc 1)).indicator
            (fun _ ↦ (1 : ℝ)) p ∂(towerHaar4D G Nc 1)) ≤
      ((∏ μ : Fin 4, Nc μ : ℕ) : ℝ) * C_peierls * Real.exp (-(δ_f / 2) * β₀) *
        wilsonPartition4D G s β₀ Nf := by
    have hl := iterTowerExpect4D_indicator_topConfig_eq_ymExpect4D G hs_cont aSeq β₀ Nc 1
      hSsf_m.compl (continuous_const : Continuous fun _ : Link4D Nf → G ↦ (1 : ℝ))
    have hpre_eq : (fun p : ScaleTower4D G Nc 1 ↦
          (Prod.snd ⁻¹' S_lf : Set (ScaleTower4D G Nc 1)).indicator
            (fun _ ↦ (1 : ℝ)) p) =
        fun tr ↦ S_sfᶜ.indicator (fun _ ↦ (1 : ℝ)) (towerTopConfig 1 tr) := by
      funext p
      have htop : towerTopConfig 1 p = p.2 := rfl
      have hset : S_sfᶜ = S_lf := rfl
      rw [htop, hset]
      by_cases h : p.2 ∈ S_lf
      · have hp' : p ∈ (Prod.snd ⁻¹' S_lf : Set (ScaleTower4D G Nc 1)) := h
        rw [Set.indicator_of_mem hp', Set.indicator_of_mem h]
      · have hp' : p ∉ (Prod.snd ⁻¹' S_lf : Set (ScaleTower4D G Nc 1)) := h
        rw [Set.indicator_of_notMem hp', Set.indicator_of_notMem h]
    rw [← hpre_eq] at hl
    have hset_lf : S_sfᶜ = S_lf := rfl
    rw [hset_lf] at hl
    unfold iterTowerExpect4D at hl
    rw [hZ_eq] at hl
    have hnum_eq : (∫ p : ScaleTower4D G Nc 1,
          iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p *
            (Prod.snd ⁻¹' S_lf : Set (ScaleTower4D G Nc 1)).indicator
              (fun _ ↦ (1 : ℝ)) p ∂(towerHaar4D G Nc 1)) =
        ymExpect4D G s β₀ Nf (S_lf.indicator fun _ ↦ (1 : ℝ)) *
          wilsonPartition4D G s β₀ Nf :=
      (div_eq_iff hZ_pos.ne').mp hl
    rw [hnum_eq]
    have hcb_lf := hpeierls hNf (a_ker * β₀) hβ1
    have hcb_eq : (∫ V : Link4D Nc → G,
          coarseBoltzmannLargeField G (Nf := Nf) (Nc := Nc) s d δ_f (a_ker * β₀) β₀ V
          ∂(linkHaar4D G Nc)) =
        ymExpect4D G s β₀ Nf (S_lf.indicator fun _ ↦ (1 : ℝ)) *
          wilsonPartition4D G s β₀ Nf := by
      unfold coarseBoltzmannLargeField ymExpect4D
      rw [div_mul_cancel₀ _ hZ_pos.ne']
      let μ_c := linkHaar4D G Nc
      let μ_f := linkHaar4D G Nf
      have hprod_c : Continuous (fun q : (Link4D Nc → G) × (Link4D Nf → G) ↦
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a_ker * β₀) q.2 q.1 *
            wilsonBoltzmann4D s β₀ q.2) :=
        ((CovariantStapledBlockGauge4D.continuous_stapledBlockKer G
          (Nf := Nf) (Nc := Nc) hs_cont (a_ker * β₀)).comp
          (continuous_snd.prodMk continuous_fst)).mul
          ((continuous_wilsonBoltzmann4D G hs_cont β₀).comp continuous_snd)
      have hint_q : Integrable (fun q : (Link4D Nc → G) × (Link4D Nf → G) ↦
          S_lf.indicator
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a_ker * β₀) U q.1 *
              wilsonBoltzmann4D s β₀ U) q.2)
          (μ_c.prod μ_f) := by
        have : IsProbabilityMeasure μ_c := linkHaar4D_isProbabilityMeasure G Nc
        have : IsProbabilityMeasure μ_f := linkHaar4D_isProbabilityMeasure G Nf
        have heq_q : (fun q : (Link4D Nc → G) × (Link4D Nf → G) ↦
              S_lf.indicator
                (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a_ker * β₀) U q.1 *
                  wilsonBoltzmann4D s β₀ U) q.2) =
            (Prod.snd ⁻¹' S_lf).indicator
              (fun q ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a_ker * β₀) q.2 q.1 *
                wilsonBoltzmann4D s β₀ q.2) := by
          funext q
          by_cases h : q.2 ∈ S_lf
          · have hq : q ∈ (Prod.snd ⁻¹' S_lf :
                Set ((Link4D Nc → G) × (Link4D Nf → G))) := h
            rw [Set.indicator_of_mem h, Set.indicator_of_mem hq]
          · have hq : q ∉ (Prod.snd ⁻¹' S_lf :
                Set ((Link4D Nc → G) × (Link4D Nf → G))) := h
            rw [Set.indicator_of_notMem h, Set.indicator_of_notMem hq]
        rw [heq_q]
        exact (hprod_c.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).indicator
          (hSsf_m.compl.preimage measurable_snd)
      rw [MeasureTheory.integral_integral_swap hint_q]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
      dsimp only
      by_cases h : U ∈ S_lf
      · have h' : U ∈ fineLargeFieldEvent s d δ_f Nf := h
        simp_rw [Set.indicator_of_mem h']
        rw [integral_mul_const,
          CovariantStapledBlockGauge4D.integral_stapledBlockKer G hs_cont (a_ker * β₀) U,
          one_mul, Set.indicator_of_mem h, mul_one]
      · have h' : U ∉ fineLargeFieldEvent s d δ_f Nf := h
        simp_rw [Set.indicator_of_notMem h']
        rw [integral_zero, Set.indicator_of_notMem h, mul_zero]
    rw [← hcb_eq]
    exact hcb_lf
  have hwire_term : ∀ ℓ : Link4D Nc,
      (∫ p : ScaleTower4D G Nc 1,
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p *
          (W_bad ℓ).indicator (fun _ ↦ (1 : ℝ)) p ∂(towerHaar4D G Nc 1)) ≤
        C_wire * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀) *
          wilsonPartition4D G s β₀ Nf := fun ℓ ↦ by
    have hint_w := hint_ind (hWbad_m ℓ)
    let μ_c := linkHaar4D G Nc
    let μ_f := linkHaar4D G Nf
    change (∫ p : (Link4D Nc → G) × (Link4D Nf → G),
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p *
          (W_bad ℓ).indicator (fun _ ↦ (1 : ℝ)) p ∂(μ_c.prod μ_f)) ≤ _
    change Integrable (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p *
          (W_bad ℓ).indicator (fun _ ↦ (1 : ℝ)) p) (μ_c.prod μ_f) at hint_w
    rw [MeasureTheory.integral_prod_symm _ hint_w]
    have hslice_w : ∀ U : Link4D Nf → G,
        (∫ V : Link4D Nc → G,
          iterTowerBoltzmann4D G s aSeq β₀ Nc 1 (V, U) *
            (W_bad ℓ).indicator (fun _ ↦ (1 : ℝ)) (V, U) ∂μ_c) ≤
          (C_wire * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀)) *
            wilsonBoltzmann4D s β₀ U := fun U ↦ by
      by_cases hU : U ∈ S_sf
      · have hpt_V : (fun V : Link4D Nc → G ↦
              iterTowerBoltzmann4D G s aSeq β₀ Nc 1 (V, U) *
                (W_bad ℓ).indicator (fun _ ↦ (1 : ℝ)) (V, U)) =
            fun V ↦ wilsonBoltzmann4D s β₀ U *
              (stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a_ker * β₀) U V *
                { V' : Link4D Nc → G |
                  δ_w ≤ (d : ℝ) -
                    s ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * V' ℓ) }.indicator
                  (fun _ ↦ (1 : ℝ)) V) := by
          funext V
          change (1 * stapledBlockKer G (Nf := Nf) (Nc := Nc) s (a_ker * β₀) U V) *
              wilsonBoltzmann4D s β₀ U *
              (W_bad ℓ).indicator (fun _ ↦ (1 : ℝ)) (V, U) = _
          rw [one_mul]
          by_cases hV :
              δ_w ≤ (d : ℝ) - s ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * V ℓ)
          · have hm1 : (V, U) ∈ W_bad ℓ := ⟨hU, hV⟩
            have hm2 : V ∈ { V' : Link4D Nc → G |
                δ_w ≤ (d : ℝ) -
                  s ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * V' ℓ) } := hV
            rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]; ring
          · have hm1 : (V, U) ∉ W_bad ℓ := fun h ↦ hV h.2
            have hm2 : V ∉ { V' : Link4D Nc → G |
                δ_w ≤ (d : ℝ) -
                  s ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * V' ℓ) } := hV
            rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]; ring
        rw [hpt_V, integral_const_mul]
        have hw_u := hwire hNf hβ1 hU ℓ
        have hw_nn : 0 ≤ wilsonBoltzmann4D s β₀ U := (Real.exp_pos _).le
        exact (mul_le_mul_of_nonneg_left hw_u hw_nn).trans_eq (mul_comm _ _)
      · have hzero : (fun V : Link4D Nc → G ↦
              iterTowerBoltzmann4D G s aSeq β₀ Nc 1 (V, U) *
                (W_bad ℓ).indicator (fun _ ↦ (1 : ℝ)) (V, U)) = fun _ ↦ 0 := by
          funext V
          have hn : (V, U) ∉ W_bad ℓ := fun h ↦ hU h.1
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
    rw [integral_const_mul] at hmono
    exact hmono
  have hint_lhs := hint_ind hEg_m.compl
  have hSlf_m : MeasurableSet S_lf := hSsf_m.compl
  have hint_p := hint_ind (hSlf_m.preimage measurable_snd)
  have hint_sum : Integrable
      (fun p : ScaleTower4D G Nc 1 ↦
        ∑ ℓ : Link4D Nc,
          iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p *
            (W_bad ℓ).indicator (fun _ ↦ (1 : ℝ)) p)
      (towerHaar4D G Nc 1) :=
    MeasureTheory.integrable_finsetSum Finset.univ fun ℓ _ ↦ hint_ind (hWbad_m ℓ)
  have hmono_tot : (∫ p : ScaleTower4D G Nc 1,
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p *
          E_goodᶜ.indicator (fun _ ↦ (1 : ℝ)) p ∂(towerHaar4D G Nc 1)) ≤
      (∫ p : ScaleTower4D G Nc 1,
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p *
          (Prod.snd ⁻¹' S_lf : Set (ScaleTower4D G Nc 1)).indicator
            (fun _ ↦ (1 : ℝ)) p ∂(towerHaar4D G Nc 1)) +
      ∑ ℓ : Link4D Nc,
        ∫ p : ScaleTower4D G Nc 1,
          iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p *
            (W_bad ℓ).indicator (fun _ ↦ (1 : ℝ)) p ∂(towerHaar4D G Nc 1) := by
    have hsum_eq : (∑ ℓ : Link4D Nc,
          ∫ p : ScaleTower4D G Nc 1,
            iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p *
              (W_bad ℓ).indicator (fun _ ↦ (1 : ℝ)) p ∂(towerHaar4D G Nc 1)) =
        ∫ p : ScaleTower4D G Nc 1,
          ∑ ℓ : Link4D Nc,
            iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p *
              (W_bad ℓ).indicator (fun _ ↦ (1 : ℝ)) p ∂(towerHaar4D G Nc 1) :=
      (MeasureTheory.integral_finsetSum Finset.univ fun ℓ _ ↦ hint_ind (hWbad_m ℓ)).symm
    rw [hsum_eq, ← integral_add hint_p hint_sum]
    refine integral_mono hint_lhs (hint_p.add hint_sum) fun p ↦ ?_
    dsimp only
    have hB_nn : 0 ≤ iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p :=
      (mul_pos (iterTowerKerProd_pos G hs_cont aSeq Nc 1 p) (Real.exp_pos _)).le
    rw [← Finset.mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hpt_cov p) hB_nn
  have hcard_link : ((Finset.univ : Finset (Link4D Nc)).card : ℝ) =
      4 * ((∏ μ : Fin 4, Nc μ : ℕ) : ℝ) := by
    have hc : Fintype.card (Link4D Nc) = (∏ μ : Fin 4, Nc μ) * 4 := by
      unfold Link4D Site4D
      rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]
      simp [ZMod.card]
    have hcr : ((Finset.univ : Finset (Link4D Nc)).card : ℝ) =
        (((∏ μ : Fin 4, Nc μ) * 4 : ℕ) : ℝ) := by
      rw [Finset.card_univ, hc]
    rw [hcr, Nat.cast_mul]; push_cast; ring
  have hsum_wire : (∑ ℓ : Link4D Nc,
        ∫ p : ScaleTower4D G Nc 1,
          iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p *
            (W_bad ℓ).indicator (fun _ ↦ (1 : ℝ)) p ∂(towerHaar4D G Nc 1)) ≤
      4 * ((∏ μ : Fin 4, Nc μ : ℕ) : ℝ) * C_wire *
        Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀) *
          wilsonPartition4D G s β₀ Nf := by
    calc (∑ ℓ : Link4D Nc,
          ∫ p : ScaleTower4D G Nc 1,
            iterTowerBoltzmann4D G s aSeq β₀ Nc 1 p *
              (W_bad ℓ).indicator (fun _ ↦ (1 : ℝ)) p ∂(towerHaar4D G Nc 1))
        ≤ ∑ _ℓ : Link4D Nc,
            (C_wire * Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀) *
              wilsonPartition4D G s β₀ Nf) :=
          Finset.sum_le_sum fun ℓ _ ↦ hwire_term ℓ
      _ = 4 * ((∏ μ : Fin 4, Nc μ : ℕ) : ℝ) * C_wire *
            Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀) *
              wilsonPartition4D G s β₀ Nf := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_link]; ring
  have hexp_p : Real.exp (-(δ_f / 2) * β₀) ≤ Real.exp (-c_lf * β₀) := by
    refine Real.exp_le_exp.mpr ?_
    have hle : c_lf ≤ δ_f / 2 := min_le_left _ _
    have hβ0 : 0 ≤ β₀ := by linarith only [hβ1]
    exact mul_le_mul_of_nonneg_right (neg_le_neg hle) hβ0
  have hexp_w : Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀) ≤
      Real.exp (-c_lf * β₀) := by
    refine Real.exp_le_exp.mpr ?_
    have hle : c_lf ≤ (1 / 16 : ℝ) * a_ker * δ_w := min_le_right _ _
    have hβ0 : 0 ≤ β₀ := by linarith only [hβ1]
    exact mul_le_mul_of_nonneg_right (neg_le_neg hle) hβ0
  unfold iterTowerExpect4D
  rw [hZ_eq]
  refine (div_le_iff₀ hZ_pos).mpr ?_
  have hvol_nn : 0 ≤ ((∏ μ : Fin 4, Nc μ : ℕ) : ℝ) := Nat.cast_nonneg _
  calc (∫ tr : ScaleTower4D G Nc 1,
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 tr *
          E_goodᶜ.indicator (fun _ ↦ (1 : ℝ)) tr ∂(towerHaar4D G Nc 1))
      ≤ ((∏ μ : Fin 4, Nc μ : ℕ) : ℝ) * C_peierls *
          Real.exp (-(δ_f / 2) * β₀) * wilsonPartition4D G s β₀ Nf +
        4 * ((∏ μ : Fin 4, Nc μ : ℕ) : ℝ) * C_wire *
          Real.exp (-((1 / 16 : ℝ) * a_ker * δ_w) * β₀) *
          wilsonPartition4D G s β₀ Nf :=
        hmono_tot.trans (add_le_add hpeierls_term hsum_wire)
    _ ≤ ((∏ μ : Fin 4, Nc μ : ℕ) : ℝ) * C_peierls *
          Real.exp (-c_lf * β₀) * wilsonPartition4D G s β₀ Nf +
        4 * ((∏ μ : Fin 4, Nc μ : ℕ) : ℝ) * C_wire *
          Real.exp (-c_lf * β₀) * wilsonPartition4D G s β₀ Nf := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_p (mul_nonneg hvol_nn hCp_pos.le)) hZ_pos.le
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_w
              (by positivity : 0 ≤ 4 * ((∏ μ : Fin 4, Nc μ : ℕ) : ℝ) * C_wire)) hZ_pos.le
    _ = ((∏ μ : Fin 4, Nc μ : ℕ) : ℝ) * C_lf * Real.exp (-c_lf * β₀) *
          wilsonPartition4D G s β₀ Nf := by
        dsimp only [C_lf]; ring

/-!
## Section 3 (`CCPW3`): Global Continuity of `canonicalCondTentCenter` and Unconditional
   Full-Measure Sub-Gaussian + Exponential-Large-Field Tent-Dipole MGF Bound
-/

/-- Canonical chart-conditioned dipole center on `Link4D Nc → G`, evaluating `boxProbExpect` of
    `curvedBlockFibrePlaqDipole` around `canonicalCoarseBg hNf V` at every coarse configuration
    `V`. -/
def canonicalCondTentCenter
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (a β r_sf : ℝ) (W_p : Plaquette4D Nf → ℝ)
    (φ : Plaquette4D Nf → carrierRange L → ℝ) (V : Link4D Nc → G) : ℝ :=
  boxProbExpect (blockFibreDim L Nc Nf) (-r_sf) r_sf
    (stapledChartNegLogDensity L Nc Nf a β (canonicalCoarseBg hNf V) V)
    (curvedBlockFibrePlaqDipole L Nc Nf
      (nonTreeBgToGroupField L (canonicalCoarseBg hNf V)) W_p φ)

private lemma cont_boxIterIntegral_param_ccpw {P : Type*} [TopologicalSpace P] :
    ∀ (n : ℕ) (a b : ℝ) {h_j : P → (Fin n → ℝ) → ℝ},
      Continuous (Function.uncurry h_j) →
      Continuous (fun p : P ↦ boxIterIntegral n a b (h_j p))
  | 0, _, _, _, hhj => by
      dsimp only [boxIterIntegral]
      exact hhj.comp (Continuous.prodMk continuous_id continuous_const)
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
        cont_boxIterIntegral_param_ccpw d a b hh_next
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (p : P) (t : ℝ) ↦
          boxIterIntegral d a b (fun xs ↦ h_j p (Fin.cons t xs)))
        hstep a b

private lemma boxIterIntegral_nonneg_ccpw :
    ∀ (n : ℕ) {a b : ℝ} (_hab : a ≤ b) {f : (Fin n → ℝ) → ℝ},
      (∀ x : Fin n → ℝ, 0 ≤ f x) → 0 ≤ boxIterIntegral n a b f
  | 0, _, _, _, _, hf => hf _
  | d + 1, _, _, hab, _, hf => by
      dsimp only [boxIterIntegral]
      exact intervalIntegral.integral_nonneg hab fun x₀ _ ↦
        boxIterIntegral_nonneg_ccpw d hab (fun xs ↦ hf (Fin.cons x₀ xs))

private lemma boxIterIntegral_pos_ccpw :
    ∀ (n : ℕ) {a b : ℝ} (_hab : a < b) {f : (Fin n → ℝ) → ℝ},
      Continuous f → (∀ x : Fin n → ℝ, 0 < f x) → 0 < boxIterIntegral n a b f
  | 0, _, _, _, _, _, hf_pos => hf_pos _
  | d + 1, a, b, hab, f, hf_c, hf_pos => by
      dsimp only [boxIterIntegral]
      let g : ℝ → ℝ := fun x₀ ↦ boxIterIntegral d a b (fun xs ↦ f (Fin.cons x₀ xs))
      have h_unc : Continuous
          (Function.uncurry fun (x₀ : ℝ) (xs : Fin d → ℝ) ↦ f (Fin.cons x₀ xs)) := by
        refine hf_c.comp (continuous_pi fun idx ↦ ?_)
        refine Fin.cases ?_ (fun j ↦ ?_) idx
        · exact continuous_fst
        · exact (continuous_apply j).comp continuous_snd
      have hg_c : Continuous g := cont_boxIterIntegral_param_ccpw d a b h_unc
      have hg_pos : ∀ x₀ : ℝ, 0 < g x₀ := fun x₀ ↦
        boxIterIntegral_pos_ccpw d hab
          (h_unc.comp (Continuous.prodMk continuous_const continuous_id))
          (fun xs ↦ hf_pos (Fin.cons x₀ xs))
      exact intervalIntegral.integral_pos hab hg_c.continuousOn
        (fun x₀ _ ↦ (hg_pos x₀).le) ⟨a, Set.left_mem_Icc.mpr hab.le, hg_pos a⟩

private lemma continuous_plaquetteHolonomy4D_ccpw
    {G₀ : Type*} [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀]
    {Nf : Fin 4 → ℕ} (p : Plaquette4D Nf) :
    Continuous (fun U_H : Link4D Nf → G₀ ↦ plaquetteHolonomy4D U_H p) := by
  unfold plaquetteHolonomy4D; dsimp only
  exact (((continuous_apply (p.1, p.2.1.1)).mul
    (continuous_apply (shiftSite4D p.1 p.2.1.1, p.2.1.2))).mul
    (continuous_apply (shiftSite4D p.1 p.2.1.2, p.2.1.1)).inv).mul
    (continuous_apply (p.1, p.2.1.2)).inv

private lemma boxIterIntegral_sub_ccpw :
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
        cont_boxIterIntegral_param_ccpw d a b (hcons_c hc1)
      have hi2 : Continuous (fun x₀ : ℝ ↦
          boxIterIntegral d a b (fun xs ↦ f₂ (Fin.cons x₀ xs))) :=
        cont_boxIterIntegral_param_ccpw d a b (hcons_c hc2)
      have hpt : (fun x₀ : ℝ ↦
            boxIterIntegral d a b
              (fun xs ↦ f₁ (Fin.cons x₀ xs) - f₂ (Fin.cons x₀ xs))) =
          fun x₀ ↦
            boxIterIntegral d a b (fun xs ↦ f₁ (Fin.cons x₀ xs)) -
            boxIterIntegral d a b (fun xs ↦ f₂ (Fin.cons x₀ xs)) := by
        funext x₀
        exact boxIterIntegral_sub_ccpw d a b _ _
          ((hcons_c hc1).comp (Continuous.prodMk continuous_const continuous_id))
          ((hcons_c hc2).comp (Continuous.prodMk continuous_const continuous_id))
      rw [hpt]
      exact intervalIntegral.integral_sub
        (hi1.intervalIntegrable _ _) (hi2.intervalIntegrable _ _)

private lemma boxIterIntegral_const_mul_ccpw :
    ∀ (n : ℕ) (a b c : ℝ) (f : (Fin n → ℝ) → ℝ),
      boxIterIntegral n a b (fun x ↦ c * f x) =
        c * boxIterIntegral n a b f
  | 0, _, _, _, _ => rfl
  | d + 1, a, b, c, f => by
      dsimp only [boxIterIntegral]
      simp_rw [boxIterIntegral_const_mul_ccpw d a b c]
      exact intervalIntegral.integral_const_mul c _

private lemma abs_boxProbExpect_le_ccpw (n : ℕ) {a b B : ℝ} (hab : a < b)
    {W g : (Fin n → ℝ) → ℝ} (hW : Continuous W) (hg : Continuous g)
    (hgb : ∀ x : Fin n → ℝ, |g x| ≤ B) :
    |boxProbExpect n a b W g| ≤ B := by
  unfold boxProbExpect
  let w : (Fin n → ℝ) → ℝ := fun x ↦ Real.exp (-W x)
  have hw_c : Continuous w := Real.continuous_exp.comp hW.neg
  have hden_pos : 0 < boxIterIntegral n a b w :=
    boxIterIntegral_pos_ccpw n hab hw_c (fun _ ↦ Real.exp_pos _)
  have hup : boxIterIntegral n a b (fun x ↦ g x * w x) ≤
      B * boxIterIntegral n a b w := by
    have hnn := boxIterIntegral_nonneg_ccpw n hab.le
      (f := fun x ↦ B * w x - g x * w x)
      (fun x ↦ by
        have hwn := (Real.exp_pos (-W x)).le
        have hle := (abs_le.mp (hgb x)).2
        nlinarith)
    rw [boxIterIntegral_sub_ccpw n a b (fun x ↦ B * w x) (fun x ↦ g x * w x)
      (continuous_const.mul hw_c) (hg.mul hw_c),
      boxIterIntegral_const_mul_ccpw n a b B w] at hnn
    linarith
  have hlo : -(B * boxIterIntegral n a b w) ≤
      boxIterIntegral n a b (fun x ↦ g x * w x) := by
    have hnn := boxIterIntegral_nonneg_ccpw n hab.le
      (f := fun x ↦ g x * w x - (-B) * w x)
      (fun x ↦ by
        have hwn := (Real.exp_pos (-W x)).le
        have hge := (abs_le.mp (hgb x)).1
        nlinarith)
    rw [boxIterIntegral_sub_ccpw n a b (fun x ↦ g x * w x) (fun x ↦ (-B) * w x)
      (hg.mul hw_c) (continuous_const.mul hw_c),
      boxIterIntegral_const_mul_ccpw n a b (-B) w] at hnn
    linarith
  rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  exact abs_le.mpr ⟨hlo, hup⟩

private lemma continuous_lipschitz_frobNorm_ccpw
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ψ : carrierRange L → ℝ}
    (hψ_lip : ∀ u v : carrierRange L, |ψ u - ψ v| ≤ frobNorm (u.1.1 - v.1.1)) :
    Continuous ψ := by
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
  exact lt_of_le_of_lt (hψ_lip u u₀) hu

private lemma continuous_joint_blockFibreGroupField_ccpw
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    Continuous (fun q : (Link4D Nc → G) × (Fin (blockFibreDim L Nc Nf) → ℝ) ↦
      blockFibreGroupField L Nc Nf
        (nonTreeBgToGroupField L (canonicalCoarseBg hNf q.1)) q.2) := by
  have hbg_c : Continuous (fun V : Link4D Nc → G ↦
      nonTreeBgToGroupField L (canonicalCoarseBg hNf V)) := by
    refine continuous_pi fun e ↦ ?_
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · have heq : (fun V : Link4D Nc → G ↦
            nonTreeBgToGroupField L (canonicalCoarseBg hNf V) e) =
          fun V ↦ carrierOnto L (canonicalCoarseBg hNf V ⟨e, he⟩) := by
        funext V
        unfold nonTreeBgToGroupField extendTreeOne
        dsimp only
        rw [dite_eq_left he]
      rw [heq]
      exact (continuous_carrierOnto L).comp
        ((continuous_apply ⟨e, he⟩).comp (continuous_canonicalCoarseBg hNf))
    · have heq : (fun V : Link4D Nc → G ↦
            nonTreeBgToGroupField L (canonicalCoarseBg hNf V) e) =
          fun _ ↦ 1 := by
        funext V
        unfold nonTreeBgToGroupField extendTreeOne
        dsimp only
        rw [dite_eq_right he]
      rw [heq]
      exact continuous_const
  have hslice_c : ∀ k : Fin (Fintype.card (NonTreeLink4D Nc Nf)),
      Continuous (fun x : Fin (blockFibreDim L Nc Nf) → ℝ ↦
        WithLp.toLp 2 (coordBlockSlice x k)) :=
    fun k ↦ (EuclideanSpace.equiv (Fin (blockFibreLieDim L)) ℝ).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_apply _)
  refine continuous_pi fun e ↦ ?_
  by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · have heq : (fun q : (Link4D Nc → G) × (Fin (blockFibreDim L Nc Nf) → ℝ) ↦
          blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (canonicalCoarseBg hNf q.1)) q.2 e) =
        fun q ↦ nonTreeBgToGroupField L (canonicalCoarseBg hNf q.1) e *
          expEucl (carrierRange L) (isClosed_carrierRange L)
            (WithLp.toLp 2
              (coordBlockSlice q.2 (nonTreeIndexEquiv Nc Nf ⟨e, he⟩))) := by
      funext q
      unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
      dsimp only
      rw [dite_eq_left he]
    rw [heq]
    exact (((continuous_apply e).comp hbg_c).comp continuous_fst).mul
      ((continuous_expEucl (carrierRange L) (isClosed_carrierRange L)).comp
        ((hslice_c (nonTreeIndexEquiv Nc Nf ⟨e, he⟩)).comp continuous_snd))
  · have heq : (fun q : (Link4D Nc → G) × (Fin (blockFibreDim L Nc Nf) → ℝ) ↦
          blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (canonicalCoarseBg hNf q.1)) q.2 e) =
        fun q ↦ nonTreeBgToGroupField L (canonicalCoarseBg hNf q.1) e := by
      funext q
      unfold blockFibreGroupField blockFibreEuclField extendTreeZero
      rw [dite_eq_right he, expEucl_zero, mul_one]
    rw [heq]
    exact ((continuous_apply e).comp hbg_c).comp continuous_fst

private lemma continuous_joint_stapledChartNegLogDensity_ccpw
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) :
    Continuous (fun q : (Link4D Nc → G) × (Fin (blockFibreDim L Nc Nf) → ℝ) ↦
      stapledChartNegLogDensity L Nc Nf a β (canonicalCoarseBg hNf q.1) q.1 q.2) := by
  have hUx_c := continuous_joint_blockFibreGroupField_ccpw L hNf
  have hmPlaq_c : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  have hact_c : Continuous (fun q : (Link4D Nc → G) × (Fin (blockFibreDim L Nc Nf) → ℝ) ↦
      wilsonAction4D (matrixPlaq L) β
        (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (canonicalCoarseBg hNf q.1)) q.2)) := by
    unfold wilsonAction4D
    exact continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      hmPlaq_c.comp ((continuous_plaquetteHolonomy4D_ccpw p).comp hUx_c))
  have hVc_c : Continuous (fun V : Link4D Nc → G ↦
      fun ℓ : Link4D Nc ↦ carrierOnto L (V ℓ)) :=
    continuous_pi fun ℓ ↦ (continuous_carrierOnto L).comp (continuous_apply ℓ)
  have hker_c : Continuous (fun q : (Link4D Nc → G) × (Fin (blockFibreDim L Nc Nf) → ℝ) ↦
      stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
        (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (canonicalCoarseBg hNf q.1)) q.2)
        (fun ℓ ↦ carrierOnto L (q.1 ℓ))) :=
    (CovariantStapledBlockGauge4D.continuous_stapledBlockKer (carrierRange L)
      (Nf := Nf) (Nc := Nc) hmPlaq_c a).comp
      (hUx_c.prodMk (hVc_c.comp continuous_fst))
  have hslice_c : ∀ k : Fin (Fintype.card (NonTreeLink4D Nc Nf)),
      Continuous (fun x : Fin (blockFibreDim L Nc Nf) → ℝ ↦
        WithLp.toLp 2 (coordBlockSlice x k)) :=
    fun k ↦ (EuclideanSpace.equiv (Fin (blockFibreLieDim L)) ℝ).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_apply _)
  have hjac_c : Continuous (fun x : Fin (blockFibreDim L Nc Nf) → ℝ ↦
      ∑ k : Fin (Fintype.card (NonTreeLink4D Nc Nf)),
        Real.log (max ((1 / 2 : ℝ) ^ (blockFibreLieDim L))
          (haarExpJacobian (chartToLie (carrierRange L) (isClosed_carrierRange L)
            (WithLp.toLp 2 (coordBlockSlice x k)))))) := by
    refine continuous_finsetSum _ fun k _ ↦ ?_
    refine Continuous.log (continuous_const.max ?_) (fun _ ↦ ?_)
    · exact (continuous_jacEucl (carrierRange L) (isClosed_carrierRange L)).comp
        (hslice_c k)
    · exact (lt_of_lt_of_le
        (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (blockFibreLieDim L))
        (le_max_left _ _)).ne'
  unfold stapledChartNegLogDensity
  exact (hact_c.neg.sub
    (hker_c.log fun _ ↦ (stapledBlockKer_pos (carrierRange L) hmPlaq_c a _ _).ne')).sub
    (hjac_c.comp continuous_snd)

private lemma continuous_joint_curvedBlockFibrePlaqDipole_ccpw
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (W_p : Plaquette4D Nf → ℝ)
    (φ : Plaquette4D Nf → carrierRange L → ℝ)
    (hφ_lip : ∀ p u v, |φ p u - φ p v| ≤ frobNorm (u.1.1 - v.1.1)) :
    Continuous (fun q : (Link4D Nc → G) × (Fin (blockFibreDim L Nc Nf) → ℝ) ↦
      curvedBlockFibrePlaqDipole L Nc Nf
        (nonTreeBgToGroupField L (canonicalCoarseBg hNf q.1)) W_p φ q.2) := by
  have hUx_c := continuous_joint_blockFibreGroupField_ccpw L hNf
  unfold curvedBlockFibrePlaqDipole
  exact continuous_finsetSum _ fun p _ ↦
    continuous_const.mul
      ((continuous_lipschitz_frobNorm_ccpw L (hφ_lip p)).comp
        ((continuous_plaquetteHolonomy4D_ccpw p).comp hUx_c))

private lemma continuous_and_bdd_boxProbExpect_param_ccpw
    {P : Type*} [TopologicalSpace P] (D : ℕ) {r_sf : ℝ} (hrsf : 0 < r_sf)
    {W g : P → (Fin D → ℝ) → ℝ}
    (hW : Continuous (Function.uncurry W))
    (hg : Continuous (Function.uncurry g)) :
    Continuous (fun p : P ↦ boxProbExpect D (-r_sf) r_sf (W p) (g p)) ∧
    (∀ {B : ℝ}, (∀ p x, |g p x| ≤ B) →
      ∀ p : P, |boxProbExpect D (-r_sf) r_sf (W p) (g p)| ≤ B) := by
  have hexp_c : Continuous (fun q : P × (Fin D → ℝ) ↦ Real.exp (-W q.1 q.2)) :=
    Real.continuous_exp.comp hW.neg
  have hnum_c : Continuous (fun p : P ↦
      boxIterIntegral D (-r_sf) r_sf (fun x ↦ g p x * Real.exp (-W p x))) :=
    cont_boxIterIntegral_param_ccpw D (-r_sf) r_sf (hg.mul hexp_c)
  have hden_c : Continuous (fun p : P ↦
      boxIterIntegral D (-r_sf) r_sf (fun x ↦ Real.exp (-W p x))) :=
    cont_boxIterIntegral_param_ccpw D (-r_sf) r_sf hexp_c
  have hlt : -r_sf < r_sf := by linarith
  have hden_pos : ∀ p : P,
      0 < boxIterIntegral D (-r_sf) r_sf (fun x ↦ Real.exp (-W p x)) := fun p ↦
    boxIterIntegral_pos_ccpw D hlt
      (hexp_c.comp (Continuous.prodMk continuous_const continuous_id))
      (fun _ ↦ Real.exp_pos _)
  refine ⟨?_, fun {B} hgb p ↦
    abs_boxProbExpect_le_ccpw D hlt
      (hW.comp (Continuous.prodMk continuous_const continuous_id))
      (hg.comp (Continuous.prodMk continuous_const continuous_id))
      (hgb p)⟩
  have heq : (fun p : P ↦ boxProbExpect D (-r_sf) r_sf (W p) (g p)) =
      fun p ↦ boxIterIntegral D (-r_sf) r_sf (fun x ↦ g p x * Real.exp (-W p x)) /
        boxIterIntegral D (-r_sf) r_sf (fun x ↦ Real.exp (-W p x)) := rfl
  rw [heq]
  exact hnum_c.div hden_c (fun p ↦ (hden_pos p).ne')

/-- Global continuity and uniform boundedness of `canonicalCondTentCenter` on `Link4D Nc → G`. -/
theorem continuous_canonicalCondTentCenter
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (a β : ℝ) {r_sf : ℝ} (hrsf : 0 < r_sf)
    (W_p : Plaquette4D Nf → ℝ)
    (φ : Plaquette4D Nf → carrierRange L → ℝ)
    (hφ_lip : ∀ p u v, |φ p u - φ p v| ≤ frobNorm (u.1.1 - v.1.1)) :
    Continuous (canonicalCondTentCenter L hNf a β r_sf W_p φ) ∧
    (∀ {M_φ : ℝ}, 0 ≤ M_φ → (∀ p u, |φ p u| ≤ M_φ) →
      ∀ V : Link4D Nc → G,
        |canonicalCondTentCenter L hNf a β r_sf W_p φ V| ≤
          M_φ * ∑ p : Plaquette4D Nf, |W_p p|) := by
  have hWs_c := continuous_joint_stapledChartNegLogDensity_ccpw L hNf a β
  have hdip_c := continuous_joint_curvedBlockFibrePlaqDipole_ccpw L hNf W_p φ hφ_lip
  obtain ⟨hc, hbdd⟩ :=
    continuous_and_bdd_boxProbExpect_param_ccpw (blockFibreDim L Nc Nf) hrsf
      (W := fun V x ↦ stapledChartNegLogDensity L Nc Nf a β (canonicalCoarseBg hNf V) V x)
      (g := fun V x ↦ curvedBlockFibrePlaqDipole L Nc Nf
        (nonTreeBgToGroupField L (canonicalCoarseBg hNf V)) W_p φ x)
      hWs_c hdip_c
  refine ⟨hc, fun {M_φ} _hMφ hφ_bdd V ↦ hbdd (fun _ x ↦ ?_) V⟩
  unfold curvedBlockFibrePlaqDipole
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun p _ ↦ ?_)
  rw [abs_mul, mul_comm M_φ |W_p p|]
  exact mul_le_mul_of_nonneg_left (hφ_bdd p _) (abs_nonneg _)

/-- **`CCPW3` (`iterTowerExpect4D_fullMeasure_canonical_tent_mgf_bound`):**
    **Unconditional full-measure** one-step sub-Gaussian + exponential-large-field tent-dipole MGF
    bound (no indicator restriction on the LHS, zero open analytic/Herbst/moment/LSI premises!):
    welding `CCPW1` (`canonicalCoarseBg`, `r_align = 0`, fine-plaquette inheritance, single-chart
    coverage), `CCPW2` (Peierls + single-link wire exponential suppression), and Module 22 `MIST3d`
    (`ymExpect4D_oneStep_toron_tent_small_large_mgf_bound`) yields across all `1 <= beta_min <=
    beta_0`, all `1 <= R`, all base tori `Nc`, and all `M_phi`-bounded `1`-Lipschitz class
    observables `phi`:
    `iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc 1
      (fun p ↦ exp(t * (latticeCurvedPlaqDipole4D L W_p φ p.2 - E_cond p.1))) ≤
        exp(((c_dip * (R^4)⁻¹) / 2) * t ^ 2) +
        |Nc| * C_lf * exp(|t| * (2 * M_φ * ∑_p |W_p p|) - c_lf * β₀)`. -/
theorem iterTowerExpect4D_fullMeasure_canonical_tent_mgf_bound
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
            Real.sqrt (2 * (64 * δ_f + 24 * δ_w)) / 2 ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        ∃ C_lf c_lf : ℝ, 0 < C_lf ∧ 0 < c_lf ∧
          ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
            {C_W β_min β₀ M_φ : ℝ} {R : ℕ},
            0 < C_W → 1 ≤ R →
            1 ≤ β_min → β_min ≤ β₀ → 0 ≤ M_φ →
            ∀ (W_tent : SiteZ4 → ℝ)
              (W_p : Plaquette4D (scaleBox4D 1 Nc) → ℝ)
              (φ : Plaquette4D (scaleBox4D 1 Nc) → carrierRange L → ℝ),
              (∀ z ∈ boxZ4 (2 * R + 1), |W_tent z| ≤ C_W / ((R : ℝ) ^ 4)) →
              (∑ p : Plaquette4D (scaleBox4D 1 Nc), (W_p p) ^ 2) ≤
                6 * ∑ z ∈ boxZ4 (2 * R + 1), (W_tent z) ^ 2 →
              (∀ p h u, φ p (h * u * h⁻¹) = φ p u) →
              (∀ p u v, |φ p u - φ p v| ≤ frobNorm (u.1.1 - v.1.1)) →
              (∀ p u, |φ p u| ≤ M_φ) →
              let E_cond := canonicalCondTentCenter L (Nf := scaleBox4D 1 Nc)
                (fun _ ↦ rfl) (a_ker * β₀) β₀ r_sf W_p φ
              let c_dip : ℝ := 11063808 * C_W ^ 2 / kappaStapledChart L a_ker β_min
              ∀ t : ℝ,
                iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc 1
                    (fun p ↦ Real.exp (t *
                      (latticeCurvedPlaqDipole4D L W_p φ p.2 - E_cond p.1))) ≤
                  Real.exp (((c_dip * ((R : ℝ) ^ 4)⁻¹) / 2) * t ^ 2) +
                    ((∏ μ : Fin 4, Nc μ : ℕ) : ℝ) * C_lf *
                      Real.exp
                        (|t| * (2 * M_φ * ∑ p : Plaquette4D (scaleBox4D 1 Nc), |W_p p|) -
                          c_lf * β₀) := by
  obtain ⟨r_0, hr0_pos, hr0_lt, hr0_100, hmist⟩ :=
    ymExpect4D_oneStep_toron_tent_small_large_mgf_bound L
  refine ⟨r_0, hr0_pos, hr0_lt, hr0_100,
    fun {a_ker δ_f δ_w r_sf} ha ha_max hδf hδw hrsf h512 hdel hcov hrm hcap ↦ ?_⟩
  obtain ⟨C_lf, c_lf, hClf_pos, hclf_pos, hlf_bd⟩ :=
    iterTowerExpect4D_canonicalStepGoodEvent_compl_le L ha hδf hδw h512
  refine ⟨C_lf, c_lf, hClf_pos, hclf_pos,
    fun Nc _ {C_W β_min β₀ M_φ R} hCW hR1 hβ1 hβge hMφ W_tent W_p φ
      hWt hWp hφc hφl hφb ↦ ?_⟩
  let Nf := scaleBox4D 1 Nc
  have hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ := fun _ ↦ rfl
  let δ_c : ℝ := 64 * δ_f + 24 * δ_w
  have hδc_nn : 0 ≤ δ_c := by dsimp [δ_c]; positivity
  let r_plaq : ℝ := Real.sqrt (2 * δ_c) / 2
  have hrplaq_nn : 0 ≤ r_plaq := by dsimp [r_plaq]; positivity
  let G_coarse := fineSmallFieldEvent L.carrier.wilsonPlaq L.repDim δ_c Nc
  have hGc_m : MeasurableSet G_coarse :=
    (isOpen_fineSmallFieldEvent L.carrier.continuous_wilsonPlaq
      L.repDim δ_c Nc).measurableSet
  let E_canon := canonicalStepGoodEvent L hNf δ_c r_sf
  have hEc_m : MeasurableSet E_canon :=
    measurableSet_canonicalStepGoodEvent L hNf δ_c r_sf
  obtain ⟨hE_cont, hE_bdd⟩ :=
    continuous_canonicalCondTentCenter L hNf (a_ker * β₀) β₀ hrsf W_p φ hφl
  let E_cond := canonicalCondTentCenter L hNf (a_ker * β₀) β₀ r_sf W_p φ
  have hplaq_bg : ∀ V ∈ G_coarse, ∀ p : Plaquette4D Nf,
      frobNorm ((plaquetteHolonomy4D
        (nonTreeBgToGroupField L (canonicalCoarseBg hNf V)) p).1.1 - 1) ≤
        2 * r_plaq := fun V hV p ↦ by
    have h1 := canonicalCoarseBg_plaquette_frobNorm_le L hNf hδc_nn hV p
    dsimp only [r_plaq]
    linarith
  have halign_bg : ∀ V ∈ G_coarse, ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool),
      η ∈ faceOffsets4D ℓ.2 →
      ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy
          (nonTreeBgToGroupField L (canonicalCoarseBg hNf V)) ℓ η σ)⁻¹ *
          carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * (0 : ℝ) :=
    fun V _ ℓ η hη σ ↦ by
      rw [(canonicalCoarseBg_stapledPathHolonomy_eq L hNf V ℓ hη σ).2]
      norm_num
  have hcap0 : 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + 0 ≤
      sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) := by
    dsimp only [r_plaq, δ_c]; linarith
  intro _E_cond _c_dip t
  have hone := hmist Nc G_coarse (canonicalCoarseBg hNf) W_tent W_p φ E_cond
    ha ha_max (by linarith : 0 ≤ β_min) hβge hrsf hrplaq_nn le_rfl hCW hR1 hrm
    hGc_m hEc_m hplaq_bg halign_bg hcap0 hWt hWp hφc hφl (fun _ _ ↦ rfl) hE_cont t
  let B_obs : ℝ := 2 * M_φ * ∑ p : Plaquette4D Nf, |W_p p|
  have hdip_bdd : ∀ U : Link4D Nf → G,
      |latticeCurvedPlaqDipole4D L W_p φ U| ≤
        M_φ * ∑ p : Plaquette4D Nf, |W_p p| := fun U ↦ by
    unfold latticeCurvedPlaqDipole4D
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [abs_mul, mul_comm M_φ |W_p p|]
    exact mul_le_mul_of_nonneg_left (hφb p _) (abs_nonneg _)
  let aSeq : ℕ → ℝ := fun _ ↦ a_ker * β₀
  have hs_cont : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have : IsProbabilityMeasure (towerHaar4D G Nc 1) := instIsProbTowerHaar4D G Nc 1
  have hB_c : Continuous (iterTowerBoltzmann4D G L.carrier.wilsonPlaq aSeq β₀ Nc 1) :=
    (continuous_iterTowerKerProd G hs_cont aSeq Nc 1).mul
      ((continuous_wilsonBoltzmann4D G hs_cont β₀).comp (continuous_towerTopConfig 1))
  have hφ_c : ∀ p : Plaquette4D Nf, Continuous (φ p) := fun p ↦ by
    rw [continuous_iff_continuousAt]
    intro u₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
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
  let F_exp : ScaleTower4D G Nc 1 → ℝ := fun p ↦
    Real.exp (t * (latticeCurvedPlaqDipole4D L W_p φ p.2 - E_cond p.1))
  have hFexp_c : Continuous F_exp :=
    Real.continuous_exp.comp
      (continuous_const.mul ((hdipU_c.comp continuous_snd).sub (hE_cont.comp continuous_fst)))
  have htail_le : iterTowerExpect4D G L.carrier.wilsonPlaq aSeq β₀ Nc 1
        (E_canonᶜ.indicator F_exp) ≤
      Real.exp (|t| * B_obs) *
        iterTowerExpect4D G L.carrier.wilsonPlaq aSeq β₀ Nc 1
          (E_canonᶜ.indicator fun _ ↦ (1 : ℝ)) := by
    unfold iterTowerExpect4D
    have hZ_pos : 0 < ∫ tr : ScaleTower4D G Nc 1,
        iterTowerBoltzmann4D G L.carrier.wilsonPlaq aSeq β₀ Nc 1 tr ∂(towerHaar4D G Nc 1) := by
      rw [iterTowerBoltzmann4D_partition_eq G hs_cont aSeq β₀ Nc 1]
      exact wilsonPartition4D_pos G hs_cont β₀ Nf
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    rw [← integral_const_mul]
    have hint1 : Integrable (fun p : ScaleTower4D G Nc 1 ↦
        iterTowerBoltzmann4D G L.carrier.wilsonPlaq aSeq β₀ Nc 1 p *
          E_canonᶜ.indicator F_exp p) (towerHaar4D G Nc 1) := by
      have heq : (fun p : ScaleTower4D G Nc 1 ↦
            iterTowerBoltzmann4D G L.carrier.wilsonPlaq aSeq β₀ Nc 1 p *
              E_canonᶜ.indicator F_exp p) =
          E_canonᶜ.indicator
            (fun p ↦
              iterTowerBoltzmann4D G L.carrier.wilsonPlaq aSeq β₀ Nc 1 p * F_exp p) := by
        funext p
        by_cases h : p ∈ E_canonᶜ
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
      rw [heq]
      exact ((hB_c.mul hFexp_c).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator hEc_m.compl
    have hint2 : Integrable (fun p : ScaleTower4D G Nc 1 ↦
        Real.exp (|t| * B_obs) *
          (iterTowerBoltzmann4D G L.carrier.wilsonPlaq aSeq β₀ Nc 1 p *
            E_canonᶜ.indicator (fun _ ↦ (1 : ℝ)) p)) (towerHaar4D G Nc 1) := by
      have heq : (fun p : ScaleTower4D G Nc 1 ↦
            iterTowerBoltzmann4D G L.carrier.wilsonPlaq aSeq β₀ Nc 1 p *
              E_canonᶜ.indicator (fun _ ↦ (1 : ℝ)) p) =
          E_canonᶜ.indicator (iterTowerBoltzmann4D G L.carrier.wilsonPlaq aSeq β₀ Nc 1) := by
        funext p
        by_cases h : p ∈ E_canonᶜ
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
      have hi_b : Integrable (fun p : ScaleTower4D G Nc 1 ↦
          iterTowerBoltzmann4D G L.carrier.wilsonPlaq aSeq β₀ Nc 1 p *
            E_canonᶜ.indicator (fun _ ↦ (1 : ℝ)) p) (towerHaar4D G Nc 1) := by
        rw [heq]
        exact (hB_c.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).indicator hEc_m.compl
      exact hi_b.const_mul _
    refine integral_mono hint1 hint2 fun p ↦ ?_
    dsimp only
    have hB_nn : 0 ≤ iterTowerBoltzmann4D G L.carrier.wilsonPlaq aSeq β₀ Nc 1 p :=
      (mul_pos (iterTowerKerProd_pos G hs_cont aSeq Nc 1 p) (Real.exp_pos _)).le
    by_cases hp : p ∈ E_canonᶜ
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, mul_one,
        mul_comm (Real.exp (|t| * B_obs))]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB_nn
      have habs_diff : |latticeCurvedPlaqDipole4D L W_p φ p.2 - E_cond p.1| ≤ B_obs := by
        have h1 := abs_sub (latticeCurvedPlaqDipole4D L W_p φ p.2) (E_cond p.1)
        have h2 := hdip_bdd p.2
        have h3 := hE_bdd hMφ hφb p.1
        dsimp only [B_obs]
        linarith
      calc t * (latticeCurvedPlaqDipole4D L W_p φ p.2 - E_cond p.1)
          ≤ |t * (latticeCurvedPlaqDipole4D L W_p φ p.2 - E_cond p.1)| := le_abs_self _
        _ = |t| * |latticeCurvedPlaqDipole4D L W_p φ p.2 - E_cond p.1| := abs_mul _ _
        _ ≤ |t| * B_obs := mul_le_mul_of_nonneg_left habs_diff (abs_nonneg t)
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, mul_zero, mul_zero]
  have hlf1 := hlf_bd Nc hdel hcov (le_refl δ_c) (le_trans hβ1 hβge)
  have hm_lf := mul_le_mul_of_nonneg_left hlf1 (Real.exp_pos (|t| * B_obs)).le
  have hexp_comb : Real.exp (|t| * B_obs) *
        (((∏ μ : Fin 4, Nc μ : ℕ) : ℝ) * C_lf * Real.exp (-c_lf * β₀)) =
      ((∏ μ : Fin 4, Nc μ : ℕ) : ℝ) * C_lf *
        Real.exp (|t| * B_obs - c_lf * β₀) := by
    have heq : Real.exp (|t| * B_obs - c_lf * β₀) =
        Real.exp (|t| * B_obs) * Real.exp (-c_lf * β₀) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [heq]; ring
  rw [hexp_comb] at hm_lf
  have hone' : iterTowerExpect4D G L.carrier.wilsonPlaq aSeq β₀ Nc 1 F_exp ≤
      Real.exp (((_c_dip * ((R : ℝ) ^ 4)⁻¹) / 2) * t ^ 2) +
        iterTowerExpect4D G L.carrier.wilsonPlaq aSeq β₀ Nc 1
          (E_canonᶜ.indicator F_exp) := hone
  exact hone'.trans (add_le_add le_rfl (htail_le.trans hm_lf))

end

end Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
