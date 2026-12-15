import Aperanton.SymanzikRectDominationAndDressedCutoffRemoval4D

set_option linter.style.header false

/-!
# Zero-Gribov Local Non-Tree Background, Volume-Uniform Chart Localization, and
  Euclidean Saddle Split (`UNB §58`, stake `0f38da3737`)

Preregistered in `DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`,
Section 58 (`0f38da3737`), strictly before any code in this file was written.

Section 53 (`BalabanThreeZoneCutoffAndDressedAnnulus4D`) reduced the Balaban UV step to the
three-zone small-field `L¹` matching `hsmall_l1` of `stepStapledWeight (χ_f * B_f)` against
`zV * B_c`, while Section 37 (`FaithfulCurvedSaddleIntegralAndDeckDet4D`, `FCSI2b`) proved the
exact `49 |Nc|`-bond Euclidean Lie-algebra pullback `faithfulNonTreeSaddlePullback` around any
non-tree background `W_sad`.

This module supplies the exact zero-Gribov, zero-global-gauge-fixing geometric bridge from the
compact-group stapled Haar integral `stepStapledWeight` directly into `FCSI2b`:

1. **`NTCL1`:** Explicit local non-tree background `coarseBlockBg hNf V : NonTreeLink4D Nc Nf → G`
   (`= 1` on all `17 |Nc|` interior non-tree bonds `η μ = false`, `= V (x, μ)` on all `32 |Nc|`
   cell-exit bonds `η μ = true`), proving `stapledPathHolonomy (extendTreeOne (coarseBlockBg V))
   ℓ η σ = V ℓ` identically across all `192` stapled paths and proving unconditionally that every
   interior bond of a tree-fixed small-field configuration `U = extendTreeOne W` satisfies
   `frobNorm (F.rep.ρ (U (blockSite4D x η, μ)) - 1) ≤ 3 * √(2 * δ_f)`.
2. **`NTCL2`:** Exact cell-exit bond localization via `NTCL1` + `CSFP1d` (`≤ 9 * √(2 * δ_f) +`
   coarse-link mismatch) and unconditional `FCSI2` exterior-`expBall` implication forcing some
   coarse link `ℓ` to obey `(3 / 8) * r_w ≤ frobNorm (ρ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ *
   V ℓ) - 1)` whenever `144 * √δ_f ≤ r_w`.
3. **`NTCL3`:** Exact zero-Gribov pointwise decomposition
   `stepStapledWeight = stepStapledChartPart + stepStapledNonChartTail` via
   `integral_linkHaar4D_eq_nonTree_integral` and `FCSI2b`, plus the unconditional global
   `L¹(linkHaar4D G Nc)` non-chart tail Peierls bound
   `4 * |Site4D Nc| * (haarBumpMass G F (r_w / 12))⁻¹ * exp(-(a₀ * r_w^2 / 40)) * ∫ W_cut`.
4. **`NTCL4`:** Self-consistent three-zone `L¹` bootstrap `threeZone_chartBootstrap_l1_le`
   reducing `BTZC` `hsmall_l1` directly to the pure Euclidean Lie-algebra integral
   `stepStapledChartPart` with zero `hflf` and zero assumption on `Z_f / Z_c`.

`W = 0` on classical intra-block spanning-tree axial gauge fixing, Frobenius-norm triangle
localization, Fubini product integration, and `FCSI2b` Euclidean Lie-algebra pullback.

## From which hypotheses

Each statement takes the hypotheses it names.  `NTCL3` keeps the linear volume prefactor
`4 * |Site4D Nc|` of the union bound over the coarse links.  In `NTCL4` the bound of the
Euclidean saddle integral `stepStapledChartPart` against `zV * B_c` (the number `δ_chart`), the
annulus ratio `δ_ann`, the outer mismatch bound and the bound of the tail outside the chart are
hypotheses.

## Origin

A text of the working directory of 2026-11-26, the tenth of a chain of seventeen texts: folder
`STDLIB/build/aperanton/exothen2/unify/integrate_2026-11-26/stack`, file
`NonTreeChartLocalizationAndSaddleSplit4D.lean`.  As found it did not compile (23 errors on the
repaired texts below it).  The repairs of 2026-12-14 are in proof bodies (the scripts
`chain_generic2.cjs`, `chain10_fix1.cjs`, `chain10_fix2.cjs`, folder
`STDLIB/build/aperanton/exothen2/unify/hand_20261210b/chain`): a site equation in the form of
the block bijection, the axis of a case written as a numeral before a linear step, facts
restated in a local name before a rewrite, the stapled path as the interior bond times the exit
bond, the continuity of the background by its two cases, the fine sides not zero from the
doubling, a swap of two integrals with its function given, and a decomposition by a rewrite
and `ring` in the place of a linear step.  Every statement is as found.
-/

set_option autoImplicit false

namespace Aperanton.NonTreeChartLocalizationAndSaddleSplit4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CarrierSmallBallRate4D Aperanton.DressedBlockedTheory4D
open Aperanton.LieExpHaarJacobian4D Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.UVMultiscalePolymerDescent4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.CoarseSmallFieldCutoffAndPeierlsMismatch4D
open Aperanton.BalabanThreeZoneCutoffAndDressedAnnulus4D

noncomputable section

/-! ## Section 1 (`NTCL1`): Local Non-Tree Background and Tree-Fixed Interior Localization -/

section NTCL1

private def repUnitary_ntcl {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) : Matrix.unitaryGroup (Fin d) ℂ :=
  ⟨F.rep.ρ g, ⟨F.rep.ρ_conjTranspose_mul g, F.rep.ρ_unitary g⟩⟩

private lemma rep_inv_eq_ntcl {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) :
    F.rep.ρ g * F.rep.ρ g⁻¹ = 1 ∧ F.rep.ρ g⁻¹ * F.rep.ρ g = 1 :=
  ⟨by rw [← F.rep.ρ_mul, mul_inv_cancel, F.rep.ρ_one],
   by rw [← F.rep.ρ_mul, inv_mul_cancel, F.rep.ρ_one]⟩

private lemma frobNorm_rep_mul_left_ntcl {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (F.rep.ρ g * A) = frobNorm A :=
  frobNorm_unitary_mul_left (repUnitary_ntcl F g) A

private lemma frobNorm_rep_mul_right_ntcl {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (A : Matrix (Fin d) (Fin d) ℂ) (g : G) :
    frobNorm (A * F.rep.ρ g) = frobNorm A :=
  frobNorm_unitary_mul_right A (repUnitary_ntcl F g)

private lemma frobNorm_rep_sub_one_inv_ntcl {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) :
    frobNorm (F.rep.ρ g⁻¹ - 1) = frobNorm (F.rep.ρ g - 1) := by
  have heq : F.rep.ρ g * (F.rep.ρ g⁻¹ - 1) = 1 - F.rep.ρ g := by
    rw [mul_sub, mul_one, (rep_inv_eq_ntcl F g).1]
  rw [← frobNorm_rep_mul_left_ntcl F g (F.rep.ρ g⁻¹ - 1), heq, frobNorm_sub_rev]

private lemma frobNorm_rep_sub_one_conj_ntcl {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (h g : G) :
    frobNorm (F.rep.ρ (h * g * h⁻¹) - 1) = frobNorm (F.rep.ρ g - 1) := by
  have heq : F.rep.ρ (h * g * h⁻¹) - 1 = F.rep.ρ h * (F.rep.ρ g - 1) * F.rep.ρ h⁻¹ := by
    rw [F.rep.ρ_mul, F.rep.ρ_mul, mul_sub, sub_mul, mul_one, (rep_inv_eq_ntcl F h).1]
  rw [heq, frobNorm_rep_mul_right_ntcl F _ h⁻¹, frobNorm_rep_mul_left_ntcl F h _]

private lemma frobNorm_rep_sub_one_mul_le_ntcl {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g h : G) :
    frobNorm (F.rep.ρ (g * h) - 1) ≤ frobNorm (F.rep.ρ g - 1) + frobNorm (F.rep.ρ h - 1) := by
  have heq : F.rep.ρ (g * h) - 1 = F.rep.ρ g * (F.rep.ρ h - 1) + (F.rep.ρ g - 1) := by
    rw [F.rep.ρ_mul, mul_sub, mul_one]; abel
  rw [heq]
  have h1 := frobNorm_add_le (F.rep.ρ g * (F.rep.ρ h - 1)) (F.rep.ρ g - 1)
  rw [frobNorm_rep_mul_left_ntcl F g _] at h1
  linarith

private lemma frobNorm_rep_sub_one_le_sqrt_ntcl {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {g : G} {δ : ℝ}
    (h : F.wilsonPlaq 1 - F.wilsonPlaq g ≤ δ) :
    frobNorm (F.rep.ρ g - 1) ≤ Real.sqrt (2 * δ) := by
  have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F g
  have hsq : frobNorm (F.rep.ρ g - 1) ^ 2 ≤ 2 * δ := by linarith [h]
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (frobNorm_nonneg _)] at h1

private lemma shiftSite4D_blockSite4D_false_ntcl {Nc Nf : Fin 4 → ℕ}
    (x : Site4D Nc) (η : Fin 4 → Bool) {μ : Fin 4} (hη : η μ = false) :
    shiftSite4D (blockSite4D (Nf := Nf) x η) μ =
      blockSite4D (Nf := Nf) x (Function.update η μ true) := by
  funext ν
  by_cases h : ν = μ
  · subst h
    simp [shiftSite4D, blockSite4D, fineOffset, hη, boolStep]
  · simp [shiftSite4D, h, blockSite4D, fineOffset]

private lemma condStepSite_blockSite4D_false_ntcl {Nc Nf : Fin 4 → ℕ}
    (x : Site4D Nc) (η : Fin 4 → Bool) {μ : Fin 4} (hη : η μ = false) (b : Bool) :
    condStepSite (blockSite4D (Nf := Nf) x η) μ b =
      blockSite4D (Nf := Nf) x (Function.update η μ b) := by
  cases b
  · have hupd : Function.update η μ false = η := by
      rw [← hη, Function.update_eq_self]
    simp [condStepSite, hupd]
  · simp [condStepSite, shiftSite4D_blockSite4D_false_ntcl x η hη]

private lemma prefix_mem_treeLinkFinset_ntcl {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (x : Site4D Nc) :
    (dblSite4D (Nf := Nf) x, (0 : Fin 4)) ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) ∧
    (∀ b₀ : Bool,
      (blockSite4D (Nf := Nf) x ![b₀, false, false, false], (1 : Fin 4)) ∈
        treeLinkFinset (Nc := Nc) (Nf := Nf)) ∧
    (∀ b₀ b₁ : Bool,
      (blockSite4D (Nf := Nf) x ![b₀, b₁, false, false], (2 : Fin 4)) ∈
        treeLinkFinset (Nc := Nc) (Nf := Nf)) ∧
    (∀ b₀ b₁ b₂ : Bool,
      (blockSite4D (Nf := Nf) x ![b₀, b₁, b₂, false], (3 : Fin 4)) ∈
        treeLinkFinset (Nc := Nc) (Nf := Nf)) := by
  refine ⟨?_, fun b₀ ↦ ?_, fun b₀ b₁ ↦ ?_, fun b₀ b₁ b₂ ↦ ?_⟩
  · refine Finset.mem_image.mpr
      ⟨⟨x, ⟨![true, false, false, false], by decide⟩⟩, Finset.mem_univ _, ?_⟩
    have hax : lastTrueAxis ![true, false, false, false] = 0 := by decide
    have hpar : treeParentParity ![true, false, false, false] = fun _ ↦ false := by
      funext i; fin_cases i <;> decide
    simp [intraBlockTreeLink, hax, hpar]
  · refine Finset.mem_image.mpr ⟨⟨x, ⟨![b₀, true, false, false], by
      intro h; have := congrFun h 1; simp at this⟩⟩, Finset.mem_univ _, ?_⟩
    have hax : lastTrueAxis ![b₀, true, false, false] = 1 := by cases b₀ <;> decide
    have hpar : treeParentParity ![b₀, true, false, false] = ![b₀, false, false, false] := by
      funext i; fin_cases i <;> cases b₀ <;> decide
    simp [intraBlockTreeLink, hax, hpar]
  · refine Finset.mem_image.mpr ⟨⟨x, ⟨![b₀, b₁, true, false], by
      intro h; have := congrFun h 2; simp at this⟩⟩, Finset.mem_univ _, ?_⟩
    have hax : lastTrueAxis ![b₀, b₁, true, false] = 2 := by cases b₀ <;> cases b₁ <;> decide
    have hpar : treeParentParity ![b₀, b₁, true, false] = ![b₀, b₁, false, false] := by
      funext i; fin_cases i <;> cases b₀ <;> cases b₁ <;> decide
    simp [intraBlockTreeLink, hax, hpar]
  · refine Finset.mem_image.mpr ⟨⟨x, ⟨![b₀, b₁, b₂, true], by
      intro h; have := congrFun h 3; simp at this⟩⟩, Finset.mem_univ _, ?_⟩
    have hax : lastTrueAxis ![b₀, b₁, b₂, true] = 3 := by
      cases b₀ <;> cases b₁ <;> cases b₂ <;> decide
    have hpar : treeParentParity ![b₀, b₁, b₂, true] = ![b₀, b₁, b₂, false] := by
      funext i; fin_cases i <;> cases b₀ <;> cases b₁ <;> cases b₂ <;> decide
    simp [intraBlockTreeLink, hax, hpar]

private lemma extendTreeOne_eq_one_of_mem_ntcl {G : Type*} [One G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (W : NonTreeLink4D Nc Nf → G) {e : Link4D Nf}
    (he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)) :
    extendTreeOne W e = 1 := by
  unfold extendTreeOne
  simp [he]

private lemma exitLink_notMem_treeLinkFinset_ntcl {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4) (hη : η μ = true) :
    (blockSite4D (Nf := Nf) x η, μ) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) := by
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
  unfold intraBlockTreeLink at ht
  have hsite : (blockSiteEquiv hNf) (t.coarse, treeParentParity t.parity.1) =
      (blockSiteEquiv hNf) (x, η) := congrArg Prod.fst ht
  have hax : lastTrueAxis t.parity.1 = μ := congrArg Prod.snd ht
  have hpair := (blockSiteEquiv hNf).injective hsite
  have hpar : treeParentParity t.parity.1 = η := congrArg Prod.snd hpair
  have hfalse : η μ = false := by
    rw [← hpar, ← hax]
    simp [treeParentParity]
  rw [hη] at hfalse
  exact Bool.false_ne_true hfalse.symm

private lemma fwdTransPath_extendTreeOne_id_eq_one_ntcl {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (W : NonTreeLink4D Nc Nf → G) (x : Site4D Nc) (η : Fin 4 → Bool) :
    fwdTransPath (extendTreeOne W) (dblSite4D x) η 1 = 1 := by
  obtain ⟨hm0, hm1, hm2, hm3⟩ := prefix_mem_treeLinkFinset_ntcl (Nf := Nf) x
  have hw1 : condStepSite (dblSite4D (Nf := Nf) x) 0 (η 0) =
      blockSite4D x ![η 0, false, false, false] := by
    rw [← blockSite4D_zeroParity x,
      condStepSite_blockSite4D_false_ntcl x (fun _ ↦ false) rfl (η 0)]
    congr 1; funext i; fin_cases i <;> simp
  have hw2 : condStepSite (blockSite4D (Nf := Nf) x ![η 0, false, false, false]) 1 (η 1) =
      blockSite4D x ![η 0, η 1, false, false] := by
    rw [condStepSite_blockSite4D_false_ntcl x ![η 0, false, false, false] rfl (η 1)]
    congr 1; funext i; fin_cases i <;> simp
  have hw3 : condStepSite (blockSite4D (Nf := Nf) x ![η 0, η 1, false, false]) 2 (η 2) =
      blockSite4D x ![η 0, η 1, η 2, false] := by
    rw [condStepSite_blockSite4D_false_ntcl x ![η 0, η 1, false, false] rfl (η 2)]
    congr 1; funext i; fin_cases i <;> simp
  unfold fwdTransPath
  dsimp only [Equiv.Perm.coe_one, id_eq]
  rw [hw1, hw2, hw3]
  have hc0 : condStepHol (extendTreeOne W) (dblSite4D x) 0 (η 0) = 1 := by
    cases η 0
    · rfl
    · exact extendTreeOne_eq_one_of_mem_ntcl W hm0
  have hc1 : condStepHol (extendTreeOne W) (blockSite4D x ![η 0, false, false, false]) 1 (η 1) =
      1 := by
    cases η 1
    · rfl
    · exact extendTreeOne_eq_one_of_mem_ntcl W (hm1 (η 0))
  have hc2 : condStepHol (extendTreeOne W) (blockSite4D x ![η 0, η 1, false, false]) 2 (η 2) =
      1 := by
    cases η 2
    · rfl
    · exact extendTreeOne_eq_one_of_mem_ntcl W (hm2 (η 0) (η 1))
  have hc3 : condStepHol (extendTreeOne W) (blockSite4D x ![η 0, η 1, η 2, false]) 3 (η 3) =
      1 := by
    cases η 3
    · rfl
    · exact extendTreeOne_eq_one_of_mem_ntcl W (hm3 (η 0) (η 1) (η 2))
  rw [hc0, hc1, hc2, hc3, one_mul, one_mul, one_mul]

/-- **`NTCL1a` (`coarseBlockBg`):**
    Explicit zero-global-gauge-fixing local non-tree background on `NonTreeLink4D Nc Nf → G`
    associated to any coarse configuration `V : Link4D Nc → G`: equals `1` on all `17 |Nc|`
    interior non-tree bonds (`η μ = false`) and `V (x, μ)` on all `32 |Nc|` cell-exit bonds
    (`η μ = true`). -/
def coarseBlockBg {G : Type*} [One G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G) :
    NonTreeLink4D Nc Nf → G := fun w ↦
  let p := (blockSiteEquiv hNf).symm w.1.1
  if p.2 w.1.2 then V (p.1, w.1.2) else 1

private lemma extendTreeOne_coarseBlockBg_apply_ntcl {G : Type*} [One G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G)
    (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4) :
    extendTreeOne (coarseBlockBg hNf V) (blockSite4D x η, μ) =
      if η μ then V (x, μ) else 1 := by
  cases hη : η μ
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold extendTreeOne
    by_cases he : (blockSite4D (Nf := Nf) x η, μ) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp only [he]
      unfold coarseBlockBg
      have hs : (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) x η) = (x, η) :=
        (blockSiteEquiv hNf).left_inv (x, η)
      simp [hs, hη]
    · simp only [he, ↓reduceDIte]
  · simp only [↓reduceIte]
    have hnot := exitLink_notMem_treeLinkFinset_ntcl hNf x η μ hη
    unfold extendTreeOne
    simp only [hnot]
    unfold coarseBlockBg
    have hs : (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) x η) = (x, η) :=
      (blockSiteEquiv hNf).left_inv (x, η)
    simp [hs, hη]

/-- **`NTCL1b` (`coarseBlockBg_stapledPathHolonomy_eq`):**
    The tree-extended local background `extendTreeOne (coarseBlockBg hNf V)` reproduces `V ℓ`
    identically on all `192` stapled paths `(η, σ)` (`η ∈ faceOffsets4D ℓ.2`) and on
    `longTwoStep` for every coarse link `ℓ : Link4D Nc`. -/
theorem coarseBlockBg_stapledPathHolonomy_eq {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G)
    (ℓ : Link4D Nc) :
    longTwoStep (extendTreeOne (coarseBlockBg hNf V)) (dblSite4D ℓ.1) ℓ.2 = V ℓ ∧
    ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      stapledPathHolonomy (extendTreeOne (coarseBlockBg hNf V)) ℓ η σ = V ℓ := by
  have hfwd_one : ∀ (z : Site4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      fwdTransPath (extendTreeOne (coarseBlockBg hNf V)) (dblSite4D z) η σ = 1 := by
    intro z η σ
    let η0 : Fin 4 → Bool := fun _ ↦ false
    let η1 : Fin 4 → Bool := Function.update η0 (σ 0) (η (σ 0))
    let η2 : Fin 4 → Bool := Function.update η1 (σ 1) (η (σ 1))
    let η3 : Fin 4 → Bool := Function.update η2 (σ 2) (η (σ 2))
    have h10 : σ 1 ≠ σ 0 := fun h ↦ by
      have := σ.injective h; exact absurd this (by decide)
    have h20 : σ 2 ≠ σ 0 := fun h ↦ by
      have := σ.injective h; exact absurd this (by decide)
    have h21 : σ 2 ≠ σ 1 := fun h ↦ by
      have := σ.injective h; exact absurd this (by decide)
    have h30 : σ 3 ≠ σ 0 := fun h ↦ by
      have := σ.injective h; exact absurd this (by decide)
    have h31 : σ 3 ≠ σ 1 := fun h ↦ by
      have := σ.injective h; exact absurd this (by decide)
    have h32 : σ 3 ≠ σ 2 := fun h ↦ by
      have := σ.injective h; exact absurd this (by decide)
    have hf0 : η0 (σ 0) = false := rfl
    have hf1 : η1 (σ 1) = false := by
      dsimp only [η1]; rw [Function.update_of_ne h10]
    have hf2 : η2 (σ 2) = false := by
      dsimp only [η2, η1]; rw [Function.update_of_ne h21, Function.update_of_ne h20]
    have hf3 : η3 (σ 3) = false := by
      dsimp only [η3, η2, η1]
      rw [Function.update_of_ne h32, Function.update_of_ne h31, Function.update_of_ne h30]
    have hy0 : dblSite4D (Nf := Nf) z = blockSite4D z η0 := (blockSite4D_zeroParity z).symm
    have hy1 : condStepSite (dblSite4D (Nf := Nf) z) (σ 0) (η (σ 0)) = blockSite4D z η1 := by
      rw [hy0]; exact condStepSite_blockSite4D_false_ntcl z η0 hf0 (η (σ 0))
    have hy2 : condStepSite (blockSite4D (Nf := Nf) z η1) (σ 1) (η (σ 1)) = blockSite4D z η2 :=
      condStepSite_blockSite4D_false_ntcl z η1 hf1 (η (σ 1))
    have hy3 : condStepSite (blockSite4D (Nf := Nf) z η2) (σ 2) (η (σ 2)) = blockSite4D z η3 :=
      condStepSite_blockSite4D_false_ntcl z η2 hf2 (η (σ 2))
    unfold fwdTransPath
    dsimp only
    rw [hy1, hy2, hy3, hy0]
    have hstep_one : ∀ (ζ : Fin 4 → Bool) (ν : Fin 4) (b : Bool), ζ ν = false →
        condStepHol (extendTreeOne (coarseBlockBg hNf V)) (blockSite4D z ζ) ν b = 1 := by
      intro ζ ν b hζ
      cases b
      · rfl
      · dsimp only [condStepHol, Bool.cond_true]
        rw [extendTreeOne_coarseBlockBg_apply_ntcl hNf V z ζ ν, hζ]
        rfl
    rw [hstep_one η0 (σ 0) (η (σ 0)) hf0, hstep_one η1 (σ 1) (η (σ 1)) hf1,
      hstep_one η2 (σ 2) (η (σ 2)) hf2, hstep_one η3 (σ 3) (η (σ 3)) hf3,
      one_mul, one_mul, one_mul]
  have hlong : ∀ (η : Fin 4 → Bool), η ℓ.2 = false →
      longTwoStep (extendTreeOne (coarseBlockBg hNf V)) (blockSite4D ℓ.1 η) ℓ.2 = V ℓ := by
    intro η hη
    unfold longTwoStep
    rw [shiftSite4D_blockSite4D_false_ntcl ℓ.1 η hη,
      extendTreeOne_coarseBlockBg_apply_ntcl hNf V ℓ.1 η ℓ.2,
      extendTreeOne_coarseBlockBg_apply_ntcl hNf V ℓ.1 (Function.update η ℓ.2 true) ℓ.2,
      hη, Function.update_self]
    simp
  refine ⟨?_, fun η hη σ ↦ ?_⟩
  · rw [← blockSite4D_zeroParity ℓ.1]
    exact hlong (fun _ ↦ false) rfl
  · have hηf : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
    unfold stapledPathHolonomy
    rw [hfwd_one ℓ.1 η σ, hfwd_one (shiftSite4D ℓ.1 ℓ.2) η σ, hlong η hηf]
    simp

private lemma drop_bit_frobNorm_le_ntcl
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {W : NonTreeLink4D Nc Nf → G} {δ_f : ℝ}
    (hU : ∀ p_f : Plaquette4D Nf,
      F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p_f) ≤ δ_f)
    (x : Site4D Nc) (η : Fin 4 → Bool) {μ ν : Fin 4} (hlt : μ < ν)
    (hημ : η μ = false) (hην : η ν = false)
    (htr1 : extendTreeOne W (blockSite4D x η, ν) = 1)
    (htr2 : extendTreeOne W (blockSite4D x (Function.update η μ true), ν) = 1) :
    frobNorm (F.rep.ρ (extendTreeOne W (blockSite4D x (Function.update η ν true), μ)) - 1) ≤
      frobNorm (F.rep.ρ (extendTreeOne W (blockSite4D x η, μ)) - 1) + Real.sqrt (2 * δ_f) := by
  let U := extendTreeOne W
  let p : Plaquette4D Nf := (blockSite4D x η, ⟨(μ, ν), hlt⟩)
  have hplaq : plaquetteHolonomy4D U p =
      U (blockSite4D x η, μ) * (U (blockSite4D x (Function.update η ν true), μ))⁻¹ := by
    have htr1' : U (blockSite4D x η, ν) = 1 := htr1
    have htr2' : U (blockSite4D x (Function.update η μ true), ν) = 1 := htr2
    unfold plaquetteHolonomy4D
    dsimp only [p]
    rw [shiftSite4D_blockSite4D_false_ntcl x η hημ,
      shiftSite4D_blockSite4D_false_ntcl x η hην, htr1', htr2']
    group
  have heq : U (blockSite4D x (Function.update η ν true), μ) =
      (plaquetteHolonomy4D U p)⁻¹ * U (blockSite4D x η, μ) := by
    rw [hplaq]; group
  have hmul := frobNorm_rep_sub_one_mul_le_ntcl F
    (plaquetteHolonomy4D U p)⁻¹ (U (blockSite4D x η, μ))
  rw [← heq, frobNorm_rep_sub_one_inv_ntcl F] at hmul
  have hp_bd := frobNorm_rep_sub_one_le_sqrt_ntcl F (hU p)
  linarith

/-- **`NTCL1c` (`extendTreeOne_interior_frobNorm_le`):**
    Unconditional interior-bond Frobenius localization on tree-fixed small-field configurations:
    if `U = extendTreeOne W` satisfies `∀ p_f, F.wilsonPlaq 1 - F.wilsonPlaq (U_{p_f}) ≤ δ_f`,
    then every interior bond `(blockSite4D x η, μ)` with `η μ = false` satisfies
    `frobNorm (F.rep.ρ (U (blockSite4D x η, μ)) - 1) ≤ 3 * √(2 * δ_f)`. -/
theorem extendTreeOne_interior_frobNorm_le
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {W : NonTreeLink4D Nc Nf → G} {δ_f : ℝ}
    (hU : ∀ p_f : Plaquette4D Nf,
      F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p_f) ≤ δ_f)
    (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4) (hη : η μ = false) :
    frobNorm (F.rep.ρ (extendTreeOne W (blockSite4D x η, μ)) - 1) ≤ 3 * Real.sqrt (2 * δ_f) := by
  obtain ⟨hm0, hm1, hm2, hm3⟩ := prefix_mem_treeLinkFinset_ntcl (Nf := Nf) x
  have hrt_nn : 0 ≤ Real.sqrt (2 * δ_f) := Real.sqrt_nonneg _
  have htr3 : ∀ b₀ b₁ b₂ : Bool,
      extendTreeOne W (blockSite4D x ![b₀, b₁, b₂, false], (3 : Fin 4)) = 1 :=
    fun b₀ b₁ b₂ ↦ extendTreeOne_eq_one_of_mem_ntcl W (hm3 b₀ b₁ b₂)
  have htr2 : ∀ b₀ b₁ : Bool,
      extendTreeOne W (blockSite4D x ![b₀, b₁, false, false], (2 : Fin 4)) = 1 :=
    fun b₀ b₁ ↦ extendTreeOne_eq_one_of_mem_ntcl W (hm2 b₀ b₁)
  have htr1 : ∀ b₀ : Bool,
      extendTreeOne W (blockSite4D x ![b₀, false, false, false], (1 : Fin 4)) = 1 :=
    fun b₀ ↦ extendTreeOne_eq_one_of_mem_ntcl W (hm1 b₀)
  have htr0 : extendTreeOne W (blockSite4D x ![false, false, false, false], (0 : Fin 4)) = 1 := by
    have h0 : blockSite4D (Nf := Nf) x ![false, false, false, false] = dblSite4D x := by
      rw [← blockSite4D_zeroParity x]; congr 1; funext i; fin_cases i <;> rfl
    rw [h0]
    exact extendTreeOne_eq_one_of_mem_ntcl W hm0
  have hη_vec : η = ![η 0, η 1, η 2, η 3] := by
    funext i; fin_cases i <;> rfl
  have hnorm_one : frobNorm (F.rep.ρ (1 : G) - 1) = 0 := by
    rw [F.rep.ρ_one, sub_self, frobNorm_zero]
  fin_cases μ
  · -- `μ = 0`, `η 0 = false`
    have h0f : η 0 = false := hη
    change frobNorm (F.rep.ρ (extendTreeOne W (blockSite4D x η, (0 : Fin 4))) - 1) ≤
      3 * Real.sqrt (2 * δ_f)
    have hstep3 : ∀ b₁ b₂ b₃ : Bool,
        frobNorm (F.rep.ρ (extendTreeOne W (blockSite4D x ![false, b₁, b₂, b₃], 0)) - 1) ≤
          frobNorm (F.rep.ρ (extendTreeOne W (blockSite4D x ![false, b₁, b₂, false], 0)) - 1) +
            Real.sqrt (2 * δ_f) := fun b₁ b₂ b₃ ↦ by
      cases b₃
      · linarith
      · have h := drop_bit_frobNorm_le_ntcl F hU x ![false, b₁, b₂, false]
          (μ := 0) (ν := 3) (by decide) rfl rfl (htr3 false b₁ b₂) (by
            have hu : Function.update (![false, b₁, b₂, false]) 0 true =
                ![true, b₁, b₂, false] := by
              funext i; fin_cases i <;> rfl
            rw [hu]; exact htr3 true b₁ b₂)
        have hu3 : Function.update (![false, b₁, b₂, false]) 3 true = ![false, b₁, b₂, true] := by
          funext i; fin_cases i <;> rfl
        rwa [hu3] at h
    have hstep2 : ∀ b₁ b₂ : Bool,
        frobNorm (F.rep.ρ (extendTreeOne W (blockSite4D x ![false, b₁, b₂, false], 0)) - 1) ≤
          frobNorm (F.rep.ρ (extendTreeOne W (blockSite4D x ![false, b₁, false, false], 0)) - 1) +
            Real.sqrt (2 * δ_f) := fun b₁ b₂ ↦ by
      cases b₂
      · linarith
      · have h := drop_bit_frobNorm_le_ntcl F hU x ![false, b₁, false, false]
          (μ := 0) (ν := 2) (by decide) rfl rfl (htr2 false b₁) (by
            have hu : Function.update (![false, b₁, false, false]) 0 true =
                ![true, b₁, false, false] := by funext i; fin_cases i <;> rfl
            rw [hu]; exact htr2 true b₁)
        have hu2 : Function.update (![false, b₁, false, false]) 2 true =
            ![false, b₁, true, false] := by funext i; fin_cases i <;> rfl
        rwa [hu2] at h
    have hstep1 : ∀ b₁ : Bool,
        frobNorm (F.rep.ρ (extendTreeOne W (blockSite4D x ![false, b₁, false, false], 0)) - 1) ≤
          Real.sqrt (2 * δ_f) := fun b₁ ↦ by
      cases b₁
      · rw [htr0, hnorm_one]; linarith
      · have h := drop_bit_frobNorm_le_ntcl F hU x ![false, false, false, false]
          (μ := 0) (ν := 1) (by decide) rfl rfl (htr1 false) (by
            have hu : Function.update (![false, false, false, false]) 0 true =
                ![true, false, false, false] := by funext i; fin_cases i <;> rfl
            rw [hu]; exact htr1 true)
        have hu1 : Function.update (![false, false, false, false]) 1 true =
            ![false, true, false, false] := by funext i; fin_cases i <;> rfl
        rw [hu1, htr0, hnorm_one, zero_add] at h
        exact h
    rw [hη_vec, h0f]
    linarith [hstep3 (η 1) (η 2) (η 3), hstep2 (η 1) (η 2), hstep1 (η 1)]
  · -- `μ = 1`, `η 1 = false`
    have h1f : η 1 = false := hη
    change frobNorm (F.rep.ρ (extendTreeOne W (blockSite4D x η, (1 : Fin 4))) - 1) ≤
      3 * Real.sqrt (2 * δ_f)
    have hstep3 : ∀ b₀ b₂ b₃ : Bool,
        frobNorm (F.rep.ρ (extendTreeOne W (blockSite4D x ![b₀, false, b₂, b₃], 1)) - 1) ≤
          frobNorm (F.rep.ρ (extendTreeOne W (blockSite4D x ![b₀, false, b₂, false], 1)) - 1) +
            Real.sqrt (2 * δ_f) := fun b₀ b₂ b₃ ↦ by
      cases b₃
      · linarith
      · have h := drop_bit_frobNorm_le_ntcl F hU x ![b₀, false, b₂, false]
          (μ := 1) (ν := 3) (by decide) rfl rfl (htr3 b₀ false b₂) (by
            have hu : Function.update (![b₀, false, b₂, false]) 1 true =
                ![b₀, true, b₂, false] := by funext i; fin_cases i <;> rfl
            rw [hu]; exact htr3 b₀ true b₂)
        have hu3 : Function.update (![b₀, false, b₂, false]) 3 true =
            ![b₀, false, b₂, true] := by funext i; fin_cases i <;> rfl
        rwa [hu3] at h
    have hstep2 : ∀ b₀ b₂ : Bool,
        frobNorm (F.rep.ρ (extendTreeOne W (blockSite4D x ![b₀, false, b₂, false], 1)) - 1) ≤
          Real.sqrt (2 * δ_f) := fun b₀ b₂ ↦ by
      cases b₂
      · rw [htr1 b₀, hnorm_one]; linarith
      · have h := drop_bit_frobNorm_le_ntcl F hU x ![b₀, false, false, false]
          (μ := 1) (ν := 2) (by decide) rfl rfl (htr2 b₀ false) (by
            have hu : Function.update (![b₀, false, false, false]) 1 true =
                ![b₀, true, false, false] := by funext i; fin_cases i <;> rfl
            rw [hu]; exact htr2 b₀ true)
        have hu2 : Function.update (![b₀, false, false, false]) 2 true =
            ![b₀, false, true, false] := by funext i; fin_cases i <;> rfl
        rw [hu2, htr1 b₀, hnorm_one, zero_add] at h
        exact h
    rw [hη_vec, h1f]
    linarith [hstep3 (η 0) (η 2) (η 3), hstep2 (η 0) (η 2)]
  · -- `μ = 2`, `η 2 = false`
    have h2f : η 2 = false := hη
    change frobNorm (F.rep.ρ (extendTreeOne W (blockSite4D x η, (2 : Fin 4))) - 1) ≤
      3 * Real.sqrt (2 * δ_f)
    have hstep3 : ∀ b₀ b₁ b₃ : Bool,
        frobNorm (F.rep.ρ (extendTreeOne W (blockSite4D x ![b₀, b₁, false, b₃], 2)) - 1) ≤
          Real.sqrt (2 * δ_f) := fun b₀ b₁ b₃ ↦ by
      cases b₃
      · rw [htr2 b₀ b₁, hnorm_one]; linarith
      · have h := drop_bit_frobNorm_le_ntcl F hU x ![b₀, b₁, false, false]
          (μ := 2) (ν := 3) (by decide) rfl rfl (htr3 b₀ b₁ false) (by
            have hu : Function.update (![b₀, b₁, false, false]) 2 true =
                ![b₀, b₁, true, false] := by funext i; fin_cases i <;> rfl
            rw [hu]; exact htr3 b₀ b₁ true)
        have hu3 : Function.update (![b₀, b₁, false, false]) 3 true =
            ![b₀, b₁, false, true] := by funext i; fin_cases i <;> rfl
        rw [hu3, htr2 b₀ b₁, hnorm_one, zero_add] at h
        exact h
    rw [hη_vec, h2f]
    linarith [hstep3 (η 0) (η 1) (η 3)]
  · -- `μ = 3`, `η 3 = false`
    have h3f : η 3 = false := hη
    change frobNorm (F.rep.ρ (extendTreeOne W (blockSite4D x η, (3 : Fin 4))) - 1) ≤
      3 * Real.sqrt (2 * δ_f)
    rw [hη_vec, h3f, htr3 (η 0) (η 1) (η 2), hnorm_one]
    linarith

end NTCL1

/-! ## Section 2 (`NTCL2`): Cell-Exit Bond Localization & Exterior-`expBall` Link Mismatch -/

section NTCL2

/-- Canonical positive exterior-`expBall` quadratic-floor radius `0 < r_ext ≤ haarChartRadius`
    extracted from `FCSI2` (`faithful_exterior_expBall_quadratic_floor F`). -/
def faithfulChartExtRadius
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) : ℝ :=
  (faithful_exterior_expBall_quadratic_floor F).choose

theorem faithfulChartExtRadius_spec
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    let H := faithfulRange F
    let hCl := isClosed_faithfulRange F
    0 < faithfulChartExtRadius F ∧
    faithfulChartExtRadius F ≤ haarChartRadius H hCl ∧
    ∀ {r_w : ℝ}, 0 < r_w → r_w ≤ faithfulChartExtRadius F →
      ∀ g : G, faithfulOnto F g ∉ expBall H hCl r_w →
        (1 / 8 : ℝ) * r_w ^ 2 ≤ (d : ℝ) - F.wilsonPlaq g :=
  (faithful_exterior_expBall_quadratic_floor F).choose_spec

/-- **`NTCL2a` (`extendTreeOne_nonTree_vs_coarseBlockBg_frobNorm_le`):**
    Volume-uniform Frobenius localization of EVERY non-tree bond `w : NonTreeLink4D Nc Nf` around
    `coarseBlockBg hNf V`:
    - if `η μ = false` (interior non-tree bond): `≤ 3 * √(2 * δ_f)`;
    - if `η μ = true` (cell-exit bond in cell `x`, direction `μ`):
      `≤ 9 * √(2 * δ_f) + frobNorm (F.rep.ρ ((longTwoStep (extendTreeOne W) (dblSite4D x) μ)⁻¹ *
      V (x, μ)) - 1)`. -/
theorem extendTreeOne_nonTree_vs_coarseBlockBg_frobNorm_le
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {W : NonTreeLink4D Nc Nf → G} {δ_f : ℝ}
    (hU : ∀ p_f : Plaquette4D Nf,
      F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p_f) ≤ δ_f)
    (V : Link4D Nc → G) (w : NonTreeLink4D Nc Nf) :
    let p := (blockSiteEquiv hNf).symm w.1.1
    let μ := w.1.2
    (p.2 μ = false →
      frobNorm (F.rep.ρ ((coarseBlockBg hNf V w)⁻¹ * W w) - 1) ≤ 3 * Real.sqrt (2 * δ_f)) ∧
    (p.2 μ = true →
      frobNorm (F.rep.ρ ((coarseBlockBg hNf V w)⁻¹ * W w) - 1) ≤
        9 * Real.sqrt (2 * δ_f) +
          frobNorm (F.rep.ρ ((longTwoStep (extendTreeOne W) (dblSite4D p.1) μ)⁻¹ *
            V (p.1, μ)) - 1)) := by
  dsimp only
  set p := (blockSiteEquiv hNf).symm w.1.1
  set μ := w.1.2
  have hw_site : w.1.1 = blockSite4D (Nf := Nf) p.1 p.2 :=
    ((blockSiteEquiv hNf).right_inv w.1.1).symm
  have hUw : extendTreeOne W (blockSite4D p.1 p.2, μ) = W w := by
    have he : (blockSite4D (Nf := Nf) p.1 p.2, μ) = w.1 := Prod.ext hw_site.symm rfl
    rw [he]
    unfold extendTreeOne
    simp [w.2]
  constructor
  · intro hfalse
    have hbg : coarseBlockBg hNf V w = 1 := by
      unfold coarseBlockBg; simp [p, μ, hfalse]
    rw [hbg, inv_one, one_mul, ← hUw]
    exact extendTreeOne_interior_frobNorm_le F hU p.1 p.2 μ hfalse
  · intro htrue
    have hbg : coarseBlockBg hNf V w = V (p.1, μ) := by
      unfold coarseBlockBg; simp [p, μ, htrue]
    rw [hbg]
    let η₀ : Fin 4 → Bool := Function.update p.2 μ false
    have hη₀_false : η₀ μ = false := Function.update_self μ false p.2
    have hη₀_mem : η₀ ∈ faceOffsets4D μ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hη₀_false⟩
    have hη₀_upd : Function.update η₀ μ true = p.2 := by
      dsimp only [η₀]
      rw [Function.update_idem, ← htrue, Function.update_eq_self]
    have hsh : shiftSite4D (blockSite4D (Nf := Nf) p.1 η₀) μ = blockSite4D p.1 p.2 := by
      rw [shiftSite4D_blockSite4D_false_ntcl p.1 η₀ hη₀_false, hη₀_upd]
    set U := extendTreeOne W
    set I : G := U (blockSite4D p.1 η₀, μ)
    set E : G := W w
    set L0 : G := longTwoStep U (dblSite4D p.1) μ
    set Γ : G := stapledPathHolonomy (Nf := Nf) U (p.1, μ) η₀ 1
    have hΓ_eq : Γ = I * E := by
      have h1 : fwdTransPath U (dblSite4D p.1) η₀ 1 = 1 :=
        fwdTransPath_extendTreeOne_id_eq_one_ntcl W p.1 η₀
      have h2 : fwdTransPath U (dblSite4D (shiftSite4D p.1 μ)) η₀ 1 = 1 :=
        fwdTransPath_extendTreeOne_id_eq_one_ntcl W (shiftSite4D p.1 μ) η₀
      have h3 : U (shiftSite4D (blockSite4D (Nf := Nf) p.1 η₀) μ, μ) = E := by
        rw [hsh]; exact hUw
      change fwdTransPath U (dblSite4D p.1) η₀ 1 *
          (I * U (shiftSite4D (blockSite4D (Nf := Nf) p.1 η₀) μ, μ)) *
          (fwdTransPath U (dblSite4D (shiftSite4D p.1 μ)) η₀ 1)⁻¹ = I * E
      rw [h1, h2, h3]
      group
    have hfac : (V (p.1, μ))⁻¹ * E =
        ((V (p.1, μ))⁻¹ * L0) * (L0⁻¹ * Γ) * (Γ⁻¹ * I⁻¹ * Γ) := by
      rw [hΓ_eq]; group
    have htri1 := frobNorm_rep_sub_one_mul_le_ntcl F
      (((V (p.1, μ))⁻¹ * L0) * (L0⁻¹ * Γ)) (Γ⁻¹ * I⁻¹ * Γ)
    have htri2 := frobNorm_rep_sub_one_mul_le_ntcl F ((V (p.1, μ))⁻¹ * L0) (L0⁻¹ * Γ)
    rw [← hfac] at htri1
    have hI_bd : frobNorm (F.rep.ρ (Γ⁻¹ * I⁻¹ * Γ) - 1) ≤ 3 * Real.sqrt (2 * δ_f) := by
      have hconj : Γ⁻¹ * I⁻¹ * Γ = Γ⁻¹ * I⁻¹ * (Γ⁻¹)⁻¹ := by group
      rw [hconj, frobNorm_rep_sub_one_conj_ntcl F, frobNorm_rep_sub_one_inv_ntcl F]
      exact extendTreeOne_interior_frobNorm_le F hU p.1 η₀ μ hη₀_false
    have hLΓ_bd : frobNorm (F.rep.ρ (L0⁻¹ * Γ) - 1) ≤ 6 * Real.sqrt (2 * δ_f) := by
      have hinv : frobNorm (F.rep.ρ (L0⁻¹ * Γ) - 1) = frobNorm (F.rep.ρ (Γ⁻¹ * L0) - 1) := by
        rw [← frobNorm_rep_sub_one_inv_ntcl F (Γ⁻¹ * L0)]
        congr 2; group
      rw [hinv]
      exact stapledPathHolonomy_vs_longTwoStep_frobNorm_le F hNf hU (p.1, μ) hη₀_mem 1
    have hvL_eq : frobNorm (F.rep.ρ ((V (p.1, μ))⁻¹ * L0) - 1) =
        frobNorm (F.rep.ρ (L0⁻¹ * V (p.1, μ)) - 1) := by
      rw [← frobNorm_rep_sub_one_inv_ntcl F (L0⁻¹ * V (p.1, μ))]
      congr 2; group
    linarith

/-- **`NTCL2b` (`nonTree_outside_expBall_exists_coarseLink_mismatch`):**
    If `U = extendTreeOne W` satisfies fine small-field `∀ p_f, D(U_{p_f}) ≤ 2 * δ_f` with
    `0 < r_w ≤ faithfulChartExtRadius F`, `0 < δ_f`, and `144 * √δ_f ≤ r_w`, and SOME non-tree
    bond `w` leaves `expBall H hCl r_w` around `coarseBlockBg hNf V`, then SOME coarse link
    `ℓ : Link4D Nc` suffers a macroscopic mismatch
    `(3 / 8) * r_w ≤ frobNorm (F.rep.ρ ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * V ℓ) - 1)`. -/
theorem nonTree_outside_expBall_exists_coarseLink_mismatch
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {r_w δ_f : ℝ} (hrw_pos : 0 < r_w) (hrw_le : r_w ≤ faithfulChartExtRadius F)
    (hδ_f : 0 < δ_f) (hsep : 144 * Real.sqrt δ_f ≤ r_w)
    {W : NonTreeLink4D Nc Nf → G}
    (hU : ∀ p_f : Plaquette4D Nf,
      F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p_f) ≤ 2 * δ_f)
    (V : Link4D Nc → G)
    (hout : ∃ w : NonTreeLink4D Nc Nf,
      faithfulOnto F ((coarseBlockBg hNf V w)⁻¹ * W w) ∉
        expBall (faithfulRange F) (isClosed_faithfulRange F) r_w) :
    ∃ ℓ : Link4D Nc,
      (3 / 8 : ℝ) * r_w ≤
        frobNorm (F.rep.ρ ((longTwoStep (extendTreeOne W) (dblSite4D ℓ.1) ℓ.2)⁻¹ * V ℓ) - 1) := by
  rcases hout with ⟨w, hw_out⟩
  have hfloor := (faithfulChartExtRadius_spec F).2.2 hrw_pos hrw_le
    ((coarseBlockBg hNf V w)⁻¹ * W w) hw_out
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F ((coarseBlockBg hNf V w)⁻¹ * W w)
  rw [hs1] at hid
  have hfn_lb : (1 / 2 : ℝ) * r_w ≤ frobNorm (F.rep.ρ ((coarseBlockBg hNf V w)⁻¹ * W w) - 1) := by
    have hsq : ((1 / 2 : ℝ) * r_w) ^ 2 ≤
        frobNorm (F.rep.ρ ((coarseBlockBg hNf V w)⁻¹ * W w) - 1) ^ 2 := by nlinarith
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (frobNorm_nonneg _)] at h1
  have hrt : Real.sqrt (2 * (2 * δ_f)) = 2 * Real.sqrt δ_f := by
    have hs_sq : Real.sqrt δ_f ^ 2 = δ_f := Real.sq_sqrt hδ_f.le
    have h1 : 2 * (2 * δ_f) = (2 * Real.sqrt δ_f) ^ 2 := by nlinarith
    rw [h1, Real.sqrt_sq (by positivity)]
  have hloc := extendTreeOne_nonTree_vs_coarseBlockBg_frobNorm_le F hNf hU V w
  set p := (blockSiteEquiv hNf).symm w.1.1
  set μ := w.1.2
  cases hp : p.2 μ
  · exfalso
    have hbd := hloc.1 hp
    rw [hrt] at hbd
    linarith [hsep]
  · have hbd := hloc.2 hp
    rw [hrt] at hbd
    exact ⟨(p.1, μ), by linarith [hsep]⟩

end NTCL2

/-! ## Section 3 (`NTCL3`): Exact Zero-Gribov Saddle Split and Global `L¹` Non-Chart Tail Bound -/

section NTCL3

private lemma wilsonPlaq_conj_ntcl {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (h u : G) :
    F.wilsonPlaq (h * u * h⁻¹) = F.wilsonPlaq u := by
  unfold FaithfulGaugeCarrier.wilsonPlaq ContUnitaryRep.char
  rw [F.rep.ρ_mul, F.rep.ρ_mul, Matrix.trace_mul_cycle, ← F.rep.ρ_mul,
    inv_mul_cancel, F.rep.ρ_one, one_mul]

private lemma continuous_rep_ntcl {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) : Continuous F.rep.ρ :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ F.rep.ρ_cont i j

private lemma continuous_extendTreeOne_ntcl {G : Type*} [One G] [TopologicalSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] :
    Continuous (extendTreeOne (G := G) (Nc := Nc) (Nf := Nf)) := by
  refine continuous_pi fun e ↦ ?_
  unfold extendTreeOne
  by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · simp only [he]
    exact continuous_apply (⟨e, he⟩ : NonTreeLink4D Nc Nf)
  · simp only [he, ↓reduceDIte]
    exact continuous_const

private lemma continuous_coarseBlockBg_eval_ntcl {G : Type*} [One G] [TopologicalSpace G]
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

/-- Open `49 |Nc|`-bond Lie-algebra chart neighborhood in `NonTreeLink4D Nc Nf → G` centered at
    `coarseBlockBg hNf V` of radius `r_w`. -/
def nonTreeChartRegion
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (r_w : ℝ) (V : Link4D Nc → G) :
    Set (NonTreeLink4D Nc Nf → G) :=
  { W : NonTreeLink4D Nc Nf → G |
    ∀ w : NonTreeLink4D Nc Nf,
      faithfulOnto F ((coarseBlockBg hNf V w)⁻¹ * W w) ∈
        expBall (faithfulRange F) (isClosed_faithfulRange F) r_w }

/-- Exact `49 |Nc|`-bond Euclidean Lie-algebra saddle integral on the chart cube `‖ξ i‖ < r_w`
    around `coarseBlockBg hNf V` with exact product Haar Jacobian `∏_i jacEucl H hCl (ξ i)`
    (matching the RHS of `FCSI2b`, `faithfulNonTreeSaddlePullback`). -/
def stepStapledChartPart
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (a₀ : ℝ) (W_f : (Link4D Nf → G) → ℝ) (r_w : ℝ) (V : Link4D Nc → G) : ℝ :=
  let H := faithfulRange F
  let hCl := isClosed_faithfulRange F
  let E := EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl))
  (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) *
    ∫ ξ in { ξ : (Site4D Nc × CellNonTreeIdx) → E |
        ∀ i : Site4D Nc × CellNonTreeIdx, ‖ξ i‖ < r_w },
      (stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀
          (extendTreeOne (fun w ↦ coarseBlockBg hNf V w *
            (faithfulHomeomorph F).symm (expEucl H hCl (ξ ((nonTreeCellEquiv hNf).symm w))))) V *
        W_f (extendTreeOne (fun w ↦ coarseBlockBg hNf V w *
          (faithfulHomeomorph F).symm (expEucl H hCl (ξ ((nonTreeCellEquiv hNf).symm w)))))) *
        (∏ i : Site4D Nc × CellNonTreeIdx, jacEucl H hCl (ξ i)) ∂volume

/-- Complementary non-chart tail integral on `(nonTreeChartRegion F hNf r_w V)ᶜ` with respect to
    `nonTreeHaar4D G Nc Nf`. -/
def stepStapledNonChartTail
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (a₀ : ℝ) (W_f : (Link4D Nf → G) → ℝ) (r_w : ℝ) (V : Link4D Nc → G) : ℝ :=
  ∫ W in (nonTreeChartRegion F hNf r_w V)ᶜ,
    stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (extendTreeOne W) V *
      W_f (extendTreeOne W) ∂(nonTreeHaar4D G Nc Nf)

private lemma isOpen_joint_nonTreeChart_ntcl
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {r_w : ℝ}
    (hrw_le : r_w ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F)) :
    IsOpen { p : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) |
      p.2 ∈ nonTreeChartRegion F hNf r_w p.1 } := by
  have heq : { p : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) |
        p.2 ∈ nonTreeChartRegion F hNf r_w p.1 } =
      ⋂ w : NonTreeLink4D Nc Nf,
        (fun p : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) ↦
          faithfulOnto F ((coarseBlockBg hNf p.1 w)⁻¹ * p.2 w)) ⁻¹'
            expBall (faithfulRange F) (isClosed_faithfulRange F) r_w := by
    ext ⟨V, W⟩
    simp [nonTreeChartRegion]
  have hNf_ne : ∀ μ : Fin 4, NeZero (Nf μ) := fun μ ↦
    ⟨by rw [hNf μ]; exact Nat.mul_ne_zero two_ne_zero (NeZero.ne (Nc μ))⟩
  rw [heq]
  refine isOpen_iInter_of_finite fun w ↦ ?_
  have hcont : Continuous fun p : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) ↦
      faithfulOnto F ((coarseBlockBg hNf p.1 w)⁻¹ * p.2 w) :=
    (continuous_faithfulOnto F).comp
      ((((continuous_coarseBlockBg_eval_ntcl hNf w).comp continuous_fst).inv).mul
        ((continuous_apply w).comp continuous_snd))
  exact (isOpen_expBall (faithfulRange F) (isClosed_faithfulRange F) hrw_le).preimage hcont

private lemma isOpen_nonTreeChartRegion_ntcl
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {r_w : ℝ}
    (hrw_le : r_w ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F))
    (V : Link4D Nc → G) :
    IsOpen (nonTreeChartRegion F hNf r_w V) := by
  have hjoint := isOpen_joint_nonTreeChart_ntcl G F (Nf := Nf) hNf hrw_le
  exact hjoint.preimage (continuous_const.prodMk continuous_id)

/-- **`NTCL3a` (`stepStapledWeight_eq_nonTreeChart_add_tail`):**
    Exact zero-Gribov, zero-global-gauge-fixing pointwise decomposition of `stepStapledWeight`
    into the `FCSI2b` Euclidean Lie-algebra saddle integral `stepStapledChartPart` around
    `coarseBlockBg hNf V` plus the complementary `stepStapledNonChartTail`. -/
theorem stepStapledWeight_eq_nonTreeChart_add_tail
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (a₀ : ℝ) {W_f : (Link4D Nf → G) → ℝ} (hWf_cont : Continuous W_f)
    (hWf_gi : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G), W_f (gaugeTransform4D g U) = W_f U)
    {r_w : ℝ} (hrw_pos : 0 < r_w)
    (hrw_le : r_w ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F))
    (V : Link4D Nc → G) :
    stepStapledWeight G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ W_f V =
      stepStapledChartPart G F hNf a₀ W_f r_w V +
        stepStapledNonChartTail G F hNf a₀ W_f r_w V := by
  have hs := F.continuous_wilsonPlaq
  let Ψ : (Link4D Nf → G) → ℝ := fun U ↦
    stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ U V * W_f U
  have hΨ_cont : Continuous Ψ :=
    ((CovariantStapledBlockGauge4D.continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a₀).comp
      (continuous_id.prodMk continuous_const)).mul hWf_cont
  have hΨ_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, Ψ (gaugeTransform4D g U) = Ψ U := fun g hgc U ↦ by
    dsimp only [Ψ]
    rw [stapledBlockKer_intraBlock_gauge_inv G hNf hs (wilsonPlaq_conj_ntcl F) a₀ hgc U V,
      hWf_gi g U]
  have hfub := integral_linkHaar4D_eq_nonTree_integral G hNf hΨ_cont hΨ_inv
  let Φ : (NonTreeLink4D Nc Nf → G) → ℝ := fun W ↦ Ψ (extendTreeOne W)
  have hΦ_cont : Continuous Φ := hΨ_cont.comp continuous_extendTreeOne_ntcl
  have hΦ_int : Integrable Φ (nonTreeHaar4D G Nc Nf) :=
    hΦ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hS_meas : MeasurableSet (nonTreeChartRegion F hNf r_w V) :=
    (isOpen_nonTreeChartRegion_ntcl G F hNf hrw_le V).measurableSet
  have hsplit := MeasureTheory.integral_add_compl hS_meas hΦ_int
  have hpull := faithfulNonTreeSaddlePullback F hNf (coarseBlockBg hNf V) hΦ_cont hrw_pos hrw_le
  change ∫ U : Link4D Nf → G, Ψ U ∂(linkHaar4D G Nf) = _
  rw [hfub, ← hsplit]
  dsimp only [stepStapledChartPart, stepStapledNonChartTail, nonTreeChartRegion, Φ, Ψ] at hpull ⊢
  rw [hpull]

private lemma integral_oneLink_mul_stapledBlockKer_ntcl
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a₀ : ℝ)
    (U : Link4D Nf → G) (ℓ₀ : Link4D Nc) {φ : G → ℝ} (hφ : Continuous φ) :
    ∫ V : Link4D Nc → G,
      φ (V ℓ₀) * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a₀ U V ∂(linkHaar4D G Nc) =
    ∫ v : G, φ v * stapledLinkKer G s a₀ U ℓ₀ v ∂(probHaar G) := by
  classical
  let f : Link4D Nc → G → ℝ := fun ℓ v ↦
    if ℓ = ℓ₀ then φ v * stapledLinkKer G s a₀ U ℓ v else stapledLinkKer G s a₀ U ℓ v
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
    by_cases h : ℓ = ℓ₀
    · simp only [h, ↓reduceIte]; exact hφ.mul (hker_cont ℓ₀)
    · simp only [h, ↓reduceIte]; exact hker_cont ℓ
  have hprod_eq : ∀ V : Link4D Nc → G,
      φ (V ℓ₀) * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a₀ U V =
        ∏ ℓ : Link4D Nc, f ℓ (V ℓ) := fun V ↦ by
    unfold stapledBlockKer
    rw [← Finset.mul_prod_erase Finset.univ (fun ℓ ↦ stapledLinkKer G s a₀ U ℓ (V ℓ))
      (Finset.mem_univ ℓ₀)]
    rw [← Finset.mul_prod_erase Finset.univ (fun ℓ ↦ f ℓ (V ℓ)) (Finset.mem_univ ℓ₀)]
    have h0 : f ℓ₀ (V ℓ₀) = φ (V ℓ₀) * stapledLinkKer G s a₀ U ℓ₀ (V ℓ₀) := by
      dsimp only [f]; simp
    have hrest : ∏ ℓ ∈ Finset.univ.erase ℓ₀, f ℓ (V ℓ) =
        ∏ ℓ ∈ Finset.univ.erase ℓ₀, stapledLinkKer G s a₀ U ℓ (V ℓ) := by
      refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
      have hne : ℓ ≠ ℓ₀ := (Finset.mem_erase.mp hℓ).1
      dsimp only [f]; simp [hne]
    rw [h0, hrest, mul_assoc]
  simp_rw [hprod_eq]
  unfold linkHaar4D
  rw [integral_fintype_pi_prod (probHaar G) f hf_cont]
  rw [← Finset.mul_prod_erase Finset.univ (fun ℓ ↦ ∫ v : G, f ℓ v ∂(probHaar G))
    (Finset.mem_univ ℓ₀)]
  have h0_int : ∫ v : G, f ℓ₀ v ∂(probHaar G) =
      ∫ v : G, φ v * stapledLinkKer G s a₀ U ℓ₀ v ∂(probHaar G) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only [f]; simp
  have hrest_one : ∏ ℓ ∈ Finset.univ.erase ℓ₀, ∫ v : G, f ℓ v ∂(probHaar G) = 1 := by
    refine Finset.prod_eq_one fun ℓ hℓ ↦ ?_
    have hne : ℓ ≠ ℓ₀ := (Finset.mem_erase.mp hℓ).1
    have heq : (fun v ↦ f ℓ v) = fun v ↦ stapledLinkKer G s a₀ U ℓ v := by
      funext v; dsimp only [f]; simp [hne]
    rw [heq, CovariantStapledBlockGauge4D.integral_stapledLinkKer G hs a₀ U ℓ]
  rw [h0_int, hrest_one, mul_one]

/-- **`NTCL3b` (`stepStapledNonChartTail_l1_le`):**
    Unconditional global `L¹(linkHaar4D G Nc)` Peierls bound on `stepStapledNonChartTail` for any
    cutoff-carrying gauge-invariant fine weight `χ_f * W_f` (`0 ≤ W_f`, `0 ≤ a₀`,
    `0 < r_w ≤ faithfulChartExtRadius F`, `0 < δ_f`, `144 * √δ_f ≤ r_w`), with zero global gauge
    fixing on `V`. -/
theorem stepStapledNonChartTail_l1_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {a₀ δ_f r_w : ℝ} (ha₀ : 0 ≤ a₀) (hδ_f : 0 < δ_f)
    (hrw_pos : 0 < r_w) (hrw_le : r_w ≤ faithfulChartExtRadius F)
    (hsep : 144 * Real.sqrt δ_f ≤ r_w)
    {W_f : (Link4D Nf → G) → ℝ} (hWf_cont : Continuous W_f) (hWf_nn : ∀ U, 0 ≤ W_f U)
    (hWf_gi : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G), W_f (gaugeTransform4D g U) = W_f U) :
    let W_cut : (Link4D Nf → G) → ℝ := fun U ↦
      coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f U * W_f U
    ∫ V : Link4D Nc → G, stepStapledNonChartTail G F hNf a₀ W_cut r_w V ∂(linkHaar4D G Nc) ≤
      4 * (Fintype.card (Site4D Nc) : ℝ) * (haarBumpMass G F (r_w / 12))⁻¹ *
        Real.exp (-(a₀ * r_w ^ 2 / 40)) *
        ∫ U : Link4D Nf → G, W_cut U ∂(linkHaar4D G Nf) := by
  dsimp only
  have hs := F.continuous_wilsonPlaq
  have hrw_chart : r_w ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F) :=
    hrw_le.trans (faithfulChartExtRadius_spec F).2.1
  obtain ⟨hχf_cont, hχf_gi, hχf_01, _, hχf_zero, _, _⟩ :=
    coarseSmallFieldCutoff_gaugeInv_and_union_le (Nc := Nf) hs (wilsonPlaq_conj_ntcl F) hδ_f
  let χ_f : (Link4D Nf → G) → ℝ := coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f
  let W_cut : (Link4D Nf → G) → ℝ := fun U ↦ χ_f U * W_f U
  have hWcut_cont : Continuous W_cut := hχf_cont.mul hWf_cont
  have hWcut_nn : ∀ U, 0 ≤ W_cut U := fun U ↦ mul_nonneg (hχf_01 U).1 (hWf_nn U)
  have hWcut_gi : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G),
      W_cut (gaugeTransform4D g U) = W_cut U := fun g U ↦ by
    dsimp only [W_cut, χ_f]; rw [hχf_gi g U, hWf_gi g U]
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
  -- Joint measurable indicator on `S_out := {(V, W) | W ∉ nonTreeChartRegion F hNf r_w V}`.
  let S_out : Set ((Link4D Nc → G) × (NonTreeLink4D Nc Nf → G)) :=
    { p | p.2 ∈ nonTreeChartRegion F hNf r_w p.1 }ᶜ
  have hSout_meas : MeasurableSet S_out :=
    (isOpen_joint_nonTreeChart_ntcl G F (Nf := Nf) hNf hrw_chart).isClosed_compl.measurableSet
  let F_joint : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) → ℝ := fun p ↦
    stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (extendTreeOne p.2) p.1 *
      W_cut (extendTreeOne p.2)
  have hFj_cont : Continuous F_joint :=
    ((CovariantStapledBlockGauge4D.continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a₀).comp
      ((continuous_extendTreeOne_ntcl.comp continuous_snd).prodMk continuous_fst)).mul
      (hWcut_cont.comp (continuous_extendTreeOne_ntcl.comp continuous_snd))
  have hprod_int : Integrable (S_out.indicator F_joint)
      ((linkHaar4D G Nc).prod (nonTreeHaar4D G Nc Nf)) :=
    (hFj_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator
      hSout_meas
  have hlhs_eq : ∀ V : Link4D Nc → G,
      stepStapledNonChartTail G F hNf a₀ W_cut r_w V =
        ∫ W : NonTreeLink4D Nc Nf → G, S_out.indicator F_joint (V, W)
          ∂(nonTreeHaar4D G Nc Nf) := fun V ↦ by
    unfold stepStapledNonChartTail
    have hS_V : MeasurableSet (nonTreeChartRegion F hNf r_w V)ᶜ :=
      (isOpen_nonTreeChartRegion_ntcl G F hNf hrw_chart V).isClosed_compl.measurableSet
    rw [← MeasureTheory.integral_indicator hS_V]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
    dsimp only
    by_cases hmem : W ∈ (nonTreeChartRegion F hNf r_w V)ᶜ
    · have hmem2 : (V, W) ∈ S_out := hmem
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem2]
    · have hmem2 : (V, W) ∉ S_out := hmem
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem2]
  -- Inner bound for each fixed non-tree `W : NonTreeLink4D Nc Nf → G`.
  have hinner : ∀ W : NonTreeLink4D Nc Nf → G,
      ∫ V : Link4D Nc → G, S_out.indicator F_joint (V, W) ∂(linkHaar4D G Nc) ≤
        (4 * (Fintype.card (Site4D Nc) : ℝ) * C_tail) * W_cut (extendTreeOne W) := fun W ↦ by
    set U : Link4D Nf → G := extendTreeOne W
    by_cases hU0 : χ_f U = 0
    · have hzero : ∀ V : Link4D Nc → G, S_out.indicator F_joint (V, W) = 0 := fun V ↦ by
        by_cases hmem : (V, W) ∈ S_out
        · rw [Set.indicator_of_mem hmem]; dsimp only [F_joint, W_cut, U]; rw [hU0]; ring
        · rw [Set.indicator_of_notMem hmem]
      simp_rw [hzero]
      rw [MeasureTheory.integral_zero]
      dsimp only [W_cut, U]; rw [hU0, zero_mul, mul_zero]
    · have hU_sm : ∀ p_f : Plaquette4D Nf,
          F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p_f) ≤ 2 * δ_f := by
        intro p_f
        by_contra hgt
        exact hU0 (hχf_zero U ⟨p_f, (lt_of_not_ge hgt).le⟩)
      let ψ : Link4D Nc → G → ℝ := fun ℓ v ↦
        max 0 (min 1 ((frobNorm (F.rep.ρ ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * v) - 1) -
          Δ_lo) / (Δ_hi - Δ_lo)))
      have hψ_cont : ∀ ℓ : Link4D Nc, Continuous (ψ ℓ) := fun ℓ ↦
        continuous_const.max (continuous_const.min
          (((continuous_frobNorm.comp
            (((continuous_rep_ntcl F).comp (continuous_const.mul continuous_id)).sub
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
      have hlink_int_le : ∀ ℓ : Link4D Nc,
          ∫ V : Link4D Nc → G,
            ψ ℓ (V ℓ) * stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ U V
              ∂(linkHaar4D G Nc) ≤ C_tail := by
        intro ℓ
        rw [integral_oneLink_mul_stapledBlockKer_ntcl G hs a₀ U ℓ (hψ_cont ℓ)]
        have hker_c : Continuous fun v : G ↦ stapledLinkKer G F.wilsonPlaq a₀ U ℓ v := by
          have hact_c : Continuous fun v : G ↦ stapledLinkAct F.wilsonPlaq a₀ U ℓ v := by
            simp_rw [stapledLinkAct_def]
            exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
              continuous_finsetSum _ fun σ _ ↦ hs.comp (continuous_const.mul continuous_id))
          unfold stapledLinkKer
          exact (Real.continuous_exp.comp hact_c).div_const _
        have hpt_v : ∀ v : G, ψ ℓ v * stapledLinkKer G F.wilsonPlaq a₀ U ℓ v ≤ C_tail :=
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
      have hV_ker_cont : Continuous fun V : Link4D Nc → G ↦
          stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ U V :=
        (CovariantStapledBlockGauge4D.continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs
          a₀).comp (continuous_const.prodMk continuous_id)
      have hint_link : ∀ ℓ : Link4D Nc,
          Integrable (fun V : Link4D Nc → G ↦
            ψ ℓ (V ℓ) * stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ U V)
            (linkHaar4D G Nc) := fun ℓ ↦
        integrable_continuous_linkHaar4D G
          (((hψ_cont ℓ).comp (continuous_apply ℓ)).mul hV_ker_cont)
      have hpt_V : ∀ V : Link4D Nc → G,
          S_out.indicator F_joint (V, W) ≤
            W_cut U * ∑ ℓ : Link4D Nc,
              ψ ℓ (V ℓ) * stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ U V := fun V ↦ by
        have hkpos := (CovariantStapledBlockGauge4D.stapledBlockKer_pos G hs a₀ U V).le
        have hsum_nn : 0 ≤ ∑ ℓ : Link4D Nc,
            ψ ℓ (V ℓ) * stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ U V :=
          Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (hψ_01 ℓ (V ℓ)).1 hkpos
        by_cases hmem : (V, W) ∈ S_out
        · rw [Set.indicator_of_mem hmem]
          have hout : ∃ w : NonTreeLink4D Nc Nf,
              faithfulOnto F ((coarseBlockBg hNf V w)⁻¹ * W w) ∉
                expBall (faithfulRange F) (isClosed_faithfulRange F) r_w := by
            by_contra hall
            apply hmem
            intro w
            by_contra hw
            exact hall ⟨w, hw⟩
          obtain ⟨ℓ₀, hℓ₀⟩ := nonTree_outside_expBall_exists_coarseLink_mismatch F hNf hrw_pos
            hrw_le hδ_f hsep hU_sm V hout
          have h1_le : 1 ≤ ∑ ℓ : Link4D Nc, ψ ℓ (V ℓ) := by
            have hle := Finset.single_le_sum (fun ℓ _ ↦ (hψ_01 ℓ (V ℓ)).1) (Finset.mem_univ ℓ₀)
            rw [hψ_one ℓ₀ (V ℓ₀) hℓ₀] at hle
            exact hle
          have hker_le : stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ U V ≤
              ∑ ℓ : Link4D Nc,
                ψ ℓ (V ℓ) * stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ U V := by
            rw [← Finset.sum_mul]
            exact (one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right h1_le hkpos)
          dsimp only [F_joint, U]
          have hmul := mul_le_mul_of_nonneg_left hker_le (hWcut_nn U)
          linarith
        · rw [Set.indicator_of_notMem hmem]
          exact mul_nonneg (hWcut_nn U) hsum_nn
      have hV_int : Integrable (fun V : Link4D Nc → G ↦ S_out.indicator F_joint (V, W))
          (linkHaar4D G Nc) := by
        have hS_W : MeasurableSet { V : Link4D Nc → G | (V, W) ∈ S_out } :=
          (isOpen_joint_nonTreeChart_ntcl G F (Nf := Nf) hNf hrw_chart).isClosed_compl.preimage
            (continuous_id.prodMk continuous_const) |>.measurableSet
        have hcont_V : Continuous fun V : Link4D Nc → G ↦ F_joint (V, W) :=
          hFj_cont.comp (continuous_id.prodMk continuous_const)
        have heq : (fun V : Link4D Nc → G ↦ S_out.indicator F_joint (V, W)) =
            { V : Link4D Nc → G | (V, W) ∈ S_out }.indicator (fun V ↦ F_joint (V, W)) := by
          funext V
          by_cases h : (V, W) ∈ S_out
          · simp [Set.indicator_of_mem, h]
          · simp [Set.indicator_of_notMem, h]
        rw [heq]
        exact (integrable_continuous_linkHaar4D G hcont_V).indicator hS_W
      have hrhs_int : Integrable (fun V : Link4D Nc → G ↦
          W_cut U * ∑ ℓ : Link4D Nc,
            ψ ℓ (V ℓ) * stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ U V)
          (linkHaar4D G Nc) :=
        (integrable_finsetSum Finset.univ fun ℓ _ ↦ hint_link ℓ).const_mul (W_cut U)
      have hmono := MeasureTheory.integral_mono hV_int hrhs_int hpt_V
      rw [MeasureTheory.integral_const_mul,
        integral_finsetSum Finset.univ fun ℓ _ ↦ hint_link ℓ] at hmono
      have hsum_le : ∑ ℓ : Link4D Nc,
          ∫ V : Link4D Nc → G,
            ψ ℓ (V ℓ) * stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ U V
              ∂(linkHaar4D G Nc) ≤
          4 * (Fintype.card (Site4D Nc) : ℝ) * C_tail := by
        have h1 := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.univ) ↦ hlink_int_le ℓ
        have hcard_l : (Fintype.card (Link4D Nc) : ℝ) = 4 * (Fintype.card (Site4D Nc) : ℝ) := by
          rw [card_link4D Nc, card_site4D Nc]; push_cast; ring
        have hconst : ∑ _ℓ : Link4D Nc, C_tail = 4 * (Fintype.card (Site4D Nc) : ℝ) * C_tail := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_l]
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsum_le (hWcut_nn U)
      linarith
  change ∫ V : Link4D Nc → G, stepStapledNonChartTail G F hNf a₀ W_cut r_w V
      ∂(linkHaar4D G Nc) ≤
    4 * (Fintype.card (Site4D Nc) : ℝ) * (haarBumpMass G F r_b)⁻¹ *
      Real.exp (-(a₀ * r_w ^ 2 / 40)) * ∫ U : Link4D Nf → G, W_cut U ∂(linkHaar4D G Nf)
  simp_rw [hlhs_eq]
  rw [MeasureTheory.integral_integral_swap
    (f := fun (V : Link4D Nc → G) (W : NonTreeLink4D Nc Nf → G) ↦
      S_out.indicator F_joint (V, W)) hprod_int]
  have hrhs_W_int : Integrable (fun W : NonTreeLink4D Nc Nf → G ↦
      (4 * (Fintype.card (Site4D Nc) : ℝ) * C_tail) * W_cut (extendTreeOne W))
      (nonTreeHaar4D G Nc Nf) :=
    (continuous_const.mul
      (hWcut_cont.comp continuous_extendTreeOne_ntcl)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hfinal := MeasureTheory.integral_mono hprod_int.integral_prod_right hrhs_W_int hinner
  rw [MeasureTheory.integral_const_mul] at hfinal
  have hback := integral_linkHaar4D_eq_nonTree_integral G hNf hWcut_cont
    (fun g _ U ↦ hWcut_gi g U)
  rw [← hback] at hfinal
  simpa only [C_tail, r_b, mul_assoc] using hfinal

end NTCL3

/-! ## Section 4 (`NTCL4`): Self-Consistent Three-Zone Reduction to `stepStapledChartPart` -/

section NTCL4

/-- **`NTCL4` (`threeZone_chartBootstrap_l1_le`):**
    Self-consistent three-zone `L¹` bootstrap reducing `BTZC` `hsmall_l1` directly to the pure
    Euclidean Lie-algebra saddle integral `stepStapledChartPart`: absorbs both `BTZC2`'s outer
    mismatch `ε_mis` and `NTCL3`'s non-chart tail `ε_nc` self-consistently with zero `hflf` and
    zero assumption on `Z_f / Z_c`. -/
theorem threeZone_chartBootstrap_l1_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {a₀ δ_f δ_mid δ_c r_w zV δ_chart δ_ann ε_mis ε_nc : ℝ}
    (hδ_f : 0 < δ_f) (hδ_c : 0 < δ_c) (hδ_le : δ_c ≤ δ_mid)
    (hrw_pos : 0 < r_w)
    (hrw_le : r_w ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F))
    (hzV : 0 < zV) (hεm_nn : 0 ≤ ε_mis) (hεn_nn : 0 ≤ ε_nc) (hε_lt1 : ε_mis + ε_nc < 1)
    {B_f : (Link4D Nf → G) → ℝ} (hBf_cont : Continuous B_f) (hBf_nn : ∀ U, 0 ≤ B_f U)
    (hBf_gi : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G), B_f (gaugeTransform4D g U) = B_f U)
    {B_c : (Link4D Nc → G) → ℝ} (hBc_cont : Continuous B_c) (hBc_nn : ∀ V, 0 ≤ B_c V)
    (hchart_l1 :
      let χ_f := coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f
      let χ_m := coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ_mid
      let χ_c := coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ_c
      ∫ V : Link4D Nc → G,
        χ_m V * |stepStapledChartPart G F hNf a₀ (fun U ↦ χ_f U * B_f U) r_w V - zV * B_c V|
          ∂(linkHaar4D G Nc) ≤
        δ_chart * (zV * ∫ V : Link4D Nc → G, χ_c V * B_c V ∂(linkHaar4D G Nc)))
    (hann_l1 :
      let χ_m := coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ_mid
      let χ_c := coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ_c
      ∫ V : Link4D Nc → G, (χ_m V - χ_c V) * B_c V ∂(linkHaar4D G Nc) ≤
        δ_ann * ∫ V : Link4D Nc → G, χ_c V * B_c V ∂(linkHaar4D G Nc))
    (hmis_l1 :
      let χ_f := coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f
      let χ_m := coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ_mid
      ∫ V : Link4D Nc → G,
        (1 - χ_m V) * stepStapledWeight G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀
          (fun U ↦ χ_f U * B_f U) V ∂(linkHaar4D G Nc) ≤
        ε_mis * ∫ U : Link4D Nf → G, χ_f U * B_f U ∂(linkHaar4D G Nf))
    (hnc_l1 :
      let χ_f := coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f
      ∫ V : Link4D Nc → G,
        stepStapledNonChartTail G F hNf a₀ (fun U ↦ χ_f U * B_f U) r_w V
          ∂(linkHaar4D G Nc) ≤
        ε_nc * ∫ U : Link4D Nf → G, χ_f U * B_f U ∂(linkHaar4D G Nf)) :
    let χ_f := coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f
    let χ_c := coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ_c
    let W_st := stepStapledWeight G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (fun U ↦ χ_f U * B_f U)
    let ΔE : (Link4D Nc → G) → ℝ := fun V ↦ W_st V - zV * (χ_c V * B_c V)
    Continuous ΔE ∧
    (∀ V : Link4D Nc → G, W_st V = zV * (χ_c V * B_c V) + ΔE V) ∧
    ∫ V : Link4D Nc → G, |ΔE V| ∂(linkHaar4D G Nc) ≤
      ((δ_chart + δ_ann + ε_mis + ε_nc) / (1 - ε_mis - ε_nc)) *
        (zV * ∫ V : Link4D Nc → G, χ_c V * B_c V ∂(linkHaar4D G Nc)) := by
  dsimp only
  have hs := F.continuous_wilsonPlaq
  have hδ_m : 0 < δ_mid := lt_of_lt_of_le hδ_c hδ_le
  obtain ⟨hχf_cont, hχf_gi, hχf_01, _, _, _, _⟩ :=
    coarseSmallFieldCutoff_gaugeInv_and_union_le (Nc := Nf) hs (wilsonPlaq_conj_ntcl F) hδ_f
  obtain ⟨hχm_cont, _, hχm_01, _, _, _, _⟩ :=
    coarseSmallFieldCutoff_gaugeInv_and_union_le (Nc := Nc) hs (wilsonPlaq_conj_ntcl F) hδ_m
  obtain ⟨hχc_cont, _, _, _, _, _, _⟩ :=
    coarseSmallFieldCutoff_gaugeInv_and_union_le (Nc := Nc) hs (wilsonPlaq_conj_ntcl F) hδ_c
  let χ_f := coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f
  let χ_m := coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ_mid
  let χ_c := coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ_c
  let W_cut : (Link4D Nf → G) → ℝ := fun U ↦ χ_f U * B_f U
  have hWcut_cont : Continuous W_cut := hχf_cont.mul hBf_cont
  have hWcut_nn : ∀ U, 0 ≤ W_cut U := fun U ↦ mul_nonneg (hχf_01 U).1 (hBf_nn U)
  have hWcut_gi : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G),
      W_cut (gaugeTransform4D g U) = W_cut U := fun g U ↦ by
    dsimp only [W_cut, χ_f]; rw [hχf_gi g U, hBf_gi g U]
  let W_st := stepStapledWeight G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ W_cut
  let W_ch := stepStapledChartPart G F hNf a₀ W_cut r_w
  let W_nc := stepStapledNonChartTail G F hNf a₀ W_cut r_w
  let ΔE : (Link4D Nc → G) → ℝ := fun V ↦ W_st V - zV * (χ_c V * B_c V)
  have hWst_cont : Continuous W_st := continuous_stepStapledWeight G hs a₀ hWcut_cont
  have hWst_nn : ∀ V, 0 ≤ W_st V := fun V ↦
    MeasureTheory.integral_nonneg fun U ↦
      mul_nonneg (CovariantStapledBlockGauge4D.stapledBlockKer_pos G hs a₀ U V).le (hWcut_nn U)
  have hWnc_nn : ∀ V, 0 ≤ W_nc V := fun V ↦
    MeasureTheory.integral_nonneg fun W ↦ mul_nonneg
      (CovariantStapledBlockGauge4D.stapledBlockKer_pos G hs a₀ (extendTreeOne W) V).le
      (hWcut_nn (extendTreeOne W))
  have hsplit_V : ∀ V : Link4D Nc → G, W_st V = W_ch V + W_nc V := fun V ↦
    stepStapledWeight_eq_nonTreeChart_add_tail G F hNf a₀ hWcut_cont hWcut_gi hrw_pos hrw_le V
  have hΔE_cont : Continuous ΔE := hWst_cont.sub (continuous_const.mul (hχc_cont.mul hBc_cont))
  have hpush : ∀ V : Link4D Nc → G, W_st V = zV * (χ_c V * B_c V) + ΔE V := fun V ↦ by
    dsimp only [ΔE]; ring
  -- Integrability of `W_nc` and `W_ch` on `linkHaar4D G Nc`.
  let S_out : Set ((Link4D Nc → G) × (NonTreeLink4D Nc Nf → G)) :=
    { p | p.2 ∈ nonTreeChartRegion F hNf r_w p.1 }ᶜ
  have hSout_meas : MeasurableSet S_out :=
    (isOpen_joint_nonTreeChart_ntcl G F (Nf := Nf) hNf hrw_le).isClosed_compl.measurableSet
  let F_joint : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) → ℝ := fun p ↦
    stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (extendTreeOne p.2) p.1 *
      W_cut (extendTreeOne p.2)
  have hFj_cont : Continuous F_joint :=
    ((CovariantStapledBlockGauge4D.continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a₀).comp
      ((continuous_extendTreeOne_ntcl.comp continuous_snd).prodMk continuous_fst)).mul
      (hWcut_cont.comp (continuous_extendTreeOne_ntcl.comp continuous_snd))
  have hprod_int : Integrable (S_out.indicator F_joint)
      ((linkHaar4D G Nc).prod (nonTreeHaar4D G Nc Nf)) :=
    (hFj_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator
      hSout_meas
  have hWnc_eq : W_nc = fun V ↦ ∫ W : NonTreeLink4D Nc Nf → G, S_out.indicator F_joint (V, W)
      ∂(nonTreeHaar4D G Nc Nf) := by
    funext V
    dsimp only [W_nc]
    unfold stepStapledNonChartTail
    have hS_V : MeasurableSet (nonTreeChartRegion F hNf r_w V)ᶜ :=
      (isOpen_nonTreeChartRegion_ntcl G F hNf hrw_le V).isClosed_compl.measurableSet
    rw [← MeasureTheory.integral_indicator hS_V]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
    dsimp only
    by_cases hmem : W ∈ (nonTreeChartRegion F hNf r_w V)ᶜ
    · have hmem2 : (V, W) ∈ S_out := hmem
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem2]
    · have hmem2 : (V, W) ∉ S_out := hmem
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem2]
  have hWnc_int : Integrable W_nc (linkHaar4D G Nc) := by
    rw [hWnc_eq]; exact hprod_int.integral_prod_left
  have hWst_int : Integrable W_st (linkHaar4D G Nc) := integrable_continuous_linkHaar4D G hWst_cont
  have hWch_eq : W_ch = fun V ↦ W_st V - W_nc V := funext fun V ↦ by linarith [hsplit_V V]
  have hWch_int : Integrable W_ch (linkHaar4D G Nc) := by
    rw [hWch_eq]; exact hWst_int.sub hWnc_int
  have hBc_int : Integrable (fun V ↦ zV * B_c V) (linkHaar4D G Nc) :=
    integrable_continuous_linkHaar4D G (continuous_const.mul hBc_cont)
  have hT1_int : Integrable (fun V ↦ χ_m V * |W_ch V - zV * B_c V|) (linkHaar4D G Nc) := by
    refine Integrable.mono' ((hWch_int.sub hBc_int).abs)
      ((hχm_cont.aestronglyMeasurable).mul (hWch_int.sub hBc_int).abs.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun V ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχm_01 V).1, abs_abs]
    exact (mul_le_mul_of_nonneg_right (hχm_01 V).2 (abs_nonneg _)).trans_eq (one_mul _)
  have hT2_int : Integrable (fun V ↦ (1 - χ_m V) * W_st V) (linkHaar4D G Nc) :=
    integrable_continuous_linkHaar4D G ((continuous_const.sub hχm_cont).mul hWst_cont)
  have hT3_int : Integrable (fun V ↦ zV * ((χ_m V - χ_c V) * B_c V)) (linkHaar4D G Nc) :=
    integrable_continuous_linkHaar4D G (continuous_const.mul ((hχm_cont.sub hχc_cont).mul hBc_cont))
  have hΔE_int : Integrable ΔE (linkHaar4D G Nc) := integrable_continuous_linkHaar4D G hΔE_cont
  -- Fubini conservation `∫ χ_f * B_f = ∫ W_st`.
  have hZf_eq : ∫ U : Link4D Nf → G, W_cut U ∂(linkHaar4D G Nf) =
      ∫ V : Link4D Nc → G, W_st V ∂(linkHaar4D G Nc) := by
    have hjoint : Continuous fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ p.2 p.1 * W_cut p.2 :=
      ((CovariantStapledBlockGauge4D.continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs
        a₀).comp (continuous_snd.prodMk continuous_fst)).mul (hWcut_cont.comp continuous_snd)
    have hint_p : Integrable
        (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
          stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ p.2 p.1 * W_cut p.2)
        ((linkHaar4D G Nc).prod (linkHaar4D G Nf)) :=
      hjoint.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    dsimp only [W_st, stepStapledWeight]
    rw [MeasureTheory.integral_integral_swap hint_p]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    dsimp only
    rw [MeasureTheory.integral_mul_const,
      CovariantStapledBlockGauge4D.integral_stapledBlockKer G hs a₀ U, one_mul]
  have hχcBc_int : Integrable (fun V ↦ zV * (χ_c V * B_c V)) (linkHaar4D G Nc) :=
    integrable_continuous_linkHaar4D G (continuous_const.mul (hχc_cont.mul hBc_cont))
  have hZf_le : ∫ U : Link4D Nf → G, W_cut U ∂(linkHaar4D G Nf) ≤
      zV * (∫ V : Link4D Nc → G, χ_c V * B_c V ∂(linkHaar4D G Nc)) +
        ∫ V : Link4D Nc → G, |ΔE V| ∂(linkHaar4D G Nc) := by
    rw [hZf_eq]
    simp_rw [hpush]
    rw [MeasureTheory.integral_add hχcBc_int hΔE_int, MeasureTheory.integral_const_mul]
    have hle : ∫ V, ΔE V ∂(linkHaar4D G Nc) ≤ ∫ V, |ΔE V| ∂(linkHaar4D G Nc) :=
      MeasureTheory.integral_mono hΔE_int hΔE_int.abs (fun V ↦ le_abs_self (ΔE V))
    linarith
  have hpt_abs : ∀ V : Link4D Nc → G,
      |ΔE V| ≤ χ_m V * |W_ch V - zV * B_c V| + W_nc V + (1 - χ_m V) * W_st V +
        zV * ((χ_m V - χ_c V) * B_c V) := fun V ↦ by
    have hmono := coarseSmallFieldCutoff_mono_delta (Nc := Nc) F hδ_c hδ_le V
    have hχm0 := (hχm_01 V).1
    have hχm1 := (hχm_01 V).2
    have hdecomp : ΔE V = χ_m V * (W_ch V - zV * B_c V) + χ_m V * W_nc V +
        (1 - χ_m V) * W_st V + zV * ((χ_m V - χ_c V) * B_c V) := by
      dsimp only [ΔE]; rw [hsplit_V V]; ring
    rw [hdecomp]
    have ht1 := abs_add_le
      (χ_m V * (W_ch V - zV * B_c V) + χ_m V * W_nc V + (1 - χ_m V) * W_st V)
      (zV * ((χ_m V - χ_c V) * B_c V))
    have ht2 := abs_add_le
      (χ_m V * (W_ch V - zV * B_c V) + χ_m V * W_nc V) ((1 - χ_m V) * W_st V)
    have ht3 := abs_add_le (χ_m V * (W_ch V - zV * B_c V)) (χ_m V * W_nc V)
    have ha1 : |χ_m V * (W_ch V - zV * B_c V)| = χ_m V * |W_ch V - zV * B_c V| := by
      rw [abs_mul, abs_of_nonneg hχm0]
    have ha2 : |χ_m V * W_nc V| ≤ W_nc V := by
      rw [abs_of_nonneg (mul_nonneg hχm0 (hWnc_nn V))]
      exact (mul_le_mul_of_nonneg_right hχm1 (hWnc_nn V)).trans_eq (one_mul _)
    have ha3 : |(1 - χ_m V) * W_st V| = (1 - χ_m V) * W_st V :=
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hχm1) (hWst_nn V))
    have ha4 : |zV * ((χ_m V - χ_c V) * B_c V)| = zV * ((χ_m V - χ_c V) * B_c V) :=
      abs_of_nonneg (mul_nonneg hzV.le (mul_nonneg (sub_nonneg.mpr hmono.2.1) (hBc_nn V)))
    linarith
  have hI_le : ∫ V : Link4D Nc → G, |ΔE V| ∂(linkHaar4D G Nc) ≤
      (∫ V, χ_m V * |W_ch V - zV * B_c V| ∂(linkHaar4D G Nc)) +
        (∫ V, W_nc V ∂(linkHaar4D G Nc)) +
        (∫ V, (1 - χ_m V) * W_st V ∂(linkHaar4D G Nc)) +
        (∫ V, zV * ((χ_m V - χ_c V) * B_c V) ∂(linkHaar4D G Nc)) := by
    have hmono := MeasureTheory.integral_mono hΔE_int.abs
      (((hT1_int.add hWnc_int).add hT2_int).add hT3_int) hpt_abs
    rw [MeasureTheory.integral_add' ((hT1_int.add hWnc_int).add hT2_int) hT3_int,
      MeasureTheory.integral_add' (hT1_int.add hWnc_int) hT2_int,
      MeasureTheory.integral_add' hT1_int hWnc_int] at hmono
    exact hmono
  have hT3_le : ∫ V, zV * ((χ_m V - χ_c V) * B_c V) ∂(linkHaar4D G Nc) ≤
      δ_ann * (zV * ∫ V, χ_c V * B_c V ∂(linkHaar4D G Nc)) := by
    rw [MeasureTheory.integral_const_mul]
    have hm := mul_le_mul_of_nonneg_left hann_l1 hzV.le
    linarith
  set Zc : ℝ := zV * ∫ V : Link4D Nc → G, χ_c V * B_c V ∂(linkHaar4D G Nc)
  set I : ℝ := ∫ V : Link4D Nc → G, |ΔE V| ∂(linkHaar4D G Nc)
  set Zf : ℝ := ∫ U : Link4D Nf → G, W_cut U ∂(linkHaar4D G Nf)
  have hI_comb : I ≤ (δ_chart + δ_ann) * Zc + (ε_mis + ε_nc) * Zf := by
    linarith [hI_le, hchart_l1, hT3_le, hmis_l1, hnc_l1]
  have hI_boot : (1 - ε_mis - ε_nc) * I ≤ (δ_chart + δ_ann + ε_mis + ε_nc) * Zc := by
    have hm := mul_le_mul_of_nonneg_left hZf_le (add_nonneg hεm_nn hεn_nn)
    nlinarith
  have hden_pos : 0 < 1 - ε_mis - ε_nc := by linarith
  refine ⟨hΔE_cont, hpush, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
  linarith

end NTCL4

end
end Aperanton.NonTreeChartLocalizationAndSaddleSplit4D

