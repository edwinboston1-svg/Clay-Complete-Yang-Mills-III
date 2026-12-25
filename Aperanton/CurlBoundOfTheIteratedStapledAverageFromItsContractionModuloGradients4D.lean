/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TwoHypothesesOfTheLadderStepForTheSixteenOffsetReadingsAtEveryLevel4D
import Aperanton.SixteenOffsetAverageContractsTheLinkNormModuloACoarseGradient4D
import Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
import Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
/-!
# The curl bound of the iterated stapled average from its contraction modulo gradients

Namespace
`Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`linStapledAvg`, the stapled average of a block step (root 485), through which the kernel of
a block step of the library is typed; `splitThrough_step`, `norm_le_splitThrough_add_kernel`
of root 2284; `allOffsetsAvg`, `coarseCurlForm` and the constant 1024 of root 2466; the
readings of a gradient of root 2469; `ReachesGrad`, `seqAvg`, `seqAvg_curl_le`,
`coarseCurlForm_add_le`, `coarseCurlForm_le_linkNormSq` of root 2474; `latticeGrad4D` of root
864; `fineBlock4D` of root 852; `linkNormSq` of root 2417.

## What it proves

1. `stapAvg`: the stapled average as a map of link fields; `stapAvg_add`, `stapAvg_sub`;
   `stapAvg_latticeGrad`: the stapled average of a fine gradient is the coarse gradient of
   the restriction of its function to the corners of the blocks.
2. `StapContracts E Nc Nf b`: THE CONTRACTION OF THE STAPLED AVERAGE MODULO THE READINGS OF
   THE GRADIENTS, with the constant `b`: every fine link field `ρ` has a function `φ` of the
   fine sites with `|stapAvg ρ - stapAvg (grad φ)|² ≤ b |ρ|²`.
3. `stap_step_modulo_grad`: ONE STEP OF THE COMPARISON. Under `StapContracts` with `b`: if a
   fine field `S` is, up to a gradient, within `Mc · C0` of a field `Zf` in the squared norm
   and the curl form of `Zf` is at most `C0`, then `stapAvg S` is, up to a gradient, within
   `((1 + θ) b Mc + (1 + 1/θ) 1024) · C0` of `allOffsetsAvg Zf`.
4. `seqStap Ns j`: the reading of a finest link field at the level `j` through the stapled
   averages. `seqStap_sub_seqAvg_modulo_grad`: with `(1 + θ) b Mc + (1 + 1/θ) 1024 ≤ Mc`, at
   every level `j ≤ K` and every finest field `z` there is a function `ψ` of the sites of the
   level with `|seqStap Ns j z - seqAvg Ns j z - grad ψ|² ≤ Mc · curl (z)`.
5. `seqStap_curl_le`: THE HYPOTHESIS `hU` OF `norm_le_splitThrough_add_kernel` (root 2284) FOR
   THE STAPLED READINGS AT EVERY LEVEL: `curl (seqStap Ns j z) ≤ (2 + 48 Mc) · curl (z)` for
   `j ≤ K`. `seqStap_curl_le_of_contraction`: at `b = 17/36`: the constant `505586`.
6. `reachesGrad_stapAvg`, `seqStap_reachesGrad`: the stapled readings reach the gradients;
   `stapAvg_contraction_modulo_gradients`: THE HYPOTHESIS `hK2` OF `splitThrough_step` (root
   2284) for a stapled reading after any map that reaches the gradients, with `b2 = b`.
7. `splitThrough_step_seqStap`: THE LADDER STEP AT EVERY LEVEL `j < K`:
   `splitThrough (seqStap Ns (j + 1)) curl |·|² c (a / (1 + γ b)) Y
      ≤ splitThrough (seqStap Ns j) curl |·|² c (a / γ) Z + a |Y - stapAvg Z|²`.
8. `norm_le_splitThrough_seqStap_add_kernel`: THE MODULUS AT EVERY LEVEL `j ≤ K`: from the
   inequality of the chart `|Z|² ≤ Kp · curl (Z) + Kw · K' Z` at a field `Z` of the level:
   `|Z|² ≤ max (2 Kp (2 + 48 Mc) / c) (48 Kp / κ)
            · splitThrough (seqStap Ns j) curl |·|² c κ Z + Kw · K' Z`.

## The row

Root 2474 holds the two hypotheses of the ladder of root 2284 at every level for the
readings through the averages over all sixteen offsets (`KU = 1`, `b2 = 1/4`). The kernel
of a block step of the library is typed through the stapled average, and the passage from
one average to the other costs `1024 (a / t)` times the curl form at each level (statement
8 of root 2474). Here the ladder is held in the readings of the kernel itself: the two
readings of a finest field differ at every level, up to a gradient of the level, by a field
whose squared norm is at most `Mc` times the finest curl form, with ONE `Mc` for all levels;
the difference at a level is the stapled average of the difference at the level below plus
the difference of the two averages of one field, the first contracts by `b` modulo
gradients and the second is at most 1024 times a curl form that the constant one of root
2466 bounds by the finest one. So `hU` holds with `KU = 2 + 48 Mc` at every level, `hK2`
holds with `b2 = b`, and the modulus of statement 8 holds no number of levels. The
contraction `StapContracts` is a hypothesis of statements 3 to 8; root 2306 holds it with
`b = 17/36` for the stapled reading of root 1516, in the letters of that root.

## The constants at the values the hypotheses force

At `b = 17/36` and `θ = 1/2`: `(1 + θ) b = 17/24`, `(1 + 1/θ) 1024 = 3072`, and the
condition on `Mc` reads `Mc ≥ 3072 · 24 / 7 = 10532.6`: `Mc = 10533`, `KU = 505586`. The
compliance factor of the step is at most `max (γ₀, 36/19)` (`stepCompliance_le` of root
2284). The modulus of statement 8 is `min (c / 505586, κ / 24) / (2 Kp)`: the coefficient of
the curl form enters divided by `KU`, once, at every level. Desk readings in double
precision (no part of a proof): 0.434 in the place of 1024 (`proofplan_1219/vf/curlnorm4.out`)
and 1.000000 for the curl of one stapled average against the fine curl (`curlnorm.out`).

## The controls

At the desk. `K = 0`: both readings are the identity, `ψ = 0`, and statement 5 reads
`curl (z) ≤ (2 + 48 Mc) curl (z)`. A finest gradient `z = grad φ`: both readings of it are
the gradient of the restriction of `φ` to the corners of the blocks of the level, its curl
form is zero and statement 4 holds with the two sides zero. `b = 0` in statement 3: the
bound is `(1 + 1/θ) 1024 · C0`, the distance of the two averages of `Zf`.

## The field it works towards

The lower half of part (d1) of the rung theorem at every rung below the top with constants
free of the number of the rungs, in the readings of the kernel of the block step: the two
hypotheses `hK2` and `hU` of the ladder of root 2284, whose consumers are
`step_coercivity_of_splitThrough` and `norm_le_splitThrough_add_kernel` (root 2284) and
`midpointCoercive_boxMarginal_of_splitThrough_step` (root 2331), the input `hcoer` of the
step of root 851. The statements it is on the way to: `hrung` and `hmom` of
`annulus_moment_of_rung_contractions_and_level_differences` (root 2455) at the levels below
the top, for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second
premise of `complete_of_cold_schedule_and_annulus_orders` (root 2374).
-/

set_option autoImplicit false

namespace Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
open Aperanton.LadderStepKeepsTheSplitFormOfTheEffectiveWeightAndAddsTheCompliances4D
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheFormOfTheBlockStep4D
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
open Aperanton.SixteenOffsetAverageContractsTheLinkNormModuloACoarseGradient4D
open Aperanton.TwoHypothesesOfTheLadderStepForTheSixteenOffsetReadingsAtEveryLevel4D

noncomputable section

open scoped BigOperators
open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D (fineBlock4D)
open Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
  (fineBlock4D_dblSite4D)
open private linStapledAvg_add_msfc linStapledAvg_sub_msfc
  from Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D

/-! ## Section 1. The stapled average as a map of link fields -/

/-- The stapled average of the block step as a map from the link fields of the fine lattice
    to the link fields of the coarse lattice. -/
def stapAvg {E : Type*} [AddCommGroup E] [Module ℝ E] {Nc Nf : Fin 4 → ℕ}
    (A : Link4D Nf → E) : Link4D Nc → E :=
  fun ℓ ↦ linStapledAvg (Nc := Nc) A ℓ

theorem stapAvg_add {E : Type*} [AddCommGroup E] [Module ℝ E] {Nc Nf : Fin 4 → ℕ}
    (A₁ A₂ : Link4D Nf → E) :
    stapAvg (Nc := Nc) (A₁ + A₂) = stapAvg (Nc := Nc) A₁ + stapAvg (Nc := Nc) A₂ :=
  funext fun ℓ ↦ linStapledAvg_add_msfc A₁ A₂ ℓ

theorem stapAvg_sub {E : Type*} [AddCommGroup E] [Module ℝ E] {Nc Nf : Fin 4 → ℕ}
    (A₁ A₂ : Link4D Nf → E) :
    stapAvg (Nc := Nc) (A₁ - A₂) = stapAvg (Nc := Nc) A₁ - stapAvg (Nc := Nc) A₂ :=
  funext fun ℓ ↦ linStapledAvg_sub_msfc A₁ A₂ ℓ

/-- The stapled average of a fine gradient is the coarse gradient of the restriction of its
    function to the corners of the blocks. -/
theorem stapAvg_latticeGrad {E : Type*} [AddCommGroup E] [Module ℝ E] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (φ : Site4D Nf → E) :
    stapAvg (Nc := Nc) (latticeGrad4D φ) =
      latticeGrad4D (fun x : Site4D Nc ↦ φ (dblSite4D x)) := by
  funext ℓ
  obtain ⟨x, μ⟩ := ℓ
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have h : ∀ (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      linStapledPath (latticeGrad4D φ) (x, μ) η σ =
        latticeGrad4D (fun x : Site4D Nc ↦ φ (dblSite4D x)) (x, μ) :=
    fun η σ ↦ linStapledPath_latticeGrad hNf φ x μ η σ
  change linStapledAvg (Nc := Nc) (latticeGrad4D φ) (x, μ) = _
  unfold linStapledAvg
  simp only [h, Finset.sum_const, Finset.card_univ, hcard_perm, card_faceOffsets4D μ,
    ← Nat.cast_smul_eq_nsmul ℝ]
  rw [smul_smul, smul_smul]
  norm_num

/-! ## Section 2. One step: the stapled reading against the sixteen-offset reading modulo a
gradient -/

/-- THE CONTRACTION OF THE STAPLED AVERAGE MODULO THE READINGS OF THE GRADIENTS, with the
    constant `b`: for every fine link field `ρ` there is a function `φ` of the fine sites with
    `|stapAvg ρ - stapAvg (grad φ)|² ≤ b |ρ|²`. -/
def StapContracts (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (b : ℝ) : Prop :=
  ∀ ρ : Link4D Nf → E, ∃ φ : Site4D Nf → E,
    linkNormSq (stapAvg (Nc := Nc) ρ - stapAvg (Nc := Nc) (latticeGrad4D φ)) ≤
      b * linkNormSq ρ

/-- **ONE STEP OF THE COMPARISON.** If a field `S` of the fine lattice is, up to a gradient,
    within `Mc · C0` of a field `Zf` in the squared norm, and the curl form of `Zf` is at
    most `C0`, then the stapled average of `S` is, up to a gradient, within
    `((1 + θ) b Mc + (1 + 1/θ) 1024) · C0` of the sixteen-offset average of `Zf`. -/
theorem stap_step_modulo_grad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {b θ Mc C0 : ℝ} (hb : 0 ≤ b) (hθ : 0 < θ)
    (hcon : StapContracts E Nc Nf b) (S Zf : Link4D Nf → E) (ψ : Site4D Nf → E)
    (hinv : linkNormSq (S - Zf - latticeGrad4D ψ) ≤ Mc * C0)
    (hcurl : coarseCurlForm Zf ≤ C0) :
    ∃ ψ' : Site4D Nc → E,
      linkNormSq (stapAvg (Nc := Nc) S - allOffsetsAvg (Nc := Nc) Zf - latticeGrad4D ψ') ≤
        ((1 + θ) * b * Mc + (1 + 1 / θ) * 1024) * C0 := by
  obtain ⟨φ, hφ⟩ := hcon (S - Zf - latticeGrad4D ψ)
  refine ⟨fun x ↦ ψ (dblSite4D x) + φ (dblSite4D x), ?_⟩
  have hid : stapAvg (Nc := Nc) S - allOffsetsAvg (Nc := Nc) Zf -
        latticeGrad4D (fun x : Site4D Nc ↦ ψ (dblSite4D x) + φ (dblSite4D x)) =
      (stapAvg (Nc := Nc) (S - Zf - latticeGrad4D ψ) -
          stapAvg (Nc := Nc) (latticeGrad4D φ)) +
        (stapAvg (Nc := Nc) Zf - allOffsetsAvg (Nc := Nc) Zf) := by
    rw [stapAvg_sub, stapAvg_sub, stapAvg_latticeGrad hNf, stapAvg_latticeGrad hNf]
    funext ℓ
    simp only [Pi.sub_apply, Pi.add_apply, latticeGrad4D]
    abel
  rw [hid]
  have h1 := linkNormSq_add_le_par
    (stapAvg (Nc := Nc) (S - Zf - latticeGrad4D ψ) - stapAvg (Nc := Nc) (latticeGrad4D φ))
    (stapAvg (Nc := Nc) Zf - allOffsetsAvg (Nc := Nc) Zf) θ hθ
  have h2 : linkNormSq (stapAvg (Nc := Nc) Zf - allOffsetsAvg (Nc := Nc) Zf) ≤
      1024 * coarseCurlForm Zf := sum_linStapledAvg_sub_allOffsetsAvg_sq_le hNf Zf
  have hθ1 : 0 ≤ 1 + θ := by linarith
  have hθ2 : 0 ≤ 1 + 1 / θ := by positivity
  have h3 := mul_le_mul_of_nonneg_left hφ hθ1
  have h4 := mul_le_mul_of_nonneg_left hinv (mul_nonneg hθ1 hb)
  have h5 := mul_le_mul_of_nonneg_left (h2.trans
    (mul_le_mul_of_nonneg_left hcurl (by norm_num : (0 : ℝ) ≤ 1024))) hθ2
  linarith [h1, h3, h4, h5]

/-! ## Section 3. The stapled readings of a sequence of lattices -/

/-- The reading of a link field of the finest lattice `Ns 0` at the level `j` of a sequence of
    lattices through the stapled averages of the block steps. -/
def seqStap {E : Type*} [AddCommGroup E] [Module ℝ E] (Ns : ℕ → Fin 4 → ℕ) :
    (j : ℕ) → (Link4D (Ns 0) → E) → Link4D (Ns j) → E
  | 0 => fun z ↦ z
  | j + 1 => fun z ↦ stapAvg (Nc := Ns (j + 1)) (seqStap Ns j z)

theorem seqStap_succ {E : Type*} [AddCommGroup E] [Module ℝ E] (Ns : ℕ → Fin 4 → ℕ) (j : ℕ)
    (z : Link4D (Ns 0) → E) :
    seqStap Ns (j + 1) z = stapAvg (Nc := Ns (j + 1)) (seqStap Ns j z) := rfl

theorem seqStap_add {E : Type*} [AddCommGroup E] [Module ℝ E] (Ns : ℕ → Fin 4 → ℕ) :
    ∀ (j : ℕ) (z w : Link4D (Ns 0) → E),
      seqStap Ns j (z + w) = seqStap Ns j z + seqStap Ns j w
  | 0, _, _ => rfl
  | j + 1, z, w => by
      rw [seqStap_succ, seqStap_succ, seqStap_succ, seqStap_add Ns j z w, stapAvg_add]

/-- **THE STAPLED READING AGAINST THE SIXTEEN-OFFSET READING AT EVERY LEVEL, MODULO A
    GRADIENT.** With the contraction `b` of the stapled average at every level, `θ > 0` and a
    number `Mc ≥ 0` with `(1 + θ) b Mc + (1 + 1/θ) 1024 ≤ Mc`: at every level `j ≤ K` and
    every finest field `z` there is a function `ψ` of the sites of the level with

        |seqStap Ns j z - seqAvg Ns j z - grad ψ|² ≤ Mc · curl (z). -/
theorem seqStap_sub_seqAvg_modulo_grad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Ns : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (Ns j μ)] {K : ℕ}
    (hNs : ∀ j < K, ∀ μ : Fin 4, Ns j μ = 2 * Ns (j + 1) μ) {b θ Mc : ℝ} (hb : 0 ≤ b)
    (hθ : 0 < θ) (hMc : 0 ≤ Mc) (hfix : (1 + θ) * b * Mc + (1 + 1 / θ) * 1024 ≤ Mc)
    (hcon : ∀ j < K, StapContracts E (Ns (j + 1)) (Ns j) b) :
    ∀ j ≤ K, ∀ z : Link4D (Ns 0) → E, ∃ ψ : Site4D (Ns j) → E,
      linkNormSq (seqStap Ns j z - seqAvg Ns j z - latticeGrad4D ψ) ≤ Mc * coarseCurlForm z
  | 0, _, z => by
      refine ⟨fun _ ↦ 0, ?_⟩
      have e : seqStap Ns 0 z - seqAvg Ns 0 z -
          latticeGrad4D (fun _ : Site4D (Ns 0) ↦ (0 : E)) = 0 := by
        funext ℓ
        change z ℓ - z ℓ - ((0 : E) - 0) = 0
        abel
      have h0 : linkNormSq (0 : Link4D (Ns 0) → E) = 0 := by
        unfold linkNormSq
        simp
      rw [e, h0]
      exact mul_nonneg hMc (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  | j + 1, hj, z => by
      obtain ⟨ψ, hψ⟩ := seqStap_sub_seqAvg_modulo_grad Ns hNs hb hθ hMc hfix hcon j
        (Nat.le_of_succ_le hj) z
      obtain ⟨ψ', hψ'⟩ := stap_step_modulo_grad (hNs j (Nat.lt_of_succ_le hj)) hb hθ
        (hcon j (Nat.lt_of_succ_le hj)) (seqStap Ns j z) (seqAvg Ns j z) ψ hψ
        (seqAvg_curl_le Ns hNs j (Nat.le_of_succ_le hj) z)
      refine ⟨ψ', le_trans hψ' ?_⟩
      exact mul_le_mul_of_nonneg_right hfix (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **THE HYPOTHESIS `hU` OF THE MODULUS OF ROOT 2284 FOR THE STAPLED READINGS AT EVERY LEVEL,
    WITH A CONSTANT FREE OF THE NUMBER OF THE LEVELS.** Under the hypotheses of
    `seqStap_sub_seqAvg_modulo_grad`: the curl form of the stapled reading of a finest field
    at any level `j ≤ K` is at most `2 + 48 Mc` times the curl form of the finest field. -/
theorem seqStap_curl_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ns : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (Ns j μ)] {K : ℕ}
    (hNs : ∀ j < K, ∀ μ : Fin 4, Ns j μ = 2 * Ns (j + 1) μ) {b θ Mc : ℝ} (hb : 0 ≤ b)
    (hθ : 0 < θ) (hMc : 0 ≤ Mc) (hfix : (1 + θ) * b * Mc + (1 + 1 / θ) * 1024 ≤ Mc)
    (hcon : ∀ j < K, StapContracts E (Ns (j + 1)) (Ns j) b) {j : ℕ} (hj : j ≤ K)
    (z : Link4D (Ns 0) → E) :
    coarseCurlForm (seqStap Ns j z) ≤ (2 + 48 * Mc) * coarseCurlForm z := by
  obtain ⟨ψ, hψ⟩ := seqStap_sub_seqAvg_modulo_grad Ns hNs hb hθ hMc hfix hcon j hj z
  have e : seqStap Ns j z = seqAvg Ns j z +
      (seqStap Ns j z - seqAvg Ns j z - latticeGrad4D ψ) + latticeGrad4D ψ := by abel
  have h1 : coarseCurlForm (seqStap Ns j z) = coarseCurlForm (seqAvg Ns j z +
      (seqStap Ns j z - seqAvg Ns j z - latticeGrad4D ψ)) := by
    rw [← coarseCurlForm_add_latticeGrad (seqAvg Ns j z +
      (seqStap Ns j z - seqAvg Ns j z - latticeGrad4D ψ)) ψ, ← e]
  have h2 := coarseCurlForm_add_le (seqAvg Ns j z)
    (seqStap Ns j z - seqAvg Ns j z - latticeGrad4D ψ)
  have h3 := seqAvg_curl_le Ns hNs j hj z
  have h4 := coarseCurlForm_le_linkNormSq (seqStap Ns j z - seqAvg Ns j z - latticeGrad4D ψ)
  rw [h1]
  linarith [h2, h3, h4, hψ]

/-- The curl bound of the stapled readings at the contraction `17/36`: the constant
    `505586`. -/
theorem seqStap_curl_le_of_contraction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Ns : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (Ns j μ)] {K : ℕ}
    (hNs : ∀ j < K, ∀ μ : Fin 4, Ns j μ = 2 * Ns (j + 1) μ)
    (hcon : ∀ j < K, StapContracts E (Ns (j + 1)) (Ns j) (17 / 36)) {j : ℕ} (hj : j ≤ K)
    (z : Link4D (Ns 0) → E) :
    coarseCurlForm (seqStap Ns j z) ≤ 505586 * coarseCurlForm z := by
  have h := seqStap_curl_le Ns hNs (b := 17 / 36) (θ := 1 / 2) (Mc := 10533) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hcon hj z
  have e : (2 + 48 * (10533 : ℝ)) = 505586 := by norm_num
  rw [e] at h
  exact h

/-! ## Section 4. The two hypotheses of the ladder step for the stapled readings -/

/-- A stapled reading after a map that reaches the gradients reaches them again. -/
theorem reachesGrad_stapAvg {E₀ E : Type*} [Add E₀] [AddCommGroup E] [Module ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {T : E₀ → Link4D Nf → E} {C : E₀ → ℝ}
    (hT : ReachesGrad T C) :
    ReachesGrad (fun z ↦ stapAvg (Nc := Nc) (T z)) C := by
  intro ψ
  obtain ⟨w, hw, hTw⟩ := hT (fun y : Site4D Nf ↦ ψ (fineBlock4D hNf y))
  refine ⟨w, hw, ?_⟩
  change stapAvg (Nc := Nc) (T w) = latticeGrad4D ψ
  rw [hTw, stapAvg_latticeGrad hNf]
  funext ℓ
  unfold latticeGrad4D
  simp only [fineBlock4D_dblSite4D]

/-- **THE HYPOTHESIS `hK2` OF THE LADDER STEP OF ROOT 2284 FOR A STAPLED READING AFTER ANY MAP
    THAT REACHES THE GRADIENTS,** from the contraction of the stapled average. -/
theorem stapAvg_contraction_modulo_gradients {E₀ E : Type*} [Add E₀]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {b : ℝ} (hcon : StapContracts E Nc Nf b) {T : E₀ → Link4D Nf → E}
    {C : E₀ → ℝ} (hT : ReachesGrad T C) (ρ : Link4D Nf → E) :
    ∃ w : E₀, (∀ z, C (z + w) = C z) ∧
      linkNormSq (stapAvg (Nc := Nc) ρ - stapAvg (Nc := Nc) (T w)) ≤ b * linkNormSq ρ := by
  obtain ⟨φ, hφ⟩ := hcon ρ
  obtain ⟨w, hw, hTw⟩ := hT φ
  refine ⟨w, hw, ?_⟩
  rw [hTw]
  exact hφ

/-- The stapled readings of every level reach the gradients under the curl form of the
    finest lattice. -/
theorem seqStap_reachesGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ns : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (Ns j μ)] {K : ℕ}
    (hNs : ∀ j < K, ∀ μ : Fin 4, Ns j μ = 2 * Ns (j + 1) μ) :
    ∀ j ≤ K, ReachesGrad (seqStap (E := E) Ns j) coarseCurlForm
  | 0, _ => reachesGrad_id_coarseCurlForm
  | j + 1, hj =>
      reachesGrad_stapAvg (hNs j (Nat.lt_of_succ_le hj))
        (seqStap_reachesGrad Ns hNs j (Nat.le_of_succ_le hj))

/-- **THE LADDER STEP AT EVERY LEVEL FOR THE STAPLED READINGS,** from the contraction `b` of
    the stapled average: the compliance factor `γ` of the remainder becomes `1 + γ b`. -/
theorem splitThrough_step_seqStap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ns : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (Ns j μ)] {K : ℕ}
    (hNs : ∀ j < K, ∀ μ : Fin 4, Ns j μ = 2 * Ns (j + 1) μ) {j : ℕ} (hj : j < K) {b : ℝ}
    (hb : 0 < b) (hcon : StapContracts E (Ns (j + 1)) (Ns j) b)
    {c a γ : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hγ : 0 < γ)
    (Z : Link4D (Ns j) → E) (Y : Link4D (Ns (j + 1)) → E) :
    splitThrough (seqStap Ns (j + 1)) coarseCurlForm linkNormSq c (a / (1 + γ * b)) Y ≤
      splitThrough (seqStap Ns j) coarseCurlForm linkNormSq c (a / γ) Z +
        a * linkNormSq (Y - stapAvg (Nc := Ns (j + 1)) Z) :=
  splitThrough_step (seqStap Ns j) (fun u : Link4D (Ns j) → E ↦ stapAvg (Nc := Ns (j + 1)) u)
    (C := coarseCurlForm) (Nf := linkNormSq) (Nc := linkNormSq) (b2 := b)
    (seqStap_add Ns j) (fun u v ↦ stapAvg_add u v)
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun u v θ hθ ↦ linkNormSq_add_le_par u v θ hθ) hb
    (fun ρ ↦ stapAvg_contraction_modulo_gradients hcon (seqStap_reachesGrad Ns hNs j hj.le) ρ)
    hc ha hγ Z Y

/-- **THE MODULUS AT EVERY LEVEL FOR THE STAPLED READINGS, WITH NO NUMBER OF LEVELS IN IT.**
    Under the hypotheses of `seqStap_curl_le`, from the inequality of the chart
    `|Z|² ≤ Kp · curl (Z) + Kw · K' Z` at a field `Z` of the level `j ≤ K`:

        |Z|² ≤ max (2 Kp (2 + 48 Mc) / c) (48 Kp / κ)
                 · splitThrough (seqStap Ns j) curl |·|² c κ Z + Kw · K' Z. -/
theorem norm_le_splitThrough_seqStap_add_kernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Ns : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (Ns j μ)] {K : ℕ}
    (hNs : ∀ j < K, ∀ μ : Fin 4, Ns j μ = 2 * Ns (j + 1) μ) {b θ Mc : ℝ} (hb : 0 ≤ b)
    (hθ : 0 < θ) (hMc : 0 ≤ Mc) (hfix : (1 + θ) * b * Mc + (1 + 1 / θ) * 1024 ≤ Mc)
    (hcon : ∀ j < K, StapContracts E (Ns (j + 1)) (Ns j) b) {j : ℕ} (hj : j ≤ K)
    {K' : (Link4D (Ns j) → E) → ℝ} {Kp Kw c κ : ℝ} (hKp : 0 ≤ Kp) (hc : 0 < c) (hκ : 0 < κ)
    {Z : Link4D (Ns j) → E} (hchart : linkNormSq Z ≤ Kp * coarseCurlForm Z + Kw * K' Z) :
    linkNormSq Z ≤ max (2 * Kp * (2 + 48 * Mc) / c) (2 * Kp * 24 / κ) *
        splitThrough (seqStap Ns j) coarseCurlForm linkNormSq c κ Z + Kw * K' Z :=
  norm_le_splitThrough_add_kernel (seqStap Ns j) (C := coarseCurlForm) (N := linkNormSq)
    (Cc := coarseCurlForm) (K' := K') (m := 24) (KU := 2 + 48 * Mc)
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun u v ↦ coarseCurlForm_add_le u v) (fun ρ ↦ coarseCurlForm_le_linkNormSq ρ)
    (fun z ↦ seqStap_curl_le Ns hNs hb hθ hMc hfix hcon hj z)
    (by positivity) hKp hc hκ hchart

end

end Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D
