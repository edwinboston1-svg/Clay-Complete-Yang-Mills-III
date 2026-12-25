/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SixteenOffsetAverageContractsTheLinkNormModuloACoarseGradient4D
import Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
/-!
# The two hypotheses of the ladder step for the sixteen-offset readings at every level

Namespace
`Aperanton.TwoHypothesesOfTheLadderStepForTheSixteenOffsetReadingsAtEveryLevel4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`splitThrough`, `splitThrough_step`, `norm_le_splitThrough_add_kernel`, `stepCompliance_le`
of root 2284; `allOffsetsAvg`, `coarseCurlForm`, the constant one of the curl form and the
constant 1024 of root 2466; the quarter contraction, the readings of a gradient and the
additivity of root 2469; `linStapledAvg` of root 485;
`latticeGrad4D` of root 864; `fineBlock4D` of root 852; `sum_plaq_four_links_eq` of root
2367; `linkNormSq` of root 2417.

## What it proves

1. `ReachesGrad T C`: a map `T` into the link fields of a lattice reaches the gradients under
   a form `C` of its source: every gradient is the image of an element whose addition changes
   no value of `C`. `reachesGrad_id_coarseCurlForm`; `reachesGrad_allOffsetsAvg`: a
   sixteen-offset reading after such a map reaches them again.
2. `allOffsetsAvg_contraction_modulo_gradients`: THE HYPOTHESIS `hK2` of `splitThrough_step`
   (root 2284) for a sixteen-offset reading after ANY map that reaches the gradients, with
   `b2 = 1/4`; `splitThrough_step_allOffsetsAvg_of_reaches`: the step.
3. `coarseCurlForm_allOffsetsAvg_le`, `curlBound_allOffsetsAvg`: THE HYPOTHESIS `hU` of
   `norm_le_splitThrough_add_kernel` (root 2284), `Cc (T z) ≤ KU * C z`, is kept by a
   sixteen-offset reading with its constant.
4. `coarseCurlForm_add_le`, `coarseCurlForm_le_linkNormSq`: the curl form of a sum is at most
   twice the sum of the curl forms, and the curl form is at most 24 times the squared norm.
5. `seqAvg Ns j`: for a sequence of lattices `Ns`, each the double of the next up to the
   level `K`, the reading at the level `j` of a link field of the finest lattice.
   `seqAvg_add`, `seqAvg_reachesGrad`; `seqAvg_curl_le`: `hU` AT EVERY LEVEL WITH THE CONSTANT
   ONE: `coarseCurlForm (seqAvg Ns j z) ≤ coarseCurlForm z` for `j ≤ K`.
6. `splitThrough_step_seqAvg`: THE LADDER STEP AT EVERY LEVEL `j < K`:
   `splitThrough (seqAvg Ns (j + 1)) curl |·|² c (a / (1 + γ / 4)) Y
      ≤ splitThrough (seqAvg Ns j) curl |·|² c (a / γ) Z + a |Y - allOffsetsAvg Z|²`.
7. `norm_le_splitThrough_seqAvg_add_kernel`: THE MODULUS AT EVERY LEVEL `j ≤ K`: from the
   inequality of the chart `|Z|² ≤ Kp · curl (Z) + Kw · K' Z` at a field `Z` of the level:
   `|Z|² ≤ max (2 Kp / c) (48 Kp / κ) · splitThrough (seqAvg Ns j) curl |·|² c κ Z
            + Kw · K' Z`.
8. `kernel_stap_ge_allOffsetsAvg`: for `0 ≤ a`, `0 < t`, a fine field `Z` and a coarse `Y`:
   `(a / (1 + t)) |Y - allOffsetsAvg Z|² - (a / t) · 1024 · curl (Z)
      ≤ a |Y - linStapledAvg Z|²`.

## The row

The ladder of root 2284 takes two hypotheses on the block average: the contraction `hK2` of
the remainders with `b2 < 1`, and the bound `hU` of the curl form of the iterated block
average of a finest field by the finest curl form; its modulus holds no number of levels
when `KU` and the compliance factor hold none. Root 2306 holds `hK2` for the stapled reading
of root 1516 with `b2 = 17/36`. For `hU` the library holds one level of the stapled average
with the constant 18444 (`retained_curl`, root 1686), a factor at each level. Here both
hypotheses are held at every level of a ladder whose readings are the averages over all
sixteen offsets: `KU = 1` (statement 5) and `b2 = 1/4` (statements 2 and 6), so the
compliance factor is at most `max (γ₀, 4/3)` at every level (`stepCompliance_le`) and the
modulus of statement 7 holds no number of levels. The kernel of a block step of the library
is typed through the stapled average; statement 8 bounds it from below by the kernel through
the sixteen-offset average less `1024 (a / t)` times the curl form of the fine displacement.

## The constants at the values the hypotheses force

The modulus of statement 7 is `min (c, κ / 24) / (2 Kp)`; with `κ = a / γ` and
`γ ≤ max (γ₀, 4/3)`, at `γ₀ ≤ 4/3`: at least `min (c, a / 32) / (2 Kp)`. Statement 8 at
`t = 1`: half of the sharpness `a` is kept, at the cost `1024 a` times the curl form of the
fine displacement; the desk reading in the place of 1024 is 0.434
(`proofplan_1219/vf/curlnorm4.out`; double precision, no part of a proof).

## The controls

At the desk. `K = 0`: the reading is the identity, `seqAvg_curl_le` is an equality and
statement 7 is `norm_le_splitThrough_add_kernel` with `T` the identity. Statement 8 at a
fine gradient `Z`: the two averages of `Z` are one coarse gradient, the curl form of `Z` is
zero, and the statement reads `(a / (1 + t)) |Y - avg Z|² ≤ a |Y - avg Z|²`.

## The field it works towards

The lower half of part (d1) of the rung theorem at every rung below the top with constants
free of the number of the rungs: the two hypotheses `hK2` and `hU` of the ladder of root
2284, whose consumers are `step_coercivity_of_splitThrough` and
`norm_le_splitThrough_add_kernel` (root 2284) and
`midpointCoercive_boxMarginal_of_splitThrough_step` (root 2331), the input `hcoer` of the
step of root 851. The statements it is on the way to: `hrung` and `hmom` of
`annulus_moment_of_rung_contractions_and_level_differences` (root 2455) at the levels below
the top, for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second
premise of `complete_of_cold_schedule_and_annulus_orders` (root 2374).
-/

set_option autoImplicit false

namespace Aperanton.TwoHypothesesOfTheLadderStepForTheSixteenOffsetReadingsAtEveryLevel4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
open Aperanton.LadderStepKeepsTheSplitFormOfTheEffectiveWeightAndAddsTheCompliances4D
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheFormOfTheBlockStep4D
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
open Aperanton.SixteenOffsetAverageContractsTheLinkNormModuloACoarseGradient4D

noncomputable section

open scoped BigOperators
open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D (fineBlock4D)
open Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
  (fineBlock4D_dblSite4D)
open Aperanton.CovariantPlaquetteCurlAndTheWireAgainstTheirLinearFormsNearTheUnit4D
  (sum_plaq_four_links_eq)

/-! ## Section 1. The readings that reach the gradients -/

/-- A map `T` into the link fields of a lattice REACHES THE GRADIENTS under a form `C` of its
    source when every gradient of the lattice is the image of an element whose addition
    changes no value of `C`. -/
def ReachesGrad {E₀ E : Type*} [Add E₀] [AddCommGroup E] {N : Fin 4 → ℕ}
    (T : E₀ → Link4D N → E) (C : E₀ → ℝ) : Prop :=
  ∀ φ : Site4D N → E, ∃ w : E₀, (∀ z, C (z + w) = C z) ∧ T w = latticeGrad4D φ

/-- The identity reaches the gradients under the curl form. -/
theorem reachesGrad_id_coarseCurlForm {E : Type*} [NormedAddCommGroup E] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] :
    ReachesGrad (fun z : Link4D N → E ↦ z) coarseCurlForm :=
  fun φ ↦ ⟨latticeGrad4D φ, fun z ↦ coarseCurlForm_add_latticeGrad z φ, rfl⟩

/-- The average over all sixteen offsets of the gradient of a function that is constant on
    the blocks is the gradient of the function of the blocks. -/
theorem allOffsetsAvg_latticeGrad_fineBlock {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (ψ : Site4D Nc → E) :
    allOffsetsAvg (Nc := Nc) (latticeGrad4D (fun y : Site4D Nf ↦ ψ (fineBlock4D hNf y))) =
      latticeGrad4D ψ := by
  funext ℓ
  rw [allOffsetsAvg_latticeGrad hNf]
  unfold latticeGrad4D
  simp only [fineBlock4D_dblSite4D]

/-- A sixteen-offset reading after a map that reaches the gradients reaches them again. -/
theorem reachesGrad_allOffsetsAvg {E₀ E : Type*} [Add E₀] [AddCommGroup E] [Module ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {T : E₀ → Link4D Nf → E} {C : E₀ → ℝ}
    (hT : ReachesGrad T C) :
    ReachesGrad (fun z ↦ allOffsetsAvg (Nc := Nc) (T z)) C := by
  intro ψ
  obtain ⟨w, hw, hTw⟩ := hT (fun y : Site4D Nf ↦ ψ (fineBlock4D hNf y))
  refine ⟨w, hw, ?_⟩
  change allOffsetsAvg (Nc := Nc) (T w) = latticeGrad4D ψ
  rw [hTw]
  exact allOffsetsAvg_latticeGrad_fineBlock hNf ψ

/-! ## Section 2. The two hypotheses of the ladder step for one more sixteen-offset reading -/

/-- **THE HYPOTHESIS `hK2` OF THE LADDER STEP OF ROOT 2284 FOR A SIXTEEN-OFFSET READING AFTER
    ANY MAP THAT REACHES THE GRADIENTS, WITH THE CONTRACTION ONE QUARTER.** -/
theorem allOffsetsAvg_contraction_modulo_gradients {E₀ E : Type*} [Add E₀]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {T : E₀ → Link4D Nf → E}
    {C : E₀ → ℝ} (hT : ReachesGrad T C) (ρ : Link4D Nf → E) :
    ∃ w : E₀, (∀ z, C (z + w) = C z) ∧
      linkNormSq (allOffsetsAvg (Nc := Nc) ρ - allOffsetsAvg (Nc := Nc) (T w)) ≤
        1 / 4 * linkNormSq ρ := by
  obtain ⟨φ, hφ⟩ := exists_grad_allOffsetsAvg_sub_sq_le hNf ρ
  obtain ⟨w, hw, hTw⟩ := hT φ
  refine ⟨w, hw, ?_⟩
  rw [hTw]
  exact hφ

/-- **THE LADDER STEP FOR A SIXTEEN-OFFSET READING AFTER ANY ADDITIVE MAP THAT REACHES THE
    GRADIENTS.** The compliance factor `γ` of the remainder becomes `1 + γ / 4`. -/
theorem splitThrough_step_allOffsetsAvg_of_reaches {E₀ E : Type*} [AddCommGroup E₀]
    [Nonempty E₀] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (T : E₀ → Link4D Nf → E) {C : E₀ → ℝ} (hTadd : ∀ z w, T (z + w) = T z + T w)
    (hC : ∀ z, 0 ≤ C z) (hT : ReachesGrad T C) {c a γ : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hγ : 0 < γ) (Z : Link4D Nf → E) (Y : Link4D Nc → E) :
    splitThrough (fun z ↦ allOffsetsAvg (Nc := Nc) (T z)) C linkNormSq c
        (a / (1 + γ * (1 / 4))) Y ≤
      splitThrough T C linkNormSq c (a / γ) Z +
        a * linkNormSq (Y - allOffsetsAvg (Nc := Nc) Z) :=
  splitThrough_step T (fun u : Link4D Nf → E ↦ allOffsetsAvg (Nc := Nc) u)
    (C := C) (Nf := linkNormSq) (Nc := linkNormSq) (b2 := 1 / 4)
    hTadd (fun u v ↦ allOffsetsAvg_add_fun u v) hC
    (fun ρ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun u v θ hθ ↦ linkNormSq_add_le_par u v θ hθ) (by norm_num)
    (fun ρ ↦ allOffsetsAvg_contraction_modulo_gradients hNf hT ρ) hc ha hγ Z Y

/-- The curl form of the average over all sixteen offsets is at most the curl form of the
    fine field. -/
theorem coarseCurlForm_allOffsetsAvg_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (A : Link4D Nf → E) :
    coarseCurlForm (allOffsetsAvg (Nc := Nc) A) ≤ coarseCurlForm A :=
  sum_linPlaqCurl_allOffsetsAvg_sq_le hNf A

/-- **THE HYPOTHESIS `hU` OF THE MODULUS OF ROOT 2284 IS KEPT BY A SIXTEEN-OFFSET READING,
    WITH ITS CONSTANT.** -/
theorem curlBound_allOffsetsAvg {E₀ E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {T : E₀ → Link4D Nf → E} {C : E₀ → ℝ} {KU : ℝ}
    (hU : ∀ z, coarseCurlForm (T z) ≤ KU * C z) (z : E₀) :
    coarseCurlForm (allOffsetsAvg (Nc := Nc) (T z)) ≤ KU * C z :=
  (coarseCurlForm_allOffsetsAvg_le hNf (T z)).trans (hU z)

/-! ## Section 3. The curl form against itself and against the norm -/

theorem linPlaqCurl_add_fields {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ}
    (u v : Link4D N → E) (P : Plaquette4D N) :
    linPlaqCurl (u + v) P = linPlaqCurl u P + linPlaqCurl v P := by
  unfold linPlaqCurl
  dsimp only [Pi.add_apply]
  abel

theorem coarseCurlForm_add_le {E : Type*} [NormedAddCommGroup E] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (u v : Link4D N → E) :
    coarseCurlForm (u + v) ≤ 2 * coarseCurlForm u + 2 * coarseCurlForm v := by
  unfold coarseCurlForm
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun P _ ↦ ?_
  rw [linPlaqCurl_add_fields]
  have h := norm_add_le (linPlaqCurl u P) (linPlaqCurl v P)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [h2, sq_nonneg (‖linPlaqCurl u P‖ - ‖linPlaqCurl v P‖)]

/-- The curl form of a link field is at most 24 times its squared norm: a plaquette has four
    links and a link lies on six plaquettes. -/
theorem coarseCurlForm_le_linkNormSq {E : Type*} [NormedAddCommGroup E] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (ρ : Link4D N → E) :
    coarseCurlForm ρ ≤ 24 * linkNormSq ρ := by
  have hp : ∀ p : Plaquette4D N, ‖linPlaqCurl ρ p‖ ^ 2 ≤
      4 * (‖ρ (p.1, p.2.1.1)‖ ^ 2 + ‖ρ (shiftSite4D p.1 p.2.1.1, p.2.1.2)‖ ^ 2 +
        ‖ρ (shiftSite4D p.1 p.2.1.2, p.2.1.1)‖ ^ 2 + ‖ρ (p.1, p.2.1.2)‖ ^ 2) := by
    intro p
    have e : linPlaqCurl ρ p = ρ (p.1, p.2.1.1) + ρ (shiftSite4D p.1 p.2.1.1, p.2.1.2) +
        -ρ (shiftSite4D p.1 p.2.1.2, p.2.1.1) + -ρ (p.1, p.2.1.2) := by
      unfold linPlaqCurl
      dsimp only
      abel
    rw [e]
    have h := norm_add_four_sq_le (ρ (p.1, p.2.1.1)) (ρ (shiftSite4D p.1 p.2.1.1, p.2.1.2))
      (-ρ (shiftSite4D p.1 p.2.1.2, p.2.1.1)) (-ρ (p.1, p.2.1.2))
    rw [norm_neg, norm_neg] at h
    exact h
  have hs := Finset.sum_le_sum fun (p : Plaquette4D N)
    (_ : p ∈ (Finset.univ : Finset (Plaquette4D N))) ↦ hp p
  rw [← Finset.mul_sum, sum_plaq_four_links_eq (fun e : Link4D N ↦ ‖ρ e‖ ^ 2)] at hs
  unfold coarseCurlForm linkNormSq
  linarith [hs]

/-! ## Section 4. A sequence of lattices, each the double of the next -/

/-- The reading of a link field of the finest lattice `Ns 0` at the level `j` of a sequence of
    lattices: the average over all sixteen offsets, `j` times. -/
def seqAvg {E : Type*} [AddCommGroup E] [Module ℝ E] (Ns : ℕ → Fin 4 → ℕ) :
    (j : ℕ) → (Link4D (Ns 0) → E) → Link4D (Ns j) → E
  | 0 => fun z ↦ z
  | j + 1 => fun z ↦ allOffsetsAvg (Nc := Ns (j + 1)) (seqAvg Ns j z)

theorem seqAvg_succ {E : Type*} [AddCommGroup E] [Module ℝ E] (Ns : ℕ → Fin 4 → ℕ) (j : ℕ)
    (z : Link4D (Ns 0) → E) :
    seqAvg Ns (j + 1) z = allOffsetsAvg (Nc := Ns (j + 1)) (seqAvg Ns j z) := rfl

theorem seqAvg_add {E : Type*} [AddCommGroup E] [Module ℝ E] (Ns : ℕ → Fin 4 → ℕ) :
    ∀ (j : ℕ) (z w : Link4D (Ns 0) → E),
      seqAvg Ns j (z + w) = seqAvg Ns j z + seqAvg Ns j w
  | 0, _, _ => rfl
  | j + 1, z, w => by
      rw [seqAvg_succ, seqAvg_succ, seqAvg_succ, seqAvg_add Ns j z w, allOffsetsAvg_add_fun]

/-- The readings of every level reach the gradients under the curl form of the finest
    lattice. -/
theorem seqAvg_reachesGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ns : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (Ns j μ)] {K : ℕ}
    (hNs : ∀ j < K, ∀ μ : Fin 4, Ns j μ = 2 * Ns (j + 1) μ) :
    ∀ j ≤ K, ReachesGrad (seqAvg (E := E) Ns j) coarseCurlForm
  | 0, _ => reachesGrad_id_coarseCurlForm
  | j + 1, hj =>
      reachesGrad_allOffsetsAvg (hNs j (Nat.lt_of_succ_le hj))
        (seqAvg_reachesGrad Ns hNs j (Nat.le_of_succ_le hj))

/-- **THE HYPOTHESIS `hU` AT EVERY LEVEL, WITH THE CONSTANT ONE.** The curl form of the reading
    of a finest field at any level is at most the curl form of the finest field. -/
theorem seqAvg_curl_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ns : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (Ns j μ)] {K : ℕ}
    (hNs : ∀ j < K, ∀ μ : Fin 4, Ns j μ = 2 * Ns (j + 1) μ) :
    ∀ j ≤ K, ∀ z : Link4D (Ns 0) → E, coarseCurlForm (seqAvg Ns j z) ≤ coarseCurlForm z
  | 0, _, _ => le_refl _
  | j + 1, hj, z =>
      (coarseCurlForm_allOffsetsAvg_le (hNs j (Nat.lt_of_succ_le hj)) (seqAvg Ns j z)).trans
        (seqAvg_curl_le Ns hNs j (Nat.le_of_succ_le hj) z)

/-- **THE LADDER STEP AT EVERY LEVEL OF THE SEQUENCE, WITH THE CONTRACTION ONE QUARTER.** -/
theorem splitThrough_step_seqAvg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ns : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (Ns j μ)] {K : ℕ}
    (hNs : ∀ j < K, ∀ μ : Fin 4, Ns j μ = 2 * Ns (j + 1) μ) {j : ℕ} (hj : j < K)
    {c a γ : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hγ : 0 < γ)
    (Z : Link4D (Ns j) → E) (Y : Link4D (Ns (j + 1)) → E) :
    splitThrough (seqAvg Ns (j + 1)) coarseCurlForm linkNormSq c
        (a / (1 + γ * (1 / 4))) Y ≤
      splitThrough (seqAvg Ns j) coarseCurlForm linkNormSq c (a / γ) Z +
        a * linkNormSq (Y - allOffsetsAvg (Nc := Ns (j + 1)) Z) :=
  splitThrough_step_allOffsetsAvg_of_reaches (hNs j hj) (seqAvg Ns j) (seqAvg_add Ns j)
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (seqAvg_reachesGrad Ns hNs j hj.le) hc ha hγ Z Y

/-- **THE MODULUS AT EVERY LEVEL OF THE SEQUENCE, WITH NO NUMBER OF LEVELS IN IT.** From the
    inequality of the chart `|Z|² ≤ Kp · curl (Z) + Kw · K' Z` at a field `Z` of the level
    `j`:

        |Z|² ≤ max (2 Kp / c) (48 Kp / κ) · splitThrough (seqAvg Ns j) curl |·|² c κ Z
                 + Kw · K' Z. -/
theorem norm_le_splitThrough_seqAvg_add_kernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Ns : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (Ns j μ)] {K : ℕ}
    (hNs : ∀ j < K, ∀ μ : Fin 4, Ns j μ = 2 * Ns (j + 1) μ) {j : ℕ} (hj : j ≤ K)
    {K' : (Link4D (Ns j) → E) → ℝ} {Kp Kw c κ : ℝ} (hKp : 0 ≤ Kp) (hc : 0 < c) (hκ : 0 < κ)
    {Z : Link4D (Ns j) → E} (hchart : linkNormSq Z ≤ Kp * coarseCurlForm Z + Kw * K' Z) :
    linkNormSq Z ≤ max (2 * Kp * 1 / c) (2 * Kp * 24 / κ) *
        splitThrough (seqAvg Ns j) coarseCurlForm linkNormSq c κ Z + Kw * K' Z :=
  norm_le_splitThrough_add_kernel (seqAvg Ns j) (C := coarseCurlForm) (N := linkNormSq)
    (Cc := coarseCurlForm) (K' := K') (m := 24) (KU := 1)
    (fun z ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun ρ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun u v ↦ coarseCurlForm_add_le u v) (fun ρ ↦ coarseCurlForm_le_linkNormSq ρ)
    (fun z ↦ by
      rw [one_mul]
      exact seqAvg_curl_le Ns hNs j hj z)
    zero_le_one hKp hc hκ hchart

/-! ## Section 5. From the kernel through the stapled average to the kernel through the
average over all sixteen offsets -/

theorem kernel_arith {a t A B D Cz : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (hD : D ≤ 1024 * Cz)
    (hQ : t * A ≤ t * (1 + t) * B + (1 + t) * D) :
    a / (1 + t) * A - a / t * (1024 * Cz) ≤ a * B := by
  have h1t : 0 < 1 + t := by linarith
  have ha1 : a / (1 + t) * (1 + t) = a := div_mul_cancel₀ a h1t.ne'
  have ha2 : a / t * t = a := div_mul_cancel₀ a ht.ne'
  have ha0 : 0 ≤ a / (1 + t) := div_nonneg ha h1t.le
  have hb0 : 0 ≤ a / t := div_nonneg ha ht.le
  have h3a := mul_le_mul_of_nonneg_left hQ ha0
  have e1 : a / (1 + t) * (t * (1 + t) * B + (1 + t) * D) = t * (a * B + a / t * D) := by
    linear_combination (t * B + D) * ha1 - D * ha2
  have h3 : t * (a / (1 + t) * A) ≤ t * (a * B + a / t * D) := by
    linarith [h3a, e1]
  have h4 := le_of_mul_le_mul_left h3 ht
  have h5 := mul_le_mul_of_nonneg_left hD hb0
  linarith [h4, h5]

/-- **THE KERNEL THROUGH THE STAPLED AVERAGE AGAINST THE KERNEL THROUGH THE AVERAGE OVER ALL
    SIXTEEN OFFSETS.** For `0 ≤ a`, `0 < t`, every fine field `Z` and coarse field `Y`:

        (a / (1 + t)) |Y - allOffsetsAvg Z|² - (a / t) · 1024 · curl (Z)
          ≤ a |Y - linStapledAvg Z|². -/
theorem kernel_stap_ge_allOffsetsAvg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t)
    (Z : Link4D Nf → E) (Y : Link4D Nc → E) :
    a / (1 + t) * linkNormSq (Y - allOffsetsAvg (Nc := Nc) Z) -
        a / t * (1024 * coarseCurlForm Z) ≤
      a * linkNormSq (Y - fun ℓ : Link4D Nc ↦ linStapledAvg (Nc := Nc) Z ℓ) := by
  have hD : linkNormSq ((fun ℓ : Link4D Nc ↦ linStapledAvg (Nc := Nc) Z ℓ) -
      allOffsetsAvg (Nc := Nc) Z) ≤ 1024 * coarseCurlForm Z :=
    sum_linStapledAvg_sub_allOffsetsAvg_sq_le hNf Z
  have hY : Y - allOffsetsAvg (Nc := Nc) Z =
      (Y - fun ℓ : Link4D Nc ↦ linStapledAvg (Nc := Nc) Z ℓ) +
        ((fun ℓ : Link4D Nc ↦ linStapledAvg (Nc := Nc) Z ℓ) - allOffsetsAvg (Nc := Nc) Z) := by
    abel
  have hQ := mul_linkNormSq_add_le ht.le
    (Y - fun ℓ : Link4D Nc ↦ linStapledAvg (Nc := Nc) Z ℓ)
    ((fun ℓ : Link4D Nc ↦ linStapledAvg (Nc := Nc) Z ℓ) - allOffsetsAvg (Nc := Nc) Z)
  rw [← hY] at hQ
  exact kernel_arith ha ht hD hQ

end

end Aperanton.TwoHypothesesOfTheLadderStepForTheSixteenOffsetReadingsAtEveryLevel4D
