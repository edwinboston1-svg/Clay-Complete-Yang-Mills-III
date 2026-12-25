/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.GaussianPartOfALadderFromBelowByTheParallelFormOfItsTopLevelInStapledReadings4D
import Aperanton.StapledAverageOfTheBlockStepIsTheStapledReadingAndContractsOnEuclideanFields4D
import Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D
import Aperanton.TwoHypothesesOfTheLadderStepForTheSixteenOffsetReadingsAtEveryLevel4D
import Aperanton.SixteenOffsetAverageContractsTheLinkNormModuloACoarseGradient4D
import Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
import Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
/-!
# The iterated block Schur form from below by the parallel form of its level, at every depth

Namespace
`Aperanton.IteratedBlockSchurFormFromBelowByTheParallelFormOfItsLevelAtEveryDepth4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`blockSchurStepForm4D`, `iterBlockSchurForm4D` of root 872 (the form of `J` block steps, the
iterated infimum over the fields off the trees); `splitThrough`, `splitThrough_step`,
`splitThrough_le`, `le_splitThrough` of root 2284; `coarseCurlForm`, `allOffsetsAvg`,
`mul_linkNormSq_add_le` of root 2466; `coarseCurlForm_add_latticeGrad`, `linkNormSq_add_le_par`
of root 2469; `ReachesGrad`, `coarseCurlForm_allOffsetsAvg_le`, `coarseCurlForm_add_le`,
`coarseCurlForm_le_linkNormSq` of root 2474; `stapAvg`, `StapContracts`, `stap_step_modulo_grad`,
`reachesGrad_stapAvg`, `stapAvg_contraction_modulo_gradients` of root 2477; the contraction
`17/36` on Euclidean fields of root 2482; `parallel_arith_gen`, `splitThrough_mono_coeff`,
`chainKappa` with its three bounds and `linkNormSq_zero` of root 2484; `linkNormSq` of root
2417; `scaleBox4D` of root 491.

## What it proves

1. `CurlReading T A C Mc`: A PAIR OF READINGS of a source into the link fields of a lattice,
   with a form `C` of the source: `T` is additive and reaches the gradients under `C`, `C` is
   nonnegative, the curl form of `A z` is at most `C z`, and `T z` is, up to a gradient,
   within `Mc · C z` of `A z` in the squared norm. `curlReading_id`: the identity with the curl
   form is such a pair. `curlReading_step`: ONE BLOCK STEP KEEPS THE PAIR with the same
   constant: under the contraction `b` of the stapled average modulo gradients and
   `(1 + θ) b Mc + (1 + 1/θ) 1024 ≤ Mc`, the pair `(stapAvg ∘ T, allOffsetsAvg ∘ A)` is a pair
   of readings into the link fields of the coarse lattice.
2. `curlReading_ge_parallel`: the split form through a pair of readings is at least the
   parallel form of the lattice with ONE additive loss: for `0 ≤ κ`, `0 < t`, `Mc κ / t ≤ c`:
   `splitThrough id curl |·|² (c - Mc κ / t) (κ / (1 + t)) Y ≤ splitThrough T C |·|² c κ Y`.
   `curlReading_split_step`: the ladder step of root 2284 through a pair of readings.
3. `DominatesSplit q Mc c κ`: the form `q` is at least the split form, with the coefficients
   `c`, `κ`, of some pair of readings with the constant `Mc`.
   `dominatesSplit_iterBlockSchurForm4D`: THE FORM OF `J` BLOCK STEPS OF ROOT 872 IS ABOVE THE
   SPLIT FORM OF A PAIR OF READINGS AT EVERY DEPTH, with the coefficient ONE of the curl form
   and the coefficient `chainKappa b aSeq κ₀ J` of the remainder.
4. `iterBlockSchurForm4D_ge_parallel`: THE FORM OF `J` BLOCK STEPS FROM BELOW BY THE PARALLEL
   FORM OF ITS LEVEL, WITH NO NUMBER OF STEPS IN THE CONSTANTS: with sharpnesses in
   `[amin, amax]`, `0 < t` and `Mc amax / t ≤ 1`, for every `J` and every link field `Y`:
   `splitThrough id curl |·|² (1 - Mc amax / t) (amin (1 - b) / (1 + t)) Y
      ≤ iterBlockSchurForm4D E aSeq J Nc Y`.
5. `splitThrough_id_ge_min_mul_curl`: the parallel form with the coefficients `c`, `κ` is at
   least `min (c / 2) (κ / 48)` times the curl form. `iterBlockSchurForm4D_ge_curl`: ONE
   MULTIPLE OF THE CURL FORM, THE SAME AT EVERY DEPTH:
   `min ((1 - Mc amax / t) / 2) (amin (1 - b) / (1 + t) / 48) · curl (Y)
      ≤ iterBlockSchurForm4D E aSeq J Nc Y`.
6. `iterBlockSchurForm4D_ge_parallel_euclidean`, `iterBlockSchurForm4D_ge_curl_euclidean`: for
   fields with values in a Euclidean space, with no hypothesis on the reading: the constants
   `1 - 10533 amax / t` and `(19/36) amin / (1 + t)`.
7. `midpoint_parallel_of_iterBlockSchurForm4D`: a weight whose midpoint defect is `κ / 8` times
   the form of `J` block steps (the hypothesis of
   `boxMarginalNegLog_iterated_zeroLoss_formSchur` of root 872) has `κ / 8` times the parallel
   form of its level as a midpoint defect, the same `κ` and the same form at every depth.

## The row

Root 872 defines the form of `J` block steps as an iterated infimum and bounds it from above
at every depth by `1 + 256 (a_0 + … + a_(J-1))` times the curl form; from below it holds one
step, with the constant `min (1/18444) (a_0 / 72)`, and root 900 holds the same one step for
a dial. A bound from below through `J` steps by `J` uses of the one-step bound loses a factor
at each step. Here the induction on the depth runs in the recursion of root 872 itself and
carries, in the place of a multiple of the curl form, the split form through a pair of
readings of the finest field: the stapled readings, which the infimum of a step pairs with
the kernel, and the sixteen-offset readings, whose curl form is at most the finest curl form
with the constant ONE (root 2466). The step of root 2284 keeps the coefficient of the curl
form and adds the compliances; the two readings differ at every depth, up to a gradient, by a
field of squared norm at most `Mc` times the finest curl form (root 2477); so the loss is ONE
additive term on the coefficient of the curl form, read once at the depth where the form is
used. The type of the finest fields changes with the depth; the statement carried through
the induction hides it under an existential quantifier (`DominatesSplit`), so that no
transport along an equality of lattices enters.

## The constants at the values the hypotheses force

At `b = 17/36`, `θ = 1/2`, `Mc = 10533` (statement 6) and `t = 1`: the sharpnesses are asked
at most `1/10533 = 9.49 · 10⁻⁵` of the coefficient of the curl form. At the sharpness `10⁻¹⁷`
at every step: the coefficients of the parallel form are `1 - 1.05 · 10⁻¹³` and
`2.64 · 10⁻¹⁸`, and the one multiple of the curl form of statement 5 is `5.50 · 10⁻²⁰` at
EVERY depth; the one-step constant of root 872 there is `1.39 · 10⁻¹⁹`. At the sharpness
`1/21066`: the coefficients are `1/2` and `1.25 · 10⁻⁵`, the multiple `2.61 · 10⁻⁷`.

## The controls

At the desk. `J = 0`: the form is the curl form and statement 4 reads
`splitThrough id … Y ≤ curl (Y)`, which holds at the pair `(Y, 0)`. A gradient `Y`: the form
of `J` steps is zero (root 872) and the parallel form is zero at the pair `(Y, 0)`. `Mc = 0`
is not admitted by the condition on `Mc`.

## The field it works towards

The form `q` of `MidpointCoercive` (root 851) at every level with constants free of the level:
the second-order part of the classical potential of a level in the chart modulus of the weight
of every level (parts (d1), (d2) of the rung theorem, the plan of the seven statements,
section 3), which the locality at every level and the weight of rough screens take for the
first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).
-/

set_option autoImplicit false

namespace Aperanton.IteratedBlockSchurFormFromBelowByTheParallelFormOfItsLevelAtEveryDepth4D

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
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D
open Aperanton.StapledAverageOfTheBlockStepIsTheStapledReadingAndContractsOnEuclideanFields4D
open Aperanton.GaussianPartOfALadderFromBelowByTheParallelFormOfItsTopLevelInStapledReadings4D

noncomputable section

open scoped BigOperators
open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
  (blockSchurStepForm4D iterBlockSchurForm4D)

universe uCR

/-! ## Section 1. A pair of readings of a source that carries the split form -/

/-- A PAIR OF READINGS OF A SOURCE INTO THE LINK FIELDS OF A LATTICE, WITH A FORM OF THE
    SOURCE: `T` is additive and reaches the gradients under `C`; `C` is nonnegative; the curl
    form of `A z` is at most `C z`; and `T z` is, up to a gradient, within `Mc · C z` of `A z`
    in the squared norm. -/
structure CurlReading {E₀ : Type*} [AddCommGroup E₀] {E : Type*} [NormedAddCommGroup E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (T A : E₀ → Link4D N → E) (C : E₀ → ℝ) (Mc : ℝ) :
    Prop where
  add : ∀ z w, T (z + w) = T z + T w
  nonneg : ∀ z, 0 ≤ C z
  reach : ReachesGrad T C
  curl : ∀ z, coarseCurlForm (A z) ≤ C z
  near : ∀ z, ∃ ψ : Site4D N → E, linkNormSq (T z - A z - latticeGrad4D ψ) ≤ Mc * C z

/-- The identity and the identity, with the curl form: the pair of readings of the link fields
    of a lattice into themselves. -/
theorem curlReading_id {E : Type*} [NormedAddCommGroup E] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {Mc : ℝ} (hMc : 0 ≤ Mc) :
    CurlReading (fun z : Link4D N → E ↦ z) (fun z : Link4D N → E ↦ z) coarseCurlForm Mc where
  add := fun _ _ ↦ rfl
  nonneg := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  reach := reachesGrad_id_coarseCurlForm
  curl := fun _ ↦ le_rfl
  near := fun z ↦ ⟨fun _ ↦ 0, by
    have h0 : z - z - latticeGrad4D (fun _ : Site4D N ↦ (0 : E)) = 0 := by
      funext ℓ
      simp [latticeGrad4D]
    have h1 : linkNormSq (z - z - latticeGrad4D (fun _ : Site4D N ↦ (0 : E))) = 0 := by
      rw [h0, linkNormSq_zero]
    have h2 : 0 ≤ Mc * coarseCurlForm z :=
      mul_nonneg hMc (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact h1.le.trans h2⟩

/-- **ONE BLOCK STEP KEEPS A PAIR OF READINGS.** If `(T, A, C)` is a pair of readings into the
    link fields of the fine lattice with the constant `Mc`, the stapled average contracts
    modulo gradients with the constant `b`, and `(1 + θ) b Mc + (1 + 1/θ) 1024 ≤ Mc`, then
    `(stapAvg ∘ T, allOffsetsAvg ∘ A, C)` is a pair of readings into the link fields of the
    coarse lattice with the same constant. -/
theorem curlReading_step {E₀ : Type*} [AddCommGroup E₀] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {b θ Mc : ℝ} (hb : 0 ≤ b) (hθ : 0 < θ)
    (hfix : (1 + θ) * b * Mc + (1 + 1 / θ) * 1024 ≤ Mc) (hcon : StapContracts E Nc Nf b)
    {T A : E₀ → Link4D Nf → E} {C : E₀ → ℝ} (h : CurlReading T A C Mc) :
    CurlReading (fun z ↦ stapAvg (Nc := Nc) (T z))
      (fun z ↦ allOffsetsAvg (Nc := Nc) (A z)) C Mc where
  add := fun z w ↦ by
    rw [h.add z w, stapAvg_add]
  nonneg := h.nonneg
  reach := reachesGrad_stapAvg hNf h.reach
  curl := fun z ↦ (coarseCurlForm_allOffsetsAvg_le hNf (A z)).trans (h.curl z)
  near := fun z ↦ by
    obtain ⟨ψ, hψ⟩ := h.near z
    obtain ⟨ψ', hψ'⟩ := stap_step_modulo_grad hNf hb hθ hcon (T z) (A z) ψ hψ (h.curl z)
    exact ⟨ψ', hψ'.trans (mul_le_mul_of_nonneg_right hfix (h.nonneg z))⟩

/-- **THE SPLIT FORM THROUGH A PAIR OF READINGS FROM BELOW BY THE PARALLEL FORM OF THE
    LATTICE, WITH ONE ADDITIVE LOSS.** For `0 ≤ κ`, `0 < t`, `Mc κ / t ≤ c`:

        splitThrough id curl |·|² (c - Mc κ / t) (κ / (1 + t)) Y ≤ splitThrough T C |·|² c κ Y. -/
theorem curlReading_ge_parallel {E₀ : Type*} [AddCommGroup E₀] {E : Type*}
    [NormedAddCommGroup E] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {T A : E₀ → Link4D N → E}
    {C : E₀ → ℝ} {Mc : ℝ} (h : CurlReading T A C Mc) {c κ t : ℝ} (hκ : 0 ≤ κ) (ht : 0 < t)
    (hc : Mc * κ / t ≤ c) (Y : Link4D N → E) :
    splitThrough (fun Z : Link4D N → E ↦ Z) coarseCurlForm linkNormSq
        (c - Mc * κ / t) (κ / (1 + t)) Y ≤ splitThrough T C linkNormSq c κ Y := by
  have h1t : 0 < 1 + t := by linarith
  refine le_splitThrough _ _ _ _ _ fun z ρ hzρ ↦ ?_
  obtain ⟨ψ, hψ⟩ := h.near z
  have hsplit : (A z + latticeGrad4D ψ) + (Y - (A z + latticeGrad4D ψ)) = Y :=
    add_sub_cancel _ _
  have h0 := splitThrough_le (fun Z : Link4D N → E ↦ Z)
    (C := coarseCurlForm) (N := linkNormSq)
    (fun z ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun ρ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (sub_nonneg.mpr hc) (div_nonneg hκ h1t.le) hsplit
  have hA : coarseCurlForm (A z + latticeGrad4D ψ) ≤ C z := by
    rw [coarseCurlForm_add_latticeGrad]
    exact h.curl z
  have hY : Y - (A z + latticeGrad4D ψ) = ρ + (T z - A z - latticeGrad4D ψ) := by
    rw [← hzρ]
    abel
  have hQ := mul_linkNormSq_add_le ht.le ρ (T z - A z - latticeGrad4D ψ)
  rw [← hY] at hQ
  exact le_trans h0 (parallel_arith_gen hκ ht hc hA hψ hQ)

/-- **THE LADDER STEP OF ROOT 2284 THROUGH A PAIR OF READINGS.** With the contraction `b` of
    the stapled average modulo gradients, for `0 ≤ c`, `0 ≤ a`, `0 < γ`, a field `Z` of the
    fine lattice and a field `Y` of the coarse lattice:

        splitThrough (stapAvg ∘ T) C |·|² c (a / (1 + γ b)) Y
          ≤ splitThrough T C |·|² c (a / γ) Z + a · |Y - stapAvg Z|². -/
theorem curlReading_split_step {E₀ : Type*} [AddCommGroup E₀] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {b : ℝ} (hb : 0 < b) (hcon : StapContracts E Nc Nf b)
    {T A : E₀ → Link4D Nf → E} {C : E₀ → ℝ} {Mc : ℝ} (h : CurlReading T A C Mc) {c a γ : ℝ}
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hγ : 0 < γ) (Z : Link4D Nf → E) (Y : Link4D Nc → E) :
    splitThrough (fun z ↦ stapAvg (Nc := Nc) (T z)) C linkNormSq c (a / (1 + γ * b)) Y ≤
      splitThrough T C linkNormSq c (a / γ) Z +
        a * linkNormSq (Y - stapAvg (Nc := Nc) Z) :=
  splitThrough_step T (fun u : Link4D Nf → E ↦ stapAvg (Nc := Nc) u)
    (C := C) (Nf := linkNormSq) (Nc := linkNormSq) (b2 := b)
    h.add (fun u v ↦ stapAvg_add u v) h.nonneg
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun u v θ hθ ↦ linkNormSq_add_le_par u v θ hθ) hb
    (fun ρ ↦ stapAvg_contraction_modulo_gradients hcon h.reach ρ)
    hc ha hγ Z Y

/-! ## Section 2. The iterated block Schur form is above the split form of a pair of
readings, at every depth -/

/-- A form `q` on the link fields of a lattice is at least the split form, with the
    coefficients `c`, `κ`, of a pair of readings with the constant `Mc`. -/
def DominatesSplit {E : Type uCR} [NormedAddCommGroup E] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : (Link4D N → E) → ℝ) (Mc c κ : ℝ) : Prop :=
  ∃ (E₀ : Type uCR) (_ : AddCommGroup E₀) (T A : E₀ → Link4D N → E) (C : E₀ → ℝ),
    CurlReading T A C Mc ∧ ∀ Y, splitThrough T C linkNormSq c κ Y ≤ q Y

/-- **THE ITERATED BLOCK SCHUR FORM OF ROOT 872 IS ABOVE THE SPLIT FORM OF A PAIR OF READINGS,
    AT EVERY DEPTH, WITH THE COEFFICIENT ONE OF THE CURL FORM.** Under the contraction `b` of
    the stapled average between every lattice and its double and
    `(1 + θ) b Mc + (1 + 1/θ) 1024 ≤ Mc`, for positive sharpnesses and every `κ₀ > 0`: the
    form `iterBlockSchurForm4D E aSeq J Nc` is at least the split form, with the coefficients
    `1` and `chainKappa b aSeq κ₀ J`, of a pair of readings with the constant `Mc`. -/
theorem dominatesSplit_iterBlockSchurForm4D {E : Type uCR} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {b θ Mc κ₀ : ℝ} (hb : 0 < b) (hθ : 0 < θ) (hMc : 0 ≤ Mc)
    (hfix : (1 + θ) * b * Mc + (1 + 1 / θ) * 1024 ≤ Mc)
    (hcon : ∀ (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)], StapContracts E M (scaleBox4D 1 M) b)
    {aSeq : ℕ → ℝ} (ha : ∀ k, 0 < aSeq k) (hκ₀ : 0 < κ₀) :
    ∀ (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)],
      DominatesSplit (iterBlockSchurForm4D E aSeq J Nc) Mc 1 (chainKappa b aSeq κ₀ J)
  | 0, Nc, _ => by
      unfold DominatesSplit
      refine ⟨Link4D Nc → E, inferInstance, fun z ↦ z, fun z ↦ z, coarseCurlForm,
        curlReading_id hMc, fun Y ↦ ?_⟩
      have hsplit : (fun z : Link4D Nc → E ↦ z) Y + (0 : Link4D Nc → E) = Y := add_zero Y
      have h := splitThrough_le (fun z : Link4D Nc → E ↦ z) (C := coarseCurlForm)
        (N := linkNormSq) (fun z ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (fun ρ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one hκ₀.le hsplit
      rw [linkNormSq_zero, mul_zero, add_zero, one_mul] at h
      exact h
  | J + 1, Nc, _ => by
      obtain ⟨E₀, inst, T, A, C, hR, hq⟩ :=
        dominatesSplit_iterBlockSchurForm4D hb hθ hMc hfix hcon ha hκ₀ J (scaleBox4D 1 Nc)
      unfold DominatesSplit
      refine ⟨E₀, inst, fun z ↦ stapAvg (Nc := Nc) (T z),
        fun z ↦ allOffsetsAvg (Nc := Nc) (A z), C,
        curlReading_step (Nc := Nc) (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) hb.le hθ hfix
          (hcon Nc) hR, fun Y ↦ ?_⟩
      have hκJ : 0 < chainKappa b aSeq κ₀ J :=
        chainKappa_pos hb aSeq hκ₀ (K := J) (fun j _ ↦ ha j) J le_rfl
      have haJ : 0 < aSeq J := ha J
      have hγ : 0 < aSeq J / chainKappa b aSeq κ₀ J := div_pos haJ hκJ
      have e1 : aSeq J / (aSeq J / chainKappa b aSeq κ₀ J) = chainKappa b aSeq κ₀ J := by
        have hak0 : aSeq J ≠ 0 := haJ.ne'
        have hκ0 : chainKappa b aSeq κ₀ J ≠ 0 := hκJ.ne'
        field_simp
      change splitThrough (fun z ↦ stapAvg (Nc := Nc) (T z)) C linkNormSq 1
          (chainKappa b aSeq κ₀ (J + 1)) Y ≤
        blockSchurStepForm4D (Nc := Nc) (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) (aSeq J)
          (iterBlockSchurForm4D E aSeq J (scaleBox4D 1 Nc)) Y
      unfold blockSchurStepForm4D
      refine le_ciInf fun X ↦ ?_
      have h1 := curlReading_split_step hb (hcon Nc) hR (c := 1) zero_le_one haJ.le hγ
        (extendTreeZero X) Y
      rw [e1, ← chainKappa_succ b aSeq κ₀ J] at h1
      have h2 := hq (extendTreeZero X)
      have h3 : linkNormSq (Y - stapAvg (Nc := Nc) (extendTreeZero X)) =
          ∑ ℓ : Link4D Nc, ‖linStapledAvg (Nc := Nc) (extendTreeZero X) ℓ - Y ℓ‖ ^ 2 := by
        unfold linkNormSq
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        change ‖Y ℓ - linStapledAvg (Nc := Nc) (extendTreeZero X) ℓ‖ ^ 2 = _
        rw [norm_sub_rev]
      rw [h3] at h1
      exact h1.trans (add_le_add h2 le_rfl)

/-! ## Section 3. The parallel form of the level, and one multiple of the curl form -/

/-- **THE ITERATED BLOCK SCHUR FORM FROM BELOW BY THE PARALLEL FORM OF ITS LEVEL, AT EVERY
    DEPTH, WITH NO NUMBER OF STEPS IN THE CONSTANTS.** With sharpnesses in `[amin, amax]`, the
    contraction `b < 1` of the stapled average between every lattice and its double and
    `(1 + θ) b Mc + (1 + 1/θ) 1024 ≤ Mc`: for `0 < t` with `Mc amax / t ≤ 1`, every number `J`
    of steps and every link field `Y` of the lattice `Nc`:

        splitThrough id curl |·|² (1 - Mc amax / t) (amin (1 - b) / (1 + t)) Y
          ≤ iterBlockSchurForm4D E aSeq J Nc Y. -/
theorem iterBlockSchurForm4D_ge_parallel {E : Type uCR} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {b θ Mc : ℝ} (hb : 0 < b) (hb1 : b < 1) (hθ : 0 < θ)
    (hMc : 0 ≤ Mc) (hfix : (1 + θ) * b * Mc + (1 + 1 / θ) * 1024 ≤ Mc)
    (hcon : ∀ (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)], StapContracts E M (scaleBox4D 1 M) b)
    {aSeq : ℕ → ℝ} {amin amax t : ℝ} (hamin : 0 < amin) (ha : ∀ k, amin ≤ aSeq k)
    (ha' : ∀ k, aSeq k ≤ amax) (ht : 0 < t) (hc : Mc * amax / t ≤ 1) (J : ℕ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (Y : Link4D Nc → E) :
    splitThrough (fun Z : Link4D Nc → E ↦ Z) coarseCurlForm linkNormSq
        (1 - Mc * amax / t) (amin * (1 - b) / (1 + t)) Y ≤
      iterBlockSchurForm4D E aSeq J Nc Y := by
  have h1b : 0 < 1 - b := by linarith
  have hmm : amin ≤ amax := (ha 0).trans (ha' 0)
  have hκ₀ : 0 < amin * (1 - b) := mul_pos hamin h1b
  have hκ₀' : amin * (1 - b) ≤ amax := by nlinarith [mul_pos hamin hb, hmm]
  have ha0 : ∀ k, 0 < aSeq k := fun k ↦ lt_of_lt_of_le hamin (ha k)
  have h1t : 0 < 1 + t := by linarith
  obtain ⟨E₀, inst, T, A, C, hR, hq⟩ :=
    dominatesSplit_iterBlockSchurForm4D hb hθ hMc hfix hcon ha0 hκ₀ J Nc
  have hlo := chainKappa_ge hb hb1 hamin aSeq (le_refl (amin * (1 - b))) (K := J)
    (fun j _ ↦ ha j) J le_rfl
  have hhi := chainKappa_le hb aSeq hκ₀ hκ₀' (K := J) (fun j _ ↦ ha0 j) (fun j _ ↦ ha' j)
    J le_rfl
  have hκpos := chainKappa_pos hb aSeq hκ₀ (K := J) (fun j _ ↦ ha0 j) J le_rfl
  have hck0 : Mc * chainKappa b aSeq (amin * (1 - b)) J / t ≤ Mc * amax / t :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhi hMc) ht.le
  have hck : Mc * chainKappa b aSeq (amin * (1 - b)) J / t ≤ 1 := hck0.trans hc
  have hpar := curlReading_ge_parallel hR hκpos.le ht hck Y
  have hmono := splitThrough_mono_coeff (fun Z : Link4D Nc → E ↦ Z)
    (C := coarseCurlForm) (N := linkNormSq)
    (fun z ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun ρ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (sub_nonneg.mpr hc) (div_nonneg hκ₀.le h1t.le)
    (sub_le_sub_left hck0 1)
    (div_le_div_of_nonneg_right hlo h1t.le) Y
  exact hmono.trans (hpar.trans (hq Y))

/-- The parallel form of a lattice is at least `min (c / 2) (κ / 48)` times the curl form. -/
theorem splitThrough_id_ge_min_mul_curl {E : Type*} [NormedAddCommGroup E] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] {c κ : ℝ} (hc : 0 ≤ c) (hκ : 0 ≤ κ) (Y : Link4D N → E) :
    min (c / 2) (κ / 48) * coarseCurlForm Y ≤
      splitThrough (fun Z : Link4D N → E ↦ Z) coarseCurlForm linkNormSq c κ Y := by
  refine le_splitThrough _ _ _ _ _ fun z ρ hzρ ↦ ?_
  have hz : z + ρ = Y := hzρ
  have h1 := coarseCurlForm_add_le z ρ
  rw [hz] at h1
  have h2 := coarseCurlForm_le_linkNormSq ρ
  have hm1 : min (c / 2) (κ / 48) ≤ c / 2 := min_le_left _ _
  have hm2 : min (c / 2) (κ / 48) ≤ κ / 48 := min_le_right _ _
  have hm0 : 0 ≤ min (c / 2) (κ / 48) :=
    le_min (div_nonneg hc (by norm_num)) (div_nonneg hκ (by norm_num))
  have hCz : 0 ≤ coarseCurlForm z := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hNρ : 0 ≤ linkNormSq ρ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : coarseCurlForm Y ≤ 2 * coarseCurlForm z + 48 * linkNormSq ρ := by
    linarith [h1, h2]
  have h4 := mul_le_mul_of_nonneg_left h3 hm0
  have h5 := mul_le_mul_of_nonneg_right hm1 hCz
  have h6 := mul_le_mul_of_nonneg_right hm2 hNρ
  nlinarith [h4, h5, h6]

/-- **THE ITERATED BLOCK SCHUR FORM IS AT LEAST ONE MULTIPLE OF THE CURL FORM, THE SAME AT
    EVERY DEPTH.** Under the hypotheses of `iterBlockSchurForm4D_ge_parallel`:

        min ((1 - Mc amax / t) / 2) (amin (1 - b) / (1 + t) / 48) · curl (Y)
          ≤ iterBlockSchurForm4D E aSeq J Nc Y. -/
theorem iterBlockSchurForm4D_ge_curl {E : Type uCR} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {b θ Mc : ℝ} (hb : 0 < b) (hb1 : b < 1) (hθ : 0 < θ)
    (hMc : 0 ≤ Mc) (hfix : (1 + θ) * b * Mc + (1 + 1 / θ) * 1024 ≤ Mc)
    (hcon : ∀ (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)], StapContracts E M (scaleBox4D 1 M) b)
    {aSeq : ℕ → ℝ} {amin amax t : ℝ} (hamin : 0 < amin) (ha : ∀ k, amin ≤ aSeq k)
    (ha' : ∀ k, aSeq k ≤ amax) (ht : 0 < t) (hc : Mc * amax / t ≤ 1) (J : ℕ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (Y : Link4D Nc → E) :
    min ((1 - Mc * amax / t) / 2) (amin * (1 - b) / (1 + t) / 48) * coarseCurlForm Y ≤
      iterBlockSchurForm4D E aSeq J Nc Y := by
  have h1b : 0 < 1 - b := by linarith
  have h1t : 0 < 1 + t := by linarith
  exact (splitThrough_id_ge_min_mul_curl (sub_nonneg.mpr hc)
    (div_nonneg (mul_nonneg hamin.le h1b.le) h1t.le) Y).trans
    (iterBlockSchurForm4D_ge_parallel hb hb1 hθ hMc hfix hcon hamin ha ha' ht hc J Nc Y)

/-! ## Section 4. Fields with values in a Euclidean space: no hypothesis on the reading -/

/-- **THE ITERATED BLOCK SCHUR FORM OF FIELDS WITH VALUES IN A EUCLIDEAN SPACE FROM BELOW BY
    THE PARALLEL FORM OF ITS LEVEL, AT EVERY DEPTH.** With sharpnesses in `[amin, amax]`,
    `0 < t` and `10533 amax / t ≤ 1`:

        splitThrough id curl |·|² (1 - 10533 amax / t) ((19/36) amin / (1 + t)) Y
          ≤ iterBlockSchurForm4D (EuclideanSpace ℝ ι) aSeq J Nc Y. -/
theorem iterBlockSchurForm4D_ge_parallel_euclidean {ι : Type uCR} [Fintype ι] {aSeq : ℕ → ℝ}
    {amin amax t : ℝ} (hamin : 0 < amin) (ha : ∀ k, amin ≤ aSeq k)
    (ha' : ∀ k, aSeq k ≤ amax) (ht : 0 < t) (hc : 10533 * amax / t ≤ 1) (J : ℕ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (Y : Link4D Nc → EuclideanSpace ℝ ι) :
    splitThrough (fun Z : Link4D Nc → EuclideanSpace ℝ ι ↦ Z) coarseCurlForm linkNormSq
        (1 - 10533 * amax / t) (19 / 36 * amin / (1 + t)) Y ≤
      iterBlockSchurForm4D (EuclideanSpace ℝ ι) aSeq J Nc Y := by
  have h := iterBlockSchurForm4D_ge_parallel (E := EuclideanSpace ℝ ι) (b := 17 / 36)
    (θ := 1 / 2) (Mc := 10533) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    (fun M _ ↦ stapContracts_euclidean (stapContracts_real (fun _ ↦ rfl)))
    hamin ha ha' ht hc J Nc Y
  have e : amin * (1 - 17 / 36) / (1 + t) = 19 / 36 * amin / (1 + t) := by ring
  rw [e] at h
  exact h

/-- **ONE MULTIPLE OF THE CURL FORM AT EVERY DEPTH, FOR FIELDS WITH VALUES IN A EUCLIDEAN
    SPACE.** With sharpnesses in `[amin, amax]`, `0 < t` and `10533 amax / t ≤ 1`:

        min ((1 - 10533 amax / t) / 2) ((19/36) amin / (1 + t) / 48) · curl (Y)
          ≤ iterBlockSchurForm4D (EuclideanSpace ℝ ι) aSeq J Nc Y. -/
theorem iterBlockSchurForm4D_ge_curl_euclidean {ι : Type uCR} [Fintype ι] {aSeq : ℕ → ℝ}
    {amin amax t : ℝ} (hamin : 0 < amin) (ha : ∀ k, amin ≤ aSeq k)
    (ha' : ∀ k, aSeq k ≤ amax) (ht : 0 < t) (hc : 10533 * amax / t ≤ 1) (J : ℕ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (Y : Link4D Nc → EuclideanSpace ℝ ι) :
    min ((1 - 10533 * amax / t) / 2) (19 / 36 * amin / (1 + t) / 48) * coarseCurlForm Y ≤
      iterBlockSchurForm4D (EuclideanSpace ℝ ι) aSeq J Nc Y := by
  have h1t : 0 < 1 + t := by linarith
  exact (splitThrough_id_ge_min_mul_curl (sub_nonneg.mpr hc)
    (div_nonneg (mul_nonneg (by norm_num) hamin.le) h1t.le) Y).trans
    (iterBlockSchurForm4D_ge_parallel_euclidean hamin ha ha' ht hc J Nc Y)

/-- **A WEIGHT WHOSE MIDPOINT DEFECT IS THE ITERATED BLOCK SCHUR FORM HAS THE PARALLEL FORM OF
    ITS LEVEL AS A MIDPOINT DEFECT, WITH THE SAME `κ` AT EVERY DEPTH.** The hypothesis is that
    of `boxMarginalNegLog_iterated_zeroLoss_formSchur` (root 872). -/
theorem midpoint_parallel_of_iterBlockSchurForm4D {ι : Type uCR} [Fintype ι] {aSeq : ℕ → ℝ}
    {amin amax t κ : ℝ} (hamin : 0 < amin) (ha : ∀ k, amin ≤ aSeq k)
    (ha' : ∀ k, aSeq k ≤ amax) (ht : 0 < t) (hc : 10533 * amax / t ≤ 1) (hκ : 0 ≤ κ) (J : ℕ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {D : ℕ}
    (decode : (Fin D → ℝ) → Link4D Nc → EuclideanSpace ℝ ι) {Ψ : (Fin D → ℝ) → ℝ}
    (hbot : ∀ y y' : Fin D → ℝ,
      Ψ (fun j ↦ (y j + y' j) / 2) + κ / 8 *
          iterBlockSchurForm4D (EuclideanSpace ℝ ι) aSeq J Nc (decode fun j ↦ y j - y' j) ≤
        (Ψ y + Ψ y') / 2) (y y' : Fin D → ℝ) :
    Ψ (fun j ↦ (y j + y' j) / 2) + κ / 8 *
        splitThrough (fun Z : Link4D Nc → EuclideanSpace ℝ ι ↦ Z) coarseCurlForm linkNormSq
          (1 - 10533 * amax / t) (19 / 36 * amin / (1 + t)) (decode fun j ↦ y j - y' j) ≤
      (Ψ y + Ψ y') / 2 := by
  have h := iterBlockSchurForm4D_ge_parallel_euclidean hamin ha ha' ht hc J Nc
    (decode fun j ↦ y j - y' j)
  have h2 := mul_le_mul_of_nonneg_left h (div_nonneg hκ (by norm_num : (0 : ℝ) ≤ 8))
  linarith [hbot y y', h2]

end

end Aperanton.IteratedBlockSchurFormFromBelowByTheParallelFormOfItsLevelAtEveryDepth4D
