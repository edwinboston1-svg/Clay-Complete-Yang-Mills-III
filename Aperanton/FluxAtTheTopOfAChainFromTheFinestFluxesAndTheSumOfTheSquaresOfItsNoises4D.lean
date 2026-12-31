/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D

/-!
# The flux at the top of a chain from the finest fluxes and the sum of the squares of its noises

Namespace
`Aperanton.FluxAtTheTopOfAChainFromTheFinestFluxesAndTheSumOfTheSquaresOfItsNoises4D`.

## What it binds

`allOffsetsAvg`, `shiftedDecimation`, `linPlaqCurl_allOffsetsAvg_eq`,
`linPlaqCurl_shiftedDecimation_eq`, `norm_sq_avg16_le`, `sum_blockSite_add` (root 2466): the average
of a link field over all sixteen offsets of a block, its curls as means of sums of four fine curls,
and the sum over the blocks as the sum over the fine sites.

## What it holds

A chain has a field `X j` on every level `j ≤ K`, the finest first, and the noise
`X (j + 1) - allOffsetsAvg (X j)` of every step. No noise is small by assumption.

1. ONE STEP ON SETS OF SITES: `boxAvg`, the average without its trees, has the same curls
   (`linPlaqCurl_boxAvg`) and divides the sum of the squares of a link field by four
   (`norm_sq_boxAvg_le`, `sum_norm_sq_boxAvg_le`); the squared curls of the average on ANY set `S`
   of coarse sites are at most the squared fine curls on a set `T` that holds what `S` reads
   (`Reads`, `reads_univ`, `sum_block_le`, `sum_curl_allOffsetsAvg_le`), with the constant one.
   Nothing is asked of the plaquettes that are not read: they may be rough.
2. THE FLUX AT THE TOP (`linPlaqCurl_add_fields`, `curl_allOffsetsAvg_of_parts`,
   `norm_add_sq_le_four`, `exists_parts_of_chain`, `norm_linPlaqCurl_le_four_mul_sqrt`,
   `norm_curl_top_le`): for a plaquette `P` of the level `K`

       |curl (X K) (P)| ≤ (Σ |curl (X 0)|²)^(1/2) + 4 (4/3)^(1/2) (Σ |noises|²)^(1/2) ,

   the sums over what `P` reads. Neither number depends on the number `K` of steps.
3. THE CONTROL: `boolStep_le`, `heightSign`, `heightSign_two_mul`, `stripField`,
   `norm_stripField_le`, `val_blockSite4D_one`, `boxAvg_stripField`, `curl_allOffsetsAvg_congr`,
   `allOffsetsAvg_zero`, `coherentChain`, `coherentChain_noise_le`, `curl_coherentChain`,
   `curl_stripField_one`, `coherent_noise`: with the finest field zero and EVERY noise at most `e`
   the flux at the top can be `2 ^ K * e`. So a bound for each noise with a number free of `K` does
   not keep the top clean, and the sum of the squares is what has to be bounded.

## From which hypotheses

Boxes with doubled sides; sets of sites each of which holds what the next one reads. The fields have
values in any normed space: this is the linear part of a block step.

## The names that this module holds

`boxAvg`; `linPlaqCurl_boxAvg`; `norm_sq_boxAvg_le`; `Reads`; `reads_univ`; `sum_block_le`;
`sum_norm_sq_boxAvg_le`; `sum_curl_allOffsetsAvg_le`; `linPlaqCurl_add_fields`;
`curl_allOffsetsAvg_of_parts`; `norm_add_sq_le_four`; `exists_parts_of_chain`;
`norm_linPlaqCurl_le_four_mul_sqrt`; `norm_curl_top_le`; `boolStep_le`; `heightSign`;
`heightSign_two_mul`; `stripField`; `norm_stripField_le`; `val_blockSite4D_one`;
`boxAvg_stripField`; `curl_allOffsetsAvg_congr`; `allOffsetsAvg_zero`; `coherentChain`;
`coherentChain_noise_le`; `curl_coherentChain`; `curl_stripField_one`; `coherent_noise`.

## The domain of the statement

Every number of steps, every box of four dimensions with doubled sides, every normed space of
values.

## The proof

The field of every level is, for its curls, the sum of two parts: the average of the part of the
finest field, whose squared curls do not grow, and the part `Z` of the noises. A step replaces `Z`
by its average plus the new noise `n`, and `|a + b|² ≤ 4 |a|² + (4/3) |b|²`: the average divides the
squares by four, so the squares of `Z` add up to at most `4/3` times those of all noises, at every
level. A plaquette reads four links of `Z`. THE CONTROL: the average doubles a field that is
constant on the two sides of a height, as long as the height is even.

## The constants at the values the hypotheses force

`4 (4/3)^(1/2)` is 4.62. By hand the sharp number is `(224/45)^(1/2)`, 2.24, from the coefficients
`4 (2 L² + 1)/(3 L⁴)`, `L = 2 ^ i`, of the noise made `i` levels down. AGAINST THE QUANTITY IT IS
DIVIDED BY: for a threshold `r` of the flux at the top it asks a sum of the squares of the noises of
the order `r²`, which fails with a chance `C ^ n * exp (- c a r²)`, `n` the number of the links
read, `a` the sharpness of a step.

## The controls

No noise: the flux at the top is at most the root of the squared finest curls. `K = 0`: the
statement is that of one plaquette. `coherent_noise`: the sum of the squares cannot be replaced by
the largest noise.

## The row

Root 2474 (`seqAvg_curl_le`) is the case without noises on the whole torus; roots 2477 and 2486
bound the curl form of a whole level for the stapled average.

## The field it works towards

The healing of one cluster of rough places in a number of steps with constants free of that number
(set 1224rt), which the recursion for the chance of a rough place at every outside reads
(`AUDIT_ONE_STEP_1226.md`, section 7, 1 (h)), for the second premise of the end theorem of SU(2)
(root 2769). This module is its linear part away from the cluster.
-/

set_option autoImplicit false

namespace Aperanton.FluxAtTheTopOfAChainFromTheFinestFluxesAndTheSumOfTheSquaresOfItsNoises4D

open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D
  (unitSite shiftSite4D_eq_add_unitSite)

noncomputable section

open scoped BigOperators

/-! ## Section 1. The average without its trees, on sets of sites -/

/-- **(1) `boxAvg`.** The average of a link field over the sixteen offsets of a block without the
    trees: the mean over the sixteen sites of the block of the two fine links ahead of the site in
    the direction of the coarse link. -/
def boxAvg {E : Type*} [AddCommGroup E] [Module ℝ E] {Nc Nf : Fin 4 → ℕ} (A : Link4D Nf → E)
    (ℓ : Link4D Nc) : E :=
  (1 / 16 : ℝ) • ∑ η : Fin 4 → Bool, shiftedDecimation (Nc := Nc) η A ℓ

/-- The curls do not see the trees. -/
theorem linPlaqCurl_boxAvg {E : Type*} [AddCommGroup E] [Module ℝ E] {Nc Nf : Fin 4 → ℕ}
    (A : Link4D Nf → E) (P : Plaquette4D Nc) :
    linPlaqCurl (boxAvg (Nc := Nc) A) P = linPlaqCurl (allOffsetsAvg (Nc := Nc) A) P := by
  rw [linPlaqCurl_allOffsetsAvg_eq A P]
  unfold linPlaqCurl boxAvg
  dsimp only
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_sub, smul_sub,
    smul_add]

/-- One coarse link of the average against the thirty-two fine links that it reads. -/
theorem norm_sq_boxAvg_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} (A : Link4D Nf → E) (x : Site4D Nc) (μ : Fin 4) :
    ‖boxAvg (Nc := Nc) A (x, μ)‖ ^ 2 ≤
      (1 / 8 : ℝ) * (∑ η : Fin 4 → Bool, ‖A (blockSite4D x η, μ)‖ ^ 2 +
        ∑ η : Fin 4 → Bool, ‖A (blockSite4D x η + unitSite μ, μ)‖ ^ 2) := by
  have h1 := norm_sq_avg16_le (fun η : Fin 4 → Bool ↦ shiftedDecimation (Nc := Nc) η A (x, μ))
  have h2 : ∀ η : Fin 4 → Bool, ‖shiftedDecimation (Nc := Nc) η A (x, μ)‖ ^ 2 ≤
      2 * (‖A (blockSite4D x η, μ)‖ ^ 2 + ‖A (blockSite4D x η + unitSite μ, μ)‖ ^ 2) := by
    intro η
    have e : shiftedDecimation (Nc := Nc) η A (x, μ) =
        A (blockSite4D x η, μ) + A (blockSite4D x η + unitSite μ, μ) := by
      change A (blockSite4D x η, μ) + A (shiftSite4D (blockSite4D x η) μ, μ) = _
      rw [shiftSite4D_eq_add_unitSite]
    rw [e]
    have h3 := norm_add_le (A (blockSite4D x η, μ)) (A (blockSite4D x η + unitSite μ, μ))
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    nlinarith [h4, sq_nonneg (‖A (blockSite4D x η, μ)‖ - ‖A (blockSite4D x η + unitSite μ, μ)‖)]
  have h5 := Finset.sum_le_sum fun (η : Fin 4 → Bool)
    (_ : η ∈ (Finset.univ : Finset (Fin 4 → Bool))) ↦ h2 η
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h5
  change ‖(1 / 16 : ℝ) • ∑ η : Fin 4 → Bool, shiftedDecimation (Nc := Nc) η A (x, μ)‖ ^ 2 ≤ _
  linarith

/-- **(1) `Reads`.** The fine sites `T` hold the sixteen sites of the block of every coarse site of
    `S` and their neighbours ahead, one step and two steps along two directions. -/
def Reads {Nc Nf : Fin 4 → ℕ} (S : Finset (Site4D Nc)) (T : Finset (Site4D Nf)) : Prop :=
  ∀ x ∈ S, ∀ η : Fin 4 → Bool, blockSite4D x η ∈ T ∧
    (∀ μ : Fin 4, blockSite4D x η + unitSite μ ∈ T) ∧
      ∀ μ ν : Fin 4, blockSite4D x η + (unitSite μ + unitSite ν) ∈ T

theorem reads_univ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] (S : Finset (Site4D Nc)) :
    Reads S (Finset.univ : Finset (Site4D Nf)) := fun _ _ _ ↦
  ⟨Finset.mem_univ _, fun _ ↦ Finset.mem_univ _, fun _ _ ↦ Finset.mem_univ _⟩

/-- The sums over the blocks of the sites of `S`, moved by one vector, against the sum over `T`. -/
theorem sum_block_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {S : Finset (Site4D Nc)} {T : Finset (Site4D Nf)}
    (g : Site4D Nf → ℝ) (hg : ∀ y, 0 ≤ g y) (w : Site4D Nf)
    (h : ∀ x ∈ S, ∀ η : Fin 4 → Bool, blockSite4D x η + w ∈ T) :
    ∑ x ∈ S, ∑ η : Fin 4 → Bool, g (blockSite4D x η + w) ≤ ∑ y ∈ T, g y := by
  classical
  have h1 : ∑ x : Site4D Nc, ∑ η : Fin 4 → Bool,
      (if blockSite4D x η + w ∈ T then g (blockSite4D x η + w) else 0) = ∑ y ∈ T, g y := by
    rw [sum_blockSite_add hNf (fun y : Site4D Nf ↦ if y ∈ T then g y else 0) w,
      Finset.sum_ite_mem, Finset.univ_inter]
  rw [← h1]
  calc ∑ x ∈ S, ∑ η : Fin 4 → Bool, g (blockSite4D x η + w)
      = ∑ x ∈ S, ∑ η : Fin 4 → Bool,
          (if blockSite4D x η + w ∈ T then g (blockSite4D x η + w) else 0) :=
        Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun η _ ↦ by simp [h x hx η]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun x _ _ ↦
        Finset.sum_nonneg fun η _ ↦ by
          split_ifs
          · exact hg _
          · exact le_rfl

/-- **(1) `sum_norm_sq_boxAvg_le`.** THE AVERAGE DIVIDES THE SUM OF THE SQUARES OF A LINK FIELD BY
    FOUR, on every set of coarse links and the fine links that it reads. -/
theorem sum_norm_sq_boxAvg_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {S : Finset (Site4D Nc)} {T : Finset (Site4D Nf)}
    (h : Reads S T) (A : Link4D Nf → E) :
    ∑ x ∈ S, ∑ μ : Fin 4, ‖boxAvg (Nc := Nc) A (x, μ)‖ ^ 2 ≤
      (1 / 4 : ℝ) * ∑ y ∈ T, ∑ μ : Fin 4, ‖A (y, μ)‖ ^ 2 := by
  have hμ : ∀ μ : Fin 4, ∑ x ∈ S, ‖boxAvg (Nc := Nc) A (x, μ)‖ ^ 2 ≤
      (1 / 4 : ℝ) * ∑ y ∈ T, ‖A (y, μ)‖ ^ 2 := by
    intro μ
    have h1 := Finset.sum_le_sum fun (x : Site4D Nc) (_ : x ∈ S) ↦
      norm_sq_boxAvg_le (Nc := Nc) A x μ
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at h1
    have h2 := sum_block_le hNf (S := S) (T := T) (fun y ↦ ‖A (y, μ)‖ ^ 2) (fun _ ↦ sq_nonneg _) 0
      fun x hx η ↦ by
        rw [add_zero]
        exact (h x hx η).1
    have h3 := sum_block_le hNf (S := S) (T := T) (fun y ↦ ‖A (y, μ)‖ ^ 2) (fun _ ↦ sq_nonneg _)
      (unitSite μ) fun x hx η ↦ (h x hx η).2.1 μ
    simp only [add_zero] at h2
    linarith
  calc ∑ x ∈ S, ∑ μ : Fin 4, ‖boxAvg (Nc := Nc) A (x, μ)‖ ^ 2
      = ∑ μ : Fin 4, ∑ x ∈ S, ‖boxAvg (Nc := Nc) A (x, μ)‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ μ : Fin 4, (1 / 4 : ℝ) * ∑ y ∈ T, ‖A (y, μ)‖ ^ 2 := Finset.sum_le_sum fun μ _ ↦ hμ μ
    _ = (1 / 4 : ℝ) * ∑ μ : Fin 4, ∑ y ∈ T, ‖A (y, μ)‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = _ := by rw [Finset.sum_comm]

/-- **(1) `sum_curl_allOffsetsAvg_le`.** THE SQUARED CURLS OF THE AVERAGE OVER THE SIXTEEN OFFSETS
    ON ANY SET OF COARSE PLAQUETTES ARE AT MOST THE SQUARED FINE CURLS THAT THE SET READS, with the
    constant one. Nothing is asked of the plaquettes that are not read. -/
theorem sum_curl_allOffsetsAvg_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {S : Finset (Site4D Nc)} {T : Finset (Site4D Nf)}
    (h : Reads S T) (A : Link4D Nf → E) :
    ∑ x ∈ S, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        ‖linPlaqCurl (allOffsetsAvg (Nc := Nc) A) (x, pq)‖ ^ 2 ≤
      ∑ y ∈ T, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, ‖linPlaqCurl A (y, pq)‖ ^ 2 := by
  have hpq : ∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      ∑ x ∈ S, ‖linPlaqCurl (allOffsetsAvg (Nc := Nc) A) (x, pq)‖ ^ 2 ≤
        ∑ y ∈ T, ‖linPlaqCurl A (y, pq)‖ ^ 2 := by
    intro pq
    have hpt : ∀ x : Site4D Nc, ‖linPlaqCurl (allOffsetsAvg (Nc := Nc) A) (x, pq)‖ ^ 2 ≤
        (1 / 4 : ℝ) * (∑ η : Fin 4 → Bool, ‖linPlaqCurl A (blockSite4D x η, pq)‖ ^ 2 +
          ∑ η : Fin 4 → Bool, ‖linPlaqCurl A (blockSite4D x η + unitSite pq.1.1, pq)‖ ^ 2 +
          ∑ η : Fin 4 → Bool, ‖linPlaqCurl A (blockSite4D x η + unitSite pq.1.2, pq)‖ ^ 2 +
          ∑ η : Fin 4 → Bool,
            ‖linPlaqCurl A (blockSite4D x η + (unitSite pq.1.1 + unitSite pq.1.2), pq)‖ ^ 2) := by
      intro x
      rw [linPlaqCurl_allOffsetsAvg_eq]
      have hJ := norm_sq_avg16_le
        (fun η : Fin 4 → Bool ↦ linPlaqCurl (shiftedDecimation (Nc := Nc) η A) (x, pq))
      have hs := Finset.sum_le_sum fun (η : Fin 4 → Bool)
        (_ : η ∈ (Finset.univ : Finset (Fin 4 → Bool))) ↦
          norm_sq_linPlaqCurl_shiftedDecimation_le hNf η A x pq
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib] at hs
      simp only [add_assoc] at hs ⊢
      linarith [hJ, hs]
    have hsum := Finset.sum_le_sum fun (x : Site4D Nc) (_ : x ∈ S) ↦ hpt x
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib] at hsum
    have k1 := sum_block_le hNf (S := S) (T := T) (fun y ↦ ‖linPlaqCurl A (y, pq)‖ ^ 2)
      (fun _ ↦ sq_nonneg _) 0 fun x hx η ↦ by
        rw [add_zero]
        exact (h x hx η).1
    have k2 := sum_block_le hNf (S := S) (T := T) (fun y ↦ ‖linPlaqCurl A (y, pq)‖ ^ 2)
      (fun _ ↦ sq_nonneg _) (unitSite pq.1.1) fun x hx η ↦ (h x hx η).2.1 pq.1.1
    have k3 := sum_block_le hNf (S := S) (T := T) (fun y ↦ ‖linPlaqCurl A (y, pq)‖ ^ 2)
      (fun _ ↦ sq_nonneg _) (unitSite pq.1.2) fun x hx η ↦ (h x hx η).2.1 pq.1.2
    have k4 := sum_block_le hNf (S := S) (T := T) (fun y ↦ ‖linPlaqCurl A (y, pq)‖ ^ 2)
      (fun _ ↦ sq_nonneg _) (unitSite pq.1.1 + unitSite pq.1.2)
      fun x hx η ↦ (h x hx η).2.2 pq.1.1 pq.1.2
    simp only [add_zero] at k1
    linarith
  calc ∑ x ∈ S, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        ‖linPlaqCurl (allOffsetsAvg (Nc := Nc) A) (x, pq)‖ ^ 2
      = ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          ∑ x ∈ S, ‖linPlaqCurl (allOffsetsAvg (Nc := Nc) A) (x, pq)‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, ∑ y ∈ T, ‖linPlaqCurl A (y, pq)‖ ^ 2 :=
        Finset.sum_le_sum fun pq _ ↦ hpq pq
    _ = _ := Finset.sum_comm

/-! ## Section 2. The flux at the top of a chain with noises -/

theorem linPlaqCurl_add_fields {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ} (A B : Link4D N → E)
    (P : Plaquette4D N) : linPlaqCurl (A + B) P = linPlaqCurl A P + linPlaqCurl B P := by
  unfold linPlaqCurl
  simp only [Pi.add_apply]
  abel

/-- The curls of the average read the curls of the fine field alone: a field whose curls are the
    sums of the curls of two fields has an average with the same property. -/
theorem curl_allOffsetsAvg_of_parts {E : Type*} [AddCommGroup E] [Module ℝ E] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {A G Z : Link4D Nf → E}
    (h : ∀ P, linPlaqCurl A P = linPlaqCurl G P + linPlaqCurl Z P) (P : Plaquette4D Nc) :
    linPlaqCurl (allOffsetsAvg (Nc := Nc) A) P =
      linPlaqCurl (allOffsetsAvg (Nc := Nc) G) P + linPlaqCurl (allOffsetsAvg (Nc := Nc) Z) P := by
  obtain ⟨x, pq⟩ := P
  rw [linPlaqCurl_allOffsetsAvg_eq A, linPlaqCurl_allOffsetsAvg_eq G,
    linPlaqCurl_allOffsetsAvg_eq Z, ← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [linPlaqCurl_shiftedDecimation_eq hNf η A x pq, linPlaqCurl_shiftedDecimation_eq hNf η G x pq,
    linPlaqCurl_shiftedDecimation_eq hNf η Z x pq, h, h, h, h]
  abel

/-- The square of a sum with the weights `4` and `4 / 3`. -/
theorem norm_add_sq_le_four {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 4 * ‖a‖ ^ 2 + (4 / 3 : ℝ) * ‖b‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [h1, sq_nonneg (3 * ‖a‖ - ‖b‖)]

/-- **(2) `exists_parts_of_chain`.** Fields `X j` of the levels `j ≤ K`, the finest first, any
    noises `X (j + 1) - allOffsetsAvg (X j)`, and sets `S j` of sites, each read by the next. At
    every level the curls are the sums of the curls of a part `G`, whose squares on `S j` are at
    most those of the finest curls, and of a part `Z`, whose squared links on `S j` add up to at
    most `4 / 3` times the squares of all noises before the level. The number `4 / 3` comes back at
    every step: the average divides the squares of `Z` by four. -/
theorem exists_parts_of_chain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ns : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (Ns j μ)] {K : ℕ}
    (hNs : ∀ j < K, ∀ μ : Fin 4, Ns j μ = 2 * Ns (j + 1) μ)
    (S : (j : ℕ) → Finset (Site4D (Ns j))) (hS : ∀ j < K, Reads (S (j + 1)) (S j))
    (X : (j : ℕ) → Link4D (Ns j) → E) :
    ∀ j ≤ K, ∃ G Z : Link4D (Ns j) → E,
      (∀ P, linPlaqCurl (X j) P = linPlaqCurl G P + linPlaqCurl Z P) ∧
      ∑ x ∈ S j, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, ‖linPlaqCurl G (x, pq)‖ ^ 2 ≤
        ∑ x ∈ S 0, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          ‖linPlaqCurl (X 0) (x, pq)‖ ^ 2 ∧
      ∑ x ∈ S j, ∑ μ : Fin 4, ‖Z (x, μ)‖ ^ 2 ≤
        (4 / 3 : ℝ) * ∑ i ∈ Finset.range j, ∑ x ∈ S (i + 1), ∑ μ : Fin 4,
          ‖X (i + 1) (x, μ) - allOffsetsAvg (Nc := Ns (i + 1)) (X i) (x, μ)‖ ^ 2
  | 0, _ => by
      refine ⟨X 0, 0, fun P ↦ ?_, le_rfl, ?_⟩
      · unfold linPlaqCurl
        simp
      · simp
  | j + 1, hj => by
      obtain ⟨G, Z, h1, h2, h3⟩ := exists_parts_of_chain Ns hNs S hS X j (Nat.le_of_succ_le hj)
      have hjK := Nat.lt_of_succ_le hj
      obtain ⟨n, hn⟩ : ∃ n, n = X (j + 1) - allOffsetsAvg (Nc := Ns (j + 1)) (X j) := ⟨_, rfl⟩
      refine ⟨allOffsetsAvg (Nc := Ns (j + 1)) G, boxAvg (Nc := Ns (j + 1)) Z + n, fun P ↦ ?_,
        (sum_curl_allOffsetsAvg_le (hNs j hjK) (hS j hjK) G).trans h2, ?_⟩
      · have e1 : X (j + 1) = allOffsetsAvg (Nc := Ns (j + 1)) (X j) + n := by
          rw [hn]
          abel
        rw [e1, linPlaqCurl_add_fields, curl_allOffsetsAvg_of_parts (hNs j hjK) h1 P,
          linPlaqCurl_add_fields, linPlaqCurl_boxAvg, add_assoc]
      · have h4 := sum_norm_sq_boxAvg_le (hNs j hjK) (hS j hjK) Z
        have h5 : ∑ x ∈ S (j + 1), ∑ μ : Fin 4, ‖(boxAvg (Nc := Ns (j + 1)) Z + n) (x, μ)‖ ^ 2 ≤
            4 * ∑ x ∈ S (j + 1), ∑ μ : Fin 4, ‖boxAvg (Nc := Ns (j + 1)) Z (x, μ)‖ ^ 2 +
              (4 / 3 : ℝ) * ∑ x ∈ S (j + 1), ∑ μ : Fin 4, ‖n (x, μ)‖ ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun μ _ ↦
            norm_add_sq_le_four (boxAvg (Nc := Ns (j + 1)) Z (x, μ)) (n (x, μ))
        have h6 : ∑ x ∈ S (j + 1), ∑ μ : Fin 4, ‖n (x, μ)‖ ^ 2 =
            ∑ x ∈ S (j + 1), ∑ μ : Fin 4,
              ‖X (j + 1) (x, μ) - allOffsetsAvg (Nc := Ns (j + 1)) (X j) (x, μ)‖ ^ 2 := by
          subst hn
          rfl
        rw [Finset.sum_range_succ, mul_add]
        linarith

/-- One plaquette whose links are based in `S`. -/
theorem norm_linPlaqCurl_le_four_mul_sqrt {E : Type*} [SeminormedAddCommGroup E] {N : Fin 4 → ℕ}
    (A : Link4D N → E) {S : Finset (Site4D N)} {x : Site4D N}
    {pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }} (h0 : x ∈ S) (h1 : x + unitSite pq.1.1 ∈ S)
    (h2 : x + unitSite pq.1.2 ∈ S) :
    ‖linPlaqCurl A (x, pq)‖ ≤ 4 * √(∑ y ∈ S, ∑ μ : Fin 4, ‖A (y, μ)‖ ^ 2) := by
  have hone : ∀ y ∈ S, ∀ μ : Fin 4, ‖A (y, μ)‖ ≤ √(∑ y ∈ S, ∑ μ : Fin 4, ‖A (y, μ)‖ ^ 2) := by
    intro y hy μ
    refine Real.le_sqrt_of_sq_le ?_
    have k1 := Finset.single_le_sum (f := fun μ : Fin 4 ↦ ‖A (y, μ)‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ μ)
    have k2 := Finset.single_le_sum (f := fun y : Site4D N ↦ ∑ μ : Fin 4, ‖A (y, μ)‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hy
    exact k1.trans k2
  have e : linPlaqCurl A (x, pq) = A (x, pq.1.1) + A (x + unitSite pq.1.1, pq.1.2) -
      A (x + unitSite pq.1.2, pq.1.1) - A (x, pq.1.2) := by
    change A (x, pq.1.1) + A (shiftSite4D x pq.1.1, pq.1.2) - A (shiftSite4D x pq.1.2, pq.1.1) -
      A (x, pq.1.2) = _
    rw [shiftSite4D_eq_add_unitSite, shiftSite4D_eq_add_unitSite]
  rw [e]
  have k1 := norm_sub_le (A (x, pq.1.1) + A (x + unitSite pq.1.1, pq.1.2) -
    A (x + unitSite pq.1.2, pq.1.1)) (A (x, pq.1.2))
  have k2 := norm_sub_le (A (x, pq.1.1) + A (x + unitSite pq.1.1, pq.1.2))
    (A (x + unitSite pq.1.2, pq.1.1))
  have k3 := norm_add_le (A (x, pq.1.1)) (A (x + unitSite pq.1.1, pq.1.2))
  linarith [hone x h0 pq.1.1, hone _ h1 pq.1.2, hone _ h2 pq.1.1, hone x h0 pq.1.2]

/-- **(2) `norm_curl_top_le`.** THE FLUX AT THE TOP OF A CHAIN OF ANY NUMBER OF STEPS. The flux of a
    plaquette of the level `K` is at most the root of the sum of the squared finest fluxes that it
    reads, plus `4 (4/3)^(1/2)` times the root of the SUM OF THE SQUARES of all noises that it
    reads. Neither number depends on `K`. -/
theorem norm_curl_top_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ns : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (Ns j μ)] {K : ℕ}
    (hNs : ∀ j < K, ∀ μ : Fin 4, Ns j μ = 2 * Ns (j + 1) μ)
    (S : (j : ℕ) → Finset (Site4D (Ns j))) (hS : ∀ j < K, Reads (S (j + 1)) (S j))
    (X : (j : ℕ) → Link4D (Ns j) → E) {x : Site4D (Ns K)}
    {pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }} (h0 : x ∈ S K) (h1 : x + unitSite pq.1.1 ∈ S K)
    (h2 : x + unitSite pq.1.2 ∈ S K) :
    ‖linPlaqCurl (X K) (x, pq)‖ ≤
      √(∑ y ∈ S 0, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          ‖linPlaqCurl (X 0) (y, pq)‖ ^ 2) +
        4 * √((4 / 3 : ℝ) * ∑ i ∈ Finset.range K, ∑ y ∈ S (i + 1), ∑ μ : Fin 4,
          ‖X (i + 1) (y, μ) - allOffsetsAvg (Nc := Ns (i + 1)) (X i) (y, μ)‖ ^ 2) := by
  obtain ⟨G, Z, k1, k2, k3⟩ := exists_parts_of_chain Ns hNs S hS X K le_rfl
  rw [k1]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine Real.le_sqrt_of_sq_le (le_trans ?_ k2)
    have k4 := Finset.single_le_sum
      (f := fun pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ↦ ‖linPlaqCurl G (x, pq)‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ pq)
    have k5 := Finset.single_le_sum
      (f := fun y : Site4D (Ns K) ↦ ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        ‖linPlaqCurl G (y, pq)‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) h0
    exact k4.trans k5
  · exact (norm_linPlaqCurl_le_four_mul_sqrt Z h0 h1 h2).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt k3) (by norm_num))

/-! ## Section 3. The control: noises that are bounded one by one -/

theorem boolStep_le (b : Bool) : boolStep b ≤ 1 := by
  cases b <;> decide

/-- The sign of a height: `1` below `h`, `-1` from `h` on. -/
def heightSign (h v : ℕ) : ℝ := if v < h then 1 else -1

theorem heightSign_two_mul (h v : ℕ) {b : ℕ} (hb : b ≤ 1) :
    heightSign (2 * h) (2 * v + b) = heightSign h v := by
  unfold heightSign
  split_ifs <;> first | rfl | (exfalso; omega)

/-- **(3) `stripField`.** The links of the direction `0` have the value `c` at the heights below `h`
    in the direction `1`, and `-c` from `h` on; the links of the other directions are zero. -/
def stripField (N : Fin 4 → ℕ) (h : ℕ) (c : ℝ) (ℓ : Link4D N) : ℝ :=
  (Pi.single 0 c : Fin 4 → ℝ) ℓ.2 * heightSign h (ℓ.1 1).val

theorem norm_stripField_le (N : Fin 4 → ℕ) (h : ℕ) {c : ℝ} (hc : 0 ≤ c) (ℓ : Link4D N) :
    ‖stripField N h c ℓ‖ ≤ c := by
  have h1 : ‖heightSign h (ℓ.1 1).val‖ = 1 := by
    unfold heightSign
    split_ifs <;> simp
  unfold stripField
  rw [norm_mul, h1, mul_one]
  by_cases hμ : ℓ.2 = 0
  · have h2 : ‖(Pi.single 0 c : Fin 4 → ℝ) ℓ.2‖ = c := by
      rw [hμ, Pi.single_eq_same, Real.norm_of_nonneg hc]
    exact h2.le
  · have h2 : ‖(Pi.single 0 c : Fin 4 → ℝ) ℓ.2‖ = 0 := by
      rw [Pi.single_eq_of_ne hμ, norm_zero]
    exact h2.le.trans hc

/-- The height of a site of a block. -/
theorem val_blockSite4D_one {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nc) (η : Fin 4 → Bool) :
    ((blockSite4D x η : Site4D Nf) 1).val = 2 * (x 1).val + boolStep (η 1) := by
  have hx : (x 1).val < Nc 1 := ZMod.val_lt (x 1)
  have hb := boolStep_le (η 1)
  have hlt : 2 * (x 1).val + boolStep (η 1) < Nf 1 := by
    have h := hNf 1
    omega
  have e : (blockSite4D x η : Site4D Nf) 1 =
      ((2 * (x 1).val + boolStep (η 1) : ℕ) : ZMod (Nf 1)) := by
    simp [blockSite4D, dblSite4D, fineOffset, Nat.cast_add]
  rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- THE AVERAGE DOUBLES THE STRIP and halves its height in sites. -/
theorem boxAvg_stripField {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (h : ℕ) (c : ℝ) :
    boxAvg (Nc := Nc) (stripField Nf (2 * h) c) = stripField Nc h (2 * c) := by
  funext ℓ
  obtain ⟨x, μ⟩ := ℓ
  have hone : ∀ η : Fin 4 → Bool,
      shiftedDecimation (Nc := Nc) η (stripField Nf (2 * h) c) (x, μ) =
        stripField Nc h (2 * c) (x, μ) := by
    intro η
    have hv := val_blockSite4D_one hNf x η
    change (Pi.single 0 c : Fin 4 → ℝ) μ *
          heightSign (2 * h) ((blockSite4D x η : Site4D Nf) 1).val +
        (Pi.single 0 c : Fin 4 → ℝ) μ *
          heightSign (2 * h) ((shiftSite4D (blockSite4D x η : Site4D Nf) μ) 1).val =
      (Pi.single 0 (2 * c) : Fin 4 → ℝ) μ * heightSign h (x 1).val
    by_cases hμ : μ = 0
    · subst hμ
      have hs : (shiftSite4D (blockSite4D x η : Site4D Nf) 0) 1 =
          (blockSite4D x η : Site4D Nf) 1 := by
        unfold shiftSite4D
        exact Function.update_of_ne (by decide) _ _
      rw [Pi.single_eq_same, Pi.single_eq_same, hs, hv,
        heightSign_two_mul h _ (boolStep_le (η 1))]
      ring
    · simp [Pi.single_eq_of_ne hμ]
  have hc16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  unfold boxAvg
  rw [Finset.sum_congr rfl fun η _ ↦ hone η, Finset.sum_const, Finset.card_univ, hc16,
    nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- Two fields with the same curls have averages with the same curls. -/
theorem curl_allOffsetsAvg_congr {E : Type*} [AddCommGroup E] [Module ℝ E] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {A B : Link4D Nf → E}
    (h : ∀ P, linPlaqCurl A P = linPlaqCurl B P) (P : Plaquette4D Nc) :
    linPlaqCurl (allOffsetsAvg (Nc := Nc) A) P = linPlaqCurl (allOffsetsAvg (Nc := Nc) B) P := by
  obtain ⟨x, pq⟩ := P
  rw [linPlaqCurl_allOffsetsAvg_eq A, linPlaqCurl_allOffsetsAvg_eq B]
  congr 1
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [linPlaqCurl_shiftedDecimation_eq hNf η A x pq, linPlaqCurl_shiftedDecimation_eq hNf η B x pq,
    h, h, h, h]

/-- The average of the zero field. -/
theorem allOffsetsAvg_zero {Nc Nf : Fin 4 → ℕ} :
    allOffsetsAvg (Nc := Nc) (0 : Link4D Nf → ℝ) = 0 := by
  funext ℓ
  have h : ∀ η : Fin 4 → Bool, linStapledPath (0 : Link4D Nf → ℝ) ℓ η 1 = 0 := by
    intro η
    have hc : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
        linCondStep (0 : Link4D Nf → ℝ) y ν b = 0 := by
      intro y ν b
      cases b <;> rfl
    unfold linStapledPath linFwdTrans linLongTwoStep
    simp only [hc, Pi.zero_apply, add_zero, sub_zero]
  have h2 : allOffsetsAvg (Nc := Nc) (0 : Link4D Nf → ℝ) ℓ = 0 := by
    unfold allOffsetsAvg
    rw [Finset.sum_congr rfl fun η _ ↦ h η, Finset.sum_const_zero, smul_zero]
  exact h2

/-- **(3) `coherentChain`.** The finest field is zero, the noise of the first step is `stripField`,
    and no later step has a noise. -/
def coherentChain (Ns : ℕ → Fin 4 → ℕ) (h : ℕ) (e : ℝ) : (j : ℕ) → Link4D (Ns j) → ℝ
  | 0 => 0
  | 1 => stripField (Ns 1) h e
  | j + 2 => allOffsetsAvg (Nc := Ns (j + 2)) (coherentChain Ns h e (j + 1))

theorem coherentChain_noise_le (Ns : ℕ → Fin 4 → ℕ) (h : ℕ) {e : ℝ} (he : 0 ≤ e) :
    ∀ (j : ℕ) (ℓ : Link4D (Ns (j + 1))),
      ‖coherentChain Ns h e (j + 1) ℓ -
        allOffsetsAvg (Nc := Ns (j + 1)) (coherentChain Ns h e j) ℓ‖ ≤ e
  | 0, ℓ => by
      change ‖stripField (Ns 1) h e ℓ - allOffsetsAvg (Nc := Ns 1) (0 : Link4D (Ns 0) → ℝ) ℓ‖ ≤ e
      rw [allOffsetsAvg_zero, Pi.zero_apply, sub_zero]
      exact norm_stripField_le (Ns 1) h he ℓ
  | j + 1, ℓ => by
      change ‖allOffsetsAvg (Nc := Ns (j + 2)) (coherentChain Ns h e (j + 1)) ℓ -
        allOffsetsAvg (Nc := Ns (j + 2)) (coherentChain Ns h e (j + 1)) ℓ‖ ≤ e
      rw [sub_self, norm_zero]
      exact he

/-- The curls of the chain at every level are those of a strip of twice the size and half the
    height. -/
theorem curl_coherentChain (Ns : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (Ns j μ)] {K : ℕ}
    (hNs : ∀ j < K, ∀ μ : Fin 4, Ns j μ = 2 * Ns (j + 1) μ) (e : ℝ) :
    ∀ j : ℕ, j + 1 ≤ K → ∀ P : Plaquette4D (Ns (j + 1)),
      linPlaqCurl (coherentChain Ns (2 ^ (K - 1)) e (j + 1)) P =
        linPlaqCurl (stripField (Ns (j + 1)) (2 ^ (K - (j + 1))) (2 ^ j * e)) P
  | 0, _, P => by
      rw [pow_zero, one_mul]
      rfl
  | j + 1, hj, P => by
      have h1 := curl_coherentChain Ns hNs e j (Nat.le_of_succ_le hj)
      have hjK : j + 1 < K := Nat.lt_of_succ_le hj
      have hp : 2 ^ (K - (j + 1)) = 2 * 2 ^ (K - (j + 1 + 1)) := by
        rw [← pow_succ']
        congr 1
        omega
      have hc : (2 : ℝ) * (2 ^ j * e) = 2 ^ (j + 1) * e := by ring
      change linPlaqCurl
        (allOffsetsAvg (Nc := Ns (j + 1 + 1)) (coherentChain Ns (2 ^ (K - 1)) e (j + 1))) P = _
      rw [curl_allOffsetsAvg_congr (hNs (j + 1) hjK) h1 P, hp, ← linPlaqCurl_boxAvg,
        boxAvg_stripField (hNs (j + 1) hjK), hc]

/-- One plaquette across the upper edge of a strip of the height one. -/
theorem curl_stripField_one (N : Fin 4 → ℕ) (h1 : 1 < N 1) (c : ℝ) :
    linPlaqCurl (stripField N 1 c) ((0 : Site4D N), ⟨(0, 1), by decide⟩) = 2 * c := by
  have : Fact (1 < N 1) := ⟨h1⟩
  have e0 : ((0 : Site4D N) 1).val = 0 := ZMod.val_zero
  have e1 : ((shiftSite4D (0 : Site4D N) 1) 1).val = 1 := by
    unfold shiftSite4D
    rw [Function.update_self, Pi.zero_apply, zero_add, ZMod.val_one]
  have s0 : heightSign 1 0 = 1 := by
    unfold heightSign
    simp
  have s1 : heightSign 1 1 = -1 := by
    unfold heightSign
    simp
  change (Pi.single 0 c : Fin 4 → ℝ) 0 * heightSign 1 ((0 : Site4D N) 1).val +
      (Pi.single 0 c : Fin 4 → ℝ) 1 * heightSign 1 ((shiftSite4D (0 : Site4D N) 0) 1).val -
      (Pi.single 0 c : Fin 4 → ℝ) 0 * heightSign 1 ((shiftSite4D (0 : Site4D N) 1) 1).val -
      (Pi.single 0 c : Fin 4 → ℝ) 1 * heightSign 1 ((0 : Site4D N) 1).val = 2 * c
  rw [e0, e1, s0, s1, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0)]
  ring

/-- **(3) `coherent_noise`.** A BOUND FOR EACH NOISE IS NO BOUND FOR THE FLUX AT THE TOP. For every
    number `K ≥ 1` of steps there is a chain with the finest field zero and every noise at most `e`
    whose flux at one plaquette of the level `K` is `2 ^ K * e`. -/
theorem coherent_noise (Ns : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (Ns j μ)] {K : ℕ} (hK : 1 ≤ K)
    (hNs : ∀ j < K, ∀ μ : Fin 4, Ns j μ = 2 * Ns (j + 1) μ) (hside : 1 < Ns K 1) {e : ℝ}
    (he : 0 ≤ e) :
    ∃ X : (j : ℕ) → Link4D (Ns j) → ℝ, X 0 = 0 ∧
      (∀ (j : ℕ) (ℓ : Link4D (Ns (j + 1))),
        ‖X (j + 1) ℓ - allOffsetsAvg (Nc := Ns (j + 1)) (X j) ℓ‖ ≤ e) ∧
      linPlaqCurl (X K) ((0 : Site4D (Ns K)), ⟨(0, 1), by decide⟩) = 2 ^ K * e := by
  refine ⟨coherentChain Ns (2 ^ (K - 1)) e, rfl, coherentChain_noise_le Ns _ he, ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hK
  rw [curl_coherentChain Ns hNs e k le_rfl, Nat.sub_self, pow_zero,
    curl_stripField_one (Ns (k + 1)) hside]
  ring

end

end Aperanton.FluxAtTheTopOfAChainFromTheFinestFluxesAndTheSumOfTheSquaresOfItsNoises4D
