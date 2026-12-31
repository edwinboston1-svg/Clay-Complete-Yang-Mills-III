/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.GaugeOfAFineFieldAgainstTheLiftOfItsStapledAverageWithARemainderInTheTreeGauge4D
import Aperanton.CurlFaceTermAndTheFinestLevelOfTheLocalEnergyIdentityOfAChainAtASecondWeight4D

/-!
# The gauge of a fine field against the lift of its stapled average, in weighted norms

Namespace `Aperanton.WeightedGaugeAgainstTheLift4D`.

The gauge of root 2661 bounds a fine field, at every link, by the trilinear lift of its
stapled average and the curls of the block of the link. Here the bound is summed with a weight
of the coarse sites, read at the block of the fine site: the lift carries the factor `4` in the
weighted squared norm and the factor one in the weighted squared curls, each times the factor
`Λ` by which the weight may fall from a coarse site to a neighbour in its unit cube.

## The statements

1. `sum_fineLink_eq_sum_blocks`, `sum_finePlaq_eq_sum_blocks`: a sum over the fine links (the
   fine plaquettes) is the sum over the blocks of the sums over the sixteen sites of a block
   and the directions (the planes).
2. `sum_weight_blockCurlSq_eq`: `Σ_z ω z blockCurlSq hNf B z` is the weighted squared curls of
   `B` with the weight `ω` read at the block of the base of the plaquette.
3. `lift_sq_le`, `lift_curl_sq_le`: at a fine link (a fine plaquette) of the block of `z` the
   square of the trilinear lift of `Y` (of its curl) is at most `1/64` (`1/256`) of the sum over
   the sixteen masks of the squares of `Y` (of its curls) at the coarse sites of the unit cube
   of `z`.
4. `wNormSq_lift_le`, `wCurlSq_lift_le`: for a weight `ω` of the coarse sites with
   `ω z ≤ Λ ω (shiftSiteByMask z m)` at every site and mask,

       wNormSq (ω ∘ block) (lift Y) ≤ 4 Λ wNormSq ω Y,
       wCurlSq (ω ∘ block) (lift Y) ≤ Λ wCurlSq ω Y.

5. `wNormSq_gauge_le_of_pointwise`, `exists_gauge_against_lift_weighted`: for a real fine
   field `A` and a function `φc` of the coarse sites there is a function `φ` of the fine sites
   with `φ (dblSite4D x) = φc x` and `stapAvg (A + latticeGrad4D φ) = v` for
   `v = stapAvg A + latticeGrad4D φc`, such that for EVERY such weight with no negative value
   and every `θ > 0` (one function `φ` serves every weight)

       wNormSq (ω ∘ block) (A + latticeGrad4D φ) ≤ (1 + θ) 4 Λ wNormSq ω v
           + (1 + 1/θ) (92416 wCurlSq (ω ∘ block) A + 100608 Λ wCurlSq ω v).

## From which hypotheses

Real fields on a pair of lattices, one the double of the other; a weight `ω` of the coarse
sites and a number `Λ` with `ω z ≤ Λ ω (shiftSiteByMask z m)` at every site `z` and every mask
`m` (statements 4 and 5); `ω ≥ 0` (statement 5).

## The constants at the values the hypotheses force

`92416 = 64 · 1444` and `100608 = 64 · 1572`: a block has sixteen sites and four directions,
and `1444`, `1572` are the constants of root 2661. For the weight
`ω z = exp (γ 2^(-k) δ z)` at the level `k`, with `δ` changing by at most one along a link, a
mask moves a site by at most four links and `Λ = exp (4 γ 2^(-k))`; the product of these
factors over all the levels is at most `exp (8 γ)`. The factor `4` of the lift is the factor
by which the squared norm of a lattice field that reads one smooth field grows from a level to
the next: in the norms `4^(-j) |u_j|²` the lift has the factor `Λ`.

## The controls

At a constant weight `Λ = 1` holds and statement 4 reads the two bounds of root 864
(`trilinearHalfLinkLift4D_plaqCurl_and_link_sum_sq_le`): the factor `4` of the links and the
factor one of the curls. At a field `Y` constant on the coarse links of every direction the
lift is half of `Y` at every fine link and the factor `4` is attained (root 864,
`trilinearHalfLinkLift4D_const_link_sum_sq_eq_four`).

## The row

Root 864 holds the lift, the pointwise form of its curl
(`trilinearHalfLinkLift4D_cochain_plaqCurl_eq`) and its two bounds in sums with no weight. Root
485 holds the plaquettes of a block (`blockPlaqFinset`). Root 2543 holds the sum over the fine
sites by blocks, root 2653 the weighted squared norm of a fine field as a sum over the blocks
(`sum_weight_blockLinkSq_eq`). Root 2661 holds the gauge with its bound at every link. Here the
bounds are summed with a weight of the coarse sites.

## The field it works towards

The decay of the kernel of the form of `J` block steps at a rate free of the depth (the member
`decay` of the classical clause of the class of a level, `wall2_1221/PLAN.md` section 24.64,
item 2): along a chain, with the gauges chosen from the coarsest level down, the weighted norm
`4^(-(j+1)) |u_(j+1)|²` of a potential is at most `(1 + θ) Λ` times that of the level before,
less its current over its sharpness, plus the weighted curls of the two potentials. It is read
by the step of the expansion and of the stiffness of the class of a level, for the first clause
of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`sum_fineLink_eq_sum_blocks`; `sum_finePlaq_eq_sum_blocks`; `sum_weight_blockCurlSq_eq`;
`lift_sq_le`; `lift_curl_sq_le`; `weight_mul_avg_le`; `sum_lin_comb`; `sum_blocks_avg_le`;
`wNormSq_block_eq`; `wCurlSq_block_eq`; `wNormSq_lift_le`; `wCurlSq_lift_le`;
`wNormSq_gauge_le_of_pointwise`; `exists_gauge_against_lift_weighted`.
-/

set_option autoImplicit false

namespace Aperanton.WeightedGaugeAgainstTheLift4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
open Aperanton.ExactLawOfThePullInWeightedNorms4D
open Aperanton.LocalEnergyIdentityOfAChainOfPotentials4D
open Aperanton.FinestLevelOfTheLocalEnergyIdentityAtASecondWeight4D
open Aperanton.GaugeAgainstTheLiftOfTheStapledAverage4D
open Aperanton.FormOfJBlockStepsOnAProfileOfOneCoordinateFromAboveByItsIncrementsAtEveryDepth4D
  (sum_fine_eq_sum_blocks)
open Aperanton.FaceTermsOfTheLocalEnergyIdentityOfAChain4D (sum_weight_blockLinkSq_eq)

noncomputable section

open scoped BigOperators
open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
  (fineBlock4D fineBlock4D_blockSite4D)
open private shiftSiteByMask_sum_eq
  from Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D

/-! ## Section 1. Sums over the fine lattice by blocks -/

/-- A sum over the fine links is the sum over the blocks of the sums over the sixteen sites of
    a block and the four directions. -/
theorem sum_fineLink_eq_sum_blocks {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (G : Link4D Nf → ℝ) :
    ∑ e : Link4D Nf, G e = ∑ x : Site4D Nc, ∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4,
      G (blockSite4D (Nf := Nf) x ξ, μ) :=
  (Fintype.sum_prod_type G).trans
    (sum_fine_eq_sum_blocks hNf (fun y : Site4D Nf ↦ ∑ μ : Fin 4, G (y, μ)))

/-- A sum over the fine plaquettes is the sum over the blocks of the sums over the sixteen
    sites of a block and the six planes. -/
theorem sum_finePlaq_eq_sum_blocks {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (G : Plaquette4D Nf → ℝ) :
    ∑ q : Plaquette4D Nf, G q = ∑ x : Site4D Nc, ∑ ξ : Fin 4 → Bool,
      ∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}, G (blockSite4D (Nf := Nf) x ξ, pq) :=
  (Fintype.sum_prod_type G).trans
    (sum_fine_eq_sum_blocks hNf
      (fun y : Site4D Nf ↦ ∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}, G (y, pq)))

/-- **THE WEIGHTED SUM OF THE CURLS OF THE BLOCKS** is the weighted squared curls with the
    weight read at the block of the base of the plaquette. -/
theorem sum_weight_blockCurlSq_eq {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (ω : Site4D Nc → ℝ)
    (B : Link4D Nf → ℝ) :
    ∑ z : Site4D Nc, ω z * blockCurlSq hNf B z =
      wCurlSq (fun y : Site4D Nf ↦ ω (fineBlock4D hNf y)) B := by
  have h1 : ∀ z : Site4D Nc, ω z * blockCurlSq hNf B z =
      ∑ q ∈ blockPlaqFinset hNf z,
        ω (((blockSiteEquiv hNf).symm q.1).1) * linPlaqCurl B q ^ 2 := by
    intro z
    unfold blockCurlSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    unfold blockPlaqFinset at hq
    rw [(Finset.mem_filter.mp hq).2]
  rw [Finset.sum_congr rfl fun z _ ↦ h1 z]
  unfold blockPlaqFinset
  exact Finset.sum_fiberwise_of_maps_to
    (g := fun p : Plaquette4D Nf ↦ ((blockSiteEquiv hNf).symm p.1).1)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun p ↦ ω (((blockSiteEquiv hNf).symm p.1).1) * linPlaqCurl B p ^ 2)

/-! ## Section 2. The trilinear lift at the links and the plaquettes of a block -/

/-- The square of the trilinear lift at a fine link of the block of `z`: at most `1/64` of the
    sum over the sixteen masks of the squares of the coarse field at the sites of the unit cube
    of `z`. -/
theorem lift_sq_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Y : Link4D Nc → ℝ) (z : Site4D Nc)
    (ξ : Fin 4 → Bool) (μ : Fin 4) :
    trilinearHalfLinkLift4D hNf Y (blockSite4D (Nf := Nf) z ξ, μ) ^ 2 ≤
      (1 / 64 : ℝ) * ∑ ζ : Fin 4 → Bool,
        Y (shiftSiteByMask z (maskAnd4D (Function.update ξ μ false) ζ), μ) ^ 2 := by
  have hsymm : (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) z ξ) = (z, ξ) :=
    (blockSiteEquiv hNf).symm_apply_apply (z, ξ)
  have hc16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  have hj := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4 → Bool)))
    (f := fun ζ ↦ Y (shiftSiteByMask z (maskAnd4D (Function.update ξ μ false) ζ), μ))
  rw [Finset.card_univ, hc16] at hj
  push_cast at hj
  unfold trilinearHalfLinkLift4D
  dsimp only
  rw [hsymm]
  dsimp only
  rw [smul_eq_mul, mul_pow]
  have h32 : (1 / 32 : ℝ) ^ 2 = 1 / 1024 := by norm_num
  rw [h32]
  linarith

/-- The square of the curl of the trilinear lift at a fine plaquette of the block of `z`: at
    most `1/256` of the sum over the sixteen masks of the squares of the coarse curls at the
    sites of the unit cube of `z`. -/
theorem lift_curl_sq_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Y : Link4D Nc → ℝ) (z : Site4D Nc)
    (ξ : Fin 4 → Bool) (pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}) :
    linPlaqCurl (trilinearHalfLinkLift4D hNf Y) (blockSite4D (Nf := Nf) z ξ, pq) ^ 2 ≤
      (1 / 256 : ℝ) * ∑ ζ : Fin 4 → Bool,
        linPlaqCurl Y (shiftSiteByMask z (maskAnd4D
          (Function.update (Function.update ξ pq.1.1 false) pq.1.2 false) ζ), pq) ^ 2 := by
  have hc16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  have hj := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4 → Bool)))
    (f := fun ζ ↦ linPlaqCurl Y (shiftSiteByMask z (maskAnd4D
      (Function.update (Function.update ξ pq.1.1 false) pq.1.2 false) ζ), pq))
  rw [Finset.card_univ, hc16] at hj
  push_cast at hj
  rw [trilinearHalfLinkLift4D_cochain_plaqCurl_eq hNf Y z ξ pq]
  unfold transversePlaqAvg4D
  dsimp only
  rw [smul_eq_mul, smul_eq_mul, mul_pow, mul_pow]
  nlinarith [hj]

/-! ## Section 3. Sums over the blocks of an average over the masks, with a weight -/

/-- A weight times an average: `w (c Σ a) ≤ c Σ Λ (W a)` where `w ≤ Λ W i` and `a i ≥ 0`. -/
theorem weight_mul_avg_le {ι : Type*} [Fintype ι] {w Λ c : ℝ} (hc : 0 ≤ c) (W a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hW : ∀ i, w ≤ Λ * W i) :
    w * (c * ∑ i, a i) ≤ c * ∑ i, Λ * (W i * a i) := by
  have e : w * (c * ∑ i, a i) = c * ∑ i, w * a i := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [e]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hc
  exact (mul_le_mul_of_nonneg_right (hW i) (ha i)).trans (le_of_eq (by ring))

/-- A sum of a linear combination of three families. -/
theorem sum_lin_comb {κ : Type*} [Fintype κ] (a b c : κ → ℝ) (p q r s : ℝ) :
    ∑ x, (p * a x + q * (r * b x + s * c x)) =
      p * ∑ x, a x + q * (r * ∑ x, b x + s * ∑ x, c x) := by
  simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_add]

/-- **A SUM OVER THE BLOCKS OF AN AVERAGE OVER THE MASKS, WITH A WEIGHT.** For a weight `ω` of
    the coarse sites with no negative value and `ω z ≤ Λ ω (shiftSiteByMask z m)` at every site
    and mask, and a family `G x ξ i` that is at most `c` times the sum over the sixteen masks
    `ζ` of `F` at the site `x` moved by the mask `msk ξ i ζ`:

      `Σ_x ω x Σ_ξ Σ_i G x ξ i ≤ 256 c Λ Σ_z ω z Σ_i F z i`. -/
theorem sum_blocks_avg_le {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {ι : Type*} [Fintype ι]
    (ω : Site4D Nc → ℝ) (hω : ∀ z, 0 ≤ ω z) {Λ c : ℝ} (hc : 0 ≤ c)
    (hΛ : ∀ (z : Site4D Nc) (m : Fin 4 → Bool), ω z ≤ Λ * ω (shiftSiteByMask z m))
    (msk : (Fin 4 → Bool) → ι → (Fin 4 → Bool) → Fin 4 → Bool)
    (F : Site4D Nc → ι → ℝ) (hF : ∀ z i, 0 ≤ F z i)
    (G : Site4D Nc → (Fin 4 → Bool) → ι → ℝ)
    (hG : ∀ x ξ i, G x ξ i ≤ c * ∑ ζ : Fin 4 → Bool, F (shiftSiteByMask x (msk ξ i ζ)) i) :
    ∑ x : Site4D Nc, ω x * ∑ ξ : Fin 4 → Bool, ∑ i : ι, G x ξ i ≤
      256 * c * Λ * ∑ z : Site4D Nc, ω z * ∑ i : ι, F z i := by
  have hc16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  have hpt : ∀ x ξ i, ω x * G x ξ i ≤ c * ∑ ζ : Fin 4 → Bool,
      Λ * (ω (shiftSiteByMask x (msk ξ i ζ)) * F (shiftSiteByMask x (msk ξ i ζ)) i) :=
    fun x ξ i ↦ (mul_le_mul_of_nonneg_left (hG x ξ i) (hω x)).trans
      (weight_mul_avg_le hc (fun ζ ↦ ω (shiftSiteByMask x (msk ξ i ζ)))
        (fun ζ ↦ F (shiftSiteByMask x (msk ξ i ζ)) i) (fun _ ↦ hF _ _) (fun ζ ↦ hΛ x _))
  have hS : ∀ i : ι, ∑ _ζ : Fin 4 → Bool, ∑ z : Site4D Nc, Λ * (ω z * F z i) =
      16 * (Λ * ∑ z : Site4D Nc, ω z * F z i) := fun i ↦ by
    rw [Finset.sum_const, Finset.card_univ, hc16, nsmul_eq_mul, ← Finset.mul_sum]
    norm_num
  have hW : ∑ z : Site4D Nc, ω z * ∑ i : ι, F z i =
      ∑ i : ι, ∑ z : Site4D Nc, ω z * F z i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ ↦ Finset.mul_sum _ _ _
  have hin : ∀ _ξ : Fin 4 → Bool, ∑ i : ι, c * ∑ _ζ : Fin 4 → Bool, ∑ z : Site4D Nc,
      Λ * (ω z * F z i) = 16 * c * Λ * ∑ z : Site4D Nc, ω z * ∑ i : ι, F z i := fun _ ↦ by
    rw [hW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hS i]
    ring
  calc ∑ x : Site4D Nc, ω x * ∑ ξ : Fin 4 → Bool, ∑ i : ι, G x ξ i
      = ∑ x : Site4D Nc, ∑ ξ : Fin 4 → Bool, ∑ i : ι, ω x * G x ξ i := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ξ _ ↦ Finset.mul_sum _ _ _
    _ ≤ ∑ x : Site4D Nc, ∑ ξ : Fin 4 → Bool, ∑ i : ι, c * ∑ ζ : Fin 4 → Bool,
          Λ * (ω (shiftSiteByMask x (msk ξ i ζ)) * F (shiftSiteByMask x (msk ξ i ζ)) i) :=
        Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun ξ _ ↦
          Finset.sum_le_sum fun i _ ↦ hpt x ξ i
    _ = ∑ ξ : Fin 4 → Bool, ∑ i : ι, c * ∑ ζ : Fin 4 → Bool, ∑ x : Site4D Nc,
          Λ * (ω (shiftSiteByMask x (msk ξ i ζ)) * F (shiftSiteByMask x (msk ξ i ζ)) i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ξ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = ∑ _ξ : Fin 4 → Bool, ∑ i : ι, c * ∑ _ζ : Fin 4 → Bool, ∑ z : Site4D Nc,
          Λ * (ω z * F z i) := by
        refine Finset.sum_congr rfl fun ξ _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        refine Finset.sum_congr rfl fun ζ _ ↦ ?_
        exact shiftSiteByMask_sum_eq (msk ξ i ζ) (fun z ↦ Λ * (ω z * F z i))
    _ = 256 * c * Λ * ∑ z : Site4D Nc, ω z * ∑ i : ι, F z i := by
        rw [Finset.sum_congr rfl fun ξ _ ↦ hin ξ, Finset.sum_const, Finset.card_univ, hc16,
          nsmul_eq_mul]
        push_cast
        ring

/-! ## Section 4. The lift with a weight of the coarse sites -/

/-- The weighted squared norm of a fine field, with the weight of the coarse sites read at the
    block of the fine site, as a sum over the blocks. -/
theorem wNormSq_block_eq {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (ω : Site4D Nc → ℝ) (B : Link4D Nf → ℝ) :
    wNormSq (fun y : Site4D Nf ↦ ω (fineBlock4D hNf y)) B =
      ∑ x : Site4D Nc, ω x * ∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4,
        B (blockSite4D (Nf := Nf) x ξ, μ) ^ 2 :=
  sum_weight_blockLinkSq_eq hNf ω (fun y : Site4D Nf ↦ ω (fineBlock4D hNf y)) (fun _ ↦ rfl) B

/-- The weighted squared curls of a fine field, with the weight of the coarse sites read at
    the block of the base of the plaquette, as a sum over the blocks. -/
theorem wCurlSq_block_eq {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (ω : Site4D Nc → ℝ) (B : Link4D Nf → ℝ) :
    wCurlSq (fun y : Site4D Nf ↦ ω (fineBlock4D hNf y)) B =
      ∑ x : Site4D Nc, ω x * ∑ ξ : Fin 4 → Bool,
        ∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
          linPlaqCurl B (blockSite4D (Nf := Nf) x ξ, pq) ^ 2 := by
  unfold wCurlSq
  rw [sum_finePlaq_eq_sum_blocks hNf
    (fun q : Plaquette4D Nf ↦ ω (fineBlock4D hNf q.1) * linPlaqCurl B q ^ 2)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  change ω (fineBlock4D hNf (blockSite4D (Nf := Nf) x ξ)) *
      linPlaqCurl B (blockSite4D (Nf := Nf) x ξ, pq) ^ 2 =
    ω x * linPlaqCurl B (blockSite4D (Nf := Nf) x ξ, pq) ^ 2
  rw [fineBlock4D_blockSite4D]

/-- **THE LIFT IN THE WEIGHTED SQUARED NORM: THE FACTOR FOUR.** For a weight `ω` of the coarse
    sites with no negative value and `ω z ≤ Λ ω (shiftSiteByMask z m)` at every site and mask:
    `wNormSq (ω ∘ block) (lift Y) ≤ 4 Λ wNormSq ω Y`. -/
theorem wNormSq_lift_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (ω : Site4D Nc → ℝ) (hω : ∀ z, 0 ≤ ω z) {Λ : ℝ}
    (hΛ : ∀ (z : Site4D Nc) (m : Fin 4 → Bool), ω z ≤ Λ * ω (shiftSiteByMask z m))
    (Y : Link4D Nc → ℝ) :
    wNormSq (fun y : Site4D Nf ↦ ω (fineBlock4D hNf y)) (trilinearHalfLinkLift4D hNf Y) ≤
      4 * Λ * wNormSq ω Y := by
  rw [wNormSq_block_eq]
  have h := sum_blocks_avg_le ω hω (by norm_num : (0 : ℝ) ≤ 1 / 64) hΛ
    (fun ξ μ ζ ↦ maskAnd4D (Function.update ξ μ false) ζ)
    (fun z μ ↦ Y (z, μ) ^ 2) (fun _ _ ↦ sq_nonneg _)
    (fun x ξ μ ↦ trilinearHalfLinkLift4D hNf Y (blockSite4D (Nf := Nf) x ξ, μ) ^ 2)
    (fun x ξ μ ↦ lift_sq_le hNf Y x ξ μ)
  refine h.trans (le_of_eq ?_)
  unfold wNormSq
  ring

/-- **THE LIFT IN THE WEIGHTED SQUARED CURLS: THE FACTOR ONE.** Under the same hypotheses:
    `wCurlSq (ω ∘ block) (lift Y) ≤ Λ wCurlSq ω Y`. -/
theorem wCurlSq_lift_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (ω : Site4D Nc → ℝ) (hω : ∀ z, 0 ≤ ω z) {Λ : ℝ}
    (hΛ : ∀ (z : Site4D Nc) (m : Fin 4 → Bool), ω z ≤ Λ * ω (shiftSiteByMask z m))
    (Y : Link4D Nc → ℝ) :
    wCurlSq (fun y : Site4D Nf ↦ ω (fineBlock4D hNf y)) (trilinearHalfLinkLift4D hNf Y) ≤
      Λ * wCurlSq ω Y := by
  rw [wCurlSq_block_eq]
  have h := sum_blocks_avg_le ω hω (by norm_num : (0 : ℝ) ≤ 1 / 256) hΛ
    (fun ξ (pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}) ζ ↦
      maskAnd4D (Function.update (Function.update ξ pq.1.1 false) pq.1.2 false) ζ)
    (fun z pq ↦ linPlaqCurl Y (z, pq) ^ 2) (fun _ _ ↦ sq_nonneg _)
    (fun x ξ pq ↦
      linPlaqCurl (trilinearHalfLinkLift4D hNf Y) (blockSite4D (Nf := Nf) x ξ, pq) ^ 2)
    (fun x ξ pq ↦ lift_curl_sq_le hNf Y x ξ pq)
  have eW : wCurlSq ω Y = ∑ z : Site4D Nc, ω z *
      ∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}, linPlaqCurl Y (z, pq) ^ 2 := by
    have s : ∑ P : Plaquette4D Nc, ω P.1 * linPlaqCurl Y P ^ 2 =
        ∑ z : Site4D Nc, ∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
          ω z * linPlaqCurl Y (z, pq) ^ 2 :=
      Fintype.sum_prod_type (fun P : Plaquette4D Nc ↦ ω P.1 * linPlaqCurl Y P ^ 2)
    unfold wCurlSq
    rw [s]
    exact Finset.sum_congr rfl fun z _ ↦ (Finset.mul_sum _ _ _).symm
  refine h.trans (le_of_eq ?_)
  rw [eW]
  ring

/-! ## Section 5. The gauge in weighted norms -/

/-- **FROM THE BOUND AT EVERY LINK TO THE WEIGHTED NORM.** Let `A` be a real fine field, `φ` a
    function of the fine sites and `v` a coarse field such that at every fine link
    `(blockSite4D x ξ, μ)` and every `θ > 0`

      `(A + latticeGrad4D φ)² ≤ (1 + θ) (lift v)² + (1 + 1/θ) (1444 blockCurlSq hNf A x
          + 1572 blockCurlSq hNf (lift v) x)`

    (the bound of the gauge of root 2661). Then for every weight `ω` of the coarse sites
    with no negative value and `ω z ≤ Λ ω (shiftSiteByMask z m)` at every site and mask, and
    every `θ > 0`:

      `wNormSq (ω ∘ block) (A + latticeGrad4D φ) ≤ (1 + θ) 4 Λ wNormSq ω v
          + (1 + 1/θ) (92416 wCurlSq (ω ∘ block) A + 100608 Λ wCurlSq ω v)`. -/
theorem wNormSq_gauge_le_of_pointwise {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (A : Link4D Nf → ℝ)
    (φ : Site4D Nf → ℝ) (v : Link4D Nc → ℝ)
    (hpt : ∀ (x : Site4D Nc) (ξ : Fin 4 → Bool) (μ : Fin 4) {θ : ℝ}, 0 < θ →
      (A + latticeGrad4D φ) (blockSite4D (Nf := Nf) x ξ, μ) ^ 2 ≤
        (1 + θ) * trilinearHalfLinkLift4D hNf v (blockSite4D (Nf := Nf) x ξ, μ) ^ 2 +
          (1 + 1 / θ) * (1444 * blockCurlSq hNf A x +
            1572 * blockCurlSq hNf (trilinearHalfLinkLift4D hNf v) x))
    (ω : Site4D Nc → ℝ) (hω : ∀ z, 0 ≤ ω z) {Λ : ℝ}
    (hΛ : ∀ (z : Site4D Nc) (m : Fin 4 → Bool), ω z ≤ Λ * ω (shiftSiteByMask z m))
    {θ : ℝ} (hθ : 0 < θ) :
    wNormSq (fun y : Site4D Nf ↦ ω (fineBlock4D hNf y)) (A + latticeGrad4D φ) ≤
      (1 + θ) * (4 * Λ * wNormSq ω v) +
        (1 + 1 / θ) * (92416 * wCurlSq (fun y : Site4D Nf ↦ ω (fineBlock4D hNf y)) A +
          100608 * (Λ * wCurlSq ω v)) := by
  obtain ⟨Tv, hTv⟩ : ∃ Tv : Link4D Nf → ℝ, Tv = trilinearHalfLinkLift4D hNf v := ⟨_, rfl⟩
  rw [← hTv] at hpt
  have hc16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  have hθ1 : (0 : ℝ) ≤ 1 + θ := by positivity
  have hθ2 : (0 : ℝ) ≤ 1 + 1 / θ := by positivity
  -- the bound of one block
  have hx : ∀ x : Site4D Nc, ω x * ∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4,
      (A + latticeGrad4D φ) (blockSite4D (Nf := Nf) x ξ, μ) ^ 2 ≤
      (1 + θ) * (ω x * ∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4,
          Tv (blockSite4D (Nf := Nf) x ξ, μ) ^ 2) +
        (1 + 1 / θ) * (92416 * (ω x * blockCurlSq hNf A x) +
          100608 * (ω x * blockCurlSq hNf Tv x)) := by
    intro x
    have h1 : ∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4,
        (A + latticeGrad4D φ) (blockSite4D (Nf := Nf) x ξ, μ) ^ 2 ≤
        ∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4,
          ((1 + θ) * Tv (blockSite4D (Nf := Nf) x ξ, μ) ^ 2 +
            (1 + 1 / θ) * (1444 * blockCurlSq hNf A x + 1572 * blockCurlSq hNf Tv x)) :=
      Finset.sum_le_sum fun ξ _ ↦ Finset.sum_le_sum fun μ _ ↦ hpt x ξ μ hθ
    have h2 : ∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4,
        ((1 + θ) * Tv (blockSite4D (Nf := Nf) x ξ, μ) ^ 2 +
          (1 + 1 / θ) * (1444 * blockCurlSq hNf A x + 1572 * blockCurlSq hNf Tv x)) =
        (1 + θ) * ∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4, Tv (blockSite4D (Nf := Nf) x ξ, μ) ^ 2 +
          64 * ((1 + 1 / θ) * (1444 * blockCurlSq hNf A x + 1572 * blockCurlSq hNf Tv x)) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        hc16, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    have h3 := mul_le_mul_of_nonneg_left (h1.trans (le_of_eq h2)) (hω x)
    exact h3.trans (le_of_eq (by ring))
  rw [wNormSq_block_eq]
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset (Site4D Nc))) ↦ hx x
  rw [sum_lin_comb, ← wNormSq_block_eq hNf ω Tv, sum_weight_blockCurlSq_eq,
    sum_weight_blockCurlSq_eq] at hsum
  have hN := wNormSq_lift_le hNf ω hω hΛ v
  have hC := wCurlSq_lift_le hNf ω hω hΛ v
  rw [← hTv] at hN hC
  have t1 := mul_le_mul_of_nonneg_left hN hθ1
  have t2 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hC (by norm_num : (0 : ℝ) ≤ 100608)) hθ2
  linarith [hsum, t1, t2]

/-- **THE GAUGE OF A FINE FIELD AGAINST THE LIFT OF ITS STAPLED AVERAGE, IN WEIGHTED NORMS.** For
    a real fine field `A` and a function `φc` of the coarse sites there is a function `φ` of
    the fine sites that reads `φc` at the corners of the blocks such that with
    `v = stapAvg A + latticeGrad4D φc`: the stapled average of `A + latticeGrad4D φ` is `v`,
    and for EVERY weight `ω` of the coarse sites with no negative value and
    `ω z ≤ Λ ω (shiftSiteByMask z m)` at every site and mask, and every `θ > 0`,

      `wNormSq (ω ∘ block) (A + latticeGrad4D φ) ≤ (1 + θ) 4 Λ wNormSq ω v
          + (1 + 1/θ) (92416 wCurlSq (ω ∘ block) A + 100608 Λ wCurlSq ω v)`.

    One function `φ` serves every weight. -/
theorem exists_gauge_against_lift_weighted {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (A : Link4D Nf → ℝ)
    (φc : Site4D Nc → ℝ) :
    ∃ φ : Site4D Nf → ℝ, (∀ x : Site4D Nc, φ (dblSite4D (Nf := Nf) x) = φc x) ∧
      stapAvg (Nc := Nc) (A + latticeGrad4D φ) = stapAvg (Nc := Nc) A + latticeGrad4D φc ∧
      ∀ (ω : Site4D Nc → ℝ), (∀ z, 0 ≤ ω z) → ∀ {Λ : ℝ},
        (∀ (z : Site4D Nc) (m : Fin 4 → Bool), ω z ≤ Λ * ω (shiftSiteByMask z m)) →
        ∀ {θ : ℝ}, 0 < θ →
        wNormSq (fun y : Site4D Nf ↦ ω (fineBlock4D hNf y)) (A + latticeGrad4D φ) ≤
          (1 + θ) * (4 * Λ * wNormSq ω (stapAvg (Nc := Nc) A + latticeGrad4D φc)) +
            (1 + 1 / θ) * (92416 * wCurlSq (fun y : Site4D Nf ↦ ω (fineBlock4D hNf y)) A +
              100608 * (Λ * wCurlSq ω (stapAvg (Nc := Nc) A + latticeGrad4D φc))) := by
  obtain ⟨φ, hφ, hst, hpt⟩ := exists_gauge_against_lift hNf A φc
  refine ⟨φ, hφ, hst, ?_⟩
  intro ω hω Λ hΛ θ hθ
  exact wNormSq_gauge_le_of_pointwise hNf A φ _ hpt ω hω hΛ hθ

end

end Aperanton.WeightedGaugeAgainstTheLift4D
