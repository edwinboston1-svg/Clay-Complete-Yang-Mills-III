/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FormOfJBlockStepsSatisfiesTheParallelogramLawAndTheEquationOfAPotential4D

/-!
# The gauge of a fine field against the lift of its stapled average, with a remainder in the
tree gauge

Namespace `Aperanton.GaugeAgainstTheLiftOfTheStapledAverage4D`.

A potential of a level of a chain is fixed up to the gradient of a function of the sites of its
lattice, and that function is given at the corners of the blocks by the gauge function of the
level before. This module chooses the function at the other sites: the field is the trilinear
lift of its stapled average plus a remainder that vanishes on the tree links of every block,
and the remainder is bounded at every link by the curls in the block of the link.

## The statements

1. `add_sq_le_par`: `(u + v)² ≤ (1 + θ) u² + (1 + 1/θ) v²` for `θ > 0`.
2. `blockCurlSq hNf B x`, the sum of the squared curls of a fine field over the plaquettes based
   in the block of `x`.
3. `exists_gauge_against_lift`: for a real fine field `A` and a function `φc` of the coarse
   sites there is a function `φ` of the fine sites with `φ (dblSite4D x) = φc x` at every coarse
   site, such that with `v = stapAvg A + latticeGrad4D φc`:

   * `stapAvg (A + latticeGrad4D φ) = v`;
   * at every fine link `(blockSite4D x ξ, μ)` and every `θ > 0`,

         (A + latticeGrad4D φ)² ≤ (1 + θ) (trilinearHalfLinkLift4D hNf v)²
             + (1 + 1/θ) (1444 blockCurlSq hNf A x
                 + 1572 blockCurlSq hNf (trilinearHalfLinkLift4D hNf v) x).

## From which hypotheses

Real fields on a pair of lattices, one the double of the other. The function `φc` is any
function of the coarse sites; the field `A` is any fine field.

## The constants at the values the hypotheses force

`1444 = 2 · 722` and `1572 = 2 · 64 + 2 · 722`: `722` and `2` are the constants of the bound of
a link of a field in the tree gauge by its stapled average and the curls of its block (root
485), `64 = 8²` is the constant of the stapled average against the two links at the corner
(root 485). The lift carries the factor `1/2` on every link (root 864), so the first term on
the right, summed over the sixteen sites of a block and with `θ` small, is `4` times the squares
of `v` on coarse links near the block: in the norms `4^(-j) |u_j|²` of the levels the factor is
one.

## The controls

At a fine gradient `A = latticeGrad4D χ` and `φc x = -χ (dblSite4D x)`: the stapled average of
`A` is the coarse gradient of `χ` at the corners (root 2477), so `v = 0`, the lift is zero, the
curls of `A` are zero, and the bound reads `(latticeGrad4D (χ + φ))² ≤ 0` at every link: the
gauge takes the gradient away whole. At `A = 0` and `φc = 0` it reads `(latticeGrad4D φ)² ≤ 0`:
the gauge function is constant along every link.

## The row

Root 864 holds the trilinear lift, the exact two links at the corner of a block
(`linStapledAvg_trilinearHalfLinkLift4D_sub_sq_le_curl`) and the projection to the tree gauge
with its potential that vanishes at the corners
(`projectNonTreeGauge4D_preserves_curl_and_stapledAvg`). Root 485 holds, for a field that
vanishes on the tree links, the bound of every link of a block by the stapled average and the
curls of the block, and, for every field, the stapled average against the two links at the
corner by the curls of the block. Root 2477 holds the stapled average of a gradient, root 872
the curl of a field plus a gradient (`linPlaqCurl_add_grad_msfc`), root 2516 the curl of a
difference (`linPlaqCurl_sub_fields`). Here they are joined in one choice of the gauge function
at the sites that are corners of no block.

## The field it works towards

The decay of the kernel of the form of `J` block steps at a rate free of the depth (the member
`decay` of the classical clause of the class of a level, `wall2_1221/PLAN.md` section 24.64,
item 2): the face terms of the local energy identity of a chain (roots 2644, 2653) read the
norms `4^(-j) |u_j|²` of the potentials; with this gauge, chosen from the coarsest level down,
these norms grow along the depth by the curls of the potentials and the currents alone. It is
read by the step of the expansion and of the stiffness of the class of a level, for the first
clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`add_sq_le_par`; `blockCurlSq`; `blockCurlSq_nonneg`; `blockCurlSq_eq_norm`;
`exists_gauge_against_lift`.
-/

set_option autoImplicit false

namespace Aperanton.GaugeAgainstTheLiftOfTheStapledAverage4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
open Aperanton.FormOfJBlockStepsSatisfiesTheParallelogramLawAndTheEquationOfAPotential4D
  (linPlaqCurl_sub_fields)

noncomputable section

open scoped BigOperators
open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
  (fineBlock4D fineBlock4D_blockSite4D)
open private blockSite4D_zero_eq_dbl norm_sq_block_link_le norm_linStapledAvg_sub_corner_le
  from Aperanton.OneLoopBackgroundDetShift4D
open private linPlaqCurl_add_grad_msfc
  from Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D

/-! ## Section 1. Elementary forms -/

/-- The square of a sum, with a free parameter. -/
theorem add_sq_le_par (u v : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    (u + v) ^ 2 ≤ (1 + θ) * u ^ 2 + (1 + 1 / θ) * v ^ 2 := by
  have hne : θ ≠ 0 := hθ.ne'
  have h : 0 ≤ (θ * u - v) ^ 2 / θ := div_nonneg (sq_nonneg _) hθ.le
  have e : (1 + θ) * u ^ 2 + (1 + 1 / θ) * v ^ 2 - (u + v) ^ 2 = (θ * u - v) ^ 2 / θ := by
    field_simp
    ring
  linarith

/-! ## Section 2. The curls of a block -/

/-- The sum of the squared curls of a fine field over the plaquettes based in the block of
    `x`. -/
def blockCurlSq {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (B : Link4D Nf → ℝ) (x : Site4D Nc) : ℝ :=
  ∑ q ∈ blockPlaqFinset hNf x, linPlaqCurl B q ^ 2

theorem blockCurlSq_nonneg {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (B : Link4D Nf → ℝ) (x : Site4D Nc) :
    0 ≤ blockCurlSq hNf B x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem blockCurlSq_eq_norm {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (B : Link4D Nf → ℝ) (x : Site4D Nc) :
    blockCurlSq hNf B x = ∑ q ∈ blockPlaqFinset hNf x, ‖linPlaqCurl B q‖ ^ 2 :=
  Finset.sum_congr rfl fun q _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-! ## Section 3. The gauge -/

/-- **THE GAUGE OF A FINE FIELD AGAINST THE LIFT OF ITS STAPLED AVERAGE.** For a real fine field
    `A` and a function `φc` of the coarse sites there is a function `φ` of the fine sites that
    reads `φc` at the corners of the blocks, such that with `v = stapAvg A + latticeGrad4D φc`:
    the stapled average of `A + latticeGrad4D φ` is `v`, and at every fine link of the block of
    `x` the square of `A + latticeGrad4D φ` is at most `(1 + θ)` times the square of the
    trilinear lift of `v` plus `(1 + 1/θ)` times `1444` times the squared curls of `A` in the
    block plus `1572` times the squared curls of the lift in the block. -/
theorem exists_gauge_against_lift {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (A : Link4D Nf → ℝ)
    (φc : Site4D Nc → ℝ) :
    ∃ φ : Site4D Nf → ℝ, (∀ x : Site4D Nc, φ (dblSite4D (Nf := Nf) x) = φc x) ∧
      stapAvg (Nc := Nc) (A + latticeGrad4D φ) = stapAvg (Nc := Nc) A + latticeGrad4D φc ∧
      ∀ (x : Site4D Nc) (ξ : Fin 4 → Bool) (μ : Fin 4) {θ : ℝ}, 0 < θ →
        (A + latticeGrad4D φ) (blockSite4D (Nf := Nf) x ξ, μ) ^ 2 ≤
          (1 + θ) * trilinearHalfLinkLift4D hNf (stapAvg (Nc := Nc) A + latticeGrad4D φc)
              (blockSite4D (Nf := Nf) x ξ, μ) ^ 2 +
            (1 + 1 / θ) * (1444 * blockCurlSq hNf A x + 1572 * blockCurlSq hNf
              (trilinearHalfLinkLift4D hNf (stapAvg (Nc := Nc) A + latticeGrad4D φc)) x) := by
  obtain ⟨φt, hφt⟩ : ∃ φt : Site4D Nf → ℝ, ∀ y, φt y = φc (fineBlock4D hNf y) :=
    ⟨_, fun _ ↦ rfl⟩
  have hφt_dbl : ∀ x : Site4D Nc, φt (dblSite4D (Nf := Nf) x) = φc x := fun x ↦ by
    rw [hφt, ← blockSite4D_zero_eq_dbl (Nf := Nf) x, fineBlock4D_blockSite4D]
  obtain ⟨v, hv⟩ : ∃ v : Link4D Nc → ℝ, v = stapAvg (Nc := Nc) A + latticeGrad4D φc :=
    ⟨_, rfl⟩
  obtain ⟨Tv, hTv⟩ : ∃ Tv : Link4D Nf → ℝ, Tv = trilinearHalfLinkLift4D hNf v := ⟨_, rfl⟩
  obtain ⟨r0, hr0⟩ : ∃ r0 : Link4D Nf → ℝ, r0 = A + latticeGrad4D φt - Tv := ⟨_, rfl⟩
  obtain ⟨hext, hroot, hcurl, -⟩ :=
    projectNonTreeGauge4D_preserves_curl_and_stapledAvg hNf r0
  obtain ⟨τ, hτ⟩ : ∃ τ : Site4D Nf → ℝ, τ = cellTreePotential4D hNf r0 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : Link4D Nf → ℝ, r = extendTreeZero (projectNonTreeGauge4D hNf r0) :=
    ⟨_, rfl⟩
  rw [← hr, ← hτ] at hext
  rw [← hr] at hcurl
  rw [← hτ] at hroot
  -- the field in the new gauge is the lift plus the remainder
  have hfield : A + latticeGrad4D (fun y ↦ φt y - τ y) = Tv + r := by
    rw [hext, hr0]
    funext e
    simp only [Pi.add_apply, Pi.sub_apply, latticeGrad4D]
    ring
  -- its stapled average
  have hfun : (fun x : Site4D Nc ↦
      φt (dblSite4D (Nf := Nf) x) - τ (dblSite4D (Nf := Nf) x)) = φc := by
    funext x
    rw [hφt_dbl, hroot, sub_zero]
  have hst : stapAvg (Nc := Nc) (A + latticeGrad4D (fun y ↦ φt y - τ y)) = v := by
    rw [stapAvg_add, stapAvg_latticeGrad hNf, hv]
    exact congrArg (fun g : Site4D Nc → ℝ ↦ stapAvg (Nc := Nc) A + latticeGrad4D g) hfun
  -- the remainder: its stapled average, its tree gauge, its curls
  have hr_eq : r = A + latticeGrad4D (fun y ↦ φt y - τ y) - Tv := by
    rw [hfield, add_sub_cancel_left]
  have hstr : stapAvg (Nc := Nc) r = v - stapAvg (Nc := Nc) Tv := by
    rw [hr_eq, stapAvg_sub, hst]
  have htr : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), r e = 0 := fun e he ↦ by
    rw [hr]
    exact extendTreeZero_mem_tree _ he
  have hcr : ∀ q : Plaquette4D Nf, linPlaqCurl r q = linPlaqCurl A q - linPlaqCurl Tv q :=
    fun q ↦ by
      rw [congrFun hcurl q, hr0, linPlaqCurl_sub_fields, linPlaqCurl_add_grad_msfc]
  have hcorner := (linStapledAvg_trilinearHalfLinkLift4D_sub_sq_le_curl hNf v).1
  refine ⟨fun y ↦ φt y - τ y, fun x ↦ ?_, ?_, ?_⟩
  · change φt (dblSite4D (Nf := Nf) x) - τ (dblSite4D (Nf := Nf) x) = φc x
    rw [hφt_dbl, hroot, sub_zero]
  · rw [← hv]
    exact hst
  · intro x ξ μ θ hθ
    rw [← hv, ← hTv, hfield]
    -- the stapled average of the remainder against the curls of the lift
    have hc : linLongTwoStep Tv (dblSite4D (Nf := Nf) x) μ = v (x, μ) := by
      rw [hTv]
      exact hcorner (x, μ)
    have h8 := norm_linStapledAvg_sub_corner_le hNf Tv x μ
    have hS0 : (0 : ℝ) ≤ ∑ q ∈ blockPlaqFinset hNf x, ‖linPlaqCurl Tv q‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have e1 : stapAvg (Nc := Nc) r (x, μ) =
        -(linStapledAvg (Nc := Nc) Tv (x, μ) -
          linLongTwoStep Tv (dblSite4D (Nf := Nf) x) μ) := by
      rw [hstr, hc]
      change v (x, μ) - linStapledAvg (Nc := Nc) Tv (x, μ) =
        -(linStapledAvg (Nc := Nc) Tv (x, μ) - v (x, μ))
      ring
    have hs2 : stapAvg (Nc := Nc) r (x, μ) ^ 2 ≤ 64 * blockCurlSq hNf Tv x := by
      rw [e1, neg_sq, ← sq_abs, ← Real.norm_eq_abs, blockCurlSq_eq_norm]
      calc ‖linStapledAvg (Nc := Nc) Tv (x, μ) -
              linLongTwoStep Tv (dblSite4D (Nf := Nf) x) μ‖ ^ 2
          ≤ (8 * Real.sqrt (∑ q ∈ blockPlaqFinset hNf x, ‖linPlaqCurl Tv q‖ ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h8 2
        _ = 64 * ∑ q ∈ blockPlaqFinset hNf x, ‖linPlaqCurl Tv q‖ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hS0]
            norm_num
    -- the link of the remainder against its stapled average and the curls of its block
    have hlink := norm_sq_block_link_le hNf htr x ξ μ
    have hcs : ∑ q ∈ blockPlaqFinset hNf x, ‖linPlaqCurl r q‖ ^ 2 ≤
        2 * blockCurlSq hNf A x + 2 * blockCurlSq hNf Tv x := by
      unfold blockCurlSq
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, hcr]
      nlinarith [sq_nonneg (linPlaqCurl A q + linPlaqCurl Tv q)]
    have h1 : ‖r (blockSite4D (Nf := Nf) x ξ, μ)‖ ^ 2 =
        r (blockSite4D (Nf := Nf) x ξ, μ) ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
    have h2 : ‖linStapledAvg (Nc := Nc) r (x, μ)‖ ^ 2 = stapAvg (Nc := Nc) r (x, μ) ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
      rfl
    rw [h1, h2] at hlink
    have hr2 : r (blockSite4D (Nf := Nf) x ξ, μ) ^ 2 ≤
        1444 * blockCurlSq hNf A x + 1572 * blockCurlSq hNf Tv x := by
      linarith [hlink, hs2, hcs]
    have hpos : (0 : ℝ) ≤ 1 + 1 / θ := by positivity
    have hpar := add_sq_le_par (Tv (blockSite4D (Nf := Nf) x ξ, μ))
      (r (blockSite4D (Nf := Nf) x ξ, μ)) hθ
    have hmul := mul_le_mul_of_nonneg_left hr2 hpos
    change (Tv (blockSite4D (Nf := Nf) x ξ, μ) + r (blockSite4D (Nf := Nf) x ξ, μ)) ^ 2 ≤ _
    linarith [hpar, hmul]

end

end Aperanton.GaugeAgainstTheLiftOfTheStapledAverage4D
