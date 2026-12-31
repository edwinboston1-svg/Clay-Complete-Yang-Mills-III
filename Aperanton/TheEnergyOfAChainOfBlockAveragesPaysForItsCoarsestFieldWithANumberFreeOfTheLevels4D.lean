/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.BlockStepsWithAnyAverageOverWeightedPathsOfLinksAndTheirFreeEnergies4D
import Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
import Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
import Aperanton.SecondVariationAtACoarseLinkOfTheDeficitsOfThePlaquettesFarFromTheLink4D

/-!
# The energy of a chain of block averages pays for its coarsest field, free of the number of levels

Namespace `Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D`.

## What it binds

`ρ`: a representation of the group `G` by unitary elements of a normed real algebra `M`
(`UnitaryHom`), and `offOne ρ g = ‖ρ g - 1‖`. `N 0, N 1, …`: boxes of four dimensions with `N (j +
1) = 2 N j`; `W j`: a field of links on `N j`, with values in `G`. `squareHol U x μ ν n`: the
product of the links round the square of the side `n` at the corner `x`; for `n = 1` it is the
plaquette. `FramedAverage`: finitely many terms with weights, each with an offset of the block and
a FRAME at every coarse site; the path of a coarse link in a term is the frame at its first end,
the two fine links along the axis at the offset, and the inverse of the frame at its last end; each
of the sixteen offsets has the weight `1 / 16` in all, and the frames may read the fine field in
any way. `A.mean ρ U ℓ`: the mean of `ρ` of these products. Two of them: `cornerAverage`, the paths
of the stapled average at ALL SIXTEEN offsets and the twenty-four orders of the axes, one weight;
and `detourAverage`, the same at the fifteen offsets other than zero, and at the offset zero the
two links between two closed detours round one plaquette, over the sixteen ordered pairs of axes.

## What it proves

1. PRODUCTS OF MEANS (`norm_mean_prod_sub_le`): for contractions `h t i` with means `m i` and
   `‖h t i - m i‖ ≤ δ i`, the mean of the product and the product of the means differ by at most the
   square of the sum of the `δ i`.
2. ONE CLOSED LOOP THROUGH ONE STEP (`FramedAverage.loopStep`). For any coarse field `V` and fine
   field `U` with `‖ρ (V ℓ) - A.mean ρ U ℓ‖ ≤ m ℓ + δ ℓ ^ 2`, `δ ℓ` a bound of the distance of the
   paths from their mean: the square of the side `n` of `V` costs at most the mean over the sixteen
   offsets of the squares of the side `2 n` of `U`, plus the sum of `m` over its rim, plus twice
   the square of the sum of `δ` over its rim. The frames cancel at the corners, since one term
   serves all links. For the two averages the distance is at most twice the plaquettes near the
   link (`cornerAverage_near`, `detourAverage_near`, `FramedAverage.norm_path_sub_mean_le`).
3. THE LAW OF THE AREA (`offOne_squareHol_double`): a square costs at most its four quarters.
4. THE CHAIN (`sum_cells_le`, `chain_plaquettes_le`, `chain_energy_le`). For EVERY number `T` of
   levels, every box, all fields `W 0, …, W T` and every averages `A j` of this kind whose paths are
   near the two links at the doubled site, with no field near the unit and no step small:

       Σ_P ‖ρ (W 0 (P)) - 1‖² ≤ 2 ^ 66 · 13 ^ 4 · (1 + ‖1‖²) ·
         (Σ_p ‖ρ (W T (p)) - 1‖² + (1 / 2) Σ_(j < T) Σ_ℓ ‖ρ (W j ℓ) - (A j).mean ρ (W (j + 1)) ℓ‖²),

   `P` the plaquettes of the coarsest box, `p` those of the finest. The first two forms ask of the
   steps only the two statements of `ChainSteps`: the loop inequality of 2 with numbers `m`, `δ`,
   and that `Σ δ²` over a cone is at most `4096` times the plaquettes of the next level in it; `Σ
   m²` stands on the right, and a term of second order in the plaquettes, as a normalised average
   has against the plain mean, is free (`chainSteps_of_framed`).

## The proof

Read a plaquette of the level `j` as a square of the side `2 ^ k` at the level `j + k`. The root of
the mean square of the squares of the side `2 ^ k` over a set of sites passes one level up with the
factor one and two errors (`level_step`): the noise of the level, a sum over the rim of the length
`4 · 2 ^ k` against the area `4 ^ k`, so with the factor `2 ^ (-k)`; and the square of the spread,
with the factor `(3 / 4) ^ k` and the energy of the next level. Both sum up. At the finest level the
squares are paid by their plaquettes, by the area. If the energy above one plaquette is at most
`2 ^ (-60)`, the bound passes down from the finest level by induction (`plaqs_le`); if it is larger,
the plaquette is at most `2 ‖1‖` and is paid by that (`cells_le`). All sums above the plaquette at
the site `P` run over the sites of the level `j` within `6 · 2 ^ j - 5 · 2 ^ k - 1` of the corner
above `P` (`cone`), and a site of any level lies in the sets of at most `13 ^ 4` sites `P`
(`sum_cones_le`).

## The row

Root 2486 has the same shape for the QUADRATIC form: the form of an iterated block average is at
least one multiple of the curl form at every depth, for fields with values in a Euclidean space.
Here the values lie in the group, no chart is used and no size of a field is asked; a field with
every plaquette at the far end of the group is admitted at every level.

## The constants at the values the hypotheses force

For SU(2) with the norm of the trace `‖1‖² = 2`: the number is about `6 · 10 ^ 24`. AGAINST THE
QUANTITY IT STANDS BESIDE: it multiplies the energy of a chain with the finest coupling and the
sharpnesses of its steps, both of the order of the stiffness of a level, so the coarsest field pays
at least a fixed part of that stiffness for each rough plaquette. For linear fields the least number
is `16` to `18.5` (computed by hand, not in this module). THE WEIGHT `1 / 16` OF EVERY OFFSET is
used at every level: an average whose largest offset has the weight `w` gives the factor `16 w` for
one level in the same proof, above one for every other law of the offsets.

## The controls

`T = 0`: both sides hold the same sum. Fields that are gauge transforms of the unit at every level,
the coarse gauge change read at the corners: both sides are zero. The forged claim leaves the energy
of the finest field out: at `T = 0` it says that every field is flat.

## The field it works towards

The cleaning bound of the weight of a level with constants free of the level (`CleanedWeightLe`,
root 2860), and through it the clause on the moments of the annulus mean, the first of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of the end theorem of SU(2) (root
2769): it is the energy that a rough field of a level pays, at every depth.

## The names it supplies

`TwoSided`; `twoSided_prod`; `twoSided_map`; `norm_prod_sub_prod_le`; `twoSided_mean`;
`norm_mean_prod_sub_le`; `offOne`; `offOne_nonneg`; `twoSided_hom`; `offOne_mul_le`;
`norm_hom_sub_le`; `offOne_conj_le`; `offOne_inv`; `norm_hom_sub_mul_le`; `offOne_le`; `along`;
`along_zero`; `along_along`; `along_comm`; `along_one`; `along_succ`; `along_injective`;
`along_injOn`; `shift_injective`; `shift_shift_comm`; `lineHol`; `lineHol_zero`; `lineHol_succ`;
`lineHol_one`; `lineHol_add`; `lineHol_gauge`; `squareHol`; `squareHol_one`; `squareHol_gauge`;
`squareHol_double`; `offOne_squareHol_double`; `twoStep`; `blockSite4D_along`; `lineHol_twoStep`;
`squareHol_twoStep`; `FramedAverage`; `FramedAverage.path`; `FramedAverage.mean`;
`FramedAverage.wt_sum`; `FramedAverage.offOne_squareHol_path`; `signed`; `rim`; `prod_rim`;
`prod_rim_hom`; `rimSum`; `list_range_sum`; `sum_rim`; `rimSum_nonneg`; `rimSum_add`;
`rimSum_sq_le`; `LoopStep`; `FramedAverage.norm_signed_sub_le`; `FramedAverage.loopStep`; `cell`;
`cell_nonneg`; `pairCost`; `pairCost_nonneg`; `nearCost`; `nearCost_nonneg`; `endCost`;
`endCost_nonneg`; `spread`; `spread_nonneg`; `FramedAverage.Near`;
`FramedAverage.norm_path_sub_mean_le`; `norm_step_sub_le`; `exists_offset`; `norm_stapled_sub_le`;
`card_corner`; `sum_corner`; `sum_corner_fst`; `cornerAverage`; `cornerAverage_path`; `detourWt`;
`detourOff`; `detourWt_nonneg`; `sum_detour`; `detourAverage`; `cornerAverage_near`;
`detourAverage_near`; `sum_injOn_le`; `RimIn`; `linkSum`; `linkSum_nonneg`; `sum_axis_le`;
`sum_rimSum_le`; `rimSum_le_linkSum`; `four_sq_le`; `sq_rimSum_le`; `sum_block_le`;
`mean_sq_add_le`; `sqrt_mean_le_of_three`; `num_noise`; `num_spread`; `sum_half_le`;
`sum_three_quarters_le`; `dist_along_le`; `cornerAt`; `cellAt`; `cellAt_dist`; `two_pow_le`;
`cone`; `wide`; `block_mem_cone`; `rimIn_wide`; `block_mem_cone_zero`; `dbl_mem_cone_zero`;
`quarter_mem_cone`; `sum_cones_le`; `plaqs`; `noise`; `squares`; `level`; `plaqs_nonneg`;
`noise_nonneg`; `squares_nonneg`; `level_sq`; `sum_axes_eq`; `sq_sum_sum_le`;
`linkSum_nearCost_le`; `linkSum_endCost_le`; `linkSum_spread_le`; `ChainSteps`; `squares_zero_le`;
`level_step`; `level_chain`; `squares_succ_le`; `level_le`; `plaqs_le`; `cells_le`;
`sum_cells_le`; `sum_cells_eq`; `chain_plaquettes_le`; `chainSteps_of_framed`; `chain_energy_le`;
`chain_energy_le_corner`; `chain_energy_le_detour`.

## The domain of the statements

Every group with a topology and a unitary representation in a normed real algebra with an involution
(`UnitaryHom`), every box with at least one site on each side at the coarsest level, every number of
levels, every field. Every statement is one about finite lattices.
-/

set_option autoImplicit false

namespace Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D

open Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D (dblSite4D)
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
  (siteInfDist siteInfDist_self siteInfDist_symm siteInfDist_triangle
    siteInfDist_shiftSite4D_le_one)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
  (fineBlock4D fineBlock4D_blockSite4D)
open Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
  (fineBlock4D_dblSite4D)
open Aperanton.HalfDifferenceOfTheMeansOfThePathsOfACoarseLinkAgainstItsLinearForm4D
  (fineBlock4D_stepSites stepSite1 stepSite2 stepSite3)
open Aperanton.TopStepOfThePlaquetteCellFieldInMomentsOfItsAnnulusMeanForEveryGroup4D
  (siteInfDist_le_two_mul_fineBlock4D_add_one)
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
  (siteInfDist_fineBlock4D_le_half_add_one)
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
  (condStepSite_shift2)
open Aperanton.SecondVariationAtACoarseLinkOfTheDeficitsOfThePlaquettesFarFromTheLink4D
  (card_ball_siteInfDist_le)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  (UnitaryHom)
open private shiftSite4D_eq_add_single condStepSite_four_eq_add_fineOffset
  shiftSite4D_shiftSite4D_dblSite4D shiftSite4D_shiftSite4D_blockSite4D
  from Aperanton.CovariantStapledBlockGauge4D

noncomputable section

/-! ### 1. Products and means of contractions -/

section Ring

variable {M : Type*} [NormedRing M]

/-- **(1) `TwoSided`.** An element that raises no norm when it multiplies, from either side. -/
def TwoSided (a : M) : Prop := (∀ x : M, ‖a * x‖ ≤ ‖x‖) ∧ ∀ x : M, ‖x * a‖ ≤ ‖x‖

theorem twoSided_prod {l : List M} (h : ∀ a ∈ l, TwoSided a) : TwoSided l.prod := by
  induction l with
  | nil =>
    refine ⟨fun x ↦ le_of_eq ?_, fun x ↦ le_of_eq ?_⟩
    · rw [List.prod_nil, one_mul]
    · rw [List.prod_nil, mul_one]
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hl := ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
    rw [List.prod_cons]
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [mul_assoc]
      exact (ha.1 _).trans (hl.1 x)
    · rw [← mul_assoc]
      exact (hl.2 _).trans (ha.2 x)

theorem twoSided_map {ι : Type*} {a : ι → M} (h : ∀ i, TwoSided (a i)) (l : List ι) :
    TwoSided (l.map a).prod :=
  twoSided_prod fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact h i

/-- Two products of contractions are as near as their factors together. -/
theorem norm_prod_sub_prod_le {ι : Type*} {a b : ι → M} (ha : ∀ i, TwoSided (a i))
    (hb : ∀ i, TwoSided (b i)) (l : List ι) :
    ‖(l.map a).prod - (l.map b).prod‖ ≤ (l.map fun i ↦ ‖a i - b i‖).sum := by
  induction l with
  | nil =>
    rw [List.map_nil, List.map_nil, sub_self, norm_zero]
    exact le_rfl
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      List.sum_cons]
    have e : a i * (l.map a).prod - b i * (l.map b).prod =
        (a i - b i) * (l.map a).prod + b i * ((l.map a).prod - (l.map b).prod) := by
      rw [sub_mul, mul_sub]
      abel
    rw [e]
    exact (norm_add_le _ _).trans
      (add_le_add ((twoSided_map ha l).2 _) (((hb i).1 _).trans ih))

variable [NormedAlgebra ℝ M] {Ω : Type*} {s : Finset Ω} {w : Ω → ℝ}

theorem twoSided_mean (hw : ∀ t ∈ s, 0 ≤ w t) (hw1 : ∑ t ∈ s, w t = 1) {h : Ω → M}
    (hh : ∀ t, TwoSided (h t)) : TwoSided (∑ t ∈ s, w t • h t) := by
  have k : ∀ x : M, ∑ t ∈ s, w t * ‖x‖ = ‖x‖ := fun x ↦ by rw [← Finset.sum_mul, hw1, one_mul]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun t ht ↦ ?_).trans (k x).le)
    rw [smul_mul_assoc, norm_smul, Real.norm_of_nonneg (hw t ht)]
    exact mul_le_mul_of_nonneg_left ((hh t).1 x) (hw t ht)
  · rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun t ht ↦ ?_).trans (k x).le)
    rw [mul_smul_comm, norm_smul, Real.norm_of_nonneg (hw t ht)]
    exact mul_le_mul_of_nonneg_left ((hh t).2 x) (hw t ht)

/-- **(1) `norm_mean_prod_sub_le`.** THE MEAN OF A PRODUCT AGAINST THE PRODUCT OF THE MEANS: if one
random term `t` serves all the factors `h t i` and each is within `δ i` of its mean `m i`, the mean
of the product is within `(Σ δ) ^ 2` of the product of the means. The terms of the first order
cancel. -/
theorem norm_mean_prod_sub_le {ι : Type*} (hw : ∀ t ∈ s, 0 ≤ w t) (hw1 : ∑ t ∈ s, w t = 1)
    {h : Ω → ι → M} {m : ι → M} {δ : ι → ℝ} (hh : ∀ t i, TwoSided (h t i))
    (hm : ∀ i, m i = ∑ t ∈ s, w t • h t i) (hδ : ∀ t ∈ s, ∀ i, ‖h t i - m i‖ ≤ δ i)
    (hδ0 : ∀ i, 0 ≤ δ i) (l : List ι) :
    ‖∑ t ∈ s, w t • (l.map (h t)).prod - (l.map m).prod‖ ≤ (l.map δ).sum ^ 2 := by
  have hm2 : ∀ i, TwoSided (m i) := fun i ↦ by
    rw [hm i]
    exact twoSided_mean hw hw1 fun t ↦ hh t i
  induction l with
  | nil =>
    have e : ∑ t ∈ s, w t • (([] : List ι).map (h t)).prod = (1 : M) := by
      change ∑ t ∈ s, w t • (1 : M) = 1
      rw [← Finset.sum_smul, hw1, one_smul]
    have e2 : (([] : List ι).map m).prod = (1 : M) := rfl
    rw [e, e2, sub_self, norm_zero]
    exact sq_nonneg _
  | cons i l ih =>
    obtain ⟨D, hD⟩ : ∃ D, (l.map δ).sum = D := ⟨_, rfl⟩
    rw [hD] at ih
    have hD0 : 0 ≤ D := by
      rw [← hD]
      refine List.sum_nonneg fun x hx ↦ ?_
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      exact hδ0 j
    have hR : ∀ t ∈ s, ‖(l.map (h t)).prod - (l.map m).prod‖ ≤ D := fun t ht ↦ by
      rw [← hD]
      exact (norm_prod_sub_prod_le (hh t) hm2 l).trans (List.sum_le_sum fun j _ ↦ hδ t ht j)
    have e : ∑ t ∈ s, w t • ((i :: l).map (h t)).prod - ((i :: l).map m).prod =
        ∑ t ∈ s, w t • ((h t i - m i) * ((l.map (h t)).prod - (l.map m).prod)) +
          m i * (∑ t ∈ s, w t • (l.map (h t)).prod - (l.map m).prod) := by
      have e1 : ∀ t ∈ s, w t • ((h t i - m i) * ((l.map (h t)).prod - (l.map m).prod)) =
          w t • ((i :: l).map (h t)).prod - (w t • h t i) * (l.map m).prod -
            m i * (w t • (l.map (h t)).prod) + w t • (m i * (l.map m).prod) := fun t _ ↦ by
        rw [List.map_cons, List.prod_cons, sub_mul, mul_sub, mul_sub, smul_sub, smul_sub,
          smul_sub, smul_mul_assoc, mul_smul_comm]
        abel
      rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.sum_mul, ← hm i, ← Finset.mul_sum, ← Finset.sum_smul,
        hw1, one_smul, mul_sub, List.map_cons, List.prod_cons]
      abel
    have h1 : ‖∑ t ∈ s, w t • ((h t i - m i) * ((l.map (h t)).prod - (l.map m).prod))‖ ≤
        δ i * D := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ t ∈ s, ‖w t • ((h t i - m i) * ((l.map (h t)).prod - (l.map m).prod))‖
          ≤ ∑ t ∈ s, w t * (δ i * D) := Finset.sum_le_sum fun t ht ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hw t ht)]
            refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (hw t ht)
            exact mul_le_mul (hδ t ht i) (hR t ht) (norm_nonneg _) (hδ0 i)
        _ = δ i * D := by rw [← Finset.sum_mul, hw1, one_mul]
    have h2 := ((hm2 i).1 _).trans ih
    have h3 := mul_nonneg (hδ0 i) hD0
    rw [e, List.map_cons, List.sum_cons, hD]
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    nlinarith [sq_nonneg (δ i)]

end Ring

/-! ### 2. The distance of a group element from the unit, and the squares of a lattice -/

section Unit

variable {G : Type*} [Group G] [TopologicalSpace G] {M : Type*} [NormedRing M] [StarRing M]

/-- **(2) `offOne`.** The distance of a group element from the unit, read in the algebra. -/
def offOne {G : Type*} [Group G] {M : Type*} [NormedRing M] (ρ : G →* M) (g : G) : ℝ :=
  ‖ρ g - 1‖

omit [TopologicalSpace G] [StarRing M] in
theorem offOne_nonneg (ρ : G →* M) (g : G) : 0 ≤ offOne ρ g := norm_nonneg _

variable [NormedStarGroup M] {ρ : G →* M}

theorem twoSided_hom (hρ : UnitaryHom ρ) (g : G) : TwoSided (ρ g) := by
  refine ⟨hρ.contr g, fun x ↦ ?_⟩
  have h := hρ.contr g⁻¹ (star x)
  rwa [hρ.inv, ← star_mul, norm_star, norm_star] at h

theorem offOne_mul_le (hρ : UnitaryHom ρ) (g h : G) :
    offOne ρ (g * h) ≤ offOne ρ g + offOne ρ h := by
  have e : ρ (g * h) - 1 = (ρ g - 1) * ρ h + (ρ h - 1) := by
    rw [map_mul, sub_mul, one_mul]
    abel
  unfold offOne
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add ((twoSided_hom hρ h).2 _) le_rfl)

theorem norm_hom_sub_le (hρ : UnitaryHom ρ) (g h : G) : ‖ρ g - ρ h‖ ≤ offOne ρ (g * h⁻¹) := by
  have e : ρ g - ρ h = (ρ (g * h⁻¹) - 1) * ρ h := by
    rw [sub_mul, one_mul, ← map_mul, inv_mul_cancel_right]
  rw [e]
  exact (twoSided_hom hρ h).2 _

theorem offOne_conj_le (hρ : UnitaryHom ρ) (k g : G) :
    offOne ρ (k * g * k⁻¹) ≤ offOne ρ g := by
  have e : ρ (k * g * k⁻¹) - 1 = ρ k * (ρ g - 1) * ρ k⁻¹ := by
    rw [mul_sub, mul_one, sub_mul, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one]
  unfold offOne
  rw [e]
  exact ((twoSided_hom hρ k⁻¹).2 _).trans ((twoSided_hom hρ k).1 _)

theorem offOne_inv (hρ : UnitaryHom ρ) (g : G) : offOne ρ g⁻¹ = offOne ρ g := by
  unfold offOne
  rw [hρ.inv, ← norm_star (ρ g - 1), star_sub, star_one]

theorem norm_hom_sub_mul_le (hρ : UnitaryHom ρ) (a b g h : G) :
    ‖ρ (a * g * b) - ρ (a * h * b)‖ ≤ ‖ρ g - ρ h‖ := by
  have e : ρ (a * g * b) - ρ (a * h * b) = ρ a * (ρ g - ρ h) * ρ b := by
    simp only [map_mul, mul_sub, sub_mul]
  rw [e]
  exact ((twoSided_hom hρ b).2 _).trans ((twoSided_hom hρ a).1 _)

omit [NormedStarGroup M] in
/-- A group element is at most `2 ‖1‖` from the unit. -/
theorem offOne_le (hρ : UnitaryHom ρ) (g : G) : offOne ρ g ≤ 2 * ‖(1 : M)‖ := by
  have h1 := hρ.contr g 1
  rw [mul_one] at h1
  have h2 := norm_sub_le (ρ g) 1
  unfold offOne
  linarith

end Unit

section Squares

variable {N : Fin 4 → ℕ} {G : Type*} [Group G]

/-- The site `n` steps from `x` along the axis `μ`. -/
def along (x : Site4D N) (μ : Fin 4) (n : ℕ) : Site4D N := x + Pi.single μ (n : ZMod (N μ))

theorem along_zero (x : Site4D N) (μ : Fin 4) : along x μ 0 = x := by
  unfold along
  rw [Nat.cast_zero, Pi.single_zero, add_zero]

theorem along_along (x : Site4D N) (μ : Fin 4) (m n : ℕ) :
    along (along x μ m) μ n = along x μ (m + n) := by
  unfold along
  rw [add_assoc, ← Pi.single_add, Nat.cast_add]

theorem along_comm (x : Site4D N) (μ ν : Fin 4) (m n : ℕ) :
    along (along x μ m) ν n = along (along x ν n) μ m := by
  unfold along
  exact add_right_comm _ _ _

theorem along_one (x : Site4D N) (μ : Fin 4) : along x μ 1 = shiftSite4D x μ := by
  unfold along
  rw [Nat.cast_one]
  exact (shiftSite4D_eq_add_single x μ).symm

theorem along_succ (x : Site4D N) (μ : Fin 4) (n : ℕ) :
    along x μ (n + 1) = shiftSite4D (along x μ n) μ := by
  rw [← along_one, along_along]

theorem along_injective (μ : Fin 4) (n : ℕ) :
    Function.Injective fun x : Site4D N ↦ along x μ n := fun x y h ↦ by
  have h1 : x + Pi.single μ (n : ZMod (N μ)) = y + Pi.single μ (n : ZMod (N μ)) := h
  exact add_right_cancel h1

theorem along_injOn (x : Site4D N) (μ : Fin 4) {n : ℕ} (hn : n ≤ N μ) :
    Set.InjOn (fun i : ℕ ↦ along x μ i) ↑(Finset.range n) := by
  intro i hi j hj hij
  have h1 : x + Pi.single μ (i : ZMod (N μ)) = x + Pi.single μ (j : ZMod (N μ)) := hij
  have h2 := congrFun (add_left_cancel h1) μ
  rw [Pi.single_eq_same, Pi.single_eq_same] at h2
  have h3 := (ZMod.natCast_eq_natCast_iff' i j (N μ)).mp h2
  rwa [Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_coe.mp hi)) hn),
    Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_coe.mp hj)) hn)] at h3

theorem shift_injective (μ : Fin 4) : Function.Injective fun x : Site4D N ↦ shiftSite4D x μ :=
  fun x y h ↦ along_injective μ 1 (by
    change along x μ 1 = along y μ 1
    rw [along_one, along_one]
    exact h)

/-- Two steps along two axes may be taken in either order. -/
theorem shift_shift_comm (x : Site4D N) (μ ν : Fin 4) :
    shiftSite4D (shiftSite4D x μ) ν = shiftSite4D (shiftSite4D x ν) μ := by
  rw [← along_one, ← along_one x μ, along_comm, along_one, along_one]

/-- The product of a field along `n` links of the axis `μ` from `x`. -/
def lineHol (U : Link4D N → G) (x : Site4D N) (μ : Fin 4) (n : ℕ) : G :=
  ((List.range n).map fun i ↦ U (along x μ i, μ)).prod

theorem lineHol_zero (U : Link4D N → G) (x : Site4D N) (μ : Fin 4) : lineHol U x μ 0 = 1 := rfl

theorem lineHol_succ (U : Link4D N → G) (x : Site4D N) (μ : Fin 4) (n : ℕ) :
    lineHol U x μ (n + 1) = lineHol U x μ n * U (along x μ n, μ) :=
  List.prod_range_succ (fun i ↦ U (along x μ i, μ)) n

theorem lineHol_one (U : Link4D N → G) (x : Site4D N) (μ : Fin 4) :
    lineHol U x μ 1 = U (x, μ) := by
  have h := lineHol_succ U x μ 0
  rwa [along_zero, lineHol_zero, one_mul] at h

theorem lineHol_add (U : Link4D N → G) (x : Site4D N) (μ : Fin 4) (m n : ℕ) :
    lineHol U x μ (m + n) = lineHol U x μ m * lineHol U (along x μ m) μ n := by
  induction n with
  | zero =>
    rw [lineHol_zero, mul_one]
    rfl
  | succ n ih => rw [← add_assoc, lineHol_succ, ih, lineHol_succ, along_along, mul_assoc]

theorem lineHol_gauge (g : Site4D N → G) (U : Link4D N → G) (x : Site4D N) (μ : Fin 4) (n : ℕ) :
    lineHol (gaugeTransform4D g U) x μ n = g x * lineHol U x μ n * (g (along x μ n))⁻¹ := by
  induction n with
  | zero => rw [along_zero, lineHol_zero, lineHol_zero, mul_one, mul_inv_cancel]
  | succ n ih =>
    rw [lineHol_succ, ih, lineHol_succ, along_succ]
    change g x * lineHol U x μ n * (g (along x μ n))⁻¹ *
      (g (along x μ n) * U (along x μ n, μ) * (g (shiftSite4D (along x μ n) μ))⁻¹) = _
    group

/-- **(2) `squareHol`.** THE PRODUCT OF A FIELD ROUND THE SQUARE of side `n` with the corner `x` in
the plane of the axes `μ` and `ν`. -/
def squareHol (U : Link4D N → G) (x : Site4D N) (μ ν : Fin 4) (n : ℕ) : G :=
  lineHol U x μ n * lineHol U (along x μ n) ν n * (lineHol U (along x ν n) μ n)⁻¹ *
    (lineHol U x ν n)⁻¹

theorem squareHol_one (U : Link4D N → G) (x : Site4D N) (μ ν : Fin 4) :
    squareHol U x μ ν 1 =
      U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹ * (U (x, ν))⁻¹ := by
  unfold squareHol
  rw [lineHol_one, lineHol_one, lineHol_one, lineHol_one, along_one, along_one]

theorem squareHol_gauge (g : Site4D N → G) (U : Link4D N → G) (x : Site4D N) (μ ν : Fin 4)
    (n : ℕ) : squareHol (gaugeTransform4D g U) x μ ν n = g x * squareHol U x μ ν n * (g x)⁻¹ := by
  unfold squareHol
  rw [lineHol_gauge, lineHol_gauge, lineHol_gauge, lineHol_gauge, along_comm x ν μ n n]
  group

/-- **(2) `squareHol_double`.** The product round a square of the side `2 n` is a product of
conjugates of the products round its four quarters. -/
theorem squareHol_double (U : Link4D N → G) (x : Site4D N) (μ ν : Fin 4) (n : ℕ) :
    ∃ a b c : G, squareHol U x μ ν (n + n) =
      a * squareHol U (along x μ n) μ ν n * a⁻¹ *
        (b * squareHol U (along (along x μ n) ν n) μ ν n * b⁻¹) *
          (c * squareHol U (along x ν n) μ ν n * c⁻¹) * squareHol U x μ ν n := by
  refine ⟨lineHol U x μ n, lineHol U x μ n * lineHol U (along x μ n) ν n,
    lineHol U x μ n * lineHol U (along x μ n) ν n * (lineHol U (along x ν n) μ n)⁻¹, ?_⟩
  have k : ∀ (y : Site4D N) (i j : ℕ), along (along y ν i) μ j = along (along y μ j) ν i :=
    fun y i j ↦ along_comm y ν μ i j
  unfold squareHol
  rw [lineHol_add U x μ n n, lineHol_add U (along x μ (n + n)) ν n n,
    lineHol_add U (along x ν (n + n)) μ n n, lineHol_add U x ν n n]
  simp only [k, along_along]
  group

end Squares

section SquareNorms

variable {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {M : Type*} [NormedRing M]
  [StarRing M] [NormedStarGroup M] {ρ : G →* M}

theorem offOne_squareHol_double (hρ : UnitaryHom ρ) (U : Link4D N → G) (x : Site4D N)
    (μ ν : Fin 4) (n : ℕ) : offOne ρ (squareHol U x μ ν (n + n)) ≤
      offOne ρ (squareHol U x μ ν n) + offOne ρ (squareHol U (along x μ n) μ ν n) +
        offOne ρ (squareHol U (along x ν n) μ ν n) +
          offOne ρ (squareHol U (along (along x μ n) ν n) μ ν n) := by
  obtain ⟨a, b, c, e⟩ := squareHol_double U x μ ν n
  have k1 := offOne_conj_le hρ a (squareHol U (along x μ n) μ ν n)
  have k2 := offOne_conj_le hρ b (squareHol U (along (along x μ n) ν n) μ ν n)
  have k3 := offOne_conj_le hρ c (squareHol U (along x ν n) μ ν n)
  have k4 := offOne_mul_le hρ (a * squareHol U (along x μ n) μ ν n * a⁻¹ *
    (b * squareHol U (along (along x μ n) ν n) μ ν n * b⁻¹) *
      (c * squareHol U (along x ν n) μ ν n * c⁻¹)) (squareHol U x μ ν n)
  have k5 := offOne_mul_le hρ (a * squareHol U (along x μ n) μ ν n * a⁻¹ *
    (b * squareHol U (along (along x μ n) ν n) μ ν n * b⁻¹))
      (c * squareHol U (along x ν n) μ ν n * c⁻¹)
  have k6 := offOne_mul_le hρ (a * squareHol U (along x μ n) μ ν n * a⁻¹)
    (b * squareHol U (along (along x μ n) ν n) μ ν n * b⁻¹)
  rw [e]
  linarith

end SquareNorms

/-! ### 3. Averages over paths with one frame for all links, and a square through one step -/

section TwoStep

variable {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]

/-- The two links of each axis at the offset `η`, as a field of the coarse links. -/
def twoStep (U : Link4D Nf → G) (η : Fin 4 → Bool) : Link4D Nc → G :=
  fun ℓ ↦ longTwoStep U (blockSite4D ℓ.1 η) ℓ.2

theorem blockSite4D_along (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nc)
    (η : Fin 4 → Bool) (μ : Fin 4) (n : ℕ) :
    blockSite4D (Nf := Nf) (along x μ n) η = along (blockSite4D x η) μ (n + n) := by
  induction n with
  | zero =>
    rw [along_zero]
    exact (along_zero _ _).symm
  | succ n ih =>
    have e : n + 1 + (n + 1) = n + n + 1 + 1 := by omega
    rw [along_succ, ← shiftSite4D_shiftSite4D_blockSite4D hNf, ih, e, along_succ, along_succ]

theorem lineHol_twoStep (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U : Link4D Nf → G)
    (η : Fin 4 → Bool) (x : Site4D Nc) (μ : Fin 4) (n : ℕ) :
    lineHol (twoStep U η) x μ n = lineHol U (blockSite4D x η) μ (n + n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : n + 1 + (n + 1) = n + n + 1 + 1 := by omega
    rw [lineHol_succ, ih, e, lineHol_succ, lineHol_succ, along_succ, mul_assoc]
    change lineHol U (blockSite4D x η) μ (n + n) *
      longTwoStep U (blockSite4D (along x μ n) η) μ = _
    rw [blockSite4D_along hNf]
    rfl

theorem squareHol_twoStep (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U : Link4D Nf → G)
    (η : Fin 4 → Bool) (x : Site4D Nc) (μ ν : Fin 4) (n : ℕ) :
    squareHol (twoStep U η) x μ ν n = squareHol U (blockSite4D x η) μ ν (n + n) := by
  unfold squareHol
  rw [lineHol_twoStep hNf, lineHol_twoStep hNf, lineHol_twoStep hNf, lineHol_twoStep hNf,
    blockSite4D_along hNf, blockSite4D_along hNf]

end TwoStep

/-- **(3) `FramedAverage`.** AN AVERAGE OVER PATHS WITH ONE FRAME FOR ALL LINKS AT A SITE: finitely
many terms with weights, each with an offset of the block and a frame at every coarse site. The path
of a coarse link in a term is the frame at its first end, the two fine links along the axis at the
offset, and the inverse of the frame at its last end. Each of the sixteen offsets has the weight
`1 / 16` in all. The frames may read the fine field in any way. -/
structure FramedAverage (G : Type*) [Group G] (Nc Nf : Fin 4 → ℕ) where
  /-- The terms. -/
  Term : Type
  /-- There are finitely many. -/
  [fin : Fintype Term]
  /-- The weight of a term. -/
  wt : Term → ℝ
  wt_nonneg : ∀ t, 0 ≤ wt t
  /-- The offset of the two links. -/
  off : Term → Fin 4 → Bool
  /-- Every offset has the weight `1 / 16`. -/
  off_law : ∀ F : (Fin 4 → Bool) → ℝ, ∑ t, wt t * F (off t) = 1 / 16 * ∑ η, F η
  /-- The frame of a coarse site: a way from the doubled site to the offset. -/
  frame : Term → (Link4D Nf → G) → Site4D Nc → G

attribute [instance] FramedAverage.fin

section Framed

variable {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}

/-- **(3) `FramedAverage.path`.** The products of the fine field along the paths of a term. -/
def FramedAverage.path (A : FramedAverage G Nc Nf) (t : A.Term) (U : Link4D Nf → G) :
    Link4D Nc → G :=
  gaugeTransform4D (A.frame t U) (twoStep U (A.off t))

/-- **(3) `FramedAverage.mean`.** The mean over the terms. -/
def FramedAverage.mean {M : Type*} [NormedRing M] [NormedAlgebra ℝ M] (A : FramedAverage G Nc Nf)
    (ρ : G →* M) (U : Link4D Nf → G) (ℓ : Link4D Nc) : M :=
  ∑ t, A.wt t • ρ (A.path t U ℓ)

theorem FramedAverage.wt_sum (A : FramedAverage G Nc Nf) : ∑ t, A.wt t = 1 := by
  have h := A.off_law fun _ ↦ 1
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul] at h
  rw [h]
  norm_num

/-- **(3) `FramedAverage.offOne_squareHol_path`.** THE FRAMES CANCEL ROUND A SQUARE: the square of
the side `n` of the products along the paths of one term is a conjugate of the square of the side
`2 n` of the fine field at the offset. -/
theorem FramedAverage.offOne_squareHol_path [∀ μ, NeZero (Nc μ)] [TopologicalSpace G] {M : Type*}
    [NormedRing M] [StarRing M] [NormedStarGroup M] {ρ : G →* M}
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (hρ : UnitaryHom ρ) (A : FramedAverage G Nc Nf)
    (t : A.Term) (U : Link4D Nf → G) (x : Site4D Nc) (μ ν : Fin 4) (n : ℕ) :
    offOne ρ (squareHol (A.path t U) x μ ν n) ≤
      offOne ρ (squareHol U (blockSite4D x (A.off t)) μ ν (n + n)) := by
  unfold FramedAverage.path
  rw [squareHol_gauge, squareHol_twoStep hNf]
  exact offOne_conj_le hρ _ _

end Framed

section Rim

variable {N : Fin 4 → ℕ} {G : Type*} [Group G]

/-- The value of a link that is run over in one of the two senses. -/
def signed (g : G) (b : Bool) : G := bif b then g⁻¹ else g

/-- The links of the boundary of a square in their order, each with its sense. -/
def rim (x : Site4D N) (μ ν : Fin 4) (n : ℕ) : List (Link4D N × Bool) :=
  ((List.range n).map fun i ↦ ((along x μ i, μ), false)) ++
    ((List.range n).map fun i ↦ ((along (along x μ n) ν i, ν), false)) ++
      ((List.range n).map fun i ↦ ((along (along x ν n) μ i, μ), true)).reverse ++
        ((List.range n).map fun i ↦ ((along x ν i, ν), true)).reverse

theorem prod_rim (U : Link4D N → G) (x : Site4D N) (μ ν : Fin 4) (n : ℕ) :
    ((rim x μ ν n).map fun s ↦ signed (U s.1) s.2).prod = squareHol U x μ ν n := by
  have h1 : ∀ e : ℕ → Link4D N, (((List.range n).map fun i ↦ (e i, false)).map
      fun s ↦ signed (U s.1) s.2).prod = ((List.range n).map fun i ↦ U (e i)).prod := fun e ↦ by
    rw [List.map_map]
    rfl
  have h2 : ∀ e : ℕ → Link4D N, ((((List.range n).map fun i ↦ (e i, true)).reverse).map
      fun s ↦ signed (U s.1) s.2).prod = (((List.range n).map fun i ↦ U (e i)).prod)⁻¹ :=
    fun e ↦ by
      rw [List.prod_inv_reverse, List.map_reverse, List.map_map, List.map_map]
      rfl
  unfold rim squareHol lineHol
  rw [List.map_append, List.map_append, List.map_append, List.prod_append, List.prod_append,
    List.prod_append, h1, h1, h2, h2]

theorem prod_rim_hom {M : Type*} [NormedRing M] (ρ : G →* M) (U : Link4D N → G) (x : Site4D N)
    (μ ν : Fin 4) (n : ℕ) :
    ((rim x μ ν n).map fun s ↦ ρ (signed (U s.1) s.2)).prod = ρ (squareHol U x μ ν n) := by
  rw [← prod_rim, map_list_prod, List.map_map]
  rfl

/-- **(3) `rimSum`.** The sum of a function of the links over the boundary of a square. -/
def rimSum (f : Link4D N → ℝ) (x : Site4D N) (μ ν : Fin 4) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (f (along x μ i, μ) + f (along (along x μ n) ν i, ν) +
    f (along (along x ν n) μ i, μ) + f (along x ν i, ν))

theorem list_range_sum (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.sum_range_succ, Finset.sum_range_succ, ih]

theorem sum_rim (f : Link4D N → ℝ) (x : Site4D N) (μ ν : Fin 4) (n : ℕ) :
    ((rim x μ ν n).map fun s ↦ f s.1).sum = rimSum f x μ ν n := by
  have h0 : ∀ (e : ℕ → Link4D N) (b : Bool), (((List.range n).map fun i ↦ (e i, b)).map
      fun s ↦ f s.1).sum = ∑ i ∈ Finset.range n, f (e i) := fun e b ↦ by
    rw [List.map_map]
    exact list_range_sum (fun i ↦ f (e i)) n
  have h1 : ∀ (e : ℕ → Link4D N) (b : Bool), ((((List.range n).map fun i ↦ (e i, b)).reverse).map
      fun s ↦ f s.1).sum = ∑ i ∈ Finset.range n, f (e i) := fun e b ↦ by
    rw [List.map_reverse, (List.reverse_perm _).sum_eq]
    exact h0 e b
  unfold rim rimSum
  rw [List.map_append, List.map_append, List.map_append, List.sum_append, List.sum_append,
    List.sum_append, h0, h0, h1, h1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]

theorem rimSum_nonneg {f : Link4D N → ℝ} (hf : ∀ e, 0 ≤ f e) (x : Site4D N) (μ ν : Fin 4)
    (n : ℕ) : 0 ≤ rimSum f x μ ν n :=
  Finset.sum_nonneg fun _ _ ↦
    add_nonneg (add_nonneg (add_nonneg (hf _) (hf _)) (hf _)) (hf _)

theorem rimSum_add (f g : Link4D N → ℝ) (x : Site4D N) (μ ν : Fin 4) (n : ℕ) :
    rimSum (fun e ↦ f e + g e) x μ ν n = rimSum f x μ ν n + rimSum g x μ ν n := by
  unfold rimSum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The sum of the squares over the boundary is at most the square of the sum. -/
theorem rimSum_sq_le {f : Link4D N → ℝ} (hf : ∀ e, 0 ≤ f e) (x : Site4D N) (μ ν : Fin 4)
    (n : ℕ) : rimSum (fun e ↦ f e ^ 2) x μ ν n ≤ rimSum f x μ ν n ^ 2 := by
  have h1 : rimSum (fun e ↦ f e ^ 2) x μ ν n ≤ ∑ i ∈ Finset.range n, (f (along x μ i, μ) +
      f (along (along x μ n) ν i, ν) + f (along (along x ν n) μ i, μ) +
        f (along x ν i, ν)) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
    have a := hf (along x μ i, μ)
    have b := hf (along (along x μ n) ν i, ν)
    have c := hf (along (along x ν n) μ i, μ)
    have d := hf (along x ν i, ν)
    nlinarith [mul_nonneg a b, mul_nonneg a c, mul_nonneg a d, mul_nonneg b c, mul_nonneg b d,
      mul_nonneg c d]
  have h0 : ∀ i ∈ Finset.range n, 0 ≤ f (along x μ i, μ) + f (along (along x μ n) ν i, ν) +
      f (along (along x ν n) μ i, μ) + f (along x ν i, ν) := fun i _ ↦
    add_nonneg (add_nonneg (add_nonneg (hf _) (hf _)) (hf _)) (hf _)
  exact h1.trans (Finset.sum_sq_le_sq_sum_of_nonneg h0)

end Rim

/-- **(3) `LoopStep`.** WHAT THE CHAIN ASKS OF ONE STEP: every square of the coarse field `V` is as
far from the unit as, at most, the mean over the sixteen offsets of the squares of the double side
of the fine field `U`, plus the sum of `m` over the boundary, plus twice the square of the sum of
`δ` over the boundary. -/
def LoopStep {G : Type*} [Group G] {M : Type*} [NormedRing M] {Nc Nf : Fin 4 → ℕ} (ρ : G →* M)
    (U : Link4D Nf → G) (V : Link4D Nc → G) (m δ : Link4D Nc → ℝ) : Prop :=
  ∀ (x : Site4D Nc) (μ ν : Fin 4) (n : ℕ), offOne ρ (squareHol V x μ ν n) ≤
    1 / 16 * ∑ η : Fin 4 → Bool, offOne ρ (squareHol U (blockSite4D x η) μ ν (n + n)) +
      rimSum m x μ ν n + 2 * rimSum δ x μ ν n ^ 2

section OneStep

variable {G : Type*} [Group G] [TopologicalSpace G] {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]
  [StarRing M] [NormedStarGroup M] [StarModule ℝ M] {ρ : G →* M} {Nc Nf : Fin 4 → ℕ}

theorem FramedAverage.norm_signed_sub_le (hρ : UnitaryHom ρ) (A : FramedAverage G Nc Nf)
    (U : Link4D Nf → G) (g : G) (ℓ : Link4D Nc) (c : Bool) :
    ‖ρ (signed g c) - ∑ t, A.wt t • ρ (signed (A.path t U ℓ) c)‖ ≤ ‖ρ g - A.mean ρ U ℓ‖ := by
  cases c with
  | false => exact le_rfl
  | true =>
    have e : ∑ t, A.wt t • ρ (signed (A.path t U ℓ) true) = star (A.mean ρ U ℓ) := by
      unfold FramedAverage.mean
      rw [star_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [star_smul, star_trivial, ← hρ.inv]
      rfl
    have e2 : ρ (signed g true) = star (ρ g) := hρ.inv g
    rw [e, e2, ← star_sub, norm_star]

/-- **(3) `FramedAverage.loopStep`.** ONE SQUARE THROUGH ONE STEP. Let the products along the paths
of every coarse link be within `δ` of their mean, and the coarse field `V` within `m + δ ^ 2` of it.
The square of the side `n` of `V` is as far from the unit as, at most, the mean over the sixteen
offsets of the squares of the side `2 n` of the fine field, plus the sum of `m` over the boundary,
plus twice the square of the sum of `δ` over the boundary. No term of the first order in `δ` is
there. -/
theorem FramedAverage.loopStep [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (hρ : UnitaryHom ρ) (A : FramedAverage G Nc Nf) (U : Link4D Nf → G) (V : Link4D Nc → G)
    {m δ : Link4D Nc → ℝ} (hδ0 : ∀ ℓ, 0 ≤ δ ℓ)
    (hδ : ∀ (ℓ : Link4D Nc) (t : A.Term), ‖ρ (A.path t U ℓ) - A.mean ρ U ℓ‖ ≤ δ ℓ)
    (hm : ∀ ℓ, ‖ρ (V ℓ) - A.mean ρ U ℓ‖ ≤ m ℓ + δ ℓ ^ 2) : LoopStep ρ U V m δ := by
  intro x μ ν n
  have hw : ∀ t ∈ (Finset.univ : Finset A.Term), 0 ≤ A.wt t := fun t _ ↦ A.wt_nonneg t
  have hh : ∀ (t : A.Term) (s : Link4D Nc × Bool),
      TwoSided (ρ (signed (A.path t U s.1) s.2)) := fun t s ↦ twoSided_hom hρ _
  obtain ⟨B, hB⟩ : ∃ B : Link4D Nc × Bool → M, B = fun s ↦
      ∑ t, A.wt t • ρ (signed (A.path t U s.1) s.2) := ⟨_, rfl⟩
  have hB1 : ∀ s, B s = ∑ t, A.wt t • ρ (signed (A.path t U s.1) s.2) := fun s ↦ by rw [hB]
  have hB2 : ∀ s, TwoSided (B s) := fun s ↦ by
    rw [hB1 s]
    exact twoSided_mean hw A.wt_sum fun t ↦ hh t s
  have hB3 : ∀ (g : G) (s : Link4D Nc × Bool),
      ‖ρ (signed g s.2) - B s‖ ≤ ‖ρ g - A.mean ρ U s.1‖ := fun g s ↦ by
    rw [hB1 s]
    exact A.norm_signed_sub_le hρ U g s.1 s.2
  -- the noise
  have p1 : ‖ρ (squareHol V x μ ν n) - ((rim x μ ν n).map B).prod‖ ≤
      rimSum m x μ ν n + rimSum δ x μ ν n ^ 2 := by
    have q := norm_prod_sub_prod_le (a := fun s : Link4D Nc × Bool ↦ ρ (signed (V s.1) s.2))
      (b := B) (fun s ↦ twoSided_hom hρ _) hB2 (rim x μ ν n)
    rw [prod_rim_hom] at q
    refine q.trans ((List.sum_le_sum fun s _ ↦ (hB3 (V s.1) s).trans (hm s.1)).trans ?_)
    rw [sum_rim (fun ℓ ↦ m ℓ + δ ℓ ^ 2), rimSum_add m fun ℓ ↦ δ ℓ ^ 2]
    exact add_le_add le_rfl (rimSum_sq_le hδ0 x μ ν n)
  -- the mean of the products
  have p2 : ‖∑ t, A.wt t • ρ (squareHol (A.path t U) x μ ν n) - ((rim x μ ν n).map B).prod‖ ≤
      rimSum δ x μ ν n ^ 2 := by
    have q := norm_mean_prod_sub_le hw A.wt_sum (m := B) (δ := fun s ↦ δ s.1) hh hB1
      (fun t _ s ↦ (hB3 _ s).trans (hδ s.1 t)) (fun s ↦ hδ0 s.1) (rim x μ ν n)
    rw [sum_rim δ] at q
    have e : ∀ t : A.Term, ((rim x μ ν n).map
        fun s ↦ ρ (signed (A.path t U s.1) s.2)).prod = ρ (squareHol (A.path t U) x μ ν n) :=
      fun t ↦ prod_rim_hom ρ (A.path t U) x μ ν n
    simp only [e] at q
    exact q
  -- the squares of the fine field
  have p3 : ‖∑ t, A.wt t • ρ (squareHol (A.path t U) x μ ν n) - 1‖ ≤
      1 / 16 * ∑ η : Fin 4 → Bool, offOne ρ (squareHol U (blockSite4D x η) μ ν (n + n)) := by
    have e : ∑ t, A.wt t • ρ (squareHol (A.path t U) x μ ν n) - 1 =
        ∑ t, A.wt t • (ρ (squareHol (A.path t U) x μ ν n) - 1) := by
      simp only [smul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, A.wt_sum, one_smul]
    rw [e, ← A.off_law fun η ↦ offOne ρ (squareHol U (blockSite4D x η) μ ν (n + n))]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (A.wt_nonneg t)]
    exact mul_le_mul_of_nonneg_left (A.offOne_squareHol_path hNf hρ t U x μ ν n) (A.wt_nonneg t)
  obtain ⟨S, hS⟩ : ∃ S : M, S = ∑ t, A.wt t • ρ (squareHol (A.path t U) x μ ν n) := ⟨_, rfl⟩
  rw [← hS] at p2 p3
  have e : ρ (squareHol V x μ ν n) - 1 = (ρ (squareHol V x μ ν n) - ((rim x μ ν n).map B).prod) -
      (S - ((rim x μ ν n).map B).prod) + (S - 1) := by abel
  unfold offOne at p3 ⊢
  rw [e]
  have k1 := norm_add_le (ρ (squareHol V x μ ν n) - ((rim x μ ν n).map B).prod -
    (S - ((rim x μ ν n).map B).prod)) (S - 1)
  have k2 := norm_sub_le (ρ (squareHol V x μ ν n) - ((rim x μ ν n).map B).prod)
    (S - ((rim x μ ν n).map B).prod)
  linarith

end OneStep

/-! ### 4. The spread of the paths of a coarse link -/

section Spread

variable {N : Fin 4 → ℕ} {G : Type*} [Group G] {M : Type*} [NormedRing M]

/-- **(4) `cell`.** The distance from the unit of the product round a plaquette. -/
def cell (ρ : G →* M) (U : Link4D N → G) (x : Site4D N) (μ ν : Fin 4) : ℝ :=
  offOne ρ (squareHol U x μ ν 1)

theorem cell_nonneg (ρ : G →* M) (U : Link4D N → G) (x : Site4D N) (μ ν : Fin 4) :
    0 ≤ cell ρ U x μ ν := norm_nonneg _

/-- The two plaquettes swept by two links along `μ` that move one step along `ν`. -/
def pairCost (ρ : G →* M) (U : Link4D N → G) (z : Site4D N) (μ ν : Fin 4) : ℝ :=
  cell ρ U z μ ν + cell ρ U (shiftSite4D z μ) μ ν

theorem pairCost_nonneg (ρ : G →* M) (U : Link4D N → G) (z : Site4D N) (μ ν : Fin 4) :
    0 ≤ pairCost ρ U z μ ν := add_nonneg (cell_nonneg _ _ _ _ _) (cell_nonneg _ _ _ _ _)

/-- **(4) `nearCost`.** The sum of the plaquettes at the block of a coarse link that its paths can
sweep. -/
def nearCost {Nc Nf : Fin 4 → ℕ} (ρ : G →* M) (U : Link4D Nf → G) (ℓ : Link4D Nc) : ℝ :=
  ∑ ν : Fin 4, ∑ η : Fin 4 → Bool, pairCost ρ U (blockSite4D ℓ.1 η) ℓ.2 ν

theorem nearCost_nonneg {Nc Nf : Fin 4 → ℕ} (ρ : G →* M) (U : Link4D Nf → G) (ℓ : Link4D Nc) :
    0 ≤ nearCost ρ U ℓ :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pairCost_nonneg _ _ _ _ _

/-- **(4) `endCost`.** The sum of the plaquettes at the two doubled sites of a coarse link, over the
ordered pairs of axes. -/
def endCost {Nc Nf : Fin 4 → ℕ} (ρ : G →* M) (U : Link4D Nf → G) (ℓ : Link4D Nc) : ℝ :=
  ∑ ν : Fin 4, ∑ κ : Fin 4, (cell ρ U (dblSite4D ℓ.1) ν κ +
    cell ρ U (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) ν κ)

theorem endCost_nonneg {Nc Nf : Fin 4 → ℕ} (ρ : G →* M) (U : Link4D Nf → G) (ℓ : Link4D Nc) :
    0 ≤ endCost ρ U ℓ :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    add_nonneg (cell_nonneg _ _ _ _ _) (cell_nonneg _ _ _ _ _)

/-- **(4) `spread`.** The bound of the distance of the paths of a coarse link from their mean. -/
def spread {Nc Nf : Fin 4 → ℕ} (ρ : G →* M) (U : Link4D Nf → G) (ℓ : Link4D Nc) : ℝ :=
  2 * (nearCost ρ U ℓ + endCost ρ U ℓ)

theorem spread_nonneg {Nc Nf : Fin 4 → ℕ} (ρ : G →* M) (U : Link4D Nf → G) (ℓ : Link4D Nc) :
    0 ≤ spread ρ U ℓ :=
  mul_nonneg zero_le_two (add_nonneg (nearCost_nonneg _ _ _) (endCost_nonneg _ _ _))

/-- **(4) `FramedAverage.Near`.** Every path of every coarse link differs from the two links at the
doubled site by at most the plaquettes near the link. -/
def FramedAverage.Near {Nc Nf : Fin 4 → ℕ} (A : FramedAverage G Nc Nf) (ρ : G →* M) : Prop :=
  ∀ (t : A.Term) (U : Link4D Nf → G) (ℓ : Link4D Nc),
    ‖ρ (A.path t U ℓ) - ρ (longTwoStep U (dblSite4D ℓ.1) ℓ.2)‖ ≤ nearCost ρ U ℓ + endCost ρ U ℓ

/-- **(4) `FramedAverage.norm_path_sub_mean_le`.** The products along the paths are within `spread`
of their mean. -/
theorem FramedAverage.norm_path_sub_mean_le [NormedAlgebra ℝ M] {Nc Nf : Fin 4 → ℕ} {ρ : G →* M}
    {A : FramedAverage G Nc Nf} (hA : A.Near ρ) (U : Link4D Nf → G) (ℓ : Link4D Nc) (t : A.Term) :
    ‖ρ (A.path t U ℓ) - A.mean ρ U ℓ‖ ≤ spread ρ U ℓ := by
  have e : ρ (A.path t U ℓ) - A.mean ρ U ℓ =
      ∑ t', A.wt t' • (ρ (A.path t U ℓ) - ρ (A.path t' U ℓ)) := by
    simp only [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, A.wt_sum, one_smul]
    rfl
  have e2 : ∑ t', A.wt t' * spread ρ U ℓ = spread ρ U ℓ := by
    rw [← Finset.sum_mul, A.wt_sum, one_mul]
  rw [e]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun t' _ ↦ ?_).trans e2.le)
  rw [norm_smul, Real.norm_of_nonneg (A.wt_nonneg t')]
  refine mul_le_mul_of_nonneg_left ?_ (A.wt_nonneg t')
  have k1 := hA t U ℓ
  have k2 := hA t' U ℓ
  rw [norm_sub_rev] at k2
  have k3 := norm_sub_le_norm_sub_add_norm_sub (ρ (A.path t U ℓ))
    (ρ (longTwoStep U (dblSite4D ℓ.1) ℓ.2)) (ρ (A.path t' U ℓ))
  unfold spread
  linarith

variable [TopologicalSpace G] [StarRing M] [NormedStarGroup M] {ρ : G →* M}

/-- Two links along `μ`, carried one step along `ν` and joined by the links of the step, differ from
the two links before the step by two plaquettes. -/
theorem norm_step_sub_le (hρ : UnitaryHom ρ) (U : Link4D N → G) (z : Site4D N) (μ ν : Fin 4)
    (b : Bool) {K : G} {r : ℝ}
    (hK : ‖ρ K - ρ (longTwoStep U (condStepSite z ν b) μ)‖ ≤ r) :
    ‖ρ (condStepHol U z ν b * K *
        (condStepHol U (shiftSite4D (shiftSite4D z μ) μ) ν b)⁻¹) - ρ (longTwoStep U z μ)‖ ≤
      r + pairCost ρ U z μ ν := by
  have h1 := (norm_hom_sub_mul_le hρ (condStepHol U z ν b)
    (condStepHol U (shiftSite4D (shiftSite4D z μ) μ) ν b)⁻¹ K
      (longTwoStep U (condStepSite z ν b) μ)).trans hK
  have h2 : ‖ρ (condStepHol U z ν b * longTwoStep U (condStepSite z ν b) μ *
      (condStepHol U (shiftSite4D (shiftSite4D z μ) μ) ν b)⁻¹) - ρ (longTwoStep U z μ)‖ ≤
        pairCost ρ U z μ ν := by
    cases b with
    | false =>
      change ‖ρ (1 * longTwoStep U z μ * 1⁻¹) - ρ (longTwoStep U z μ)‖ ≤ _
      rw [inv_one, mul_one, one_mul, sub_self, norm_zero]
      exact pairCost_nonneg _ _ _ _ _
    | true =>
      change ‖ρ (U (z, ν) * longTwoStep U (shiftSite4D z ν) μ *
        (U (shiftSite4D (shiftSite4D z μ) μ, ν))⁻¹) - ρ (longTwoStep U z μ)‖ ≤ _
      refine (norm_hom_sub_le hρ _ _).trans ?_
      have e : U (z, ν) * longTwoStep U (shiftSite4D z ν) μ *
          (U (shiftSite4D (shiftSite4D z μ) μ, ν))⁻¹ * (longTwoStep U z μ)⁻¹ =
            (squareHol U z μ ν 1)⁻¹ *
              (U (z, μ) * (squareHol U (shiftSite4D z μ) μ ν 1)⁻¹ * (U (z, μ))⁻¹) := by
        rw [squareHol_one, squareHol_one, shift_shift_comm z μ ν]
        unfold longTwoStep
        group
      rw [e]
      refine (offOne_mul_le hρ _ _).trans (add_le_add (offOne_inv hρ _).le ?_)
      exact (offOne_conj_le hρ _ _).trans (offOne_inv hρ _).le
  have h3 := norm_sub_le_norm_sub_add_norm_sub
    (ρ (condStepHol U z ν b * K * (condStepHol U (shiftSite4D (shiftSite4D z μ) μ) ν b)⁻¹))
    (ρ (condStepHol U z ν b * longTwoStep U (condStepSite z ν b) μ *
      (condStepHol U (shiftSite4D (shiftSite4D z μ) μ) ν b)⁻¹)) (ρ (longTwoStep U z μ))
  linarith

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

/-- A fine site is an offset of its block. -/
theorem exists_offset (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (y : Site4D Nf) :
    ∃ ξ : Fin 4 → Bool, y = blockSite4D (fineBlock4D hNf y) ξ :=
  ⟨((blockSiteEquiv hNf).symm y).2, ((blockSiteEquiv hNf).apply_symm_apply y).symm⟩

/-- **(4) `norm_stapled_sub_le`.** Every path of a coarse link differs from the two links at the
doubled site by the plaquettes that it sweeps. -/
theorem norm_stapled_sub_le (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (hρ : UnitaryHom ρ)
    (U : Link4D Nf → G) (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    ‖ρ (stapledPathHolonomy U ℓ η σ) - ρ (longTwoStep U (dblSite4D ℓ.1) ℓ.2)‖ ≤
      nearCost ρ U ℓ := by
  have k3 := norm_step_sub_le hρ U (stepSite3 (Nf := Nf) ℓ.1 η σ) ℓ.2 (σ 3) (η (σ 3))
    (K := longTwoStep U (condStepSite (stepSite3 (Nf := Nf) ℓ.1 η σ) (σ 3) (η (σ 3))) ℓ.2)
    (r := 0) (le_of_eq (by rw [sub_self, norm_zero]))
  have k2 := norm_step_sub_le hρ U (stepSite2 (Nf := Nf) ℓ.1 η σ) ℓ.2 (σ 2) (η (σ 2)) k3
  have k1 := norm_step_sub_le hρ U (stepSite1 (Nf := Nf) ℓ.1 η σ) ℓ.2 (σ 1) (η (σ 1)) k2
  have k0 := norm_step_sub_le hρ U (dblSite4D (Nf := Nf) ℓ.1) ℓ.2 (σ 0) (η (σ 0)) k1
  have e0 := (shiftSite4D_shiftSite4D_dblSite4D hNf ℓ.1 ℓ.2).symm
  have e4 : condStepSite (stepSite3 (Nf := Nf) ℓ.1 η σ) (σ 3) (η (σ 3)) = blockSite4D ℓ.1 η :=
    condStepSite_four_eq_add_fineOffset (dblSite4D (Nf := Nf) ℓ.1) η σ
  have key : stapledPathHolonomy U ℓ η σ =
      condStepHol U (dblSite4D (Nf := Nf) ℓ.1) (σ 0) (η (σ 0)) *
        (condStepHol U (stepSite1 (Nf := Nf) ℓ.1 η σ) (σ 1) (η (σ 1)) *
          (condStepHol U (stepSite2 (Nf := Nf) ℓ.1 η σ) (σ 2) (η (σ 2)) *
            (condStepHol U (stepSite3 (Nf := Nf) ℓ.1 η σ) (σ 3) (η (σ 3)) *
              longTwoStep U (condStepSite (stepSite3 (Nf := Nf) ℓ.1 η σ) (σ 3) (η (σ 3))) ℓ.2 *
              (condStepHol U (shiftSite4D (shiftSite4D (stepSite3 (Nf := Nf) ℓ.1 η σ) ℓ.2) ℓ.2)
                (σ 3) (η (σ 3)))⁻¹) *
            (condStepHol U (shiftSite4D (shiftSite4D (stepSite2 (Nf := Nf) ℓ.1 η σ) ℓ.2) ℓ.2)
              (σ 2) (η (σ 2)))⁻¹) *
          (condStepHol U (shiftSite4D (shiftSite4D (stepSite1 (Nf := Nf) ℓ.1 η σ) ℓ.2) ℓ.2)
            (σ 1) (η (σ 1)))⁻¹) *
        (condStepHol U (shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) ℓ.2)
          (σ 0) (η (σ 0)))⁻¹ := by
    rw [e4]
    unfold stapledPathHolonomy
    rw [e0]
    unfold fwdTransPath
    simp only [condStepSite_shift2]
    unfold stepSite3 stepSite2 stepSite1
    simp only [mul_inv_rev, mul_assoc]
  rw [← key] at k0
  refine k0.trans ?_
  have hz : ∀ (y : Site4D Nf) (i : Fin 4), fineBlock4D hNf y = ℓ.1 →
      pairCost ρ U y ℓ.2 (σ i) ≤
        ∑ ξ : Fin 4 → Bool, pairCost ρ U (blockSite4D ℓ.1 ξ) ℓ.2 (σ i) := fun y i hy ↦ by
    obtain ⟨ξ, hξ⟩ := exists_offset hNf y
    rw [hy] at hξ
    rw [hξ]
    exact Finset.single_le_sum
      (f := fun ξ : Fin 4 → Bool ↦ pairCost ρ U (blockSite4D (Nf := Nf) ℓ.1 ξ) ℓ.2 (σ i))
      (fun _ _ ↦ pairCost_nonneg _ _ _ _ _) (Finset.mem_univ ξ)
  obtain ⟨n0, n1, n2, n3⟩ := fineBlock4D_stepSites hNf ℓ.1 η σ
  have c0 := hz _ 0 n0
  have c1 := hz _ 1 n1
  have c2 := hz _ 2 n2
  have c3 := hz _ 3 n3
  have e := Equiv.sum_comp σ
    fun ν : Fin 4 ↦ ∑ ξ : Fin 4 → Bool, pairCost ρ U (blockSite4D (Nf := Nf) ℓ.1 ξ) ℓ.2 ν
  rw [Fin.sum_univ_four] at e
  unfold nearCost
  rw [← e]
  linarith

end Spread

/-! ### 5. Two averages of this kind -/

section Two

/-- There are `384` pairs of an offset and an order of the axes. -/
theorem card_corner : Fintype.card ((Fin 4 → Bool) × Equiv.Perm (Fin 4)) = 384 := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_bool]
  rfl

theorem sum_corner : ∑ _t : (Fin 4 → Bool) × Equiv.Perm (Fin 4), (1 / 384 : ℝ) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, card_corner, nsmul_eq_mul]
  norm_num

/-- The mean over the pairs of a function of the offset is its mean over the sixteen offsets. -/
theorem sum_corner_fst (F : (Fin 4 → Bool) → ℝ) :
    ∑ t : (Fin 4 → Bool) × Equiv.Perm (Fin 4), 1 / 384 * F t.1 = 1 / 16 * ∑ η, F η := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  change ∑ _σ : Equiv.Perm (Fin 4), 1 / 384 * F η = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have h : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h]
  ring

/-- **(5) `cornerAverage`.** THE AVERAGE OVER ALL OFFSETS: all sixteen offsets `η` of the block and
all orders `σ` of the axes, with one weight; the frame is the product along the way from the doubled
site to the offset, the axes in the order `σ`. -/
def cornerAverage (G : Type*) [Group G] (Nc Nf : Fin 4 → ℕ) : FramedAverage G Nc Nf where
  Term := (Fin 4 → Bool) × Equiv.Perm (Fin 4)
  wt := fun _ ↦ 1 / 384
  wt_nonneg := fun _ ↦ by norm_num
  off := fun t ↦ t.1
  off_law := sum_corner_fst
  frame := fun t U x ↦ fwdTransPath U (dblSite4D x) t.1 t.2

/-- Its paths are those of the stapled average, at every offset. -/
theorem cornerAverage_path {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) (U : Link4D Nf → G) (ℓ : Link4D Nc) :
    (cornerAverage G Nc Nf).path (η, σ) U ℓ = stapledPathHolonomy U ℓ η σ := rfl

/-- The weights of the average with detours: `1 / 384` for each order at the fifteen offsets other
than zero, `1 / 256` for each pair of axes at the offset zero. -/
def detourWt : ((Fin 4 → Bool) × Equiv.Perm (Fin 4)) ⊕ (Fin 4 × Fin 4) → ℝ
  | Sum.inl t => if t.1 = (fun _ ↦ false) then 0 else 1 / 384
  | Sum.inr _ => 1 / 256

/-- The offsets of the average with detours. -/
def detourOff : ((Fin 4 → Bool) × Equiv.Perm (Fin 4)) ⊕ (Fin 4 × Fin 4) → Fin 4 → Bool
  | Sum.inl t => t.1
  | Sum.inr _ => fun _ ↦ false

theorem detourWt_nonneg (t : ((Fin 4 → Bool) × Equiv.Perm (Fin 4)) ⊕ (Fin 4 × Fin 4)) :
    0 ≤ detourWt t := by
  rcases t with t | t
  · change (0 : ℝ) ≤ if t.1 = (fun _ ↦ false) then 0 else 1 / 384
    split_ifs <;> norm_num
  · change (0 : ℝ) ≤ 1 / 256
    norm_num

theorem sum_detour (F : (Fin 4 → Bool) → ℝ) :
    ∑ t, detourWt t * F (detourOff t) = 1 / 16 * ∑ η, F η := by
  obtain ⟨E, hE⟩ : ∃ E : (Fin 4 → Bool) → ℝ, E = fun η ↦ if η = (fun _ ↦ false) then 0 else F η :=
    ⟨_, rfl⟩
  have hE1 : ∀ η, E η = if η = (fun _ ↦ false) then 0 else F η := fun η ↦ by rw [hE]
  have h1 : ∀ t : (Fin 4 → Bool) × Equiv.Perm (Fin 4),
      (if t.1 = (fun _ ↦ false) then (0 : ℝ) else 1 / 384) * F t.1 = 1 / 384 * E t.1 := fun t ↦ by
    rw [hE1]
    split_ifs <;> simp
  have h2 : ∑ η, F η = ∑ η, E η + F fun _ ↦ false := by
    have e : ∑ η, (F η - E η) = F fun _ ↦ false := by
      refine (Finset.sum_eq_single (fun _ ↦ false) (fun η _ h ↦ ?_)
        fun h ↦ absurd (Finset.mem_univ _) h).trans ?_
      · rw [hE1]
        simp [h]
      · rw [hE1]
        simp
    rw [Finset.sum_sub_distrib] at e
    linarith
  have h3 : ∑ _t : Fin 4 × Fin 4, 1 / 256 * F (fun _ ↦ false) = 1 / 16 * F fun _ ↦ false := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [Fintype.sum_sum_type, h2, mul_add, ← sum_corner_fst E, ← h3]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun t _ ↦ h1 t) rfl

/-- **(5) `detourAverage`.** THE AVERAGE WITH DETOURS: as `cornerAverage` at the fifteen offsets
other than zero; at the offset zero the two links stand between two closed detours, the plaquette of
the axes `ν`, `κ` at the doubled site and at the next one, over the sixteen ordered pairs. -/
def detourAverage (G : Type*) [Group G] (Nc Nf : Fin 4 → ℕ) : FramedAverage G Nc Nf where
  Term := ((Fin 4 → Bool) × Equiv.Perm (Fin 4)) ⊕ (Fin 4 × Fin 4)
  wt := detourWt
  wt_nonneg := detourWt_nonneg
  off := detourOff
  off_law := sum_detour
  frame := fun t U x ↦ match t with
    | Sum.inl t => fwdTransPath U (dblSite4D x) t.1 t.2
    | Sum.inr pq => squareHol U (dblSite4D x) pq.1 pq.2 1

variable {G : Type*} [Group G] [TopologicalSpace G] {M : Type*} [NormedRing M] [StarRing M]
  [NormedStarGroup M] {ρ : G →* M} {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

theorem cornerAverage_near (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (hρ : UnitaryHom ρ) :
    (cornerAverage G Nc Nf).Near ρ := by
  rintro ⟨η, σ⟩ U ℓ
  exact (norm_stapled_sub_le hNf hρ U ℓ η σ).trans (le_add_of_nonneg_right (endCost_nonneg _ _ _))

theorem detourAverage_near (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (hρ : UnitaryHom ρ) :
    (detourAverage G Nc Nf).Near ρ := by
  rintro (⟨η, σ⟩ | ⟨ν, κ⟩) U ℓ
  · exact (norm_stapled_sub_le hNf hρ U ℓ η σ).trans
      (le_add_of_nonneg_right (endCost_nonneg _ _ _))
  · obtain ⟨S, hS⟩ : ∃ S : G, S = squareHol U (dblSite4D ℓ.1) ν κ 1 := ⟨_, rfl⟩
    obtain ⟨S', hS'⟩ : ∃ S' : G, S' = squareHol U (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) ν κ 1 :=
      ⟨_, rfl⟩
    obtain ⟨K, hK⟩ : ∃ K : G, K = longTwoStep U (dblSite4D ℓ.1) ℓ.2 := ⟨_, rfl⟩
    have e : (detourAverage G Nc Nf).path (Sum.inr (ν, κ)) U ℓ = S * K * S'⁻¹ := by
      change squareHol U (dblSite4D ℓ.1) ν κ 1 *
        longTwoStep U (blockSite4D ℓ.1 fun _ ↦ false) ℓ.2 *
          (squareHol U (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) ν κ 1)⁻¹ = _
      rw [blockSite4D_zeroParity, hS, hS', hK]
    have h1 : ‖ρ (S * K * S'⁻¹) - ρ K‖ ≤ offOne ρ S + offOne ρ S' := by
      refine (norm_hom_sub_le hρ _ _).trans ?_
      have e1 : S * K * S'⁻¹ * K⁻¹ = S * (K * S'⁻¹ * K⁻¹) := by group
      rw [e1]
      exact (offOne_mul_le hρ _ _).trans (add_le_add le_rfl
        ((offOne_conj_le hρ _ _).trans (offOne_inv hρ _).le))
    have h2 : offOne ρ S + offOne ρ S' ≤ endCost ρ U ℓ := by
      rw [hS, hS']
      refine (Finset.single_le_sum (f := fun κ : Fin 4 ↦ cell ρ U (dblSite4D ℓ.1) ν κ +
        cell ρ U (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) ν κ) (fun _ _ ↦ add_nonneg
          (cell_nonneg _ _ _ _ _) (cell_nonneg _ _ _ _ _)) (Finset.mem_univ κ)).trans ?_
      exact Finset.single_le_sum (f := fun ν : Fin 4 ↦ ∑ κ : Fin 4,
        (cell ρ U (dblSite4D ℓ.1) ν κ + cell ρ U (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) ν κ))
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg (cell_nonneg _ _ _ _ _)
            (cell_nonneg _ _ _ _ _)) (Finset.mem_univ ν)
    rw [e, ← hK]
    exact h1.trans (h2.trans (le_add_of_nonneg_left (nearCost_nonneg _ _ _)))

end Two

/-! ### 6. Sums of squares over sets of sites -/

section Sums

theorem sum_injOn_le {α β : Type*} {C : Finset α} {R : Finset β} {φ : α → β}
    (hφ : Set.InjOn φ ↑C) (h : ∀ y ∈ C, φ y ∈ R) {g : β → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ∑ y ∈ C, g (φ y) ≤ ∑ x ∈ R, g x := by
  classical
  have e := Finset.sum_image (f := g) hφ
  rw [← e]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr h) fun x _ _ ↦ hg x

variable {N : Fin 4 → ℕ}

/-- The sites of the boundary of the square of side `n` at `y` lie in the set `R`. -/
def RimIn (R : Finset (Site4D N)) (n : ℕ) (y : Site4D N) : Prop :=
  ∀ i < n, ∀ κ κ' : Fin 4, along y κ i ∈ R ∧ along (along y κ n) κ' i ∈ R

/-- The sum over all the links that start in the set `R`. -/
def linkSum (R : Finset (Site4D N)) (f : Link4D N → ℝ) : ℝ := ∑ x ∈ R, ∑ κ : Fin 4, f (x, κ)

theorem linkSum_nonneg (R : Finset (Site4D N)) {f : Link4D N → ℝ} (hf : ∀ e, 0 ≤ f e) :
    0 ≤ linkSum R f :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf _

theorem sum_axis_le (R : Finset (Site4D N)) {f : Link4D N → ℝ} (hf : ∀ e, 0 ≤ f e) (κ : Fin 4) :
    ∑ x ∈ R, f (x, κ) ≤ linkSum R f :=
  Finset.sum_le_sum fun x _ ↦
    Finset.single_le_sum (f := fun κ' ↦ f (x, κ')) (fun _ _ ↦ hf _) (Finset.mem_univ κ)

/-- **(6) `sum_rimSum_le`.** A link lies on the boundary of at most `4 n` squares of the side `n` in
a plane. -/
theorem sum_rimSum_le {C R : Finset (Site4D N)} {n : ℕ} (hR : ∀ y ∈ C, RimIn R n y)
    {f : Link4D N → ℝ} (hf : ∀ e, 0 ≤ f e) (μ ν : Fin 4) :
    ∑ y ∈ C, rimSum f y μ ν n ≤ 4 * n * linkSum R f := by
  classical
  unfold rimSum
  rw [Finset.sum_comm]
  have h : ∀ i ∈ Finset.range n, ∑ y ∈ C, (f (along y μ i, μ) + f (along (along y μ n) ν i, ν) +
      f (along (along y ν n) μ i, μ) + f (along y ν i, ν)) ≤ 4 * linkSum R f := fun i hi ↦ by
    have hi' := Finset.mem_range.mp hi
    have a1 : ∑ y ∈ C, f (along y μ i, μ) ≤ linkSum R f :=
      (sum_injOn_le (φ := fun y ↦ along y μ i) (g := fun x ↦ f (x, μ))
        (along_injective μ i).injOn (fun y hy ↦ (hR y hy i hi' μ ν).1) fun _ ↦ hf _).trans
          (sum_axis_le R hf μ)
    have a2 : ∑ y ∈ C, f (along (along y μ n) ν i, ν) ≤ linkSum R f :=
      (sum_injOn_le (φ := fun y ↦ along (along y μ n) ν i) (g := fun x ↦ f (x, ν))
        ((along_injective ν i).comp (along_injective μ n)).injOn
          (fun y hy ↦ (hR y hy i hi' μ ν).2) fun _ ↦ hf _).trans (sum_axis_le R hf ν)
    have a3 : ∑ y ∈ C, f (along (along y ν n) μ i, μ) ≤ linkSum R f :=
      (sum_injOn_le (φ := fun y ↦ along (along y ν n) μ i) (g := fun x ↦ f (x, μ))
        ((along_injective μ i).comp (along_injective ν n)).injOn
          (fun y hy ↦ (hR y hy i hi' ν μ).2) fun _ ↦ hf _).trans (sum_axis_le R hf μ)
    have a4 : ∑ y ∈ C, f (along y ν i, ν) ≤ linkSum R f :=
      (sum_injOn_le (φ := fun y ↦ along y ν i) (g := fun x ↦ f (x, ν))
        (along_injective ν i).injOn (fun y hy ↦ (hR y hy i hi' ν μ).1) fun _ ↦ hf _).trans
          (sum_axis_le R hf ν)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith
  refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- **(6) `rimSum_le_linkSum`.** On a box whose sides are at least `n` no link comes twice on one
side of the square. -/
theorem rimSum_le_linkSum {R : Finset (Site4D N)} {n : ℕ} {y : Site4D N} (hR : RimIn R n y)
    (hn : ∀ κ, n ≤ N κ) {f : Link4D N → ℝ} (hf : ∀ e, 0 ≤ f e) (μ ν : Fin 4) :
    rimSum f y μ ν n ≤ 4 * linkSum R f := by
  classical
  have a1 : ∑ i ∈ Finset.range n, f (along y μ i, μ) ≤ linkSum R f :=
    (sum_injOn_le (φ := fun i ↦ along y μ i) (g := fun x ↦ f (x, μ)) (along_injOn y μ (hn μ))
      (fun i hi ↦ (hR i (Finset.mem_range.mp hi) μ ν).1) fun _ ↦ hf _).trans (sum_axis_le R hf μ)
  have a2 : ∑ i ∈ Finset.range n, f (along (along y μ n) ν i, ν) ≤ linkSum R f :=
    (sum_injOn_le (φ := fun i ↦ along (along y μ n) ν i) (g := fun x ↦ f (x, ν))
      (along_injOn _ ν (hn ν)) (fun i hi ↦ (hR i (Finset.mem_range.mp hi) μ ν).2)
        fun _ ↦ hf _).trans (sum_axis_le R hf ν)
  have a3 : ∑ i ∈ Finset.range n, f (along (along y ν n) μ i, μ) ≤ linkSum R f :=
    (sum_injOn_le (φ := fun i ↦ along (along y ν n) μ i) (g := fun x ↦ f (x, μ))
      (along_injOn _ μ (hn μ)) (fun i hi ↦ (hR i (Finset.mem_range.mp hi) ν μ).2)
        fun _ ↦ hf _).trans (sum_axis_le R hf μ)
  have a4 : ∑ i ∈ Finset.range n, f (along y ν i, ν) ≤ linkSum R f :=
    (sum_injOn_le (φ := fun i ↦ along y ν i) (g := fun x ↦ f (x, ν)) (along_injOn y ν (hn ν))
      (fun i hi ↦ (hR i (Finset.mem_range.mp hi) ν μ).1) fun _ ↦ hf _).trans (sum_axis_le R hf ν)
  unfold rimSum
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith

theorem four_sq_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c),
    sq_nonneg (b - d), sq_nonneg (c - d)]

/-- The square of the sum over the boundary, by the inequality of Cauchy and Schwarz. -/
theorem sq_rimSum_le (f : Link4D N → ℝ) (y : Site4D N) (μ ν : Fin 4) (n : ℕ) :
    rimSum f y μ ν n ^ 2 ≤ 4 * n * rimSum (fun e ↦ f e ^ 2) y μ ν n := by
  unfold rimSum
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  rw [Finset.card_range]
  have h : ∑ i ∈ Finset.range n, (f (along y μ i, μ) + f (along (along y μ n) ν i, ν) +
      f (along (along y ν n) μ i, μ) + f (along y ν i, ν)) ^ 2 ≤
        4 * ∑ i ∈ Finset.range n, (f (along y μ i, μ) ^ 2 + f (along (along y μ n) ν i, ν) ^ 2 +
          f (along (along y ν n) μ i, μ) ^ 2 + f (along y ν i, ν) ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ four_sq_le _ _ _ _
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)).trans (le_of_eq (by ring))

/-- The sites of the blocks of different coarse sites are different. -/
theorem sum_block_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {C : Finset (Site4D Nc)} {R : Finset (Site4D Nf)} {θ : Site4D Nf → Site4D Nf}
    (hθ : Function.Injective θ) (h : ∀ y ∈ C, ∀ η, θ (blockSite4D y η) ∈ R)
    {g : Site4D Nf → ℝ} (hg : ∀ z, 0 ≤ g z) :
    ∑ y ∈ C, ∑ η : Fin 4 → Bool, g (θ (blockSite4D y η)) ≤ ∑ z ∈ R, g z := by
  classical
  have e := Finset.sum_product' C (Finset.univ : Finset (Fin 4 → Bool))
    fun y η ↦ g (θ (blockSite4D y η))
  refine e.symm.le.trans ?_
  exact sum_injOn_le (φ := fun p : Site4D Nc × (Fin 4 → Bool) ↦ θ (blockSite4D p.1 p.2))
    (hθ.comp (blockSiteEquiv hNf).injective).injOn
      (fun p hp ↦ h p.1 (Finset.mem_product.mp hp).1 p.2) hg

theorem mean_sq_add_le {ι : Type*} (s : Finset ι) {c A B : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A)
    (hB : 0 ≤ B) {u v : ι → ℝ} (h1 : c * ∑ i ∈ s, u i ^ 2 ≤ A ^ 2)
    (h2 : c * ∑ i ∈ s, v i ^ 2 ≤ B ^ 2) : c * ∑ i ∈ s, (u i + v i) ^ 2 ≤ (A + B) ^ 2 := by
  have h4 : (c * ∑ i ∈ s, u i * v i) ^ 2 ≤ (A * B) ^ 2 := by
    calc (c * ∑ i ∈ s, u i * v i) ^ 2 = c ^ 2 * (∑ i ∈ s, u i * v i) ^ 2 := mul_pow _ _ _
      _ ≤ c ^ 2 * ((∑ i ∈ s, u i ^ 2) * ∑ i ∈ s, v i ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq s u v) (sq_nonneg c)
      _ = (c * ∑ i ∈ s, u i ^ 2) * (c * ∑ i ∈ s, v i ^ 2) := by ring
      _ ≤ A ^ 2 * B ^ 2 := mul_le_mul h1 h2
          (mul_nonneg hc (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (sq_nonneg A)
      _ = (A * B) ^ 2 := (mul_pow A B 2).symm
  have h6 := (le_abs_self _).trans (abs_le_of_sq_le_sq h4 (mul_nonneg hA hB))
  have e : c * ∑ i ∈ s, (u i + v i) ^ 2 =
      c * ∑ i ∈ s, u i ^ 2 + 2 * (c * ∑ i ∈ s, u i * v i) + c * ∑ i ∈ s, v i ^ 2 := by
    have k : ∀ i ∈ s, (u i + v i) ^ 2 = u i ^ 2 + 2 * (u i * v i) + v i ^ 2 := fun i _ ↦ by ring
    rw [Finset.sum_congr rfl k, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [e]
  nlinarith

/-- **(6) `sqrt_mean_le_of_three`.** The inequality of Minkowski for three parts. -/
theorem sqrt_mean_le_of_three {ι : Type*} (s : Finset ι) {c A B D : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hD : 0 ≤ D) {f u v w : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i)
    (h : ∀ i ∈ s, f i ≤ u i + v i + w i) (h1 : c * ∑ i ∈ s, u i ^ 2 ≤ A ^ 2)
    (h2 : c * ∑ i ∈ s, v i ^ 2 ≤ B ^ 2) (h3 : c * ∑ i ∈ s, w i ^ 2 ≤ D ^ 2) :
    Real.sqrt (c * ∑ i ∈ s, f i ^ 2) ≤ A + B + D := by
  have k := mean_sq_add_le s hc (add_nonneg hA hB) hD (mean_sq_add_le s hc hA hB h1 h2) h3
  have k2 : c * ∑ i ∈ s, f i ^ 2 ≤ (A + B + D) ^ 2 := (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i hi ↦ pow_le_pow_left₀ (hf i hi) (h i hi) 2) hc).trans k
  exact (Real.sqrt_le_sqrt k2).trans
    (le_of_eq (Real.sqrt_sq (add_nonneg (add_nonneg hA hB) hD)))

theorem num_noise (k : ℕ) :
    (1 / 16 : ℝ) ^ k * (4 * 2 ^ k * (4 * 2 ^ k)) = (4 * (1 / 2) ^ k) ^ 2 := by
  have h : (1 / 16 : ℝ) ^ k * (2 ^ k * 2 ^ k) = ((1 / 2) ^ k) ^ 2 := by
    rw [← mul_pow, ← mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
    norm_num
  calc (1 / 16 : ℝ) ^ k * (4 * 2 ^ k * (4 * 2 ^ k)) =
        16 * ((1 / 16 : ℝ) ^ k * (2 ^ k * 2 ^ k)) := by ring
    _ = (4 * (1 / 2) ^ k) ^ 2 := by
        rw [h]
        ring

theorem num_spread (k : ℕ) : (1 / 16 : ℝ) ^ k * (2 ^ k * 2 ^ k * 2 ^ k) ≤ ((3 / 4) ^ k) ^ 2 := by
  have h : (1 / 16 : ℝ) ^ k * (2 ^ k * 2 ^ k * 2 ^ k) = (1 / 2) ^ k := by
    rw [← mul_pow, ← mul_pow, ← mul_pow]
    norm_num
  rw [h, ← pow_mul, mul_comm k 2, pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) k

theorem sum_half_le (t : ℕ) : ∑ i ∈ Finset.range t, (1 / 2 : ℝ) ^ i ≤ 2 := by
  have h : ∑ i ∈ Finset.range t, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2) ^ t := by
    induction t with
    | zero => norm_num
    | succ t ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  have h2 : (0 : ℝ) ≤ (1 / 2) ^ t := by positivity
  rw [h]
  linarith

theorem sum_three_quarters_le (t : ℕ) : ∑ i ∈ Finset.range t, (3 / 4 : ℝ) ^ i ≤ 4 := by
  have h : ∑ i ∈ Finset.range t, (3 / 4 : ℝ) ^ i = 4 - 4 * (3 / 4) ^ t := by
    induction t with
    | zero => norm_num
    | succ t ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  have h2 : (0 : ℝ) ≤ (3 / 4) ^ t := by positivity
  rw [h]
  linarith

theorem dist_along_le [∀ μ, NeZero (N μ)] (x z : Site4D N) (μ : Fin 4) (n : ℕ) :
    siteInfDist (along x μ n) z ≤ siteInfDist x z + n := by
  induction n with
  | zero => exact (congrArg (fun y ↦ siteInfDist y z) (along_zero x μ)).le
  | succ n ih =>
    rw [along_succ]
    have k1 := siteInfDist_triangle (shiftSite4D (along x μ n) μ) (along x μ n) z
    have k2 := siteInfDist_shiftSite4D_le_one (along x μ n) μ
    rw [siteInfDist_symm] at k2
    omega

end Sums

/-! ### 7. The cone of the levels below a site -/

section Cone

variable (N : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (N k μ)]

/-- The corner, at the level `j`, of a site of the level zero. -/
def cornerAt (P : Site4D (N 0)) : (j : ℕ) → Site4D (N j)
  | 0 => P
  | j + 1 => dblSite4D (Nf := N (j + 1)) (cornerAt P j)

/-- The site of the level zero whose cell holds a site of the level `j`. -/
def cellAt (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) : (j : ℕ) → Site4D (N j) → Site4D (N 0)
  | 0 => fun x ↦ x
  | j + 1 => fun x ↦ cellAt hN j (fineBlock4D (hN j) x)

theorem cellAt_dist (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (P : Site4D (N 0)) :
    ∀ (j : ℕ) (x : Site4D (N j)),
      2 ^ j * siteInfDist (cellAt N hN j x) P + 1 ≤ siteInfDist x (cornerAt N P j) + 2 ^ j := by
  intro j
  induction j with
  | zero =>
    intro x
    change 2 ^ 0 * siteInfDist x P + 1 ≤ siteInfDist x P + 2 ^ 0
    exact le_of_eq (by rw [pow_zero, one_mul])
  | succ j ih =>
    intro x
    have k1 := ih (fineBlock4D (hN j) x)
    have k2 := siteInfDist_fineBlock4D_le_half_add_one (hN j) x
      (dblSite4D (Nf := N (j + 1)) (cornerAt N P j))
    rw [fineBlock4D_dblSite4D] at k2
    change 2 ^ (j + 1) * siteInfDist (cellAt N hN j (fineBlock4D (hN j) x)) P + 1 ≤
      siteInfDist x (dblSite4D (Nf := N (j + 1)) (cornerAt N P j)) + 2 ^ (j + 1)
    have k3 : 2 ^ (j + 1) * siteInfDist (cellAt N hN j (fineBlock4D (hN j) x)) P =
        2 * (2 ^ j * siteInfDist (cellAt N hN j (fineBlock4D (hN j) x)) P) := by ring
    rw [k3, pow_succ]
    omega

theorem two_pow_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) :
    ∀ (j : ℕ) (κ : Fin 4), 2 ^ j ≤ N j κ := by
  intro j
  induction j with
  | zero => exact fun κ ↦ Nat.one_le_iff_ne_zero.mpr (NeZero.ne (N 0 κ))
  | succ j ih =>
    intro κ
    rw [hN, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (ih κ)

/-- **(7) `cone`.** The sites of the level `j` at which a square of the side `2 ^ k` may start: they
are within `6 · 2 ^ j - 1 - 5 · 2 ^ k` steps of the corner of `P`. -/
def cone (P : Site4D (N 0)) (j k : ℕ) : Finset (Site4D (N j)) :=
  Finset.univ.filter fun y ↦ siteInfDist y (cornerAt N P j) + 5 * 2 ^ k + 1 ≤ 6 * 2 ^ j

/-- The sites of the level `j` within `6 · 2 ^ j - 5` steps of the corner of `P`. -/
def wide (P : Site4D (N 0)) (j : ℕ) : Finset (Site4D (N j)) :=
  Finset.univ.filter fun y ↦ siteInfDist y (cornerAt N P j) + 5 ≤ 6 * 2 ^ j

variable {N}

theorem block_mem_cone (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) {P : Site4D (N 0)} {j k : ℕ}
    {y : Site4D (N j)} (hy : y ∈ cone N P j k) (η : Fin 4 → Bool) :
    blockSite4D (Nf := N (j + 1)) y η ∈ cone N P (j + 1) (k + 1) := by
  have h := (Finset.mem_filter.mp hy).2
  have k1 := siteInfDist_le_two_mul_fineBlock4D_add_one (hN j)
    (blockSite4D (Nf := N (j + 1)) y η) (dblSite4D (Nf := N (j + 1)) (cornerAt N P j))
  rw [fineBlock4D_blockSite4D, fineBlock4D_dblSite4D] at k1
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  change siteInfDist (blockSite4D (Nf := N (j + 1)) y η)
    (dblSite4D (Nf := N (j + 1)) (cornerAt N P j)) + 5 * 2 ^ (k + 1) + 1 ≤ 6 * 2 ^ (j + 1)
  have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  have e2 : 2 ^ (j + 1) = 2 * 2 ^ j := pow_succ' 2 j
  omega

theorem rimIn_wide {P : Site4D (N 0)} {j k : ℕ} {y : Site4D (N j)} (hy : y ∈ cone N P j k) :
    RimIn (wide N P j) (2 ^ k) y := by
  intro i hi κ κ'
  have h := (Finset.mem_filter.mp hy).2
  have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have k1 := dist_along_le y (cornerAt N P j) κ i
  have k2 := dist_along_le (along y κ (2 ^ k)) (cornerAt N P j) κ' i
  have k3 := dist_along_le y (cornerAt N P j) κ (2 ^ k)
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩

theorem block_mem_cone_zero (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) {P : Site4D (N 0)} {j : ℕ}
    {x : Site4D (N j)} (hx : x ∈ wide N P j) (η : Fin 4 → Bool) (κ : Fin 4) :
    blockSite4D (Nf := N (j + 1)) x η ∈ cone N P (j + 1) 0 ∧
      shiftSite4D (blockSite4D (Nf := N (j + 1)) x η) κ ∈ cone N P (j + 1) 0 := by
  have h := (Finset.mem_filter.mp hx).2
  have k1 := siteInfDist_le_two_mul_fineBlock4D_add_one (hN j)
    (blockSite4D (Nf := N (j + 1)) x η) (dblSite4D (Nf := N (j + 1)) (cornerAt N P j))
  rw [fineBlock4D_blockSite4D, fineBlock4D_dblSite4D] at k1
  have k2 := siteInfDist_triangle (shiftSite4D (blockSite4D (Nf := N (j + 1)) x η) κ)
    (blockSite4D (Nf := N (j + 1)) x η) (dblSite4D (Nf := N (j + 1)) (cornerAt N P j))
  have k3 := siteInfDist_shiftSite4D_le_one (blockSite4D (Nf := N (j + 1)) x η) κ
  rw [siteInfDist_symm] at k3
  have e2 : 2 ^ (j + 1) = 2 * 2 ^ j := pow_succ' 2 j
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  · change siteInfDist (blockSite4D (Nf := N (j + 1)) x η)
      (dblSite4D (Nf := N (j + 1)) (cornerAt N P j)) + 5 * 1 + 1 ≤ 6 * 2 ^ (j + 1)
    omega
  · change siteInfDist (shiftSite4D (blockSite4D (Nf := N (j + 1)) x η) κ)
      (dblSite4D (Nf := N (j + 1)) (cornerAt N P j)) + 5 * 1 + 1 ≤ 6 * 2 ^ (j + 1)
    omega

/-- The doubled site of a site of `wide`, and the doubled site of its neighbour. -/
theorem dbl_mem_cone_zero (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) {P : Site4D (N 0)} {j : ℕ}
    {x : Site4D (N j)} (hx : x ∈ wide N P j) (κ : Fin 4) :
    dblSite4D (Nf := N (j + 1)) x ∈ cone N P (j + 1) 0 ∧
      dblSite4D (Nf := N (j + 1)) (shiftSite4D x κ) ∈ cone N P (j + 1) 0 := by
  have h := (Finset.mem_filter.mp hx).2
  have k1 := siteInfDist_le_two_mul_fineBlock4D_add_one (hN j)
    (dblSite4D (Nf := N (j + 1)) x) (dblSite4D (Nf := N (j + 1)) (cornerAt N P j))
  rw [fineBlock4D_dblSite4D, fineBlock4D_dblSite4D] at k1
  have k2 := siteInfDist_le_two_mul_fineBlock4D_add_one (hN j)
    (dblSite4D (Nf := N (j + 1)) (shiftSite4D x κ))
      (dblSite4D (Nf := N (j + 1)) (cornerAt N P j))
  rw [fineBlock4D_dblSite4D, fineBlock4D_dblSite4D] at k2
  have k3 := siteInfDist_triangle (shiftSite4D x κ) x (cornerAt N P j)
  have k4 := siteInfDist_shiftSite4D_le_one x κ
  rw [siteInfDist_symm] at k4
  have e2 : 2 ^ (j + 1) = 2 * 2 ^ j := pow_succ' 2 j
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  · change siteInfDist (dblSite4D (Nf := N (j + 1)) x)
      (dblSite4D (Nf := N (j + 1)) (cornerAt N P j)) + 5 * 1 + 1 ≤ 6 * 2 ^ (j + 1)
    omega
  · change siteInfDist (dblSite4D (Nf := N (j + 1)) (shiftSite4D x κ))
      (dblSite4D (Nf := N (j + 1)) (cornerAt N P j)) + 5 * 1 + 1 ≤ 6 * 2 ^ (j + 1)
    omega

theorem quarter_mem_cone {P : Site4D (N 0)} {j k : ℕ} {y : Site4D (N j)}
    (hy : y ∈ cone N P j (k + 1)) (κ κ' : Fin 4) :
    y ∈ cone N P j k ∧ along y κ (2 ^ k) ∈ cone N P j k ∧
      along (along y κ (2 ^ k)) κ' (2 ^ k) ∈ cone N P j k := by
  have h := (Finset.mem_filter.mp hy).2
  have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  have k1 := dist_along_le y (cornerAt N P j) κ (2 ^ k)
  have k2 := dist_along_le (along y κ (2 ^ k)) (cornerAt N P j) κ' (2 ^ k)
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩

/-- **(7) `sum_cones_le`.** A site of the level `j` lies in the cones of at most `13 ^ 4` sites of
the level zero, at every level. -/
theorem sum_cones_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (j : ℕ)
    {X : Site4D (N 0) → Finset (Site4D (N j))}
    (hX : ∀ P, ∀ z ∈ X P, siteInfDist z (cornerAt N P j) + 4 ≤ 6 * 2 ^ j)
    {g : Site4D (N j) → ℝ} (hg : ∀ z, 0 ≤ g z) :
    ∑ P, ∑ z ∈ X P, g z ≤ 13 ^ 4 * ∑ z, g z := by
  classical
  have h1 : ∀ P, ∑ z ∈ X P, g z = ∑ z, if z ∈ X P then g z else 0 := fun P ↦ by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp only [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hg z)
  have h2 : (Finset.univ.filter fun P ↦ z ∈ X P) ⊆
      Finset.univ.filter fun P ↦ siteInfDist (cellAt N hN j z) P ≤ 6 := fun P hP ↦ by
    have k1 := hX P z (Finset.mem_filter.mp hP).2
    have k2 := cellAt_dist N hN P j z
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hc
    have k3 : 2 ^ j * 7 ≤ 2 ^ j * siteInfDist (cellAt N hN j z) P :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have h3 := (Finset.card_le_card h2).trans (card_ball_siteInfDist_le (cellAt N hN j z) 6)
  have h4 : ((Finset.univ.filter fun P ↦ z ∈ X P).card : ℝ) ≤ (((2 * 6 + 1) ^ 4 : ℕ) : ℝ) :=
    Nat.cast_le.mpr h3
  exact h4.trans (by norm_num)

end Cone

/-! ### 8. The numbers of the levels, and the energy of a chain -/

section Chain

variable (N : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (N k μ)] {G : Type*} [Group G] {M : Type*}
  [NormedRing M]

/-- **(8) `plaqs`.** The sum of the squares of the plaquettes of the level `j` in the cone of `P`,
over the ordered pairs of axes. -/
def plaqs (ρ : G →* M) (W : (j : ℕ) → Link4D (N j) → G) (P : Site4D (N 0)) (j : ℕ) : ℝ :=
  ∑ z ∈ cone N P j 0, ∑ κ : Fin 4, ∑ κ' : Fin 4, cell ρ (W j) z κ κ' ^ 2

/-- **(8) `noise`.** The sum of the squares of the noise of the level `j` over the links in the cone
of `P`. -/
def noise (m : (j : ℕ) → Link4D (N j) → ℝ) (P : Site4D (N 0)) (j : ℕ) : ℝ :=
  linkSum (wide N P j) fun e ↦ m j e ^ 2

/-- The sum of the squares of the products round the squares of the side `2 ^ k` at the level `j` in
the cone of `P`, in the plane of `μ` and `ν`. -/
def squares (ρ : G →* M) (W : (j : ℕ) → Link4D (N j) → G) (P : Site4D (N 0)) (j k : ℕ)
    (μ ν : Fin 4) : ℝ :=
  ∑ y ∈ cone N P j k, offOne ρ (squareHol (W j) y μ ν (2 ^ k)) ^ 2

/-- **(8) `level`.** The square mean of the products round the squares of the side `2 ^ k`, in the
unit of the area of the square. -/
def level (ρ : G →* M) (W : (j : ℕ) → Link4D (N j) → G) (P : Site4D (N 0)) (j k : ℕ)
    (μ ν : Fin 4) : ℝ :=
  Real.sqrt ((1 / 16) ^ k * squares N ρ W P j k μ ν)

variable {N}

theorem plaqs_nonneg (ρ : G →* M) (W : (j : ℕ) → Link4D (N j) → G) (P : Site4D (N 0)) (j : ℕ) :
    0 ≤ plaqs N ρ W P j :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem noise_nonneg (m : (j : ℕ) → Link4D (N j) → ℝ) (P : Site4D (N 0)) (j : ℕ) :
    0 ≤ noise N m P j := linkSum_nonneg _ fun _ ↦ sq_nonneg _

theorem squares_nonneg (ρ : G →* M) (W : (j : ℕ) → Link4D (N j) → G) (P : Site4D (N 0))
    (j k : ℕ) (μ ν : Fin 4) : 0 ≤ squares N ρ W P j k μ ν :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem level_sq (ρ : G →* M) (W : (j : ℕ) → Link4D (N j) → G) (P : Site4D (N 0)) (j k : ℕ)
    (μ ν : Fin 4) : level N ρ W P j k μ ν ^ 2 = (1 / 16) ^ k * squares N ρ W P j k μ ν :=
  Real.sq_sqrt (mul_nonneg (by positivity) (squares_nonneg ρ W P j k μ ν))

/-- The sums over the axes and over the sites may be taken in either order. -/
theorem sum_axes_eq (ρ : G →* M) (W : (j : ℕ) → Link4D (N j) → G) (P : Site4D (N 0)) (j : ℕ) :
    ∑ κ : Fin 4, ∑ κ' : Fin 4, ∑ z ∈ cone N P j 0, cell ρ (W j) z κ κ' ^ 2 = plaqs N ρ W P j := by
  unfold plaqs
  rw [Finset.sum_comm (s := cone N P j 0)]
  exact Finset.sum_congr rfl fun κ _ ↦ Finset.sum_comm.symm

theorem sq_sum_sum_le (f : Fin 4 → Fin 4 → ℝ) :
    (∑ ν, ∑ κ, f ν κ) ^ 2 ≤ 16 * ∑ ν, ∑ κ, f ν κ ^ 2 := by
  have a1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4)))
    (f := fun ν ↦ ∑ κ, f ν κ)
  have a2 : ∀ ν, (∑ κ, f ν κ) ^ 2 ≤ 4 * ∑ κ, f ν κ ^ 2 := fun ν ↦ by
    have b := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4))) (f := fun κ ↦ f ν κ)
    rw [Finset.card_univ, Fintype.card_fin] at b
    push_cast at b
    exact b
  have a3 := Finset.sum_le_sum fun ν (_ : ν ∈ (Finset.univ : Finset (Fin 4))) ↦ a2 ν
  rw [← Finset.mul_sum] at a3
  rw [Finset.card_univ, Fintype.card_fin] at a1
  push_cast at a1
  linarith

/-- **(8) `linkSum_nearCost_le`.** The spreads of the paths at the level `j` are paid by the
plaquettes of the level `j + 1`. -/
theorem linkSum_nearCost_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (ρ : G →* M)
    (W : (j : ℕ) → Link4D (N j) → G) (P : Site4D (N 0)) (j : ℕ) :
    linkSum (wide N P j) (fun ℓ ↦ (2 * nearCost ρ (W (j + 1)) ℓ) ^ 2) ≤
      1024 * plaqs N ρ W P (j + 1) := by
  have h1 : ∀ (x : Site4D (N j)) (κ : Fin 4), (2 * nearCost ρ (W (j + 1)) (x, κ)) ^ 2 ≤
      512 * ∑ ν : Fin 4, ∑ η : Fin 4 → Bool,
        (cell ρ (W (j + 1)) (blockSite4D (Nf := N (j + 1)) x η) κ ν ^ 2 +
          cell ρ (W (j + 1)) (shiftSite4D (blockSite4D (Nf := N (j + 1)) x η) κ) κ ν ^ 2) :=
    fun x κ ↦ by
      have a1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4)))
        (f := fun ν ↦ ∑ η : Fin 4 → Bool,
          pairCost ρ (W (j + 1)) (blockSite4D (Nf := N (j + 1)) x η) κ ν)
      have a2 : ∀ ν : Fin 4, (∑ η : Fin 4 → Bool,
          pairCost ρ (W (j + 1)) (blockSite4D (Nf := N (j + 1)) x η) κ ν) ^ 2 ≤
            32 * ∑ η : Fin 4 → Bool,
              (cell ρ (W (j + 1)) (blockSite4D (Nf := N (j + 1)) x η) κ ν ^ 2 +
                cell ρ (W (j + 1)) (shiftSite4D (blockSite4D (Nf := N (j + 1)) x η) κ) κ ν ^ 2) :=
        fun ν ↦ by
          have b1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4 → Bool)))
            (f := fun η ↦ pairCost ρ (W (j + 1)) (blockSite4D (Nf := N (j + 1)) x η) κ ν)
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at b1
          have b2 : ∑ η : Fin 4 → Bool,
              pairCost ρ (W (j + 1)) (blockSite4D (Nf := N (j + 1)) x η) κ ν ^ 2 ≤
                2 * ∑ η : Fin 4 → Bool,
                  (cell ρ (W (j + 1)) (blockSite4D (Nf := N (j + 1)) x η) κ ν ^ 2 +
                    cell ρ (W (j + 1)) (shiftSite4D (blockSite4D (Nf := N (j + 1)) x η) κ) κ ν ^
                      2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun η _ ↦ ?_
            unfold pairCost
            nlinarith [sq_nonneg (cell ρ (W (j + 1)) (blockSite4D (Nf := N (j + 1)) x η) κ ν -
              cell ρ (W (j + 1)) (shiftSite4D (blockSite4D (Nf := N (j + 1)) x η) κ) κ ν)]
          push_cast at b1
          linarith
      have a3 := Finset.sum_le_sum fun ν (_ : ν ∈ (Finset.univ : Finset (Fin 4))) ↦ a2 ν
      rw [← Finset.mul_sum] at a3
      rw [Finset.card_univ, Fintype.card_fin] at a1
      push_cast at a1
      have e : (2 * nearCost ρ (W (j + 1)) (x, κ)) ^ 2 = 4 * (∑ ν : Fin 4, ∑ η : Fin 4 → Bool,
          pairCost ρ (W (j + 1)) (blockSite4D (Nf := N (j + 1)) x η) κ ν) ^ 2 := by
        change (2 * ∑ ν : Fin 4, ∑ η : Fin 4 → Bool,
          pairCost ρ (W (j + 1)) (blockSite4D (Nf := N (j + 1)) x η) κ ν) ^ 2 = _
        ring
      rw [e]
      linarith
  have h2 : ∀ κ ν : Fin 4, ∑ x ∈ wide N P j, ∑ η : Fin 4 → Bool,
      (cell ρ (W (j + 1)) (blockSite4D (Nf := N (j + 1)) x η) κ ν ^ 2 +
        cell ρ (W (j + 1)) (shiftSite4D (blockSite4D (Nf := N (j + 1)) x η) κ) κ ν ^ 2) ≤
          2 * ∑ z ∈ cone N P (j + 1) 0, cell ρ (W (j + 1)) z κ ν ^ 2 := fun κ ν ↦ by
    have a1 : ∑ x ∈ wide N P j, ∑ η : Fin 4 → Bool,
        cell ρ (W (j + 1)) (blockSite4D (Nf := N (j + 1)) x η) κ ν ^ 2 ≤
          ∑ z ∈ cone N P (j + 1) 0, cell ρ (W (j + 1)) z κ ν ^ 2 :=
      sum_block_le (hN j) (θ := fun z ↦ z) (fun _ _ h ↦ h)
        (fun y hy η ↦ (block_mem_cone_zero hN hy η κ).1)
          (g := fun z ↦ cell ρ (W (j + 1)) z κ ν ^ 2) fun _ ↦ sq_nonneg _
    have a2 : ∑ x ∈ wide N P j, ∑ η : Fin 4 → Bool,
        cell ρ (W (j + 1)) (shiftSite4D (blockSite4D (Nf := N (j + 1)) x η) κ) κ ν ^ 2 ≤
          ∑ z ∈ cone N P (j + 1) 0, cell ρ (W (j + 1)) z κ ν ^ 2 :=
      sum_block_le (hN j) (θ := fun z ↦ shiftSite4D z κ) (shift_injective κ)
        (fun y hy η ↦ (block_mem_cone_zero hN hy η κ).2)
          (g := fun z ↦ cell ρ (W (j + 1)) z κ ν ^ 2) fun _ ↦ sq_nonneg _
    simp only [Finset.sum_add_distrib]
    linarith
  have e1 : ∑ x ∈ wide N P j, ∑ κ : Fin 4, 512 * ∑ ν : Fin 4, ∑ η : Fin 4 → Bool,
      (cell ρ (W (j + 1)) (blockSite4D (Nf := N (j + 1)) x η) κ ν ^ 2 +
        cell ρ (W (j + 1)) (shiftSite4D (blockSite4D (Nf := N (j + 1)) x η) κ) κ ν ^ 2) =
      512 * ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x ∈ wide N P j, ∑ η : Fin 4 → Bool,
        (cell ρ (W (j + 1)) (blockSite4D (Nf := N (j + 1)) x η) κ ν ^ 2 +
          cell ρ (W (j + 1)) (shiftSite4D (blockSite4D (Nf := N (j + 1)) x η) κ) κ ν ^ 2) := by
    simp only [← Finset.mul_sum]
    rw [Finset.sum_comm]
    exact congrArg (fun t : ℝ ↦ 512 * t) (Finset.sum_congr rfl fun κ _ ↦ Finset.sum_comm)
  have e2 : ∑ κ : Fin 4, ∑ ν : Fin 4, 2 * ∑ z ∈ cone N P (j + 1) 0,
      cell ρ (W (j + 1)) z κ ν ^ 2 = 2 * plaqs N ρ W P (j + 1) := by
    simp only [← Finset.mul_sum]
    rw [sum_axes_eq]
  have h3 : linkSum (wide N P j) (fun ℓ ↦ (2 * nearCost ρ (W (j + 1)) ℓ) ^ 2) ≤
      ∑ x ∈ wide N P j, ∑ κ : Fin 4, 512 * ∑ ν : Fin 4, ∑ η : Fin 4 → Bool,
        (cell ρ (W (j + 1)) (blockSite4D (Nf := N (j + 1)) x η) κ ν ^ 2 +
          cell ρ (W (j + 1)) (shiftSite4D (blockSite4D (Nf := N (j + 1)) x η) κ) κ ν ^ 2) :=
    Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun κ _ ↦ h1 x κ
  have h4 : ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x ∈ wide N P j, ∑ η : Fin 4 → Bool,
      (cell ρ (W (j + 1)) (blockSite4D (Nf := N (j + 1)) x η) κ ν ^ 2 +
        cell ρ (W (j + 1)) (shiftSite4D (blockSite4D (Nf := N (j + 1)) x η) κ) κ ν ^ 2) ≤
      ∑ κ : Fin 4, ∑ ν : Fin 4, 2 * ∑ z ∈ cone N P (j + 1) 0, cell ρ (W (j + 1)) z κ ν ^ 2 :=
    Finset.sum_le_sum fun κ _ ↦ Finset.sum_le_sum fun ν _ ↦ h2 κ ν
  rw [e1] at h3
  rw [e2] at h4
  linarith

/-- **(8) `linkSum_endCost_le`.** The plaquettes of the detours at the level `j` are paid by those
of the level `j + 1`. -/
theorem linkSum_endCost_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (ρ : G →* M)
    (W : (j : ℕ) → Link4D (N j) → G) (P : Site4D (N 0)) (j : ℕ) :
    linkSum (wide N P j) (fun ℓ ↦ (2 * endCost ρ (W (j + 1)) ℓ) ^ 2) ≤
      1024 * plaqs N ρ W P (j + 1) := by
  have hi : Function.Injective fun x : Site4D (N j) ↦ dblSite4D (Nf := N (j + 1)) x :=
    fun a b h ↦ by
      have h2 : blockSite4D (Nf := N (j + 1)) a (fun _ ↦ false) =
          blockSite4D b fun _ ↦ false := by
        rw [blockSite4D_zeroParity, blockSite4D_zeroParity]
        exact h
      exact congrArg Prod.fst ((blockSiteEquiv (hN j)).injective
        (a₁ := (a, fun _ ↦ false)) (a₂ := (b, fun _ ↦ false)) h2)
  have h1 : ∀ (x : Site4D (N j)) (κ : Fin 4), (2 * endCost ρ (W (j + 1)) (x, κ)) ^ 2 ≤
      128 * ∑ ν : Fin 4, ∑ κ' : Fin 4, (cell ρ (W (j + 1)) (dblSite4D x) ν κ' ^ 2 +
        cell ρ (W (j + 1)) (dblSite4D (shiftSite4D x κ)) ν κ' ^ 2) := fun x κ ↦ by
    have b1 := sq_sum_sum_le fun ν κ' ↦ cell ρ (W (j + 1)) (dblSite4D x) ν κ' +
      cell ρ (W (j + 1)) (dblSite4D (shiftSite4D x κ)) ν κ'
    have b2 : ∑ ν : Fin 4, ∑ κ' : Fin 4, (cell ρ (W (j + 1)) (dblSite4D x) ν κ' +
        cell ρ (W (j + 1)) (dblSite4D (shiftSite4D x κ)) ν κ') ^ 2 ≤
          2 * ∑ ν : Fin 4, ∑ κ' : Fin 4, (cell ρ (W (j + 1)) (dblSite4D x) ν κ' ^ 2 +
            cell ρ (W (j + 1)) (dblSite4D (shiftSite4D x κ)) ν κ' ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ν _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun κ' _ ↦ ?_
      nlinarith [sq_nonneg (cell ρ (W (j + 1)) (dblSite4D x) ν κ' -
        cell ρ (W (j + 1)) (dblSite4D (shiftSite4D x κ)) ν κ')]
    have e : (2 * endCost ρ (W (j + 1)) (x, κ)) ^ 2 = 4 * (∑ ν : Fin 4, ∑ κ' : Fin 4,
        (cell ρ (W (j + 1)) (dblSite4D x) ν κ' +
          cell ρ (W (j + 1)) (dblSite4D (shiftSite4D x κ)) ν κ')) ^ 2 := by
      change (2 * ∑ ν : Fin 4, ∑ κ' : Fin 4, (cell ρ (W (j + 1)) (dblSite4D x) ν κ' +
        cell ρ (W (j + 1)) (dblSite4D (shiftSite4D x κ)) ν κ')) ^ 2 = _
      ring
    rw [e]
    linarith
  have h2 : ∀ κ ν κ' : Fin 4, ∑ x ∈ wide N P j, (cell ρ (W (j + 1)) (dblSite4D x) ν κ' ^ 2 +
      cell ρ (W (j + 1)) (dblSite4D (shiftSite4D x κ)) ν κ' ^ 2) ≤
        2 * ∑ z ∈ cone N P (j + 1) 0, cell ρ (W (j + 1)) z ν κ' ^ 2 := fun κ ν κ' ↦ by
    have a1 : ∑ x ∈ wide N P j, cell ρ (W (j + 1)) (dblSite4D x) ν κ' ^ 2 ≤
        ∑ z ∈ cone N P (j + 1) 0, cell ρ (W (j + 1)) z ν κ' ^ 2 :=
      sum_injOn_le (φ := fun x : Site4D (N j) ↦ dblSite4D (Nf := N (j + 1)) x)
        (g := fun z ↦ cell ρ (W (j + 1)) z ν κ' ^ 2) hi.injOn
          (fun x hx ↦ (dbl_mem_cone_zero hN hx κ).1) fun _ ↦ sq_nonneg _
    have a2 : ∑ x ∈ wide N P j, cell ρ (W (j + 1)) (dblSite4D (shiftSite4D x κ)) ν κ' ^ 2 ≤
        ∑ z ∈ cone N P (j + 1) 0, cell ρ (W (j + 1)) z ν κ' ^ 2 :=
      sum_injOn_le (φ := fun x : Site4D (N j) ↦ dblSite4D (Nf := N (j + 1)) (shiftSite4D x κ))
        (g := fun z ↦ cell ρ (W (j + 1)) z ν κ' ^ 2) (hi.comp (shift_injective κ)).injOn
          (fun x hx ↦ (dbl_mem_cone_zero hN hx κ).2) fun _ ↦ sq_nonneg _
    rw [Finset.sum_add_distrib]
    linarith
  have h3 : linkSum (wide N P j) (fun ℓ ↦ (2 * endCost ρ (W (j + 1)) ℓ) ^ 2) ≤
      ∑ x ∈ wide N P j, ∑ κ : Fin 4, 128 * ∑ ν : Fin 4, ∑ κ' : Fin 4,
        (cell ρ (W (j + 1)) (dblSite4D x) ν κ' ^ 2 +
          cell ρ (W (j + 1)) (dblSite4D (shiftSite4D x κ)) ν κ' ^ 2) :=
    Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun κ _ ↦ h1 x κ
  have e1 : ∑ x ∈ wide N P j, ∑ κ : Fin 4, 128 * ∑ ν : Fin 4, ∑ κ' : Fin 4,
      (cell ρ (W (j + 1)) (dblSite4D x) ν κ' ^ 2 +
        cell ρ (W (j + 1)) (dblSite4D (shiftSite4D x κ)) ν κ' ^ 2) =
      128 * ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ κ' : Fin 4, ∑ x ∈ wide N P j,
        (cell ρ (W (j + 1)) (dblSite4D x) ν κ' ^ 2 +
          cell ρ (W (j + 1)) (dblSite4D (shiftSite4D x κ)) ν κ' ^ 2) := by
    simp only [← Finset.mul_sum]
    rw [Finset.sum_comm]
    refine congrArg (fun t : ℝ ↦ 128 * t) (Finset.sum_congr rfl fun κ _ ↦ ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ν _ ↦ Finset.sum_comm
  have h4 : ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ κ' : Fin 4, ∑ x ∈ wide N P j,
      (cell ρ (W (j + 1)) (dblSite4D x) ν κ' ^ 2 +
        cell ρ (W (j + 1)) (dblSite4D (shiftSite4D x κ)) ν κ' ^ 2) ≤
      ∑ _κ : Fin 4, ∑ ν : Fin 4, ∑ κ' : Fin 4,
        2 * ∑ z ∈ cone N P (j + 1) 0, cell ρ (W (j + 1)) z ν κ' ^ 2 :=
    Finset.sum_le_sum fun κ _ ↦ Finset.sum_le_sum fun ν _ ↦ Finset.sum_le_sum fun κ' _ ↦
      h2 κ ν κ'
  have e2 : ∑ _κ : Fin 4, ∑ ν : Fin 4, ∑ κ' : Fin 4,
      2 * ∑ z ∈ cone N P (j + 1) 0, cell ρ (W (j + 1)) z ν κ' ^ 2 =
        8 * plaqs N ρ W P (j + 1) := by
    simp only [← Finset.mul_sum]
    rw [sum_axes_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [e1] at h3
  rw [e2] at h4
  linarith

/-- **(8) `linkSum_spread_le`.** The spreads of the paths at the level `j` are paid by the
plaquettes of the level `j + 1`. -/
theorem linkSum_spread_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (ρ : G →* M)
    (W : (j : ℕ) → Link4D (N j) → G) (P : Site4D (N 0)) (j : ℕ) :
    linkSum (wide N P j) (fun ℓ ↦ spread ρ (W (j + 1)) ℓ ^ 2) ≤
      4096 * plaqs N ρ W P (j + 1) := by
  have a1 := linkSum_nearCost_le hN ρ W P j
  have a2 := linkSum_endCost_le hN ρ W P j
  have a3 : linkSum (wide N P j) (fun ℓ ↦ spread ρ (W (j + 1)) ℓ ^ 2) ≤
      2 * linkSum (wide N P j) (fun ℓ ↦ (2 * nearCost ρ (W (j + 1)) ℓ) ^ 2) +
        2 * linkSum (wide N P j) fun ℓ ↦ (2 * endCost ρ (W (j + 1)) ℓ) ^ 2 := by
    unfold linkSum
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun κ _ ↦ ?_
    unfold spread
    nlinarith [sq_nonneg (2 * nearCost ρ (W (j + 1)) (x, κ) -
      2 * endCost ρ (W (j + 1)) (x, κ))]
  linarith

/-- **(8) `ChainSteps`.** WHAT THE CHAIN ASKS OF ITS STEPS, with two numbers `m j ℓ` and `δ j ℓ` at
every link of every level: a square of the level `j` goes through the step from the level `j + 1`
(`LoopStep`), and the squares of `δ j` over the links of a cone are paid by the plaquettes of the
level `j + 1` in this cone. -/
structure ChainSteps (ρ : G →* M) (W : (j : ℕ) → Link4D (N j) → G)
    (m δ : (j : ℕ) → Link4D (N j) → ℝ) (T : ℕ) : Prop where
  loop : ∀ j < T, LoopStep ρ (W (j + 1)) (W j) (m j) (δ j)
  pays : ∀ j < T, ∀ P, linkSum (wide N P j) (fun ℓ ↦ δ j ℓ ^ 2) ≤ 4096 * plaqs N ρ W P (j + 1)

theorem squares_zero_le (ρ : G →* M) (W : (j : ℕ) → Link4D (N j) → G) (P : Site4D (N 0)) (j : ℕ)
    (μ ν : Fin 4) : squares N ρ W P j 0 μ ν ≤ plaqs N ρ W P j :=
  Finset.sum_le_sum fun z _ ↦
    (Finset.single_le_sum (f := fun κ' ↦ cell ρ (W j) z μ κ' ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ ν)).trans
        (Finset.single_le_sum (f := fun κ ↦ ∑ κ' : Fin 4, cell ρ (W j) z κ κ' ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ μ))

/-- **(8) `level_step`.** ONE LEVEL TO THE NEXT: the squares of the side `2 ^ k` at the level `j`
are paid by those of the side `2 ^ (k + 1)` at the level `j + 1`, by the noise of the level `j`
with the factor `2 ^ (-k)` of a boundary against an area, and by the square of the spread with a
factor that falls with `k` as well. -/
theorem level_step (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) {ρ : G →* M}
    {W : (j : ℕ) → Link4D (N j) → G} {m δ : (j : ℕ) → Link4D (N j) → ℝ} {T : ℕ}
    (h : ChainSteps ρ W m δ T) (P : Site4D (N 0)) {j k : ℕ} (hj : j < T) (hkj : k ≤ j)
    (μ ν : Fin 4) :
    level N ρ W P j k μ ν ≤ level N ρ W P (j + 1) (k + 1) μ ν +
      4 * (1 / 2) ^ k * Real.sqrt (noise N m P j) +
        131072 * (3 / 4) ^ k * plaqs N ρ W P (j + 1) := by
  classical
  have hside : ∀ κ, 2 ^ k ≤ N j κ := fun κ ↦
    (Nat.pow_le_pow_right two_pos hkj).trans (two_pow_le N hN j κ)
  have hc : (0 : ℝ) ≤ (1 / 16) ^ k := by positivity
  have hcast : ((2 ^ k : ℕ) : ℝ) = 2 ^ k := by norm_num
  change Real.sqrt ((1 / 16) ^ k * ∑ y ∈ cone N P j k,
    offOne ρ (squareHol (W j) y μ ν (2 ^ k)) ^ 2) ≤ _
  refine sqrt_mean_le_of_three (cone N P j k) hc (Real.sqrt_nonneg _)
    (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
    (mul_nonneg (by positivity) (plaqs_nonneg _ _ _ _)) (fun y _ ↦ offOne_nonneg ρ _)
    (fun y _ ↦ h.loop j hj y μ ν (2 ^ k)) ?_ ?_ ?_
  · -- the squares of the next level
    have e : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
    have a1 : ∀ y ∈ cone N P j k, (1 / 16 * ∑ η : Fin 4 → Bool,
        offOne ρ (squareHol (W (j + 1)) (blockSite4D y η) μ ν (2 ^ k + 2 ^ k))) ^ 2 ≤
          1 / 16 * ∑ η : Fin 4 → Bool,
            offOne ρ (squareHol (W (j + 1)) (blockSite4D y η) μ ν (2 ^ k + 2 ^ k)) ^ 2 :=
      fun y _ ↦ by
        have b1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4 → Bool)))
          (f := fun η ↦ offOne ρ (squareHol (W (j + 1)) (blockSite4D y η) μ ν (2 ^ k + 2 ^ k)))
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at b1
        push_cast at b1
        rw [mul_pow]
        linarith
    have a2 : ∑ y ∈ cone N P j k, ∑ η : Fin 4 → Bool,
        offOne ρ (squareHol (W (j + 1)) (blockSite4D y η) μ ν (2 ^ k + 2 ^ k)) ^ 2 ≤
          ∑ z ∈ cone N P (j + 1) (k + 1),
            offOne ρ (squareHol (W (j + 1)) z μ ν (2 ^ k + 2 ^ k)) ^ 2 :=
      sum_block_le (hN j) (θ := fun z ↦ z) (fun _ _ h ↦ h)
        (fun y hy η ↦ block_mem_cone hN hy η)
          (g := fun z ↦ offOne ρ (squareHol (W (j + 1)) z μ ν (2 ^ k + 2 ^ k)) ^ 2)
            fun _ ↦ sq_nonneg _
    have a3 := Finset.sum_le_sum a1
    rw [← Finset.mul_sum] at a3
    change _ ≤ level N ρ W P (j + 1) (k + 1) μ ν ^ 2
    rw [level_sq, show ((1 : ℝ) / 16) ^ (k + 1) = (1 / 16) ^ k * (1 / 16) from pow_succ _ _,
      mul_assoc]
    refine mul_le_mul_of_nonneg_left (a3.trans ?_) hc
    unfold squares
    rw [e]
    linarith
  · -- the noise
    have b0 : ∀ e : Link4D (N j), 0 ≤ m j e ^ 2 := fun _ ↦ sq_nonneg _
    have b1 : ∑ y ∈ cone N P j k, rimSum (m j) y μ ν (2 ^ k) ^ 2 ≤
        4 * 2 ^ k * (4 * 2 ^ k * noise N m P j) := by
      have c1 := Finset.sum_le_sum fun y (_ : y ∈ cone N P j k) ↦
        sq_rimSum_le (m j) y μ ν (2 ^ k)
      rw [← Finset.mul_sum] at c1
      have c2 := sum_rimSum_le (C := cone N P j k) (R := wide N P j) (n := 2 ^ k)
        (fun y hy ↦ rimIn_wide hy) (f := fun e ↦ m j e ^ 2) b0 μ ν
      rw [hcast] at c1 c2
      exact c1.trans (mul_le_mul_of_nonneg_left c2 (by positivity))
    calc (1 / 16 : ℝ) ^ k * ∑ y ∈ cone N P j k, rimSum (m j) y μ ν (2 ^ k) ^ 2
        ≤ (1 / 16) ^ k * (4 * 2 ^ k * (4 * 2 ^ k * noise N m P j)) :=
          mul_le_mul_of_nonneg_left b1 hc
      _ = (1 / 16) ^ k * (4 * 2 ^ k * (4 * 2 ^ k)) * noise N m P j := by ring
      _ = (4 * (1 / 2) ^ k * Real.sqrt (noise N m P j)) ^ 2 := by
          rw [num_noise, mul_pow (4 * (1 / 2) ^ k), Real.sq_sqrt (noise_nonneg m P j)]
  · -- the spread
    obtain ⟨D, hD⟩ : ∃ D : ℝ, D = linkSum (wide N P j) fun ℓ ↦ δ j ℓ ^ 2 := ⟨_, rfl⟩
    have b0 : ∀ e : Link4D (N j), 0 ≤ δ j e ^ 2 := fun _ ↦ sq_nonneg _
    have hD0 : 0 ≤ D := by
      rw [hD]
      exact linkSum_nonneg _ b0
    have hDP : D ≤ 4096 * plaqs N ρ W P (j + 1) := by
      rw [hD]
      exact h.pays j hj P
    have b1 : ∀ y ∈ cone N P j k, (2 * rimSum (δ j) y μ ν (2 ^ k) ^ 2) ^ 2 ≤
        256 * (2 ^ k * 2 ^ k) * D * rimSum (fun e ↦ δ j e ^ 2) y μ ν (2 ^ k) := fun y hy ↦ by
      have c1 := sq_rimSum_le (δ j) y μ ν (2 ^ k)
      have c2 := rimSum_le_linkSum (rimIn_wide hy) hside b0 μ ν
      have c3 := rimSum_nonneg b0 y μ ν (2 ^ k)
      rw [hcast] at c1
      rw [← hD] at c2
      obtain ⟨r, hr⟩ : ∃ r : ℝ, r = rimSum (fun e ↦ δ j e ^ 2) y μ ν (2 ^ k) := ⟨_, rfl⟩
      rw [← hr] at c1 c2 c3 ⊢
      have c4 := pow_le_pow_left₀ (sq_nonneg _) c1 2
      have c5 : (4 * 2 ^ k * r) ^ 2 ≤ 16 * (2 ^ k * 2 ^ k) * (4 * D * r) := by
        have d1 := mul_le_mul_of_nonneg_right c2 c3
        have d2 := mul_le_mul_of_nonneg_left d1 (by positivity : (0 : ℝ) ≤ 16 * (2 ^ k * 2 ^ k))
        exact (le_of_eq (by ring)).trans d2
      calc (2 * rimSum (δ j) y μ ν (2 ^ k) ^ 2) ^ 2 =
            4 * (rimSum (δ j) y μ ν (2 ^ k) ^ 2) ^ 2 := by ring
        _ ≤ 4 * (16 * (2 ^ k * 2 ^ k) * (4 * D * r)) :=
            mul_le_mul_of_nonneg_left (c4.trans c5) (by norm_num)
        _ = 256 * (2 ^ k * 2 ^ k) * D * r := by ring
    have b2 : ∑ y ∈ cone N P j k, (2 * rimSum (δ j) y μ ν (2 ^ k) ^ 2) ^ 2 ≤
        256 * (2 ^ k * 2 ^ k) * D * (4 * 2 ^ k * D) := by
      have c1 := Finset.sum_le_sum b1
      rw [← Finset.mul_sum] at c1
      have c2 := sum_rimSum_le (C := cone N P j k) (R := wide N P j) (n := 2 ^ k)
        (fun y hy ↦ rimIn_wide hy) (f := fun e ↦ δ j e ^ 2) b0 μ ν
      rw [hcast, ← hD] at c2
      exact c1.trans (mul_le_mul_of_nonneg_left c2 (mul_nonneg (by positivity) hD0))
    have b3 : (1 / 16 : ℝ) ^ k * ∑ y ∈ cone N P j k, (2 * rimSum (δ j) y μ ν (2 ^ k) ^ 2) ^ 2 ≤
        (32 * (3 / 4) ^ k * D) ^ 2 := by
      calc (1 / 16 : ℝ) ^ k * ∑ y ∈ cone N P j k, (2 * rimSum (δ j) y μ ν (2 ^ k) ^ 2) ^ 2
          ≤ (1 / 16) ^ k * (256 * (2 ^ k * 2 ^ k) * D * (4 * 2 ^ k * D)) :=
            mul_le_mul_of_nonneg_left b2 hc
        _ = (1 / 16) ^ k * (2 ^ k * 2 ^ k * 2 ^ k) * (1024 * D ^ 2) := by ring
        _ ≤ ((3 / 4) ^ k) ^ 2 * (1024 * D ^ 2) :=
            mul_le_mul_of_nonneg_right (num_spread k) (by positivity)
        _ = (32 * (3 / 4) ^ k * D) ^ 2 := by ring
    have b4 : 32 * (3 / 4 : ℝ) ^ k * D ≤ 131072 * (3 / 4) ^ k * plaqs N ρ W P (j + 1) := by
      have d1 := mul_le_mul_of_nonneg_left hDP (by positivity : (0 : ℝ) ≤ 32 * (3 / 4) ^ k)
      exact d1.trans (le_of_eq (by ring))
    have b5 := pow_le_pow_left₀ (mul_nonneg (by positivity) hD0) b4 2
    exact b3.trans b5

/-- **(8) `level_chain`.** The same over `t` levels. -/
theorem level_chain (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) {ρ : G →* M}
    {W : (j : ℕ) → Link4D (N j) → G} {m δ : (j : ℕ) → Link4D (N j) → ℝ} {T : ℕ}
    (h : ChainSteps ρ W m δ T) (P : Site4D (N 0)) (μ ν : Fin 4) (j : ℕ) :
    ∀ t : ℕ, j + t ≤ T → level N ρ W P j 0 μ ν ≤ level N ρ W P (j + t) t μ ν +
      ∑ i ∈ Finset.range t, (4 * (1 / 2) ^ i * Real.sqrt (noise N m P (j + i)) +
        131072 * (3 / 4) ^ i * plaqs N ρ W P (j + i + 1)) := by
  intro t
  induction t with
  | zero =>
    intro _
    rw [Finset.sum_range_zero]
    exact (add_zero _).symm.le
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    have h2 := level_step hN h P (j := j + t) (k := t) (by omega) (by omega) μ ν
    rw [Finset.sum_range_succ]
    change _ ≤ level N ρ W P (j + t + 1) (t + 1) μ ν + _
    linarith

variable [TopologicalSpace G] [StarRing M] [NormedStarGroup M] {ρ : G →* M}

/-- **(8) `squares_succ_le`.** THE LAW OF THE AREA for the squares of one level: a square of the
side `2 ^ (k + 1)` costs at most its four quarters. -/
theorem squares_succ_le (hρ : UnitaryHom ρ) (W : (j : ℕ) → Link4D (N j) → G) (P : Site4D (N 0))
    (j k : ℕ) (μ ν : Fin 4) :
    squares N ρ W P j (k + 1) μ ν ≤ 16 * squares N ρ W P j k μ ν := by
  classical
  have e : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
  have hg : ∀ x, 0 ≤ (fun x ↦ offOne ρ (squareHol (W j) x μ ν (2 ^ k)) ^ 2) x :=
    fun _ ↦ sq_nonneg _
  have a1 : ∑ y ∈ cone N P j (k + 1), offOne ρ (squareHol (W j) y μ ν (2 ^ k)) ^ 2 ≤
      squares N ρ W P j k μ ν :=
    sum_injOn_le (φ := fun y ↦ y) (g := fun x ↦ offOne ρ (squareHol (W j) x μ ν (2 ^ k)) ^ 2)
      (fun _ _ _ _ h ↦ h) (fun y hy ↦ (quarter_mem_cone hy μ ν).1) hg
  have a2 : ∑ y ∈ cone N P j (k + 1),
      offOne ρ (squareHol (W j) (along y μ (2 ^ k)) μ ν (2 ^ k)) ^ 2 ≤ squares N ρ W P j k μ ν :=
    sum_injOn_le (φ := fun y ↦ along y μ (2 ^ k))
      (g := fun x ↦ offOne ρ (squareHol (W j) x μ ν (2 ^ k)) ^ 2)
        (along_injective μ _).injOn (fun y hy ↦ (quarter_mem_cone hy μ ν).2.1) hg
  have a3 : ∑ y ∈ cone N P j (k + 1),
      offOne ρ (squareHol (W j) (along y ν (2 ^ k)) μ ν (2 ^ k)) ^ 2 ≤ squares N ρ W P j k μ ν :=
    sum_injOn_le (φ := fun y ↦ along y ν (2 ^ k))
      (g := fun x ↦ offOne ρ (squareHol (W j) x μ ν (2 ^ k)) ^ 2)
        (along_injective ν _).injOn (fun y hy ↦ (quarter_mem_cone hy ν μ).2.1) hg
  have a4 : ∑ y ∈ cone N P j (k + 1),
      offOne ρ (squareHol (W j) (along (along y μ (2 ^ k)) ν (2 ^ k)) μ ν (2 ^ k)) ^ 2 ≤
        squares N ρ W P j k μ ν :=
    sum_injOn_le (φ := fun y ↦ along (along y μ (2 ^ k)) ν (2 ^ k))
      (g := fun x ↦ offOne ρ (squareHol (W j) x μ ν (2 ^ k)) ^ 2)
        ((along_injective ν _).comp (along_injective μ _)).injOn
          (fun y hy ↦ (quarter_mem_cone hy μ ν).2.2) hg
  have h : ∀ y ∈ cone N P j (k + 1), offOne ρ (squareHol (W j) y μ ν (2 ^ (k + 1))) ^ 2 ≤
      4 * (offOne ρ (squareHol (W j) y μ ν (2 ^ k)) ^ 2 +
        offOne ρ (squareHol (W j) (along y μ (2 ^ k)) μ ν (2 ^ k)) ^ 2 +
          offOne ρ (squareHol (W j) (along y ν (2 ^ k)) μ ν (2 ^ k)) ^ 2 +
            offOne ρ (squareHol (W j) (along (along y μ (2 ^ k)) ν (2 ^ k)) μ ν (2 ^ k)) ^ 2) :=
    fun y _ ↦ by
      rw [e]
      exact (pow_le_pow_left₀ (offOne_nonneg _ _)
        (offOne_squareHol_double hρ (W j) y μ ν (2 ^ k)) 2).trans (four_sq_le _ _ _ _)
  have h2 := Finset.sum_le_sum h
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib] at h2
  unfold squares at a1 a2 a3 a4 ⊢
  linarith

/-- The squares of every side at one level, in the unit of their area, are paid by the plaquettes of
that level. -/
theorem level_le (hρ : UnitaryHom ρ) (W : (j : ℕ) → Link4D (N j) → G) (P : Site4D (N 0))
    (j k : ℕ) (μ ν : Fin 4) : level N ρ W P j k μ ν ≤ Real.sqrt (plaqs N ρ W P j) := by
  refine Real.sqrt_le_sqrt ?_
  have h : ∀ k : ℕ, (1 / 16 : ℝ) ^ k * squares N ρ W P j k μ ν ≤ squares N ρ W P j 0 μ ν := by
    intro k
    induction k with
    | zero => rw [pow_zero, one_mul]
    | succ k ih =>
      have a1 := mul_le_mul_of_nonneg_left (squares_succ_le hρ W P j k μ ν)
        (by positivity : (0 : ℝ) ≤ (1 / 16) ^ (k + 1))
      refine a1.trans (le_trans (le_of_eq ?_) ih)
      rw [pow_succ]
      ring
  exact (h k).trans (squares_zero_le ρ W P j μ ν)

/-- **(8) `plaqs_le`.** THE PLAQUETTES OF EVERY LEVEL OF A CONE OF SMALL ENERGY are paid by the
energy with one number for all levels, by induction from the finest level to the coarsest. -/
theorem plaqs_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (hρ : UnitaryHom ρ)
    {W : (j : ℕ) → Link4D (N j) → G} {m δ : (j : ℕ) → Link4D (N j) → ℝ} {T : ℕ}
    (h : ChainSteps ρ W m δ T) (P : Site4D (N 0)) {E : ℝ} (hE0 : 0 ≤ E)
    (hE1 : 2 ^ 30 * Real.sqrt E ≤ 1) (hT : plaqs N ρ W P T ≤ E)
    (hn : ∀ i < T, noise N m P i ≤ E) :
    ∀ t j : ℕ, j + t = T → plaqs N ρ W P j ≤ 2048 * E := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro j hj
    have hs0 := Real.sqrt_nonneg E
    have hsq := Real.mul_self_sqrt hE0
    have a : ∀ κ κ' : Fin 4, level N ρ W P j 0 κ κ' ≤ 10 * Real.sqrt E := fun κ κ' ↦ by
      have k0 := level_chain hN h P κ κ' j t hj.le
      have k1 : level N ρ W P (j + t) t κ κ' ≤ Real.sqrt E := by
        refine (level_le hρ W P (j + t) t κ κ').trans (Real.sqrt_le_sqrt ?_)
        rw [hj]
        exact hT
      have k2 : ∑ i ∈ Finset.range t, (4 * (1 / 2) ^ i * Real.sqrt (noise N m P (j + i)) +
          131072 * (3 / 4) ^ i * plaqs N ρ W P (j + i + 1)) ≤
            ∑ i ∈ Finset.range t, (4 * Real.sqrt E * (1 / 2) ^ i +
              131072 * (2048 * E) * (3 / 4) ^ i) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi' := Finset.mem_range.mp hi
        have b1 := Real.sqrt_le_sqrt (hn (j + i) (by omega))
        have b2 := ih (t - i - 1) (by omega) (j + i + 1) (by omega)
        have c1 := mul_le_mul_of_nonneg_left b1 (by positivity : (0 : ℝ) ≤ 4 * (1 / 2) ^ i)
        have c2 := mul_le_mul_of_nonneg_left b2 (by positivity : (0 : ℝ) ≤ 131072 * (3 / 4) ^ i)
        linarith
      have k2' : ∑ i ∈ Finset.range t, (4 * Real.sqrt E * (1 / 2) ^ i +
          131072 * (2048 * E) * (3 / 4) ^ i) = 4 * Real.sqrt E * ∑ i ∈ Finset.range t, (1 / 2) ^ i +
            131072 * (2048 * E) * ∑ i ∈ Finset.range t, (3 / 4) ^ i := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [k2'] at k2
      have k3 := mul_le_mul_of_nonneg_left (sum_half_le t)
        (by positivity : (0 : ℝ) ≤ 4 * Real.sqrt E)
      have k4 := mul_le_mul_of_nonneg_left (sum_three_quarters_le t)
        (by positivity : (0 : ℝ) ≤ 131072 * (2048 * E))
      have k5 := mul_le_mul_of_nonneg_right hE1 hs0
      have k6 : 2 ^ 30 * Real.sqrt E * Real.sqrt E = 2 ^ 30 * E := by rw [mul_assoc, hsq]
      rw [k6, one_mul] at k5
      linarith
    have b : ∀ κ κ' : Fin 4, squares N ρ W P j 0 κ κ' ≤ 100 * E := fun κ κ' ↦ by
      have k := level_sq ρ W P j 0 κ κ'
      rw [pow_zero, one_mul] at k
      rw [← k]
      refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) (a κ κ') 2).trans (le_of_eq ?_)
      rw [mul_pow, Real.sq_sqrt hE0]
      norm_num
    have e : plaqs N ρ W P j = ∑ κ : Fin 4, ∑ κ' : Fin 4, squares N ρ W P j 0 κ κ' := by
      unfold plaqs squares
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun κ _ ↦ Finset.sum_comm
    have c : ∑ κ : Fin 4, ∑ κ' : Fin 4, squares N ρ W P j 0 κ κ' ≤
        ∑ _κ : Fin 4, ∑ _κ' : Fin 4, 100 * E :=
      Finset.sum_le_sum fun κ _ ↦ Finset.sum_le_sum fun κ' _ ↦ b κ κ'
    rw [e]
    refine c.trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith

/-- **(8) `cells_le`.** ONE SITE OF THE COARSEST LEVEL, at any energy of its cone. -/
theorem cells_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (hρ : UnitaryHom ρ)
    {W : (j : ℕ) → Link4D (N j) → G} {m δ : (j : ℕ) → Link4D (N j) → ℝ} {T : ℕ}
    (h : ChainSteps ρ W m δ T) (P : Site4D (N 0)) :
    ∑ κ : Fin 4, ∑ κ' : Fin 4, cell ρ (W 0) P κ κ' ^ 2 ≤ 2 ^ 66 * (1 + ‖(1 : M)‖ ^ 2) *
      (plaqs N ρ W P T + ∑ i ∈ Finset.range T, noise N m P i) := by
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = plaqs N ρ W P T + ∑ i ∈ Finset.range T, noise N m P i := ⟨_, rfl⟩
  have hS0 : 0 ≤ ∑ i ∈ Finset.range T, noise N m P i :=
    Finset.sum_nonneg fun i _ ↦ noise_nonneg m P i
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact add_nonneg (plaqs_nonneg ρ W P T) hS0
  have hT : plaqs N ρ W P T ≤ E := by
    rw [hE]
    linarith
  have hn : ∀ i < T, noise N m P i ≤ E := fun i hi ↦ by
    have h1 := Finset.single_le_sum (f := fun i ↦ noise N m P i)
      (fun i _ ↦ noise_nonneg m P i) (Finset.mem_range.mpr hi)
    have h2 := plaqs_nonneg ρ W P T
    rw [hE]
    linarith
  have hb := sq_nonneg ‖(1 : M)‖
  have hbE := mul_nonneg hb hE0
  rw [← hE]
  by_cases hs : 2 ^ 30 * Real.sqrt E ≤ 1
  · have k1 := plaqs_le hN hρ h P hE0 hs hT hn T 0 (zero_add T)
    have hP : P ∈ cone N P 0 0 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change siteInfDist P P + 5 * 2 ^ 0 + 1 ≤ 6 * 2 ^ 0
      rw [siteInfDist_self]
      norm_num
    have k2 := Finset.single_le_sum
      (f := fun z ↦ ∑ κ : Fin 4, ∑ κ' : Fin 4, cell ρ (W 0) z κ κ' ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hP
    refine (k2.trans k1).trans ?_
    nlinarith
  · have h1 : 1 < 2 ^ 30 * Real.sqrt E := not_le.mp hs
    have h2 : 1 < 2 ^ 60 * E := by
      have k := mul_lt_mul'' h1 h1 zero_le_one zero_le_one
      have e : 2 ^ 30 * Real.sqrt E * (2 ^ 30 * Real.sqrt E) =
          2 ^ 60 * (Real.sqrt E * Real.sqrt E) := by ring
      rwa [mul_one, e, Real.mul_self_sqrt hE0] at k
    have k1 : ∀ κ κ' : Fin 4, cell ρ (W 0) P κ κ' ^ 2 ≤ 4 * ‖(1 : M)‖ ^ 2 := fun κ κ' ↦
      (pow_le_pow_left₀ (cell_nonneg _ _ _ _ _) (offOne_le hρ _) 2).trans (le_of_eq (by ring))
    have k2 : ∑ κ : Fin 4, ∑ κ' : Fin 4, cell ρ (W 0) P κ κ' ^ 2 ≤
        ∑ _κ : Fin 4, ∑ _κ' : Fin 4, 4 * ‖(1 : M)‖ ^ 2 :=
      Finset.sum_le_sum fun κ _ ↦ Finset.sum_le_sum fun κ' _ ↦ k1 κ κ'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at k2
    push_cast at k2
    have k3 := mul_le_mul_of_nonneg_left h2.le hb
    refine k2.trans ?_
    nlinarith

/-- **(8) `sum_cells_le`.** THE ENERGY OF A CHAIN PAYS FOR ITS COARSEST FIELD. Let `W 0, …, W T` be
fields on boxes whose sides double from one level to the next, with steps as in `ChainSteps`. The
sum of the squares of the plaquettes of the coarsest field is at most a number times the sum of
those of the finest field plus the sum of the squares of `m` over all links of all levels between.
The number reads the norm of the unit alone: neither the number `T` of levels, nor the box, nor the
fields. -/
theorem sum_cells_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (hρ : UnitaryHom ρ)
    {W : (j : ℕ) → Link4D (N j) → G} {m δ : (j : ℕ) → Link4D (N j) → ℝ} {T : ℕ}
    (h : ChainSteps ρ W m δ T) :
    ∑ P, ∑ κ : Fin 4, ∑ κ' : Fin 4, cell ρ (W 0) P κ κ' ^ 2 ≤
      2 ^ 66 * 13 ^ 4 * (1 + ‖(1 : M)‖ ^ 2) *
        (∑ z, ∑ κ : Fin 4, ∑ κ' : Fin 4, cell ρ (W T) z κ κ' ^ 2 +
          ∑ j ∈ Finset.range T, ∑ ℓ, m j ℓ ^ 2) := by
  have h1 := Finset.sum_le_sum fun P (_ : P ∈ (Finset.univ : Finset (Site4D (N 0)))) ↦
    cells_le hN hρ h P
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm (t := Finset.range T)] at h1
  have h2 : ∑ P, plaqs N ρ W P T ≤
      13 ^ 4 * ∑ z, ∑ κ : Fin 4, ∑ κ' : Fin 4, cell ρ (W T) z κ κ' ^ 2 :=
    sum_cones_le hN T (X := fun P ↦ cone N P T 0)
      (g := fun z ↦ ∑ κ : Fin 4, ∑ κ' : Fin 4, cell ρ (W T) z κ κ' ^ 2)
      (fun P z hz ↦ by
        have k := (Finset.mem_filter.mp hz).2
        rw [pow_zero] at k
        omega)
      fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : ∀ j, ∑ P, noise N m P j ≤ 13 ^ 4 * ∑ ℓ, m j ℓ ^ 2 := fun j ↦ by
    have k := sum_cones_le hN j (X := fun P ↦ wide N P j)
      (g := fun z ↦ ∑ κ : Fin 4, m j (z, κ) ^ 2) (fun P z hz ↦ by
        have k := (Finset.mem_filter.mp hz).2
        omega)
      fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [Fintype.sum_prod_type]
    exact k
  have h4 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range T) ↦ h3 j
  rw [← Finset.mul_sum] at h4
  have hc : (0 : ℝ) ≤ 2 ^ 66 * (1 + ‖(1 : M)‖ ^ 2) := by positivity
  refine h1.trans ((mul_le_mul_of_nonneg_left (add_le_add h2 h4) hc).trans (le_of_eq ?_))
  ring

/-- The sum over the ordered pairs of axes is twice the sum over the planes. -/
theorem sum_cells_eq (hρ : UnitaryHom ρ) {N₀ : Fin 4 → ℕ} (U : Link4D N₀ → G) (x : Site4D N₀) :
    ∑ κ : Fin 4, ∑ κ' : Fin 4, cell ρ U x κ κ' ^ 2 =
      2 * ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        offOne ρ (plaquetteHolonomy4D U (x, pq)) ^ 2 := by
  have h1 : ∀ κ : Fin 4, cell ρ U x κ κ = 0 := fun κ ↦ by
    unfold cell offOne
    rw [squareHol_one, mul_inv_cancel_right, mul_inv_cancel, map_one, sub_self, norm_zero]
  have h2 : ∀ κ κ' : Fin 4, cell ρ U x κ' κ = cell ρ U x κ κ' := fun κ κ' ↦ by
    unfold cell
    rw [← offOne_inv hρ (squareHol U x κ κ' 1), squareHol_one, squareHol_one]
    refine congrArg (offOne ρ) ?_
    group
  have h3 : ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      offOne ρ (plaquetteHolonomy4D U (x, pq)) ^ 2 =
        ∑ pq ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun pq ↦ pq.1 < pq.2),
          cell ρ U x pq.1 pq.2 ^ 2 := by
    rw [Finset.sum_subtype ((Finset.univ : Finset (Fin 4 × Fin 4)).filter fun pq ↦ pq.1 < pq.2)
      (p := fun pq : Fin 4 × Fin 4 ↦ pq.1 < pq.2) (fun pq ↦ by simp)]
    refine Finset.sum_congr rfl fun pq _ ↦ ?_
    unfold cell
    rw [squareHol_one]
    rfl
  have k1 : ∀ κ κ' : Fin 4, cell ρ U x κ κ' ^ 2 = (if κ < κ' then cell ρ U x κ κ' ^ 2 else 0) +
      (if κ' < κ then cell ρ U x κ κ' ^ 2 else 0) := fun κ κ' ↦ by
    rcases lt_trichotomy κ κ' with h | h | h
    · have h' : ¬ κ' < κ := not_lt.mpr h.le
      simp [h, h']
    · subst h
      simp [h1]
    · have h' : ¬ κ < κ' := not_lt.mpr h.le
      simp [h, h']
  have k2 : ∑ κ : Fin 4, ∑ κ' : Fin 4, (if κ' < κ then cell ρ U x κ κ' ^ 2 else 0) =
      ∑ κ : Fin 4, ∑ κ' : Fin 4, if κ < κ' then cell ρ U x κ κ' ^ 2 else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun κ' _ ↦ by rw [h2 κ κ']
  have k3 : ∑ κ : Fin 4, ∑ κ' : Fin 4, cell ρ U x κ κ' ^ 2 =
      ∑ κ : Fin 4, ∑ κ' : Fin 4, (if κ < κ' then cell ρ U x κ κ' ^ 2 else 0) +
        ∑ κ : Fin 4, ∑ κ' : Fin 4, (if κ' < κ then cell ρ U x κ κ' ^ 2 else 0) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun κ' _ ↦ k1 κ κ'
  rw [h3, Finset.sum_filter, Fintype.sum_prod_type, k3, k2, ← two_mul]

/-- **(8) `chain_plaquettes_le`.** THE SAME FOR THE PLAQUETTES OF THE LATTICE, each plane once. -/
theorem chain_plaquettes_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (hρ : UnitaryHom ρ)
    {W : (j : ℕ) → Link4D (N j) → G} {m δ : (j : ℕ) → Link4D (N j) → ℝ} {T : ℕ}
    (h : ChainSteps ρ W m δ T) :
    ∑ P : Plaquette4D (N 0), offOne ρ (plaquetteHolonomy4D (W 0) P) ^ 2 ≤
      2 ^ 66 * 13 ^ 4 * (1 + ‖(1 : M)‖ ^ 2) *
        (∑ p : Plaquette4D (N T), offOne ρ (plaquetteHolonomy4D (W T) p) ^ 2 +
          1 / 2 * ∑ j ∈ Finset.range T, ∑ ℓ, m j ℓ ^ 2) := by
  have h1 := sum_cells_le hN hρ h
  have e : ∀ j, ∑ x, ∑ κ : Fin 4, ∑ κ' : Fin 4, cell ρ (W j) x κ κ' ^ 2 =
      2 * ∑ p : Plaquette4D (N j), offOne ρ (plaquetteHolonomy4D (W j) p) ^ 2 := fun j ↦ by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ sum_cells_eq hρ (W j) x
  rw [e 0, e T] at h1
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 ^ 66 * 13 ^ 4 * (1 + ‖(1 : M)‖ ^ 2) := ⟨_, rfl⟩
  rw [← hc] at h1 ⊢
  linarith

variable [NormedAlgebra ℝ M] [StarModule ℝ M]

/-- **(8) `chainSteps_of_framed`.** THE STEPS OF AVERAGES OVER PATHS WITH ONE FRAME FOR ALL LINKS:
if every path of the average of every level is near the two links at the doubled site, and each
field `W j` is within `m j + spread ^ 2` of the average of `W (j + 1)`, the steps are those of a
chain. -/
theorem chainSteps_of_framed (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (hρ : UnitaryHom ρ)
    (A : (j : ℕ) → FramedAverage G (N j) (N (j + 1))) (hA : ∀ j, (A j).Near ρ)
    {W : (j : ℕ) → Link4D (N j) → G} {m : (j : ℕ) → Link4D (N j) → ℝ} {T : ℕ}
    (hm : ∀ j < T, ∀ ℓ, ‖ρ (W j ℓ) - (A j).mean ρ (W (j + 1)) ℓ‖ ≤
      m j ℓ + spread ρ (W (j + 1)) ℓ ^ 2) :
    ChainSteps ρ W m (fun j ↦ spread ρ (W (j + 1))) T where
  loop j hj := (A j).loopStep (hN j) hρ (W (j + 1)) (W j) (fun ℓ ↦ spread_nonneg _ _ ℓ)
    (fun ℓ t ↦ FramedAverage.norm_path_sub_mean_le (hA j) (W (j + 1)) ℓ t) (hm j hj)
  pays j _ P := linkSum_spread_le hN ρ W P j

/-- **(8) `chain_energy_le`.** THE ENERGY OF A CHAIN OF AVERAGES OVER PATHS, with the distance of
each coarse link from the average itself: for a group with a unitary representation in a normed
star algebra, for every number of levels, every box and all fields, `Σ ‖ρ (∂P) - 1‖²` over the
plaquettes of the coarsest field is at most `2 ^ 66 · 13 ^ 4 · (1 + ‖1‖²)` times `Σ ‖ρ (∂p) - 1‖²`
over those of the finest field plus half of `Σ ‖ρ (W j ℓ) - M_ℓ (W (j + 1))‖²` over all links of all
the levels above it. -/
theorem chain_energy_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (hρ : UnitaryHom ρ)
    (A : (j : ℕ) → FramedAverage G (N j) (N (j + 1))) (hA : ∀ j, (A j).Near ρ) (T : ℕ)
    (W : (j : ℕ) → Link4D (N j) → G) :
    ∑ P : Plaquette4D (N 0), offOne ρ (plaquetteHolonomy4D (W 0) P) ^ 2 ≤
      2 ^ 66 * 13 ^ 4 * (1 + ‖(1 : M)‖ ^ 2) *
        (∑ p : Plaquette4D (N T), offOne ρ (plaquetteHolonomy4D (W T) p) ^ 2 +
          1 / 2 * ∑ j ∈ Finset.range T,
            ∑ ℓ, ‖ρ (W j ℓ) - (A j).mean ρ (W (j + 1)) ℓ‖ ^ 2) :=
  chain_plaquettes_le hN hρ (chainSteps_of_framed hN hρ A hA
    (m := fun j ℓ ↦ ‖ρ (W j ℓ) - (A j).mean ρ (W (j + 1)) ℓ‖)
      fun _ _ _ ↦ le_add_of_nonneg_right (sq_nonneg _))

/-- **(8) `chain_energy_le_corner`.** The same for the average over all offsets. -/
theorem chain_energy_le_corner (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (hρ : UnitaryHom ρ) (T : ℕ)
    (W : (j : ℕ) → Link4D (N j) → G) :
    ∑ P : Plaquette4D (N 0), offOne ρ (plaquetteHolonomy4D (W 0) P) ^ 2 ≤
      2 ^ 66 * 13 ^ 4 * (1 + ‖(1 : M)‖ ^ 2) *
        (∑ p : Plaquette4D (N T), offOne ρ (plaquetteHolonomy4D (W T) p) ^ 2 +
          1 / 2 * ∑ j ∈ Finset.range T, ∑ ℓ,
            ‖ρ (W j ℓ) - (cornerAverage G (N j) (N (j + 1))).mean ρ (W (j + 1)) ℓ‖ ^ 2) :=
  chain_energy_le hN hρ (fun j ↦ cornerAverage G (N j) (N (j + 1)))
    (fun j ↦ cornerAverage_near (hN j) hρ) T W

/-- **(8) `chain_energy_le_detour`.** The same for the average with detours. -/
theorem chain_energy_le_detour (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (hρ : UnitaryHom ρ) (T : ℕ)
    (W : (j : ℕ) → Link4D (N j) → G) :
    ∑ P : Plaquette4D (N 0), offOne ρ (plaquetteHolonomy4D (W 0) P) ^ 2 ≤
      2 ^ 66 * 13 ^ 4 * (1 + ‖(1 : M)‖ ^ 2) *
        (∑ p : Plaquette4D (N T), offOne ρ (plaquetteHolonomy4D (W T) p) ^ 2 +
          1 / 2 * ∑ j ∈ Finset.range T, ∑ ℓ,
            ‖ρ (W j ℓ) - (detourAverage G (N j) (N (j + 1))).mean ρ (W (j + 1)) ℓ‖ ^ 2) :=
  chain_energy_le hN hρ (fun j ↦ detourAverage G (N j) (N (j + 1)))
    (fun j ↦ detourAverage_near (hN j) hρ) T W

end Chain

end

end Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D
