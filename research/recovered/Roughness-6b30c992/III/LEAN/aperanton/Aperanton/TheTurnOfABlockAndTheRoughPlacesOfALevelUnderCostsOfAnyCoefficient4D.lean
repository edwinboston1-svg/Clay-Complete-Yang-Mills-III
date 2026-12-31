/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.MomentsOfTheAnnulusMeanFromTheMixingOfEveryStepOfALadderWithAnyLinkKernels4D
import Aperanton.WindowRecordOfColdBoxAndUnboundedColdIff4D
import Aperanton.FineFibreGaussianShift4D

/-!
# The turn of a block, and the rough places of a level under costs of any coefficient

Namespace `Aperanton.TurnOfABlockAndRoughPlacesUnderCostsOfAnyCoefficient4D`.

## What it binds

`StepKernel`, `LadderSteps`, `LadderLaws`, `ladFine`, `ladStep`, `ladBlock`, `ladMean`,
`stapledFactors` (root 2840): the link kernels of a block step and their law under a gauge change, a
ladder of such steps over the lattices `scaleBox4D j Nc` with a positive gauge invariant cost at
every level, the fine weight and the mean of its step `j`, the block and the mean of a level, and
the kernels of the stapled average. `ladBack` (root 2843): the upward mean, a function of the field
of the level `j` averaged given the field of the level `j + 1`. `fineLiftGauge γ`: the gauge change
of the fine lattice that has the value `γ z` at the sixteen sites of the block `z`; `fineBlock4D`:
the block of a fine site.

## What it proves

1. THE TURN OF A BLOCK, EXACT. `turned γ U` is the fine field after `fineLiftGauge γ`. For every
   gauge invariant fine weight the mean of `F (turned γ U)` given `V` is the mean of `F` given `V`
   after the gauge change `γ` (`kerStepMean_comp_turned`): the weight, with all that is in it,
   drops out. The turn of one block moves the factors of the kernel at the coarse links with an end
   at the block, at most eight (`card_linksAt_le`). So if the turn of the block `z` by `g` leaves a
   set `A` of fine fields and the chance of not being in `A` is at most `q`, then `exp (-(8 p)) (1
   - q) ≤ q`, with `exp (-p)` the price of one of the eight factors (`exp_mul_one_sub_le_of_box`).
2. THE FLOOR UNDER EVERY BOUND OF A BOX, FREE OF THE COSTS. For a ladder with stapled kernels of
   the sharpnesses `aSeq` and ANY costs, at any step `j`, depth, coupling and coarse field: `exp
   (-(16 |aSeq j| B)) (1 - q) ≤ q`, `B` a bound of the class function
   (`exp_mul_one_sub_le_of_stapled_box`); and if the chance of leaving `A` is at most `exp (-P)`
   with `log 2 ≤ P`, then `P ≤ 16 |aSeq j| B + log 2` (`price_le_of_stapled_box`).
3. WHICH BOXES. `A` may be any set of fine fields in which ONE link from the block `z` to another
   block has its value in a set `S` of the group, with some `g` that carries `S` off itself
   (`turned_notMem_of_link`); a ball of radius `ρ` of a right invariant distance is carried off
   itself by every `g` farther than `2 ρ` from the unit (`mul_notMem_ball`). The centre of the ball,
   the background, is free.
4. A COST WITH ITS COEFFICIENT WRITTEN OUT. `withCost Kr lam Phi` puts the factor `exp (-(lam j *
   Phi j V))` at every level. If the kernel of the step `j` times its other costs varies by at most
   the factor `R` with the coarse field, `v` is a lower bound of the Haar measure of `Phi j ≤ δ /
   2`, and `lam j ≥ (2 / δ) log (R / (v ε))`, then at EVERY field of the level `j + 1` the upward
   mean of a function of at most one that lives where `Phi j ≥ δ` is at most `ε`
   (`ladBack_withCost_le`). So for every level `j` below the finest and every continuous `H ≥ 0` of
   the finest field the mean at the level `j` of the rough places times the block of `H` is at most
   `ε` times Wilson's mean of `H` (`ladMean_mul_ladBlock_withCost_le`). For the stapled kernels `R
   = exp (2 |aSeq j| B n)`, `n` the number of the coarse links of the level (`kerOf_stapled_le`);
   for a `Phi j` that vanishes at the unit field such a coefficient exists at every lattice and
   level (`exists_coefficient`).

## The proof

For 1: the gauge change of the fine lattice keeps the product Haar measure and the weight, and the
kernel at the turned field and `V` is the kernel at the field and `V` turned back
(`StepKernel.turn`, which the mass and the normaliser follow). Off the eight links the coarse field
turned back is `V`. The fields that a turn brings into `A` were outside `A`, so the mean of the
indicator after the turn is at most the chance of the complement. For 2: a stapled factor is `exp
(a s)` over its integral over the link, so two of its values differ by at most the factor `exp (2
|a| B)`. For 4: the upward mean is a quotient of integrals over the coarse field. Above, the
function lives where the cost is at most `exp (-(lam δ))`, and the kernel is there at most `R / v`
times its integral over the set `Phi ≤ δ / 2`. Below, that set alone gives `exp (-(lam δ / 2))`
times the same integral. The mean at the level `j` of a product with a block is the mean at the
level `j + 1` of the upward mean times the block there, and the blocks of `H ≥ 0` are not negative.

## The row

Root 2843 asks two numbers of a ladder: the mixing of the steps, and the total of the rough places
of the levels. 4 supplies the second with a coefficient chosen after the box and the level. 1 to 3
say what no choice of the costs gives: at a coarse field held fixed the chance of leaving a box
about a background is at least `exp (-(16 |aSeq j| B)) / 2` or one half.

## The constants at the values the hypotheses force

For SU(2) with the trace of the representation of dimension two, `B = 2`: `P ≤ 32 a + log 2`. A
bound of a box at the level `j` that is to pay `8 ^ (n - j)` places when the sharpness `κ` falls by
`0.128756` from a level to the one below needs an exponent of at least `16.15 κ`; with `a = κ /
1024` the exponent is at most `κ / 32 + 0.7`. AGAINST THE QUANTITY IT STANDS BESIDE: the
coefficient of 4 is at least `(4 / δ) |aSeq j| B n`, and `n` is four times the number of the sites
of the level `j`: it grows with the volume.

## The controls

`a = 0`: the kernel is constant, a box and its turned copy are disjoint and have one chance, and 2
reads `q ≥ 1 / 2`. `A` empty: `q ≥ 1`, and 2 holds. `A` everything: no `g` leaves it. The forged
claim is 2 without the factor `1 - q`: at `a = 0` it asks `1 ≤ q`; the group of two elements, the
box of the fields with the value one at one link from the block to another, and `g` the other
element have `q = 1 / 2` and refute it. `lam = 0` in 4: the bound asks `R ≤ v ε`.

## The field it works towards

The clause on the moments of the annulus mean, the first of `CoverAnnulusOrdersLayer2AHyp` (root
2371), the second premise of the end theorem of SU(2) (root 2769), through root 2843.

## The names it supplies

`turned`; `turned_inv_turned`; `turned_turned_inv`; `linksAt`; `card_linksAt_le`;
`gaugeTransform4D_single_inv_of_notMem`; `kerOf_turned`; `kerStepMean_comp_turned`;
`exp_mul_kerStepMean_le_turned`; `exp_mul_kerOf_le_of_linksAt`; `exp_mul_one_sub_le_of_box`;
`ladFine_gauge`; `exp_mul_one_sub_le_of_box_ladder`; `exp_mul_stapledFactors_le`;
`exp_mul_one_sub_le_of_stapled_box`; `price_le_of_stapled_box`; `turned_notMem_of_link`;
`mul_notMem_ball`; `withCost`; `ladderLaws_withCost`; `ladBack_withCost_le`; `kerOf_stapled_le`;
`ladBlock_nonneg`; `ladMean_ladBlock_eq`; `ladMean_mul_ladBlock_withCost_le`;
`exists_coefficient`.

## The domain of the statements

Every compact group with a second countable Hausdorff topology, every continuous class function
`s`, every ladder with the laws of root 2840, every coupling, every number of levels, the lattices
`scaleBox4D j Nc` over every box; `turned_notMem_of_link` and `mul_notMem_ball` hold for every
group. Every statement is one about a finite lattice.
-/

set_option autoImplicit false

namespace Aperanton.TurnOfABlockAndRoughPlacesUnderCostsOfAnyCoefficient4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.AStepWithAnyLinkKernelIsAStepOfSharpnessZeroWhoseFineWeightHoldsTheKernel4D
open Aperanton.LadderOfBlockStepsWithAnyLinkKernelsItsLevelsItsBlocksAndTheirCovariances4D
open Aperanton.MomentsOfTheAnnulusMeanFromTheMixingOfEveryStepOfALadderWithAnyLinkKernels4D
  (continuous_ladBack)
open Aperanton.FineFibreGaussianShift4D (integral_linkHaar4D_pos)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D (fineBlock4D)

noncomputable section

/-! ### 1. The turn of a block -/

section Turn

/-- **(1) `turned`.** THE FIELD TURNED BLOCK BY BLOCK: the fine field after the gauge change that
has the value `γ z` at all sites of the block `z`. -/
def turned {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} (γ : Site4D Nc → G)
    (U : Link4D Nf → G) : Link4D Nf → G :=
  gaugeTransform4D (fineLiftGauge γ) U

theorem turned_inv_turned {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} (γ : Site4D Nc → G)
    (U : Link4D Nf → G) : turned γ⁻¹ (turned γ U) = U := by
  have e : (fineLiftGauge γ⁻¹ : Site4D Nf → G) = (fineLiftGauge γ)⁻¹ := rfl
  unfold turned
  rw [e, ← gaugeTransform4D_mul, inv_mul_cancel, gaugeTransform4D_one]

theorem turned_turned_inv {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} (γ : Site4D Nc → G)
    (U : Link4D Nf → G) : turned γ (turned γ⁻¹ U) = U := by
  have h := turned_inv_turned γ⁻¹ U
  rwa [inv_inv] at h

/-- **(1) `linksAt`.** The coarse links with an end at the site `z`. -/
def linksAt {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (z : Site4D Nc) : Finset (Link4D Nc) :=
  univ.filter fun ℓ ↦ ℓ.1 = z ∨ shiftSite4D ℓ.1 ℓ.2 = z

private lemma shift_cancel {N : Fin 4 → ℕ} (μ : Fin 4) {x y : Site4D N}
    (h : shiftSite4D x μ = shiftSite4D y μ) : x = y := by
  funext ν
  have h1 := congrFun h ν
  unfold shiftSite4D at h1
  by_cases hν : ν = μ
  · rw [hν] at h1 ⊢
    rw [Function.update_self, Function.update_self] at h1
    exact add_right_cancel h1
  · rwa [Function.update_of_ne hν, Function.update_of_ne hν] at h1

/-- At most eight coarse links have an end at a site. -/
theorem card_linksAt_le {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (z : Site4D Nc) :
    (linksAt z).card ≤ 8 := by
  have h1 : (linksAt z).card ≤ (univ : Finset (Fin 4 × Bool)).card := by
    refine Finset.card_le_card_of_injOn (fun ℓ ↦ (ℓ.2, decide (ℓ.1 = z)))
      (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
    rintro ⟨x, μ⟩ hx ⟨y, ν⟩ hy hxy
    obtain ⟨h2, h3⟩ := Prod.mk.inj hxy
    have h2' : μ = ν := h2
    have h3' : (x = z) ↔ (y = z) := decide_eq_decide.mp h3
    subst h2'
    have hx' : x = z ∨ shiftSite4D x μ = z :=
      (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hy' : y = z ∨ shiftSite4D y μ = z :=
      (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    by_cases hxz : x = z
    · rw [hxz, h3'.mp hxz]
    · have e1 := hx'.resolve_left hxz
      have e2 := hy'.resolve_left fun h ↦ hxz (h3'.mpr h)
      rw [shift_cancel μ (e1.trans e2.symm)]
  exact h1.trans (le_of_eq (by decide))

/-- A gauge change at one site leaves the links without an end there alone. -/
theorem gaugeTransform4D_single_inv_of_notMem {G : Type*} [Group G] {Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] {z : Site4D Nc} (g : G) (V : Link4D Nc → G) {ℓ : Link4D Nc}
    (hℓ : ℓ ∉ linksAt z) : gaugeTransform4D (Pi.mulSingle z g)⁻¹ V ℓ = V ℓ := by
  have h1 : ¬ (ℓ.1 = z ∨ shiftSite4D ℓ.1 ℓ.2 = z) := fun h ↦
    hℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  obtain ⟨h2, h3⟩ := not_or.mp h1
  unfold gaugeTransform4D
  rw [Pi.inv_apply, Pi.inv_apply, Pi.mulSingle_eq_of_ne h2, Pi.mulSingle_eq_of_ne h3, inv_one,
    one_mul, inv_one, mul_one]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
  {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} {k : Link4D Nc → (Link4D Nf → G) → G → ℝ}
  {Rd : Link4D Nc → Finset (Site4D Nc)} {W : (Link4D Nf → G) → ℝ}

omit [T2Space G] [SecondCountableTopology G] in
/-- **(1) `kerOf_turned`.** The kernel at a turned fine field is the kernel at the field itself and
    the coarse field turned back. -/
theorem kerOf_turned (h : StepKernel G hNf k Rd) (γ : Site4D Nc → G) (U : Link4D Nf → G)
    (V : Link4D Nc → G) : kerOf k (turned γ U) V = kerOf k U (gaugeTransform4D γ⁻¹ V) := by
  have h1 := h.turn (fineLiftGauge γ) U (gaugeTransform4D γ⁻¹ V)
  rw [coarseGaugeOf_fineLiftGauge hNf γ, ← gaugeTransform4D_mul, mul_inv_cancel,
    gaugeTransform4D_one] at h1
  exact h1

omit [T2Space G] in
/-- **(1) `kerStepMean_comp_turned`.** THE MEAN OF A STEP UNDER A TURN, EXACT: at every gauge
invariant fine weight the mean of `F` of the turned field given `V` is the mean of `F` given the
turned coarse field. -/
theorem kerStepMean_comp_turned (h : StepKernel G hNf k Rd)
    (hWi : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G), W (gaugeTransform4D g U) = W U)
    (γ : Site4D Nc → G) (F : (Link4D Nf → G) → ℝ) (V : Link4D Nc → G) :
    kerStepMean G k W (fun U ↦ F (turned γ U)) V =
      kerStepMean G k W F (gaugeTransform4D γ V) := by
  have hZ := h.weight_gauge hWi γ V
  unfold kerStepMean
  rw [hZ]
  let me := (gaugeHomeomorph4D G (N := Nf) (fineLiftGauge γ)).toMeasurableEquiv
  have hmp : MeasurePreserving me (linkHaar4D G Nf) (linkHaar4D G Nf) :=
    measurePreserving_gaugeTransform4D G (N := Nf) (fineLiftGauge γ)
  have h1 : (∫ U : Link4D Nf → G, kerOf k U (gaugeTransform4D γ V) * W U * F U
        ∂(linkHaar4D G Nf)) =
      ∫ U : Link4D Nf → G, kerOf k U V * W U * F (turned γ U) ∂(linkHaar4D G Nf) := by
    conv_lhs => rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    change kerOf k (gaugeTransform4D (fineLiftGauge γ) U) (gaugeTransform4D γ V) *
        W (gaugeTransform4D (fineLiftGauge γ) U) * F (gaugeTransform4D (fineLiftGauge γ) U) =
      kerOf k U V * W U * F (turned γ U)
    have h2 := h.turn (fineLiftGauge γ) U V
    rw [coarseGaugeOf_fineLiftGauge hNf γ] at h2
    rw [h2, hWi]
    rfl
  rw [h1]

private lemma integrable_ker_mul (h : StepKernel G hNf k Rd) (hWc : Continuous W)
    {F : (Link4D Nf → G) → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ U, |F U| ≤ C)
    (V : Link4D Nc → G) :
    Integrable (fun U ↦ kerOf k U V * W U * F U) (linkHaar4D G Nf) := by
  have hc : Continuous fun U : Link4D Nf → G ↦ kerOf k U V * W U :=
    (h.link.continuous_kerOf V).mul hWc
  have hi : Integrable (fun U : Link4D Nf → G ↦ kerOf k U V * W U) (linkHaar4D G Nf) :=
    integrable_continuous_linkHaar4D G hc
  exact hi.mul_bdd hF.aestronglyMeasurable (c := C)
    (Filter.Eventually.of_forall fun U ↦ by rw [Real.norm_eq_abs]; exact hC U)

/-- The mean of a step is monotone on bounded measurable functions. -/
private lemma kerStepMean_le (h : StepKernel G hNf k Rd) (hWc : Continuous W) (hWp : ∀ U, 0 < W U)
    {F F' : (Link4D Nf → G) → ℝ} (hF : Measurable F) (hF' : Measurable F') {C C' : ℝ}
    (hC : ∀ U, |F U| ≤ C) (hC' : ∀ U, |F' U| ≤ C') (hFF : ∀ U, F U ≤ F' U) (V : Link4D Nc → G) :
    kerStepMean G k W F V ≤ kerStepMean G k W F' V := by
  have hZ0 := h.link.kerStepWeight_pos G hWc hWp V
  unfold kerStepMean
  refine div_le_div_of_nonneg_right ?_ hZ0.le
  exact integral_mono (integrable_ker_mul h hWc hF hC V) (integrable_ker_mul h hWc hF' hC' V)
    fun U ↦ mul_le_mul_of_nonneg_left (hFF U) (mul_pos (h.link.kerOf_pos U V) (hWp U)).le

/-- **(1) `exp_mul_kerStepMean_le_turned`.** THE PRICE OF A TURN IS READ OFF THE KERNEL ALONE: if at
    the fields where `F` does not vanish the kernel at the coarse field turned back is at least
    `exp (-p)` times the kernel at `V`, the mean of `F` carried to the turned fields is at least
    `exp (-p)` times the mean of `F`. The weight is any positive one that is gauge invariant, and
    `p` does not read it. -/
theorem exp_mul_kerStepMean_le_turned (h : StepKernel G hNf k Rd) (hWc : Continuous W)
    (hWp : ∀ U, 0 < W U)
    (hWi : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G), W (gaugeTransform4D g U) = W U)
    (γ : Site4D Nc → G) {F : (Link4D Nf → G) → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ U, |F U| ≤ C) (hF0 : ∀ U, 0 ≤ F U) (V : Link4D Nc → G) {p : ℝ}
    (hp : ∀ U, F U ≠ 0 → Real.exp (-p) * kerOf k U V ≤ kerOf k U (gaugeTransform4D γ⁻¹ V)) :
    Real.exp (-p) * kerStepMean G k W F V ≤
      kerStepMean G k W (fun U ↦ F (turned γ⁻¹ U)) V := by
  rw [kerStepMean_comp_turned h hWi γ⁻¹ F V]
  have hZ := h.weight_gauge hWi γ⁻¹ V
  have hZ0 := h.link.kerStepWeight_pos G hWc hWp V
  unfold kerStepMean
  rw [hZ, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hZ0.le
  rw [← integral_const_mul]
  refine integral_mono ((integrable_ker_mul h hWc hF hC V).const_mul _)
    (integrable_ker_mul h hWc hF hC _) fun U ↦ ?_
  dsimp only
  by_cases hU : F U = 0
  · rw [hU, mul_zero, mul_zero, mul_zero]
  · have h1 := mul_le_mul_of_nonneg_right (hp U hU) (mul_nonneg (hWp U).le (hF0 U))
    calc Real.exp (-p) * (kerOf k U V * W U * F U) =
          Real.exp (-p) * kerOf k U V * (W U * F U) := by ring
      _ ≤ kerOf k U (gaugeTransform4D γ⁻¹ V) * (W U * F U) := h1
      _ = kerOf k U (gaugeTransform4D γ⁻¹ V) * W U * F U := by ring

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace G] [∀ μ, NeZero (Nf μ)] in
/-- **(1) `exp_mul_kerOf_le_of_linksAt`.** THE TURN OF ONE BLOCK MOVES EIGHT FACTORS: with the
price `p` for each coarse link at the block, `exp (-(8 p))` for the kernel. -/
theorem exp_mul_kerOf_le_of_linksAt (hk : ∀ ℓ U v, 0 < k ℓ U v) (z : Site4D Nc) (g : G)
    (U : Link4D Nf → G) (V : Link4D Nc → G) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : ∀ ℓ ∈ linksAt z, Real.exp (-p) * k ℓ U (V ℓ) ≤
      k ℓ U (gaugeTransform4D (Pi.mulSingle z g)⁻¹ V ℓ)) :
    Real.exp (-(8 * p)) * kerOf k U V ≤ kerOf k U (gaugeTransform4D (Pi.mulSingle z g)⁻¹ V) := by
  classical
  have h1 : (∏ ℓ : Link4D Nc, (if ℓ ∈ linksAt z then Real.exp (-p) else 1) * k ℓ U (V ℓ)) ≤
      ∏ ℓ : Link4D Nc, k ℓ U (gaugeTransform4D (Pi.mulSingle z g)⁻¹ V ℓ) := by
    refine prod_le_prod₀ (fun ℓ _ ↦ ?_) fun ℓ _ ↦ ?_
    · refine mul_nonneg ?_ (hk ℓ U (V ℓ)).le
      split_ifs
      · exact (Real.exp_pos _).le
      · exact zero_le_one
    · split_ifs with h
      · exact hp ℓ h
      · rw [one_mul, gaugeTransform4D_single_inv_of_notMem g V h]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_mem_eq, Finset.prod_const] at h1
  have h2 : Real.exp (-(8 * p)) ≤ Real.exp (-p) ^ (linksAt z).card := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have h3 : ((linksAt z).card : ℝ) ≤ 8 := by exact_mod_cast card_linksAt_le z
    have h4 := mul_le_mul_of_nonneg_right h3 hp0
    linarith
  exact (mul_le_mul_of_nonneg_right h2
    (Finset.prod_nonneg fun ℓ _ ↦ (hk ℓ U (V ℓ)).le)).trans h1

/-- **(1) `exp_mul_one_sub_le_of_box`.** THE FLOOR OF EVERY BOUND OF A BOX. If the turn of one block
    by `g` leaves a set `A` of fine fields, and the chance under the step that the field is not in
    `A` is at most `q`, then `exp (-(8 p)) (1 - q) ≤ q`, `p` the price of one coarse link at the
    block at the fields of `A`. No property of the weight but its gauge invariance enters. -/
theorem exp_mul_one_sub_le_of_box (h : StepKernel G hNf k Rd) (hWc : Continuous W)
    (hWp : ∀ U, 0 < W U)
    (hWi : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G), W (gaugeTransform4D g U) = W U)
    (z : Site4D Nc) (g : G) {A : Set (Link4D Nf → G)} (hA : MeasurableSet A)
    (hleave : ∀ U ∈ A, turned (Pi.mulSingle z g) U ∉ A) (V : Link4D Nc → G) {p q : ℝ}
    (hp0 : 0 ≤ p)
    (hp : ∀ U ∈ A, ∀ ℓ ∈ linksAt z, Real.exp (-p) * k ℓ U (V ℓ) ≤
      k ℓ U (gaugeTransform4D (Pi.mulSingle z g)⁻¹ V ℓ))
    (hq : kerStepMean G k W (Aᶜ.indicator fun _ ↦ (1 : ℝ)) V ≤ q) :
    Real.exp (-(8 * p)) * (1 - q) ≤ q := by
  set γ : Site4D Nc → G := Pi.mulSingle z g with hγ
  have hm : ∀ {B : Set (Link4D Nf → G)}, MeasurableSet B →
      Measurable (B.indicator fun _ ↦ (1 : ℝ)) := fun hB ↦ measurable_const.indicator hB
  have hb : ∀ (B : Set (Link4D Nf → G)) (U : Link4D Nf → G),
      |B.indicator (fun _ ↦ (1 : ℝ)) U| ≤ 1 := fun B U ↦ by
    by_cases hU : U ∈ B
    · rw [Set.indicator_of_mem hU, abs_one]
    · rw [Set.indicator_of_notMem hU, abs_zero]
      exact zero_le_one
  have hb0 : ∀ (B : Set (Link4D Nf → G)) (U : Link4D Nf → G),
      0 ≤ B.indicator (fun _ ↦ (1 : ℝ)) U := fun B U ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U
  -- the two chances add up to one
  have hZ0 := h.link.kerStepWeight_pos G hWc hWp V
  have hsum : kerStepMean G k W (A.indicator fun _ ↦ (1 : ℝ)) V +
      kerStepMean G k W (Aᶜ.indicator fun _ ↦ (1 : ℝ)) V = 1 := by
    unfold kerStepMean
    rw [← add_div, ← integral_add (integrable_ker_mul h hWc (hm hA) (hb A) V)
      (integrable_ker_mul h hWc (hm hA.compl) (hb Aᶜ) V)]
    have e : (∫ U : Link4D Nf → G, (kerOf k U V * W U * A.indicator (fun _ ↦ (1 : ℝ)) U +
          kerOf k U V * W U * Aᶜ.indicator (fun _ ↦ (1 : ℝ)) U) ∂(linkHaar4D G Nf)) =
        kerStepWeight G k W V := by
      unfold kerStepWeight
      refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
      dsimp only
      by_cases hU : U ∈ A
      · rw [Set.indicator_of_mem hU, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hU)]
        ring
      · rw [Set.indicator_of_notMem hU, Set.indicator_of_mem (Set.mem_compl hU)]
        ring
    rw [e, div_self hZ0.ne']
  -- the turned fields are not in the set
  have hturn : Measurable (turned γ⁻¹ : (Link4D Nf → G) → Link4D Nf → G) :=
    (gaugeHomeomorph4D G (N := Nf) (fineLiftGauge γ⁻¹)).continuous.measurable
  have h1 := exp_mul_kerStepMean_le_turned h hWc hWp hWi γ (hm hA) (hb A) (hb0 A) V (p := 8 * p)
    fun U hU ↦ by
      have hUA : U ∈ A := by
        by_contra hn
        exact hU (Set.indicator_of_notMem hn _)
      exact exp_mul_kerOf_le_of_linksAt (fun ℓ U v ↦ h.link.pos ℓ U v) z g U V hp0 (hp U hUA)
  have h2 : kerStepMean G k W (fun U ↦ A.indicator (fun _ ↦ (1 : ℝ)) (turned γ⁻¹ U)) V ≤
      kerStepMean G k W (Aᶜ.indicator fun _ ↦ (1 : ℝ)) V := by
    refine kerStepMean_le h hWc hWp ((hm hA).comp hturn) (hm hA.compl) (fun U ↦ hb A _) (hb Aᶜ)
      (fun U ↦ ?_) V
    change A.indicator (fun _ ↦ (1 : ℝ)) (turned γ⁻¹ U) ≤ Aᶜ.indicator (fun _ ↦ (1 : ℝ)) U
    by_cases hU : turned γ⁻¹ U ∈ A
    · have h3 : U ∉ A := by
        have h4 := hleave _ hU
        rwa [turned_turned_inv] at h4
      rw [Set.indicator_of_mem hU, Set.indicator_of_mem (Set.mem_compl h3)]
    · rw [Set.indicator_of_notMem hU]
      exact hb0 Aᶜ U
  have h3 : 1 - q ≤ kerStepMean G k W (A.indicator fun _ ↦ (1 : ℝ)) V := by linarith
  exact (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans (h1.trans (h2.trans hq))

end Turn

/-! ### 2. The floor for a ladder with any costs -/

section LadderFloor

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {s : G → ℝ} {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}

/-- The fine weight of a step of a ladder is gauge invariant. -/
theorem ladFine_gauge (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (β₀ : ℝ)
    (hKr : LadderLaws G Nc Kr Rd) (r j : ℕ) (g : Site4D (scaleBox4D (j + 1) Nc) → G)
    (U : Link4D (scaleBox4D (j + 1) Nc) → G) :
    ladFine G s β₀ Nc Kr r j (gaugeTransform4D g U) = ladFine G s β₀ Nc Kr r j U := by
  unfold ladFine facFine
  rw [ladWeight_gauge G hs_conj β₀ Nc hKr r (j + 1) g U,
    (hKr.step j).facMass_gauge (hKr.cost_gauge j) g U]

/-- **(2) `exp_mul_one_sub_le_of_box_ladder`.** THE FLOOR AT EVERY STEP OF EVERY LADDER: the same
bound at the fine weight of the step `j`, which holds the costs of all levels above, the normaliser
of the cost of the level `j` and Wilson's weight. The price `p` names the kernel of the step `j`
alone, so it is the same for every family of costs and every coefficient in them. -/
theorem exp_mul_one_sub_le_of_box_ladder (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (β₀ : ℝ) (hKr : LadderLaws G Nc Kr Rd) (r j : ℕ)
    (z : Site4D (scaleBox4D j Nc)) (g : G) {A : Set (Link4D (scaleBox4D (j + 1) Nc) → G)}
    (hA : MeasurableSet A) (hleave : ∀ U ∈ A, turned (Pi.mulSingle z g) U ∉ A)
    (V : Link4D (scaleBox4D j Nc) → G) {p q : ℝ} (hp0 : 0 ≤ p)
    (hp : ∀ U ∈ A, ∀ ℓ ∈ linksAt z, Real.exp (-p) * Kr.ker j ℓ U (V ℓ) ≤
      Kr.ker j ℓ U (gaugeTransform4D (Pi.mulSingle z g)⁻¹ V ℓ))
    (hq : ladStep s β₀ Nc Kr r j (Aᶜ.indicator fun _ ↦ (1 : ℝ)) V ≤ q) :
    Real.exp (-(8 * p)) * (1 - q) ≤ q := by
  obtain ⟨hFc, hFp⟩ := ladFine_props G hs β₀ Nc hKr r j
  exact exp_mul_one_sub_le_of_box (hKr.step j) hFc hFp (ladFine_gauge hs_conj β₀ hKr r j) z g hA
    hleave V hp0 hp hq

omit [T2Space G] [SecondCountableTopology G] in
/-- The factors of a stapled average at two values of the coarse link: their quotient is at least
    `exp (-(2 |a| B))` when the class function is at most `B` in size. -/
theorem exp_mul_stapledFactors_le {B : ℝ} (hB : ∀ g, |s g| ≤ B) (aSeq : ℕ → ℝ) (j : ℕ)
    (ℓ : Link4D (scaleBox4D j Nc)) (U : Link4D (scaleBox4D (j + 1) Nc) → G) (v v' : G) :
    Real.exp (-(2 * (|aSeq j| * B))) * stapledFactors G s aSeq Nc j ℓ U v ≤
      stapledFactors G s aSeq Nc j ℓ U v' := by
  have hb := Aperanton.WindowRecordOfColdBoxAndUnboundedColdIff4D.abs_stapledLinkAct_le hB
    (aSeq j) U ℓ
  unfold stapledFactors actFactor
  rw [← mul_div_assoc, ← Real.exp_add]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) ?_
  · have h1 := (abs_le.mp (hb v)).2
    have h2 := (abs_le.mp (hb v')).1
    linarith
  · unfold actNorm
    exact integral_nonneg fun v ↦ (Real.exp_pos _).le

/-- **(2) `exp_mul_one_sub_le_of_stapled_box`.** NO COST LOWERS THE CHANCE OF LEAVING A BOX BELOW A
    POWER OF THE KERNEL. For a ladder with the stapled kernels of the sharpnesses `aSeq`, ANY costs
    with the laws of a ladder, any depth, any coupling and any coarse field `V`: if the turn of one
    block by some `g` leaves the set `A` of fine fields and the chance under the step `j` of not
    being in `A` is at most `q`, then `exp (-(16 |aSeq j| B)) (1 - q) ≤ q`, `B` a bound of the class
    function. -/
theorem exp_mul_one_sub_le_of_stapled_box (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) {B : ℝ} (hB : ∀ g, |s g| ≤ B) (β₀ : ℝ)
    {aSeq : ℕ → ℝ} {cost : (j : ℕ) → (Link4D (scaleBox4D j Nc) → G) → ℝ}
    (hKr : LadderLaws G Nc ⟨stapledFactors G s aSeq Nc, cost⟩ Rd) (r j : ℕ)
    (z : Site4D (scaleBox4D j Nc)) (g : G) {A : Set (Link4D (scaleBox4D (j + 1) Nc) → G)}
    (hA : MeasurableSet A) (hleave : ∀ U ∈ A, turned (Pi.mulSingle z g) U ∉ A)
    (V : Link4D (scaleBox4D j Nc) → G) {q : ℝ}
    (hq : ladStep s β₀ Nc ⟨stapledFactors G s aSeq Nc, cost⟩ r j
      (Aᶜ.indicator fun _ ↦ (1 : ℝ)) V ≤ q) :
    Real.exp (-(16 * |aSeq j| * B)) * (1 - q) ≤ q := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 1)
  have h := exp_mul_one_sub_le_of_box_ladder hs hs_conj β₀ hKr r j z g hA hleave V
    (p := 2 * (|aSeq j| * B)) (by positivity)
    (fun U _ ℓ _ ↦ exp_mul_stapledFactors_le hB aSeq j ℓ U (V ℓ) _) hq
  have e : 8 * (2 * (|aSeq j| * B)) = 16 * |aSeq j| * B := by ring
  rwa [e] at h

/-- **(2) `price_le_of_stapled_box`.** THE EXPONENT OF EVERY BOUND OF A BOX. With the hypotheses
of `exp_mul_one_sub_le_of_stapled_box`: if the chance of leaving `A` is at most `exp (-P)` with
`log 2 ≤ P`, then `P ≤ 16 |aSeq j| B + log 2`, whatever the costs are. -/
theorem price_le_of_stapled_box (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) {B : ℝ} (hB : ∀ g, |s g| ≤ B) (β₀ : ℝ)
    {aSeq : ℕ → ℝ} {cost : (j : ℕ) → (Link4D (scaleBox4D j Nc) → G) → ℝ}
    (hKr : LadderLaws G Nc ⟨stapledFactors G s aSeq Nc, cost⟩ Rd) (r j : ℕ)
    (z : Site4D (scaleBox4D j Nc)) (g : G) {A : Set (Link4D (scaleBox4D (j + 1) Nc) → G)}
    (hA : MeasurableSet A) (hleave : ∀ U ∈ A, turned (Pi.mulSingle z g) U ∉ A)
    (V : Link4D (scaleBox4D j Nc) → G) {P : ℝ} (hP : Real.log 2 ≤ P)
    (hq : ladStep s β₀ Nc ⟨stapledFactors G s aSeq Nc, cost⟩ r j
      (Aᶜ.indicator fun _ ↦ (1 : ℝ)) V ≤ Real.exp (-P)) :
    P ≤ 16 * |aSeq j| * B + Real.log 2 := by
  have h := exp_mul_one_sub_le_of_stapled_box hs hs_conj hB β₀ hKr r j z g hA hleave V hq
  have h2 : Real.exp (-P) ≤ 2⁻¹ := by
    refine (Real.exp_le_exp.mpr (neg_le_neg hP)).trans (le_of_eq ?_)
    rw [Real.exp_neg, Real.exp_log two_pos]
  have h3 : Real.exp (-(16 * |aSeq j| * B + Real.log 2)) ≤ Real.exp (-P) := by
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log two_pos]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) h
    linarith
  have h5 := Real.exp_le_exp.mp h3
  linarith

end LadderFloor

/-! ### 3. Which boxes a turn leaves -/

section Boxes

/-- **(3) `turned_notMem_of_link`.** A TURN LEAVES EVERY BOX. If in the set `A` the value of one
fine link `e` from the block `z` to another block lies in a set `S` of the group, and `g` carries
`S` off itself, then the turn of the block `z` by `g` leaves `A`. The other links are free. -/
theorem turned_notMem_of_link {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {z : Site4D Nc} {e : Link4D Nf}
    (h1 : fineBlock4D hNf e.1 = z) (h2 : fineBlock4D hNf (shiftSite4D e.1 e.2) ≠ z) {g : G}
    {S : Set G} (hS : ∀ u ∈ S, g * u ∉ S) {A : Set (Link4D Nf → G)} (hA : ∀ U ∈ A, U e ∈ S) :
    ∀ U ∈ A, turned (Pi.mulSingle z g) U ∉ A := by
  intro U hU hcon
  have h3 := hA _ hcon
  have e1 : fineLiftGauge (Nf := Nf) (Pi.mulSingle z g : Site4D Nc → G) e.1 = g := by
    change (Pi.mulSingle z g : Site4D Nc → G) (fineBlock4D hNf e.1) = g
    rw [h1, Pi.mulSingle_eq_same]
  have e2 : fineLiftGauge (Nf := Nf) (Pi.mulSingle z g : Site4D Nc → G)
      (shiftSite4D e.1 e.2) = 1 := by
    change (Pi.mulSingle z g : Site4D Nc → G) (fineBlock4D hNf (shiftSite4D e.1 e.2)) = 1
    exact Pi.mulSingle_eq_of_ne h2 _
  have h4 : turned (Pi.mulSingle z g : Site4D Nc → G) U e = g * U e := by
    unfold turned gaugeTransform4D
    rw [e1, e2, inv_one, mul_one]
  rw [h4] at h3
  exact hS _ (hA U hU) h3

/-- **(3) `mul_notMem_ball`.** THE BALLS. For a distance that is invariant under multiplication
from the right, a ball of the radius `ρ` about any `u₀` is carried off itself by every `g` farther
than `2 ρ` from the unit. -/
theorem mul_notMem_ball {G : Type*} [Group G] {d : G → G → ℝ} (hsymm : ∀ a b, d a b = d b a)
    (htri : ∀ a b c, d a c ≤ d a b + d b c) (hinv : ∀ a b c, d (a * c) (b * c) = d a b)
    {u₀ g : G} {ρ : ℝ} (hg : 2 * ρ < d g 1) :
    ∀ u ∈ {u | d u u₀ ≤ ρ}, g * u ∉ {u | d u u₀ ≤ ρ} := by
  intro u hu hcon
  have h1 : d g 1 = d (g * u) u := by rw [← hinv g 1 u, one_mul]
  have h2 := htri (g * u) u₀ u
  have h3 : d u₀ u ≤ ρ := (hsymm u₀ u).le.trans hu
  have h4 : d (g * u) u₀ ≤ ρ := hcon
  linarith

end Boxes

/-! ### 4. A cost with a coefficient, against weights of the finest field -/

section Cost

/-- **(4) `withCost`.** THE LADDER WITH A FURTHER COST: at every level `j` the factor
    `exp (-(lam j * Phi j V))`. -/
def withCost {G : Type*} {Nc : Fin 4 → ℕ} (Kr : LadderSteps G Nc) (lam : ℕ → ℝ)
    (Phi : (j : ℕ) → (Link4D (scaleBox4D j Nc) → G) → ℝ) : LadderSteps G Nc where
  ker := Kr.ker
  cost := fun j V ↦ Kr.cost j V * Real.exp (-(lam j * Phi j V))

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {s : G → ℝ} {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {Kr : LadderSteps G Nc} {Rd : LadderReads Nc}
  {Phi : (j : ℕ) → (Link4D (scaleBox4D j Nc) → G) → ℝ} {lam : ℕ → ℝ}

omit [T2Space G] [SecondCountableTopology G] in
/-- The further cost keeps the laws of a ladder, at every coefficient. -/
theorem ladderLaws_withCost (hKr : LadderLaws G Nc Kr Rd) (hΦc : ∀ j, Continuous (Phi j))
    (hΦg : ∀ (j : ℕ) (γ : Site4D (scaleBox4D j Nc) → G) (V : Link4D (scaleBox4D j Nc) → G),
      Phi j (gaugeTransform4D γ V) = Phi j V) (lam : ℕ → ℝ) :
    LadderLaws G Nc (withCost Kr lam Phi) Rd where
  step := hKr.step
  cost_cont j := (hKr.cost_cont j).mul
    (Real.continuous_exp.comp (continuous_const.mul (hΦc j)).neg)
  cost_pos j V := mul_pos (hKr.cost_pos j V) (Real.exp_pos _)
  cost_gauge j γ V := by
    change Kr.cost j (gaugeTransform4D γ V) * Real.exp (-(lam j * Phi j (gaugeTransform4D γ V))) =
      Kr.cost j V * Real.exp (-(lam j * Phi j V))
    rw [hKr.cost_gauge, hΦg]

/-- **(4) `ladBack_withCost_le`.** ROUGH PLACES OF A LEVEL AT EVERY VALUE OF THE LEVEL ABOVE, WITH
THE COEFFICIENT WRITTEN OUT. Let the kernel of the step `j` times its other costs vary by at most
the factor `R` with the coarse field, at every fine field, and let `v` be a lower bound of the Haar
measure of `Phi j ≤ δ / 2`. If the coefficient is at least `(2 / δ) log (R / (v ε))`, then at EVERY
field `U` of the level `j + 1` the upward mean of a function of at most one that lives where `Phi
j` is at least `δ` is at most `ε`. -/
theorem ladBack_withCost_le (hKr : LadderLaws G Nc Kr Rd) (hΦc : ∀ j, Continuous (Phi j))
    {j : ℕ} {R v δ ε : ℝ} (hR0 : 0 < R)
    (hR : ∀ (U : Link4D (scaleBox4D (j + 1) Nc) → G) (V V' : Link4D (scaleBox4D j Nc) → G),
      kerOf (Kr.ker j) U V * Kr.cost j V ≤ R * (kerOf (Kr.ker j) U V' * Kr.cost j V'))
    (hδ : 0 < δ) (hε : 0 < ε) (hv : 0 < v)
    (hvΦ : v ≤ (linkHaar4D G (scaleBox4D j Nc)).real {V | Phi j V ≤ δ / 2}) (hlam0 : 0 ≤ lam j)
    (hlam : 2 / δ * Real.log (R / (v * ε)) ≤ lam j)
    {g : (Link4D (scaleBox4D j Nc) → G) → ℝ} (hg : Continuous g)
    (hg1 : ∀ V, g V ≤ 1) (hgΦ : ∀ V, g V ≠ 0 → δ ≤ Phi j V)
    (U : Link4D (scaleBox4D (j + 1) Nc) → G) :
    ladBack Nc (withCost Kr lam Phi) j g U ≤ ε := by
  have hP : IsProbabilityMeasure (linkHaar4D G (scaleBox4D j Nc)) :=
    linkHaar4D_isProbabilityMeasure G (scaleBox4D j Nc)
  set q₀ : (Link4D (scaleBox4D j Nc) → G) → ℝ := fun V ↦ kerOf (Kr.ker j) U V * Kr.cost j V
    with hq₀
  set w : (Link4D (scaleBox4D j Nc) → G) → ℝ := fun V ↦ Real.exp (-(lam j * Phi j V)) with hw
  have hkc : Continuous fun V : Link4D (scaleBox4D j Nc) → G ↦ kerOf (Kr.ker j) U V :=
    (hKr.step j).cont.comp (continuous_const.prodMk continuous_id)
  have hqc : Continuous q₀ := hkc.mul (hKr.cost_cont j)
  have hwc : Continuous w := Real.continuous_exp.comp (continuous_const.mul (hΦc j)).neg
  have hq0 : ∀ V, 0 < q₀ V := fun V ↦
    mul_pos ((hKr.step j).link.kerOf_pos U V) (hKr.cost_pos j V)
  have hw0 : ∀ V, 0 < w V := fun V ↦ Real.exp_pos _
  have hi : ∀ {f : (Link4D (scaleBox4D j Nc) → G) → ℝ}, Continuous f →
      Integrable f (linkHaar4D G (scaleBox4D j Nc)) := fun hf ↦
    integrable_continuous_linkHaar4D G hf
  set A : Set (Link4D (scaleBox4D j Nc) → G) := {V | Phi j V ≤ δ / 2} with hA
  have hAm : MeasurableSet A := (isClosed_le (hΦc j) continuous_const).measurableSet
  set I : ℝ := ∫ V in A, q₀ V ∂(linkHaar4D G (scaleBox4D j Nc)) with hI
  -- the integral of the kernel over all fields against the one over the calm ones
  have h1 : ∀ V, q₀ V ≤ R * I / v := fun V ↦ by
    rw [le_div_iff₀ hv]
    calc q₀ V * v ≤ q₀ V * (linkHaar4D G (scaleBox4D j Nc)).real A :=
          mul_le_mul_of_nonneg_left hvΦ (hq0 V).le
      _ = ∫ _V' in A, q₀ V ∂(linkHaar4D G (scaleBox4D j Nc)) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ V' in A, R * q₀ V' ∂(linkHaar4D G (scaleBox4D j Nc)) :=
          setIntegral_mono_on (hi continuous_const).integrableOn
            (hi (continuous_const.mul hqc)).integrableOn hAm fun V' _ ↦ hR U V V'
      _ = R * I := integral_const_mul _ _
  have hI0 : 0 ≤ I := setIntegral_nonneg hAm fun V _ ↦ (hq0 V).le
  have h2 : (∫ V, q₀ V * w V * g V ∂(linkHaar4D G (scaleBox4D j Nc))) ≤
      R * I / v * Real.exp (-(lam j * δ)) := by
    have hc0 : 0 ≤ R * I / v := div_nonneg (mul_nonneg hR0.le hI0) hv.le
    calc (∫ V, q₀ V * w V * g V ∂(linkHaar4D G (scaleBox4D j Nc))) ≤
          ∫ _V : Link4D (scaleBox4D j Nc) → G, R * I / v * Real.exp (-(lam j * δ))
            ∂(linkHaar4D G (scaleBox4D j Nc)) := by
          refine integral_mono (hi ((hqc.mul hwc).mul hg)) (hi continuous_const) fun V ↦ ?_
          dsimp only
          by_cases h0 : g V = 0
          · rw [h0, mul_zero]
            exact mul_nonneg hc0 (Real.exp_pos _).le
          · have h3 : w V ≤ Real.exp (-(lam j * δ)) :=
              Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (hgΦ V h0) hlam0))
            calc q₀ V * w V * g V ≤ q₀ V * w V * 1 :=
                  mul_le_mul_of_nonneg_left (hg1 V) (mul_pos (hq0 V) (hw0 V)).le
              _ = q₀ V * w V := mul_one _
              _ ≤ R * I / v * Real.exp (-(lam j * δ)) :=
                  mul_le_mul (h1 V) h3 (hw0 V).le hc0
      _ = R * I / v * Real.exp (-(lam j * δ)) := by
          rw [integral_const, probReal_univ, one_smul]
  have h4 : Real.exp (-(lam j * (δ / 2))) * I ≤
      ∫ V, q₀ V * w V ∂(linkHaar4D G (scaleBox4D j Nc)) := by
    calc Real.exp (-(lam j * (δ / 2))) * I =
          ∫ V in A, Real.exp (-(lam j * (δ / 2))) * q₀ V ∂(linkHaar4D G (scaleBox4D j Nc)) :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ V in A, q₀ V * w V ∂(linkHaar4D G (scaleBox4D j Nc)) := by
          refine setIntegral_mono_on (hi (continuous_const.mul hqc)).integrableOn
            (hi (hqc.mul hwc)).integrableOn hAm fun V hV ↦ ?_
          have h5 : Real.exp (-(lam j * (δ / 2))) ≤ w V :=
            Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hV hlam0))
          calc Real.exp (-(lam j * (δ / 2))) * q₀ V ≤ w V * q₀ V :=
                mul_le_mul_of_nonneg_right h5 (hq0 V).le
            _ = q₀ V * w V := mul_comm _ _
      _ ≤ ∫ V, q₀ V * w V ∂(linkHaar4D G (scaleBox4D j Nc)) :=
          setIntegral_le_integral (hi (hqc.mul hwc))
            (Filter.Eventually.of_forall fun V ↦ (mul_pos (hq0 V) (hw0 V)).le)
  -- the quotient
  have hN : facMass G (Kr.ker j) ((withCost Kr lam Phi).cost j) U =
      ∫ V, q₀ V * w V ∂(linkHaar4D G (scaleBox4D j Nc)) := by
    unfold facMass
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change kerOf (Kr.ker j) U V * (Kr.cost j V * w V) = kerOf (Kr.ker j) U V * Kr.cost j V * w V
    ring
  have hNpos : 0 < ∫ V, q₀ V * w V ∂(linkHaar4D G (scaleBox4D j Nc)) :=
    integral_linkHaar4D_pos (hqc.mul hwc) fun V ↦ mul_pos (hq0 V) (hw0 V)
  have hback : ladBack Nc (withCost Kr lam Phi) j g U =
      (∫ V, q₀ V * w V * g V ∂(linkHaar4D G (scaleBox4D j Nc))) /
        ∫ V, q₀ V * w V ∂(linkHaar4D G (scaleBox4D j Nc)) := by
    rw [← integral_div]
    unfold ladBack
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change kerOf (Kr.ker j) U V * (Kr.cost j V * w V) /
        facMass G (Kr.ker j) ((withCost Kr lam Phi).cost j) U * g V = _
    rw [hN]
    change _ = kerOf (Kr.ker j) U V * Kr.cost j V * w V * g V / _
    ring
  rw [hback, div_le_iff₀ hNpos]
  -- the coefficient pays the factor
  have hve : 0 < v * ε := mul_pos hv hε
  have h6 : R / (v * ε) ≤ Real.exp (lam j * (δ / 2)) := by
    rw [← Real.log_le_iff_le_exp (div_pos hR0 hve)]
    have h7 := mul_le_mul_of_nonneg_right hlam (half_pos hδ).le
    have h8 : 2 / δ * Real.log (R / (v * ε)) * (δ / 2) = Real.log (R / (v * ε)) := by
      field_simp
    linarith
  have h9 : R / v * Real.exp (-(lam j * δ)) ≤ ε * Real.exp (-(lam j * (δ / 2))) := by
    have e1 : R / v = R / (v * ε) * ε := by field_simp
    have e2 : Real.exp (lam j * (δ / 2)) * Real.exp (-(lam j * δ)) =
        Real.exp (-(lam j * (δ / 2))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc R / v * Real.exp (-(lam j * δ)) =
          R / (v * ε) * (ε * Real.exp (-(lam j * δ))) := by rw [e1]; ring
      _ ≤ Real.exp (lam j * (δ / 2)) * (ε * Real.exp (-(lam j * δ))) :=
          mul_le_mul_of_nonneg_right h6 (mul_pos hε (Real.exp_pos _)).le
      _ = ε * (Real.exp (lam j * (δ / 2)) * Real.exp (-(lam j * δ))) := by ring
      _ = ε * Real.exp (-(lam j * (δ / 2))) := by rw [e2]
  calc (∫ V, q₀ V * w V * g V ∂(linkHaar4D G (scaleBox4D j Nc))) ≤
        R * I / v * Real.exp (-(lam j * δ)) := h2
    _ = R / v * Real.exp (-(lam j * δ)) * I := by ring
    _ ≤ ε * Real.exp (-(lam j * (δ / 2))) * I := mul_le_mul_of_nonneg_right h9 hI0
    _ = ε * (Real.exp (-(lam j * (δ / 2))) * I) := by ring
    _ ≤ ε * ∫ V, q₀ V * w V ∂(linkHaar4D G (scaleBox4D j Nc)) :=
        mul_le_mul_of_nonneg_left h4 hε.le

omit [T2Space G] [SecondCountableTopology G] in
/-- **(4) THE FACTOR `R` FOR THE STAPLED KERNELS**: `exp (2 |a| B)` for every coarse link of the
    level. -/
theorem kerOf_stapled_le {B : ℝ} (hB : ∀ g, |s g| ≤ B) (aSeq : ℕ → ℝ) (j : ℕ)
    (hpos : ∀ (ℓ : Link4D (scaleBox4D j Nc)) (U : Link4D (scaleBox4D (j + 1) Nc) → G) (u : G),
      0 < stapledFactors G s aSeq Nc j ℓ U u)
    (U : Link4D (scaleBox4D (j + 1) Nc) → G) (V V' : Link4D (scaleBox4D j Nc) → G) :
    kerOf (stapledFactors G s aSeq Nc j) U V ≤
      Real.exp (2 * (|aSeq j| * B) * Fintype.card (Link4D (scaleBox4D j Nc))) *
        kerOf (stapledFactors G s aSeq Nc j) U V' := by
  have h1 : ∀ ℓ : Link4D (scaleBox4D j Nc), stapledFactors G s aSeq Nc j ℓ U (V ℓ) ≤
      Real.exp (2 * (|aSeq j| * B)) * stapledFactors G s aSeq Nc j ℓ U (V' ℓ) := fun ℓ ↦ by
    have h2 := mul_le_mul_of_nonneg_left
      (exp_mul_stapledFactors_le hB aSeq j ℓ U (V ℓ) (V' ℓ)) (Real.exp_pos (2 * (|aSeq j| * B))).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h2
  unfold kerOf
  calc (∏ ℓ : Link4D (scaleBox4D j Nc), stapledFactors G s aSeq Nc j ℓ U (V ℓ)) ≤
        ∏ ℓ : Link4D (scaleBox4D j Nc),
          Real.exp (2 * (|aSeq j| * B)) * stapledFactors G s aSeq Nc j ℓ U (V' ℓ) :=
        prod_le_prod₀ (fun ℓ _ ↦ (hpos ℓ U (V ℓ)).le) fun ℓ _ ↦ h1 ℓ
    _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul,
          mul_comm (2 * (|aSeq j| * B))]

/-- The blocks of a function that is not negative are not negative. -/
theorem ladBlock_nonneg (hs : Continuous s) (β₀ : ℝ) (hKr : LadderLaws G Nc Kr Rd) {r : ℕ}
    {H : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hH0 : ∀ U, 0 ≤ H U) :
    ∀ n k : ℕ, k + n = r → ∀ V, 0 ≤ ladBlock s β₀ Nc Kr r H k V
  | 0, k, hk, V => by
      obtain rfl : k = r := hk
      rw [ladBlock_top]
      exact hH0 V
  | n + 1, k, hk, V => by
      have hkr : k < r := by omega
      rw [ladBlock_step s β₀ Nc Kr hkr H]
      exact ladStep_nonneg hs β₀ Nc hKr r k
        (ladBlock_nonneg hs β₀ hKr hH0 n (k + 1) (by omega)) V

/-- The mean of the block of a function is its mean under Wilson's law, at every level. -/
theorem ladMean_ladBlock_eq (hs : Continuous s) (β₀ : ℝ) (hKr : LadderLaws G Nc Kr Rd) {r : ℕ}
    {H : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hH : Continuous H) :
    ∀ n k : ℕ, k + n = r → ladMean s β₀ Nc Kr r k (ladBlock s β₀ Nc Kr r H k) =
      ymExpect4D G s β₀ (scaleBox4D r Nc) H
  | 0, k, hk => by
      obtain rfl : k = r := hk
      rw [ladBlock_top, ladMean_top]
  | n + 1, k, hk => by
      have hkr : k < r := by omega
      rw [ladBlock_step s β₀ Nc Kr hkr H, ← ladMean_succ hs β₀ Nc hKr hkr
        (continuous_ladBlock hs β₀ Nc hKr r hH (k + 1) hkr)]
      exact ladMean_ladBlock_eq hs β₀ hKr hH n (k + 1) (by omega)

/-- **(4) `ladMean_mul_ladBlock_withCost_le`.** ROUGH PLACES OF A LEVEL AGAINST EVERY WEIGHT OF THE
    FINEST FIELD. With the coefficient of `ladBack_withCost_le` at a level `j` below the finest: for
    every continuous `H ≥ 0` of the finest field the mean at the level `j` of the rough places times
    the block of `H` is at most `ε` times Wilson's mean of `H`. -/
theorem ladMean_mul_ladBlock_withCost_le (hs : Continuous s) (β₀ : ℝ)
    (hKr : LadderLaws G Nc Kr Rd) (hΦc : ∀ j, Continuous (Phi j))
    (hΦg : ∀ (j : ℕ) (γ : Site4D (scaleBox4D j Nc) → G) (V : Link4D (scaleBox4D j Nc) → G),
      Phi j (gaugeTransform4D γ V) = Phi j V)
    {r j : ℕ} (hj : j < r) {R v δ ε : ℝ} (hR0 : 0 < R)
    (hR : ∀ (U : Link4D (scaleBox4D (j + 1) Nc) → G) (V V' : Link4D (scaleBox4D j Nc) → G),
      kerOf (Kr.ker j) U V * Kr.cost j V ≤ R * (kerOf (Kr.ker j) U V' * Kr.cost j V'))
    (hδ : 0 < δ) (hε : 0 < ε) (hv : 0 < v)
    (hvΦ : v ≤ (linkHaar4D G (scaleBox4D j Nc)).real {V | Phi j V ≤ δ / 2}) (hlam0 : 0 ≤ lam j)
    (hlam : 2 / δ * Real.log (R / (v * ε)) ≤ lam j)
    {g : (Link4D (scaleBox4D j Nc) → G) → ℝ} (hg : Continuous g)
    (hg1 : ∀ V, g V ≤ 1) (hgΦ : ∀ V, g V ≠ 0 → δ ≤ Phi j V)
    {H : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hH : Continuous H) (hH0 : ∀ U, 0 ≤ H U) :
    ladMean s β₀ Nc (withCost Kr lam Phi) r j
        (fun V ↦ g V * ladBlock s β₀ Nc (withCost Kr lam Phi) r H j V) ≤
      ε * ymExpect4D G s β₀ (scaleBox4D r Nc) H := by
  have hL := ladderLaws_withCost hKr hΦc hΦg lam
  have hBc := continuous_ladBlock hs β₀ Nc hL r hH (j + 1) hj
  have hB0 := ladBlock_nonneg hs β₀ hL hH0 (r - (j + 1)) (j + 1) (by omega)
  rw [ladBlock_step s β₀ Nc (withCost Kr lam Phi) hj H]
  have e1 := ladMean_mul_ladStep_of_integrable hs β₀ Nc hL hj
    (P := ladBlock s β₀ Nc (withCost Kr lam Phi) r H (j + 1))
    (integrable_continuous_linkHaar4D G ((ladWeight_props G hs β₀ Nc hL r (j + 1)).1.mul hBc)) hg
  rw [e1]
  calc ladMean s β₀ Nc (withCost Kr lam Phi) r (j + 1)
        (fun U ↦ ladBack Nc (withCost Kr lam Phi) j g U *
          ladBlock s β₀ Nc (withCost Kr lam Phi) r H (j + 1) U) ≤
        ladMean s β₀ Nc (withCost Kr lam Phi) r (j + 1)
          (fun U ↦ ε * ladBlock s β₀ Nc (withCost Kr lam Phi) r H (j + 1) U) :=
        ladMean_mono hs β₀ Nc hL r (j + 1) ((continuous_ladBack Nc hL j hg).mul hBc)
          (continuous_const.mul hBc) fun U ↦ mul_le_mul_of_nonneg_right
            (ladBack_withCost_le hKr hΦc hR0 hR hδ hε hv hvΦ hlam0 hlam hg hg1 hgΦ U) (hB0 U)
    _ = ε * ladMean s β₀ Nc (withCost Kr lam Phi) r (j + 1)
          (ladBlock s β₀ Nc (withCost Kr lam Phi) r H (j + 1)) :=
        ladMean_const_mul s β₀ Nc (withCost Kr lam Phi) r (j + 1) ε _
    _ = ε * ymExpect4D G s β₀ (scaleBox4D r Nc) H := by
        rw [ladMean_ladBlock_eq hs β₀ hL hH (r - (j + 1)) (j + 1) (by omega)]

/-- **(4) `exists_coefficient`.** A COEFFICIENT EXISTS AT EVERY LATTICE AND LEVEL. It is chosen
after the kernels, the other costs, the box and the level, and it serves every larger one. -/
theorem exists_coefficient (hKr : LadderLaws G Nc Kr Rd) (hΦc : ∀ j, Continuous (Phi j)) (j : ℕ)
    (hΦ1 : Phi j (fun _ ↦ 1) = 0) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ lam₀ : ℝ, 0 ≤ lam₀ ∧ ∀ lam : ℕ → ℝ, lam₀ ≤ lam j →
      ∀ g : (Link4D (scaleBox4D j Nc) → G) → ℝ, Continuous g → (∀ V, g V ≤ 1) →
        (∀ V, g V ≠ 0 → δ ≤ Phi j V) → ∀ U, ladBack Nc (withCost Kr lam Phi) j g U ≤ ε := by
  have hqc : Continuous fun x : (Link4D (scaleBox4D (j + 1) Nc) → G) ×
      (Link4D (scaleBox4D j Nc) → G) ↦ kerOf (Kr.ker j) x.1 x.2 * Kr.cost j x.2 :=
    (hKr.step j).cont.mul ((hKr.cost_cont j).comp continuous_snd)
  have hq0 : ∀ x : (Link4D (scaleBox4D (j + 1) Nc) → G) × (Link4D (scaleBox4D j Nc) → G),
      0 < kerOf (Kr.ker j) x.1 x.2 * Kr.cost j x.2 := fun x ↦
    mul_pos ((hKr.step j).link.kerOf_pos x.1 x.2) (hKr.cost_pos j x.2)
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hqc.continuousOn
  obtain ⟨x₁, -, hx₁⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hqc.continuousOn
  set m := kerOf (Kr.ker j) x₀.1 x₀.2 * Kr.cost j x₀.2 with hm
  set M := kerOf (Kr.ker j) x₁.1 x₁.2 * Kr.cost j x₁.2 with hM
  have hm0 : 0 < m := hq0 x₀
  have hM0 : 0 < M := hq0 x₁
  have hR : ∀ (U : Link4D (scaleBox4D (j + 1) Nc) → G) (V V' : Link4D (scaleBox4D j Nc) → G),
      kerOf (Kr.ker j) U V * Kr.cost j V ≤ M / m * (kerOf (Kr.ker j) U V' * Kr.cost j V') :=
    fun U V V' ↦ by
      have h1 : kerOf (Kr.ker j) U V * Kr.cost j V ≤ M := hx₁ (Set.mem_univ (U, V))
      have h2 : m ≤ kerOf (Kr.ker j) U V' * Kr.cost j V' := hx₀ (Set.mem_univ (U, V'))
      calc kerOf (Kr.ker j) U V * Kr.cost j V ≤ M := h1
        _ = M / m * m := (div_mul_cancel₀ M hm0.ne').symm
        _ ≤ M / m * (kerOf (Kr.ker j) U V' * Kr.cost j V') :=
            mul_le_mul_of_nonneg_left h2 (div_pos hM0 hm0).le
  have hv : 0 < (linkHaar4D G (scaleBox4D j Nc)).real {V | Phi j V ≤ δ / 2} := by
    have hP : IsProbabilityMeasure (linkHaar4D G (scaleBox4D j Nc)) :=
      linkHaar4D_isProbabilityMeasure G (scaleBox4D j Nc)
    have hO : (linkHaar4D G (scaleBox4D j Nc)).IsOpenPosMeasure := by
      unfold linkHaar4D
      infer_instance
    have h1 : IsOpen {V : Link4D (scaleBox4D j Nc) → G | Phi j V < δ / 2} :=
      isOpen_lt (hΦc j) continuous_const
    have h2 : 0 < (linkHaar4D G (scaleBox4D j Nc)) {V | Phi j V < δ / 2} :=
      h1.measure_pos _ ⟨fun _ ↦ 1, by
        change Phi j (fun _ ↦ 1) < δ / 2
        rw [hΦ1]
        exact half_pos hδ⟩
    have h3 : (linkHaar4D G (scaleBox4D j Nc)) {V | Phi j V < δ / 2} ≤
        (linkHaar4D G (scaleBox4D j Nc)) {V | Phi j V ≤ δ / 2} :=
      measure_mono fun V (hV : Phi j V < δ / 2) ↦ hV.le
    exact ENNReal.toReal_pos (h2.trans_le h3).ne' (measure_ne_top _ _)
  refine ⟨max 0 (2 / δ * Real.log (M / m /
    ((linkHaar4D G (scaleBox4D j Nc)).real {V | Phi j V ≤ δ / 2} * ε))), le_max_left _ _,
    fun lam hlam g hg hg1 hgΦ U ↦ ?_⟩
  exact ladBack_withCost_le hKr hΦc (div_pos hM0 hm0) hR hδ hε hv le_rfl
    ((le_max_left _ _).trans hlam) ((le_max_right _ _).trans hlam) hg hg1 hgΦ U

end Cost

end

end Aperanton.TurnOfABlockAndRoughPlacesUnderCostsOfAnyCoefficient4D
