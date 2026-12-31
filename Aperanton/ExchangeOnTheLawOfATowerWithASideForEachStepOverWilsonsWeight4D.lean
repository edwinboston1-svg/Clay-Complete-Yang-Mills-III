/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
import Aperanton.ExchangeWithNumbersOfEachLevelAcrossACleanLayer4D
import Aperanton.TowerOfBlockStepsWithASideAndARadiusForEachStep4D
import Mathlib.Probability.ProductMeasure

/-!
# The exchange for the law of a tower with a side for each step over Wilson's weight

Namespace `Aperanton.ExchangeOnTheLawOfATowerWithASideForEachStep4D`.

## What it binds

`T` block steps over the periodic lattice of four dimensions, the step `j` with the side `L j`, for
a compact group `G` and a continuous function `s` on it. The finest field has Wilson's weight at the
coupling `β`. In the step `j` the frames of the coarse sites are drawn with the density
`exp (-m j E)` of their energy over the links of the cubes of side `3 L j`, divided by its integral,
and every coarse link is drawn from its law round the mean of the lines of length `L j` read in
these frames, with the number `a j`: this is the joint density of root 2964. The coarsest field `V`
is held. `towerDensity` is the density of all links and all frames of all steps over `V`, and
`towerMean` the mean under it, divided by its own integral. Every step has a radius `R j` of its
balls.

## What it proves

1. THE DENSITY IS A PRODUCT OF FACTORS OF FINITE RANGE (`prod_factor`). The integral of the weight
   of all frames of a step is the product of the integrals over the single coarse sites
   (`integral_frames`), so the normaliser of a step does not join far places.
2. A FACTOR READS ONE WINDOW OF THREE BLOCKS (`factor_congr`): the frames of one coarse site and the
   links between them; or the frames of the two ends of a coarse link at the starts and ends of its
   lines, the links of these lines, and this coarse link; or the four links of one plaquette.
3. THE COARSEST FIELD ENTERS ONLY THE LAWS OF ITS OWN LINKS (`factor_eq_of_agree`).
4. THE LAWS OVER TWO COARSEST FIELDS ARE A PAIR of root 2982 (`tower_pair`), for every choice of
   clean sets that read the own cell and the cells of the levels before it.
5. THE EXCHANGE FOR THE ACTUAL LAW (`tower_exchange`). If the two coarsest fields differ only at
   links that start in `B`, and in one ball at every level `i` rough places are rare at every
   outside and the far field is forgotten, with numbers of at most `θ i ^ 3`, and
   `16 K N θ (i + 1) ^ 2 ≤ θ i` with the counts of the two levels, then the means of a function with
   values in `[0, 1]` that reads cells next to `A` differ by at most `towerBound R S₀ θ |A| n`, as
   soon as `A` and `B` are more than `n + 1` strides and one margin apart. The bound, the stride and
   the margin read the numbers of the first step alone.

## The use

The two inputs are statements on one ball of an explicit law, level by level, each with the numbers
of its own level. The passage from the ball to a distance on the coarsest lattice, through all
levels and with the normaliser of the law, is done here once for every tower of any depth, every
volume and all couplings, also where the couplings of the levels differ without a bound.

## The proof

The product of the Haar probabilities over pairs of a coarse and a fine site is a product over the
coarse sites of products over the fine sites, which splits the integral over the frames. The
places of the cells and their counts are those of root 3001, and the exchange is that of
root 2982.

## The row

Root 2964 holds the kernel of one step, its normalisation and the rare rough plaquettes over every
coarse field; root 3001 the places of the links and frames of a tower with a side and a radius for
each step; root 2982 the exchange with numbers of each level. This module binds the three to one
law.

## The constants at the values the hypotheses force

`Fits`: `3 L q ≤ R q` and `22 ^ 3 R (q + 1) ≤ R q L (q + 1)`. The counts are at most
`85 (2 R q (484 + L (q + 1)) + 1) ^ 4` and `85 (2 (18 (S₀ + 1) + 3) 484 R q + 1) ^ 4`. With
`θ i = 1 / κ` at the coupling `κ` of a level the condition between two levels is one between a power
of the numbers of these steps and the coupling. One stride is `(18 (S₀ + 1) + 3) 484 R 0 / L 0`
spacings of the coarsest lattice.

## The controls

`V = V'`: the bound holds with the left side zero. `T = 1`: the law of a single step over Wilson's
weight. The forged claim leaves out that the two coarsest fields agree at a link: then its own law
is another one, and the kernel refuses the claim.

## The field it works towards

The class of every level of a ladder of block steps: the influence of a far change of the coarsest
field on the law of all finer levels, with a rate that reads the coarsest step alone.

## The names it supplies

`siteEnergy`; `siteEnergy_congr`; `continuous_siteExp`; `siteNorm`; `siteNorm_congr`;
`integral_frames`; `siteNorm_pos`; `continuous_siteNorm`; `continuous_linkLaw_comp`;
`linePull_congr`; `linkLaw_congr`; `links`; `frames`; `continuous_links`; `continuous_frames`;
`seenBy`; `mem_seenBy`; `links_congr`; `frames_congr`; `links_own_congr`; `links_last_congr`;
`towerDensity`; `Spot`; `factor`; `prod_factor`; `factor_pos`; `continuous_factor`;
`towerDensity_pos`; `continuous_towerDensity`; `towerMean`; `integral_towerDensity_pos`; `readBy`;
`window_along`; `beside_of_mem`; `factor_congr`; `factor_eq_of_agree`; `towerCells`;
`towerWeight`; `stride`; `margin`; `gap_first`; `reach_towerCells`; `close_towerCells`;
`prod_ofReal_factor`; `weight_tower`; `Fits`; `Fits.pos`; `Fits.range_cast`; `tower_pair`;
`ofReal_towerMean`; `towerMean_nonneg`; `towerBound`; `tower_exchange`.

## The domain of the statements

Every compact group with a countable base, every continuous `s`, every real `β` and all real numbers
`m j`, `a j`; every four sides `N μ ≥ 1` with `N 0 ≥ 2`; every number `T ≥ 1` of steps; all sides
`L j` and radii `R j` that satisfy `Fits`; every two numbers `1 ≤ s₀ ≤ S₀`; every sequence
`θ i ≤ 1`.
-/

set_option autoImplicit false

namespace Aperanton.ExchangeOnTheLawOfATowerWithASideForEachStep4D

open MeasureTheory
open scoped ENNReal NNReal
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (along)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
open Aperanton.TwoLawsRevealedTogetherCellByCell4D (Weight ReadOff)
open Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D
open Aperanton.ExchangeAcrossACleanLayerThroughAllLevels4D (Pair)
open Aperanton.ExchangeWithNumbersOfEachLevel4D
open Aperanton.LinksAndFramesOfATowerAsCells4D (blockOf Beside)
open Aperanton.TowerWithASideForEachStep4D

noncomputable section

/-! ## 1. The frames of one coarse site -/

section Site

variable {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ}

/-- The energy of the frames `q` of one coarse site over the links of the set `D`. -/
def siteEnergy (s : G → ℝ) (D : Finset (Link4D Nf)) (U : Link4D Nf → G) (q : Site4D Nf → G) :
    ℝ :=
  ∑ e ∈ D, (s 1 - s ((q e.1)⁻¹ * U e * q (shiftSite4D e.1 e.2)))

theorem siteEnergy_congr {s : G → ℝ} {D : Finset (Link4D Nf)} {U U' : Link4D Nf → G}
    {q q' : Site4D Nf → G} (hU : ∀ e ∈ D, U e = U' e)
    (hq : ∀ e ∈ D, q e.1 = q' e.1 ∧ q (shiftSite4D e.1 e.2) = q' (shiftSite4D e.1 e.2)) :
    siteEnergy s D U q = siteEnergy s D U' q' := by
  unfold siteEnergy
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [hU e he, (hq e he).1, (hq e he).2]

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem continuous_siteExp {s : G → ℝ} (hs : Continuous s) (m : ℝ) (D : Finset (Link4D Nf)) :
    Continuous fun p : (Link4D Nf → G) × (Site4D Nf → G) ↦
      Real.exp (-(m * siteEnergy s D p.1 p.2)) := by
  have h1 : ∀ z, Continuous fun p : (Link4D Nf → G) × (Site4D Nf → G) ↦ p.2 z :=
    fun z ↦ (continuous_apply z).comp continuous_snd
  have h2 : ∀ e, Continuous fun p : (Link4D Nf → G) × (Site4D Nf → G) ↦ p.1 e :=
    fun e ↦ (continuous_apply e).comp continuous_fst
  have h3 : Continuous fun p : (Link4D Nf → G) × (Site4D Nf → G) ↦ siteEnergy s D p.1 p.2 := by
    unfold siteEnergy
    exact continuous_finsetSum _ fun e _ ↦
      continuous_const.sub (hs.comp (((h1 _).inv.mul (h2 e)).mul (h1 _)))
  exact Real.continuous_exp.comp (continuous_const.mul h3).neg

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [∀ μ, NeZero (Nf μ)]

/-- The integral of the weight of the frames of one coarse site. -/
def siteNorm (s : G → ℝ) (m : ℝ) (D : Finset (Link4D Nf)) (U : Link4D Nf → G) : ℝ :=
  ∫ q : Site4D Nf → G, Real.exp (-(m * siteEnergy s D U q)) ∂Measure.pi fun _ ↦ probHaar G

theorem siteNorm_congr {s : G → ℝ} {m : ℝ} {D : Finset (Link4D Nf)} {U U' : Link4D Nf → G}
    (hU : ∀ e ∈ D, U e = U' e) : siteNorm s m D U = siteNorm s m D U' := by
  unfold siteNorm
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  change Real.exp (-(m * siteEnergy s D U q)) = Real.exp (-(m * siteEnergy s D U' q))
  rw [siteEnergy_congr hU fun _ _ ↦ ⟨rfl, rfl⟩]

/-- THE FRAMES OF DIFFERENT COARSE SITES ARE INDEPENDENT: the integral of the weight of all frames
is the product of the integrals over the coarse sites. -/
theorem integral_frames [∀ μ, NeZero (Nc μ)] (s : G → ℝ) (B : Site4D Nc → Finset (Link4D Nf))
    (m : ℝ) (U : Link4D Nf → G) :
    ∫ r, Real.exp (-(m * frameEnergy s B U r)) ∂frameHaar G Nf Nc =
      ∏ y, siteNorm s m (B y) U := by
  have h1 : (frameHaar G Nf Nc).map (MeasurableEquiv.curry (Site4D Nc) (Site4D Nf) G) =
      Measure.pi fun _ : Site4D Nc ↦ Measure.pi fun _ : Site4D Nf ↦ probHaar G := by
    have h := Measure.infinitePi_map_curry (fun (_ : Site4D Nc) (_ : Site4D Nf) ↦ probHaar G)
    simp only [Measure.infinitePi_eq_pi] at h
    exact h
  have h2 : ∀ r : Site4D Nc × Site4D Nf → G, Real.exp (-(m * frameEnergy s B U r)) =
      ∏ y, Real.exp (-(m * siteEnergy s (B y) U
        (MeasurableEquiv.curry (Site4D Nc) (Site4D Nf) G r y))) := by
    intro r
    rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
    rfl
  have h3 := integral_map_equiv (μ := frameHaar G Nf Nc)
    (MeasurableEquiv.curry (Site4D Nc) (Site4D Nf) G)
    fun R : Site4D Nc → Site4D Nf → G ↦ ∏ y, Real.exp (-(m * siteEnergy s (B y) U (R y)))
  rw [h1] at h3
  exact ((integral_congr_ae (ae_of_all _ h2)).trans h3.symm).trans
    (integral_fintype_prod_eq_prod fun (y : Site4D Nc) (q : Site4D Nf → G) ↦
      Real.exp (-(m * siteEnergy s (B y) U q)))

theorem siteNorm_pos [SecondCountableTopology G] {s : G → ℝ} (hs : Continuous s) (m : ℝ)
    (D : Finset (Link4D Nf)) (U : Link4D Nf → G) : 0 < siteNorm s m D U :=
  integral_exp_pos (integrable_cont ((continuous_siteExp hs m D).comp
    (continuous_const.prodMk continuous_id)))

theorem continuous_siteNorm [SecondCountableTopology G] {s : G → ℝ} (hs : Continuous s) (m : ℝ)
    (D : Finset (Link4D Nf)) : Continuous (siteNorm s m D) :=
  continuous_integral_cont (f := fun (U : Link4D Nf → G) (q : Site4D Nf → G) ↦
    Real.exp (-(m * siteEnergy s D U q))) (continuous_siteExp hs m D)

/-- The law of a coarse link is continuous in the fine links, in the frames and in its value. -/
theorem continuous_linkLaw_comp [SecondCountableTopology G] [∀ μ, NeZero (Nc μ)] {X : Type*}
    [TopologicalSpace X] {s : G → ℝ} (hs : Continuous s) (a : ℝ) (L : ℕ)
    (w : Link4D Nc → Site4D Nf → ℝ)
    (ℓ : Link4D Nc) {U : X → Link4D Nf → G} {r : X → Site4D Nc × Site4D Nf → G} {v : X → G}
    (hU : Continuous U) (hr : Continuous r) (hv : Continuous v) :
    Continuous fun x ↦ linkLaw s a L w (U x) (r x) ℓ (v x) := by
  obtain ⟨Z, hZ⟩ : ∃ Z : (Link4D Nf → G) × (Site4D Nc × Site4D Nf → G) → ℝ,
      Z = fun q ↦ ∫ u, Real.exp (a * linePull s L w q.1 q.2 ℓ u) ∂probHaar G := ⟨_, rfl⟩
  have h3 : Continuous Z := by
    rw [hZ]
    exact continuous_integral_cont
      (f := fun (q : (Link4D Nf → G) × (Site4D Nc × Site4D Nf → G)) (u : G) ↦
        Real.exp (a * linePull s L w q.1 q.2 ℓ u)) (continuous_linkExp hs a L w ℓ)
  have h6 : ∀ x, Z (U x, r x) = ∫ u, Real.exp (a * linePull s L w (U x) (r x) ℓ u) ∂probHaar G :=
    fun x ↦ congrFun hZ (U x, r x)
  have h4 : Continuous fun x ↦ Real.exp (a * linePull s L w (U x) (r x) ℓ (v x)) :=
    (continuous_linkExp hs a L w ℓ).comp ((hU.prodMk hr).prodMk hv)
  have h5 : Continuous fun x ↦ Z (U x, r x) := h3.comp (hU.prodMk hr)
  have h7 : (fun x ↦ linkLaw s a L w (U x) (r x) ℓ (v x)) =
      fun x ↦ Real.exp (a * linePull s L w (U x) (r x) ℓ (v x)) / Z (U x, r x) :=
    funext fun x ↦ by
      rw [h6]
      rfl
  rw [h7]
  exact h4.div h5 fun x ↦ by
    rw [h6]
    exact (linkNorm_pos hs a L w (U x) (r x) ℓ).ne'

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [TopologicalSpace G]
  [IsTopologicalGroup G] in
/-- The pull on a coarse link reads the frames at the starts and at the ends of the lines from its
block, and the links of these lines. -/
theorem linePull_congr {s : G → ℝ} {L : ℕ} {U U' : Link4D Nf → G}
    {r r' : Site4D Nc × Site4D Nf → G} {ℓ : Link4D Nc}
    (hr : ∀ z : Site4D Nf, (coarseOf L z : Site4D Nc) = ℓ.1 → r (ℓ.1, z) = r' (ℓ.1, z) ∧
      r (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L) = r' (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L))
    (hU : ∀ z : Site4D Nf, (coarseOf L z : Site4D Nc) = ℓ.1 → ∀ i ∈ Finset.range L,
      U (along z ℓ.2 i, ℓ.2) = U' (along z ℓ.2 i, ℓ.2)) (u : G) :
    linePull s L (blockWeight L) U r ℓ u = linePull s L (blockWeight L) U' r' ℓ u := by
  unfold linePull
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : (coarseOf L z : Site4D Nc) = ℓ.1
  · unfold framedLine
    rw [(hr z hz).1, (hr z hz).2, axisHol_congr (hU z hz)]
  · unfold blockWeight
    rw [ite_eq_right hz, zero_mul, zero_mul]

/-- The law of a coarse link reads the same frames and links. -/
theorem linkLaw_congr {s : G → ℝ} {a : ℝ} {L : ℕ} {U U' : Link4D Nf → G}
    {r r' : Site4D Nc × Site4D Nf → G} {ℓ : Link4D Nc}
    (hr : ∀ z : Site4D Nf, (coarseOf L z : Site4D Nc) = ℓ.1 → r (ℓ.1, z) = r' (ℓ.1, z) ∧
      r (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L) = r' (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L))
    (hU : ∀ z : Site4D Nf, (coarseOf L z : Site4D Nc) = ℓ.1 → ∀ i ∈ Finset.range L,
      U (along z ℓ.2 i, ℓ.2) = U' (along z ℓ.2 i, ℓ.2)) (v : G) :
    linkLaw s a L (blockWeight L) U r ℓ v = linkLaw s a L (blockWeight L) U' r' ℓ v := by
  have h := linePull_congr (s := s) hr hU
  unfold linkLaw
  simp only [h]

end Site

/-! ## 2. The fields of all depths, read off the cells -/

section Fields

variable {G : Type*} {N : Fin 4 → ℕ} {L : ℕ → ℕ} {T : ℕ}

/-- The links of the lattice of the depth `j`: the coarsest field `V` is held, the links of the
other depths are cells. -/
def links [One G] (V : Link4D (side N L 0) → G) (x : Cell N L T → G) :
    (j : ℕ) → Link4D (side N L j) → G
  | 0 => V
  | j + 1 => fun e ↦ if h : j < T then x ⟨j, h, Sum.inr e⟩ else 1

open scoped Classical in
/-- The frames of the step `j`: one frame for every coarse site and every fine site beside it. -/
def frames [One G] (x : Cell N L T → G) (j : ℕ)
    (p : Site4D (side N L j) × Site4D (side N L (j + 1))) : G :=
  if h : j < T ∧ Beside (L j) p.1 p.2 then x ⟨j, h.1, Sum.inl ⟨p, h.2⟩⟩ else 1

theorem continuous_links [One G] [TopologicalSpace G] (V : Link4D (side N L 0) → G) (j : ℕ) :
    Continuous fun x : Cell N L T → G ↦ links V x j := by
  cases j with
  | zero => exact continuous_const
  | succ j =>
    refine continuous_pi fun e ↦ ?_
    by_cases h : j < T
    · have h1 : (fun x : Cell N L T → G ↦ links V x (j + 1) e) = fun x ↦ x ⟨j, h, Sum.inr e⟩ :=
        funext fun x ↦ dite_eq_left h
      rw [h1]
      exact continuous_apply _
    · have h1 : (fun x : Cell N L T → G ↦ links V x (j + 1) e) = fun _ ↦ 1 :=
        funext fun x ↦ dite_eq_right h
      rw [h1]
      exact continuous_const

theorem continuous_frames [One G] [TopologicalSpace G] (j : ℕ) :
    Continuous fun x : Cell N L T → G ↦ frames x j := by
  refine continuous_pi fun p ↦ ?_
  by_cases h : j < T ∧ Beside (L j) p.1 p.2
  · have h1 : (fun x : Cell N L T → G ↦ frames x j p) = fun x ↦ x ⟨j, h.1, Sum.inl ⟨p, h.2⟩⟩ :=
      funext fun x ↦ dite_eq_left h
    rw [h1]
    exact continuous_apply _
  · have h1 : (fun x : Cell N L T → G ↦ frames x j p) = fun _ ↦ 1 := funext fun x ↦ dite_eq_right h
    rw [h1]
    exact continuous_const

variable [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] {j : ℕ}

open scoped Classical in
/-- The cells of the levels up to the links of the step `j` with their places in the window of the
coarse site `y`. -/
def seenBy (j : ℕ) (y : Site4D (side N L j)) : Finset (Cell N L T) :=
  Finset.univ.filter fun c ↦ c.lev ≤ 3 * j + 2 ∧ c.pos ∈ window N L j y

theorem mem_seenBy {y : Site4D (side N L j)} {c : Cell N L T} :
    c ∈ seenBy j y ↔ c.lev ≤ 3 * j + 2 ∧ c.pos ∈ window N L j y := by
  simp [seenBy]

variable [One G] {V : Link4D (side N L 0) → G} {x x' : Cell N L T → G} {y : Site4D (side N L j)}

theorem links_congr (h : ∀ c ∈ seenBy j y, x c = x' c) {e : Link4D (side N L (j + 1))}
    (he : place N L (j + 1) e.1 ∈ window N L j y) :
    links V x (j + 1) e = links V x' (j + 1) e := by
  change (if h : j < T then x ⟨j, h, Sum.inr e⟩ else 1) =
    if h : j < T then x' ⟨j, h, Sum.inr e⟩ else 1
  by_cases hj : j < T
  · rw [dite_eq_left hj, dite_eq_left hj]
    exact h _ (mem_seenBy.2 ⟨le_rfl, he⟩)
  · rw [dite_eq_right hj, dite_eq_right hj]

theorem frames_congr (h : ∀ c ∈ seenBy j y, x c = x' c)
    {p : Site4D (side N L j) × Site4D (side N L (j + 1))}
    (hp : place N L (j + 1) p.2 ∈ window N L j y) : frames x j p = frames x' j p := by
  unfold frames
  by_cases hj : j < T ∧ Beside (L j) p.1 p.2
  · rw [dite_eq_left hj, dite_eq_left hj]
    exact h _ (mem_seenBy.2 ⟨Nat.add_le_add_left (subK_le _) _, hp⟩)
  · rw [dite_eq_right hj, dite_eq_right hj]

/-- A coarse link of the step `j` is a cell of the step before, or it belongs to the field that is
held. -/
theorem links_own_congr (h : ∀ c ∈ seenBy j y, x c = x' c) (ν : Fin 4) :
    links V x j (y, ν) = links V x' j (y, ν) := by
  cases j with
  | zero => rfl
  | succ i =>
    change (if h : i < T then x ⟨i, h, Sum.inr (y, ν)⟩ else 1) =
      if h : i < T then x' ⟨i, h, Sum.inr (y, ν)⟩ else 1
    by_cases hi : i < T
    · rw [dite_eq_left hi, dite_eq_left hi]
      refine h _ (mem_seenBy.2 ⟨?_, window_coarse y⟩)
      change 3 * i + 2 ≤ 3 * (i + 1) + 2
      omega
    · rw [dite_eq_right hi, dite_eq_right hi]

omit [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] in
/-- The links of the finest lattice. -/
theorem links_last_congr {e : Link4D (side N L T)}
    (h : ∀ c : Cell N L T, c.pos = place N L T e.1 → x c = x' c) :
    links V x T e = links V x' T e := by
  cases T with
  | zero => rfl
  | succ t =>
    change (if h : t < t + 1 then x ⟨t, h, Sum.inr e⟩ else 1) =
      if h : t < t + 1 then x' ⟨t, h, Sum.inr e⟩ else 1
    rw [dite_eq_left (Nat.lt_succ_self t), dite_eq_left (Nat.lt_succ_self t)]
    exact h _ rfl

end Fields

/-! ## 3. The density of all links and frames -/

section Density

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} {L : ℕ → ℕ} {T : ℕ} [∀ μ, NeZero (N μ)]
  [∀ i, NeZero (L i)]

/-- THE DENSITY OF ALL LINKS AND FRAMES OF THE TOWER OVER THE COARSEST FIELD `V`: Wilson's weight
at the coupling `β` of the finest field times, for every step `j`, the joint density of its frames
and of its coarse field over its fine field, with the side `L j` and the sharpnesses `m j` and
`a j`. -/
def towerDensity (s : G → ℝ) (β : ℝ) (m a : ℕ → ℝ) (V : Link4D (side N L 0) → G)
    (x : Cell N L T → G) : ℝ :=
  wilsonBoltzmann4D s β (links V x T) * ∏ j : Fin T, frameDensity s (cubeLinks (L j)) (m j) (a j)
    (L j) (blockWeight (L j)) (links V x (j + 1)) (frames x j) (links V x j)

/-- The places of the factors: the coarse sites of every step, its coarse links, and the
plaquettes of the finest lattice. -/
abbrev Spot (N : Fin 4 → ℕ) (L : ℕ → ℕ) (T : ℕ) : Type :=
  (Σ j : Fin T, Site4D (side N L j)) ⊕ (Σ j : Fin T, Link4D (side N L j)) ⊕
    Plaquette4D (side N L T)

/-- The factors: the weight of the frames of one coarse site divided by its integral, the law of
one coarse link, and Wilson's weight of one plaquette. -/
def factor (s : G → ℝ) (β : ℝ) (m a : ℕ → ℝ) (V : Link4D (side N L 0) → G)
    (x : Cell N L T → G) : Spot N L T → ℝ
  | Sum.inl i => Real.exp (-(m i.1 * siteEnergy s (cubeLinks (L i.1) i.2) (links V x (i.1 + 1))
      fun z ↦ frames x i.1 (i.2, z))) /
        siteNorm s (m i.1) (cubeLinks (L i.1) i.2) (links V x (i.1 + 1))
  | Sum.inr (Sum.inl i) => linkLaw s (a i.1) (L i.1) (blockWeight (L i.1))
      (links V x (i.1 + 1)) (frames x i.1) i.2 (links V x i.1 i.2)
  | Sum.inr (Sum.inr p) => Real.exp (β * s (plaquetteHolonomy4D (links V x T) p))

/-- THE DENSITY IS A PRODUCT OF FACTORS OF FINITE RANGE. The integral of the weight of all frames
of a step is a product over the coarse sites, so no factor reads a far field. -/
theorem prod_factor (s : G → ℝ) (β : ℝ) (m a : ℕ → ℝ) (V : Link4D (side N L 0) → G)
    (x : Cell N L T → G) : ∏ i, factor s β m a V x i = towerDensity s β m a V x := by
  have h1 : ∀ j : Fin T, frameDensity s (cubeLinks (L j)) (m j) (a j) (L j) (blockWeight (L j))
      (links V x (j + 1)) (frames x j) (links V x j) =
      (∏ y, factor s β m a V x (Sum.inl ⟨j, y⟩)) *
        ∏ ℓ, factor s β m a V x (Sum.inr (Sum.inl ⟨j, ℓ⟩)) := by
    intro j
    have h2 : Real.exp (-(m j * frameEnergy s (cubeLinks (L j)) (links V x (j + 1))
        (frames x j))) =
        ∏ y, Real.exp (-(m j * siteEnergy s (cubeLinks (L j) y) (links V x (j + 1))
          fun z ↦ frames x j (y, z))) := by
      rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
      rfl
    unfold frameDensity
    rw [integral_frames, h2, mul_div_right_comm, ← Finset.prod_div_distrib]
    rfl
  have h3 : wilsonBoltzmann4D s β (links V x T) =
      ∏ p, factor s β m a V x (Sum.inr (Sum.inr p)) := by
    unfold wilsonBoltzmann4D wilsonAction4D
    rw [Finset.mul_sum, Real.exp_sum]
    rfl
  unfold towerDensity
  rw [h3, Finset.prod_congr rfl fun j _ ↦ h1 j, Finset.prod_mul_distrib, Fintype.prod_sum_type,
    Fintype.prod_sum_type, Fintype.prod_sigma, Fintype.prod_sigma]
  ring

variable [SecondCountableTopology G]

theorem factor_pos {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ)
    (V : Link4D (side N L 0) → G) (x : Cell N L T → G) (i : Spot N L T) :
    0 < factor s β m a V x i := by
  rcases i with i | i | p
  · exact div_pos (Real.exp_pos _) (siteNorm_pos hs _ _ _)
  · exact linkLaw_pos hs _ _ _ _ _ _ _
  · exact Real.exp_pos _

theorem continuous_factor {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ)
    (V : Link4D (side N L 0) → G) (i : Spot N L T) :
    Continuous fun x : Cell N L T → G ↦ factor s β m a V x i := by
  rcases i with ⟨j, y⟩ | ⟨j, ℓ⟩ | p
  · have h1 : Continuous fun x : Cell N L T → G ↦
        (links V x (j + 1), fun z ↦ frames x j (y, z)) :=
      (continuous_links V (j + 1)).prodMk (continuous_pi fun z ↦
        (continuous_apply (y, z)).comp (continuous_frames j))
    exact ((continuous_siteExp hs (m j) (cubeLinks (L j) y)).comp h1).div
      ((continuous_siteNorm hs (m j) (cubeLinks (L j) y)).comp (continuous_links V (j + 1)))
      fun x ↦ (siteNorm_pos hs _ _ _).ne'
  · exact continuous_linkLaw_comp hs (a j) (L j) (blockWeight (L j)) ℓ
      (continuous_links V (j + 1)) (continuous_frames j)
      ((continuous_apply ℓ).comp (continuous_links V j))
  · exact Real.continuous_exp.comp (continuous_const.mul (hs.comp
      ((continuous_plaquetteHolonomy4D G p).comp (continuous_links V T))))

theorem towerDensity_pos {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ)
    (V : Link4D (side N L 0) → G) (x : Cell N L T → G) : 0 < towerDensity s β m a V x := by
  rw [← prod_factor]
  exact Finset.prod_pos fun i _ ↦ factor_pos hs β m a V x i

theorem continuous_towerDensity {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ)
    (V : Link4D (side N L 0) → G) :
    Continuous fun x : Cell N L T → G ↦ towerDensity s β m a V x := by
  have h : (fun x : Cell N L T → G ↦ towerDensity s β m a V x) =
      fun x ↦ ∏ i, factor s β m a V x i := funext fun x ↦ (prod_factor s β m a V x).symm
  rw [h]
  exact continuous_finsetProd _ fun i _ ↦ continuous_factor hs β m a V i

/-- THE LAW OF ALL LINKS AND FRAMES OVER THE COARSEST FIELD `V`, with its own integral as the
divisor: the mean of the function `f`. -/
def towerMean (s : G → ℝ) (β : ℝ) (m a : ℕ → ℝ) (V : Link4D (side N L 0) → G)
    (f : (Cell N L T → G) → ℝ) : ℝ :=
  (∫ x, f x * towerDensity s β m a V x ∂Measure.pi fun _ ↦ probHaar G) /
    ∫ x : Cell N L T → G, towerDensity s β m a V x ∂Measure.pi fun _ ↦ probHaar G

theorem integral_towerDensity_pos {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ)
    (V : Link4D (side N L 0) → G) :
    0 < ∫ x : Cell N L T → G, towerDensity s β m a V x ∂Measure.pi fun _ ↦ probHaar G :=
  integral_pos_cont (continuous_towerDensity hs β m a V) (towerDensity_pos hs β m a V)

end Density

/-! ## 4. What a factor reads -/

section Reads

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} {L : ℕ → ℕ} {T : ℕ} [∀ μ, NeZero (N μ)]
  [∀ i, NeZero (L i)]

open scoped Classical in
/-- The cells that a factor reads. -/
def readBy : Spot N L T → Finset (Cell N L T)
  | Sum.inl i => seenBy i.1 i.2
  | Sum.inr (Sum.inl i) => seenBy i.1 i.2.1
  | Sum.inr (Sum.inr p) =>
    Finset.univ.filter fun c ↦ dist c.pos (place N L T p.1) ≤ 1 / (scale L T : ℝ)

/-- The sites of a line of length `L j` from the block of `y` lie in the window of `y`. -/
theorem window_along {j : ℕ} {y : Site4D (side N L j)} {z : Site4D (side N L (j + 1))}
    (hz : (coarseOf (L j) z : Site4D (side N L j)) = y) (ν : Fin 4) {n : ℕ} (hn : n ≤ L j) :
    place N L (j + 1) (along z ν n) ∈ window N L j y := by
  have h : place N L (j + 1) (along z ν n) ∈ window N L j (blockOf (L j) z) := by
    refine window_move (d := fun μ ↦ if μ = ν then n else 0) (fun μ ↦ ?_) fun μ ↦ ?_
    · split_ifs
      · exact hn
      · exact Nat.zero_le _
    · change z μ + (Pi.single ν (n : ZMod (side N L (j + 1) ν)) : Site4D (side N L (j + 1))) μ = _
      by_cases h : μ = ν
      · subst h
        rw [Pi.single_eq_same, ite_eq_left rfl]
      · rw [Pi.single_eq_of_ne h, ite_eq_right h, Nat.cast_zero]
  rw [← hz]
  exact h

theorem beside_of_mem {j : ℕ} {y : Site4D (side N L j)} {e : Link4D (side N L (j + 1))}
    (he : e ∈ (cubeLinks (L j) y : Finset (Link4D (side N L (j + 1))))) :
    Beside (L j) y e.1 ∧ Beside (L j) y (shiftSite4D e.1 e.2) := by
  simp only [cubeLinks, Finset.mem_filter, Finset.mem_univ, true_and] at he
  exact he

/-- A FACTOR READS ONLY THE CELLS OF ONE WINDOW, or the four links of its plaquette. -/
theorem factor_congr {s : G → ℝ} {β : ℝ} {m a : ℕ → ℝ} {V : Link4D (side N L 0) → G}
    (i : Spot N L T) {x x' : Cell N L T → G} (h : ∀ c ∈ readBy i, x c = x' c) :
    factor s β m a V x i = factor s β m a V x' i := by
  rcases i with ⟨j, y⟩ | ⟨j, ℓ⟩ | p
  · have h0 : ∀ c ∈ seenBy (j : ℕ) y, x c = x' c := h
    have h1 : ∀ e ∈ (cubeLinks (L j) y : Finset (Link4D (side N L (j + 1)))),
        links V x (j + 1) e = links V x' (j + 1) e :=
      fun e he ↦ links_congr h0 (window_beside (beside_of_mem he).1)
    have h2 : ∀ e ∈ (cubeLinks (L j) y : Finset (Link4D (side N L (j + 1)))),
        frames x j (y, e.1) = frames x' j (y, e.1) ∧
          frames x j (y, shiftSite4D e.1 e.2) = frames x' j (y, shiftSite4D e.1 e.2) :=
      fun e he ↦ ⟨frames_congr h0 (window_beside (beside_of_mem he).1),
        frames_congr h0 (window_beside (beside_of_mem he).2)⟩
    have h3 := siteEnergy_congr (s := s) (q := fun z ↦ frames x j (y, z))
      (q' := fun z ↦ frames x' j (y, z)) h1 h2
    have h4 := siteNorm_congr (s := s) (m := m j) h1
    change Real.exp (-(m j * siteEnergy s (cubeLinks (L j) y) (links V x (j + 1))
        fun z ↦ frames x j (y, z))) / siteNorm s (m j) (cubeLinks (L j) y) (links V x (j + 1)) =
      Real.exp (-(m j * siteEnergy s (cubeLinks (L j) y) (links V x' (j + 1))
        fun z ↦ frames x' j (y, z))) / siteNorm s (m j) (cubeLinks (L j) y) (links V x' (j + 1))
    rw [h3, h4]
  · have h0 : ∀ c ∈ seenBy (j : ℕ) ℓ.1, x c = x' c := h
    have h1 : links V x j ℓ = links V x' j ℓ := links_own_congr h0 ℓ.2
    change linkLaw s (a j) (L j) (blockWeight (L j)) (links V x (j + 1)) (frames x j) ℓ
        (links V x j ℓ) =
      linkLaw s (a j) (L j) (blockWeight (L j)) (links V x' (j + 1)) (frames x' j) ℓ
        (links V x' j ℓ)
    rw [h1]
    refine linkLaw_congr (fun z hz ↦ ⟨frames_congr h0 ?_,
      frames_congr h0 (window_along hz ℓ.2 le_rfl)⟩)
      (fun z hz i hi ↦ links_congr h0 (window_along hz ℓ.2 (Finset.mem_range.1 hi).le)) _
    have h2 : place N L (j + 1) z ∈ window N L j (blockOf (L j) z) := window_own z
    have h3 : (blockOf (L j) z : Site4D (side N L j)) = ℓ.1 := hz
    rw [h3] at h2
    exact h2
  · have h1 : ∀ e : Link4D (side N L T),
        dist (place N L T e.1) (place N L T p.1) ≤ 1 / (scale L T : ℝ) →
          links V x T e = links V x' T e := by
      refine fun e he ↦ links_last_congr fun c hc ↦ h c (Finset.mem_filter.2
        ⟨Finset.mem_univ _, ?_⟩)
      rw [hc]
      exact he
    have h0 : dist (place N L T p.1) (place N L T p.1) ≤ 1 / (scale L T : ℝ) := by
      rw [dist_self]
      positivity
    have h2 : plaquetteHolonomy4D (links V x T) p = plaquetteHolonomy4D (links V x' T) p := by
      change links V x T (p.1, p.2.1.1) * links V x T (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
          (links V x T (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹ * (links V x T (p.1, p.2.1.2))⁻¹ =
        links V x' T (p.1, p.2.1.1) * links V x' T (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
          (links V x' T (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹ * (links V x' T (p.1, p.2.1.2))⁻¹
      rw [h1 (p.1, p.2.1.1) h0, h1 (shiftSite4D p.1 p.2.1.1, p.2.1.2) (dist_shift_le _ _),
        h1 (shiftSite4D p.1 p.2.1.2, p.2.1.1) (dist_shift_le _ _), h1 (p.1, p.2.1.2) h0]
    change Real.exp (β * s (plaquetteHolonomy4D (links V x T) p)) =
      Real.exp (β * s (plaquetteHolonomy4D (links V x' T) p))
    rw [h2]

/-- THE COARSEST FIELD ENTERS ONLY THE LAWS OF ITS OWN LINKS: two coarsest fields that agree at a
link give the same factor at this link, and all other factors are the same for all of them. -/
theorem factor_eq_of_agree (s : G → ℝ) (β : ℝ) (m a : ℕ → ℝ) (hT : 0 < T)
    {V V' : Link4D (side N L 0) → G} {i : Spot N L T}
    (h : ∀ ℓ, i = Sum.inr (Sum.inl ⟨⟨0, hT⟩, ℓ⟩) → V ℓ = V' ℓ) (x : Cell N L T → G) :
    factor s β m a V x i = factor s β m a V' x i := by
  rcases i with ⟨j, y⟩ | ⟨⟨j, hj⟩, ℓ⟩ | p
  · rfl
  · cases j with
    | zero =>
      have h1 : V ℓ = V' ℓ := h ℓ rfl
      change linkLaw s (a 0) (L 0) (blockWeight (L 0)) (links V x 1) (frames x 0) ℓ (V ℓ) =
        linkLaw s (a 0) (L 0) (blockWeight (L 0)) (links V' x 1) (frames x 0) ℓ (V' ℓ)
      rw [h1]
      rfl
    | succ j => rfl
  · obtain ⟨t, rfl⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
    rfl

end Reads

/-! ## 5. The law of the tower is an instance of the exchange with numbers of each level -/

section Exchange

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} {L : ℕ → ℕ} {T : ℕ} [∀ μ, NeZero (N μ)]
  [∀ i, NeZero (L i)]

/-- THE GEOMETRY OF THE TOWER: `far` is the distance to the coarse sites `B`, where the coarsest
fields may differ, `tow` the distance to the coarse sites `A`. In units of the radius `R q` of a
step, `s₀` is the radius of a ball, `S₀` that of its surroundings, and the range of the factors is
one. -/
def towerCells (R : ℕ → ℕ) (A B : Finset (Site4D (side N L 0))) (s₀ S₀ : ℕ) :
    Cells (Cell N L T) :=
  cells (fun c ↦ Metric.infDist c.pos (place N L 0 '' (B : Set (Site4D (side N L 0)))))
    (fun c ↦ Metric.infDist c.pos (place N L 0 '' (A : Set (Site4D (side N L 0)))))
    R s₀ S₀ ((1 : ℕ) : ℝ)

/-- The density of the tower as a weight. -/
def towerWeight (s : G → ℝ) (β : ℝ) (m a : ℕ → ℝ) (V : Link4D (side N L 0) → G)
    (x : Cell N L T → G) : ℝ≥0∞ :=
  ENNReal.ofReal (towerDensity s β m a V x)

/-- The length of one step of the marks in spacings of the coarsest lattice. -/
def stride (L R : ℕ → ℕ) (S₀ : ℕ) : ℝ := (18 * (S₀ + 1) + 3) * (484 * R 0 / L 0)

/-- The distance from `A` at which the marks end the draws, in spacings of the coarsest lattice. -/
def margin (L R : ℕ → ℕ) (S₀ : ℕ) : ℝ := (19 * (S₀ + 1) + 2) * (484 * R 0 / L 0)

omit [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] in
theorem gap_first (L R : ℕ → ℕ) : gap L R 0 = 484 * R 0 / L 0 := by
  have h := gap_zero (L := L) (R := R) 0
  rw [mul_zero, zero_add, scale_one] at h
  exact h

omit [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] in
theorem reach_towerCells (R : ℕ → ℕ) (A B : Finset (Site4D (side N L 0))) (s₀ S₀ : ℕ) :
    (towerCells R A B s₀ S₀ : Cells (Cell N L T)).reach 0 = stride L R S₀ := by
  change 18 * (S₀ * gap L R 0 + ((1 : ℕ) : ℝ) * gap L R 0) + 3 * gap L R 0 = _
  rw [gap_first]
  unfold stride
  push_cast
  ring

omit [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] in
theorem close_towerCells (R : ℕ → ℕ) (A B : Finset (Site4D (side N L 0))) (s₀ S₀ : ℕ) :
    (towerCells R A B s₀ S₀ : Cells (Cell N L T)).close = margin L R S₀ := by
  change 19 * (S₀ * gap L R 0 + ((1 : ℕ) : ℝ) * gap L R 0) + 2 * gap L R 0 = _
  rw [gap_first]
  unfold margin
  push_cast
  ring

variable [SecondCountableTopology G]

theorem prod_ofReal_factor {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ)
    (V : Link4D (side N L 0) → G) :
    (fun x : Cell N L T → G ↦ ∏ i, ENNReal.ofReal (factor s β m a V x i)) =
      towerWeight s β m a V := by
  funext x
  unfold towerWeight
  rw [← prod_factor, ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (factor_pos hs β m a V x i).le]

theorem weight_tower {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ)
    (V : Link4D (side N L 0) → G) :
    Weight (X := fun _ : Cell N L T ↦ G) (towerWeight s β m a V) where
  measurable := (continuous_towerDensity hs β m a V).measurable.ennreal_ofReal
  bounded := by
    obtain ⟨C, hC⟩ := (isCompact_range (continuous_towerDensity (T := T) hs β m a V)).bddAbove
    exact ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun x ↦ ENNReal.ofReal_le_ofReal (hC ⟨x, rfl⟩)⟩

/-- THE RADII AND THE SIDES FIT: every radius is at least three blocks of its step, and the spacing
of the levels falls fast enough from one step to the next. -/
structure Fits (L R : ℕ → ℕ) : Prop where
  range : ∀ q, 3 * L q ≤ R q
  ratio : ∀ q, 22 ^ 3 * R (q + 1) ≤ R q * L (q + 1)

omit [∀ μ, NeZero (N μ)] in
theorem Fits.pos {R : ℕ → ℕ} (h : Fits L R) (q : ℕ) : 0 < R q := by
  have h1 : 0 < L q := Nat.pos_of_ne_zero (NeZero.ne _)
  have h2 := h.range q
  omega

omit [∀ i, NeZero (L i)] in
theorem Fits.range_cast {R : ℕ → ℕ} (h : Fits L R) (q : ℕ) :
    3 * (L q : ℝ) ≤ ((1 : ℕ) : ℝ) * (R q : ℝ) := by
  rw [Nat.cast_one, one_mul]
  exact_mod_cast h.range q

/-- THE LAWS OVER TWO COARSEST FIELDS THAT DIFFER ONLY NEXT TO `B` ARE A PAIR of the exchange, for
every choice of clean sets that read the own cell and the levels before it. -/
theorem tower_pair {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ) (hT : 0 < T)
    {R : ℕ → ℕ} (hLR : Fits L R) {A B : Finset (Site4D (side N L 0))}
    {V V' : Link4D (side N L 0) → G} (hV : ∀ ℓ, ℓ.1 ∉ B → V ℓ = V' ℓ) {s₀ S₀ : ℕ}
    {cl : Cell N L T → Set (Cell N L T → G)} (hcm : ∀ c, MeasurableSet (cl c))
    (hcr : ∀ c, ReadOff (X := fun _ : Cell N L T ↦ G) ((towerCells R A B s₀ S₀).reads c)
      (cl c)) :
    Pair (X := fun _ : Cell N L T ↦ G) (towerCells R A B s₀ S₀) cl
      (fun i x ↦ ENNReal.ofReal (factor s β m a V x i))
      (fun i x ↦ ENNReal.ofReal (factor s β m a V' x i)) readBy where
  clean_meas := hcm
  clean_read := hcr
  meas := fun i ↦ (continuous_factor hs β m a V i).measurable.ennreal_ofReal
  meas' := fun i ↦ (continuous_factor hs β m a V' i).measurable.ennreal_ofReal
  read := fun i _ _ h ↦ congrArg ENNReal.ofReal (factor_congr i h)
  read' := fun i _ _ h ↦ congrArg ENNReal.ofReal (factor_congr i h)
  link := by
    intro i c hc c' hc'
    rcases i with ⟨j, y⟩ | ⟨j, ℓ⟩ | p
    · have h1 : c ∈ seenBy (j : ℕ) y := hc
      have h2 : c' ∈ seenBy (j : ℕ) y := hc'
      exact link_of_window hLR.pos hLR.ratio (Nat.cast_nonneg 1) hLR.range_cast
        (mem_seenBy.1 h1).1 (mem_seenBy.1 h2).1 (mem_seenBy.1 h1).2 (mem_seenBy.1 h2).2
    · have h1 : c ∈ seenBy (j : ℕ) ℓ.1 := hc
      have h2 : c' ∈ seenBy (j : ℕ) ℓ.1 := hc'
      exact link_of_window hLR.pos hLR.ratio (Nat.cast_nonneg 1) hLR.range_cast
        (mem_seenBy.1 h1).1 (mem_seenBy.1 h2).1 (mem_seenBy.1 h1).2 (mem_seenBy.1 h2).2
    · exact link_of_close hLR.pos hLR.ratio (Nat.cast_nonneg 1) hLR.range_cast
        (Finset.mem_filter.1 hc).2 (Finset.mem_filter.1 hc').2
  near := by
    intro i hi c hc
    obtain ⟨ℓ, hℓ, hne⟩ : ∃ ℓ, i = Sum.inr (Sum.inl ⟨⟨0, hT⟩, ℓ⟩) ∧ V ℓ ≠ V' ℓ := by
      by_contra h
      refine hi (funext fun x ↦ congrArg ENNReal.ofReal (factor_eq_of_agree s β m a hT
        (fun ℓ hℓ ↦ ?_) x))
      by_contra h'
      exact h ⟨ℓ, hℓ, h'⟩
    have hB : ℓ.1 ∈ B := by
      by_contra h
      exact hne (hV ℓ h)
    subst hℓ
    have h1 : c ∈ seenBy 0 ℓ.1 := hc
    have h2 : place N L 0 ℓ.1 ∈ place N L 0 '' (B : Set (Site4D (side N L 0))) :=
      ⟨ℓ.1, Finset.mem_coe.2 hB, rfl⟩
    exact (Metric.infDist_le_dist_of_mem h2).trans
      (dist_first_le hLR.pos hLR.ratio (Nat.cast_nonneg 1) hLR.range_cast (Nat.cast_nonneg S₀)
        (mem_seenBy.1 h1).2)
  weight := by
    have h := weight_tower (T := T) hs β m a V
    rw [← prod_ofReal_factor hs] at h
    exact h
  weight' := by
    have h := weight_tower (T := T) hs β m a V'
    rw [← prod_ofReal_factor hs] at h
    exact h

/-- The mean under the law of the tower as a quotient of two integrals of weights. -/
theorem ofReal_towerMean {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ)
    (V : Link4D (side N L 0) → G) {f : (Cell N L T → G) → ℝ} (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    (∫⁻ x, ENNReal.ofReal (f x) * towerWeight s β m a V x ∂Measure.pi fun _ ↦ probHaar G) /
        (∫⁻ x : Cell N L T → G, towerWeight s β m a V x ∂Measure.pi fun _ ↦ probHaar G) =
      ENNReal.ofReal (towerMean s β m a V f) := by
  have hD := continuous_towerDensity (T := T) hs β m a V
  have hp := towerDensity_pos (T := T) hs β m a V
  have hDi : Integrable (fun x : Cell N L T → G ↦ towerDensity s β m a V x)
      (Measure.pi fun _ ↦ probHaar G) := integrable_cont hD
  have hfi : Integrable (fun x : Cell N L T → G ↦ f x * towerDensity s β m a V x)
      (Measure.pi fun _ ↦ probHaar G) := by
    refine hDi.mono' (hf.mul hD.measurable).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h0 x) (hp x).le)]
    exact mul_le_of_le_one_left (hp x).le (h1 x)
  unfold towerMean
  rw [ENNReal.ofReal_div_of_pos (integral_towerDensity_pos hs β m a V),
    ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun x ↦ mul_nonneg (h0 x) (hp x).le),
    ofReal_integral_eq_lintegral_ofReal hDi (ae_of_all _ fun x ↦ (hp x).le)]
  congr 1
  exact lintegral_congr fun x ↦ (ENNReal.ofReal_mul (h0 x)).symm

theorem towerMean_nonneg {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ)
    (V : Link4D (side N L 0) → G) {f : (Cell N L T → G) → ℝ} (h0 : ∀ x, 0 ≤ f x) :
    0 ≤ towerMean s β m a V f :=
  div_nonneg (integral_nonneg fun x ↦ mul_nonneg (h0 x) (towerDensity_pos hs β m a V x).le)
    (integral_towerDensity_pos hs β m a V).le

/-- THE BOUND OF THE EXCHANGE FOR A TOWER: with `k` sites next to which the function reads, and
`n + 1` strides. It reads the numbers of the first step alone. -/
def towerBound (R : ℕ → ℕ) (S₀ : ℕ) (θ : ℕ → ℝ≥0) (k n : ℕ) : ℝ :=
  k * startNumber R S₀ 1 * (8 * θ 0 * (8 * matesNumber R S₀ 1 0 * θ 0) ^ n)

/-- THE EXCHANGE ACROSS A CLEAN LAYER FOR THE LAW OF ALL LINKS AND FRAMES OF A TOWER OF BLOCK STEPS
OVER WILSON'S WEIGHT, WITH A SIDE, A RADIUS AND A CHANCE FOR EACH STEP. The two coarsest fields `V`
and `V'` differ only at links that start in `B`. All links and frames of the `T` finer lattices have
their actual law over `V`, or over `V'`, with Wilson's weight at the coupling `β` on the finest
lattice and the integral of the density as the divisor. In one ball, at every level `i`, two things
are asked of these two laws, for clean sets that read the own cell and the levels before it: rough
places are rare at every outside (`RareAt`), and the far field is forgotten (`ForgetsAt`), with
numbers of at most `θ i ^ 3`. If `16 K N θ (i + 1) ^ 2 ≤ θ i` with the numbers of cells of the two
levels, the means of a function that reads cells next to `A` differ by at most
`towerBound R S₀ θ |A| n` as soon as `A` and `B` are more than `n + 1` strides and one margin apart
on the coarsest lattice. The bound and the lengths read the first step alone: neither the number `T`
of the steps, nor the volume, nor the couplings, nor the radii of the finer steps enter. -/
theorem tower_exchange {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ) {R : ℕ → ℕ}
    (hLR : Fits L R) (hN : 2 ≤ N 0) (hT : 0 < T) {A B : Finset (Site4D (side N L 0))}
    (hA : A.Nonempty) {V V' : Link4D (side N L 0) → G} (hV : ∀ ℓ, ℓ.1 ∉ B → V ℓ = V' ℓ)
    {s₀ S₀ : ℕ} (hs₀ : 1 ≤ s₀) (hS₀ : s₀ ≤ S₀) {cl : Cell N L T → Set (Cell N L T → G)}
    (hcm : ∀ c, MeasurableSet (cl c))
    (hcr : ∀ c, ReadOff (X := fun _ : Cell N L T ↦ G) ((towerCells R A B s₀ S₀).reads c) (cl c))
    {p q : ℕ → ℝ≥0∞} {θ : ℕ → ℝ≥0}
    (hr : RareAt (X := fun _ : Cell N L T ↦ G) (towerCells R A B s₀ S₀) (fun _ ↦ probHaar G) cl
      (towerWeight s β m a V) q)
    (hr' : RareAt (X := fun _ : Cell N L T ↦ G) (towerCells R A B s₀ S₀) (fun _ ↦ probHaar G) cl
      (towerWeight s β m a V') q)
    (hf : ForgetsAt (X := fun _ : Cell N L T ↦ G) (towerCells R A B s₀ S₀) (fun _ ↦ probHaar G) cl
      (towerWeight s β m a V) (towerWeight s β m a V') p)
    (hf' : ForgetsAt (X := fun _ : Cell N L T ↦ G) (towerCells R A B s₀ S₀) (fun _ ↦ probHaar G)
      cl (towerWeight s β m a V') (towerWeight s β m a V) p)
    (hp : ∀ i, p i ≤ (θ i : ℝ≥0∞) ^ 3) (hq : ∀ i, q i ≤ (θ i : ℝ≥0∞) ^ 3) (hθ1 : ∀ i, θ i ≤ 1)
    (hθ : ∀ i, 16 * (kidsNumber L R (i / 3) : ℝ≥0) * matesNumber R S₀ 1 ((i + 1) / 3) *
      θ (i + 1) ^ 2 ≤ θ i) {n : ℕ}
    (hAB : ∀ b ∈ B, ∀ a' ∈ A, (n + 1) * stride L R S₀ + margin L R S₀ <
      dist (place N L 0 a') (place N L 0 b))
    {f : (Cell N L T → G) → ℝ} (hfm : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    (hfr : ∀ x x' : Cell N L T → G, (∀ c, (towerCells R A B s₀ S₀ : Cells (Cell N L T)).tow c ≤
      (towerCells R A B s₀ S₀ : Cells (Cell N L T)).wide 0 → x c = x' c) → f x = f x') :
    |towerMean s β m a V f - towerMean s β m a V' f| ≤ towerBound R S₀ θ A.card n := by
  classical
  have hb3 : 0 ≤ towerBound R S₀ θ A.card n := by
    unfold towerBound
    positivity
  rcases B.eq_empty_or_nonempty with hB | hB
  · have h3 : V = V' := funext fun ℓ ↦ hV ℓ (by rw [hB]; exact Finset.notMem_empty _)
    rw [h3, sub_self, abs_zero]
    exact hb3
  obtain ⟨C, hC⟩ : ∃ C : Cells (Cell N L T), C = towerCells R A B s₀ S₀ := ⟨_, rfl⟩
  have hsit : C.Sits := by
    rw [hC]
    exact cells_sits hLR.pos hLR.ratio hN (fun x y ↦ Metric.infDist_le_infDist_add_dist)
      (fun x y ↦ Metric.infDist_le_infDist_add_dist) (by exact_mod_cast hs₀)
      (by exact_mod_cast hS₀) (le_of_eq Nat.cast_one.symm)
  have hlev : ∀ x, C.lev x ≤ 3 * T := by
    rw [hC]
    exact fun x ↦ (Cell.lev_lt x).le
  have hpair := tower_pair (T := T) hs β m a hT hLR (A := A) hV hcm hcr
  have hK : ∀ m, (C.kids m).card ≤ kidsNumber L R (C.lev m / 3) := by
    rw [hC]
    exact fun m ↦ card_kids_le m
  have hM : ∀ x, (C.mates x).card ≤ matesNumber R S₀ 1 (C.lev x / 3) := by
    rw [hC]
    exact fun x ↦ card_mates_le (r₀ := 1) rfl rfl x
  have hJ : (Finset.univ.filter fun m ↦ C.lev m = 0 ∧ C.tow m ≤ C.close).card ≤
      A.card * startNumber R S₀ 1 := by
    rw [hC]
    exact card_start_le hA rfl rfl
  have hsep : ∀ x, C.tow x ≤ C.close → ((n : ℝ) + 1) * C.reach 0 < C.far x := by
    rw [hC]
    intro x hx
    obtain ⟨pa, ⟨a', ha', rfl⟩, hda⟩ := (A.finite_toSet.image
      (place N L 0)).isCompact.exists_infDist_eq_dist ((Finset.coe_nonempty.2 hA).image _) x.pos
    obtain ⟨pb, ⟨b, hb, rfl⟩, hdb⟩ := (B.finite_toSet.image
      (place N L 0)).isCompact.exists_infDist_eq_dist ((Finset.coe_nonempty.2 hB).image _) x.pos
    have h3 := hAB b (Finset.mem_coe.1 hb) a' (Finset.mem_coe.1 ha')
    have h4 := dist_triangle_left (place N L 0 a') (place N L 0 b) x.pos
    have h5 : dist x.pos (place N L 0 a') ≤ margin L R S₀ := by
      rw [← hda, ← close_towerCells (T := T) R A B s₀ S₀]
      exact hx
    rw [reach_towerCells]
    change _ < Metric.infDist x.pos (place N L 0 '' (B : Set (Site4D (side N L 0))))
    rw [hdb]
    linarith
  have hw := prod_ofReal_factor (T := T) hs β m a V
  have hw' := prod_ofReal_factor (T := T) hs β m a V'
  rw [← hC] at hpair hr hr' hf hf' hfr
  rw [← hw] at hr hf hf'
  rw [← hw'] at hr' hf hf'
  have hpos : ∀ W : Link4D (side N L 0) → G, ∫⁻ x : Cell N L T → G,
      ∏ i, ENNReal.ofReal (factor s β m a W x i) ∂Measure.pi (fun _ ↦ probHaar G) ≠ 0 := by
    intro W
    have h3 : ∫⁻ x : Cell N L T → G, ∏ i, ENNReal.ofReal (factor s β m a W x i)
        ∂Measure.pi (fun _ ↦ probHaar G) = ENNReal.ofReal
          (∫ x : Cell N L T → G, towerDensity s β m a W x ∂Measure.pi fun _ ↦ probHaar G) := by
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_cont
        (continuous_towerDensity hs β m a W)) (ae_of_all _ fun x ↦
          (towerDensity_pos hs β m a W x).le)]
      exact lintegral_congr fun x ↦ congrFun (prod_ofReal_factor hs β m a W) x
    rw [h3]
    exact (ENNReal.ofReal_pos.2 (integral_towerDensity_pos hs β m a W)).ne'
  have key := exchange_levels_both (X := fun _ : Cell N L T ↦ G) (μ := fun _ ↦ probHaar G)
    (θ := fun i ↦ (θ i : ℝ≥0∞)) (K := fun i ↦ kidsNumber L R (i / 3))
    (N := fun i ↦ matesNumber R S₀ 1 (i / 3)) hsit hlev hpair hr hr' hf hf' hp hq
    (fun i ↦ by exact_mod_cast hθ1 i) hK hM (fun i ↦ by exact_mod_cast hθ i) hJ hsep
    (f := fun x ↦ ENNReal.ofReal (f x)) hfm.ennreal_ofReal (fun x ↦ ENNReal.ofReal_le_one.2 (h1 x))
    (rf := Finset.univ.filter fun c ↦ C.tow c ≤ C.wide 0)
    (fun x x' h ↦ congrArg ENNReal.ofReal (hfr x x' fun c hc ↦ h c (Finset.mem_filter.2
      ⟨Finset.mem_univ _, hc⟩))) (fun c hc ↦ (Finset.mem_filter.1 hc).2) (hpos V) (hpos V')
  have hm : ∀ W : Link4D (side N L 0) → G,
      (∫⁻ x : Cell N L T → G, ENNReal.ofReal (f x) * ∏ i, ENNReal.ofReal (factor s β m a W x i)
        ∂Measure.pi (fun _ ↦ probHaar G)) / (∫⁻ x : Cell N L T → G,
          ∏ i, ENNReal.ofReal (factor s β m a W x i) ∂Measure.pi (fun _ ↦ probHaar G)) =
        ENNReal.ofReal (towerMean s β m a W f) := by
    intro W
    rw [← ofReal_towerMean hs β m a W hfm h0 h1, ← prod_ofReal_factor hs β m a W]
  rw [hm V, hm V'] at key
  obtain ⟨b, hb⟩ : ∃ b : ℝ≥0, b = ((A.card * startNumber R S₀ 1 : ℕ) : ℝ≥0) *
      (8 * θ 0 * (8 * matesNumber R S₀ 1 0 * θ 0) ^ n) := ⟨_, rfl⟩
  have hb1 : (((A.card * startNumber R S₀ 1 : ℕ) : ℝ≥0∞) *
      (8 * (θ 0 : ℝ≥0∞) * (8 * ((matesNumber R S₀ 1 (0 / 3) : ℕ) : ℝ≥0∞) * θ 0) ^ n)) =
        ENNReal.ofReal (b : ℝ) := by
    rw [ENNReal.ofReal_coe_nnreal, hb, Nat.zero_div]
    push_cast
    ring
  have hb2 : (b : ℝ) = towerBound R S₀ θ A.card n := by
    unfold towerBound
    rw [hb]
    push_cast
    ring
  rw [hb1, hb2, ← ENNReal.ofReal_add (towerMean_nonneg hs β m a V' h0) hb3,
    ← ENNReal.ofReal_add (towerMean_nonneg hs β m a V h0) hb3] at key
  have k1 := (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (towerMean_nonneg hs β m a V' h0) hb3)).1 key.1
  have k2 := (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (towerMean_nonneg hs β m a V h0) hb3)).1 key.2
  rw [abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

end Exchange

end

end Aperanton.ExchangeOnTheLawOfATowerWithASideForEachStep4D
