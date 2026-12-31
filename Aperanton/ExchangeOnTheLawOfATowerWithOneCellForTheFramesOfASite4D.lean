/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.ExchangeOnTheLawOfATowerWithASideForEachStepOverWilsonsWeight4D

/-!
# The exchange for the law of a tower with one cell for all frames of a site

Namespace `Aperanton.OneCellForTheFramesOfASite4D`.

## What it binds

The tower of block steps of root 3002: `T` steps over the periodic lattice of four dimensions, the
step `j` with the side `L j`, for a compact group `G` and a continuous function `s`, with Wilson's
weight on the finest field and the coarsest field `V` held. There every frame value is a cell of its
own with Haar measure. A rotation at a fine site turns all frame values and all links there at once,
so a single frame value is spread over the whole group at every field, and a small box for it alone
has a small chance. Here ALL FRAMES OF ONE FINE SITE ARE ONE CELL: a cell is a site or a link of one
of the finer lattices, its value is a function on 81 seats, the seat of a frame value is the place
of its coarse site beside the block of the fine site, and the measures on the cells are any
probability measures `σ c`. So the frames of a site may be taken in a gauge, with the law of the
gauge.

## What it proves

1. THE CELLS (`SiteCell`, `siteCells`, `siteCells_sits`): the cell of a site or of a link lies in
   the cell of the site whose block holds it, one step before; the places on one torus satisfy the
   geometry `Sits` as soon as `22 R (q + 1) ≤ R q L (q + 1)` for the radii `R q` of the steps.
2. THE COUNTS (`card_siteKids_le`, `card_siteMates_le`, `card_siteStart_le`): five cells for each
   site of the lattice, so at most `5 (2 R + 1) ^ 4` in a ball of `R` spacings.
3. THE FRAMES AND LINKS ARE READ OFF THE CELLS (`spread`, `siteDensity`): the density of the cells
   is the density of root 3002 at the frames and links that they hold, a product of factors of
   finite range.
4. THE LAWS OVER TWO COARSEST FIELDS ARE A PAIR of root 2982 (`site_pair`), for every choice of
   clean sets that read the own cell and the steps before it.
5. THE EXCHANGE (`site_exchange`). If the two coarsest fields differ only at links that start in
   `B`, and in one ball at every step `i` rough places are rare at every outside and the far field
   is forgotten, with numbers of at most `θ i ^ 3` and `16 K M θ (i + 1) ^ 2 ≤ θ i` with the counts
   of the two steps, then the means of a function with values in `[0, 1]` that reads cells next to
   `A` differ by at most `siteBound R S₀ θ |A| n`, as soon as `A` and `B` are more than `n + 1`
   strides and one margin apart. The bound, the stride and the margin read the first step alone.

## The use

The two inputs are statements on the conditional law of one ball. In a gauge that is fixed by all
frames of a site a clean cell is a small box round one point, which is where the law of the step is
strictly convex. With one cell for every frame value no such box exists, because the common rotation
of the site is free. The measure of the gauge is a parameter here, and so is its choice.

## The proof

The places of the sites and links are those of root 3002. The cell of a link and the cell of the
site where it starts have one place and are told apart by the axis, which gives the counts. A factor
of the density reads the cells that hold its frames and links, all in one window of three blocks.
Then the exchange of root 2982 is applied to the cells with the measures `σ`.

## The row

Root 3002 holds the exchange with one cell for each frame value and Haar measure on all cells. Root
2982 holds the exchange for any cells of many levels.

## The constants at the values the hypotheses force

`SiteFits`: `3 L q ≤ R q` and `22 R (q + 1) ≤ R q L (q + 1)`. The counts are
`5 (2 R q L (q + 1) + 1) ^ 4` (`kidsCount`) and `5 (2 (18 (S₀ + 1) + 3) R q + 1) ^ 4`
(`matesCount`), and one stride is `(18 (S₀ + 1) + 3) R 0 / L 0` spacings of the coarsest lattice.
With `θ i = 1 / κ` at the coupling `κ` of a step the condition between two steps is one between a
power of the numbers of these steps and the coupling.

## The controls

`V = V'`: the bound holds with the left side zero. `σ c` Haar measure on all seats: the law of root
3002. The forged claim leaves out that the two coarsest fields agree off `B`: then the factors of
all coarse links differ, and the kernel refuses the claim.

## The field it works towards

The class of every level of a ladder of block steps: the influence of a far change of the coarsest
field on the law of all finer levels, with inputs that are read in a gauge of the frames.

## The names it supplies

`Seat`; `SiteCell`; `siteOf`; `axisOf`; `siteOf_axisOf_injective`; `SiteCell.pos`;
`metricSiteCell`; `SiteCell.up`; `SiteCell.up_step`; `decEqSiteCell`; `fintypeSiteCell`;
`card_siteKinds_le`; `card_siteCells_le`; `spacing`; `siteCells`; `spacing_pos`; `spacing_ratio`;
`spacing_anti`; `SiteCell.up_dist`; `siteCells_sits`; `kidsCount`; `matesCount`; `startCount`;
`card_siteKids_le`; `card_siteMates_le`; `card_siteStart_le`; `span_le`; `site_link_of_window`;
`site_link_of_close`; `site_mem_reads`; `site_dist_first_le`; `holder`; `seat`; `spread`;
`holder_step`; `holder_pos`; `continuous_spread`; `measurable_spread`; `holder_seen`; `readAt`;
`siteDensity`; `siteWeight`; `siteMean`; `siteTower`; `siteStride`; `siteMargin`; `spacing_first`;
`reach_siteTower`; `close_siteTower`; `SiteFits`; `SiteFits.pos`; `SiteFits.range_cast`;
`continuous_siteDensity`; `siteDensity_pos`; `prod_ofReal_siteFactor`; `weight_site`; `site_pair`;
`integral_siteDensity_pos`; `ofReal_siteMean`; `siteMean_nonneg`; `siteBound`; `site_exchange`.

## The domain of the statements

Every compact group with a countable base, every continuous `s`, every real `β` and all real numbers
`m j`, `a j`; every four sides `N μ ≥ 1`; every number `T ≥ 1` of steps; all sides `L j` and radii
`R j` that satisfy `SiteFits`; all probability measures on the cells; every two numbers
`1 ≤ s₀ ≤ S₀`; every sequence `θ i ≤ 1`.
-/

set_option autoImplicit false

namespace Aperanton.OneCellForTheFramesOfASite4D

open MeasureTheory
open scoped ENNReal NNReal
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
open Aperanton.TwoLawsRevealedTogetherCellByCell4D (Weight ReadOff)
open Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D
open Aperanton.ExchangeAcrossACleanLayerThroughAllLevels4D (Pair)
open Aperanton.ExchangeWithNumbersOfEachLevel4D
open Aperanton.LinksAndFramesOfATowerAsCells4D (blockOf Beside)
open Aperanton.TowerWithASideForEachStep4D
open Aperanton.ExchangeOnTheLawOfATowerWithASideForEachStep4D

noncomputable section

/-! ## 1. One cell for all frames of a site -/

section SiteCells

/-- The seats of the frames that are read at a fine site: the offsets of their coarse sites from
the block of the site. -/
abbrev Seat : Type := Fin 4 → Fin 3

/-- THE CELLS OF A TOWER OF `T` STEPS WITH ONE CELL FOR ALL FRAMES OF A SITE: for every step
`j < T` a site of the lattice of the depth `j + 1`, which holds the values of all frames there, or a
link of this lattice. -/
structure SiteCell (N : Fin 4 → ℕ) (L : ℕ → ℕ) (T : ℕ) where
  /-- the step -/
  step : ℕ
  /-- there are `T` steps -/
  lt : step < T
  /-- the site or the link -/
  kind : Site4D (side N L (step + 1)) ⊕ Link4D (side N L (step + 1))

variable {N : Fin 4 → ℕ} {L : ℕ → ℕ} {T j : ℕ}

/-- The site of a cell; a link has the site where it starts. -/
def siteOf : Site4D (side N L (j + 1)) ⊕ Link4D (side N L (j + 1)) → Site4D (side N L (j + 1)) :=
  Sum.elim id fun e ↦ e.1

/-- The cells at one site are told apart by the axis; the cell of the site has none. -/
def axisOf : Site4D (side N L (j + 1)) ⊕ Link4D (side N L (j + 1)) → Option (Fin 4) :=
  Sum.elim (fun _ ↦ none) fun e ↦ some e.2

theorem siteOf_axisOf_injective : Function.Injective
    fun k : Site4D (side N L (j + 1)) ⊕ Link4D (side N L (j + 1)) ↦ (siteOf k, axisOf k) := by
  rintro (z | e) (z' | e') h
  · exact congrArg Sum.inl (congrArg Prod.fst h)
  · exact (Option.some_ne_none e'.2 (congrArg Prod.snd h).symm).elim
  · exact (Option.some_ne_none e.2 (congrArg Prod.snd h)).elim
  · have h' : (e.1, some e.2) = (e'.1, some e'.2) := h
    have h1 : e.1 = e'.1 := (Prod.mk.inj h').1
    have h2 : e.2 = e'.2 := Option.some.inj (Prod.mk.inj h').2
    exact congrArg Sum.inr (Prod.ext h1 h2)

/-- The place of a cell on the torus. -/
def SiteCell.pos (c : SiteCell N L T) : (μ : Fin 4) → AddCircle (N μ : ℝ) :=
  place N L (c.step + 1) (siteOf c.kind)

instance metricSiteCell : PseudoMetricSpace (SiteCell N L T) :=
  PseudoMetricSpace.induced SiteCell.pos inferInstance

/-- The cell of the step before that holds a cell: the site whose block holds its site. -/
def SiteCell.up : SiteCell N L T → SiteCell N L T
  | ⟨0, h, k⟩ => ⟨0, h, k⟩
  | ⟨j + 1, h, k⟩ => ⟨j, Nat.lt_of_succ_lt h, Sum.inl (blockOf (L (j + 1)) (siteOf k))⟩

theorem SiteCell.up_step (c : SiteCell N L T) (hc : 0 < c.step) : c.up.step + 1 = c.step := by
  obtain ⟨_ | j, h, k⟩ := c
  · exact absurd hc (lt_irrefl 0)
  · rfl

variable [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)]

instance decEqSiteCell : DecidableEq (SiteCell N L T) := Classical.decEq _

instance fintypeSiteCell : Fintype (SiteCell N L T) :=
  Fintype.ofSurjective
    (fun s : Σ j : Fin T, Site4D (side N L ((j : ℕ) + 1)) ⊕ Link4D (side N L ((j : ℕ) + 1)) ↦
      (⟨s.1, s.1.2, s.2⟩ : SiteCell N L T))
    fun c ↦ ⟨⟨⟨c.step, c.lt⟩, c.kind⟩, rfl⟩

/-- The number of the sites and links of one lattice within `R` steps of a site: at most five for
each site. -/
theorem card_siteKinds_le (z : Site4D (side N L (j + 1))) (R : ℕ) :
    (Finset.univ.filter fun k : Site4D (side N L (j + 1)) ⊕ Link4D (side N L (j + 1)) ↦
      dist (place N L (j + 1) z) (place N L (j + 1) (siteOf k)) ≤
        (R : ℝ) / (scale L (j + 1) : ℝ)).card ≤ 5 * (2 * R + 1) ^ 4 := by
  classical
  have h1 := Finset.card_le_card_of_injOn
    (s := Finset.univ.filter fun k : Site4D (side N L (j + 1)) ⊕ Link4D (side N L (j + 1)) ↦
      dist (place N L (j + 1) z) (place N L (j + 1) (siteOf k)) ≤
        (R : ℝ) / (scale L (j + 1) : ℝ))
    (t := (Finset.univ.filter fun z' : Site4D (side N L (j + 1)) ↦ dist (place N L (j + 1) z)
      (place N L (j + 1) z') ≤ (R : ℝ) / (scale L (j + 1) : ℝ)) ×ˢ
        (Finset.univ : Finset (Option (Fin 4))))
    (fun k ↦ (siteOf k, axisOf k))
    (fun k hk ↦ Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (Finset.mem_filter.1 (Finset.mem_coe.1 hk)).2⟩, Finset.mem_univ _⟩))
    siteOf_axisOf_injective.injOn
  have h2 : (Finset.univ : Finset (Option (Fin 4))).card = 5 := by
    rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]
  rw [Finset.card_product, h2] at h1
  calc _ ≤ _ := h1
    _ ≤ (2 * R + 1) ^ 4 * 5 := Nat.mul_le_mul_right _ (card_sites_le z R)
    _ = 5 * (2 * R + 1) ^ 4 := Nat.mul_comm _ _

theorem card_siteCells_le (z : Site4D (side N L (j + 1))) (R : ℕ) :
    (Finset.univ.filter fun c : SiteCell N L T ↦ c.step = j ∧
      dist (place N L (j + 1) z) c.pos ≤ (R : ℝ) / (scale L (j + 1) : ℝ)).card ≤
        5 * (2 * R + 1) ^ 4 := by
  classical
  by_cases hj : j < T
  · refine le_trans (Finset.card_le_card (t := (Finset.univ.filter
      fun k : Site4D (side N L (j + 1)) ⊕ Link4D (side N L (j + 1)) ↦
        dist (place N L (j + 1) z) (place N L (j + 1) (siteOf k)) ≤
          (R : ℝ) / (scale L (j + 1) : ℝ)).image fun k ↦ (⟨j, hj, k⟩ : SiteCell N L T)) ?_)
      (Finset.card_image_le.trans (card_siteKinds_le z R))
    intro c hc
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hc).2
    obtain ⟨i, hi, k⟩ := c
    change i = j at h1
    subst h1
    exact Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩, rfl⟩
  · have h : (Finset.univ.filter fun c : SiteCell N L T ↦ c.step = j ∧
        dist (place N L (j + 1) z) c.pos ≤ (R : ℝ) / (scale L (j + 1) : ℝ)) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun c _ hc ↦ hj (hc.1 ▸ c.lt)
    rw [h, Finset.card_empty]
    exact Nat.zero_le _

end SiteCells

/-! ## 2. The cells sit as the geometry of the marks asks -/

section Sitting

variable {N : Fin 4 → ℕ} {L : ℕ → ℕ} {T j : ℕ} {R : ℕ → ℕ}

/-- The spacing of the step `q`: its radius `R q`, in units of its fine lattice. -/
def spacing (L R : ℕ → ℕ) (q : ℕ) : ℝ := (R q : ℝ) / (scale L (q + 1) : ℝ)

/-- THE CELLS WITH ONE CELL FOR A SITE AS CELLS OF MANY LEVELS: the level is the step. The numbers
`s`, `S` and `r` are in units of the radius of the step. -/
def siteCells (far tow : SiteCell N L T → ℝ) (R : ℕ → ℕ) (s S r : ℝ) : Cells (SiteCell N L T) where
  lev := SiteCell.step
  far := far
  tow := tow
  up := SiteCell.up
  ell := spacing L R
  s := s
  S := S
  r := r

variable [∀ i, NeZero (L i)]

theorem spacing_pos (hR : ∀ q, 0 < R q) (q : ℕ) : 0 < spacing L R q :=
  div_pos (Nat.cast_pos.2 (hR q)) (scale_pos _)

/-- The spacing falls by a factor of at least `22` from step to step when the radii of two steps
that follow each other and the side of the finer one satisfy `22 R (q + 1) ≤ R q L (q + 1)`. -/
theorem spacing_ratio (h0 : ∀ q, 22 * R (q + 1) ≤ R q * L (q + 1)) (q : ℕ) :
    22 * spacing L R (q + 1) ≤ spacing L R q := by
  have hL : (0 : ℝ) < (L (q + 1) : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have h1 : 22 * (R (q + 1) : ℝ) ≤ (R q : ℝ) * (L (q + 1) : ℝ) := by exact_mod_cast h0 q
  unfold spacing
  rw [scale_cast_succ L (q + 1), ← mul_div_assoc,
    div_le_div_iff₀ (mul_pos (scale_pos _) hL) (scale_pos _)]
  calc 22 * (R (q + 1) : ℝ) * (scale L (q + 1) : ℝ)
      ≤ (R q : ℝ) * (L (q + 1) : ℝ) * (scale L (q + 1) : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (scale_pos _).le
    _ = (R q : ℝ) * ((scale L (q + 1) : ℝ) * (L (q + 1) : ℝ)) := by ring

theorem spacing_anti (hR : ∀ q, 0 < R q) (h0 : ∀ q, 22 * R (q + 1) ≤ R q * L (q + 1)) {i i' : ℕ}
    (h : i ≤ i') : spacing L R i' ≤ spacing L R i := by
  induction i', h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    have h1 := spacing_ratio h0 n
    have h2 := spacing_pos (L := L) hR (n + 1)
    linarith

variable [∀ μ, NeZero (N μ)]

theorem SiteCell.up_dist (hR : ∀ q, 0 < R q) (c : SiteCell N L T) (hc : 0 < c.step) :
    dist c c.up ≤ spacing L R c.up.step := by
  obtain ⟨_ | j, h, k⟩ := c
  · exact absurd hc (lt_irrefl 0)
  · have h1 : dist (place N L (j + 2) (siteOf k))
        (place N L (j + 1) (blockOf (L (j + 1)) (siteOf k))) ≤ 1 / (scale L (j + 1) : ℝ) :=
      dist_blockOf_le (siteOf k)
    refine le_trans h1 ?_
    change 1 / (scale L (j + 1) : ℝ) ≤ (R j : ℝ) / (scale L (j + 1) : ℝ)
    exact div_le_div_of_nonneg_right (Nat.one_le_cast.2 (hR j)) (scale_pos _).le

variable {far tow : SiteCell N L T → ℝ} {s S r : ℝ}

/-- For radii and sides with `22 R (q + 1) ≤ R q L (q + 1)` the cells sit as the geometry of the
marks asks. -/
theorem siteCells_sits (hR : ∀ q, 0 < R q) (h0 : ∀ q, 22 * R (q + 1) ≤ R q * L (q + 1))
    (hfar : ∀ x y, far x ≤ far y + dist x y) (htow : ∀ x y, tow x ≤ tow y + dist x y)
    (h1 : 1 ≤ s) (h2 : s ≤ S) (h3 : 1 ≤ r) : (siteCells far tow R s S r).Sits where
  one_le_s := h1
  s_le := h2
  one_le_r := h3
  pos := spacing_pos hR
  ratio := spacing_ratio h0
  far_le := hfar
  tow_le := htow
  up_lev := fun x hx _ ↦ SiteCell.up_step x hx
  up_dist := fun x hx _ ↦ SiteCell.up_dist hR x hx

/-- A bound for the number of the cells of the next step within one spacing of a cell. -/
def kidsCount (L R : ℕ → ℕ) (q : ℕ) : ℕ := 5 * (2 * (R q * L (q + 1)) + 1) ^ 4

/-- A bound for the number of the cells of the step `q` within one step of the marks. -/
def matesCount (R : ℕ → ℕ) (S₀ r₀ q : ℕ) : ℕ := 5 * (2 * ((18 * (S₀ + r₀) + 3) * R q) + 1) ^ 4

/-- A bound for the number of the cells of the first step next to one site of the coarsest
lattice. -/
def startCount (R : ℕ → ℕ) (S₀ r₀ : ℕ) : ℕ := 5 * (2 * ((19 * (S₀ + r₀) + 2) * R 0) + 1) ^ 4

theorem card_siteKids_le (m : SiteCell N L T) :
    ((siteCells far tow R s S r).kids m).card ≤ kidsCount L R m.step := by
  classical
  refine (Finset.card_le_card (t := Finset.univ.filter fun c : SiteCell N L T ↦
    c.step = m.step + 1 ∧
      dist (place N L (m.step + 1 + 1) (finer N L (m.step + 1) (siteOf m.kind))) c.pos ≤
        ((R m.step * L (m.step + 1) : ℕ) : ℝ) / (scale L (m.step + 1 + 1) : ℝ))
          fun x hx ↦ ?_).trans (card_siteCells_le _ (R m.step * L (m.step + 1)))
  have h1 : x.step = m.step + 1 ∧ dist x m ≤ spacing L R m.step := Cells.mem_kids.1 hx
  obtain ⟨h2, h3⟩ := h1
  have hL : (L (m.step + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, ?_⟩
  rw [place_finer]
  rw [dist_comm] at h3
  refine h3.trans (le_of_eq ?_)
  unfold spacing
  rw [scale_cast_succ L (m.step + 1), Nat.cast_mul, mul_div_mul_right _ _ hL]

theorem card_siteMates_le {S₀ r₀ : ℕ} (hS : S = S₀) (hr : r = r₀) (x : SiteCell N L T) :
    ((siteCells far tow R s S r).mates x).card ≤ matesCount R S₀ r₀ x.step := by
  classical
  refine (Finset.card_le_card (t := Finset.univ.filter fun c : SiteCell N L T ↦
    c.step = x.step ∧ dist (place N L (x.step + 1) (siteOf x.kind)) c.pos ≤
      (((18 * (S₀ + r₀) + 3) * R x.step : ℕ) : ℝ) / (scale L (x.step + 1) : ℝ))
        fun y hy ↦ ?_).trans (card_siteCells_le _ _)
  have h1 : y.step = x.step ∧ dist x y ≤ (siteCells far tow R s S r).reach x.step :=
    Cells.mem_mates.1 hy
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, h1.1, h1.2.trans (le_of_eq ?_)⟩
  change 18 * (S * spacing L R x.step + r * spacing L R x.step) + 3 * spacing L R x.step = _
  unfold spacing
  rw [hS, hr]
  push_cast
  ring

/-- THE NUMBER OF PLACES WHERE THE SURFACES CAN COME CLOSE TO `A`, for `A` a finite set of sites
of the coarsest lattice. -/
theorem card_siteStart_le {A : Finset (Site4D (side N L 0))} (hA : A.Nonempty) {S₀ r₀ : ℕ}
    (hS : S = S₀) (hr : r = r₀) :
    (Finset.univ.filter fun m : SiteCell N L T ↦ m.step = 0 ∧
      Metric.infDist m.pos (place N L 0 '' (A : Set (Site4D (side N L 0)))) ≤
        (siteCells far tow R s S r).close).card ≤ A.card * startCount R S₀ r₀ := by
  classical
  have h1 : (siteCells far tow R s S r).close =
      (((19 * (S₀ + r₀) + 2) * R 0 : ℕ) : ℝ) / (scale L (0 + 1) : ℝ) := by
    change 19 * (S * spacing L R 0 + r * spacing L R 0) + 2 * spacing L R 0 = _
    unfold spacing
    rw [hS, hr]
    push_cast
    ring
  rw [h1]
  calc _ ≤ (A.biUnion fun a ↦ Finset.univ.filter fun c : SiteCell N L T ↦ c.step = 0 ∧
        dist (place N L (0 + 1) (finer N L 0 a)) c.pos ≤
          (((19 * (S₀ + r₀) + 2) * R 0 : ℕ) : ℝ) / (scale L (0 + 1) : ℝ)).card := by
        refine Finset.card_le_card fun m hm ↦ ?_
        obtain ⟨h2, h3⟩ := (Finset.mem_filter.1 hm).2
        obtain ⟨p, hp, hd⟩ := (A.finite_toSet.image
          (place N L 0)).isCompact.exists_infDist_eq_dist
            ((Finset.coe_nonempty.2 hA).image _) m.pos
        obtain ⟨a, ha, rfl⟩ := hp
        refine Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, ?_⟩⟩
        rw [place_finer, dist_comm, ← hd]
        exact h3
    _ ≤ ∑ a ∈ A, _ := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ A, startCount R S₀ r₀ := Finset.sum_le_sum fun a _ ↦ card_siteCells_le _ _
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

/-! ### What one factor may read -/

omit [∀ μ, NeZero (N μ)] in
/-- A distance of three blocks of the step `j` is in the range of a cell of this step, or of an
earlier one. -/
theorem span_le (hR : ∀ q, 0 < R q) (h0 : ∀ q, 22 * R (q + 1) ≤ R q * L (q + 1))
    (hr : 0 ≤ r) (hLR : ∀ q, 3 * (L q : ℝ) ≤ r * (R q : ℝ)) {i : ℕ} (hi : i ≤ j) :
    3 * (L j : ℝ) / (scale L (j + 1) : ℝ) ≤ r * spacing L R i := by
  calc 3 * (L j : ℝ) / (scale L (j + 1) : ℝ)
      ≤ r * (R j : ℝ) / (scale L (j + 1) : ℝ) :=
        div_le_div_of_nonneg_right (hLR j) (scale_pos _).le
    _ = r * spacing L R j := mul_div_assoc _ _ _
    _ ≤ r * spacing L R i := mul_le_mul_of_nonneg_left (spacing_anti hR h0 hi) hr

omit [∀ μ, NeZero (N μ)] in
/-- Two cells of the steps up to `j`, with places in the window of one coarse site, may be read by
one factor. -/
theorem site_link_of_window (hR : ∀ q, 0 < R q) (h0 : ∀ q, 22 * R (q + 1) ≤ R q * L (q + 1))
    (hr : 0 ≤ r) (hLR : ∀ q, 3 * (L q : ℝ) ≤ r * (R q : ℝ)) {y : Site4D (side N L j)}
    {x x' : SiteCell N L T} (hx : x.step ≤ j) (hx' : x'.step ≤ j)
    (hp : x.pos ∈ window N L j y) (hp' : x'.pos ∈ window N L j y) :
    (siteCells far tow R s S r).Link x x' := by
  change dist x x' ≤ r * spacing L R (max x.step x'.step)
  exact (dist_window_le hp hp').trans (span_le hR h0 hr hLR (max_le hx hx'))

omit [∀ μ, NeZero (N μ)] in
/-- Two cells within one spacing of one site of the finest lattice may be read by one factor. -/
theorem site_link_of_close (hR : ∀ q, 0 < R q) (h0 : ∀ q, 22 * R (q + 1) ≤ R q * L (q + 1))
    (hr : 0 ≤ r) (hLR : ∀ q, 3 * (L q : ℝ) ≤ r * (R q : ℝ))
    {z : (μ : Fin 4) → AddCircle (N μ : ℝ)} {x x' : SiteCell N L T}
    (hx : dist x.pos z ≤ 1 / (scale L T : ℝ)) (hx' : dist x'.pos z ≤ 1 / (scale L T : ℝ)) :
    (siteCells far tow R s S r).Link x x' := by
  change dist x.pos x'.pos ≤ r * spacing L R (max x.step x'.step)
  obtain ⟨t, rfl⟩ : ∃ t, T = t + 1 := ⟨T - 1, by have := x.lt; omega⟩
  have hL1 : (1 : ℝ) ≤ (L t : ℝ) := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have h4 := x.lt
  have h5 := x'.lt
  have h6 := span_le (L := L) (j := t) hR h0 hr hLR (i := max x.step x'.step)
    (max_le (by omega) (by omega))
  have h7 : 2 * (1 / (scale L (t + 1) : ℝ)) ≤ 3 * (L t : ℝ) / (scale L (t + 1) : ℝ) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (scale_pos _).le
  have h9 := dist_triangle_right x.pos x'.pos z
  linarith

/-- What the clean set of a cell may read: the cells of the steps before it in one window. -/
theorem site_mem_reads (hR : ∀ q, 0 < R q) (h0 : ∀ q, 22 * R (q + 1) ≤ R q * L (q + 1))
    (hr : 0 ≤ r) (hLR : ∀ q, 3 * (L q : ℝ) ≤ r * (R q : ℝ)) {y : Site4D (side N L j)}
    {x c : SiteCell N L T} (hc : c.step ≤ j) (hl : x.step < c.step)
    (hp : x.pos ∈ window N L j y) (hp' : c.pos ∈ window N L j y) :
    x ∈ (siteCells far tow R s S r).reads c := by
  refine Cells.mem_reads.2 (Or.inr ⟨hl, ?_⟩)
  change dist x c ≤ r * spacing L R c.step
  exact (dist_window_le hp hp').trans (span_le hR h0 hr hLR hc)

omit [∀ μ, NeZero (N μ)] in
/-- A cell of the first step with its place in the window of a coarse site is close to it. -/
theorem site_dist_first_le (hR : ∀ q, 0 < R q) (h0 : ∀ q, 22 * R (q + 1) ≤ R q * L (q + 1))
    (hr : 0 ≤ r) (hLR : ∀ q, 3 * (L q : ℝ) ≤ r * (R q : ℝ)) (hS : 0 ≤ S)
    {y : Site4D (side N L 0)} {x : SiteCell N L T} (hp : x.pos ∈ window N L 0 y) :
    dist x.pos (place N L 0 y) ≤ (siteCells far tow R s S r).wide 0 := by
  have h1 := dist_window_le hp (window_coarse y)
  have h2 := span_le (L := L) (j := 0) hR h0 hr hLR (i := 0) le_rfl
  have h4 : 0 ≤ S * spacing L R 0 := mul_nonneg hS (spacing_pos hR 0).le
  change _ ≤ S * spacing L R 0 + r * spacing L R 0
  linarith

end Sitting

/-! ## 3. The frames and the links are read off the cells -/

section Spread

variable {G : Type*} {N : Fin 4 → ℕ} {L : ℕ → ℕ} {T j : ℕ}

/-- The cell of a site or of a link that holds a frame value or a link. -/
def holder : Cell N L T → SiteCell N L T
  | ⟨j, h, Sum.inl x⟩ => ⟨j, h, Sum.inl x.1.2⟩
  | ⟨j, h, Sum.inr e⟩ => ⟨j, h, Sum.inr e⟩

/-- The seat of a frame value in the cell of its site; a link has the middle seat of its cell. -/
def seat : Cell N L T → Seat
  | ⟨_, _, Sum.inl x⟩ => x.2.choose
  | ⟨_, _, Sum.inr _⟩ => fun _ ↦ 1

/-- The frames and links of all steps, read off the cells of the sites and of the links. -/
def spread (x : SiteCell N L T → Seat → G) (c : Cell N L T) : G := x (holder c) (seat c)

theorem holder_step (c : Cell N L T) : (holder c).step = c.step := by
  obtain ⟨j, h, x | e⟩ := c <;> rfl

theorem holder_pos (c : Cell N L T) : (holder c).pos = c.pos := by
  obtain ⟨j, h, x | e⟩ := c <;> rfl

theorem continuous_spread [TopologicalSpace G] :
    Continuous (spread : (SiteCell N L T → Seat → G) → Cell N L T → G) :=
  continuous_pi fun c ↦ (continuous_apply (seat c)).comp (continuous_apply (holder c))

theorem measurable_spread [MeasurableSpace G] :
    Measurable (spread : (SiteCell N L T → Seat → G) → Cell N L T → G) := by
  refine Measurable.of_eval fun c ↦ ?_
  have h : Measurable fun x : SiteCell N L T → Seat → G ↦ x (holder c) :=
    measurable_pi_apply (holder c)
  exact (measurable_pi_apply (seat c)).comp h

variable [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)]

/-- A frame value or a link that is read in the window of a coarse site has its cell there. -/
theorem holder_seen {y : Site4D (side N L j)} {c : Cell N L T} (h : c ∈ seenBy j y) :
    (holder c).step ≤ j ∧ (holder c).pos ∈ window N L j y := by
  obtain ⟨h1, h2⟩ := mem_seenBy.1 h
  have h3 := c.lev_div
  rw [holder_step, holder_pos]
  exact ⟨by omega, h2⟩

/-- The cells that a factor reads. -/
def readAt (i : Spot N L T) : Finset (SiteCell N L T) := (readBy i).image holder

end Spread

/-! ## 4. The law of all links and frames, for any product measure on the cells -/

section Law

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} {L : ℕ → ℕ} {T : ℕ} [∀ μ, NeZero (N μ)]
  [∀ i, NeZero (L i)]

/-- The density of all links and frames of the tower over the coarsest field `V`, read off the
cells of the sites and of the links. -/
def siteDensity (s : G → ℝ) (β : ℝ) (m a : ℕ → ℝ) (V : Link4D (side N L 0) → G)
    (x : SiteCell N L T → Seat → G) : ℝ :=
  towerDensity s β m a V (spread x)

/-- The density as a weight. -/
def siteWeight (s : G → ℝ) (β : ℝ) (m a : ℕ → ℝ) (V : Link4D (side N L 0) → G)
    (x : SiteCell N L T → Seat → G) : ℝ≥0∞ :=
  ENNReal.ofReal (siteDensity s β m a V x)

/-- THE LAW OF ALL LINKS AND FRAMES OVER THE COARSEST FIELD `V`, with the measures `σ` on the
cells: the mean of the function `f`. -/
def siteMean (σ : SiteCell N L T → Measure (Seat → G)) (s : G → ℝ) (β : ℝ) (m a : ℕ → ℝ)
    (V : Link4D (side N L 0) → G) (f : (SiteCell N L T → Seat → G) → ℝ) : ℝ :=
  (∫ x, f x * siteDensity s β m a V x ∂Measure.pi σ) / ∫ x, siteDensity s β m a V x ∂Measure.pi σ

/-- THE GEOMETRY: `far` is the distance to the coarse sites `B`, where the coarsest fields may
differ, `tow` the distance to the coarse sites `A`. In units of the radius `R q` of a step, `s₀` is
the radius of a ball, `S₀` that of its surroundings, and the range of the factors is one. -/
def siteTower (R : ℕ → ℕ) (A B : Finset (Site4D (side N L 0))) (s₀ S₀ : ℕ) :
    Cells (SiteCell N L T) :=
  siteCells (fun c ↦ Metric.infDist c.pos (place N L 0 '' (B : Set (Site4D (side N L 0)))))
    (fun c ↦ Metric.infDist c.pos (place N L 0 '' (A : Set (Site4D (side N L 0)))))
    R s₀ S₀ ((1 : ℕ) : ℝ)

/-- The length of one step of the marks in spacings of the coarsest lattice. -/
def siteStride (L R : ℕ → ℕ) (S₀ : ℕ) : ℝ := (18 * (S₀ + 1) + 3) * (R 0 / L 0)

/-- The distance from `A` at which the marks end the draws, in spacings of the coarsest lattice. -/
def siteMargin (L R : ℕ → ℕ) (S₀ : ℕ) : ℝ := (19 * (S₀ + 1) + 2) * (R 0 / L 0)

omit [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] in
theorem spacing_first (L R : ℕ → ℕ) : spacing L R 0 = R 0 / L 0 := by
  unfold spacing
  rw [zero_add, scale_one]

omit [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] in
theorem reach_siteTower (R : ℕ → ℕ) (A B : Finset (Site4D (side N L 0))) (s₀ S₀ : ℕ) :
    (siteTower R A B s₀ S₀ : Cells (SiteCell N L T)).reach 0 = siteStride L R S₀ := by
  change 18 * (S₀ * spacing L R 0 + ((1 : ℕ) : ℝ) * spacing L R 0) + 3 * spacing L R 0 = _
  rw [spacing_first]
  unfold siteStride
  push_cast
  ring

omit [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] in
theorem close_siteTower (R : ℕ → ℕ) (A B : Finset (Site4D (side N L 0))) (s₀ S₀ : ℕ) :
    (siteTower R A B s₀ S₀ : Cells (SiteCell N L T)).close = siteMargin L R S₀ := by
  change 19 * (S₀ * spacing L R 0 + ((1 : ℕ) : ℝ) * spacing L R 0) + 2 * spacing L R 0 = _
  rw [spacing_first]
  unfold siteMargin
  push_cast
  ring

/-- THE RADII AND THE SIDES FIT: every radius is at least three blocks of its step, and the spacing
falls fast enough from one step to the next. -/
structure SiteFits (L R : ℕ → ℕ) : Prop where
  range : ∀ q, 3 * L q ≤ R q
  ratio : ∀ q, 22 * R (q + 1) ≤ R q * L (q + 1)

omit [∀ μ, NeZero (N μ)] in
theorem SiteFits.pos {R : ℕ → ℕ} (h : SiteFits L R) (q : ℕ) : 0 < R q := by
  have h1 : 0 < L q := Nat.pos_of_ne_zero (NeZero.ne _)
  have h2 := h.range q
  omega

omit [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] in
theorem SiteFits.range_cast {R : ℕ → ℕ} (h : SiteFits L R) (q : ℕ) :
    3 * (L q : ℝ) ≤ ((1 : ℕ) : ℝ) * (R q : ℝ) := by
  rw [Nat.cast_one, one_mul]
  exact_mod_cast h.range q

variable [SecondCountableTopology G]

theorem continuous_siteDensity {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ)
    (V : Link4D (side N L 0) → G) :
    Continuous fun x : SiteCell N L T → Seat → G ↦ siteDensity s β m a V x :=
  (continuous_towerDensity hs β m a V).comp continuous_spread

theorem siteDensity_pos {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ)
    (V : Link4D (side N L 0) → G) (x : SiteCell N L T → Seat → G) :
    0 < siteDensity s β m a V x := towerDensity_pos hs β m a V _

theorem prod_ofReal_siteFactor {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ)
    (V : Link4D (side N L 0) → G) :
    (fun x : SiteCell N L T → Seat → G ↦
      ∏ i, ENNReal.ofReal (factor s β m a V (spread x) i)) = siteWeight s β m a V :=
  funext fun x ↦ congrFun (prod_ofReal_factor (T := T) hs β m a V) (spread x)

theorem weight_site {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ)
    (V : Link4D (side N L 0) → G) :
    Weight (X := fun _ : SiteCell N L T ↦ Seat → G) (siteWeight s β m a V) where
  measurable := (weight_tower (T := T) hs β m a V).measurable.comp measurable_spread
  bounded := by
    obtain ⟨C, hC, h⟩ := (weight_tower (T := T) hs β m a V).bounded
    exact ⟨C, hC, fun x ↦ h (spread x)⟩

/-- THE LAWS OVER TWO COARSEST FIELDS THAT DIFFER ONLY NEXT TO `B` ARE A PAIR of the exchange, for
every choice of clean sets that read the own cell and the steps before it. -/
theorem site_pair {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ) (hT : 0 < T)
    {R : ℕ → ℕ} (hLR : SiteFits L R) {A B : Finset (Site4D (side N L 0))}
    {V V' : Link4D (side N L 0) → G} (hV : ∀ ℓ, ℓ.1 ∉ B → V ℓ = V' ℓ) {s₀ S₀ : ℕ}
    {cl : SiteCell N L T → Set (SiteCell N L T → Seat → G)} (hcm : ∀ c, MeasurableSet (cl c))
    (hcr : ∀ c, ReadOff (X := fun _ : SiteCell N L T ↦ Seat → G)
      ((siteTower R A B s₀ S₀).reads c) (cl c)) :
    Pair (X := fun _ : SiteCell N L T ↦ Seat → G) (siteTower R A B s₀ S₀) cl
      (fun i x ↦ ENNReal.ofReal (factor s β m a V (spread x) i))
      (fun i x ↦ ENNReal.ofReal (factor s β m a V' (spread x) i)) readAt where
  clean_meas := hcm
  clean_read := hcr
  meas := fun i ↦
    (continuous_factor hs β m a V i).measurable.ennreal_ofReal.comp measurable_spread
  meas' := fun i ↦
    (continuous_factor hs β m a V' i).measurable.ennreal_ofReal.comp measurable_spread
  read := fun i _ _ h ↦ congrArg ENNReal.ofReal (factor_congr i fun c hc ↦
    congrFun (h _ (Finset.mem_image_of_mem holder hc)) (seat c))
  read' := fun i _ _ h ↦ congrArg ENNReal.ofReal (factor_congr i fun c hc ↦
    congrFun (h _ (Finset.mem_image_of_mem holder hc)) (seat c))
  link := by
    intro i d hd d' hd'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hd'
    rcases i with ⟨j, y⟩ | ⟨j, ℓ⟩ | p
    · have h1 : c ∈ seenBy (j : ℕ) y := hc
      have h2 : c' ∈ seenBy (j : ℕ) y := hc'
      exact site_link_of_window hLR.pos hLR.ratio (Nat.cast_nonneg 1) hLR.range_cast
        (holder_seen h1).1 (holder_seen h2).1 (holder_seen h1).2 (holder_seen h2).2
    · have h1 : c ∈ seenBy (j : ℕ) ℓ.1 := hc
      have h2 : c' ∈ seenBy (j : ℕ) ℓ.1 := hc'
      exact site_link_of_window hLR.pos hLR.ratio (Nat.cast_nonneg 1) hLR.range_cast
        (holder_seen h1).1 (holder_seen h2).1 (holder_seen h1).2 (holder_seen h2).2
    · refine site_link_of_close (z := place N L T p.1) hLR.pos hLR.ratio (Nat.cast_nonneg 1)
        hLR.range_cast ?_ ?_
      · rw [holder_pos]
        exact (Finset.mem_filter.1 hc).2
      · rw [holder_pos]
        exact (Finset.mem_filter.1 hc').2
  near := by
    intro i hi d hd
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨ℓ, hℓ, hne⟩ : ∃ ℓ, i = Sum.inr (Sum.inl ⟨⟨0, hT⟩, ℓ⟩) ∧ V ℓ ≠ V' ℓ := by
      by_contra h
      refine hi (funext fun x ↦ congrArg ENNReal.ofReal (factor_eq_of_agree s β m a hT
        (fun ℓ hℓ ↦ ?_) (spread x)))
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
      (site_dist_first_le hLR.pos hLR.ratio (Nat.cast_nonneg 1) hLR.range_cast
        (Nat.cast_nonneg S₀) (holder_seen h1).2)
  weight := by
    have h := weight_site (T := T) hs β m a V
    rw [← prod_ofReal_siteFactor hs] at h
    exact h
  weight' := by
    have h := weight_site (T := T) hs β m a V'
    rw [← prod_ofReal_siteFactor hs] at h
    exact h

variable {σ : SiteCell N L T → Measure (Seat → G)} [∀ c, IsProbabilityMeasure (σ c)]

theorem integral_siteDensity_pos {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ)
    (V : Link4D (side N L 0) → G) : 0 < ∫ x, siteDensity s β m a V x ∂Measure.pi σ :=
  integral_pos_cont (continuous_siteDensity hs β m a V) (siteDensity_pos hs β m a V)

/-- The mean under the law as a quotient of two integrals of weights. -/
theorem ofReal_siteMean {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ)
    (V : Link4D (side N L 0) → G) {f : (SiteCell N L T → Seat → G) → ℝ} (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    (∫⁻ x, ENNReal.ofReal (f x) * siteWeight s β m a V x ∂Measure.pi σ) /
        (∫⁻ x, siteWeight s β m a V x ∂Measure.pi σ) =
      ENNReal.ofReal (siteMean σ s β m a V f) := by
  have hD := continuous_siteDensity (T := T) hs β m a V
  have hp := siteDensity_pos (T := T) hs β m a V
  have hDi : Integrable (fun x ↦ siteDensity s β m a V x) (Measure.pi σ) := integrable_cont hD
  have hfi : Integrable (fun x ↦ f x * siteDensity s β m a V x) (Measure.pi σ) := by
    refine hDi.mono' (hf.mul hD.measurable).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h0 x) (hp x).le)]
    exact mul_le_of_le_one_left (hp x).le (h1 x)
  unfold siteMean
  rw [ENNReal.ofReal_div_of_pos (integral_siteDensity_pos hs β m a V),
    ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun x ↦ mul_nonneg (h0 x) (hp x).le),
    ofReal_integral_eq_lintegral_ofReal hDi (ae_of_all _ fun x ↦ (hp x).le)]
  congr 1
  exact lintegral_congr fun x ↦ (ENNReal.ofReal_mul (h0 x)).symm

theorem siteMean_nonneg {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ)
    (V : Link4D (side N L 0) → G) {f : (SiteCell N L T → Seat → G) → ℝ} (h0 : ∀ x, 0 ≤ f x) :
    0 ≤ siteMean σ s β m a V f :=
  div_nonneg (integral_nonneg fun x ↦ mul_nonneg (h0 x) (siteDensity_pos hs β m a V x).le)
    (integral_siteDensity_pos hs β m a V).le

end Law

/-! ## 5. The exchange for the law of all links and frames, with one cell for a site -/

section SiteExchange

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {N : Fin 4 → ℕ} {L : ℕ → ℕ}
  {T : ℕ} [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)]
  {σ : SiteCell N L T → Measure (Seat → G)} [∀ c, IsProbabilityMeasure (σ c)]

/-- THE BOUND OF THE EXCHANGE: with `k` sites next to which the function reads, and `n + 1`
strides. It reads the numbers of the first step alone. -/
def siteBound (R : ℕ → ℕ) (S₀ : ℕ) (θ : ℕ → ℝ≥0) (k n : ℕ) : ℝ :=
  k * startCount R S₀ 1 * (8 * θ 0 * (8 * matesCount R S₀ 1 0 * θ 0) ^ n)

/-- **THE EXCHANGE ACROSS A CLEAN LAYER FOR THE LAW OF ALL LINKS AND FRAMES OF A TOWER, WITH ONE
CELL FOR ALL FRAMES OF A SITE AND ANY PRODUCT MEASURE ON THE CELLS.** The two coarsest fields `V`
and `V'` differ only at links that start in `B`. All links and frames of the `T` finer lattices have
the density of the tower with respect to the product of the probability measures `σ c`. Under the
two inputs in one ball at a time, with numbers `p i, q i ≤ θ i ^ 3` for the step `i` and
`16 K i M (i + 1) θ (i + 1) ^ 2 ≤ θ i`, the means of a function of the cells next to `A` with values
in `[0, 1]` differ by at most `siteBound`, for `n + 1` strides between `A` and `B`. -/
theorem site_exchange {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ) {R : ℕ → ℕ}
    (hLR : SiteFits L R) (hT : 0 < T) {A B : Finset (Site4D (side N L 0))}
    (hA : A.Nonempty) {V V' : Link4D (side N L 0) → G} (hV : ∀ ℓ, ℓ.1 ∉ B → V ℓ = V' ℓ)
    {s₀ S₀ : ℕ} (hs₀ : 1 ≤ s₀) (hS₀ : s₀ ≤ S₀)
    {cl : SiteCell N L T → Set (SiteCell N L T → Seat → G)} (hcm : ∀ c, MeasurableSet (cl c))
    (hcr : ∀ c, ReadOff (X := fun _ : SiteCell N L T ↦ Seat → G)
      ((siteTower R A B s₀ S₀).reads c) (cl c))
    {p q : ℕ → ℝ≥0∞} {θ : ℕ → ℝ≥0}
    (hr : RareAt (X := fun _ : SiteCell N L T ↦ Seat → G) (siteTower R A B s₀ S₀) σ cl
      (siteWeight s β m a V) q)
    (hr' : RareAt (X := fun _ : SiteCell N L T ↦ Seat → G) (siteTower R A B s₀ S₀) σ cl
      (siteWeight s β m a V') q)
    (hf : ForgetsAt (X := fun _ : SiteCell N L T ↦ Seat → G) (siteTower R A B s₀ S₀) σ cl
      (siteWeight s β m a V) (siteWeight s β m a V') p)
    (hf' : ForgetsAt (X := fun _ : SiteCell N L T ↦ Seat → G) (siteTower R A B s₀ S₀) σ cl
      (siteWeight s β m a V') (siteWeight s β m a V) p)
    (hp : ∀ i, p i ≤ (θ i : ℝ≥0∞) ^ 3) (hq : ∀ i, q i ≤ (θ i : ℝ≥0∞) ^ 3) (hθ1 : ∀ i, θ i ≤ 1)
    (hθ : ∀ i, 16 * (kidsCount L R i : ℝ≥0) * matesCount R S₀ 1 (i + 1) * θ (i + 1) ^ 2 ≤ θ i)
    {n : ℕ} (hAB : ∀ b ∈ B, ∀ a' ∈ A, (n + 1) * siteStride L R S₀ + siteMargin L R S₀ <
      dist (place N L 0 a') (place N L 0 b))
    {f : (SiteCell N L T → Seat → G) → ℝ} (hfm : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x, f x ≤ 1)
    (hfr : ∀ x x' : SiteCell N L T → Seat → G,
      (∀ c, (siteTower R A B s₀ S₀ : Cells (SiteCell N L T)).tow c ≤
        (siteTower R A B s₀ S₀ : Cells (SiteCell N L T)).wide 0 → x c = x' c) → f x = f x') :
    |siteMean σ s β m a V f - siteMean σ s β m a V' f| ≤ siteBound R S₀ θ A.card n := by
  classical
  have hb3 : 0 ≤ siteBound R S₀ θ A.card n := by
    unfold siteBound
    positivity
  rcases B.eq_empty_or_nonempty with hB | hB
  · have h3 : V = V' := funext fun ℓ ↦ hV ℓ (by rw [hB]; exact Finset.notMem_empty _)
    rw [h3, sub_self, abs_zero]
    exact hb3
  obtain ⟨C, hC⟩ : ∃ C : Cells (SiteCell N L T), C = siteTower R A B s₀ S₀ := ⟨_, rfl⟩
  have hsit : C.Sits := by
    rw [hC]
    exact siteCells_sits hLR.pos hLR.ratio (fun x y ↦ Metric.infDist_le_infDist_add_dist)
      (fun x y ↦ Metric.infDist_le_infDist_add_dist) (by exact_mod_cast hs₀)
      (by exact_mod_cast hS₀) (le_of_eq Nat.cast_one.symm)
  have hlev : ∀ x, C.lev x ≤ T := by
    rw [hC]
    exact fun x ↦ x.lt.le
  have hpair := site_pair (T := T) hs β m a hT hLR (A := A) hV hcm hcr
  have hK : ∀ m, (C.kids m).card ≤ kidsCount L R (C.lev m) := by
    rw [hC]
    exact fun m ↦ card_siteKids_le m
  have hM : ∀ x, (C.mates x).card ≤ matesCount R S₀ 1 (C.lev x) := by
    rw [hC]
    exact fun x ↦ card_siteMates_le (r₀ := 1) rfl rfl x
  have hJ : (Finset.univ.filter fun m ↦ C.lev m = 0 ∧ C.tow m ≤ C.close).card ≤
      A.card * startCount R S₀ 1 := by
    rw [hC]
    exact card_siteStart_le hA rfl rfl
  have hsep : ∀ x, C.tow x ≤ C.close → ((n : ℝ) + 1) * C.reach 0 < C.far x := by
    rw [hC]
    intro x hx
    obtain ⟨pa, ⟨a', ha', rfl⟩, hda⟩ := (A.finite_toSet.image
      (place N L 0)).isCompact.exists_infDist_eq_dist ((Finset.coe_nonempty.2 hA).image _) x.pos
    obtain ⟨pb, ⟨b, hb, rfl⟩, hdb⟩ := (B.finite_toSet.image
      (place N L 0)).isCompact.exists_infDist_eq_dist ((Finset.coe_nonempty.2 hB).image _) x.pos
    have h3 := hAB b (Finset.mem_coe.1 hb) a' (Finset.mem_coe.1 ha')
    have h4 := dist_triangle_left (place N L 0 a') (place N L 0 b) x.pos
    have h5 : dist x.pos (place N L 0 a') ≤ siteMargin L R S₀ := by
      rw [← hda, ← close_siteTower (T := T) R A B s₀ S₀]
      exact hx
    rw [reach_siteTower]
    change _ < Metric.infDist x.pos (place N L 0 '' (B : Set (Site4D (side N L 0))))
    rw [hdb]
    linarith
  have hw := prod_ofReal_siteFactor (T := T) hs β m a V
  have hw' := prod_ofReal_siteFactor (T := T) hs β m a V'
  rw [← hC] at hpair hr hr' hf hf' hfr
  rw [← hw] at hr hf hf'
  rw [← hw'] at hr' hf hf'
  have hpos : ∀ W : Link4D (side N L 0) → G, ∫⁻ x : SiteCell N L T → Seat → G,
      ∏ i, ENNReal.ofReal (factor s β m a W (spread x) i) ∂Measure.pi σ ≠ 0 := by
    intro W
    have h3 : ∫⁻ x : SiteCell N L T → Seat → G, ∏ i, ENNReal.ofReal (factor s β m a W (spread x) i)
        ∂Measure.pi σ = ENNReal.ofReal (∫ x, siteDensity s β m a W x ∂Measure.pi σ) := by
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_cont
        (continuous_siteDensity hs β m a W)) (ae_of_all _ fun x ↦
          (siteDensity_pos hs β m a W x).le)]
      exact lintegral_congr fun x ↦ congrFun (prod_ofReal_siteFactor hs β m a W) x
    rw [h3]
    exact (ENNReal.ofReal_pos.2 (integral_siteDensity_pos hs β m a W)).ne'
  have key := exchange_levels_both (X := fun _ : SiteCell N L T ↦ Seat → G) (μ := σ)
    (θ := fun i ↦ (θ i : ℝ≥0∞)) (K := fun i ↦ kidsCount L R i)
    (N := fun i ↦ matesCount R S₀ 1 i) hsit hlev hpair hr hr' hf hf' hp hq
    (fun i ↦ by exact_mod_cast hθ1 i) hK hM (fun i ↦ by exact_mod_cast hθ i) hJ hsep
    (f := fun x ↦ ENNReal.ofReal (f x)) hfm.ennreal_ofReal (fun x ↦ ENNReal.ofReal_le_one.2 (h1 x))
    (rf := Finset.univ.filter fun c ↦ C.tow c ≤ C.wide 0)
    (fun x x' h ↦ congrArg ENNReal.ofReal (hfr x x' fun c hc ↦ h c (Finset.mem_filter.2
      ⟨Finset.mem_univ _, hc⟩))) (fun c hc ↦ (Finset.mem_filter.1 hc).2) (hpos V) (hpos V')
  have hm : ∀ W : Link4D (side N L 0) → G,
      (∫⁻ x, ENNReal.ofReal (f x) * ∏ i, ENNReal.ofReal (factor s β m a W (spread x) i)
        ∂Measure.pi σ) / (∫⁻ x, ∏ i, ENNReal.ofReal (factor s β m a W (spread x) i)
          ∂Measure.pi σ) = ENNReal.ofReal (siteMean σ s β m a W f) := by
    intro W
    rw [← ofReal_siteMean hs β m a W hfm h0 h1, ← prod_ofReal_siteFactor hs β m a W]
  rw [hm V, hm V'] at key
  obtain ⟨b, hb⟩ : ∃ b : ℝ≥0, b = ((A.card * startCount R S₀ 1 : ℕ) : ℝ≥0) *
      (8 * θ 0 * (8 * matesCount R S₀ 1 0 * θ 0) ^ n) := ⟨_, rfl⟩
  have hb1 : (((A.card * startCount R S₀ 1 : ℕ) : ℝ≥0∞) *
      (8 * (θ 0 : ℝ≥0∞) * (8 * ((matesCount R S₀ 1 0 : ℕ) : ℝ≥0∞) * θ 0) ^ n)) =
        ENNReal.ofReal (b : ℝ) := by
    rw [ENNReal.ofReal_coe_nnreal, hb]
    push_cast
    ring
  have hb2 : (b : ℝ) = siteBound R S₀ θ A.card n := by
    unfold siteBound
    rw [hb]
    push_cast
    ring
  rw [hb1, hb2, ← ENNReal.ofReal_add (siteMean_nonneg hs β m a V' h0) hb3,
    ← ENNReal.ofReal_add (siteMean_nonneg hs β m a V h0) hb3] at key
  have k1 := (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (siteMean_nonneg hs β m a V' h0) hb3)).1 key.1
  have k2 := (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (siteMean_nonneg hs β m a V h0) hb3)).1 key.2
  exact abs_le.2 ⟨by linarith, by linarith⟩

end SiteExchange

end

end Aperanton.OneCellForTheFramesOfASite4D
