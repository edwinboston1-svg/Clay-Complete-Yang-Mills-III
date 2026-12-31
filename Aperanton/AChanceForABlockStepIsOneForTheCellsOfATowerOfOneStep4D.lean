/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheOwnFramesOfTheFineSitesAreReleasedOneByOneInTheLawOfABlockStep4D
import Aperanton.CleanBallInChartsAndTheSecondInputOfTheExchangeFromFourValues4D
import Aperanton.TheEffectiveWeightOfATowerIsAnIntegralOverCellsWithAWeightForTheTurnsOfEverySite4D
/-!
# A chance for a block step is one for the cells of a tower of one step

Namespace `Aperanton.AChanceForABlockStepIsOneForTheCellsOfATowerOfOneStep4D`.

## What it binds

One block step of the side `L 0` in SU(2) with frames, over a held coarse field `V`, written twice.
As a tower of one step its variables stand in cells: one cell for all frames of a fine site, with a
weight for the turns of the site, and one for a fine link. As a block step its variables are the
fine links and the frames of all pairs of a coarse and a fine site, with the pull
`exp (- κ |s - 1| ^ 2)` on the frame `s` of every fine site in its own block.

## What it proves

1. `lmarginal_eq_lintegral`, `lmarginal_withDensity`: a marginal is one integral over all
   coordinates, and a density of the measures is a factor of the integrand.
2. `measurePreserving_cellsFrom`: independent Haar elements for the variables of the block step give
   the measure of the cells of the tower, on a coarse torus with sides of at least three.
3. `siteDensity_one`: the density of the tower is the weight of the block step.
4. `stepCells_update`: a set of cells and its variables read the same links and the same frames, at
   every outside.
5. `chance_on_cells`: AT EVERY OUTSIDE an event for the cells has at most the chance of the event
   for the variables of the block step that it implies, for the weight of the tower and the measures
   of the cells on one side, and the weight of the block step with the pulls on the other.

## The proof

The frames at the seats of one fine site are those of different coarse sites, so the cells read
different variables, and a reading of different coordinates keeps the product measure. The weights
of the turns are the pulls of the own frames times a number for every site, and the pulls at the
sites off the set are constants. Both numbers stand on both sides of the inequality.

## The row

The chance that a cell of a block step is far from the least pair is known for the block step with
its pulls. The exchange of outsides across a clean layer asks it for the cells of a tower. This
module carries it over.

## The constants at the values the hypotheses force

The inequality keeps the number `q` of the chance as it is. The two numbers that cancel are positive
and finite.

## The controls

For `q = 1` and the event of all values both sides are equal. The forged claim leaves out that the
sides of the coarse torus are at least three: on a coarse torus with one site a side all seats of a
fine site give one coarse site.

## The field it works towards

The exchange of outsides across a clean layer of the coarse field of one block step over Wilson's
weight (roots 2982, 3002), in the second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`update_on`; `update_off`; `lmarginal_eq_lintegral`; `lmarginal_withDensity`; `siteAt`; `linkAt`;
`cell_cases`; `kindEquiv`; `Slot`; `slotCell`; `coarseAt_injective`; `slotCell_injective`;
`onSlots`; `cellsFrom`; `cellsFrom_site`; `cellsFrom_link`; `measurePreserving_onSlots`;
`measurePreserving_cellsFrom`; `stepCells`; `stepCells_link`; `stepCells_frame`; `siteDensity_one`;
`cellWeight_congr`; `stepSet`; `mem_stepSet_link`; `mem_stepSet_frame`; `stepCells_update`;
`coarseAt_mid`; `cellsFrom_mid`; `prod_cells`; `pull_ne`; `prod_turnFactor`; `lmarginal_cellLaw`;
`chance_on_cells`.

## The domain of the statements

Every torus and every side of the blocks with coarse sides of at least three; every coarse field,
every set of cells, every outside, every measurable event.
-/

set_option autoImplicit false

namespace Aperanton.AChanceForABlockStepIsOneForTheCellsOfATowerOfOneStep4D



noncomputable section

open MeasureTheory Function
open scoped ENNReal
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (coarseOf
  NearBlock cubeLinks blockWeight frameDensity)
open Aperanton.LinksAndFramesOfATowerAsCells4D (blockOf Beside beside_self)
open Aperanton.TowerWithASideForEachStep4D
open Aperanton.ExchangeOnTheLawOfATowerWithASideForEachStep4D (links frames towerDensity)
open Aperanton.OneCellForTheFramesOfASite4D
open Aperanton.CleanBallInCharts4D (pi_withDensity_eq)
open Aperanton.TowerWithWeightsForTheTurnsOfItsSites4D (coarseAt coarseAt_seat seatHaar linkHaar
  measurable_onSeats baseLaw cellLaw TurnWeight measurable_cellWeight isProbabilityMeasure_cellLaw
  frameDensity_congr)
open Aperanton.TowerWithWeightsForTheTurnsOfItsSites4D renaming cellWeight → turnFactor
open Aperanton.TheWeightOfABlockStepWithFramesIsTheExponentialOfItsEnergiesUpToCountedNumbers4D
  (stepWeight)
open Aperanton.TheEnergyInsideAWindowOfABlockStepIsSmallExceptWithASmallChanceAtEveryOutside4D
  (StepCell fieldOf framesOf cellWeight continuous_stepWeight)
open Aperanton.TheOwnFramesOfTheFineSitesAreReleasedOneByOneInTheLawOfABlockStep4D (pull
  measurable_pull ownFrame held measurable_held)

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## 1. A marginal as one integral over all coordinates -/

section Update

variable {δ : Type*} [DecidableEq δ] {X : δ → Type*} {S : Finset δ} {x : ∀ i, X i}
  {z : ∀ i : S, X i} {i : δ}

theorem update_on (hi : i ∈ S) : updateFinset x S z i = z ⟨i, hi⟩ := dite_eq_left hi

theorem update_off (hi : i ∉ S) : updateFinset x S z i = x i := dite_eq_right hi

end Update

section Marginal

variable {δ : Type*} [Fintype δ] [DecidableEq δ] {X : δ → Type*} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)} {f : (∀ i, X i) → ℝ≥0∞}

/-- **A MARGINAL AS ONE INTEGRAL OVER ALL COORDINATES**, for probability measures. -/
theorem lmarginal_eq_lintegral [∀ i, IsProbabilityMeasure (μ i)] (hf : Measurable f)
    (S : Finset δ) (x : ∀ i, X i) : (∫⋯∫⁻_S, f ∂μ) x =
      ∫⁻ y, f (updateFinset x S fun i ↦ y i) ∂Measure.pi μ := by
  have h1 : (Measure.pi μ).map S.restrict = Measure.pi fun i : S ↦ μ i := by
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_map_restrict (μ := μ)
  have h2 : Measurable fun z : ∀ i : S, X i ↦ f (updateFinset x S z) :=
    hf.comp measurable_updateFinset
  change ∫⁻ z, f (updateFinset x S z) ∂Measure.pi (fun i : S ↦ μ i) = _
  rw [← h1]
  exact lintegral_map h2 (Finset.measurable_restrict S)

omit [Fintype δ] in
/-- **A MARGINAL FOR MEASURES WITH DENSITIES** is the marginal for the measures without them, with
the product of the densities in the integrand. -/
theorem lmarginal_withDensity {φ : ∀ i, X i → ℝ≥0∞} (hφ : ∀ i, Measurable (φ i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite ((μ i).withDensity (φ i))] (hf : Measurable f)
    (S : Finset δ) (x : ∀ i, X i) : (∫⋯∫⁻_S, f ∂fun i ↦ (μ i).withDensity (φ i)) x =
      (∫⋯∫⁻_S, (fun y ↦ (∏ i ∈ S, φ i (y i)) * f y) ∂μ) x := by
  have h1 : Measure.pi (fun i : S ↦ (μ i).withDensity (φ i)) =
      (Measure.pi fun i : S ↦ μ i).withDensity fun z ↦ ∏ i : S, φ i (z i) :=
    pi_withDensity_eq (fun i : S ↦ hφ i) fun i ↦ x i
  have h2 : Measurable fun z : ∀ i : S, X i ↦ ∏ i : S, φ i (z i) :=
    Finset.measurable_fun_prod _ fun i _ ↦ (hφ i).comp (measurable_pi_apply i)
  have h3 : Measurable fun z : ∀ i : S, X i ↦ f (updateFinset x S z) :=
    hf.comp measurable_updateFinset
  change ∫⁻ z, f (updateFinset x S z) ∂Measure.pi (fun i : S ↦ (μ i).withDensity (φ i)) =
    ∫⁻ z, (∏ i ∈ S, φ i (updateFinset x S z i)) * f (updateFinset x S z)
      ∂Measure.pi fun i : S ↦ μ i
  rw [h1]
  refine (lintegral_withDensity_eq_lintegral_mul _ h2 h3).trans (lintegral_congr fun z ↦ ?_)
  have h4 : ∏ i ∈ S, φ i (updateFinset x S z i) = ∏ i : S, φ i (z i) := by
    rw [← Finset.prod_coe_sort S fun i ↦ φ i (updateFinset x S z i)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [update_on i.2]
  change (∏ i : S, φ i (z i)) * f (updateFinset x S z) = _
  rw [h4]

end Marginal

/-! ## 2. The cells of a tower of one step and the variables of the block step -/

section Cells

variable {N : Fin 4 → ℕ} {L : ℕ → ℕ}

/-- The cell of a fine site of a tower of one step. -/
def siteAt (z : Site4D (side N L 1)) : SiteCell N L 1 := ⟨0, Nat.one_pos, Sum.inl z⟩

/-- The cell of a fine link of a tower of one step. -/
def linkAt (e : Link4D (side N L 1)) : SiteCell N L 1 := ⟨0, Nat.one_pos, Sum.inr e⟩

theorem cell_cases (c : SiteCell N L 1) : (∃ z, c = siteAt z) ∨ ∃ e, c = linkAt e := by
  obtain ⟨j, h, k⟩ := c
  obtain rfl : j = 0 := by omega
  rcases k with z | e
  · exact Or.inl ⟨z, rfl⟩
  · exact Or.inr ⟨e, rfl⟩

/-- The cells of a tower of one step are the fine sites and the fine links. -/
def kindEquiv : SiteCell N L 1 ≃ Site4D (side N L 1) ⊕ Link4D (side N L 1) where
  toFun
    | ⟨0, _, k⟩ => k
    | ⟨_ + 1, h, _⟩ => absurd h (by omega)
  invFun k := ⟨0, Nat.one_pos, k⟩
  left_inv c := by
    rcases cell_cases c with ⟨z, rfl⟩ | ⟨e, rfl⟩ <;> rfl
  right_inv _ := rfl

/-- The places of a cell: the seats of a site, and one place for a link. -/
def Slot : SiteCell N L 1 → Type
  | ⟨_, _, Sum.inl _⟩ => Seat
  | ⟨_, _, Sum.inr _⟩ => Unit

instance fintypeSlot : ∀ c : SiteCell N L 1, Fintype (Slot c)
  | ⟨_, _, Sum.inl _⟩ => inferInstanceAs (Fintype Seat)
  | ⟨_, _, Sum.inr _⟩ => inferInstanceAs (Fintype Unit)

/-- The variable of the block step at a place of a cell: the frame of the coarse site at a seat, or
the link. -/
def slotCell : ∀ c : SiteCell N L 1, Slot c → StepCell (side N L 1) (side N L 0)
  | ⟨0, _, Sum.inl z⟩, o => Sum.inr (coarseAt 0 z o, z)
  | ⟨0, _, Sum.inr e⟩, _ => Sum.inl e
  | ⟨_ + 1, h, _⟩, _ => absurd h (by omega)

/-- On a coarse torus with sides of at least three the coarse sites at the seats of one fine site
are different. -/
theorem coarseAt_injective (hN : ∀ μ, 3 ≤ side N L 0 μ) (z : Site4D (side N L (0 + 1))) :
    Injective (coarseAt 0 z : Seat → Site4D (side N L 0)) := by
  intro o o' h
  funext μ
  have h1 : (blockOf (L 0) z : Site4D (side N L 0)) μ + 1 - ((o μ : ℕ) : ZMod (side N L 0 μ)) =
      (blockOf (L 0) z : Site4D (side N L 0)) μ + 1 - ((o' μ : ℕ) : ZMod (side N L 0 μ)) :=
    congrFun h μ
  have h2 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (sub_right_inj.mp h1)
  rw [Nat.mod_eq_of_lt ((o μ).isLt.trans_le (hN μ)),
    Nat.mod_eq_of_lt ((o' μ).isLt.trans_le (hN μ))] at h2
  exact Fin.ext h2

/-- Every place of a cell has a variable of its own. -/
theorem slotCell_injective (hN : ∀ μ, 3 ≤ side N L 0 μ) :
    Injective fun p : (c : SiteCell N L 1) × Slot c ↦ slotCell p.1 p.2 := by
  rintro ⟨c, k⟩ ⟨c', k'⟩ h
  rcases cell_cases c with ⟨z, rfl⟩ | ⟨e, rfl⟩ <;> rcases cell_cases c' with ⟨z', rfl⟩ | ⟨e', rfl⟩
  · have h1 : (coarseAt 0 z k, z) = (coarseAt 0 z' k', z') := Sum.inr.inj h
    obtain rfl : z = z' := congrArg Prod.snd h1
    have h2 : (k : Seat) = k' := coarseAt_injective hN z (congrArg Prod.fst h1)
    exact congrArg (Sigma.mk (siteAt z)) h2
  · exact (Sum.inr_ne_inl h).elim
  · exact (Sum.inl_ne_inr h).elim
  · obtain rfl : e = e' := Sum.inl.inj h
    exact congrArg (Sigma.mk (linkAt e)) (Subsingleton.elim (α := Unit) k k')

variable {G : Type*}

/-- The values on the seats of a cell from the values at its places. -/
def onSlots : ∀ c : SiteCell N L 1, (Slot c → G) → Seat → G
  | ⟨_, _, Sum.inl _⟩, t => t
  | ⟨_, _, Sum.inr _⟩, t => fun _ ↦ t ()

/-- **THE CELLS OF THE TOWER FROM THE VARIABLES OF THE BLOCK STEP.** -/
def cellsFrom (y : StepCell (side N L 1) (side N L 0) → G) (c : SiteCell N L 1) : Seat → G :=
  onSlots c fun k ↦ y (slotCell c k)

theorem cellsFrom_site (y : StepCell (side N L 1) (side N L 0) → G) (z : Site4D (side N L 1)) :
    cellsFrom y (siteAt z) = fun o ↦ y (Sum.inr (coarseAt 0 z o, z)) := rfl

theorem cellsFrom_link (y : StepCell (side N L 1) (side N L 0) → G) (e : Link4D (side N L 1)) :
    cellsFrom y (linkAt e) = fun _ ↦ y (Sum.inl e) := rfl

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

theorem measurePreserving_onSlots (c : SiteCell N L 1) :
    MeasurePreserving (onSlots (G := G) c) (Measure.pi fun _ ↦ probHaar G) (baseLaw G c) := by
  rcases cell_cases c with ⟨z, rfl⟩ | ⟨e, rfl⟩
  · exact MeasurePreserving.id (seatHaar G)
  · have h1 : MeasurePreserving (fun (u : G) (_ : Seat) ↦ u) (probHaar G) (linkHaar G) :=
      ⟨measurable_onSeats, rfl⟩
    exact h1.comp (measurePreserving_eval (fun _ : Unit ↦ probHaar G) ())

/-- **INDEPENDENT HAAR ELEMENTS FOR THE VARIABLES OF THE BLOCK STEP GIVE THE MEASURE OF THE CELLS OF
THE TOWER**, on a coarse torus with sides of at least three. -/
theorem measurePreserving_cellsFrom [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)]
    (hN : ∀ μ, 3 ≤ side N L 0 μ) :
    MeasurePreserving (cellsFrom : (StepCell (side N L 1) (side N L 0) → G) → _)
      (Measure.pi fun _ ↦ probHaar G) (Measure.pi (baseLaw (N := N) (L := L) (T := 1) G)) := by
  have m1 : MeasurePreserving (fun (y : StepCell (side N L 1) (side N L 0) → G)
      (p : (c : SiteCell N L 1) × Slot c) ↦ y (slotCell p.1 p.2))
        (Measure.pi fun _ ↦ probHaar G) (Measure.pi fun _ ↦ probHaar G) := by
    refine ⟨Measurable.of_eval fun p ↦ measurable_pi_apply (slotCell p.1 p.2), ?_⟩
    have h := Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : StepCell (side N L 1) (side N L 0) ↦ probHaar G) (slotCell_injective hN)
    simp only [Measure.infinitePi_eq_pi] at h
    exact h
  have m2 : MeasurePreserving (MeasurableEquiv.piCurry fun (c : SiteCell N L 1) (_ : Slot c) ↦ G)
      (Measure.pi fun _ ↦ probHaar G)
      (Measure.pi fun c : SiteCell N L 1 ↦ Measure.pi fun _ : Slot c ↦ probHaar G) := by
    refine ⟨MeasurableEquiv.measurable _, ?_⟩
    have h := Measure.infinitePi_map_piCurry fun (c : SiteCell N L 1) (_ : Slot c) ↦ probHaar G
    simp only [Measure.infinitePi_eq_pi] at h
    exact h
  have m3 := measurePreserving_pi
    (fun c : SiteCell N L 1 ↦ Measure.pi fun _ : Slot c ↦ probHaar G) (baseLaw G)
      (f := fun c ↦ onSlots c) measurePreserving_onSlots
  exact m3.comp (m2.comp m1)

end Cells

/-! ## 3. The weight of the tower and the weight of the block step -/

section Weight

variable {N : Fin 4 → ℕ} {L : ℕ → ℕ}

/-- The variables of the block step read off the cells; a frame that no factor reads is one. -/
def stepCells {G : Type*} [One G] (X : SiteCell N L 1 → Seat → G) :
    StepCell (side N L 1) (side N L 0) → G
  | Sum.inl e => X (linkAt e) fun _ ↦ 1
  | Sum.inr p => frames (spread X) 0 p

theorem stepCells_link {G : Type*} [One G] (X : SiteCell N L 1 → Seat → G)
    (e : Link4D (side N L 1)) : stepCells X (Sum.inl e) = X (linkAt e) fun _ ↦ 1 := rfl

theorem stepCells_frame {G : Type*} [One G] (X : SiteCell N L 1 → Seat → G)
    {p : Site4D (side N L 0) × Site4D (side N L (0 + 1))} (hp : Beside (L 0) p.1 p.2) :
    stepCells X (Sum.inr p) =
      X (siteAt p.2) (seat (⟨0, Nat.one_pos, Sum.inl ⟨p, hp⟩⟩ : Cell N L 1)) := by
  have h : 0 < 1 ∧ Beside (L 0) p.1 p.2 := ⟨Nat.one_pos, hp⟩
  change frames (spread X) 0 p = _
  unfold frames
  rw [dite_eq_left h]
  rfl

variable [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)]

/-- **THE DENSITY OF A TOWER OF ONE STEP IS THE WEIGHT OF THE BLOCK STEP**, read at the links and
the frames of the cells. -/
theorem siteDensity_one {α₁ α₂ κ : ℝ} {m a : ℕ → ℝ} (hm : m 0 = α₂ * κ / (2 * (L 0 : ℝ) ^ 2))
    (ha : a 0 = α₁ * κ / 4) (V : Link4D (side N L 0) → SU2Group)
    (X : SiteCell N L 1 → Seat → SU2Group) :
    siteDensity χ κ m a V X = cellWeight α₁ α₂ κ (L 0) V (stepCells X) := by
  have h1 : links V (spread X) 1 = fieldOf (stepCells X) := by
    funext e
    have h : links V (spread X) (0 + 1) e =
        if h : 0 < 1 then spread X (⟨0, h, Sum.inr e⟩ : Cell N L 1) else 1 := rfl
    exact h.trans (dite_eq_left Nat.one_pos)
  have h2 : siteDensity χ κ m a V X = wilsonBoltzmann4D χ κ (links V (spread X) 1) *
      frameDensity χ (cubeLinks (L 0)) (m 0) (a 0) (L 0) (blockWeight (L 0))
        (links V (spread X) 1) (frames (spread X) 0) V := by
    unfold siteDensity towerDensity
    rw [Fin.prod_univ_one]
    rfl
  rw [h2, h1, hm, ha]
  rfl

/-- The weight of the block step reads the links, and the frames of a coarse site only at the fine
sites near it. -/
theorem cellWeight_congr {α₁ α₂ κ : ℝ} {V : Link4D (side N L 0) → SU2Group}
    {y y' : StepCell (side N L 1) (side N L 0) → SU2Group}
    (h1 : ∀ e, y (Sum.inl e) = y' (Sum.inl e))
    (h2 : ∀ p : Site4D (side N L 0) × Site4D (side N L (0 + 1)), Beside (L 0) p.1 p.2 →
      y (Sum.inr p) = y' (Sum.inr p)) :
    cellWeight α₁ α₂ κ (L 0) V y = cellWeight α₁ α₂ κ (L 0) V y' := by
  have e1 : fieldOf y = fieldOf y' := funext h1
  have e2 := frameDensity_congr (j := 0) (s := χ) (m := α₂ * κ / (2 * (L 0 : ℝ) ^ 2))
    (a := α₁ * κ / 4) (U := fieldOf y') (r := framesOf y) (r' := framesOf y') h2 V
  unfold cellWeight stepWeight
  rw [e1]
  exact congrArg _ e2

end Weight

/-! ## 4. A set of cells and its variables -/

section Reading

variable {N : Fin 4 → ℕ} {L : ℕ → ℕ} [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)]

open scoped Classical in
/-- THE VARIABLES OF A SET OF CELLS: the links of the set, the frames at its sites, and all frames
that no factor reads. -/
def stepSet (Z : Finset (SiteCell N L 1)) : Finset (StepCell (side N L 1) (side N L 0)) :=
  Finset.univ.filter (Sum.elim (fun e ↦ linkAt e ∈ Z) fun p ↦
    NearBlock (L 0) p.1 p.2 → siteAt p.2 ∈ Z)

variable {Z : Finset (SiteCell N L 1)}

theorem mem_stepSet_link {e : Link4D (side N L 1)} : Sum.inl e ∈ stepSet Z ↔ linkAt e ∈ Z := by
  classical
  unfold stepSet
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

theorem mem_stepSet_frame {p : Site4D (side N L 0) × Site4D (side N L 1)} :
    Sum.inr p ∈ stepSet Z ↔ (NearBlock (L 0) p.1 p.2 → siteAt p.2 ∈ Z) := by
  classical
  unfold stepSet
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

/-- **THE CELLS AND THE VARIABLES OF THE BLOCK STEP READ THE SAME VALUES.** Let the cells of `Z` be
given by new variables `y` of the block step, and the variables of `Z` by the same `y`. Then the
links and all frames that a factor reads are the same in both. -/
theorem stepCells_update (x : SiteCell N L 1 → Seat → SU2Group)
    (y : StepCell (side N L 1) (side N L 0) → SU2Group) :
    (∀ e, stepCells (updateFinset x Z fun c ↦ cellsFrom y c) (Sum.inl e) =
      updateFinset (stepCells x) (stepSet Z) (fun i ↦ y i) (Sum.inl e)) ∧
    ∀ p : Site4D (side N L 0) × Site4D (side N L (0 + 1)), Beside (L 0) p.1 p.2 →
      stepCells (updateFinset x Z fun c ↦ cellsFrom y c) (Sum.inr p) =
        updateFinset (stepCells x) (stepSet Z) (fun i ↦ y i) (Sum.inr p) := by
  constructor
  · intro e
    by_cases h : linkAt e ∈ Z
    · rw [update_on (mem_stepSet_link.mpr h), stepCells_link, update_on h]
      rfl
    · rw [update_off fun h' ↦ h (mem_stepSet_link.mp h'), stepCells_link, update_off h]
      rfl
  · intro p hp
    by_cases h : siteAt p.2 ∈ Z
    · rw [update_on (mem_stepSet_frame.mpr fun _ ↦ h), stepCells_frame _ hp, update_on h]
      change y (Sum.inr (coarseAt 0 p.2
        (seat (⟨0, Nat.one_pos, Sum.inl ⟨p, hp⟩⟩ : Cell N L 1)), p.2)) = y (Sum.inr p)
      rw [coarseAt_seat Nat.one_pos ⟨p, hp⟩]
    · rw [update_off fun h' ↦ h (mem_stepSet_frame.mp h' hp), stepCells_frame _ hp,
        stepCells_frame _ hp, update_off h]

omit [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] in
/-- The own frame of a fine site stands on the middle seat of its cell. -/
theorem coarseAt_mid (z : Site4D (side N L (0 + 1))) :
    (coarseAt 0 z fun _ ↦ 1) = (coarseOf (L 0) z : Site4D (side N L 0)) := by
  funext μ
  have h : (((1 : Fin 3) : ℕ) : ZMod (side N L 0 μ)) = 1 := Nat.cast_one
  change (coarseOf (L 0) z : Site4D (side N L 0)) μ + 1 -
    (((1 : Fin 3) : ℕ) : ZMod (side N L 0 μ)) = _
  rw [h, add_sub_cancel_right]

omit [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] in
theorem cellsFrom_mid (y : StepCell (side N L 1) (side N L 0) → SU2Group)
    (z : Site4D (side N L 1)) :
    cellsFrom y (siteAt z) (fun _ ↦ 1) = ownFrame (L 0) y z :=
  congrArg (fun o : Site4D (side N L 0) ↦ y (Sum.inr (o, z))) (coarseAt_mid z)

/-- A product over cells whose factors at links are one is a product over sites. -/
theorem prod_cells {q : SiteCell N L 1 → ℝ≥0∞} (hq : ∀ e, q (linkAt e) = 1) :
    ∏ c ∈ Z, q c = ∏ z with siteAt z ∈ Z, q (siteAt z) := by
  classical
  have hi : Injective (siteAt : Site4D (side N L 1) → SiteCell N L 1) := fun z z' h ↦
    Sum.inl.inj (kindEquiv.symm.injective h)
  have hs : Set.InjOn (siteAt : Site4D (side N L 1) → SiteCell N L 1)
      (Finset.univ.filter fun z ↦ siteAt z ∈ Z : Finset (Site4D (side N L 1))) := hi.injOn
  refine (Finset.prod_subset (fun c hc ↦ ?_) fun c hc hc' ↦ ?_).symm.trans (Finset.prod_image hs)
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
    exact (Finset.mem_filter.mp hz).2
  · rcases cell_cases c with ⟨z, rfl⟩ | ⟨e, rfl⟩
    · exact absurd (Finset.mem_image_of_mem siteAt
        (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hc⟩)) hc'
    · exact hq e

end Reading

/-! ## 5. The weights of the turns and the pulls of the own frames -/

section Pulls

variable {N : Fin 4 → ℕ} {L : ℕ → ℕ} [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)]
  {ψ : (j : ℕ) → Site4D (side N L (j + 1)) → (Seat → SU2Group) → ℝ≥0∞} {R₀ : ℝ≥0∞} {κ : ℝ}

/-- The pull is positive and finite. -/
theorem pull_ne (b : ℝ) (u : SU2Group) : pull b u ≠ 0 ∧ pull b u ≠ ∞ :=
  ⟨(ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne', ENNReal.ofReal_ne_top⟩

/-- **THE WEIGHTS OF THE TURNS ARE THE PULLS OF THE OWN FRAMES**, up to two numbers that the new
variables do not change: a power of `R₀`, and the pulls at the sites off the set. -/
theorem prod_turnFactor (hR : ∀ z t, ψ 0 z t = R₀ * pull κ (t fun _ ↦ 1))
    (Z : Finset (SiteCell N L 1)) (x : SiteCell N L 1 → Seat → SU2Group)
    (y : StepCell (side N L 1) (side N L 0) → SU2Group) :
    (∏ z with ¬ siteAt z ∈ Z, pull κ (ownFrame (L 0) (stepCells x) z)) *
        ∏ c ∈ Z, turnFactor ψ c (updateFinset x Z (fun c ↦ cellsFrom y c) c) =
      (∏ z : Site4D (side N L 1) with siteAt z ∈ Z, R₀) *
        held (L 0) κ Finset.univ (updateFinset (stepCells x) (stepSet Z) fun i ↦ y i) := by
  classical
  have e1 : ∏ c ∈ Z, turnFactor ψ c (updateFinset x Z (fun c ↦ cellsFrom y c) c) =
      (∏ z : Site4D (side N L 1) with siteAt z ∈ Z, R₀) *
        ∏ z with siteAt z ∈ Z, pull κ (ownFrame (L 0) y z) := by
    have h1 : ∏ c ∈ Z, turnFactor ψ c (updateFinset x Z (fun c ↦ cellsFrom y c) c) =
        ∏ c ∈ Z, turnFactor ψ c (cellsFrom y c) :=
      Finset.prod_congr rfl fun c hc ↦ congrArg (turnFactor ψ c) (update_on hc)
    have h2 := prod_cells (Z := Z) (q := fun c ↦ turnFactor ψ c (cellsFrom y c)) fun _ ↦ rfl
    have h3 : ∀ z : Site4D (side N L 1), turnFactor ψ (siteAt z) (cellsFrom y (siteAt z)) =
        R₀ * pull κ (ownFrame (L 0) y z) := fun z ↦
      (hR z _).trans (congrArg (fun u ↦ R₀ * pull κ u) (cellsFrom_mid y z))
    rw [h1, h2, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun z _ ↦ h3 z
  have e2 : held (L 0) κ Finset.univ (updateFinset (stepCells x) (stepSet Z) fun i ↦ y i) =
      (∏ z with siteAt z ∈ Z, pull κ (ownFrame (L 0) y z)) *
        ∏ z with ¬ siteAt z ∈ Z, pull κ (ownFrame (L 0) (stepCells x) z) := by
    unfold held
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ fun z ↦ siteAt z ∈ Z]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun z hz ↦ ?_)
      (Finset.prod_congr rfl fun z hz ↦ ?_)
    · exact congrArg (pull κ)
        (update_on (mem_stepSet_frame.mpr fun _ ↦ (Finset.mem_filter.mp hz).2))
    · refine congrArg (pull κ) (update_off fun h ↦ (Finset.mem_filter.mp hz).2 ?_)
      exact mem_stepSet_frame.mp h (beside_self (L 0) z)
  rw [e1, e2]
  ring

end Pulls

/-! ## 6. A chance for the block step is one for the cells of the tower -/

section Chance

variable {N : Fin 4 → ℕ} {L : ℕ → ℕ} [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)]
  {ψ : (j : ℕ) → Site4D (side N L (j + 1)) → (Seat → SU2Group) → ℝ≥0∞} {R₀ : ℝ≥0∞}

/-- A marginal over cells with weights for the turns, as an integral over independent Haar elements
for the variables of the block step. -/
theorem lmarginal_cellLaw (hψ : ∀ j z, TurnWeight (ψ j z)) (hN : ∀ μ, 3 ≤ side N L 0 μ)
    {F : (SiteCell N L 1 → Seat → SU2Group) → ℝ≥0∞} (hF : Measurable F)
    (Z : Finset (SiteCell N L 1)) (x : SiteCell N L 1 → Seat → SU2Group) :
    (∫⋯∫⁻_Z, F ∂cellLaw ψ) x =
      ∫⁻ y : StepCell (side N L 1) (side N L 0) → SU2Group,
        (∏ c ∈ Z, turnFactor ψ c (updateFinset x Z (fun c ↦ cellsFrom y c) c)) *
          F (updateFinset x Z fun c ↦ cellsFrom y c) ∂Measure.pi fun _ ↦ probHaar SU2Group := by
  have hp : ∀ c : SiteCell N L 1, IsProbabilityMeasure (cellLaw ψ c) :=
    isProbabilityMeasure_cellLaw hψ
  have hs : ∀ c : SiteCell N L 1, SigmaFinite ((baseLaw SU2Group c).withDensity
      (turnFactor ψ c)) := fun c ↦ inferInstanceAs (SigmaFinite (cellLaw ψ c))
  have hG : Measurable fun X : SiteCell N L 1 → Seat → SU2Group ↦
      (∏ c ∈ Z, turnFactor ψ c (X c)) * F X :=
    (Finset.measurable_fun_prod Z fun c _ ↦
      (measurable_cellWeight hψ c).comp (measurable_pi_apply c)).mul hF
  have e1 := lmarginal_withDensity (μ := baseLaw (N := N) (L := L) (T := 1) SU2Group)
    (φ := turnFactor ψ) (measurable_cellWeight hψ) hF Z x
  have e2 := lmarginal_eq_lintegral (μ := baseLaw (N := N) (L := L) (T := 1) SU2Group) hG Z x
  have hG2 : Measurable fun Y : SiteCell N L 1 → Seat → SU2Group ↦
      (∏ c ∈ Z, turnFactor ψ c (updateFinset x Z (fun c ↦ Y c) c)) *
        F (updateFinset x Z fun c ↦ Y c) :=
    hG.comp (measurable_updateFinset.comp (Finset.measurable_restrict Z))
  exact (e1.trans e2).trans ((measurePreserving_cellsFrom hN).lintegral_comp hG2).symm

/-- **A CHANCE FOR THE BLOCK STEP IS ONE FOR THE CELLS OF THE TOWER.** The weights of the turns are
a number times the pull of the own frame. Whenever new variables put the cells of `Z` in the event
`E`, they put the variables of `Z` in the event `E'`. If `E'` has at the outside of the variables
of `Z` a mass of at most `q` times the mass of all, for the weight of the block step with the pulls
of all own frames, then `E` has at the outside of `Z` a mass of at most `q` times the mass of all,
for the weight of the tower and the measures of the cells. -/
theorem chance_on_cells {α₁ α₂ κ : ℝ} {m a : ℕ → ℝ} (hm : m 0 = α₂ * κ / (2 * (L 0 : ℝ) ^ 2))
    (ha : a 0 = α₁ * κ / 4) (hψ : ∀ j z, TurnWeight (ψ j z)) (h1 : R₀ ≠ ∞)
    (hR : ∀ z t, ψ 0 z t = R₀ * pull κ (t fun _ ↦ 1)) (hN : ∀ μ, 3 ≤ side N L 0 μ)
    (V : Link4D (side N L 0) → SU2Group) (Z : Finset (SiteCell N L 1))
    (x : SiteCell N L 1 → Seat → SU2Group) {E : Set (SiteCell N L 1 → Seat → SU2Group)}
    (hE : MeasurableSet E) {E' : Set (StepCell (side N L 1) (side N L 0) → SU2Group)}
    (hEE : ∀ y : StepCell (side N L 1) (side N L 0) → SU2Group,
      (updateFinset x Z fun c ↦ cellsFrom y c) ∈ E →
        (updateFinset (stepCells x) (stepSet Z) fun i ↦ y i) ∈ E') (hE' : MeasurableSet E')
    {q : ℝ≥0∞}
    (h : (∫⋯∫⁻_stepSet Z, E'.indicator (fun y ↦ ENNReal.ofReal (cellWeight α₁ α₂ κ (L 0) V y) *
        held (L 0) κ Finset.univ y) ∂fun _ ↦ probHaar SU2Group) (stepCells x) ≤
      q * (∫⋯∫⁻_stepSet Z, (fun y ↦ ENNReal.ofReal (cellWeight α₁ α₂ κ (L 0) V y) *
        held (L 0) κ Finset.univ y) ∂fun _ ↦ probHaar SU2Group) (stepCells x)) :
    (∫⋯∫⁻_Z, E.indicator (siteWeight χ κ m a V) ∂cellLaw ψ) x ≤
      q * (∫⋯∫⁻_Z, siteWeight χ κ m a V ∂cellLaw ψ) x := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : (StepCell (side N L 1) (side N L 0) → SU2Group) → ℝ≥0∞, F = fun y ↦
      ENNReal.ofReal (cellWeight α₁ α₂ κ (L 0) V y) * held (L 0) κ Finset.univ y := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0∞, A = ∏ z : Site4D (side N L 1) with siteAt z ∈ Z, R₀ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ≥0∞, B = ∏ z with ¬ siteAt z ∈ Z,
      pull κ (ownFrame (L 0) (stepCells x) z) := ⟨_, rfl⟩
  have B0 : B ≠ 0 := by
    rw [hB]
    exact Finset.prod_ne_zero_iff.mpr fun z _ ↦ (pull_ne κ _).1
  have B1 : B ≠ ∞ := by
    rw [hB]
    exact ENNReal.prod_ne_top fun z _ ↦ (pull_ne κ _).2
  have A1 : A ≠ ∞ := by
    rw [hA]
    exact ENNReal.prod_ne_top fun _ _ ↦ h1
  have mF : Measurable F := by
    rw [hF]
    exact (continuous_stepWeight α₁ α₂ κ (L 0) V).measurable.ennreal_ofReal.mul
      (measurable_held κ Finset.univ)
  have mW : Measurable (siteWeight χ κ m a V : (SiteCell N L 1 → Seat → SU2Group) → ℝ≥0∞) :=
    have h2 := continuous_siteDensity (N := N) (L := L) (T := 1)
      (continuous_charPlaq SU2Group su2FundRep) κ m a V
    h2.measurable.ennreal_ofReal
  -- the two integrands
  have key : ∀ y : StepCell (side N L 1) (side N L 0) → SU2Group,
      B * ((∏ c ∈ Z, turnFactor ψ c (updateFinset x Z (fun c ↦ cellsFrom y c) c)) *
        siteWeight χ κ m a V (updateFinset x Z fun c ↦ cellsFrom y c)) =
          A * F (updateFinset (stepCells x) (stepSet Z) fun i ↦ y i) := by
    intro y
    obtain ⟨r1, r2⟩ := stepCells_update (Z := Z) x y
    have w1 : siteWeight χ κ m a V (updateFinset x Z fun c ↦ cellsFrom y c) =
        ENNReal.ofReal (cellWeight α₁ α₂ κ (L 0) V
          (updateFinset (stepCells x) (stepSet Z) fun i ↦ y i)) :=
      congrArg ENNReal.ofReal ((siteDensity_one hm ha V _).trans (cellWeight_congr r1 r2))
    have w2 := prod_turnFactor hR Z x y
    rw [← hA, ← hB] at w2
    rw [w1, ← mul_assoc, w2, hF]
    ring
  rw [← hF] at h
  rw [lmarginal_eq_lintegral (mF.indicator hE') _ _, lmarginal_eq_lintegral mF _ _] at h
  rw [lmarginal_cellLaw hψ hN (mW.indicator hE) Z x, lmarginal_cellLaw hψ hN mW Z x]
  refine (ENNReal.mul_le_mul_iff_right B0 B1).mp ?_
  calc B * ∫⁻ y : StepCell (side N L 1) (side N L 0) → SU2Group,
        (∏ c ∈ Z, turnFactor ψ c (updateFinset x Z (fun c ↦ cellsFrom y c) c)) *
        E.indicator (siteWeight χ κ m a V) (updateFinset x Z fun c ↦ cellsFrom y c)
          ∂Measure.pi (fun _ ↦ probHaar SU2Group) =
      ∫⁻ y : StepCell (side N L 1) (side N L 0) → SU2Group,
        B * ((∏ c ∈ Z, turnFactor ψ c (updateFinset x Z (fun c ↦ cellsFrom y c) c)) *
        E.indicator (siteWeight χ κ m a V) (updateFinset x Z fun c ↦ cellsFrom y c))
          ∂Measure.pi (fun _ ↦ probHaar SU2Group) := (lintegral_const_mul' _ _ B1).symm
    _ ≤ ∫⁻ y : StepCell (side N L 1) (side N L 0) → SU2Group,
          A * E'.indicator F (updateFinset (stepCells x) (stepSet Z) fun i ↦ y i)
          ∂Measure.pi (fun _ ↦ probHaar SU2Group) := by
        refine lintegral_mono fun y ↦ ?_
        by_cases hy : (updateFinset x Z fun c ↦ cellsFrom y c) ∈ E
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hEE y hy)]
          exact (key y).le
        · rw [Set.indicator_of_notMem hy, mul_zero, mul_zero]
          exact zero_le
    _ = A * ∫⁻ y : StepCell (side N L 1) (side N L 0) → SU2Group,
          E'.indicator F (updateFinset (stepCells x) (stepSet Z) fun i ↦ y i)
          ∂Measure.pi (fun _ ↦ probHaar SU2Group) := lintegral_const_mul' _ _ A1
    _ ≤ A * (q * ∫⁻ y : StepCell (side N L 1) (side N L 0) → SU2Group,
          F (updateFinset (stepCells x) (stepSet Z) fun i ↦ y i)
          ∂Measure.pi (fun _ ↦ probHaar SU2Group)) := mul_le_mul' le_rfl h
    _ = q * ∫⁻ y : StepCell (side N L 1) (side N L 0) → SU2Group,
          A * F (updateFinset (stepCells x) (stepSet Z) fun i ↦ y i)
          ∂Measure.pi (fun _ ↦ probHaar SU2Group) := by
        rw [lintegral_const_mul' _ _ A1]
        ring
    _ = q * ∫⁻ y : StepCell (side N L 1) (side N L 0) → SU2Group,
        B * ((∏ c ∈ Z, turnFactor ψ c (updateFinset x Z (fun c ↦ cellsFrom y c) c)) *
        siteWeight χ κ m a V (updateFinset x Z fun c ↦ cellsFrom y c))
          ∂Measure.pi (fun _ ↦ probHaar SU2Group) := by
        rw [lintegral_congr key]
    _ = B * (q * ∫⁻ y : StepCell (side N L 1) (side N L 0) → SU2Group,
        (∏ c ∈ Z, turnFactor ψ c (updateFinset x Z (fun c ↦ cellsFrom y c) c)) *
        siteWeight χ κ m a V (updateFinset x Z fun c ↦ cellsFrom y c)
          ∂Measure.pi (fun _ ↦ probHaar SU2Group)) := by
        rw [lintegral_const_mul' _ _ B1]
        ring

end Chance

end

end Aperanton.AChanceForABlockStepIsOneForTheCellsOfATowerOfOneStep4D
