/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.ExchangeOnTheLawOfATowerWithOneCellForTheFramesOfASite4D
import Aperanton.TheEffectiveWeightOfATowerWithASideForEachStepSplitsAcrossACleanLayer4D
import Aperanton.CleanBallInChartsAndTheSecondInputOfTheExchangeFromFourValues4D

/-!
# The effective weight of a tower over cells with a weight for the turns of every site

Namespace `Aperanton.TowerWithWeightsForTheTurnsOfItsSites4D`.

## What it binds

The tower of block steps over Wilson's weight with random frames, a side and two sharpnesses for
each step (root 3002), with its links and frames held by the cells of root 3087: one cell for all
frames of a fine site, on 81 seats, and one cell for each link. The function `s` on the compact
group is continuous and a class function. `effWeight` is the effective weight of the coarsest field
`V`: the integral of the density of the tower over all finer links and all frames with Haar measure
(root 3086). A WEIGHT FOR THE TURNS of a site (`TurnWeight`) is a measurable function `ψ` of its 81
seats whose mean over all turns of the seats from the left is one: `∫ ψ (g t) dg = 1` for every `t`.
`cellLaw ψ` is Haar measure on the seats of a site with the density `ψ`, and one Haar element for a
link.

## What it proves

1. DENSITIES IN A TRIANGULAR ORDER (`lintegral_triangular`). If every coordinate of a product of
   probability spaces has a factor that reads the own coordinate and those of a smaller rank, with
   the integral one over the own coordinate, the integral of the product of the factors is one.
2. THE DENSITY OF THE TOWER STAYS WHEN IT IS TURNED (`turn`, `towerDensity_turn`) by any functions
   `g j` of the sites of its lattices with `g 0 = 1`: a link and a frame are turned at the fine site
   by `g (j + 1)`, a frame at its coarse site by `g j`.
3. THE WEIGHTS OF ALL TURNED CELLS HAVE THE MEAN ONE (`lintegral_weights`) over the elements that
   turn the sites, at every value of the cells.
4. THE INTEGRAL WITH THE WEIGHTS (`lintegral_cellLaw`, `integral_cellLaw`). For every function of
   the links and frames that stays when the tower is turned, the integral with Haar measure is the
   integral over INDEPENDENT cells with the measures `cellLaw ψ`, which are probability measures
   (`isProbabilityMeasure_cellLaw`).
5. THE EFFECTIVE WEIGHT AND THE MEANS (`integral_siteDensity_cellLaw`, `siteMean_cellLaw`): the
   effective weight of every coarsest field is the integral of the density over these cells,
   whatever the weights, and a function that is not negative and stays when the tower is turned has
   the same mean.
6. WEIGHTS EXIST IN ABUNDANCE (`turnWeight_quotient`, `turnWeight_seatExp`): every continuous
   positive function `f` of the seats gives the weight `f t / ∫ f (g t) dg`, for instance the
   exponential of a sum of `s` over the seats, which pulls a weighted sum of the frames of a site to
   the unit.

## The use

The two inputs of the exchange of root 3087 are asked of the law of the cells in one ball. Haar
measure on the frames of a site does not see a common turn of them, so no box is likely under it. A
weight for the turns fixes them softly: the measure of a site keeps a density on all of its 81
seats, so its charts are products of charts of the group, and the weight adds one explicit term to
the potential, of the second order in the weighted sum of the frames.

## The proof

For fixed elements at the sites the turn of all cells keeps their measure without the weights and
the function, and it moves the weights. The mean over the elements is taken from the finest step to
the coarsest: the element of a site enters the weight of its own cell from the left, and otherwise
only cells of finer steps, from the right. The seats of different frame values are different
(`holder_seat_injective`), so reading them off the cells gives Haar measure on all links and frames.

## The row

Root 3087 holds the exchange for any probability measures on the cells, root 3086 the effective
weight. The invariance of one step under a change of gauge is `linkLaw_gauge` and
`frameEnergy_gauge` of the library.

## The constants at the values the hypotheses force

The statements are equalities; there is no constant.

## The controls

`ψ = 1`: Haar measure on all seats, and the identity is the reading of the cells. The forged claim
leaves out that the function stays when the tower is turned: the value of one frame has another law
under the weight, and the kernel refuses the claim.

## The field it works towards

The class of every level of a ladder of block steps: the inputs of the exchange read where the
energy of a step is strictly convex.

## The names it supplies

`lintegral_triangular`; `measurePreserving_read`; `blockOf_along`; `turn`; `links_turn`;
`frames_turn`; `frameDensity_congr`; `frameDensity_gauge`; `towerDensity_turn`; `coarseAt`;
`coarseAt_seat`; `holder_seat_injective`; `siteTurn`; `siteTurn_succ`; `siteTurn_congr`;
`leftTurn`; `rightTurn`; `turnCells`; `spread_turnCells`; `seatHaar`;
`isProbabilityMeasure_seatHaar`; `linkHaar`; `measurable_onSeats`;
`isProbabilityMeasure_linkHaar`; `baseLaw`; `isProbabilityMeasure_baseLaw`; `measurable_siteTurn`;
`measurable_turns`; `measurePreserving_seats`; `measurePreserving_onSeats`;
`measurePreserving_turnCells`; `lintegral_baseLaw`; `TurnWeight`; `cellWeight`; `cellLaw`;
`measurable_cellWeight`; `lintegral_turnWeight`; `isProbabilityMeasure_cellLaw`;
`lintegral_weights`; `lintegral_cellLaw`; `integral_cellLaw`; `integral_siteDensity_cellLaw`;
`siteMean_cellLaw`; `turnQuotient`; `turnWeight_quotient`; `seatExp`; `turnWeight_seatExp`.

## The domain of the statements

Every compact group with a countable base, every continuous class function `s`, every real `β` and
all real numbers `m j`, `a j`; every four sides `N μ ≥ 1`; every number `T` of steps; all sides
`L j ≥ 1`; every family of weights; every coarsest field `V`.
-/

set_option autoImplicit false

namespace Aperanton.TowerWithWeightsForTheTurnsOfItsSites4D

open MeasureTheory
open scoped ENNReal NNReal
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (along)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
open Aperanton.LinksAndFramesOfATowerAsCells4D (blockOf Beside beside_self)
open Aperanton.TowerWithASideForEachStep4D
open Aperanton.ExchangeOnTheLawOfATowerWithASideForEachStep4D
open Aperanton.OneCellForTheFramesOfASite4D
open Aperanton.EffectiveWeightOfATowerWithASideForEachStep4D (effWeight)
open Aperanton.CleanBallInCharts4D (pi_withDensity_eq)

noncomputable section

/-! ## 1. Densities in a triangular order, and coordinates that are read -/

section Products

open Function

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]

/-- DENSITIES IN A TRIANGULAR ORDER. Every coordinate has a factor that reads the own coordinate
and the coordinates of a smaller rank; its integral over the own coordinate is one, whatever the
others are. Then the integral of the product of the factors is one. -/
theorem lintegral_triangular (rk : ι → ℕ) {φ : ∀ i, (∀ k, X k) → X i → ℝ≥0∞}
    (hφ : ∀ i, Measurable fun q : (∀ k, X k) × X i ↦ φ i q.1 q.2)
    (hr : ∀ i, ∀ x x' : ∀ k, X k, (∀ k, rk k < rk i → x k = x' k) → φ i x = φ i x')
    (h1 : ∀ i x, ∫⁻ u, φ i x u ∂μ i = 1) (s : Finset ι) :
    ∫⁻ x, ∏ i ∈ s, φ i x (x i) ∂Measure.pi μ = 1 := by
  classical
  have hm : ∀ t : Finset ι, Measurable fun x : ∀ k, X k ↦ ∏ i ∈ t, φ i x (x i) := fun t ↦
    Finset.measurable_fun_prod t fun i _ ↦
      (hφ i).comp (measurable_id.prodMk (measurable_pi_apply i))
  induction s using Finset.induction_on_max_value rk with
  | empty =>
    have e : ∀ x : ∀ k, X k, ∏ i ∈ (∅ : Finset ι), φ i x (x i) = 1 := fun x ↦ Finset.prod_empty
    rw [lintegral_congr e, lintegral_one, measure_univ]
  | insert a s ha hmax ih =>
    refine (lintegral_eq_of_lmarginal_eq {a} (hm _) (hm s) ?_).trans ih
    rw [lmarginal_singleton, lmarginal_singleton]
    funext x
    have h2 : ∀ u : X a, ∏ i ∈ s, φ i (update x a u) (update x a u i) = ∏ i ∈ s, φ i x (x i) :=
      fun u ↦ Finset.prod_congr rfl fun i hi ↦ by
        have h3 : i ≠ a := fun h ↦ ha (h ▸ hi)
        have h4 : φ i (update x a u) = φ i x := hr i _ _ fun k hk ↦ by
          have h5 : k ≠ a := by
            rintro rfl
            exact absurd hk (not_lt.2 (hmax i hi))
          exact update_of_ne h5 _ _
        rw [h4, update_of_ne h3]
    have h5 : ∀ u : X a, ∏ i ∈ insert a s, φ i (update x a u) (update x a u i) =
        (∏ i ∈ s, φ i x (x i)) * φ a x u := fun u ↦ by
      have h6 : φ a (update x a u) = φ a x := hr a _ _ fun k hk ↦ by
        have h7 : k ≠ a := by
          rintro rfl
          exact absurd hk (lt_irrefl _)
        exact update_of_ne h7 _ _
      rw [Finset.prod_insert ha, h2 u, h6, update_self, mul_comm]
    have h8 : Measurable fun u : X a ↦ φ a x u :=
      (hφ a).comp (measurable_const.prodMk measurable_id)
    change ∫⁻ u, ∏ i ∈ insert a s, φ i (update x a u) (update x a u i) ∂μ a =
      ∫⁻ u, ∏ i ∈ s, φ i (update x a u) (update x a u i) ∂μ a
    rw [lintegral_congr h5, lintegral_congr h2, lintegral_const_mul _ h8, h1, mul_one,
      lintegral_const, measure_univ, mul_one]

/-- READING SOME COORDINATES: values that are read at different places of a product of copies of
one probability space are independent, with its measure. -/
theorem measurePreserving_read {κ Y : Type*} [Fintype κ] [MeasurableSpace Y] {ν : Measure Y}
    [IsProbabilityMeasure ν] {ι' O : Type*} [Fintype ι'] [Fintype O] {d : κ → ι'} {o : κ → O}
    (hdo : Function.Injective fun k ↦ (d k, o k)) :
    MeasurePreserving (fun (x : ι' → O → Y) k ↦ x (d k) (o k))
      (Measure.pi fun _ ↦ Measure.pi fun _ ↦ ν) (Measure.pi fun _ ↦ ν) := by
  classical
  have hm : Measurable fun (x : ι' → O → Y) k ↦ x (d k) (o k) := by
    refine Measurable.of_eval fun k ↦ ?_
    have h : Measurable fun x : ι' → O → Y ↦ x (d k) := measurable_pi_apply (d k)
    exact (measurable_pi_apply (o k)).comp h
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  obtain ⟨t, ht⟩ : ∃ t : ι' → O → Set Y, ∀ i q, t i q =
      if h : ∃ k, (d k, o k) = (i, q) then s h.choose else Set.univ := ⟨_, fun _ _ ↦ rfl⟩
  have ht1 : ∀ k, t (d k) (o k) = s k := fun k ↦ by
    have h : ∃ k', (d k', o k') = (d k, o k) := ⟨k, rfl⟩
    have h2 : h.choose = k := hdo h.choose_spec
    rw [ht, dite_eq_left h, h2]
  have ht2 : ∀ p : ι' × O, p ∉ Set.range (fun k ↦ (d k, o k)) → t p.1 p.2 = Set.univ :=
    fun p hp ↦ by
      rw [ht]
      exact dite_eq_right fun ⟨k, hk⟩ ↦ hp ⟨k, hk⟩
  have htm : ∀ i q, MeasurableSet (t i q) := fun i q ↦ by
    by_cases h : ∃ k, (d k, o k) = (i, q)
    · obtain ⟨k, hk⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
      rw [ht1]
      exact hs k
    · rw [ht2 (i, q) fun ⟨k, hk⟩ ↦ h ⟨k, hk⟩]
      exact MeasurableSet.univ
  have e : (fun (x : ι' → O → Y) k ↦ x (d k) (o k)) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i ↦ Set.univ.pi fun q ↦ t i q := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h i q
      by_cases h' : ∃ k, (d k, o k) = (i, q)
      · obtain ⟨k, hk⟩ := h'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
        rw [ht1]
        exact h k
      · rw [ht2 (i, q) fun ⟨k, hk⟩ ↦ h' ⟨k, hk⟩]
        exact Set.mem_univ _
    · intro h k
      rw [← ht1 k]
      exact h (d k) (o k)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), e, Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [← Fintype.prod_prod_type fun p : ι' × O ↦ ν (t p.1 p.2)]
  exact (Fintype.prod_of_injective (fun k ↦ (d k, o k)) hdo (fun k ↦ ν (s k))
    (fun p : ι' × O ↦ ν (t p.1 p.2)) (fun p hp ↦ by rw [ht2 p hp, measure_univ])
    fun k ↦ by rw [ht1]).symm

end Products

/-! ## 2. A change of gauge on every lattice of the tower -/

section Turn

variable {N : Fin 4 → ℕ} {L : ℕ → ℕ} {T j : ℕ} [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)]

/-- The line of `L j` fine links from a site ends in the next block along its axis. -/
theorem blockOf_along (z : Site4D (side N L (j + 1))) (ν : Fin 4) :
    (blockOf (L j) (along z ν (L j)) : Site4D (side N L j)) = shiftSite4D (blockOf (L j) z) ν := by
  have hL : (L j : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  funext μ
  unfold shiftSite4D
  by_cases hμ : μ = ν
  · subst hμ
    rw [Function.update_self]
    have h1 : along z μ (L j) μ = z μ + ((L j : ℕ) : ZMod (side N L (j + 1) μ)) := by
      unfold along
      rw [Pi.add_apply, Pi.single_eq_same]
    have h3 : ((((z μ).val : ℤ) + (L j : ℤ) : ℤ) : ZMod (side N L (j + 1) μ)) =
        (((along z μ (L j) μ).val : ℤ) : ZMod (side N L (j + 1) μ)) := by
      rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h1]
    obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h3
    have hs : ((side N L (j + 1) μ : ℕ) : ℤ) = (L j : ℤ) * ((side N L j μ : ℕ) : ℤ) := by
      rw [side_succ, Nat.cast_mul]
    have h5 : ((along z μ (L j) μ).val : ℤ) = ((z μ).val : ℤ) +
        (L j : ℤ) * (1 + ((side N L j μ : ℕ) : ℤ) * q) := by
      linear_combination hq + q * hs
    have h6 : (((along z μ (L j) μ).val / L j : ℕ) : ℤ) =
        (((z μ).val / L j : ℕ) : ℤ) + (1 + ((side N L j μ : ℕ) : ℤ) * q) := by
      rw [Int.natCast_div, h5, Int.add_mul_ediv_left _ _ hL, Int.natCast_div]
    have h7 : ((((along z μ (L j) μ).val / L j : ℕ) : ℤ) : ZMod (side N L j μ)) =
        (((((z μ).val / L j : ℕ) : ℤ) + (1 + ((side N L j μ : ℕ) : ℤ) * q) : ℤ) :
          ZMod (side N L j μ)) := congrArg _ h6
    rw [Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      Int.cast_natCast, Int.cast_one, ZMod.natCast_self, zero_mul, add_zero] at h7
    exact h7
  · rw [Function.update_of_ne hμ]
    have h1 : along z ν (L j) μ = z μ := by
      unfold along
      rw [Pi.add_apply, Pi.single_eq_of_ne hμ, add_zero]
    change (((along z ν (L j) μ).val / L j : ℕ) : ZMod (side N L j μ)) =
      (((z μ).val / L j : ℕ) : ZMod (side N L j μ))
    rw [h1]

variable {G : Type*} [Group G]

/-- THE TURN OF THE TOWER by one function `g j` for the sites of every lattice: a link and a frame
of the step `j` are turned at the fine site by `g (j + 1)`, a frame at its coarse site by `g j`. -/
def turn (g : (j : ℕ) → Site4D (side N L j) → G) (x : Cell N L T → G) : Cell N L T → G
  | ⟨j, h, Sum.inl p⟩ => g (j + 1) p.1.2 * x ⟨j, h, Sum.inl p⟩ * (g j p.1.1)⁻¹
  | ⟨j, h, Sum.inr e⟩ =>
    g (j + 1) e.1 * x ⟨j, h, Sum.inr e⟩ * (g (j + 1) (shiftSite4D e.1 e.2))⁻¹

omit [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] in
/-- The links of every lattice are turned by the change of gauge of their sites; the coarsest
field stays when its sites are not turned. -/
theorem links_turn (g : (j : ℕ) → Site4D (side N L j) → G) (h0 : g 0 = 1)
    (V : Link4D (side N L 0) → G) (x : Cell N L T → G) (hj : j ≤ T) :
    links V (turn g x) j = gaugeTransform4D (g j) (links V x j) := by
  cases j with
  | zero =>
    rw [h0, gaugeTransform4D_one]
    rfl
  | succ j =>
    have hj' : j < T := hj
    funext e
    change (if h : j < T then turn g x ⟨j, h, Sum.inr e⟩ else 1) = g (j + 1) e.1 *
      (if h : j < T then x ⟨j, h, Sum.inr e⟩ else 1) * (g (j + 1) (shiftSite4D e.1 e.2))⁻¹
    rw [dite_eq_left hj', dite_eq_left hj']
    rfl

omit [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] in
theorem frames_turn (g : (j : ℕ) → Site4D (side N L j) → G) (x : Cell N L T → G) (hj : j < T)
    {p : Site4D (side N L j) × Site4D (side N L (j + 1))} (hp : Beside (L j) p.1 p.2) :
    frames (turn g x) j p = g (j + 1) p.2 * frames x j p * (g j p.1)⁻¹ := by
  unfold frames
  rw [dite_eq_left ⟨hj, hp⟩, dite_eq_left ⟨hj, hp⟩]
  rfl

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G]

/-- The density of one step reads the frames of a coarse site only at the fine sites beside it. -/
theorem frameDensity_congr {s : G → ℝ} {m a : ℝ} {U : Link4D (side N L (j + 1)) → G}
    {r r' : Site4D (side N L j) × Site4D (side N L (j + 1)) → G}
    (h : ∀ p : Site4D (side N L j) × Site4D (side N L (j + 1)),
      Beside (L j) p.1 p.2 → r p = r' p) (V : Link4D (side N L j) → G) :
    frameDensity s (cubeLinks (L j)) m a (L j) (blockWeight (L j)) U r V =
      frameDensity s (cubeLinks (L j)) m a (L j) (blockWeight (L j)) U r' V := by
  have h1 : frameEnergy s (cubeLinks (L j)) U r = frameEnergy s (cubeLinks (L j)) U r' := by
    unfold frameEnergy
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun e he ↦ ?_
    obtain ⟨h1, h2⟩ := beside_of_mem he
    rw [h (y, e.1) h1, h (y, shiftSite4D e.1 e.2) h2]
  have h2 : ∀ (ℓ : Link4D (side N L j)) (v : G),
      linkLaw s a (L j) (blockWeight (L j)) U r ℓ v =
        linkLaw s a (L j) (blockWeight (L j)) U r' ℓ v := by
    intro ℓ v
    refine linkLaw_congr (fun z hz ↦ ⟨h (ℓ.1, z) ?_, h (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 (L j)) ?_⟩)
      (fun _ _ _ _ ↦ rfl) v
    · have h3 : Beside (L j) (blockOf (L j) z : Site4D (side N L j)) z := beside_self _ _
      have h4 : (blockOf (L j) z : Site4D (side N L j)) = ℓ.1 := hz
      rw [h4] at h3
      exact h3
    · have h3 : Beside (L j) (blockOf (L j) (along z ℓ.2 (L j)) : Site4D (side N L j))
          (along z ℓ.2 (L j)) := beside_self _ _
      have h4 : (blockOf (L j) z : Site4D (side N L j)) = ℓ.1 := hz
      rw [blockOf_along, h4] at h3
      exact h3
  unfold frameDensity
  simp only [h1, h2]

/-- THE DENSITY OF ONE STEP is the same after a change of gauge of its fine field and one of its
coarse field, when the frames are turned with them. -/
theorem frameDensity_gauge [SecondCountableTopology G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) (hs' : ∀ g u, s (g * u * g⁻¹) = s u)
    (B : Site4D Nc → Finset (Link4D Nf)) (m a : ℝ) (L : ℕ) (w : Link4D Nc → Site4D Nf → ℝ)
    (g : Site4D Nf → G) (k : Site4D Nc → G) (U : Link4D Nf → G)
    (r : Site4D Nc × Site4D Nf → G) (V : Link4D Nc → G) :
    frameDensity s B m a L w (gaugeTransform4D g U) (fun x ↦ g x.2 * r x * (k x.1)⁻¹)
      (gaugeTransform4D k V) = frameDensity s B m a L w U r V := by
  have hE := frameEnergy_gauge hs' B g k U
  have hL : ∀ ℓ, linkLaw s a L w (gaugeTransform4D g U) (fun x ↦ g x.2 * r x * (k x.1)⁻¹) ℓ
      (gaugeTransform4D k V ℓ) = linkLaw s a L w U r ℓ (V ℓ) := fun ℓ ↦
    linkLaw_gauge hs' a L w g k U r ℓ (V ℓ)
  have h2 := integral_reframe (continuous_frameExp_right hs B m (gaugeTransform4D g U)) g k
  simp only [hE] at h2
  unfold frameDensity
  rw [hE r, ← h2]
  simp only [hL]

/-- **THE DENSITY OF THE TOWER STAYS WHEN IT IS TURNED** by any functions of the sites of its
lattices that are one on the coarsest lattice. -/
theorem towerDensity_turn [SecondCountableTopology G] {s : G → ℝ} (hs : Continuous s)
    (hs' : ∀ g u, s (g * u * g⁻¹) = s u) (β : ℝ) (m a : ℕ → ℝ) (V : Link4D (side N L 0) → G)
    (g : (j : ℕ) → Site4D (side N L j) → G) (h0 : g 0 = 1) (x : Cell N L T → G) :
    towerDensity s β m a V (turn g x) = towerDensity s β m a V x := by
  have h1 : wilsonBoltzmann4D s β (links V (turn g x) T) = wilsonBoltzmann4D s β (links V x T) := by
    rw [links_turn g h0 V x le_rfl]
    exact wilsonBoltzmann4D_gauge_invariant s hs' β _ _
  have h2 : ∀ j : Fin T, frameDensity s (cubeLinks (L j)) (m j) (a j) (L j) (blockWeight (L j))
      (links V (turn g x) (j + 1)) (frames (turn g x) j) (links V (turn g x) j) =
      frameDensity s (cubeLinks (L j)) (m j) (a j) (L j) (blockWeight (L j))
        (links V x (j + 1)) (frames x j) (links V x j) := by
    intro j
    rw [links_turn g h0 V x (Nat.succ_le_of_lt j.2), links_turn g h0 V x j.2.le,
      frameDensity_congr (r' := fun p ↦ g ((j : ℕ) + 1) p.2 * frames x j p * (g j p.1)⁻¹)
        fun p hp ↦ frames_turn g x j.2 hp]
    exact frameDensity_gauge hs hs' _ _ _ _ _ _ _ _ _ _
  unfold towerDensity
  rw [h1]
  exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ h2 j)

end Turn

/-! ## 3. The measures of the cells, with a weight for the turns of every site -/

section Weights

variable {N : Fin 4 → ℕ} {L : ℕ → ℕ} {T : ℕ}

/-- The coarse site at the seat `o` beside the fine site `z`. -/
def coarseAt (j : ℕ) (z : Site4D (side N L (j + 1))) (o : Seat) : Site4D (side N L j) :=
  fun μ ↦ (blockOf (L j) z : Site4D (side N L j)) μ + 1 - ((o μ : ℕ) : ZMod (side N L j μ))

theorem coarseAt_seat {j : ℕ} (h : j < T)
    (p : {p : Site4D (side N L j) × Site4D (side N L (j + 1)) // Beside (L j) p.1 p.2}) :
    coarseAt j p.1.2 (seat (⟨j, h, Sum.inl p⟩ : Cell N L T)) = p.1.1 := by
  funext μ
  have h1 : (blockOf (L j) p.1.2 : Site4D (side N L j)) μ + 1 =
      p.1.1 μ + ((p.2.choose μ : ℕ) : ZMod (side N L j μ)) := p.2.choose_spec μ
  exact sub_eq_of_eq_add h1

/-- Every frame value and every link has a place of its own among the seats of the cells. -/
theorem holder_seat_injective :
    Function.Injective fun c : Cell N L T ↦ (holder c, seat c) := by
  rintro ⟨j, h, p | e⟩ ⟨j', h', p' | e'⟩ heq
  · have h1 : (⟨j, h, Sum.inl p.1.2⟩ : SiteCell N L T) = ⟨j', h', Sum.inl p'.1.2⟩ :=
      congrArg Prod.fst heq
    have h2 : seat (⟨j, h, Sum.inl p⟩ : Cell N L T) = seat (⟨j', h', Sum.inl p'⟩ : Cell N L T) :=
      congrArg Prod.snd heq
    injection h1 with h3 h4
    subst h3
    have h5 : p.1.2 = p'.1.2 := Sum.inl.inj (eq_of_heq h4)
    have h6 : p.1.1 = p'.1.1 := by
      rw [← coarseAt_seat h p, ← coarseAt_seat h' p', h2, h5]
    have h7 : p = p' := Subtype.ext (Prod.ext h6 h5)
    rw [h7]
  · have h1 : (⟨j, h, Sum.inl p.1.2⟩ : SiteCell N L T) = ⟨j', h', Sum.inr e'⟩ :=
      congrArg Prod.fst heq
    injection h1 with h3 h4
    subst h3
    exact (Sum.inl_ne_inr (eq_of_heq h4)).elim
  · have h1 : (⟨j, h, Sum.inr e⟩ : SiteCell N L T) = ⟨j', h', Sum.inl p'.1.2⟩ :=
      congrArg Prod.fst heq
    injection h1 with h3 h4
    subst h3
    exact (Sum.inr_ne_inl (eq_of_heq h4)).elim
  · have h1 : (⟨j, h, Sum.inr e⟩ : SiteCell N L T) = ⟨j', h', Sum.inr e'⟩ :=
      congrArg Prod.fst heq
    injection h1 with h3 h4
    subst h3
    have h5 : e = e' := Sum.inr.inj (eq_of_heq h4)
    rw [h5]

variable {G : Type*} [Group G]

/-- The elements of the sites of the lattice `j`, held by the cells of the sites; they are one on
the coarsest lattice. -/
def siteTurn (g : SiteCell N L T → G) : (j : ℕ) → Site4D (side N L j) → G
  | 0 => 1
  | j + 1 => fun z ↦ if h : j < T then g ⟨j, h, Sum.inl z⟩ else 1

theorem siteTurn_succ {j : ℕ} (h : j < T) (g : SiteCell N L T → G)
    (z : Site4D (side N L (j + 1))) : siteTurn g (j + 1) z = g ⟨j, h, Sum.inl z⟩ := dite_eq_left h

/-- The elements of a lattice are held by the cells of the steps before it. -/
theorem siteTurn_congr {g g' : SiteCell N L T → G} {j : ℕ}
    (h : ∀ c : SiteCell N L T, c.step < j → g c = g' c) : siteTurn g j = siteTurn g' j := by
  cases j with
  | zero => rfl
  | succ j =>
    funext z
    by_cases hj : j < T
    · rw [siteTurn_succ hj, siteTurn_succ hj]
      exact h _ (Nat.lt_succ_self j)
    · have h1 : siteTurn g (j + 1) z = 1 := dite_eq_right hj
      have h2 : siteTurn g' (j + 1) z = 1 := dite_eq_right hj
      rw [h1, h2]

/-- The element that turns a cell from the left: the own one at a site, the one of its start for a
link. -/
def leftTurn (g : SiteCell N L T → G) : SiteCell N L T → G
  | ⟨j, h, Sum.inl z⟩ => g ⟨j, h, Sum.inl z⟩
  | ⟨j, _, Sum.inr e⟩ => siteTurn g (j + 1) e.1

/-- The elements that turn a cell from the right: those of the coarse sites of its frames, and the
one of the end of a link. -/
def rightTurn (g : SiteCell N L T → G) : SiteCell N L T → Seat → G
  | ⟨j, _, Sum.inl z⟩ => fun o ↦ (siteTurn g j (coarseAt j z o))⁻¹
  | ⟨j, _, Sum.inr e⟩ => fun _ ↦ (siteTurn g (j + 1) (shiftSite4D e.1 e.2))⁻¹

/-- All cells, turned by the elements `g` of the sites. -/
def turnCells (g : SiteCell N L T → G) (w : SiteCell N L T → Seat → G) (c : SiteCell N L T)
    (o : Seat) : G := leftTurn g c * w c o * rightTurn g c o

/-- The links and frames that are read off the turned cells are those of the turned tower. -/
theorem spread_turnCells (g : SiteCell N L T → G) (w : SiteCell N L T → Seat → G) :
    spread (turnCells g w) = turn (siteTurn g) (spread w) := by
  funext c
  obtain ⟨j, h, p | e⟩ := c
  · change g ⟨j, h, Sum.inl p.1.2⟩ *
      w ⟨j, h, Sum.inl p.1.2⟩ (seat (⟨j, h, Sum.inl p⟩ : Cell N L T)) *
        (siteTurn g j (coarseAt j p.1.2 (seat (⟨j, h, Sum.inl p⟩ : Cell N L T))))⁻¹ =
      siteTurn g (j + 1) p.1.2 *
        w ⟨j, h, Sum.inl p.1.2⟩ (seat (⟨j, h, Sum.inl p⟩ : Cell N L T)) * (siteTurn g j p.1.1)⁻¹
    rw [coarseAt_seat h p, siteTurn_succ h]
  · rfl

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G]

/-- The seats of one cell with Haar measure. -/
def seatHaar (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] : Measure (Seat → G) := Measure.pi fun _ ↦ probHaar G

instance isProbabilityMeasure_seatHaar : IsProbabilityMeasure (seatHaar G) := by
  unfold seatHaar
  infer_instance

/-- One Haar element on all seats of a cell. -/
def linkHaar (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] : Measure (Seat → G) :=
  (probHaar G).map fun (u : G) (_ : Seat) ↦ u

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
theorem measurable_onSeats : Measurable fun (u : G) (_ : Seat) ↦ u :=
  Measurable.of_eval fun _ ↦ measurable_id

instance isProbabilityMeasure_linkHaar : IsProbabilityMeasure (linkHaar G) :=
  (Measure.isProbabilityMeasure_map_iff measurable_onSeats.aemeasurable).2 inferInstance

/-- The measures of the cells without a weight: Haar measure on every seat of a site, one Haar
element for a link. -/
def baseLaw (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] : SiteCell N L T → Measure (Seat → G)
  | ⟨_, _, Sum.inl _⟩ => seatHaar G
  | ⟨_, _, Sum.inr _⟩ => linkHaar G

instance isProbabilityMeasure_baseLaw (c : SiteCell N L T) :
    IsProbabilityMeasure (baseLaw G c) := by
  obtain ⟨j, h, z | e⟩ := c
  · exact isProbabilityMeasure_seatHaar
  · exact isProbabilityMeasure_linkHaar

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
theorem measurable_siteTurn (j : ℕ) (z : Site4D (side N L j)) :
    Measurable fun g : SiteCell N L T → G ↦ siteTurn g j z := by
  cases j with
  | zero => exact measurable_const
  | succ j =>
    by_cases h : j < T
    · have h1 : (fun g : SiteCell N L T → G ↦ siteTurn g (j + 1) z) = fun g ↦
          g ⟨j, h, Sum.inl z⟩ := funext fun g ↦ siteTurn_succ h g z
      rw [h1]
      exact measurable_pi_apply _
    · have h1 : (fun g : SiteCell N L T → G ↦ siteTurn g (j + 1) z) = fun _ ↦ 1 :=
        funext fun g ↦ dite_eq_right h
      rw [h1]
      exact measurable_const

omit [CompactSpace G] in
theorem measurable_turns (c : SiteCell N L T) :
    (Measurable fun g : SiteCell N L T → G ↦ leftTurn g c) ∧
      ∀ o, Measurable fun g : SiteCell N L T → G ↦ rightTurn g c o := by
  obtain ⟨j, h, z | e⟩ := c
  · exact ⟨measurable_pi_apply _, fun o ↦ (measurable_siteTurn j _).inv⟩
  · exact ⟨measurable_siteTurn (j + 1) _, fun _ ↦ (measurable_siteTurn (j + 1) _).inv⟩

theorem measurePreserving_seats (a : G) (b : Seat → G) :
    MeasurePreserving (fun (t : Seat → G) o ↦ a * t o * b o) (seatHaar G) (seatHaar G) := by
  unfold seatHaar
  exact measurePreserving_pi (fun _ ↦ probHaar G) (fun _ ↦ probHaar G)
    (f := fun (o : Seat) (u : G) ↦ a * u * b o) fun o ↦
      (measurePreserving_mul_right (probHaar G) (b o)).comp
        (measurePreserving_mul_left (probHaar G) a)

theorem measurePreserving_onSeats (a b : G) :
    MeasurePreserving (fun (t : Seat → G) o ↦ a * t o * b) (linkHaar G) (linkHaar G) := by
  have h0 : ∀ o : Seat, Measurable fun t : Seat → G ↦ t o := fun o ↦ measurable_pi_apply o
  have h1 : Measurable fun (t : Seat → G) (o : Seat) ↦ a * t o * b :=
    Measurable.of_eval fun o ↦ ((h0 o).const_mul a).mul_const b
  have h2 : MeasurePreserving (fun u : G ↦ a * u * b) (probHaar G) (probHaar G) :=
    (measurePreserving_mul_right (probHaar G) b).comp (measurePreserving_mul_left (probHaar G) a)
  refine ⟨h1, ?_⟩
  have h3 : (linkHaar G).map (fun (t : Seat → G) o ↦ a * t o * b) =
      (probHaar G).map fun (u : G) (_ : Seat) ↦ a * u * b :=
    Measure.map_map h1 measurable_onSeats
  have h4 : ((probHaar G).map fun u : G ↦ a * u * b).map (fun (u : G) (_ : Seat) ↦ u) =
      (probHaar G).map fun (u : G) (_ : Seat) ↦ a * u * b :=
    Measure.map_map measurable_onSeats h2.measurable
  rw [h3, ← h4, h2.map_eq]
  rfl

variable [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)]

/-- Turning all cells by fixed elements keeps the measure of the cells without a weight. -/
theorem measurePreserving_turnCells (g : SiteCell N L T → G) :
    MeasurePreserving (turnCells g) (Measure.pi (baseLaw (N := N) (L := L) (T := T) G))
      (Measure.pi (baseLaw G)) := by
  refine measurePreserving_pi (baseLaw G) (baseLaw G)
    (f := fun (c : SiteCell N L T) (t : Seat → G) o ↦ leftTurn g c * t o * rightTurn g c o)
    fun c ↦ ?_
  obtain ⟨j, h, z | e⟩ := c
  · exact measurePreserving_seats _ _
  · exact measurePreserving_onSeats _ _

/-- The links and frames that are read off the cells without a weight are independent Haar
elements. -/
theorem lintegral_baseLaw {F : (Cell N L T → G) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F (spread w) ∂Measure.pi (baseLaw G) = ∫⁻ x, F x ∂Measure.pi fun _ ↦ probHaar G := by
  obtain ⟨D, hD⟩ : ∃ D : SiteCell N L T → (Seat → G) → Seat → G, (∀ j h z t,
      D ⟨j, h, Sum.inl z⟩ t = t) ∧ ∀ j h e t, D ⟨j, h, Sum.inr e⟩ t = fun _ ↦ t fun _ ↦ 1 :=
    ⟨fun c t ↦ Sum.elim (fun _ ↦ t) (fun _ _ ↦ t fun _ ↦ 1) c.kind, fun _ _ _ _ ↦ rfl,
      fun _ _ _ _ ↦ rfl⟩
  have h1 : ∀ c, MeasurePreserving (D c) (seatHaar G) (baseLaw G c) := by
    rintro ⟨j, h, z | e⟩
    · have h2 : D ⟨j, h, Sum.inl z⟩ = id := funext (hD.1 j h z)
      rw [h2]
      exact MeasurePreserving.id _
    · have h2 : D ⟨j, h, Sum.inr e⟩ = (fun (u : G) (_ : Seat) ↦ u) ∘
          fun t : Seat → G ↦ t fun _ ↦ 1 := funext (hD.2 j h e)
      rw [h2]
      have h3 : MeasurePreserving (fun (u : G) (_ : Seat) ↦ u) (probHaar G) (linkHaar G) :=
        ⟨measurable_onSeats, rfl⟩
      exact h3.comp (measurePreserving_eval (fun _ : Seat ↦ probHaar G) fun _ ↦ 1)
  have h2 : MeasurePreserving (fun (w : SiteCell N L T → Seat → G) c ↦ D c (w c))
      (Measure.pi fun _ ↦ seatHaar G) (Measure.pi (baseLaw G)) :=
    measurePreserving_pi (fun _ ↦ seatHaar G) (baseLaw G) (f := D) h1
  have h3 : ∀ w : SiteCell N L T → Seat → G, spread (fun c ↦ D c (w c)) = spread w := by
    intro w
    funext c
    obtain ⟨j, h, p | e⟩ := c
    · exact congrFun (hD.1 j h p.1.2 _) _
    · exact congrFun (hD.2 j h e _) _
  have h5 : MeasurePreserving (spread : (SiteCell N L T → Seat → G) → Cell N L T → G)
      (Measure.pi fun _ ↦ seatHaar G) (Measure.pi fun _ ↦ probHaar G) :=
    measurePreserving_read (ν := probHaar G) holder_seat_injective
  have e1 : ∫⁻ w : SiteCell N L T → Seat → G, F (spread fun c ↦ D c (w c))
      ∂Measure.pi (fun _ ↦ seatHaar G) = ∫⁻ w, F (spread w) ∂Measure.pi (baseLaw G) :=
    h2.lintegral_comp (hF.comp measurable_spread)
  have e2 : ∫⁻ w : SiteCell N L T → Seat → G, F (spread w) ∂Measure.pi (fun _ ↦ seatHaar G) =
      ∫⁻ x, F x ∂Measure.pi fun _ ↦ probHaar G := h5.lintegral_comp hF
  exact (e1.symm.trans (lintegral_congr fun w ↦ congrArg F (h3 w))).trans e2

/-- A WEIGHT FOR THE TURNS OF A SITE: a measurable function of the seats whose mean over all turns
of the seats from the left is one. -/
structure TurnWeight (ψ : (Seat → G) → ℝ≥0∞) : Prop where
  measurable : Measurable ψ
  mean : ∀ t : Seat → G, ∫⁻ g, ψ (fun o ↦ g * t o) ∂probHaar G = 1

/-- The weights of all cells: the one of its site for the frames of a site, one for a link. -/
def cellWeight (ψ : (j : ℕ) → Site4D (side N L (j + 1)) → (Seat → G) → ℝ≥0∞) :
    SiteCell N L T → (Seat → G) → ℝ≥0∞
  | ⟨j, _, Sum.inl z⟩ => ψ j z
  | ⟨_, _, Sum.inr _⟩ => 1

/-- THE MEASURES OF THE CELLS: Haar measure on the seats of a site with the weight for its turns,
and one Haar element for a link. -/
def cellLaw (ψ : (j : ℕ) → Site4D (side N L (j + 1)) → (Seat → G) → ℝ≥0∞) (c : SiteCell N L T) :
    Measure (Seat → G) := (baseLaw G c).withDensity (cellWeight ψ c)

variable {ψ : (j : ℕ) → Site4D (side N L (j + 1)) → (Seat → G) → ℝ≥0∞}

omit [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] in
theorem measurable_cellWeight (hψ : ∀ j z, TurnWeight (ψ j z)) (c : SiteCell N L T) :
    Measurable (cellWeight ψ c) := by
  obtain ⟨j, h, z | e⟩ := c
  · exact (hψ j z).measurable
  · exact measurable_one

variable [SecondCountableTopology G]

theorem lintegral_turnWeight {φ : (Seat → G) → ℝ≥0∞} (hφ : TurnWeight φ) :
    ∫⁻ t, φ t ∂seatHaar G = 1 := by
  have h1 : ∀ g : G, ∫⁻ t, φ t ∂seatHaar G = ∫⁻ t, φ (fun o ↦ g * t o) ∂seatHaar G := fun g ↦ by
    have h2 := (measurePreserving_seats g fun _ : Seat ↦ 1).lintegral_comp hφ.measurable
    simp only [mul_one] at h2
    exact h2.symm
  have h3 : Measurable fun q : G × (Seat → G) ↦ φ fun o ↦ q.1 * q.2 o :=
    hφ.measurable.comp (Measurable.of_eval fun o ↦
      measurable_fst.mul ((measurable_pi_apply o).comp measurable_snd))
  calc ∫⁻ t, φ t ∂seatHaar G = ∫⁻ _ : G, ∫⁻ t, φ t ∂seatHaar G ∂probHaar G := by
        rw [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ g, ∫⁻ t, φ (fun o ↦ g * t o) ∂seatHaar G ∂probHaar G := lintegral_congr h1
    _ = ∫⁻ t, ∫⁻ g, φ (fun o ↦ g * t o) ∂probHaar G ∂seatHaar G :=
        lintegral_lintegral_swap h3.aemeasurable
    _ = ∫⁻ _ : Seat → G, 1 ∂seatHaar G := lintegral_congr hφ.mean
    _ = 1 := by rw [lintegral_one, measure_univ]

omit [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] in
/-- The measures of the cells are probability measures. -/
theorem isProbabilityMeasure_cellLaw (hψ : ∀ j z, TurnWeight (ψ j z)) (c : SiteCell N L T) :
    IsProbabilityMeasure (cellLaw ψ c) := by
  refine ⟨?_⟩
  unfold cellLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  obtain ⟨j, h, z | e⟩ := c
  · exact lintegral_turnWeight (hψ j z)
  · change ∫⁻ _, 1 ∂linkHaar G = 1
    rw [lintegral_one, measure_univ]

/-- THE WEIGHTS OF ALL TURNED CELLS HAVE THE MEAN ONE over the elements that turn the sites, at
every value of the cells. -/
theorem lintegral_weights (hψ : ∀ j z, TurnWeight (ψ j z)) (w : SiteCell N L T → Seat → G) :
    ∫⁻ g, ∏ c, cellWeight ψ c (turnCells g w c) ∂Measure.pi (fun _ : SiteCell N L T ↦ probHaar G) =
      1 := by
  have key : ∫⁻ g : SiteCell N L T → G,
      ∏ c, cellWeight ψ c (fun o ↦ g c * (w c o * rightTurn g c o))
        ∂Measure.pi (fun _ ↦ probHaar G) = 1 := by
    refine lintegral_triangular (X := fun _ : SiteCell N L T ↦ G) (μ := fun _ ↦ probHaar G)
      SiteCell.step (φ := fun c g u ↦ cellWeight ψ c fun o ↦ u * (w c o * rightTurn g c o))
      (fun c ↦ ?_) (fun c g g' h ↦ ?_) (fun c g ↦ ?_) Finset.univ
    · refine (measurable_cellWeight hψ c).comp (Measurable.of_eval fun o ↦ ?_)
      exact measurable_snd.mul
        ((((measurable_turns c).2 o).const_mul (w c o)).comp measurable_fst)
    · obtain ⟨j, hj, z | e⟩ := c
      · have h1 : siteTurn g j = siteTurn g' j := siteTurn_congr h
        have h2 : rightTurn g ⟨j, hj, Sum.inl z⟩ = rightTurn g' ⟨j, hj, Sum.inl z⟩ := by
          change (fun o ↦ (siteTurn g j (coarseAt j z o))⁻¹) =
            fun o ↦ (siteTurn g' j (coarseAt j z o))⁻¹
          rw [h1]
        exact congrArg (fun (b : Seat → G) (u : G) ↦
          ψ j z fun o ↦ u * (w ⟨j, hj, Sum.inl z⟩ o * b o)) h2
      · rfl
    · obtain ⟨j, hj, z | e⟩ := c
      · exact (hψ j z).mean fun o ↦
          w ⟨j, hj, Sum.inl z⟩ o * rightTurn g ⟨j, hj, Sum.inl z⟩ o
      · change ∫⁻ _, 1 ∂probHaar G = 1
        rw [lintegral_one, measure_univ]
  refine (lintegral_congr fun g ↦ Finset.prod_congr rfl fun c _ ↦ ?_).trans key
  obtain ⟨j, h, z | e⟩ := c
  · refine congrArg (ψ j z) (funext fun o ↦ ?_)
    exact mul_assoc _ _ _
  · rfl

/-- **THE INTEGRAL OVER ALL LINKS AND FRAMES WITH A WEIGHT FOR THE TURNS OF EVERY SITE.** For a
function that stays when the tower is turned by functions that are one on the coarsest lattice, the
integral over all links and frames with Haar measure is the integral over independent cells, one
for all frames of a site, with a weight for its turns, and one for each link. -/
theorem lintegral_cellLaw (hψ : ∀ j z, TurnWeight (ψ j z)) {F : (Cell N L T → G) → ℝ≥0∞}
    (hF : Measurable F)
    (hinv : ∀ g : (j : ℕ) → Site4D (side N L j) → G, g 0 = 1 → ∀ x, F (turn g x) = F x) :
    ∫⁻ w, F (spread w) ∂Measure.pi (cellLaw ψ) = ∫⁻ x, F x ∂Measure.pi fun _ ↦ probHaar G := by
  have hFs : Measurable fun w : SiteCell N L T → Seat → G ↦ F (spread w) :=
    hF.comp measurable_spread
  have hσ : ∀ c : SiteCell N L T,
      SigmaFinite ((baseLaw G c).withDensity (cellWeight ψ c)) := fun c ↦ by
    have h := isProbabilityMeasure_cellLaw hψ c
    unfold cellLaw at h
    infer_instance
  have hD : Measurable fun w : SiteCell N L T → Seat → G ↦ ∏ c, cellWeight ψ c (w c) :=
    Finset.measurable_fun_prod _ fun c _ ↦
      (measurable_cellWeight hψ c).comp (measurable_pi_apply c)
  have e1 : Measure.pi (cellLaw ψ) = (Measure.pi (baseLaw G)).withDensity
      fun w : SiteCell N L T → Seat → G ↦ ∏ c, cellWeight ψ c (w c) :=
    pi_withDensity_eq (measurable_cellWeight hψ) fun _ _ ↦ 1
  have e2 : ∫⁻ w, F (spread w) ∂Measure.pi (cellLaw ψ) =
      ∫⁻ w : SiteCell N L T → Seat → G, (∏ c, cellWeight ψ c (w c)) * F (spread w)
        ∂Measure.pi (baseLaw G) := by
    rw [e1]
    exact lintegral_withDensity_eq_lintegral_mul _ hD hFs
  have e3 : ∀ g : SiteCell N L T → G,
      ∫⁻ w : SiteCell N L T → Seat → G, (∏ c, cellWeight ψ c (w c)) * F (spread w)
          ∂Measure.pi (baseLaw G) =
        ∫⁻ w : SiteCell N L T → Seat → G, (∏ c, cellWeight ψ c (turnCells g w c)) * F (spread w)
          ∂Measure.pi (baseLaw G) := by
    intro g
    refine ((measurePreserving_turnCells g).lintegral_comp (hD.mul hFs)).symm.trans
      (lintegral_congr fun w ↦ ?_)
    change (∏ c, cellWeight ψ c (turnCells g w c)) * F (spread (turnCells g w)) = _
    rw [spread_turnCells, hinv (siteTurn g) rfl]
  have hW : Measurable fun q : (SiteCell N L T → G) × (SiteCell N L T → Seat → G) ↦
      ∏ c, cellWeight ψ c (turnCells q.1 q.2 c) := by
    refine Finset.measurable_fun_prod _ fun c _ ↦
      (measurable_cellWeight hψ c).comp (Measurable.of_eval fun o ↦ ?_)
    have h1 : Measurable fun w : SiteCell N L T → Seat → G ↦ w c := measurable_pi_apply c
    have h2 : Measurable fun w : SiteCell N L T → Seat → G ↦ w c o :=
      (measurable_pi_apply o).comp h1
    exact (((measurable_turns c).1.comp measurable_fst).mul (h2.comp measurable_snd)).mul
      (((measurable_turns c).2 o).comp measurable_fst)
  have e4 : ∫⁻ w : SiteCell N L T → Seat → G, (∏ c, cellWeight ψ c (w c)) * F (spread w)
      ∂Measure.pi (baseLaw G) = ∫⁻ w, F (spread w) ∂Measure.pi (baseLaw G) := by
    calc _ = ∫⁻ _ : SiteCell N L T → G, (∫⁻ w : SiteCell N L T → Seat → G,
          (∏ c, cellWeight ψ c (w c)) * F (spread w) ∂Measure.pi (baseLaw G))
            ∂Measure.pi fun _ ↦ probHaar G := by rw [lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ g : SiteCell N L T → G, (∫⁻ w : SiteCell N L T → Seat → G,
          (∏ c, cellWeight ψ c (turnCells g w c)) * F (spread w) ∂Measure.pi (baseLaw G))
            ∂Measure.pi fun _ ↦ probHaar G := lintegral_congr e3
      _ = ∫⁻ w : SiteCell N L T → Seat → G, (∫⁻ g : SiteCell N L T → G,
          (∏ c, cellWeight ψ c (turnCells g w c)) * F (spread w) ∂Measure.pi fun _ ↦ probHaar G)
            ∂Measure.pi (baseLaw G) :=
          lintegral_lintegral_swap (hW.mul (hFs.comp measurable_snd)).aemeasurable
      _ = _ := lintegral_congr fun w ↦ by
          have h1 : Measurable fun g : SiteCell N L T → G ↦
              ∏ c, cellWeight ψ c (turnCells g w c) :=
            hW.comp (measurable_id.prodMk measurable_const)
          rw [lintegral_mul_const _ h1, lintegral_weights hψ w, one_mul]
  exact (e2.trans e4).trans (lintegral_baseLaw hF)

/-- The same for functions with real values that are not negative. -/
theorem integral_cellLaw (hψ : ∀ j z, TurnWeight (ψ j z)) {F : (Cell N L T → G) → ℝ}
    (hF : Measurable F) (h0 : ∀ x, 0 ≤ F x)
    (hinv : ∀ g : (j : ℕ) → Site4D (side N L j) → G, g 0 = 1 → ∀ x, F (turn g x) = F x) :
    ∫ w, F (spread w) ∂Measure.pi (cellLaw ψ) = ∫ x, F x ∂Measure.pi fun _ ↦ probHaar G := by
  have h := lintegral_cellLaw hψ (F := fun x ↦ ENNReal.ofReal (F x)) hF.ennreal_ofReal
    fun g hg x ↦ congrArg ENNReal.ofReal (hinv g hg x)
  have e1 : ∫ w, F (spread w) ∂Measure.pi (cellLaw ψ) =
      (∫⁻ w, ENNReal.ofReal (F (spread w)) ∂Measure.pi (cellLaw ψ)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w ↦ h0 (spread w))
      (hF.comp measurable_spread).aestronglyMeasurable
  have e2 : ∫ x, F x ∂Measure.pi (fun _ ↦ probHaar G) =
      (∫⁻ x, ENNReal.ofReal (F x) ∂Measure.pi fun _ ↦ probHaar G).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hF.aestronglyMeasurable
  rw [e1, e2]
  exact congrArg ENNReal.toReal h

/-- **THE EFFECTIVE WEIGHT WITH A WEIGHT FOR THE TURNS OF EVERY SITE**: the integral of the density
of the tower over the cells is the effective weight of the coarsest field, whatever the weights. -/
theorem integral_siteDensity_cellLaw {s : G → ℝ} (hs : Continuous s)
    (hs' : ∀ g u, s (g * u * g⁻¹) = s u) (β : ℝ) (m a : ℕ → ℝ)
    (hψ : ∀ j z, TurnWeight (ψ j z)) (V : Link4D (side N L 0) → G) :
    ∫ w, siteDensity s β m a V w ∂Measure.pi (cellLaw (T := T) ψ) = effWeight s β m a T V :=
  integral_cellLaw hψ (F := fun x : Cell N L T → G ↦ towerDensity s β m a V x)
    (continuous_towerDensity (T := T) hs β m a V).measurable
    (fun x ↦ (towerDensity_pos (T := T) hs β m a V x).le)
    fun g h0 x ↦ towerDensity_turn hs hs' β m a V g h0 x

/-- **THE MEANS WITH A WEIGHT FOR THE TURNS OF EVERY SITE**: a function of the links and frames
that is not negative and stays when the tower is turned has the same mean under the law of the
tower and under the law of its cells. -/
theorem siteMean_cellLaw {s : G → ℝ} (hs : Continuous s) (hs' : ∀ g u, s (g * u * g⁻¹) = s u)
    (β : ℝ) (m a : ℕ → ℝ) (hψ : ∀ j z, TurnWeight (ψ j z)) (V : Link4D (side N L 0) → G)
    {f : (Cell N L T → G) → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (hinv : ∀ g : (j : ℕ) → Site4D (side N L j) → G, g 0 = 1 → ∀ x, f (turn g x) = f x) :
    siteMean (cellLaw ψ) s β m a V (fun w ↦ f (spread w)) = towerMean s β m a V f := by
  have h1 := integral_siteDensity_cellLaw (T := T) hs hs' β m a hψ V
  have h2 := integral_cellLaw hψ (F := fun x : Cell N L T → G ↦ f x * towerDensity s β m a V x)
    (hf.mul (continuous_towerDensity (T := T) hs β m a V).measurable)
    (fun x ↦ mul_nonneg (h0 x) (towerDensity_pos (T := T) hs β m a V x).le) fun g hg x ↦ by
      rw [hinv g hg, towerDensity_turn hs hs' β m a V g hg]
  exact congrArg₂ (· / ·) h2 h1

/-- THE WEIGHT OF A POSITIVE FUNCTION of the seats: its quotient by its mean over the turns. -/
def turnQuotient (f : (Seat → G) → ℝ) (t : Seat → G) : ℝ≥0∞ :=
  ENNReal.ofReal (f t / ∫ g, f (fun o ↦ g * t o) ∂probHaar G)

/-- **EVERY CONTINUOUS POSITIVE FUNCTION OF THE SEATS GIVES A WEIGHT FOR THE TURNS.** -/
theorem turnWeight_quotient {f : (Seat → G) → ℝ} (hf : Continuous f) (h0 : ∀ t, 0 < f t) :
    TurnWeight (turnQuotient f) := by
  have hc : Continuous fun q : (Seat → G) × G ↦ f fun o ↦ q.2 * q.1 o :=
    hf.comp (continuous_pi fun o ↦
      continuous_snd.mul ((continuous_apply o).comp continuous_fst))
  have hI : Continuous fun t : Seat → G ↦ ∫ g, f (fun o ↦ g * t o) ∂probHaar G :=
    continuous_integral_cont (f := fun (t : Seat → G) (g : G) ↦ f fun o ↦ g * t o) hc
  refine ⟨(hf.measurable.div hI.measurable).ennreal_ofReal, fun t ↦ ?_⟩
  have h1 : Continuous fun g : G ↦ f fun o ↦ g * t o :=
    hc.comp (continuous_const.prodMk continuous_id)
  obtain ⟨D, hDe⟩ : ∃ D, D = ∫ g, f (fun o ↦ g * t o) ∂probHaar G := ⟨_, rfl⟩
  have hD : 0 < D := by
    rw [hDe]
    exact integral_pos_cont h1 fun g ↦ h0 _
  have e1 : ∀ g : G, ∫ g', f (fun o ↦ g' * (g * t o)) ∂probHaar G = D := fun g ↦ by
    have h := integral_mul_right_eq_self (μ := probHaar G) (fun u : G ↦ f fun o ↦ u * t o) g
    rw [hDe, ← h]
    simp only [mul_assoc]
  have e2 : ∀ g : G, turnQuotient f (fun o ↦ g * t o) =
      ENNReal.ofReal (f (fun o ↦ g * t o) / D) := fun g ↦ by
    unfold turnQuotient
    rw [e1 g]
  have e3 : ENNReal.ofReal (∫ g, f (fun o ↦ g * t o) / D ∂probHaar G) =
      ∫⁻ g, ENNReal.ofReal (f (fun o ↦ g * t o) / D) ∂probHaar G :=
    ofReal_integral_eq_lintegral_ofReal ((integrable_cont h1).div_const D)
      (ae_of_all _ fun g ↦ (div_pos (h0 _) hD).le)
  rw [lintegral_congr e2, ← e3, integral_div, ← hDe, div_self hD.ne', ENNReal.ofReal_one]

/-- The exponential of a sum of `s` over the seats, with the numbers `h`. -/
def seatExp (s : G → ℝ) (h : Seat → ℝ) (t : Seat → G) : ℝ := Real.exp (∑ o, h o * s (t o))

/-- The weight that pulls a sum of the frames of a site to the unit. -/
theorem turnWeight_seatExp {s : G → ℝ} (hs : Continuous s) (h : Seat → ℝ) :
    TurnWeight (turnQuotient (seatExp s h)) :=
  turnWeight_quotient (Real.continuous_exp.comp (continuous_finsetSum _ fun o _ ↦
    continuous_const.mul (hs.comp (continuous_apply o)))) fun _ ↦ Real.exp_pos _

end Weights

end

end Aperanton.TowerWithWeightsForTheTurnsOfItsSites4D
