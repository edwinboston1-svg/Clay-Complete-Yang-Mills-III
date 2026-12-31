/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.TheEffectiveWeightOfATowerSplitsAcrossACleanLayerWithInputsInAnyGauge4D
import Aperanton.TheSecondInputOfTheExchangeFromTheFinestLevelDownToTheCoarsest4D
/-!
# The effective weight of a tower splits across a clean layer, from two properties in one ball

Namespace `Aperanton.EffectiveWeightOfATowerFromBowls4D`.

## What it binds

The tower of `T` block steps with random frames over Wilson's weight at the coupling `β` on a torus
of four dimensions, with a side `L q` and a radius `R q` for each step, as in root 3093: one cell
for all frames of a site of a finer lattice, one for each link. `logFactor` is the logarithm of one
factor of its density: of the normed weight of the frames of a coarse site, of the law of a coarse
link, or of Wilson's weight of a plaquette. `BallInputs` lists two properties of the laws over two
coarsest fields at every GOOD cell, off the set `B` and for the first step also off `A`: a ball is
rarely rough, for every outside; and a ball is a bowl in charts of its cells (root 3091).

## What it proves

1. THE LAWS HAVE THE FORM THAT THE INDUCTION OVER THE LEVELS ASKS (`site_logPair`): the factors are
   exponentials, and two coarsest fields that differ next to `B` change only factors within the
   range of the first step from `B`.
2. THE NUMBERS OF THE STEPS (`numbers_siteTower`) for sides and radii that fit: the middle of a ball
   leaves the range of the factors free at its rim, and `n q + 1` strides of the next step fit
   between the middle and the rim.
3. THE FOUR INPUTS OF THE EXCHANGE FROM THE TWO PROPERTIES (`inputs_of_bowls`).
4. THE EFFECTIVE WEIGHT SPLITS (`effWeight_exchange_of_bowls`): the mixed difference of its
   logarithm for changes next to `A` and next to `B` falls exponentially with their distance, for
   every number of steps, with one bound that reads the numbers of the first step alone.

## The use

Both hypotheses are statements about ONE law in ONE ball at a time. The first one is a bound for the
chance of a large energy, the second one a convexity of the effective potential of a ball under the
least field. The statement is uniform in the number `T` of the steps, that is, in the cutoff.

## The proof

Root 3091 gives the second input of the exchange by induction from the finest lattice down to the
coarsest one, root 3093 gives the splitting from the inputs. What is done here is the match: the
factors as exponentials, the range of the change, and the counting of the cells.

## The row

Root 3093 asks for four inputs, two of which compare the laws of two outside fields beyond a ball.
Here these two are proved, from the bowls.

## The constants at the values the hypotheses force

`MiddleFits` asks
`L (q + 1) R q (s₀ - τ) > (19 (S₀ + 1) + 2 + (n q + 1) (18 (S₀ + 1) + 3)) R (q + 1)`: for
`R q = 3 L q` and `S₀ = 2 s₀`, `s₀ - τ = s₀ / 4`, this is a lower bound of the form
`L q > C (n q + 1)` for the side of a step.

## The controls

With `B` empty both sides are zero. The forged claim asks one stride more between the middle and the
rim of a ball than the sides and the radii leave.

## The names it supplies

`logFactor`; `expo_logFactor`; `prod_expo_logFactor`; `site_logPair`; `innerCount`; `MiddleFits`;
`spacing_eq_next`; `numbers_siteTower`; `BallInputs`; `inputs_of_bowls`;
`effWeight_exchange_of_bowls`.

## The domain of the statements

Every compact group with a continuous class function `s`, every torus of four dimensions, every
number of steps, sides and radii with `SiteFits` and `MiddleFits`; the two properties in one ball
are hypotheses.
-/

set_option autoImplicit false

namespace Aperanton.EffectiveWeightOfATowerFromBowls4D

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
open Aperanton.OneCellForTheFramesOfASite4D
open Aperanton.EffectiveWeightOfATowerWithASideForEachStep4D
open Aperanton.EffectiveWeightOfATowerInAnyGauge4D
open Aperanton.CleanBallInCharts4D
open Aperanton.FinerCellsAroundABall4D
open Aperanton.FinerWeightInTheMiddleOfABall4D
open Aperanton.SecondInputFromTheFinestLevelDown4D

noncomputable section

/-! ## 1. The factors of the density of a tower are exponentials -/

section Logarithms

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} {L : ℕ → ℕ} {T : ℕ} [∀ μ, NeZero (N μ)]
  [∀ i, NeZero (L i)]

/-- The logarithm of one factor of the density of the tower over the coarsest field `V`, read off
the cells of the sites and of the links: minus the energy of the frames of a coarse site less the
logarithm of its integral, the logarithm of the law of a coarse link, or Wilson's energy of a
plaquette of the finest lattice. -/
def logFactor (s : G → ℝ) (β : ℝ) (m a : ℕ → ℝ) (V : Link4D (side N L 0) → G) (i : Spot N L T)
    (x : SiteCell N L T → Seat → G) : ℝ :=
  Real.log (factor s β m a V (spread x) i)

variable [SecondCountableTopology G]

theorem expo_logFactor {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ)
    (V : Link4D (side N L 0) → G) :
    expo (X := fun _ : SiteCell N L T ↦ Seat → G) (logFactor s β m a V) =
      fun i x ↦ ENNReal.ofReal (factor s β m a V (spread x) i) := by
  funext i x
  unfold expo logFactor
  rw [Real.exp_log (factor_pos hs β m a V _ i)]

/-- The product of the exponentials is the weight of the tower. -/
theorem prod_expo_logFactor {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ)
    (V : Link4D (side N L 0) → G) : (fun x : SiteCell N L T → Seat → G ↦
      ∏ i, expo (X := fun _ : SiteCell N L T ↦ Seat → G) (logFactor s β m a V) i x) =
        siteWeight s β m a V := by
  rw [expo_logFactor hs]
  exact prod_ofReal_siteFactor hs β m a V

/-- THE LAWS OVER TWO COARSEST FIELDS THAT DIFFER ONLY NEXT TO `B`, as laws with exponentials whose
logarithms differ only within the range of the first step from `B`. -/
theorem site_logPair {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ) (hT : 0 < T)
    {R : ℕ → ℕ} (hLR : SiteFits L R) {A B : Finset (Site4D (side N L 0))}
    {V V' : Link4D (side N L 0) → G} (hV : ∀ ℓ, ℓ.1 ∉ B → V ℓ = V' ℓ) {s₀ S₀ : ℕ}
    {cl : SiteCell N L T → Set (SiteCell N L T → Seat → G)} (hcm : ∀ c, MeasurableSet (cl c))
    (hcr : ∀ c, ReadOff (X := fun _ : SiteCell N L T ↦ Seat → G)
      ((siteTower R A B s₀ S₀).reads c) (cl c)) :
    LogPair (X := fun _ : SiteCell N L T ↦ Seat → G) (siteTower R A B s₀ S₀) cl
      (logFactor s β m a V) (logFactor s β m a V') readAt where
  pair := by
    rw [expo_logFactor hs, expo_logFactor hs]
    exact site_pair hs β m a hT hLR hV hcm hcr
  near := by
    rw [expo_logFactor hs, expo_logFactor hs]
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
      ((dist_window_le (holder_seen h1).2 (window_coarse ℓ.1)).trans
        (span_le (j := 0) hLR.pos hLR.ratio (Nat.cast_nonneg 1) hLR.range_cast le_rfl))

end Logarithms

/-! ## 2. The numbers of the steps -/

section StepNumbers

variable {N : Fin 4 → ℕ} {L : ℕ → ℕ} {T : ℕ} {R : ℕ → ℕ}

/-- A bound for the number of the cells of the next step near the middle of a ball of the step `q`;
the middle has the radius `τ`, in units of the radius of the step. -/
def innerCount (L R : ℕ → ℕ) (S₀ τ q : ℕ) : ℕ :=
  5 * (2 * (τ * (R q * L (q + 1)) + (19 * (S₀ + 1) + 2) * R (q + 1)) + 1) ^ 4

/-- THE MIDDLE OF A BALL FITS: its radius `τ` leaves the range of the factors free at the rim, and
`n q + 1` strides of the next step fit between the middle and the rim. -/
structure MiddleFits (L R : ℕ → ℕ) (s₀ S₀ τ : ℕ) (n : ℕ → ℕ) : Prop where
  lt : τ + 1 ≤ s₀
  steps : ∀ q, (19 * (S₀ + 1) + 2 + (n q + 1) * (18 * (S₀ + 1) + 3)) * R (q + 1) +
    τ * (R q * L (q + 1)) < s₀ * (R q * L (q + 1))

variable [∀ i, NeZero (L i)]

/-- The spacing of a step in spacings of the next finer lattice. -/
theorem spacing_eq_next (q : ℕ) :
    spacing L R q = ((R q : ℝ) * (L (q + 1) : ℝ)) / (scale L (q + 1 + 1) : ℝ) := by
  have hL : (L (q + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  unfold spacing
  rw [scale_cast_succ L (q + 1), mul_div_mul_right _ _ hL]

variable [∀ μ, NeZero (N μ)]

/-- THE NUMBERS OF THE STEPS ARE THOSE THAT THE INDUCTION OVER THE LEVELS ASKS, for sides and radii
that fit and numbers `θ` that fall fast enough. -/
theorem numbers_siteTower (hLR : SiteFits L R) {s₀ S₀ τ : ℕ} {n : ℕ → ℕ}
    (hM : MiddleFits L R s₀ S₀ τ n) {θ : ℕ → ℝ≥0∞} (hθ1 : ∀ i, θ i ≤ 1)
    (hθ : ∀ i, 16 * (kidsCount L R i : ℝ≥0∞) * matesCount R S₀ 1 (i + 1) * θ (i + 1) ^ 2 ≤ θ i)
    (A B : Finset (Site4D (side N L 0))) :
    Numbers (siteTower R A B s₀ S₀ : Cells (SiteCell N L T)) (fun i ↦ (τ : ℝ) * spacing L R i) θ
      (kidsCount L R) (matesCount R S₀ 1) (innerCount L R S₀ τ) n where
  le_one := hθ1
  kids := fun m ↦ card_siteKids_le m
  mates := fun y ↦ card_siteMates_le (r₀ := 1) rfl rfl y
  step := hθ
  marks := fun c ↦ by
    classical
    refine (Finset.card_le_card (t := Finset.univ.filter fun d : SiteCell N L T ↦
      d.step = c.step + 1 ∧
        dist (place N L (c.step + 1 + 1) (finer N L (c.step + 1) (siteOf c.kind))) d.pos ≤
          ((τ * (R c.step * L (c.step + 1)) + (19 * (S₀ + 1) + 2) * R (c.step + 1) : ℕ) : ℝ) /
            (scale L (c.step + 1 + 1) : ℝ)) fun x hx ↦ ?_).trans (card_siteCells_le _ _)
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hx).2
    have h3 : dist x c ≤ (τ : ℝ) * spacing L R c.step +
        (19 * (S₀ * spacing L R (c.step + 1) + ((1 : ℕ) : ℝ) * spacing L R (c.step + 1)) +
          2 * spacing L R (c.step + 1)) := h2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, ?_⟩
    rw [place_finer]
    rw [dist_comm] at h3
    refine h3.trans (le_of_eq ?_)
    rw [spacing_eq_next c.step]
    unfold spacing
    push_cast
    ring
  range := fun i ↦ by
    change (τ : ℝ) * spacing L R i + ((1 : ℕ) : ℝ) * spacing L R i ≤ (s₀ : ℝ) * spacing L R i
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM.lt) (spacing_pos hLR.pos i).le
  steps := fun i ↦ by
    change (τ : ℝ) * spacing L R i +
        (19 * (S₀ * spacing L R (i + 1) + ((1 : ℕ) : ℝ) * spacing L R (i + 1)) +
          2 * spacing L R (i + 1)) + ((n i : ℝ) + 1) *
        (18 * (S₀ * spacing L R (i + 1) + ((1 : ℕ) : ℝ) * spacing L R (i + 1)) +
          3 * spacing L R (i + 1)) < (s₀ : ℝ) * spacing L R i
    have h1 : (((19 * (S₀ + 1) + 2 + (n i + 1) * (18 * (S₀ + 1) + 3)) * R (i + 1) +
        τ * (R i * L (i + 1)) : ℕ) : ℝ) < ((s₀ * (R i * L (i + 1)) : ℕ) : ℝ) :=
      Nat.cast_lt.2 (hM.steps i)
    have h2 := div_lt_div_of_pos_right h1 (scale_pos (L := L) (i + 1 + 1))
    rw [spacing_eq_next i]
    unfold spacing
    refine lt_of_eq_of_lt ?_ (lt_of_lt_of_eq h2 ?_)
    · push_cast
      ring
    · push_cast
      ring

end StepNumbers

/-! ## 3. The effective weight splits, from two properties of the laws in one ball -/

section Exchange

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {N : Fin 4 → ℕ} {L : ℕ → ℕ}
  {T : ℕ} [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] {κ : SiteCell N L T → Type*}
  [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

/-- THE TWO PROPERTIES OF THE LAWS IN ONE BALL for two coarsest fields `W` and `W'`, with the
measures `σ` on the cells and the clean sets `cl`. At every good cell, that is, off `B` and for the
first step also off `A`: a ball is rarely rough, for every outside; and it is a bowl in charts of
its cells, whatever cells of it are known. -/
structure BallInputs (C : Cells (SiteCell N L T)) (σ : SiteCell N L T → Measure (Seat → G))
    (cl : SiteCell N L T → Set (SiteCell N L T → Seat → G)) (s : G → ℝ) (β : ℝ) (m a : ℕ → ℝ)
    (W W' : Link4D (side N L 0) → G) (κ : SiteCell N L T → Type*) [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (t Λ D e : ℕ → ℝ) (q : ℕ → ℝ≥0∞) : Prop where
  meas : ∀ c, MeasurableSet (cl c)
  read : ∀ c, ReadOff (X := fun _ : SiteCell N L T ↦ Seat → G) (C.reads c) (cl c)
  rare : ∀ y, Good C y → RareHere (X := fun _ : SiteCell N L T ↦ Seat → G) C σ cl
    (siteWeight s β m a W) y (q (C.lev y))
  rare' : ∀ y, Good C y → RareHere (X := fun _ : SiteCell N L T ↦ Seat → G) C σ cl
    (siteWeight s β m a W') y (q (C.lev y))
  bowls : Bowls (X := fun _ : SiteCell N L T ↦ Seat → G) C σ cl (logFactor s β m a W)
    (logFactor s β m a W') κ t Λ D e
  bowls' : Bowls (X := fun _ : SiteCell N L T ↦ Seat → G) C σ cl (logFactor s β m a W')
    (logFactor s β m a W) κ t Λ D e

/-- THE FOUR INPUTS OF THE EXCHANGE from the two properties in one ball: that a ball forgets the far
field follows from the finest lattice down. -/
theorem inputs_of_bowls {σ : SiteCell N L T → Measure (Seat → G)}
    [∀ c, IsProbabilityMeasure (σ c)] {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ)
    (hT : 0 < T) {R : ℕ → ℕ} (hLR : SiteFits L R) {A B : Finset (Site4D (side N L 0))}
    {W W' : Link4D (side N L 0) → G} (hW : ∀ ℓ, ℓ.1 ∉ B → W' ℓ = W ℓ) {s₀ S₀ τ : ℕ}
    (hs₀ : 1 ≤ s₀) (hS₀ : s₀ ≤ S₀) {n : ℕ → ℕ} (hM : MiddleFits L R s₀ S₀ τ n)
    {cl : SiteCell N L T → Set (SiteCell N L T → Seat → G)} {p q θ : ℕ → ℝ≥0∞}
    {Λ D e E : ℕ → ℝ} (hθ1 : ∀ i, θ i ≤ 1)
    (hθ : ∀ i, 16 * (kidsCount L R i : ℝ≥0∞) * matesCount R S₀ 1 (i + 1) * θ (i + 1) ^ 2 ≤ θ i)
    (hq : ∀ i, q i ≤ θ i ^ 3)
    (hN : BallNumbers θ p (matesCount R S₀ 1) (innerCount L R S₀ τ) n Λ D e E)
    (h : BallInputs (siteTower R A B s₀ S₀) σ cl s β m a W W' κ
      (fun i ↦ (τ : ℝ) * spacing L R i) Λ D e q) :
    Inputs (siteTower R A B s₀ S₀) σ cl s β m a W W' p q := by
  have hC : (siteTower R A B s₀ S₀ : Cells (SiteCell N L T)).Sits :=
    siteCells_sits hLR.pos hLR.ratio (fun x y ↦ Metric.infDist_le_infDist_add_dist)
      (fun x y ↦ Metric.infDist_le_infDist_add_dist) (by exact_mod_cast hs₀)
      (by exact_mod_cast hS₀) (le_of_eq Nat.cast_one.symm)
  have hS : (siteTower R A B s₀ S₀ : Cells (SiteCell N L T)).r ≤
      21 * (siteTower R A B s₀ S₀ : Cells (SiteCell N L T)).S := by
    change ((1 : ℕ) : ℝ) ≤ 21 * (S₀ : ℝ)
    have h1 : (1 : ℝ) ≤ S₀ := by exact_mod_cast hs₀.trans hS₀
    push_cast
    linarith
  have hlev : ∀ y, (siteTower R A B s₀ S₀ : Cells (SiteCell N L T)).lev y ≤ T := fun y ↦ y.lt.le
  have hP := site_logPair (T := T) hs β m a hT hLR (A := A) (fun ℓ hℓ ↦ (hW ℓ hℓ).symm)
    h.meas h.read
  have hN' := numbers_siteTower (N := N) (T := T) hLR hM hθ1 hθ A B
  have hw := prod_expo_logFactor (T := T) hs β m a W
  have hw' := prod_expo_logFactor (T := T) hs β m a W'
  have hr := h.rare
  have hr' := h.rare'
  rw [← hw] at hr
  rw [← hw'] at hr'
  have key := forgetsHere_of_bowls hC hS hlev hP hN' hN hq hr hr' h.bowls h.bowls'
  rw [hw, hw'] at key
  exact ⟨h.meas, h.read, rareAt_iff.2 fun c hc ↦ h.rare c (good_of_free hC hc),
    rareAt_iff.2 fun c hc ↦ h.rare' c (good_of_free hC hc),
    forgetsAt_iff.2 fun c hc ↦ (key c (good_of_free hC hc)).1,
    forgetsAt_iff.2 fun c hc ↦ (key c (good_of_free hC hc)).2⟩

/-- **THE EFFECTIVE WEIGHT OF THE COARSEST FIELD SPLITS ACROSS A CLEAN LAYER, FROM TWO PROPERTIES
OF THE LAWS IN ONE BALL.** `T` block steps with random frames over Wilson's weight; `effWeight` is
the integral over all finer links and all frames. Four coarsest fields agree off `A` and `B`, where
they are one field `V₀₀`. For every pair of coarsest fields `W`, `W'` that are `V₀₀` there and
differ from each other only next to `B`, there are probability measures on the cells that give the
effective weight, and clean sets, such that at both fields a ball is rarely rough, for every
outside, and is a bowl in charts. Then the mixed difference of the logarithm of the effective weight
falls exponentially with the distance of `A` and `B`. No hypothesis compares two laws beyond a
ball. -/
theorem effWeight_exchange_of_bowls {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ)
    {R : ℕ → ℕ} (hLR : SiteFits L R) (hT : 0 < T) (ha : 0 < a 0) {c : ℝ} (hc : 0 < c)
    (hpath : ShortPaths s c) {A B : Finset (Site4D (side N L 0))} (hA : A.Nonempty)
    {V₀₀ V₁₀ V₀₁ V₁₁ : Link4D (side N L 0) → G}
    (h1 : ∀ ℓ, ℓ.1 ∉ A → V₁₀ ℓ = V₀₀ ℓ) (h1' : ∀ ℓ, ℓ.1 ∉ A → V₁₁ ℓ = V₀₁ ℓ)
    (h2 : ∀ ℓ, ℓ.1 ∉ B → V₀₁ ℓ = V₀₀ ℓ) (h2' : ∀ ℓ, ℓ.1 ∉ B → V₁₁ ℓ = V₁₀ ℓ) {s₀ S₀ τ : ℕ}
    (hs₀ : 1 ≤ s₀) (hS₀ : s₀ ≤ S₀) {n : ℕ → ℕ} (hM : MiddleFits L R s₀ S₀ τ n)
    {p q : ℕ → ℝ≥0∞} {θ : ℕ → ℝ≥0} {Λ D e E : ℕ → ℝ} (hθ1 : ∀ i, θ i ≤ 1)
    (hθ : ∀ i, 16 * (kidsCount L R i : ℝ≥0) * matesCount R S₀ 1 (i + 1) * θ (i + 1) ^ 2 ≤ θ i)
    (hq : ∀ i, q i ≤ (θ i : ℝ≥0∞) ^ 3)
    (hN : BallNumbers (fun i ↦ (θ i : ℝ≥0∞)) p (matesCount R S₀ 1) (innerCount L R S₀ τ) n Λ D e E)
    (hin : ∀ W W' : Link4D (side N L 0) → G, (∀ ℓ, ℓ.1 ∉ A → ℓ.1 ∉ B → W ℓ = V₀₀ ℓ) →
      (∀ ℓ, ℓ.1 ∉ B → W' ℓ = W ℓ) → ∃ (σ : SiteCell N L T → Measure (Seat → G))
        (cl : SiteCell N L T → Set (SiteCell N L T → Seat → G)),
          (∀ c, IsProbabilityMeasure (σ c)) ∧ Gives σ s β m a ∧
            BallInputs (siteTower R A B s₀ S₀) σ cl s β m a W W' κ
              (fun i ↦ (τ : ℝ) * spacing L R i) Λ D e q) {n₀ : ℕ}
    (hAB : ∀ b ∈ B, ∀ a' ∈ A, (n₀ + 1) * siteStride L R S₀ + siteMargin L R S₀ <
      dist (place N L 0 a') (place N L 0 b)) :
    |Real.log (effWeight s β m a T V₁₁) - Real.log (effWeight s β m a T V₁₀) -
      Real.log (effWeight s β m a T V₀₁) + Real.log (effWeight s β m a T V₀₀)| ≤
        16 * (a 0 * c * A.card) * siteBound R S₀ θ A.card n₀ := by
  refine effWeight_exchange_sites hs β m a hLR hT ha hc hpath hA h1 h1' h2 h2' hs₀ hS₀
    (fun W W' hW hW' ↦ ?_) hN.le_cube hq hθ1 hθ hAB
  obtain ⟨σ, cl, hσ, hg, hI⟩ := hin W W' hW hW'
  exact ⟨σ, cl, hσ, hg, inputs_of_bowls hs β m a hT hLR hW' hs₀ hS₀ hM
    (fun i ↦ by exact_mod_cast hθ1 i) (fun i ↦ by exact_mod_cast hθ i) hq hN hI⟩

end Exchange

end

end Aperanton.EffectiveWeightOfATowerFromBowls4D
