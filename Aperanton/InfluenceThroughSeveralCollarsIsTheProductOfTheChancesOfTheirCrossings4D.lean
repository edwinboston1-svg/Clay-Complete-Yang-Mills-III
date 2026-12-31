/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.IndependentLinksWithLocalCostsOfRoughLinksFadeExponentiallyAtAnyOutside4D
import Mathlib.MeasureTheory.Order.Group.Lattice

/-!
# The influence through several collars is the product of the chances of their crossings

Namespace
`Aperanton.InfluenceThroughSeveralCollarsIsTheProductOfTheChancesOfTheirCrossings4D`.

## What it binds

The laws of root 2885: links with laws `ν i`, terms with factors `E t` between `ω > 0` and one
that read the links of `rd t`, the law `costLaw ν E` with its mean `costMean ν E`, rough values
`bad i`. `hgt y i`: the height of the link `i` from the link `y`. `Collars`: for each index `s` of
the finite set `σ` the part `inn s` inside of a collar, its middle layer `mid s`, which holds every
neighbour of the inside that is not inside, and the set `col s`, which holds every link up to the
height `n + 1` from the middle layer; two collars have no common link. `Crossed`: the cluster of
rough links of a link of the middle layer reaches the height `n`. `CollarLaw`: in the collars a
factor is one at a field that is rough at none of its links and a link is rough with the chance at
most `δ ^ 2 / 2`. AT THE LINKS INSIDE, BETWEEN AND OUTSIDE OF THE COLLARS NOTHING IS ASKED but the
bounds of the factors: the laws there may sit on rough values and the factors may take any value
between `ω` and one.

## What it proves

1. `measurePreserving_glueOn`, `lintegral_costLaw_held`: two independent copies glued along a set of
   links are one copy, so an integral is the mean of the integrals with the values outside of a set
   held at any field.
2. `lintegral_crossed_le`: ONE COLLAR IS CROSSED, next to any nonnegative function that does not
   read its links, with at most the chance
   `crossChance Δ m δ v = v · 2 · 2 ^ (Δ + 1) (2 ^ (Δ + 1) δ) ^ m`, `v` the number of links of its
   middle layer.
3. `lintegral_all_crossed_le`: ALL COLLARS ARE CROSSED, next to any nonnegative function that does
   not read them, with at most the product of these chances.
4. `costPair_swapOn_of_not_crossed`: the exchange of two copies inside ONE uncrossed collar keeps
   every factor, whatever stands inside.
5. THE INFLUENCE (`abs_costMean_sub_le_of_collars`): two laws that are the same inside of and in the
   collars give a function `f` that reads links inside of all collars means that differ by at most
   `2 M ∏ s ∈ σ, crossChance Δ m δ (mid s).card`, `M` the size of `f`.
6. THE COVARIANCE of such a function `f` and a function `g` that reads links outside of all collars
   is at most `2 M ∏ s ∈ σ, crossChance Δ m δ (mid s).card` times the mean of `|g|`
   (`abs_costCov_le_mean_of_collars`), times the root of the variance of `g`
   (`abs_costCov_le_sqrt_of_collars`: of the two variances one stays, the collars stand in the place
   of the other), times the size of `g` (`abs_costCov_le_of_collars`).

## The proof

Two copies are drawn. If one collar is not crossed by the cluster of the links that are rough in one
of the copies, the two copies are exchanged on the inside of this collar with the clusters of its
middle layer and the links that share a term with them: a term with a link of this set is exchanged
whole, whatever its value is, and a term next to it is clean and costs nothing before and after. So
the integral of a function that changes its sign under the exchange is carried by the pairs that
cross every collar; a bound of this function that does not read the collars stays under the
integral. The crossings are estimated one after another: with all links outside of one collar held
at any values the law of its links is again a law with local costs, clean below the height `n` from
every link of the middle layer, and the parent root gives the chance of the crossing from one link.

## The row

Root 2885 has the influence of data above a height `n` when every link below it is clean and
rarely rough: one rough region inside stops the estimate there. Here rough regions may stand inside
and between the collars, and every clean collar gives its own factor.

## The constants at the values the hypotheses force

For the coarse plaquettes of a block step `a = 6` and `Δ ≤ 361`; with rough values at a fixed
distance `δ ^ 2 = 2 exp (- c₁ κ)`, and with a cost of the charge `c κ` the width `n` of a collar is
of the order `(c / c₁) log (c / c₁)`, a number. AGAINST THE QUANTITY IT IS USED WITH: a collar with
`v` links in its middle layer gives a factor below `κ ^ (- s)` as soon as
`m c₁ κ / 2 ≥ s log κ + log v + 253 (m + 1)`.

## The controls

No collar: the bound is twice the size of the function. One collar whose inside is the set `A₀`: the
parent root with the number of links of the middle layer in the place of `2 ^ ((Δ + 1) |A₀|)`. A
link inside whose law sits on one rough value: the bounds are unchanged. The forged claim leaves the
factor two out of the influence.

## The field it works towards

The member of the class of a level that reads far data (the first derivative at one link changes by
at most a power of the inverse sharpness for each clean collar between the link and the change), for
the logarithm of the normaliser of a step with an explicit cost of its coarse plaquettes, at every
outside; with it the class of the levels of the ladder with an explicit cost, and through the chart
modulus of the weight of every level the first clause of the statement on annulus orders (root
2371), the second premise of the end theorem of SU(2) (root 2769).

## The names it supplies

`glueOn`; `glueOn_of_mem`; `glueOn_of_notMem`; `heldCost`; `measurable_glueOn`;
`measurable_glueOn_right`; `held_localCosts`; `held_cleanUpTo`; `measurePreserving_glueOn`;
`cluster_congr_low`; `CrossNumbers`; `crossNumbers_pair`; `lintegral_costLaw`;
`lintegral_costLaw_held`; `lintegral_reach_le`; `Crossed`; `crossed_congr`; `Collars`;
`crossChance`; `crossChance_nonneg`; `lintegral_crossed_le`; `lintegral_all_crossed_le`;
`setIntegral_all_crossed_le`; `innerPart`; `lt_of_mem_innerPart`; `mid_subset_innerPart`;
`innerPart_closed`; `exists_le_of_mem_hullOf`; `hullOf_innerPart_subset`;
`costPair_swapOn_of_not_crossed`; `abs_integral_exchange_le`; `CollarLaw`;
`setIntegral_all_crossed_pair_le`; `exchangeSet`; `exists_exchangeSet`;
`abs_integral_pair_le_of_collars`; `abs_costMean_sub_le_of_collars`;
`abs_costCov_le_mean_of_collars`; `abs_costCov_le_of_collars`; `costMean_abs_le_sqrt`;
`abs_costCov_le_sqrt_of_collars`.

## The domain of the statements

Every finite set of links and terms, every measurable space of values, every family of probability
laws, every family of measurable factors between a positive number and one, every finite family of
collars.
-/

namespace Aperanton.InfluenceThroughSeveralCollarsIsTheProductOfTheChancesOfTheirCrossings4D

open MeasureTheory Finset Function
open scoped ENNReal
open Aperanton.IndependentLinksWithLocalCostsOfRoughLinksFadeExponentiallyAtAnyOutside4D

noncomputable section
/-! ### 1. Two fields glued along a set of links -/

section Glue

variable {ι T S : Type*} [DecidableEq ι]

/-- **(1) `glueOn`.** The field with the values of `z` on the set `X` and those of `x`
    elsewhere. -/
def glueOn (X : Finset ι) (x z : ι → S) : ι → S := fun i ↦ if i ∈ X then z i else x i

theorem glueOn_of_mem {X : Finset ι} {i : ι} (hi : i ∈ X) (x z : ι → S) :
    glueOn X x z i = z i := by
  unfold glueOn
  simp [hi]

theorem glueOn_of_notMem {X : Finset ι} {i : ι} (hi : i ∉ X) (x z : ι → S) :
    glueOn X x z i = x i := by
  unfold glueOn
  simp [hi]

/-- **(1) `heldCost`.** The factors with the values outside the set `X` held at those of `x`. -/
def heldCost (E : T → (ι → S) → ℝ) (X : Finset ι) (x : ι → S) (t : T) (z : ι → S) : ℝ :=
  E t (glueOn X x z)

variable [MeasurableSpace S]

theorem measurable_glueOn (X : Finset ι) :
    Measurable fun p : (ι → S) × (ι → S) ↦ glueOn X p.1 p.2 := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  by_cases hi : i ∈ X
  · simp only [glueOn_of_mem hi]
    exact (measurable_pi_apply i).comp measurable_snd
  · simp only [glueOn_of_notMem hi]
    exact (measurable_pi_apply i).comp measurable_fst

theorem measurable_glueOn_right (X : Finset ι) (x : ι → S) : Measurable (glueOn X x) :=
  (measurable_glueOn X).comp measurable_prodMk_left

variable {rd : T → Finset ι} {nb : ι → Finset ι} {E : T → (ι → S) → ℝ} {ω : ℝ}
  {bad : ι → Set S} {lev : ι → ℕ} {n a : ℕ}

/-- The factors with held values lie between the same bounds and read the same links. -/
theorem held_localCosts (hE : LocalCosts rd E ω) (X : Finset ι) (x : ι → S) :
    LocalCosts rd (heldCost E X x) ω where
  meas t := (hE.meas t).comp (measurable_glueOn_right X x)
  reads t z z' h := hE.reads t _ _ fun i hi ↦ by
    by_cases hX : i ∈ X
    · rw [glueOn_of_mem hX, glueOn_of_mem hX, h i hi]
    · rw [glueOn_of_notMem hX, glueOn_of_notMem hX]
  le_one t z := hE.le_one t _
  ge t z := hE.ge t _

variable [Fintype T]

omit [MeasurableSpace S] in
/-- **(1) Held values do not dirty the terms up to the height `n`** when the set `X` holds every
    link up to the height `n + 1`: whatever the values outside `X` are. -/
theorem held_cleanUpTo (hT : TermsNear rd nb a) (hl : ∀ i, ∀ j ∈ nb i, lev j ≤ lev i + 1)
    (hc : CleanUpTo rd E bad lev n) {X : Finset ι} (hX : ∀ i, lev i ≤ n + 1 → i ∈ X)
    (x : ι → S) : CleanUpTo rd (heldCost E X x) bad lev n := by
  rintro t z ⟨i, hi, hin⟩ hz
  refine hc t _ ⟨i, hi, hin⟩ fun j hj ↦ ?_
  have h1 : j ∈ nb i := hT.two t t i i j hi hi hi hj
  rw [glueOn_of_mem (hX j ((hl i j h1).trans (Nat.succ_le_succ hin)))]
  exact hz j hj

variable [Fintype ι]

/-- **(1) TWO INDEPENDENT COPIES GLUED ALONG A SET OF LINKS ARE ONE COPY.** -/
theorem measurePreserving_glueOn (μ : ι → Measure S) [∀ i, IsProbabilityMeasure (μ i)]
    (X : Finset ι) :
    MeasurePreserving (fun p : (ι → S) × (ι → S) ↦ glueOn X p.1 p.2)
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
  have h1 : ∀ i, MeasurePreserving (fun q : S × S ↦ if i ∈ X then q.2 else q.1)
      ((μ i).prod (μ i)) (μ i) := by
    intro i
    by_cases hi : i ∈ X
    · simp only [hi, ↓reduceIte]
      exact measurePreserving_snd
    · simp only [hi, ↓reduceIte]
      exact measurePreserving_fst
  exact (measurePreserving_pi (fun i ↦ (μ i).prod (μ i)) μ h1).comp
    (MeasurePreserving.symm (MeasurableEquiv.arrowProdEquivProdArrow S S ι)
      (measurePreserving_arrowProdEquivProdArrow S S ι μ μ))

end Glue

/-! ### 2. The chance of one crossing, whatever the links outside the collar are -/

section Crossing

variable {ι T S : Type*} [Fintype ι] {nb : ι → Finset ι} {lev : ι → ℕ} {A₀ : Finset ι} {n : ℕ}

/-- The cluster of the height `n` reads the rough set at the links up to the height `n` alone. -/
theorem cluster_congr_low {D D' : Finset ι} (h : ∀ i, lev i ≤ n → (i ∈ D' ↔ i ∈ D)) :
    cluster nb lev A₀ n D' = cluster nb lev A₀ n D := by
  apply Subset.antisymm
  · exact cluster_minimal subset_cluster fun i hi j hj hD hk ↦
      cluster_closed hi hj ((h j hk).1 hD) hk
  · exact cluster_minimal subset_cluster fun i hi j hj hD hk ↦
      cluster_closed hi hj ((h j hk).2 hD) hk

variable [DecidableEq ι] [Fintype T] [MeasurableSpace S] {rd : T → Finset ι}
  {E : T → (ι → S) → ℝ} {ω δ : ℝ} {bad : ι → Set S} {a Δ K m : ℕ} {μ : ι → Measure S}
  [∀ i, IsProbabilityMeasure (μ i)]

/-- **(2) `CrossNumbers`.** THE NUMBERS OF ONE CROSSING: links in heights, terms with bounded
    overlaps, factors between `ω` and one with `δ ^ (2 K) ≤ ω ^ a`, and a height `n` at which the
    growth `(1 + 1 / (2 K)) ^ (n - m)` is above the number of links up to it. -/
structure CrossNumbers (rd : T → Finset ι) (nb : ι → Finset ι) (lev : ι → ℕ) (A₀ : Finset ι)
    (a n Δ K m : ℕ) (bad : ι → Set S) (ω δ : ℝ) : Prop where
  terms : TermsNear rd nb a
  levels : Levels nb lev A₀ Δ
  meas_bad : ∀ i, MeasurableSet (bad i)
  cost_pos : 0 < ω
  cost_le : ω ≤ 1
  dev_pos : 0 < δ
  dev_le : 2 ^ (Δ + 1) * δ ≤ 1 / 2
  cost_dev : δ ^ (2 * K) ≤ ω ^ a
  one_le : 1 ≤ m
  le_height : m ≤ n
  growth : (2 * K) ^ (n - m) * (univ.filter fun i ↦ lev i ≤ n).card < (2 * K + 1) ^ (n - m)

/-- The numbers of two copies of a law with its own factors. -/
theorem crossNumbers_pair (hr : RareRough rd nb lev A₀ a n Δ K m bad ω δ) :
    CrossNumbers rd nb lev A₀ a n Δ K m (badPair bad) (ω * ω) δ where
  terms := hr.terms
  levels := hr.levels
  meas_bad := measurableSet_badPair hr.meas_bad
  cost_pos := mul_pos hr.cost_pos hr.cost_pos
  cost_le := (mul_le_of_le_one_left hr.cost_pos.le hr.cost_le).trans hr.cost_le
  dev_pos := hr.dev_pos
  dev_le := hr.dev_le
  cost_dev := hr.cost_dev
  one_le := hr.one_le
  le_height := hr.le_height
  growth := hr.growth

omit [DecidableEq ι] [∀ i, IsProbabilityMeasure (μ i)] in
/-- The integral of a function with values in `[0, ∞]` under the law with the costs. -/
theorem lintegral_costLaw (hE : LocalCosts rd E ω) {F : (ι → S) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂costLaw μ E = ∫⁻ z, (∏ t, ENNReal.ofReal (E t z)) * F z ∂Measure.pi μ := by
  unfold costLaw
  exact lintegral_withDensity_eq_lintegral_mul _ hE.measurable_prod hF

/-- **(2) AN INTEGRAL IS THE MEAN OF THE INTEGRALS WITH THE VALUES OUTSIDE OF A SET HELD.** -/
theorem lintegral_costLaw_held (hE : LocalCosts rd E ω) (X : Finset ι) {F : (ι → S) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ z, F z ∂costLaw μ E =
      ∫⁻ x, ∫⁻ z, F (glueOn X x z) ∂costLaw μ (heldCost E X x) ∂Measure.pi μ := by
  have h1 : Measurable fun z ↦ (∏ t, ENNReal.ofReal (E t z)) * F z := hE.measurable_prod.mul hF
  have h2 : Measurable fun q : (ι → S) × (ι → S) ↦
      (∏ t, ENNReal.ofReal (E t (glueOn X q.1 q.2))) * F (glueOn X q.1 q.2) :=
    h1.comp (measurable_glueOn X)
  rw [lintegral_costLaw hE hF, ← (measurePreserving_glueOn μ X).lintegral_comp h1,
    lintegral_prod _ h2.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  have h3 : Measurable fun z ↦ F (glueOn X x z) := hF.comp (measurable_glueOn_right X x)
  rw [lintegral_costLaw (held_localCosts hE X x) h3]
  rfl

/-- **(2) `lintegral_reach_le`.** ONE CROSSING NEXT TO ANY FUNCTION THAT DOES NOT READ THE SET `X`:
    when `X` holds every link up to the height `n + 1`, the integral of such a function over the
    fields whose cluster reaches the height `n` is at most the chance
    `2 · 2 ^ ((Δ + 1) |A₀|) (2 ^ (Δ + 1) δ) ^ m` times its whole integral. -/
theorem lintegral_reach_le (hE : LocalCosts rd E ω)
    (hr : CrossNumbers rd nb lev A₀ a n Δ K m bad ω δ) (hc : CleanUpTo rd E bad lev n)
    (hε : ∀ i, lev i ≤ n → μ i (bad i) ≤ ENNReal.ofReal (δ ^ 2)) {X : Finset ι}
    (hX : ∀ i, lev i ≤ n + 1 → i ∈ X) {F : (ι → S) → ℝ≥0∞} (hF : Measurable F)
    (hFX : ∀ x z, F (glueOn X x z) = F x) :
    ∫⁻ z in {z | ∃ i ∈ cluster nb lev A₀ n (badSet bad z), n ≤ lev i}, F z ∂costLaw μ E ≤
      ENNReal.ofReal (2 * 2 ^ ((Δ + 1) * A₀.card) * (2 ^ (Δ + 1) * δ) ^ m) *
        ∫⁻ z, F z ∂costLaw μ E := by
  set R : Set (ι → S) := {z | ∃ i ∈ cluster nb lev A₀ n (badSet bad z), n ≤ lev i} with hRdef
  have hR : MeasurableSet R :=
    measurableSet_badSet hr.meas_bad fun D ↦ ∃ i ∈ cluster nb lev A₀ n D, n ≤ lev i
  have hδ := hr.dev_pos
  set c : ℝ := 2 * 2 ^ ((Δ + 1) * A₀.card) * (2 ^ (Δ + 1) * δ) ^ m with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hRX : ∀ x z, glueOn X x z ∈ R ↔ z ∈ R := by
    intro x z
    have h1 : cluster nb lev A₀ n (badSet bad (glueOn X x z)) =
        cluster nb lev A₀ n (badSet bad z) := cluster_congr_low fun i hi ↦ by
      rw [mem_badSet, mem_badSet, glueOn_of_mem (hX i (hi.trans n.le_succ))]
    rw [hRdef, Set.mem_ofPred_eq, Set.mem_ofPred_eq, h1]
  rw [← lintegral_indicator hR, lintegral_costLaw_held hE X (hF.indicator hR),
    lintegral_costLaw_held hE X hF, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x ↦ ?_
  have e1 : ∀ z, R.indicator F (glueOn X x z) = R.indicator (fun _ ↦ F x) z := by
    intro z
    by_cases hz : z ∈ R
    · rw [Set.indicator_of_mem ((hRX x z).2 hz), Set.indicator_of_mem hz, hFX]
    · rw [Set.indicator_of_notMem fun h ↦ hz ((hRX x z).1 h), Set.indicator_of_notMem hz]
  simp_rw [e1, hFX]
  rw [lintegral_indicator_const hR, lintegral_const]
  have hEx := held_localCosts hE X x
  have : IsFiniteMeasure (costLaw μ (heldCost E X x)) := hEx.isFiniteMeasure
  have h1 := costLaw_reach_le (μ := μ) hr.meas_bad hEx hr.cost_pos hr.cost_le hr.terms hr.levels
    (held_cleanUpTo hr.terms hr.levels.step hc hX x) hr.dev_pos hr.dev_le hr.cost_dev hε
    hr.one_le hr.le_height le_rfl hr.growth
  have h2 : costLaw μ (heldCost E X x) R ≤
      ENNReal.ofReal c * costLaw μ (heldCost E X x) Set.univ := by
    rw [← ofReal_measureReal, ← ofReal_measureReal, ← ENNReal.ofReal_mul hc0]
    exact ENNReal.ofReal_le_ofReal h1
  refine (mul_le_mul_right h2 (F x)).trans (le_of_eq ?_)
  ring

end Crossing

/-! ### 3. Several collars are crossed one after another -/

section Collars

variable {ι T S κ : Type*} [Fintype ι] {nb : ι → Finset ι} {hgt : ι → ι → ℕ} {n : ℕ}

/-- **(3) `Crossed`.** A COLLAR IS CROSSED when the cluster of rough links of a link of its middle
    layer `mid` reaches the height `n`, the heights being taken from that link. -/
def Crossed (nb : ι → Finset ι) (hgt : ι → ι → ℕ) (n : ℕ) (mid D : Finset ι) : Prop :=
  ∃ y ∈ mid, ∃ i ∈ cluster nb (hgt y) {y} n D, n ≤ hgt y i

/-- A crossing reads the rough set at the links up to the height `n` from the middle layer. -/
theorem crossed_congr {mid D D' : Finset ι}
    (h : ∀ y ∈ mid, ∀ i, hgt y i ≤ n → (i ∈ D' ↔ i ∈ D)) :
    Crossed nb hgt n mid D' ↔ Crossed nb hgt n mid D := by
  constructor
  · rintro ⟨y, hy, hi⟩
    exact ⟨y, hy, by rwa [cluster_congr_low (h y hy)] at hi⟩
  · rintro ⟨y, hy, hi⟩
    exact ⟨y, hy, by rwa [cluster_congr_low (h y hy)]⟩

/-- **(3) `Collars`.** THE COLLARS of the index set `σ`: `inn s` is the part inside of the middle
    layer of the collar `s`, `mid s` its middle layer, which holds every neighbour of the inside
    that is not inside; `col s` holds every link up to the height `n + 1` from the middle layer; two
    collars have no common link. Nothing is asked of the links between the collars. -/
structure Collars (nb : ι → Finset ι) (hgt : ι → ι → ℕ) (n : ℕ) (σ : Finset κ)
    (inn mid col : κ → Finset ι) : Prop where
  border : ∀ s ∈ σ, ∀ i ∈ inn s, ∀ j ∈ nb i, j ∈ inn s ∨ j ∈ mid s
  within : ∀ s ∈ σ, ∀ y ∈ mid s, ∀ i, hgt y i ≤ n + 1 → i ∈ col s
  apart : ∀ s ∈ σ, ∀ s' ∈ σ, s ≠ s' → Disjoint (col s) (col s')

variable [DecidableEq ι] [Fintype T] [MeasurableSpace S] {rd : T → Finset ι}
  {E : T → (ι → S) → ℝ} {ω δ : ℝ} {bad : ι → Set S} {a Δ K m : ℕ} {μ : ι → Measure S}
  [∀ i, IsProbabilityMeasure (μ i)]

/-- **(3) `crossChance`.** The chance of the crossing of one collar with `v` links in its middle
    layer. -/
def crossChance (Δ m : ℕ) (δ : ℝ) (v : ℕ) : ℝ :=
  v * (2 * 2 ^ (Δ + 1) * (2 ^ (Δ + 1) * δ) ^ m)

theorem crossChance_nonneg (hδ : 0 ≤ δ) (v : ℕ) : 0 ≤ crossChance Δ m δ v := by
  unfold crossChance
  positivity

/-- **(3) ONE COLLAR IS CROSSED WITH A SMALL CHANCE, WHATEVER HAPPENS OUTSIDE OF IT**: next to any
    function that does not read the links of the collar. -/
theorem lintegral_crossed_le (hE : LocalCosts rd E ω) {mid X : Finset ι}
    (hb : ∀ i, MeasurableSet (bad i))
    (hr : ∀ y ∈ mid, CrossNumbers rd nb (hgt y) {y} a n Δ K m bad ω δ)
    (hc : ∀ y ∈ mid, CleanUpTo rd E bad (hgt y) n)
    (hε : ∀ y ∈ mid, ∀ i, hgt y i ≤ n → μ i (bad i) ≤ ENNReal.ofReal (δ ^ 2))
    (hX : ∀ y ∈ mid, ∀ i, hgt y i ≤ n + 1 → i ∈ X) {F : (ι → S) → ℝ≥0∞} (hF : Measurable F)
    (hFX : ∀ x z, F (glueOn X x z) = F x) :
    ∫⁻ z in {z | Crossed nb hgt n mid (badSet bad z)}, F z ∂costLaw μ E ≤
      ENNReal.ofReal (crossChance Δ m δ mid.card) * ∫⁻ z, F z ∂costLaw μ E := by
  have h1 : {z | Crossed nb hgt n mid (badSet bad z)} ⊆ ⋃ y ∈ mid,
      {z | ∃ i ∈ cluster nb (hgt y) {y} n (badSet bad z), n ≤ hgt y i} := by
    rintro z ⟨y, hy, hi⟩
    exact Set.mem_iUnion₂.2 ⟨y, hy, hi⟩
  rw [← withDensity_apply F (measurableSet_badSet hb fun D ↦ Crossed nb hgt n mid D)]
  refine (measure_mono h1).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have h2 : ∀ y ∈ mid, (costLaw μ E).withDensity F
      {z | ∃ i ∈ cluster nb (hgt y) {y} n (badSet bad z), n ≤ hgt y i} ≤
      ENNReal.ofReal (2 * 2 ^ (Δ + 1) * (2 ^ (Δ + 1) * δ) ^ m) * ∫⁻ z, F z ∂costLaw μ E := by
    intro y hy
    rw [withDensity_apply F
      (measurableSet_badSet hb fun D ↦ ∃ i ∈ cluster nb (hgt y) {y} n D, n ≤ hgt y i)]
    have h3 := lintegral_reach_le hE (hr y hy) (hc y hy) (hε y hy) (hX y hy) hF hFX
    rwa [card_singleton, mul_one] at h3
  refine (sum_le_sum h2).trans ?_
  rw [sum_const, nsmul_eq_mul, ← mul_assoc]
  unfold crossChance
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

variable {σ : Finset κ} {inn mid col : κ → Finset ι}

/-- **(3) `lintegral_all_crossed_le`.** ALL COLLARS ARE CROSSED WITH AT MOST THE PRODUCT OF THE
    CHANCES, next to any function that does not read them: whatever the laws, the factors and the
    rough values between the collars are. -/
theorem lintegral_all_crossed_le (hE : LocalCosts rd E ω) (hC : Collars nb hgt n σ inn mid col)
    (hδ : 0 ≤ δ) (hb : ∀ i, MeasurableSet (bad i))
    (hr : ∀ s ∈ σ, ∀ y ∈ mid s, CrossNumbers rd nb (hgt y) {y} a n Δ K m bad ω δ)
    (hc : ∀ s ∈ σ, ∀ y ∈ mid s, CleanUpTo rd E bad (hgt y) n)
    (hε : ∀ s ∈ σ, ∀ y ∈ mid s, ∀ i, hgt y i ≤ n → μ i (bad i) ≤ ENNReal.ofReal (δ ^ 2))
    {F : (ι → S) → ℝ≥0∞} (hF : Measurable F)
    (hFX : ∀ s ∈ σ, ∀ x z, F (glueOn (col s) x z) = F x) :
    ∫⁻ z in {z | ∀ s ∈ σ, Crossed nb hgt n (mid s) (badSet bad z)}, F z ∂costLaw μ E ≤
      ENNReal.ofReal (∏ s ∈ σ, crossChance Δ m δ (mid s).card) * ∫⁻ z, F z ∂costLaw μ E := by
  classical
  have key : ∀ τ ⊆ σ,
      ∫⁻ z in {z | ∀ s ∈ τ, Crossed nb hgt n (mid s) (badSet bad z)}, F z ∂costLaw μ E ≤
        ENNReal.ofReal (∏ s ∈ τ, crossChance Δ m δ (mid s).card) *
          ∫⁻ z, F z ∂costLaw μ E := by
    intro τ
    induction τ using Finset.induction_on with
    | empty =>
      intro _
      simp
    | insert s τ hs ih =>
      intro hτ
      have hsσ : s ∈ σ := hτ (mem_insert_self s τ)
      have hτσ : τ ⊆ σ := (subset_insert s τ).trans hτ
      set Q : Set (ι → S) := {z | ∀ s' ∈ τ, Crossed nb hgt n (mid s') (badSet bad z)} with hQdef
      have hQ : MeasurableSet Q :=
        measurableSet_badSet hb fun D ↦ ∀ s' ∈ τ, Crossed nb hgt n (mid s') D
      have hQX : ∀ x z, glueOn (col s) x z ∈ Q ↔ x ∈ Q := by
        intro x z
        change (∀ s' ∈ τ, Crossed nb hgt n (mid s') (badSet bad (glueOn (col s) x z))) ↔
          ∀ s' ∈ τ, Crossed nb hgt n (mid s') (badSet bad x)
        refine forall₂_congr fun s' hs' ↦ crossed_congr fun y hy i hi ↦ ?_
        have h1 : i ∈ col s' := hC.within s' (hτσ hs') y hy i (hi.trans n.le_succ)
        have h2 : i ∉ col s := fun h3 ↦ disjoint_left.1
          (hC.apart s hsσ s' (hτσ hs') fun h4 ↦ hs (h4 ▸ hs')) h3 h1
        rw [mem_badSet, mem_badSet, glueOn_of_notMem h2]
      have h1 : {z | ∀ s' ∈ insert s τ, Crossed nb hgt n (mid s') (badSet bad z)} =
          Q ∩ {z | Crossed nb hgt n (mid s) (badSet bad z)} := by
        ext z
        rw [Set.inter_comm]
        exact forall_mem_insert s τ fun s' ↦ Crossed nb hgt n (mid s') (badSet bad z)
      have h2 : ∀ x z, Q.indicator F (glueOn (col s) x z) = Q.indicator F x := by
        intro x z
        by_cases hx : x ∈ Q
        · rw [Set.indicator_of_mem ((hQX x z).2 hx), Set.indicator_of_mem hx, hFX s hsσ]
        · rw [Set.indicator_of_notMem fun h ↦ hx ((hQX x z).1 h), Set.indicator_of_notMem hx]
      have h3 := lintegral_crossed_le hE hb (hr s hsσ) (hc s hsσ) (hε s hsσ)
        (hC.within s hsσ) (hF.indicator hQ) h2
      rw [setLIntegral_indicator hQ, lintegral_indicator hQ] at h3
      rw [h1, prod_insert hs, ENNReal.ofReal_mul (crossChance_nonneg hδ _), mul_assoc]
      exact h3.trans (mul_le_mul_right (ih hτσ) _)
  exact key σ Subset.rfl

/-- **(3) The same for a bounded nonnegative function with real values.** -/
theorem setIntegral_all_crossed_le (hE : LocalCosts rd E ω)
    (hC : Collars nb hgt n σ inn mid col) (hδ : 0 ≤ δ) (hb : ∀ i, MeasurableSet (bad i))
    (hr : ∀ s ∈ σ, ∀ y ∈ mid s, CrossNumbers rd nb (hgt y) {y} a n Δ K m bad ω δ)
    (hc : ∀ s ∈ σ, ∀ y ∈ mid s, CleanUpTo rd E bad (hgt y) n)
    (hε : ∀ s ∈ σ, ∀ y ∈ mid s, ∀ i, hgt y i ≤ n → μ i (bad i) ≤ ENNReal.ofReal (δ ^ 2))
    {k : (ι → S) → ℝ} (hk : Measurable k) (hk0 : ∀ z, 0 ≤ k z) {M : ℝ} (hkM : ∀ z, |k z| ≤ M)
    (hkX : ∀ s ∈ σ, ∀ x z, k (glueOn (col s) x z) = k x) :
    ∫ z in {z | ∀ s ∈ σ, Crossed nb hgt n (mid s) (badSet bad z)}, k z ∂costLaw μ E ≤
      (∏ s ∈ σ, crossChance Δ m δ (mid s).card) * ∫ z, k z ∂costLaw μ E := by
  have h0 : 0 ≤ ∏ s ∈ σ, crossChance Δ m δ (mid s).card :=
    prod_nonneg fun s _ ↦ crossChance_nonneg hδ _
  have h1 := lintegral_all_crossed_le hE hC hδ hb hr hc hε hk.ennreal_ofReal
    fun s hs x z ↦ congrArg ENNReal.ofReal (hkX s hs x z)
  have h2 : ∫⁻ z, ENNReal.ofReal (k z) ∂costLaw μ E ≠ ⊤ :=
    (hE.integrable_bounded hk hkM).lintegral_lt_top.ne
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h0] at h3
  have h4 : ∀ ρ : Measure (ι → S), ∫ z, k z ∂ρ = (∫⁻ z, ENNReal.ofReal (k z) ∂ρ).toReal := fun ρ ↦
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hk0) hk.aestronglyMeasurable
  rw [h4, h4]
  exact h3

end Collars

/-! ### 4. The exchange of two copies inside an uncrossed collar -/

section Exchange

variable {ι T G : Type*} [Fintype ι] [DecidableEq ι] {nb : ι → Finset ι} {hgt : ι → ι → ℕ}
  {n a : ℕ} {inn mid X D : Finset ι}

/-- **(4) `innerPart`.** The inside of the middle layer of a collar with the clusters of the links
    of the middle layer. -/
def innerPart (nb : ι → Finset ι) (hgt : ι → ι → ℕ) (n : ℕ) (inn mid D : Finset ι) : Finset ι :=
  inn ∪ mid.biUnion fun y ↦ cluster nb (hgt y) {y} n D

/-- A link of the inner part of an uncrossed collar is inside or below the height `n` from the
    middle layer. -/
theorem lt_of_mem_innerPart (hD : ¬ Crossed nb hgt n mid D) {c : ι}
    (hc : c ∈ innerPart nb hgt n inn mid D) :
    c ∈ inn ∨ ∃ y ∈ mid, c ∈ cluster nb (hgt y) {y} n D ∧ hgt y c < n := by
  rcases mem_union.1 hc with h | h
  · exact Or.inl h
  · obtain ⟨y, hy, hcy⟩ := mem_biUnion.1 h
    exact Or.inr ⟨y, hy, hcy, not_le.1 fun h1 ↦ hD ⟨y, hy, c, hcy, h1⟩⟩

theorem mid_subset_innerPart : mid ⊆ innerPart nb hgt n inn mid D := fun y hy ↦
  mem_union_right _ (mem_biUnion.2 ⟨y, hy, subset_cluster (mem_singleton_self y)⟩)

/-- **(4) The inner part of an uncrossed collar holds every rough neighbour of its links.** -/
theorem innerPart_closed (hstep : ∀ y ∈ mid, ∀ i, ∀ j ∈ nb i, hgt y j ≤ hgt y i + 1)
    (hbord : ∀ i ∈ inn, ∀ j ∈ nb i, j ∈ inn ∨ j ∈ mid) (hD : ¬ Crossed nb hgt n mid D) {c j : ι}
    (hc : c ∈ innerPart nb hgt n inn mid D) (hj : j ∈ nb c) (hjD : j ∈ D) :
    j ∈ innerPart nb hgt n inn mid D := by
  rcases lt_of_mem_innerPart hD hc with h | ⟨y, hy, hcy, hlt⟩
  · rcases hbord c h j hj with h1 | h1
    · exact mem_union_left _ h1
    · exact mid_subset_innerPart h1
  · have h1 := hstep y hy c j hj
    exact mem_union_right _ (mem_biUnion.2 ⟨y, hy, cluster_closed hcy hj hjD (by omega)⟩)

variable {rd : T → Finset ι}

/-- **(4) A link that shares a term with the inner part of an uncrossed collar and is not in it lies
    at most at the height `n` from the middle layer.** -/
theorem exists_le_of_mem_hullOf (hT : ∀ t, ∀ i ∈ rd t, ∀ j ∈ rd t, j ∈ nb i)
    (hstep : ∀ y ∈ mid, ∀ i, ∀ j ∈ nb i, hgt y j ≤ hgt y i + 1)
    (hbord : ∀ i ∈ inn, ∀ j ∈ nb i, j ∈ inn ∨ j ∈ mid) (hD : ¬ Crossed nb hgt n mid D) {l : ι}
    (hl : l ∈ hullOf rd (innerPart nb hgt n inn mid D)) (hlC : l ∉ innerPart nb hgt n inn mid D) :
    ∃ y ∈ mid, hgt y l ≤ n := by
  rcases mem_hullOf.1 hl with h | ⟨t, ⟨c, hc, hct⟩, hlt⟩
  · exact absurd h hlC
  · have h1 : l ∈ nb c := hT t c hct l hlt
    rcases lt_of_mem_innerPart hD hc with h | ⟨y, hy, -, hlt'⟩
    · rcases hbord c h l h1 with h2 | h2
      · exact absurd (mem_union_left _ h2) hlC
      · exact absurd (mid_subset_innerPart h2) hlC
    · have h2 := hstep y hy c l h1
      exact ⟨y, hy, by omega⟩

/-- **(4) What is exchanged lies inside of the collar or in it.** -/
theorem hullOf_innerPart_subset (hT : ∀ t, ∀ i ∈ rd t, ∀ j ∈ rd t, j ∈ nb i)
    (hstep : ∀ y ∈ mid, ∀ i, ∀ j ∈ nb i, hgt y j ≤ hgt y i + 1)
    (hbord : ∀ i ∈ inn, ∀ j ∈ nb i, j ∈ inn ∨ j ∈ mid) (hD : ¬ Crossed nb hgt n mid D)
    (hX : ∀ y ∈ mid, ∀ i, hgt y i ≤ n + 1 → i ∈ X) :
    hullOf rd (innerPart nb hgt n inn mid D) ⊆ inn ∪ X := by
  intro l hl
  by_cases hlC : l ∈ innerPart nb hgt n inn mid D
  · rcases lt_of_mem_innerPart hD hlC with h | ⟨y, hy, -, hlt⟩
    · exact mem_union_left _ h
    · exact mem_union_right _ (hX y hy l (by omega))
  · obtain ⟨y, hy, h⟩ := exists_le_of_mem_hullOf hT hstep hbord hD hl hlC
    exact mem_union_right _ (hX y hy l (by omega))

variable [Fintype T] [MeasurableSpace G] {bad : ι → Set G} {E E' : T → (ι → G) → ℝ} {ω : ℝ}

/-- **(4) THE EXCHANGE INSIDE AN UNCROSSED COLLAR KEEPS EVERY FACTOR.** A term with a link of the
    inner part is exchanged whole, whatever its values are; a term next to the inner part has no
    rough link, reads the collar and costs nothing before and after. Of the terms inside of the
    collar nothing is asked but that the two copies have the same factors there. -/
theorem costPair_swapOn_of_not_crossed (hT : TermsNear rd nb a)
    (hstep : ∀ y ∈ mid, ∀ i, ∀ j ∈ nb i, hgt y j ≤ hgt y i + 1)
    (hbord : ∀ i ∈ inn, ∀ j ∈ nb i, j ∈ inn ∨ j ∈ mid)
    (hX : ∀ y ∈ mid, ∀ i, hgt y i ≤ n + 1 → i ∈ X) (hE : LocalCosts rd E ω)
    (hE' : LocalCosts rd E' ω) (hω : 0 ≤ ω) (hc : ∀ y ∈ mid, CleanUpTo rd E bad (hgt y) n)
    (hc' : ∀ y ∈ mid, CleanUpTo rd E' bad (hgt y) n)
    (hsame : ∀ t, (∃ i ∈ rd t, i ∈ inn ∪ X) → E t = E' t) {z : ι → G × G}
    (hz : ¬ Crossed nb hgt n mid (badSet (badPair bad) z)) (t : T) :
    costPair E E' t
        (swapOn (hullOf rd (innerPart nb hgt n inn mid (badSet (badPair bad) z))) z) =
      costPair E E' t z := by
  have hT' : ∀ t, ∀ i ∈ rd t, ∀ j ∈ rd t, j ∈ nb i := fun t i hi j hj ↦
    hT.two t t i i j hi hi hi hj
  set D := badSet (badPair bad) z with hD
  set C := innerPart nb hgt n inn mid D with hC
  set B := hullOf rd C with hB
  by_cases h0 : ∃ l ∈ rd t, l ∈ B
  swap
  · push Not at h0
    exact (hE.pair hE' hω).reads t _ _ fun i hi ↦ swapOn_of_notMem (h0 i hi) z
  obtain ⟨l, hlt, hlB⟩ := h0
  have hEE : E t = E' t :=
    hsame t ⟨l, hlt, hullOf_innerPart_subset hT' hstep hbord hz hX hlB⟩
  by_cases h1 : ∃ c ∈ rd t, c ∈ C
  · obtain ⟨c, hct, hcC⟩ := h1
    have hsub : ∀ i ∈ rd t, i ∈ B := fun i hi ↦ mem_hullOf.2 (Or.inr ⟨t, ⟨c, hcC, hct⟩, hi⟩)
    have e1 : E t (fstF (swapOn B z)) = E t (sndF z) := hE.reads t _ _ fun i hi ↦ by
      unfold fstF sndF
      rw [swapOn_of_mem (hsub i hi), Prod.fst_swap]
    have e2 : E' t (sndF (swapOn B z)) = E' t (fstF z) := hE'.reads t _ _ fun i hi ↦ by
      unfold fstF sndF
      rw [swapOn_of_mem (hsub i hi), Prod.snd_swap]
    unfold costPair
    rw [e1, e2, hEE, mul_comm]
  · push Not at h1
    have hlC : l ∉ C := h1 l hlt
    obtain ⟨y, hy, hyl⟩ := exists_le_of_mem_hullOf hT' hstep hbord hz hlB hlC
    have hno : ∀ j ∈ rd t, j ∉ D := by
      intro j hj hjD
      rcases mem_hullOf.1 hlB with h | ⟨t', ⟨c, hcC, hct⟩, hlt'⟩
      · exact hlC h
      · exact h1 j hj (innerPart_closed hstep hbord hz hcC
          (hT.two t' t c l j hct hlt' hlt hj) hjD)
    have e1 : costPair E E' t z = 1 :=
      (hc y hy).pair (hc' y hy) t z ⟨l, hlt, hyl⟩ fun i hi hbi ↦ hno i hi (mem_badSet.2 hbi)
    have e2 : costPair E E' t (swapOn B z) = 1 :=
      (hc y hy).pair (hc' y hy) t _ ⟨l, hlt, hyl⟩ fun i hi hbi ↦ hno i hi (by
        rw [hD, ← badSet_swapOn bad B z]
        exact mem_badSet.2 hbi)
    rw [e1, e2]

/-- **(4) `abs_integral_exchange_le`.** A FUNCTION OF THE PAIRS THAT CHANGES ITS SIGN UNDER AN
    EXCHANGE CHOSEN BY THE ROUGH SET, which keeps every factor and is made where the two laws agree,
    has an integral at most that of its size over the pairs at which no exchange is offered. -/
theorem abs_integral_exchange_le {ν ν' : ι → Measure G} [∀ i, IsProbabilityMeasure (ν i)]
    [∀ i, IsProbabilityMeasure (ν' i)] (hb : ∀ i, MeasurableSet (bad i)) (hE : LocalCosts rd E ω)
    (hE' : LocalCosts rd E' ω) (hω : 0 ≤ ω) (good : Finset ι → Prop) (B : Finset ι → Finset ι)
    (hcost : ∀ z : ι → G × G, good (badSet (badPair bad) z) → ∀ t,
      costPair E E' t (swapOn (B (badSet (badPair bad) z)) z) = costPair E E' t z)
    (hlaw : ∀ D, good D → ∀ i ∈ B D, ν i = ν' i) {H : (ι → G × G) → ℝ} (hHm : Measurable H)
    {M : ℝ} (hHM : ∀ z, |H z| ≤ M)
    (hHs : ∀ z : ι → G × G, good (badSet (badPair bad) z) →
      H (swapOn (B (badSet (badPair bad) z)) z) = -H z) :
    |∫ z, H z ∂costLaw (fun i ↦ (ν i).prod (ν' i)) (costPair E E')| ≤
      ∫ z in {z | ¬ good (badSet (badPair bad) z)}, |H z|
        ∂costLaw (fun i ↦ (ν i).prod (ν' i)) (costPair E E') := by
  classical
  have hEE := hE.pair hE' hω
  set Q := costLaw (fun i ↦ (ν i).prod (ν' i)) (costPair E E') with hQ
  have : IsFiniteMeasure Q := hEE.isFiniteMeasure
  have hbp := measurableSet_badPair hb
  set R : Set (ι → G × G) := {z | ¬ good (badSet (badPair bad) z)} with hRdef
  have hR : MeasurableSet R := measurableSet_badSet hbp fun D ↦ ¬ good D
  have hHi : Integrable H Q :=
    Integrable.of_bound hHm.aestronglyMeasurable M (Filter.Eventually.of_forall hHM)
  have h0 : ∫ z in Rᶜ, H z ∂Q = 0 := by
    set N : Finset ι → Set (ι → G × G) := fun B₀ ↦
      {z | good (badSet (badPair bad) z) ∧ B (badSet (badPair bad) z) = B₀} with hNdef
    have hNm : ∀ B₀, MeasurableSet (N B₀) := fun B₀ ↦
      measurableSet_badSet hbp fun D ↦ good D ∧ B D = B₀
    have hcov : Rᶜ = ⋃ B₀ ∈ (univ : Finset (Finset ι)), N B₀ := by
      ext z
      simp [hRdef, hNdef]
    have hdisj : Set.Pairwise (↑(univ : Finset (Finset ι))) (Disjoint on N) := by
      intro B₀ _ B₁ _ hBB
      rw [Function.onFun, Set.disjoint_left]
      rintro z ⟨-, h1⟩ ⟨-, h2⟩
      exact hBB (h1.symm.trans h2)
    rw [hcov, integral_biUnion_finset univ (fun B₀ _ ↦ hNm B₀) hdisj
      fun B₀ _ ↦ hHi.integrableOn]
    refine sum_eq_zero fun B₀ _ ↦ ?_
    by_cases hne : (N B₀).Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.1 hne, setIntegral_empty]
    obtain ⟨z₀, hz₀, hB₀⟩ := hne
    have hmp := measurePreserving_swapOn ν ν' B₀ fun i hi ↦ hlaw _ hz₀ i (hB₀ ▸ hi)
    set F : (ι → G × G) → ℝ :=
      (N B₀).indicator fun z ↦ (∏ t, costPair E E' t z) * H z with hF
    have e1 : ∫ z in N B₀, H z ∂Q = ∫ z, F z ∂Measure.pi fun i ↦ (ν i).prod (ν' i) := by
      rw [← integral_indicator (hNm B₀), hQ, hEE.integral_costLaw (mul_nonneg hω hω)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ N B₀
      · simp [hF, hz]
      · simp [hF, hz]
    have hmem : ∀ z, z ∈ N B₀ → swapOn B₀ z ∈ N B₀ := by
      rintro z ⟨hz1, hz2⟩
      change good (badSet (badPair bad) (swapOn B₀ z)) ∧
        B (badSet (badPair bad) (swapOn B₀ z)) = B₀
      rw [badSet_swapOn]
      exact ⟨hz1, hz2⟩
    have e2 : ∀ z, F (swapOn B₀ z) = -F z := by
      intro z
      by_cases hz : z ∈ N B₀
      · rw [hF, Set.indicator_of_mem (hmem z hz), Set.indicator_of_mem hz]
        obtain ⟨hz1, hz2⟩ := hz
        have h3 := hHs z hz1
        have h4 := hcost z hz1
        rw [hz2] at h3 h4
        rw [h3, prod_congr rfl fun t _ ↦ h4 t]
        ring
      · have hz' : swapOn B₀ z ∉ N B₀ := fun h ↦ hz (by
          have h5 := hmem _ h
          rwa [swapOn_swapOn] at h5)
        rw [hF, Set.indicator_of_notMem hz', Set.indicator_of_notMem hz, neg_zero]
    have hemb : MeasurableEmbedding (swapOn B₀ : (ι → G × G) → ι → G × G) :=
      (MeasurableEquiv.ofInvolutive (swapOn B₀) (swapOn_swapOn B₀)
        (measurable_swapOn B₀)).measurableEmbedding
    have e3 := hmp.integral_comp hemb F
    simp only [e2, integral_neg] at e3
    rw [e1]
    linarith
  rw [← integral_add_compl hR hHi, h0, add_zero]
  exact abs_integral_le_integral_abs

end Exchange

/-! ### 5. The influence through several collars -/

section Influence

variable {ι T G κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [MeasurableSpace G]
  {rd : T → Finset ι} {nb : ι → Finset ι} {hgt : ι → ι → ℕ} {n a Δ K m : ℕ} {σ : Finset κ}
  {inn mid col : κ → Finset ι} {bad : ι → Set G} {ω δ : ℝ}

/-- **(5) `CollarLaw`.** A LAW OF INDEPENDENT LINKS WITH LOCAL COSTS that is clean and rarely
    rough in every collar; at the other links, inside, between and outside of the collars, nothing
    is asked but the bounds of the factors. -/
structure CollarLaw (rd : T → Finset ι) (hgt : ι → ι → ℕ) (n : ℕ) (σ : Finset κ)
    (mid : κ → Finset ι) (bad : ι → Set G) (ω δ : ℝ) (ν : ι → Measure G)
    (E : T → (ι → G) → ℝ) : Prop where
  prob : ∀ i, IsProbabilityMeasure (ν i)
  costs : LocalCosts rd E ω
  clean : ∀ s ∈ σ, ∀ y ∈ mid s, CleanUpTo rd E bad (hgt y) n
  rare : ∀ s ∈ σ, ∀ y ∈ mid s, ∀ i, hgt y i ≤ n → ν i (bad i) ≤ ENNReal.ofReal (δ ^ 2 / 2)

variable {ν ν' : ι → Measure G} {E E' : T → (ι → G) → ℝ}

/-- **(5) Two copies cross all collars with at most the product of the chances**, next to any
    bounded nonnegative function that does not read the collars. -/
theorem setIntegral_all_crossed_pair_le (hC : Collars nb hgt n σ inn mid col) (hω : 0 < ω)
    (hδ : 0 ≤ δ) (hb : ∀ i, MeasurableSet (bad i))
    (hr : ∀ s ∈ σ, ∀ y ∈ mid s, RareRough rd nb (hgt y) {y} a n Δ K m bad ω δ)
    (h : CollarLaw rd hgt n σ mid bad ω δ ν E) (h' : CollarLaw rd hgt n σ mid bad ω δ ν' E')
    {k : (ι → G × G) → ℝ} (hk : Measurable k) (hk0 : ∀ z, 0 ≤ k z) {M : ℝ}
    (hkM : ∀ z, |k z| ≤ M) (hkX : ∀ s ∈ σ, ∀ x z, k (glueOn (col s) x z) = k x) :
    ∫ z in {z | ∀ s ∈ σ, Crossed nb hgt n (mid s) (badSet (badPair bad) z)}, k z
        ∂costLaw (fun i ↦ (ν i).prod (ν' i)) (costPair E E') ≤
      (∏ s ∈ σ, crossChance Δ m δ (mid s).card) *
        ∫ z, k z ∂costLaw (fun i ↦ (ν i).prod (ν' i)) (costPair E E') := by
  have := h.prob
  have := h'.prob
  exact setIntegral_all_crossed_le (μ := fun i ↦ (ν i).prod (ν' i))
    (h.costs.pair h'.costs hω.le) hC hδ (measurableSet_badPair hb)
    (fun s hs y hy ↦ crossNumbers_pair (hr s hs y hy))
    (fun s hs y hy ↦ (h.clean s hs y hy).pair (h'.clean s hs y hy))
    (fun s hs y hy i hi ↦ prod_badPair_le hb (h.rare s hs y hy i hi) (h'.rare s hs y hy i hi))
    hk hk0 hkM hkX

open Classical in
/-- The exchange offered by a rough set: at the inner part of one uncrossed collar. -/
def exchangeSet (rd : T → Finset ι) (nb : ι → Finset ι) (hgt : ι → ι → ℕ) (n : ℕ) (σ : Finset κ)
    (inn mid : κ → Finset ι) (D : Finset ι) : Finset ι :=
  if h : ∃ s ∈ σ, ¬ Crossed nb hgt n (mid s) D then
    hullOf rd (innerPart nb hgt n (inn h.choose) (mid h.choose) D) else ∅

omit [Fintype T] in
theorem exists_exchangeSet {D : Finset ι} (h : ∃ s ∈ σ, ¬ Crossed nb hgt n (mid s) D) :
    ∃ s ∈ σ, ¬ Crossed nb hgt n (mid s) D ∧
      exchangeSet rd nb hgt n σ inn mid D = hullOf rd (innerPart nb hgt n (inn s) (mid s) D) := by
  refine ⟨h.choose, h.choose_spec.1, h.choose_spec.2, ?_⟩
  unfold exchangeSet
  rw [dite_eq_left h]

/-- **(5) THE INTEGRAL OF A FUNCTION OF TWO COPIES THAT CHANGES ITS SIGN UNDER THE EXCHANGE INSIDE
    OF ANY UNCROSSED COLLAR** is at most the product of the chances of the crossings times the
    integral of any bound of its size that does not read the collars. -/
theorem abs_integral_pair_le_of_collars (hC : Collars nb hgt n σ inn mid col) (hω : 0 < ω)
    (hδ : 0 ≤ δ) (hb : ∀ i, MeasurableSet (bad i)) (hT : TermsNear rd nb a)
    (hr : ∀ s ∈ σ, ∀ y ∈ mid s, RareRough rd nb (hgt y) {y} a n Δ K m bad ω δ)
    (h : CollarLaw rd hgt n σ mid bad ω δ ν E) (h' : CollarLaw rd hgt n σ mid bad ω δ ν' E')
    (hsame : ∀ s ∈ σ, ∀ t, (∃ i ∈ rd t, i ∈ inn s ∪ col s) → E t = E' t)
    (hν : ∀ s ∈ σ, ∀ i ∈ inn s ∪ col s, ν i = ν' i) {H k : (ι → G × G) → ℝ}
    (hHm : Measurable H) (hk : Measurable k) {M : ℝ} (hHk : ∀ z, |H z| ≤ k z)
    (hkM : ∀ z, k z ≤ M) (hkX : ∀ s ∈ σ, ∀ x z, k (glueOn (col s) x z) = k x)
    (hHs : ∀ s ∈ σ, ∀ B : Finset ι, inn s ⊆ B → B ⊆ inn s ∪ col s →
      ∀ z : ι → G × G, H (swapOn B z) = -H z) :
    |∫ z, H z ∂costLaw (fun i ↦ (ν i).prod (ν' i)) (costPair E E')| ≤
      (∏ s ∈ σ, crossChance Δ m δ (mid s).card) *
        ∫ z, k z ∂costLaw (fun i ↦ (ν i).prod (ν' i)) (costPair E E') := by
  have := h.prob
  have := h'.prob
  have hT' : ∀ t, ∀ i ∈ rd t, ∀ j ∈ rd t, j ∈ nb i := fun t i hi j hj ↦
    hT.two t t i i j hi hi hi hj
  have hstep : ∀ s ∈ σ, ∀ y ∈ mid s, ∀ i, ∀ j ∈ nb i, hgt y j ≤ hgt y i + 1 :=
    fun s hs y hy ↦ (hr s hs y hy).levels.step
  have hsub : ∀ s ∈ σ, ∀ D : Finset ι, ¬ Crossed nb hgt n (mid s) D →
      hullOf rd (innerPart nb hgt n (inn s) (mid s) D) ⊆ inn s ∪ col s := fun s hs D hD ↦
    hullOf_innerPart_subset hT' (hstep s hs) (hC.border s hs) hD (hC.within s hs)
  have h1 := abs_integral_exchange_le (ν := ν) (ν' := ν') hb h.costs h'.costs hω.le
    (fun D ↦ ∃ s ∈ σ, ¬ Crossed nb hgt n (mid s) D) (exchangeSet rd nb hgt n σ inn mid)
    (fun z hz t ↦ by
      obtain ⟨s, hs, hD, hB⟩ := exists_exchangeSet (rd := rd) (inn := inn) hz
      rw [hB]
      exact costPair_swapOn_of_not_crossed hT (hstep s hs) (hC.border s hs) (hC.within s hs)
        h.costs h'.costs hω.le (h.clean s hs) (h'.clean s hs) (hsame s hs) hD t)
    (fun D hz i hi ↦ by
      obtain ⟨s, hs, hD, hB⟩ := exists_exchangeSet (rd := rd) (inn := inn) hz
      rw [hB] at hi
      exact hν s hs i (hsub s hs D hD hi)) hHm (fun z ↦ (hHk z).trans (hkM z)) fun z hz ↦ by
      obtain ⟨s, hs, hD, hB⟩ := exists_exchangeSet (rd := rd) (inn := inn) hz
      rw [hB]
      exact hHs s hs _ (fun i hi ↦ mem_hullOf.2 (Or.inl (mem_union_left _ hi)))
        (hsub s hs _ hD) z
  have hk0 : ∀ z, 0 ≤ k z := fun z ↦ (abs_nonneg _).trans (hHk z)
  have hkM' : ∀ z, |k z| ≤ M := fun z ↦ (abs_of_nonneg (hk0 z)).le.trans (hkM z)
  have hEE := h.costs.pair h'.costs hω.le
  have h2 : {z : ι → G × G | ¬ ∃ s ∈ σ, ¬ Crossed nb hgt n (mid s) (badSet (badPair bad) z)} =
      {z | ∀ s ∈ σ, Crossed nb hgt n (mid s) (badSet (badPair bad) z)} := by
    ext z
    simp
  rw [h2] at h1
  refine h1.trans ((setIntegral_mono
    (hEE.integrable_bounded hHm.abs (M := M) fun z ↦ ?_).integrableOn
    (hEE.integrable_bounded hk hkM').integrableOn hHk).trans
    (setIntegral_all_crossed_pair_le hC hω hδ hb hr h h' hk hk0 hkM' hkX))
  rw [abs_abs]
  exact (hHk z).trans (hkM z)

/-- **(5) `abs_costMean_sub_le_of_collars`: THE INFLUENCE THROUGH SEVERAL COLLARS IS AT MOST THE
    PRODUCT OF THE CHANCES OF THEIR CROSSINGS.** Two laws of independent links with local costs that
    are the same inside of and in the collars give a function that reads links inside of all collars
    means that differ by at most `2 M` times the product over the collars of the chance of their
    crossing. The laws, the factors and the rough values at the links inside and between the collars
    are any that the two laws share, those outside are any. -/
theorem abs_costMean_sub_le_of_collars (hC : Collars nb hgt n σ inn mid col) (hω : 0 < ω)
    (hδ : 0 ≤ δ) (hb : ∀ i, MeasurableSet (bad i)) (hT : TermsNear rd nb a)
    (hr : ∀ s ∈ σ, ∀ y ∈ mid s, RareRough rd nb (hgt y) {y} a n Δ K m bad ω δ)
    (h : CollarLaw rd hgt n σ mid bad ω δ ν E) (h' : CollarLaw rd hgt n σ mid bad ω δ ν' E')
    (hsame : ∀ s ∈ σ, ∀ t, (∃ i ∈ rd t, i ∈ inn s ∪ col s) → E t = E' t)
    (hν : ∀ s ∈ σ, ∀ i ∈ inn s ∪ col s, ν i = ν' i) {f : (ι → G) → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ V, |f V| ≤ M)
    (hfA : ∀ s ∈ σ, ∀ V V', (∀ i ∈ inn s, V i = V' i) → f V = f V') :
    |costMean ν E f - costMean ν' E' f| ≤
      2 * M * ∏ s ∈ σ, crossChance Δ m δ (mid s).card := by
  have := h.prob
  have := h'.prob
  have : IsFiniteMeasure (costLaw ν E) := h.costs.isFiniteMeasure
  have : IsFiniteMeasure (costLaw ν' E') := h'.costs.isFiniteMeasure
  obtain ⟨V₀⟩ : Nonempty (ι → G) := nonempty_of_isProbabilityMeasure (Measure.pi ν)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM V₀)
  set I := (costLaw ν E).real Set.univ with hI
  set I' := (costLaw ν' E').real Set.univ with hI'
  have hI0 : 0 < I := h.costs.costLaw_real_univ_pos hω
  have hI0' : 0 < I' := h'.costs.costLaw_real_univ_pos hω
  set F := ∫ V, f V ∂costLaw ν E with hF
  set F' := ∫ V, f V ∂costLaw ν' E' with hF'
  have hfst : Measurable fun z : ι → G × G ↦ f (fstF z) := hf.comp measurable_fstF
  have hsnd : Measurable fun z : ι → G × G ↦ f (sndF z) := hf.comp measurable_sndF
  have hEE := h.costs.pair h'.costs hω.le
  have h1 : ∫ z, (f (fstF z) - f (sndF z)) ∂costLaw (fun i ↦ (ν i).prod (ν' i)) (costPair E E') =
      F * I' - I * F' := by
    rw [integral_sub (hEE.integrable_bounded hfst fun z ↦ hM _)
      (hEE.integrable_bounded hsnd fun z ↦ hM _)]
    have h2 := integral_pair h.costs h'.costs hω.le ν ν' f fun _ ↦ 1
    have h3 := integral_pair h.costs h'.costs hω.le ν ν' (fun _ ↦ 1) f
    simp only [mul_one, one_mul, integral_const, smul_eq_mul] at h2 h3
    rw [h2, h3]
  have h2 := abs_integral_pair_le_of_collars hC hω hδ hb hT hr h h' hsame hν
    (H := fun z ↦ f (fstF z) - f (sndF z)) (k := fun _ ↦ 2 * M) (hfst.sub hsnd)
    measurable_const (M := 2 * M)
    (fun z ↦ by
      have h3 := abs_le.1 (hM (fstF z))
      have h4 := abs_le.1 (hM (sndF z))
      exact abs_le.2 ⟨by linarith, by linarith⟩) (fun _ ↦ le_rfl) (fun _ _ _ _ ↦ rfl)
    fun s hs B hB _ z ↦ by
      have h3 : f (fstF (swapOn B z)) = f (sndF z) := hfA s hs _ _ fun i hi ↦ by
        unfold fstF sndF
        rw [swapOn_of_mem (hB hi), Prod.fst_swap]
      have h4 : f (sndF (swapOn B z)) = f (fstF z) := hfA s hs _ _ fun i hi ↦ by
        unfold fstF sndF
        rw [swapOn_of_mem (hB hi), Prod.snd_swap]
      simp only [h3, h4]
      ring
  have hk1 := integral_pair h.costs h'.costs hω.le ν ν' (fun _ ↦ 2 * M) fun _ ↦ 1
  simp only [mul_one, integral_const, smul_eq_mul] at hk1
  rw [← hI, ← hI'] at hk1
  rw [h1, integral_const, smul_eq_mul, hk1] at h2
  set c := ∏ s ∈ σ, crossChance Δ m δ (mid s).card with hc
  have h5 : costMean ν E f - costMean ν' E' f = (F * I' - I * F') / (I * I') := by
    change F / I - F' / I' = _
    field_simp
  rw [h5, abs_div, abs_of_pos (mul_pos hI0 hI0'), div_le_iff₀ (mul_pos hI0 hI0')]
  refine h2.trans (le_of_eq ?_)
  ring

/-- **(5) `abs_costCov_le_mean_of_collars`: THE COVARIANCE THROUGH SEVERAL COLLARS** of a function
    that reads links inside of all collars and one that reads links outside of all of them, at most
    the product of the chances of the crossings times twice the size of the first times the mean
    size of the second. -/
theorem abs_costCov_le_mean_of_collars (hC : Collars nb hgt n σ inn mid col) (hω : 0 < ω)
    (hδ : 0 ≤ δ) (hb : ∀ i, MeasurableSet (bad i)) (hT : TermsNear rd nb a)
    (hr : ∀ s ∈ σ, ∀ y ∈ mid s, RareRough rd nb (hgt y) {y} a n Δ K m bad ω δ)
    (h : CollarLaw rd hgt n σ mid bad ω δ ν E) {f g : (ι → G) → ℝ} (hf : Measurable f)
    (hg : Measurable g) {M M' : ℝ} (hM : ∀ V, |f V| ≤ M) (hM' : ∀ V, |g V| ≤ M')
    (hfA : ∀ s ∈ σ, ∀ V V', (∀ i ∈ inn s, V i = V' i) → f V = f V')
    (hgA : ∀ s ∈ σ, ∀ V V', (∀ i, i ∉ inn s ∪ col s → V i = V' i) → g V = g V') :
    |costMean ν E (fun V ↦ f V * g V) - costMean ν E f * costMean ν E g| ≤
      2 * M * (∏ s ∈ σ, crossChance Δ m δ (mid s).card) * costMean ν E fun V ↦ |g V| := by
  have := h.prob
  have : IsFiniteMeasure (costLaw ν E) := h.costs.isFiniteMeasure
  obtain ⟨V₀⟩ : Nonempty (ι → G) := nonempty_of_isProbabilityMeasure (Measure.pi ν)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM V₀)
  set I := (costLaw ν E).real Set.univ with hI
  have hI0 : 0 < I := h.costs.costLaw_real_univ_pos hω
  set F := ∫ V, f V ∂costLaw ν E with hF
  set F' := ∫ V, g V ∂costLaw ν E with hF'
  set J := ∫ V, f V * g V ∂costLaw ν E with hJ
  set A := ∫ V, |g V| ∂costLaw ν E with hA
  have hEE := h.costs.pair h.costs hω.le
  have hf1 : Measurable fun z : ι → G × G ↦ f (fstF z) := hf.comp measurable_fstF
  have hf2 : Measurable fun z : ι → G × G ↦ f (sndF z) := hf.comp measurable_sndF
  have hg1 : Measurable fun z : ι → G × G ↦ g (fstF z) := hg.comp measurable_fstF
  have hfg : ∀ V V' : ι → G, |f V * g V'| ≤ M * M' := fun V V' ↦ by
    rw [abs_mul]
    exact mul_le_mul (hM V) (hM' V') (abs_nonneg _) hM0
  have h1 : ∫ z, (f (fstF z) - f (sndF z)) * g (fstF z)
      ∂costLaw (fun i ↦ (ν i).prod (ν i)) (costPair E E) = J * I - F * F' := by
    have e0 : ∀ z : ι → G × G, (f (fstF z) - f (sndF z)) * g (fstF z) =
        f (fstF z) * g (fstF z) - f (sndF z) * g (fstF z) := fun z ↦ by ring
    have i1 : Integrable (fun z : ι → G × G ↦ f (fstF z) * g (fstF z))
        (costLaw (fun i ↦ (ν i).prod (ν i)) (costPair E E)) :=
      hEE.integrable_bounded (hf1.mul hg1) fun z ↦ hfg _ _
    have i2 : Integrable (fun z : ι → G × G ↦ f (sndF z) * g (fstF z))
        (costLaw (fun i ↦ (ν i).prod (ν i)) (costPair E E)) :=
      hEE.integrable_bounded (hf2.mul hg1) fun z ↦ hfg _ _
    simp_rw [e0]
    rw [integral_sub i1 i2]
    have e1 : ∫ z, f (fstF z) * g (fstF z) ∂costLaw (fun i ↦ (ν i).prod (ν i)) (costPair E E) =
        J * I := by
      have e2 := integral_pair h.costs h.costs hω.le ν ν (fun V ↦ f V * g V) fun _ ↦ 1
      simp only [mul_one, integral_const, smul_eq_mul] at e2
      exact e2
    have e3 := integral_pair h.costs h.costs hω.le ν ν g f
    have e5 : ∫ z, f (sndF z) * g (fstF z) ∂costLaw (fun i ↦ (ν i).prod (ν i)) (costPair E E) =
        F' * F := by
      rw [← e3]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ mul_comm _ _)
    rw [e1, e5]
    ring
  have hk1 : ∫ z, 2 * M * |g (fstF z)| ∂costLaw (fun i ↦ (ν i).prod (ν i)) (costPair E E) =
      2 * M * (A * I) := by
    have e1 : ∫ z, |g (fstF z)| ∂costLaw (fun i ↦ (ν i).prod (ν i)) (costPair E E) = A * I := by
      have e2 := integral_pair h.costs h.costs hω.le ν ν (fun V ↦ |g V|) fun _ ↦ 1
      simp only [mul_one, integral_const, smul_eq_mul] at e2
      exact e2
    rw [integral_const_mul, e1]
  have h2 := abs_integral_pair_le_of_collars hC hω hδ hb hT hr h h (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ _ ↦ rfl) (H := fun z ↦ (f (fstF z) - f (sndF z)) * g (fstF z))
    (k := fun z ↦ 2 * M * |g (fstF z)|) ((hf1.sub hf2).mul hg1) (hg1.abs.const_mul _)
    (M := 2 * M * M')
    (fun z ↦ by
      have h3 := abs_le.1 (hM (fstF z))
      have h4 := abs_le.1 (hM (sndF z))
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _))
    (fun z ↦ mul_le_mul_of_nonneg_left (hM' _) (by positivity))
    (fun s hs x z ↦ by
      have h3 : g (fstF (glueOn (col s) x z)) = g (fstF x) := hgA s hs _ _ fun i hi ↦ by
        unfold fstF
        rw [glueOn_of_notMem fun h6 ↦ hi (mem_union_right _ h6)]
      simp only [h3])
    fun s hs B hB hB' z ↦ by
      have h3 : f (fstF (swapOn B z)) = f (sndF z) := hfA s hs _ _ fun i hi ↦ by
        unfold fstF sndF
        rw [swapOn_of_mem (hB hi), Prod.fst_swap]
      have h4 : f (sndF (swapOn B z)) = f (fstF z) := hfA s hs _ _ fun i hi ↦ by
        unfold fstF sndF
        rw [swapOn_of_mem (hB hi), Prod.snd_swap]
      have h5 : g (fstF (swapOn B z)) = g (fstF z) := hgA s hs _ _ fun i hi ↦ by
        unfold fstF
        rw [swapOn_of_notMem fun h6 ↦ hi (hB' h6)]
      simp only [h3, h4, h5]
      ring
  rw [h1, hk1] at h2
  set c := ∏ s ∈ σ, crossChance Δ m δ (mid s).card with hc
  have h5 : costMean ν E (fun V ↦ f V * g V) - costMean ν E f * costMean ν E g =
      (J * I - F * F') / (I * I) := by
    change J / I - F / I * (F' / I) = _
    field_simp
  have h6 : costMean ν E (fun V ↦ |g V|) = A / I := rfl
  rw [h5, h6, abs_div, abs_of_pos (mul_pos hI0 hI0), div_le_iff₀ (mul_pos hI0 hI0)]
  refine h2.trans (le_of_eq ?_)
  have h7 : A / I * I = A := div_mul_cancel₀ _ hI0.ne'
  calc c * (2 * M * (A * I)) = 2 * M * c * (A / I * I) * I := by
        rw [h7]
        ring
    _ = 2 * M * c * (A / I) * (I * I) := by ring

/-- **(5) `abs_costCov_le_of_collars`: THE SAME WITH THE LARGEST SIZE OF THE SECOND FUNCTION.** -/
theorem abs_costCov_le_of_collars (hC : Collars nb hgt n σ inn mid col) (hω : 0 < ω)
    (hδ : 0 ≤ δ) (hb : ∀ i, MeasurableSet (bad i)) (hT : TermsNear rd nb a)
    (hr : ∀ s ∈ σ, ∀ y ∈ mid s, RareRough rd nb (hgt y) {y} a n Δ K m bad ω δ)
    (h : CollarLaw rd hgt n σ mid bad ω δ ν E) {f g : (ι → G) → ℝ} (hf : Measurable f)
    (hg : Measurable g) {M M' : ℝ} (hM : ∀ V, |f V| ≤ M) (hM' : ∀ V, |g V| ≤ M')
    (hfA : ∀ s ∈ σ, ∀ V V', (∀ i ∈ inn s, V i = V' i) → f V = f V')
    (hgA : ∀ s ∈ σ, ∀ V V', (∀ i, i ∉ inn s ∪ col s → V i = V' i) → g V = g V') :
    |costMean ν E (fun V ↦ f V * g V) - costMean ν E f * costMean ν E g| ≤
      2 * (M * M') * ∏ s ∈ σ, crossChance Δ m δ (mid s).card := by
  have := h.prob
  have : IsFiniteMeasure (costLaw ν E) := h.costs.isFiniteMeasure
  obtain ⟨V₀⟩ : Nonempty (ι → G) := nonempty_of_isProbabilityMeasure (Measure.pi ν)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM V₀)
  have hI0 : 0 < (costLaw ν E).real Set.univ := h.costs.costLaw_real_univ_pos hω
  have h0 : 0 ≤ ∏ s ∈ σ, crossChance Δ m δ (mid s).card :=
    prod_nonneg fun s _ ↦ crossChance_nonneg hδ _
  have h1 : costMean ν E (fun V ↦ |g V|) ≤ M' := by
    change (∫ V, |g V| ∂costLaw ν E) / (costLaw ν E).real Set.univ ≤ M'
    rw [div_le_iff₀ hI0]
    calc ∫ V, |g V| ∂costLaw ν E ≤ ∫ _, M' ∂costLaw ν E :=
          integral_mono (h.costs.integrable_bounded hg.abs fun V ↦ by
            rw [abs_abs]
            exact hM' V) (integrable_const _) hM'
      _ = M' * (costLaw ν E).real Set.univ := by
          rw [integral_const, smul_eq_mul, mul_comm]
  refine (abs_costCov_le_mean_of_collars hC hω hδ hb hT hr h hf hg hM hM' hfA hgA).trans
    ((mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg zero_le_two hM0) h0)).trans
      (le_of_eq ?_))
  ring

omit [DecidableEq ι] in
/-- The mean size of a function is at most the root of its mean square. -/
theorem costMean_abs_le_sqrt [∀ i, IsProbabilityMeasure (ν i)] (hE : LocalCosts rd E ω)
    (hω : 0 < ω) {g : (ι → G) → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ V, |g V| ≤ M) :
    costMean ν E (fun V ↦ |g V|) ≤ √(costMean ν E fun V ↦ g V ^ 2) := by
  have : IsFiniteMeasure (costLaw ν E) := hE.isFiniteMeasure
  set I := (costLaw ν E).real Set.univ with hI
  have hI0 : 0 < I := hE.costLaw_real_univ_pos hω
  have hi1 : Integrable (fun V ↦ |g V|) (costLaw ν E) := hE.integrable_bounded hg.abs fun V ↦ by
    rw [abs_abs]
    exact hM V
  have hi2 : Integrable (fun V ↦ g V ^ 2) (costLaw ν E) :=
    hE.integrable_bounded (hg.pow_const 2) (M := M ^ 2) fun V ↦ by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM V) 2
  set A := ∫ V, |g V| ∂costLaw ν E with hA
  set B := ∫ V, g V ^ 2 ∂costLaw ν E with hB
  have e1 : ∫ V, (|g V| - A / I) ^ 2 ∂costLaw ν E = B - 2 * (A / I) * A + (A / I) ^ 2 * I := by
    have e0 : ∀ V, (|g V| - A / I) ^ 2 = g V ^ 2 - 2 * (A / I) * |g V| + (A / I) ^ 2 := fun V ↦ by
      rw [← sq_abs (g V)]
      ring
    have hi3 : Integrable (fun V ↦ 2 * (A / I) * |g V|) (costLaw ν E) := hi1.const_mul _
    have hi4 : Integrable (fun V ↦ g V ^ 2 - 2 * (A / I) * |g V|) (costLaw ν E) := hi2.sub hi3
    simp_rw [e0]
    rw [integral_add hi4 (integrable_const _), integral_sub hi2 hi3, integral_const_mul,
      integral_const, smul_eq_mul]
    ring
  have h1 : 0 ≤ B - 2 * (A / I) * A + (A / I) ^ 2 * I := by
    rw [← e1]
    exact integral_nonneg fun V ↦ sq_nonneg _
  change A / I ≤ √(B / I)
  refine Real.le_sqrt_of_sq_le ((le_div_iff₀ hI0).2 ?_)
  have h2 : A / I * I = A := div_mul_cancel₀ _ hI0.ne'
  have h3 : 2 * (A / I) * A = 2 * ((A / I) ^ 2 * I) := by
    calc 2 * (A / I) * A = 2 * (A / I) * (A / I * I) := by rw [h2]
      _ = _ := by ring
  linarith

/-- **(5) `abs_costCov_le_sqrt_of_collars`: OF THE TWO VARIANCES ONE STAYS.** The covariance of a
    function that reads links inside of all collars and one that reads links outside of all of them
    is at most twice the size of the first times the product of the chances of the crossings times
    the root of the variance of the second. -/
theorem abs_costCov_le_sqrt_of_collars (hC : Collars nb hgt n σ inn mid col) (hω : 0 < ω)
    (hδ : 0 ≤ δ) (hb : ∀ i, MeasurableSet (bad i)) (hT : TermsNear rd nb a)
    (hr : ∀ s ∈ σ, ∀ y ∈ mid s, RareRough rd nb (hgt y) {y} a n Δ K m bad ω δ)
    (h : CollarLaw rd hgt n σ mid bad ω δ ν E) {f g : (ι → G) → ℝ} (hf : Measurable f)
    (hg : Measurable g) {M M' : ℝ} (hM : ∀ V, |f V| ≤ M) (hM' : ∀ V, |g V| ≤ M')
    (hfA : ∀ s ∈ σ, ∀ V V', (∀ i ∈ inn s, V i = V' i) → f V = f V')
    (hgA : ∀ s ∈ σ, ∀ V V', (∀ i, i ∉ inn s ∪ col s → V i = V' i) → g V = g V') :
    |costMean ν E (fun V ↦ f V * g V) - costMean ν E f * costMean ν E g| ≤
      2 * M * (∏ s ∈ σ, crossChance Δ m δ (mid s).card) *
        √(costMean ν E fun V ↦ (g V - costMean ν E g) ^ 2) := by
  have := h.prob
  have : IsFiniteMeasure (costLaw ν E) := h.costs.isFiniteMeasure
  obtain ⟨V₀⟩ : Nonempty (ι → G) := nonempty_of_isProbabilityMeasure (Measure.pi ν)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM V₀)
  have h0 : 0 ≤ ∏ s ∈ σ, crossChance Δ m δ (mid s).card :=
    prod_nonneg fun s _ ↦ crossChance_nonneg hδ _
  set I := (costLaw ν E).real Set.univ with hI
  have hI0 : 0 < I := h.costs.costLaw_real_univ_pos hω
  set b := costMean ν E g with hbdef
  have hg1 : Measurable fun V ↦ g V - b := hg.sub_const _
  have hg2 : ∀ V, |g V - b| ≤ M' + |b| := fun V ↦
    (abs_sub _ _).trans (add_le_add (hM' V) le_rfl)
  have hfi : Integrable f (costLaw ν E) := h.costs.integrable_bounded hf hM
  have hgi : Integrable g (costLaw ν E) := h.costs.integrable_bounded hg hM'
  have hfgi : Integrable (fun V ↦ f V * g V) (costLaw ν E) :=
    h.costs.integrable_bounded (hf.mul hg) (M := M * M') fun V ↦ by
      rw [abs_mul]
      exact mul_le_mul (hM V) (hM' V) (abs_nonneg _) hM0
  have e1 : costMean ν E (fun V ↦ f V * (g V - b)) -
      costMean ν E f * costMean ν E (fun V ↦ g V - b) =
      costMean ν E (fun V ↦ f V * g V) - costMean ν E f * b := by
    have e2 : costMean ν E (fun V ↦ f V * (g V - b)) =
        costMean ν E (fun V ↦ f V * g V) - costMean ν E f * b := by
      change (∫ V, f V * (g V - b) ∂costLaw ν E) / I =
        (∫ V, f V * g V ∂costLaw ν E) / I - (∫ V, f V ∂costLaw ν E) / I * b
      simp_rw [mul_sub]
      rw [integral_sub hfgi (hfi.mul_const _), integral_mul_const]
      ring
    have e3 : costMean ν E (fun V ↦ g V - b) = 0 := by
      change (∫ V, (g V - b) ∂costLaw ν E) / I = 0
      rw [integral_sub hgi (integrable_const _), integral_const, smul_eq_mul]
      have e4 : b * I = ∫ V, g V ∂costLaw ν E := div_mul_cancel₀ _ hI0.ne'
      rw [← hI, mul_comm I b, e4, sub_self, zero_div]
    rw [e2, e3]
    ring
  rw [← e1]
  refine (abs_costCov_le_mean_of_collars hC hω hδ hb hT hr h hf hg1 hM hg2 hfA
    fun s hs V V' hV ↦ ?_).trans
    (mul_le_mul_of_nonneg_left (costMean_abs_le_sqrt h.costs hω hg1 hg2)
      (mul_nonneg (mul_nonneg zero_le_two hM0) h0))
  rw [hgA s hs V V' hV]

end Influence

end

end Aperanton.InfluenceThroughSeveralCollarsIsTheProductOfTheChancesOfTheirCrossings4D
