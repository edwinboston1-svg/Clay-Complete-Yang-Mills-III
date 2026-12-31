/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Independent links with local costs of rough links fade exponentially at any outside

Namespace
`Aperanton.IndependentLinksWithLocalCostsOfRoughLinksFadeExponentiallyAtAnyOutside4D`.

## What it binds

A finite set `ι` of links, each with a law `ν i` on a space `G`, and a finite set `T` of terms; the
term `t` has a factor `E t` with values between `ω > 0` and one that reads the links of `rd t`
(`LocalCosts`). `costLaw ν E`: the product of the laws times the product of the factors, not divided
by its mass; `costMean ν E f`: the mean of `f` under it. `bad i`: the rough values of a link. `lev`:
a height of the links, zero on a set `A₀`, that rises by at most one along the neighbourhoods `nb`
(`Levels`: at most `Δ` neighbours); two terms that share a link read neighbours only, and a link is
read by at most `a` terms (`TermsNear`). `CleanUpTo`: up to the height `n` a factor is one at a
field that is rough at none of its links. `RareLaw`: a law of this kind for which up to the height
`n` a link is rough with the chance at most `δ ^ 2 / 2`; ABOVE THE HEIGHT `n` NOTHING IS ASKED but
the bounds of the factors: the laws there may sit on rough values. `RareRough`: the numbers of the
estimate, `2 ^ (Δ + 1) δ ≤ 1 / 2`, `δ ^ (2 K) ≤ ω ^ (2 a)`, and a height `n` with
`(1 + 1 / (2 K)) ^ (n - m)` above the number of links of at most that height.

## What it proves

1. `cluster nb lev A₀ k D`: the links joined to `A₀` by a path of rough links; `costLaw_shape_le`:
   THE PRICE OF ITS SHAPE: the mass of the fields whose cluster is a given set is at most the
   chances of its rough links times `ω ^ (- a)` for each link at its edge.
2. `costLaw_reach_le`: the part of the mass at which the cluster reaches the height `n` is at most
   `2 · 2 ^ ((Δ + 1) |A₀|) (2 ^ (Δ + 1) δ) ^ m`, whatever stands above the height `n`.
3. THE INFLUENCE (`RareRough.abs_costMean_sub_le`): two such laws that are the same up to the height
   `n` give a function that reads the links of `A₀` means that differ by at most
   `4 · 2 ^ ((Δ + 1) |A₀|) (2 ^ (Δ + 1) δ) ^ m` times its size.
4. THE COVARIANCE (`RareRough.abs_costCov_le`) of a function of the links of `A₀` and a function of
   the links above the height `n`: the same bound times the two sizes.
5. THE DISTANCE TO THE PRODUCT LAW (`RareRough.abs_costMean_sub_integral_le`): the mean of a
   function of the links of `A₀` differs from the one without any factor by at most
   `6 · 2 ^ ((Δ + 1) |A₀|) · 2 ^ (Δ + 1) δ` times its size.
6. A CHARGED TERM (`RareRough.charged_le`): the part of the mass at which the factor of a term next
   to `A₀` is at most `ω₁` is at most `2 ω₁`: the rate of a term at its full charge is the charge.
7. `pi_withDensity`: a product of laws with densities is the product law with the product of the
   densities.

## The proof

A rough link next to clean ones costs at least a fixed part of what its terms can give back, but one
rough link can give back the factor `ω ^ (- a)`, which is far above its own chance. So the cluster
of the rough links is taken as one contour: the terms at its edge alone are paid for, and if the
cluster reaches the height `n` one of its spheres is thin, at most the part `1 / (2 K)` of the
cluster below it, since a set that grows by the factor `1 + 1 / (2 K)` at each of `n - m` heights
would have more links than there are. There the price `ω ^ (- a)` for each link of the sphere is
paid by the chances of the links below. The number of the shapes is paid by the sets of rough links
that share one shape (`sum_image_le`): the sum over the shapes of `2 ^ (- (Δ + 1) |X|)` is bounded.
For the influence two copies are drawn and exchanged on the cluster of the links that are rough in
one of them, with its neighbours: the exchange keeps the weight, for no term with a cost reads links
of both sides, and it takes the difference of the two values to its negative.

## The row

The screens and the healing of a block step (roots 2738 and 2761 of this library) ask at every
outside a bound of the chance of a rough field. Here is such a bound, with its consequences for the
means, for links that are independent but for local costs, at every outside: with the kernels of the
coarse links of a block step at a given fine field for the laws and an explicit cost of the coarse
plaquettes for the factors this is the law of the coarse field under one step.

## The constants at the values the hypotheses force

For plaquettes of a lattice of four dimensions `a = 6` and `Δ ≤ 361`; for the kernels of a block
step of sharpness `κ` the chance is `δ ^ 2 = 2 exp (- c₁ κ)` and for a cost of the charge `c κ` it
is `ω = exp (- c κ)`: then `K` is the least integer above `12 c / c₁`, the condition on `δ` holds
from `κ` of the order `10 ^ 3 / c₁` on, and the height `n - m` is of the order
`(c / c₁) log (c / c₁)`: a number, or a power of `log κ` when `c` is one. AGAINST THE QUANTITY IT IS
USED WITH: the means have the size one, and the bound falls like `κ ^ (- s)` at the height
`n` as soon as `m c₁ κ ≥ s log κ`.

## The controls

`E = 1`: the product law, every bound holds with the left side zero or the plain chances. Rough
values above the height `n` with chance one: the bounds are unchanged. The number of the links
enters in the growth condition alone, through its logarithm. The forged claim lets the means of the
two laws agree exactly.

## The field it works towards

The members of the class of a level for the logarithm of the normaliser of a step with an explicit
cost of its coarse plaquettes: the influence of far links, the orders two and three and their decay,
at every outside; with them the class of the levels of the ladder with an explicit cost, and through
the chart modulus of the weight of every level the first clause of the statement on annulus orders
(root 2371), the second premise of the end theorem of SU(2) (root 2769).

## The names it supplies

`StepIn`; `cluster`; `mem_cluster`; `subset_cluster`; `cluster_closed`; `cluster_minimal`;
`mem_or_of_mem_cluster`; `cluster_mono`; `cluster_congr`; `edgeOf`; `roughIn`; `Levels`;
`Levels.lev_le`; `Levels.edgeOf_subset`; `Levels.card_roughIn_add_card_edgeOf_le`;
`Levels.exists_height`; `Levels.le_card_roughIn`; `Levels.exists_thin`; `shapeOf`;
`Levels.shapeOf_congr`; `two_pow_card_le_mul_card_agree`; `Levels.two_pow_card_le`;
`sum_image_le`; `badSet`; `mem_badSet`; `TermsNear`; `measurableSet_badSet`; `LocalCosts`;
`CleanUpTo`; `costLaw`; `LocalCosts.measurable_prod`; `costLaw_shape_le`;
`LocalCosts.costLaw_univ_le`; `LocalCosts.isFiniteMeasure`; `LocalCosts.costLaw_real_univ_pos`;
`costLaw_real_shape_le`; `costLaw_thin_le`; `sum_Ico_pow_le`; `costLaw_reach_le`;
`costLaw_rough_near_le`; `fstF`; `sndF`; `badPair`; `costPair`; `swapOn`; `swapOn_of_mem`;
`swapOn_of_notMem`; `swapOn_swapOn`; `badSet_swapOn`; `hullOf`; `mem_hullOf`;
`lev_le_of_mem_hullOf`; `measurable_fstF`; `measurable_sndF`; `measurable_swapOn`;
`measurePreserving_swapOn`; `LocalCosts.pair`; `CleanUpTo.pair`; `measurableSet_badPair`;
`prod_badPair_le`; `costPair_swapOn`; `LocalCosts.integral_costLaw`; `integral_pair`;
`abs_integral_pair_le`; `RareRough`; `RareLaw`; `costMean`; `RareRough.reach_pair_le`;
`real_univ_pair`; `LocalCosts.integrable_bounded`; `RareRough.abs_costMean_sub_le`;
`RareRough.abs_costCov_le`; `freeCost`; `LocalCosts.free`; `RareLaw.free`; `prod_freeCost_bounds`;
`RareRough.mass_free_sub_le`; `RareRough.charged_le`; `RareRough.abs_costMean_sub_integral_le`;
`pi_withDensity`.

## The domain of the statements

Every finite set of links and terms, every measurable space of values, every family of probability
laws, every family of measurable factors between a positive number and one.
-/

namespace Aperanton.IndependentLinksWithLocalCostsOfRoughLinksFadeExponentiallyAtAnyOutside4D

open MeasureTheory Finset Function
open scoped ENNReal

noncomputable section
/-! ### 1. The cluster of a set of links -/

section Clusters

variable {ι : Type*}

/-- One step of a path of rough links: from a link to a neighbour that is rough and has at most
    the height `k`. -/
def StepIn (nb : ι → Finset ι) (lev : ι → ℕ) (k : ℕ) (D : Finset ι) (i j : ι) : Prop :=
  j ∈ nb i ∧ j ∈ D ∧ lev j ≤ k

variable [Fintype ι]

open Classical in
/-- **(1) `cluster`.** THE CLUSTER OF THE SET `A₀`: the links that are joined to `A₀` by a path of
    links of the set `D` of at most the height `k`. -/
def cluster (nb : ι → Finset ι) (lev : ι → ℕ) (A₀ : Finset ι) (k : ℕ) (D : Finset ι) :
    Finset ι :=
  univ.filter fun j ↦ ∃ i ∈ A₀, Relation.ReflTransGen (StepIn nb lev k D) i j

variable {nb : ι → Finset ι} {lev : ι → ℕ} {A₀ D : Finset ι} {k : ℕ}

open Classical in
theorem mem_cluster {j : ι} : j ∈ cluster nb lev A₀ k D ↔
    ∃ i ∈ A₀, Relation.ReflTransGen (StepIn nb lev k D) i j := by
  unfold cluster
  rw [mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩

theorem subset_cluster : A₀ ⊆ cluster nb lev A₀ k D :=
  fun i hi ↦ mem_cluster.2 ⟨i, hi, Relation.ReflTransGen.refl⟩

theorem cluster_closed {i j : ι} (hi : i ∈ cluster nb lev A₀ k D) (hj : j ∈ nb i) (hD : j ∈ D)
    (hk : lev j ≤ k) : j ∈ cluster nb lev A₀ k D := by
  obtain ⟨i₀, h₀, hp⟩ := mem_cluster.1 hi
  exact mem_cluster.2 ⟨i₀, h₀, hp.tail ⟨hj, hD, hk⟩⟩

/-- The cluster is the least set that holds `A₀` and is closed under the steps. -/
theorem cluster_minimal {X : Finset ι} (h₀ : A₀ ⊆ X)
    (hX : ∀ i ∈ X, ∀ j ∈ nb i, j ∈ D → lev j ≤ k → j ∈ X) : cluster nb lev A₀ k D ⊆ X := by
  intro j hj
  obtain ⟨i₀, hi, hp⟩ := mem_cluster.1 hj
  clear hj
  induction hp with
  | refl => exact h₀ hi
  | tail _ hs ih => exact hX _ ih _ hs.1 hs.2.1 hs.2.2

theorem mem_or_of_mem_cluster {j : ι} (hj : j ∈ cluster nb lev A₀ k D) :
    j ∈ A₀ ∨ (j ∈ D ∧ lev j ≤ k) := by
  obtain ⟨i₀, hi, hp⟩ := mem_cluster.1 hj
  rcases hp.cases_tail with h | ⟨b, _, hs⟩
  · left
    rwa [h]
  · exact Or.inr ⟨hs.2.1, hs.2.2⟩

theorem cluster_mono {k' : ℕ} (h : k ≤ k') :
    cluster nb lev A₀ k D ⊆ cluster nb lev A₀ k' D :=
  cluster_minimal subset_cluster fun _ hi _ hj hD hk ↦ cluster_closed hi hj hD (hk.trans h)

variable [DecidableEq ι]

/-- **The cluster reads the set `D` at the neighbours of the cluster alone.** -/
theorem cluster_congr {D' : Finset ι}
    (h : ∀ i ∈ (cluster nb lev A₀ k D).biUnion nb, i ∈ D' ↔ i ∈ D) :
    cluster nb lev A₀ k D' = cluster nb lev A₀ k D := by
  apply Subset.antisymm
  · exact cluster_minimal subset_cluster fun i hi j hj hD hk ↦
      cluster_closed hi hj ((h j (mem_biUnion.2 ⟨i, hi, hj⟩)).1 hD) hk
  · intro j hj
    obtain ⟨i₀, hi, hp⟩ := mem_cluster.1 hj
    clear hj
    induction hp with
    | refl => exact subset_cluster hi
    | tail hp hs ih =>
      exact cluster_closed ih hs.1
        ((h _ (mem_biUnion.2 ⟨_, mem_cluster.2 ⟨i₀, hi, hp⟩, hs.1⟩)).2 hs.2.1) hs.2.2

/-- **(1) `edgeOf`.** The links of `D` next to the cluster and not in it. -/
def edgeOf (nb : ι → Finset ι) (lev : ι → ℕ) (A₀ : Finset ι) (k : ℕ) (D : Finset ι) :
    Finset ι :=
  (D ∩ (cluster nb lev A₀ k D).biUnion nb) \ cluster nb lev A₀ k D

/-- **(1) `roughIn`.** The links of `D` in the cluster. -/
def roughIn (nb : ι → Finset ι) (lev : ι → ℕ) (A₀ : Finset ι) (k : ℕ) (D : Finset ι) :
    Finset ι :=
  D ∩ cluster nb lev A₀ k D

/-- **(1) `Levels`.** THE HEIGHTS OF THE LINKS: every link is among its at most `Δ` neighbours,
    the height grows by at most one from a link to a neighbour and is zero on `A₀`. -/
structure Levels (nb : ι → Finset ι) (lev : ι → ℕ) (A₀ : Finset ι) (Δ : ℕ) : Prop where
  self : ∀ i, i ∈ nb i
  step : ∀ i, ∀ j ∈ nb i, lev j ≤ lev i + 1
  zero : ∀ i ∈ A₀, lev i = 0
  card : ∀ i, (nb i).card ≤ Δ

variable {Δ : ℕ}

omit [DecidableEq ι] in
theorem Levels.lev_le (h : Levels nb lev A₀ Δ) {j : ι} (hj : j ∈ cluster nb lev A₀ k D) :
    lev j ≤ k := by
  rcases mem_or_of_mem_cluster hj with h1 | h1
  · rw [h.zero j h1]
    exact Nat.zero_le k
  · exact h1.2

/-- **The links next to the cluster of the height `k` are in the cluster of the height
    `k + 1`.** -/
theorem Levels.edgeOf_subset (h : Levels nb lev A₀ Δ) :
    edgeOf nb lev A₀ k D ⊆ roughIn nb lev A₀ (k + 1) D := by
  intro i hi
  obtain ⟨h1, -⟩ := mem_sdiff.1 hi
  obtain ⟨hD, h2⟩ := mem_inter.1 h1
  obtain ⟨c, hc, hic⟩ := mem_biUnion.1 h2
  refine mem_inter.2 ⟨hD, cluster_closed (cluster_mono k.le_succ hc) hic hD ?_⟩
  exact (h.step c i hic).trans (Nat.succ_le_succ (h.lev_le hc))

theorem Levels.card_roughIn_add_card_edgeOf_le (h : Levels nb lev A₀ Δ) :
    (roughIn nb lev A₀ k D).card + (edgeOf nb lev A₀ k D).card ≤
      (roughIn nb lev A₀ (k + 1) D).card := by
  rw [← card_union_of_disjoint]
  · refine card_le_card (union_subset ?_ h.edgeOf_subset)
    exact inter_subset_inter_left (cluster_mono k.le_succ)
  · rw [disjoint_left]
    intro i h1 h2
    exact (mem_sdiff.1 h2).2 (mem_inter.1 h1).2

omit [DecidableEq ι] in
/-- **A cluster that reaches the height `n` has at every height `k ≤ n` a link of this height that
    is reached at heights up to `k`.** -/
theorem Levels.exists_height (h : Levels nb lev A₀ Δ) {n : ℕ}
    (hn : ∃ i ∈ cluster nb lev A₀ n D, n ≤ lev i) (hk : k ≤ n) :
    ∃ i ∈ cluster nb lev A₀ k D, lev i = k := by
  have key : ∀ i ∈ cluster nb lev A₀ n D,
      i ∈ cluster nb lev A₀ k D ∨ ∃ j ∈ cluster nb lev A₀ k D, lev j = k := by
    intro i hi
    obtain ⟨i₀, h₀, hp⟩ := mem_cluster.1 hi
    clear hi
    induction hp with
    | refl => exact Or.inl (subset_cluster h₀)
    | tail _ hs ih =>
      rcases ih with hb | hj
      · rename_i b c _
        by_cases hc : lev c ≤ k
        · exact Or.inl (cluster_closed hb hs.1 hs.2.1 hc)
        · have h1 := h.step b c hs.1
          have h2 := h.lev_le hb
          exact Or.inr ⟨b, hb, by omega⟩
      · exact Or.inr hj
  obtain ⟨i, hi, hin⟩ := hn
  rcases key i hi with h1 | h1
  · have h2 := h.lev_le h1
    exact ⟨i, h1, by omega⟩
  · exact h1

/-- **It has at least `k` links of `D` at heights up to `k`.** -/
theorem Levels.le_card_roughIn (h : Levels nb lev A₀ Δ) {n : ℕ}
    (hn : ∃ i ∈ cluster nb lev A₀ n D, n ≤ lev i) (hk : k ≤ n) :
    k ≤ (roughIn nb lev A₀ k D).card := by
  have h1 : Finset.Icc 1 k ⊆ (roughIn nb lev A₀ k D).image lev := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.1 hj
    obtain ⟨i, hi, hij⟩ := h.exists_height hn (hj2.trans hk)
    refine mem_image.2 ⟨i, mem_inter.2 ⟨?_, cluster_mono hj2 hi⟩, hij⟩
    rcases mem_or_of_mem_cluster hi with h2 | h2
    · have h3 := h.zero i h2
      omega
    · exact h2.1
  calc k = (Finset.Icc 1 k).card := by simp
    _ ≤ ((roughIn nb lev A₀ k D).image lev).card := card_le_card h1
    _ ≤ (roughIn nb lev A₀ k D).card := card_image_le

/-- **(1) `Levels.exists_thin`.** A CLUSTER THAT REACHES THE HEIGHT `n` IS THIN AT A SPHERE: if the
    number of links up to the height `n` is below `(1 + 1 / (2 K)) ^ (n - m)`, at a height between
    `m` and `n` the links of `D` next to the cluster are at most one `2 K`-th of those in it. -/
theorem Levels.exists_thin (h : Levels nb lev A₀ Δ) {K m n v : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hv : (univ.filter fun i ↦ lev i ≤ n).card ≤ v)
    (hg : (2 * K) ^ (n - m) * v < (2 * K + 1) ^ (n - m))
    (hn : ∃ i ∈ cluster nb lev A₀ n D, n ≤ lev i) :
    ∃ k ∈ Finset.Ico m n, 2 * K * (edgeOf nb lev A₀ k D).card ≤
      (roughIn nb lev A₀ k D).card := by
  by_contra hc
  push Not at hc
  have h1 : ∀ j : ℕ, m + j ≤ n → (2 * K + 1) ^ j * (roughIn nb lev A₀ m D).card ≤
      (2 * K) ^ j * (roughIn nb lev A₀ (m + j) D).card := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h2 := ih (by omega)
      have h3 := hc (m + j) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      have h4 := h.card_roughIn_add_card_edgeOf_le (k := m + j) (D := D)
      have h5 : (2 * K + 1) * (roughIn nb lev A₀ (m + j) D).card ≤
          2 * K * (roughIn nb lev A₀ (m + j + 1) D).card := by
        calc (2 * K + 1) * (roughIn nb lev A₀ (m + j) D).card
            = 2 * K * (roughIn nb lev A₀ (m + j) D).card +
              (roughIn nb lev A₀ (m + j) D).card := by ring
          _ ≤ 2 * K * (roughIn nb lev A₀ (m + j) D).card +
              2 * K * (edgeOf nb lev A₀ (m + j) D).card := by omega
          _ = 2 * K * ((roughIn nb lev A₀ (m + j) D).card +
              (edgeOf nb lev A₀ (m + j) D).card) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ h4
      calc (2 * K + 1) ^ (j + 1) * (roughIn nb lev A₀ m D).card
          = (2 * K + 1) * ((2 * K + 1) ^ j * (roughIn nb lev A₀ m D).card) := by ring
        _ ≤ (2 * K + 1) * ((2 * K) ^ j * (roughIn nb lev A₀ (m + j) D).card) :=
            Nat.mul_le_mul_left _ h2
        _ = (2 * K) ^ j * ((2 * K + 1) * (roughIn nb lev A₀ (m + j) D).card) := by ring
        _ ≤ (2 * K) ^ j * (2 * K * (roughIn nb lev A₀ (m + j + 1) D).card) :=
            Nat.mul_le_mul_left _ h5
        _ = (2 * K) ^ (j + 1) * (roughIn nb lev A₀ (m + (j + 1)) D).card := by
            rw [← add_assoc]
            ring
  have h2 := h1 (n - m) (by omega)
  rw [Nat.add_sub_of_le hmn] at h2
  have h3 : m ≤ (roughIn nb lev A₀ m D).card := h.le_card_roughIn hn hmn
  have h4 : (roughIn nb lev A₀ n D).card ≤ v := by
    refine (card_le_card fun i hi ↦ ?_).trans hv
    exact mem_filter.2 ⟨mem_univ i, h.lev_le (mem_inter.1 hi).2⟩
  have h5 : (2 * K + 1) ^ (n - m) ≤ (2 * K) ^ (n - m) * v :=
    calc (2 * K + 1) ^ (n - m) = (2 * K + 1) ^ (n - m) * 1 := (mul_one _).symm
      _ ≤ (2 * K + 1) ^ (n - m) * (roughIn nb lev A₀ m D).card :=
          Nat.mul_le_mul_left _ (hm.trans h3)
      _ ≤ _ := h2
      _ ≤ _ := Nat.mul_le_mul_left _ h4
  omega

/-- **(1) `shapeOf`.** The cluster, the links of `D` next to it and those in it. -/
def shapeOf (nb : ι → Finset ι) (lev : ι → ℕ) (A₀ : Finset ι) (k : ℕ) (D : Finset ι) :
    Finset ι × Finset ι × Finset ι :=
  (cluster nb lev A₀ k D, edgeOf nb lev A₀ k D, roughIn nb lev A₀ k D)

/-- The shape reads the set `D` at the neighbours of the cluster alone. -/
theorem Levels.shapeOf_congr (hl : Levels nb lev A₀ Δ) {D' : Finset ι}
    (h : ∀ i ∈ (cluster nb lev A₀ k D).biUnion nb, i ∈ D' ↔ i ∈ D) :
    shapeOf nb lev A₀ k D' = shapeOf nb lev A₀ k D := by
  have h1 := cluster_congr h
  unfold shapeOf edgeOf roughIn
  rw [h1]
  have h2 : D' ∩ (cluster nb lev A₀ k D).biUnion nb = D ∩ (cluster nb lev A₀ k D).biUnion nb := by
    ext i
    rw [mem_inter, mem_inter]
    exact ⟨fun hi ↦ ⟨(h i hi.2).1 hi.1, hi.2⟩, fun hi ↦ ⟨(h i hi.2).2 hi.1, hi.2⟩⟩
  have h3 : D' ∩ cluster nb lev A₀ k D = D ∩ cluster nb lev A₀ k D := by
    ext i
    rw [mem_inter, mem_inter]
    have h4 : i ∈ cluster nb lev A₀ k D → i ∈ (cluster nb lev A₀ k D).biUnion nb :=
      fun hi ↦ mem_biUnion.2 ⟨i, hi, hl.self i⟩
    exact ⟨fun hi ↦ ⟨(h i (h4 hi.2)).1 hi.1, hi.2⟩, fun hi ↦ ⟨(h i (h4 hi.2)).2 hi.1, hi.2⟩⟩
  rw [h2, h3]

/-- The sets that agree with a given one on `B` are a part `2 ^ (- |B|)` of all sets. -/
theorem two_pow_card_le_mul_card_agree (B D : Finset ι) :
    2 ^ Fintype.card ι ≤
      2 ^ B.card * (univ.filter fun D' : Finset ι ↦ ∀ i ∈ B, i ∈ D' ↔ i ∈ D).card := by
  rw [← Fintype.card_finset, ← card_univ, ← card_powerset, ← card_product]
  refine card_le_card_of_injOn (fun D' ↦ (D' ∩ B, (D ∩ B) ∪ (D' \ B))) ?_ ?_
  · intro D' _
    refine mem_product.2 ⟨mem_powerset.2 inter_subset_right, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    intro i hi
    simp [hi]
  · intro D₁ _ D₂ _ h12
    obtain ⟨h1, h2⟩ := Prod.mk.inj h12
    ext i
    by_cases hi : i ∈ B
    · have h3 : i ∈ D₁ ∩ B ↔ i ∈ D₂ ∩ B := by rw [h1]
      simpa [hi] using h3
    · have h3 : i ∈ (D ∩ B) ∪ (D₁ \ B) ↔ i ∈ (D ∩ B) ∪ (D₂ \ B) := by rw [h2]
      simpa [hi] using h3

/-- **The sets with a given shape are at least a part `2 ^ (- Δ |X|)` of all sets**, `X` the
    cluster. -/
theorem Levels.two_pow_card_le (h : Levels nb lev A₀ Δ) (k : ℕ) (D : Finset ι) :
    2 ^ Fintype.card ι ≤ 2 ^ (Δ * (shapeOf nb lev A₀ k D).1.card) *
      (univ.filter fun D' ↦ shapeOf nb lev A₀ k D' = shapeOf nb lev A₀ k D).card := by
  have h1 : ((cluster nb lev A₀ k D).biUnion nb).card ≤
      Δ * (shapeOf nb lev A₀ k D).1.card :=
    (card_biUnion_le_card_mul _ _ Δ fun i _ ↦ h.card i).trans (mul_comm _ _).le
  refine (two_pow_card_le_mul_card_agree ((cluster nb lev A₀ k D).biUnion nb) D).trans ?_
  refine Nat.mul_le_mul (Nat.pow_le_pow_right two_pos h1) (card_le_card fun D' hD' ↦ ?_)
  exact mem_filter.2 ⟨mem_univ _, h.shapeOf_congr (mem_filter.1 hD').2⟩

omit [DecidableEq ι] in
/-- **(1) `sum_image_le`.** THE SUM OVER THE VALUES OF A FUNCTION OF THE SUBSETS, each value taken
    by at least a part `2 ^ (- b)` of all subsets, is at most the largest value times
    `2 ^ b`. -/
theorem sum_image_le {β : Type*} [DecidableEq β] (g : Finset ι → β) (b : β → ℕ)
    (hb : ∀ D : Finset ι, 2 ^ Fintype.card ι ≤
      2 ^ b (g D) * (univ.filter fun D' ↦ g D' = g D).card)
    (s : Finset (Finset ι)) {c : β → ℝ} {C : ℝ} (hc0 : ∀ D ∈ s, 0 ≤ c (g D))
    (hc : ∀ D ∈ s, c (g D) * 2 ^ b (g D) ≤ C) (hC : 0 ≤ C) : ∑ q ∈ s.image g, c q ≤ C := by
  have hN : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
  have h1 : (∑ q ∈ s.image g, c q) * 2 ^ Fintype.card ι ≤ C * 2 ^ Fintype.card ι := by
    calc (∑ q ∈ s.image g, c q) * 2 ^ Fintype.card ι
        = ∑ q ∈ s.image g, c q * 2 ^ Fintype.card ι := sum_mul _ _ _
      _ ≤ ∑ q ∈ s.image g, C * ((univ.filter fun D' ↦ g D' = q).card : ℝ) := by
          refine sum_le_sum fun q hq ↦ ?_
          obtain ⟨D, hD, rfl⟩ := mem_image.1 hq
          have h2 : (2 : ℝ) ^ Fintype.card ι ≤
              2 ^ b (g D) * ((univ.filter fun D' ↦ g D' = g D).card : ℝ) := by
            exact_mod_cast hb D
          calc c (g D) * 2 ^ Fintype.card ι
              ≤ c (g D) * (2 ^ b (g D) * ((univ.filter fun D' ↦ g D' = g D).card : ℝ)) :=
                mul_le_mul_of_nonneg_left h2 (hc0 D hD)
            _ = c (g D) * 2 ^ b (g D) * ((univ.filter fun D' ↦ g D' = g D).card : ℝ) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (hc D hD) (Nat.cast_nonneg _)
      _ = C * ((∑ q ∈ s.image g, (univ.filter fun D' ↦ g D' = q).card : ℕ) : ℝ) := by
          rw [← mul_sum]
          push_cast
          rfl
      _ ≤ C * 2 ^ Fintype.card ι := by
          refine mul_le_mul_of_nonneg_left ?_ hC
          rw [sum_card_fiberwise_eq_card_filter]
          have h3 : ((univ : Finset (Finset ι)).filter fun D' ↦ g D' ∈ s.image g).card ≤
              2 ^ Fintype.card ι := by
            rw [← Fintype.card_finset]
            exact card_le_univ _
          exact_mod_cast h3
  exact le_of_mul_le_mul_right h1 hN

end Clusters

/-! ### 2. The price of a set of rough links -/

section Price

variable {ι T S : Type*} [Fintype ι] [DecidableEq ι] [Fintype T]

open Classical in
/-- **(2) `badSet`.** The links at which a field has a rough value. -/
def badSet (bad : ι → Set S) (z : ι → S) : Finset ι := univ.filter fun i ↦ z i ∈ bad i

omit [DecidableEq ι] in
theorem mem_badSet {bad : ι → Set S} {z : ι → S} {i : ι} : i ∈ badSet bad z ↔ z i ∈ bad i := by
  unfold badSet
  simp

/-- **(2) `TermsNear`.** THE TERMS OF THE COST: two terms with a common link have their links
    among the neighbours of each other's, and at most `a` terms read one link. -/
structure TermsNear (rd : T → Finset ι) (nb : ι → Finset ι) (a : ℕ) : Prop where
  two : ∀ t t' i j l, i ∈ rd t → j ∈ rd t → j ∈ rd t' → l ∈ rd t' → l ∈ nb i
  count : ∀ i, (univ.filter fun t ↦ i ∈ rd t).card ≤ a

variable [MeasurableSpace S]

omit [DecidableEq ι] in
theorem measurableSet_badSet {bad : ι → Set S} (hb : ∀ i, MeasurableSet (bad i))
    (Q : Finset ι → Prop) : MeasurableSet {z : ι → S | Q (badSet bad z)} := by
  classical
  have h1 : {z : ι → S | Q (badSet bad z)} = ⋃ D ∈ (univ.filter Q : Finset (Finset ι)),
      ⋂ i, {z : ι → S | z i ∈ bad i ↔ i ∈ D} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, mem_filter, mem_univ, true_and,
      exists_prop]
    constructor
    · intro h
      exact ⟨badSet bad z, h, fun i ↦ mem_badSet.symm⟩
    · rintro ⟨D, hD, h⟩
      have h2 : badSet bad z = D := by
        ext i
        rw [mem_badSet]
        exact h i
      rwa [h2]
  rw [h1]
  refine Finset.measurableSet_biUnion _ fun D _ ↦ MeasurableSet.iInter fun i ↦ ?_
  have h2 : MeasurableSet {z : ι → S | z i ∈ bad i} := (measurable_pi_apply i) (hb i)
  by_cases hi : i ∈ D
  · have h3 : {z : ι → S | z i ∈ bad i ↔ i ∈ D} = {z | z i ∈ bad i} := by
      ext z
      simp [hi]
    rw [h3]
    exact h2
  · have h3 : {z : ι → S | z i ∈ bad i ↔ i ∈ D} = {z | z i ∈ bad i}ᶜ := by
      ext z
      simp [hi]
    rw [h3]
    exact h2.compl

/-- **(2) `LocalCosts`.** THE FACTORS OF THE WEIGHT: each reads the links of its term and lies
    between a positive number `ω` and one. -/
structure LocalCosts (rd : T → Finset ι) (E : T → (ι → S) → ℝ) (ω : ℝ) : Prop where
  meas : ∀ t, Measurable (E t)
  reads : ∀ t z z', (∀ i ∈ rd t, z i = z' i) → E t z = E t z'
  le_one : ∀ t z, E t z ≤ 1
  ge : ∀ t z, ω ≤ E t z

/-- **(2) `CleanUpTo`.** A term that reads a link of at most the height `n` costs nothing at a
    field that is rough at none of its links. -/
def CleanUpTo (rd : T → Finset ι) (E : T → (ι → S) → ℝ) (bad : ι → Set S) (lev : ι → ℕ)
    (n : ℕ) : Prop :=
  ∀ t z, (∃ i ∈ rd t, lev i ≤ n) → (∀ i ∈ rd t, z i ∉ bad i) → E t z = 1

/-- **(2) `costLaw`.** THE LAW OF INDEPENDENT LINKS TIMES THE FACTORS OF THE COST, not divided by
    its mass. -/
def costLaw (μ : ι → Measure S) (E : T → (ι → S) → ℝ) : Measure (ι → S) :=
  (Measure.pi μ).withDensity fun z ↦ ∏ t, ENNReal.ofReal (E t z)

variable {rd : T → Finset ι} {E : T → (ι → S) → ℝ} {ω : ℝ} {bad : ι → Set S} {nb : ι → Finset ι}
  {lev : ι → ℕ} {a n : ℕ} {μ : ι → Measure S} [∀ i, IsProbabilityMeasure (μ i)]

omit [Fintype ι] [DecidableEq ι] in
theorem LocalCosts.measurable_prod (hE : LocalCosts rd E ω) :
    Measurable fun z ↦ ∏ t, ENNReal.ofReal (E t z) :=
  Finset.measurable_prod _ fun t _ ↦ (hE.meas t).ennreal_ofReal

/-- **(2) THE PRICE OF A SET OF ROUGH LINKS AT ANY FIELD ELSEWHERE.** The mass of the fields whose
    rough links in a set `X` are `Z` and whose rough links next to `X` are `Y`: the links of `X` are
    drawn again among the near ones; the terms that read `Y` cost at most `ω` each, all others that
    read `X` nothing. -/
theorem costLaw_shape_le (hb : ∀ i, MeasurableSet (bad i)) (hE : LocalCosts rd E ω) (hω1 : ω ≤ 1)
    (hT : TermsNear rd nb a) (hc : CleanUpTo rd E bad lev n) {ε : ℝ≥0∞}
    (hε : ∀ i, lev i ≤ n → μ i (bad i) ≤ ε) (X Y Z : Finset ι) (hX : ∀ i ∈ X, lev i ≤ n) :
    costLaw μ E {z | (badSet bad z ∩ X.biUnion nb) \ X = Y ∧ badSet bad z ∩ X = Z} *
        ((1 - ε) ^ X.card * ENNReal.ofReal ω ^ (a * Y.card)) ≤
      ε ^ Z.card * costLaw μ E Set.univ := by
  classical
  set w : (ι → S) → ℝ≥0∞ := fun z ↦ ∏ t, ENNReal.ofReal (E t z) with hw
  have hwm : Measurable w := hE.measurable_prod
  set A : Set (ι → S) :=
    {z | (badSet bad z ∩ X.biUnion nb) \ X = Y ∧ badSet bad z ∩ X = Z} with hAdef
  have hA : MeasurableSet A :=
    measurableSet_badSet hb fun D ↦ (D ∩ X.biUnion nb) \ X = Y ∧ D ∩ X = Z
  by_cases hZ : Z ⊆ X
  swap
  · have h0 : A = ∅ := by
      ext z
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, h⟩
      exact hZ (h ▸ inter_subset_right)
    rw [h0, measure_empty, zero_mul]
    exact zero_le
  have hω : ENNReal.ofReal ω ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hω1
  unfold costLaw
  rw [withDensity_apply _ hA, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← lintegral_indicator hA]
  change (∫⁻ z, A.indicator w z ∂Measure.pi μ) * _ ≤ ε ^ Z.card * ∫⁻ z, w z ∂Measure.pi μ
  rw [← lintegral_mul_const _ (hwm.indicator hA), ← lintegral_const_mul _ hwm]
  refine lintegral_le_of_lmarginal_le X ((hwm.indicator hA).mul_const _) (hwm.const_mul _)
    fun x ↦ ?_
  have hin : ∀ (y : X → S) (i : ι) (hi : i ∈ X), updateFinset x X y i = y ⟨i, hi⟩ :=
    fun y i hi ↦ by simp [updateFinset, hi]
  have hout : ∀ (y : X → S) (i : ι), i ∉ X → updateFinset x X y i = x i :=
    fun y i hi ↦ by simp [updateFinset, hi]
  set F : Finset T := univ.filter fun t ↦ ∀ i ∈ rd t, i ∉ X with hF
  set g : ℝ≥0∞ := ∏ t ∈ F, ENNReal.ofReal (E t x) with hg
  have hoff : ∀ y : X → S, ∏ t ∈ F, ENNReal.ofReal (E t (updateFinset x X y)) = g := by
    intro y
    refine prod_congr rfl fun t ht ↦ ?_
    rw [hE.reads t _ x fun i hi ↦ hout y i ((mem_filter.1 ht).2 i hi)]
  have hsplit : ∀ y : X → S, w (updateFinset x X y) =
      (∏ t ∈ Fᶜ, ENNReal.ofReal (E t (updateFinset x X y))) * g := by
    intro y
    rw [← hoff y, mul_comm]
    exact (prod_mul_prod_compl F _).symm
  change (∫⁻ y : X → S, A.indicator w (updateFinset x X y) *
      ((1 - ε) ^ X.card * ENNReal.ofReal ω ^ (a * Y.card)) ∂Measure.pi fun i : X ↦ μ i) ≤
    ∫⁻ y : X → S, ε ^ Z.card * w (updateFinset x X y) ∂Measure.pi fun i : X ↦ μ i
  by_cases hq : ∀ i ∈ X.biUnion nb, i ∉ X → i ∉ Y → x i ∉ bad i
  swap
  · push Not at hq
    obtain ⟨i, hi, hiX, hiY, hix⟩ := hq
    have h0 : ∀ y : X → S, A.indicator w (updateFinset x X y) = 0 := by
      intro y
      refine Set.indicator_of_notMem (fun hz ↦ hiY ?_) _
      rw [← hz.1]
      refine mem_sdiff.2 ⟨mem_inter.2 ⟨mem_badSet.2 ?_, hi⟩, hiX⟩
      rw [hout y i hiX]
      exact hix
    calc (∫⁻ y : X → S, A.indicator w (updateFinset x X y) *
          ((1 - ε) ^ X.card * ENNReal.ofReal ω ^ (a * Y.card)) ∂Measure.pi fun i : X ↦ μ i)
        = 0 := by simp [h0]
      _ ≤ _ := zero_le
  -- the box of the rough links and the box of the near ones
  set bx : X → Set S := fun i ↦ if i.1 ∈ Z then bad i.1 else Set.univ with hbx
  set gx : X → Set S := fun i ↦ (bad i.1)ᶜ with hgx
  have hbm : MeasurableSet (Set.univ.pi bx) := by
    refine MeasurableSet.univ_pi fun i ↦ ?_
    rw [hbx]
    dsimp only
    split_ifs
    · exact hb i.1
    · exact MeasurableSet.univ
  have hgm : MeasurableSet (Set.univ.pi gx) := MeasurableSet.univ_pi fun i ↦ (hb i.1).compl
  have hup : ∀ y : X → S, A.indicator w (updateFinset x X y) ≤
      (Set.univ.pi bx).indicator (fun _ ↦ g) y := by
    intro y
    by_cases hz : updateFinset x X y ∈ A
    · have hy : y ∈ Set.univ.pi bx := by
        intro i _
        by_cases hi : i.1 ∈ Z
        · have h1 : i.1 ∈ badSet bad (updateFinset x X y) ∩ X := by
            rw [hz.2]
            exact hi
          have h2 := mem_badSet.1 (mem_inter.1 h1).1
          rw [hin y i.1 i.2] at h2
          simpa [hbx, hi] using h2
        · simp [hbx, hi]
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem hy, hsplit y]
      calc (∏ t ∈ Fᶜ, ENNReal.ofReal (E t (updateFinset x X y))) * g ≤ 1 * g := by
            gcongr
            refine Finset.prod_le_one fun t _ ↦ ?_
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (hE.le_one t _)
        _ = g := one_mul g
    · rw [Set.indicator_of_notMem hz]
      exact zero_le
  have hlo : ∀ y : X → S, (Set.univ.pi gx).indicator
      (fun _ ↦ ENNReal.ofReal ω ^ (a * Y.card) * g) y ≤ w (updateFinset x X y) := by
    intro y
    by_cases hy : y ∈ Set.univ.pi gx
    swap
    · rw [Set.indicator_of_notMem hy]
      exact zero_le
    rw [Set.indicator_of_mem hy, hsplit y]
    gcongr
    set B : Finset T := Fᶜ.filter fun t ↦ ∃ i ∈ rd t, i ∈ Y with hB
    have hcard : B.card ≤ a * Y.card := by
      have h1 : B ⊆ Y.biUnion fun i ↦ univ.filter fun t ↦ i ∈ rd t := by
        intro t ht
        obtain ⟨i, hi, hiY⟩ := (mem_filter.1 ht).2
        exact mem_biUnion.2 ⟨i, hiY, mem_filter.2 ⟨mem_univ t, hi⟩⟩
      refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ a fun i _ ↦
        hT.count i).trans ?_)
      rw [mul_comm]
    calc ENNReal.ofReal ω ^ (a * Y.card) ≤ ENNReal.ofReal ω ^ B.card :=
          pow_le_pow_right_of_le_one' hω hcard
      _ = ∏ _t ∈ B, ENNReal.ofReal ω := (prod_const _).symm
      _ ≤ ∏ t ∈ B, ENNReal.ofReal (E t (updateFinset x X y)) :=
          Finset.prod_le_prod fun t _ ↦ ENNReal.ofReal_le_ofReal (hE.ge t _)
      _ = ∏ t ∈ Fᶜ, ENNReal.ofReal (E t (updateFinset x X y)) := by
          refine prod_subset (filter_subset _ _) fun t ht htB ↦ ?_
          have h1 : ∃ j ∈ rd t, j ∈ X := by
            by_contra h
            push Not at h
            exact (mem_compl.1 ht) (mem_filter.2 ⟨mem_univ t, h⟩)
          obtain ⟨j, hj, hjX⟩ := h1
          have h2 : ∀ i ∈ rd t, i ∉ Y := fun i hi hiY ↦
            htB (mem_filter.2 ⟨ht, i, hi, hiY⟩)
          rw [hc t _ ⟨j, hj, hX j hjX⟩ fun i hi ↦ ?_, ENNReal.ofReal_one]
          by_cases hiX : i ∈ X
          · rw [hin y i hiX]
            exact hy ⟨i, hiX⟩ (Set.mem_univ _)
          · rw [hout y i hiX]
            exact hq i (mem_biUnion.2 ⟨j, hjX, hT.two t t j j i hj hj hj hi⟩) hiX (h2 i hi)
  have hbadbox : (Measure.pi fun i : X ↦ μ i) (Set.univ.pi bx) ≤ ε ^ Z.card := by
    rw [Measure.pi_pi]
    calc ∏ i : X, μ i (bx i) = ∏ i ∈ X, μ i (if i ∈ Z then bad i else Set.univ) :=
          prod_coe_sort X fun i ↦ μ i (if i ∈ Z then bad i else Set.univ)
      _ = ∏ i ∈ Z, μ i (if i ∈ Z then bad i else Set.univ) :=
          (prod_subset hZ fun i _ hi ↦ by simp [hi]).symm
      _ ≤ ∏ _i ∈ Z, ε := by
          refine Finset.prod_le_prod fun i hi ↦ ?_
          simpa [hi] using hε i (hX i (hZ hi))
      _ = ε ^ Z.card := prod_const _
  have hgoodbox : (1 - ε) ^ X.card ≤ (Measure.pi fun i : X ↦ μ i) (Set.univ.pi gx) := by
    rw [Measure.pi_pi]
    calc (1 - ε) ^ X.card = ∏ _i ∈ X, (1 - ε) := (prod_const _).symm
      _ ≤ ∏ i ∈ X, μ i (bad i)ᶜ := by
          refine Finset.prod_le_prod fun i hi ↦ ?_
          rw [prob_compl_eq_one_sub (hb i)]
          exact tsub_le_tsub_left (hε i (hX i hi)) _
      _ = ∏ i : X, μ i (gx i) := (prod_coe_sort X fun i ↦ μ i (bad i)ᶜ).symm
  calc (∫⁻ y : X → S, A.indicator w (updateFinset x X y) *
        ((1 - ε) ^ X.card * ENNReal.ofReal ω ^ (a * Y.card)) ∂Measure.pi fun i : X ↦ μ i)
      ≤ ∫⁻ y : X → S, (Set.univ.pi bx).indicator (fun _ ↦ g) y *
        ((1 - ε) ^ X.card * ENNReal.ofReal ω ^ (a * Y.card)) ∂Measure.pi fun i : X ↦ μ i := by
        refine lintegral_mono fun y ↦ ?_
        gcongr
        exact hup y
    _ = g * (Measure.pi fun i : X ↦ μ i) (Set.univ.pi bx) *
        ((1 - ε) ^ X.card * ENNReal.ofReal ω ^ (a * Y.card)) := by
        rw [lintegral_mul_const _ (measurable_const.indicator hbm), lintegral_indicator_const hbm]
    _ ≤ g * ε ^ Z.card * ((1 - ε) ^ X.card * ENNReal.ofReal ω ^ (a * Y.card)) := by gcongr
    _ = ε ^ Z.card * (ENNReal.ofReal ω ^ (a * Y.card) * g * (1 - ε) ^ X.card) := by ring
    _ ≤ ε ^ Z.card * (ENNReal.ofReal ω ^ (a * Y.card) * g *
        (Measure.pi fun i : X ↦ μ i) (Set.univ.pi gx)) := by gcongr
    _ = ε ^ Z.card * ∫⁻ y : X → S, (Set.univ.pi gx).indicator
        (fun _ ↦ ENNReal.ofReal ω ^ (a * Y.card) * g) y ∂Measure.pi fun i : X ↦ μ i := by
        rw [lintegral_indicator_const hgm]
    _ ≤ ε ^ Z.card * ∫⁻ y : X → S, w (updateFinset x X y) ∂Measure.pi fun i : X ↦ μ i := by
        gcongr with y
        exact hlo y
    _ = ∫⁻ y : X → S, ε ^ Z.card * w (updateFinset x X y) ∂Measure.pi fun i : X ↦ μ i :=
        (lintegral_const_mul _ (hwm.comp measurable_updateFinset)).symm

end Price

/-! ### 3. How far a cluster of rough links reaches -/

section Reach

variable {ι T S : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [MeasurableSpace S]
  {rd : T → Finset ι} {E : T → (ι → S) → ℝ} {ω : ℝ} {bad : ι → Set S} {nb : ι → Finset ι}
  {lev : ι → ℕ} {A₀ : Finset ι} {a n Δ K : ℕ} {μ : ι → Measure S}
  [∀ i, IsProbabilityMeasure (μ i)] {δ : ℝ}

omit [DecidableEq ι] in
theorem LocalCosts.costLaw_univ_le (hE : LocalCosts rd E ω) : costLaw μ E Set.univ ≤ 1 := by
  unfold costLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc (∫⁻ z, ∏ t, ENNReal.ofReal (E t z) ∂Measure.pi μ) ≤ ∫⁻ _z, 1 ∂Measure.pi μ := by
        refine lintegral_mono fun z ↦ Finset.prod_le_one fun t _ ↦ ?_
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (hE.le_one t z)
    _ = 1 := by rw [lintegral_one, measure_univ]

omit [DecidableEq ι] in
theorem LocalCosts.isFiniteMeasure (hE : LocalCosts rd E ω) : IsFiniteMeasure (costLaw μ E) :=
  ⟨hE.costLaw_univ_le.trans_lt ENNReal.one_lt_top⟩

omit [DecidableEq ι] in
/-- The mass of the law is positive. -/
theorem LocalCosts.costLaw_real_univ_pos (hE : LocalCosts rd E ω) (hω : 0 < ω) :
    0 < (costLaw μ E).real Set.univ := by
  have : IsFiniteMeasure (costLaw μ E) := hE.isFiniteMeasure
  refine ENNReal.toReal_pos (fun h0 ↦ ?_) (measure_ne_top _ _)
  have h1 : ENNReal.ofReal ω ^ Fintype.card T ≤ costLaw μ E Set.univ := by
    unfold costLaw
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ENNReal.ofReal ω ^ Fintype.card T
        = ∫⁻ _z : ι → S, ENNReal.ofReal ω ^ Fintype.card T ∂Measure.pi μ := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ z, ∏ t, ENNReal.ofReal (E t z) ∂Measure.pi μ := by
          refine lintegral_mono fun z ↦ ?_
          calc ENNReal.ofReal ω ^ Fintype.card T = ∏ _t : T, ENNReal.ofReal ω := by
                rw [prod_const, card_univ]
            _ ≤ ∏ t, ENNReal.ofReal (E t z) :=
                Finset.prod_le_prod fun t _ ↦ ENNReal.ofReal_le_ofReal (hE.ge t z)
  rw [h0, nonpos_iff_eq_zero] at h1
  exact (ENNReal.pow_pos (ENNReal.ofReal_pos.2 hω) _).ne' h1

/-- **(3) THE SAME PRICE IN REAL NUMBERS**: with rough values of the chance `δ ^ 2` and factors with
    `δ ^ (2 K) ≤ ω ^ a`, a set of rough links whose edge is at most one `2 K`-th of it has at most
    the part `2 ^ |X| δ ^ |Z|` of the mass. -/
theorem costLaw_real_shape_le (hb : ∀ i, MeasurableSet (bad i)) (hE : LocalCosts rd E ω)
    (hω0 : 0 < ω) (hω1 : ω ≤ 1) (hT : TermsNear rd nb a) (hc : CleanUpTo rd E bad lev n)
    (hδ0 : 0 < δ) (hδ : δ ^ 2 ≤ 1 / 2) (hK : δ ^ (2 * K) ≤ ω ^ a)
    (hε : ∀ i, lev i ≤ n → μ i (bad i) ≤ ENNReal.ofReal (δ ^ 2)) (X Y Z : Finset ι)
    (hX : ∀ i ∈ X, lev i ≤ n) (hYZ : 2 * K * Y.card ≤ Z.card) :
    (costLaw μ E).real {z | (badSet bad z ∩ X.biUnion nb) \ X = Y ∧ badSet bad z ∩ X = Z} ≤
      2 ^ X.card * δ ^ Z.card * (costLaw μ E).real Set.univ := by
  have : IsFiniteMeasure (costLaw μ E) := hE.isFiniteMeasure
  have hδ1 : δ ≤ 1 := by nlinarith
  have hδ2 : (0 : ℝ) ≤ δ ^ 2 := sq_nonneg δ
  have hle : ENNReal.ofReal (δ ^ 2) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h1 := costLaw_shape_le hb hE hω1 hT hc hε X Y Z hX
  have hfin : ENNReal.ofReal (δ ^ 2) ^ Z.card * costLaw μ E Set.univ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (measure_ne_top _ _)
  have h2 := ENNReal.toReal_mono hfin h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_ofReal hδ2, ENNReal.toReal_ofReal hω0.le] at h2
  change (costLaw μ E).real _ * _ ≤ _ * (costLaw μ E).real Set.univ at h2
  set q := (costLaw μ E).real {z | (badSet bad z ∩ X.biUnion nb) \ X = Y ∧ badSet bad z ∩ X = Z}
  set I := (costLaw μ E).real Set.univ
  have hq : 0 ≤ q := measureReal_nonneg
  have h3 : (1 / 2 : ℝ) ^ X.card ≤ (1 - δ ^ 2) ^ X.card :=
    pow_le_pow_left₀ (by norm_num) (by linarith) _
  have h4 : δ ^ Z.card ≤ ω ^ (a * Y.card) :=
    calc δ ^ Z.card ≤ δ ^ (2 * K * Y.card) := pow_le_pow_of_le_one hδ0.le hδ1 hYZ
      _ = (δ ^ (2 * K)) ^ Y.card := pow_mul _ _ _
      _ ≤ (ω ^ a) ^ Y.card := pow_le_pow_left₀ (by positivity) hK _
      _ = ω ^ (a * Y.card) := (pow_mul _ _ _).symm
  have h5 : q * ((1 / 2 : ℝ) ^ X.card * δ ^ Z.card) ≤ (δ ^ 2) ^ Z.card * I :=
    (mul_le_mul_of_nonneg_left (mul_le_mul h3 h4 (by positivity)
      (pow_nonneg (by linarith) _)) hq).trans h2
  have h6 : 0 < δ ^ Z.card := by positivity
  have h7 : (1 / 2 : ℝ) ^ X.card * 2 ^ X.card = 1 := by
    rw [← mul_pow]
    norm_num
  have h8 : q * δ ^ Z.card ≤ 2 ^ X.card * δ ^ Z.card * I * δ ^ Z.card := by
    calc q * δ ^ Z.card = q * ((1 / 2 : ℝ) ^ X.card * δ ^ Z.card) * 2 ^ X.card := by
          rw [show q * ((1 / 2 : ℝ) ^ X.card * δ ^ Z.card) * 2 ^ X.card =
            q * δ ^ Z.card * ((1 / 2 : ℝ) ^ X.card * 2 ^ X.card) by ring, h7, mul_one]
      _ ≤ (δ ^ 2) ^ Z.card * I * 2 ^ X.card := mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = 2 ^ X.card * δ ^ Z.card * I * δ ^ Z.card := by
          rw [← pow_mul, mul_comm 2 Z.card, pow_mul]
          ring
  exact le_of_mul_le_mul_right h8 h6

/-- **(3) `costLaw_thin_le`.** THE CLUSTERS WITH A THIN EDGE AND AT LEAST `j` ROUGH LINKS have at
    most the part `2 ^ ((Δ + 1) |A₀|) (2 ^ (Δ + 1) δ) ^ j` of the mass, whatever the laws and the
    factors above the height `n`. -/
theorem costLaw_thin_le (hb : ∀ i, MeasurableSet (bad i)) (hE : LocalCosts rd E ω)
    (hω0 : 0 < ω) (hω1 : ω ≤ 1) (hT : TermsNear rd nb a) (hl : Levels nb lev A₀ Δ)
    (hc : CleanUpTo rd E bad lev n) (hδ0 : 0 < δ) (hδ : 2 ^ (Δ + 1) * δ ≤ 1 / 2)
    (hK : δ ^ (2 * K) ≤ ω ^ a)
    (hε : ∀ i, lev i ≤ n → μ i (bad i) ≤ ENNReal.ofReal (δ ^ 2)) {k : ℕ} (hk : k ≤ n) (j : ℕ) :
    (costLaw μ E).real {z | 2 * K * (edgeOf nb lev A₀ k (badSet bad z)).card ≤
        (roughIn nb lev A₀ k (badSet bad z)).card ∧
        j ≤ (roughIn nb lev A₀ k (badSet bad z)).card} ≤
      2 ^ ((Δ + 1) * A₀.card) * (2 ^ (Δ + 1) * δ) ^ j * (costLaw μ E).real Set.univ := by
  classical
  have : IsFiniteMeasure (costLaw μ E) := hE.isFiniteMeasure
  set I := (costLaw μ E).real Set.univ with hI
  have hI0 : 0 ≤ I := measureReal_nonneg
  have h2Δ : (1 : ℝ) ≤ 2 ^ (Δ + 1) := one_le_pow₀ (by norm_num)
  have hδh : δ ≤ 1 / 2 := by nlinarith
  have hδsq : δ ^ 2 ≤ 1 / 2 := by nlinarith
  set s : Finset (Finset ι) := univ.filter fun D ↦
    2 * K * (edgeOf nb lev A₀ k D).card ≤ (roughIn nb lev A₀ k D).card ∧
      j ≤ (roughIn nb lev A₀ k D).card with hs
  have hsub : {z | 2 * K * (edgeOf nb lev A₀ k (badSet bad z)).card ≤
        (roughIn nb lev A₀ k (badSet bad z)).card ∧
        j ≤ (roughIn nb lev A₀ k (badSet bad z)).card} ⊆
      ⋃ q ∈ s.image (shapeOf nb lev A₀ k),
        {z : ι → S | (badSet bad z ∩ q.1.biUnion nb) \ q.1 = q.2.1 ∧
          badSet bad z ∩ q.1 = q.2.2} := by
    intro z hz
    refine Set.mem_iUnion₂.2 ⟨shapeOf nb lev A₀ k (badSet bad z),
      mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hz⟩), rfl, rfl⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  have h1 : ∀ q ∈ s.image (shapeOf nb lev A₀ k), (costLaw μ E).real
      {z : ι → S | (badSet bad z ∩ q.1.biUnion nb) \ q.1 = q.2.1 ∧ badSet bad z ∩ q.1 = q.2.2} ≤
      2 ^ q.1.card * δ ^ q.2.2.card * I := by
    intro q hq
    obtain ⟨D, hD, rfl⟩ := mem_image.1 hq
    exact costLaw_real_shape_le hb hE hω0 hω1 hT hc hδ0 hδsq hK hε _ _ _
      (fun i hi ↦ (hl.lev_le hi).trans hk) (mem_filter.1 hD).2.1
  refine (sum_le_sum h1).trans ?_
  refine sum_image_le (shapeOf nb lev A₀ k) (fun q ↦ Δ * q.1.card)
    (fun D ↦ hl.two_pow_card_le k D) s (c := fun q ↦ 2 ^ q.1.card * δ ^ q.2.2.card * I)
    (fun D _ ↦ by positivity) (fun D hD ↦ ?_) (by positivity)
  have hj : j ≤ (roughIn nb lev A₀ k D).card := (mem_filter.1 hD).2.2
  have hcard : (cluster nb lev A₀ k D).card ≤ A₀.card + (roughIn nb lev A₀ k D).card := by
    refine (card_le_card fun i hi ↦ ?_).trans (card_union_le _ _)
    rcases mem_or_of_mem_cluster hi with h | h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_inter.2 ⟨h.1, hi⟩)
  change 2 ^ (cluster nb lev A₀ k D).card * δ ^ (roughIn nb lev A₀ k D).card * I *
    2 ^ (Δ * (cluster nb lev A₀ k D).card) ≤ _
  set x := (cluster nb lev A₀ k D).card
  set r := (roughIn nb lev A₀ k D).card
  calc (2 : ℝ) ^ x * δ ^ r * I * 2 ^ (Δ * x) = 2 ^ ((Δ + 1) * x) * δ ^ r * I := by
        rw [add_mul, one_mul, pow_add]
        ring
    _ ≤ 2 ^ ((Δ + 1) * (A₀.card + r)) * δ ^ r * I := by
        gcongr
        norm_num
    _ = 2 ^ ((Δ + 1) * A₀.card) * (2 ^ (Δ + 1) * δ) ^ r * I := by
        rw [mul_add, pow_add, mul_pow, ← pow_mul]
        ring
    _ ≤ 2 ^ ((Δ + 1) * A₀.card) * (2 ^ (Δ + 1) * δ) ^ j * I := by
        gcongr ?_ * ?_ * _
        exact pow_le_pow_of_le_one (by positivity) (by linarith) hj

/-- A geometric sum with a ratio at most one half. -/
theorem sum_Ico_pow_le {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2) {m n : ℕ} (hmn : m ≤ n) :
    ∑ k ∈ Finset.Ico m n, b ^ k ≤ 2 * b ^ m := by
  have h1 : ∑ k ∈ Finset.Ico m n, b ^ k ≤ 2 * (b ^ m - b ^ n) := by
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      rw [Finset.sum_Ico_succ_top hmn]
      have h2 : b ^ (n + 1) ≤ 1 / 2 * b ^ n := by
        rw [pow_succ, mul_comm]
        exact mul_le_mul_of_nonneg_right hb (pow_nonneg hb0 n)
      linarith
  have h3 : 0 ≤ b ^ n := pow_nonneg hb0 n
  linarith

/-- **(3) `costLaw_reach_le`.** THE CHANCE THAT THE CLUSTER REACHES THE HEIGHT `n`: with the number
    `v` of links up to the height `n` below the growth `(1 + 1 / (2 K)) ^ (n - m)` it is at most
    `2 · 2 ^ ((Δ + 1) |A₀|) (2 ^ (Δ + 1) δ) ^ m`. -/
theorem costLaw_reach_le (hb : ∀ i, MeasurableSet (bad i)) (hE : LocalCosts rd E ω)
    (hω0 : 0 < ω) (hω1 : ω ≤ 1) (hT : TermsNear rd nb a) (hl : Levels nb lev A₀ Δ)
    (hc : CleanUpTo rd E bad lev n) (hδ0 : 0 < δ) (hδ : 2 ^ (Δ + 1) * δ ≤ 1 / 2)
    (hK : δ ^ (2 * K) ≤ ω ^ a)
    (hε : ∀ i, lev i ≤ n → μ i (bad i) ≤ ENNReal.ofReal (δ ^ 2)) {m v : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) (hv : (univ.filter fun i ↦ lev i ≤ n).card ≤ v)
    (hg : (2 * K) ^ (n - m) * v < (2 * K + 1) ^ (n - m)) :
    (costLaw μ E).real {z | ∃ i ∈ cluster nb lev A₀ n (badSet bad z), n ≤ lev i} ≤
      2 * 2 ^ ((Δ + 1) * A₀.card) * (2 ^ (Δ + 1) * δ) ^ m * (costLaw μ E).real Set.univ := by
  have : IsFiniteMeasure (costLaw μ E) := hE.isFiniteMeasure
  set I := (costLaw μ E).real Set.univ with hI
  have hI0 : 0 ≤ I := measureReal_nonneg
  have hsub : {z | ∃ i ∈ cluster nb lev A₀ n (badSet bad z), n ≤ lev i} ⊆
      ⋃ k ∈ Finset.Ico m n, {z : ι → S | 2 * K * (edgeOf nb lev A₀ k (badSet bad z)).card ≤
        (roughIn nb lev A₀ k (badSet bad z)).card ∧
        k ≤ (roughIn nb lev A₀ k (badSet bad z)).card} := by
    intro z hz
    obtain ⟨k, hk, hthin⟩ := hl.exists_thin hm hmn hv hg hz
    exact Set.mem_iUnion₂.2
      ⟨k, hk, hthin, hl.le_card_roughIn hz (Finset.mem_Ico.1 hk).2.le⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  calc ∑ k ∈ Finset.Ico m n, (costLaw μ E).real
        {z : ι → S | 2 * K * (edgeOf nb lev A₀ k (badSet bad z)).card ≤
          (roughIn nb lev A₀ k (badSet bad z)).card ∧
          k ≤ (roughIn nb lev A₀ k (badSet bad z)).card}
      ≤ ∑ k ∈ Finset.Ico m n, 2 ^ ((Δ + 1) * A₀.card) * (2 ^ (Δ + 1) * δ) ^ k * I :=
        sum_le_sum fun k hk ↦ costLaw_thin_le hb hE hω0 hω1 hT hl hc hδ0 hδ hK hε
          (Finset.mem_Ico.1 hk).2.le k
    _ = 2 ^ ((Δ + 1) * A₀.card) * I * ∑ k ∈ Finset.Ico m n, (2 ^ (Δ + 1) * δ) ^ k := by
        rw [mul_sum]
        exact sum_congr rfl fun k _ ↦ by ring
    _ ≤ 2 ^ ((Δ + 1) * A₀.card) * I * (2 * (2 ^ (Δ + 1) * δ) ^ m) :=
        mul_le_mul_of_nonneg_left (sum_Ico_pow_le (by positivity) hδ hmn) (by positivity)
    _ = _ := by ring

/-- **(3) `costLaw_rough_near_le`.** THE CHANCE OF A ROUGH LINK NEXT TO `A₀` is at most
    `3 · 2 ^ ((Δ + 1) |A₀|) · 2 ^ (Δ + 1) δ`. -/
theorem costLaw_rough_near_le (hb : ∀ i, MeasurableSet (bad i)) (hE : LocalCosts rd E ω)
    (hω0 : 0 < ω) (hω1 : ω ≤ 1) (hT : TermsNear rd nb a) (hl : Levels nb lev A₀ Δ)
    (hc : CleanUpTo rd E bad lev n) (hδ0 : 0 < δ) (hδ : 2 ^ (Δ + 1) * δ ≤ 1 / 2)
    (hK : δ ^ (2 * K) ≤ ω ^ a)
    (hε : ∀ i, lev i ≤ n → μ i (bad i) ≤ ENNReal.ofReal (δ ^ 2)) {m v : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) (hv : (univ.filter fun i ↦ lev i ≤ n).card ≤ v)
    (hg : (2 * K) ^ (n - m) * v < (2 * K + 1) ^ (n - m)) :
    (costLaw μ E).real {z | ∃ i ∈ A₀.biUnion nb, z i ∈ bad i} ≤
      3 * 2 ^ ((Δ + 1) * A₀.card) * (2 ^ (Δ + 1) * δ) * (costLaw μ E).real Set.univ := by
  have : IsFiniteMeasure (costLaw μ E) := hE.isFiniteMeasure
  set I := (costLaw μ E).real Set.univ with hI
  have hI0 : 0 ≤ I := measureReal_nonneg
  have hsub : {z | ∃ i ∈ A₀.biUnion nb, z i ∈ bad i} ⊆
      {z | ∃ i ∈ cluster nb lev A₀ n (badSet bad z), n ≤ lev i} ∪
      {z : ι → S | 2 * K * (edgeOf nb lev A₀ n (badSet bad z)).card ≤
        (roughIn nb lev A₀ n (badSet bad z)).card ∧
        1 ≤ (roughIn nb lev A₀ n (badSet bad z)).card} := by
    rintro z ⟨i, hi, hzi⟩
    by_cases hr : ∃ i ∈ cluster nb lev A₀ n (badSet bad z), n ≤ lev i
    · exact Or.inl hr
    push Not at hr
    refine Or.inr ⟨?_, ?_⟩
    · have h0 : edgeOf nb lev A₀ n (badSet bad z) = ∅ := by
        refine eq_empty_of_forall_notMem fun j hj ↦ ?_
        obtain ⟨h1, h2⟩ := mem_sdiff.1 hj
        obtain ⟨hD, h3⟩ := mem_inter.1 h1
        obtain ⟨c, hcc, hjc⟩ := mem_biUnion.1 h3
        have h4 := hr c hcc
        have h5 := hl.step c j hjc
        exact h2 (cluster_closed hcc hjc hD (by omega))
      rw [h0, card_empty, mul_zero]
      exact Nat.zero_le _
    · obtain ⟨c, hcc, hic⟩ := mem_biUnion.1 hi
      have h1 := hl.step c i hic
      have h2 := hl.zero c hcc
      refine card_pos.2 ⟨i, mem_inter.2 ⟨mem_badSet.2 hzi, ?_⟩⟩
      exact cluster_closed (subset_cluster hcc) hic (mem_badSet.2 hzi) (by omega)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
  have h1 := costLaw_reach_le hb hE hω0 hω1 hT hl hc hδ0 hδ hK hε hm hmn hv hg
  have h2 := costLaw_thin_le hb hE hω0 hω1 hT hl hc hδ0 hδ hK hε le_rfl 1
  have h3 : (2 ^ (Δ + 1) * δ) ^ m ≤ (2 ^ (Δ + 1) * δ) ^ 1 :=
    pow_le_pow_of_le_one (by positivity) (by linarith) hm
  rw [pow_one] at h2 h3
  have h4 : 2 * 2 ^ ((Δ + 1) * A₀.card) * (2 ^ (Δ + 1) * δ) ^ m * I ≤
      2 * 2 ^ ((Δ + 1) * A₀.card) * (2 ^ (Δ + 1) * δ) * I := by gcongr
  calc _ ≤ 2 * 2 ^ ((Δ + 1) * A₀.card) * (2 ^ (Δ + 1) * δ) * I +
        2 ^ ((Δ + 1) * A₀.card) * (2 ^ (Δ + 1) * δ) * I := add_le_add (h1.trans h4) h2
    _ = _ := by ring

end Reach

/-! ### 4. Two copies of the links and their exchange -/

section Exchange

variable {ι T G : Type*}

/-- The first copy of a field of pairs. -/
def fstF (z : ι → G × G) : ι → G := fun i ↦ (z i).1

/-- The second copy of a field of pairs. -/
def sndF (z : ι → G × G) : ι → G := fun i ↦ (z i).2

/-- **(4) `badPair`.** A pair is rough when one of its two values is. -/
def badPair (bad : ι → Set G) (i : ι) : Set (G × G) := {p | p.1 ∈ bad i ∨ p.2 ∈ bad i}

/-- **(4) `costPair`.** The factors of two copies with their own costs. -/
def costPair (E E' : T → (ι → G) → ℝ) (t : T) (z : ι → G × G) : ℝ := E t (fstF z) * E' t (sndF z)

variable [Fintype ι] [DecidableEq ι]

/-- **(4) `swapOn`.** The two copies exchanged at the links of a set. -/
def swapOn (A : Finset ι) (z : ι → G × G) : ι → G × G := fun i ↦ if i ∈ A then (z i).swap else z i

omit [Fintype ι] in
theorem swapOn_of_mem {A : Finset ι} {i : ι} (hi : i ∈ A) (z : ι → G × G) :
    swapOn A z i = (z i).swap := by
  unfold swapOn
  simp [hi]

omit [Fintype ι] in
theorem swapOn_of_notMem {A : Finset ι} {i : ι} (hi : i ∉ A) (z : ι → G × G) :
    swapOn A z i = z i := by
  unfold swapOn
  simp [hi]

omit [Fintype ι] in
theorem swapOn_swapOn (A : Finset ι) (z : ι → G × G) : swapOn A (swapOn A z) = z := by
  funext i
  by_cases hi : i ∈ A
  · rw [swapOn_of_mem hi, swapOn_of_mem hi, Prod.swap_swap]
  · rw [swapOn_of_notMem hi, swapOn_of_notMem hi]

theorem badSet_swapOn (bad : ι → Set G) (A : Finset ι) (z : ι → G × G) :
    badSet (badPair bad) (swapOn A z) = badSet (badPair bad) z := by
  ext i
  rw [mem_badSet, mem_badSet]
  by_cases hi : i ∈ A
  · rw [swapOn_of_mem hi]
    exact Or.comm
  · rw [swapOn_of_notMem hi]

open Classical in
/-- **(4) `hullOf`.** A set of links with the links that share a term with it. -/
def hullOf (rd : T → Finset ι) (C : Finset ι) : Finset ι :=
  univ.filter fun l ↦ l ∈ C ∨ ∃ t, (∃ i ∈ C, i ∈ rd t) ∧ l ∈ rd t

open Classical in
theorem mem_hullOf {rd : T → Finset ι} {C : Finset ι} {l : ι} :
    l ∈ hullOf rd C ↔ l ∈ C ∨ ∃ t, (∃ i ∈ C, i ∈ rd t) ∧ l ∈ rd t := by
  unfold hullOf
  rw [mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩

variable [Fintype T] {rd : T → Finset ι} {nb : ι → Finset ι} {lev : ι → ℕ} {A₀ : Finset ι}
  {a n Δ : ℕ} {bad : ι → Set G}

/-- The links of the hull of a cluster below the height `n` have at most the height `n`. -/
theorem lev_le_of_mem_hullOf (hT : TermsNear rd nb a) (hl : Levels nb lev A₀ Δ) {C : Finset ι}
    (hC : ∀ i ∈ C, lev i < n) {i : ι} (hi : i ∈ hullOf rd C) : lev i ≤ n := by
  rcases mem_hullOf.1 hi with h | ⟨t, ⟨c, hc, hct⟩, hit⟩
  · exact (hC i h).le
  · have h1 := hl.step c i (hT.two t t c c i hct hct hct hit)
    have h2 := hC c hc
    omega

variable [MeasurableSpace G]

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_fstF : Measurable (fstF : (ι → G × G) → ι → G) :=
  measurable_pi_iff.2 fun i ↦ (measurable_pi_apply i).fst

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_sndF : Measurable (sndF : (ι → G × G) → ι → G) :=
  measurable_pi_iff.2 fun i ↦ (measurable_pi_apply i).snd

omit [Fintype ι] in
theorem measurable_swapOn (A : Finset ι) : Measurable (swapOn A : (ι → G × G) → ι → G × G) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  by_cases hi : i ∈ A
  · simp only [swapOn_of_mem hi]
    exact measurable_swap.comp (measurable_pi_apply i)
  · simp only [swapOn_of_notMem hi]
    exact measurable_pi_apply i

/-- **(4) The exchange at a set of links on which the two copies have the same laws keeps the law
    of the pairs.** -/
theorem measurePreserving_swapOn (ν ν' : ι → Measure G) [∀ i, IsProbabilityMeasure (ν i)]
    [∀ i, IsProbabilityMeasure (ν' i)] (A : Finset ι) (h : ∀ i ∈ A, ν i = ν' i) :
    MeasurePreserving (swapOn A) (Measure.pi fun i ↦ (ν i).prod (ν' i))
      (Measure.pi fun i ↦ (ν i).prod (ν' i)) := by
  have h1 : ∀ i, MeasurePreserving (fun p : G × G ↦ if i ∈ A then p.swap else p)
      ((ν i).prod (ν' i)) ((ν i).prod (ν' i)) := by
    intro i
    by_cases hi : i ∈ A
    · simp only [hi, ↓reduceIte]
      rw [h i hi]
      exact Measure.measurePreserving_swap
    · simp only [hi, ↓reduceIte]
      exact MeasurePreserving.id _
  exact measurePreserving_pi _ _ h1

variable {E E' : T → (ι → G) → ℝ} {ω : ℝ}

omit [Fintype ι] [DecidableEq ι] [Fintype T] in
theorem LocalCosts.pair (hE : LocalCosts rd E ω) (hE' : LocalCosts rd E' ω) (hω : 0 ≤ ω) :
    LocalCosts rd (costPair E E') (ω * ω) where
  meas t := ((hE.meas t).comp measurable_fstF).mul ((hE'.meas t).comp measurable_sndF)
  reads t z z' h := by
    unfold costPair
    rw [hE.reads t (fstF z) (fstF z') fun i hi ↦ by unfold fstF; rw [h i hi],
      hE'.reads t (sndF z) (sndF z') fun i hi ↦ by unfold sndF; rw [h i hi]]
  le_one t z :=
    (mul_le_of_le_one_left (hω.trans (hE'.ge t _)) (hE.le_one t _)).trans (hE'.le_one t _)
  ge t z := mul_le_mul (hE.ge t _) (hE'.ge t _) hω (hω.trans (hE.ge t _))

omit [Fintype ι] [DecidableEq ι] [Fintype T] [MeasurableSpace G] in
theorem CleanUpTo.pair (hc : CleanUpTo rd E bad lev n) (hc' : CleanUpTo rd E' bad lev n) :
    CleanUpTo rd (costPair E E') (badPair bad) lev n := by
  intro t z ht hz
  unfold costPair
  rw [hc t (fstF z) ht fun i hi h ↦ hz i hi (Or.inl h),
    hc' t (sndF z) ht fun i hi h ↦ hz i hi (Or.inr h), mul_one]

omit [Fintype ι] [DecidableEq ι] in
theorem measurableSet_badPair (hb : ∀ i, MeasurableSet (bad i)) (i : ι) :
    MeasurableSet (badPair bad i) :=
  (measurable_fst (hb i)).union (measurable_snd (hb i))

omit [Fintype ι] [DecidableEq ι] in
theorem prod_badPair_le {ν ν' : ι → Measure G} [∀ i, IsProbabilityMeasure (ν i)]
    [∀ i, IsProbabilityMeasure (ν' i)] (hb : ∀ i, MeasurableSet (bad i)) {δ : ℝ} {i : ι}
    (h : ν i (bad i) ≤ ENNReal.ofReal (δ ^ 2 / 2))
    (h' : ν' i (bad i) ≤ ENNReal.ofReal (δ ^ 2 / 2)) :
    (ν i).prod (ν' i) (badPair bad i) ≤ ENNReal.ofReal (δ ^ 2) := by
  have h1 : badPair bad i = Prod.fst ⁻¹' bad i ∪ Prod.snd ⁻¹' bad i := rfl
  have h2 : (ν i).prod (ν' i) (Prod.fst ⁻¹' bad i) = ν i (bad i) :=
    measurePreserving_fst.measure_preimage (hb i).nullMeasurableSet
  have h3 : (ν i).prod (ν' i) (Prod.snd ⁻¹' bad i) = ν' i (bad i) :=
    measurePreserving_snd.measure_preimage (hb i).nullMeasurableSet
  rw [h1]
  refine (measure_union_le _ _).trans ?_
  rw [h2, h3]
  refine (add_le_add h h').trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **(4) THE EXCHANGE KEEPS EVERY FACTOR.** When the cluster of the rough pairs stays below the
    height `n`, below which the two copies have the same factors, the exchange at the cluster and
    the links that share a term with it changes the product of the two factors of no term: a term
    with a rough link of the cluster is exchanged whole, a term next to the cluster has only near
    links and costs nothing before and after. -/
theorem costPair_swapOn (hT : TermsNear rd nb a) (hl : Levels nb lev A₀ Δ)
    (hE : LocalCosts rd E ω) (hE' : LocalCosts rd E' ω) (hω : 0 ≤ ω)
    (hc : CleanUpTo rd E bad lev n) (hc' : CleanUpTo rd E' bad lev n)
    (hsame : ∀ t, (∃ i ∈ rd t, lev i ≤ n) → E t = E' t) {z : ι → G × G}
    (hz : ∀ i ∈ cluster nb lev A₀ n (badSet (badPair bad) z), lev i < n) (t : T) :
    costPair E E' t (swapOn (hullOf rd (cluster nb lev A₀ n (badSet (badPair bad) z))) z) =
      costPair E E' t z := by
  set D := badSet (badPair bad) z with hD
  set C := cluster nb lev A₀ n D with hCdef
  set A := hullOf rd C with hA
  by_cases h0 : ∃ l ∈ rd t, l ∈ A
  swap
  · push Not at h0
    exact (hE.pair hE' hω).reads t _ _ fun i hi ↦ swapOn_of_notMem (h0 i hi) z
  obtain ⟨l, hlt, hlA⟩ := h0
  have hlev : lev l ≤ n := lev_le_of_mem_hullOf hT hl hz hlA
  have hEE : E t = E' t := hsame t ⟨l, hlt, hlev⟩
  by_cases h1 : ∃ j ∈ rd t, j ∈ D
  · obtain ⟨j, hj, hjD⟩ := h1
    have hjC : j ∈ C := by
      rcases mem_hullOf.1 hlA with h | ⟨t', ⟨c, hcC, hct⟩, hlt'⟩
      · have h2 := hT.two t t l l j hlt hlt hlt hj
        have h3 := hl.step l j h2
        have h4 := hz l h
        exact cluster_closed h h2 hjD (by omega)
      · have h2 := hT.two t' t c l j hct hlt' hlt hj
        have h3 := hl.step c j h2
        have h4 := hz c hcC
        exact cluster_closed hcC h2 hjD (by omega)
    have hsub : ∀ i ∈ rd t, i ∈ A := fun i hi ↦ mem_hullOf.2 (Or.inr ⟨t, ⟨j, hjC, hj⟩, hi⟩)
    have e1 : E t (fstF (swapOn A z)) = E t (sndF z) := hE.reads t _ _ fun i hi ↦ by
      unfold fstF sndF
      rw [swapOn_of_mem (hsub i hi), Prod.fst_swap]
    have e2 : E' t (sndF (swapOn A z)) = E' t (fstF z) := hE'.reads t _ _ fun i hi ↦ by
      unfold fstF sndF
      rw [swapOn_of_mem (hsub i hi), Prod.snd_swap]
    unfold costPair
    rw [e1, e2, hEE, mul_comm]
  · push Not at h1
    have e1 : costPair E E' t z = 1 :=
      hc.pair hc' t z ⟨l, hlt, hlev⟩ fun i hi hbi ↦ h1 i hi (mem_badSet.2 hbi)
    have e2 : costPair E E' t (swapOn A z) = 1 :=
      hc.pair hc' t _ ⟨l, hlt, hlev⟩ fun i hi hbi ↦ h1 i hi (by
        rw [hD, ← badSet_swapOn bad A z]
        exact mem_badSet.2 hbi)
    rw [e1, e2]

omit [DecidableEq ι] in
/-- The integral against the law with the costs is that of the product with the factors. -/
theorem LocalCosts.integral_costLaw {S : Type*} [MeasurableSpace S] {E : T → (ι → S) → ℝ}
    (hE : LocalCosts rd E ω) (hω : 0 ≤ ω) (μ : ι → Measure S) (g : (ι → S) → ℝ) :
    ∫ z, g z ∂costLaw μ E = ∫ z, (∏ t, E t z) * g z ∂Measure.pi μ := by
  unfold costLaw
  rw [integral_withDensity_eq_integral_toReal_smul hE.measurable_prod
    (Filter.Eventually.of_forall fun z ↦ ENNReal.prod_lt_top fun t _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_prod, smul_eq_mul]
  congr 1
  exact prod_congr rfl fun t _ ↦ ENNReal.toReal_ofReal (hω.trans (hE.ge t z))

omit [DecidableEq ι] in
/-- **(4) The two copies are independent**: the integral of a product of a function of the first
    copy and one of the second is the product of the integrals. -/
theorem integral_pair (hE : LocalCosts rd E ω) (hE' : LocalCosts rd E' ω) (hω : 0 ≤ ω)
    (ν ν' : ι → Measure G) [∀ i, IsProbabilityMeasure (ν i)] [∀ i, IsProbabilityMeasure (ν' i)]
    (f g : (ι → G) → ℝ) :
    ∫ z, f (fstF z) * g (sndF z) ∂costLaw (fun i ↦ (ν i).prod (ν' i)) (costPair E E') =
      (∫ V, f V ∂costLaw ν E) * ∫ V, g V ∂costLaw ν' E' := by
  rw [(hE.pair hE' hω).integral_costLaw (mul_nonneg hω hω), hE.integral_costLaw hω,
    hE'.integral_costLaw hω, ← integral_prod_mul (fun V ↦ (∏ t, E t V) * f V)
      fun V ↦ (∏ t, E' t V) * g V]
  have h1 := (measurePreserving_arrowProdEquivProdArrow G G ι ν ν').integral_comp'
    (fun p : (ι → G) × (ι → G) ↦ ((∏ t, E t p.1) * f p.1) * ((∏ t, E' t p.2) * g p.2))
  rw [← h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  change (∏ t, E t (fstF z) * E' t (sndF z)) * (f (fstF z) * g (sndF z)) =
    ((∏ t, E t (fstF z)) * f (fstF z)) * ((∏ t, E' t (sndF z)) * g (sndF z))
  rw [prod_mul_distrib]
  ring

/-- **(4) `abs_integral_pair_le`.** A FUNCTION OF THE PAIRS THAT CHANGES ITS SIGN UNDER THE EXCHANGE
    AT THE CLUSTER OF THE ROUGH PAIRS has an integral at most its size times the mass of the pairs
    whose cluster reaches the height `n`. The laws and the factors above the height `n` are any. -/
theorem abs_integral_pair_le {ν ν' : ι → Measure G} [∀ i, IsProbabilityMeasure (ν i)]
    [∀ i, IsProbabilityMeasure (ν' i)] (hb : ∀ i, MeasurableSet (bad i)) (hT : TermsNear rd nb a)
    (hl : Levels nb lev A₀ Δ) (hE : LocalCosts rd E ω) (hE' : LocalCosts rd E' ω) (hω : 0 ≤ ω)
    (hc : CleanUpTo rd E bad lev n) (hc' : CleanUpTo rd E' bad lev n)
    (hsame : ∀ t, (∃ i ∈ rd t, lev i ≤ n) → E t = E' t) (hν : ∀ i, lev i ≤ n → ν i = ν' i)
    {H : (ι → G × G) → ℝ} (hHm : Measurable H) {M : ℝ} (hHM : ∀ z, |H z| ≤ M)
    (hHs : ∀ z : ι → G × G, (∀ i ∈ cluster nb lev A₀ n (badSet (badPair bad) z), lev i < n) →
      H (swapOn (hullOf rd (cluster nb lev A₀ n (badSet (badPair bad) z))) z) = -H z) :
    |∫ z, H z ∂costLaw (fun i ↦ (ν i).prod (ν' i)) (costPair E E')| ≤
      M * (costLaw (fun i ↦ (ν i).prod (ν' i)) (costPair E E')).real
        {z | ∃ i ∈ cluster nb lev A₀ n (badSet (badPair bad) z), n ≤ lev i} := by
  classical
  have hEE := hE.pair hE' hω
  set Q := costLaw (fun i ↦ (ν i).prod (ν' i)) (costPair E E') with hQ
  have : IsFiniteMeasure Q := hEE.isFiniteMeasure
  have hbp := measurableSet_badPair hb
  set R : Set (ι → G × G) := {z | ∃ i ∈ cluster nb lev A₀ n (badSet (badPair bad) z), n ≤ lev i}
    with hRdef
  have hR : MeasurableSet R :=
    measurableSet_badSet hbp fun D ↦ ∃ i ∈ cluster nb lev A₀ n D, n ≤ lev i
  have hHi : Integrable H Q :=
    Integrable.of_bound hHm.aestronglyMeasurable M (Filter.Eventually.of_forall hHM)
  have h0 : ∫ z in Rᶜ, H z ∂Q = 0 := by
    set N : Finset ι → Set (ι → G × G) := fun B ↦
      {z | (∀ i ∈ cluster nb lev A₀ n (badSet (badPair bad) z), lev i < n) ∧
        hullOf rd (cluster nb lev A₀ n (badSet (badPair bad) z)) = B} with hNdef
    have hNm : ∀ B, MeasurableSet (N B) := fun B ↦
      measurableSet_badSet hbp fun D ↦ (∀ i ∈ cluster nb lev A₀ n D, lev i < n) ∧
        hullOf rd (cluster nb lev A₀ n D) = B
    have hcov : Rᶜ = ⋃ B ∈ (univ : Finset (Finset ι)), N B := by
      ext z
      simp only [hRdef, hNdef, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, mem_univ,
        exists_prop, true_and]
      constructor
      · intro h
        push Not at h
        exact ⟨_, h, rfl⟩
      · rintro ⟨B, h, -⟩
        push Not
        exact h
    have hdisj : Set.Pairwise (↑(univ : Finset (Finset ι))) (Disjoint on N) := by
      intro B _ B' _ hBB
      rw [Function.onFun, Set.disjoint_left]
      rintro z ⟨-, h1⟩ ⟨-, h2⟩
      exact hBB (h1.symm.trans h2)
    rw [hcov, integral_biUnion_finset univ (fun B _ ↦ hNm B) hdisj fun B _ ↦ hHi.integrableOn]
    refine sum_eq_zero fun B _ ↦ ?_
    by_cases hne : (N B).Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.1 hne, setIntegral_empty]
    obtain ⟨z₀, hz₀, hB₀⟩ := hne
    have hBlev : ∀ i ∈ B, lev i ≤ n := by
      intro i hi
      rw [← hB₀] at hi
      exact lev_le_of_mem_hullOf hT hl hz₀ hi
    have hmp := measurePreserving_swapOn ν ν' B fun i hi ↦ hν i (hBlev i hi)
    set F : (ι → G × G) → ℝ :=
      (N B).indicator fun z ↦ (∏ t, costPair E E' t z) * H z with hF
    have e1 : ∫ z in N B, H z ∂Q = ∫ z, F z ∂Measure.pi fun i ↦ (ν i).prod (ν' i) := by
      rw [← integral_indicator (hNm B), hQ, hEE.integral_costLaw (mul_nonneg hω hω)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ N B
      · simp [hF, hz]
      · simp [hF, hz]
    have hmem : ∀ z, z ∈ N B → swapOn B z ∈ N B := by
      rintro z ⟨hz1, hz2⟩
      change (∀ i ∈ cluster nb lev A₀ n (badSet (badPair bad) (swapOn B z)), lev i < n) ∧
        hullOf rd (cluster nb lev A₀ n (badSet (badPair bad) (swapOn B z))) = B
      rw [badSet_swapOn]
      exact ⟨hz1, hz2⟩
    have e2 : ∀ z, F (swapOn B z) = -F z := by
      intro z
      by_cases hz : z ∈ N B
      · rw [hF, Set.indicator_of_mem (hmem z hz), Set.indicator_of_mem hz]
        obtain ⟨hz1, hz2⟩ := hz
        have h3 := hHs z hz1
        have h4 := costPair_swapOn hT hl hE hE' hω hc hc' hsame hz1
        rw [hz2] at h3 h4
        rw [h3, prod_congr rfl fun t _ ↦ h4 t]
        ring
      · have hz' : swapOn B z ∉ N B := fun h ↦ hz (by
          have h5 := hmem _ h
          rwa [swapOn_swapOn] at h5)
        rw [hF, Set.indicator_of_notMem hz', Set.indicator_of_notMem hz, neg_zero]
    have hemb : MeasurableEmbedding (swapOn B : (ι → G × G) → ι → G × G) :=
      (MeasurableEquiv.ofInvolutive (swapOn B) (swapOn_swapOn B)
        (measurable_swapOn B)).measurableEmbedding
    have e3 := hmp.integral_comp hemb F
    simp only [e2, integral_neg] at e3
    rw [e1]
    linarith
  rw [← integral_add_compl hR hHi, h0, add_zero, ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun z _ ↦ hHM z

end Exchange

/-! ### 5. The influence, the covariance and the distance to the product law -/

section Bounds

variable {ι T G : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [MeasurableSpace G]
  {rd : T → Finset ι} {nb : ι → Finset ι} {lev : ι → ℕ} {A₀ : Finset ι} {a n Δ K : ℕ}
  {bad : ι → Set G} {ω δ : ℝ}

/-- **(5) `RareRough`.** THE DATA OF THE ESTIMATE: links in heights, terms with bounded overlaps,
    rough values of the chance at most `δ ^ 2 / 2` up to the height `n`, factors between `ω` and one
    with `δ ^ (2 K) ≤ ω ^ (2 a)`, and a height `n` at which the growth `(1 + 1 / (2 K)) ^ (n - m)`
    is above the number of links up to it. -/
structure RareRough (rd : T → Finset ι) (nb : ι → Finset ι) (lev : ι → ℕ) (A₀ : Finset ι)
    (a n Δ K m : ℕ) (bad : ι → Set G) (ω δ : ℝ) : Prop where
  terms : TermsNear rd nb a
  levels : Levels nb lev A₀ Δ
  meas_bad : ∀ i, MeasurableSet (bad i)
  cost_pos : 0 < ω
  cost_le : ω ≤ 1
  dev_pos : 0 < δ
  dev_le : 2 ^ (Δ + 1) * δ ≤ 1 / 2
  cost_dev : δ ^ (2 * K) ≤ (ω * ω) ^ a
  one_le : 1 ≤ m
  le_height : m ≤ n
  growth : (2 * K) ^ (n - m) * (univ.filter fun i ↦ lev i ≤ n).card < (2 * K + 1) ^ (n - m)

/-- **(5) `RareLaw`.** A LAW OF INDEPENDENT LINKS WITH LOCAL COSTS that is clean up to the height
    `n`; above it nothing is asked but the bounds of the factors. -/
structure RareLaw (rd : T → Finset ι) (lev : ι → ℕ) (n : ℕ) (bad : ι → Set G) (ω δ : ℝ)
    (ν : ι → Measure G) (E : T → (ι → G) → ℝ) : Prop where
  prob : ∀ i, IsProbabilityMeasure (ν i)
  costs : LocalCosts rd E ω
  clean : CleanUpTo rd E bad lev n
  rare : ∀ i, lev i ≤ n → ν i (bad i) ≤ ENNReal.ofReal (δ ^ 2 / 2)

/-- **(5) `costMean`.** The mean of a function under the law with the costs. -/
def costMean (ν : ι → Measure G) (E : T → (ι → G) → ℝ) (f : (ι → G) → ℝ) : ℝ :=
  (∫ V, f V ∂costLaw ν E) / (costLaw ν E).real Set.univ

variable {m : ℕ} {ν ν' : ι → Measure G} {E E' : T → (ι → G) → ℝ}

/-- The chance that the cluster of the rough pairs reaches the height `n`. -/
theorem RareRough.reach_pair_le (hr : RareRough rd nb lev A₀ a n Δ K m bad ω δ)
    (h : RareLaw rd lev n bad ω δ ν E) (h' : RareLaw rd lev n bad ω δ ν' E') :
    (costLaw (fun i ↦ (ν i).prod (ν' i)) (costPair E E')).real
        {z | ∃ i ∈ cluster nb lev A₀ n (badSet (badPair bad) z), n ≤ lev i} ≤
      2 * 2 ^ ((Δ + 1) * A₀.card) * (2 ^ (Δ + 1) * δ) ^ m *
        (costLaw (fun i ↦ (ν i).prod (ν' i)) (costPair E E')).real Set.univ := by
  have := h.prob
  have := h'.prob
  exact costLaw_reach_le (measurableSet_badPair hr.meas_bad)
    (h.costs.pair h'.costs hr.cost_pos.le) (mul_pos hr.cost_pos hr.cost_pos)
    ((mul_le_of_le_one_left hr.cost_pos.le hr.cost_le).trans hr.cost_le) hr.terms hr.levels
    (h.clean.pair h'.clean) hr.dev_pos hr.dev_le hr.cost_dev
    (fun i hi ↦ prod_badPair_le hr.meas_bad (h.rare i hi) (h'.rare i hi)) hr.one_le hr.le_height
    le_rfl hr.growth

omit [DecidableEq ι] in
/-- The mass of the law of two copies is the product of the masses. -/
theorem real_univ_pair (h : RareLaw rd lev n bad ω δ ν E) (h' : RareLaw rd lev n bad ω δ ν' E')
    (hω : 0 ≤ ω) : (costLaw (fun i ↦ (ν i).prod (ν' i)) (costPair E E')).real Set.univ =
      (costLaw ν E).real Set.univ * (costLaw ν' E').real Set.univ := by
  have := h.prob
  have := h'.prob
  have : IsFiniteMeasure (costLaw ν E) := h.costs.isFiniteMeasure
  have : IsFiniteMeasure (costLaw ν' E') := h'.costs.isFiniteMeasure
  have : IsFiniteMeasure (costLaw (fun i ↦ (ν i).prod (ν' i)) (costPair E E')) :=
    (h.costs.pair h'.costs hω).isFiniteMeasure
  have h1 := integral_pair h.costs h'.costs hω ν ν' (fun _ ↦ 1) fun _ ↦ 1
  simpa using h1

omit [DecidableEq ι] in
/-- Every bounded measurable function has an integral. -/
theorem LocalCosts.integrable_bounded {S : Type*} [MeasurableSpace S] {E : T → (ι → S) → ℝ}
    {μ : ι → Measure S} [∀ i, IsProbabilityMeasure (μ i)] (hE : LocalCosts rd E ω)
    {f : (ι → S) → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ V, |f V| ≤ M) :
    Integrable f (costLaw μ E) := by
  have : IsFiniteMeasure (costLaw μ E) := hE.isFiniteMeasure
  exact Integrable.of_bound hf.aestronglyMeasurable M (Filter.Eventually.of_forall hM)

/-- **(5) THE INFLUENCE OF FAR DATA FALLS EXPONENTIALLY, WHATEVER THEY ARE.** Two laws of
    independent links with local costs that are the same up to the height `n` give a function that
    reads the links of `A₀` means that differ by at most
    `4 · 2 ^ ((Δ + 1) |A₀|) (2 ^ (Δ + 1) δ) ^ m` times its size. Above the height `n` the laws, the
    factors and the rough values are any. -/
theorem RareRough.abs_costMean_sub_le (hr : RareRough rd nb lev A₀ a n Δ K m bad ω δ)
    (h : RareLaw rd lev n bad ω δ ν E) (h' : RareLaw rd lev n bad ω δ ν' E')
    (hsame : ∀ t, (∃ i ∈ rd t, lev i ≤ n) → E t = E' t) (hν : ∀ i, lev i ≤ n → ν i = ν' i)
    {f : (ι → G) → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ V, |f V| ≤ M)
    (hfA : ∀ V V', (∀ i ∈ A₀, V i = V' i) → f V = f V') :
    |costMean ν E f - costMean ν' E' f| ≤
      4 * 2 ^ ((Δ + 1) * A₀.card) * (2 ^ (Δ + 1) * δ) ^ m * M := by
  have := h.prob
  have := h'.prob
  have : IsFiniteMeasure (costLaw ν E) := h.costs.isFiniteMeasure
  have : IsFiniteMeasure (costLaw ν' E') := h'.costs.isFiniteMeasure
  have hω := hr.cost_pos.le
  obtain ⟨V₀⟩ : Nonempty (ι → G) := nonempty_of_isProbabilityMeasure (Measure.pi ν)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM V₀)
  set I := (costLaw ν E).real Set.univ with hI
  set I' := (costLaw ν' E').real Set.univ with hI'
  have hI0 : 0 < I := h.costs.costLaw_real_univ_pos hr.cost_pos
  have hI0' : 0 < I' := h'.costs.costLaw_real_univ_pos hr.cost_pos
  set F := ∫ V, f V ∂costLaw ν E with hF
  set F' := ∫ V, f V ∂costLaw ν' E' with hF'
  have hfst : Measurable fun z : ι → G × G ↦ f (fstF z) := hf.comp measurable_fstF
  have hsnd : Measurable fun z : ι → G × G ↦ f (sndF z) := hf.comp measurable_sndF
  have hEE := h.costs.pair h'.costs hω
  have h1 : ∫ z, (f (fstF z) - f (sndF z)) ∂costLaw (fun i ↦ (ν i).prod (ν' i)) (costPair E E') =
      F * I' - I * F' := by
    rw [integral_sub (hEE.integrable_bounded hfst fun z ↦ hM _)
      (hEE.integrable_bounded hsnd fun z ↦ hM _)]
    have h2 := integral_pair h.costs h'.costs hω ν ν' f fun _ ↦ 1
    have h3 := integral_pair h.costs h'.costs hω ν ν' (fun _ ↦ 1) f
    simp only [mul_one, one_mul, integral_const, smul_eq_mul] at h2 h3
    rw [h2, h3]
  have h2 := abs_integral_pair_le hr.meas_bad hr.terms hr.levels h.costs h'.costs hω h.clean
    h'.clean hsame hν (H := fun z ↦ f (fstF z) - f (sndF z)) (hfst.sub hsnd) (M := 2 * M)
    (fun z ↦ by
      have h3 := abs_le.1 (hM (fstF z))
      have h4 := abs_le.1 (hM (sndF z))
      exact abs_le.2 ⟨by linarith, by linarith⟩)
    fun z _ ↦ by
      set B := hullOf rd (cluster nb lev A₀ n (badSet (badPair bad) z))
      have hB : ∀ i ∈ A₀, i ∈ B := fun i hi ↦ mem_hullOf.2 (Or.inl (subset_cluster hi))
      have h3 : f (fstF (swapOn B z)) = f (sndF z) := hfA _ _ fun i hi ↦ by
        unfold fstF sndF
        rw [swapOn_of_mem (hB i hi), Prod.fst_swap]
      have h4 : f (sndF (swapOn B z)) = f (fstF z) := hfA _ _ fun i hi ↦ by
        unfold fstF sndF
        rw [swapOn_of_mem (hB i hi), Prod.snd_swap]
      simp only [h3, h4]
      ring
  rw [h1] at h2
  have h3 := hr.reach_pair_le h h'
  rw [real_univ_pair h h' hω] at h3
  set c := 2 * 2 ^ ((Δ + 1) * A₀.card) * (2 ^ (Δ + 1) * δ) ^ m with hc
  have h4 : |F * I' - I * F'| ≤ 2 * M * (c * (I * I')) :=
    h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have h5 : costMean ν E f - costMean ν' E' f = (F * I' - I * F') / (I * I') := by
    change F / I - F' / I' = _
    field_simp
  rw [h5, abs_div, abs_of_pos (mul_pos hI0 hI0'), div_le_iff₀ (mul_pos hI0 hI0')]
  calc |F * I' - I * F'| ≤ 2 * M * (c * (I * I')) := h4
    _ = _ := by
        rw [hc]
        ring

/-- **(5) THE COVARIANCE FALLS EXPONENTIALLY**: of a function that reads the links of `A₀` and one
    that reads links above the height `n`. -/
theorem RareRough.abs_costCov_le (hr : RareRough rd nb lev A₀ a n Δ K m bad ω δ)
    (h : RareLaw rd lev n bad ω δ ν E) {f g : (ι → G) → ℝ} (hf : Measurable f) (hg : Measurable g)
    {M M' : ℝ} (hM : ∀ V, |f V| ≤ M) (hM' : ∀ V, |g V| ≤ M')
    (hfA : ∀ V V', (∀ i ∈ A₀, V i = V' i) → f V = f V')
    (hgA : ∀ V V', (∀ i, n < lev i → V i = V' i) → g V = g V') :
    |costMean ν E (fun V ↦ f V * g V) - costMean ν E f * costMean ν E g| ≤
      4 * 2 ^ ((Δ + 1) * A₀.card) * (2 ^ (Δ + 1) * δ) ^ m * (M * M') := by
  have := h.prob
  have : IsFiniteMeasure (costLaw ν E) := h.costs.isFiniteMeasure
  have hω := hr.cost_pos.le
  obtain ⟨V₀⟩ : Nonempty (ι → G) := nonempty_of_isProbabilityMeasure (Measure.pi ν)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM V₀)
  have hM0' : 0 ≤ M' := (abs_nonneg _).trans (hM' V₀)
  set I := (costLaw ν E).real Set.univ with hI
  have hI0 : 0 < I := h.costs.costLaw_real_univ_pos hr.cost_pos
  set F := ∫ V, f V ∂costLaw ν E with hF
  set F' := ∫ V, g V ∂costLaw ν E with hF'
  set J := ∫ V, f V * g V ∂costLaw ν E with hJ
  have hEE := h.costs.pair h.costs hω
  have hf1 : Measurable fun z : ι → G × G ↦ f (fstF z) := hf.comp measurable_fstF
  have hf2 : Measurable fun z : ι → G × G ↦ f (sndF z) := hf.comp measurable_sndF
  have hg1 : Measurable fun z : ι → G × G ↦ g (fstF z) := hg.comp measurable_fstF
  have hg2 : Measurable fun z : ι → G × G ↦ g (sndF z) := hg.comp measurable_sndF
  have hfg : ∀ V V' : ι → G, |f V * g V'| ≤ M * M' := fun V V' ↦ by
    rw [abs_mul]
    exact mul_le_mul (hM V) (hM' V') (abs_nonneg _) hM0
  have h1 : ∫ z, (f (fstF z) - f (sndF z)) * (g (fstF z) - g (sndF z))
      ∂costLaw (fun i ↦ (ν i).prod (ν i)) (costPair E E) = 2 * (J * I - F * F') := by
    have e0 : ∀ z : ι → G × G, (f (fstF z) - f (sndF z)) * (g (fstF z) - g (sndF z)) =
        (f (fstF z) * g (fstF z) - f (fstF z) * g (sndF z)) -
          (f (sndF z) * g (fstF z) - f (sndF z) * g (sndF z)) := fun z ↦ by ring
    have i1 : Integrable (fun z : ι → G × G ↦ f (fstF z) * g (fstF z))
        (costLaw (fun i ↦ (ν i).prod (ν i)) (costPair E E)) :=
      hEE.integrable_bounded (hf1.mul hg1) fun z ↦ hfg _ _
    have i2 : Integrable (fun z : ι → G × G ↦ f (fstF z) * g (sndF z))
        (costLaw (fun i ↦ (ν i).prod (ν i)) (costPair E E)) :=
      hEE.integrable_bounded (hf1.mul hg2) fun z ↦ hfg _ _
    have i3 : Integrable (fun z : ι → G × G ↦ f (sndF z) * g (fstF z))
        (costLaw (fun i ↦ (ν i).prod (ν i)) (costPair E E)) :=
      hEE.integrable_bounded (hf2.mul hg1) fun z ↦ hfg _ _
    have i4 : Integrable (fun z : ι → G × G ↦ f (sndF z) * g (sndF z))
        (costLaw (fun i ↦ (ν i).prod (ν i)) (costPair E E)) :=
      hEE.integrable_bounded (hf2.mul hg2) fun z ↦ hfg _ _
    have i5 : Integrable (fun z : ι → G × G ↦ f (fstF z) * g (fstF z) - f (fstF z) * g (sndF z))
        (costLaw (fun i ↦ (ν i).prod (ν i)) (costPair E E)) := i1.sub i2
    have i6 : Integrable (fun z : ι → G × G ↦ f (sndF z) * g (fstF z) - f (sndF z) * g (sndF z))
        (costLaw (fun i ↦ (ν i).prod (ν i)) (costPair E E)) := i3.sub i4
    simp_rw [e0]
    rw [integral_sub i5 i6, integral_sub i1 i2, integral_sub i3 i4]
    have e1 := integral_pair h.costs h.costs hω ν ν (fun V ↦ f V * g V) fun _ ↦ 1
    have e2 := integral_pair h.costs h.costs hω ν ν f g
    have e3 := integral_pair h.costs h.costs hω ν ν g f
    have e4 := integral_pair h.costs h.costs hω ν ν (fun _ ↦ 1) fun V ↦ f V * g V
    simp only [mul_one, one_mul, integral_const, smul_eq_mul] at e1 e4
    have e5 : ∫ z, f (sndF z) * g (fstF z) ∂costLaw (fun i ↦ (ν i).prod (ν i)) (costPair E E) =
        F' * F := by
      rw [← e3]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ mul_comm _ _)
    rw [e1, e2, e4, e5]
    ring
  have h2 := abs_integral_pair_le (ν := ν) (ν' := ν) hr.meas_bad hr.terms hr.levels h.costs
    h.costs hω h.clean h.clean (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (H := fun z ↦ (f (fstF z) - f (sndF z)) * (g (fstF z) - g (sndF z)))
    ((hf1.sub hf2).mul (hg1.sub hg2)) (M := 2 * M * (2 * M'))
    (fun z ↦ by
      have h3 := abs_le.1 (hM (fstF z))
      have h4 := abs_le.1 (hM (sndF z))
      have h5 := abs_le.1 (hM' (fstF z))
      have h6 := abs_le.1 (hM' (sndF z))
      rw [abs_mul]
      exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
        (abs_nonneg _) (by positivity))
    fun z hz ↦ by
      set B := hullOf rd (cluster nb lev A₀ n (badSet (badPair bad) z)) with hBdef
      have hB : ∀ i ∈ A₀, i ∈ B := fun i hi ↦ mem_hullOf.2 (Or.inl (subset_cluster hi))
      have hB' : ∀ i, n < lev i → i ∉ B := fun i hi hiB ↦ by
        have h7 := lev_le_of_mem_hullOf hr.terms hr.levels hz hiB
        omega
      have h3 : f (fstF (swapOn B z)) = f (sndF z) := hfA _ _ fun i hi ↦ by
        unfold fstF sndF
        rw [swapOn_of_mem (hB i hi), Prod.fst_swap]
      have h4 : f (sndF (swapOn B z)) = f (fstF z) := hfA _ _ fun i hi ↦ by
        unfold fstF sndF
        rw [swapOn_of_mem (hB i hi), Prod.snd_swap]
      have h5 : g (fstF (swapOn B z)) = g (fstF z) := hgA _ _ fun i hi ↦ by
        unfold fstF
        rw [swapOn_of_notMem (hB' i hi)]
      have h6 : g (sndF (swapOn B z)) = g (sndF z) := hgA _ _ fun i hi ↦ by
        unfold sndF
        rw [swapOn_of_notMem (hB' i hi)]
      simp only [h3, h4, h5, h6]
      ring
  rw [h1] at h2
  have h3 := hr.reach_pair_le h h
  rw [real_univ_pair h h hω] at h3
  set c := 2 * 2 ^ ((Δ + 1) * A₀.card) * (2 ^ (Δ + 1) * δ) ^ m with hc
  have h4 : |2 * (J * I - F * F')| ≤ 2 * M * (2 * M') * (c * (I * I)) :=
    h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  rw [abs_mul, abs_two] at h4
  have h5 : costMean ν E (fun V ↦ f V * g V) - costMean ν E f * costMean ν E g =
      (J * I - F * F') / (I * I) := by
    change J / I - F / I * (F' / I) = _
    field_simp
  rw [h5, abs_div, abs_of_pos (mul_pos hI0 hI0), div_le_iff₀ (mul_pos hI0 hI0)]
  calc |J * I - F * F'| ≤ 2 * M * M' * (c * (I * I)) := by linarith
    _ = _ := by
        rw [hc]
        ring

end Bounds

/-! ### 6. The distance to the product law, the charged terms, laws with densities -/

section Product

variable {ι T G : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [MeasurableSpace G]
  {rd : T → Finset ι} {nb : ι → Finset ι} {lev : ι → ℕ} {A₀ : Finset ι} {a n Δ K m : ℕ}
  {bad : ι → Set G} {ω δ : ℝ} {ν : ι → Measure G} {E : T → (ι → G) → ℝ}

open Classical in
/-- **(6) `freeCost`.** The factors with those of the terms of a set taken as one. -/
def freeCost (P : T → Prop) (E : T → (ι → G) → ℝ) (t : T) (V : ι → G) : ℝ :=
  if P t then 1 else E t V

omit [Fintype ι] [DecidableEq ι] [Fintype T] in
theorem LocalCosts.free (hE : LocalCosts rd E ω) (hω1 : ω ≤ 1) (P : T → Prop) :
    LocalCosts rd (freeCost P E) ω where
  meas t := by
    unfold freeCost
    by_cases h : P t
    · simp only [h, ↓reduceIte]
      exact measurable_const
    · simp only [h, ↓reduceIte]
      exact hE.meas t
  reads t z z' h := by
    unfold freeCost
    by_cases hP : P t
    · simp only [hP, ↓reduceIte]
    · simp only [hP, ↓reduceIte]
      exact hE.reads t z z' h
  le_one t z := by
    unfold freeCost
    by_cases hP : P t
    · simp only [hP, ↓reduceIte, le_refl]
    · simp only [hP, ↓reduceIte]
      exact hE.le_one t z
  ge t z := by
    unfold freeCost
    by_cases hP : P t
    · simp only [hP, ↓reduceIte]
      exact hω1
    · simp only [hP, ↓reduceIte]
      exact hE.ge t z

omit [Fintype ι] [DecidableEq ι] [Fintype T] in
theorem RareLaw.free (h : RareLaw rd lev n bad ω δ ν E) (hω1 : ω ≤ 1) (P : T → Prop) :
    RareLaw rd lev n bad ω δ ν (freeCost P E) where
  prob := h.prob
  costs := h.costs.free hω1 P
  clean t z ht hz := by
    unfold freeCost
    by_cases hP : P t
    · simp only [hP, ↓reduceIte]
    · simp only [hP, ↓reduceIte]
      exact h.clean t z ht hz
  rare := h.rare

omit [Fintype ι] [DecidableEq ι] [MeasurableSpace G] in
theorem prod_freeCost_bounds (hE1 : ∀ t V, E t V ≤ 1) (hE0 : ∀ t V, 0 ≤ E t V) (P : T → Prop)
    (V : ι → G) : ∏ t, E t V ≤ ∏ t, freeCost P E t V ∧ ∏ t, freeCost P E t V ≤ 1 := by
  have h0 : ∀ t, 0 ≤ freeCost P E t V := by
    intro t
    unfold freeCost
    split_ifs
    · exact zero_le_one
    · exact hE0 t V
  refine ⟨prod_le_prod₀ (fun t _ ↦ hE0 t V) fun t _ ↦ ?_,
    prod_le_one₀ (fun t _ ↦ h0 t) fun t _ ↦ ?_⟩
  · unfold freeCost
    split_ifs
    · exact hE1 t V
    · exact le_rfl
  · unfold freeCost
    split_ifs
    · exact le_rfl
    · exact hE1 t V

/-- **(6) The mass that is lost with the factors of terms next to `A₀`** is at most the part of the
    fields with a rough link there. -/
theorem RareRough.mass_free_sub_le (hr : RareRough rd nb lev A₀ a n Δ K m bad ω δ)
    (h : RareLaw rd lev n bad ω δ ν E) (P : T → Prop) (hP : ∀ t, P t → ∃ i ∈ rd t, i ∈ A₀) :
    (costLaw ν (freeCost P E)).real Set.univ - (costLaw ν E).real Set.univ ≤
      3 * 2 ^ ((Δ + 1) * A₀.card) * (2 ^ (Δ + 1) * δ) *
        (costLaw ν (freeCost P E)).real Set.univ := by
  have := h.prob
  have hω := hr.cost_pos.le
  have hf := h.free hr.cost_le P
  have : IsFiniteMeasure (costLaw ν E) := h.costs.isFiniteMeasure
  have : IsFiniteMeasure (costLaw ν (freeCost P E)) := hf.costs.isFiniteMeasure
  set B : Set (ι → G) := {z | ∃ i ∈ A₀.biUnion nb, z i ∈ bad i} with hB
  have hBm : MeasurableSet B := by
    have h1 : B = ⋃ i ∈ A₀.biUnion nb, {z | z i ∈ bad i} := by
      ext z
      constructor
      · rintro ⟨i, hi, hz⟩
        exact Set.mem_iUnion₂.2 ⟨i, hi, hz⟩
      · intro hz
        obtain ⟨i, hi, hz⟩ := Set.mem_iUnion₂.1 hz
        exact ⟨i, hi, hz⟩
    rw [h1]
    exact Finset.measurableSet_biUnion _ fun i _ ↦ (measurable_pi_apply i) (hr.meas_bad i)
  have hδ : δ ^ 2 / 2 ≤ δ ^ 2 := by nlinarith [sq_nonneg δ]
  have h1 := costLaw_rough_near_le (μ := ν) (K := K) hr.meas_bad hf.costs hr.cost_pos hr.cost_le
    hr.terms hr.levels hf.clean hr.dev_pos hr.dev_le
    (hr.cost_dev.trans (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_right hω hr.cost_le) a))
    (fun i hi ↦ (h.rare i hi).trans (ENNReal.ofReal_le_ofReal hδ)) hr.one_le hr.le_height le_rfl
    hr.growth
  refine le_trans ?_ h1
  -- the difference of the two masses is an integral that vanishes off the rough fields
  have e1 : ∀ E' : T → (ι → G) → ℝ, LocalCosts rd E' ω →
      (costLaw ν E').real Set.univ = ∫ z, ∏ t, E' t z ∂Measure.pi ν := by
    intro E' hE'
    have : IsFiniteMeasure (costLaw ν E') := hE'.isFiniteMeasure
    have h2 := hE'.integral_costLaw hω ν fun _ ↦ 1
    simpa using h2
  have hint : ∀ E' : T → (ι → G) → ℝ, LocalCosts rd E' ω →
      Integrable (fun z ↦ ∏ t, E' t z) (Measure.pi ν) := by
    intro E' hE'
    refine Integrable.of_bound
      (Finset.measurable_prod _ fun t _ ↦ hE'.meas t).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (prod_nonneg fun t _ ↦ hω.trans (hE'.ge t z))]
    exact prod_le_one₀ (fun t _ ↦ hω.trans (hE'.ge t z)) fun t _ ↦ hE'.le_one t z
  have e2 : (costLaw ν (freeCost P E)).real B =
      ∫ z, B.indicator (fun z ↦ ∏ t, freeCost P E t z) z ∂Measure.pi ν := by
    have h2 := hf.costs.integral_costLaw hω ν (B.indicator fun _ ↦ 1)
    rw [integral_indicator_const _ hBm, smul_eq_mul, mul_one] at h2
    rw [h2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ B
    · simp [hz]
    · simp [hz]
  rw [e1 _ hf.costs, e1 _ h.costs, e2, ← integral_sub (hint _ hf.costs) (hint _ h.costs)]
  refine integral_mono ((hint _ hf.costs).sub (hint _ h.costs))
    ((hint _ hf.costs).indicator hBm) fun z ↦ ?_
  change (∏ t, freeCost P E t z) - (∏ t, E t z) ≤ B.indicator (fun z ↦ ∏ t, freeCost P E t z) z
  by_cases hz : z ∈ B
  · rw [Set.indicator_of_mem hz]
    have h3 : 0 ≤ ∏ t, E t z := prod_nonneg fun t _ ↦ hω.trans (h.costs.ge t z)
    linarith
  · rw [Set.indicator_of_notMem hz, sub_nonpos]
    refine (prod_congr rfl fun t _ ↦ ?_).le
    unfold freeCost
    split_ifs with hPt
    · obtain ⟨i, hi, hiA⟩ := hP t hPt
      symm
      refine h.clean t z ⟨i, hi, by rw [hr.levels.zero i hiA]; exact Nat.zero_le n⟩ fun j hj hzj ↦
        hz ⟨j, mem_biUnion.2 ⟨i, hiA, hr.terms.two t t i i j hi hi hi hj⟩, hzj⟩
    · rfl

/-- **(6) A CHARGED TERM.** For a term `t₀` that reads a link of `A₀`, the part of the mass of the
    fields at which its factor is at most `ω₁` is at most `2 ω₁`: the rate of a term at its full
    charge is the charge itself. -/
theorem RareRough.charged_le (hr : RareRough rd nb lev A₀ a n Δ K m bad ω δ)
    (h : RareLaw rd lev n bad ω δ ν E)
    (hsmall : 3 * 2 ^ ((Δ + 1) * A₀.card) * (2 ^ (Δ + 1) * δ) ≤ 1 / 2) {t₀ : T}
    (ht : ∃ i ∈ rd t₀, i ∈ A₀) {ω₁ : ℝ} (hω₁ : 0 ≤ ω₁) :
    (costLaw ν E).real {V | E t₀ V ≤ ω₁} ≤ 2 * ω₁ * (costLaw ν E).real Set.univ := by
  classical
  have := h.prob
  have hω := hr.cost_pos.le
  have hf := h.free hr.cost_le (· = t₀)
  have : IsFiniteMeasure (costLaw ν E) := h.costs.isFiniteMeasure
  have : IsFiniteMeasure (costLaw ν (freeCost (· = t₀) E)) := hf.costs.isFiniteMeasure
  have h1 := hr.mass_free_sub_le h (· = t₀) fun t htt ↦ by rw [htt]; exact ht
  set I := (costLaw ν E).real Set.univ with hI
  set I' := (costLaw ν (freeCost (· = t₀) E)).real Set.univ with hI'
  have hI0' : 0 ≤ I' := measureReal_nonneg
  have h2 : I' ≤ 2 * I := by nlinarith
  have hA : MeasurableSet {V | E t₀ V ≤ ω₁} := (h.costs.meas t₀) measurableSet_Iic
  have hint : Integrable (fun z ↦ ∏ t, freeCost (· = t₀) E t z) (Measure.pi ν) := by
    refine Integrable.of_bound
      (Finset.measurable_prod _ fun t _ ↦ hf.costs.meas t).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (prod_nonneg fun t _ ↦ hω.trans (hf.costs.ge t z))]
    exact prod_le_one₀ (fun t _ ↦ hω.trans (hf.costs.ge t z)) fun t _ ↦ hf.costs.le_one t z
  have hint' : Integrable (fun z ↦ (∏ t, E t z) * {V | E t₀ V ≤ ω₁}.indicator (fun _ ↦ 1) z)
      (Measure.pi ν) := by
    refine Integrable.of_bound ((Finset.measurable_prod _ fun t _ ↦ h.costs.meas t).mul
      (measurable_const.indicator hA)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z ↦ ?_)
    have h3 : 0 ≤ ∏ t, E t z := prod_nonneg fun t _ ↦ hω.trans (h.costs.ge t z)
    have h4 : ∏ t, E t z ≤ 1 := prod_le_one₀ (fun t _ ↦ hω.trans (h.costs.ge t z))
      fun t _ ↦ h.costs.le_one t z
    by_cases hz : z ∈ {V | E t₀ V ≤ ω₁}
    · rw [Set.indicator_of_mem hz, mul_one, Real.norm_eq_abs, abs_of_nonneg h3]
      exact h4
    · rw [Set.indicator_of_notMem hz, mul_zero, norm_zero]
      exact zero_le_one
  have h3 : (costLaw ν E).real {V | E t₀ V ≤ ω₁} ≤ ω₁ * I' := by
    have e1 := h.costs.integral_costLaw hω ν ({V | E t₀ V ≤ ω₁}.indicator fun _ ↦ 1)
    rw [integral_indicator_const _ hA, smul_eq_mul, mul_one] at e1
    have e2 := hf.costs.integral_costLaw hω ν fun _ ↦ 1
    simp only [integral_const, smul_eq_mul, mul_one] at e2
    rw [e1, hI', e2, ← integral_const_mul]
    refine integral_mono hint' (hint.const_mul ω₁) fun z ↦ ?_
    have h4 : ∏ t, E t z = E t₀ z * ∏ t, freeCost (· = t₀) E t z := by
      rw [← mul_prod_erase univ (fun t ↦ E t z) (mem_univ t₀),
        ← mul_prod_erase univ (fun t ↦ freeCost (· = t₀) E t z) (mem_univ t₀)]
      have h5 : freeCost (· = t₀) E t₀ z = 1 := by
        unfold freeCost
        simp
      rw [h5, one_mul]
      congr 1
      refine prod_congr rfl fun t ht' ↦ ?_
      unfold freeCost
      simp [ne_of_mem_erase ht']
    have h6 : 0 ≤ ∏ t, freeCost (· = t₀) E t z :=
      prod_nonneg fun t _ ↦ hω.trans (hf.costs.ge t z)
    change (∏ t, E t z) * {V | E t₀ V ≤ ω₁}.indicator (fun _ ↦ 1) z ≤
      ω₁ * ∏ t, freeCost (· = t₀) E t z
    by_cases hz : z ∈ {V | E t₀ V ≤ ω₁}
    · rw [Set.indicator_of_mem hz, mul_one, h4]
      exact mul_le_mul_of_nonneg_right hz h6
    · rw [Set.indicator_of_notMem hz, mul_zero]
      exact mul_nonneg hω₁ h6
  calc (costLaw ν E).real {V | E t₀ V ≤ ω₁} ≤ ω₁ * I' := h3
    _ ≤ ω₁ * (2 * I) := mul_le_mul_of_nonneg_left h2 hω₁
    _ = 2 * ω₁ * I := by ring

/-- **(6) THE DISTANCE TO THE PRODUCT LAW.** The mean of a function that reads the links of `A₀`
    differs from its mean under the product law by at most
    `6 · 2 ^ ((Δ + 1) |A₀|) · 2 ^ (Δ + 1) δ` times its size. -/
theorem RareRough.abs_costMean_sub_integral_le (hr : RareRough rd nb lev A₀ a n Δ K m bad ω δ)
    (h : RareLaw rd lev n bad ω δ ν E) {f : (ι → G) → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ V, |f V| ≤ M) (hfA : ∀ V V', (∀ i ∈ A₀, V i = V' i) → f V = f V') :
    |costMean ν E f - ∫ V, f V ∂Measure.pi ν| ≤
      6 * 2 ^ ((Δ + 1) * A₀.card) * (2 ^ (Δ + 1) * δ) * M := by
  have := h.prob
  have hω := hr.cost_pos.le
  obtain ⟨V₀⟩ : Nonempty (ι → G) := nonempty_of_isProbabilityMeasure (Measure.pi ν)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM V₀)
  set P : T → Prop := fun t ↦ ∃ i ∈ rd t, i ∈ A₀ with hP
  have hfr := h.free hr.cost_le P
  have : IsFiniteMeasure (costLaw ν E) := h.costs.isFiniteMeasure
  have : IsFiniteMeasure (costLaw ν (freeCost P E)) := hfr.costs.isFiniteMeasure
  have h1 := hr.mass_free_sub_le h P fun t ht ↦ ht
  set I := (costLaw ν E).real Set.univ with hI
  set I' := (costLaw ν (freeCost P E)).real Set.univ with hI'
  have hI0 : 0 < I := h.costs.costLaw_real_univ_pos hr.cost_pos
  have hI0' : 0 < I' := hfr.costs.costLaw_real_univ_pos hr.cost_pos
  set w : (ι → G) → ℝ := fun V ↦ ∏ t, E t V with hw
  set w' : (ι → G) → ℝ := fun V ↦ ∏ t, freeCost P E t V with hw'
  have hb : ∀ V, 0 ≤ w V ∧ w V ≤ w' V ∧ w' V ≤ 1 := by
    intro V
    have h2 := prod_freeCost_bounds h.costs.le_one (fun t V ↦ hω.trans (h.costs.ge t V)) P V
    exact ⟨prod_nonneg fun t _ ↦ hω.trans (h.costs.ge t V), h2.1, h2.2⟩
  have hwm : Measurable w := Finset.measurable_prod _ fun t _ ↦ h.costs.meas t
  have hwm' : Measurable w' := Finset.measurable_prod _ fun t _ ↦ hfr.costs.meas t
  have hint : ∀ g : (ι → G) → ℝ, Measurable g → ∀ C, (∀ V, |g V| ≤ C) →
      Integrable g (Measure.pi ν) := fun g hg C hC ↦
    Integrable.of_bound hg.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  have eI : I = ∫ V, w V ∂Measure.pi ν := by
    have h2 := h.costs.integral_costLaw hω ν fun _ ↦ 1
    simpa using h2
  have eI' : I' = ∫ V, w' V ∂Measure.pi ν := by
    have h2 := hfr.costs.integral_costLaw hω ν fun _ ↦ 1
    simpa using h2
  have iw := hint w hwm 1 fun V ↦ by rw [abs_of_nonneg (hb V).1]; linarith [(hb V).2.1, (hb V).2.2]
  have iw' := hint w' hwm' 1 fun V ↦ by
    rw [abs_of_nonneg ((hb V).1.trans (hb V).2.1)]
    exact (hb V).2.2
  have iwf := hint (fun V ↦ w V * f V) (hwm.mul hf) M fun V ↦ by
    rw [abs_mul, abs_of_nonneg (hb V).1]
    calc w V * |f V| ≤ 1 * M := mul_le_mul (by linarith [(hb V).2.1, (hb V).2.2]) (hM V)
          (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  have iwf' := hint (fun V ↦ w' V * f V) (hwm'.mul hf) M fun V ↦ by
    rw [abs_mul, abs_of_nonneg ((hb V).1.trans (hb V).2.1)]
    calc w' V * |f V| ≤ 1 * M := mul_le_mul (hb V).2.2 (hM V) (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  set F := ∫ V, w V * f V ∂Measure.pi ν with hF
  set F' := ∫ V, w' V * f V ∂Measure.pi ν with hF'
  have eF : costMean ν E f = F / I := by
    unfold costMean
    rw [h.costs.integral_costLaw hω ν f]
  -- the factors that do not read `A₀` are independent of the function
  have h2 : F' = I' * ∫ V, f V ∂Measure.pi ν := by
    have hmp := measurePreserving_swapOn ν ν A₀ fun _ _ ↦ rfl
    have hemb : MeasurableEmbedding (swapOn A₀ : (ι → G × G) → ι → G × G) :=
      (MeasurableEquiv.ofInvolutive (swapOn A₀) (swapOn_swapOn A₀)
        (measurable_swapOn A₀)).measurableEmbedding
    have hpr : ∀ g g' : (ι → G) → ℝ,
        ∫ z, g (fstF z) * g' (sndF z) ∂Measure.pi (fun i ↦ (ν i).prod (ν i)) =
          (∫ V, g V ∂Measure.pi ν) * ∫ V, g' V ∂Measure.pi ν := by
      intro g g'
      rw [← integral_prod_mul]
      exact (measurePreserving_arrowProdEquivProdArrow G G ι ν ν).integral_comp'
        (fun p : (ι → G) × (ι → G) ↦ g p.1 * g' p.2)
    have e1 := hpr (fun V ↦ w' V * f V) fun _ ↦ 1
    have e2 := hpr w' f
    have e3 := hmp.integral_comp hemb fun z ↦ w' (fstF z) * f (fstF z) * 1
    have e4 : ∀ z : ι → G × G, w' (fstF (swapOn A₀ z)) * f (fstF (swapOn A₀ z)) * 1 =
        w' (fstF z) * f (sndF z) := by
      intro z
      have h3 : f (fstF (swapOn A₀ z)) = f (sndF z) := hfA _ _ fun i hi ↦ by
        unfold fstF sndF
        rw [swapOn_of_mem hi, Prod.fst_swap]
      have h4 : w' (fstF (swapOn A₀ z)) = w' (fstF z) := by
        refine prod_congr rfl fun t _ ↦ ?_
        unfold freeCost
        split_ifs with hPt
        · rfl
        · refine h.costs.reads t _ _ fun i hi ↦ ?_
          unfold fstF
          rw [swapOn_of_notMem fun hiA ↦ hPt ⟨i, hi, hiA⟩]
      rw [h3, h4, mul_one]
    simp only [e4] at e3
    rw [e2, e1] at e3
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at e3
    rw [hF', ← e3, eI']
  have h3 : |F - F'| ≤ M * (I' - I) := by
    rw [hF, hF', ← integral_sub iwf iwf', eI, eI', ← integral_sub iw' iw, ← integral_const_mul,
      ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((iw'.sub iw).const_mul M)
      (Filter.Eventually.of_forall fun V ↦ ?_)
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (hb V).2.1), mul_comm]
    exact mul_le_mul_of_nonneg_right (hM V) (sub_nonneg.2 (hb V).2.1)
  have h4 : |F| ≤ M * I := by
    rw [hF, eI, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (iw.const_mul M) (Filter.Eventually.of_forall fun V ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb V).1, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM V) (hb V).1
  set c := 3 * 2 ^ ((Δ + 1) * A₀.card) * (2 ^ (Δ + 1) * δ) with hc
  have h0II : 0 ≤ I' - I := by
    rw [eI, eI', ← integral_sub iw' iw]
    exact integral_nonneg fun V ↦ sub_nonneg.2 (hb V).2.1
  have h5 : costMean ν E f - ∫ V, f V ∂Measure.pi ν =
      ((F - F') + F / I * (I' - I)) / I' := by
    rw [eF, h2]
    field_simp
    ring
  have h6 : |F / I| ≤ M := by
    rw [abs_div, abs_of_pos hI0, div_le_iff₀ hI0]
    exact h4
  rw [h5, abs_div, abs_of_pos hI0', div_le_iff₀ hI0']
  calc |F - F' + F / I * (I' - I)| ≤ |F - F'| + |F / I * (I' - I)| := abs_add_le _ _
    _ ≤ M * (I' - I) + M * (I' - I) := by
        refine add_le_add h3 ?_
        rw [abs_mul, abs_of_nonneg h0II]
        exact mul_le_mul_of_nonneg_right h6 h0II
    _ ≤ M * (c * I') + M * (c * I') :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hM0) (mul_le_mul_of_nonneg_left h1 hM0)
    _ = 6 * 2 ^ ((Δ + 1) * A₀.card) * (2 ^ (Δ + 1) * δ) * M * I' := by
        rw [hc]
        ring

end Product

section Densities

variable {ι S : Type*} [Fintype ι] [MeasurableSpace S]

/-- **(6) `pi_withDensity`.** A product of laws with densities is the product law with the product
    of the densities. -/
theorem pi_withDensity (μ : ι → Measure S) [∀ i, IsProbabilityMeasure (μ i)] {k : ι → S → ℝ≥0∞}
    (hk : ∀ i, Measurable (k i)) [∀ i, SigmaFinite ((μ i).withDensity (k i))] :
    Measure.pi (fun i ↦ (μ i).withDensity (k i)) =
      (Measure.pi μ).withDensity fun z ↦ ∏ i, k i (z i) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  have hsm := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hsm, ← lintegral_indicator hsm]
  have h1 : ∀ z : ι → S, (Set.univ.pi s).indicator (fun z ↦ ∏ i, k i (z i)) z =
      ∏ i, (s i).indicator (k i) (z i) := by
    intro z
    by_cases hz : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz]
      exact prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hz i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hz]
      have h2 : ∃ i, z i ∉ s i := by
        by_contra h3
        push Not at h3
        exact hz fun i _ ↦ h3 i
      obtain ⟨i, hi⟩ := h2
      exact (prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _)).symm
  simp_rw [h1]
  rw [ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun univ
    (fun i (z : ι → S) ↦ (s i).indicator (k i) (z i))
    (ProbabilityTheory.iIndepFun_pi fun i ↦ ((hk i).indicator (hs i)).aemeasurable)
    fun i ↦ ((hk i).indicator (hs i)).comp (measurable_pi_apply i)]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
  exact (measurePreserving_eval μ i).lintegral_comp ((hk i).indicator (hs i))

end Densities

end

end Aperanton.IndependentLinksWithLocalCostsOfRoughLinksFadeExponentiallyAtAnyOutside4D
