/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheDistributionLawOfTheNearestSurvivingZerosAtAFirstFailure4D
import Aperanton.SwapDefectOfTheWilsonLatticeAtSmallCouplingFromTheGasOfClusters4D
import Aperanton.VarianceOfTheActionKeepsTheZerosOfTheBoxTotalsOffTheRealAxisAndTheDensityReadings4D
import Aperanton.CurrentStateToMillennium4D

/-!
# Bounds of the coefficients of the slope: at every side, at small coupling with no side in the
# radius, and at the hot ends

`slopeCoeff C L c n` of `TheDistributionLawOfTheNearestSurvivingZerosAtAFirstFailure4D` is the
Taylor coefficient of order `n` at the real coupling `c` of the slope of the comparison of the
side `L`. That module shows: with no surviving zero in the disc of radius `r ≤ c` about `c` the
numbers `|slopeCoeff C L c n| r' ^ n` are bounded for `0 < r' < r`, and conversely. This module
proves the bound where a disc free of zeros is in hand, and says what the bound is where it is
not.

* `bounded_coefficients_of_no_zero`: no zero of either box in the disc: the coefficients are
  bounded.
* `bounded_coefficients_at_every_side`: for `0 < r ≤ c` with `r * (96 d L ^ 4) < π / 2`, at the
  side `L`. The radius falls with the side.
* `bounded_coefficients_of_variance`: for `r ^ 2 V < 2`, `V` a bound of the variances of the
  action of the two boxes at the real couplings within `r` of `c`.
* `wilsonPartition4DComplex_ne_zero_of_small`: for a continuous `s` with `|s| ≤ B`, EVERY box
  and every complex `z` with `‖z‖ B ≤ 1 / 400`, the partition function of the box at `z` is not
  zero. No side stands in the radius.
* `bounded_coefficients_at_small_coupling`: for `0 < r ≤ c` with `(c + r) d ≤ 1 / 400`, at every
  side, the coefficients are bounded at every radius below `r`;
  `eventually_bounded_coefficients_at_small_coupling`: every coupling `x > 0` with
  `2 x d ≤ 1 / 400` has the radius `x / 2` at every side.
* `survivorCount_eq_zero_of_bounded_coefficients`: bounded coefficients at the radius `ε ≤ x`:
  no surviving zero within `ε` of `x`.
* `unbounded_coefficients_at_first_failure`, `unbounded_coefficients_at_sup_of_bounded_cold`:
  at a first coupling with no cold box, and at the supremum of a set of cold couplings that is
  bounded above, the coefficients are unbounded at every radius `ε ≤ x`, at every large side.
* `hasCumulantRadius_at_small_coupling`: for `(|β₀| + R) d ≤ 1 / 400` the responses at `β₀` of
  every box are within the radius `R`.
* `unboundedCold_iff_bounded_coefficients_at_hot_ends`: cold boxes exist at couplings beyond
  every bound if and only if every hot end `x` has a radius `ε` in `(0, x]` at which the
  coefficients are bounded at infinitely many sides.

The partition function at a complex coupling as a gas of clusters, under `Gas`:

* `integral_mul_of_disjoint_complex`: the integral of a product of complex functions of
  disjoint sets of coordinates of a product of probability spaces is the product of the
  integrals.
* `LocalFns`, `mayerC`, `mayerC_union`: local complex functions, the integral of their product
  over a set of plaquettes, and its product law over two sets with disjoint supports.
* `totalC`, `activityC`, `totalC_rec`: the recursion of the totals with complex values.
* `eq_polymerZ_of_rec`, `integral_eq_polymerZ`: the integral of the product of `1 + f p` over
  the plaquettes inside `T` is the gas of clusters `polymerZ` with the activities
  `activityC supp (mayerC ν f)`.
* `polymerZ_clusters_ne_zero`: a gas of clusters whose activities are bounded by numbers with
  sums through every block, weighted by `exp (2 κ |X|)`, at most `κ ≤ 1 / 2`, is not zero.
* `integral_prod_one_add_ne_zero`: for `‖f p‖ ≤ ε p` and
  `∑ p ∋ c, ε p (exp (2 κ) exp κ) ^ |supp p| ≤ κ` at every coordinate, the integral of the
  product of all the `1 + f p` is not zero.
-/

namespace Aperanton.BoundedCoefficients

noncomputable section

/-! ## The partition function at a complex coupling as a gas of clusters -/

section Gas

open MeasureTheory ProbabilityTheory
open scoped BigOperators
open Aperanton.ClustersOfPlaquettesAndTheRecursionOfAMultiplicativeWeightOfTheirSets4D
open Aperanton.SystemsOfLocalWeightsOnAProductOfProbabilitySpaces4D
  (extend extend_apply_of_mem measurable_extend)
open Aperanton.RemainingPillarsProved4D (polymerZ polymerZ_empty
  dobrushin_cluster_expansion_zero_free)
open Aperanton.HardCoreGasOfBlockActivitiesAndTheConnectedExpansionOfTheGaussianBlocks4D
  (blockIncompat blockIncompat_symm blockIncompat_refl clustersIn mem_clustersIn
    polymerZ_clustersIn_rec)

/-- The integral of a product of complex functions of disjoint sets of coordinates, against the
    product of one probability measure over the coordinates, is the product of the integrals. -/
theorem integral_mul_of_disjoint_complex {ι : Type*} {E : Type*} [Fintype ι]
    [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν] {S T : Finset ι}
    (hST : Disjoint S T) {F₁ F₂ : (ι → E) → ℂ} (hF₁ : Measurable F₁) (hF₂ : Measurable F₂)
    (h₁ : ∀ U U', (∀ i ∈ S, U i = U' i) → F₁ U = F₁ U')
    (h₂ : ∀ U U', (∀ i ∈ T, U i = U' i) → F₂ U = F₂ U') :
    ∫ U, F₁ U * F₂ U ∂(Measure.pi fun _ : ι ↦ ν) =
      (∫ U, F₁ U ∂(Measure.pi fun _ : ι ↦ ν)) * ∫ U, F₂ U ∂(Measure.pi fun _ : ι ↦ ν) := by
  classical
  obtain ⟨e₀⟩ := nonempty_of_isProbabilityMeasure ν
  have hX : iIndepFun (fun (i : ι) (U : ι → E) ↦ U i) (Measure.pi fun _ : ι ↦ ν) :=
    iIndepFun_pi (X := fun (_ : ι) (e : E) ↦ e) (μ := fun _ : ι ↦ ν) fun _ ↦ aemeasurable_id
  have hind := hX.indepFun_finset S T hST fun i ↦ measurable_pi_apply i
  have e₁ : ∀ U : ι → E, F₁ U = F₁ (extend S e₀ fun i : S ↦ U i) := fun U ↦
    h₁ _ _ fun i hi ↦ (extend_apply_of_mem S e₀ (fun j : S ↦ U j) hi).symm
  have e₂ : ∀ U : ι → E, F₂ U = F₂ (extend T e₀ fun i : T ↦ U i) := fun U ↦
    h₂ _ _ fun i hi ↦ (extend_apply_of_mem T e₀ (fun j : T ↦ U j) hi).symm
  have key := hind.integral_fun_comp_mul_comp (f := fun a ↦ F₁ (extend S e₀ a))
    (g := fun b ↦ F₂ (extend T e₀ b))
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _).aemeasurable
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _).aemeasurable
    (hF₁.comp (measurable_extend S e₀)).aestronglyMeasurable
    (hF₂.comp (measurable_extend T e₀)).aestronglyMeasurable
  calc ∫ U, F₁ U * F₂ U ∂(Measure.pi fun _ : ι ↦ ν)
      = ∫ U, F₁ (extend S e₀ fun i : S ↦ U i) * F₂ (extend T e₀ fun i : T ↦ U i)
          ∂(Measure.pi fun _ : ι ↦ ν) :=
        integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by
          change F₁ U * F₂ U = _
          rw [e₁ U, e₂ U])
    _ = (∫ U, F₁ (extend S e₀ fun i : S ↦ U i) ∂(Measure.pi fun _ : ι ↦ ν)) *
          ∫ U, F₂ (extend T e₀ fun i : T ↦ U i) ∂(Measure.pi fun _ : ι ↦ ν) := key
    _ = (∫ U, F₁ U ∂(Measure.pi fun _ : ι ↦ ν)) * ∫ U, F₂ U ∂(Measure.pi fun _ : ι ↦ ν) :=
        congrArg₂ (· * ·)
          (integral_congr_ae (Filter.Eventually.of_forall fun U ↦ (e₁ U).symm))
          (integral_congr_ae (Filter.Eventually.of_forall fun U ↦ (e₂ U).symm))

section Sums

variable {ι : Type*} [DecidableEq ι] {P : Type*} [Fintype P] [DecidableEq P]

/-- The sum of a complex weight `φ` over the sets of plaquettes inside `T`. -/
def totalC (supp : P → Finset ι) (φ : Finset P → ℂ) (T : Finset ι) : ℂ :=
  ∑ Q ∈ (plaqIn supp T).powerset, φ Q

/-- The sum of a complex weight `φ` over the clusters whose supports have the union `X`. -/
def activityC (supp : P → Finset ι) (φ : Finset P → ℂ) (X : Finset ι) : ℂ :=
  ∑ C ∈ clustersOf supp X, φ C

/-- The recursion of the totals, for a complex weight of the sets of plaquettes that is a
    product over two sets with disjoint supports (`total_rec` of the library, with complex
    values). -/
theorem totalC_rec {supp : P → Finset ι} (h2 : ∀ p, 2 ≤ (supp p).card) {φ : Finset P → ℂ}
    (hmul : ∀ C Q' : Finset P, Disjoint (unionSupp supp C) (unionSupp supp Q') →
      φ (C ∪ Q') = φ C * φ Q')
    (T : Finset ι) (b : ι) :
    totalC supp φ T = totalC supp φ (T.erase b) +
      ∑ X ∈ T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card),
        activityC supp φ X * totalC supp φ (T \ X) := by
  classical
  have hne : ∀ p, (supp p).Nonempty := fun p ↦
    Finset.card_pos.mp (by have := h2 p; omega)
  -- the sets of plaquettes inside `T`, with and without a plaquette through `b`
  have hsplit : totalC supp φ T =
      ∑ Q ∈ (plaqIn supp T).powerset.filter (fun Q ↦ ¬ ∃ p ∈ Q, b ∈ supp p), φ Q +
      ∑ Q ∈ (plaqIn supp T).powerset.filter (fun Q ↦ ∃ p ∈ Q, b ∈ supp p), φ Q := by
    unfold totalC
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hfirst : (plaqIn supp T).powerset.filter (fun Q ↦ ¬ ∃ p ∈ Q, b ∈ supp p) =
      (plaqIn supp (T.erase b)).powerset := by
    ext Q
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset]
    constructor
    · rintro ⟨hQ, hno⟩ p hp
      rw [mem_plaqIn]
      intro i hi
      exact Finset.mem_erase.mpr
        ⟨fun h ↦ hno ⟨p, hp, h ▸ hi⟩, mem_plaqIn.mp (hQ hp) hi⟩
    · intro hQ
      refine ⟨fun p hp ↦
        mem_plaqIn.mpr ((mem_plaqIn.mp (hQ hp)).trans (Finset.erase_subset _ _)), ?_⟩
      rintro ⟨p, hp, hbp⟩
      exact (Finset.mem_erase.mp (mem_plaqIn.mp (hQ hp) hbp)).1 rfl
  -- the clusters inside `T` whose supports hold `b`
  have hmaps : ∀ Q ∈ (plaqIn supp T).powerset.filter (fun Q ↦ ∃ p ∈ Q, b ∈ supp p),
      comp supp b Q ∈ (plaqIn supp T).powerset.filter
        (fun C ↦ Conn supp C ∧ b ∈ unionSupp supp C) := by
    intro Q hQ
    rw [Finset.mem_filter, Finset.mem_powerset] at hQ
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨(comp_subset supp b Q).trans hQ.1, conn_comp hQ.2⟩
  have hfiber : ∀ C ∈ (plaqIn supp T).powerset.filter
        (fun C ↦ Conn supp C ∧ b ∈ unionSupp supp C),
      ∑ Q ∈ ((plaqIn supp T).powerset.filter (fun Q ↦ ∃ p ∈ Q, b ∈ supp p)).filter
          (fun Q ↦ comp supp b Q = C), φ Q =
        φ C * totalC supp φ (T \ unionSupp supp C) := by
    intro C hC
    rw [Finset.mem_filter, Finset.mem_powerset] at hC
    obtain ⟨hCA, hconn, hbC⟩ := hC
    have hQd : ∀ Q' ∈ (plaqIn supp (T \ unionSupp supp C)).powerset,
        ∀ p ∈ Q', Disjoint (supp p) (unionSupp supp C) := by
      intro Q' hQ' p hp
      rw [Finset.mem_powerset] at hQ'
      rw [Finset.disjoint_left]
      intro i hi hiC
      exact (Finset.mem_sdiff.mp (mem_plaqIn.mp (hQ' hp) hi)).2 hiC
    have hdisjC : ∀ Q' ∈ (plaqIn supp (T \ unionSupp supp C)).powerset, Disjoint C Q' := by
      intro Q' hQ'
      rw [Finset.disjoint_left]
      intro p hpC hpQ
      obtain ⟨i, hi⟩ := hne p
      exact Finset.disjoint_left.mp (hQd Q' hQ' p hpQ) hi (subset_unionSupp hpC hi)
    have himg : ((plaqIn supp T).powerset.filter (fun Q ↦ ∃ p ∈ Q, b ∈ supp p)).filter
          (fun Q ↦ comp supp b Q = C) =
        ((plaqIn supp (T \ unionSupp supp C)).powerset).image (fun Q' ↦ C ∪ Q') := by
      ext Q
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
      constructor
      · rintro ⟨⟨hQT, _⟩, hcomp⟩
        have hCQ : C ⊆ Q := by
          rw [← hcomp]
          exact comp_subset supp b Q
        refine ⟨Q \ C, ?_, Finset.union_sdiff_of_subset hCQ⟩
        rw [Finset.mem_powerset]
        intro p hp
        have hp' := Finset.mem_sdiff.mp hp
        rw [mem_plaqIn]
        intro i hi
        refine Finset.mem_sdiff.mpr ⟨mem_plaqIn.mp (hQT hp'.1) hi, fun hiC ↦ ?_⟩
        have hd : Disjoint (supp p) (unionSupp supp (comp supp b Q)) :=
          disjoint_of_notMem_comp hp'.1 (by rw [hcomp]; exact hp'.2)
        rw [hcomp] at hd
        exact Finset.disjoint_left.mp hd hi hiC
      · rintro ⟨Q', hQ', rfl⟩
        refine ⟨⟨?_, ?_⟩, comp_union hconn hbC (hQd Q' hQ')⟩
        · intro p hp
          rcases Finset.mem_union.mp hp with h | h
          · exact hCA h
          · exact mem_plaqIn.mpr
              ((mem_plaqIn.mp (Finset.mem_powerset.mp hQ' h)).trans Finset.sdiff_subset)
        · obtain ⟨p, hp, hbp⟩ := mem_unionSupp.mp hbC
          exact ⟨p, Finset.mem_union_left _ hp, hbp⟩
    rw [himg, Finset.sum_image]
    · unfold totalC
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q' hQ' ↦ hmul C Q' ?_
      unfold unionSupp
      rw [Finset.disjoint_biUnion_right]
      intro p hp
      exact (hQd Q' hQ' p hp).symm
    · intro Q₁ hQ₁ Q₂ hQ₂ h
      have h' : C ∪ Q₁ = C ∪ Q₂ := h
      calc Q₁ = (C ∪ Q₁) \ C := (Finset.union_sdiff_cancel_left (hdisjC Q₁ hQ₁)).symm
        _ = (C ∪ Q₂) \ C := by rw [h']
        _ = Q₂ := Finset.union_sdiff_cancel_left (hdisjC Q₂ hQ₂)
  -- the clusters gathered by the union of their supports
  have hmapsX : ∀ C ∈ (plaqIn supp T).powerset.filter
        (fun C ↦ Conn supp C ∧ b ∈ unionSupp supp C),
      unionSupp supp C ∈ T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card) := by
    intro C hC
    rw [Finset.mem_filter, Finset.mem_powerset] at hC
    obtain ⟨hCA, hconn, hbC⟩ := hC
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, hbC, ?_⟩
    · intro i hi
      obtain ⟨p, hp, hip⟩ := mem_unionSupp.mp hi
      exact mem_plaqIn.mp (hCA hp) hip
    · obtain ⟨p, hp⟩ := hconn.1
      exact (h2 p).trans (Finset.card_le_card (subset_unionSupp hp))
  have hgroup : ∑ C ∈ (plaqIn supp T).powerset.filter
        (fun C ↦ Conn supp C ∧ b ∈ unionSupp supp C),
        φ C * totalC supp φ (T \ unionSupp supp C) =
      ∑ X ∈ T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card),
        activityC supp φ X * totalC supp φ (T \ X) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmapsX]
    refine Finset.sum_congr rfl fun X hX ↦ ?_
    rw [Finset.mem_filter, Finset.mem_powerset] at hX
    have hset : ((plaqIn supp T).powerset.filter
          (fun C ↦ Conn supp C ∧ b ∈ unionSupp supp C)).filter
          (fun C ↦ unionSupp supp C = X) = clustersOf supp X := by
      ext C
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset, mem_clustersOf]
      constructor
      · rintro ⟨⟨_, hconn, _⟩, hU⟩
        exact ⟨hconn, hU⟩
      · rintro ⟨hconn, hU⟩
        refine ⟨⟨fun p hp ↦ mem_plaqIn.mpr ?_, hconn, ?_⟩, hU⟩
        · exact (subset_unionSupp hp).trans (by rw [hU]; exact hX.1)
        · rw [hU]
          exact hX.2.1
    unfold activityC
    rw [← hset, Finset.sum_mul]
    refine Finset.sum_congr rfl fun C hC ↦ ?_
    rw [(Finset.mem_filter.mp hC).2]
  rw [hsplit, hfirst, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_congr rfl hfiber,
    hgroup]
  rfl

end Sums

/-- Every function of the sets of blocks with the value `1` at the empty set and the recursion
    at every block, with complex activities `K`, is the gas of clusters `polymerZ`. -/
theorem eq_polymerZ_of_rec {V : Type*} [DecidableEq V] {ζ K : Finset V → ℂ} (h0 : ζ ∅ = 1)
    (hrec : ∀ T : Finset V, ∀ b ∈ T, ζ T = ζ (T.erase b) +
      ∑ X ∈ T.powerset.filter (fun X ↦ b ∈ X ∧ 2 ≤ X.card), K X * ζ (T \ X)) :
    ∀ T : Finset V, ζ T = polymerZ blockIncompat K (clustersIn T) := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    rcases T.eq_empty_or_nonempty with hT | ⟨b, hb⟩
    · have e : clustersIn (∅ : Finset V) = ∅ := by
        ext X
        simp only [clustersIn, Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty,
          Finset.notMem_empty, iff_false, not_and]
        intro hX
        rw [hX, Finset.card_empty]
        omega
      rw [hT, h0, e, polymerZ_empty]
    · rw [hrec T b hb, polymerZ_clustersIn_rec K T b,
        ih (T.erase b) (Finset.erase_ssubset hb)]
      congr 1
      refine Finset.sum_congr rfl fun X hX ↦ ?_
      obtain ⟨hXT, hbX, -⟩ := Finset.mem_filter.mp hX
      have hss : T \ X ⊂ T :=
        Finset.sdiff_ssubset (Finset.mem_powerset.mp hXT) ⟨b, hbX⟩
      rw [ih (T \ X) hss]

/-- A gas of clusters whose activities `K X` are bounded by numbers `A X ≥ 0` with
    `∑ X ∋ b, 2 ≤ |X|, A X exp (2 κ) ^ |X| ≤ κ` at every block `b`, `0 ≤ κ ≤ 1 / 2`, is not
    zero on any set of blocks. -/
theorem polymerZ_clusters_ne_zero {V : Type*} [Fintype V] [DecidableEq V] {K : Finset V → ℂ}
    {A : Finset V → ℝ} {κ : ℝ} (hA0 : ∀ X, 0 ≤ A X) (hKA : ∀ X, ‖K X‖ ≤ A X) (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ 1 / 2)
    (hsum : ∀ b : V,
      ∑ X ∈ (Finset.univ : Finset (Finset V)).filter (fun X ↦ 2 ≤ X.card ∧ b ∈ X),
        A X * Real.exp (2 * κ) ^ X.card ≤ κ) (T : Finset V) :
    polymerZ blockIncompat K (clustersIn T) ≠ 0 := by
  classical
  obtain ⟨p, hpdef⟩ : ∃ p : Finset V → ℝ, p = fun X ↦
      if 2 ≤ X.card then A X * Real.exp (2 * κ) ^ X.card else 0 := ⟨_, rfl⟩
  have hpos : ∀ X : Finset V, 0 ≤ A X * Real.exp (2 * κ) ^ X.card := fun X ↦
    mul_nonneg (hA0 X) (pow_nonneg (Real.exp_pos _).le _)
  have hp2 : ∀ X : Finset V, 2 ≤ X.card → p X = A X * Real.exp (2 * κ) ^ X.card := by
    intro X hX
    rw [hpdef]
    exact ite_eq_left hX
  have hp0 : ∀ X, 0 ≤ p X := by
    intro X
    by_cases hX : 2 ≤ X.card
    · rw [hp2 X hX]
      exact hpos X
    · rw [hpdef]
      exact (ite_eq_right hX).ge
  have hpκ : ∀ X, p X ≤ κ := by
    intro X
    by_cases hX : 2 ≤ X.card
    · obtain ⟨b, hb⟩ : X.Nonempty := Finset.card_pos.mp (by omega)
      rw [hp2 X hX]
      refine le_trans ?_ (hsum b)
      exact Finset.single_le_sum (f := fun Y : Finset V ↦ A Y * Real.exp (2 * κ) ^ Y.card)
        (fun Y _ ↦ hpos Y) (Finset.mem_filter.mpr ⟨Finset.mem_univ X, hX, hb⟩)
    · rw [hpdef]
      exact (ite_eq_right hX).le.trans hκ0
  have hp1 : ∀ X, p X < 1 := fun X ↦ (hpκ X).trans_lt (by linarith)
  have hfac : ∀ X, Real.exp (-(2 * p X)) ≤ 1 - p X := by
    intro X
    have h1 := hp0 X
    have h2 : p X ≤ 1 / 2 := (hpκ X).trans hκ
    have h3 : 1 + 2 * p X ≤ Real.exp (2 * p X) := by
      linarith [Real.add_one_le_exp (2 * p X)]
    have h4 : 0 < 1 + 2 * p X := by linarith
    rw [Real.exp_neg]
    calc (Real.exp (2 * p X))⁻¹ ≤ (1 + 2 * p X)⁻¹ := inv_anti₀ h4 h3
      _ ≤ 1 - p X := by
        rw [inv_eq_one_div, div_le_iff₀ h4]
        nlinarith [mul_nonneg h1 (by linarith : 0 ≤ 1 - 2 * p X)]
  have hcond : ∀ X ∈ clustersIn T, ‖K X‖ ≤ p X *
      ∏ X' ∈ ((clustersIn T).erase X).filter (fun X' ↦ blockIncompat X X'), (1 - p X') := by
    intro X hX
    obtain ⟨-, hX2⟩ := mem_clustersIn.mp hX
    obtain ⟨F, hFdef⟩ : ∃ F : Finset (Finset V),
        F = ((clustersIn T).erase X).filter (fun X' ↦ blockIncompat X X') := ⟨_, rfl⟩
    rw [← hFdef]
    have hmemF : ∀ X' ∈ F, 2 ≤ X'.card ∧ ¬ Disjoint X X' := by
      intro X' hX'
      rw [hFdef, Finset.mem_filter, Finset.mem_erase] at hX'
      obtain ⟨⟨hne, hcl⟩, hinc⟩ := hX'
      refine ⟨(mem_clustersIn.mp hcl).2, ?_⟩
      rcases hinc with h | h
      · exact absurd h.symm hne
      · exact h
    have hprod : Real.exp (-(2 * ∑ X' ∈ F, p X')) ≤ ∏ X' ∈ F, (1 - p X') := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun X' _ ↦ (Real.exp_pos _).le) fun X' _ ↦ hfac X'
    have hsumF : ∑ X' ∈ F, p X' ≤ κ * X.card := by
      have h1 : ∀ X' ∈ F, p X' ≤ ∑ b ∈ X, if b ∈ X' then p X' else 0 := by
        intro X' hX'
        obtain ⟨b, hbX, hbX'⟩ := Finset.not_disjoint_iff.mp (hmemF X' hX').2
        calc p X' = if b ∈ X' then p X' else 0 := (ite_eq_left hbX').symm
          _ ≤ ∑ b ∈ X, if b ∈ X' then p X' else 0 :=
            Finset.single_le_sum (f := fun b ↦ if b ∈ X' then p X' else 0)
              (fun c _ ↦ by
                by_cases hc : c ∈ X'
                · exact (ite_eq_left hc).ge.trans' (hp0 X')
                · exact (ite_eq_right hc).ge) hbX
      have h2 : ∀ b ∈ X, ∑ X' ∈ F, (if b ∈ X' then p X' else 0) ≤ κ := by
        intro b _
        rw [← Finset.sum_filter]
        refine le_trans ?_ (hsum b)
        have hsub : F.filter (fun X' ↦ b ∈ X') ⊆
            (Finset.univ : Finset (Finset V)).filter (fun X ↦ 2 ≤ X.card ∧ b ∈ X) := by
          intro X' hX'
          obtain ⟨hXF, hbX'⟩ := Finset.mem_filter.mp hX'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmemF X' hXF).1, hbX'⟩
        calc ∑ X' ∈ F.filter (fun X' ↦ b ∈ X'), p X'
            ≤ ∑ X' ∈ (Finset.univ : Finset (Finset V)).filter
                (fun X ↦ 2 ≤ X.card ∧ b ∈ X), p X' :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun Y _ _ ↦ hp0 Y
          _ = ∑ X' ∈ (Finset.univ : Finset (Finset V)).filter
                (fun X ↦ 2 ≤ X.card ∧ b ∈ X), A X' * Real.exp (2 * κ) ^ X'.card :=
              Finset.sum_congr rfl fun Y hY ↦ hp2 Y (Finset.mem_filter.mp hY).2.1
      calc ∑ X' ∈ F, p X' ≤ ∑ X' ∈ F, ∑ b ∈ X, (if b ∈ X' then p X' else 0) :=
            Finset.sum_le_sum h1
        _ = ∑ b ∈ X, ∑ X' ∈ F, (if b ∈ X' then p X' else 0) := Finset.sum_comm
        _ ≤ ∑ _b ∈ X, κ := Finset.sum_le_sum h2
        _ = κ * X.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have e1 : Real.exp (2 * κ) ^ X.card * Real.exp (-(2 * (κ * X.card))) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      have e0 : (X.card : ℝ) * (2 * κ) + -(2 * (κ * X.card)) = 0 := by ring
      rw [e0, Real.exp_zero]
    have hstep : Real.exp (-(2 * (κ * X.card))) ≤ ∏ X' ∈ F, (1 - p X') :=
      (Real.exp_le_exp.mpr (by linarith)).trans hprod
    calc ‖K X‖ ≤ A X := hKA X
      _ = A X * (Real.exp (2 * κ) ^ X.card * Real.exp (-(2 * (κ * X.card)))) := by
          rw [e1, mul_one]
      _ = A X * Real.exp (2 * κ) ^ X.card * Real.exp (-(2 * (κ * X.card))) := by ring
      _ ≤ A X * Real.exp (2 * κ) ^ X.card * ∏ X' ∈ F, (1 - p X') :=
          mul_le_mul_of_nonneg_left hstep (hpos X)
      _ = p X * ∏ X' ∈ F, (1 - p X') := by rw [hp2 X hX2]
  exact (dobrushin_cluster_expansion_zero_free blockIncompat blockIncompat_symm
    blockIncompat_refl K p (clustersIn T) hp0 hp1 hcond (clustersIn T)
    (Finset.Subset.refl _)).1

section Local

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [MeasurableSpace E]
  {P : Type*} [Fintype P] [DecidableEq P]

/-- Local functions with complex values: the plaquette `p` has the nonempty set `supp p` of
    coordinates and the function `f p`, measurable, a function of the coordinates of `supp p`,
    and bounded. -/
structure LocalFns (supp : P → Finset ι) (f : P → (ι → E) → ℂ) : Prop where
  /-- Every support is nonempty. -/
  nonempty : ∀ p, (supp p).Nonempty
  /-- Every function is measurable. -/
  meas : ∀ p, Measurable (f p)
  /-- Every function is a function of the coordinates of its support. -/
  dep : ∀ p U U', (∀ i ∈ supp p, U i = U' i) → f p U = f p U'
  /-- Every function is bounded. -/
  bdd : ∀ p, ∃ B : ℝ, ∀ U, ‖f p U‖ ≤ B

/-- The integral of the product of the functions of the plaquettes of `Q`. -/
def mayerC (ν : Measure E) (f : P → (ι → E) → ℂ) (Q : Finset P) : ℂ :=
  ∫ U, ∏ p ∈ Q, f p U ∂(Measure.pi fun _ : ι ↦ ν)

omit [Fintype ι] [DecidableEq ι] [Fintype P] [DecidableEq P] in
theorem measurable_prod_fns {supp : P → Finset ι} {f : P → (ι → E) → ℂ}
    (h : LocalFns supp f) (Q : Finset P) : Measurable fun U : ι → E ↦ ∏ p ∈ Q, f p U :=
  Finset.measurable_prod Q fun p _ ↦ h.meas p

omit [Fintype ι] [Fintype P] [DecidableEq P] in
theorem prod_fns_dep {supp : P → Finset ι} {f : P → (ι → E) → ℂ} (h : LocalFns supp f)
    (Q : Finset P) (U U' : ι → E) (hU : ∀ i ∈ unionSupp supp Q, U i = U' i) :
    ∏ p ∈ Q, f p U = ∏ p ∈ Q, f p U' :=
  Finset.prod_congr rfl fun p hp ↦ h.dep p U U' fun i hi ↦ hU i (subset_unionSupp hp hi)

omit [DecidableEq ι] [Fintype P] [DecidableEq P] in
theorem integrable_prod_fns (ν : Measure E) [IsProbabilityMeasure ν] {supp : P → Finset ι}
    {f : P → (ι → E) → ℂ} (h : LocalFns supp f) (Q : Finset P) :
    Integrable (fun U : ι → E ↦ ∏ p ∈ Q, f p U) (Measure.pi fun _ : ι ↦ ν) := by
  choose B hB using h.bdd
  refine Integrable.mono' (integrable_const (∏ p ∈ Q, B p))
    (measurable_prod_fns h Q).aestronglyMeasurable (Filter.Eventually.of_forall fun U ↦ ?_)
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun p _ ↦ norm_nonneg _) fun p _ ↦ hB p U

omit [Fintype P] in
/-- The integral of the product is a product over two sets of plaquettes with disjoint
    supports. -/
theorem mayerC_union (ν : Measure E) [IsProbabilityMeasure ν] {supp : P → Finset ι}
    {f : P → (ι → E) → ℂ} (h : LocalFns supp f) (C Q' : Finset P)
    (hd : Disjoint (unionSupp supp C) (unionSupp supp Q')) :
    mayerC ν f (C ∪ Q') = mayerC ν f C * mayerC ν f Q' := by
  have hCQ : Disjoint C Q' := by
    rw [Finset.disjoint_left]
    intro p hpC hpQ
    obtain ⟨i, hi⟩ := h.nonempty p
    exact Finset.disjoint_left.mp hd (subset_unionSupp hpC hi) (subset_unionSupp hpQ hi)
  unfold mayerC
  rw [show (fun U : ι → E ↦ ∏ p ∈ C ∪ Q', f p U) =
    fun U ↦ (∏ p ∈ C, f p U) * ∏ p ∈ Q', f p U from
    funext fun U ↦ Finset.prod_union hCQ]
  exact integral_mul_of_disjoint_complex ν hd (measurable_prod_fns h C)
    (measurable_prod_fns h Q') (prod_fns_dep h C) (prod_fns_dep h Q')

omit [DecidableEq P] in
/-- The integral of the product of `1 + f p` over the plaquettes inside `T` is the sum of the
    integrals of the products over the sets of plaquettes inside `T`. -/
theorem integral_prod_one_add (ν : Measure E) [IsProbabilityMeasure ν] {supp : P → Finset ι}
    {f : P → (ι → E) → ℂ} (h : LocalFns supp f) (T : Finset ι) :
    ∫ U, ∏ p ∈ plaqIn supp T, (1 + f p U) ∂(Measure.pi fun _ : ι ↦ ν) =
      totalC supp (mayerC ν f) T := by
  unfold totalC mayerC
  have hexp : (fun U : ι → E ↦ ∏ p ∈ plaqIn supp T, (1 + f p U)) =
      fun U ↦ ∑ Q ∈ (plaqIn supp T).powerset, ∏ p ∈ Q, f p U :=
    funext fun U ↦ Finset.prod_one_add _
  rw [hexp, integral_finsetSum]
  intro Q _
  exact integrable_prod_fns ν h Q

omit [DecidableEq P] in
theorem totalC_empty (ν : Measure E) [IsProbabilityMeasure ν] {supp : P → Finset ι}
    {f : P → (ι → E) → ℂ} (h : LocalFns supp f) : totalC supp (mayerC ν f) ∅ = 1 := by
  have e : plaqIn supp (∅ : Finset ι) = ∅ := by
    ext p
    rw [mem_plaqIn]
    simp only [Finset.subset_empty, Finset.notMem_empty, iff_false]
    exact (h.nonempty p).ne_empty
  unfold totalC mayerC
  rw [e, Finset.powerset_empty, Finset.sum_singleton]
  simp

/-- The integral of the product of `1 + f p` over the plaquettes inside `T` is the gas of
    clusters with the activities `activityC supp (mayerC ν f)`. -/
theorem integral_eq_polymerZ (ν : Measure E) [IsProbabilityMeasure ν] {supp : P → Finset ι}
    {f : P → (ι → E) → ℂ} (h : LocalFns supp f) (h2 : ∀ p, 2 ≤ (supp p).card)
    (T : Finset ι) :
    ∫ U, ∏ p ∈ plaqIn supp T, (1 + f p U) ∂(Measure.pi fun _ : ι ↦ ν) =
      polymerZ blockIncompat (activityC supp (mayerC ν f)) (clustersIn T) := by
  rw [integral_prod_one_add ν h T]
  exact eq_polymerZ_of_rec (totalC_empty ν h)
    (fun T b _ ↦ totalC_rec h2 (mayerC_union ν h) T b) T

omit [DecidableEq ι] [Fintype P] [DecidableEq P] in
theorem norm_mayerC_le (ν : Measure E) [IsProbabilityMeasure ν] {supp : P → Finset ι}
    {f : P → (ι → E) → ℂ} (h : LocalFns supp f) {ε : P → ℝ} (hε : ∀ p U, ‖f p U‖ ≤ ε p)
    (Q : Finset P) : ‖mayerC ν f Q‖ ≤ prodWt ε Q := by
  unfold mayerC prodWt
  refine (norm_integral_le_integral_norm _).trans ?_
  have h1 : ∫ U, ‖∏ p ∈ Q, f p U‖ ∂(Measure.pi fun _ : ι ↦ ν) ≤
      ∫ _, ∏ p ∈ Q, ε p ∂(Measure.pi fun _ : ι ↦ ν) :=
    integral_mono (integrable_prod_fns ν h Q).norm (integrable_const _) fun U ↦ by
      change ‖∏ p ∈ Q, f p U‖ ≤ ∏ p ∈ Q, ε p
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun p _ ↦ norm_nonneg _) fun p _ ↦ hε p U
  rwa [integral_const, probReal_univ, one_smul] at h1

/-- The activities are bounded by the activities of the bounds of the functions. -/
theorem norm_activityC_le (ν : Measure E) [IsProbabilityMeasure ν] {supp : P → Finset ι}
    {f : P → (ι → E) → ℂ} (h : LocalFns supp f) {ε : P → ℝ} (hε : ∀ p U, ‖f p U‖ ≤ ε p)
    (X : Finset ι) : ‖activityC supp (mayerC ν f) X‖ ≤ activity supp (prodWt ε) X := by
  unfold activityC activity
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun C _ ↦ norm_mayerC_le ν h hε C)

omit [DecidableEq P] in
/-- The integral of the product of all the `1 + f p` is not zero. For supports of at least two
    coordinates, `‖f p‖ ≤ ε p`, `0 ≤ κ ≤ 1 / 2` and
    `∑ p ∋ c, ε p (exp (2 κ) exp κ) ^ |supp p| ≤ κ` at every coordinate `c`. -/
theorem integral_prod_one_add_ne_zero (ν : Measure E) [IsProbabilityMeasure ν]
    {supp : P → Finset ι} {f : P → (ι → E) → ℂ} (h : LocalFns supp f)
    (h2 : ∀ p, 2 ≤ (supp p).card) {ε : P → ℝ} (hε : ∀ p U, ‖f p U‖ ≤ ε p) {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2)
    (hsum : ∀ c : ι, ∑ p ∈ Finset.univ.filter (fun p ↦ c ∈ supp p),
      ε p * (Real.exp (2 * κ) * Real.exp κ) ^ (supp p).card ≤ κ) :
    ∫ U, ∏ p : P, (1 + f p U) ∂(Measure.pi fun _ : ι ↦ ν) ≠ 0 := by
  classical
  obtain ⟨e₀⟩ := nonempty_of_isProbabilityMeasure ν
  have hε0 : ∀ p, 0 ≤ ε p := fun p ↦ (norm_nonneg _).trans (hε p fun _ ↦ e₀)
  have hΩ : (1 : ℝ) ≤ Real.exp (2 * κ) := Real.one_le_exp (by linarith)
  have hs := sum_activity_prodWt_mul_pow_le h2 hε0 hΩ hκ0 hsum
  have huniv : plaqIn supp (Finset.univ : Finset ι) = Finset.univ := by
    ext p
    rw [mem_plaqIn]
    simp
  have h3 := integral_eq_polymerZ ν h h2 Finset.univ
  rw [huniv] at h3
  rw [h3]
  exact polymerZ_clusters_ne_zero (fun X ↦ activity_prodWt_nonneg supp hε0 X)
    (fun X ↦ norm_activityC_le ν h hε X) hκ0 hκ hs Finset.univ

end Local

end Gas

/-! ## The partition function of a box at a small complex coupling -/

section Wilson

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ComplexCouplingStripTwoConstants4D
open Aperanton.SystemsOfLocalWeightsOnAProductOfProbabilitySpaces4D (LocalWeights)
open Aperanton.SwapDefectOfTheWilsonLatticeAsASumOverTheSetsOfLinksOutsideTheWindows4D
  (mem_plaqLinks plaqWeight localWeights_plaq)
open Aperanton.SwapDefectOfTheWilsonLatticeAtSmallCouplingFromTheGasOfClusters4D
  (two_le_card_plaqLinks card_plaqLinks_le card_filter_mem_plaqLinks_le)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- The links of a plaquette: `plaqLinks` of the module of the library on the sets of links (the
    name alone is a declaration of the namespace `Aperanton`). -/
local notation "pLinks" =>
  Aperanton.SwapDefectOfTheWilsonLatticeAsASumOverTheSetsOfLinksOutsideTheWindows4D.plaqLinks

/-- `exp (z s (U_p)) - 1`, the function of a plaquette at the complex coupling `z`. -/
def plaqFn (G : Type*) [Group G] {N : Fin 4 → ℕ} (s : G → ℝ) (z : ℂ) (p : Plaquette4D N)
    (U : Link4D N → G) : ℂ :=
  Complex.exp (z * (s (plaquetteHolonomy4D U p) : ℂ)) - 1

/-- The functions of the plaquettes at a complex coupling are local functions on the links. -/
theorem localFns_plaq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s)
    (z : ℂ) :
    LocalFns (pLinks : Plaquette4D N → Finset (Link4D N)) (plaqFn G (N := N) s z) where
  nonempty := fun p ↦ ⟨(p.1, p.2.1.1), (mem_plaqLinks p _).mpr (Or.inl rfl)⟩
  meas := fun p ↦ ((Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (hs.comp (continuous_plaquetteHolonomy4D G p))))).sub
    continuous_const).measurable
  dep := fun p U U' hU ↦ by
    have h1 := (localWeights_plaq G (N := N) hs 1).dep p U U' hU
    have h2 := Real.exp_injective h1
    rw [one_mul, one_mul] at h2
    unfold plaqFn
    rw [h2]
  bdd := fun p ↦ by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hs.continuousOn
    refine ⟨Real.exp (‖z‖ * C) + 1, fun U ↦ ?_⟩
    unfold plaqFn
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, Complex.norm_exp]
    have h1 : ‖(s (plaquetteHolonomy4D U p) : ℂ)‖ ≤ C := by
      rw [Complex.norm_real]
      exact hC _ (Set.mem_univ _)
    have h2 : (z * (s (plaquetteHolonomy4D U p) : ℂ)).re ≤ ‖z‖ * C :=
      (Complex.re_le_norm _).trans (by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left h1 (norm_nonneg z))
    linarith [Real.exp_le_exp.mpr h2]

omit [SecondCountableTopology G] in
/-- The partition function of a box at a complex coupling is the integral of the product of
    `1 + plaqFn` over the plaquettes. -/
theorem wilsonPartition4DComplex_eq_integral_prod (s : G → ℝ) (z : ℂ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] :
    wilsonPartition4DComplex G s z N =
      ∫ U, ∏ p : Plaquette4D N, (1 + plaqFn G s z p U)
        ∂(Measure.pi fun _ : Link4D N ↦ probHaar G) := by
  unfold wilsonPartition4DComplex linkHaar4D
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  change Complex.exp (z * ((∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p) : ℝ) : ℂ)) =
    ∏ p : Plaquette4D N, (1 + (Complex.exp (z * (s (plaquetteHolonomy4D U p) : ℂ)) - 1))
  rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  exact Finset.prod_congr rfl fun p _ ↦ by ring

/-- **No zero at a small complex coupling, on every box.** For a continuous `s` with
    `|s| ≤ B` and a complex `z` with `‖z‖ B ≤ 1 / 400`, the partition function of every box at
    `z` is not zero. -/
theorem wilsonPartition4DComplex_ne_zero_of_small {s : G → ℝ} (hs : Continuous s) {B : ℝ}
    (hB : ∀ g : G, |s g| ≤ B) {z : ℂ} (hz : ‖z‖ * B ≤ 1 / 400) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] : wilsonPartition4DComplex G s z N ≠ 0 := by
  rw [wilsonPartition4DComplex_eq_integral_prod]
  have hε : ∀ (p : Plaquette4D N) (U : Link4D N → G), ‖plaqFn G s z p U‖ ≤ 1 / 200 := by
    intro p U
    unfold plaqFn
    have h1 : ‖z * ((s (plaquetteHolonomy4D U p) : ℝ) : ℂ)‖ ≤ 1 / 400 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hB _) (norm_nonneg z)).trans hz
    exact (Complex.norm_exp_sub_one_le (h1.trans (by norm_num))).trans (by linarith)
  have hbase : Real.exp (2 * (1 / 12)) * Real.exp (1 / 12) = Real.exp (1 / 4) := by
    rw [← Real.exp_add]
    norm_num
  have hb1 : (1 : ℝ) ≤ Real.exp (1 / 4) := Real.one_le_exp (by norm_num)
  have hpow : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hterm : ∀ p : Plaquette4D N, (1 / 200 : ℝ) *
      (Real.exp (2 * (1 / 12)) * Real.exp (1 / 12)) ^ (pLinks p).card ≤
        Real.exp 1 / 200 := by
    intro p
    rw [hbase]
    have h1 : Real.exp (1 / 4) ^ (pLinks p).card ≤ Real.exp (1 / 4) ^ 4 :=
      pow_le_pow_right₀ hb1 (card_plaqLinks_le p)
    rw [hpow] at h1
    linarith
  refine integral_prod_one_add_ne_zero (probHaar G) (localFns_plaq hs z)
    two_le_card_plaqLinks (ε := fun _ ↦ 1 / 200) hε (κ := 1 / 12) (by norm_num)
    (by norm_num) fun c ↦ ?_
  have hcard : ((Finset.univ.filter (fun p : Plaquette4D N ↦ c ∈ pLinks p)).card : ℝ) ≤
      6 := by exact_mod_cast card_filter_mem_plaqLinks_le c
  calc ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ c ∈ pLinks p), (1 / 200 : ℝ) *
        (Real.exp (2 * (1 / 12)) * Real.exp (1 / 12)) ^ (pLinks p).card
      ≤ ∑ _p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ c ∈ pLinks p),
          Real.exp 1 / 200 := Finset.sum_le_sum fun p _ ↦ hterm p
    _ = ((Finset.univ.filter (fun p : Plaquette4D N ↦ c ∈ pLinks p)).card : ℝ) *
          (Real.exp 1 / 200) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 6 * (Real.exp 1 / 200) :=
        mul_le_mul_of_nonneg_right hcard (div_nonneg (Real.exp_pos 1).le (by norm_num))
    _ ≤ 1 / 12 := by
        have := Real.exp_one_lt_d9
        linarith

end Wilson

/-! ## The coefficients of the slope -/

section Lattice

open Filter Topology Metric
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Psychrotes Aperanton.Klitys
open Aperanton.ComplexCouplingStripTwoConstants4D Aperanton.SurvivingZeros
open Aperanton.ZeroFreeStripFourthPowerAndNonColdZeroAccumulation4D
open Aperanton.ActionVarianceZeroFree Aperanton.NearestZeros

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

/-- With no zero of either box in the disc of radius `r ≤ c` about `c`, the coefficients of the
    slope times `r' ^ n` are bounded, for every `0 < r' < r`. -/
theorem bounded_coefficients_of_no_zero (C : CompactNonAbelianGaugeCarrier G d) (L : ℕ)
    [NeZero L] {c r : ℝ} (hr : 0 < r) (hrc : r ≤ c)
    (h : ∀ z ∈ ball (c : ℂ) r, part C (boxHalf4D L) z ≠ 0 ∧ part C (boxFull4D L) z ≠ 0)
    {r' : ℝ} (hr' : 0 < r') (hr'r : r' < r) :
    ∃ K : ℝ, ∀ n : ℕ, |slopeCoeff C L c n| * r' ^ n ≤ K :=
  bounded_coefficients_of_no_survivor C L hr hrc (fun z hz hsv ↦ by
    rcases zero_of_survives C L hsv with h0 | h0
    · exact (h z hz).1 h0
    · exact (h z hz).2 h0) hr' hr'r

/-- **The coefficients are bounded at every side.** For `0 < r ≤ c` with
    `r * (96 d L ^ 4) < π / 2`, the coefficients at `c` of the slope of the comparison of the
    side `L`, times `r' ^ n`, are bounded for every `0 < r' < r`. -/
theorem bounded_coefficients_at_every_side (C : CompactNonAbelianGaugeCarrier G d) (L : ℕ)
    [NeZero L] {c r : ℝ} (hr : 0 < r) (hrc : r ≤ c)
    (hrL : r * (96 * (d : ℝ) * (L : ℝ) ^ 4) < Real.pi / 2) {r' : ℝ} (hr' : 0 < r')
    (hr'r : r' < r) : ∃ K : ℝ, ∀ n : ℕ, |slopeCoeff C L c n| * r' ^ n ≤ K :=
  bounded_coefficients_of_no_zero C L hr hrc (fun z hz ↦ by
    obtain ⟨h1, h2⟩ := re_wilsonPartition4DComplex_pos_of_mem_ball C.continuous_wilsonPlaq
      (abs_charPlaq_le_dim G C.rep) c L hrL hz
    exact ⟨ne_zero_of_re_pos h1, ne_zero_of_re_pos h2⟩) hr' hr'r

/-- The coefficients are bounded where the variance of the action is bounded: for
    `r ^ 2 V < 2`, `V` a bound of the variances of the action of the two boxes at the real
    couplings within `r` of `c`. -/
theorem bounded_coefficients_of_variance (C : CompactNonAbelianGaugeCarrier G d) (L : ℕ)
    [NeZero L] {c r V : ℝ} (hr : 0 < r) (hrc : r ≤ c)
    (hh : ∀ b : ℝ, |b - c| < r → actionVariance C.wilsonPlaq b (boxHalf4D L) ≤ V)
    (hf : ∀ b : ℝ, |b - c| < r → actionVariance C.wilsonPlaq b (boxFull4D L) ≤ V)
    (hrV : r ^ 2 * V < 2) {r' : ℝ} (hr' : 0 < r') (hr'r : r' < r) :
    ∃ K : ℝ, ∀ n : ℕ, |slopeCoeff C L c n| * r' ^ n ≤ K :=
  bounded_coefficients_of_no_zero C L hr hrc (boxes_ne_zero_on_ball C L hh hf hrV) hr' hr'r

/-- **The coefficients are bounded at small coupling, with no side in the radius.** For
    `0 < r ≤ c` with `(c + r) d ≤ 1 / 400`, at every side `L` the coefficients at `c` of the
    slope of the comparison, times `r' ^ n`, are bounded for every `0 < r' < r`. -/
theorem bounded_coefficients_at_small_coupling (C : CompactNonAbelianGaugeCarrier G d)
    (L : ℕ) [NeZero L] {c r : ℝ} (hr : 0 < r) (hrc : r ≤ c)
    (hsmall : (c + r) * (d : ℝ) ≤ 1 / 400) {r' : ℝ} (hr' : 0 < r') (hr'r : r' < r) :
    ∃ K : ℝ, ∀ n : ℕ, |slopeCoeff C L c n| * r' ^ n ≤ K :=
  bounded_coefficients_of_no_zero C L hr hrc (fun z hz ↦ by
    have hz' : ‖z‖ * (d : ℝ) ≤ 1 / 400 := by
      have h1 : ‖z‖ ≤ c + r := by
        have h2 := norm_le_norm_sub_add z (c : ℂ)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < c),
          ← dist_eq_norm] at h2
        linarith [mem_ball.mp hz]
      exact (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg d)).trans hsmall
    exact ⟨wilsonPartition4DComplex_ne_zero_of_small C.continuous_wilsonPlaq
        (abs_charPlaq_le_dim G C.rep) hz' _,
      wilsonPartition4DComplex_ne_zero_of_small C.continuous_wilsonPlaq
        (abs_charPlaq_le_dim G C.rep) hz' _⟩) hr' hr'r

/-- At a coupling `x > 0` with `2 x d ≤ 1 / 400`, the radius `x / 2` serves every side: the
    hypothesis of `every_coupling_of_bounded_coefficients` holds there. -/
theorem eventually_bounded_coefficients_at_small_coupling
    (C : CompactNonAbelianGaugeCarrier G d) {x : ℝ} (hx : 0 < x)
    (hsmall : 2 * x * (d : ℝ) ≤ 1 / 400) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ x ∧ ∀ᶠ L : ℕ in atTop, ∃ K : ℝ,
      ∀ᶠ n : ℕ in atTop, |slopeCoeff C L x n| * ε ^ n ≤ K := by
  refine ⟨x / 2, by linarith, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with L hL
  have : NeZero L := ⟨by omega⟩
  obtain ⟨K, hK⟩ := bounded_coefficients_at_small_coupling C L hx le_rfl
    (by linarith : (x + x) * (d : ℝ) ≤ 1 / 400) (by linarith : 0 < x / 2)
    (by linarith : x / 2 < x)
  exact ⟨K, Eventually.of_forall hK⟩

/-- Bounded coefficients at the radius `ε ≤ x`: no surviving zero of the side `L` within `ε`
    of `x`. -/
theorem survivorCount_eq_zero_of_bounded_coefficients (C : CompactNonAbelianGaugeCarrier G d)
    (L : ℕ) [NeZero L] {x ε K : ℝ} (he : 0 < ε) (hex : ε ≤ x)
    (hK : ∀ᶠ n : ℕ in atTop, |slopeCoeff C L x n| * ε ^ n ≤ K) :
    survivorCount C L (ball (x : ℂ) ε) = 0 := by
  obtain ⟨s, g, hs, -⟩ := wilson_poles C x he L
  rw [survivorCount_eq_card C hs]
  by_contra hne
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  exact no_survivor_of_bounded_coefficients C L he hex hK z ((hs z).mp hz).1
    ((hs z).mp hz).2

/-- **At a first coupling with no cold box the coefficients are unbounded.** For every radius
    `ε` in `(0, x]`, at every large side `L`, the numbers `|slopeCoeff C L x n| ε ^ n` are
    bounded by no `K` from any order on. -/
theorem unbounded_coefficients_at_first_failure (C : CompactNonAbelianGaugeCarrier G d)
    {x : ℝ} (hx : 0 < x) (hs : ∀ b : ℝ, b < x → b ∈ coldSet C) (hh : x ∉ coldSet C) {ε : ℝ}
    (he : 0 < ε) (hex : ε ≤ x) :
    ∀ᶠ L : ℕ in atTop, ∀ K : ℝ,
      ¬ ∀ᶠ n : ℕ in atTop, |slopeCoeff C L x n| * ε ^ n ≤ K := by
  obtain ⟨κ, hκ, hev⟩ := survivors_at_first_failure C hx hs hh he
  filter_upwards [hev, eventually_ge_atTop 1] with L hL hL1 K hK
  have : NeZero L := ⟨by omega⟩
  rw [survivorCount_eq_zero_of_bounded_coefficients C L he hex hK, Nat.cast_zero,
    zero_mul] at hL
  exact absurd hL (not_lt.mpr (mul_nonneg hκ.le (Nat.cast_nonneg L)))

/-- **At the supremum of a set of cold couplings that is bounded above the coefficients are
    unbounded.** For every radius `ε` in `(0, sup]`, at every large side. -/
theorem unbounded_coefficients_at_sup_of_bounded_cold (C : CompactNonAbelianGaugeCarrier G d)
    (hbd : BddAbove (coldSet C)) {ε : ℝ} (he : 0 < ε) (hex : ε ≤ sSup (coldSet C)) :
    ∀ᶠ L : ℕ in atTop, ∀ K : ℝ,
      ¬ ∀ᶠ n : ℕ in atTop, |slopeCoeff C L (sSup (coldSet C)) n| * ε ^ n ≤ K := by
  obtain ⟨κ, hκ, hev⟩ := linearly_many_survivors_of_bounded_cold C hbd he
  filter_upwards [hev, eventually_ge_atTop 1] with L hL hL1 K hK
  have : NeZero L := ⟨by omega⟩
  rw [survivorCount_eq_zero_of_bounded_coefficients C L he hex hK, Nat.cast_zero] at hL
  exact absurd hL (not_lt.mpr (mul_nonneg hκ.le (Nat.cast_nonneg L)))

end Lattice

/-! ## The hot ends -/

section HotEnds

open Filter Topology Metric
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Psychrotes
open Aperanton.UnboundedCold Aperanton.SurvivingZeros Aperanton.NearestZeros
open Aperanton.CurrentStateToMillennium4D

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

/-- **Cold boxes beyond every bound, and bounded coefficients at the hot ends.** Cold boxes
    exist at couplings beyond every bound if and only if every hot end `x` of the dial has a
    radius `ε` in `(0, x]` such that, at infinitely many sides `L`, the coefficients at `x` of
    the slope of the comparison of the side `L`, times `ε ^ n`, are bounded in `n`. -/
theorem unboundedCold_iff_bounded_coefficients_at_hot_ends
    (C : CompactNonAbelianGaugeCarrier G d) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) ↔
      ∀ x : ℝ, IsTerminalHotBoundary C x → ∃ ε : ℝ, 0 < ε ∧ ε ≤ x ∧
        ∃ᶠ L : ℕ in atTop, ∃ K : ℝ,
          ∀ᶠ n : ℕ in atTop, |slopeCoeff C L x n| * ε ^ n ≤ K := by
  constructor
  · intro hU x hx
    exact absurd hU ((not_unboundedCold_iff_exists_terminal C).mpr ⟨x, hx⟩)
  · intro h
    refine unboundedCold_of_terminal_sparse_survivors C fun x hx ↦ ?_
    obtain ⟨ε, he, hex, hf⟩ := h x hx
    refine ⟨ε, he, fun κ hκ ↦ ?_⟩
    refine (hf.and_eventually (eventually_ge_atTop 1)).mono fun L hL ↦ ?_
    obtain ⟨⟨K, hK⟩, hL1⟩ := hL
    have : NeZero L := ⟨by omega⟩
    rw [survivorCount_eq_zero_of_bounded_coefficients C L he hex hK,
      Nat.cast_zero]
    exact mul_nonneg hκ.le (Nat.cast_nonneg L)

/-- **The responses of every box at a small coupling are within a radius free of the box.**
    For `(|β₀| + R) d ≤ 1 / 400`, the responses at `β₀` of every box are within the radius `R`
    (`HasCumulantRadius`). -/
theorem hasCumulantRadius_at_small_coupling (C : CompactNonAbelianGaugeCarrier G d)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {β₀ R : ℝ} (hR : 0 < R)
    (hsmall : (|β₀| + R) * (d : ℝ) ≤ 1 / 400) : HasCumulantRadius C N β₀ R :=
  (part_ne_zero_on_ball_iff_hasCumulantRadius C N hR).mp fun z hz ↦ by
    have h1 : ‖z‖ ≤ |β₀| + R := by
      have h2 := norm_le_norm_sub_add z (β₀ : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs, ← dist_eq_norm] at h2
      linarith [mem_ball.mp hz]
    exact wilsonPartition4DComplex_ne_zero_of_small C.continuous_wilsonPlaq
      (abs_charPlaq_le_dim G C.rep)
      ((mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg d)).trans hsmall) N

end HotEnds

end
end Aperanton.BoundedCoefficients
