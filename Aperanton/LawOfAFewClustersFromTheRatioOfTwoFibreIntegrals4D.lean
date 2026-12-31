/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FourthCumulantOfWeaklyCoupledClustersIsTheSumOfThreeCyclesOfTheirResponses4D

/-!
# The law of a few clusters from the ratio of two fibre integrals

Namespace `Aperanton.LawOfAFewClustersFromTheRatioOfTwoFibreIntegrals4D`.

## What it binds

The law of four weakly coupled clusters (`ClusterLaw`, `NearLegs`, the module
CovarianceAndFourthCumulantOfFunctionsOfWeaklyCoupledClusters4D) with the six pair forms
(`pairLeg`, `pairEnds`, `pairSum`, `clusterLaw_of_pairs`) and the response of a function of one
cluster (`Response`, `Response.abs_mean_sub_response_le`, the module
FourthCumulantOfWeaklyCoupledClustersIsTheSumOfThreeCyclesOfTheirResponses4D).

## What it holds

1. THE LAW OF ONE CLUSTER (`nearNum`, `nearNum_nonneg`, `nearNum_pos`, `nearLaw`,
   `isProbabilityMeasure_nearLaw`, `nearLaw_ae`, `nearLaw_near`): the density `exp (-s)` on a near
   set. `pi_tilted`: a product of tilted measures is the product of the measures tilted by the sum;
   so several clusters are one cluster (`pi_nearLaw`, `near_pos_pi`, `self_int_pi`).
2. THE DENSITY OF A CLUSTER, the other variables integrated out (`jointLaw`, `totalNum`,
   `clusterDensity`, `clusterNum`, `clusterNum_nonneg`, `ClusterFrame`,
   `integral_mul_clusterDensity`, `measurable_clusterDensity`, `clusterDensity_off`).
   `clusterDensity_between`: THE RATIO OF TWO FIBRE INTEGRALS. Where on the near sets the potential
   is a potential of the other variables alone plus the potential of the cluster less a coupling
   `C`, within `η`, the density lies between `c₀ exp (C - η)` and `c₀ exp (C + η)`: no integral
   over the other variables is computed, and no determinant enters.
3. THE MASS, THE NUMBER AND THE MEANS (`isProbabilityMeasure_jointLaw`, `integral_clusterDensity`,
   `clusterNum_le`, `abs_clusterDensity_sub_le`, `abs_mean_sub_density_le`, `far_mean_le`): the
   mass of the density is the probability that all is near; `c₀` is at most `4 / 3`.
   `abs_mean_sub_response_le_of_potential`: ONE CLUSTER IN A SMALL FIELD `h` OF ITS LEGS, all other
   variables integrated: the mean of a function with a response is `c₀ ∑ j, α j (h · c j)²` within
   `(3 ε³ + 9 η) ∫ |Z|` and the mean of its modulus where something is not near.
4. THE OTHER VARIABLES MOVED (`integral_jointLaw_shift`, `integral_jointLaw_mul_right`): moves of
   the integrated variables that keep their law, right translations of a group among them, chosen
   for every field of the cluster, change no mean of a function of the cluster.
5. FOUR CLUSTERS (`ManyFrame`, `ManyFrame.frame`, `abs_mean_sub_law_le`), `clusterLaw_of_potential`:
   where the coupling is the sum of six pair forms of bounded legs, the four clusters have a
   `ClusterLaw` relative to the laws of the single clusters, so the covariance and the fourth
   cumulant of any functions of them are read from their responses.

## From which hypotheses

Any probability spaces of the clusters and of the other variables, a measurable potential with an
integrable weight, measurable near sets that are not null, and on them one number: the distance `η`
of the potential to a sum of three functions, of the other variables, of the clusters and of the
coupling.

## The constants at the values the hypotheses force

`4 / 3` is `1 / (1 - 1 / 4)`, above `exp (1 / 4)`; `3 η` is above `4 / 3 · 2 η`; `3 ε³` is above
`2 · 4 / 3 ε³`. For a level of sharpness `κ` whose near fields are `(log κ / κ)^(1/2)` up to a power
of `log κ`, on a region with a number of links of a power of `log κ`, `η` is a third derivative
along three near fields: `κ⁻¹ᐟ²` up to a power of `log κ`; `4 η ≤ 1 / 2` asks `κ` large against that
power alone.

## The controls

No other variable and no coupling, `Φ = s`: the density is one on the near set. A potential that is
a sum over the clusters and the other variables: `C = 0`, `η = 0`, the density is a number and the
clusters are independent. Two variables with the potential `a x² / 2 + b x y + c y² / 2`: after the
move `y - (b / c) x` of 4 the coupling vanishes and `s = (a - b² / c) x² / 2`: the square completed.

## The row

Root 2795 holds the pairings and cumulants of a weight with a linear equation of motion for its
currents, root 2759 the derivatives of a free energy at a nearly critical point. Here the law itself
of a few clusters of variables is compared with an exponential of their legs, for all functions of
the clusters at once.

## The field it works towards

The four-point clause of the second premise (`CoverCorrelatorsLayer2AHyp`, root 2718), a lower bound
of the fourth connected function of the rescaled cube fields: at a level of the ladder the links of
the level in a ball, four small clusters excepted, are the integrated variables, the right
translation of 4 is by the exact lift of the fields of the clusters, and by 5 the four functions of
the clusters have the cumulant of the three cycles; by 3 one cluster in the field of a coarser
level gives the block of a function through several levels.

## The names it supplies

`nearNum`; `nearLaw`; `nearNum_nonneg`; `nearNum_pos`; `isProbabilityMeasure_nearLaw`;
`nearLaw_ae`; `nearLaw_near`; `pi_tilted`; `pi_nearLaw`; `near_pos_pi`; `self_int_pi`; `jointLaw`;
`totalNum`; `clusterDensity`; `clusterNum`; `ClusterFrame`; `integral_mul_clusterDensity`;
`clusterDensity_between`; `clusterNum_nonneg`; `measurable_clusterDensity`; `clusterDensity_off`;
`isProbabilityMeasure_jointLaw`; `integral_clusterDensity`; `clusterNum_le`;
`abs_clusterDensity_sub_le`; `abs_mean_sub_density_le`; `abs_mean_sub_response_le_of_potential`;
`far_mean_le`; `integral_jointLaw_shift`; `integral_jointLaw_mul_right`; `ManyFrame`;
`ManyFrame.frame`; `clusterLaw_of_potential`; `abs_mean_sub_law_le`.

## The domain of the statement

1 to 4: every pair of measurable spaces, 1 with every finite set of clusters. 5: four clusters.
-/

set_option autoImplicit false

namespace Aperanton.LawOfAFewClustersFromTheRatioOfTwoFibreIntegrals4D

open MeasureTheory
open Aperanton.CovarianceAndFourthCumulantOfFunctionsOfWeaklyCoupledClusters4D
open Aperanton.FourthCumulantOfWeaklyCoupledClustersIsTheSumOfThreeCyclesOfTheirResponses4D

noncomputable section

/-! ## Section 1. The laws of single clusters and their product -/

section Single

variable {Y : Type*} [MeasurableSpace Y] {q : Measure Y} {N : Set Y} {s : Y → ℝ}

/-- **(1) `nearNum`.** The integral of `exp (-s)` over the near set of a cluster. -/
def nearNum (q : Measure Y) (N : Set Y) (s : Y → ℝ) : ℝ := ∫ y in N, Real.exp (-s y) ∂q

/-- **(1) `nearLaw`.** THE LAW OF ONE CLUSTER: the density `exp (-s)` on its near set, with the
    total mass one. -/
def nearLaw (q : Measure Y) (N : Set Y) (s : Y → ℝ) : Measure Y :=
  (q.restrict N).tilted fun y ↦ -s y

theorem nearNum_nonneg : 0 ≤ nearNum q N s := integral_nonneg fun _ ↦ (Real.exp_pos _).le

theorem nearNum_pos (h0 : q N ≠ 0) (hs : IntegrableOn (fun y ↦ Real.exp (-s y)) N q) :
    0 < nearNum q N s := by
  have : NeZero (q.restrict N) := ⟨fun h ↦ h0 (Measure.restrict_eq_zero.mp h)⟩
  exact integral_exp_pos hs

theorem isProbabilityMeasure_nearLaw (h0 : q N ≠ 0)
    (hs : IntegrableOn (fun y ↦ Real.exp (-s y)) N q) : IsProbabilityMeasure (nearLaw q N s) := by
  have : NeZero (q.restrict N) := ⟨fun h ↦ h0 (Measure.restrict_eq_zero.mp h)⟩
  exact isProbabilityMeasure_tilted hs

/-- **(1) `nearLaw_ae`.** The law of a cluster lives on its near set. -/
theorem nearLaw_ae (hN : MeasurableSet N) : ∀ᵐ y ∂nearLaw q N s, y ∈ N :=
  (ae_restrict_mem hN).filter_mono (tilted_absolutelyContinuous (q.restrict N) fun y ↦ -s y).ae_le

theorem nearLaw_near (hN : MeasurableSet N) (h0 : q N ≠ 0)
    (hs : IntegrableOn (fun y ↦ Real.exp (-s y)) N q) : (nearLaw q N s).real N = 1 := by
  have := isProbabilityMeasure_nearLaw h0 hs
  have h2 : nearLaw q N s N = 1 := (prob_compl_eq_zero_iff hN).mp (nearLaw_ae hN)
  rw [measureReal_def, h2, ENNReal.toReal_one]

end Single

section Product

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- **(1) `pi_tilted`.** A product of tilted measures is the product of the measures tilted by the
    sum of the functions. -/
theorem pi_tilted (m : ∀ i, Measure (X i)) [∀ i, SigmaFinite (m i)] (f : ∀ i, X i → ℝ) :
    Measure.pi (fun i ↦ (m i).tilted (f i)) =
      (Measure.pi m).tilted fun x ↦ ∑ i, f i (x i) := by
  refine Measure.pi_eq fun S hS ↦ ?_
  obtain ⟨z, hz⟩ : ∃ z : ι → ℝ, z = fun i ↦ ∫ y, Real.exp (f i y) ∂m i := ⟨_, rfl⟩
  have hz0 : ∀ i, 0 ≤ z i := fun i ↦ by
    rw [hz]
    exact integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have e2 : ∫ x, Real.exp (∑ i, f i (x i)) ∂Measure.pi m = ∏ i, z i := by
    rw [hz]
    simp only [Real.exp_sum]
    exact integral_fintype_prod_eq_prod fun i y ↦ Real.exp (f i y)
  have e3 : ∀ i, (m i).tilted (f i) (S i) =
      ENNReal.ofReal (∫ y, (S i).indicator (fun y ↦ Real.exp (f i y) / z i) y ∂m i) := fun i ↦ by
    rw [tilted_apply_eq_ofReal_integral' _ (hS i), integral_indicator (hS i), hz]
  have e4 : ∀ x : ∀ i, X i,
      (Set.univ.pi S).indicator (fun x ↦ Real.exp (∑ i, f i (x i)) / ∏ i, z i) x =
        ∏ i, (S i).indicator (fun y ↦ Real.exp (f i y) / z i) (x i) := fun x ↦ by
    by_cases hx : x ∈ Set.univ.pi S
    · rw [Set.indicator_of_mem hx, Real.exp_sum, ← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun i _ ↦
        (Set.indicator_of_mem (hx i (Set.mem_univ i)) fun y ↦ Real.exp (f i y) / z i).symm
    · rw [Set.indicator_of_notMem hx]
      have hx' : ∃ i, x i ∉ S i := by
        by_contra h
        push Not at h
        exact hx fun i _ ↦ h i
      obtain ⟨i, hi⟩ := hx'
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  have e5 : ∫ x, ∏ i, (S i).indicator (fun y ↦ Real.exp (f i y) / z i) (x i) ∂Measure.pi m =
      ∏ i, ∫ y, (S i).indicator (fun y ↦ Real.exp (f i y) / z i) y ∂m i :=
    integral_fintype_prod_eq_prod fun i ↦ (S i).indicator fun y ↦ Real.exp (f i y) / z i
  rw [tilted_apply_eq_ofReal_integral' _ (MeasurableSet.univ_pi hS), e2,
    ← integral_indicator (MeasurableSet.univ_pi hS)]
  simp only [e3, e4]
  rw [e5]
  exact ENNReal.ofReal_prod_of_nonneg fun i _ ↦ integral_nonneg fun y ↦
    Set.indicator_nonneg (fun _ _ ↦ div_nonneg (Real.exp_pos _).le (hz0 i)) y

variable {m : ∀ i, Measure (X i)} [∀ i, SigmaFinite (m i)] {N : ∀ i, Set (X i)}
  {s : ∀ i, X i → ℝ}

/-- **(1) `pi_nearLaw`.** The product of the laws of single clusters is the law of one cluster: the
    product of the near sets with the sum of the potentials. -/
theorem pi_nearLaw : Measure.pi (fun i ↦ nearLaw (m i) (N i) (s i)) =
    nearLaw (Measure.pi m) (Set.univ.pi N) fun x ↦ ∑ i, s i (x i) := by
  unfold nearLaw
  rw [Measure.restrict_pi_pi, pi_tilted (fun i ↦ (m i).restrict (N i)) fun i y ↦ -s i y]
  simp only [Finset.sum_neg_distrib]

theorem near_pos_pi (h0 : ∀ i, m i (N i) ≠ 0) : Measure.pi m (Set.univ.pi N) ≠ 0 := by
  rw [Measure.pi_pi]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ h0 i

theorem self_int_pi (hs : ∀ i, IntegrableOn (fun y ↦ Real.exp (-s i y)) (N i) (m i)) :
    IntegrableOn (fun x ↦ Real.exp (-∑ i, s i (x i))) (Set.univ.pi N) (Measure.pi m) := by
  unfold IntegrableOn
  rw [Measure.restrict_pi_pi]
  simp only [← Finset.sum_neg_distrib, Real.exp_sum]
  exact Integrable.fintype_prod_dep hs

end Product

/-! ## Section 2. The density of a cluster, the other variables integrated out -/

section Density

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **(2) `jointLaw`.** THE LAW WITH THE POTENTIAL `Φ` of the field of a cluster and of the
    integrated variables, relative to a product of two laws. -/
def jointLaw (m : Measure X) (l : Measure Y) (Φ : X × Y → ℝ) : Measure (X × Y) :=
  (m.prod l).tilted fun p ↦ -Φ p

/-- **(2) `totalNum`.** The integral of `exp (-Φ)`. -/
def totalNum (m : Measure X) (l : Measure Y) (Φ : X × Y → ℝ) : ℝ :=
  ∫ p, Real.exp (-Φ p) ∂m.prod l

/-- **(2) `clusterDensity`.** THE DENSITY OF A CLUSTER relative to its law with the potential `s`:
    on the near set the integral of `exp (-Φ)` over the near set of the other variables, divided by
    the density of the law with `s`. -/
def clusterDensity (m : Measure X) (l : Measure Y) (Φ : X × Y → ℝ) (N : Set X) (M : Set Y)
    (s : X → ℝ) : X → ℝ :=
  N.indicator fun x ↦ nearNum m N s * Real.exp (s x) *
    ((∫ y in M, Real.exp (-Φ (x, y)) ∂l) / totalNum m l Φ)

/-- **(2) `clusterNum`.** The number of the density, with a potential `Φ₀` of the other variables
    alone. -/
def clusterNum (m : Measure X) (l : Measure Y) (Φ : X × Y → ℝ) (Φ₀ : Y → ℝ) (N : Set X)
    (M : Set Y) (s : X → ℝ) : ℝ :=
  nearNum m N s * ((∫ y in M, Real.exp (-Φ₀ y) ∂l) / totalNum m l Φ)

/-- **(2) `ClusterFrame`.** A cluster with its near set `N` and its own potential `s`, the near set
    `M` of the other variables, and a measurable potential with an integrable weight. -/
structure ClusterFrame (m : Measure X) (l : Measure Y) (Φ : X × Y → ℝ) (N : Set X) (M : Set Y)
    (s : X → ℝ) : Prop where
  /-- the potential is measurable -/
  pot_meas : Measurable Φ
  /-- the weight is integrable -/
  int : Integrable (fun p ↦ Real.exp (-Φ p)) (m.prod l)
  /-- the near set is measurable -/
  near_meas : MeasurableSet N
  /-- the near set is not null -/
  near_pos : m N ≠ 0
  /-- the near set of the other variables is measurable -/
  rest_meas : MeasurableSet M
  /-- the potential of the cluster is measurable -/
  self_meas : Measurable s
  /-- its weight is integrable on the near set -/
  self_int : IntegrableOn (fun x ↦ Real.exp (-s x)) N m

variable {m : Measure X} {l : Measure Y} {Φ : X × Y → ℝ} {N : Set X} {M : Set Y} {s : X → ℝ}

/-- **(2) `integral_mul_clusterDensity`.** WHAT THE DENSITY IS: the mean of a function of the
    cluster over the part of the law where the cluster and the other variables are near is its
    integral against the density under the law of the cluster alone. -/
theorem integral_mul_clusterDensity [SFinite m] [SFinite l] (H : ClusterFrame m l Φ N M s)
    {G : X → ℝ} (hG : Integrable (fun p : X × Y ↦ G p.1) (jointLaw m l Φ)) :
    ∫ x, G x * clusterDensity m l Φ N M s x ∂nearLaw m N s =
      ∫ p in N ×ˢ M, G p.1 ∂jointLaw m l Φ := by
  obtain ⟨z, hz⟩ : ∃ z, z = nearNum m N s := ⟨_, rfl⟩
  have hz0 : z ≠ 0 := by
    rw [hz]
    exact (nearNum_pos H.near_pos H.self_int).ne'
  have hz' : ∫ x in N, Real.exp (-s x) ∂m = z := hz.symm
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = totalNum m l Φ := ⟨_, rfl⟩
  have hZ' : ∫ p, Real.exp (-Φ p) ∂m.prod l = Z := hZ.symm
  have i1 : IntegrableOn (fun p : X × Y ↦ (Real.exp (-Φ p) / Z) • G p.1) (N ×ˢ M)
      (m.prod l) := by
    have i2 := (integrable_tilted_iff H.int fun p : X × Y ↦ G p.1).mp hG
    refine ((i2.const_mul Z⁻¹).congr (Filter.Eventually.of_forall fun p ↦ ?_)).integrableOn
    change Z⁻¹ * (Real.exp (-Φ p) * G p.1) = Real.exp (-Φ p) / Z * G p.1
    ring
  have e1 : ∫ p in N ×ˢ M, G p.1 ∂jointLaw m l Φ =
      ∫ x in N, ∫ y in M, (Real.exp (-Φ (x, y)) / Z) • G x ∂l ∂m := by
    unfold jointLaw
    rw [setIntegral_tilted' _ _ (H.near_meas.prod H.rest_meas), hZ']
    exact setIntegral_prod _ i1
  rw [e1]
  unfold nearLaw
  rw [integral_tilted, hz']
  refine setIntegral_congr_fun H.near_meas fun x hx ↦ ?_
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ y in M, Real.exp (-Φ (x, y)) ∂l := ⟨_, rfl⟩
  have e2 : ∫ y in M, (Real.exp (-Φ (x, y)) / Z) • G x ∂l = I * (G x / Z) := by
    rw [hI, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    change Real.exp (-Φ (x, y)) / Z * G x = Real.exp (-Φ (x, y)) * (G x / Z)
    ring
  have e3 : Real.exp (-s x) * Real.exp (s x) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have e4 : clusterDensity m l Φ N M s x = z * Real.exp (s x) * (I / Z) := by
    rw [hz, hZ, hI]
    exact Set.indicator_of_mem hx _
  change Real.exp (-s x) / z * (G x * clusterDensity m l Φ N M s x) =
    ∫ y in M, (Real.exp (-Φ (x, y)) / Z) • G x ∂l
  rw [e2, e4]
  calc Real.exp (-s x) / z * (G x * (z * Real.exp (s x) * (I / Z))) =
        Real.exp (-s x) * Real.exp (s x) * (z / z) * (I * (G x / Z)) := by ring
    _ = I * (G x / Z) := by rw [e3, div_self hz0, one_mul, one_mul]

/-- **(2) `clusterDensity_between`.** THE RATIO OF TWO FIBRE INTEGRALS: where on the near sets the
    potential is a potential of the other variables alone plus the potential of the cluster less a
    coupling `C`, within `η`, the density lies between `c₀ exp (C - η)` and `c₀ exp (C + η)`. No
    integral over the other variables is computed. -/
theorem clusterDensity_between (H : ClusterFrame m l Φ N M s) {Φ₀ : Y → ℝ}
    (h0 : IntegrableOn (fun y ↦ Real.exp (-Φ₀ y)) M l) {C : X → ℝ} {η : ℝ}
    (hn : ∀ x ∈ N, ∀ y ∈ M, |Φ (x, y) - Φ₀ y - s x + C x| ≤ η) {x : X} (hx : x ∈ N) :
    clusterNum m l Φ Φ₀ N M s * Real.exp (C x - η) ≤ clusterDensity m l Φ N M s x ∧
      clusterDensity m l Φ N M s x ≤ clusterNum m l Φ Φ₀ N M s * Real.exp (C x + η) := by
  obtain ⟨p, hp⟩ : ∃ p, p = nearNum m N s := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by
    rw [hp]
    exact nearNum_nonneg
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = totalNum m l Φ := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by
    rw [hZ]
    exact integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have up : ∀ y ∈ M, Real.exp (-Φ (x, y)) ≤ Real.exp (-Φ₀ y) * Real.exp (-s x + C x + η) :=
    fun y hy ↦ by
      rw [← Real.exp_add]
      have k := (abs_le.mp (hn x hx y hy)).1
      exact Real.exp_le_exp.mpr (by linarith)
  have lo : ∀ y ∈ M, Real.exp (-Φ₀ y) * Real.exp (-s x + C x - η) ≤ Real.exp (-Φ (x, y)) :=
    fun y hy ↦ by
      rw [← Real.exp_add]
      have k := (abs_le.mp (hn x hx y hy)).2
      exact Real.exp_le_exp.mpr (by linarith)
  have iu : IntegrableOn (fun y ↦ Real.exp (-Φ₀ y) * Real.exp (-s x + C x + η)) M l :=
    Integrable.mul_const h0 _
  have il : IntegrableOn (fun y ↦ Real.exp (-Φ₀ y) * Real.exp (-s x + C x - η)) M l :=
    Integrable.mul_const h0 _
  have hm : Measurable fun y ↦ Real.exp (-Φ (x, y)) :=
    Real.measurable_exp.comp (H.pot_meas.comp measurable_prodMk_left).neg
  have ix : IntegrableOn (fun y ↦ Real.exp (-Φ (x, y))) M l :=
    Integrable.mono' iu hm.aestronglyMeasurable ((ae_restrict_iff' H.rest_meas).mpr
      (Filter.Eventually.of_forall fun y hy ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact up y hy))
  have hu := setIntegral_mono_on ix iu H.rest_meas up
  have hl := setIntegral_mono_on il ix H.rest_meas lo
  rw [integral_mul_const] at hu hl
  have e4 : clusterDensity m l Φ N M s x =
      p * Real.exp (s x) * ((∫ y in M, Real.exp (-Φ (x, y)) ∂l) / Z) := by
    rw [hp, hZ]
    exact Set.indicator_of_mem hx _
  have e5 : clusterNum m l Φ Φ₀ N M s = p * ((∫ y in M, Real.exp (-Φ₀ y) ∂l) / Z) := by
    rw [hp, hZ]
    rfl
  have hw : 0 ≤ p * Real.exp (s x) := mul_nonneg hp0 (Real.exp_pos _).le
  rw [e4, e5]
  constructor
  · refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hl hZ0) hw)
    have e6 : Real.exp (C x - η) = Real.exp (s x) * Real.exp (-s x + C x - η) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e6]
    ring
  · refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu hZ0) hw)
      (le_of_eq ?_)
    have e6 : Real.exp (C x + η) = Real.exp (s x) * Real.exp (-s x + C x + η) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e6]
    ring

theorem clusterNum_nonneg {Φ₀ : Y → ℝ} : 0 ≤ clusterNum m l Φ Φ₀ N M s :=
  mul_nonneg nearNum_nonneg (div_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    (integral_nonneg fun _ ↦ (Real.exp_pos _).le))

theorem measurable_clusterDensity [SFinite l] (H : ClusterFrame m l Φ N M s) :
    Measurable (clusterDensity m l Φ N M s) := by
  have h1 : Measurable fun x : X ↦ ∫ y in M, Real.exp (-Φ (x, y)) ∂l :=
    ((Real.measurable_exp.comp H.pot_meas.neg).stronglyMeasurable.integral_prod_right'
      (ν := l.restrict M)).measurable
  exact (((Real.measurable_exp.comp H.self_meas).const_mul _).mul (h1.div_const _)).indicator
    H.near_meas

theorem clusterDensity_off {x : X} (hx : x ∉ N) : clusterDensity m l Φ N M s x = 0 :=
  Set.indicator_of_notMem hx _

/-! ## Section 3. The mass, the number and the means -/

variable [IsProbabilityMeasure m] [IsProbabilityMeasure l]

theorem isProbabilityMeasure_jointLaw (H : ClusterFrame m l Φ N M s) :
    IsProbabilityMeasure (jointLaw m l Φ) := isProbabilityMeasure_tilted H.int

/-- **(3) `integral_clusterDensity`.** The mass of the density is the probability that the cluster
    and the other variables are near. -/
theorem integral_clusterDensity (H : ClusterFrame m l Φ N M s) :
    ∫ x, clusterDensity m l Φ N M s x ∂nearLaw m N s = (jointLaw m l Φ).real (N ×ˢ M) := by
  have := isProbabilityMeasure_jointLaw H
  have h := integral_mul_clusterDensity H (G := fun _ ↦ 1) (integrable_const 1)
  simp only [one_mul] at h
  rw [h, setIntegral_const, smul_eq_mul, mul_one]

/-- **(3) `clusterNum_le`.** The number of the density is at most `4 / 3` where the coupling and
    the error are at most `1 / 8`: the mass of the density is at most one. -/
theorem clusterNum_le (H : ClusterFrame m l Φ N M s) {Φ₀ : Y → ℝ}
    (h0 : IntegrableOn (fun y ↦ Real.exp (-Φ₀ y)) M l) {C : X → ℝ} {η : ℝ}
    (hn : ∀ x ∈ N, ∀ y ∈ M, |Φ (x, y) - Φ₀ y - s x + C x| ≤ η) (hC : ∀ x ∈ N, |C x| ≤ 1 / 8)
    (hη : η ≤ 1 / 8) : clusterNum m l Φ Φ₀ N M s ≤ 4 / 3 := by
  have := isProbabilityMeasure_nearLaw H.near_pos H.self_int
  have := isProbabilityMeasure_jointLaw H
  obtain ⟨c, hc⟩ : ∃ c, c = clusterNum m l Φ Φ₀ N M s := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact clusterNum_nonneg
  have hae : ∀ᵐ x ∂nearLaw m N s, x ∈ N := nearLaw_ae H.near_meas
  have b1 : ∀ x ∈ N, c * Real.exp (-(1 / 4)) ≤ clusterDensity m l Φ N M s x := fun x hx ↦ by
    have k := (clusterDensity_between H h0 hn hx).1
    rw [← hc] at k
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc0).trans k
    linarith [(abs_le.mp (hC x hx)).1]
  have b2 : ∀ x ∈ N, clusterDensity m l Φ N M s x ≤ c * Real.exp (1 / 4) := fun x hx ↦ by
    have k := (clusterDensity_between H h0 hn hx).2
    rw [← hc] at k
    refine k.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc0)
    linarith [(abs_le.mp (hC x hx)).2]
  have iw : Integrable (clusterDensity m l Φ N M s) (nearLaw m N s) := by
    refine Integrable.of_bound (measurable_clusterDensity H).aestronglyMeasurable
      (c * Real.exp (1 / 4)) (hae.mono fun x hx ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ((mul_nonneg hc0 (Real.exp_pos _).le).trans (b1 x hx))]
    exact b2 x hx
  have k1 : c * Real.exp (-(1 / 4)) ≤ 1 := by
    have e : ∫ _, c * Real.exp (-(1 / 4)) ∂nearLaw m N s = c * Real.exp (-(1 / 4)) := by
      rw [integral_const, probReal_univ, one_smul]
    rw [← e]
    refine (integral_mono_ae (integrable_const _) iw (hae.mono b1)).trans ?_
    rw [integral_clusterDensity H]
    exact measureReal_le_one
  have k2 : Real.exp (1 / 4) ≤ 4 / 3 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have k3 : c = c * Real.exp (-(1 / 4)) * Real.exp (1 / 4) := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [← hc, k3]
  exact (mul_le_mul k1 k2 (Real.exp_pos _).le zero_le_one).trans (by norm_num)

/-- **(3) `abs_clusterDensity_sub_le`.** The density is `c₀ exp` of the coupling within `3 η` times
    the same exponential. -/
theorem abs_clusterDensity_sub_le (H : ClusterFrame m l Φ N M s) {Φ₀ : Y → ℝ}
    (h0 : IntegrableOn (fun y ↦ Real.exp (-Φ₀ y)) M l) {C : X → ℝ} {η : ℝ}
    (hn : ∀ x ∈ N, ∀ y ∈ M, |Φ (x, y) - Φ₀ y - s x + C x| ≤ η) (hC : ∀ x ∈ N, |C x| ≤ 1 / 8)
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 8) {x : X} (hx : x ∈ N) :
    |clusterDensity m l Φ N M s x - clusterNum m l Φ Φ₀ N M s * Real.exp (C x)| ≤
      3 * η * Real.exp (C x) := by
  obtain ⟨h1, h2⟩ := clusterDensity_between H h0 hn hx
  have hc := clusterNum_le H h0 hn hC hη
  have hc0 : 0 ≤ clusterNum m l Φ Φ₀ N M s := clusterNum_nonneg
  have hE := (Real.exp_pos (C x)).le
  have k1 : Real.exp η ≤ 1 + 2 * η := by
    have k := Real.abs_exp_sub_one_le (x := η) (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [abs_of_nonneg hη0] at k
    linarith [(abs_le.mp k).2]
  have k2 : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  rw [Real.exp_add] at h2
  rw [sub_eq_add_neg, Real.exp_add] at h1
  have m0 := mul_le_mul_of_nonneg_right hc (mul_nonneg hE hη0)
  have m1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k1 hE) hc0
  have m2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k2 hE) hc0
  have m3 := mul_nonneg hE hη0
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **(3) `abs_mean_sub_density_le`.** The mean of a function of the cluster is its integral
    against the density, within the mean of its modulus over the rest of the law. -/
theorem abs_mean_sub_density_le (H : ClusterFrame m l Φ N M s) {G : X → ℝ}
    (hG : Integrable (fun p : X × Y ↦ G p.1) (jointLaw m l Φ)) {τ : ℝ}
    (hτ : ∫ p in (N ×ˢ M)ᶜ, |G p.1| ∂jointLaw m l Φ ≤ τ) :
    |∫ p, G p.1 ∂jointLaw m l Φ -
      ∫ x, G x * clusterDensity m l Φ N M s x ∂nearLaw m N s| ≤ τ := by
  rw [integral_mul_clusterDensity H hG,
    ← integral_add_compl (H.near_meas.prod H.rest_meas) hG, add_sub_cancel_left]
  exact abs_integral_le_integral_abs.trans hτ

/-- **(3) `abs_mean_sub_response_le_of_potential`.** ONE CLUSTER IN A SMALL FIELD OF ITS LEGS, ALL
    OTHER VARIABLES INTEGRATED: where on the near sets the potential is a potential of the other
    variables plus the potential `s` of the cluster less a linear form `h` of its legs, within `η`,
    the mean of a function with a response is `c₀ ∑ j, α j (h · c j)²`, `c₀` at most `4 / 3`. -/
theorem abs_mean_sub_response_le_of_potential {I K : Type*} [Fintype I] [Fintype K]
    (H : ClusterFrame m l Φ N M s) {Φ₀ : Y → ℝ}
    (h0 : IntegrableOn (fun y ↦ Real.exp (-Φ₀ y)) M l) {f : K → X → ℝ} {Z : X → ℝ} {α : I → ℝ}
    {c : I → K → ℝ} (HR : Response (nearLaw m N s) f Z α c) (hZm : Measurable Z)
    (hZ : Integrable Z (nearLaw m N s)) (hZo : ∀ x, x ∉ N → Z x = 0) (hf : ∀ k, Measurable (f k))
    {B : ℝ} (hB : ∀ k, ∀ x ∈ N, |f k x| ≤ B) (h : K → ℝ) {ε η τ : ℝ}
    (hn : ∀ x ∈ N, ∀ y ∈ M, |Φ (x, y) - Φ₀ y - s x + ∑ k, h k * f k x| ≤ η) (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 8) (hε : ε ≤ 1 / 8) (hE : ∀ x ∈ N, |∑ k, h k * f k x| ≤ ε)
    (hG : Integrable (fun p : X × Y ↦ Z p.1) (jointLaw m l Φ))
    (hτ : ∫ p in (N ×ˢ M)ᶜ, |Z p.1| ∂jointLaw m l Φ ≤ τ) :
    |∫ p, Z p.1 ∂jointLaw m l Φ -
        clusterNum m l Φ Φ₀ N M s * ∑ j, α j * (∑ k, h k * c j k) ^ 2| ≤
      (3 * ε ^ 3 + 9 * η) * ∫ x, |Z x| ∂nearLaw m N s + τ := by
  have hN : ∀ x, Z x ≠ 0 → x ∈ N := fun x hx ↦ by
    by_contra hx'
    exact hx (hZo x hx')
  have hC : ∀ x ∈ N, |∑ k, h k * f k x| ≤ 1 / 8 := fun x hx ↦ (hE x hx).trans hε
  have hε0 : 0 ≤ ε := by
    obtain ⟨x, hx⟩ : N.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ H.near_pos (by
      rw [h, measure_empty])
    exact (abs_nonneg _).trans (hE x hx)
  have k1 := HR.abs_mean_sub_response_le hZm hZ hf (fun k x hx ↦ hB k x (hN x hx)) h
    (measurable_clusterDensity H) (ε := ε) (c₀ := clusterNum m l Φ Φ₀ N M s) (η := 3 * η)
    (mul_nonneg (by norm_num) hη0) (hε.trans (by norm_num)) (fun x hx ↦ hE x (hN x hx))
    fun x hx ↦ abs_clusterDensity_sub_le H h0 hn hC hη0 hη (hN x hx)
  have k2 := abs_mean_sub_density_le H hG hτ
  have k3 : (2 * |clusterNum m l Φ Φ₀ N M s| * ε ^ 3 + 3 * (3 * η)) *
      ∫ x, |Z x| ∂nearLaw m N s ≤ (3 * ε ^ 3 + 9 * η) * ∫ x, |Z x| ∂nearLaw m N s := by
    refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ ↦ abs_nonneg _)
    have k4 := mul_le_mul_of_nonneg_right (clusterNum_le H h0 hn hC hη) (pow_nonneg hε0 3)
    rw [abs_of_nonneg clusterNum_nonneg]
    nlinarith [pow_nonneg hε0 3]
  have k5 := abs_sub_le (∫ p, Z p.1 ∂jointLaw m l Φ)
    (∫ x, Z x * clusterDensity m l Φ N M s x ∂nearLaw m N s)
    (clusterNum m l Φ Φ₀ N M s * ∑ j, α j * (∑ k, h k * c j k) ^ 2)
  linarith

end Density

/-- **(3) `far_mean_le`.** The mean of a modulus over an event of small probability, from the mean
    of the square: `t / 2` times the mean of the square plus the probability divided by `2 t`. -/
theorem far_mean_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {g : Ω → ℝ}
    (hg : Integrable g μ) (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ) {A : Set Ω}
    (hA : MeasurableSet A) {t : ℝ} (ht : 0 < t) :
    ∫ ω in A, |g ω| ∂μ ≤ t / 2 * ∫ ω, g ω ^ 2 ∂μ + μ.real A / (2 * t) := by
  have pw : ∀ ω, |g ω| ≤ t / 2 * g ω ^ 2 + 1 / (2 * t) := fun ω ↦ by
    have h1 : 0 ≤ (t * |g ω| - 1) ^ 2 / (2 * t) :=
      div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two ht.le)
    have h2 : (t * |g ω| - 1) ^ 2 / (2 * t) = t / 2 * |g ω| ^ 2 + 1 / (2 * t) - |g ω| := by
      field_simp
      ring
    rw [sq_abs] at h2
    linarith
  have i1 : IntegrableOn (fun ω ↦ t / 2 * g ω ^ 2) A μ := (hg2.const_mul _).integrableOn
  have i2 : IntegrableOn (fun _ ↦ 1 / (2 * t)) A μ := (integrable_const _).integrableOn
  have h1 : ∫ ω in A, |g ω| ∂μ ≤ ∫ ω in A, (t / 2 * g ω ^ 2 + 1 / (2 * t)) ∂μ :=
    setIntegral_mono_on hg.abs.integrableOn (i1.add i2) hA fun ω _ ↦ pw ω
  have h2 : ∫ ω in A, (t / 2 * g ω ^ 2 + 1 / (2 * t)) ∂μ =
      t / 2 * ∫ ω in A, g ω ^ 2 ∂μ + μ.real A / (2 * t) := by
    rw [integral_add i1 i2, integral_const_mul, setIntegral_const, smul_eq_mul]
    ring
  have h3 : ∫ ω in A, g ω ^ 2 ∂μ ≤ ∫ ω, g ω ^ 2 ∂μ :=
    setIntegral_le_integral hg2 (Filter.Eventually.of_forall fun ω ↦ sq_nonneg (g ω))
  rw [h2] at h1
  exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left h3 (by positivity)) le_rfl)

/-! ## Section 4. The integrated variables moved by a function of the cluster -/

section Shift

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {m : Measure X} [SFinite m]
  {l : Measure Y} [SFinite l]

/-- **(4) `integral_jointLaw_shift`.** Moves of the integrated variables that keep their law,
    chosen for every field of the cluster, change no mean of a function of the cluster. -/
theorem integral_jointLaw_shift {P : X × Y → ℝ} (hP : Measurable P) {T : X → Y → Y}
    (hT : Measurable (Function.uncurry T)) (hT' : ∀ x, MeasurePreserving (T x) l l) {G : X → ℝ}
    (hG : Measurable G) :
    ∫ p, G p.1 ∂jointLaw m l (fun p ↦ P (p.1, T p.1 p.2)) = ∫ p, G p.1 ∂jointLaw m l P := by
  obtain ⟨θ, hθ⟩ : ∃ θ : X × Y → X × Y, θ = fun p ↦ (p.1, T p.1 p.2) := ⟨_, rfl⟩
  have h1 : MeasurePreserving θ (m.prod l) (m.prod l) := by
    rw [hθ]
    exact (MeasurePreserving.id m).skew_product hT
      (Filter.Eventually.of_forall fun x ↦ (hT' x).map_eq)
  have h2 : ∀ {F : X × Y → ℝ}, Measurable F →
      ∫ p, F (θ p) ∂m.prod l = ∫ p, F p ∂m.prod l := fun {F} hF ↦ by
    have h := integral_map (μ := m.prod l) h1.measurable.aemeasurable (f := F)
      hF.aestronglyMeasurable
    rw [h1.map_eq] at h
    exact h.symm
  have h3 : ∀ p, (θ p).1 = p.1 := fun p ↦ by rw [hθ]
  have h4 : (fun p : X × Y ↦ P (p.1, T p.1 p.2)) = fun p ↦ P (θ p) := by rw [hθ]
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∫ p, Real.exp (-P p) ∂m.prod l := ⟨_, rfl⟩
  have e1 : ∫ p, Real.exp (-P (θ p)) ∂m.prod l = Z := by
    rw [hZ]
    exact h2 (Real.measurable_exp.comp hP.neg)
  have e2 : ∫ p, (Real.exp (-P (θ p)) / Z) • G (θ p).1 ∂m.prod l =
      ∫ p, (Real.exp (-P p) / Z) • G p.1 ∂m.prod l :=
    h2 (((Real.measurable_exp.comp hP.neg).div_const Z).smul (hG.comp measurable_fst))
  simp only [h3] at e2
  unfold jointLaw
  rw [h4, integral_tilted, integral_tilted, e1, ← hZ]
  exact e2

/-- **(4) `integral_jointLaw_mul_right`.** The same for right translations of a group. -/
theorem integral_jointLaw_mul_right {V : Type*} [Group V] [MeasurableSpace V] [MeasurableMul₂ V]
    {l : Measure V} [SFinite l] [l.IsMulRightInvariant] {P : X × V → ℝ} (hP : Measurable P)
    {t : X → V} (ht : Measurable t) {G : X → ℝ} (hG : Measurable G) :
    ∫ p, G p.1 ∂jointLaw m l (fun p ↦ P (p.1, p.2 * t p.1)) = ∫ p, G p.1 ∂jointLaw m l P :=
  integral_jointLaw_shift hP (T := fun x u ↦ u * t x)
    (measurable_snd.mul (ht.comp measurable_fst)) (fun x ↦ measurePreserving_mul_right l (t x)) hG

end Shift

/-! ## Section 5. The law of four clusters -/

section Four

variable {X : Fin 4 → Type*} [∀ i, MeasurableSpace (X i)] {Y : Type*} [MeasurableSpace Y]
  {m : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (m i)] {l : Measure Y}
  [IsProbabilityMeasure l] {Φ : (∀ i, X i) × Y → ℝ} {N : ∀ i, Set (X i)} {M : Set Y}
  {s : ∀ i, X i → ℝ} {K : Type*} [Fintype K] {f : ∀ i, K → X i → ℝ} {ε η σ B : ℝ}

/-- **(5) `ManyFrame`.** Several clusters with their near sets `N i` and their own potentials
    `s i`, the near set `M` of the other variables, and a measurable potential with an integrable
    weight. -/
structure ManyFrame {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (m : ∀ i, Measure (X i)) (l : Measure Y) (Φ : (∀ i, X i) × Y → ℝ) (N : ∀ i, Set (X i))
    (M : Set Y) (s : ∀ i, X i → ℝ) : Prop where
  /-- the potential is measurable -/
  pot_meas : Measurable Φ
  /-- the weight is integrable -/
  int : Integrable (fun p ↦ Real.exp (-Φ p)) ((Measure.pi m).prod l)
  /-- the near sets are measurable -/
  near_meas : ∀ i, MeasurableSet (N i)
  /-- the near sets are not null -/
  near_pos : ∀ i, m i (N i) ≠ 0
  /-- the near set of the other variables is measurable -/
  rest_meas : MeasurableSet M
  /-- the potentials of the single clusters are measurable -/
  self_meas : ∀ i, Measurable (s i)
  /-- their weights are integrable on the near sets -/
  self_int : ∀ i, IntegrableOn (fun y ↦ Real.exp (-s i y)) (N i) (m i)

/-- **(5) `ManyFrame.frame`.** Several clusters are one cluster with the product of the near sets
    and the sum of the potentials. -/
theorem ManyFrame.frame {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {m : ∀ i, Measure (X i)} [∀ i, SigmaFinite (m i)] {l : Measure Y}
    {Φ : (∀ i, X i) × Y → ℝ} {N : ∀ i, Set (X i)} {M : Set Y} {s : ∀ i, X i → ℝ}
    (H : ManyFrame m l Φ N M s) :
    ClusterFrame (Measure.pi m) l Φ (Set.univ.pi N) M fun x ↦ ∑ i, s i (x i) where
  pot_meas := H.pot_meas
  int := H.int
  near_meas := MeasurableSet.univ_pi H.near_meas
  near_pos := near_pos_pi H.near_pos
  rest_meas := H.rest_meas
  self_meas := Finset.measurable_fun_sum _ fun i _ ↦ (H.self_meas i).comp (measurable_pi_apply i)
  self_int := self_int_pi H.self_int

/-- **(5) `clusterLaw_of_potential`.** FOUR CLUSTERS UNDER A WEIGHT `exp (-Φ)` whose potential is
    on the near sets a potential of the other variables plus the potentials of the clusters less
    the six pair forms of bounded legs, within `η`: their law is a `ClusterLaw` relative to the
    laws `nearLaw` of the single clusters, with the relative error `3 η` and the mass `σ` of the
    fields that are not near. No integral over the other variables is computed. -/
theorem clusterLaw_of_potential (H : ManyFrame m l Φ N M s) {Φ₀ : Y → ℝ}
    (h0 : IntegrableOn (fun y ↦ Real.exp (-Φ₀ y)) M l) (hf : ∀ i k, Measurable (f i k))
    (hB : ∀ i k, ∀ y ∈ N i, |f i k y| ≤ B) {b : Fin 6 → K → K → ℝ} (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 8) (hη : 0 ≤ η) (hr : 9 * η + σ ≤ 1 / 2)
    (hE : ∀ x : ∀ i, X i, (∀ i, x i ∈ N i) → |pairSum b fun i k ↦ f i k (x i)| ≤ ε)
    (hn : ∀ x : ∀ i, X i, (∀ i, x i ∈ N i) → ∀ y ∈ M, |Φ (x, y) - Φ₀ y - ∑ i, s i (x i) +
      pairSum b (fun i k ↦ f i k (x i))| ≤ η)
    (hσ : (jointLaw (Measure.pi m) l Φ).real ((Set.univ.pi N) ×ˢ M)ᶜ ≤ σ) :
    ClusterLaw (fun i ↦ nearLaw (m i) (N i) (s i)) N (pairLeg f b) pairEnds
      (clusterDensity (Measure.pi m) l Φ (Set.univ.pi N) M fun x ↦ ∑ i, s i (x i))
      (clusterNum (Measure.pi m) l Φ Φ₀ (Set.univ.pi N) M fun x ↦ ∑ i, s i (x i)) ε (3 * η) σ := by
  have := isProbabilityMeasure_jointLaw H.frame
  have hσ0 : 0 ≤ σ := measureReal_nonneg.trans hσ
  have hη1 : η ≤ 1 / 8 := by linarith
  have hn' : ∀ x ∈ Set.univ.pi N, ∀ y ∈ M, |Φ (x, y) - Φ₀ y - ∑ i, s i (x i) +
      pairSum b (fun i k ↦ f i k (x i))| ≤ η := fun x hx ↦ hn x fun i ↦ hx i (Set.mem_univ i)
  have hC : ∀ x ∈ Set.univ.pi N, |pairSum b fun i k ↦ f i k (x i)| ≤ 1 / 8 := fun x hx ↦
    (hE x fun i ↦ hx i (Set.mem_univ i)).trans hε1
  refine clusterLaw_of_pairs H.near_meas
    (fun i ↦ nearLaw_near (H.near_meas i) (H.near_pos i) (H.self_int i)) hf hB hε hε1
    (mul_nonneg (by norm_num) hη) (by linarith) hE (measurable_clusterDensity H.frame)
    (fun x hx ↦ clusterDensity_off fun h ↦ ?_) (fun x hx ↦ ?_) ?_
  · obtain ⟨i, hi⟩ := hx
    exact hi (h i (Set.mem_univ i))
  · exact abs_clusterDensity_sub_le H.frame h0 hn' hC hη hη1 fun i _ ↦ hx i
  · rw [pi_nearLaw, integral_clusterDensity H.frame, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr measureReal_le_one),
      ← probReal_compl_eq_one_sub (H.frame.near_meas.prod H.rest_meas)]
    exact hσ

/-- **(5) `abs_mean_sub_law_le`.** The mean of a product of functions of the clusters under the
    whole law against its integral with the density of the clusters. -/
theorem abs_mean_sub_law_le (H : ManyFrame m l Φ N M s) {G : (∀ i, X i) → ℝ}
    (hG : Integrable (fun p : (∀ i, X i) × Y ↦ G p.1) (jointLaw (Measure.pi m) l Φ))
    (hτ : ∫ p in ((Set.univ.pi N) ×ˢ M)ᶜ, |G p.1| ∂jointLaw (Measure.pi m) l Φ ≤ σ) :
    |∫ p, G p.1 ∂jointLaw (Measure.pi m) l Φ -
      ∫ x, G x * clusterDensity (Measure.pi m) l Φ (Set.univ.pi N) M (fun x ↦ ∑ i, s i (x i)) x
        ∂Measure.pi (fun i ↦ nearLaw (m i) (N i) (s i))| ≤ σ := by
  rw [pi_nearLaw]
  exact abs_mean_sub_density_le H.frame hG hτ

end Four

end

end Aperanton.LawOfAFewClustersFromTheRatioOfTwoFibreIntegrals4D
