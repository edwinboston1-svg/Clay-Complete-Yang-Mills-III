/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FullPlaquetteExponentAndSpanningAnnulusEstimateForEveryFaithfulCarrier4D
import Aperanton.RestrictedWilsonShellEnergyAndTheRunningCoupling4D

/-!
# The moments of one plaquette and the run of the shell energy for every faithful carrier

The order of work of 2026-12-19, item 38: the source estimates of the test case, for the chosen
carrier of every group.  The field supplied is the order two of the restricted orders
`ordersAbove` of a faithful carrier, the hypothesis of `carrier_spanning_estimate` in
`FullPlaquetteExponentAndSpanningAnnulusEstimateForEveryFaithfulCarrier4D`: for every measurable
event `D` the mean of the square of `R⁴` times the retained cube field on `D`, under the law
restricted to the sparse event of the carrier, times the square of the coupling at the depth of
the radius, is at most `512 secondMoment d` times the exponential of the sum of the losses of the
row of the carrier (`carrier_marked_estimate`).

The matrix entries of a continuous unitary representation of dimension `d` place the group in a
Euclidean space of dimension `2 d²` in which the plaquette function is the dimension less a
squared distance (`carrierEmbed_dist_sq`).  The domination of the Wilson measure by a Gaussian
shift across one reflection plane then holds for the carrier with `r = d²`, at every coupling
`β ≥ 0` and on every periodic box with one side along the plaquette even and at least four.
With `X = β (d − Re tr U_p)`:

* `carrier_plaquette_mgf`: the mean of `exp (θ X)` is at most `(1 − θ)^(−d²)` for `0 ≤ θ < 1`;
* `carrier_plaquette_deficit_mean_le`: the mean of `X` is at most `d²`;
* `carrier_plaquette_moment_bound`: the mean of `X ^ k` is at most `momentBound (d²) k`, which
  is `((k + d²)/e)^k ((k + d²)/d²)^(d²)`, at every order `k`;
* `carrier_cube_second`: the mean of the square of `β` times one less the cube field is at most
  `secondMoment d`, which is `momentBound (d²) 2 / d²`, on every even cube of side at least four.

On the two-loop boxes of a faithful carrier `F`, with the sparse event `carrierTarget` of an
annulus, the cube field `carrierSource` at the origin and the running energy `carrierRow`:

* `carrier_initial_second`, `carrier_target_mass`, `carrier_uniform_start`: the start of the row
  is at most `2 secondMoment d` at every radius above the crossover;
* `carrier_schedule_lower`, `carrier_schedule_product`: the two-loop schedule of the carrier is
  at least its slope times the index plus one, and the allowances along it have bounded product;
* `carrier_cumulative_criterion`: bounded products of one-step factors and bounded sums of
  losses of the row are the same statement;
* `carrier_run_estimate`, `carrier_marked_estimate`: the row and the marked second moment from
  the sum of the losses;
* `carrier_excision_sum`: the sum over the dyadic radii of the change of the signal energy
  between the full law and the restricted law is at most `32 (2 M)⁴ exp (−4 β)`.

For the fundamental carrier of SU(2) these are the statements of
`ReflectionPlaneGaussianDominationAndBianchi4D` and of
`RestrictedWilsonShellEnergyAndTheRunningCoupling4D`, with `d² = 4` in the place of the
dimension `2` of the image of the unit quaternions and `secondMoment 2` in the place of
`16 / e²`.
-/
namespace Aperanton.PlaquetteMomentsAndTheShellEnergyRunForEveryFaithfulCarrier4D

open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SparseWilsonCubeCorrelators4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SparseWilson hiding slope
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.FullPlaquetteExponentForTheWilsonAnnulus4D
open Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
open Aperanton.NormalizedSparseWilsonAnnulus4D Aperanton.AllRadiiUnderTheRestrictedWilsonLaw4D
open Aperanton.RestrictedAnnulusMomentFromFiniteWilsonOrders4D
open Aperanton.RestrictedWilsonTowerAtEveryExterior4D
open Aperanton.DyadicTransportAndDualityForRestrictedWilsonSources4D
open Aperanton.EveryRetainedConfigurationHasPositiveWilsonBallMass4D
open Aperanton.ProjectedMarkOnInnerWilsonBallMoments4D
open Aperanton.AllAnnulusRadiiFromOneInnerRestrictedWilsonProjection4D
open Aperanton.FiniteDyadicTestsForAllIntermediateWilsonRadii4D
open Aperanton.RestrictedBallJensenForEveryWilsonMoment4D
open Aperanton.OneFixedSparseEventForAllAnnulusStrengths4D
open Aperanton.SpanningAnnulusEstimateFromFiniteRestrictedOrders4D
open Aperanton.CarrierSmallBallRate4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.RestrictedWilsonShellEnergyAndTheRunningCoupling4D
open Aperanton.FullPlaquetteExponentAndSpanningAnnulusEstimateForEveryFaithfulCarrier4D
open private wilson_single_plaq_mgf_of_embedding mean_le_of_mgf_inv_pow from
  Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D

set_option autoImplicit false
noncomputable section

/-- The bound of the moment of order `k` of one plaquette in an image of dimension `2 r`. -/
def momentBound (r k : ℕ) : ℝ :=
  (((k : ℝ) + (r : ℝ)) / Real.exp 1) ^ k * (((k : ℝ) + (r : ℝ)) / (r : ℝ)) ^ r

/-- The bound of the second moment of the cube field of a carrier of dimension `d`. -/
def secondMoment (d : ℕ) : ℝ := 1 / (d : ℝ) ^ 2 * momentBound (d * d) 2

section Carrier

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {d : ℕ}

/-- The generating function of the deficit of one plaquette. -/
theorem carrier_plaquette_mgf (R : ContUnitaryRep G d)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {p : Plaquette4D N}
    (μ₀ : Fin 4) (hp_axis : p.2.1.1 = μ₀ ∨ p.2.1.2 = μ₀)
    {m : ℕ} (hN : N μ₀ = 2 * m) (hm : 2 ≤ m)
    {β θ : ℝ} (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ymExpect4D G (charPlaq G R) β N
        (fun U ↦ Real.exp
          (θ * (β * ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p))))) ≤
      ((1 - θ) ^ (d * d))⁻¹ := by
  have h := wilson_single_plaq_mgf_of_embedding μ₀ hp_axis hN hm
    (continuous_charPlaq G R) (charPlaq_conj G R) (charPlaq_inv G R)
    (r := d * d) (carrierEmbed R) (carrierEmbed_continuous R) (carrierEmbed_dist_sq R)
    hβ hθ0 hθ1
  rwa [charPlaq_one_dim] at h

/-- The mean of the deficit of one plaquette times the coupling. -/
theorem carrier_plaquette_deficit_mean_le (R : ContUnitaryRep G d)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {p : Plaquette4D N}
    (μ₀ : Fin 4) (hp_axis : p.2.1.1 = μ₀ ∨ p.2.1.2 = μ₀)
    {m : ℕ} (hN : N μ₀ = 2 * m) (hm : 2 ≤ m) {β : ℝ} (hβ : 0 < β) :
    ymExpect4D G (charPlaq G R) β N
        (fun U ↦ β * ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p))) ≤
      ((d * d : ℕ) : ℝ) := by
  have hs := continuous_charPlaq G R
  have hX_cont : Continuous (fun U : Link4D N → G ↦
      β * ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p))) :=
    continuous_const.mul (continuous_const.sub (hs.comp
      (continuous_plaquetteHolonomy4D G p)))
  refine mean_le_of_mgf_inv_pow (r := d * d) fun θ hθ0 hθ1 ↦ ?_
  have hmgf := carrier_plaquette_mgf R μ₀ hp_axis hN hm hβ.le hθ0.le hθ1
  have hlin : ymExpect4D G (charPlaq G R) β N
        (fun U ↦ 1 + θ * (β * ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)))) ≤
      ymExpect4D G (charPlaq G R) β N
        (fun U ↦ Real.exp
          (θ * (β * ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p))))) := by
    refine WilsonTimeSymmetries4D.ymExpect4D_mono G hs β N
      (continuous_const.add (continuous_const.mul hX_cont))
      (Real.continuous_exp.comp (continuous_const.mul hX_cont)) fun U ↦ ?_
    linarith only [Real.add_one_le_exp
      (θ * (β * ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p))))]
  have hlin_eq : ymExpect4D G (charPlaq G R) β N
        (fun U ↦ 1 + θ * (β * ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)))) =
      1 + θ * ymExpect4D G (charPlaq G R) β N
        (fun U ↦ β * ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p))) := by
    have hadd := WilsonTimeSymmetries4D.ymExpect4D_add G hs β N
      (F := fun _ : Link4D N → G ↦ (1 : ℝ))
      (F' := fun U ↦ θ * (β * ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p))))
      continuous_const (continuous_const.mul hX_cont)
    rw [hadd, ymExpect4D_one G hs β N, WilsonTimeSymmetries4D.ymExpect4D_const_mul]
  rw [← hlin_eq]
  exact hlin.trans hmgf

/-- The moments of the deficit of one plaquette times the coupling, at every order. -/
theorem carrier_plaquette_moment_bound (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {p : Plaquette4D N}
    (μ₀ : Fin 4) (hp_axis : p.2.1.1 = μ₀ ∨ p.2.1.2 = μ₀)
    {m : ℕ} (hN : N μ₀ = 2 * m) (hm : 2 ≤ m) {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    ymExpect4D G (charPlaq G R) β N
        (fun U ↦ (β * ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p))) ^ k) ≤
      momentBound (d * d) k := by
  have hs := continuous_charPlaq G R
  have hρ_pos : (0 : ℝ) < ((d * d : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  unfold momentBound
  generalize ((d * d : ℕ) : ℝ) = ρ at hρ_pos ⊢
  have hkρ : (0 : ℝ) < (k : ℝ) + ρ := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) hρ_pos
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (k : ℝ) / ((k : ℝ) + ρ) := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by
    rw [hθ]
    exact div_nonneg (Nat.cast_nonneg k) hkρ.le
  have hθ1 : θ < 1 := by
    rw [hθ]
    exact (div_lt_one hkρ).mpr (by linarith only [hρ_pos])
  have h1mθ : 1 - θ = ρ / ((k : ℝ) + ρ) := by
    rw [hθ, eq_div_iff hkρ.ne', sub_mul, one_mul, div_mul_cancel₀ _ hkρ.ne']
    ring
  have hmgf := carrier_plaquette_mgf R μ₀ hp_axis hN hm hβ.le hθ0 hθ1
  have hpt : ∀ x : ℝ, 0 ≤ x →
      x ^ k ≤ (((k : ℝ) + ρ) / Real.exp 1) ^ k * Real.exp (θ * x) := by
    intro x hx
    have hy_nn : 0 ≤ x / ((k : ℝ) + ρ) := div_nonneg hx hkρ.le
    have h1e : x / ((k : ℝ) + ρ) ≤ Real.exp (x / ((k : ℝ) + ρ) - 1) := by
      linarith only [Real.add_one_le_exp (x / ((k : ℝ) + ρ) - 1)]
    have hpow : (x / ((k : ℝ) + ρ)) ^ k ≤ Real.exp (x / ((k : ℝ) + ρ) - 1) ^ k :=
      pow_le_pow_left₀ hy_nn h1e k
    have harg : (k : ℝ) * (x / ((k : ℝ) + ρ) - 1) = θ * x - (k : ℝ) * 1 := by
      rw [hθ]
      ring
    have hexp_eq : Real.exp (x / ((k : ℝ) + ρ) - 1) ^ k =
        Real.exp (θ * x) / Real.exp 1 ^ k := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_sub, harg]
    have hx_eq : x = ((k : ℝ) + ρ) * (x / ((k : ℝ) + ρ)) :=
      (mul_div_cancel₀ x hkρ.ne').symm
    calc x ^ k = (((k : ℝ) + ρ) * (x / ((k : ℝ) + ρ))) ^ k := by rw [← hx_eq]
      _ = ((k : ℝ) + ρ) ^ k * (x / ((k : ℝ) + ρ)) ^ k := mul_pow _ _ _
      _ ≤ ((k : ℝ) + ρ) ^ k * (Real.exp (θ * x) / Real.exp 1 ^ k) := by
          rw [← hexp_eq]
          exact mul_le_mul_of_nonneg_left hpow (pow_nonneg hkρ.le k)
      _ = (((k : ℝ) + ρ) / Real.exp 1) ^ k * Real.exp (θ * x) := by
          rw [div_pow]
          ring
  have hX_cont : Continuous (fun U : Link4D N → G ↦
      β * ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p))) :=
    continuous_const.mul (continuous_const.sub (hs.comp
      (continuous_plaquetteHolonomy4D G p)))
  have hX_nn : ∀ U : Link4D N → G,
      0 ≤ β * ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)) := fun U ↦ by
    have h := embedded_deficit_nonneg (carrierEmbed_dist_sq R) (plaquetteHolonomy4D U p)
    rw [charPlaq_one_dim] at h
    exact mul_nonneg hβ.le h
  have hmono := WilsonTimeSymmetries4D.ymExpect4D_mono G hs β N
    (F := fun U ↦ (β * ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p))) ^ k)
    (F' := fun U ↦ (((k : ℝ) + ρ) / Real.exp 1) ^ k *
      Real.exp (θ * (β * ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)))))
    (hX_cont.pow k)
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hX_cont)))
    fun U ↦ hpt _ (hX_nn U)
  rw [WilsonTimeSymmetries4D.ymExpect4D_const_mul] at hmono
  have hrhs_eq : ((1 - θ) ^ (d * d))⁻¹ = (((k : ℝ) + ρ) / ρ) ^ (d * d) := by
    rw [h1mθ, ← inv_pow, inv_div]
  rw [hrhs_eq] at hmgf
  exact hmono.trans (mul_le_mul_of_nonneg_left hmgf
    (pow_nonneg (div_nonneg hkρ.le (Real.exp_pos 1).le) k))

/-- The second moment of the cube field, on every even cube of side at least four. -/
theorem carrier_cube_second (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {M m : ℕ} [NeZero M] (he : M = 2 * m) (hm : 2 ≤ m) {β : ℝ} (hβ : 0 < β)
    (x : Site4D (cube4 M)) :
    let t := charPlaq G R
    ymExpect4D G t β (cube4 M)
      (fun U ↦ (β * (1 - plaqCubeCellField t x U)) ^ 2) ≤ secondMoment d := by
  intro t
  have h1 : t 1 = (d : ℝ) := charPlaq_one_dim R
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have h24d : (24 * (d : ℝ)) ≠ 0 := mul_ne_zero (by norm_num) hd'.ne'
  have hs : Continuous t := continuous_charPlaq G R
  have ht (g : G) : t g ≤ (d : ℝ) := (le_abs_self _).trans (abs_charPlaq_le_dim G R g)
  let z (a : CubeFace4D) : Plaquette4D (cube4 M) := (cubeShiftSite x a.1.1, a.1.2)
  let H (a : CubeFace4D) (U : Link4D (cube4 M) → G) :=
    β * ((d : ℝ) - t (plaquetteHolonomy4D U (z a)))
  have hc (a) : Continuous (H a) := continuous_const.mul
    (continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G (z a))))
  have hb (a) : ymExpect4D G t β (cube4 M) (fun U ↦ H a U ^ 2) ≤ momentBound (d * d) 2 :=
    carrier_plaquette_moment_bound R hd (N := cube4 M) (p := z a)
      (z a).2.1.1 (Or.inl rfl) he hm hβ 2
  have h (U : Link4D (cube4 M) → G) :
      (β * (1 - plaqCubeCellField t x U)) ^ 2 ≤
        1 / (d : ℝ) ^ 2 * ((1 / 24) * ∑ a, H a U ^ 2) := by
    have heq : β * (1 - plaqCubeCellField t x U) =
        (1 / (d : ℝ)) * ∑ a, (1 / 24 : ℝ) * H a U := by
      unfold H z plaqCubeCellField
      rw [h1, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]
      push_cast
      rw [one_sub_div h24d]
      ring
    have hcv : ConvexOn ℝ (Set.Ici 0) (fun y : ℝ ↦ y ^ 2) := convexOn_pow 2
    have hx := hcv.map_sum_le (t := Finset.univ)
      (w := fun _ : CubeFace4D ↦ (1 / 24 : ℝ)) (p := fun a ↦ H a U)
      (fun _ _ ↦ by norm_num)
      (by rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D]; norm_num)
      (fun a _ ↦ mul_nonneg hβ.le (sub_nonneg.mpr (ht _)))
    simp only [smul_eq_mul] at hx
    simp only [← Finset.mul_sum] at hx
    rw [heq, mul_pow, one_div_pow, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  refine (WilsonTimeSymmetries4D.ymExpect4D_mono G hs β (cube4 M)
    ((continuous_const.mul
      (continuous_const.sub (continuous_plaqCubeCellField hs x))).pow 2)
    (continuous_const.mul (continuous_const.mul
      (continuous_finsetSum _ (fun a _ ↦ (hc a).pow 2)))) h).trans ?_
  change ymExpect4D G t β (cube4 M)
    (fun U ↦ 1 / (d : ℝ) ^ 2 * ((1 / 24) * ∑ a, H a U ^ 2)) ≤ secondMoment d
  rw [WilsonTimeSymmetries4D.ymExpect4D_const_mul, WilsonTimeSymmetries4D.ymExpect4D_const_mul,
    Peristrophe.ymExpect4D_sum hs β Finset.univ (fun a U ↦ H a U ^ 2) (fun a _ ↦ (hc a).pow 2)]
  unfold secondMoment
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (fun a _ ↦ hb a)) (show (0 : ℝ) ≤ 1 / 24 by norm_num)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]
  push_cast
  ring

end Carrier

section Faithful

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {d : ℕ} (F : FaithfulGaugeCarrier G d)

/-- The start of the energy of the centred cube field under a restricted law. -/
theorem carrier_initial_second {M m : ℕ} [NeZero M] (he : M = 2 * m) (hm : 2 ≤ m)
    {β : ℝ} (hβ : 0 < β)
    {S : Set (Link4D (cube4 M) → G)} (hS : MeasurableSet S)
    (hp : 0 < prob F.wilsonPlaq β S) :
    let t := F.wilsonPlaq
    let f := plaqCubeCellField t (N := cube4 M) 0
    β ^ 2 * energy t β S (centredSource t β S f) * prob t β S ≤ secondMoment d := by
  intro t f
  have hd : 1 ≤ d := le_trans (by norm_num) F.two_le_dim
  have hs : Continuous t := continuous_charPlaq G F.rep
  have hf : Continuous f := continuous_plaqCubeCellField hs _
  have ht := abs_wilsonPlaq_le_and_one_pos F
  have hb (U) : |f U| ≤ 1 := abs_plaqCubeCellField_le _ ht.1 ht.2 0 U
  have hx := centred_minimum hs β hS hp hf.measurable hb 1
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx (sq_nonneg _)) hp.le).trans ?_
  rw [← energy_scale hs]
  refine (energy_excision hs β hS hp
    (continuous_const.mul (hf.sub continuous_const))).trans ?_
  have e (U) : (β * (f U - 1)) ^ 2 = (β * (1 - f U)) ^ 2 := by ring
  change ymExpect4D G t β (cube4 M) (fun U ↦ (β * (f U - 1)) ^ 2) ≤ _
  rw [funext e]
  exact carrier_cube_second F.rep hd he hm hβ 0

/-- The sparse event of the annulus of radius `R` on the two-loop box of index `j`. -/
abbrev carrierTarget (M : ℕ) [NeZero M] (ε : ℝ) (j R : ℕ) :=
  sparse F ε (2 * R) (annulusCap F ε F.c_R⁻¹ j R) (box M j)

/-- The cube field at the origin of the two-loop box of index `j`. -/
abbrev carrierSource (M j : ℕ) [NeZero M] :=
  plaqCubeCellField F.wilsonPlaq (N := box M j) 0

/-- Above the crossover the sparse event has mass at least one half. -/
theorem carrier_target_mass (M : ℕ) [NeZero M] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ β : ℝ, slope F * j ≤ β → ∀ R : ℕ,
      2 * β < F.c_R⁻¹ * (R : ℝ) ^ 4 →
        1 / 2 ≤ prob F.wilsonPlaq β (carrierTarget F M ε j R) := by
  filter_upwards [weighted_escape F M hε 0,
    (grows (slope_pos F)).eventually (eventually_ge_atTop ((2 * (M : ℝ)) ^ 4))]
    with j hj he
  intro β hβ R hR
  let T := 2 * F.c_R⁻¹ * (R : ℝ) ^ 4 + (R : ℝ) ^ 4
  let S := carrierTarget F M ε j R
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hS : MeasurableSet S := sparse_meas F ε _ _
  have hx := hj β hβ (2 * R) T
  rw [zero_mul, neg_zero, Real.exp_zero, mul_one] at hx
  have hx' : Real.exp T * prob F.wilsonPlaq β Sᶜ ≤ (2 * (M : ℝ)) ^ 4 := hx
  have hh : (2 * (M : ℝ)) ^ 4 ≤ β := he.trans hβ
  have ht : (2 * (M : ℝ)) ^ 4 ≤ Real.exp T * (1 / 2) := by
    have h := Real.add_one_le_exp T
    unfold T at h ⊢
    linarith only [h, hR, hh, show (0 : ℝ) ≤ (2 * (M : ℝ)) ^ 4 by positivity,
      show (0 : ℝ) ≤ (R : ℝ) ^ 4 by positivity]
  have hl := le_of_mul_le_mul_left (hx'.trans ht) (Real.exp_pos T)
  change 1 / 2 ≤ prob F.wilsonPlaq β S
  linarith only [prob_compl hs β hS, hl]

/-- The start of the row at every radius above the crossover. -/
theorem carrier_uniform_start (M : ℕ) [NeZero M] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ β : ℝ, slope F * j ≤ β → ∀ R : ℕ,
      2 * β < F.c_R⁻¹ * (R : ℝ) ^ 4 →
        β ^ 2 * signalEnergy F.wilsonPlaq β (carrierTarget F M ε j R)
          (carrierSource F M j) 1 ≤ 2 * secondMoment d := by
  filter_upwards [carrier_target_mass F M hε, eventually_ge_atTop 1] with j hh hj
  intro β hβ R hr
  have hm : 2 ≤ 2 ^ j * dyadicConfBase M j := by
    have hd := dyadicConfBase_pos (NeZero.pos M) j
    have ht : 2 ≤ (2 : ℕ) ^ j := by
      simpa using Nat.pow_le_pow_right (show (0 : ℕ) < 2 by decide) hj
    exact ht.trans (Nat.le_mul_of_pos_right _ hd)
  have hp : 0 < β := (mul_pos (slope_pos F) (Nat.cast_pos.mpr hj)).trans_le hβ
  let S := carrierTarget F M ε j R
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hS : MeasurableSet S := sparse_meas F ε _ _
  have hprob := hh β hβ R hr
  have hinit := carrier_initial_second F (M := twoLoopTorusSide M (fun i ↦ i) j) rfl hm hp hS
    (lt_of_lt_of_le (by norm_num) hprob)
  let u := centredSource F.wilsonPlaq β S (carrierSource F M j)
  have hu : Measurable (carrierSource F M j) := (continuous_plaqCubeCellField hs 0).measurable
  have h := abs_wilsonPlaq_le_and_one_pos F
  have hb (U) : |carrierSource F M j U| ≤ 1 := abs_plaqCubeCellField_le _ h.1 h.2 0 U
  have he := energy_decreasing hs β 1 hS (centred_measurable _ _ S hu)
    (centred_bound hs β hS hu hb)
  rw [signal_factor hs, Nat.cast_one, one_pow, one_mul]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg β)).trans ?_
  have hl := mul_le_mul_of_nonneg_left hprob
    (mul_nonneg (sq_nonneg β) (energy_nonneg hs β hS u))
  have ht : β ^ 2 * energy F.wilsonPlaq β S u * (1 / 2) ≤ secondMoment d :=
    hl.trans hinit
  change β ^ 2 * energy F.wilsonPlaq β S u ≤ _
  linarith only [ht]

/-- The two-loop schedule of the carrier is at least its slope times the index plus one. -/
theorem carrier_schedule_lower {b : ℝ} (hb : 2 * faithfulOneLoopSlope F ≤ b)
    {δ : ℕ → ℝ} (hδ : ∀ i, -faithfulOneLoopSlope F ≤ δ i) (i : ℕ) :
    slope F * (i + 1 : ℝ) ≤ faithfulTwoLoopBetaSchedule F b δ i := by
  have hp : 0 < faithfulOneLoopSlope F := by
    have := F.hc_R_pos
    unfold faithfulOneLoopSlope
    positivity
  refine le_trans ?_
    (ColdReadSchedulePadRadiusAndPlaqPickupShield4D.faithfulTwoLoopBetaSchedule_linear_floor
      F hb hδ i)
  have hl : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  unfold SparseWilsonCubeCorrelators4D.slope
  linarith only [mul_le_mul_of_nonneg_left hl hp.le]

/-- The allowances along the two-loop schedule of the carrier have a bounded product. -/
theorem carrier_schedule_product (M : ℕ) [NeZero M] {b : ℝ}
    (hb : 2 * faithfulOneLoopSlope F ≤ b)
    {δ : ℕ → ℝ} (hδ : ∀ i, -faithfulOneLoopSlope F ≤ δ i)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (δuv : ℝ) {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ j n : ℕ, (2 : ℝ) ^ n * twoLoopSpacing ℓ M j ≤ δuv / 16 →
      ∏ k ∈ Finset.range n, (1 + allowance (faithfulTwoLoopBetaSchedule F b δ) A D j k)
        ≤ K := by
  obtain ⟨N, hN⟩ := dyadic_window M hℓ δuv
  refine ⟨Real.exp (4 / 3 * A + D * ((1 + (N : ℝ)) / slope F ^ 2)), Real.exp_pos _,
    fun j n hn ↦ (allowance_cost _ (slope_pos F)
      (carrier_schedule_lower F hb hδ) hA hD j n).trans (Real.exp_le_exp.mpr ?_)⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add le_rfl (Nat.cast_le.mpr (hN j n hn)))
      (sq_nonneg _)) hD)

/-- The running energy of the cube field of the carrier under its restricted law. -/
abbrev carrierRow (M : ℕ) [NeZero M] (ε : ℝ) (b : ℕ → ℝ) (j R : ℕ) :=
  running F.wilsonPlaq b j (carrierTarget F M ε j R) (carrierSource F M j)

theorem carrier_cube_bounded (M j : ℕ) [NeZero M] (U) : |carrierSource F M j U| ≤ 1 :=
  let h := abs_wilsonPlaq_le_and_one_pos F
  abs_plaqCubeCellField_le _ h.1 h.2 0 U

theorem carrier_cube_continuous (M j : ℕ) [NeZero M] : Continuous (carrierSource F M j) :=
  continuous_plaqCubeCellField (continuous_charPlaq G F.rep) 0

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
theorem carrier_target_open (M : ℕ) [NeZero M] (ε : ℝ) (j R : ℕ) :
    IsOpen (carrierTarget F M ε j R) := sparse_open F ε _ _ _

/-- Bounded products of one-step factors and bounded sums of losses are the same statement,
on any collection of admissible triples (schedule index, radius, number of doublings). -/
theorem carrier_cumulative_criterion (M : ℕ) [NeZero M] (ε : ℝ) {b : ℕ → ℝ}
    (hl : ∀ i, 0 < b i) (W : ℕ → ℕ → ℕ → Prop) :
    (∃ (K : ℝ) (η : ℕ → ℕ → ℕ → ℝ), ∀ j R n : ℕ, W j R n →
      (∏ k ∈ Finset.range n, (1 + η j R k)) ≤ K ∧
      ∀ k < n, 0 ≤ η j R k ∧
        carrierRow F M ε b j R (k + 1) ≤ (1 + η j R k) * carrierRow F M ε b j R k) ↔
    ∃ L : ℝ, ∀ j R n : ℕ, W j R n →
      ∑ k ∈ Finset.range n, loss (carrierRow F M ε b j R) k ≤ L := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hu (j R : ℕ) : ∀ k, 0 ≤ carrierRow F M ε b j R k :=
    running_nonneg hs b j (carrier_target_open F M ε j R).measurableSet _
  have hz (j R : ℕ) :
      ∀ k, carrierRow F M ε b j R k = 0 → carrierRow F M ε b j R (k + 1) = 0 :=
    running_zero hs hl j (carrier_target_open F M ε j R).measurableSet
      (carrier_cube_continuous F M j).measurable (carrier_cube_bounded F M j)
  constructor
  · rintro ⟨K, η, h⟩
    refine ⟨K - 1, fun j R n hW ↦ ?_⟩
    obtain ⟨h₀, h₁⟩ := h j R n hW
    have ht := (sum_loss_le (hu j R) (hz j R) n _ h₁).trans h₀
    linarith only [ht]
  · rintro ⟨L, h⟩
    refine ⟨Real.exp L, fun j R ↦ loss (carrierRow F M ε b j R), fun j R n hW ↦
      ⟨(product_loss_le _ n).trans (Real.exp_le_exp.mpr (h j R n hW)), fun k _ ↦ ?_⟩⟩
    exact (least_loss (hu j R) (hz j R) k _).mp le_rfl

/-- The row from the sum of its losses. -/
theorem carrier_run_estimate (M : ℕ) [NeZero M] {ε : ℝ} (hε : 0 < ε)
    {b : ℕ → ℝ} (hl : ∀ i, 0 < b i) :
    ∀ᶠ j : ℕ in atTop, slope F * j ≤ b j → ∀ R : ℕ,
      2 * b j < F.c_R⁻¹ * (R : ℝ) ^ 4 → ∀ n : ℕ,
        carrierRow F M ε b j R n ≤
          Real.exp (∑ k ∈ Finset.range n, loss (carrierRow F M ε b j R) k) *
            (2 * secondMoment d) := by
  filter_upwards [carrier_uniform_start F M hε] with j hj
  intro hj' R hR n
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have h₀ : carrierRow F M ε b j R 0 ≤ 2 * secondMoment d := by
    simpa only [carrierRow, running, Nat.sub_zero, pow_zero] using hj _ hj' R hR
  exact (paid hs hl j (carrier_target_open F M ε j R).measurableSet
    (carrier_cube_continuous F M j).measurable
    (carrier_cube_bounded F M j) n).trans (mul_le_mul_of_nonneg_left h₀ (Real.exp_pos _).le)

/-- The second moment of every marked annulus of the carrier from the sum of the losses of its
row.  The two powers of the running coupling remain on the left, and the sparse event stays
fixed at `R` throughout. -/
theorem carrier_marked_estimate (M : ℕ) [NeZero M] {ε : ℝ} (hε : 0 < ε)
    {b₀ : ℝ} (hb : 2 * faithfulOneLoopSlope F ≤ b₀)
    {δ : ℕ → ℝ} (hδ : ∀ i, -faithfulOneLoopSlope F ≤ δ i) :
    let b := faithfulTwoLoopBetaSchedule F b₀ δ
    ∀ᶠ j : ℕ in atTop, ∀ R : ℕ, 1 ≤ R → 2 * b j < F.c_R⁻¹ * (R : ℝ) ^ 4 →
      ∀ n : ℕ, 2 ^ n ≤ R → R ≤ 2 * 2 ^ n →
      ∀ D : Set (Link4D (box M j) → G), MeasurableSet D →
        let S := carrierTarget F M ε j R
        b (j - n) ^ 2 * restrictMean (ymExpect4D G F.wilsonPlaq (b j) (box M j))
          S (D.indicator fun U ↦ ((R : ℝ) ^ 4 * |NormalizedSparseWilsonAnnulus4D.retained
            F.wilsonPlaq (b j) R S (carrierSource F M j) U|) ^ 2) ≤
        256 * (Real.exp (∑ k ∈ Finset.range n, loss (carrierRow F M ε b j R) k) *
          (2 * secondMoment d)) := by
  intro b
  have hl (i) : 0 < b i :=
    (mul_pos (slope_pos F) (by positivity : 0 < (i : ℝ) + 1)).trans_le
      (carrier_schedule_lower F hb hδ i)
  filter_upwards [carrier_run_estimate F M hε hl] with j hj
  intro R hR hR' n hn hn' D hD S
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hS := carrier_target_open F M ε j R
  have hf := carrier_cube_continuous F M j
  have h := carrier_cube_bounded F M j
  have hx := (marked_second hs (b j) hR hS hD hf h).trans
    (radial_interpolation hs (b j) hS.measurableSet hf.measurable h hn hn')
  refine (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (hj (schedule_floor F hb hδ j) R hR' n) (by norm_num)

/-- One exponentially small cost for the whole sequence of unnormalized second moments of the
carrier, with no factor equal to the number of shells. -/
theorem carrier_excision_sum (M : ℕ) [NeZero M] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ β : ℝ, slope F * j ≤ β → ∀ R : ℕ,
      2 * β < F.c_R⁻¹ * (R : ℝ) ^ 4 → ∀ n : ℕ, 2 ^ n ≤ R →
      let S := carrierTarget F M ε j R
      let s := F.wilsonPlaq
      let f := carrierSource F M j
      ∑ k ∈ Finset.range (n + 1), |signalEnergy s β Set.univ f (2 ^ k) -
          prob s β S * signalEnergy s β S f (2 ^ k)| ≤
        32 * (2 * (M : ℝ)) ^ 4 * Real.exp (-(4 * β)) := by
  filter_upwards [carrier_target_mass F M hε, weighted_escape F M hε 0] with j hj he
  intro β hβ R hR n hn S s f
  have hs : Continuous s := continuous_charPlaq G F.rep
  have hS : IsOpen S := carrier_target_open F M ε j R
  have hp : 0 < prob s β S := lt_of_lt_of_le (by norm_num) (hj β hβ R hR)
  have hq : 0 ≤ prob s β Sᶜ := div_nonneg (integral_nonneg fun U ↦
    mul_nonneg (wilsonBoltzmann4D_pos _ _ U).le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
    (wilsonPartition4D_pos G hs β _).le
  have he' := he β hβ (2 * R) (2 * F.c_R⁻¹ * (R : ℝ) ^ 4 + (R : ℝ) ^ 4)
  rw [zero_mul, neg_zero, Real.exp_zero, mul_one] at he'
  have hh : Real.exp (4 * β + (R : ℝ) ^ 4) * prob s β Sᶜ ≤ (2 * (M : ℝ)) ^ 4 :=
    (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (show 4 * β + (R : ℝ) ^ 4 ≤
        2 * F.c_R⁻¹ * (R : ℝ) ^ 4 + (R : ℝ) ^ 4 by linarith only [hR])) hq).trans he'
  refine (Finset.sum_le_sum (s := Finset.range (n + 1)) fun k _ ↦ signal_excision hs β
    (2 ^ k) hS hp (carrier_cube_continuous F M j) (carrier_cube_bounded F M j)).trans ?_
  rw [← Finset.sum_mul]
  push_cast
  have hnk : (2 : ℝ) ^ n ≤ R := by exact_mod_cast hn
  have ht := (geometric_volume n).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hnk 8) (by norm_num))
  refine (mul_le_mul_of_nonneg_right ht (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
    hq)).trans ?_
  exact le_trans (le_of_eq (by ring)) (radius_cost hq hh)

end Faithful

end
end Aperanton.PlaquetteMomentsAndTheShellEnergyRunForEveryFaithfulCarrier4D
