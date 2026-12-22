/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OrdersOfTheShellSignalFromTheRowAndATransportInTheUnitsOfTheRow4D

/-!
# The transport in the units of the row: the orders one and two, and the orders at one radius

Namespace `Aperanton.TransportInTheUnitsOfTheRowFromTheOrdersAtOneRadiusAndAFloor4D`.

Root 1963 states `weightedOrderTransport`: for dyadic `q ≤ r` and dyadic `p` with
`c p q⁴ ≤ r⁴`, `w(r)^p · E_S |P_r (shellSignal q)|^p ≤ (K · w(q) √(signalEnergy q))^p`.
By `nested_signal` of root 1608 the projection at `r` of the shell signal of `q ≤ r` is
`(q / r)⁴` times the shell signal of `r`: the transport names two radii and holds one random
variable, the shell signal of the outer radius. This module holds what follows from that.

* `projected_orders`: `E_S |P_r (shellSignal q)|^p = (q⁴ / r⁴)^p · E_S |shellSignal r|^p`.
* `restricted_abs_le_sqrt`: under the restricted law, `E_S |g| ≤ √(E_S |g|²)`.
* `weighted_transport_at_order_two`, `weighted_transport_at_order_one`: at the dyadic orders
  `p = 2` and `p = 1` the inequality of `weightedOrderTransport` holds with `K = 1` for every
  compact group, every continuous plaquette function, every measurable event, every source
  bounded by one and every pair of radii `q ≤ r`, when `0 ≤ w(r) ≤ w(q)`.
* `ordersInUnit s β r S f u c A`: for dyadic `p` with `c p ≤ r⁴`,
  `u^p · E_S |shellSignal r|^p ≤ (A p)^p`: the orders of the shell signal at the one radius
  `r`, in the unit `u`.
* `rowFloor s β r S f w ℓ`: `ℓ ≤ w(q) √(signalEnergy q)` at the dyadic radii `q ≤ r`.
* `absoluteOrderTransport_of_ordersInUnit`: the orders at the one radius in a unit `u > 0`
  give `absoluteOrderTransport` of root 1963 with the constant `A / (c u)`.
* `weightedOrderTransport_of_ordersInUnit_and_floor`: THE TRANSPORT. FROM the orders at the
  one radius `r` in the unit `w(r)` and a floor `ℓ > 0` of the row, `weightedOrderTransport`
  holds with `K = A / (c ℓ)`.
* `orders_below_of_absolute_transport`, `ordersInUnit_of_weighted`: the converse. At a dyadic
  radius, `absoluteOrderTransport` with `A` gives `E_S |shellSignal r|^p ≤ (16 c A p)^p` at the
  dyadic `p` with `c p ≤ r⁴`; the second orders in units at most `C₂` and
  `weightedOrderTransport` with `K` give `ordersInUnit` with the constant `16 c K √C₂`.
* `su2_weightedOrderTransport_of_ordersInUnit_and_floor`: for the fundamental carrier of
  SU(2), the sparse event and the cube field: the transport in the units of the row of root
  1693, FROM the orders at the inner radius `2 ^ n` in the unit `b (j − n)` and the row at
  least `ℓ²` at the rungs `k ≤ n`.
* `su2_largeOrders_of_ordersInUnit`, `su2_spanning_estimate_of_ordersInUnit`: THE FIELD.
  `largeOrders` of root 1607 and the spanning annulus estimate along a faithful two-loop
  schedule, FROM the orders at the inner radius in the unit of the row alone.

At the orders above two, `ordersInUnit` and `rowFloor` are hypotheses on the restricted Wilson
law.
-/

set_option autoImplicit false

namespace Aperanton.TransportInTheUnitsOfTheRowFromTheOrdersAtOneRadiusAndAFloor4D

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
open Aperanton.SpanningAnnulusEstimateFromFiniteRestrictedOrders4D
open Aperanton.CarrierSmallBallRate4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.RestrictedWilsonShellEnergyAndTheRunningCoupling4D
open Aperanton.OrdersOfTheShellSignalFromSecondOrdersAndATransport4D

open Aperanton.OrdersOfTheShellSignalFromTheRowAndATransportInTheUnitsOfTheRow4D

noncomputable section

section General

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {M : ℕ} [NeZero M] {s : G → ℝ}

local notation "Ω" => (Link4D (cube4 M) → G)

/-- **The orders of the projection at `r` of the shell signal of `q ≤ r`.** The projection is
    `(q / r)⁴` times the shell signal of `r`, so its `p`-th order under the restricted law is
    `(q⁴ / r⁴)^p` times the `p`-th order of the shell signal of `r`. -/
theorem projected_orders (hs : Continuous s) (β : ℝ) {q r : ℕ} (hqr : q ≤ r) (hr : 0 < r)
    {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∀ U, |f U| ≤ 1) (p : ℕ) :
    restrictMean (ymExpect4D G s β (cube4 M)) S
        (fun U ↦ |restrictedProjection s β r S (shellSignal s β q S f) U| ^ p) =
      ((q : ℝ) ^ 4 / (r : ℝ) ^ 4) ^ p *
        restrictMean (ymExpect4D G s β (cube4 M)) S
          (fun U ↦ |shellSignal s β r S f U| ^ p) := by
  have hr4 : (0 : ℝ) < (r : ℝ) ^ 4 := pow_pos (Nat.cast_pos.mpr hr) 4
  have hq4 : (0 : ℝ) ≤ (q : ℝ) ^ 4 / (r : ℝ) ^ 4 := div_nonneg (by positivity) hr4.le
  have hpt (U : Ω) : restrictedProjection s β r S (shellSignal s β q S f) U =
      (q : ℝ) ^ 4 / (r : ℝ) ^ 4 * shellSignal s β r S f U := by
    have h := nested_signal hs β hqr hS hf hb U
    rw [div_mul_eq_mul_div, eq_div_iff hr4.ne', h]
    ring
  have hfun : (fun U ↦ |restrictedProjection s β r S (shellSignal s β q S f) U| ^ p) =
      fun U ↦ ((q : ℝ) ^ 4 / (r : ℝ) ^ 4 * |shellSignal s β r S f U|) ^ p := by
    funext U
    rw [hpt U, abs_mul, abs_of_nonneg hq4]
  rw [hfun]
  have h := marked_power_scale hs β S Set.univ (shellSignal s β r S f)
    ((q : ℝ) ^ 4 / (r : ℝ) ^ 4) p
  simpa only [Set.indicator_univ] using h

/-- **Under the restricted law the first order is at most the root of the second.** -/
theorem restricted_abs_le_sqrt (hs : Continuous s) (β : ℝ) {S : Set Ω} (hS : MeasurableSet S)
    {g : Ω → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ U, |g U| ≤ B) :
    restrictMean (ymExpect4D G s β (cube4 M)) S (fun U ↦ |g U|) ≤
      Real.sqrt (restrictMean (ymExpect4D G s β (cube4 M)) S (fun U ↦ |g U| ^ 2)) := by
  obtain ⟨hρi, hρ0, hρ1⟩ := marked_integrable hs β hS (MeasurableSet.univ (α := Ω))
  have h1 : Integrable (fun U ↦ markedDensity s β S Set.univ U * |g U|)
      (linkHaar4D G (cube4 M)) :=
    marked_product_integrable hs β hS MeasurableSet.univ hg.abs (B := B)
      (fun U ↦ by rw [abs_abs]; exact hB U)
  have h2 : Integrable (fun U ↦ markedDensity s β S Set.univ U * |g U| ^ 2)
      (linkHaar4D G (cube4 M)) :=
    marked_product_integrable hs β hS MeasurableSet.univ (hg.abs.pow_const 2) (B := B ^ 2)
      (fun U ↦ by
        rw [abs_pow, abs_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB U) 2)
  have e1 : (∫ U, markedDensity s β S Set.univ U * |g U| ∂linkHaar4D G (cube4 M)) =
      restrictMean (ymExpect4D G s β (cube4 M)) S (fun U ↦ |g U|) := integral_mean hs β S _
  have e2 : (∫ U, markedDensity s β S Set.univ U * |g U| ^ 2 ∂linkHaar4D G (cube4 M)) =
      restrictMean (ymExpect4D G s β (cube4 M)) S (fun U ↦ |g U| ^ 2) :=
    integral_mean hs β S _
  have key (a : ℝ) : 2 * a * restrictMean (ymExpect4D G s β (cube4 M)) S (fun U ↦ |g U|) ≤
      a ^ 2 + restrictMean (ymExpect4D G s β (cube4 M)) S (fun U ↦ |g U| ^ 2) := by
    have h3 : Integrable (fun U ↦ a ^ 2 * markedDensity s β S Set.univ U +
        markedDensity s β S Set.univ U * |g U| ^ 2) (linkHaar4D G (cube4 M)) :=
      (hρi.const_mul (a ^ 2)).add h2
    have hpt (U : Ω) : 2 * a * (markedDensity s β S Set.univ U * |g U|) ≤
        a ^ 2 * markedDensity s β S Set.univ U +
          markedDensity s β S Set.univ U * |g U| ^ 2 := by
      nlinarith [mul_nonneg (hρ0 U) (sq_nonneg (a - |g U|))]
    have hi : (∫ U, 2 * a * (markedDensity s β S Set.univ U * |g U|)
          ∂linkHaar4D G (cube4 M)) ≤
        ∫ U, (a ^ 2 * markedDensity s β S Set.univ U +
          markedDensity s β S Set.univ U * |g U| ^ 2) ∂linkHaar4D G (cube4 M) :=
      integral_mono (h1.const_mul (2 * a)) h3 hpt
    rw [integral_const_mul, integral_add (hρi.const_mul (a ^ 2)) h2, integral_const_mul,
      e1, e2] at hi
    have hle : a ^ 2 * (∫ U, markedDensity s β S Set.univ U ∂linkHaar4D G (cube4 M)) ≤
        a ^ 2 := mul_le_of_le_one_right (sq_nonneg a) hρ1
    linarith
  generalize restrictMean (ymExpect4D G s β (cube4 M)) S (fun U ↦ |g U|) = E₁ at key ⊢
  generalize restrictMean (ymExpect4D G s β (cube4 M)) S (fun U ↦ |g U| ^ 2) = E₂ at key ⊢
  rcases le_or_gt E₁ 0 with h0 | hpos
  · exact h0.trans (Real.sqrt_nonneg _)
  · have hk := key E₁
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith

/-- **AT THE ORDER TWO THE TRANSPORT IN UNITS HOLDS FOR EVERY LAW, WITH `K = 1`.** For every
    pair of radii and units with `0 ≤ w(r) ≤ w(q)`. -/
theorem weighted_transport_at_order_two (hs : Continuous s) (β : ℝ) (r q : ℕ)
    {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∀ U, |f U| ≤ 1) {w : ℕ → ℝ} (hw0 : 0 ≤ w r) (hwm : w r ≤ w q) :
    w r ^ 2 * restrictMean (ymExpect4D G s β (cube4 M)) S
        (fun U ↦ |restrictedProjection s β r S (shellSignal s β q S f) U| ^ 2) ≤
      (1 * (w q * Real.sqrt (signalEnergy s β S f q))) ^ 2 := by
  have h := transport_at_order_two hs β r q hS hf hb
  have hsq : 0 ≤ Real.sqrt (signalEnergy s β S f q) := Real.sqrt_nonneg _
  calc w r ^ 2 * restrictMean (ymExpect4D G s β (cube4 M)) S
          (fun U ↦ |restrictedProjection s β r S (shellSignal s β q S f) U| ^ 2)
      ≤ w r ^ 2 * (1 * Real.sqrt (signalEnergy s β S f q)) ^ 2 :=
        mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = (w r * Real.sqrt (signalEnergy s β S f q)) ^ 2 := by ring
    _ ≤ (w q * Real.sqrt (signalEnergy s β S f q)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hw0 hsq) (mul_le_mul_of_nonneg_right hwm hsq) 2
    _ = (1 * (w q * Real.sqrt (signalEnergy s β S f q))) ^ 2 := by rw [one_mul]

/-- **AT THE ORDER ONE THE TRANSPORT IN UNITS HOLDS FOR EVERY LAW, WITH `K = 1`.** For radii
    `q ≤ r`, `0 < r`, and units with `0 ≤ w(r) ≤ w(q)`. -/
theorem weighted_transport_at_order_one (hs : Continuous s) (β : ℝ) {r q : ℕ} (hqr : q ≤ r)
    (hr : 0 < r) {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∀ U, |f U| ≤ 1) {w : ℕ → ℝ} (hw0 : 0 ≤ w r) (hwm : w r ≤ w q) :
    w r ^ 1 * restrictMean (ymExpect4D G s β (cube4 M)) S
        (fun U ↦ |restrictedProjection s β r S (shellSignal s β q S f) U| ^ 1) ≤
      (1 * (w q * Real.sqrt (signalEnergy s β S f q))) ^ 1 := by
  have hr4 : (0 : ℝ) < (r : ℝ) ^ 4 := pow_pos (Nat.cast_pos.mpr hr) 4
  have hρ : (0 : ℝ) ≤ (q : ℝ) ^ 4 / (r : ℝ) ^ 4 := div_nonneg (by positivity) hr4.le
  have hsq : 0 ≤ Real.sqrt (signalEnergy s β S f q) := Real.sqrt_nonneg _
  have h0 : 0 ≤ signalEnergy s β S f q := energy_nonneg hs β hS _
  have h1 := projected_orders hs β hqr hr hS hf hb 1
  have h2 := projected_orders hs β hqr hr hS hf hb 2
  have hT := transport_at_order_two hs β r q hS hf hb
  have hcs := restricted_abs_le_sqrt hs β hS (signal_measurable hs β r hS hf)
    (signal_bound hs β r hS hf hb)
  have hfun1 : (fun U ↦ |shellSignal s β r S f U| ^ 1) =
      fun U ↦ |shellSignal s β r S f U| := by
    funext U
    rw [pow_one]
  rw [hfun1] at h1
  rw [h2, one_mul, Real.sq_sqrt h0] at hT
  rw [h1]
  generalize restrictMean (ymExpect4D G s β (cube4 M)) S
    (fun U ↦ |shellSignal s β r S f U|) = E₁ at hcs ⊢
  generalize restrictMean (ymExpect4D G s β (cube4 M)) S
    (fun U ↦ |shellSignal s β r S f U| ^ 2) = E₂ at hcs hT
  have hmain : (q : ℝ) ^ 4 / (r : ℝ) ^ 4 * E₁ ≤ Real.sqrt (signalEnergy s β S f q) := by
    calc (q : ℝ) ^ 4 / (r : ℝ) ^ 4 * E₁
        ≤ (q : ℝ) ^ 4 / (r : ℝ) ^ 4 * Real.sqrt E₂ := mul_le_mul_of_nonneg_left hcs hρ
      _ = Real.sqrt (((q : ℝ) ^ 4 / (r : ℝ) ^ 4) ^ 2 * E₂) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hρ]
      _ ≤ Real.sqrt (signalEnergy s β S f q) := Real.sqrt_le_sqrt hT
  simp only [pow_one, one_mul]
  calc w r * ((q : ℝ) ^ 4 / (r : ℝ) ^ 4 * E₁)
      ≤ w r * Real.sqrt (signalEnergy s β S f q) := mul_le_mul_of_nonneg_left hmain hw0
    _ ≤ w q * Real.sqrt (signalEnergy s β S f q) := mul_le_mul_of_nonneg_right hwm hsq

/-- **The orders of the shell signal at one radius, in a unit.** For dyadic `p` with
    `c p ≤ r⁴`: `u^p · E_S |shellSignal r|^p ≤ (A p)^p`. -/
def ordersInUnit (s : G → ℝ) (β : ℝ) (r : ℕ) (S : Set Ω) (f : Ω → ℝ) (u c A : ℝ) : Prop :=
  ∀ p : ℕ, (∃ k : ℕ, p = 2 ^ k) → c * p ≤ (r : ℝ) ^ 4 →
    u ^ p * restrictMean (ymExpect4D G s β (cube4 M)) S
      (fun U ↦ |shellSignal s β r S f U| ^ p) ≤ (A * p) ^ p

/-- **A floor of the row.** With the unit `w q` at the radius `q`:
    `ℓ ≤ w(q) √(signalEnergy q)` at the dyadic radii up to `r`. -/
def rowFloor (s : G → ℝ) (β : ℝ) (r : ℕ) (S : Set Ω) (f : Ω → ℝ) (w : ℕ → ℝ) (ℓ : ℝ) :
    Prop :=
  ∀ q : ℕ, (∃ k : ℕ, q = 2 ^ k) → q ≤ r → ℓ ≤ w q * Real.sqrt (signalEnergy s β S f q)

/-- **The orders at one radius in a unit give the transport with a constant.** With `u > 0`,
    `c > 0`, `A ≥ 0`: `absoluteOrderTransport` of root 1963 holds with the constant
    `A / (c u)`. -/
theorem absoluteOrderTransport_of_ordersInUnit (hs : Continuous s) (β : ℝ) {r : ℕ}
    {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∀ U, |f U| ≤ 1) {u c A : ℝ} (hu : 0 < u) (hc : 0 < c) (hA : 0 ≤ A)
    (hU : ordersInUnit s β r S f u c A) :
    absoluteOrderTransport s β r S f c (A / (c * u)) := by
  rintro q ⟨k, rfl⟩ hqr p hp hcp
  have hq1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hr : 0 < r := lt_of_lt_of_le (by positivity : 0 < 2 ^ k) hqr
  have hqR : (1 : ℝ) ≤ (((2 ^ k : ℕ) : ℝ)) ^ 4 := one_le_pow₀ (by exact_mod_cast hq1)
  have hr4 : (0 : ℝ) < (r : ℝ) ^ 4 := pow_pos (Nat.cast_pos.mpr hr) 4
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hcp' : c * p ≤ (r : ℝ) ^ 4 :=
    (le_mul_of_one_le_right (mul_nonneg hc.le hp0) hqR).trans hcp
  have hUp := hU p hp hcp'
  have hup : 0 < u ^ p := pow_pos hu p
  have hEle : restrictMean (ymExpect4D G s β (cube4 M)) S
      (fun U ↦ |shellSignal s β r S f U| ^ p) ≤ (A * p / u) ^ p := by
    rw [div_pow, le_div_iff₀ hup]
    exact (mul_comm _ _).trans_le hUp
  have hρ : (0 : ℝ) ≤ (((2 ^ k : ℕ) : ℝ)) ^ 4 / (r : ℝ) ^ 4 :=
    div_nonneg (by positivity) hr4.le
  rw [projected_orders hs β hqr hr hS hf hb p]
  calc ((((2 ^ k : ℕ) : ℝ)) ^ 4 / (r : ℝ) ^ 4) ^ p *
        restrictMean (ymExpect4D G s β (cube4 M)) S (fun U ↦ |shellSignal s β r S f U| ^ p)
      ≤ ((((2 ^ k : ℕ) : ℝ)) ^ 4 / (r : ℝ) ^ 4) ^ p * (A * p / u) ^ p :=
        mul_le_mul_of_nonneg_left hEle (pow_nonneg hρ p)
    _ = ((((2 ^ k : ℕ) : ℝ)) ^ 4 / (r : ℝ) ^ 4 * (A * p / u)) ^ p := (mul_pow _ _ _).symm
    _ ≤ (A / (c * u)) ^ p := by
        refine pow_le_pow_left₀
          (mul_nonneg hρ (div_nonneg (mul_nonneg hA hp0) hu.le)) ?_ p
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hr4 hu) (mul_pos hc hu)]
        calc (((2 ^ k : ℕ) : ℝ)) ^ 4 * (A * p) * (c * u)
            = A * u * (c * p * (((2 ^ k : ℕ) : ℝ)) ^ 4) := by ring
          _ ≤ A * u * (r : ℝ) ^ 4 := mul_le_mul_of_nonneg_left hcp (mul_nonneg hA hu.le)
          _ = A * ((r : ℝ) ^ 4 * u) := by ring

/-- **THE TRANSPORT IN UNITS FROM THE ORDERS AT ONE RADIUS AND A FLOOR OF THE ROW.** With
    `w(r) > 0`, `c > 0`, `A ≥ 0`, `ℓ > 0`: FROM the orders of the shell signal at the one
    radius `r` in the unit `w(r)` and the floor `ℓ` of the row at the dyadic radii up to `r`,
    `weightedOrderTransport` of root 1963 holds with `K = A / (c ℓ)`. -/
theorem weightedOrderTransport_of_ordersInUnit_and_floor (hs : Continuous s) (β : ℝ) {r : ℕ}
    {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∀ U, |f U| ≤ 1) {w : ℕ → ℝ} {c A ℓ : ℝ} (hwr : 0 < w r) (hc : 0 < c)
    (hA : 0 ≤ A) (hℓ : 0 < ℓ)
    (hU : ordersInUnit s β r S f (w r) c A) (hF : rowFloor s β r S f w ℓ) :
    weightedOrderTransport s β r S f w c (A / (c * ℓ)) := by
  intro q hq hqr p hp hcp
  have habs := absoluteOrderTransport_of_ordersInUnit hs β hS hf hb hwr hc hA hU
    q hq hqr p hp hcp
  have hfl := hF q hq hqr
  have hK : 0 ≤ A / (c * ℓ) := div_nonneg hA (mul_pos hc hℓ).le
  calc w r ^ p * restrictMean (ymExpect4D G s β (cube4 M)) S
          (fun U ↦ |restrictedProjection s β r S (shellSignal s β q S f) U| ^ p)
      ≤ w r ^ p * (A / (c * w r)) ^ p :=
        mul_le_mul_of_nonneg_left habs (pow_pos hwr p).le
    _ = (w r * (A / (c * w r))) ^ p := (mul_pow _ _ _).symm
    _ = (A / c) ^ p := by
        rw [← mul_div_assoc, mul_comm (w r) A, mul_div_mul_right _ _ hwr.ne']
    _ ≤ (A / (c * ℓ) * (w q * Real.sqrt (signalEnergy s β S f q))) ^ p := by
        refine pow_le_pow_left₀ (div_nonneg hA hc.le) ?_ p
        calc A / c = A / (c * ℓ) * ℓ := by
              rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hℓ.ne']
          _ ≤ A / (c * ℓ) * (w q * Real.sqrt (signalEnergy s β S f q)) :=
              mul_le_mul_of_nonneg_left hfl hK

/-- **The orders below `r⁴ / c` from the transport with a constant.** At the dyadic radius
    `2 ^ a`, with `c ≥ 1` and `A ≥ 0`: for dyadic `p` with `c p ≤ r⁴`,
    `E_S |shellSignal r|^p ≤ (16 c A p)^p`. -/
theorem orders_below_of_absolute_transport (hs : Continuous s) (β : ℝ) (a : ℕ)
    {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∀ U, |f U| ≤ 1) {c A : ℝ} (hc : 1 ≤ c) (hA : 0 ≤ A)
    (hT : absoluteOrderTransport s β (2 ^ a) S f c A)
    (p : ℕ) (hp : ∃ k : ℕ, p = 2 ^ k) (hcase : c * p ≤ (((2 ^ a : ℕ) : ℝ)) ^ 4) :
    restrictMean (ymExpect4D G s β (cube4 M)) S
        (fun U ↦ |shellSignal s β (2 ^ a) S f U| ^ p) ≤ (16 * c * A * p) ^ p := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
    obtain ⟨k, rfl⟩ := hp
    exact_mod_cast Nat.one_le_two_pow
  have hcp : (1 : ℝ) ≤ c * p := by nlinarith
  have hpow : (((2 ^ a : ℕ) : ℝ)) ^ 4 = (16 : ℝ) ^ a := by
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hex : ∃ e : ℕ, c * p ≤ (16 : ℝ) ^ e := ⟨a, hpow ▸ hcase⟩
  classical
  have he : c * p ≤ (16 : ℝ) ^ Nat.find hex := Nat.find_spec hex
  have hea : Nat.find hex ≤ a := Nat.find_min' hex (hpow ▸ hcase)
  have hmin : (16 : ℝ) ^ Nat.find hex ≤ 16 * (c * p) := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, pow_zero]
      linarith
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have hlt : (16 : ℝ) ^ m < c * p := not_le.mp (Nat.find_min hex (by omega))
      rw [hm, pow_succ]
      linarith
  generalize Nat.find hex = e at he hea hmin
  have hqr : 2 ^ (a - e) * 2 ^ e = 2 ^ a := by
    rw [← pow_add, Nat.sub_add_cancel hea]
  have hq_le : 2 ^ (a - e) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le a e)
  have hqpos : (0 : ℝ) < (((2 ^ (a - e) : ℕ) : ℝ)) ^ 4 := by positivity
  have hq4 : (((2 ^ a : ℕ) : ℝ)) ^ 4 = (16 : ℝ) ^ e * (((2 ^ (a - e) : ℕ) : ℝ)) ^ 4 := by
    have h1 : ((2 ^ a : ℕ) : ℝ) = ((2 ^ (a - e) : ℕ) : ℝ) * (2 : ℝ) ^ e := by
      exact_mod_cast hqr.symm
    rw [h1, mul_pow, ← pow_mul, mul_comm e 4, pow_mul]
    norm_num
    ring
  have hTq := hT (2 ^ (a - e)) ⟨a - e, rfl⟩ hq_le p hp (by
    rw [hq4]
    exact mul_le_mul_of_nonneg_right he hqpos.le)
  have hns (U : Ω) : shellSignal s β (2 ^ a) S f U =
      (16 : ℝ) ^ e *
        restrictedProjection s β (2 ^ a) S (shellSignal s β (2 ^ (a - e)) S f) U := by
    have h := nested_signal hs β hq_le hS hf hb U
    rw [hq4] at h
    have h' : (((2 ^ (a - e) : ℕ) : ℝ)) ^ 4 * shellSignal s β (2 ^ a) S f U =
        (((2 ^ (a - e) : ℕ) : ℝ)) ^ 4 * ((16 : ℝ) ^ e *
          restrictedProjection s β (2 ^ a) S (shellSignal s β (2 ^ (a - e)) S f) U) := by
      rw [h]
      ring
    exact mul_left_cancel₀ hqpos.ne' h'
  have hfun : (fun U ↦ |shellSignal s β (2 ^ a) S f U| ^ p) =
      fun U ↦ ((16 : ℝ) ^ e *
        |restrictedProjection s β (2 ^ a) S (shellSignal s β (2 ^ (a - e)) S f) U|) ^ p := by
    funext U
    rw [hns U, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 16 ^ e)]
  have hsc : restrictMean (ymExpect4D G s β (cube4 M)) S (fun U ↦ ((16 : ℝ) ^ e *
        |restrictedProjection s β (2 ^ a) S (shellSignal s β (2 ^ (a - e)) S f) U|) ^ p) =
      ((16 : ℝ) ^ e) ^ p * restrictMean (ymExpect4D G s β (cube4 M)) S (fun U ↦
        |restrictedProjection s β (2 ^ a) S (shellSignal s β (2 ^ (a - e)) S f) U| ^ p) := by
    have h := marked_power_scale hs β S Set.univ
      (restrictedProjection s β (2 ^ a) S (shellSignal s β (2 ^ (a - e)) S f))
      ((16 : ℝ) ^ e) p
    simpa only [Set.indicator_univ] using h
  have h16 : (0 : ℝ) ≤ (16 : ℝ) ^ e := by positivity
  rw [hfun, hsc]
  calc ((16 : ℝ) ^ e) ^ p * restrictMean (ymExpect4D G s β (cube4 M)) S (fun U ↦
          |restrictedProjection s β (2 ^ a) S (shellSignal s β (2 ^ (a - e)) S f) U| ^ p)
      ≤ ((16 : ℝ) ^ e) ^ p * A ^ p := mul_le_mul_of_nonneg_left hTq (pow_nonneg h16 p)
    _ = ((16 : ℝ) ^ e * A) ^ p := (mul_pow _ _ _).symm
    _ ≤ (16 * c * A * p) ^ p := by
        refine pow_le_pow_left₀ (mul_nonneg h16 hA) ?_ p
        calc (16 : ℝ) ^ e * A ≤ 16 * (c * p) * A := mul_le_mul_of_nonneg_right hmin hA
          _ = 16 * c * A * p := by ring

/-- **The converse: the orders at one radius in the unit `w(r)` from the two statements in
    units.** At the dyadic radius `r = 2 ^ a`, with `c ≥ 1`, `K ≥ 0`, `w(r) > 0`, `w ≥ 0`:
    FROM the second orders in units at most `C₂` and `weightedOrderTransport` with `K`,
    `ordersInUnit` holds with the constant `16 c K √C₂`. -/
theorem ordersInUnit_of_weighted (hs : Continuous s) (β : ℝ) (a : ℕ)
    {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∀ U, |f U| ≤ 1) {w : ℕ → ℝ} {c K C₂ : ℝ} (hc : 1 ≤ c) (hK : 0 ≤ K)
    (hwr : 0 < w (2 ^ a)) (hw : ∀ q, 0 ≤ w q)
    (h2 : weightedSecondOrders s β (2 ^ a) S f w C₂)
    (hT : weightedOrderTransport s β (2 ^ a) S f w c K) :
    ordersInUnit s β (2 ^ a) S f (w (2 ^ a)) c (16 * c * K * Real.sqrt C₂) := by
  intro p hp hcase
  have hnum : 0 ≤ K * Real.sqrt C₂ := mul_nonneg hK (Real.sqrt_nonneg _)
  have habs := absolute_of_weighted hwr hw hK h2 hT
  have h := orders_below_of_absolute_transport hs β a hS hf hb hc
    (div_nonneg hnum hwr.le) habs p hp hcase
  calc w (2 ^ a) ^ p * restrictMean (ymExpect4D G s β (cube4 M)) S
          (fun U ↦ |shellSignal s β (2 ^ a) S f U| ^ p)
      ≤ w (2 ^ a) ^ p * (16 * c * (K * Real.sqrt C₂ / w (2 ^ a)) * p) ^ p :=
        mul_le_mul_of_nonneg_left h (pow_pos hwr p).le
    _ = (w (2 ^ a) * (16 * c * (K * Real.sqrt C₂ / w (2 ^ a)) * p)) ^ p :=
        (mul_pow _ _ _).symm
    _ = (16 * c * K * Real.sqrt C₂ * p) ^ p := by
        congr 1
        calc w (2 ^ a) * (16 * c * (K * Real.sqrt C₂ / w (2 ^ a)) * p)
            = 16 * c * (K * Real.sqrt C₂ / w (2 ^ a) * w (2 ^ a)) * p := by ring
          _ = 16 * c * K * Real.sqrt C₂ * p := by
              rw [div_mul_cancel₀ _ hwr.ne']
              ring

end General

/-- **The transport in the units of the row of root 1693 from the orders at the inner radius
    and a floor of the row.** For the fundamental carrier of SU(2), a schedule `b ≥ 0` with
    `b (j − n) > 0`, the sparse event of `R` and the cube field: FROM the orders of the shell
    signal at the radius `2 ^ n` in the unit `b (j − n)` and the row at least `ℓ²` at the rungs
    `k ≤ n`, `weightedOrderTransport` holds in the units of the row with `K = A / (c ℓ)`. -/
theorem su2_weightedOrderTransport_of_ordersInUnit_and_floor (M : ℕ) [NeZero M] (ε : ℝ)
    (j R n : ℕ) {b : ℕ → ℝ} (hb0 : ∀ i, 0 ≤ b i) (hbn : 0 < b (j - n))
    {c A ℓ : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (hℓ : 0 < ℓ)
    (hU : ordersInUnit F₂.wilsonPlaq (b j) (2 ^ n) (targetSet M ε j R) (cubeSource M j)
      (b (j - n)) c A)
    (hF : ∀ k : ℕ, k ≤ n → ℓ ^ 2 ≤ row M ε b j R k) :
    weightedOrderTransport F₂.wilsonPlaq (b j) (2 ^ n) (targetSet M ε j R) (cubeSource M j)
      (rowUnit b j) c (A / (c * ℓ)) := by
  have hs : Continuous F₂.wilsonPlaq := continuous_charPlaq SU2Group su2FundRep
  have hfl : rowFloor F₂.wilsonPlaq (b j) (2 ^ n) (targetSet M ε j R) (cubeSource M j)
      (rowUnit b j) ℓ := by
    rintro q ⟨k, rfl⟩ hq
    have hk : k ≤ n := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hq
    have h : ℓ ^ 2 ≤ b (j - k) ^ 2 * signalEnergy F₂.wilsonPlaq (b j) (targetSet M ε j R)
        (cubeSource M j) (2 ^ k) := hF k hk
    rw [rowUnit_two_pow]
    calc ℓ = Real.sqrt (ℓ ^ 2) := (Real.sqrt_sq hℓ.le).symm
      _ ≤ Real.sqrt (b (j - k) ^ 2 * signalEnergy F₂.wilsonPlaq (b j) (targetSet M ε j R)
            (cubeSource M j) (2 ^ k)) := Real.sqrt_le_sqrt h
      _ = b (j - k) * Real.sqrt (signalEnergy F₂.wilsonPlaq (b j) (targetSet M ε j R)
            (cubeSource M j) (2 ^ k)) := by
          rw [Real.sqrt_mul (sq_nonneg (b (j - k))), Real.sqrt_sq (hb0 _)]
  refine weightedOrderTransport_of_ordersInUnit_and_floor hs (b j)
    (target_open M ε j R).measurableSet (cube_continuous M j).measurable (cube_bounded M j)
    ?_ hc hA hℓ ?_ hfl
  · rw [rowUnit_two_pow]
    exact hbn
  · rw [rowUnit_two_pow]
    exact hU

/-- **THE FIELD: `largeOrders` of root 1607 from the orders at the inner radius in the unit of
    the row.** For the fundamental carrier of SU(2), a schedule `b` with `b i ≥ lo > 0` at
    every index, an index `j`, a radius `R` and its dyadic inner radius `2 ^ n`,
    `2 ^ n ≤ R < 2 · 2 ^ n`: FROM the orders of the shell signal at the radius `2 ^ n` in the
    unit `b (j − n)`, with `c ≥ 1` and `A ≥ 0`, the restricted dyadic orders that root 1607
    asks hold with the constant `16 · max 2 (max (2c) (16 c · A / (c lo)))`. -/
theorem su2_largeOrders_of_ordersInUnit (M : ℕ) [NeZero M] (ε ε₀ : ℝ) (j R n : ℕ)
    (hrR : 2 ^ n ≤ R) (hR : R < 2 * 2 ^ n) {b : ℕ → ℝ} {lo : ℝ} (hlo : 0 < lo)
    (hbl : ∀ i, lo ≤ b i) {c A : ℝ} (hc : 1 ≤ c) (hA : 0 ≤ A)
    (hU : ordersInUnit F₂.wilsonPlaq (b j) (2 ^ n) (targetSet M ε j R) (cubeSource M j)
      (b (j - n)) c A) :
    largeOrders M ε ε₀
      (16 * max 2 (max (2 * c) (16 * c * (A / (c * lo))))) j R (b j) := by
  intro _
  have hs : Continuous F₂.wilsonPlaq := continuous_charPlaq SU2Group su2FundRep
  have hc0 : (0 : ℝ) < c := zero_lt_one.trans_le hc
  have hbn : 0 < b (j - n) := hlo.trans_le (hbl _)
  have habs := absoluteOrderTransport_of_ordersInUnit hs (b j)
    (target_open M ε j R).measurableSet (cube_continuous M j).measurable (cube_bounded M j)
    hbn hc0 hA hU
  have hmono := absoluteOrderTransport_mono (div_nonneg hA (mul_pos hc0 hbn).le)
    (div_le_div_of_nonneg_left hA (mul_pos hc0 hlo)
      (mul_le_mul_of_nonneg_left (hbl _) hc0.le)) habs
  exact dyadicBound_of_absolute_transport hs (b j) ⟨n, rfl⟩ hrR hR
    (target_open M ε j R)
    (spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell F₂ ε₀
      (M := twoLoopTorusSide M (fun i ↦ i) j) (R := R)).2.1
    (cube_continuous M j) (cube_bounded M j) hc (div_nonneg hA (mul_pos hc0 hlo).le) hmono

/-- **The spanning annulus estimate of root 1607 from the orders at the inner radius in the
    unit of the row.** Along a faithful two-loop schedule of the fundamental carrier of SU(2):
    if, for every late `j`, every radius `R` of the ultraviolet window and its dyadic inner
    radius `2 ^ n`, the orders of the shell signal at `2 ^ n` hold in the unit of the row,
    `β (j − n)`, with one `c ≥ 1` and one `A₀ ≥ 0`, the marked exponential of the centred
    annulus mean is bounded on the full diagonal Wilson measure. -/
theorem su2_spanning_estimate_of_ordersInUnit (M : ℕ) [NeZero M] {ε : ℝ} (hε : 0 < ε)
    (ε₀ ℓ δuv : ℝ) {b₀ : ℝ} {δ : ℕ → ℝ}
    (hb : 2 * faithfulOneLoopSlope F₂ ≤ b₀)
    (hδ : ∀ j, -faithfulOneLoopSlope F₂ ≤ δ j)
    {c A₀ : ℝ} (hc : 1 ≤ c) (hA : 0 ≤ A₀)
    (h : ∀ᶠ j : ℕ in atTop, ∀ R : ℕ, 1 ≤ R →
      (R : ℝ) * twoLoopSpacing ℓ M j ≤ δuv / 16 →
      ∀ n : ℕ, 2 ^ n ≤ R → R < 2 * 2 ^ n →
        ordersInUnit F₂.wilsonPlaq (faithfulTwoLoopBetaSchedule F₂ b₀ δ j) (2 ^ n)
          (targetSet M ε j R) (cubeSource M j)
          (faithfulTwoLoopBetaSchedule F₂ b₀ δ (j - n)) c A₀) :
    let β := faithfulTwoLoopBetaSchedule F₂ b₀ δ
    ∃ C A : ℝ, 1 ≤ C ∧ 1 ≤ A ∧
      ∀ᶠ j : ℕ in atTop, ∀ R : ℕ, 1 ≤ R →
        (R : ℝ) * twoLoopSpacing ℓ M j ≤ δuv / 16 →
        let L := twoLoopTorusSide M (fun i ↦ i) j
        ymExpect4D SU2Group F₂.wilsonPlaq (β j) (cube4 L)
          ((spanningCutSetGoodEvent4D F₂ ε₀ L R).indicator
            (fun U ↦ Real.exp (((F₂.c_R * C)⁻¹ * (R : ℝ) ^ 4) *
              |annulusCondCentred SU2Group F₂.wilsonPlaq (β j) L R
                (plaqCubeCellField F₂.wilsonPlaq) 0 U|))) ≤ A := by
  have hlo : 0 < slope F₂ := slope_pos F₂
  have hbl : ∀ i : ℕ, slope F₂ ≤ faithfulTwoLoopBetaSchedule F₂ b₀ δ i := fun i ↦
    (le_mul_of_one_le_right hlo.le
      (by have h0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i; linarith)).trans
      (schedule_lower hb hδ i)
  have hB : (1 : ℝ) ≤
      16 * max 2 (max (2 * c) (16 * c * (A₀ / (c * slope F₂)))) := by
    have h2 : (2 : ℝ) ≤ max 2 (max (2 * c) (16 * c * (A₀ / (c * slope F₂)))) :=
      le_max_left _ _
    linarith
  refine su2_spanning_estimate M hε hB ε₀ ℓ δuv hb hδ ?_
  filter_upwards [h] with j hj
  intro R hR hu
  obtain ⟨r, ⟨n, rfl⟩, -, hrR, hR2⟩ := inner_radius hR
  exact su2_largeOrders_of_ordersInUnit M ε ε₀ j R n hrR hR2 hlo hbl hc hA
    (hj R hR hu n hrR hR2)

end

end Aperanton.TransportInTheUnitsOfTheRowFromTheOrdersAtOneRadiusAndAFloor4D
