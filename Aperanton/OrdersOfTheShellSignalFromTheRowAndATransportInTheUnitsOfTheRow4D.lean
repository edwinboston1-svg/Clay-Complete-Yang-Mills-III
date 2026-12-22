/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OrdersOfTheShellSignalFromItsSecondOrdersAndATransportOfTheOrderBetweenTwoRadii4D

/-!
# The orders of the shell signal from the row and a transport of the order in the units of the
row

Namespace `Aperanton.OrdersOfTheShellSignalFromTheRowAndATransportInTheUnitsOfTheRow4D`.

Root 1961 derives every dyadic order of `shellSignal` from `secondOrders` and `orderTransport`,
a transport whose right side is `K √(signalEnergy q)` with one `K`. Along a schedule of
couplings the row of root 1693 is `running k = b(j − k)² · signalEnergy (2^k)`: the signal of
the radius `2^k` is measured in the unit `1 / b(j − k)`, and the unit grows with the radius.
A transport with one `K` and no unit asks `K` to be at least the ratio of the two units
(`unweighted_constant_ge_of_floor`), and that ratio is not bounded along the schedule. This
module states the transport in the units of the row and derives the orders from it.

* `absoluteOrderTransport s β r S f c A`: for dyadic `q ≤ r` and dyadic `p` with
  `c p q⁴ ≤ r⁴`, the `p`-th order of the projection at `r` of the signal of `q` is at most
  `A^p`.
* `weightedSecondOrders`, `weightedOrderTransport`: with a unit `w q` at every radius,
  `w(q)² · signalEnergy q ≤ C₂`, and
  `w(r)^p · E_S |P_r (shellSignal q)|^p ≤ (K · w(q) √(signalEnergy q))^p`.
* `signal_orders_of_absolute_transport`: FROM `absoluteOrderTransport` at a dyadic radius `r`,
  with `c ≥ 1` and `A ≥ 0`: `E_S |shellSignal r|^p ≤ (max (2c) (16 c A) · p)^p` at every dyadic
  `p`.
* `absolute_of_weighted`: the two statements in units give `absoluteOrderTransport` with
  `A = K √C₂ / w(r)`.
* `signal_orders_of_weighted_transport`, `innerOrders_of_absolute_transport`,
  `dyadicBound_of_absolute_transport`: the orders of the signal, the inner orders of root 1627
  and the restricted dyadic orders of root 1604.
* `rowUnit b j q = b (j − log₂ q)`, `rowUnit_two_pow`, `weightedSecondOrders_of_row`: with the
  unit of the row, the second orders in units are the row itself, `running k ≤ C₂`.
* `su2_largeOrders_of_row_and_transport`, `su2_spanning_estimate_of_row_and_transport`: THE
  FIELD. `largeOrders` of root 1607 and the spanning annulus estimate along a faithful two-loop
  schedule, FROM the row of root 1693 at most `C₂` at the rungs up to the inner radius and the
  transport in the units of the row.
* `unweighted_constant_ge_of_floor`: if at one pair of radii and one order the transport with
  no unit holds with `K`, and the same `p`-th order in units is at least `κ^p` times the near
  second order in units, then `κ · w(q) ≤ K · w(r)`.

The row at most `C₂` and the transport in units are hypotheses on the restricted Wilson law.
-/

set_option autoImplicit false

namespace Aperanton.OrdersOfTheShellSignalFromTheRowAndATransportInTheUnitsOfTheRow4D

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

noncomputable section

section General

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {M : ℕ} [NeZero M] {s : G → ℝ}

local notation "Ω" => (Link4D (cube4 M) → G)

/-- **The transport of the order with a constant on the right.** For dyadic `q ≤ r` and dyadic
    `p` with `c p q⁴ ≤ r⁴`: the `p`-th order, under the restricted law, of the projection at the
    radius `r` of the shell signal of the radius `q` is at most `A^p`. -/
def absoluteOrderTransport (s : G → ℝ) (β : ℝ) (r : ℕ) (S : Set Ω) (f : Ω → ℝ) (c A : ℝ) :
    Prop :=
  ∀ q : ℕ, (∃ k : ℕ, q = 2 ^ k) → q ≤ r → ∀ p : ℕ, (∃ k : ℕ, p = 2 ^ k) →
    c * p * (q : ℝ) ^ 4 ≤ (r : ℝ) ^ 4 →
    restrictMean (ymExpect4D G s β (cube4 M)) S
      (fun U ↦ |restrictedProjection s β r S (shellSignal s β q S f) U| ^ p) ≤ A ^ p

/-- **The second orders in units.** With the unit `w q` at the radius `q`:
    `w(q)² · signalEnergy q ≤ C₂` at the dyadic radii up to `r`. -/
def weightedSecondOrders (s : G → ℝ) (β : ℝ) (r : ℕ) (S : Set Ω) (f : Ω → ℝ) (w : ℕ → ℝ)
    (C₂ : ℝ) : Prop :=
  ∀ q : ℕ, (∃ k : ℕ, q = 2 ^ k) → q ≤ r → w q ^ 2 * signalEnergy s β S f q ≤ C₂

/-- **THE TRANSPORT OF THE ORDER IN UNITS.** For dyadic `q ≤ r` and dyadic `p` with
    `c p q⁴ ≤ r⁴`: `w(r)^p` times the `p`-th order of the projection at `r` of the shell signal
    of `q` is at most `(K · w(q) √(signalEnergy q))^p`. -/
def weightedOrderTransport (s : G → ℝ) (β : ℝ) (r : ℕ) (S : Set Ω) (f : Ω → ℝ) (w : ℕ → ℝ)
    (c K : ℝ) : Prop :=
  ∀ q : ℕ, (∃ k : ℕ, q = 2 ^ k) → q ≤ r → ∀ p : ℕ, (∃ k : ℕ, p = 2 ^ k) →
    c * p * (q : ℝ) ^ 4 ≤ (r : ℝ) ^ 4 →
    w r ^ p * restrictMean (ymExpect4D G s β (cube4 M)) S
      (fun U ↦ |restrictedProjection s β r S (shellSignal s β q S f) U| ^ p) ≤
      (K * (w q * Real.sqrt (signalEnergy s β S f q))) ^ p

/-- **EVERY ORDER OF THE SHELL SIGNAL FROM THE TRANSPORT WITH A CONSTANT.** At a dyadic radius
    `r`, with `c ≥ 1` and `A ≥ 0`: for every dyadic `p`,
    `E_S[|shellSignal r|^p] ≤ (max (2c) (16 c A) · p)^p`. -/
theorem signal_orders_of_absolute_transport (hs : Continuous s) (β : ℝ) {r : ℕ}
    (hr : ∃ a : ℕ, r = 2 ^ a)
    {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∀ U, |f U| ≤ 1) {c A : ℝ} (hc : 1 ≤ c) (hA : 0 ≤ A)
    (hT : absoluteOrderTransport s β r S f c A)
    (p : ℕ) (hp : ∃ k : ℕ, p = 2 ^ k) :
    restrictMean (ymExpect4D G s β (cube4 M)) S (fun U ↦ |shellSignal s β r S f U| ^ p) ≤
      (max (2 * c) (16 * c * A) * p) ^ p := by
  obtain ⟨a, rfl⟩ := hr
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
    obtain ⟨k, rfl⟩ := hp
    exact_mod_cast Nat.one_le_two_pow
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := zero_le_one.trans hp1
  have hc0 : (0 : ℝ) < c := zero_lt_one.trans_le hc
  have hcp : (1 : ℝ) ≤ c * p := by nlinarith
  have hpow : (((2 ^ a : ℕ) : ℝ)) ^ 4 = (16 : ℝ) ^ a := by
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rcases le_or_gt (c * p) ((((2 ^ a : ℕ) : ℝ)) ^ 4) with hcase | hcase
  · have hex : ∃ e : ℕ, c * p ≤ (16 : ℝ) ^ e := ⟨a, hpow ▸ hcase⟩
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
      _ ≤ (max (2 * c) (16 * c * A) * p) ^ p := by
          refine pow_le_pow_left₀ (mul_nonneg h16 hA) ?_ p
          calc (16 : ℝ) ^ e * A ≤ 16 * (c * p) * A := mul_le_mul_of_nonneg_right hmin hA
            _ = 16 * c * A * p := by ring
            _ ≤ max (2 * c) (16 * c * A) * p :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) hp0
  · have hbd (U : Ω) : |shellSignal s β (2 ^ a) S f U| ≤ (((2 ^ a : ℕ) : ℝ)) ^ 4 * 2 :=
      signal_bound hs β (2 ^ a) hS hf hb U
    refine (restricted_power_le hs β hS (signal_measurable hs β (2 ^ a) hS hf) hbd p).trans ?_
    refine pow_le_pow_left₀ (by positivity) ?_ p
    calc (((2 ^ a : ℕ) : ℝ)) ^ 4 * 2 ≤ c * p * 2 :=
          mul_le_mul_of_nonneg_right hcase.le (by norm_num)
      _ = 2 * c * p := by ring
      _ ≤ max (2 * c) (16 * c * A) * p :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hp0

omit [T2Space G] [SecondCountableTopology G] in
/-- **The transport with a constant is kept by a greater constant.** -/
theorem absoluteOrderTransport_mono {β : ℝ} {r : ℕ} {S : Set Ω} {f : Ω → ℝ} {c A A' : ℝ}
    (hA : 0 ≤ A) (hAA : A ≤ A') (hT : absoluteOrderTransport s β r S f c A) :
    absoluteOrderTransport s β r S f c A' :=
  fun q hq hqr p hp hcp ↦ (hT q hq hqr p hp hcp).trans (pow_le_pow_left₀ hA hAA p)

omit [T2Space G] [SecondCountableTopology G] in
/-- **The two statements in units give the transport with the constant `K √C₂ / w(r)`.** -/
theorem absolute_of_weighted {β : ℝ} {r : ℕ} {S : Set Ω} {f : Ω → ℝ} {w : ℕ → ℝ} {c K C₂ : ℝ}
    (hwr : 0 < w r) (hw : ∀ q, 0 ≤ w q) (hK : 0 ≤ K)
    (h2 : weightedSecondOrders s β r S f w C₂)
    (hT : weightedOrderTransport s β r S f w c K) :
    absoluteOrderTransport s β r S f c (K * Real.sqrt C₂ / w r) := by
  intro q hq hqr p hp hcp
  have h := hT q hq hqr p hp hcp
  have hroot : w q * Real.sqrt (signalEnergy s β S f q) ≤ Real.sqrt C₂ := by
    have h' := h2 q hq hqr
    have e : w q * Real.sqrt (signalEnergy s β S f q) =
        Real.sqrt (w q ^ 2 * signalEnergy s β S f q) := by
      rw [Real.sqrt_mul (sq_nonneg (w q)), Real.sqrt_sq (hw q)]
    rw [e]
    exact Real.sqrt_le_sqrt h'
  have hle : (K * (w q * Real.sqrt (signalEnergy s β S f q))) ^ p ≤
      (K * Real.sqrt C₂) ^ p :=
    pow_le_pow_left₀ (mul_nonneg hK (mul_nonneg (hw q) (Real.sqrt_nonneg _)))
      (mul_le_mul_of_nonneg_left hroot hK) p
  have hwp : 0 < w r ^ p := pow_pos hwr p
  rw [div_pow, le_div_iff₀ hwp]
  exact (mul_comm _ _).trans_le (h.trans hle)

/-- **Every order of the shell signal from the row in units and the transport in units.** -/
theorem signal_orders_of_weighted_transport (hs : Continuous s) (β : ℝ) {r : ℕ}
    (hr : ∃ a : ℕ, r = 2 ^ a)
    {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∀ U, |f U| ≤ 1) {w : ℕ → ℝ} {c K C₂ : ℝ} (hc : 1 ≤ c) (hK : 0 ≤ K)
    (hwr : 0 < w r) (hw : ∀ q, 0 ≤ w q)
    (h2 : weightedSecondOrders s β r S f w C₂)
    (hT : weightedOrderTransport s β r S f w c K)
    (p : ℕ) (hp : ∃ k : ℕ, p = 2 ^ k) :
    restrictMean (ymExpect4D G s β (cube4 M)) S (fun U ↦ |shellSignal s β r S f U| ^ p) ≤
      (max (2 * c) (16 * c * (K * Real.sqrt C₂ / w r)) * p) ^ p :=
  signal_orders_of_absolute_transport hs β hr hS hf hb hc
    (div_nonneg (mul_nonneg hK (Real.sqrt_nonneg _)) hwr.le)
    (absolute_of_weighted hwr hw hK h2 hT) p hp

/-- **The inner orders of root 1627 from the transport with a constant.** -/
theorem innerOrders_of_absolute_transport (hs : Continuous s) (β : ℝ) {r R : ℕ}
    (hr : ∃ a : ℕ, r = 2 ^ a) (hR : 1 ≤ R)
    {S D : Set Ω} (hS : MeasurableSet S) (hD : MeasurableSet D)
    {f : Ω → ℝ} (hf : Measurable f) (hb : ∀ U, |f U| ≤ 1)
    {c A : ℝ} (hc : 1 ≤ c) (hA : 0 ≤ A) (hT : absoluteOrderTransport s β r S f c A) :
    innerOrders s β r R S D f (max (2 * c) (16 * c * A)) := by
  intro p hp _
  exact (scaled_inner hs β r hR hS hD hf hb p).trans
    (signal_orders_of_absolute_transport hs β hr hS hf hb hc hA hT p hp)

/-- **The restricted dyadic orders of root 1604 from the transport with a constant**, at the
    dyadic inner radius `r ≤ R < 2r`. -/
theorem dyadicBound_of_absolute_transport (hs : Continuous s) (β : ℝ) {r R : ℕ}
    (hr : ∃ a : ℕ, r = 2 ^ a) (hrR : r ≤ R) (hR : R < 2 * r)
    {S D : Set Ω} (hS : IsOpen S) (hD : MeasurableSet D)
    {f : Ω → ℝ} (hf : Continuous f) (hb : ∀ U, |f U| ≤ 1)
    {c A : ℝ} (hc : 1 ≤ c) (hA : 0 ≤ A) (hT : absoluteOrderTransport s β r S f c A) :
    dyadicBound s β R S D f (16 * max 2 (max (2 * c) (16 * c * A))) := by
  have hr1 : 1 ≤ r := by
    obtain ⟨a, rfl⟩ := hr
    exact Nat.one_le_two_pow
  have hB : (1 : ℝ) ≤ max (2 * c) (16 * c * A) := le_max_of_le_left (by linarith)
  exact all_orders_of_inner hs β hr1 hrR hR hS hD hf hb hB
    (innerOrders_of_absolute_transport hs β hr (hr1.trans hrR) hS.measurableSet hD
      hf.measurable hb hc hA hT)

/-- **The unit of the row at a radius.** Along a schedule `b` at the index `j`: the multiplier
    of root 1693's `running` at the rung `log₂ q`. -/
def rowUnit (b : ℕ → ℝ) (j q : ℕ) : ℝ := b (j - Nat.log 2 q)

/-- At a dyadic radius the unit of the row is the multiplier of that rung. -/
theorem rowUnit_two_pow (b : ℕ → ℝ) (j k : ℕ) : rowUnit b j (2 ^ k) = b (j - k) := by
  unfold rowUnit
  rw [Nat.log_pow (by norm_num : 1 < 2)]

omit [T2Space G] [SecondCountableTopology G] in
/-- **With the unit of the row, the second orders in units are the row.** If root 1693's
    `running` is at most `C₂` at every rung `k ≤ n`, the second orders in the units of the row
    hold at the radius `2 ^ n`, under the law of the coupling `b j`. -/
theorem weightedSecondOrders_of_row {b : ℕ → ℝ} {j n : ℕ} {S : Set Ω} {f : Ω → ℝ} {C₂ : ℝ}
    (h : ∀ k : ℕ, k ≤ n → running s b j S f k ≤ C₂) :
    weightedSecondOrders s (b j) (2 ^ n) S f (rowUnit b j) C₂ := by
  rintro q ⟨k, rfl⟩ hq
  rw [rowUnit_two_pow]
  exact h k ((Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hq)

omit [T2Space G] [SecondCountableTopology G] in
/-- **The constant of the transport with no unit is at least the run of the units.** At one
    pair of radii and one order `p ≠ 0`: if the transport with no unit holds with `K`, and the
    same `p`-th order in units is at least `κ^p` times the near second order in units, then
    `κ · w(q) ≤ K · w(r)`. -/
theorem unweighted_constant_ge_of_floor (β : ℝ) {r q : ℕ} {S : Set Ω}
    {f : Ω → ℝ} {w : ℕ → ℝ} {K κ : ℝ} {p : ℕ} (hp : p ≠ 0)
    (hE : 0 < signalEnergy s β S f q) (hwr : 0 < w r) (hK : 0 ≤ K)
    (hup : restrictMean (ymExpect4D G s β (cube4 M)) S
        (fun U ↦ |restrictedProjection s β r S (shellSignal s β q S f) U| ^ p) ≤
      (K * Real.sqrt (signalEnergy s β S f q)) ^ p)
    (hlow : (κ * (w q * Real.sqrt (signalEnergy s β S f q))) ^ p ≤
      w r ^ p * restrictMean (ymExpect4D G s β (cube4 M)) S
        (fun U ↦ |restrictedProjection s β r S (shellSignal s β q S f) U| ^ p)) :
    κ * w q ≤ K * w r := by
  have hsq : 0 < Real.sqrt (signalEnergy s β S f q) := Real.sqrt_pos.mpr hE
  have h1 : (κ * (w q * Real.sqrt (signalEnergy s β S f q))) ^ p ≤
      (w r * (K * Real.sqrt (signalEnergy s β S f q))) ^ p := by
    rw [mul_pow (w r)]
    exact hlow.trans (mul_le_mul_of_nonneg_left hup (pow_nonneg hwr.le p))
  have h2 : κ * (w q * Real.sqrt (signalEnergy s β S f q)) ≤
      w r * (K * Real.sqrt (signalEnergy s β S f q)) :=
    le_of_pow_le_pow_left₀ hp (mul_nonneg hwr.le (mul_nonneg hK hsq.le)) h1
  refine le_of_mul_le_mul_right ?_ hsq
  calc κ * w q * Real.sqrt (signalEnergy s β S f q)
      = κ * (w q * Real.sqrt (signalEnergy s β S f q)) := by ring
    _ ≤ w r * (K * Real.sqrt (signalEnergy s β S f q)) := h2
    _ = K * w r * Real.sqrt (signalEnergy s β S f q) := by ring

end General

/-- **THE FIELD: `largeOrders` of root 1607 from the row of root 1693 and the transport in the
    units of the row.** For the fundamental carrier of SU(2), a schedule `b` with `b i ≥ lo > 0`
    at every index, an index `j`, a radius `R` and its dyadic inner radius `2 ^ n`,
    `2 ^ n ≤ R < 2 · 2 ^ n`:
    if the row of the sparse event of `R` is at most `C₂` at the rungs `k ≤ n` and the transport
    holds in the units of the row, the restricted orders hold at the coupling `b j` with a
    constant that depends on `c`, `K`, `C₂` and `lo` alone. -/
theorem su2_largeOrders_of_row_and_transport (M : ℕ) [NeZero M] (ε ε₀ : ℝ) (j R n : ℕ)
    (hrR : 2 ^ n ≤ R) (hR : R < 2 * 2 ^ n) {b : ℕ → ℝ} {lo : ℝ} (hlo : 0 < lo)
    (hbl : ∀ i, lo ≤ b i) {c K C₂ : ℝ} (hc : 1 ≤ c) (hK : 0 ≤ K)
    (hrow : ∀ k : ℕ, k ≤ n → row M ε b j R k ≤ C₂)
    (hT : weightedOrderTransport F₂.wilsonPlaq (b j) (2 ^ n) (targetSet M ε j R)
      (cubeSource M j) (rowUnit b j) c K) :
    largeOrders M ε ε₀
      (16 * max 2 (max (2 * c) (16 * c * (K * Real.sqrt C₂ / lo)))) j R (b j) := by
  intro _
  have hs : Continuous F₂.wilsonPlaq := continuous_charPlaq SU2Group su2FundRep
  have hwr : 0 < rowUnit b j (2 ^ n) := hlo.trans_le (hbl _)
  have hw : ∀ q, 0 ≤ rowUnit b j q := fun q ↦ (hlo.trans_le (hbl _)).le
  have hnum : 0 ≤ K * Real.sqrt C₂ := mul_nonneg hK (Real.sqrt_nonneg _)
  have habs := absolute_of_weighted hwr hw hK (weightedSecondOrders_of_row hrow) hT
  have hmono := absoluteOrderTransport_mono (div_nonneg hnum hwr.le)
    (div_le_div_of_nonneg_left hnum hlo (hbl _)) habs
  exact dyadicBound_of_absolute_transport hs (b j) ⟨n, rfl⟩ hrR hR
    (target_open M ε j R)
    (spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell F₂ ε₀
      (M := twoLoopTorusSide M (fun i ↦ i) j) (R := R)).2.1
    (cube_continuous M j) (cube_bounded M j) hc (div_nonneg hnum hlo.le) hmono

/-- **The spanning annulus estimate of root 1607 from the row of root 1693 and the transport in
    the units of the row.** Along a faithful two-loop schedule of the fundamental carrier of
    SU(2): if, for every late `j`, every radius `R` of the ultraviolet window and its dyadic
    inner radius `2 ^ n`, the row of the sparse event of `R` is at most one `C₂` at the rungs
    `k ≤ n` and the transport holds in the units of the row with one `c ≥ 1` and one `K ≥ 0`,
    the marked exponential of the centred annulus mean is bounded on the full diagonal Wilson
    measure. -/
theorem su2_spanning_estimate_of_row_and_transport (M : ℕ) [NeZero M] {ε : ℝ} (hε : 0 < ε)
    (ε₀ ℓ δuv : ℝ) {b₀ : ℝ} {δ : ℕ → ℝ}
    (hb : 2 * faithfulOneLoopSlope F₂ ≤ b₀)
    (hδ : ∀ j, -faithfulOneLoopSlope F₂ ≤ δ j)
    {c K C₂ : ℝ} (hc : 1 ≤ c) (hK : 0 ≤ K)
    (h : ∀ᶠ j : ℕ in atTop, ∀ R : ℕ, 1 ≤ R →
      (R : ℝ) * twoLoopSpacing ℓ M j ≤ δuv / 16 →
      ∀ n : ℕ, 2 ^ n ≤ R → R < 2 * 2 ^ n →
        (∀ k : ℕ, k ≤ n → row M ε (faithfulTwoLoopBetaSchedule F₂ b₀ δ) j R k ≤ C₂) ∧
        weightedOrderTransport F₂.wilsonPlaq (faithfulTwoLoopBetaSchedule F₂ b₀ δ j) (2 ^ n)
          (targetSet M ε j R) (cubeSource M j)
          (rowUnit (faithfulTwoLoopBetaSchedule F₂ b₀ δ) j) c K) :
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
      16 * max 2 (max (2 * c) (16 * c * (K * Real.sqrt C₂ / slope F₂))) := by
    have h2 : (2 : ℝ) ≤ max 2 (max (2 * c) (16 * c * (K * Real.sqrt C₂ / slope F₂))) :=
      le_max_left _ _
    linarith
  refine su2_spanning_estimate M hε hB ε₀ ℓ δuv hb hδ ?_
  filter_upwards [h] with j hj
  intro R hR hu
  obtain ⟨r, ⟨n, rfl⟩, -, hrR, hR2⟩ := inner_radius hR
  obtain ⟨hrow, hT⟩ := hj R hR hu n hrR hR2
  exact su2_largeOrders_of_row_and_transport M ε ε₀ j R n hrR hR2 hlo hbl hc hK hrow hT

end

end Aperanton.OrdersOfTheShellSignalFromTheRowAndATransportInTheUnitsOfTheRow4D
