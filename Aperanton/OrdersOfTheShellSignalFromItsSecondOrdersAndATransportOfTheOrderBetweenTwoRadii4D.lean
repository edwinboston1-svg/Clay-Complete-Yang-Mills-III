/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RestrictedWilsonShellEnergyAndTheRunningCoupling4D

/-!
# The orders of the shell signal from its second orders and a transport of the order between
two radii

Namespace `Aperanton.OrdersOfTheShellSignalFromSecondOrdersAndATransport4D`.

`shellSignal s β r S f` is `r⁴` times the restricted projection at the radius `r` of the centred
source, and `signalEnergy s β S f r` is the restricted mean of its square (roots 1608 and 1693).
The restricted orders that the spanning annulus estimate of root 1607 takes (`largeOrders`) are
the dyadic orders `p ≤ R⁴` of the retained field, and by roots 1627 and 1693 they follow from
the dyadic orders of the shell signal at one dyadic inner radius. This module derives EVERY
order of the shell signal from two statements on the restricted Wilson law:

* `secondOrders s β r S f C₂`: the second order at every dyadic radius `q ≤ r`,
  `signalEnergy s β S f q ≤ C₂`;
* `orderTransport s β r S f c K`: THE TRANSPORT OF THE ORDER. For dyadic `q ≤ r` and dyadic
  `p` with `c p q⁴ ≤ r⁴`, the `p`-th order of the projection at the radius `r` of the signal of
  the radius `q` is at most `(K √(signalEnergy q))^p`.

What it proves.

* `transport_at_order_two`: at the order `p = 2` the inequality of `orderTransport` holds for
  every law, every pair of radii and `K = 1` (the projection lowers the energy).
* `restricted_power_le`: the restricted mean of `|g|^p` is at most `A^p` when `|g| ≤ A`.
* `signal_orders_of_transport`: FROM `secondOrders` and `orderTransport` at a dyadic radius
  `r`, with `c ≥ 1` and `K ≥ 0`: for every dyadic `p`,

  `E_S[|shellSignal r|^p] ≤ (max (2c) (16 c K √C₂) · p)^p`.

  Where `c p ≤ r⁴`, the radius `q = r / 2^e` with the least `e` such that `c p ≤ 16^e` has
  `shellSignal r = 16^e · (the projection at r of shellSignal q)` (`nested_signal`) and
  `16^e ≤ 16 c p`; where `c p > r⁴`, the amplitude `|shellSignal r| ≤ 2 r⁴` is under `2 c p`.
* `innerOrders_of_transport`, `dyadicBound_of_transport`: the inner orders of root 1627 and the
  restricted dyadic orders of root 1604 from the same two statements.
* `su2_largeOrders_of_transport`: THE FIELD. `largeOrders` of root 1607 for the fundamental
  carrier of SU(2), on the sparse event and the cube field of root 1693.
* `su2_spanning_estimate_of_transport`: the spanning annulus estimate of root 1607 on the full
  diagonal Wilson measure, FROM the two statements at the dyadic inner radius of every radius
  of the ultraviolet window, along a faithful two-loop schedule.

The two statements are hypotheses. The second holds at `p = 2` by `transport_at_order_two`.
-/

set_option autoImplicit false

namespace Aperanton.OrdersOfTheShellSignalFromSecondOrdersAndATransport4D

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

noncomputable section

section General

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {M : ℕ} [NeZero M] {s : G → ℝ}

local notation "Ω" => (Link4D (cube4 M) → G)

/-- **The second orders at the dyadic radii up to `r`.** -/
def secondOrders (s : G → ℝ) (β : ℝ) (r : ℕ) (S : Set Ω) (f : Ω → ℝ) (C₂ : ℝ) : Prop :=
  ∀ q : ℕ, (∃ k : ℕ, q = 2 ^ k) → q ≤ r → signalEnergy s β S f q ≤ C₂

/-- **THE TRANSPORT OF THE ORDER BETWEEN TWO RADII.** For dyadic `q ≤ r` and dyadic `p` with
    `c p q⁴ ≤ r⁴`: the `p`-th order, under the restricted law, of the projection at the radius
    `r` of the shell signal of the radius `q` is at most `(K √(signalEnergy q))^p`. -/
def orderTransport (s : G → ℝ) (β : ℝ) (r : ℕ) (S : Set Ω) (f : Ω → ℝ) (c K : ℝ) : Prop :=
  ∀ q : ℕ, (∃ k : ℕ, q = 2 ^ k) → q ≤ r → ∀ p : ℕ, (∃ k : ℕ, p = 2 ^ k) →
    c * p * (q : ℝ) ^ 4 ≤ (r : ℝ) ^ 4 →
    restrictMean (ymExpect4D G s β (cube4 M)) S
      (fun U ↦ |restrictedProjection s β r S (shellSignal s β q S f) U| ^ p) ≤
      (K * Real.sqrt (signalEnergy s β S f q)) ^ p

/-- **At the order two the transport holds for every law, with `K = 1`.** The projection at the
    radius `r` lowers the energy of the shell signal of every radius `q`. -/
theorem transport_at_order_two (hs : Continuous s) (β : ℝ) (r q : ℕ)
    {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∀ U, |f U| ≤ 1) :
    restrictMean (ymExpect4D G s β (cube4 M)) S
      (fun U ↦ |restrictedProjection s β r S (shellSignal s β q S f) U| ^ 2) ≤
      (1 * Real.sqrt (signalEnergy s β S f q)) ^ 2 := by
  have h := energy_decreasing hs β r hS (signal_measurable hs β q hS hf)
    (signal_bound hs β q hS hf hb)
  have h0 : 0 ≤ signalEnergy s β S f q := energy_nonneg hs β hS _
  rw [one_mul, Real.sq_sqrt h0]
  simpa only [energy, signalEnergy, sq_abs] using h

/-- **The restricted mean of a bounded power.** If `|g| ≤ A` everywhere, the restricted mean of
    `|g|^p` is at most `A^p`. -/
theorem restricted_power_le (hs : Continuous s) (β : ℝ) {S : Set Ω} (hS : MeasurableSet S)
    {g : Ω → ℝ} (hg : Measurable g) {A : ℝ} (hA : ∀ U, |g U| ≤ A) (p : ℕ) :
    restrictMean (ymExpect4D G s β (cube4 M)) S (fun U ↦ |g U| ^ p) ≤ A ^ p := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA (fun _ ↦ 1))
  have hAp : 0 ≤ A ^ p := pow_nonneg hA0 p
  have hle (U : Ω) : |g U| ^ p ≤ A ^ p := pow_le_pow_left₀ (abs_nonneg _) (hA U) p
  have hi := marked_mono hs β hS MeasurableSet.univ (f := fun U ↦ |g U| ^ p)
    (g := fun _ ↦ A ^ p) (hg.abs.pow_const p) measurable_const (B := A ^ p) (C := A ^ p)
    (fun U ↦ by rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]; exact hle U)
    (fun _ ↦ (abs_of_nonneg hAp).le) (fun U _ _ ↦ hle U)
  simp only [Set.indicator_univ] at hi
  refine hi.trans ?_
  rw [← integral_mean hs, integral_mul_const]
  exact mul_le_of_le_one_left hAp (marked_integrable hs β hS MeasurableSet.univ).2.2

/-- **EVERY ORDER OF THE SHELL SIGNAL FROM ITS SECOND ORDERS AND THE TRANSPORT.** At a dyadic
    radius `r`, with `c ≥ 1` and `K ≥ 0`: FROM the second orders at the dyadic radii up to `r`
    and the transport of the order, for every dyadic `p`,

    `E_S[|shellSignal r|^p] ≤ (max (2c) (16 c K √C₂) · p)^p`. -/
theorem signal_orders_of_transport (hs : Continuous s) (β : ℝ) {r : ℕ}
    (hr : ∃ a : ℕ, r = 2 ^ a)
    {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∀ U, |f U| ≤ 1) {c K C₂ : ℝ} (hc : 1 ≤ c) (hK : 0 ≤ K)
    (h2 : secondOrders s β r S f C₂) (hT : orderTransport s β r S f c K)
    (p : ℕ) (hp : ∃ k : ℕ, p = 2 ^ k) :
    restrictMean (ymExpect4D G s β (cube4 M)) S (fun U ↦ |shellSignal s β r S f U| ^ p) ≤
      (max (2 * c) (16 * c * K * Real.sqrt C₂) * p) ^ p := by
  obtain ⟨a, rfl⟩ := hr
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
    obtain ⟨k, rfl⟩ := hp
    exact_mod_cast Nat.one_le_two_pow
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := zero_le_one.trans hp1
  have hc0 : (0 : ℝ) < c := zero_lt_one.trans_le hc
  have hcp : (1 : ℝ) ≤ c * p := by nlinarith
  have hsq0 : (0 : ℝ) ≤ Real.sqrt C₂ := Real.sqrt_nonneg _
  have hBnn : (0 : ℝ) ≤ max (2 * c) (16 * c * K * Real.sqrt C₂) * p :=
    mul_nonneg (le_max_of_le_left (by linarith)) hp0
  have hpow : (((2 ^ a : ℕ) : ℝ)) ^ 4 = (16 : ℝ) ^ a := by
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rcases le_or_gt (c * p) ((((2 ^ a : ℕ) : ℝ)) ^ 4) with hcase | hcase
  · -- the inner radius q = 2 ^ (a - e), e least with c p ≤ 16 ^ e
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
    have hE0 : 0 ≤ signalEnergy s β S f (2 ^ (a - e)) := energy_nonneg hs β hS _
    have hsq : Real.sqrt (signalEnergy s β S f (2 ^ (a - e))) ≤ Real.sqrt C₂ :=
      Real.sqrt_le_sqrt (h2 (2 ^ (a - e)) ⟨a - e, rfl⟩ hq_le)
    have h16 : (0 : ℝ) ≤ (16 : ℝ) ^ e := by positivity
    have hKs : (0 : ℝ) ≤ K * Real.sqrt (signalEnergy s β S f (2 ^ (a - e))) :=
      mul_nonneg hK (Real.sqrt_nonneg _)
    rw [hfun, hsc]
    calc ((16 : ℝ) ^ e) ^ p * restrictMean (ymExpect4D G s β (cube4 M)) S (fun U ↦
            |restrictedProjection s β (2 ^ a) S (shellSignal s β (2 ^ (a - e)) S f) U| ^ p)
        ≤ ((16 : ℝ) ^ e) ^ p * (K * Real.sqrt (signalEnergy s β S f (2 ^ (a - e)))) ^ p :=
          mul_le_mul_of_nonneg_left hTq (pow_nonneg h16 p)
      _ = ((16 : ℝ) ^ e * (K * Real.sqrt (signalEnergy s β S f (2 ^ (a - e))))) ^ p :=
          (mul_pow _ _ _).symm
      _ ≤ (max (2 * c) (16 * c * K * Real.sqrt C₂) * p) ^ p := by
          refine pow_le_pow_left₀ (mul_nonneg h16 hKs) ?_ p
          calc (16 : ℝ) ^ e * (K * Real.sqrt (signalEnergy s β S f (2 ^ (a - e))))
              ≤ 16 * (c * p) * (K * Real.sqrt C₂) :=
                mul_le_mul hmin (mul_le_mul_of_nonneg_left hsq hK) hKs (by positivity)
            _ = 16 * c * K * Real.sqrt C₂ * p := by ring
            _ ≤ max (2 * c) (16 * c * K * Real.sqrt C₂) * p :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) hp0
  · -- the amplitude: |shellSignal r| ≤ 2 r⁴ < 2 c p
    have hbd (U : Ω) : |shellSignal s β (2 ^ a) S f U| ≤ (((2 ^ a : ℕ) : ℝ)) ^ 4 * 2 :=
      signal_bound hs β (2 ^ a) hS hf hb U
    refine (restricted_power_le hs β hS (signal_measurable hs β (2 ^ a) hS hf) hbd p).trans ?_
    refine pow_le_pow_left₀ (by positivity) ?_ p
    calc (((2 ^ a : ℕ) : ℝ)) ^ 4 * 2 ≤ c * p * 2 :=
          mul_le_mul_of_nonneg_right hcase.le (by norm_num)
      _ = 2 * c * p := by ring
      _ ≤ max (2 * c) (16 * c * K * Real.sqrt C₂) * p :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hp0

/-- **The inner orders of root 1627 from the second orders and the transport.** -/
theorem innerOrders_of_transport (hs : Continuous s) (β : ℝ) {r R : ℕ}
    (hr : ∃ a : ℕ, r = 2 ^ a) (hR : 1 ≤ R)
    {S D : Set Ω} (hS : MeasurableSet S) (hD : MeasurableSet D)
    {f : Ω → ℝ} (hf : Measurable f) (hb : ∀ U, |f U| ≤ 1)
    {c K C₂ : ℝ} (hc : 1 ≤ c) (hK : 0 ≤ K)
    (h2 : secondOrders s β r S f C₂) (hT : orderTransport s β r S f c K) :
    innerOrders s β r R S D f (max (2 * c) (16 * c * K * Real.sqrt C₂)) := by
  intro p hp _
  exact (scaled_inner hs β r hR hS hD hf hb p).trans
    (signal_orders_of_transport hs β hr hS hf hb hc hK h2 hT p hp)

/-- **The restricted dyadic orders of root 1604 from the second orders and the transport**, at
    the dyadic inner radius `r ≤ R < 2r`. -/
theorem dyadicBound_of_transport (hs : Continuous s) (β : ℝ) {r R : ℕ}
    (hr : ∃ a : ℕ, r = 2 ^ a) (hrR : r ≤ R) (hR : R < 2 * r)
    {S D : Set Ω} (hS : IsOpen S) (hD : MeasurableSet D)
    {f : Ω → ℝ} (hf : Continuous f) (hb : ∀ U, |f U| ≤ 1)
    {c K C₂ : ℝ} (hc : 1 ≤ c) (hK : 0 ≤ K)
    (h2 : secondOrders s β r S f C₂) (hT : orderTransport s β r S f c K) :
    dyadicBound s β R S D f
      (16 * max 2 (max (2 * c) (16 * c * K * Real.sqrt C₂))) := by
  have hr1 : 1 ≤ r := by
    obtain ⟨a, rfl⟩ := hr
    exact Nat.one_le_two_pow
  have hB : (1 : ℝ) ≤ max (2 * c) (16 * c * K * Real.sqrt C₂) :=
    le_max_of_le_left (by linarith)
  exact all_orders_of_inner hs β hr1 hrR hR hS hD hf hb hB
    (innerOrders_of_transport hs β hr (hr1.trans hrR) hS.measurableSet hD hf.measurable hb
      hc hK h2 hT)

end General

/-- **THE FIELD: `largeOrders` of root 1607 for the fundamental carrier of SU(2)**, on the sparse
    event and the cube field of root 1693, FROM the second orders and the transport at the
    dyadic inner radius `r ≤ R < 2r`. -/
theorem su2_largeOrders_of_transport (M : ℕ) [NeZero M] (ε ε₀ : ℝ) (j R : ℕ) (β : ℝ)
    {r : ℕ} (hr : ∃ a : ℕ, r = 2 ^ a) (hrR : r ≤ R) (hR : R < 2 * r)
    {c K C₂ : ℝ} (hc : 1 ≤ c) (hK : 0 ≤ K)
    (h2 : secondOrders F₂.wilsonPlaq β r (targetSet M ε j R) (cubeSource M j) C₂)
    (hT : orderTransport F₂.wilsonPlaq β r (targetSet M ε j R) (cubeSource M j) c K) :
    largeOrders M ε ε₀ (16 * max 2 (max (2 * c) (16 * c * K * Real.sqrt C₂))) j R β := by
  intro _
  exact dyadicBound_of_transport (continuous_charPlaq SU2Group su2FundRep) β hr hrR hR
    (target_open M ε j R)
    (spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell F₂ ε₀
      (M := twoLoopTorusSide M (fun i ↦ i) j) (R := R)).2.1
    (cube_continuous M j) (cube_bounded M j) hc hK h2 hT

/-- **The spanning annulus estimate of root 1607 from the second orders and the transport.**
    Along a faithful two-loop schedule of the fundamental carrier of SU(2): if, for every late
    `j`, every radius `R` of the ultraviolet window and every dyadic `r ≤ R < 2r`, the second
    orders hold with one `C₂` and the transport with one `c ≥ 1` and one `K ≥ 0`, the marked
    exponential of the centred annulus mean is bounded on the full diagonal Wilson measure. -/
theorem su2_spanning_estimate_of_transport (M : ℕ) [NeZero M] {ε : ℝ} (hε : 0 < ε)
    (ε₀ ℓ δuv : ℝ) {b : ℝ} {δ : ℕ → ℝ}
    (hb : 2 * faithfulOneLoopSlope F₂ ≤ b)
    (hδ : ∀ j, -faithfulOneLoopSlope F₂ ≤ δ j)
    {c K C₂ : ℝ} (hc : 1 ≤ c) (hK : 0 ≤ K)
    (h : ∀ᶠ j : ℕ in atTop, ∀ R : ℕ, 1 ≤ R →
      (R : ℝ) * twoLoopSpacing ℓ M j ≤ δuv / 16 →
      ∀ r : ℕ, (∃ a : ℕ, r = 2 ^ a) → r ≤ R → R < 2 * r →
        secondOrders F₂.wilsonPlaq (faithfulTwoLoopBetaSchedule F₂ b δ j) r
          (targetSet M ε j R) (cubeSource M j) C₂ ∧
        orderTransport F₂.wilsonPlaq (faithfulTwoLoopBetaSchedule F₂ b δ j) r
          (targetSet M ε j R) (cubeSource M j) c K) :
    let β := faithfulTwoLoopBetaSchedule F₂ b δ
    ∃ C A : ℝ, 1 ≤ C ∧ 1 ≤ A ∧
      ∀ᶠ j : ℕ in atTop, ∀ R : ℕ, 1 ≤ R →
        (R : ℝ) * twoLoopSpacing ℓ M j ≤ δuv / 16 →
        let L := twoLoopTorusSide M (fun i ↦ i) j
        ymExpect4D SU2Group F₂.wilsonPlaq (β j) (cube4 L)
          ((spanningCutSetGoodEvent4D F₂ ε₀ L R).indicator
            (fun U ↦ Real.exp (((F₂.c_R * C)⁻¹ * (R : ℝ) ^ 4) *
              |annulusCondCentred SU2Group F₂.wilsonPlaq (β j) L R
                (plaqCubeCellField F₂.wilsonPlaq) 0 U|))) ≤ A := by
  have hB : (1 : ℝ) ≤ 16 * max 2 (max (2 * c) (16 * c * K * Real.sqrt C₂)) := by
    have h2 : (2 : ℝ) ≤ max 2 (max (2 * c) (16 * c * K * Real.sqrt C₂)) := le_max_left _ _
    linarith
  refine su2_spanning_estimate M hε hB ε₀ ℓ δuv hb hδ ?_
  filter_upwards [h] with j hj
  intro R hR hu
  obtain ⟨r, hd, -, hrR, hR2⟩ := inner_radius hR
  obtain ⟨h2, hT⟩ := hj R hR hu r hd hrR hR2
  exact su2_largeOrders_of_transport M ε ε₀ j R _ hd hrR hR2 hc hK h2 hT

end

end Aperanton.OrdersOfTheShellSignalFromSecondOrdersAndATransport4D
