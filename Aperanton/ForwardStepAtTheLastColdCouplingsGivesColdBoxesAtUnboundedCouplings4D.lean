/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D

/-!
# Cold boxes at unbounded couplings from the forward half of the step at the last cold couplings

The sandwich by cold tilts of `UVTwistedStapledTwoLoopIncrement4D` holds three clauses at
each side whose last cold coupling `b` is at or above a threshold: a sign, the bound of the
slope of the tilted comparison from `b` to `b + Δ₂ - C_rem / b ^ 2` (the forward clause), and
a reverse bound. This module proves that the forward clause alone gives cold boxes at
unbounded couplings, with any gain in the place of `Δ₂ - C_rem / b ^ 2` that is bounded below
by a positive constant on every bounded set of couplings, and along one chain of doubled
sides.

## The statements

* `GainPositiveOnBounded β₀ g`: on every bounded set of couplings at or above `β₀` the gain
  `g` is at least a positive constant.
* `ForwardStepAtLastCold L β₀ g`: at every side `N` whose last cold coupling `b` is at or
  above `β₀`, for some parameter `a` of the stapled kernel, the slope of the tilted
  comparison from `b` on the side `N` to `b + g b` on the side `2 * N` is at most `0` at
  every tilt in `[0, 1)` whose tilted comparison is at most `1 / 75`.
* `ForwardStepOnChain L β₀ N₀ g`: the same, asked only of the sides `2 ^ k * N₀`.
* `EndpointSlopeAndCurvatureAtLastCold L β₀ g`: at every such side, for some `a` and some
  `c_hi ≥ 0`, twice the mean of the remainder of the half box minus the mean of the remainder
  of the full box, in the coarse theory at `b`, plus `c_hi`, is at most `0`, and the
  curvature of the tilt is at most `c_hi` on `[0, 1]`.

## The results

* **FS3** `lastColdOf_add_le_double_of_stapledStep`: one forward bound at the last cold
  coupling `b` of the side `N` with gain `γ ≥ 0` gives `b + γ ≤` the last cold coupling of
  the side `2 * N`.
* **FS4**, **FS5**: along the chain `2 ^ k * N₀` the last cold couplings stay at or above the
  threshold, rise by the gain at each doubling, and pass every bound.
* **FS6** `unboundedCold_of_forwardStepOnChain`: one side `N₀` whose last cold coupling is at
  or above `β₀`, a gain positive on bounded sets and the forward step on the chain of `N₀`
  give cold boxes at unbounded couplings.
* **FS8** `unboundedCold_of_forwardStepAtLastCold_at_every_side`: with the threshold `0`
  there is no hypothesis on a first cold box: the forward step at every side gives cold
  boxes at unbounded couplings.
* **FS9**, **FS10**, **FS11**: the forward clause of the sandwich is a forward step whose gain
  is at least half of the one-loop step under the two size conditions of the finish line;
  one cold box at or above the threshold and the forward clause give cold boxes at
  unbounded couplings.
* **FS12**, **FS13**: the bound on the endpoint slope and on the curvature of the tilt gives
  the forward step, and at every side it gives cold boxes at unbounded couplings.
-/

set_option autoImplicit false

namespace Aperanton.ForwardStepAtTheLastColdCouplings

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold
open Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D

/-! ## FS1. The gain -/

/-- **FS1.** On every bounded set of couplings at or above `β₀` the gain `g` is at least a
    positive constant. -/
def GainPositiveOnBounded (β₀ : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ B : ℝ, ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ b : ℝ, β₀ ≤ b → b ≤ B → g₀ ≤ g b

/-- **FS1.** A constant positive gain is positive on bounded sets. -/
theorem gainPositiveOnBounded_const (β₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    GainPositiveOnBounded β₀ (fun _ ↦ δ) :=
  fun _ ↦ ⟨δ, hδ, fun _ _ _ ↦ le_rfl⟩

/-! ## FS2. The forward step -/

/-- **FS2.** THE FORWARD STEP AT THE LAST COLD COUPLINGS: at every side `N` whose last cold
    coupling `b` is at or above `β₀`, for some parameter `a` of the stapled kernel, the slope
    of the tilted comparison from `b` on the side `N` to `b + g b` on the side `2 * N` is at
    most `0` at every tilt in `[0, 1)` whose tilted comparison is at most `1 / 75`. -/
def ForwardStepAtLastCold
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (β₀ : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N], β₀ ≤ lastColdOf G L N →
    ∃ a : ℝ, StapledStepBoundAtCold G L.carrier.wilsonPlaq a (lastColdOf G L N)
      (lastColdOf G L N + g (lastColdOf G L N)) 0 (1 / 75) N

/-- **FS2.** THE FORWARD STEP ON ONE CHAIN OF DOUBLED SIDES: the forward step asked only of
    the sides `2 ^ k * N₀`. -/
def ForwardStepOnChain
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (β₀ : ℝ) (N₀ : ℕ) (g : ℝ → ℝ) : Prop :=
  ∀ (k : ℕ) [NeZero (2 ^ k * N₀)], β₀ ≤ lastColdOf G L (2 ^ k * N₀) →
    ∃ a : ℝ, StapledStepBoundAtCold G L.carrier.wilsonPlaq a
      (lastColdOf G L (2 ^ k * N₀))
      (lastColdOf G L (2 ^ k * N₀) + g (lastColdOf G L (2 ^ k * N₀))) 0 (1 / 75)
      (2 ^ k * N₀)

/-- **FS2.** The forward step at every side at or above the threshold is the forward step on
    every chain. -/
theorem forwardStepOnChain_of_forwardStepAtLastCold
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {β₀ : ℝ} {g : ℝ → ℝ} (N₀ : ℕ)
    (h : ForwardStepAtLastCold L β₀ g) : ForwardStepOnChain L β₀ N₀ g :=
  fun k _ hk ↦ h (2 ^ k * N₀) hk

/-! ## FS3. One doubling -/

/-- **FS3.** ONE DOUBLING. A forward bound at the last cold coupling `b` of the side `N`,
    with a gain `γ ≥ 0`, gives `b + γ ≤` the last cold coupling of the side `2 * N`: the
    comparison of the side `N` at `b` is `1 / 80`, the transfer from the cold tilts gives the
    comparison of the side `2 * N` at `b + γ` at most `1 / 80`, and a cold coupling is at
    most the last one. -/
theorem lastColdOf_add_le_double_of_stapledStep
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : ℕ} [NeZero N] {a γ : ℝ} (hγ : 0 ≤ γ)
    (h : StapledStepBoundAtCold G L.carrier.wilsonPlaq a (lastColdOf G L N)
      (lastColdOf G L N + γ) 0 (1 / 75) N) :
    lastColdOf G L N + γ ≤ lastColdOf G L (2 * N) := by
  have hN : 0 < N := NeZero.pos N
  have hb_pos : 0 < lastColdOf G L N := lastColdOf_pos G L hN
  have hbar : swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L N) N = 1 / 80 :=
    lastColdOf_bar G L hN
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hgap : swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L N) N + 0 < 1 / 75 := by
    rw [hbar]; norm_num
  have hβ : 0 ≤ lastColdOf G L N + γ := by linarith
  have hle := swapDefect4D_le_of_stapledStepBoundAtCold G hs a hβ hb_pos.le le_rfl N hgap h
  rw [hbar, add_zero] at hle
  exact le_lastColdOf G L (Nat.mul_pos two_pos hN) hle

/-! ## FS4, FS5. The chain of doubled sides -/

/-- **FS4.** ALONG THE CHAIN. With one side `N₀` whose last cold coupling is at or above
    `β₀`, a gain positive on bounded sets and the forward step on the chain of `N₀`: at every
    `k` the last cold coupling of the side `2 ^ k * N₀` is at or above `β₀`, and the last
    cold coupling of the next side of the chain is at least it plus the gain there. -/
theorem dyadic_lastColdOf_step_of_forwardStepOnChain
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {β₀ : ℝ} {g : ℝ → ℝ} {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hanchor : β₀ ≤ lastColdOf G L N₀) (hgain : GainPositiveOnBounded β₀ g)
    (hstep : ForwardStepOnChain L β₀ N₀ g) (k : ℕ) :
    β₀ ≤ lastColdOf G L (2 ^ k * N₀) ∧
      lastColdOf G L (2 ^ k * N₀) + g (lastColdOf G L (2 ^ k * N₀)) ≤
        lastColdOf G L (2 ^ (k + 1) * N₀) := by
  have hposM : ∀ j : ℕ, 0 < 2 ^ j * N₀ := fun j ↦ Nat.mul_pos (pow_pos two_pos j) hN₀
  have hpow : ∀ j : ℕ, 2 ^ (j + 1) * N₀ = 2 * (2 ^ j * N₀) := fun j ↦ by ring
  have key : ∀ j : ℕ, β₀ ≤ lastColdOf G L (2 ^ j * N₀) →
      lastColdOf G L (2 ^ j * N₀) + g (lastColdOf G L (2 ^ j * N₀)) ≤
        lastColdOf G L (2 ^ (j + 1) * N₀) := by
    intro j hj
    have : NeZero (2 ^ j * N₀) := ⟨(hposM j).ne'⟩
    obtain ⟨a, ha⟩ := hstep j hj
    obtain ⟨g₀, hg₀, hg⟩ := hgain (lastColdOf G L (2 ^ j * N₀))
    have hγ : 0 ≤ g (lastColdOf G L (2 ^ j * N₀)) := hg₀.le.trans (hg _ hj le_rfl)
    rw [hpow j]
    exact lastColdOf_add_le_double_of_stapledStep L hγ ha
  have hge : ∀ j : ℕ, β₀ ≤ lastColdOf G L (2 ^ j * N₀) := by
    intro j
    induction j with
    | zero => simpa using hanchor
    | succ j ih =>
      obtain ⟨g₀, hg₀, hg⟩ := hgain (lastColdOf G L (2 ^ j * N₀))
      have h1 := key j ih
      have h2 : g₀ ≤ g (lastColdOf G L (2 ^ j * N₀)) := hg _ ih le_rfl
      linarith
  exact ⟨hge k, key k (hge k)⟩

/-- **FS5.** THE CHAIN PASSES EVERY BOUND. Under the hypotheses of FS4, for every `B` some
    side of the chain has its last cold coupling at or above `B`: if every one stayed below
    `B`, the gain would be at least one positive constant `g₀` at every step, and the `k`-th
    last cold coupling would be at least the first plus `k * g₀`. -/
theorem exists_dyadic_lastColdOf_ge_of_forwardStepOnChain
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {β₀ : ℝ} {g : ℝ → ℝ} {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hanchor : β₀ ≤ lastColdOf G L N₀) (hgain : GainPositiveOnBounded β₀ g)
    (hstep : ForwardStepOnChain L β₀ N₀ g) (B : ℝ) :
    ∃ k : ℕ, B ≤ lastColdOf G L (2 ^ k * N₀) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨g₀, hg₀, hg⟩ := hgain B
  have hk := dyadic_lastColdOf_step_of_forwardStepOnChain L hN₀ hanchor hgain hstep
  have hlin : ∀ k : ℕ,
      lastColdOf G L N₀ + (k : ℝ) * g₀ ≤ lastColdOf G L (2 ^ k * N₀) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := (hk k).2
      have h2 : g₀ ≤ g (lastColdOf G L (2 ^ k * N₀)) := hg _ (hk k).1 (hcon k).le
      have h3 : ((k + 1 : ℕ) : ℝ) * g₀ = (k : ℝ) * g₀ + g₀ := by push_cast; ring
      rw [h3]
      linarith
  obtain ⟨k, hkgt⟩ := exists_nat_gt ((B - lastColdOf G L N₀) / g₀)
  have h3 : B - lastColdOf G L N₀ < (k : ℝ) * g₀ := (div_lt_iff₀ hg₀).mp hkgt
  have h4 := hlin k
  have h5 := hcon k
  linarith

/-! ## FS6, FS7, FS8. Cold boxes at unbounded couplings -/

/-- **FS6.** COLD BOXES AT UNBOUNDED COUPLINGS FROM THE FORWARD STEP ON ONE CHAIN. One side
    `N₀` whose last cold coupling is at or above `β₀`, a gain positive on bounded sets of
    couplings at or above `β₀`, and the forward step on the chain of `N₀`, give cold boxes at
    unbounded couplings. No reverse bound and no value of the gain enter. -/
theorem unboundedCold_of_forwardStepOnChain
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {β₀ : ℝ} {g : ℝ → ℝ} {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hanchor : β₀ ≤ lastColdOf G L N₀) (hgain : GainPositiveOnBounded β₀ g)
    (hstep : ForwardStepOnChain L β₀ N₀ g) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  intro B
  obtain ⟨k, hk⟩ :=
    exists_dyadic_lastColdOf_ge_of_forwardStepOnChain L hN₀ hanchor hgain hstep B
  have hpos : 0 < 2 ^ k * N₀ := Nat.mul_pos (pow_pos two_pos k) hN₀
  exact ⟨lastColdOf G L (2 ^ k * N₀), hk, 2 ^ k * N₀, hpos, (lastColdOf_bar G L hpos).le⟩

/-- **FS7.** The same from the forward step at every side at or above the threshold. -/
theorem unboundedCold_of_forwardStepAtLastCold
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {β₀ : ℝ} {g : ℝ → ℝ} {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hanchor : β₀ ≤ lastColdOf G L N₀) (hgain : GainPositiveOnBounded β₀ g)
    (hstep : ForwardStepAtLastCold L β₀ g) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  unboundedCold_of_forwardStepOnChain L hN₀ hanchor hgain
    (forwardStepOnChain_of_forwardStepAtLastCold L N₀ hstep)

/-- **FS8.** NO HYPOTHESIS ON A FIRST COLD BOX. The last cold coupling of every side is
    positive, so with the threshold `0` the forward step at every side, with a gain positive
    on bounded sets of nonnegative couplings, gives cold boxes at unbounded couplings. -/
theorem unboundedCold_of_forwardStepAtLastCold_at_every_side
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {g : ℝ → ℝ}
    (hgain : GainPositiveOnBounded 0 g) (hstep : ForwardStepAtLastCold L 0 g) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  unboundedCold_of_forwardStepAtLastCold L Nat.one_pos
    (lastColdOf_pos G L Nat.one_pos).le hgain hstep

/-! ## FS9, FS10, FS11. The forward clause of the sandwich -/

/-- **FS9.** The sandwich by cold tilts holds the forward step with the gain
    `Δ₂ b - C_rem / b ^ 2`, where `Δ₂` is the two-loop increment of a doubling. -/
theorem forwardStepAtLastCold_of_uvColdTiltSandwich
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {β_uv C_rem : ℝ} (h : UVColdTiltTwoLoopSandwichAboveHyp L F β_uv C_rem) :
    ForwardStepAtLastCold L β_uv
      (fun b ↦ caswellJonesDyadicIncrement F b - C_rem / b ^ (2 : ℕ)) := by
  intro N _ hb
  obtain ⟨_, ⟨a, ha⟩, _⟩ := h.2 N hb
  refine ⟨a, ?_⟩
  have e : lastColdOf G L N + (caswellJonesDyadicIncrement F (lastColdOf G L N) -
      C_rem / lastColdOf G L N ^ (2 : ℕ)) =
      lastColdOf G L N + caswellJonesDyadicIncrement F (lastColdOf G L N) -
        C_rem / lastColdOf G L N ^ (2 : ℕ) := by ring
  change StapledStepBoundAtCold G L.carrier.wilsonPlaq a (lastColdOf G L N)
    (lastColdOf G L N + (caswellJonesDyadicIncrement F (lastColdOf G L N) -
      C_rem / lastColdOf G L N ^ (2 : ℕ))) 0 (1 / 75) N
  rw [e]
  exact ha

/-- **FS10.** Under the two size conditions of the finish line (`c₁ ≤ β_uv` and
    `C_rem ≤ (1 / 2) * (c₁ * log 2) * β_uv ^ 2`, with `c₁` the one-loop slope) the gain
    `Δ₂ b - C_rem / b ^ 2` is at least half of the one-loop step `c₁ * log 2` at every
    coupling at or above `β_uv`. -/
theorem gainPositiveOnBounded_caswellJones
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {β_uv C_rem : ℝ} (hc1 : faithfulOneLoopSlope F ≤ β_uv)
    (hrem : C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F * Real.log 2) * β_uv ^ (2 : ℕ)) :
    GainPositiveOnBounded β_uv
      (fun b ↦ caswellJonesDyadicIncrement F b - C_rem / b ^ (2 : ℕ)) := by
  have hc₁ : 0 < faithfulOneLoopSlope F := by
    unfold faithfulOneLoopSlope; have := F.hc_R_pos; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβ_pos : 0 < β_uv := lt_of_lt_of_le hc₁ hc1
  intro B
  refine ⟨(1 / 2 : ℝ) * (faithfulOneLoopSlope F * Real.log 2), by positivity,
    fun b hb _ ↦ ?_⟩
  have hb_pos : 0 < b := lt_of_lt_of_le hβ_pos hb
  have hsq : β_uv ^ (2 : ℕ) ≤ b ^ (2 : ℕ) := pow_le_pow_left₀ hβ_pos.le hb 2
  have hdiv : C_rem / b ^ (2 : ℕ) ≤
      (1 / 2 : ℝ) * (faithfulOneLoopSlope F * Real.log 2) := by
    rw [div_le_iff₀ (by positivity)]
    exact hrem.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  have h2 : 0 ≤ ((51 / 121 : ℝ) * faithfulOneLoopSlope F ^ (2 : ℕ) * Real.log 2) / b := by
    positivity
  have hinc : faithfulOneLoopSlope F * Real.log 2 ≤ caswellJonesDyadicIncrement F b := by
    change _ ≤ faithfulOneLoopSlope F * Real.log 2 +
      ((51 / 121 : ℝ) * faithfulOneLoopSlope F ^ (2 : ℕ) * Real.log 2) / b
    linarith
  change (1 / 2 : ℝ) * (faithfulOneLoopSlope F * Real.log 2) ≤
    caswellJonesDyadicIncrement F b - C_rem / b ^ (2 : ℕ)
  linarith

/-- **FS11.** ONE COLD BOX AND THE FORWARD CLAUSE. One side `N₀` whose last cold coupling is
    at or above `β_uv`, the two size conditions of the finish line, and the forward clause of
    the sandwich at every side whose last cold coupling is at or above `β_uv`, give cold
    boxes at unbounded couplings. The sign clause, the reverse clause and `0 ≤ C_rem` do not
    enter. -/
theorem unboundedCold_of_one_cold_box_and_forward_clause
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {β_uv C_rem : ℝ} {N₀ : ℕ} (hN₀ : 0 < N₀) (hanchor : β_uv ≤ lastColdOf G L N₀)
    (hc1 : faithfulOneLoopSlope F ≤ β_uv)
    (hrem : C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F * Real.log 2) * β_uv ^ (2 : ℕ))
    (hfwd : ForwardStepAtLastCold L β_uv
      (fun b ↦ caswellJonesDyadicIncrement F b - C_rem / b ^ (2 : ℕ))) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  unboundedCold_of_forwardStepAtLastCold L hN₀ hanchor
    (gainPositiveOnBounded_caswellJones F hc1 hrem) hfwd

/-- **FS11.** One cold box at or above the threshold and the sandwich by cold tilts, with
    the two size conditions, give cold boxes at unbounded couplings. -/
theorem unboundedCold_of_one_cold_box_and_uvColdTiltSandwich
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {β_uv C_rem : ℝ} {N₀ : ℕ} (hN₀ : 0 < N₀) (hanchor : β_uv ≤ lastColdOf G L N₀)
    (hc1 : faithfulOneLoopSlope F ≤ β_uv)
    (hrem : C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F * Real.log 2) * β_uv ^ (2 : ℕ))
    (h : UVColdTiltTwoLoopSandwichAboveHyp L F β_uv C_rem) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  unboundedCold_of_one_cold_box_and_forward_clause L F hN₀ hanchor hc1 hrem
    (forwardStepAtLastCold_of_uvColdTiltSandwich L F h)

/-! ## FS12, FS13. The endpoint slope and the curvature of the tilt -/

/-- **FS12.** THE STEP AS ONE INEQUALITY OF MEANS AND ONE OF VARIANCES. At every side `N`
    whose last cold coupling `b` is at or above `β₀`, for some parameter `a` of the stapled
    kernel and some `c_hi ≥ 0`: twice the mean of the remainder of the half box minus the
    mean of the remainder of the full box, both in the coarse theory at `b` and for the fine
    coupling `b + g b`, plus `c_hi`, is at most `0`; and the curvature of the tilt (twice the
    variance of the remainder of the half box minus the variance of the remainder of the
    full box, at the tilt `τ`) is at most `c_hi` at every `τ` in `[0, 1]`. -/
def EndpointSlopeAndCurvatureAtLastCold
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (β₀ : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N], β₀ ≤ lastColdOf G L N →
    ∃ a c_hi : ℝ, 0 ≤ c_hi ∧
      2 * ymExpect4D G L.carrier.wilsonPlaq (lastColdOf G L N) (boxHalf4D N)
          (remHalf G L.carrier.wilsonPlaq a (lastColdOf G L N + g (lastColdOf G L N))
            (lastColdOf G L N) N) -
        ymExpect4D G L.carrier.wilsonPlaq (lastColdOf G L N) (boxFull4D N)
          (remFull G L.carrier.wilsonPlaq a (lastColdOf G L N + g (lastColdOf G L N))
            (lastColdOf G L N) N) + c_hi ≤ 0 ∧
      ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        tiltCurvature G L.carrier.wilsonPlaq a (lastColdOf G L N + g (lastColdOf G L N))
          (lastColdOf G L N) N τ ≤ c_hi

/-- **FS12.** The bound on the endpoint slope and on the curvature of the tilt gives the
    forward step: the slope of the tilted comparison at the tilt `t` is its value at `0`
    plus the integral of the curvature, at most the endpoint slope plus `c_hi`. -/
theorem forwardStepAtLastCold_of_endpointSlope_and_tiltCurvature
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {β₀ : ℝ} {g : ℝ → ℝ}
    (h : EndpointSlopeAndCurvatureAtLastCold L β₀ g) : ForwardStepAtLastCold L β₀ g := by
  intro N _ hb
  obtain ⟨a, c_hi, hc, hmean, hcurv⟩ := h N hb
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  exact ⟨a, ((stapledStep_and_reverse_of_bulkCancelled_tiltCurvature hs a
    (lastColdOf G L N) (lastColdOf G L N + g (lastColdOf G L N)) (1 / 75) N).1
    hc hmean hcurv).2⟩

/-- **FS13.** COLD BOXES AT UNBOUNDED COUPLINGS FROM THE ONE INEQUALITY AT EVERY SIDE. With a
    gain positive on bounded sets of nonnegative couplings, the bound on the endpoint slope
    and on the curvature of the tilt at the last cold coupling of every side gives cold boxes
    at unbounded couplings. No first cold box, no reverse bound and no value of the gain
    enter. -/
theorem unboundedCold_of_endpointSlope_and_tiltCurvature_at_every_side
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {g : ℝ → ℝ}
    (hgain : GainPositiveOnBounded 0 g)
    (h : EndpointSlopeAndCurvatureAtLastCold L 0 g) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  unboundedCold_of_forwardStepAtLastCold_at_every_side L hgain
    (forwardStepAtLastCold_of_endpointSlope_and_tiltCurvature L h)

/-- **FS13.** The same with one positive constant in the place of the gain. -/
theorem unboundedCold_of_endpointSlope_and_tiltCurvature_const_gain
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {δ : ℝ} (hδ : 0 < δ)
    (h : EndpointSlopeAndCurvatureAtLastCold L 0 (fun _ ↦ δ)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  unboundedCold_of_endpointSlope_and_tiltCurvature_at_every_side L
    (gainPositiveOnBounded_const 0 hδ) h

end Aperanton.ForwardStepAtTheLastColdCouplings
