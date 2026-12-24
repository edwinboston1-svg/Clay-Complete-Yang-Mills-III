/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NetArrivalOfABondOfSU2WithTheConstantOfTheSecondDerivativeTermTakenOff4D

/-!
# The net arrival of a bond of SU(2), lowered by the bond with `X` at its link

Namespace `Aperanton.LoweredNetArrival4D`.

A family of bonds carries at every index a polynomial that is a sum of the polynomials of the
spins with coefficients that are not negative; `TP` is the integral over the gauge members of
the factors of the family with one more bond, and `netArrX P … a c W0 s i` the net arrival of
the bond through the index `i` from the site `c` (root 2199). The rule of a step (roots 2199,
2341) leaves the bond before the step with a member `B i ≥ (P i)'' − (X (P i)' − (P i − s i))`
at `i`. For the weight cut at the spin three that member is `b₀ + b₁ X`, and the bond with `X`
at `i` is not small against the bond itself.

* `lowArr P … a c W0 s μ i`: THE LOWERED NET ARRIVAL, the net arrival less `μ i` times the bond
  before the step with `X` at `i`. `lowArr_eq`: it is twice the bond gone on with `(P i)'` at
  `i`, less the bond before the step with `X (P i)' − (P i − s i − μ i X)` at `i`.
* `sum_lowArr_open_eq`, `sum_lowArr_closed_eq`: the sum over the indices at a site of the
  lowered net arrivals, exactly: `3 TP + Σ TP[(P i − s i − μ i X) at i]` at a site that is not
  the first site of the bond, `4 TP − 2 χ(W0)² PP + Σ TP[(P i − s i − μ i X) at i]` at its
  first site.
* `lowStart_open`, `lowStart_closed`: THE START. If `θ (P i − s i) − μ i X` is in the cone at
  every index of the site and `θ ≤ 1`, then `(4 − θ) TP ≤ Σ lowArr` at a site that is not the
  first site of the bond; at the first site `4 TP ≤ 2 χ(W0)² PP + Σ lowArr`.
* `lowArr_le_open`, `lowArr_le_closed`: THE STEP. If `X (P i)'' − ((P i)' − s' i) − d0` is in
  the cone, `ρ ≤ (1 − θ') s' i`, `4 ρ + θ' s' i ≤ d0` and `(4 − θ') ρ + θ' s' i ≤ d0` (at the
  first site: `4 ρ ≤ d0`; `ρ` of either sign, a negative `ρ` raises the member that goes on),
  and `θ' (P k − s' k) − μ' k X` is in the cone at the other indices `k` of the next site, the
  lowered net arrival through `i` is at most ONE HALF of the sum of the lowered net arrivals of
  the next step in the family with `(P i)' − ρ` at `i` (at the first site of the bond: plus
  `χ² PP` of that family), plus the bond before the step with a member
  `B i ≥ (P i)'' − (X (P i)' − (P i − s i)) − μ i X` at `i`. The term `μ' i TP[X at i]` of the
  index of the step stands on both sides of the rule of the next site and cancels: the
  coefficient is one half, as in root 2341, and `μ' i` is not asked anything.
* `four_TP_one_le_open`, `four_TP_one_le_closed`, `TP_update_const`: THE BRANCH. The bond with
  a constant at `i` is the constant times the bond with `1` at `i`, and that bond is under the
  start of the family with `1` at `i`, whose sum runs over the other indices of the site.
* `linkLow`, `lowArr_link`, `continuous_linkLow`, `linkLow_start_open`, `linkLow_start_closed`,
  `linkLow_le_open`, `linkLow_le_closed`, `four_linkTP_one_le_open`,
  `four_linkTP_one_le_closed`: the same for the links of the slice at a field.

With `μ = 0`, `μ' = 0`, `θ' = 0` the steps are those of root 2341.

For the weight cut at the spin three, `W = Σ c_m S_m`:
`W'' − (X W' − (W − 1)) = (4 c₄ + 10 c₆) + (2 c₃ + 12 c₅) X − (members of the cone)`, so with
`μ = 2 c₃ + 12 c₅` the member of the branch is the constant `4 c₄ + 10 c₆`; `θ` is
`(2 c₃ + 12 c₅) / c₁`; the member that goes on is `W' − ρ` for
`ρ ≤ ((6 c₃ + 16 c₅) − θ (c₁ + c₃ + c₅)) / 4`.

The field it works towards: the hypothesis `hB` of
`su2_first_rung_from_tenth_of_closing_sums_fifteen` (root 2278): the links other than the
source carry the weight cut at the spin three.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.LoweredNetArrival4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.TwoBondsSummedOverTheSets4D
open Aperanton.ClosedWalksOnTheTorus4D (Step revStep)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (dirVal walkVal walkVal_cons continuous_walkVal)
open Aperanton.BondMoveDecimation4D (Plane4 spatW continuous_spatW)
open Aperanton.PolynomialsOfTheBondsOfAFamily4D
open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.BondThroughASeaOfSpinCharacters4D
open Aperanton.StartOfTheLinesOfALink4D (PP_update_add PP_update_smul)
open Aperanton.RulesOfABondThroughTheLinks4D
open Aperanton.NetArrivalWithTheWholeTermOfX4D
open Aperanton.NetArrivalThroughTheLinks4D
open Aperanton.NetArrivalWithTheConstantTakenOff4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "holL" => BondThroughTheGaugeMembersOfTheSlice4D.hol
local notation "stB" => SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB

/-! ## Section 1. The lowered net arrival and its sum at a site -/

/-- **The lowered net arrival** of a bond through the index `i`: the net arrival of root 2199
less `μ i` times the bond before the step with the single character `X` at `i`. -/
def lowArr {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι] (P : ι → ℝ[X])
    (src dst : ι → Site3D M) (W : ι → SU2Group) (B : Finset ι) (a c : Site3D M) (W0 : SU2Group)
    (s μ : ι → ℝ) (i : ι) : ℝ :=
  netArrX P src dst W B a c W0 s i - μ i * TP (Function.update P i X) src dst W B a c W0

/-- `TP` with a member less a multiple of `X` at an index. -/
theorem TP_update_low {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι} {i : ι}
    (hi : i ∈ B) (Q : ℝ[X]) (m : ℝ) (a c : Site3D M) (W0 : SU2Group) :
    TP (Function.update P i (Q - C m * X)) src dst W B a c W0 =
      TP (Function.update P i Q) src dst W B a c W0 -
        m * TP (Function.update P i X) src dst W B a c W0 := by
  rw [TP_update_sub P src dst W hi Q (C m * X) a c W0, TP_update_smul P src dst W hi m X a c W0]

/-- `TP` with a constant at an index is the constant times `TP` with `1` at the index. -/
theorem TP_update_const {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι} {i : ι}
    (hi : i ∈ B) (b : ℝ) (a c : Site3D M) (W0 : SU2Group) :
    TP (Function.update P i (C b)) src dst W B a c W0 =
      b * TP (Function.update P i 1) src dst W B a c W0 := by
  have h := TP_update_smul P src dst W hi b 1 a c W0
  rwa [mul_one] at h

/-- The lowered net arrival is twice the bond gone on with `(P i)'` at `i`, less the bond before
the step with `X (P i)' − (P i − s i − μ i X)` at `i`. -/
theorem lowArr_eq {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι} {i : ι}
    (hi : i ∈ B) (a c : Site3D M) (W0 : SU2Group) (s μ : ι → ℝ) :
    lowArr P src dst W B a c W0 s μ i =
      2 * TP (Function.update P i (derivative (P i))) src dst W B a (othF src dst c i)
          (W0 * holF src W c i) -
        TP (Function.update P i (X * derivative (P i) - (P i - C (s i) - C (μ i) * X)))
          src dst W B a c W0 := by
  have e : X * derivative (P i) - (P i - C (s i) - C (μ i) * X) =
      X * derivative (P i) - (P i - C (s i)) + C (μ i) * X := by ring
  have h1 := TP_update_add P src dst W hi (X * derivative (P i) - (P i - C (s i)))
    (C (μ i) * X) a c W0
  have h2 := TP_update_smul P src dst W hi (μ i) X a c W0
  have hN : netArrX P src dst W B a c W0 s i =
      2 * TP (Function.update P i (derivative (P i))) src dst W B a (othF src dst c i)
          (W0 * holF src W c i) -
        TP (Function.update P i (X * derivative (P i) - (P i - C (s i)))) src dst W B a c
          W0 := rfl
  unfold lowArr
  rw [e, h1, h2, hN]
  ring

/-- **The sum of the lowered net arrivals at a site that is not the first site of the bond.** -/
theorem sum_lowArr_open_eq {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) {a c : Site3D M} (hca : c ≠ a) (W0 : SU2Group)
    (s μ : ι → ℝ) :
    ∑ i ∈ atF src dst B c, lowArr P src dst W B a c W0 s μ i =
      3 * TP P src dst W B a c W0 +
        ∑ i ∈ atF src dst B c,
          TP (Function.update P i (P i - C (s i) - C (μ i) * X)) src dst W B a c W0 := by
  have h := sum_netArrX_open_eq P src dst W hne hca W0 s
  have e : ∑ i ∈ atF src dst B c,
        TP (Function.update P i (P i - C (s i) - C (μ i) * X)) src dst W B a c W0 =
      ∑ i ∈ atF src dst B c, TP (Function.update P i (P i - C (s i))) src dst W B a c W0 -
        ∑ i ∈ atF src dst B c, μ i * TP (Function.update P i X) src dst W B a c W0 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi ↦
      TP_update_low P src dst W (Finset.mem_filter.mp hi).1 _ _ a c W0
  unfold lowArr
  rw [Finset.sum_sub_distrib, h, e]
  ring

/-- **The sum of the lowered net arrivals at the first site of the bond.** -/
theorem sum_lowArr_closed_eq {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (a : Site3D M) (W0 : SU2Group) (s μ : ι → ℝ) :
    ∑ i ∈ atF src dst B a, lowArr P src dst W B a a W0 s μ i =
      4 * TP P src dst W B a a W0 - 2 * χ W0 ^ 2 * PP P src dst W B +
        ∑ i ∈ atF src dst B a,
          TP (Function.update P i (P i - C (s i) - C (μ i) * X)) src dst W B a a W0 := by
  have h := sum_netArrX_closed_eq P src dst W hne a W0 s
  have e : ∑ i ∈ atF src dst B a,
        TP (Function.update P i (P i - C (s i) - C (μ i) * X)) src dst W B a a W0 =
      ∑ i ∈ atF src dst B a, TP (Function.update P i (P i - C (s i))) src dst W B a a W0 -
        ∑ i ∈ atF src dst B a, μ i * TP (Function.update P i X) src dst W B a a W0 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi ↦
      TP_update_low P src dst W (Finset.mem_filter.mp hi).1 _ _ a a W0
  unfold lowArr
  rw [Finset.sum_sub_distrib, h, e]
  ring

/-! ## Section 2. The member of another index, and the member one -/

/-- The lowered net arrival through `k` with the member `m` at another index `i`. -/
theorem lowArr_update_split {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι} {i k : ι}
    (hiB : i ∈ B) (hki : k ≠ i) (m : ℝ[X]) (r : ℝ) (a c : Site3D M) (W0 : SU2Group)
    (s μ : ι → ℝ) :
    lowArr (Function.update P i m) src dst W B a c W0 s μ k =
      lowArr (Function.update P i (m - C r)) src dst W B a c W0 s μ k +
        r * lowArr (Function.update P i 1) src dst W B a c W0 s μ k := by
  unfold lowArr
  rw [netArrX_update_split P src dst W hiB hki m r a c W0 s,
    TP_update_split P src dst W hiB hki m X r a c W0]
  ring

/-- The lowered net arrival through an index that carries `1`, with the constant `1` and no
lowering, is zero. -/
theorem lowArr_one_self {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι} {i : ι}
    (hiB : i ∈ B) (hPi : P i = 1) (s μ : ι → ℝ) (hsi : s i = 1) (hμi : μ i = 0)
    (a c : Site3D M) (W0 : SU2Group) : lowArr P src dst W B a c W0 s μ i = 0 := by
  unfold lowArr
  rw [netArrX_one_self P src dst W hiB hPi s hsi a c W0, hμi, zero_mul, sub_zero]

/-- The lowered net arrival through `k` reads the constants at `k` only. -/
theorem lowArr_congr {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) (B : Finset ι)
    (a c : Site3D M) (W0 : SU2Group) {s t μ ν : ι → ℝ} {k : ι} (h : s k = t k)
    (hμ : μ k = ν k) :
    lowArr P src dst W B a c W0 s μ k = lowArr P src dst W B a c W0 t ν k := by
  unfold lowArr
  rw [netArrX_congr_s P src dst W B a c W0 h, hμ]

/-! ## Section 3. The start -/

/-- The part of a member less a multiple of `X`: if `θ (P i − s i) − μ i X` is in the cone,
`TP` with `P i − s i − μ i X` at `i` is at least `1 − θ` times `TP` with `P i − s i` at `i`. -/
theorem lowered_part_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hP : ∀ j ∈ B, SNN (P j)) {i : ι} (hi : i ∈ B) (Q : ℝ[X]) (m : ℝ) {θ : ℝ}
    (hθ : SNN (C θ * Q - C m * X)) (a c : Site3D M) (W0 : SU2Group) :
    (1 - θ) * TP (Function.update P i Q) src dst W B a c W0 ≤
      TP (Function.update P i (Q - C m * X)) src dst W B a c W0 := by
  have e : Q - C m * X - C (1 - θ) * Q = C θ * Q - C m * X := by
    rw [C_sub, C_1]
    ring
  have hsnn : SNN (Q - C m * X - C (1 - θ) * Q) := by
    rw [e]
    exact hθ
  have h := TP_update_mono P src dst W hP hi hsnn a c W0
  rw [TP_update_smul P src dst W hi (1 - θ) Q a c W0] at h
  exact h

/-- **The start at a site that is not the first site of the bond.** -/
theorem lowStart_open {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {a c : Site3D M} (hca : c ≠ a)
    (W0 : SU2Group) (s μ : ι → ℝ) (hs : ∀ k, 0 ≤ s k)
    (hq : ∀ i ∈ atF src dst B c, SNN (P i - C (s i))) {θ : ℝ} (hθ1 : θ ≤ 1)
    (hθ : ∀ i ∈ atF src dst B c, SNN (C θ * (P i - C (s i)) - C (μ i) * X)) :
    (4 - θ) * TP P src dst W B a c W0 ≤
      ∑ i ∈ atF src dst B c, lowArr P src dst W B a c W0 s μ i := by
  have hpart := TP_le_sum_parts P src dst W hne hP hca W0 s hs hq
  have hsum : (1 - θ) * ∑ i ∈ atF src dst B c,
        TP (Function.update P i (P i - C (s i))) src dst W B a c W0 ≤
      ∑ i ∈ atF src dst B c,
        TP (Function.update P i (P i - C (s i) - C (μ i) * X)) src dst W B a c W0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦
      lowered_part_le P src dst W hP (Finset.mem_filter.mp hi).1 _ _ (hθ i hi) a c W0
  have h1 : (1 - θ) * TP P src dst W B a c W0 ≤
      (1 - θ) * ∑ i ∈ atF src dst B c,
        TP (Function.update P i (P i - C (s i))) src dst W B a c W0 :=
    mul_le_mul_of_nonneg_left hpart (by linarith)
  rw [sum_lowArr_open_eq P src dst W hne hca W0 s μ]
  linarith

/-- **The start at the first site of the bond.** -/
theorem lowStart_closed {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) (a : Site3D M) (W0 : SU2Group)
    (s μ : ι → ℝ) (hU : ∀ i ∈ atF src dst B a, SNN (P i - C (s i) - C (μ i) * X)) :
    4 * TP P src dst W B a a W0 ≤
      2 * χ W0 ^ 2 * PP P src dst W B +
        ∑ i ∈ atF src dst B a, lowArr P src dst W B a a W0 s μ i := by
  have h0 : 0 ≤ ∑ i ∈ atF src dst B a,
      TP (Function.update P i (P i - C (s i) - C (μ i) * X)) src dst W B a a W0 :=
    Finset.sum_nonneg fun i hi ↦ TP_nonneg_snn _ src dst W B (snn_update hP i (hU i hi)) _ _ _
  rw [sum_lowArr_closed_eq P src dst W hne a W0 s μ]
  linarith

/-! ## Section 4. The step -/

/-- **The lowered net arrival by the next step, at a site that is not the first site of the
bond.** -/
theorem lowArr_le_open {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {a c : Site3D M}
    (W0 : SU2Group) {i : ι} (hi : i ∈ atF src dst B c) (hua : othF src dst c i ≠ a)
    (s s' μ μ' : ι → ℝ) (hs' : ∀ k, 0 ≤ s' k) (hμ' : ∀ k, 0 ≤ μ' k)
    (hq' : ∀ k ∈ atF src dst B (othF src dst c i),
      SNN (Function.update P i (derivative (P i)) k - C (s' k)))
    {θ' : ℝ} (hθ1 : θ' ≤ 1)
    (hθ' : ∀ k ∈ (atF src dst B (othF src dst c i)).erase i,
      SNN (C θ' * (P k - C (s' k)) - C (μ' k) * X))
    (Bi : ℝ[X])
    (hB : SNN (Bi - (derivative (derivative (P i)) -
      (X * derivative (P i) - (P i - C (s i))) - C (μ i) * X)))
    (ρ d0 : ℝ) (hρq : ρ ≤ (1 - θ') * s' i) (hρd : 4 * ρ + θ' * s' i ≤ d0)
    (hρd' : (4 - θ') * ρ + θ' * s' i ≤ d0)
    (hD0 : SNN (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i)) - C d0)) :
    lowArr P src dst W B a c W0 s μ i ≤
      1 / 2 * ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
          lowArr (Function.update P i (derivative (P i) - C ρ)) src dst W B a
            (othF src dst c i) (W0 * holF src W c i) s' μ' k +
        TP (Function.update P i Bi) src dst W B a c W0 := by
  have hiB : i ∈ B := (Finset.mem_filter.mp hi).1
  have hat : src i = c ∨ dst i = c := (Finset.mem_filter.mp hi).2
  have hneI : src i ≠ dst i := hne i hiB
  have hiu : i ∈ atF src dst B (othF src dst c i) := mem_atF_othF src dst hi
  have hSB : (atF src dst B (othF src dst c i)).erase i ⊆ B := fun k hk ↦
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase hk)).1
  have hFk : ∀ k ∈ (atF src dst B (othF src dst c i)).erase i,
      (Function.update P i (derivative (P i))) k = P k := fun k hk ↦
    Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
  have hqk : ∀ k ∈ (atF src dst B (othF src dst c i)).erase i, SNN (P k - C (s' k)) := by
    intro k hk
    have h := hq' k (Finset.mem_of_mem_erase hk)
    rw [hFk k hk] at h
    exact h
  have hqi : SNN (derivative (P i) - C (s' i)) := by
    have h := hq' i hiu
    rw [Function.update_self] at h
    exact h
  have hFsnn : ∀ k ∈ B, SNN ((Function.update P i (derivative (P i))) k) :=
    snn_update hP i (hP i hiB).deriv_mem
  have hF1snn : ∀ k ∈ B, SNN ((Function.update P i 1) k) := snn_update hP i SNN.one_mem
  -- the rule at the next site, exactly, for the family with `(P i)'` at `i`
  have hS := sum_lowArr_open_eq (Function.update P i (derivative (P i))) src dst W hne hua
    (W0 * holF src W c i) s' μ'
  rw [← Finset.add_sum_erase _ _ hiu, ← Finset.add_sum_erase _ _ hiu] at hS
  have hI : lowArr (Function.update P i (derivative (P i))) src dst W B a (othF src dst c i)
      (W0 * holF src W c i) s' μ' i =
      2 * TP (Function.update P i (derivative (derivative (P i)))) src dst W B a c W0 -
        TP (Function.update P i
            (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i))))
          src dst W B a (othF src dst c i) (W0 * holF src W c i) -
        μ' i * TP (Function.update P i X) src dst W B a (othF src dst c i)
          (W0 * holF src W c i) := by
    unfold lowArr netArrX
    rw [Function.update_self, Function.update_idem, Function.update_idem, Function.update_idem,
      othF_othF src dst hneI hat, holF_othF src dst W hneI, mul_inv_cancel_right]
  have hTi : TP (Function.update (Function.update P i (derivative (P i))) i
        ((Function.update P i (derivative (P i))) i - C (s' i) - C (μ' i) * X)) src dst W B a
        (othF src dst c i) (W0 * holF src W c i) =
      TP (Function.update P i (derivative (P i))) src dst W B a (othF src dst c i)
          (W0 * holF src W c i) -
        s' i * TP (Function.update P i 1) src dst W B a (othF src dst c i)
          (W0 * holF src W c i) -
        μ' i * TP (Function.update P i X) src dst W B a (othF src dst c i)
          (W0 * holF src W c i) := by
    have h0 := TP_update_low P src dst W hiB (derivative (P i) - C (s' i)) (μ' i) a
      (othF src dst c i) (W0 * holF src W c i)
    have h1 := TP_update_sub P src dst W hiB (derivative (P i)) (C (s' i) * 1) a
      (othF src dst c i) (W0 * holF src W c i)
    have h2 := TP_update_smul P src dst W hiB (s' i) 1 a (othF src dst c i)
      (W0 * holF src W c i)
    have e : derivative (P i) - C (s' i) = derivative (P i) - C (s' i) * 1 := by
      rw [mul_one]
    rw [Function.update_self, Function.update_idem, h0, e]
    linarith
  -- the rule at the next site, exactly, for the family with `1` at `i`
  have hF1i : (Function.update P i (1 : ℝ[X])) i = 1 := Function.update_self i _ P
  have hs1i : (Function.update s' i 1) i = 1 := Function.update_self i _ s'
  have hm1i : (Function.update μ' i 0) i = 0 := Function.update_self i _ μ'
  have hS1 := sum_lowArr_open_eq (Function.update P i 1) src dst W hne hua
    (W0 * holF src W c i) (Function.update s' i 1) (Function.update μ' i 0)
  rw [← Finset.add_sum_erase _ _ hiu, ← Finset.add_sum_erase _ _ hiu,
    lowArr_one_self (Function.update P i 1) src dst W hiB hF1i _ _ hs1i hm1i, hF1i, hs1i,
    hm1i, C_1, C_0, zero_mul, sub_self, sub_zero, Function.update_idem,
    TP_update_zero P src dst W hiB, zero_add, zero_add] at hS1
  have hS1a : ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
        lowArr (Function.update P i 1) src dst W B a (othF src dst c i)
          (W0 * holF src W c i) (Function.update s' i 1) (Function.update μ' i 0) k =
      ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
        lowArr (Function.update P i 1) src dst W B a (othF src dst c i)
          (W0 * holF src W c i) s' μ' k :=
    Finset.sum_congr rfl fun k hk ↦ lowArr_congr _ src dst W B a _ _
      (Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _)
      (Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _)
  have hS1b : ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
        TP (Function.update (Function.update P i 1) k
          ((Function.update P i 1) k - C ((Function.update s' i 1) k) -
            C ((Function.update μ' i 0) k) * X)) src dst W B a
          (othF src dst c i) (W0 * holF src W c i) =
      ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
        TP (Function.update (Function.update P i 1) k (P k - C (s' k) - C (μ' k) * X))
          src dst W B a (othF src dst c i) (W0 * holF src W c i) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),
        Function.update_of_ne (Finset.ne_of_mem_erase hk),
        Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hS1a, hS1b] at hS1
  -- the parts of the other indices of the family with `1` at `i`, with and without `μ' k X`
  have hU1le : ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
        TP (Function.update (Function.update P i 1) k (P k - C (s' k) - C (μ' k) * X))
          src dst W B a (othF src dst c i) (W0 * holF src W c i) ≤
      ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
        TP (Function.update (Function.update P i 1) k (P k - C (s' k))) src dst W B a
          (othF src dst c i) (W0 * holF src W c i) :=
    Finset.sum_le_sum fun k hk ↦ by
      refine TP_update_mono (Function.update P i 1) src dst W hF1snn (hSB hk) ?_ _ _ _
      have e : P k - C (s' k) - (P k - C (s' k) - C (μ' k) * X) = C (μ' k) * X := by ring
      rw [e]
      exact SNN.X_mem.smul (hμ' k)
  have hU1ge : (1 - θ') * ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
        TP (Function.update (Function.update P i 1) k (P k - C (s' k))) src dst W B a
          (othF src dst c i) (W0 * holF src W c i) ≤
      ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
        TP (Function.update (Function.update P i 1) k (P k - C (s' k) - C (μ' k) * X))
          src dst W B a (othF src dst c i) (W0 * holF src W c i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦
      lowered_part_le (Function.update P i 1) src dst W hF1snn (hSB hk) _ _ (hθ' k hk) _ _ _
  -- the parts of the other indices of the family with `(P i)'` at `i`
  have hUk : ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
        TP (Function.update (Function.update P i (derivative (P i))) k
          ((Function.update P i (derivative (P i))) k - C (s' k) - C (μ' k) * X))
          src dst W B a (othF src dst c i) (W0 * holF src W c i) ≥
      (1 - θ') * (s' i * ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
        TP (Function.update (Function.update P i 1) k (P k - C (s' k))) src dst W B a
          (othF src dst c i) (W0 * holF src W c i)) := by
    rw [ge_iff_le, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    have hlow := lowered_part_le (Function.update P i (derivative (P i))) src dst W hFsnn
      (hSB hk) (P k - C (s' k)) (μ' k) (hθ' k hk) a (othF src dst c i) (W0 * holF src W c i)
    have hsp := TP_update_split P src dst W hiB hki (derivative (P i)) (P k - C (s' k)) (s' i) a
      (othF src dst c i) (W0 * holF src W c i)
    have h0 : 0 ≤ TP (Function.update (Function.update P i (derivative (P i) - C (s' i))) k
        (P k - C (s' k))) src dst W B a (othF src dst c i) (W0 * holF src W c i) :=
      TP_nonneg_snn _ src dst W B (snn_update (snn_update hP i hqi) k (hqk k hk)) _ _ _
    have hm : (1 - θ') * (s' i * TP (Function.update (Function.update P i 1) k
          (P k - C (s' k))) src dst W B a (othF src dst c i) (W0 * holF src W c i)) ≤
        (1 - θ') * TP (Function.update (Function.update P i (derivative (P i))) k
          (P k - C (s' k))) src dst W B a (othF src dst c i) (W0 * holF src W c i) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [hFk k hk]
    linarith
  have hSFa : ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
        lowArr (Function.update P i (derivative (P i))) src dst W B a (othF src dst c i)
          (W0 * holF src W c i) s' μ' k =
      ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
          lowArr (Function.update P i (derivative (P i) - C ρ)) src dst W B a
            (othF src dst c i) (W0 * holF src W c i) s' μ' k +
        ρ * ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
          lowArr (Function.update P i 1) src dst W B a (othF src dst c i)
            (W0 * holF src W c i) s' μ' k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk ↦
      lowArr_update_split P src dst W hiB (Finset.ne_of_mem_erase hk) _ _ _ _ _ _ _
  -- the signs
  have hT0 : 0 ≤ TP (Function.update P i 1) src dst W B a (othF src dst c i)
      (W0 * holF src W c i) := TP_nonneg_snn _ src dst W B hF1snn _ _ _
  have hs1 : ∀ k, 0 ≤ (Function.update s' i 1) k := by
    intro k
    by_cases hk : k = i
    · rw [hk, Function.update_self]
      exact zero_le_one
    · rw [Function.update_of_ne hk]
      exact hs' k
  have hq1 : ∀ k ∈ atF src dst B (othF src dst c i),
      SNN ((Function.update P i 1) k - C ((Function.update s' i 1) k)) := by
    intro k hk
    by_cases hki : k = i
    · rw [hki, Function.update_self, Function.update_self, C_1, sub_self]
      exact SNN.zero
    · rw [Function.update_of_ne hki, Function.update_of_ne hki]
      exact hqk k (Finset.mem_erase.mpr ⟨hki, hk⟩)
  have hδ := TP_le_sum_parts (Function.update P i 1) src dst W hne hF1snn hua
    (W0 * holF src W c i) (Function.update s' i 1) hs1 hq1
  have hδb : ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
        TP (Function.update (Function.update P i 1) k
          ((Function.update P i 1) k - C ((Function.update s' i 1) k))) src dst W B a
          (othF src dst c i) (W0 * holF src W c i) =
      ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
        TP (Function.update (Function.update P i 1) k (P k - C (s' k))) src dst W B a
          (othF src dst c i) (W0 * holF src W c i) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),
        Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [← Finset.add_sum_erase _ _ hiu, hF1i, hs1i, C_1, sub_self, Function.update_idem,
    TP_update_zero P src dst W hiB, zero_add, hδb] at hδ
  have hβ : d0 * TP (Function.update P i 1) src dst W B a (othF src dst c i)
        (W0 * holF src W c i) ≤
      TP (Function.update P i
          (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i))))
        src dst W B a (othF src dst c i) (W0 * holF src W c i) := by
    have h1 := TP_update_sub P src dst W hiB
      (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i))) (C d0 * 1) a
      (othF src dst c i) (W0 * holF src W c i)
    have h2 := TP_update_smul P src dst W hiB d0 1 a (othF src dst c i)
      (W0 * holF src W c i)
    have h3 : 0 ≤ TP (Function.update P i
        (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i)) - C d0 * 1))
        src dst W B a (othF src dst c i) (W0 * holF src W c i) := by
      rw [mul_one]
      exact TP_nonneg_snn _ src dst W B (snn_update hP i hD0) _ _ _
    linarith
  -- the member of the bond before the step
  have hlowB := TP_update_low P src dst W hiB
    (derivative (derivative (P i)) - (X * derivative (P i) - (P i - C (s i)))) (μ i) a c W0
  have hsub := TP_update_sub P src dst W hiB (derivative (derivative (P i)))
    (X * derivative (P i) - (P i - C (s i))) a c W0
  have hmono := TP_update_mono P src dst W hP hiB hB a c W0
  have hN : lowArr P src dst W B a c W0 s μ i =
      2 * TP (Function.update P i (derivative (P i))) src dst W B a (othF src dst c i)
          (W0 * holF src W c i) -
        TP (Function.update P i (X * derivative (P i) - (P i - C (s i)))) src dst W B a c W0 -
        μ i * TP (Function.update P i X) src dst W B a c W0 := rfl
  rw [hI, hTi, hSFa] at hS
  -- the arithmetic
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = TP (Function.update P i 1) src dst W B a (othF src dst c i)
      (W0 * holF src W c i) := ⟨_, rfl⟩
  obtain ⟨Ex1, hEx1⟩ : ∃ E : ℝ, E = ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
      TP (Function.update (Function.update P i 1) k (P k - C (s' k))) src dst W B a
        (othF src dst c i) (W0 * holF src W c i) := ⟨_, rfl⟩
  obtain ⟨U1, hU1⟩ : ∃ U : ℝ, U = ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
      TP (Function.update (Function.update P i 1) k (P k - C (s' k) - C (μ' k) * X))
        src dst W B a (othF src dst c i) (W0 * holF src W c i) := ⟨_, rfl⟩
  obtain ⟨S1, hS1v⟩ : ∃ S : ℝ, S = ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
      lowArr (Function.update P i 1) src dst W B a (othF src dst c i)
        (W0 * holF src W c i) s' μ' k := ⟨_, rfl⟩
  rw [← hT, ← hS1v] at hS
  rw [← hT, ← hU1, ← hS1v] at hS1
  rw [← hEx1, ← hU1] at hU1le hU1ge
  rw [← hEx1] at hUk
  rw [← hT, ← hEx1] at hδ
  rw [← hT] at hβ hT0
  have hρS : ρ * S1 = 3 * (ρ * T) + ρ * U1 := by
    rw [hS1]
    ring
  have hUk' : s' i * Ex1 - θ' * (s' i * Ex1) ≤
      ∑ k ∈ (atF src dst B (othF src dst c i)).erase i,
        TP (Function.update (Function.update P i (derivative (P i))) k
          ((Function.update P i (derivative (P i))) k - C (s' k) - C (μ' k) * X))
          src dst W B a (othF src dst c i) (W0 * holF src W c i) := by
    have e : (1 - θ') * (s' i * Ex1) = s' i * Ex1 - θ' * (s' i * Ex1) := by ring
    rw [← e]
    exact hUk
  rw [hN]
  rcases le_total 0 ρ with hρ0 | hρ0
  · have hρU : ρ * U1 ≤ ρ * Ex1 := mul_le_mul_of_nonneg_left hU1le hρ0
    have hp1 : 0 ≤ s' i * Ex1 - θ' * (s' i * Ex1) - ρ * Ex1 - s' i * T + θ' * (s' i * T) +
        ρ * T := by
      have h := mul_nonneg (sub_nonneg.mpr hρq) (sub_nonneg.mpr hδ)
      have e : ((1 - θ') * s' i - ρ) * (Ex1 - T) =
          s' i * Ex1 - θ' * (s' i * Ex1) - ρ * Ex1 - s' i * T + θ' * (s' i * T) + ρ * T := by
        ring
      rw [e] at h
      exact h
    have hp2 : 0 ≤ d0 * T - 4 * (ρ * T) - θ' * (s' i * T) := by
      have h := mul_nonneg (sub_nonneg.mpr hρd) hT0
      have e : (d0 - (4 * ρ + θ' * s' i)) * T = d0 * T - 4 * (ρ * T) - θ' * (s' i * T) := by
        ring
      rw [e] at h
      exact h
    linarith [hS, hρS, hρU, hUk', hp1, hp2, hβ, hlowB, hsub, hmono]
  · have hρU : ρ * U1 ≤ ρ * Ex1 - θ' * (ρ * Ex1) := by
      have h := mul_le_mul_of_nonpos_left hU1ge hρ0
      have e : ρ * ((1 - θ') * Ex1) = ρ * Ex1 - θ' * (ρ * Ex1) := by ring
      rw [e] at h
      exact h
    have hp1 : 0 ≤ s' i * Ex1 - ρ * Ex1 - θ' * (s' i * Ex1) + θ' * (ρ * Ex1) - s' i * T +
        ρ * T + θ' * (s' i * T) - θ' * (ρ * T) := by
      have hsr : 0 ≤ s' i - ρ := by linarith [hs' i]
      have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) hsr) (sub_nonneg.mpr hδ)
      have e : (1 - θ') * (s' i - ρ) * (Ex1 - T) =
          s' i * Ex1 - ρ * Ex1 - θ' * (s' i * Ex1) + θ' * (ρ * Ex1) - s' i * T + ρ * T +
            θ' * (s' i * T) - θ' * (ρ * T) := by
        ring
      rw [e] at h
      exact h
    have hp2 : 0 ≤ d0 * T - 4 * (ρ * T) + θ' * (ρ * T) - θ' * (s' i * T) := by
      have h := mul_nonneg (sub_nonneg.mpr hρd') hT0
      have e : (d0 - ((4 - θ') * ρ + θ' * s' i)) * T =
          d0 * T - 4 * (ρ * T) + θ' * (ρ * T) - θ' * (s' i * T) := by
        ring
      rw [e] at h
      exact h
    linarith [hS, hρS, hρU, hUk', hp1, hp2, hβ, hlowB, hsub, hmono]

/-- **The lowered net arrival by the next step, at the first site of the bond.** -/
theorem lowArr_le_closed {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {a c : Site3D M}
    (W0 : SU2Group) {i : ι} (hi : i ∈ atF src dst B c) (hua : othF src dst c i = a)
    (s s' μ μ' : ι → ℝ) (hμ' : ∀ k, 0 ≤ μ' k)
    (hq' : ∀ k ∈ atF src dst B a, SNN (Function.update P i (derivative (P i)) k - C (s' k)))
    {θ' : ℝ} (hθ1 : θ' ≤ 1)
    (hθ' : ∀ k ∈ (atF src dst B a).erase i, SNN (C θ' * (P k - C (s' k)) - C (μ' k) * X))
    (Bi : ℝ[X])
    (hB : SNN (Bi - (derivative (derivative (P i)) -
      (X * derivative (P i) - (P i - C (s i))) - C (μ i) * X)))
    (hs'i : 0 ≤ s' i) (ρ d0 : ℝ) (hρq : ρ ≤ (1 - θ') * s' i) (hρd : 4 * ρ ≤ d0)
    (hD0 : SNN (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i)) - C d0)) :
    lowArr P src dst W B a c W0 s μ i ≤
      χ (W0 * holF src W c i) ^ 2 *
          PP (Function.update P i (derivative (P i) - C ρ)) src dst W B +
        1 / 2 * ∑ k ∈ (atF src dst B a).erase i,
          lowArr (Function.update P i (derivative (P i) - C ρ)) src dst W B a a
            (W0 * holF src W c i) s' μ' k +
        TP (Function.update P i Bi) src dst W B a c W0 := by
  have hiB : i ∈ B := (Finset.mem_filter.mp hi).1
  have hat : src i = c ∨ dst i = c := (Finset.mem_filter.mp hi).2
  have hneI : src i ≠ dst i := hne i hiB
  have hiu : i ∈ atF src dst B a := by
    have h := mem_atF_othF src dst hi
    rwa [hua] at h
  have hSB : (atF src dst B a).erase i ⊆ B := fun k hk ↦
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase hk)).1
  have hFk : ∀ k ∈ (atF src dst B a).erase i,
      (Function.update P i (derivative (P i))) k = P k := fun k hk ↦
    Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
  have hqk : ∀ k ∈ (atF src dst B a).erase i, SNN (P k - C (s' k)) := by
    intro k hk
    have h := hq' k (Finset.mem_of_mem_erase hk)
    rw [hFk k hk] at h
    exact h
  have hqi : SNN (derivative (P i) - C (s' i)) := by
    have h := hq' i hiu
    rw [Function.update_self] at h
    exact h
  have hFsnn : ∀ k ∈ B, SNN ((Function.update P i (derivative (P i))) k) :=
    snn_update hP i (hP i hiB).deriv_mem
  have hF1snn : ∀ k ∈ B, SNN ((Function.update P i 1) k) := snn_update hP i SNN.one_mem
  have hS := sum_lowArr_closed_eq (Function.update P i (derivative (P i))) src dst W hne a
    (W0 * holF src W c i) s' μ'
  rw [← Finset.add_sum_erase _ _ hiu, ← Finset.add_sum_erase _ _ hiu] at hS
  have hI : lowArr (Function.update P i (derivative (P i))) src dst W B a a
      (W0 * holF src W c i) s' μ' i =
      2 * TP (Function.update P i (derivative (derivative (P i)))) src dst W B a c W0 -
        TP (Function.update P i
            (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i))))
          src dst W B a a (W0 * holF src W c i) -
        μ' i * TP (Function.update P i X) src dst W B a a (W0 * holF src W c i) := by
    have e : lowArr (Function.update P i (derivative (P i))) src dst W B a
        (othF src dst c i) (W0 * holF src W c i) s' μ' i =
        2 * TP (Function.update P i (derivative (derivative (P i)))) src dst W B a c W0 -
          TP (Function.update P i
              (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i))))
            src dst W B a (othF src dst c i) (W0 * holF src W c i) -
          μ' i * TP (Function.update P i X) src dst W B a (othF src dst c i)
            (W0 * holF src W c i) := by
      unfold lowArr netArrX
      rw [Function.update_self, Function.update_idem, Function.update_idem,
        Function.update_idem, othF_othF src dst hneI hat, holF_othF src dst W hneI,
        mul_inv_cancel_right]
    rw [hua] at e
    exact e
  have hTi : TP (Function.update (Function.update P i (derivative (P i))) i
        ((Function.update P i (derivative (P i))) i - C (s' i) - C (μ' i) * X)) src dst W B a a
        (W0 * holF src W c i) =
      TP (Function.update P i (derivative (P i) - C (s' i))) src dst W B a a
          (W0 * holF src W c i) -
        μ' i * TP (Function.update P i X) src dst W B a a (W0 * holF src W c i) := by
    rw [Function.update_self, Function.update_idem]
    exact TP_update_low P src dst W hiB (derivative (P i) - C (s' i)) (μ' i) a a
      (W0 * holF src W c i)
  have hTq0 : 0 ≤ TP (Function.update P i (derivative (P i) - C (s' i))) src dst W B a a
      (W0 * holF src W c i) := TP_nonneg_snn _ src dst W B (snn_update hP i hqi) _ _ _
  have hF1i : (Function.update P i (1 : ℝ[X])) i = 1 := Function.update_self i _ P
  have hs1i : (Function.update s' i 1) i = 1 := Function.update_self i _ s'
  have hm1i : (Function.update μ' i 0) i = 0 := Function.update_self i _ μ'
  have hS1 := sum_lowArr_closed_eq (Function.update P i 1) src dst W hne a
    (W0 * holF src W c i) (Function.update s' i 1) (Function.update μ' i 0)
  rw [← Finset.add_sum_erase _ _ hiu, ← Finset.add_sum_erase _ _ hiu,
    lowArr_one_self (Function.update P i 1) src dst W hiB hF1i _ _ hs1i hm1i, hF1i, hs1i,
    hm1i, C_1, C_0, zero_mul, sub_self, sub_zero, Function.update_idem,
    TP_update_zero P src dst W hiB, zero_add, zero_add] at hS1
  have hS1a : ∑ k ∈ (atF src dst B a).erase i,
        lowArr (Function.update P i 1) src dst W B a a (W0 * holF src W c i)
          (Function.update s' i 1) (Function.update μ' i 0) k =
      ∑ k ∈ (atF src dst B a).erase i,
        lowArr (Function.update P i 1) src dst W B a a (W0 * holF src W c i) s' μ' k :=
    Finset.sum_congr rfl fun k hk ↦ lowArr_congr _ src dst W B a _ _
      (Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _)
      (Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _)
  have hS1b : ∑ k ∈ (atF src dst B a).erase i,
        TP (Function.update (Function.update P i 1) k
          ((Function.update P i 1) k - C ((Function.update s' i 1) k) -
            C ((Function.update μ' i 0) k) * X)) src dst W B a a (W0 * holF src W c i) =
      ∑ k ∈ (atF src dst B a).erase i,
        TP (Function.update (Function.update P i 1) k (P k - C (s' k) - C (μ' k) * X))
          src dst W B a a (W0 * holF src W c i) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),
        Function.update_of_ne (Finset.ne_of_mem_erase hk),
        Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hS1a, hS1b] at hS1
  have hU1le : ∑ k ∈ (atF src dst B a).erase i,
        TP (Function.update (Function.update P i 1) k (P k - C (s' k) - C (μ' k) * X))
          src dst W B a a (W0 * holF src W c i) ≤
      ∑ k ∈ (atF src dst B a).erase i,
        TP (Function.update (Function.update P i 1) k (P k - C (s' k))) src dst W B a a
          (W0 * holF src W c i) :=
    Finset.sum_le_sum fun k hk ↦ by
      refine TP_update_mono (Function.update P i 1) src dst W hF1snn (hSB hk) ?_ _ _ _
      have e : P k - C (s' k) - (P k - C (s' k) - C (μ' k) * X) = C (μ' k) * X := by ring
      rw [e]
      exact SNN.X_mem.smul (hμ' k)
  have hU1ge : (1 - θ') * ∑ k ∈ (atF src dst B a).erase i,
        TP (Function.update (Function.update P i 1) k (P k - C (s' k))) src dst W B a a
          (W0 * holF src W c i) ≤
      ∑ k ∈ (atF src dst B a).erase i,
        TP (Function.update (Function.update P i 1) k (P k - C (s' k) - C (μ' k) * X))
          src dst W B a a (W0 * holF src W c i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦
      lowered_part_le (Function.update P i 1) src dst W hF1snn (hSB hk) _ _ (hθ' k hk) _ _ _
  have hEx10 : 0 ≤ ∑ k ∈ (atF src dst B a).erase i,
      TP (Function.update (Function.update P i 1) k (P k - C (s' k))) src dst W B a a
        (W0 * holF src W c i) :=
    Finset.sum_nonneg fun k hk ↦ TP_nonneg_snn _ src dst W B
      (snn_update hF1snn k (hqk k hk)) _ _ _
  have hUk : ∑ k ∈ (atF src dst B a).erase i,
        TP (Function.update (Function.update P i (derivative (P i))) k
          ((Function.update P i (derivative (P i))) k - C (s' k) - C (μ' k) * X))
          src dst W B a a (W0 * holF src W c i) ≥
      (1 - θ') * (s' i * ∑ k ∈ (atF src dst B a).erase i,
        TP (Function.update (Function.update P i 1) k (P k - C (s' k))) src dst W B a a
          (W0 * holF src W c i)) := by
    rw [ge_iff_le, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    have hlow := lowered_part_le (Function.update P i (derivative (P i))) src dst W hFsnn
      (hSB hk) (P k - C (s' k)) (μ' k) (hθ' k hk) a a (W0 * holF src W c i)
    have hsp := TP_update_split P src dst W hiB hki (derivative (P i)) (P k - C (s' k)) (s' i) a
      a (W0 * holF src W c i)
    have h0 : 0 ≤ TP (Function.update (Function.update P i (derivative (P i) - C (s' i))) k
        (P k - C (s' k))) src dst W B a a (W0 * holF src W c i) :=
      TP_nonneg_snn _ src dst W B (snn_update (snn_update hP i hqi) k (hqk k hk)) _ _ _
    have hm : (1 - θ') * (s' i * TP (Function.update (Function.update P i 1) k
          (P k - C (s' k))) src dst W B a a (W0 * holF src W c i)) ≤
        (1 - θ') * TP (Function.update (Function.update P i (derivative (P i))) k
          (P k - C (s' k))) src dst W B a a (W0 * holF src W c i) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [hFk k hk]
    linarith
  have hSFa : ∑ k ∈ (atF src dst B a).erase i,
        lowArr (Function.update P i (derivative (P i))) src dst W B a a
          (W0 * holF src W c i) s' μ' k =
      ∑ k ∈ (atF src dst B a).erase i,
          lowArr (Function.update P i (derivative (P i) - C ρ)) src dst W B a a
            (W0 * holF src W c i) s' μ' k +
        ρ * ∑ k ∈ (atF src dst B a).erase i,
          lowArr (Function.update P i 1) src dst W B a a (W0 * holF src W c i) s' μ' k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk ↦
      lowArr_update_split P src dst W hiB (Finset.ne_of_mem_erase hk) _ _ _ _ _ _ _
  have hPP := PP_update_split P src dst W hiB (derivative (P i)) ρ
  have hT0 : 0 ≤ TP (Function.update P i 1) src dst W B a a (W0 * holF src W c i) :=
    TP_nonneg_snn _ src dst W B hF1snn _ _ _
  have hβ : d0 * TP (Function.update P i 1) src dst W B a a (W0 * holF src W c i) ≤
      TP (Function.update P i
          (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i))))
        src dst W B a a (W0 * holF src W c i) := by
    have h1 := TP_update_sub P src dst W hiB
      (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i))) (C d0 * 1) a a
      (W0 * holF src W c i)
    have h2 := TP_update_smul P src dst W hiB d0 1 a a (W0 * holF src W c i)
    have h3 : 0 ≤ TP (Function.update P i
        (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i)) - C d0 * 1))
        src dst W B a a (W0 * holF src W c i) := by
      rw [mul_one]
      exact TP_nonneg_snn _ src dst W B (snn_update hP i hD0) _ _ _
    linarith
  have hlowB := TP_update_low P src dst W hiB
    (derivative (derivative (P i)) - (X * derivative (P i) - (P i - C (s i)))) (μ i) a c W0
  have hsub := TP_update_sub P src dst W hiB (derivative (derivative (P i)))
    (X * derivative (P i) - (P i - C (s i))) a c W0
  have hmono := TP_update_mono P src dst W hP hiB hB a c W0
  have hN : lowArr P src dst W B a c W0 s μ i =
      2 * TP (Function.update P i (derivative (P i))) src dst W B a a
          (W0 * holF src W c i) -
        TP (Function.update P i (X * derivative (P i) - (P i - C (s i)))) src dst W B a c W0 -
        μ i * TP (Function.update P i X) src dst W B a c W0 := by
    unfold lowArr netArrX
    rw [hua]
  rw [hI, hTi, hSFa, hPP] at hS
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = TP (Function.update P i 1) src dst W B a a
      (W0 * holF src W c i) := ⟨_, rfl⟩
  obtain ⟨Ex1, hEx1⟩ : ∃ E : ℝ, E = ∑ k ∈ (atF src dst B a).erase i,
      TP (Function.update (Function.update P i 1) k (P k - C (s' k))) src dst W B a a
        (W0 * holF src W c i) := ⟨_, rfl⟩
  obtain ⟨U1, hU1⟩ : ∃ U : ℝ, U = ∑ k ∈ (atF src dst B a).erase i,
      TP (Function.update (Function.update P i 1) k (P k - C (s' k) - C (μ' k) * X))
        src dst W B a a (W0 * holF src W c i) := ⟨_, rfl⟩
  obtain ⟨S1, hS1v⟩ : ∃ S : ℝ, S = ∑ k ∈ (atF src dst B a).erase i,
      lowArr (Function.update P i 1) src dst W B a a (W0 * holF src W c i) s' μ' k :=
    ⟨_, rfl⟩
  obtain ⟨K1, hK1⟩ : ∃ K : ℝ, K = χ (W0 * holF src W c i) ^ 2 *
      PP (Function.update P i 1) src dst W B := ⟨_, rfl⟩
  have hS1' : S1 = 4 * T - 2 * K1 + U1 := by
    rw [hS1v, hT, hU1, hK1]
    linarith
  rw [← hS1v] at hS
  rw [← hEx1, ← hU1] at hU1le hU1ge
  rw [← hEx1] at hUk hEx10
  rw [← hT] at hβ hT0
  have hρS : ρ * S1 = 4 * (ρ * T) - 2 * (ρ * K1) + ρ * U1 := by
    rw [hS1']
    ring
  have hK : χ (W0 * holF src W c i) ^ 2 * (ρ * PP (Function.update P i 1) src dst W B) =
      ρ * K1 := by
    rw [hK1]
    ring
  have hUk' : s' i * Ex1 - θ' * (s' i * Ex1) ≤
      ∑ k ∈ (atF src dst B a).erase i,
        TP (Function.update (Function.update P i (derivative (P i))) k
          ((Function.update P i (derivative (P i))) k - C (s' k) - C (μ' k) * X))
          src dst W B a a (W0 * holF src W c i) := by
    have e : (1 - θ') * (s' i * Ex1) = s' i * Ex1 - θ' * (s' i * Ex1) := by ring
    rw [← e]
    exact hUk
  have hp2 : 0 ≤ d0 * T - 4 * (ρ * T) := by
    have h := mul_nonneg (sub_nonneg.mpr hρd) hT0
    have e : (d0 - 4 * ρ) * T = d0 * T - 4 * (ρ * T) := by ring
    rw [e] at h
    exact h
  rw [hN]
  rcases le_total 0 ρ with hρ0 | hρ0
  · have hρU : ρ * U1 ≤ ρ * Ex1 := mul_le_mul_of_nonneg_left hU1le hρ0
    have hp1 : 0 ≤ s' i * Ex1 - θ' * (s' i * Ex1) - ρ * Ex1 := by
      have h := mul_nonneg (sub_nonneg.mpr hρq) hEx10
      have e : ((1 - θ') * s' i - ρ) * Ex1 = s' i * Ex1 - θ' * (s' i * Ex1) - ρ * Ex1 := by
        ring
      rw [e] at h
      exact h
    linarith [hS, hρS, hρU, hK, hUk', hp1, hp2, hTq0, hβ, hlowB, hsub, hmono]
  · have hρU : ρ * U1 ≤ ρ * Ex1 - θ' * (ρ * Ex1) := by
      have h := mul_le_mul_of_nonpos_left hU1ge hρ0
      have e : ρ * ((1 - θ') * Ex1) = ρ * Ex1 - θ' * (ρ * Ex1) := by ring
      rw [e] at h
      exact h
    have hp1 : 0 ≤ s' i * Ex1 - ρ * Ex1 - θ' * (s' i * Ex1) + θ' * (ρ * Ex1) := by
      have hsr : 0 ≤ s' i - ρ := by linarith
      have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) hsr) hEx10
      have e : (1 - θ') * (s' i - ρ) * Ex1 =
          s' i * Ex1 - ρ * Ex1 - θ' * (s' i * Ex1) + θ' * (ρ * Ex1) := by
        ring
      rw [e] at h
      exact h
    linarith [hS, hρS, hρU, hK, hUk', hp1, hp2, hTq0, hβ, hlowB, hsub, hmono]

/-! ## Section 5. The branch: the bond with `1` at an index of its site -/

/-- **The bond with `1` at an index of its site, at a site that is not its first site.** -/
theorem four_TP_one_le_open {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*} [DecidableEq ι]
    (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) {a c : Site3D M} (hca : c ≠ a)
    (W0 : SU2Group) {i : ι} (hi : i ∈ atF src dst B c) (s μ : ι → ℝ) (hs : ∀ k, 0 ≤ s k)
    (hq : ∀ k ∈ (atF src dst B c).erase i, SNN (P k - C (s k))) {θ : ℝ} (hθ1 : θ ≤ 1)
    (hθ : ∀ k ∈ (atF src dst B c).erase i, SNN (C θ * (P k - C (s k)) - C (μ k) * X)) :
    (4 - θ) * TP (Function.update P i 1) src dst W B a c W0 ≤
      ∑ k ∈ (atF src dst B c).erase i,
        lowArr (Function.update P i 1) src dst W B a c W0 s μ k := by
  have hiB : i ∈ B := (Finset.mem_filter.mp hi).1
  have hF1snn : ∀ k ∈ B, SNN ((Function.update P i 1) k) := snn_update hP i SNN.one_mem
  have hF1i : (Function.update P i (1 : ℝ[X])) i = 1 := Function.update_self i _ P
  have hs1i : (Function.update s i 1) i = 1 := Function.update_self i _ s
  have hm1i : (Function.update μ i 0) i = 0 := Function.update_self i _ μ
  have hs1 : ∀ k, 0 ≤ (Function.update s i 1) k := by
    intro k
    by_cases hk : k = i
    · rw [hk, Function.update_self]
      exact zero_le_one
    · rw [Function.update_of_ne hk]
      exact hs k
  have hq1 : ∀ k ∈ atF src dst B c,
      SNN ((Function.update P i 1) k - C ((Function.update s i 1) k)) := by
    intro k hk
    by_cases hki : k = i
    · rw [hki, Function.update_self, Function.update_self, C_1, sub_self]
      exact SNN.zero
    · rw [Function.update_of_ne hki, Function.update_of_ne hki]
      exact hq k (Finset.mem_erase.mpr ⟨hki, hk⟩)
  have hθ1' : ∀ k ∈ atF src dst B c,
      SNN (C θ * ((Function.update P i 1) k - C ((Function.update s i 1) k)) -
        C ((Function.update μ i 0) k) * X) := by
    intro k hk
    by_cases hki : k = i
    · rw [hki, Function.update_self, Function.update_self, Function.update_self, C_1, C_0,
        sub_self, mul_zero, zero_mul, sub_zero]
      exact SNN.zero
    · rw [Function.update_of_ne hki, Function.update_of_ne hki, Function.update_of_ne hki]
      exact hθ k (Finset.mem_erase.mpr ⟨hki, hk⟩)
  have h := lowStart_open (Function.update P i 1) src dst W hne hF1snn hca W0
    (Function.update s i 1) (Function.update μ i 0) hs1 hq1 hθ1 hθ1'
  rw [← Finset.add_sum_erase _ _ hi,
    lowArr_one_self (Function.update P i 1) src dst W hiB hF1i _ _ hs1i hm1i, zero_add] at h
  have e : ∑ k ∈ (atF src dst B c).erase i,
        lowArr (Function.update P i 1) src dst W B a c W0 (Function.update s i 1)
          (Function.update μ i 0) k =
      ∑ k ∈ (atF src dst B c).erase i,
        lowArr (Function.update P i 1) src dst W B a c W0 s μ k :=
    Finset.sum_congr rfl fun k hk ↦ lowArr_congr _ src dst W B a _ _
      (Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _)
      (Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _)
  rw [e] at h
  exact h

/-- **The bond with `1` at an index of its site, at its first site.** -/
theorem four_TP_one_le_closed {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {ι : Type*}
    [DecidableEq ι] (P : ι → ℝ[X]) (src dst : ι → Site3D M) (W : ι → SU2Group) {B : Finset ι}
    (hne : ∀ i ∈ B, src i ≠ dst i) (hP : ∀ i ∈ B, SNN (P i)) (a : Site3D M) (W0 : SU2Group)
    {i : ι} (hi : i ∈ atF src dst B a) (s μ : ι → ℝ)
    (hU : ∀ k ∈ (atF src dst B a).erase i, SNN (P k - C (s k) - C (μ k) * X)) :
    4 * TP (Function.update P i 1) src dst W B a a W0 ≤
      2 * χ W0 ^ 2 * PP (Function.update P i 1) src dst W B +
        ∑ k ∈ (atF src dst B a).erase i,
          lowArr (Function.update P i 1) src dst W B a a W0 s μ k := by
  have hiB : i ∈ B := (Finset.mem_filter.mp hi).1
  have hF1snn : ∀ k ∈ B, SNN ((Function.update P i 1) k) := snn_update hP i SNN.one_mem
  have hF1i : (Function.update P i (1 : ℝ[X])) i = 1 := Function.update_self i _ P
  have hs1i : (Function.update s i 1) i = 1 := Function.update_self i _ s
  have hm1i : (Function.update μ i 0) i = 0 := Function.update_self i _ μ
  have hU1 : ∀ k ∈ atF src dst B a,
      SNN ((Function.update P i 1) k - C ((Function.update s i 1) k) -
        C ((Function.update μ i 0) k) * X) := by
    intro k hk
    by_cases hki : k = i
    · rw [hki, Function.update_self, Function.update_self, Function.update_self, C_1, C_0,
        sub_self, zero_mul, sub_zero]
      exact SNN.zero
    · rw [Function.update_of_ne hki, Function.update_of_ne hki, Function.update_of_ne hki]
      exact hU k (Finset.mem_erase.mpr ⟨hki, hk⟩)
  have h := lowStart_closed (Function.update P i 1) src dst W hne hF1snn a W0
    (Function.update s i 1) (Function.update μ i 0) hU1
  rw [← Finset.add_sum_erase _ _ hi,
    lowArr_one_self (Function.update P i 1) src dst W hiB hF1i _ _ hs1i hm1i, zero_add] at h
  have e : ∑ k ∈ (atF src dst B a).erase i,
        lowArr (Function.update P i 1) src dst W B a a W0 (Function.update s i 1)
          (Function.update μ i 0) k =
      ∑ k ∈ (atF src dst B a).erase i,
        lowArr (Function.update P i 1) src dst W B a a W0 s μ k :=
    Finset.sum_congr rfl fun k hk ↦ lowArr_congr _ src dst W B a _ _
      (Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _)
      (Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _)
  rw [e] at h
  exact h

/-! ## Section 6. The links of the slice -/

/-- **The lowered net arrival of a bond through a link of the slice**, at a field. -/
def linkLow {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (P : Link3D M → ℝ[X]) (a c : Site3D M)
    (p : List (Step M)) (s μ : Link3D M → ℝ) (i : Link3D M) (V : Link3D M → SU2Group) : ℝ :=
  linkArrX P a c p s i V - μ i * linkTP (Function.update P i X) a c p V

theorem lowArr_link {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (P : Link3D M → ℝ[X])
    (a c : Site3D M) (p : List (Step M)) (s μ : Link3D M → ℝ) (i : Link3D M)
    (V : Link3D M → SU2Group) :
    lowArr P (fun e : Link3D M ↦ e.1) far V Finset.univ a c (walkVal p V) s μ i =
      linkLow P a c p s μ i V := by
  unfold lowArr linkLow linkTP
  rw [netArrX_link]

theorem continuous_linkLow {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (P : Link3D M → ℝ[X])
    (a c : Site3D M) (p : List (Step M)) (s μ : Link3D M → ℝ) (i : Link3D M) :
    Continuous fun V : Link3D M → SU2Group ↦ linkLow P a c p s μ i V := by
  unfold linkLow
  exact (continuous_linkArrX P a c p s i).sub (continuous_const.mul (continuous_linkTP _ _ _ _))

/-- **The start, for the links of the slice, at a site that is not the first site of the
bond.** -/
theorem linkLow_start_open {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) (P : Link3D M → ℝ[X]) (hP : ∀ e, SNN (P e))
    {a c : Site3D M} (hca : c ≠ a) (p : List (Step M)) (s μ : Link3D M → ℝ)
    (hs : ∀ k, 0 ≤ s k) (hq : ∀ i ∈ atS Finset.univ c, SNN (P i - C (s i))) {θ : ℝ}
    (hθ1 : θ ≤ 1)
    (hθ : ∀ i ∈ atS Finset.univ c, SNN (C θ * (P i - C (s i)) - C (μ i) * X))
    (V : Link3D M → SU2Group) :
    (4 - θ) * linkTP P a c p V ≤ ∑ i ∈ atS Finset.univ c, linkLow P a c p s μ i V := by
  have h := lowStart_open P (fun e : Link3D M ↦ e.1) far V (B := Finset.univ)
    (fun i _ h ↦ hloop i h.symm) (fun i _ ↦ hP i) hca (walkVal p V) s μ hs hq hθ1 hθ
  have e : ∑ i ∈ atS Finset.univ c, linkLow P a c p s μ i V =
      ∑ i ∈ atS Finset.univ c,
        lowArr P (fun e : Link3D M ↦ e.1) far V Finset.univ a c (walkVal p V) s μ i :=
    Finset.sum_congr rfl fun i _ ↦ (lowArr_link P a c p s μ i V).symm
  rw [e]
  exact h

/-- **The start, for the links of the slice, at the first site of the bond.** -/
theorem linkLow_start_closed {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) (P : Link3D M → ℝ[X]) (hP : ∀ e, SNN (P e))
    (a : Site3D M) (p : List (Step M)) (s μ : Link3D M → ℝ)
    (hU : ∀ i ∈ atS Finset.univ a, SNN (P i - C (s i) - C (μ i) * X))
    (V : Link3D M → SU2Group) :
    4 * linkTP P a a p V ≤
      2 * (χ (walkVal p V) ^ 2 * linkPP P V) +
        ∑ i ∈ atS Finset.univ a, linkLow P a a p s μ i V := by
  have h := lowStart_closed P (fun e : Link3D M ↦ e.1) far V (B := Finset.univ)
    (fun i _ h ↦ hloop i h.symm) (fun i _ ↦ hP i) a (walkVal p V) s μ hU
  have e : ∑ i ∈ atS Finset.univ a, linkLow P a a p s μ i V =
      ∑ i ∈ atS Finset.univ a,
        lowArr P (fun e : Link3D M ↦ e.1) far V Finset.univ a a (walkVal p V) s μ i :=
    Finset.sum_congr rfl fun i _ ↦ (lowArr_link P a a p s μ i V).symm
  have e2 : 2 * (χ (walkVal p V) ^ 2 * linkPP P V) =
      2 * χ (walkVal p V) ^ 2 * PP P (fun e : Link3D M ↦ e.1) far V Finset.univ := by
    unfold linkPP
    ring
  rw [e, e2]
  exact h

/-- **The lowered net arrival by the next step, for the links of the slice, at a site that is
not the first site of the bond.** -/
theorem linkLow_le_open {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) (P : Link3D M → ℝ[X]) (hP : ∀ e, SNN (P e))
    {a c : Site3D M} (p : List (Step M)) {i : Link3D M} (hi : i ∈ atS Finset.univ c)
    (hua : oth c i ≠ a) (s s' μ μ' : Link3D M → ℝ) (hs' : ∀ k, 0 ≤ s' k)
    (hμ' : ∀ k, 0 ≤ μ' k)
    (hq' : ∀ k ∈ atS Finset.univ (oth c i),
      SNN (Function.update P i (derivative (P i)) k - C (s' k)))
    {θ' : ℝ} (hθ1 : θ' ≤ 1)
    (hθ' : ∀ k ∈ (atS Finset.univ (oth c i)).erase i,
      SNN (C θ' * (P k - C (s' k)) - C (μ' k) * X))
    (Bi : ℝ[X])
    (hB : SNN (Bi - (derivative (derivative (P i)) -
      (X * derivative (P i) - (P i - C (s i))) - C (μ i) * X)))
    (ρ d0 : ℝ) (hρq : ρ ≤ (1 - θ') * s' i) (hρd : 4 * ρ + θ' * s' i ≤ d0)
    (hρd' : (4 - θ') * ρ + θ' * s' i ≤ d0)
    (hD0 : SNN (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i)) - C d0))
    (V : Link3D M → SU2Group) :
    linkLow P a c p s μ i V ≤
      1 / 2 * ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
          linkLow (Function.update P i (derivative (P i) - C ρ)) a (oth c i)
            (p ++ [(i, stB c i)]) s' μ' k V +
        linkTP (Function.update P i Bi) a c p V := by
  have h := lowArr_le_open P (fun e : Link3D M ↦ e.1) far V (B := Finset.univ)
    (fun i _ h ↦ hloop i h.symm) (fun i _ ↦ hP i) (walkVal p V) hi hua s s' μ μ' hs' hμ' hq'
    hθ1 hθ' Bi hB ρ d0 hρq hρd hρd' hD0
  have e : ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
        linkLow (Function.update P i (derivative (P i) - C ρ)) a (oth c i)
          (p ++ [(i, stB c i)]) s' μ' k V =
      ∑ k ∈ (atS Finset.univ (oth c i)).erase i,
        lowArr (Function.update P i (derivative (P i) - C ρ)) (fun e : Link3D M ↦ e.1) far V
          Finset.univ a (oth c i) (walkVal p V * holL V c i) s' μ' k :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← lowArr_link, walkVal_step]
  rw [← lowArr_link, e]
  exact h

/-- **The lowered net arrival by the next step, for the links of the slice, at the first site
of the bond.** -/
theorem linkLow_le_closed {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) (P : Link3D M → ℝ[X]) (hP : ∀ e, SNN (P e))
    {a c : Site3D M} (p : List (Step M)) {i : Link3D M} (hi : i ∈ atS Finset.univ c)
    (hua : oth c i = a) (s s' μ μ' : Link3D M → ℝ) (hμ' : ∀ k, 0 ≤ μ' k)
    (hq' : ∀ k ∈ atS Finset.univ a, SNN (Function.update P i (derivative (P i)) k - C (s' k)))
    {θ' : ℝ} (hθ1 : θ' ≤ 1)
    (hθ' : ∀ k ∈ (atS Finset.univ a).erase i, SNN (C θ' * (P k - C (s' k)) - C (μ' k) * X))
    (Bi : ℝ[X])
    (hB : SNN (Bi - (derivative (derivative (P i)) -
      (X * derivative (P i) - (P i - C (s i))) - C (μ i) * X)))
    (hs'i : 0 ≤ s' i) (ρ d0 : ℝ) (hρq : ρ ≤ (1 - θ') * s' i) (hρd : 4 * ρ ≤ d0)
    (hD0 : SNN (X * derivative (derivative (P i)) - (derivative (P i) - C (s' i)) - C d0))
    (V : Link3D M → SU2Group) :
    linkLow P a c p s μ i V ≤
      χ (walkVal (p ++ [(i, stB c i)]) V) ^ 2 *
          linkPP (Function.update P i (derivative (P i) - C ρ)) V +
        1 / 2 * ∑ k ∈ (atS Finset.univ a).erase i,
          linkLow (Function.update P i (derivative (P i) - C ρ)) a a
            (p ++ [(i, stB c i)]) s' μ' k V +
        linkTP (Function.update P i Bi) a c p V := by
  have h := lowArr_le_closed P (fun e : Link3D M ↦ e.1) far V (B := Finset.univ)
    (fun i _ h ↦ hloop i h.symm) (fun i _ ↦ hP i) (walkVal p V) hi hua s s' μ μ' hμ' hq' hθ1
    hθ' Bi hB hs'i ρ d0 hρq hρd hD0
  have e : ∑ k ∈ (atS Finset.univ a).erase i,
        linkLow (Function.update P i (derivative (P i) - C ρ)) a a
          (p ++ [(i, stB c i)]) s' μ' k V =
      ∑ k ∈ (atS Finset.univ a).erase i,
        lowArr (Function.update P i (derivative (P i) - C ρ)) (fun e : Link3D M ↦ e.1) far V
          Finset.univ a a (walkVal p V * holL V c i) s' μ' k :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← lowArr_link, walkVal_step]
  rw [← lowArr_link, e, walkVal_step]
  exact h

/-- **The bond with `1` at a link of its site, for the links of the slice, at a site that is
not its first site.** -/
theorem four_linkTP_one_le_open {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) (P : Link3D M → ℝ[X]) (hP : ∀ e, SNN (P e))
    {a c : Site3D M} (hca : c ≠ a) (p : List (Step M)) {i : Link3D M}
    (hi : i ∈ atS Finset.univ c) (s μ : Link3D M → ℝ) (hs : ∀ k, 0 ≤ s k)
    (hq : ∀ k ∈ (atS Finset.univ c).erase i, SNN (P k - C (s k))) {θ : ℝ} (hθ1 : θ ≤ 1)
    (hθ : ∀ k ∈ (atS Finset.univ c).erase i, SNN (C θ * (P k - C (s k)) - C (μ k) * X))
    (V : Link3D M → SU2Group) :
    (4 - θ) * linkTP (Function.update P i 1) a c p V ≤
      ∑ k ∈ (atS Finset.univ c).erase i, linkLow (Function.update P i 1) a c p s μ k V := by
  have h := four_TP_one_le_open P (fun e : Link3D M ↦ e.1) far V (B := Finset.univ)
    (fun i _ h ↦ hloop i h.symm) (fun i _ ↦ hP i) hca (walkVal p V) hi s μ hs hq hθ1 hθ
  have e : ∑ k ∈ (atS Finset.univ c).erase i, linkLow (Function.update P i 1) a c p s μ k V =
      ∑ k ∈ (atS Finset.univ c).erase i,
        lowArr (Function.update P i 1) (fun e : Link3D M ↦ e.1) far V Finset.univ a c
          (walkVal p V) s μ k :=
    Finset.sum_congr rfl fun k _ ↦ (lowArr_link _ a c p s μ k V).symm
  rw [e]
  exact h

/-- **The bond with `1` at a link of its site, for the links of the slice, at its first
site.** -/
theorem four_linkTP_one_le_closed {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) (P : Link3D M → ℝ[X]) (hP : ∀ e, SNN (P e))
    (a : Site3D M) (p : List (Step M)) {i : Link3D M} (hi : i ∈ atS Finset.univ a)
    (s μ : Link3D M → ℝ)
    (hU : ∀ k ∈ (atS Finset.univ a).erase i, SNN (P k - C (s k) - C (μ k) * X))
    (V : Link3D M → SU2Group) :
    4 * linkTP (Function.update P i 1) a a p V ≤
      2 * (χ (walkVal p V) ^ 2 * linkPP (Function.update P i 1) V) +
        ∑ k ∈ (atS Finset.univ a).erase i, linkLow (Function.update P i 1) a a p s μ k V := by
  have h := four_TP_one_le_closed P (fun e : Link3D M ↦ e.1) far V (B := Finset.univ)
    (fun i _ h ↦ hloop i h.symm) (fun i _ ↦ hP i) a (walkVal p V) hi s μ hU
  have e : ∑ k ∈ (atS Finset.univ a).erase i, linkLow (Function.update P i 1) a a p s μ k V =
      ∑ k ∈ (atS Finset.univ a).erase i,
        lowArr (Function.update P i 1) (fun e : Link3D M ↦ e.1) far V Finset.univ a a
          (walkVal p V) s μ k :=
    Finset.sum_congr rfl fun k _ ↦ (lowArr_link _ a a p s μ k V).symm
  have e2 : 2 * (χ (walkVal p V) ^ 2 * linkPP (Function.update P i 1) V) =
      2 * χ (walkVal p V) ^ 2 *
        PP (Function.update P i 1) (fun e : Link3D M ↦ e.1) far V Finset.univ := by
    unfold linkPP
    ring
  rw [e, e2]
  exact h

end

end Aperanton.LoweredNetArrival4D
