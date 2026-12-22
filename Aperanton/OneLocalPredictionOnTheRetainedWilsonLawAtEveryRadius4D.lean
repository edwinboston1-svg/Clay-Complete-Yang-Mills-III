/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AWidthForTheRetainedWilsonCollarsAtExponentialRadii4D
import Aperanton.FirstRetainedContributionToTheWilsonShellGains4D

/-!
# One initial Wilson observable on the retained field at all later radii

Pair the posterior mean of the radius-one conditional cube with the
posterior mean of the exterior measurement at r. Both means use the
same retained links and the same kernel. The first one is independent
of the observation radius.

Use a width parameter u dominating a fixed multiple of log β. The
number of contractions is proportional to min(r/u, β). The cost of
their collars fits inside r as soon as r ≥ u². This gives exponential
accuracy throughout the row with no upper restriction on the radius.

-/

namespace Aperanton.OneLocalPredictionOnTheRetainedWilsonLawAtEveryRadius4D

open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D
open Aperanton.EveryLinkOverACoarseWilsonBallFitsItsDoubledFineBall4D
open Aperanton.SeparatedWilsonInsertionsAcrossSelectedAnnuli4D
open Aperanton.AWidthForTheRetainedWilsonCollarsAtExponentialRadii4D (width_bound)
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
  (raw raw_full full_bound shell shell_reads shell_continuous shell_bound shell_patch
    successive gains gains_le gains_room gains_exp log_small)
open Aperanton.SU2StapledNormalizer4D (chi)

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "L₂" => su2IsCompactConnectedSimpleLieGroup
variable {M : ℕ} [NeZero M] {a β u x L δ : ℝ} {r : ℕ}

def depth (β u : ℝ) (r : ℕ) := min ((r : ℝ) / u) β

theorem depth_ge (hu : 1 ≤ u) (hb : u ≤ β) (hr : u ^ 2 ≤ r) : u ≤ depth β u r := by
  rw [sq] at hr
  exact le_min ((le_div_iff₀ (zero_lt_one.trans_le hu)).mpr hr) hb

theorem width_at_depth (hL : 0 < L) {c : ℝ} (hc : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ u : ℝ in atTop, ∀ β ≥ u, Real.log β ≤ d * u →
      ∀ x : ℝ, 1 ≤ x → x ≤ β → (width L β (2 * gains 1024 x) : ℝ) + 9 ≤ c * u := by
  let d := c / (4 * L)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d,hd,?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (40 / c),
    eventually_ge_atTop (Real.log (2 * 1024 + 3) / d)] with u hu hv hw
  intro β hb hβ x hx hxb
  let J := 2 * gains 1024 x
  have hg : (J : ℝ) + 1 ≤ (2 * 1024 + 3) * β :=
    (gains_le (by norm_num : (0:ℝ) < 1024) hx).trans
      (mul_le_mul_of_nonneg_left hxb (by norm_num))
  have hp := zero_lt_one.trans_le (hu.trans hb)
  have hz := Real.log_le_log (by positivity : 0 < (J : ℝ) + 1) hg
  rw [Real.log_mul (by norm_num) hp.ne'] at hz
  have hl : Real.log β + Real.log ((J : ℝ) + 1) ≤ 3 * (d * u) := by
    linarith only [hz,hβ,(div_le_iff₀ hd).mp hw]
  have he : L * d = c / 4 := by unfold d; field_simp
  refine (width_bound hL (hu.trans hb) J).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hl hL.le,
    congrArg (· * u) he,(div_le_iff₀ hc).mp hv]

theorem depth_fits (D B : ℕ) (hL : 0 < L) (hd : 0 < δ) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ u : ℝ in atTop, ∀ β ≥ u, Real.log β ≤ d * u →
      ∀ r : ℕ, u ^ 2 ≤ r →
        let J := 2 * gains 1024 (depth β u r)
        1 ≤ r ∧ (J : ℝ) + 1 ≤ Real.exp (δ * β) ∧
          2 * reach D B (width L β J) J + 1 ≤ r := by
  let C := ((B : ℝ) + 3 * (2 * 1024 + 3) + 1)
  let A := 4 * ((D : ℝ) + 6) * C
  have hc : 0 < C := by unfold C; positivity
  have ha : 0 < A := by unfold A; positivity
  obtain ⟨d, hd', H⟩ := width_at_depth hL (one_div_pos.mpr ha)
  refine ⟨d,hd',?_⟩
  obtain ⟨X,hX⟩ := eventually_atTop.mp (gains_room (by norm_num : (0 : ℝ) < 1024) hd)
  filter_upwards [H,eventually_ge_atTop 1,eventually_ge_atTop X] with u hw hu hv
  intro β hb hβ r hr J
  let x := depth β u r
  have hx := depth_ge hu hb hr
  have hx₁ : 1 ≤ x := hu.trans hx
  have hx' : x ≤ β := min_le_right _ _
  have h₁ : (B : ℝ) + (3 * (J : ℝ) + 1) + 1 ≤ C * x := by
    have hg : (J : ℝ) + 1 ≤ (2 * 1024 + 3) * x := gains_le (by norm_num) hx₁
    unfold C
    linarith only [hg,hx₁,mul_le_mul_of_nonneg_left hx₁ (Nat.cast_nonneg B)]
  have h₂ := hw β hb hβ x hx₁ hx'
  change (width L β J : ℝ) + 9 ≤ 1 / A * u at h₂
  have h := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  have hr₁ : 1 ≤ r := by
    exact_mod_cast (one_le_pow₀ hu (n := 2)).trans hr
  refine ⟨hr₁,hX x (hv.trans hx) β hx',?_⟩
  have h₃ : 4 * (reach D B (width L β J) J : ℝ) ≤ r := by
    unfold reach
    push_cast
    calc
      _ ≤ 4 * ((D : ℝ) + 6) * ((C * x) * (1 / A * u)) := by
        convert mul_le_mul_of_nonneg_left h
          (by positivity : 0 ≤ 4 * ((D : ℝ) + 6)) using 1
        ring
      _ = (A * (1 / A)) * (x * u) := by
        unfold A
        ring
      _ ≤ r := by
        rw [mul_one_div_cancel ha.ne',one_mul]
        exact (le_div_iff₀ (zero_lt_one.trans_le hu)).mp (min_le_left _ _)
  have h₄ : 4 * reach D B (width L β J) J ≤ r := by exact_mod_cast h₃
  omega

def firstPosterior (M : ℕ) [NeZero M] (a β : ℝ) (r : ℕ) :=
  pairMean (cube4 M) a β (shell (2*M) β 1) (shell (2*M) β r)

def exactEnergy (M : ℕ) [NeZero M] (β : ℝ) (r : ℕ) :=
  raw β (Set.univ : Set (Link4D (cube4 (2*M)) → G₂)) r

theorem budget (hx : 0 ≤ x) (hβ : x ≤ β) {y : ℝ} (hy : y ≤ 8) :
    (1 / 2 : ℝ) ^ gains 1024 x * y + 2 * 2 * 2 * Real.exp (-(514 * β)) ≤
      16 * Real.exp (-(514 * x)) := by
  have hg := gains_exp (show 514 ≤ 1024 * Real.log 2 by linarith only [Real.log_two_gt_d9]) hx
  have he := Real.exp_le_exp.mpr (show -(514 * β) ≤ -(514 * x) by linarith only [hβ])
  linarith only [he,hg,mul_le_mul_of_nonneg_left hy
    (show 0 ≤ (1 / 2 : ℝ) ^ gains 1024 x by positivity)]

theorem unit_cross_estimate (ha : 0 < a)
    (ha' : a ≤ 1 / (10 ^ 17 * ((L₂).repDim : ℝ) ^ 2)) (ρ : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ u : ℝ in atTop, ∀ β ≥ u, Real.log β ≤ d * u →
      ∀ (M : ℕ) [NeZero M], (∃ m : ℕ, M = 2 * m) → β ≤ ↑(2 * M : ℕ) →
        (Fintype.card (Site4D (cube4 M)) : ℝ) ≤ Real.exp (ρ * β) →
        ∀ r : ℕ, u ^ 2 ≤ r →
          |exactEnergy M β r - firstPosterior M a β r| ≤
            16 * Real.exp (-(514 * depth β u r)) := by
  obtain ⟨δ,L,D,hδ,hL,_,H⟩ := wilson_relative ha ha'
  obtain ⟨B,hB⟩ := H ρ 514
  obtain ⟨b,hb⟩ := eventually_atTop.mp hB
  obtain ⟨d, hd, h⟩ := depth_fits D B hL hδ
  refine ⟨d, hd, ?_⟩
  filter_upwards [h,eventually_ge_atTop 1,eventually_ge_atTop b] with u hf hu hbu
  intro β hβ hl M _ hm hN hv r hr
  obtain ⟨m,hm⟩ := hm
  let x := depth β u r
  obtain ⟨hr',hj,hc⟩ := hf β hβ hl r hr
  have hh := hb β (hbu.trans hβ) (doubled M) (cube4 m) (fun _ ↦ hm) (fun _ ↦ hN) hv
    0 (gains 1024 x) hj 0 (by rw [Nat.cast_zero]; positivity)
    (ballLinkPred (2 * M) r 0) (fun e he ↦ slice_inside hc e (by simpa using he.2))
    (shell_continuous (2 * M) β 1) (shell_continuous (2 * M) β r)
    (shell_bound β 1) (shell_bound β r) (shell_reads M β (by decide : 1 ≤ 1))
    (shell_patch β r)
  rw [successive _ β hr',raw_full,raw_full] at hh
  have hx := (zero_le_one.trans hu).trans (depth_ge hu hβ hr)
  exact hh.trans (budget hx (min_le_right _ _)
    ((add_le_add (full_bound (2*M) β 1) (full_bound (2*M) β r)).trans_eq (by norm_num)))

end
end Aperanton.OneLocalPredictionOnTheRetainedWilsonLawAtEveryRadius4D
