/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RelativeWilsonMixingWithAnExceptionalPriceInTheRadius4D

/-!
# Shrinking the relative width of the Wilson comparison

Let n be a large integer. Take n^7 on the scale of the power
approximation and allow beta and the outside radius up to 2^n.
At radius r at least n^6 use floor(r / n^4) groups as the unit of
both the mixing and the exceptional estimates. The ratio of the
required collar width to r is at most n^(-2). This is summable
over the n possible doublings with a sum tending to zero.

Under the retained law the same unit pays for every centre and
every cut with the stated margin. All constants for selecting
annuli are those of the one-step Wilson comparison.
-/

namespace Aperanton.ShrinkingWilsonCollarsOnAStretchedExponentialInterval4D

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe Aperanton.ClayYangMillsDefs
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D
open Aperanton.SeparatedWilsonInsertionsAcrossSelectedAnnuli4D
open Aperanton.RelativeMixingUnderInteriorChangesOfTheWilsonBlock4D
open Aperanton.LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D
open Aperanton.AWidthForTheRetainedWilsonCollarsAtExponentialRadii4D (width_bound)
open Aperanton.RelativeWilsonMixingWithAnExceptionalPriceInTheRadius4D (signed width_at_radius)

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "L₂" => su2IsCompactConnectedSimpleLieGroup
variable {N M : Fin 4 → ℕ} [∀ i, NeZero (N i)] [∀ i, NeZero (M i)]
  {a β δ ρ v L : ℝ} {r n k D : ℕ}

def units (n r : ℕ) := r / n ^ 4

def tollAt (n r : ℕ) := (1 / 2 : ℝ) ^ units n r

theorem units_ge (hn : 1 ≤ n) (hr : n ^ 6 ≤ r) : n ^ 2 ≤ units n r :=
  (Nat.le_div_iff_mul_le (by positivity : 0 < n ^ 4)).mpr
    ((pow_add _ 2 4).symm.le.trans hr)

theorem units_cost (n r : ℕ) : units n r * n ^ 4 ≤ r := Nat.div_mul_le_self _ _

theorem toll_pos_at (n r : ℕ) : 0 < tollAt n r := by unfold tollAt; positivity

theorem toll_le (hn : 1 ≤ n) (hr : n ^ 6 ≤ r) :
    tollAt n r ≤ (1 / 2 : ℝ) ^ n :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num)
    ((Nat.le_self_pow (by decide) n).trans (units_ge hn hr))

theorem width_short (hL : 0 < L) (hn : 1 ≤ n) (hb : 1 ≤ β)
    (hu : β ≤ 2 ^ n) (hr : (r : ℝ) ≤ 2 ^ n) :
    (width L β r : ℝ) + 9 ≤ (3 * L + 10) * n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hu' := Real.log_le_log (zero_lt_one.trans_le hb) hu
  have hr' := Real.log_le_log (by positivity : 0 < (r : ℝ) + 1)
    (show (r : ℝ) + 1 ≤ (2 : ℝ) ^ (n + 1) by
      rw [pow_succ]
      linarith only [hr,one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)])
  rw [Real.log_pow] at hu' hr'
  push_cast at hr'
  have hh : Real.log β + Real.log ((r : ℝ) + 1) ≤ 3 * n := by
    linarith only [hu',hr',hn',mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2))
      (show 0 ≤ 2 * (n : ℝ) + 1 by positivity)]
  exact (width_bound hL hb r).trans
    (by linarith only [mul_le_mul_of_nonneg_left hh hL.le,hn'])

theorem short_fit (hL : 0 < L) (hn : 1 ≤ n)
    (hD : ((D : ℝ) + 6) * 64 * (3 * L + 10) ≤ n)
    (hb : 1 ≤ β) (hu : β ≤ 2 ^ n) (hr : n ^ 6 ≤ r) (hr' : (r : ℝ) ≤ 2 ^ n) :
    n ^ 2 * reach D (units n r) (width L β r) (2 * (6 * units n r) + 4) ≤ r := by
  let J := units n r
  have hJ : 1 ≤ J := (one_le_pow₀ hn).trans (units_ge hn hr)
  have h₁ : J + (3 * (2 * (6 * J) + 4) + 1) + 1 ≤ 64 * J := by omega
  have h₂ := width_short hL hn hb hu hr'
  have h₃ : ((D : ℝ) + 6) * 64 * ((width L β r : ℝ) + 9) ≤ (n : ℝ) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left h₂
      (by positivity : 0 ≤ ((D : ℝ) + 6) * 64)).trans ?_
    rw [← mul_assoc,sq]
    exact mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg n)
  have h₄ : (D + 6) * 64 * (width L β r + 9) ≤ n ^ 2 := by exact_mod_cast h₃
  unfold reach
  refine le_trans (Nat.mul_le_mul_left (n ^ 2)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (D + 6) h₁))) ?_
  calc
    _ = J * n ^ 2 * ((D + 6) * 64 * (width L β r + 9)) := by ring
    _ ≤ J * n ^ 2 * n ^ 2 := Nat.mul_le_mul_left _ h₄
    _ = J * n ^ 4 := by ring
    _ ≤ r := units_cost n r

theorem exception_bound {V x : ℝ} (hδ : 0 < δ) (hb : 0 < β)
    (hcost : 16 * Real.log 2 ≤ δ / 2 * β)
    (hρ : ρ ≤ δ / 2 * units n r) (hv : V ≤ Real.exp (ρ * β))
    (hx : 0 ≤ x) (hu : x ≤ Real.exp (-(δ * β))) :
    V * x ^ (units n r + 1) ≤ tollAt n r ^ 16 := by
  refine (mul_le_mul hv (pow_le_pow_left₀ hx hu _) (by positivity) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,← Real.log_le_log_iff
    (Real.exp_pos _) (pow_pos (toll_pos_at n r) _),Real.log_exp,Real.log_pow,
    tollAt,Real.log_pow,Real.log_div (by norm_num) (by norm_num),Real.log_one]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg (units n r)),
    mul_le_mul_of_nonneg_right hρ hb.le,mul_pos hδ hb]

/-- From n on, beta pays for single bad sites at all the widths used here. -/
theorem eventual_cost (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ β : ℝ, (n : ℝ) ^ 2 ≤ β →
      n * Real.log 2 ≤ δ * β ∧ 16 * Real.log 2 ≤ δ / 2 * β ∧
      ρ ≤ δ / 2 * n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (ρ / (δ / 2))),
    tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (32 * Real.log 2 / δ)),eventually_ge_atTop 16] with n h h' hn
  intro β hb
  have h₁ : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : 32 * Real.log 2 ≤ δ * (n : ℝ) := by
    rw [mul_comm δ]
    exact (div_le_iff₀ hδ).mp h'
  have h₃ : 32 * Real.log 2 * n ≤ δ * β := by
    simpa only [mul_assoc,sq] using
      (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg n)).trans
        (show δ * n * n ≤ δ * β by rw [mul_assoc,← sq]; exact mul_le_mul_of_nonneg_left hb hδ.le)
  have hh := mul_le_mul_of_nonneg_left (le_trans (show (1 : ℝ) ≤ 16 by norm_num) h₁)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  refine ⟨by linarith only [h₃,hh,Real.log_pos (by norm_num : (1 : ℝ) < 2)],
    by linarith only [h₃,hh],?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity : 0 < δ / 2)).mp h

theorem mixing (ha : 0 < a)
    (ha' : a ≤ 1 / (10 ^ 17 * ((L₂).repDim : ℝ) ^ 2)) (ρ : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ β : ℝ, (n : ℝ) ^ 2 ≤ β → β ≤ 2 ^ n →
      ∀ r : ℕ, n ^ 6 ≤ r → (r : ℝ) ≤ 2 ^ n →
      ∀ {M N : Fin 4 → ℕ} [∀ i, NeZero (N i)] [∀ i, NeZero (M i)]
        (h : ∀ i, N i = 2 * M i) (m : Fin 4 → ℕ), (∀ i, M i = 2 * m i) →
        (∀ i, β ≤ N i) → (Fintype.card (Site4D M) : ℝ) ≤ Real.exp (ρ * β) →
        ∃ E : Set (Link4D M → G₂), IsClosed E ∧
          discarded (retainedWeight (M := M) a β N) (fun _ ↦ 1) E ≤ tollAt n r ^ 16 ∧
          ∀ V ∉ E, ∀ (z : Site4D M) (I R : ℕ), R ≤ r → n ^ 2 * I + r ≤ n ^ 2 * R →
            Relative L₂ a β h z I R (2 * (6 * units n r) + 3) V ∧
            Pin L₂ a β h z I R (2 * (6 * units n r)) V := by
  let u := pickupRate a
  have hu : 0 < u := pickupRate_pos ha
  obtain ⟨D,A,v,c,τ,b,_,hA,hv,hv',hc,ht,hb,hpin⟩ := relative_selection L₂ ha ha'
  obtain ⟨L,hL,hw⟩ := log_width hv hv'
  let δ := min (c / 128) (u * τ / 64)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have h₁ : 128 * δ ≤ c := by linarith only [show δ ≤ c / 128 from min_le_left _ _]
  have h₂ : 64 * δ ≤ u * τ := by linarith only [show δ ≤ u * τ / 64 from min_le_right _ _]
  obtain ⟨B,hB⟩ := eventually_atTop.mp ((eventually_ge_atTop b).and
    ((width_at_radius hA hv hL hw).and (horizon_rates hδ h₁ h₂ ht)))
  filter_upwards [eventual_cost (ρ := ρ) hδ,eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
      (((D : ℝ) + 6) * 64 * (3 * L + 10)))] with n hc' hn hbn hD
  intro β hb' hbn' r hr hr' M N _ _ h m hm hN hvol
  have hn' : 1 ≤ n := by omega
  have hn'' : (1 : ℝ) ≤ n := by exact_mod_cast hn'
  obtain ⟨hβ,hwidth,hrate⟩ := hB β (hbn.trans ((le_self_pow₀ hn'' (by decide)).trans hb'))
  obtain ⟨hs,hcost,hρ⟩ := hc' β hb'
  have hp : 0 < β := zero_lt_one.trans_le (hb.trans hβ)
  have hf := short_fit hL hn' hD (hb.trans hβ) hbn' hr hr'
  have hcR : r ≤ horizon δ β := by
    have hx : (2 : ℝ) ^ n ≤ Real.exp (6 * (δ * β)) := by
      rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
      linarith only [hs,mul_pos hδ hp]
    exact Nat.cast_le.mp (hr'.trans (hx.trans (Nat.le_ceil _)))
  let J := units n r
  have hdis : discarded (retainedWeight (M := M) a β N) (fun _ ↦ 1)
      (crowded τ r (J + 1)) ≤ tollAt n r ^ 16 := by
    have hw' := retained_control ha h m hm hp.le hN
    have hh := discard_crowded hw'
      (bounded_source measurable_const zero_le_one (fun _ ↦ by simp) (f := fun _ ↦ 1))
      (mul_nonneg (pickupRate_pos ha).le hp.le) τ r (J + 1)
    rw [Finset.card_empty,pow_zero,one_mul,one_mul] at hh
    have hJ : ρ ≤ δ / 2 * units n r :=
      hρ.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
        ((Nat.le_self_pow (by decide) n).trans (units_ge hn' hr))) (by positivity))
    exact hh.trans (exception_bound hδ hp hcost hJ hvol
      (mul_nonneg (by positivity) (toll_pos _ _).le)
      ((hrate r hcR).2 0 (half_pos (mul_pos hu hp)).le))
  refine ⟨_,crowded_closed _ _ _,hdis,?_⟩
  intro V hV z I R hrR hi
  let w := width L β r
  let j := 2 * (6 * J) + 3
  have hR : I + reach D J w (j + 1) ≤ R := by
    apply le_of_mul_le_mul_left _ (show 0 < n ^ 2 by positivity)
    rw [Nat.mul_add]
    exact (Nat.add_le_add_left hf _).trans hi
  have hgood := uncrowded (hR.trans hrR) hV z
  obtain ⟨idx,h₀,hI,hι,hg,he⟩ := choose_groups z w D (j + 1) I _ hgood
  have hrel : Relative L₂ a β h z I R j V := by
    refine hpin h z hβ w R j idx h₀ hι (fun i hi' ↦ (hg i hi').trans hR)
      (hrate R (hrR.trans hcR)).1 (hwidth r R hrR) V
      (fun i hi' p hx ↦ smooth_face p ?_) I hI
    exact Finset.disjoint_left.mp (he i hi') hx
  exact ⟨hrel,signed hrel⟩

end
end Aperanton.ShrinkingWilsonCollarsOnAStretchedExponentialInterval4D
