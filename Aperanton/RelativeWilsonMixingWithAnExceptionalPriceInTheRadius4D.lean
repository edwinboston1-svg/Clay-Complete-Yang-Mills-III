/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AWidthForTheRetainedWilsonCollarsAtExponentialRadii4D
import Aperanton.RelativeMixingUnderInteriorChangesOfTheWilsonBlock4D

/-!
# A radius cost for exceptions to mixing under the retained Wilson law

Choose the skip budget at the radius under test. The loss of a
square root number of collars controls the number of sites of the
torus, and each additional skip pays an exponential in the coupling.
Together these give an exception of size exp(-c beta sqrt r - e r)
with both c and e positive. The same exceptional set serves all
centres and all inner balls leaving the prescribed margin.

For every remaining retained configuration, prove both the relative
estimate for nonnegative observations and the oscillation estimate
for all signed observations. Both use the width of the first r
lattice spacings, even when some groups are skipped.
-/

namespace Aperanton.RelativeWilsonMixingWithAnExceptionalPriceInTheRadius4D

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe Aperanton.ClayYangMillsDefs
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D
open Aperanton.SeparatedWilsonInsertionsAcrossSelectedAnnuli4D
open Aperanton.RelativeMixingUnderInteriorChangesOfTheWilsonBlock4D
open Aperanton.LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D
open Aperanton.AWidthForTheRetainedWilsonCollarsAtExponentialRadii4D

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "L₂" => su2IsCompactConnectedSimpleLieGroup

variable {N M : Fin 4 → ℕ} [∀ i, NeZero (N i)] [∀ i, NeZero (M i)]
  {a β δ d H ρ : ℝ} {r k I R J : ℕ}

def cost (δ H β : ℝ) (r : ℕ) :=
  Real.exp (-(δ / 2 * β * rounds r + δ / H * r))

/-- Shift a signed observation by its uniform norm. -/
theorem signed {h : ∀ i, N i = 2 * M i} {z : Site4D M} {V : Link4D M → G₂}
    (hp : Relative L₂ a β h z I R (J + 3) V) :
    Pin L₂ a β h z I R J V := by
  intro S _ hS f X hf hx hi U U₀
  have hx₀ : 0 ≤ X := (abs_nonneg _).trans (hx U)
  have h₀ : Measurable (fun W ↦ f W + X) := hf.add measurable_const
  have h₁ (W) : |f W + X| ≤ 2 * X := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hx₀,two_mul]
    exact add_le_add (hx W) le_rfl
  have h₂ (W) : 0 ≤ f W + X := by linarith only [(abs_le.mp (hx W)).1]
  have hv := hp S S hS (fun _ x ↦ x) _ h₀ h₁ h₂
    (fun A B e ↦ congrArg (· + X) (hi A B e)) U U₀
  have hs := (L₂).carrier.continuous_wilsonPlaq
  have hl := (le_abs_self _).trans (abs_stepSetCondExpect_le G₂ hs (a * β) β S h₀ h₁ V U₀)
  have eq (W) := stepSetCondExpect_add G₂ hs (a * β) β S hf
    (show Measurable (fun _ : Link4D N → G₂ ↦ X) from measurable_const) hx (fun _ ↦ le_refl |X|) V W
  rw [eq U,eq U₀,stepSetCondExpect_const G₂ hs,stepSetCondExpect_const G₂ hs,
    add_sub_add_right_eq_sub] at hv
  rw [eq U₀,stepSetCondExpect_const G₂ hs] at hl
  refine hv.trans ((mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq ?_)
  rw [pow_add]
  ring

/-- The admission count pays both the translation multiplicity and
a radius-dependent exponential even when the radius grows faster
than every power of the coupling. -/
theorem skip_cost (hh : 0 < H) (hb : 0 < β) (hd : 0 < δ)
    (hr : ρ ≤ δ / 2 * rounds r)
    (hvol : (Fintype.card (Site4D N) : ℝ) ≤ Real.exp (ρ * β))
    {x : ℝ} (hx : 0 ≤ x) (he : x ≤ Real.exp (-(δ * β))) :
    (Fintype.card (Site4D N) : ℝ) * x ^ (allowance H β r + 1) ≤ cost δ H β r := by
  refine (mul_le_mul hvol (pow_le_pow_left₀ hx he _) (by positivity) (Real.exp_pos _).le).trans ?_
  rw [cost,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  have hu := mul_le_mul_of_nonneg_right (Nat.le_ceil ((r : ℝ) / (H * β)))
    (mul_pos hd hb).le
  rw [show (r : ℝ) / (H * β) * (δ * β) = δ / H * r by field_simp] at hu
  unfold allowance
  push_cast
  linarith only [hu,mul_le_mul_of_nonneg_right hr hb.le,mul_pos hd hb]

theorem width_at_radius {A v L : ℝ} (hA : 0 < A) (hv : 0 < v) (hL : 0 < L)
    (hw : ∀ β : ℝ, 0 < β → ∀ J : ℕ,
      (β * (J + 1 : ℝ)) ^ 20 * v ^ width L β J ≤ 1) :
    ∀ᶠ β : ℝ in atTop, ∀ r R : ℕ, R ≤ r →
      A * β * ((2 * R + 1 : ℕ) : ℝ) ^ 4 * v ^ width L β r ≤ 1 / 16 := by
  filter_upwards [width_volume 1 0 hA hL hw hv,eventually_ge_atTop 1] with β hh hb
  intro r R hr
  have hz : (r : ℝ) + 1 ≤ β * ((r : ℝ) + 1) := le_mul_of_one_le_left (by positivity) hb
  have hg : (r : ℝ) ≤ (β * (r + 1 : ℝ)) ^ 2 :=
    (le_add_of_nonneg_right zero_le_one).trans
      (hz.trans (le_self_pow₀ ((show 1 ≤ (r : ℝ) + 1 by simp).trans hz) (by decide)))
  refine le_trans ?_ (hh r r hg).2
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hr.trans (Nat.le_add_right _ _))) _)) _

theorem selected_discard {τ : ℝ} (ha : 0 < a) (hH : 0 < H) (hδ : 0 < δ)
    (hb : 0 < β) (hρ : ρ ≤ δ / 2 * rounds r)
    (h : ∀ i, N i = 2 * M i) (m : Fin 4 → ℕ) (hm : ∀ i, M i = 2 * m i)
    (hn : ∀ i, β ≤ N i)
    (hv : (Fintype.card (Site4D M) : ℝ) ≤ Real.exp (ρ * β))
    (hx : ((2 * r + 1 : ℕ) : ℝ) ^ 4 * toll (pickupRate a * β - 0) τ ≤
      Real.exp (-(δ * β))) :
    discarded (retainedWeight (M := M) a β N) (fun _ ↦ 1)
      (crowded τ r (allowance H β r + 1)) ≤ cost δ H β r := by
  have hw := retained_control ha h m hm hb.le hn
  have hh := discard_crowded hw
    (bounded_source measurable_const zero_le_one (fun _ ↦ by simp) (f := fun _ ↦ 1))
    (mul_nonneg (pickupRate_pos ha).le hb.le) τ r (allowance H β r + 1)
  rw [Finset.card_empty,pow_zero,one_mul,one_mul] at hh
  exact hh.trans (skip_cost hH hb hδ hρ hv
    (mul_nonneg (by positivity) (toll_pos _ _).le) hx)

/-- The good set simultaneously controls every starting ball and
both the signed and nonnegative insertions. -/
theorem radius_mixing (ha : 0 < a)
    (ha' : a ≤ 1 / (10 ^ 17 * ((L₂).repDim : ℝ) ^ 2))
    (ρ : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    ∃ δ H d : ℝ, 0 < δ ∧ 0 < H ∧ 0 < d ∧
      ∀ᶠ β : ℝ in atTop, ∀ r : ℕ, Real.log β ≤ d * Real.sqrt r →
      (r : ℝ) ≤ Real.exp (δ * β) →
      ∀ {M N : Fin 4 → ℕ} [∀ i, NeZero (M i)] [∀ i, NeZero (N i)]
        (h : ∀ i, N i = 2 * M i) (m : Fin 4 → ℕ), (∀ i, M i = 2 * m i) →
        (∀ i, β ≤ N i) → (Fintype.card (Site4D M) : ℝ) ≤ Real.exp (ρ * β) →
        ∃ E : Set (Link4D M → G₂), IsClosed E ∧
          discarded (retainedWeight (M := M) a β N) (fun _ ↦ 1) E ≤ cost δ H β r ∧
          ∀ V ∉ E, ∀ (z : Site4D M) (I R : ℕ), R ≤ r → q * I + r ≤ q * R →
            Relative L₂ a β h z I R (2 * rounds r + 3) V ∧
            Pin L₂ a β h z I R (2 * rounds r) V := by
  let u := pickupRate a
  have hu : 0 < u := pickupRate_pos ha
  obtain ⟨D,A,v,c,τ,b,_,hA,hv,hv',hc,ht,hb,hpin⟩ := relative_selection L₂ ha ha'
  obtain ⟨L,hL,hw⟩ := log_width hv hv'
  obtain ⟨H,d,hH,hd,hfit⟩ := fit D hL hq
  let δ := min 1 (min (c / 128) (u * τ / 64))
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have h₁ : 128 * δ ≤ c := by
    linarith only [show δ ≤ c / 128 from (min_le_right _ _).trans (min_le_left _ _)]
  have h₂ : 64 * δ ≤ u * τ := by
    linarith only [show δ ≤ u * τ / 64 from (min_le_right _ _).trans (min_le_right _ _)]
  refine ⟨δ,H,d,hδ,hH,hd,?_⟩
  filter_upwards [eventually_ge_atTop b,hfit,width_at_radius hA hv hL hw,
    horizon_rates hδ h₁ h₂ ht,past_log hd (ρ / (δ / 2))] with β hβ hf hwidth hrate hρ
  intro r hr hδr M N _ _ h m hm hn hvol
  have hp : 0 < β := zero_lt_one.trans_le (hb.trans hβ)
  have hs : ρ ≤ δ / 2 * rounds r := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < δ / 2)).mp ((hρ r hr).trans
      (Nat.le_ceil (Real.sqrt r)))
  have hc' : r ≤ horizon δ β := by
    apply (Nat.cast_le (α := ℝ)).mp
    exact (hδr.trans (Real.exp_le_exp.mpr (by linarith only [mul_pos hδ hp] :
      δ * β ≤ 6 * (δ * β)))).trans (Nat.le_ceil _)
  have hf' := hf r hr (hδr.trans (Real.exp_le_exp.mpr
    (mul_le_of_le_one_left hp.le (show δ ≤ 1 from min_le_left _ _))))
  refine ⟨crowded τ r (allowance H β r + 1),crowded_closed _ _ _,
    selected_discard ha hH hδ hp hs h m hm hn hvol ((hrate r hc').2 0
      (half_pos (mul_pos hu hp)).le),?_⟩
  intro V hV z I R hr' hi
  let n := width L β r
  let J := 2 * rounds r + 3
  have hR : I + reach D (allowance H β r) n (J + 1) ≤ R := by
    apply le_of_mul_le_mul_left _ (show 0 < q from hq)
    rw [Nat.mul_add]
    exact (Nat.add_le_add_left hf' _).trans hi
  have hgood := uncrowded (hR.trans hr') hV z
  obtain ⟨idx,h₀,hI,hι,hg,he⟩ := choose_groups z n D (J + 1) I _ hgood
  have hrel : Relative L₂ a β h z I R J V := by
    refine hpin h z hβ n R J idx h₀ hι (fun i hi' ↦ (hg i hi').trans hR)
      (hrate R (hr'.trans hc')).1 (hwidth r R hr') V
      (fun i hi' p hx ↦ smooth_face p ?_) I hI
    exact Finset.disjoint_left.mp (he i hi') hx
  exact ⟨hrel,signed hrel⟩

end
end Aperanton.RelativeWilsonMixingWithAnExceptionalPriceInTheRadius4D
