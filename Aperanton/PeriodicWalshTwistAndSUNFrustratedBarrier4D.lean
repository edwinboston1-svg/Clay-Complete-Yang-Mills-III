/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ColdBoxCompanionSpecs4D

/-!
# Periodic Center-Twist Walsh Reciprocity, 1D Mean-Value Stiffness Envelope, `V1a` Four-Twist Foil,
# and Universal All-`N ≥ 3` `SU(N)` Frustrated Staple Barrier
# (`Aperanton.PeriodicWalshTwistAndSUNFrustratedBarrier4D`, `PWSB1`–`PWSB4`)

100% unconditional (`R6`-compliant, **zero** `SectorCold`, `UnboundedCold`, or conditional
`swapDefect4D` hypotheses) synthesis of Wall-II center-twist identities and `SU(N)` frustrated
staple barriers:

1. **`PWSB1` (`one_add_fluxSum_eq_inv_avg_twistRatio`,
   `su2_one_add_fluxSum_eq_inv_avg_twistRatio` — zero open hypotheses):**
   Proves on every periodic 4-torus `Site4D N` and finite commutative twist group `A` (`τ 0 = 1`)
   the exact Walsh–Hadamard reciprocity identity
   `1 + fluxSum = ((|A|⁻¹) * ∑_{a : A} Zt(τ a) / Z_0)⁻¹` (`8` twists on `SU2Group`).
2. **`PWSB2` (`even_freeEnergy_le_half_stiffness_mul_sq`,
   `v1a_four_dropped_twists_avg_le_half` — zero open hypotheses):**
   Proves via two 1D Mean Value Theorem steps that any smooth curve `f` with `f 0 = 0`, `f' 0 = 0`,
   and `f'' t ≤ K_max` on `[0, T]` satisfies `f T ≤ (K_max / 2) * T ^ 2`, paired with the
   quantitative `V1a` falsifier on `SU2Twists` (`4` vanished twists force average `≤ 1 / 2`).
3. **`PWSB3` (`abs_sub_sin_le_one_sub_cos_of_le_two_pi_div_three`,
   `sun_frustrated_staple_barrier_ge_four`, `su3_frustrated_staple_barrier` — zero open
   hypotheses):**
   Proves `|ψ - sin ψ| ≤ 1 - cos ψ` across `[-2π/3, 2π/3]` and resolves `step04_d1_c_report.md`
   §7 Open Problem #3 across **all `N ≥ 3`** (`Pass 161 KAT 161.2`): under odd-`π` determinant sum
   `∑_i θ_i = (2 m + 1) π` and `|∑_i sin θ_i| ≤ 1`,
   `21 / 64 ≤ N * cos(π / N) - ∑_{i : Fin N} cos(θ_i)` (`N ≥ 4`) and
   `1 / 4 ≤ 3 * cos(π / 3) - ∑_{i : Fin 3} cos(θ_i)` (`N = 3`).
4. **`PWSB4` (`su2_partition_and_frustrated_staple_zero_foil` — zero open hypotheses):**
   Genuine 4D `linkHaar4D SU2Group (boxHalf4D 1)` partition positivity paired with the two-sided
   `N = 2` (`SU(2)`) zero-barrier foil (`θ = ![π, 0]` achieves `2 cos(π / 2) - ∑ cos θ_i = 0`
   at `|sin π + sin 0| = 0 ≤ 1`).


## From which hypotheses
Each statement takes the hypotheses it names.

## Origin
A text of the working directory, compiled against the library and entered on 2026-12-14:
folder `STDLIB/build/aperanton/exothen2/unify/refused_2026-11-25/work`,
file `PeriodicWalshTwistAndSUNFrustratedBarrier4D.lean`.
-/

set_option autoImplicit false

namespace Aperanton.PeriodicWalshTwistAndSUNFrustratedBarrier4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SectorPurity
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.ColdBoxCompanionSpecs4D

noncomputable section

/-! ## Section 1 (`PWSB1`): Exact Walsh Reciprocity `1 + fluxSum = (avg(Zt / Z_0))⁻¹` -/

/-- **`PWSB1a` (`one_add_fluxSum_eq_inv_avg_twistRatio` — zero open hypotheses):**
    Exact algebraic reciprocity between the electric-sector `fluxSum` and the average magnetic
    twist ratio `(|A|⁻¹) * ∑_{a : A} Zt(τ a) / Z_0`. -/
theorem one_add_fluxSum_eq_inv_avg_twistRatio
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {A : Type*} [AddCommGroup A] [Fintype A]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (τ : A → Fin 4 → G) (hτ0 : τ 0 = 1) :
    1 + fluxSum G s β N τ =
      (((Fintype.card A : ℝ)⁻¹) *
        ∑ a : A, Zt G s β N (τ a) / wilsonPartition4D G s β N)⁻¹ := by
  have hs0 := sector_zero_pos G hs β N τ
  have hpart := wilsonPartition4D_eq_sector_mul G hs β N τ hτ0
  have havg_eq : ((Fintype.card A : ℝ)⁻¹) *
        (∑ a : A, Zt G s β N (τ a) / wilsonPartition4D G s β N) =
      sector G s β N τ 0 / wilsonPartition4D G s β N := by
    rw [← Finset.sum_div, ← mul_div_assoc]
    congr 1
    unfold sector
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [AddChar.zero_apply, Complex.one_re, one_mul]
  rw [havg_eq, inv_div, hpart, mul_div_cancel_left₀ _ hs0.ne']

/-- **`PWSB1b` (`su2_one_add_fluxSum_eq_inv_avg_twistRatio` — zero open hypotheses):**
    `SU2Group` specialization (`|SU2Twists| = 8`) on `boxHalf4D L`. -/
theorem su2_one_add_fluxSum_eq_inv_avg_twistRatio
    (β : ℝ) (L : ℕ) [NeZero L] :
    1 + fluxSum SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) su2Twist =
      (((8 : ℝ)⁻¹) * ∑ a : SU2Twists,
        Zt SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) (su2Twist a) /
          wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L))⁻¹ := by
  have h := one_add_fluxSum_eq_inv_avg_twistRatio SU2Group
    (continuous_charPlaq SU2Group su2FundRep) β (boxHalf4D L) su2Twist su2Twist_zero
  rw [card_su2Twists] at h
  push_cast at h
  exact h

/-! ## Section 2 (`PWSB2`): 1D Mean-Value Stiffness Bound & `V1a` Four-Twist Foil -/

private lemma le_of_hasDerivAt_nonneg_pwsb
    {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hnn : ∀ t ∈ Set.Icc a b, 0 ≤ g' t) :
    g a ≤ g b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hlt
      (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hg t (Set.Ioo_subset_Icc_self ht))
    have hc_nn : 0 ≤ g' c := hnn c (Set.Ioo_subset_Icc_self hc_mem)
    have hpos : 0 < b - a := sub_pos.mpr hlt
    rw [eq_div_iff hpos.ne'] at hc_eq
    nlinarith

/-- **`PWSB2a` (`even_freeEnergy_le_half_stiffness_mul_sq` — zero open hypotheses):**
    If `f 0 = 0`, `f' 0 = 0`, and `f'' t ≤ K_max` on `[0, T]` (`0 ≤ T`, `0 ≤ K_max`), then
    `f T ≤ (K_max / 2) * T ^ 2`. -/
theorem even_freeEnergy_le_half_stiffness_mul_sq
    {f f' f'' : ℝ → ℝ} {T K_max : ℝ} (hT : 0 ≤ T) (_hK : 0 ≤ K_max)
    (hf0 : f 0 = 0) (hf'0 : f' 0 = 0)
    (hd1 : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hd2 : ∀ t : ℝ, HasDerivAt f' (f'' t) t)
    (hbdd : ∀ t ∈ Set.Icc 0 T, f'' t ≤ K_max) :
    f T ≤ (K_max / 2) * T ^ 2 := by
  have hf'_ub : ∀ s ∈ Set.Icc 0 T, f' s ≤ K_max * s := by
    intro s hs
    have hg1 : ∀ u : ℝ, HasDerivAt (fun x ↦ K_max * x - f' x) (K_max - f'' u) u := fun u ↦ by
      have hm := (hasDerivAt_id u).const_mul K_max
      rw [mul_one] at hm
      exact hm.sub (hd2 u)
    have hle := le_of_hasDerivAt_nonneg_pwsb
      (g := fun x ↦ K_max * x - f' x) (g' := fun x ↦ K_max - f'' x)
      hs.1 (fun u _ ↦ hg1 u) (fun u hu ↦ sub_nonneg.mpr (hbdd u ⟨hu.1, hu.2.trans hs.2⟩))
    linarith
  have hg2 : ∀ u : ℝ, HasDerivAt (fun x ↦ (K_max / 2) * x ^ 2 - f x) (K_max * u - f' u) u :=
    fun u ↦ by
      have hq : HasDerivAt (fun x : ℝ ↦ (K_max / 2) * x ^ 2) (K_max * u) u := by
        have hp := (hasDerivAt_pow 2 u).const_mul (K_max / 2)
        exact hp.congr_deriv (by push_cast; ring)
      exact hq.sub (hd1 u)
  have hle2 := le_of_hasDerivAt_nonneg_pwsb
    (g := fun x ↦ (K_max / 2) * x ^ 2 - f x) (g' := fun x ↦ K_max * x - f' x)
    hT (fun u _ ↦ hg2 u) (fun u hu ↦ sub_nonneg.mpr (hf'_ub u hu))
  linarith

/-- **`PWSB2b` (`v1a_four_dropped_twists_avg_le_half` — zero open hypotheses):**
    Whenever `4` elements of `SU2Twists` (`|SU2Twists| = 8`) have `r a = 0` and all elements
    satisfy `r a ≤ 1`, the average `(1 / 8) * ∑ a, r a` is at most `1 / 2`. -/
theorem v1a_four_dropped_twists_avg_le_half
    {r : SU2Twists → ℝ}
    (_hr0 : r 0 = 1) (_hr_nonneg : ∀ a, 0 ≤ r a) (hr_le1 : ∀ a, r a ≤ 1)
    (hdrop4 : (Finset.univ.filter (fun a : SU2Twists ↦ r a = 0)).card = 4) :
    (1 / 2 : ℝ) ≥ ((8 : ℝ)⁻¹) * ∑ a : SU2Twists, r a := by
  classical
  set S₀ : Finset SU2Twists := Finset.univ.filter (fun a : SU2Twists ↦ r a = 0)
  set S₁ : Finset SU2Twists := Finset.univ.filter (fun a : SU2Twists ↦ ¬ r a = 0)
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset SU2Twists)
    (fun a : SU2Twists ↦ r a = 0) r
  have hsum0 : ∑ a ∈ S₀, r a = 0 :=
    Finset.sum_eq_zero fun a ha ↦ (Finset.mem_filter.mp ha).2
  have hcard_tot : S₀.card + S₁.card = 8 := by
    have hc := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset SU2Twists)
      (fun a : SU2Twists ↦ r a = 0) (fun _ ↦ (1 : ℕ))
    change (∑ _ ∈ S₀, (1 : ℕ)) + (∑ _ ∈ S₁, (1 : ℕ)) = ∑ _ : SU2Twists, (1 : ℕ) at hc
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, card_su2Twists] at hc
    exact hc
  have hcard1 : S₁.card = 4 := by
    change S₀.card = 4 at hdrop4
    omega
  have hsum1 : ∑ a ∈ S₁, r a ≤ 4 := by
    calc ∑ a ∈ S₁, r a ≤ ∑ _a ∈ S₁, (1 : ℝ) := Finset.sum_le_sum fun a _ ↦ hr_le1 a
      _ = (S₁.card : ℝ) := by simp
      _ = 4 := by rw [hcard1]; norm_num
  have htot : ∑ a : SU2Twists, r a ≤ 4 := by
    change ∑ a ∈ S₀, r a + ∑ a ∈ S₁, r a = ∑ a : SU2Twists, r a at hsplit
    linarith
  linarith

/-! ## Section 3 (`PWSB3`): Sharp Trigonometric Quasiconcavity & All-`N ≥ 3` `SU(N)` Barrier -/

private lemma one_sub_cos_eq_two_sin_half_sq_pwsb (u : ℝ) :
    1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
  have h := Real.sin_sq_eq_half_sub (u / 2)
  have h2u : 2 * (u / 2) = u := by ring
  rw [h2u] at h
  linarith

private lemma sin_eq_two_sin_cos_half_pwsb (u : ℝ) :
    Real.sin u = 2 * Real.sin (u / 2) * Real.cos (u / 2) := by
  have h1 : u = 2 * (u / 2) := by ring
  conv_lhs => rw [h1, Real.sin_two_mul]

/-- **`PWSB3a` (`abs_sub_sin_le_one_sub_cos_of_le_two_pi_div_three` — zero open hypotheses):**
    For every `ψ : ℝ` with `|ψ| ≤ 2 * π / 3`, `|ψ - Real.sin ψ| ≤ 1 - Real.cos ψ`. -/
theorem abs_sub_sin_le_one_sub_cos_of_le_two_pi_div_three
    {ψ : ℝ} (hψ : |ψ| ≤ 2 * Real.pi / 3) :
    |ψ - Real.sin ψ| ≤ 1 - Real.cos ψ := by
  set u : ℝ := |ψ|
  have hu_nn : 0 ≤ u := abs_nonneg ψ
  have hu_ub : u ≤ 2 * Real.pi / 3 := hψ
  have habs_eq : |ψ - Real.sin ψ| = u - Real.sin u := by
    have hsin_le_u : Real.sin u ≤ u := Real.sin_le hu_nn
    rcases le_total 0 ψ with hpos | hneg
    · dsimp only [u]
      rw [abs_of_nonneg hpos]
      exact abs_of_nonneg (sub_nonneg.mpr (Real.sin_le hpos))
    · have hu_neg : u = -ψ := abs_of_nonpos hneg
      have hrew : ψ - Real.sin ψ = -(u - Real.sin u) := by
        rw [hu_neg, Real.sin_neg]; ring
      rw [hrew, abs_neg, abs_of_nonneg (sub_nonneg.mpr hsin_le_u)]
  have hcos_eq : Real.cos ψ = Real.cos u := (Real.cos_abs ψ).symm
  rw [habs_eq, hcos_eq]
  let f : ℝ → ℝ := fun t ↦ (1 - Real.cos t) - (t - Real.sin t)
  let f' : ℝ → ℝ := fun t ↦ Real.sin t - (1 - Real.cos t)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun x ↦ 1 - Real.cos x) (Real.sin t) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x ↦ x - Real.sin x) (1 - Real.cos t) t :=
      (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
    exact h1.sub h2
  have hf'_fac : ∀ t : ℝ,
      f' t = 2 * Real.sin (t / 2) * (Real.cos (t / 2) - Real.sin (t / 2)) := fun t ↦ by
    dsimp only [f']
    rw [sin_eq_two_sin_cos_half_pwsb t, one_sub_cos_eq_two_sin_half_sq_pwsb t]
    ring
  rcases le_total u (Real.pi / 2) with hle_half | hge_half
  · have hf0_le : f 0 ≤ f u := by
      refine le_of_hasDerivAt_nonneg_pwsb (g := f) (g' := f')
        hu_nn (fun t _ ↦ hf_deriv t) fun t ht ↦ ?_
      rw [hf'_fac t]
      have ht_ub : t / 2 ≤ Real.pi / 4 := by linarith [ht.2]
      have ht_nn : 0 ≤ t / 2 := by linarith [ht.1]
      have hsin_nn : 0 ≤ Real.sin (t / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi ht_nn (by linarith [Real.pi_pos])
      have hsin_le : Real.sin (t / 2) ≤ Real.sin (Real.pi / 4) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) ht_ub
      have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos (t / 2) :=
        Real.cos_le_cos_of_nonneg_of_le_pi ht_nn (by linarith [Real.pi_pos]) ht_ub
      rw [Real.sin_pi_div_four] at hsin_le
      rw [Real.cos_pi_div_four] at hcos_ge
      exact mul_nonneg (by linarith) (by linarith)
    have hf0 : f 0 = 0 := by dsimp only [f]; simp
    dsimp only [f] at hf0_le
    linarith
  · have hneg_deriv : ∀ t : ℝ, HasDerivAt (fun x ↦ -f x) (-f' t) t :=
      fun t ↦ (hf_deriv t).neg
    have hfu_ge : -f u ≤ -f (2 * Real.pi / 3) := by
      refine le_of_hasDerivAt_nonneg_pwsb
        (g := fun x ↦ -f x) (g' := fun x ↦ -f' x)
        hu_ub (fun t _ ↦ hneg_deriv t) fun t ht ↦ ?_
      rw [hf'_fac t]
      have ht_lb : Real.pi / 4 ≤ t / 2 := by linarith [ht.1]
      have ht_ub : t / 2 ≤ Real.pi / 3 := by linarith [ht.2]
      have hsin_nn : 0 ≤ Real.sin (t / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have hsin_ge : Real.sin (Real.pi / 4) ≤ Real.sin (t / 2) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos]) ht_lb
      have hcos_le : Real.cos (t / 2) ≤ Real.cos (Real.pi / 4) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos]) ht_lb
      rw [Real.sin_pi_div_four] at hsin_ge
      rw [Real.cos_pi_div_four] at hcos_le
      have hprod_np : 2 * Real.sin (t / 2) * (Real.cos (t / 2) - Real.sin (t / 2)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      linarith
    have hend_pos : 0 ≤ f (2 * Real.pi / 3) := by
      dsimp only [f]
      have hcos_val : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
        have heq : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
        rw [heq, Real.cos_pi_sub, Real.cos_pi_div_three]
      have hsin_val : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
        have heq : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
        rw [heq, Real.sin_pi_sub, Real.sin_pi_div_three]
      rw [hcos_val, hsin_val]
      have hrt3_ge : (1732 / 1000 : ℝ) ≤ Real.sqrt 3 := by
        have hsq : ((1732 / 1000 : ℝ)) ^ 2 ≤ (Real.sqrt 3) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
          norm_num
        have habs := sq_le_sq.mp hsq
        rwa [abs_of_nonneg (by norm_num), abs_of_nonneg (Real.sqrt_nonneg 3)] at habs
      have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
      linarith
    dsimp only [f] at hfu_ge hend_pos
    linarith

private lemma odd_int_abs_ge_one_pwsb (m : ℤ) : (1 : ℝ) ≤ |2 * (m : ℝ) + 1| := by
  rcases le_or_gt 0 m with hm | hm
  · have hm_r : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hm1 : m ≤ -1 := by omega
    have hm_r : (m : ℝ) ≤ -1 := by exact_mod_cast hm1
    rw [abs_of_nonpos (by linarith)]
    linarith

private lemma sum_one_sub_cos_ge_of_det_odd_and_force_le_one_pwsb
    {N : ℕ} (θ : Fin N → ℝ) (m : ℤ)
    (hbound : ∀ i : Fin N, |θ i| ≤ Real.pi)
    (hdet : (∑ i : Fin N, θ i) = (2 * (m : ℝ) + 1) * Real.pi)
    (hforce : |∑ i : Fin N, Real.sin (θ i)| ≤ 1) :
    (3 / 2 : ℝ) ≤ ∑ i : Fin N, (1 - Real.cos (θ i)) := by
  by_cases hbig : ∃ i₀ : Fin N, 2 * Real.pi / 3 ≤ |θ i₀|
  · obtain ⟨i₀, hi₀⟩ := hbig
    have hcos_le : Real.cos (θ i₀) ≤ -(1 / 2 : ℝ) := by
      rw [← Real.cos_abs (θ i₀)]
      have hc := Real.cos_le_cos_of_nonneg_of_le_pi
        (by linarith [Real.pi_pos] : 0 ≤ 2 * Real.pi / 3) (hbound i₀) hi₀
      have hval : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
        have heq : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
        rw [heq, Real.cos_pi_sub, Real.cos_pi_div_three]
      linarith
    have hsingle := Finset.single_le_sum
      (f := fun i : Fin N ↦ 1 - Real.cos (θ i))
      (fun i _ ↦ by linarith [Real.cos_le_one (θ i)]) (Finset.mem_univ i₀)
    linarith
  · push Not at hbig
    have hsum_abs : |∑ i : Fin N, (θ i - Real.sin (θ i))| ≤
        ∑ i : Fin N, (1 - Real.cos (θ i)) := by
      calc |∑ i : Fin N, (θ i - Real.sin (θ i))|
          ≤ ∑ i : Fin N, |θ i - Real.sin (θ i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin N, (1 - Real.cos (θ i)) :=
            Finset.sum_le_sum fun i _ ↦
              abs_sub_sin_le_one_sub_cos_of_le_two_pi_div_three (hbig i).le
    have hsum_sub : (∑ i : Fin N, (θ i - Real.sin (θ i))) =
        (∑ i : Fin N, θ i) - ∑ i : Fin N, Real.sin (θ i) := Finset.sum_sub_distrib _ _
    have hdet_abs : Real.pi ≤ |∑ i : Fin N, θ i| := by
      rw [hdet, abs_mul, abs_of_pos Real.pi_pos]
      nlinarith [odd_int_abs_ge_one_pwsb m, Real.pi_pos]
    have hdiff_abs : Real.pi - 1 ≤ |∑ i : Fin N, (θ i - Real.sin (θ i))| := by
      rw [hsum_sub]
      have htr := abs_sub_abs_le_abs_sub (∑ i : Fin N, θ i) (∑ i : Fin N, Real.sin (θ i))
      linarith
    have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    linarith

/-- **`PWSB3b` (`sun_frustrated_staple_barrier_ge_four` — zero open hypotheses):**
    For every `N ≥ 4` and every eigenangle tuple `θ : Fin N → ℝ` (`|θ i| ≤ π`) with
    odd-`π` sum `∑_i θ_i = (2 m + 1) π` and `|∑_i sin θ_i| ≤ 1`,
    `21 / 64 ≤ N * cos(π / N) - ∑_{i : Fin N} cos(θ_i)`. -/
theorem sun_frustrated_staple_barrier_ge_four
    {N : ℕ} (hN : 4 ≤ N) (θ : Fin N → ℝ) (m : ℤ)
    (hbound : ∀ i : Fin N, |θ i| ≤ Real.pi)
    (hdet : (∑ i : Fin N, θ i) = (2 * (m : ℝ) + 1) * Real.pi)
    (hforce : |∑ i : Fin N, Real.sin (θ i)| ≤ 1) :
    (21 / 64 : ℝ) ≤
      (N : ℝ) * Real.cos (Real.pi / (N : ℝ)) - ∑ i : Fin N, Real.cos (θ i) := by
  have hsum_15 := sum_one_sub_cos_ge_of_det_odd_and_force_le_one_pwsb θ m hbound hdet hforce
  have hrew : (N : ℝ) * Real.cos (Real.pi / (N : ℝ)) - (∑ i : Fin N, Real.cos (θ i)) =
      (∑ i : Fin N, (1 - Real.cos (θ i))) -
        (N : ℝ) * (1 - Real.cos (Real.pi / (N : ℝ))) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [hrew]
  by_cases hN4 : N = 4
  · subst hN4
    push_cast
    rw [Real.cos_pi_div_four]
    have hrt2_ge : (14142 / 10000 : ℝ) ≤ Real.sqrt 2 := by
      have hsq : ((14142 / 10000 : ℝ)) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (by norm_num), abs_of_nonneg (Real.sqrt_nonneg 2)] at habs
    linarith
  · have hN5 : 5 ≤ N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN_ge5 : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN5
    have h1_sub : 1 - Real.cos (Real.pi / (N : ℝ)) ≤ (Real.pi / (N : ℝ)) ^ 2 / 2 := by
      rw [one_sub_cos_eq_two_sin_half_sq_pwsb]
      have hu_nn : 0 ≤ (Real.pi / (N : ℝ)) / 2 := by positivity
      have hsin_le := Real.sin_le hu_nn
      have hsin_nn : 0 ≤ Real.sin ((Real.pi / (N : ℝ)) / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hu_nn (by
          have h1 : (Real.pi / (N : ℝ)) / 2 ≤ Real.pi / 10 := by
            rw [div_div]
            exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
          linarith [Real.pi_pos])
      have hsq : Real.sin ((Real.pi / (N : ℝ)) / 2) ^ 2 ≤ ((Real.pi / (N : ℝ)) / 2) ^ 2 :=
        pow_le_pow_left₀ hsin_nn hsin_le 2
      linarith
    have hN_cost : (N : ℝ) * (1 - Real.cos (Real.pi / (N : ℝ))) ≤ Real.pi ^ 2 / 10 := by
      have hm := mul_le_mul_of_nonneg_left h1_sub hN_pos.le
      have heq : (N : ℝ) * ((Real.pi / (N : ℝ)) ^ 2 / 2) = Real.pi ^ 2 / (2 * (N : ℝ)) := by
        field_simp [hN_pos.ne']
      rw [heq] at hm
      exact hm.trans (div_le_div_of_nonneg_left (sq_nonneg Real.pi) (by norm_num) (by linarith))
    have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
    have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
    nlinarith

private lemma pos_two_thirds_pi_sum_cos_le_su3_pwsb
    {u b c : ℝ} (hu_lo : 2 * Real.pi / 3 ≤ u) (hu_hi : u ≤ Real.pi)
    (hsum : u + b + c = Real.pi) :
    Real.cos u + Real.cos b + Real.cos c ≤ (3 / 2 : ℝ) - (1 / 4 : ℝ) := by
  have hpair : Real.cos b + Real.cos c ≤ 2 * Real.sin (u / 2) := by
    have hid : Real.cos b + Real.cos c =
        2 * Real.cos ((b + c) / 2) * Real.cos ((b - c) / 2) := by
      have hb : b = (b + c) / 2 + (b - c) / 2 := by ring
      have hc : c = (b + c) / 2 - (b - c) / 2 := by ring
      conv_lhs => rw [hb, hc, Real.cos_add, Real.cos_sub]
      ring
    have hcos_half : Real.cos ((b + c) / 2) = Real.sin (u / 2) := by
      have heq : (b + c) / 2 = Real.pi / 2 - u / 2 := by linarith
      rw [heq, Real.cos_pi_div_two_sub]
    have hsin_nn : 0 ≤ Real.sin (u / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith)
    rw [hid, hcos_half]
    have hle1 : Real.cos ((b - c) / 2) ≤ 1 := Real.cos_le_one _
    nlinarith
  set s : ℝ := Real.sin (u / 2)
  have hs_ge : Real.sqrt 3 / 2 ≤ s := by
    dsimp only [s]
    rw [← Real.sin_pi_div_three]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
      (by linarith)
  have hcos_u : Real.cos u = 1 - 2 * s ^ 2 := by
    have h := one_sub_cos_eq_two_sin_half_sq_pwsb u
    dsimp only [s]
    linarith
  have hrt3_ge : (1732 / 1000 : ℝ) ≤ Real.sqrt 3 := by
    have hsq : ((1732 / 1000 : ℝ)) ^ 2 ≤ (Real.sqrt 3) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (by norm_num), abs_of_nonneg (Real.sqrt_nonneg 3)] at habs
  have h2s : (1732 / 1000 : ℝ) - 1 ≤ 2 * s - 1 := by linarith
  have hsq_lb : ((1732 / 1000 : ℝ) - 1) ^ 2 ≤ (2 * s - 1) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) h2s 2
  nlinarith

/-- **`PWSB3c` (`su3_frustrated_staple_barrier` — zero open hypotheses):**
    At `N = 3`, for every eigenangle triple `θ : Fin 3 → ℝ` (`|θ i| ≤ π`) with
    `∑_i θ_i = (2 m + 1) π` and `|∑_i sin θ_i| ≤ 1`,
    `1 / 4 ≤ 3 * cos(π / 3) - ∑_{i : Fin 3} cos(θ_i)`. -/
theorem su3_frustrated_staple_barrier
    (θ : Fin 3 → ℝ) (m : ℤ)
    (hbound : ∀ i : Fin 3, |θ i| ≤ Real.pi)
    (hdet : (∑ i : Fin 3, θ i) = (2 * (m : ℝ) + 1) * Real.pi)
    (hforce : |∑ i : Fin 3, Real.sin (θ i)| ≤ 1) :
    (1 / 4 : ℝ) ≤ (3 : ℝ) * Real.cos (Real.pi / 3) - ∑ i : Fin 3, Real.cos (θ i) := by
  rw [Real.cos_pi_div_three, Fin.sum_univ_three]
  rw [Fin.sum_univ_three] at hdet hforce
  by_cases hsmall : ∀ i : Fin 3, |θ i| ≤ 2 * Real.pi / 3
  · have hsum_abs : |(θ 0 - Real.sin (θ 0)) + (θ 1 - Real.sin (θ 1)) +
          (θ 2 - Real.sin (θ 2))| ≤
        (1 - Real.cos (θ 0)) + (1 - Real.cos (θ 1)) + (1 - Real.cos (θ 2)) := by
      have h0 := abs_sub_sin_le_one_sub_cos_of_le_two_pi_div_three (hsmall 0)
      have h1 := abs_sub_sin_le_one_sub_cos_of_le_two_pi_div_three (hsmall 1)
      have h2 := abs_sub_sin_le_one_sub_cos_of_le_two_pi_div_three (hsmall 2)
      have ht1 := abs_add_le (θ 0 - Real.sin (θ 0) + (θ 1 - Real.sin (θ 1)))
        (θ 2 - Real.sin (θ 2))
      have ht2 := abs_add_le (θ 0 - Real.sin (θ 0)) (θ 1 - Real.sin (θ 1))
      linarith
    have hdet_abs : Real.pi ≤ |θ 0 + θ 1 + θ 2| := by
      rw [hdet, abs_mul, abs_of_pos Real.pi_pos]
      nlinarith [odd_int_abs_ge_one_pwsb m, Real.pi_pos]
    have htr := abs_sub_abs_le_abs_sub (θ 0 + θ 1 + θ 2)
      (Real.sin (θ 0) + Real.sin (θ 1) + Real.sin (θ 2))
    have hrew : (θ 0 + θ 1 + θ 2) - (Real.sin (θ 0) + Real.sin (θ 1) + Real.sin (θ 2)) =
        (θ 0 - Real.sin (θ 0)) + (θ 1 - Real.sin (θ 1)) + (θ 2 - Real.sin (θ 2)) := by ring
    rw [hrew] at htr
    have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    linarith
  · push Not at hsmall
    have hb0 := abs_le.mp (hbound 0)
    have hb1 := abs_le.mp (hbound 1)
    have hb2 := abs_le.mp (hbound 2)
    have hm_cases : m = 0 ∨ m = -1 ∨ m = 1 ∨ m = -2 := by
      have hsum_le : |2 * (m : ℝ) + 1| * Real.pi ≤ 3 * Real.pi := by
        rw [← abs_of_pos Real.pi_pos, ← abs_mul, ← hdet]
        have ht1 := abs_add_le (θ 0 + θ 1) (θ 2)
        have ht2 := abs_add_le (θ 0) (θ 1)
        have hb_sum : |θ 0| + |θ 1| + |θ 2| ≤ 3 * Real.pi := by
          linarith [hbound 0, hbound 1, hbound 2]
        have hpi_abs : |Real.pi| = Real.pi := abs_of_pos Real.pi_pos
        linarith
      have hle3 : |2 * (m : ℝ) + 1| ≤ 3 := le_of_mul_le_mul_right hsum_le Real.pi_pos
      have hz3 : |2 * m + 1| ≤ 3 := by
        have hc : ((|2 * m + 1| : ℤ) : ℝ) = |2 * (m : ℝ) + 1| := by
          push_cast [Int.cast_abs]; rfl
        exact_mod_cast (hc.trans_le hle3)
      obtain ⟨hz_lo, hz_hi⟩ := abs_le.mp hz3
      omega
    rcases hm_cases with rfl | rfl | rfl | rfl
    · have hsum : θ 0 + θ 1 + θ 2 = Real.pi := by push_cast at hdet; linarith
      obtain ⟨i₀, hi₀⟩ := hsmall
      have key : ∀ u b c : ℝ, 2 * Real.pi / 3 ≤ u → u ≤ Real.pi → u + b + c = Real.pi →
          Real.cos u + Real.cos b + Real.cos c ≤ (3 / 2 : ℝ) - (1 / 4 : ℝ) :=
        fun u b c h1 h2 h3 ↦ pos_two_thirds_pi_sum_cos_le_su3_pwsb h1 h2 h3
      fin_cases i₀
      · replace hi₀ : 2 * Real.pi / 3 < |θ 0| := hi₀
        rcases lt_or_ge (θ 0) 0 with hn0 | hp0
        · rw [abs_of_neg hn0] at hi₀
          have hh := key (θ 1) (θ 0) (θ 2) (by linarith [hb2.2]) hb1.2 (by linarith)
          linarith
        · rw [abs_of_nonneg hp0] at hi₀
          have hh := key (θ 0) (θ 1) (θ 2) hi₀.le hb0.2 hsum
          linarith
      · replace hi₀ : 2 * Real.pi / 3 < |θ 1| := hi₀
        rcases lt_or_ge (θ 1) 0 with hn1 | hp1
        · rw [abs_of_neg hn1] at hi₀
          have hh := key (θ 0) (θ 1) (θ 2) (by linarith [hb2.2]) hb0.2 hsum
          linarith
        · rw [abs_of_nonneg hp1] at hi₀
          have hh := key (θ 1) (θ 0) (θ 2) hi₀.le hb1.2 (by linarith)
          linarith
      · replace hi₀ : 2 * Real.pi / 3 < |θ 2| := hi₀
        rcases lt_or_ge (θ 2) 0 with hn2 | hp2
        · rw [abs_of_neg hn2] at hi₀
          have hh := key (θ 0) (θ 1) (θ 2) (by linarith [hb1.2]) hb0.2 hsum
          linarith
        · rw [abs_of_nonneg hp2] at hi₀
          have hh := key (θ 2) (θ 0) (θ 1) hi₀.le hb2.2 (by linarith)
          linarith
    · have hsum : -θ 0 + -θ 1 + -θ 2 = Real.pi := by push_cast at hdet; linarith
      obtain ⟨i₀, hi₀⟩ := hsmall
      have key : ∀ u b c : ℝ, 2 * Real.pi / 3 ≤ u → u ≤ Real.pi → u + b + c = Real.pi →
          Real.cos u + Real.cos b + Real.cos c ≤ (3 / 2 : ℝ) - (1 / 4 : ℝ) :=
        fun u b c h1 h2 h3 ↦ pos_two_thirds_pi_sum_cos_le_su3_pwsb h1 h2 h3
      fin_cases i₀
      · replace hi₀ : 2 * Real.pi / 3 < |θ 0| := hi₀
        rcases lt_or_ge (θ 0) 0 with hn0 | hp0
        · rw [abs_of_neg hn0] at hi₀
          have hh := key (-θ 0) (-θ 1) (-θ 2) hi₀.le (by linarith [hb0.1]) hsum
          simp only [Real.cos_neg] at hh
          linarith
        · rw [abs_of_nonneg hp0] at hi₀
          have hh := key (-θ 1) (-θ 0) (-θ 2) (by linarith [hb2.1]) (by linarith [hb1.1])
            (by linarith)
          simp only [Real.cos_neg] at hh
          linarith
      · replace hi₀ : 2 * Real.pi / 3 < |θ 1| := hi₀
        rcases lt_or_ge (θ 1) 0 with hn1 | hp1
        · rw [abs_of_neg hn1] at hi₀
          have hh := key (-θ 1) (-θ 0) (-θ 2) hi₀.le (by linarith [hb1.1]) (by linarith)
          simp only [Real.cos_neg] at hh
          linarith
        · rw [abs_of_nonneg hp1] at hi₀
          have hh := key (-θ 0) (-θ 1) (-θ 2) (by linarith [hb2.1]) (by linarith [hb0.1])
            hsum
          simp only [Real.cos_neg] at hh
          linarith
      · replace hi₀ : 2 * Real.pi / 3 < |θ 2| := hi₀
        rcases lt_or_ge (θ 2) 0 with hn2 | hp2
        · rw [abs_of_neg hn2] at hi₀
          have hh := key (-θ 2) (-θ 0) (-θ 1) hi₀.le (by linarith [hb2.1]) (by linarith)
          simp only [Real.cos_neg] at hh
          linarith
        · rw [abs_of_nonneg hp2] at hi₀
          have hh := key (-θ 0) (-θ 1) (-θ 2) (by linarith [hb1.1]) (by linarith [hb0.1])
            hsum
          simp only [Real.cos_neg] at hh
          linarith
    · push_cast at hdet
      have heq0 : θ 0 = Real.pi := by linarith
      have heq1 : θ 1 = Real.pi := by linarith
      have heq2 : θ 2 = Real.pi := by linarith
      rw [heq0, heq1, heq2, Real.cos_pi]
      norm_num
    · push_cast at hdet
      have heq0 : θ 0 = -Real.pi := by linarith
      have heq1 : θ 1 = -Real.pi := by linarith
      have heq2 : θ 2 = -Real.pi := by linarith
      rw [heq0, heq1, heq2, Real.cos_neg, Real.cos_pi]
      norm_num

/-! ## Section 4 (`PWSB4`): 4D `SU(2)` Lattice Anchor & `N = 2` Zero-Barrier Foil -/

/-- **`PWSB4` (`su2_partition_and_frustrated_staple_zero_foil` — zero open hypotheses):**
    1. Genuine 4D `linkHaar4D SU2Group (boxHalf4D 1)` partition positivity `0 < wilsonPartition4D`;
    2. Two-sided `N = 2` (`SU(2)`) control: `2 * cos(π / 2) = 0`, and `θ = ![π, 0]` satisfies
       `θ 0 + θ 1 = π` and `|sin π + sin 0| = 0 ≤ 1` with zero barrier (`= 0`). -/
theorem su2_partition_and_frustrated_staple_zero_foil :
    (∀ β : ℝ, 0 < wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D 1)) ∧
    (2 : ℝ) * Real.cos (Real.pi / 2) -
        (Real.cos (![Real.pi, 0] 0) + Real.cos (![Real.pi, 0] 1)) = 0 ∧
    |Real.sin (![Real.pi, 0] 0) + Real.sin (![Real.pi, 0] 1)| ≤ 1 := by
  refine ⟨fun β ↦ wilsonPartition4D_pos SU2Group
      (continuous_charPlaq SU2Group su2FundRep) β (boxHalf4D 1), ?_, ?_⟩
  · simp [Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_pi_div_two, Real.cos_pi]
  · simp [Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_pi]

end

end Aperanton.PeriodicWalshTwistAndSUNFrustratedBarrier4D
