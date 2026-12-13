/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ColdBoxCompanionSpecs4D
import Aperanton.UnboundedColdCouplings4D

/-!
# Periodic Flux-Coldness `UnboundedCold` Bridge & Universal All-`N ≥ 3` `SU(N)` Frustrated Staple
Barrier (`PTFB1`–`PTFB4`)

Unites two complementary Wall-II structural ingredients with strict `Law 51` candor:

1. **`PTFB1` (`su2_cold80_of_neutralCold160_and_fluxSum325`,
   `unboundedCold_of_neutralCold_and_fluxSum_tendsto_zero`):**
   Connects `ColdBoxCompanionSpecs4D.swapDefect4D_le_of_neutralCold_of_fluxSum_le` directly to the
   `1 / 80` coldness bar and `UnboundedCold`: if along `L_k → ∞` the neutral periodic sector
   satisfies `SectorCold 0 (1 / 160)` and `fluxSum(boxHalf4D (L_k k)) → 0`, then
   `UnboundedCold (swapDefect4D G (charPlaq G R))` holds at `β` (`HELD GIVEN` those two open
   periodic-box inputs).
2. **`PTFB2` (`abs_sub_sin_le_one_sub_cos_of_le_two_pi_div_three` — zero open hypotheses):**
   Proves unconditionally for every `|ψ| ≤ 2 * π / 3` that `|ψ - sin ψ| ≤ 1 - cos ψ` by
   splitting `[0, 2 * π / 3]` at `π / 2` (`sin(π / 4) = cos(π / 4)`), where
   `f(u) = (1 - cos u) - (u - sin u)` is nondecreasing on `[0, π / 2]` (`f(0) = 0`) and
   nonincreasing on `[π / 2, 2 * π / 3]` (`f(2 * π / 3) = (3 + √3) / 2 - 2 * π / 3 > 0`).
3. **`PTFB3` (`sun_frustrated_staple_barrier_ge_four`, `su3_frustrated_staple_barrier` — zero open
   hypotheses):**
   Resolves `step04_d1_c_report.md` §7 Open Problem #3 across **all `N ≥ 3`** (`Pass 161`
   `KAT 161.2`): for the `ℤ_N`-frustrated 6-staple sum `3 I_N + 3 e^{-2πi/N} I_N`
   (`det(e^{-iπ/N} U) = -1`, i.e., `∑_i θ_i = (2 m + 1) π`) on `|∑_i sin θ_i| ≤ 1`:
   - For every `N ≥ 4`: `21 / 64 ≤ N * cos(π / N) - ∑_{i : Fin N} cos(θ_i)`;
   - For `N = 3`: `1 / 4 ≤ 3 * cos(π / 3) - ∑_{i : Fin 3} cos(θ_i)` via the exact half-angle
     square `(1 / 2) * (2 sin(θ_{i₀} / 2) - 1)^2 ≥ 2 - √3 > 1 / 4`.
4. **`PTFB4` (`su2_frustrated_staple_zero_foil` — zero open hypotheses):**
   Two-sided `N = 2` (`SU(2)`) control: `2 * cos(π / 2) = 0`, and `θ = ![π, 0]` satisfies
   `θ 0 + θ 1 = π` and `|sin π + sin 0| = 0 ≤ 1` with zero barrier (`0 - (-1 + 1) = 0`).

## What this file does not prove (attribution and candor: `Law 51`, `Reading Log §§62.92–62.93`)
- Trigonometric convexity, Mean Value Theorem monotonicity, and character-sector bounds carry
  `W = 0`.
- While `PTFB3` closes the single-link `SU(N)` (`N ≥ 3`) frustrated-staple barrier gap noted in
  `step04_d1_c_report.md` §7 (#3), the multi-plaquette lattice correlation-to-susceptibility gap
  of `Lane D1` (`Reading Log §§62.92–62.93`), `(UNB)`, `52.8(1)–(3)`, and `CLAY_STATEMENT_4D`
  remain `OPEN`.
- `PTFB1b` (`unboundedCold_of_neutralCold_and_fluxSum_tendsto_zero`) is a reduction: it takes the
  coldness of the neutral sector and the vanishing of the flux sum as its hypothesis `hseq` and
  proves neither. `(UNB)` is not proved by this file.
-/

set_option autoImplicit false

namespace Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.UnboundedCold

noncomputable section

/-! ## Section 1 (`PTFB1`): Periodic Flux-Sum Vanishing to `1 / 80` Coldness & `UnboundedCold` -/

/-- **`PTFB1a` (`su2_cold80_of_neutralCold160_and_fluxSum325` — zero open hypotheses):**
    For `SU(2)` at `0 ≤ β`, `SectorCold 0 (1 / 160)` and `fluxSum ≤ 1 / 325` imply
    `swapDefect4D ≤ 1 / 80`. -/
theorem su2_cold80_of_neutralCold160_and_fluxSum325
    {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    (hB : SectorCold (secH SU2Group su2FundRep β L su2Twist)
      (secF SU2Group su2FundRep β L su2Twist) 0 (1 / 160))
    (hD : fluxSum SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) su2Twist ≤ 1 / 325) :
    swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β L ≤ 1 / 80 := by
  have hswap := swapDefect4D_le_of_neutralCold_of_fluxSum_le SU2Group su2FundRep hβ L
    su2SignTwists (ε := 1 / 160) (η := 1 / 325) (by norm_num) hB hD
  have hlog : Real.log (1 + (1 / 325 : ℝ)) ≤ 1 / 325 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 325)
    linarith
  linarith

/-- **`PTFB1b` (`unboundedCold_of_neutralCold_and_fluxSum_tendsto_zero`):**
    If above every `B` there exist `β ≥ B` (`0 ≤ β`) and `L_seq : ℕ → ℕ` on which
    the neutral sector is cold at `1 / 160` and `fluxSum(boxHalf4D (L_seq k)) → 0`, then
    `UnboundedCold` holds. -/
theorem unboundedCold_of_neutralCold_and_fluxSum_tendsto_zero
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {A : Type*} [AddCommGroup A] [Fintype A]
    {d : ℕ} (R : ContUnitaryRep G d) (T : SignTwists G R A)
    (hseq : ∀ B : ℝ, ∃ (β : ℝ) (L_seq : ℕ → ℕ)
      (hL_nz : ∀ k : ℕ, NeZero (L_seq k)),
      B ≤ β ∧ 0 ≤ β ∧
      (∀ k : ℕ,
        letI := hL_nz k
        SectorCold (secH G R β (L_seq k) T.τ) (secF G R β (L_seq k) T.τ) 0 (1 / 160)) ∧
      Tendsto (fun k : ℕ ↦
        letI := hL_nz k
        fluxSum G (charPlaq G R) β (boxHalf4D (L_seq k)) T.τ) atTop (𝓝 0)) :
    UnboundedCold (swapDefect4D G (charPlaq G R)) := by
  intro B
  obtain ⟨β, L_seq, hL_nz, hB_le, hβ_nn, hB_seq, hD_zero⟩ := hseq B
  have hev_D : ∀ᶠ k : ℕ in atTop,
      (letI := hL_nz k
       fluxSum G (charPlaq G R) β (boxHalf4D (L_seq k)) T.τ) ≤ 1 / 325 :=
    hD_zero.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 325))
  obtain ⟨k, hkD⟩ := hev_D.exists
  let : NeZero (L_seq k) := hL_nz k
  refine ⟨β, hB_le, L_seq k, Nat.pos_of_ne_zero (NeZero.ne (L_seq k)), ?_⟩
  have hswap := swapDefect4D_le_of_neutralCold_of_fluxSum_le G R hβ_nn (L_seq k) T
    (ε := 1 / 160) (η := 1 / 325) (by norm_num) (hB_seq k) hkD
  have hlog : Real.log (1 + (1 / 325 : ℝ)) ≤ 1 / 325 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 325)
    linarith
  linarith

/-! ## Section 2 (`PTFB2`): Sharp Trigonometric Quasiconcavity Bound on `[-2π/3, 2π/3]` -/

private lemma le_of_hasDerivAt_nonneg_ptfb
    {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hnn : ∀ t ∈ Set.Icc a b, 0 ≤ g' t) :
    g a ≤ g b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hlt
      (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg t (Set.Ioo_subset_Icc_self ht)))
    have hc_nn : 0 ≤ g' c := hnn c (Set.Ioo_subset_Icc_self hc_mem)
    have hpos : 0 < b - a := sub_pos.mpr hlt
    rw [eq_div_iff hpos.ne'] at hc_eq
    nlinarith

private lemma one_sub_cos_eq_two_sin_half_sq (u : ℝ) :
    1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
  have h1 : u = 2 * (u / 2) := by ring
  conv_lhs => rw [h1, Real.cos_two_mul']
  linarith [Real.sin_sq_add_cos_sq (u / 2)]

private lemma sin_eq_two_sin_cos_half (u : ℝ) :
    Real.sin u = 2 * Real.sin (u / 2) * Real.cos (u / 2) := by
  have h1 : u = 2 * (u / 2) := by ring
  conv_lhs => rw [h1, Real.sin_two_mul]

/-- **`PTFB2` (`abs_sub_sin_le_one_sub_cos_of_le_two_pi_div_three` — zero open hypotheses):**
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
    · have hu_eq : u = ψ := abs_of_nonneg hpos
      rw [hu_eq]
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
    have h1 : HasDerivAt (fun x ↦ 1 - Real.cos x) (Real.sin t) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t) using 1
      ring
    have h2 : HasDerivAt (fun x ↦ x - Real.sin x) (1 - Real.cos t) t :=
      (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
    exact h1.sub h2
  have hf'_fac : ∀ t : ℝ,
      f' t = 2 * Real.sin (t / 2) * (Real.cos (t / 2) - Real.sin (t / 2)) := fun t ↦ by
    dsimp only [f']
    rw [sin_eq_two_sin_cos_half t, one_sub_cos_eq_two_sin_half_sq t]
    ring
  rcases le_total u (Real.pi / 2) with hle_half | hge_half
  · have hf0_le : f 0 ≤ f u := by
      refine le_of_hasDerivAt_nonneg_ptfb hu_nn (fun t _ ↦ hf_deriv t) fun t ht ↦ ?_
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
      refine le_of_hasDerivAt_nonneg_ptfb (g := fun x ↦ -f x) (g' := fun t ↦ -f' t) hu_ub
        (fun t _ ↦ hneg_deriv t) fun t ht ↦ ?_
      show 0 ≤ -f' t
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

/-! ## Section 3 (`PTFB3`): Universal All-`N ≥ 3` `SU(N)` Frustrated Staple Barrier -/

private lemma odd_int_abs_ge_one (m : ℤ) : (1 : ℝ) ≤ |2 * (m : ℝ) + 1| := by
  rcases le_or_gt 0 m with hm | hm
  · have hm_r : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hm1 : m ≤ -1 := by omega
    have hm_r : (m : ℝ) ≤ -1 := by exact_mod_cast hm1
    rw [abs_of_nonpos (by linarith)]
    linarith

private lemma sum_one_sub_cos_ge_of_det_odd_and_force_le_one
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
      nlinarith [odd_int_abs_ge_one m, Real.pi_pos]
    have hdiff_abs : Real.pi - 1 ≤ |∑ i : Fin N, (θ i - Real.sin (θ i))| := by
      rw [hsum_sub]
      have htr := abs_sub_abs_le_abs_sub (∑ i : Fin N, θ i) (∑ i : Fin N, Real.sin (θ i))
      linarith
    have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    linarith

/-- **`PTFB3a` (`sun_frustrated_staple_barrier_ge_four` — zero open hypotheses):**
    For every `N ≥ 4` and every eigenangle tuple `θ : Fin N → ℝ` (`|θ i| ≤ π`) with
    odd-π sum `∑_i θ_i = (2 m + 1) π` and `|∑_i sin θ_i| ≤ 1`,
    `21 / 64 ≤ N * cos(π / N) - ∑_{i : Fin N} cos(θ_i)`. -/
theorem sun_frustrated_staple_barrier_ge_four
    {N : ℕ} (hN : 4 ≤ N) (θ : Fin N → ℝ) (m : ℤ)
    (hbound : ∀ i : Fin N, |θ i| ≤ Real.pi)
    (hdet : (∑ i : Fin N, θ i) = (2 * (m : ℝ) + 1) * Real.pi)
    (hforce : |∑ i : Fin N, Real.sin (θ i)| ≤ 1) :
    (21 / 64 : ℝ) ≤
      (N : ℝ) * Real.cos (Real.pi / (N : ℝ)) - ∑ i : Fin N, Real.cos (θ i) := by
  have hsum_15 := sum_one_sub_cos_ge_of_det_odd_and_force_le_one θ m hbound hdet hforce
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
    have hcos4 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
    rw [hcos4]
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
      rw [one_sub_cos_eq_two_sin_half_sq]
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

private lemma pos_two_thirds_pi_sum_cos_le_su3
    {u b c : ℝ} (hu_lo : 2 * Real.pi / 3 ≤ u) (hu_hi : u ≤ Real.pi)
    (hsum : u + b + c = Real.pi) :
    Real.cos u + Real.cos b + Real.cos c ≤ (3 / 2 : ℝ) - (1 / 4 : ℝ) := by
  have hbc : b + c = Real.pi - u := by linarith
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
    have h := one_sub_cos_eq_two_sin_half_sq u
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

/-- **`PTFB3b` (`su3_frustrated_staple_barrier` — zero open hypotheses):**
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
      nlinarith [odd_int_abs_ge_one m, Real.pi_pos]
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
        linarith [hbound 0, hbound 1, hbound 2, abs_of_pos Real.pi_pos]
      have hle3 : |2 * (m : ℝ) + 1| ≤ 3 := le_of_mul_le_mul_right hsum_le Real.pi_pos
      have hz3 : |2 * m + 1| ≤ 3 := by
        have hc : ((|2 * m + 1| : ℤ) : ℝ) = |2 * (m : ℝ) + 1| := by
          push_cast [Int.cast_abs]; rfl
        exact_mod_cast (hc.trans_le hle3)
      obtain ⟨hlo, hhi⟩ := abs_le.mp hz3
      omega
    rcases hm_cases with rfl | rfl | rfl | rfl
    · have hsum : θ 0 + θ 1 + θ 2 = Real.pi := by push_cast at hdet; linarith
      obtain ⟨i₀, hi₀⟩ := hsmall
      have key : ∀ u b c : ℝ, 2 * Real.pi / 3 ≤ u → u ≤ Real.pi → u + b + c = Real.pi →
          Real.cos u + Real.cos b + Real.cos c ≤ (3 / 2 : ℝ) - (1 / 4 : ℝ) :=
        fun u b c h1 h2 h3 ↦ pos_two_thirds_pi_sum_cos_le_su3 h1 h2 h3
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
        fun u b c h1 h2 h3 ↦ pos_two_thirds_pi_sum_cos_le_su3 h1 h2 h3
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

/-! ## Section 4 (`PTFB4`): Two-Sided `SU(2)` (`N = 2`) Zero-Barrier Foil -/

/-- **`PTFB4` (`su2_frustrated_staple_zero_foil` — zero open hypotheses):**
    At `N = 2` (`SU(2)`), `2 * cos(π / 2) = 0`, and `θ = ![π, 0]` (`θ 0 + θ 1 = π`,
    `|sin π + sin 0| = 0 ≤ 1`) achieves `2 * cos(π / 2) - (cos π + cos 0) = 0`. -/
theorem su2_frustrated_staple_zero_foil :
    (2 : ℝ) * Real.cos (Real.pi / 2) -
        (Real.cos (![Real.pi, 0] 0) + Real.cos (![Real.pi, 0] 1)) = 0 ∧
      |Real.sin (![Real.pi, 0] 0) + Real.sin (![Real.pi, 0] 1)| ≤ 1 := by
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_pi_div_two, Real.cos_pi,
    Real.sin_pi]

end

end Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
