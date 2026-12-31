/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CommonWilsonSeedAndColdDoublings4D
import Aperanton.WilsonGramVacuumAndTheExactExcitedTrace4D

/-!
# No loss of temporal rate between dyadic Wilson boxes

Keep time L fixed while changing the spatial sides one by one. At the new
spatial size the half-factor for the excited trace pays for all three changes.
The resulting strict slack controls *all* later periods simultaneously in a
single Gram approximation, and hence every nonvacuum Gram eigenvalue.

This is a finite-volume trace and spectral statement. The cutoff threshold may
depend on the spatial slice and coupling. There is no continuum existence claim.
-/

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.TraceRung
open Aperanton.SwapDefectEnlargement Aperanton.BalabanSeamCancellation4D
open Aperanton.WilsonGramVacuum4D Aperanton.OccupiedStrip4D Aperanton.CommonWilsonSeed4D

namespace Aperanton.WilsonBetweenBoxes4D

noncomputable section

local notation "G₂" => SU2Group
local notation "R₂" => su2FundRep

local instance cubeNZ (H : ℕ) [NeZero H] (a : Fin 3) : NeZero (cubeSlice H a) :=
  ⟨(cubeSlice_pos (NeZero.pos H) a).ne'⟩

private theorem one_side {x y ρ : ℝ} (hr : ρ ≤ 2) (hx : 0 ≤ x) (hu : x ≤ 3 / 50)
    (hy : y ≤ ρ * (x + (Real.exp x - 1) ^ 2)) : y ≤ 43 / 20 * x := by
  have he := exp_sub_one_le_lin hx (show x ≤ 1 * x by simp) hu (by norm_num) hx (by norm_num)
  have hs := pow_le_pow_left₀ (sub_nonneg.mpr (Real.one_le_exp hx)) he 2
  have hx2 := mul_le_mul_of_nonneg_left hu hx
  have hρ := mul_le_mul_of_nonneg_right hr (add_nonneg hx (sq_nonneg (Real.exp x - 1)))
  linarith only [hy, hs, hx2, hρ, hx]

variable {L H N : ℕ} {β : ℝ}

/-- Change the three spatial sides. Time is *still L*. -/
theorem fixed_time (hβ : 0 ≤ β) (hL : 0 < L) (hl : L ≤ H) (hu : H ≤ 2 * L)
    (ha : A L β ≤ 1 / 80) :
    et G₂ R₂ β L (cubeSlice H) ≤ 10 * A L β := by
  have hH := hL.trans_le hl
  have h2 := Nat.mul_pos two_pos hH
  have hs := cubeSlice_pos hL
  have ht : ∀ a, 0 < slice1 L H a := update_pos hs 0 h2
  have hv : ∀ a, 0 < slice2 L H a := update_pos ht 1 h2
  have hρ : (H : ℝ) / L ≤ 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < L)]
    exact_mod_cast hu
  have heq : A L β = et G₂ R₂ β L (cubeSlice L) :=
    swapDefect4D_eq_et G₂ R₂ hβ hL
  rw [heq] at ha ⊢
  have h0 := et_nonneg G₂ R₂ hβ _ hs hL
  have h1 : et G₂ R₂ β L (slice1 L H) ≤ 43 / 20 * et G₂ R₂ β L (cubeSlice L) :=
    one_side hρ h0 (by linarith only [ha]) (enl_two_step G₂ R₂ hβ L H hL hl _ 0 hs rfl).1
  have hx := et_nonneg G₂ R₂ hβ _ ht hL
  have h3 : et G₂ R₂ β L (slice2 L H) ≤ 43 / 20 * et G₂ R₂ β L (slice1 L H) :=
    one_side hρ hx (by linarith only [h1, ha])
      (enl_two_step G₂ R₂ hβ L H hL hl _ 1 ht (slice1_one L H)).1
  have hy := et_nonneg G₂ R₂ hβ _ hv hL
  have h4 := (enl_two_step G₂ R₂ hβ L H hL hl _ 2 hv (slice2_two L H)).1
  rw [slice3_eq] at h4
  have h5 := one_side hρ hy (by linarith only [ha, h1, h3]) h4
  linarith only [h0, h1, h3, h5]

theorem fixed_time_excited [NeZero H] (hβ : 0 ≤ β) (hL : 0 < L) (hl : L ≤ H)
    (hu : H ≤ 2 * L) (ha : A L β ≤ 1 / 80) :
    excited G₂ R₂ β (cubeSlice H) L ≤ 6 * A L β := by
  have h0 := CommonWilsonSeed4D.wilson_nonneg hβ L
  have hd := fixed_time hβ hL hl hu ha
  have he0 := et_nonneg G₂ R₂ hβ _ (cubeSlice_pos (NeZero.pos H)) hL
  have he := exp_sub_one_le_lin he0 hd ha (by norm_num) h0 (by norm_num)
  have ht := sub_nonneg.mpr (Real.one_le_exp he0)
  have hb : Real.exp (et G₂ R₂ β L (cubeSlice H)) - 1 ≤ 1 / 7 := by
    linarith only [ha, he]
  have hsq := pow_le_pow_left₀ ht hb 2
  have hmul := mul_le_mul_of_nonneg_left hsq ht
  linarith only [excited_half G₂ R₂ (cubeSlice H) hβ hL, hmul, he, h0]

/-- A common decay rate on the exact partition ratio and on the Gram spectra.
One cutoff threshold works simultaneously for all periods p at least H and
for all nonvacuum indices. -/
structure CubeBound (β : ℝ) (N H : ℕ) [NeZero H] (q : ℝ) : Prop where
  exactTrace : ∀ p : ℕ, H ≤ p →
    excited G₂ R₂ β (cubeSlice H) p ≤ q ^ ((p : ℝ) / N)
  spectrum : ∀ᶠ K : ℕ in atTop,
    (∀ p : ℕ, H ≤ p → normTrace G₂ (cubeSlice H) R₂ β K p - 1 ≤ q ^ ((p : ℝ) / N)) ∧
    ∃ i₀ : SliceMode (cubeSlice H) 2 K,
      gramEig G₂ (cubeSlice H) R₂ β K i₀ = gramTopEig G₂ (cubeSlice H) R₂ β K ∧
      ∀ i, i ≠ i₀ → (gramEig G₂ (cubeSlice H) R₂ β K i /
        gramTopEig G₂ (cubeSlice H) R₂ β K) ^ N < q

private theorem extend {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) (hN : 0 < N)
    {k p : ℕ} (h : x ≤ q ^ (2 ^ k : ℕ)) :
    x ^ ((p : ℝ) / (2 ^ k * N : ℕ)) ≤ q ^ ((p : ℝ) / N) := by
  refine (Real.rpow_le_rpow hx h (by positivity : (0 : ℝ) ≤ (p : ℝ) / (2 ^ k * N : ℕ))).trans ?_
  rw [← Real.rpow_natCast_mul hq.le, Nat.cast_mul, ← mul_div_assoc,
    mul_div_mul_left _ _ (by positivity)]

/-- Any cold box controls all larger spatial sizes without rounding the physical time
up to the new spatial size. -/
theorem all_sizes [NeZero H] (hβ : 0 ≤ β) (hN : 0 < N) (hNH : N ≤ H)
    (hc : A N β ≤ 1 / 80) {q : ℝ} (hq : 0 < q) (hbar : 32 / 5 * A N β ≤ q) :
    CubeBound β N H q := by
  obtain ⟨k, hl, hu⟩ := exists_dyadic N H hN hNH
  rw [pow_succ', mul_assoc] at hu
  let L := 2 ^ k * N
  have hL : 0 < L := Nat.mul_pos (by positivity) hN
  have hs : A L β ≤ 1 / 80 := (stays_cold hβ hc k).trans hc
  have hp := wilson_powers hβ (N := N) (by linarith only [hc]) k
  have hqL : 32 / 5 * A L β ≤ q ^ (2 ^ k : ℕ) :=
    hp.trans (pow_le_pow_left₀
      (mul_nonneg (by norm_num) (CommonWilsonSeed4D.wilson_nonneg hβ N)) hbar _)
  have hstrict : excited G₂ R₂ β (cubeSlice H) L < q ^ (2 ^ k : ℕ) := by
    linarith only [fixed_time_excited hβ hL hl hu.le hs, hqL, pow_pos hq (2 ^ k)]
  constructor
  · intro p hH
    exact (excited_power G₂ R₂ (cubeSlice H) hβ hL (hl.trans hH)).trans
      (extend hq (excited_nonneg G₂ R₂ (cubeSlice H) hβ hL) hN hstrict.le)
  · filter_upwards [(excited_tendsto G₂ R₂ (cubeSlice H) hβ hL).eventually
      (gt_mem_nhds hstrict)] with K hK
    have ht : normTrace G₂ (cubeSlice H) R₂ β K L - 1 < q ^ (2 ^ k : ℕ) := hK
    constructor
    · intro p hH
      exact (normTrace_sub_one_le_rpow G₂ R₂ hβ (cubeSlice H) K hL (hl.trans hH)).trans
        (extend hq (normTrace_facts G₂ R₂ hβ (cubeSlice H) K L).1 hN ht.le)
    · obtain ⟨i₀, hi₀⟩ := exists_gramEig_eq_top G₂ (cubeSlice H) R₂ β K
      refine ⟨i₀, hi₀, fun i hi ↦ ?_⟩
      have hb := gramEig_pow_le_of_normTrace G₂ R₂ hβ (cubeSlice H) K L le_rfl i₀ i hi₀ hi
      have ht0 := gramTopEig_pos G₂ R₂ hβ (cubeSlice H) K
      rw [← div_le_iff₀ (pow_pos ht0 L), ← div_pow] at hb
      apply lt_of_pow_lt_pow_left₀ (2 ^ k) hq.le
      rw [← pow_mul, Nat.mul_comm N]
      exact hb.trans_lt ht

/-- In lattice units this is at least log(125/28)/256 per time step, on every
spatial cube of even side at least 1024, for the whole first coupling interval. -/
theorem first_interval [NeZero H] (hβ : 0 ≤ β) (hu : β ≤ 32957 / 100000) (hH : 512 ≤ H) :
    CubeBound β 512 H ((28 / 125) ^ 2) := by
  have hs := uniform_512 hβ hu
  exact all_sizes hβ (by norm_num) hH (by linarith only [hs]) (by norm_num)
    (by linarith only [hs])

end

end Aperanton.WilsonBetweenBoxes4D
