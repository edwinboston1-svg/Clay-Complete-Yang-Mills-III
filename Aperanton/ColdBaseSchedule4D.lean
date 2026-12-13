/-
  Aperanton/ColdBaseSchedule4D.lean -- Q27 WITH THE SEEDS FIRST: FROM (UNB), A SCHEDULE WHOSE COLD
  BASE HAS ONE PHYSICAL SIZE AT EVERY RUNG, AND THE RATE OF A SHIFT BY THAT SIZE DOES NOT SEE THE
  VOLUME.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 37 (staked before this module, commit 19c30c9750).  Seat iii-6f, 2026-11-17.

  Q27 (`unboundedCold_simultaneous_cold_positive_cube_schedule`) takes the spacings as an input, so
  the physical size of its cold boxes is not bounded by any statement.  Here the spacing is an
  OUTPUT: the base side `nb m` is chosen first and `a_lat m = ℓ / nb m`.
    CS1 `unboundedCold_cold_base_schedule`: from `UnboundedCold` and any `ℓ > 0`, sequences
        `nb, r` and `β_lat` with `N_lat m = 2 * (2 ^ r m * nb m)`, `nb m * a_lat m = ℓ`,
        `a_lat → 0`, `N_lat m * a_lat m → ∞`, `β_lat → ∞`, the base cold at the rung's own
        coupling, and a positive lattice variance of the 24-face cube field at every rung.
    CS2 `dyad_rate_of_cold_base`: a base at the bar gives, at `2 ^ r` times its side,
        `68 A ≤ (17/20) ^ (2 ^ r)` and `(68 A) ^ (R / (2 ^ r nb)) ≤ (17/20) ^ (R / nb)`.
        `rate_of_base_shift`: a shift by `k` base sides has the rate `(17/20) ^ k`, which is
        `e^{−Δ kℓ}` at `Δ = log(20/17)/ℓ` (`exp_neg_gap_mul`).

  WHAT THIS IS NOT.  (UNB).  A cluster bound.  A lower bound for the lattice variance.  The
  four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.VerticalCurvatureConstruct4D
import Aperanton.SliceGapEveryVolume

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory

namespace Aperanton.ColdBaseSchedule4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D Aperanton.W4Bridge
open Aperanton.UnboundedCold Aperanton.VerticalCurvatureConstruct
open Aperanton.ClayMillenniumSpec4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.SliceGapEveryVolume Aperanton.Peristrophe

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## CS2. The rate of a cold base at every doubling -/

/-- **CS2.** A base at the bar: at `2 ^ r` times its side the defect is at most
`(17/20) ^ (2 ^ r) / 68`, and the exponent `2 ^ r` cancels the side `2 ^ r`. -/
theorem dyad_rate_of_cold_base {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β : ℝ} {nb : ℕ}
    (hnb : 0 < nb) (h : swapDefect4D G C.wilsonPlaq β nb ≤ 1 / 80) (r : ℕ) :
    68 * swapDefect4D G C.wilsonPlaq β (2 ^ r * nb) ≤ (17 / 20 : ℝ) ^ (2 ^ r) ∧
      ∀ R : ℕ, (68 * swapDefect4D G C.wilsonPlaq β (2 ^ r * nb)) ^
          ((R : ℝ) / ((2 ^ r * nb : ℕ) : ℝ)) ≤ (17 / 20 : ℝ) ^ ((R : ℝ) / (nb : ℝ)) := by
  have IC := C.interfaceICrit_swapDefect4D
  have h0 := IC.hA_nonneg β nb
  have h1 := dyad_defect_le IC β nb h r
  have hbase : 68 * swapDefect4D G C.wilsonPlaq β nb ≤ 17 / 20 := by linarith
  have h2 : 68 * swapDefect4D G C.wilsonPlaq β (2 ^ r * nb) ≤ (17 / 20 : ℝ) ^ (2 ^ r) :=
    le_trans h1 (pow_le_pow_left₀ (by positivity) hbase _)
  refine ⟨h2, fun R ↦ ?_⟩
  exact rpow_dyad (mul_nonneg (by norm_num) (IC.hA_nonneg _ _)) h2 (by norm_num) hnb R

/-- A shift by `k` base sides: the rate is `(17/20) ^ k`. -/
theorem rate_of_base_shift {nb : ℕ} (hnb : 0 < nb) (k : ℕ) :
    (17 / 20 : ℝ) ^ (((k * nb : ℕ) : ℝ) / (nb : ℝ)) = (17 / 20 : ℝ) ^ k := by
  have hne : (nb : ℝ) ≠ 0 := by exact_mod_cast hnb.ne'
  have e : ((k * nb : ℕ) : ℝ) / (nb : ℝ) = (k : ℝ) := by
    push_cast
    field_simp
  rw [e, Real.rpow_natCast]

/-- The rate `(17/20) ^ k` is `e^{−Δ kℓ}` at `Δ = log(20/17)/ℓ`. -/
theorem exp_neg_gap_mul {ℓ : ℝ} (hℓ : 0 < ℓ) (k : ℕ) :
    Real.exp (-(Real.log (20 / 17) / ℓ) * ((k : ℝ) * ℓ)) = (17 / 20 : ℝ) ^ k := by
  have e : -(Real.log (20 / 17) / ℓ) * ((k : ℝ) * ℓ) = (k : ℝ) * Real.log (17 / 20) := by
    have h1 : Real.log (17 / 20 : ℝ) = -Real.log (20 / 17) := by
      rw [← Real.log_inv]
      norm_num
    rw [h1]
    field_simp
  rw [e, Real.exp_nat_mul, Real.exp_log (by norm_num)]

/-! ## CS1. The schedule -/

/-- **CS1 (Q27 WITH THE SEEDS FIRST).** From `UnboundedCold` and any `ℓ > 0`: a schedule whose
spacing is `ℓ` over the side of a base that is cold at the rung's own coupling. -/
theorem unboundedCold_cold_base_schedule {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (hU : UnboundedCold (swapDefect4D G C.wilsonPlaq)) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (x : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ v : Spacetime4, 0 < (x.1 v).re ∧ v 0 < t₀ + ε) :
    ∃ (nb r : ℕ → ℕ) (N_lat : ℕ → ℕ) (hNe : ∀ m : ℕ, NeZero (N_lat m)) (a_lat β_lat : ℕ → ℝ),
      (∀ m : ℕ, 0 < nb m) ∧
      (∀ m : ℕ, m < r m) ∧
      (∀ m : ℕ, N_lat m = 2 * (2 ^ r m * nb m)) ∧
      (∀ m : ℕ, a_lat m = ℓ / (nb m : ℝ)) ∧
      (∀ m : ℕ, (nb m : ℝ) * a_lat m = ℓ) ∧
      (∀ m : ℕ, 0 < a_lat m) ∧
      (∀ m : ℕ, (m : ℝ) + 1 < β_lat m) ∧
      Tendsto β_lat atTop atTop ∧
      Tendsto a_lat atTop (𝓝 0) ∧
      Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop ∧
      (∀ m : ℕ, swapDefect4D G C.wilsonPlaq (β_lat m) (nb m) ≤ 1 / 80) ∧
      (∀ m : ℕ, 0 < @latVar G _ _ _ _ _ _ _ _
        C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (by intro _; exact hNe m) (a_lat m)
        (plaqCubeCellField C.wilsonPlaq)
        R hR t₀ ht₀ x.1 hbdd hpos) := by
  have hseed : ∀ m : ℕ, ∃ (β₀ : ℝ) (N₀ : ℕ), (m : ℝ) + 1 ≤ β₀ ∧ 0 < N₀ ∧
      swapDefect4D G C.wilsonPlaq β₀ N₀ ≤ 1 / 80 := by
    intro m
    obtain ⟨β₀, hβ₀, N₀, hN₀, hc⟩ := hU ((m : ℝ) + 1)
    exact ⟨β₀, N₀, hβ₀, hN₀, hc⟩
  choose β₀_seq N₀_seq hβ₀_ge hN₀_pos hN₀_cold using hseed
  -- the base: `2 ^ (kb m + 1)` times the seed, larger than `m` and than `2 ℓ / t₀`
  let kb : ℕ → ℕ := fun m ↦ m + ⌈2 * ℓ / t₀⌉₊
  let nb : ℕ → ℕ := fun m ↦ 2 ^ (kb m + 1) * N₀_seq m
  let rr : ℕ → ℕ := fun m ↦ m + ⌈(R + 2 * t₀) / ℓ⌉₊ + 4
  let n_seq : ℕ → ℕ := fun m ↦ 2 ^ rr m * nb m
  let N_lat : ℕ → ℕ := fun m ↦ 2 * n_seq m
  let a_lat : ℕ → ℝ := fun m ↦ ℓ / (nb m : ℝ)
  have hnb_ge : ∀ m : ℕ, kb m + 1 < nb m := by
    intro m
    have h1 : kb m + 1 < 2 ^ (kb m + 1) := Nat.lt_two_pow_self
    exact lt_of_lt_of_le h1 (Nat.le_mul_of_pos_right _ (hN₀_pos m))
  have hnb_pos : ∀ m : ℕ, 0 < nb m := fun m ↦ lt_of_le_of_lt (Nat.zero_le _) (hnb_ge m)
  have hnbR : ∀ m : ℕ, (0 : ℝ) < (nb m : ℝ) := fun m ↦ Nat.cast_pos.mpr (hnb_pos m)
  have ha : ∀ m : ℕ, 0 < a_lat m := fun m ↦ div_pos hℓ (hnbR m)
  have hnba : ∀ m : ℕ, (nb m : ℝ) * a_lat m = ℓ := fun m ↦ by
    show (nb m : ℝ) * (ℓ / (nb m : ℝ)) = ℓ
    rw [← mul_div_assoc]
    exact mul_div_cancel_left₀ ℓ (hnbR m).ne'
  -- the spacing is at most `t₀ / 2`
  have h2 : ∀ m : ℕ, 2 * a_lat m ≤ t₀ := by
    intro m
    have h1 : 2 * ℓ / t₀ ≤ (nb m : ℝ) := by
      have hc : 2 * ℓ / t₀ ≤ (⌈2 * ℓ / t₀⌉₊ : ℝ) := Nat.le_ceil _
      have hk : (⌈2 * ℓ / t₀⌉₊ : ℝ) ≤ (kb m : ℝ) := by
        exact_mod_cast (show ⌈2 * ℓ / t₀⌉₊ ≤ kb m by dsimp [kb]; omega)
      have hn : (kb m : ℝ) ≤ (nb m : ℝ) := by
        exact_mod_cast (show kb m ≤ nb m by have := hnb_ge m; omega)
      linarith
    have h3 : 2 * ℓ ≤ (nb m : ℝ) * t₀ := (div_le_iff₀ ht₀).mp h1
    show 2 * (ℓ / (nb m : ℝ)) ≤ t₀
    rw [← mul_div_assoc, div_le_iff₀ (hnbR m)]
    linarith
  -- the spacings tend to zero
  have ha_zero : Tendsto a_lat atTop (𝓝 0) := by
    have hle : ∀ m : ℕ, a_lat m ≤ ℓ / ((m : ℝ) + 1) := by
      intro m
      have h1 : (m : ℝ) + 1 ≤ (nb m : ℝ) := by
        exact_mod_cast (show m + 1 ≤ nb m by have := hnb_ge m; dsimp [kb] at this; omega)
      exact div_le_div_of_nonneg_left hℓ.le (by positivity) h1
    have hlim : Tendsto (fun m : ℕ ↦ ℓ / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun m ↦ (ha m).le) hle
  -- the half side in physical units is `2 ^ rr m * ℓ`
  have hna : ∀ m : ℕ, (n_seq m : ℝ) * a_lat m = (2 : ℝ) ^ rr m * ℓ := fun m ↦ by
    show ((2 ^ rr m * nb m : ℕ) : ℝ) * a_lat m = (2 : ℝ) ^ rr m * ℓ
    push_cast
    rw [mul_assoc, hnba m]
  have hpow_gt : ∀ m : ℕ, (rr m : ℝ) < (2 : ℝ) ^ rr m := fun m ↦ by
    exact_mod_cast (Nat.lt_two_pow_self : rr m < 2 ^ rr m)
  have hroom : ∀ m : ℕ, R + 2 * t₀ < (n_seq m : ℝ) * a_lat m := by
    intro m
    rw [hna m]
    have hc : (R + 2 * t₀) / ℓ ≤ (⌈(R + 2 * t₀) / ℓ⌉₊ : ℝ) := Nat.le_ceil _
    have hk : (⌈(R + 2 * t₀) / ℓ⌉₊ : ℝ) ≤ (rr m : ℝ) := by
      exact_mod_cast (show ⌈(R + 2 * t₀) / ℓ⌉₊ ≤ rr m by dsimp [rr]; omega)
    have h1 : (R + 2 * t₀) / ℓ < (2 : ℝ) ^ rr m := by linarith [hpow_gt m]
    exact (div_lt_iff₀ hℓ).mp h1
  have hn_ge8 : ∀ m : ℕ, 8 ≤ n_seq m := by
    intro m
    have hpow : 16 ≤ 2 ^ rr m := by
      have hk4 : 4 ≤ rr m := by dsimp [rr]; omega
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ rr m := Nat.pow_le_pow_right (by decide) hk4
    have hmul : 16 ≤ 2 ^ rr m * nb m := hpow.trans (Nat.le_mul_of_pos_right _ (hnb_pos m))
    show 8 ≤ 2 ^ rr m * nb m
    omega
  have hNe : ∀ m : ℕ, NeZero (N_lat m) := fun m ↦
    ⟨by have := hn_ge8 m; show 2 * n_seq m ≠ 0; omega⟩
  have hinst : ∀ m : ℕ, NeZero (N_lat m) := hNe
  have hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop := by
    have hlow : ∀ m : ℕ, (m : ℝ) * ℓ ≤ (N_lat m : ℝ) * a_lat m := by
      intro m
      have e : (N_lat m : ℝ) * a_lat m = 2 * ((n_seq m : ℝ) * a_lat m) := by
        show ((2 * n_seq m : ℕ) : ℝ) * a_lat m = 2 * ((n_seq m : ℝ) * a_lat m)
        push_cast
        ring
      rw [e, hna m]
      have h1 : (m : ℝ) ≤ (rr m : ℝ) := by
        exact_mod_cast (show m ≤ rr m by dsimp [rr]; omega)
      have h3 : (m : ℝ) * ℓ ≤ (2 : ℝ) ^ rr m * ℓ :=
        mul_le_mul_of_nonneg_right (by linarith [hpow_gt m]) hℓ.le
      have h4 : (0 : ℝ) ≤ (2 : ℝ) ^ rr m * ℓ := by positivity
      linarith
    exact tendsto_atTop_mono hlow (tendsto_natCast_atTop_atTop.atTop_mul_const hℓ)
  -- the base is cold on an open interval above the seed coupling
  have hex_eps : ∀ m : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ β : ℝ, β₀_seq m < β → β < β₀_seq m + ε →
      swapDefect4D G C.wilsonPlaq β (nb m) < 1 / 80 := fun m ↦
    carrier_cold_open_interval_of_cold_box C (hN₀_cold m) (kb m)
  choose ε_seq hε_pos hε_cold using hex_eps
  obtain ⟨β_lat, hβ_win, hV⟩ := Aperanton.OneStep4D.carrier_cube_schedule_near C N_lat n_seq
    (fun _ ↦ rfl) hn_ge8 a_lat ha x hR ht₀ hbdd hpos hre htight h2 hroom β₀_seq ε_seq hε_pos
  have hβ_gt : ∀ m : ℕ, (m : ℝ) + 1 < β_lat m := fun m ↦
    lt_of_le_of_lt (hβ₀_ge m) (hβ_win m).1
  have hβ_tend : Tendsto β_lat atTop atTop :=
    tendsto_atTop_mono (fun m ↦ (hβ_gt m).le)
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  exact ⟨nb, rr, N_lat, hNe, a_lat, β_lat, hnb_pos, fun m ↦ by dsimp [rr]; omega,
    fun _ ↦ rfl, fun _ ↦ rfl, hnba, ha, hβ_gt, hβ_tend, ha_zero, hIR,
    fun m ↦ (hε_cold m (β_lat m) (hβ_win m).1 (hβ_win m).2).le, hV⟩

end

end Aperanton.ColdBaseSchedule4D

#print axioms Aperanton.ColdBaseSchedule4D.dyad_rate_of_cold_base
#print axioms Aperanton.ColdBaseSchedule4D.rate_of_base_shift
#print axioms Aperanton.ColdBaseSchedule4D.exp_neg_gap_mul
#print axioms Aperanton.ColdBaseSchedule4D.unboundedCold_cold_base_schedule
