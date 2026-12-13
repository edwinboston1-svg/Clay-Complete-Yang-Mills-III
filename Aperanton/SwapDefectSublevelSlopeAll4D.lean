/-
  Aperanton/SwapDefectSublevelSlopeAll4D.lean -- THE SLOPE–DEFECT REDUCTION AT EVERY COMPACT CONNECTED
  SIMPLE GROUP: A SLOPE BOUND ASKED ONLY WHERE THE DEFECT IS AT MOST `1/75` GIVES THE DOUBLING GAIN
  `1/(1200 K)` OF `lastColdOf`, THE LINEAR GROWTH ALONG THE RUNGS, AND A TERM OF `ColdWithARate`.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 11 (staked before this module, commit 24d873e98e); predictions D8, D9.

  D8.  `general_double_of_le_seventy_five`, `lastColdOf_add_le_double`,
       `general_defect_le_of_sublevel_slope`, `lastColdOf_double_of_sublevel_slope`
       (`lastColdOf G L N + 1/(1200 K) ≤ lastColdOf G L (2N)`),
       `lastColdOf_double_of_sublevel_slope_step` (the step as the variable).
  D9.  `lastColdOf_dyadic_ge`, `lastColdOf_dyadic_ge_const`, `lastColdOf_dyadic_le_rung`,
       `lastColdOf_rung_ge_linear`, `general_coldWithARate_of_sublevel_slope` (one `K` for the sides
       `2^k M` gives a term of `ColdWithARate (swapDefect4D G L.carrier.wilsonPlaq)`),
       `lastColdOf_dyadic_tendsto_of_linear_slopes` (`K_k ≤ c (k + 1)` sends
       `lastColdOf G L (2^k M)` to `+∞`).

  It composes `hasDerivAt_swapDefect4D`, `swapDefect4D_double_of_le_seventy_five`, the stretch of
  `SwapDefectSublevelSlope4D`, and `lastColdOf_bar`, `lastColdOf_pos`, `le_lastColdOf`,
  `lastColdOf_le_far`, `lastColdOf_rung_monotone`, `general_coldWithARate_iff_lastColdOf_linear`
  of `SimpleLieMatrixReduction4D`.

  WHAT THIS IS NOT.  The slope bound.  Every theorem here takes it as `hslope`; no slope of any
  lattice is bounded in this module, at any group.  The four-dimensional continuum gap is not
  proved.  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.SwapDefectSublevelSlope4D
import Aperanton.SimpleLieMatrixReduction4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Aperanton.Klitys

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClayYangMillsDefs Aperanton.ContinuumRungBridge4D
open Aperanton.SimpleLieMatrixReduction4D

section AllGroups

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

/-! ## D8. The doubling gain -/

/-- The doubling law at the bar `1/75` on the plaquette function of `(G, L)`. -/
theorem general_double_of_le_seventy_five (β : ℝ) (N : ℕ)
    (h : swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 75) :
    swapDefect4D G L.carrier.wilsonPlaq β (2 * N) ≤ 1 / 80 :=
  swapDefect4D_double_of_le_seventy_five G L.carrier.rep β N h

/-- One coupling: a defect of at most `1/75` at `lastColdOf G L N + δ` puts that coupling below
the last cold coupling of the doubled side. -/
theorem lastColdOf_add_le_double {N : ℕ} (hN : 0 < N) {δ : ℝ}
    (h : swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L N + δ) N ≤ 1 / 75) :
    lastColdOf G L N + δ ≤ lastColdOf G L (2 * N) :=
  le_lastColdOf G L (Nat.mul_pos two_pos hN) (general_double_of_le_seventy_five G L _ N h)

/-- **THE DEFECT STAYS UNDER `1/75` FOR A STRETCH `1/(1200 K)`**, at every simple group. -/
theorem general_defect_le_of_sublevel_slope {N : ℕ} (hN : 0 < N) {K : ℝ} (hK : 0 < K)
    (hslope : ∀ β : ℝ, lastColdOf G L N ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 75 →
      defectSlope L.carrier.wilsonPlaq β N ≤ K)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / (1200 * K)) :
    swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L N + δ) N ≤ 1 / 75 := by
  have hb := lastColdOf_pos G L hN
  have hder : ∀ x, lastColdOf G L N ≤ x →
      HasDerivAt (fun b : ℝ ↦ swapDefect4D G L.carrier.wilsonPlaq b N)
        ((fun y : ℝ ↦ defectSlope L.carrier.wilsonPlaq y N) x) x :=
    fun x hx ↦ hasDerivAt_swapDefect4D L.carrier.continuous_wilsonPlaq (lt_of_lt_of_le hb hx) hN
  have h := sublevel_stretch_open_of_ge
    (f := fun b : ℝ ↦ swapDefect4D G L.carrier.wilsonPlaq b N)
    (f' := fun y : ℝ ↦ defectSlope L.carrier.wilsonPlaq y N) hK
    (by norm_num : (1 / 80 : ℝ) ≤ 1 / 75) hder (lastColdOf_bar G L hN).le hslope
  have e : (1 / 75 - 1 / 80 : ℝ) / K = 1 / (1200 * K) := by
    rw [div_eq_div_iff hK.ne' (mul_pos (by norm_num) hK).ne']
    ring
  exact h _ ⟨by linarith, by rw [e]; linarith⟩

/-- **THE DOUBLING GAIN AT EVERY SIMPLE GROUP.** -/
theorem lastColdOf_double_of_sublevel_slope {N : ℕ} (hN : 0 < N) {K : ℝ} (hK : 0 < K)
    (hslope : ∀ β : ℝ, lastColdOf G L N ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 75 →
      defectSlope L.carrier.wilsonPlaq β N ≤ K) :
    lastColdOf G L N + 1 / (1200 * K) ≤ lastColdOf G L (2 * N) := by
  have hpos : (0 : ℝ) < 1 / (1200 * K) := one_div_pos.mpr (mul_pos (by norm_num) hK)
  have hstep : ∀ δ : ℝ, 0 ≤ δ → δ < 1 / (1200 * K) →
      lastColdOf G L N + δ ≤ lastColdOf G L (2 * N) :=
    fun δ h0 h1 ↦ lastColdOf_add_le_double G L hN
      (general_defect_le_of_sublevel_slope G L hN hK hslope h0 h1)
  by_contra hcon
  have hcon' : lastColdOf G L (2 * N) < lastColdOf G L N + 1 / (1200 * K) := not_le.mp hcon
  have hbase := hstep 0 le_rfl hpos
  have hmid := hstep ((lastColdOf G L (2 * N) - lastColdOf G L N + 1 / (1200 * K)) / 2)
    (by linarith) (by linarith)
  linarith

/-- The same with the step as the variable. -/
theorem lastColdOf_double_of_sublevel_slope_step {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    (hslope : ∀ β : ℝ, lastColdOf G L N ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 75 →
      defectSlope L.carrier.wilsonPlaq β N ≤ 1 / (1200 * δ)) :
    lastColdOf G L N + δ ≤ lastColdOf G L (2 * N) := by
  have hK : (0 : ℝ) < 1 / (1200 * δ) := one_div_pos.mpr (mul_pos (by norm_num) hδ)
  have h := lastColdOf_double_of_sublevel_slope G L hN hK hslope
  have e : 1 / (1200 * (1 / (1200 * δ))) = δ := by
    field_simp
  rw [e] at h
  exact h

/-! ## D9. Along the doublings and along the rungs -/

theorem lastColdOf_dyadic_ge {M : ℕ} (hM : 0 < M) (δ : ℕ → ℝ)
    (hgain : ∀ k : ℕ, lastColdOf G L (2 ^ k * M) + δ k ≤ lastColdOf G L (2 * (2 ^ k * M)))
    (k : ℕ) :
    lastColdOf G L M + ∑ j ∈ Finset.range k, δ j ≤ lastColdOf G L (2 ^ k * M) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hgain k
    have e : 2 ^ (k + 1) * M = 2 * (2 ^ k * M) := by ring
    rw [e, Finset.sum_range_succ]
    linarith

theorem lastColdOf_dyadic_ge_const {M : ℕ} (hM : 0 < M) {δ : ℝ}
    (hgain : ∀ k : ℕ, lastColdOf G L (2 ^ k * M) + δ ≤ lastColdOf G L (2 * (2 ^ k * M)))
    (k : ℕ) :
    lastColdOf G L M + (k : ℝ) * δ ≤ lastColdOf G L (2 ^ k * M) := by
  have h := lastColdOf_dyadic_ge G L hM (fun _ ↦ δ) hgain k
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  exact h

/-- The last cold coupling of a dyadic side is at most the one of a rung at least sixty-four
times larger. -/
theorem lastColdOf_dyadic_le_rung {M : ℕ} (hM : 0 < M) {k m : ℕ} (h : 64 * 2 ^ k ≤ 13 ^ m) :
    lastColdOf G L (2 ^ k * M) ≤ lastColdOf G L (rungN M m) := by
  have hpos : 0 < 2 ^ k * M := Nat.mul_pos (pow_pos two_pos k) hM
  refine lastColdOf_le_far G L hpos ?_
  unfold rungN
  calc 32 * (2 ^ k * M) ≤ 64 * (2 ^ k * M) := Nat.mul_le_mul_right _ (by norm_num)
    _ = (64 * 2 ^ k) * M := by ring
    _ ≤ 13 ^ m * M := Nat.mul_le_mul_right M h

/-- A gain `δ ≥ 0` at every doubling of the base side gives the linear growth along the rungs. -/
theorem lastColdOf_rung_ge_linear {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgain : ∀ k : ℕ, lastColdOf G L (2 ^ k * M) + δ ≤ lastColdOf G L (2 * (2 ^ k * M)))
    (m : ℕ) :
    lastColdOf G L M - 6 * δ + (m : ℝ) * (3 * δ) ≤ lastColdOf G L (rungN M m) := by
  rcases Nat.lt_or_ge m 2 with hm | hm
  · have h0 : lastColdOf G L M ≤ lastColdOf G L (rungN M m) := by
      have h := lastColdOf_rung_monotone G L hM (Nat.zero_le m)
      simpa [rungN_zero] using h
    have hm1 : m ≤ 1 := by omega
    have hm' : (m : ℝ) ≤ 1 := by exact_mod_cast hm1
    nlinarith [mul_nonneg (sub_nonneg.mpr hm') hδ]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h1 := lastColdOf_dyadic_ge_const G L hM hgain (3 * j)
    have h2 := lastColdOf_dyadic_le_rung G L hM (k := 3 * j) (m := 2 + j)
      (by rw [add_comm]; exact sixty_four_mul_pow_le j)
    push_cast at h1 ⊢
    linarith

/-- **THE SLOPE–DEFECT INEQUALITY GIVES THE RATE AT EVERY SIMPLE GROUP**: one slope constant for
the sides `2^k M`. -/
theorem general_coldWithARate_of_sublevel_slope {M : ℕ} (hM : 0 < M) {K : ℝ} (hK : 0 < K)
    (hslope : ∀ (k : ℕ) (β : ℝ), lastColdOf G L (2 ^ k * M) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
      defectSlope L.carrier.wilsonPlaq β (2 ^ k * M) ≤ K) :
    ∃ c : ColdWithARate (swapDefect4D G L.carrier.wilsonPlaq), c.M = M := by
  have hpos : (0 : ℝ) < 1 / (1200 * K) := one_div_pos.mpr (mul_pos (by norm_num) hK)
  have hgain : ∀ k : ℕ, lastColdOf G L (2 ^ k * M) + 1 / (1200 * K) ≤
      lastColdOf G L (2 * (2 ^ k * M)) :=
    fun k ↦ lastColdOf_double_of_sublevel_slope G L (Nat.mul_pos (pow_pos two_pos k) hM) hK
      (hslope k)
  refine (general_coldWithARate_iff_lastColdOf_linear G L hM).mpr
    ⟨lastColdOf G L M - 6 * (1 / (1200 * K)), 3 * (1 / (1200 * K)),
      mul_pos (by norm_num) hpos, fun m ↦ ?_⟩
  exact lastColdOf_rung_ge_linear G L hM hpos.le hgain m

/-- **A SLOPE GROWING LIKE THE LOGARITHM OF THE SIDE STILL SENDS THE LAST COLD COUPLING TO
`+∞`**, at every simple group. -/
theorem lastColdOf_dyadic_tendsto_of_linear_slopes {M : ℕ} (hM : 0 < M) {c : ℝ} (hc : 0 < c)
    (hslope : ∀ (k : ℕ) (β : ℝ), lastColdOf G L (2 ^ k * M) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
      defectSlope L.carrier.wilsonPlaq β (2 ^ k * M) ≤ c * ((k : ℝ) + 1)) :
    Tendsto (fun k : ℕ ↦ lastColdOf G L (2 ^ k * M)) atTop atTop := by
  have hgain : ∀ k : ℕ, lastColdOf G L (2 ^ k * M) + 1 / (1200 * (c * ((k : ℝ) + 1))) ≤
      lastColdOf G L (2 * (2 ^ k * M)) :=
    fun k ↦ lastColdOf_double_of_sublevel_slope G L (Nat.mul_pos (pow_pos two_pos k) hM)
      (mul_pos hc (by positivity)) (hslope k)
  have hpos : (0 : ℝ) < 1 / (1200 * c) := one_div_pos.mpr (mul_pos (by norm_num) hc)
  have h2 := Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop hpos
  have hdiv : Tendsto
      (fun k : ℕ ↦ ∑ j ∈ Finset.range k, 1 / (1200 * (c * ((j : ℝ) + 1)))) atTop atTop := by
    refine h2.congr fun n ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_div_mul_one_div, mul_assoc]
  exact tendsto_atTop_mono
    (lastColdOf_dyadic_ge G L hM (fun k ↦ 1 / (1200 * (c * ((k : ℝ) + 1)))) hgain)
    (tendsto_atTop_add_const_left _ _ hdiv)

end AllGroups

end Aperanton.Klitys

#print axioms Aperanton.Klitys.general_double_of_le_seventy_five
#print axioms Aperanton.Klitys.lastColdOf_add_le_double
#print axioms Aperanton.Klitys.general_defect_le_of_sublevel_slope
#print axioms Aperanton.Klitys.lastColdOf_double_of_sublevel_slope
#print axioms Aperanton.Klitys.lastColdOf_double_of_sublevel_slope_step
#print axioms Aperanton.Klitys.lastColdOf_rung_ge_linear
#print axioms Aperanton.Klitys.general_coldWithARate_of_sublevel_slope
#print axioms Aperanton.Klitys.lastColdOf_dyadic_tendsto_of_linear_slopes
