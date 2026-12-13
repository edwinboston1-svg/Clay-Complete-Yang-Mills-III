/-
  Aperanton/SwapDefectSublevelSlope4D.lean -- THE SLOPE–DEFECT INEQUALITY GIVES THE RATE: A SLOPE BOUND
  ONLY WHERE THE DEFECT IS AT MOST `1/75` GIVES THE DOUBLING GAIN `1/(1200 K)`, A TERM OF
  `ColdWithARate`, AND, FOR A SLOPE GROWING LIKE THE LOGARITHM OF THE SIDE, UNBOUNDED COLD COUPLINGS.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 8 (staked before this module); predictions D6, D7.

  D6.  `sublevel_stretch_strict_of_ge`, `sublevel_stretch_open_of_ge`: the first-exit stretch with
       the derivative known only at `x ≥ b₀`.
  D7.  `su2_defect_le_of_sublevel_slope`: `Asu2 (lastCold N + δ) N ≤ 1/75` for `0 ≤ δ < 1/(1200 K)`.
       `lastCold_double_of_sublevel_slope`: `lastCold N + 1/(1200 K) ≤ lastCold (2 N)`.
       `coldWithARate_of_sublevel_slope`: one `K` for the sides `2^k M` gives `ColdWithARate Asu2`.
       `lastCold_dyadic_tendsto_of_sublevel_slopes`: gains with a divergent sum.
       `lastCold_dyadic_tendsto_of_linear_slopes`: `K_k ≤ c (k + 1)` gives `lastCold (2^k M) → +∞`.

  It composes `su2_hasDerivAt_swapDefect`, `lastCold_bar`, `lastCold_add_le_double`,
  `coldWithARate_of_bar_above` and `lastCold_dyadic_tendsto_atTop` of the tree.  The tree's own
  slope lemmas take a bound on a whole window above the last cold coupling; here the bound is
  asked only where the defect is at most `1/75`.

  WHAT THIS IS NOT.  The inequality.  Every theorem here takes `hslope` as a hypothesis; no slope
  of any lattice is bounded in this module.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.SwapDefectSlope4D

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
open Aperanton.ClayYangMillsDefs Aperanton.ContinuumRungBridge4D Aperanton.LastColdCoupling

/-! ## D6. The stretch with a one-sided derivative -/

theorem sublevel_stretch_strict_of_ge {f f' : ℝ → ℝ} {b₀ c₀ c₁ K K₂ : ℝ} (hK₂ : 0 < K₂)
    (hKK : K < K₂) (hf : ∀ x, b₀ ≤ x → HasDerivAt f (f' x) x) (h0 : f b₀ ≤ c₀)
    (hslope : ∀ x, b₀ ≤ x → f x ≤ c₁ → f' x ≤ K) :
    ∀ x ∈ Icc b₀ (b₀ + (c₁ - c₀) / K₂), f x ≤ c₀ + K₂ * (x - b₀) := by
  intro x hx
  have hBcont : Continuous fun y : ℝ ↦ c₀ + K₂ * (y - b₀) := by fun_prop
  refine image_le_of_deriv_right_lt_deriv_boundary' (f := f) (f' := f')
    (B := fun y ↦ c₀ + K₂ * (y - b₀)) (B' := fun _ ↦ K₂)
    (fun y hy ↦ (hf y hy.1).continuousAt.continuousWithinAt)
    (fun y hy ↦ (hf y hy.1).hasDerivWithinAt) (by simpa using h0) hBcont.continuousOn
    (fun y _ ↦ ?_) (fun y hy hfy ↦ ?_) hx
  · have h := ((((hasDerivAt_id' y).sub_const b₀).const_mul K₂).const_add c₀)
    simpa using h.hasDerivWithinAt
  · have hy2 : y - b₀ < (c₁ - c₀) / K₂ := by linarith [hy.2]
    have hmul : K₂ * (y - b₀) < c₁ - c₀ := by
      rw [mul_comm]
      exact (lt_div_iff₀ hK₂).mp hy2
    have hB : c₀ + K₂ * (y - b₀) ≤ c₁ := by linarith
    exact lt_of_le_of_lt (hslope y hy.1 ((le_of_eq hfy).trans hB)) hKK

/-- **THE STRETCH, HALF-OPEN, WITH THE DERIVATIVE KNOWN AT `x ≥ b₀` ONLY.** -/
theorem sublevel_stretch_open_of_ge {f f' : ℝ → ℝ} {b₀ c₀ c₁ K : ℝ} (hK : 0 < K)
    (hc : c₀ ≤ c₁) (hf : ∀ x, b₀ ≤ x → HasDerivAt f (f' x) x) (h0 : f b₀ ≤ c₀)
    (hslope : ∀ x, b₀ ≤ x → f x ≤ c₁ → f' x ≤ K) :
    ∀ x ∈ Ico b₀ (b₀ + (c₁ - c₀) / K), f x ≤ c₁ := by
  intro x hx
  rcases hx.1.eq_or_lt with heq | hlt
  · rw [← heq]
    linarith
  · have hd : 0 < x - b₀ := sub_pos.mpr hlt
    have hx2 : x - b₀ < (c₁ - c₀) / K := by linarith [hx.2]
    have hmul : (x - b₀) * K < c₁ - c₀ := (lt_div_iff₀ hK).mp hx2
    have hcc : 0 < c₁ - c₀ := lt_of_le_of_lt (mul_nonneg hd.le hK.le) hmul
    have hK₂ : 0 < (c₁ - c₀) / (x - b₀) := div_pos hcc hd
    have hKK : K < (c₁ - c₀) / (x - b₀) :=
      (lt_div_iff₀ hd).mpr (by rw [mul_comm]; exact hmul)
    have hd0 : x - b₀ ≠ 0 := hd.ne'
    have hcc0 : c₁ - c₀ ≠ 0 := hcc.ne'
    have e2 : (c₁ - c₀) / ((c₁ - c₀) / (x - b₀)) = x - b₀ := by field_simp
    have hmem : x ∈ Icc b₀ (b₀ + (c₁ - c₀) / ((c₁ - c₀) / (x - b₀))) := by
      refine ⟨hx.1, ?_⟩
      rw [e2]
      linarith
    have h := sublevel_stretch_strict_of_ge hK₂ hKK hf h0 hslope x hmem
    have e : (c₁ - c₀) / (x - b₀) * (x - b₀) = c₁ - c₀ := div_mul_cancel₀ _ hd0
    linarith

/-! ## D7. On the swap defect -/

/-- The tree's notation for the SU(2) swap defect (local in each of its modules). -/
local notation "Asu2" =>
  swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq

/-- **THE DEFECT STAYS UNDER `1/75` FOR A STRETCH `1/(1200 K)`**, from a slope bound asked only
where the defect is at most `1/75`. -/
theorem su2_defect_le_of_sublevel_slope {N : ℕ} (hN : 0 < N) {K : ℝ} (hK : 0 < K)
    (hslope : ∀ β : ℝ, lastCold N ≤ β → Asu2 β N ≤ 1 / 75 → su2Slope β N ≤ K)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / (1200 * K)) :
    Asu2 (lastCold N + δ) N ≤ 1 / 75 := by
  have hb := lastCold_pos hN
  have hder : ∀ x, lastCold N ≤ x →
      HasDerivAt (fun b : ℝ ↦ Asu2 b N) ((fun y : ℝ ↦ su2Slope y N) x) x :=
    fun x hx ↦ su2_hasDerivAt_swapDefect (lt_of_lt_of_le hb hx) hN
  have h := sublevel_stretch_open_of_ge (f := fun b : ℝ ↦ Asu2 b N)
    (f' := fun y : ℝ ↦ su2Slope y N) hK (by norm_num : (1 / 80 : ℝ) ≤ 1 / 75) hder
    (lastCold_bar hN).le hslope
  have e : (1 / 75 - 1 / 80 : ℝ) / K = 1 / (1200 * K) := by
    rw [div_eq_div_iff hK.ne' (mul_pos (by norm_num) hK).ne']
    ring
  exact h _ ⟨by linarith, by rw [e]; linarith⟩

/-- **THE DOUBLING GAIN FROM THE SLOPE–DEFECT INEQUALITY.** -/
theorem lastCold_double_of_sublevel_slope {N : ℕ} (hN : 0 < N) {K : ℝ} (hK : 0 < K)
    (hslope : ∀ β : ℝ, lastCold N ≤ β → Asu2 β N ≤ 1 / 75 → su2Slope β N ≤ K) :
    lastCold N + 1 / (1200 * K) ≤ lastCold (2 * N) := by
  have hpos : (0 : ℝ) < 1 / (1200 * K) := one_div_pos.mpr (mul_pos (by norm_num) hK)
  have hstep : ∀ δ : ℝ, 0 ≤ δ → δ < 1 / (1200 * K) → lastCold N + δ ≤ lastCold (2 * N) :=
    fun δ h0 h1 ↦
      lastCold_add_le_double hN (su2_defect_le_of_sublevel_slope hN hK hslope h0 h1)
  by_contra hcon
  have hcon' : lastCold (2 * N) < lastCold N + 1 / (1200 * K) := not_le.mp hcon
  have hbase := hstep 0 le_rfl hpos
  have hmid := hstep ((lastCold (2 * N) - lastCold N + 1 / (1200 * K)) / 2) (by linarith)
    (by linarith)
  linarith

/-- **THE SLOPE–DEFECT INEQUALITY GIVES THE RATE**: one slope constant for the sides `2^k M`. -/
theorem coldWithARate_of_sublevel_slope {M : ℕ} (hM : 0 < M) {K : ℝ} (hK : 0 < K)
    (hslope : ∀ (k : ℕ) (β : ℝ), lastCold (2 ^ k * M) ≤ β → Asu2 β (2 ^ k * M) ≤ 1 / 75 →
      su2Slope β (2 ^ k * M) ≤ K) :
    ∃ c : ColdWithARate Asu2, c.M = M ∧ c.δ = 3 * (1 / (2400 * K)) ∧
      c.β_lo = lastCold M - 6 * (1 / (2400 * K)) := by
  have hpos : (0 : ℝ) < 1 / (2400 * K) := one_div_pos.mpr (mul_pos (by norm_num) hK)
  refine coldWithARate_of_bar_above hM hpos fun k ↦ ?_
  refine su2_defect_le_of_sublevel_slope (Nat.mul_pos (pow_pos two_pos k) hM) hK (hslope k)
    hpos.le ?_
  exact one_div_lt_one_div_of_lt (mul_pos (by norm_num) hK) (by linarith)

/-- Slope constants that depend on the side: gains with a divergent sum give cold boxes at
arbitrarily large couplings. -/
theorem lastCold_dyadic_tendsto_of_sublevel_slopes {M : ℕ} (hM : 0 < M) (K : ℕ → ℝ)
    (hK : ∀ k, 0 < K k)
    (hslope : ∀ (k : ℕ) (β : ℝ), lastCold (2 ^ k * M) ≤ β → Asu2 β (2 ^ k * M) ≤ 1 / 75 →
      su2Slope β (2 ^ k * M) ≤ K k)
    (hdiv : Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range k, 1 / (1200 * K j)) atTop atTop) :
    Tendsto (fun k : ℕ ↦ lastCold (2 ^ k * M)) atTop atTop :=
  lastCold_dyadic_tendsto_atTop hM (fun k ↦ 1 / (1200 * K k))
    (fun k ↦ lastCold_double_of_sublevel_slope (Nat.mul_pos (pow_pos two_pos k) hM) (hK k)
      (hslope k)) hdiv

/-- **A SLOPE GROWING LIKE THE LOGARITHM OF THE SIDE STILL SENDS THE LAST COLD COUPLING TO
`+∞`**: `K_k ≤ c (k + 1)` on the sides `2^k M`. -/
theorem lastCold_dyadic_tendsto_of_linear_slopes {M : ℕ} (hM : 0 < M) {c : ℝ} (hc : 0 < c)
    (hslope : ∀ (k : ℕ) (β : ℝ), lastCold (2 ^ k * M) ≤ β → Asu2 β (2 ^ k * M) ≤ 1 / 75 →
      su2Slope β (2 ^ k * M) ≤ c * ((k : ℝ) + 1)) :
    Tendsto (fun k : ℕ ↦ lastCold (2 ^ k * M)) atTop atTop := by
  refine lastCold_dyadic_tendsto_of_sublevel_slopes hM (fun k ↦ c * ((k : ℝ) + 1))
    (fun k ↦ mul_pos hc (by positivity)) hslope ?_
  have hpos : (0 : ℝ) < 1 / (1200 * c) := one_div_pos.mpr (mul_pos (by norm_num) hc)
  have h2 := Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop hpos
  refine h2.congr fun n ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [one_div_mul_one_div, mul_assoc]

end Aperanton.Klitys

#print axioms Aperanton.Klitys.sublevel_stretch_open_of_ge
#print axioms Aperanton.Klitys.su2_defect_le_of_sublevel_slope
#print axioms Aperanton.Klitys.lastCold_double_of_sublevel_slope
#print axioms Aperanton.Klitys.coldWithARate_of_sublevel_slope
#print axioms Aperanton.Klitys.lastCold_dyadic_tendsto_of_sublevel_slopes
#print axioms Aperanton.Klitys.lastCold_dyadic_tendsto_of_linear_slopes
