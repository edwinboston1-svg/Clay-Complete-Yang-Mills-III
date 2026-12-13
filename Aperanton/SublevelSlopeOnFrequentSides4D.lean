/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RungOrbitUnboundedCold4D

/-!
# The second contract for `(UNB)`, UR6b, asked on a set of doublings only and up to a divergent
  series (`Aperanton.SublevelSlopeOnFrequentSides4D`)

Serves `DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md`,
section 9AP (staked alone at `2d1805942a`, before the commit of this file).

`W = 0`: a sequence that never falls and gains a divergent sum is unbounded.

## What the kernel held

`Klitys.lastColdOf_double_of_sublevel_slope`: a bound `K` of the slope of the swap defect on the
sublevel of ONE side `N` gives `lastColdOf N + 1/(1200 K) ≤ lastColdOf (2 N)`.
`RungOrbitUnboundedCold4D.unboundedCold_of_linear_slopes` (UR6b): the slope at most `c (k + 1)` on
the sublevel of EVERY side `2^k M` gives `(UNB)`.

## What this file holds

* `FS0` (`tendsto_sum_indicator_const_of_infinite`): a positive constant summed over an infinite
  set of indices tends to `+∞`.
* `FS1` (`lastColdOf_le_double`): a doubling never lowers the last cold coupling.
* `FS2` (`lastColdOf_dyadic_ge_on`): gains at the doublings of a set `J` add up.
* `FS3` (`lastColdOf_dyadic_tendsto_of_slopes_on`): slope bounds `K k` on the sublevels of the
  sides `2^k M`, `k ∈ J`, with the partial sums of `1/(1200 K k)` over `J` tending to `+∞`, send
  the last cold coupling to `+∞`.
* `FS4` (`lastColdOf_dyadic_tendsto_of_slope_frequently`): one constant that bounds the slope on
  the sublevel of the side `2^k M` for infinitely many `k` does the same.
* `FS5` (`unboundedCold_of_slopes_on`, `unboundedCold_of_slope_frequently`): `(UNB)` from `FS3`,
  from `FS4`.
* `FS6` (`eventually_slope_gt_of_not_unboundedCold`): if `(UNB)` fails, then for every `c > 0`, at
  every large `k` there is a coupling of the sublevel of the side `2^k M` with the slope above `c`.
* `FS7` (`unboundedCold_of_linear_slopes_of_series`): UR6b is contained in `FS3`.

## What this file does not prove

No bound of the slope, at any lattice, at any group, and no cold box. Every theorem here takes
the slope bound as a hypothesis. It is a conditional form and shortens nothing of `(UNB)`: it
weakens the quantifier of the hypothesis of UR6b (every side becomes infinitely many sides) and
its growth (the harmonic series becomes any divergent series). `(UNB)` is not proved; `hoffB` is
not proved. The four-dimensional continuum Yang-Mills mass gap is not proved.
-/

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Filter Topology

namespace Aperanton.SublevelSlopeOnFrequentSides4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SwapDefectEnlargement Aperanton.UnboundedCold Aperanton.UnboundedColdRetype
open Aperanton.Klitys

noncomputable section

/-! ## FS0. A positive constant summed over an infinite set of indices -/

/-- **FS0.** For an infinite set `J` of naturals and `ε > 0`, the partial sums of `ε` on `J` and `0`
off `J` tend to `+∞`. -/
theorem tendsto_sum_indicator_const_of_infinite {J : Set ℕ} (hJ : J.Infinite) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, J.indicator (fun _ : ℕ ↦ ε) j) atTop atTop := by
  refine tendsto_atTop.mpr fun B ↦ ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (B / ε)
  obtain ⟨t, htJ, htc⟩ := hJ.exists_subset_card_eq m
  refine eventually_atTop.mpr ⟨t.sup id + 1, fun n hn ↦ ?_⟩
  have hsub : t ⊆ Finset.range n := fun j hj ↦ by
    have hle : id j ≤ t.sup id := Finset.le_sup (f := id) hj
    have hle' : j ≤ t.sup id := hle
    exact Finset.mem_range.mpr (by omega)
  have h1 : ∑ j ∈ t, J.indicator (fun _ : ℕ ↦ ε) j ≤
      ∑ j ∈ Finset.range n, J.indicator (fun _ : ℕ ↦ ε) j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
      Set.indicator_nonneg (fun _ _ ↦ hε.le) j
  have h2 : ∑ j ∈ t, J.indicator (fun _ : ℕ ↦ ε) j = (m : ℝ) * ε := by
    calc ∑ j ∈ t, J.indicator (fun _ : ℕ ↦ ε) j = ∑ _j ∈ t, ε :=
          Finset.sum_congr rfl fun j hj ↦
            Set.indicator_of_mem (htJ (Finset.mem_coe.mpr hj)) (fun _ : ℕ ↦ ε)
      _ = (m : ℝ) * ε := by rw [Finset.sum_const, htc, nsmul_eq_mul]
  have h3 : B < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
  linarith

section Simple

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

/-! ## FS1, FS2. A doubling never lowers the last cold coupling; gains on a set of doublings -/

/-- **FS1.** A doubling never lowers the last cold coupling: the defect at the last cold coupling
of a side is `1/80`, under the bar `1/75` of the doubling law. -/
theorem lastColdOf_le_double {N : ℕ} (hN : 0 < N) :
    lastColdOf G L N ≤ lastColdOf G L (2 * N) := by
  have hbar : swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L N + 0) N ≤ 1 / 75 := by
    rw [add_zero, lastColdOf_bar G L hN]
    norm_num
  have h := lastColdOf_add_le_double G L hN hbar
  rwa [add_zero] at h

/-- **FS2.** Gains `δ k` at the doublings `k` of a set `J` add up; a doubling outside `J` is asked
nothing. -/
theorem lastColdOf_dyadic_ge_on {M : ℕ} (hM : 0 < M) (J : Set ℕ) (δ : ℕ → ℝ)
    (hgain : ∀ k ∈ J, lastColdOf G L (2 ^ k * M) + δ k ≤ lastColdOf G L (2 * (2 ^ k * M)))
    (k : ℕ) :
    lastColdOf G L M + ∑ j ∈ Finset.range k, J.indicator δ j ≤ lastColdOf G L (2 ^ k * M) := by
  refine lastColdOf_dyadic_ge G L hM (J.indicator δ) (fun j ↦ ?_) k
  by_cases hj : j ∈ J
  · have h1 : J.indicator δ j = δ j := Set.indicator_of_mem hj δ
    rw [h1]
    exact hgain j hj
  · have h0 : J.indicator δ j = 0 := by simp [hj]
    rw [h0, add_zero]
    exact lastColdOf_le_double G L (Nat.mul_pos (pow_pos two_pos j) hM)

/-! ## FS3, FS4. The series form, and the form on infinitely many sides -/

/-- **FS3, THE SERIES FORM.** Slope bounds `K k > 0` on the sublevels of the sides `2^k M` for the
`k` of a set `J`, with the partial sums of `1/(1200 K k)` over `J` tending to `+∞`, send the last
cold coupling of the sides `2^k M` to `+∞`.  Nothing is asked at a doubling outside `J`. -/
theorem lastColdOf_dyadic_tendsto_of_slopes_on {M : ℕ} (hM : 0 < M) (J : Set ℕ) (K : ℕ → ℝ)
    (hK : ∀ k ∈ J, 0 < K k)
    (hslope : ∀ k ∈ J, ∀ β : ℝ, lastColdOf G L (2 ^ k * M) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
      defectSlope L.carrier.wilsonPlaq β (2 ^ k * M) ≤ K k)
    (hdiv : Tendsto
      (fun n : ℕ ↦ ∑ j ∈ Finset.range n, J.indicator (fun j : ℕ ↦ 1 / (1200 * K j)) j)
      atTop atTop) :
    Tendsto (fun k : ℕ ↦ lastColdOf G L (2 ^ k * M)) atTop atTop := by
  have hgain : ∀ k ∈ J, lastColdOf G L (2 ^ k * M) + 1 / (1200 * K k) ≤
      lastColdOf G L (2 * (2 ^ k * M)) :=
    fun k hk ↦ lastColdOf_double_of_sublevel_slope G L (Nat.mul_pos (pow_pos two_pos k) hM)
      (hK k hk) (hslope k hk)
  exact tendsto_atTop_mono
    (lastColdOf_dyadic_ge_on G L hM J (fun j : ℕ ↦ 1 / (1200 * K j)) hgain)
    (tendsto_atTop_add_const_left _ _ hdiv)

/-- **FS4, THE FORM ON INFINITELY MANY SIDES.** One constant `c > 0` that bounds the slope of the
defect on the sublevel of the side `2^k M` for infinitely many `k` sends the last cold coupling of
the sides `2^k M` to `+∞`. -/
theorem lastColdOf_dyadic_tendsto_of_slope_frequently {M : ℕ} (hM : 0 < M) {c : ℝ} (hc : 0 < c)
    (hfreq : ∃ᶠ k : ℕ in atTop, ∀ β : ℝ, lastColdOf G L (2 ^ k * M) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
      defectSlope L.carrier.wilsonPlaq β (2 ^ k * M) ≤ c) :
    Tendsto (fun k : ℕ ↦ lastColdOf G L (2 ^ k * M)) atTop atTop := by
  have hJ : {k : ℕ | ∀ β : ℝ, lastColdOf G L (2 ^ k * M) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
      defectSlope L.carrier.wilsonPlaq β (2 ^ k * M) ≤ c}.Infinite :=
    Nat.frequently_atTop_iff_infinite.mp hfreq
  have hpos : (0 : ℝ) < 1 / (1200 * c) := one_div_pos.mpr (mul_pos (by norm_num) hc)
  exact lastColdOf_dyadic_tendsto_of_slopes_on G L hM _ (fun _ : ℕ ↦ c) (fun _ _ ↦ hc)
    (fun _ hk ↦ hk) (tendsto_sum_indicator_const_of_infinite hJ hpos)

/-! ## FS5. (UNB) -/

/-- **FS5, THE SERIES FORM OF UR6b.** -/
theorem unboundedCold_of_slopes_on {M : ℕ} (hM : 0 < M) (J : Set ℕ) (K : ℕ → ℝ)
    (hK : ∀ k ∈ J, 0 < K k)
    (hslope : ∀ k ∈ J, ∀ β : ℝ, lastColdOf G L (2 ^ k * M) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
      defectSlope L.carrier.wilsonPlaq β (2 ^ k * M) ≤ K k)
    (hdiv : Tendsto
      (fun n : ℕ ↦ ∑ j ∈ Finset.range n, J.indicator (fun j : ℕ ↦ 1 / (1200 * K j)) j)
      atTop atTop) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  RungOrbitUnboundedCold4D.unboundedCold_of_dyadic_tendsto G L hM
    (lastColdOf_dyadic_tendsto_of_slopes_on G L hM J K hK hslope hdiv)

/-- **FS5, UR6b ON INFINITELY MANY SIDES.** One constant that bounds the slope of the defect on the
sublevel of the side `2^k M` for infinitely many `k` gives (UNB). -/
theorem unboundedCold_of_slope_frequently {M : ℕ} (hM : 0 < M) {c : ℝ} (hc : 0 < c)
    (hfreq : ∃ᶠ k : ℕ in atTop, ∀ β : ℝ, lastColdOf G L (2 ^ k * M) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
      defectSlope L.carrier.wilsonPlaq β (2 ^ k * M) ≤ c) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  RungOrbitUnboundedCold4D.unboundedCold_of_dyadic_tendsto G L hM
    (lastColdOf_dyadic_tendsto_of_slope_frequently G L hM hc hfreq)

/-! ## FS6. The other way round -/

/-- **FS6.** If (UNB) fails, then for every `c > 0` and every base side `M`, at every large `k`
there is a coupling of the sublevel of the side `2^k M` at which the slope of the defect is above
`c`. -/
theorem eventually_slope_gt_of_not_unboundedCold {M : ℕ} (hM : 0 < M)
    (hnot : ¬ UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, ∃ β : ℝ, lastColdOf G L (2 ^ k * M) ≤ β ∧
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 ∧
      c < defectSlope L.carrier.wilsonPlaq β (2 ^ k * M) := by
  by_contra h
  have hfreq := not_eventually.mp h
  refine hnot (unboundedCold_of_slope_frequently G L hM hc (hfreq.mono fun k hk β h1 h2 ↦ ?_))
  by_contra hlt
  exact hk ⟨β, h1, h2, not_le.mp hlt⟩

/-! ## FS7. UR6b is contained -/

/-- **FS7.** The hypothesis of `unboundedCold_of_linear_slopes` gives (UNB) through the series form,
with `J` the whole set and `K k = c (k + 1)`: the harmonic series. -/
theorem unboundedCold_of_linear_slopes_of_series {M : ℕ} (hM : 0 < M) {c : ℝ} (hc : 0 < c)
    (hslope : ∀ (k : ℕ) (β : ℝ), lastColdOf G L (2 ^ k * M) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
      defectSlope L.carrier.wilsonPlaq β (2 ^ k * M) ≤ c * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  have hpos : (0 : ℝ) < 1 / (1200 * c) := one_div_pos.mpr (mul_pos (by norm_num) hc)
  have h2 := Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop hpos
  have hdiv : Tendsto
      (fun n : ℕ ↦ ∑ j ∈ Finset.range n,
        (Set.univ : Set ℕ).indicator (fun j : ℕ ↦ 1 / (1200 * (c * ((j : ℝ) + 1)))) j)
      atTop atTop := by
    refine h2.congr fun n ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Set.indicator_univ, one_div_mul_one_div, mul_assoc]
  exact unboundedCold_of_slopes_on G L hM Set.univ (fun k : ℕ ↦ c * ((k : ℝ) + 1))
    (fun k _ ↦ mul_pos hc (by positivity)) (fun k _ ↦ hslope k) hdiv

end Simple

end

end Aperanton.SublevelSlopeOnFrequentSides4D

#print axioms Aperanton.SublevelSlopeOnFrequentSides4D.tendsto_sum_indicator_const_of_infinite
#print axioms Aperanton.SublevelSlopeOnFrequentSides4D.lastColdOf_le_double
#print axioms Aperanton.SublevelSlopeOnFrequentSides4D.lastColdOf_dyadic_ge_on
#print axioms Aperanton.SublevelSlopeOnFrequentSides4D.lastColdOf_dyadic_tendsto_of_slopes_on
#print axioms Aperanton.SublevelSlopeOnFrequentSides4D.lastColdOf_dyadic_tendsto_of_slope_frequently
#print axioms Aperanton.SublevelSlopeOnFrequentSides4D.unboundedCold_of_slopes_on
#print axioms Aperanton.SublevelSlopeOnFrequentSides4D.unboundedCold_of_slope_frequently
#print axioms Aperanton.SublevelSlopeOnFrequentSides4D.eventually_slope_gt_of_not_unboundedCold
#print axioms Aperanton.SublevelSlopeOnFrequentSides4D.unboundedCold_of_linear_slopes_of_series
