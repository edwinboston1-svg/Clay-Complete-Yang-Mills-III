/-
  Aperanton/RungFromOneSidedRatesNoBudget4D.lean -- THE RUNG FROM THE ONE-SIDED RATES OF THE GRAM
  SLICE, WITH NO HALF-TIME BUDGET (RNB1, RNB2).  Step 1.0 of the plan of record; the page: the
  pair-tensor page (s4/pinbox/PAIR_TENSOR_2026-12-05.md of the nullcone folder), section 28.

  (UNB) is NOT proved and (A) is NOT proved; this file proves neither.  It carries the general
  path theorem to the library's Gram slice and to `swapDefect4D`:

  RNB1 `polyAxis0Defect_moving_le_of_oneSided`: from `GramSliceOneSidedRates` on `[b, b + δ]` with
  `2 γ δ ≤ 1`, `3 ≤ n` and a truncated defect below `log (3/2)` at `(b, n)`, the truncated defect
  at `(b + δ, 2 n)` is at most the truncated defect at `(b, n)`.
  RNB2 `swapDefect4D_rung_of_oneSided_rates_no_budget`: a box of the side `N ≥ 3` at most `1/900`
  at the coupling `b > 0`, and the one-sided rates of the slice on `[b, b + δ]` at every large
  truncation with `2 γ δ ≤ 1`, give a cold box of the side `2 N` at `b + δ`.  NO bound at the
  half time is asked.
-/
import Aperanton.MovingTimeDefectOneSidedRatesRung4D
import Aperanton.OneSidedRayleighRatesUnboundedCold4D
import Aperanton.AdditiveSlackTraceRungAndChiSqMutual4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

open Matrix Finset Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D
open Aperanton.OneSidedRayleighRatesUnboundedCold4D
open Aperanton.AdditiveSlackTraceRungAndChiSqMutual4D
open Aperanton.KleinSandwichAndSpectralSumDerivative4D
open Aperanton.MovingTimeDefectOneSidedRatesRung4D

namespace Aperanton.RungFromOneSidedRatesNoBudget4D

noncomputable section

/-- The Rayleigh diagonal is linear in its matrix. -/
lemma rayleighDiag_smul {I : Type*} [Fintype I] [DecidableEq I] {B : Matrix I I ℝ}
    (hB : B.IsHermitian) (c : ℝ) (X : Matrix I I ℝ) (l : I) :
    rayleighDiag hB (c • X) l = c * rayleighDiag hB X l := by
  rw [rayleighDiag_eq_entry, rayleighDiag_eq_entry, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_apply, smul_eq_mul]

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **RNB1 (`polyAxis0Defect_moving_le_of_oneSided`).** The truncated defect of the Gram slice at
    the doubled time and the coupling `b + δ` is at most the truncated defect at the time `n` and
    the coupling `b`, from the one-sided rates on `[b, b + δ]` alone. -/
theorem polyAxis0Defect_moving_le_of_oneSided {d : ℕ} (R : ContUnitaryRep G d)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {b δ γ : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ)
    (hγδ : 2 * (γ * δ) ≤ 1) (K n : ℕ) [NeZero n] [NeZero (2 * n)] (hn : 3 ≤ n)
    (hrates : ∀ β ∈ Set.Icc b (b + δ), GramSliceOneSidedRates G M R β K γ)
    (hcold : polyAxis0Defect G R b K n M < Real.log (3 / 2)) :
    polyAxis0Defect G R (b + δ) K (2 * n) M ≤ polyAxis0Defect G R b K n M := by
  let _ : DecidableEq (SliceMode M d K) := Classical.decEq _
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hβpos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < b + s * δ := fun s hs ↦ by
    have := mul_nonneg hs.1 hδ
    linarith
  have hβmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, b + s * δ ∈ Set.Icc b (b + δ) := fun s hs ↦ by
    have h1 := mul_nonneg hs.1 hδ
    have h2 := mul_le_mul_of_nonneg_right hs.2 hδ
    exact ⟨by linarith, by linarith⟩
  have hH : ∀ s : ℝ, (gramSlice G M R (b + s * δ) (K := K)).IsHermitian := fun s ↦
    gramSlice_isHermitian G M R (b + s * δ) (K := K)
  -- the path is entrywise differentiable
  have hS : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j : SliceMode M d K,
      HasDerivAt (fun x : ℝ ↦ gramSlice G M R (b + x * δ) (K := K) i j)
        ((δ • gramSliceDeriv G M R (b + s * δ) (K := K)) i j) s := by
    intro s hs i j
    have hin : HasDerivAt (fun x : ℝ ↦ b + x * δ) δ s := by
      simpa using ((hasDerivAt_id s).mul_const δ).const_add b
    have hout := (hasDerivAt_gramSlice_entry G M R (K := K) (hβpos s hs)).2 i j
    have hval : gramSliceDeriv G M R (b + s * δ) (K := K) i j * δ =
        (δ • gramSliceDeriv G M R (b + s * δ) (K := K)) i j := by
      rw [Matrix.smul_apply, smul_eq_mul, mul_comm]
    exact (hout.comp s hin).congr_deriv hval
  -- the rates along the path
  have hr : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ i₀ : SliceMode M d K, 0 < (hH s).eigenvalues i₀ ∧
      (∀ l, (hH s).eigenvalues l ≤ (hH s).eigenvalues i₀) ∧
      ∀ l, l ≠ i₀ → 0 < (hH s).eigenvalues l →
        rayleighDiag (hH s) (δ • gramSliceDeriv G M R (b + s * δ) (K := K)) l /
            (hH s).eigenvalues l -
          rayleighDiag (hH s) (δ • gramSliceDeriv G M R (b + s * δ) (K := K)) i₀ /
            (hH s).eigenvalues i₀ ≤
          γ * δ * Real.log ((hH s).eigenvalues i₀ / (hH s).eigenvalues l) := by
    intro s hs
    obtain ⟨i₀, htopeq, hdn⟩ := hrates (b + s * δ) (hβmem s hs)
    have htop_pos : 0 < gramTopEig G M R (b + s * δ) K :=
      gramTopEig_pos G R (hβpos s hs).le M K
    refine ⟨i₀, ?_, ?_, ?_⟩
    · change 0 < gramEig G M R (b + s * δ) K i₀
      rw [htopeq]
      exact htop_pos
    · intro l
      change gramEig G M R (b + s * δ) K l ≤ gramEig G M R (b + s * δ) K i₀
      rw [htopeq]
      exact gramEig_le_top G M R (b + s * δ) K l
    · intro l hl hpos
      have hmem : l ∈ gramExcitedPosModes G M R (b + s * δ) K i₀ := by
        unfold gramExcitedPosModes excitedPosModes
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩, hpos⟩
      have h := hdn l hmem
      rw [← htopeq] at h
      have h2 : rayleighDiag (hH s) (gramSliceDeriv G M R (b + s * δ) (K := K)) l /
            (hH s).eigenvalues l -
          rayleighDiag (hH s) (gramSliceDeriv G M R (b + s * δ) (K := K)) i₀ /
            (hH s).eigenvalues i₀ ≤
          γ * Real.log ((hH s).eigenvalues i₀ / (hH s).eigenvalues l) := h
      have h3 := mul_le_mul_of_nonneg_left h2 hδ
      rw [rayleighDiag_smul, rayleighDiag_smul]
      calc δ * rayleighDiag (hH s) (gramSliceDeriv G M R (b + s * δ) (K := K)) l /
              (hH s).eigenvalues l -
            δ * rayleighDiag (hH s) (gramSliceDeriv G M R (b + s * δ) (K := K)) i₀ /
              (hH s).eigenvalues i₀
          = δ * (rayleighDiag (hH s) (gramSliceDeriv G M R (b + s * δ) (K := K)) l /
              (hH s).eigenvalues l -
            rayleighDiag (hH s) (gramSliceDeriv G M R (b + s * δ) (K := K)) i₀ /
              (hH s).eigenvalues i₀) := by ring
        _ ≤ δ * (γ * Real.log ((hH s).eigenvalues i₀ / (hH s).eigenvalues l)) := h3
        _ = γ * δ * Real.log ((hH s).eigenvalues i₀ / (hH s).eigenvalues l) := by ring
  -- the power sums at the ends of the path, in the library's letters
  have hpow : ∀ (s c : ℝ) (m : ℕ), c * (1 + s) = (m : ℝ) →
      pathPowSum hH c s = ∑ i, gramEig G M R (b + s * δ) K i ^ m := by
    intro s c m hcm
    unfold pathPowSum
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcm, Real.rpow_natCast]
    rfl
  have e0 : b + (0 : ℝ) * δ = b := by ring
  have e1 : b + (1 : ℝ) * δ = b + δ := by ring
  have hpoly : ∀ (β : ℝ), 0 ≤ β → ∀ (m : ℕ) [NeZero m] [NeZero (2 * m)],
      polyAxis0Defect G R β K m M =
        2 * Real.log (∑ i, gramEig G M R β K i ^ m) -
          Real.log (∑ i, gramEig G M R β K i ^ (2 * m)) := by
    intro β hβ m _ _
    have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have h1 : polyPartition4D G R β K (cons4 m M) = ∑ i, gramEig G M R β K i ^ m :=
      polyPartition4D_eq_sum_gramEig G R hβ M m hm
    have h2 : polyPartition4D G R β K (cons4 (2 * m) M) =
        ∑ i, gramEig G M R β K i ^ (2 * m) :=
      polyPartition4D_eq_sum_gramEig G R hβ M (2 * m) (by omega)
    rw [← h1, ← h2]
    rfl
  have hstart : pathDefect hH (n : ℝ) 0 = polyAxis0Defect G R b K n M := by
    rw [hpoly b hb.le n]
    unfold pathDefect
    rw [hpow 0 n n (by simp), hpow 0 (2 * n) (2 * n) (by push_cast; ring), e0]
  have h4n : NeZero (2 * (2 * n)) := ⟨by omega⟩
  have hend : pathDefect hH (n : ℝ) 1 = polyAxis0Defect G R (b + δ) K (2 * n) M := by
    rw [hpoly (b + δ) (by linarith) (2 * n)]
    unfold pathDefect
    rw [hpow 1 n (2 * n) (by push_cast; ring), hpow 1 (2 * n) (2 * (2 * n)) (by push_cast; ring),
      e1]
  have hmain := pathDefect_one_le_zero (S := fun s ↦ gramSlice G M R (b + s * δ) (K := K))
    (S' := fun s ↦ δ • gramSliceDeriv G M R (b + s * δ) (K := K)) hS hH
    (fun s k ↦ gramSlice_eigenvalues_nonneg G M R (b + s * δ) k)
    (N := (n : ℝ)) (g := γ * δ) (by exact_mod_cast hn) hγδ hr
    (by rw [hstart]; exact hcold)
  rw [hstart, hend] at hmain
  exact hmain

/-- **RNB2 (`swapDefect4D_rung_of_oneSided_rates_no_budget`).** THE RUNG FROM THE ONE-SIDED RATES,
    WITH NO HALF-TIME BUDGET: a box of the side `N ≥ 3` at most `1/900` at the coupling `b > 0`,
    and the one-sided rates of the Gram slice of that side on `[b, b + δ]` at every large
    truncation with `2 γ δ ≤ 1`, give a cold box of the side `2 N` at the coupling `b + δ`. -/
theorem swapDefect4D_rung_of_oneSided_rates_no_budget {d : ℕ} (R : ContUnitaryRep G d)
    {b δ γ : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ) (hγδ : 2 * (γ * δ) ≤ 1) (N : ℕ) [NeZero N]
    (hN : 3 ≤ N)
    (hA : swapDefect4D G (charPlaq G R) b N ≤ 1 / 900)
    (hrates : ∀ᶠ K : ℕ in atTop, ∀ β ∈ Set.Icc b (b + δ),
      GramSliceOneSidedRates G (slice4 N) R β K γ) :
    swapDefect4D G (charPlaq G R) (b + δ) (2 * N) ≤ 1 / 80 := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have h2N : 0 < 2 * N := Nat.mul_pos two_pos hN0
  have : NeZero (2 * N) := ⟨h2N.ne'⟩
  have hb' : 0 ≤ b + δ := by linarith
  obtain ⟨hdbl, -, -⟩ := kernel_box_facts G R hb' N
  obtain ⟨hexact, -⟩ := halfTime_trace_eventually_le_of_bar_nine_hundred G R hb.le N hA
  have hstart : ∀ᶠ K : ℕ in atTop, polyAxis0Defect G R b K N (slice4 N) < 1 / 80 :=
    (tendsto_polyAxis0Defect G R hb.le N (slice4 N)).eventually
      (eventually_lt_nhds (lt_of_le_of_lt hexact (by norm_num)))
  have hlog : (1 : ℝ) / 80 < Real.log (3 / 2) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    have h3 : (1 : ℝ) - (3 / 2)⁻¹ = 1 / 3 := by norm_num
    rw [h3] at h
    linarith
  have hev : ∀ᶠ K : ℕ in atTop,
      polyAxis0Defect G R (b + δ) K (2 * N) (slice4 N) ≤ 1 / 80 := by
    filter_upwards [hstart, hrates] with K hK hr
    have h := polyAxis0Defect_moving_le_of_oneSided G R (slice4 N) hb hδ hγδ K N hN hr
      (hK.trans hlog)
    linarith
  rw [hdbl]
  exact le_of_tendsto (tendsto_polyAxis0Defect G R hb' (2 * N) (slice4 N)) hev

end

end Aperanton.RungFromOneSidedRatesNoBudget4D
