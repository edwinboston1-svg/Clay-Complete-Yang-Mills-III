/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.BalabanSeamCancellation4D
import Aperanton.SwapDefectEnlargement

/-!
# The Gram vacuum and the untruncated Wilson excited trace

At fixed positive spatial extents we identify the shifted log of the largest Gram
eigenvalue with the Wilson free energy in the limit of the polynomial cutoff.
No exchange of two infinite limits is needed. Two fixed time periods give both
sides of a squeeze. The trace estimates then hold for the actual partition functions.

The scalar inversion is the second inequality of (4) in the transfer note C51D01.
This does not construct an infinite-volume or continuum Hilbert space.
-/

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.TraceRung
open Aperanton.SwapDefectEnlargement Aperanton.SwapDefectEverySide
open Aperanton.BalabanSeamCancellation4D

namespace Aperanton.WilsonGramVacuum4D

noncomputable section

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (M : Fin 3 → ℕ) [∀ a, NeZero (M a)]

/-- The additive log shift per time step in the polynomial approximation. -/
def shift (d : ℕ) (β : ℝ) (M : Fin 3 → ℕ) : ℝ :=
  (6 * ∏ a, (M a : ℝ)) * (β * ((d : ℝ) + 1))

private theorem log_split (hβ : 0 ≤ β) (K n : ℕ) [NeZero n] :
    Real.log (polyPartition4D G R β K (cons4 n M)) =
      (n : ℝ) * Real.log (gramTopEig G M R β K) + Real.log (normTrace G M R β K n) := by
  have hl := gramTopEig_pos G R hβ M K
  have ht := (normTrace_facts G R hβ M K n).1
  rw [polyPartition4D_eq_pow_mul_normTrace G R hβ M n (NeZero.pos n),
    Real.log_mul (pow_pos hl n).ne' (by linarith only [ht]), Real.log_pow]

private theorem log_limit (hβ : 0 ≤ β) (n : ℕ) [NeZero n] :
    Tendsto (fun K ↦ Real.log (polyPartition4D G R β K (cons4 n M))) atTop
      (𝓝 ((n : ℝ) * shift d β M + axisLog G R β M n)) := by
  have h := tendsto_log_poly G R hβ (cons4 n M)
  rw [card_plaq_cons4, mul_assoc] at h
  unfold axisLog
  rw [dite_eq_left (NeZero.pos n)]
  exact h

/-- The two-sided estimate uses the *same* matrix at both times. -/
private theorem top_squeeze (hβ : 0 ≤ β) (K n : ℕ) [NeZero n] :
    2 * (Real.log (polyPartition4D G R β K (cons4 (2 * n) M)) / ((2 * n : ℕ) : ℝ)) -
      Real.log (polyPartition4D G R β K (cons4 n M)) / (n : ℝ) ≤
        Real.log (gramTopEig G M R β K) ∧
    Real.log (gramTopEig G M R β K) ≤
      Real.log (polyPartition4D G R β K (cons4 n M)) / (n : ℝ) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  obtain ⟨ha, hb, hc, -⟩ := normTrace_facts G R hβ M K n
  have h1 : 0 ≤ Real.log (normTrace G M R β K n) := Real.log_nonneg (by linarith only [ha])
  have h2 : Real.log (normTrace G M R β K (2 * n)) ≤ Real.log (normTrace G M R β K n) :=
    Real.log_le_log (by linarith only [hb]) (by linarith only [hc])
  rw [log_split G R M hβ K (2 * n), log_split G R M hβ K n]
  push_cast
  constructor
  · field_simp
    linarith only [h2]
  · rw [le_div_iff₀ hn]
    linarith only [h1]

/-- First fix the two periods, take the cutoff large, then squeeze by the known
limit of the Wilson free energies. The constant shift is per plaquette. -/
theorem log_top_tendsto (hβ : 0 ≤ β) :
    Tendsto (fun K ↦ Real.log (gramTopEig G M R β K)) atTop
      (𝓝 (shift d β M + timeFreeEnergy G R β M)) := by
  let f : ℕ → ℝ := fun n ↦ shift d β M + axisLog G R β M (n + 1) / ((n : ℝ) + 1)
  let P : ℕ → ℕ → ℝ := fun n K ↦
    Real.log (polyPartition4D G R β K (cons4 (n + 1) M)) / ((n + 1 : ℕ) : ℝ)
  have hp (n : ℕ) : Tendsto (P n) atTop (𝓝 (f n)) := by
    have h := (log_limit G R M hβ (n + 1)).div_const ((n + 1 : ℕ) : ℝ)
    rw [add_div, mul_div_cancel_left₀ _ (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)] at h
    simpa only [P, f, Nat.cast_add, Nat.cast_one] using h
  have hf : Tendsto f atTop (𝓝 (shift d β M + timeFreeEnergy G R β M)) :=
    (tendsto_axisLog_div G R hβ M).const_add _
  have hd : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ show n ≤ 2 * n + 1 by omega) tendsto_id
  have hg : Tendsto (fun n ↦ 2 * f (2 * n + 1) - f n) atTop
      (𝓝 (shift d β M + timeFreeEnergy G R β M)) := by
    have h := ((hf.comp hd).const_mul 2).sub hf
    rw [show 2 * (shift d β M + timeFreeEnergy G R β M) -
        (shift d β M + timeFreeEnergy G R β M) = shift d β M + timeFreeEnergy G R β M by ring] at h
    exact h
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨n, hn⟩ := (hg.eventually (lt_mem_nhds hb)).exists
    filter_upwards [(((hp (2 * n + 1)).const_mul 2).sub (hp n)).eventually
      (lt_mem_nhds hn)] with K hK
    have hs := (top_squeeze G R M hβ K (n + 1)).1
    simp only [show 2 * (n + 1) = 2 * n + 1 + 1 by omega] at hs
    exact lt_of_lt_of_le hK hs
  · obtain ⟨n, hn⟩ := (hf.eventually (gt_mem_nhds hb)).exists
    filter_upwards [(hp n).eventually (gt_mem_nhds hn)] with K hK
    exact lt_of_le_of_lt (top_squeeze G R M hβ K (n + 1)).2 hK

/-- Wilson partition at period n, divided by exp(n f), less the vacuum contribution. -/
def excited (β : ℝ) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (n : ℕ) : ℝ :=
  Real.exp (timeExcitation G R β M n) - 1

/-- The vacuum cancels the entire linear log shift. -/
theorem excited_tendsto (hβ : 0 ≤ β) {n : ℕ} (hn : 0 < n) :
    Tendsto (fun K ↦ normTrace G M R β K n - 1) atTop (𝓝 (excited G R β M n)) := by
  have : NeZero n := ⟨hn.ne'⟩
  have h := (log_limit G R M hβ n).sub ((log_top_tendsto G R M hβ).const_mul (n : ℝ))
  rw [show (n : ℝ) * shift d β M + axisLog G R β M n -
      (n : ℝ) * (shift d β M + timeFreeEnergy G R β M) = timeExcitation G R β M n by
        unfold timeExcitation
        ring] at h
  refine (((Real.continuous_exp.tendsto _).comp h).sub_const 1).congr'
    (Eventually.of_forall fun K ↦ ?_)
  change Real.exp (Real.log (polyPartition4D G R β K (cons4 n M)) -
    (n : ℝ) * Real.log (gramTopEig G M R β K)) - 1 = _
  rw [log_split G R M hβ K n, add_sub_cancel_left,
      Real.exp_log (by linarith only [(normTrace_facts G R hβ M K n).1])]

theorem excited_nonneg (hβ : 0 ≤ β) {n : ℕ} (hn : 0 < n) : 0 ≤ excited G R β M n :=
  sub_nonneg.mpr (Real.one_le_exp (timeExcitation_bounds G R hβ M n hn).1)

/-- All later periods, with the full real exponent. -/
theorem excited_power (hβ : 0 ≤ β) {n p : ℕ} (hn : 0 < n) (h : n ≤ p) :
    excited G R β M p ≤ excited G R β M n ^ ((p : ℝ) / n) := by
  have ht := (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ (p : ℝ) / n)).tendsto
    (excited G R β M n)
  exact le_of_tendsto_of_tendsto' (excited_tendsto G R M hβ (hn.trans_le h))
    (ht.comp (excited_tendsto G R M hβ hn)) (fun K ↦ normTrace_sub_one_le_rpow G R hβ M K hn h)

theorem excited_square (hβ : 0 ≤ β) {n : ℕ} (hn : 0 < n) :
    excited G R β M (2 * n) ≤ excited G R β M n ^ 2 :=
  le_of_tendsto_of_tendsto' (excited_tendsto G R M hβ (Nat.mul_pos two_pos hn))
    ((excited_tendsto G R M hβ hn).pow 2) (fun K ↦ (normTrace_facts G R hβ M K n).2.2.2)

/-- Exact inversion of the two-period quotient, before any inequality. -/
theorem excited_identity {n : ℕ} (hn : 0 < n) (β : ℝ) :
    (1 + excited G R β M n) ^ 2 =
      Real.exp (et G R β n M) * (1 + excited G R β M (2 * n)) := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [et_eq, exactAxis0Defect_eq_axisLog G R β n hn]
  simp only [excited,
    show ∀ x : ℝ, 1 + (x - 1) = x from fun x ↦ by ring, sq, ← Real.exp_add]
  congr 1
  unfold timeExcitation
  push_cast
  ring

/-- The elementary half-factor. No division by the defect, including at zero. -/
theorem excited_half (hβ : 0 ≤ β) {n : ℕ} (hn : 0 < n) :
    excited G R β M n ≤ (Real.exp (et G R β n M) - 1) *
      (1 + (Real.exp (et G R β n M) - 1) ^ 2) / 2 := by
  have : NeZero n := ⟨hn.ne'⟩
  have hb : excited G R β M n ≤ Real.exp (et G R β n M) - 1 := by
    rw [et_eq]
    exact sub_le_sub (Real.exp_le_exp.mpr (timeExcitation_bounds G R hβ M n hn).2.2) le_rfl
  have h0 := excited_nonneg G R M hβ hn
  have hsq := pow_le_pow_left₀ h0 hb 2
  have hid := excited_identity G R M hn β
  have h2 := mul_le_mul_of_nonneg_left (excited_square G R M hβ hn) (Real.exp_pos (et G R β n M)).le
  have h3 := mul_le_mul_of_nonneg_left hsq (h0.trans hb)
  linarith only [hid, h2, h3]

end

end Aperanton.WilsonGramVacuum4D
