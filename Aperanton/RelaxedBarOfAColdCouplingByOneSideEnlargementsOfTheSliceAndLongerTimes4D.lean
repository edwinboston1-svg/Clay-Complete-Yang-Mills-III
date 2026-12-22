/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TrialWaveProjectedOutOfTheWilsonSliceAtTheTimeTwoCarriedToEveryLargeTruncation4D

/-!
# The relaxed bar of a cold coupling: one side of the slice enlarged at a time, and longer times

Namespace
`Aperanton.RelaxedBarOfAColdCouplingByOneSideEnlargementsOfTheSliceAndLongerTimes4D`.

For a slice `M` and a truncation `K`, `sliceTrace K n M` is the normalised trace of the slice
at the time `n` (`normTrace` of the library as a total function of the slice): one plus the
excited trace. `zt t M` is the exact partition function of the box with the time `t` over the
slice `M` (`SwapDefectEnlargement`).

* `sum_pow_pow_le_pow_sum_pow`: for nonnegative numbers and `0 < n ≤ m`,
  `(∑ q ^ m) ^ n ≤ (∑ q ^ n) ^ m`.
* `sliceTrace_facts`: `1 ≤ sliceTrace n`; it does not rise with the time; and for `0 < n ≤ m`
  `(sliceTrace m - 1) ^ n ≤ (sliceTrace n - 1) ^ m` (a longer time on one slice).
* `twoTime a b M = b log zt(a; M) - a log zt(b; M)` and `twoTime_enlarge_le`: for a side
  `M j = s` enlarged to `z ≥ s`, `twoTime h s (M[j := z]) ≤ twoTime h z M` (from `zt_swap` and
  `zt_upper`: the box reads the same with either axis as the time, and the free energy of a
  site does not rise when a side grows).
* `tendsto_sliceTrace_twoTime`: `b log sliceTrace(a) - a log sliceTrace(b)` at the truncation
  `K` tends to `twoTime a b M`.
* `eventually_enlarge`: if `sliceTrace K h M ≤ A` at every large `K`, then for every `c > 1`, at
  every large `K`, `sliceTrace K h M' ^ s ≤ c A ^ z sliceTrace K s M' ^ h` with `M' = M[j := z]`.
* `apriori_bound`, `lin_bound`, `oneSide_bound`, `longerTime_bound`: the arithmetic of one side
  and of a longer time, in powers with natural exponents.
* `eventually_side_five`: if `normTrace(4³; K; 2) - 1 ≤ 1 / 50` at every large `K`, then
  `normTrace(10³; K; 5) ≤ 1 + 1 / 90` at every large `K`. The chain: the time `3` on `4³`; the
  slice `6³`; the time `4`; the slice `8³`; the time `5`; the slice `10³`.
* `swapDefect4D_five_le_of_eventually_excited_le`, `coldCoupling_of_eventually_excited_le`:
  under that hypothesis the box of the side `5` reads at most `1 / 45` and the coupling has a
  cold box.
* `su2_first_rung_of_excited_fiftieth`, `su2_first_rung_of_projected_totals_fiftieth`,
  `su2_first_rung_of_centred_fiftieth`, `su2_first_rung_from_tenth_of_centred_fiftieth`: the
  first rung of SU(2) with `1 / 50` in the place of `exp (1 / 90) - 1` of roots 1966 and 1976.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.RelaxedBarOfAColdCouplingByOneSideEnlargementsOfTheSliceAndLongerTimes4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.FirstRungsOfTheColdOrbitAreColdCouplingsAndTheFirstRungOfSU2OnTheSideTwo4D
open Aperanton.FirstRungOfSU2FromTheNormalisedTraceOfTheSliceAtTheTimeTwo4D
open Aperanton.ThreeTotalsOfTheWilsonSliceAtTheTimeTwoCarriedToEveryLargeTruncation4D
open Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D
open Aperanton.VacuumOfTheWilsonLayerAndTheFirstRungInTheUnitsOfTheLawOfTheSlice4D
open Aperanton.FirstRungOfSU2FromTheStartOneTenthOnAnIntervalOfCouplings4D
open Aperanton.TrialWaveProjectedOutOfTheWilsonSliceAtTheTimeTwo4D
open Aperanton.SwapDefectEnlargement Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung
open Aperanton.BondMoveDecimation4D (Plane4)
open Aperanton.LayerBlockSplit4D (wilsonP)

noncomputable section

/-! ## Section 1. Sums of powers, and the arithmetic of one side and of a longer time -/

/-- **Sums of powers.** For nonnegative numbers on a finite set and `0 < n ≤ m`:
`(∑ q ^ m) ^ n ≤ (∑ q ^ n) ^ m`. -/
theorem sum_pow_pow_le_pow_sum_pow {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i) {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) :
    (∑ i ∈ s, q i ^ m) ^ n ≤ (∑ i ∈ s, q i ^ n) ^ m := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [Finset.sum_empty, Finset.sum_empty, zero_pow hn.ne',
      zero_pow (lt_of_lt_of_le hn hnm).ne']
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image s q hs
  have hS0 : 0 ≤ ∑ i ∈ s, q i ^ n := Finset.sum_nonneg fun i hi ↦ pow_nonneg (hq i hi) n
  have hxS : q x ^ n ≤ ∑ i ∈ s, q i ^ n :=
    Finset.single_le_sum (f := fun i ↦ q i ^ n) (fun i hi ↦ pow_nonneg (hq i hi) n) hx
  have hqx : 0 ≤ q x := hq x hx
  have h1 : ∑ i ∈ s, q i ^ m ≤ (∑ i ∈ s, q i ^ n) * q x ^ (m - n) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have e : q i ^ m = q i ^ n * q i ^ (m - n) := by
      rw [← pow_add]
      congr 1
      omega
    rw [e]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hq i hi) (hmax i hi) _)
      (pow_nonneg (hq i hi) n)
  have h0 : 0 ≤ ∑ i ∈ s, q i ^ m := Finset.sum_nonneg fun i hi ↦ pow_nonneg (hq i hi) m
  have e2 : ((∑ i ∈ s, q i ^ n) * q x ^ (m - n)) ^ n =
      (∑ i ∈ s, q i ^ n) ^ n * (q x ^ n) ^ (m - n) := by ring
  have e3 : (∑ i ∈ s, q i ^ n) ^ n * (∑ i ∈ s, q i ^ n) ^ (m - n) =
      (∑ i ∈ s, q i ^ n) ^ m := by
    rw [← pow_add]
    congr 1
    omega
  calc (∑ i ∈ s, q i ^ m) ^ n ≤ ((∑ i ∈ s, q i ^ n) * q x ^ (m - n)) ^ n :=
        pow_le_pow_left₀ h0 h1 n
    _ = (∑ i ∈ s, q i ^ n) ^ n * (q x ^ n) ^ (m - n) := e2
    _ ≤ (∑ i ∈ s, q i ^ n) ^ n * (∑ i ∈ s, q i ^ n) ^ (m - n) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hqx n) hxS _)
          (pow_nonneg hS0 n)
    _ = (∑ i ∈ s, q i ^ n) ^ m := e3

/-- **The first bound of one side.** If `X ^ s ≤ B Y ^ h` with `1 ≤ Y ≤ X` and `h < s`, and
`B ≤ (1 + ρ) ^ (s - h)`, then `X ≤ 1 + ρ`. -/
theorem apriori_bound {X Y B ρ : ℝ} {s h : ℕ} (hhs : h < s) (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (hYX : Y ≤ X) (hE : X ^ s ≤ B * Y ^ h) (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (h0 : B ≤ (1 + ρ) ^ (s - h)) : X ≤ 1 + ρ := by
  have hX0 : 0 < X := lt_of_lt_of_le one_pos hX
  have hXh : 0 < X ^ h := pow_pos hX0 h
  have e : X ^ s = X ^ h * X ^ (s - h) := by
    rw [← pow_add]
    congr 1
    omega
  have h1 : X ^ h * X ^ (s - h) ≤ X ^ h * B := by
    rw [← e]
    calc X ^ s ≤ B * Y ^ h := hE
      _ ≤ B * X ^ h :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_trans zero_le_one hY) hYX h) hB
      _ = X ^ h * B := mul_comm _ _
  have h2 : X ^ (s - h) ≤ B := le_of_mul_le_mul_left h1 hXh
  have h3 : X ^ (s - h) ≤ (1 + ρ) ^ (s - h) := h2.trans h0
  have hne : s - h ≠ 0 := by omega
  exact (pow_le_pow_iff_left₀ hX0.le (by linarith) hne).mp h3

/-- **One round of the bound of one side.** If `X ^ s ≤ B Y ^ h`, `(Y - 1) ^ h ≤ (X - 1) ^ s`,
`X ≤ 1 + ρ`, `1 ≤ Y`, `0 ≤ κ ≤ 1` with `ρ ^ (s - h) ≤ κ ^ h`, and
`B (1 + κ ρ') ^ h < (1 + ρ') ^ s`, then `X ≤ 1 + ρ'`: on `X - 1 ≤ ρ` the excess of `Y` is at most
`κ (X - 1)`, and `x ↦ (1 + x) ^ s / (1 + κ x) ^ h` does not fall. -/
theorem lin_bound {X Y B ρ κ ρ' : ℝ} {s h : ℕ} (hh : 0 < h) (hhs : h ≤ s)
    (hY : 1 ≤ Y) (hT : (Y - 1) ^ h ≤ (X - 1) ^ s) (hE : X ^ s ≤ B * Y ^ h) (hB : 0 ≤ B)
    (hXρ : X ≤ 1 + ρ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (h1 : ρ ^ (s - h) ≤ κ ^ h)
    (hρ' : 0 ≤ ρ') (h2 : B * (1 + κ * ρ') ^ h < (1 + ρ') ^ s) : X ≤ 1 + ρ' := by
  by_contra hcon
  have hlt : 1 + ρ' < X := not_le.mp hcon
  have hx0 : 0 ≤ X - 1 := by linarith
  have hxρ : X - 1 ≤ ρ := by linarith
  have hX0 : 0 < X := by linarith
  have hu0 : 0 < 1 + ρ' := by linarith
  -- the excess of Y is at most κ (X - 1)
  have hYk : Y - 1 ≤ κ * (X - 1) := by
    have e : (X - 1) ^ s = (X - 1) ^ h * (X - 1) ^ (s - h) := by
      rw [← pow_add]
      congr 1
      omega
    have h3 : (Y - 1) ^ h ≤ (κ * (X - 1)) ^ h := by
      calc (Y - 1) ^ h ≤ (X - 1) ^ s := hT
        _ = (X - 1) ^ h * (X - 1) ^ (s - h) := e
        _ ≤ (X - 1) ^ h * ρ ^ (s - h) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxρ _) (pow_nonneg hx0 h)
        _ ≤ (X - 1) ^ h * κ ^ h := mul_le_mul_of_nonneg_left h1 (pow_nonneg hx0 h)
        _ = (κ * (X - 1)) ^ h := (mul_comm _ _).trans (mul_pow κ (X - 1) h).symm
    exact (pow_le_pow_iff_left₀ (by linarith) (mul_nonneg hκ0 hx0) hh.ne').mp h3
  have hkx : 0 ≤ κ * (X - 1) := mul_nonneg hκ0 hx0
  have hk : 0 < 1 + κ * (X - 1) := by linarith
  have hkr : 0 ≤ 1 + κ * ρ' := by
    have := mul_nonneg hκ0 hρ'
    linarith
  have hE' : X ^ s ≤ B * (1 + κ * (X - 1)) ^ h :=
    hE.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_trans zero_le_one hY) (by linarith) h) hB)
  -- (1 + κ (X - 1)) (1 + ρ') ≤ X (1 + κ ρ')
  have hmono : (1 + κ * (X - 1)) * (1 + ρ') ≤ X * (1 + κ * ρ') := by
    have key : X * (1 + κ * ρ') - (1 + κ * (X - 1)) * (1 + ρ') =
        (1 - κ) * (X - (1 + ρ')) := by ring
    have hnn : 0 ≤ (1 - κ) * (X - (1 + ρ')) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hpow : ((1 + κ * (X - 1)) * (1 + ρ')) ^ h ≤ (X * (1 + κ * ρ')) ^ h :=
    pow_le_pow_left₀ (mul_nonneg hk.le hu0.le) hmono h
  have hus : (1 + ρ') ^ (s - h) ≤ X ^ (s - h) := pow_le_pow_left₀ hu0.le hlt.le _
  have eu : (1 + ρ') ^ s = (1 + ρ') ^ h * (1 + ρ') ^ (s - h) := by
    rw [← pow_add]
    congr 1
    omega
  have eX : X ^ s = X ^ h * X ^ (s - h) := by
    rw [← pow_add]
    congr 1
    omega
  have hmain : (1 + κ * (X - 1)) ^ h * (1 + ρ') ^ s ≤ X ^ s * (1 + κ * ρ') ^ h := by
    rw [mul_pow, mul_pow] at hpow
    calc (1 + κ * (X - 1)) ^ h * (1 + ρ') ^ s
        = ((1 + κ * (X - 1)) ^ h * (1 + ρ') ^ h) * (1 + ρ') ^ (s - h) := by
          rw [eu]
          ring
      _ ≤ (X ^ h * (1 + κ * ρ') ^ h) * (1 + ρ') ^ (s - h) :=
          mul_le_mul_of_nonneg_right hpow (pow_nonneg hu0.le _)
      _ ≤ (X ^ h * (1 + κ * ρ') ^ h) * X ^ (s - h) :=
          mul_le_mul_of_nonneg_left hus
            (mul_nonneg (pow_nonneg hX0.le h) (pow_nonneg hkr h))
      _ = X ^ s * (1 + κ * ρ') ^ h := by
          rw [eX]
          ring
  have hfin : (1 + κ * (X - 1)) ^ h * (1 + ρ') ^ s ≤
      (1 + κ * (X - 1)) ^ h * (B * (1 + κ * ρ') ^ h) := by
    calc (1 + κ * (X - 1)) ^ h * (1 + ρ') ^ s ≤ X ^ s * (1 + κ * ρ') ^ h := hmain
      _ ≤ (B * (1 + κ * (X - 1)) ^ h) * (1 + κ * ρ') ^ h :=
          mul_le_mul_of_nonneg_right hE' (pow_nonneg hkr h)
      _ = (1 + κ * (X - 1)) ^ h * (B * (1 + κ * ρ') ^ h) := by ring
  have hle := le_of_mul_le_mul_left hfin (pow_pos hk h)
  linarith

/-- **The bound of one side: the first bound and two rounds.** -/
theorem oneSide_bound {X Y B ρ₀ κ₁ ρ₁ κ₂ ρ₂ : ℝ} {s h : ℕ} (hh : 0 < h) (hhs : h < s)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hYX : Y ≤ X) (hT : (Y - 1) ^ h ≤ (X - 1) ^ s)
    (hE : X ^ s ≤ B * Y ^ h) (hB : 0 ≤ B)
    (hρ₀ : 0 ≤ ρ₀) (h0 : B ≤ (1 + ρ₀) ^ (s - h))
    (hκ₁ : 0 ≤ κ₁) (hκ₁' : κ₁ ≤ 1) (h1 : ρ₀ ^ (s - h) ≤ κ₁ ^ h)
    (hρ₁ : 0 ≤ ρ₁) (h1' : B * (1 + κ₁ * ρ₁) ^ h < (1 + ρ₁) ^ s)
    (hκ₂ : 0 ≤ κ₂) (hκ₂' : κ₂ ≤ 1) (h2 : ρ₁ ^ (s - h) ≤ κ₂ ^ h)
    (hρ₂ : 0 ≤ ρ₂) (h2' : B * (1 + κ₂ * ρ₂) ^ h < (1 + ρ₂) ^ s) : X ≤ 1 + ρ₂ :=
  lin_bound hh hhs.le hY hT hE hB
    (lin_bound hh hhs.le hY hT hE hB (apriori_bound hhs hX hY hYX hE hB hρ₀ h0)
      hκ₁ hκ₁' h1 hρ₁ h1') hκ₂ hκ₂' h2 hρ₂ h2'

/-- **The bound of a longer time.** If `(Y - 1) ^ n ≤ (X - 1) ^ m`, `1 ≤ X ≤ 1 + r`, `1 ≤ Y` and
`r ^ m ≤ τ ^ n`, then `Y ≤ 1 + τ`. -/
theorem longerTime_bound {X Y r τ : ℝ} {n m : ℕ} (hn : 0 < n) (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (hT : (Y - 1) ^ n ≤ (X - 1) ^ m) (hXr : X ≤ 1 + r) (hτ : 0 ≤ τ) (h : r ^ m ≤ τ ^ n) :
    Y ≤ 1 + τ := by
  have hx0 : 0 ≤ X - 1 := by linarith
  have h1 : (Y - 1) ^ n ≤ τ ^ n :=
    hT.trans ((pow_le_pow_left₀ hx0 (by linarith) m).trans h)
  have h2 := (pow_le_pow_iff_left₀ (by linarith) hτ hn.ne').mp h1
  linarith

/-- The three sides of a cubic slice enlarged one after the other give the larger cubic slice. -/
theorem update_three (s z : ℕ) :
    Function.update (Function.update (Function.update (fun _ : Fin 3 ↦ s) 0 z) 1 z) 2 z =
      fun _ ↦ z := by
  funext a
  fin_cases a <;> simp [Function.update]

/-! ## Section 2. The normalised trace of a slice as a total function, and the two-time form -/

section Truncation

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The normalised trace of a truncation is one plus a sum of powers of ratios in `[0, 1]`: the
ratios of the eigenvalues of the Gram slice to the largest one, the place of the largest taken
out. -/
theorem normTrace_eq_one_add_sum {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (K : ℕ) :
    ∃ (s : Finset (SliceMode M d K)) (q : SliceMode M d K → ℝ),
      (∀ i, 0 ≤ q i) ∧ (∀ i, q i ≤ 1) ∧
        ∀ n : ℕ, normTrace G M R β K n = 1 + ∑ i ∈ s, q i ^ n := by
  classical
  have hlam := gramTopEig_pos G R hβ M K
  obtain ⟨i₀, hi₀⟩ := exists_gramEig_eq_top G M R β K
  refine ⟨Finset.univ.erase i₀, fun i ↦ gramEig G M R β K i / gramTopEig G M R β K,
    fun i ↦ div_nonneg (gramEig_nonneg G M R β K i) hlam.le,
    fun i ↦ (div_le_one hlam).mpr (gramEig_le_top G M R β K i), fun n ↦ ?_⟩
  rw [normTrace_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀,
    div_self hlam.ne', one_pow]

/-- The normalised trace of a truncation as a total function of the slice (the value `1` off
the positive slices). -/
def sliceTrace {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K n : ℕ) (M : Fin 3 → ℕ) : ℝ :=
  if h : ∀ a, 0 < M a then
    haveI : ∀ a, NeZero (M a) := fun a ↦ ⟨(h a).ne'⟩
    normTrace G M R β K n
  else 1

omit [T2Space G] [SecondCountableTopology G] in
/-- On a positive slice `sliceTrace` is the normalised trace of the library. -/
theorem sliceTrace_eq {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K n : ℕ) (M : Fin 3 → ℕ)
    [∀ a, NeZero (M a)] : sliceTrace G R β K n M = normTrace G M R β K n := by
  unfold sliceTrace
  split_ifs with h
  · rfl
  · exact absurd (fun a ↦ Nat.pos_of_ne_zero (NeZero.ne (M a))) h

/-- **The facts of the normalised trace of a slice at a truncation.** It is at least one, it
does not rise with the time, and for `0 < n ≤ m` the excited trace at the time `m` to the power
`n` is at most the excited trace at the time `n` to the power `m`. -/
theorem sliceTrace_facts {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (K : ℕ)
    {M : Fin 3 → ℕ} (hM : ∀ a, 0 < M a) :
    (∀ n : ℕ, 1 ≤ sliceTrace G R β K n M) ∧
      (∀ n m : ℕ, n ≤ m → sliceTrace G R β K m M ≤ sliceTrace G R β K n M) ∧
      ∀ n m : ℕ, 0 < n → n ≤ m →
        (sliceTrace G R β K m M - 1) ^ n ≤ (sliceTrace G R β K n M - 1) ^ m := by
  have : ∀ a, NeZero (M a) := fun a ↦ ⟨(hM a).ne'⟩
  obtain ⟨s, q, hq0, hq1, hT⟩ := normTrace_eq_one_add_sum G R hβ M K
  have hnt : ∀ n : ℕ, sliceTrace G R β K n M = 1 + ∑ i ∈ s, q i ^ n := fun n ↦ by
    rw [sliceTrace_eq G R β K n M, hT n]
  refine ⟨fun n ↦ ?_, fun n m hnm ↦ ?_, fun n m hn hnm ↦ ?_⟩
  · rw [hnt n]
    have h0 : 0 ≤ ∑ i ∈ s, q i ^ n := Finset.sum_nonneg fun i _ ↦ pow_nonneg (hq0 i) n
    linarith
  · rw [hnt n, hnt m]
    have h0 : ∑ i ∈ s, q i ^ m ≤ ∑ i ∈ s, q i ^ n :=
      Finset.sum_le_sum fun i _ ↦ pow_le_pow_of_le_one (hq0 i) (hq1 i) hnm
    linarith
  · rw [hnt n, hnt m, add_sub_cancel_left, add_sub_cancel_left]
    exact sum_pow_pow_le_pow_sum_pow s q (fun i _ ↦ hq0 i) hn hnm

/-- The two-time form of a slice: `b log Z(a) - a log Z(b)`, with `Z(t)` the exact partition
function of the box with the time `t` over the slice. -/
def twoTime {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (a b : ℕ) (M : Fin 3 → ℕ) : ℝ :=
  (b : ℝ) * Real.log (zt G R β a M) - (a : ℝ) * Real.log (zt G R β b M)

/-- **One side of a slice enlarged, on the exact partition functions.** For a slice `M` with the
side `M j = s`, a larger side `z ≥ s` and a time `h > 0`:
`twoTime h s (M[j := z]) ≤ twoTime h z M`. The box with the side `z` on the axis `j` and the time
`s` is the box with the side `s` on the axis `j` and the time `z`; and on the slice with the side
`h` on the axis `j` the free energy of a site does not rise from the time `s` to the time
`z`. -/
theorem twoTime_enlarge_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {M : Fin 3 → ℕ} (hM : ∀ a, 0 < M a) (j : Fin 3) {s z h : ℕ} (hMj : M j = s)
    (hsz : s ≤ z) (hh : 0 < h) :
    twoTime G R β h s (Function.update M j z) ≤ twoTime G R β h z M := by
  have hs : 0 < s := hMj ▸ hM j
  have hz : 0 < z := lt_of_lt_of_le hs hsz
  have hMeq : Function.update M j s = M := by
    rw [← hMj]
    exact Function.update_eq_self j M
  have e1 : zt G R β s (Function.update M j z) = zt G R β z M := by
    have h1 := zt_swap G R β s (Function.update M j z) j hs (update_pos hM j hz)
    rw [Function.update_self, Function.update_idem, hMeq] at h1
    exact h1
  have e2 : zt G R β h (Function.update M j z) = zt G R β z (Function.update M j h) := by
    have h1 := zt_swap G R β h (Function.update M j z) j hh (update_pos hM j hz)
    rw [Function.update_self, Function.update_idem] at h1
    exact h1
  have e3 : zt G R β h M = zt G R β s (Function.update M j h) := by
    have h1 := zt_swap G R β h M j hh hM
    rw [hMj] at h1
    exact h1
  have hU := zt_upper G R hβ (Function.update M j h) (update_pos hM j hh) hs hsz
  unfold twoTime
  rw [e1, e2, e3]
  linarith

/-- **The two-time form of the truncations tends to the exact one.** -/
theorem tendsto_sliceTrace_twoTime {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {M : Fin 3 → ℕ} (hM : ∀ a, 0 < M a) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun K : ℕ ↦ (b : ℝ) * Real.log (sliceTrace G R β K a M) -
        (a : ℝ) * Real.log (sliceTrace G R β K b M)) atTop (nhds (twoTime G R β a b M)) := by
  have : ∀ c, NeZero (M c) := fun c ↦ ⟨(hM c).ne'⟩
  have : NeZero a := ⟨ha.ne'⟩
  have : NeZero b := ⟨hb.ne'⟩
  have ta := tendsto_log_poly G R hβ (cons4 a M)
  have tb := tendsto_log_poly G R hβ (cons4 b M)
  have hlim : (b : ℝ) * ((Fintype.card (Plaquette4D (cons4 a M)) : ℝ) * (β * ((d : ℝ) + 1)) +
        Real.log (wilsonPartition4D G (charPlaq G R) β (cons4 a M))) -
      (a : ℝ) * ((Fintype.card (Plaquette4D (cons4 b M)) : ℝ) * (β * ((d : ℝ) + 1)) +
        Real.log (wilsonPartition4D G (charPlaq G R) β (cons4 b M))) =
      twoTime G R β a b M := by
    unfold twoTime
    rw [zt_eq G R β a M, zt_eq G R β b M, card_plaq_cons4 a M, card_plaq_cons4 b M]
    ring
  have hcomb : Tendsto (fun K : ℕ ↦ (b : ℝ) * Real.log (polyPartition4D G R β K (cons4 a M)) -
      (a : ℝ) * Real.log (polyPartition4D G R β K (cons4 b M))) atTop
      (nhds (twoTime G R β a b M)) := by
    rw [← hlim]
    exact (ta.const_mul (b : ℝ)).sub (tb.const_mul (a : ℝ))
  refine hcomb.congr' (Filter.Eventually.of_forall fun K ↦ ?_)
  have hlam := gramTopEig_pos G R hβ M K
  have f := sliceTrace_facts G R hβ K hM
  have hNa : 0 < sliceTrace G R β K a M := lt_of_lt_of_le one_pos (f.1 a)
  have hNb : 0 < sliceTrace G R β K b M := lt_of_lt_of_le one_pos (f.1 b)
  have ea := polyPartition4D_eq_pow_mul_normTrace G R (K := K) hβ M a ha
  have eb := polyPartition4D_eq_pow_mul_normTrace G R (K := K) hβ M b hb
  rw [← sliceTrace_eq G R β K a M] at ea
  rw [← sliceTrace_eq G R β K b M] at eb
  change (b : ℝ) * Real.log (polyPartition4D G R β K (cons4 a M)) -
      (a : ℝ) * Real.log (polyPartition4D G R β K (cons4 b M)) =
    (b : ℝ) * Real.log (sliceTrace G R β K a M) - (a : ℝ) * Real.log (sliceTrace G R β K b M)
  rw [ea, eb, Real.log_mul (pow_pos hlam a).ne' hNa.ne',
    Real.log_mul (pow_pos hlam b).ne' hNb.ne', Real.log_pow, Real.log_pow]
  ring

/-- **The step of one side, at every large truncation.** For a slice `M` with the side
`M j = s`, a larger side `z ≥ s`, a time `h > 0` and `M' = M[j := z]`: if the normalised trace
of `M` at the time `h` is at most `A` at every large truncation, then for every `c > 1`, at every
large truncation, `sliceTrace h M' ^ s ≤ c A ^ z sliceTrace s M' ^ h`. -/
theorem eventually_enlarge {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {M : Fin 3 → ℕ} (hM : ∀ a, 0 < M a) (j : Fin 3) {s z h : ℕ} (hMj : M j = s)
    (hsz : s ≤ z) (hh : 0 < h) {A c : ℝ} (hA : 0 < A) (hc : 1 < c)
    (hev : ∀ᶠ K : ℕ in atTop, sliceTrace G R β K h M ≤ A) :
    ∀ᶠ K : ℕ in atTop,
      sliceTrace G R β K h (Function.update M j z) ^ s ≤
        c * A ^ z * sliceTrace G R β K s (Function.update M j z) ^ h := by
  have hs : 0 < s := hMj ▸ hM j
  have hz : 0 < z := lt_of_lt_of_le hs hsz
  have hM' : ∀ a, 0 < Function.update M j z a := update_pos hM j hz
  have hold : twoTime G R β h z M ≤ (z : ℝ) * Real.log A := by
    refine le_of_tendsto (tendsto_sliceTrace_twoTime G R hβ hM hh hz) ?_
    filter_upwards [hev] with K hK
    have f := sliceTrace_facts G R hβ K hM
    have h1 : 0 < sliceTrace G R β K h M := lt_of_lt_of_le one_pos (f.1 h)
    have h2 : Real.log (sliceTrace G R β K h M) ≤ Real.log A := Real.log_le_log h1 hK
    have h3 : 0 ≤ Real.log (sliceTrace G R β K z M) := Real.log_nonneg (f.1 z)
    have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) z)
    have h5 := mul_nonneg (Nat.cast_nonneg (α := ℝ) h) h3
    linarith
  have hnew : twoTime G R β h s (Function.update M j z) <
      (z : ℝ) * Real.log A + Real.log c :=
    lt_of_le_of_lt ((twoTime_enlarge_le G R hβ hM j hMj hsz hh).trans hold)
      (lt_add_of_pos_right _ (Real.log_pos hc))
  filter_upwards [(tendsto_sliceTrace_twoTime G R hβ hM' hh hs).eventually_lt_const hnew]
    with K hK
  have f := sliceTrace_facts G R hβ K hM'
  have hX : 0 < sliceTrace G R β K h (Function.update M j z) :=
    lt_of_lt_of_le one_pos (f.1 h)
  have hY : 0 < sliceTrace G R β K s (Function.update M j z) :=
    lt_of_lt_of_le one_pos (f.1 s)
  have hc0 : 0 < c := lt_trans one_pos hc
  have hcA : 0 < c * A ^ z := mul_pos hc0 (pow_pos hA z)
  have hR : 0 < c * A ^ z * sliceTrace G R β K s (Function.update M j z) ^ h :=
    mul_pos hcA (pow_pos hY h)
  rw [← Real.log_le_log_iff (pow_pos hX s) hR, Real.log_pow,
    Real.log_mul hcA.ne' (pow_pos hY h).ne', Real.log_mul hc0.ne' (pow_pos hA z).ne',
    Real.log_pow, Real.log_pow]
  linarith

/-- **A longer time on one slice, at every large truncation.** -/
theorem eventually_longerTime {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {M : Fin 3 → ℕ} (hM : ∀ a, 0 < M a) {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) {r τ : ℝ}
    (hτ : 0 ≤ τ) (h : r ^ m ≤ τ ^ n)
    (hev : ∀ᶠ K : ℕ in atTop, sliceTrace G R β K n M ≤ 1 + r) :
    ∀ᶠ K : ℕ in atTop, sliceTrace G R β K m M ≤ 1 + τ := by
  filter_upwards [hev] with K hK
  have f := sliceTrace_facts G R hβ K hM
  exact longerTime_bound hn (f.1 n) (f.1 m) (f.2.2 n m hn hnm) hK hτ h

/-- **One side of a slice enlarged, at every large truncation, with its arithmetic.** For a
slice `M` with the side `M j = s`, a larger side `z`, a time `0 < h < s`: if the normalised trace
of `M` at the time `h` is at most `1 + r` at every large truncation, and the numbers
`ρ₀, κ₁, ρ₁, κ₂, ρ₂` pass the first bound and the two rounds of `oneSide_bound` with
`B = c (1 + r) ^ z`, then the normalised trace of `M[j := z]` at the time `h` is at most
`1 + ρ₂` at every large truncation. -/
theorem eventually_oneSide {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {M : Fin 3 → ℕ} (hM : ∀ a, 0 < M a) (j : Fin 3) {s z h : ℕ} (hMj : M j = s)
    (hsz : s ≤ z) (hh : 0 < h) (hhs : h < s) {r c ρ₀ κ₁ ρ₁ κ₂ ρ₂ : ℝ} (hr : 0 ≤ r)
    (hc : 1 < c) (hρ₀ : 0 ≤ ρ₀) (h0 : c * (1 + r) ^ z ≤ (1 + ρ₀) ^ (s - h))
    (hκ₁ : 0 ≤ κ₁) (hκ₁' : κ₁ ≤ 1) (h1 : ρ₀ ^ (s - h) ≤ κ₁ ^ h)
    (hρ₁ : 0 ≤ ρ₁) (h1' : c * (1 + r) ^ z * (1 + κ₁ * ρ₁) ^ h < (1 + ρ₁) ^ s)
    (hκ₂ : 0 ≤ κ₂) (hκ₂' : κ₂ ≤ 1) (h2 : ρ₁ ^ (s - h) ≤ κ₂ ^ h)
    (hρ₂ : 0 ≤ ρ₂) (h2' : c * (1 + r) ^ z * (1 + κ₂ * ρ₂) ^ h < (1 + ρ₂) ^ s)
    (hev : ∀ᶠ K : ℕ in atTop, sliceTrace G R β K h M ≤ 1 + r) :
    ∀ᶠ K : ℕ in atTop, sliceTrace G R β K h (Function.update M j z) ≤ 1 + ρ₂ := by
  have hs : 0 < s := hMj ▸ hM j
  have hz : 0 < z := lt_of_lt_of_le hs hsz
  have hM' : ∀ a, 0 < Function.update M j z a := update_pos hM j hz
  have hA : (0 : ℝ) < 1 + r := by linarith
  have hB : (0 : ℝ) ≤ c * (1 + r) ^ z := mul_nonneg (by linarith) (pow_nonneg hA.le z)
  filter_upwards [eventually_enlarge G R hβ hM j hMj hsz hh hA hc hev] with K hK
  have f := sliceTrace_facts G R hβ K hM'
  exact oneSide_bound hh hhs (f.1 h) (f.1 s) (f.2.1 h s hhs.le) (f.2.2 h s hh hhs.le) hK hB
    hρ₀ h0 hκ₁ hκ₁' h1 hρ₁ h1' hκ₂ hκ₂' h2 hρ₂ h2'

/-! ## Section 3. The chain from the slice `4³` at the time two -/

/-- **From the slice `4³` at the time two to the slice `10³` at the time five.** For `β ≥ 0`: if
the excited trace of the slice `4³` at the time `2` is at most `1 / 50` at every large
truncation, the normalised trace of the slice `10³` at the time `5` is at most `1 + 1 / 90` at
every large truncation. -/
theorem eventually_side_five {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (hev : ∀ᶠ K : ℕ in atTop, normTrace G (fun _ : Fin 3 ↦ 2 * 2) R β K 2 - 1 ≤ 1 / 50) :
    ∀ᶠ K : ℕ in atTop, normTrace G (fun _ : Fin 3 ↦ 2 * 5) R β K 5 ≤ 1 + 1 / 90 := by
  have e0 : ∀ᶠ K : ℕ in atTop,
      sliceTrace G R β K 2 (fun _ : Fin 3 ↦ 4) ≤ 1 + 20000 / 1000000 := by
    filter_upwards [hev] with K hK
    have h1 := sliceTrace_eq G R β K 2 (fun _ : Fin 3 ↦ 2 * 2)
    have h2 : sliceTrace G R β K 2 (fun _ : Fin 3 ↦ 4) =
        sliceTrace G R β K 2 (fun _ : Fin 3 ↦ 2 * 2) := rfl
    rw [h2, h1]
    linarith
  -- the time 2 → 3 on the slice 4³, then the slice 4³ → 6³ at the time 3
  have p1 : ∀ a : Fin 3, 0 < (fun _ : Fin 3 ↦ 4) a := fun _ ↦ by norm_num
  have t1 := eventually_longerTime G R hβ p1 (n := 2) (m := 3) (by norm_num) (by norm_num)
    (r := 20000 / 1000000) (τ := 2829 / 1000000) (by norm_num) (by norm_num) e0
  have a1 := eventually_oneSide G R hβ p1 0 (s := 4) (z := 6) (h := 3)
    rfl (by norm_num) (by norm_num) (by norm_num)
    (r := 2829 / 1000000) (c := 1000001 / 1000000) (ρ₀ := 17096 / 1000000)
    (κ₁ := 257612 / 1000000) (ρ₁ := 5269 / 1000000) (κ₂ := 174011 / 1000000)
    (ρ₂ := 4888 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) t1
  have p1a := update_pos p1 0 (by norm_num : 0 < 6)
  have b1 := eventually_oneSide G R hβ p1a 1 (s := 4) (z := 6) (h := 3)
    (Function.update_of_ne (by decide) _ _) (by norm_num) (by norm_num) (by norm_num)
    (r := 4888 / 1000000) (c := 1000001 / 1000000) (ρ₀ := 29690 / 1000000)
    (κ₁ := 309650 / 1000000) (ρ₁ := 9583 / 1000000) (κ₂ := 212407 / 1000000)
    (ρ₂ := 8745 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) a1
  have p1b := update_pos p1a 1 (by norm_num : 0 < 6)
  have c1 := eventually_oneSide G R hβ p1b 2 (s := 4) (z := 6) (h := 3)
    ((Function.update_of_ne (by decide) _ _).trans
      (Function.update_of_ne (by decide) _ _)) (by norm_num) (by norm_num) (by norm_num)
    (r := 8745 / 1000000) (c := 1000001 / 1000000) (ρ₀ := 53632 / 1000000)
    (κ₁ := 377116 / 1000000) (ρ₁ := 18421 / 1000000) (κ₂ := 264102 / 1000000)
    (ρ₂ := 16445 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) b1
  rw [update_three 4 6] at c1
  -- the time 3 → 4 on the slice 6³, then the slice 6³ → 8³ at the time 4
  have p2 : ∀ a : Fin 3, 0 < (fun _ : Fin 3 ↦ 6) a := fun _ ↦ by norm_num
  have t2 := eventually_longerTime G R hβ p2 (n := 3) (m := 4) (by norm_num) (by norm_num)
    (r := 16445 / 1000000) (τ := 4182 / 1000000) (by norm_num) (by norm_num) c1
  have a2 := eventually_oneSide G R hβ p2 0 (s := 6) (z := 8) (h := 4)
    rfl (by norm_num) (by norm_num) (by norm_num)
    (r := 4182 / 1000000) (c := 1000001 / 1000000) (ρ₀ := 16834 / 1000000)
    (κ₁ := 129746 / 1000000) (ρ₁ := 6112 / 1000000) (κ₂ := 78180 / 1000000)
    (ρ₂ := 5889 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) t2
  have p2a := update_pos p2 0 (by norm_num : 0 < 8)
  have b2 := eventually_oneSide G R hβ p2a 1 (s := 6) (z := 8) (h := 4)
    (Function.update_of_ne (by decide) _ _) (by norm_num) (by norm_num) (by norm_num)
    (r := 5889 / 1000000) (c := 1000001 / 1000000) (ρ₀ := 23766 / 1000000)
    (κ₁ := 154163 / 1000000) (ρ₁ := 8768 / 1000000) (κ₂ := 93638 / 1000000)
    (ρ₂ := 8388 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) a2
  have p2b := update_pos p2a 1 (by norm_num : 0 < 8)
  have c2 := eventually_oneSide G R hβ p2b 2 (s := 6) (z := 8) (h := 4)
    ((Function.update_of_ne (by decide) _ _).trans
      (Function.update_of_ne (by decide) _ _)) (by norm_num) (by norm_num) (by norm_num)
    (r := 8388 / 1000000) (c := 1000001 / 1000000) (ρ₀ := 33978 / 1000000)
    (κ₁ := 184332 / 1000000) (ρ₁ := 12789 / 1000000) (κ₂ := 113089 / 1000000)
    (ρ₂ := 12124 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) b2
  rw [update_three 6 8] at c2
  -- the time 4 → 5 on the slice 8³, then the slice 8³ → 10³ at the time 5
  have p3 : ∀ a : Fin 3, 0 < (fun _ : Fin 3 ↦ 8) a := fun _ ↦ by norm_num
  have t3 := eventually_longerTime G R hβ p3 (n := 4) (m := 5) (by norm_num) (by norm_num)
    (r := 12124 / 1000000) (τ := 4024 / 1000000) (by norm_num) (by norm_num) c2
  have a3 := eventually_oneSide G R hβ p3 0 (s := 8) (z := 10) (h := 5)
    rfl (by norm_num) (by norm_num) (by norm_num)
    (r := 4024 / 1000000) (c := 1000001 / 1000000) (ρ₀ := 13477 / 1000000)
    (κ₁ := 75467 / 1000000) (ρ₁ := 5284 / 1000000) (κ₂ := 43031 / 1000000)
    (ρ₂ := 5173 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) t3
  have p3a := update_pos p3 0 (by norm_num : 0 < 10)
  have b3 := eventually_oneSide G R hβ p3a 1 (s := 8) (z := 10) (h := 5)
    (Function.update_of_ne (by decide) _ _) (by norm_num) (by norm_num) (by norm_num)
    (r := 5173 / 1000000) (c := 1000001 / 1000000) (ρ₀ := 17348 / 1000000)
    (κ₁ := 87812 / 1000000) (ρ₁ := 6849 / 1000000) (κ₂ := 50278 / 1000000)
    (ρ₂ := 6682 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) a3
  have p3b := update_pos p3a 1 (by norm_num : 0 < 10)
  have c3 := eventually_oneSide G R hβ p3b 2 (s := 8) (z := 10) (h := 5)
    ((Function.update_of_ne (by decide) _ _).trans
      (Function.update_of_ne (by decide) _ _)) (by norm_num) (by norm_num) (by norm_num)
    (r := 6682 / 1000000) (c := 1000001 / 1000000) (ρ₀ := 22448 / 1000000)
    (κ₁ := 102496 / 1000000) (ρ₁ := 8937 / 1000000) (κ₂ := 58982 / 1000000)
    (ρ₂ := 8683 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) b3
  rw [update_three 8 10] at c3
  filter_upwards [c3] with K hK
  have h1 := sliceTrace_eq G R β K 5 (fun _ : Fin 3 ↦ 2 * 5)
  have h2 : sliceTrace G R β K 5 (fun _ : Fin 3 ↦ 10) =
      sliceTrace G R β K 5 (fun _ : Fin 3 ↦ 2 * 5) := rfl
  rw [h2, h1] at hK
  linarith

/-- **The box of the side five from the excited trace of the slice `4³` at the time two.** For
the plaquette function of a representation and `β ≥ 0`: if the excited trace of the slice `4³`
at the time `2` is at most `1 / 50` at every large truncation, the box of the side `5` reads at
most `1 / 45`. -/
theorem swapDefect4D_five_le_of_eventually_excited_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β)
    (hev : ∀ᶠ K : ℕ in atTop, normTrace G (fun _ : Fin 3 ↦ 2 * 2) R β K 2 - 1 ≤ 1 / 50) :
    swapDefect4D G (charPlaq G R) β 5 ≤ 1 / 45 := by
  refine swapDefect4D_le_of_eventually_normTrace_le_exp G R hβ 5 ?_
  filter_upwards [eventually_side_five G R hβ hev] with K hK
  have e : (1 / 45 : ℝ) / 2 = 1 / 90 := by norm_num
  rw [e]
  have h1 := Real.add_one_le_exp (1 / 90 : ℝ)
  linarith

/-- **A cold box from the excited trace of the slice `4³` at the time two.** Under the
hypothesis of `swapDefect4D_five_le_of_eventually_excited_le` the coupling has a cold box (the
box of the side `80`). -/
theorem coldCoupling_of_eventually_excited_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β)
    (hev : ∀ᶠ K : ℕ in atTop, normTrace G (fun _ : Fin 3 ↦ 2 * 2) R β K 2 - 1 ≤ 1 / 50) :
    ColdCoupling (swapDefect4D G (charPlaq G R)) β :=
  ⟨16 * 5, by norm_num,
    swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth G R β 5
      (swapDefect4D_five_le_of_eventually_excited_le G R hβ hev)⟩

end Truncation

/-! ## Section 4. The first rung of SU(2) at the bar `1 / 50` -/

/-- **The first rung of SU(2) from the excited trace of the slice `4³` at the time two.** For
`0 < x₀ ≤ 241 / 2000` and `x₁ = carrierTwoLoopStep x₀`: if at `x₁` the excited trace of the
slice `4³` at the time `2` is at most `1 / 50` at every large truncation, then the coupling `x₁`
has a cold box, and there is a base side `M₁ > 0` such that for every `M ≥ M₁` the box of the
side `M` at `x₀` reads at most `1 / 700` and `A(x₁; 2M) ≤ A(x₀; M) + 1 / 700`. -/
theorem su2_first_rung_of_excited_fiftieth {x₀ : ℝ} (hx₀ : 0 < x₀) (hx₀' : x₀ ≤ 241 / 2000)
    (hev : ∀ᶠ K : ℕ in atTop,
      normTrace SU2Group (fun _ : Fin 3 ↦ 2 * 2)
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).rep
          (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
            su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) K 2 - 1 ≤
        1 / 50) :
    ColdCoupling
        (swapDefect4D SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).wilsonPlaq)
        (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
          su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) ∧
      ∃ M₁ : ℕ, 0 < M₁ ∧ ∀ M : ℕ, M₁ ≤ M →
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq x₀ M ≤ 1 / 700 ∧
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq
            (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
              su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) (2 * M) ≤
          swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq x₀ M + 1 / 700 := by
  have hx1 : (0 : ℝ) ≤ carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀ :=
    le_trans (by norm_num) (su2_carrierTwoLoopStep_ge hx₀)
  have h5 : swapDefect4D SU2Group
      (charPlaq SU2Group (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful).rep)
      (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) 5 ≤ 1 / 45 :=
    swapDefect4D_five_le_of_eventually_excited_le SU2Group _ hx1 hev
  have hcold : ColdCoupling
      (swapDefect4D SU2Group
        (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
          su2_carrier_faithful).wilsonPlaq)
      (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) :=
    ⟨16 * 5, by norm_num,
      swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth SU2Group
        (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
          su2_carrier_faithful).rep _ 5 h5⟩
  refine ⟨hcold, ?_⟩
  obtain ⟨M₁, hM₁, h⟩ := (su2_first_rung_iff_coldCoupling hx₀ hx₀').mpr hcold
  refine ⟨M₁, hM₁, fun M hM ↦ ⟨(h M hM).1, ?_⟩⟩
  have h0 : 0 ≤ swapDefect4D SU2Group
      (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
        su2_carrier_faithful).wilsonPlaq x₀ M :=
    (interfaceICrit_swapDefect4D_char SU2Group
      (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
        su2_carrier_faithful).rep).hA_nonneg x₀ M
  have h2 := (h M hM).2
  linarith

/-- **The first rung of SU(2) from the projected totals of the slice `4³`, at the bar
`1 / 50`.** For `0 < x₀ ≤ 241 / 2000`, `x₁ = carrierTwoLoopStep x₀` and `w` Wilson's weight
`exp (x₁ χ)`: if on the slice `4³` `projectedTotals w < 1 / 50`, the conclusion of
`su2_first_rung_of_excited_fiftieth` holds. -/
theorem su2_first_rung_of_projected_totals_fiftieth {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hx₀' : x₀ ≤ 241 / 2000) {w : Plane4 → SU2Group → ℝ}
    (hw : w = wilsonP (charPlaq SU2Group
        (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
          su2_carrier_faithful).rep)
      (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀))
    (hlt : projectedTotals SU2Group (fun _ : Fin 3 ↦ 2 * 2) w < 1 / 50) :
    ColdCoupling
        (swapDefect4D SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).wilsonPlaq)
        (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
          su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) ∧
      ∃ M₁ : ℕ, 0 < M₁ ∧ ∀ M : ℕ, M₁ ≤ M →
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq x₀ M ≤ 1 / 700 ∧
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq
            (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
              su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) (2 * M) ≤
          swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq x₀ M + 1 / 700 := by
  subst hw
  have hx1 : (0 : ℝ) ≤ carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀ :=
    le_trans (by norm_num) (su2_carrierTwoLoopStep_ge hx₀)
  exact su2_first_rung_of_excited_fiftieth hx₀ hx₀'
    (eventually_excited_le_of_wilson SU2Group _ hx1 (fun _ : Fin 3 ↦ 2 * 2) hlt)

/-- **The first rung of SU(2) from the doubly centred layer on the slice `4³`, at the bar
`1 / 50`.** For `0 < x₀ ≤ 241 / 2000`, `x₁ = carrierTwoLoopStep x₀` and `w` Wilson's weight
`exp (x₁ χ)`: if on the slice `4³`
`kernelSq w q² - 2 halfImageSq w q + t² < (1 / 50) (vacLevel w q²)²`, the conclusion of
`su2_first_rung_of_excited_fiftieth` holds. -/
theorem su2_first_rung_of_centred_fiftieth {x₀ : ℝ} (hx₀ : 0 < x₀) (hx₀' : x₀ ≤ 241 / 2000)
    {w : Plane4 → SU2Group → ℝ}
    (hw : w = wilsonP (charPlaq SU2Group
        (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
          su2_carrier_faithful).rep)
      (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀))
    (h :
      kernelSq SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
            halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w ^ 2 -
          2 * (halfImageSq SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
            halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w) +
        kernelForm SU2Group (fun _ : Fin 3 ↦ 2 * 2) w (halfOf SU2Group w) ^ 2 <
      1 / 50 *
        (vacLevel SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
          halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w ^ 2) ^ 2) :
    ColdCoupling
        (swapDefect4D SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).wilsonPlaq)
        (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
          su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) ∧
      ∃ M₁ : ℕ, 0 < M₁ ∧ ∀ M : ℕ, M₁ ≤ M →
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq x₀ M ≤ 1 / 700 ∧
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq
            (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
              su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) (2 * M) ≤
          swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq x₀ M + 1 / 700 := by
  have hx1 : (0 : ℝ) ≤ carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀ :=
    le_trans (by norm_num) (su2_carrierTwoLoopStep_ge hx₀)
  have hε : (0 : ℝ) < 1 / 50 := by norm_num
  have hlt : projectedTotals SU2Group (fun _ : Fin 3 ↦ 2 * 2) w < 1 / 50 := by
    subst hw
    exact projectedTotals_lt_of_centred SU2Group (posLayer_wilsonP SU2Group _ hx1 _) hε h
  exact su2_first_rung_of_projected_totals_fiftieth hx₀ hx₀' hw hlt

/-- **The first rung of SU(2) from the start `1/10`, from the doubly centred layer on an
interval of couplings, at the bar `1 / 50`.** If on the slice `4³`, at Wilson's weight
`w = exp (β χ)` for every `β` between `0.32956` and `0.32957`,
`kernelSq w q² - 2 halfImageSq w q + t² < (1 / 50) (vacLevel w q²)²`, then the coupling
`x₁ = carrierTwoLoopStep (1/10)` has a cold box, and there is a base side `M₁ > 0` such that for
every `M ≥ M₁` the box of the side `M` at `1/10` reads at most `1 / 700` and
`A(x₁; 2M) ≤ A(1/10; M) + 1 / 700`. -/
theorem su2_first_rung_from_tenth_of_centred_fiftieth
    (h : ∀ β : ℝ, 32956 / 100000 ≤ β → β ≤ 32957 / 100000 →
      ∀ w : Plane4 → SU2Group → ℝ,
        w = wilsonP (charPlaq SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).rep) β →
        kernelSq SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
              halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w ^ 2 -
            2 * (halfImageSq SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
              halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w) +
          kernelForm SU2Group (fun _ : Fin 3 ↦ 2 * 2) w (halfOf SU2Group w) ^ 2 <
        1 / 50 *
          (vacLevel SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
            halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w ^ 2) ^ 2) :
    ColdCoupling
        (swapDefect4D SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).wilsonPlaq)
        (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
          su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) (1 / 10)) ∧
      ∃ M₁ : ℕ, 0 < M₁ ∧ ∀ M : ℕ, M₁ ≤ M →
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq (1 / 10) M ≤ 1 / 700 ∧
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq
            (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
              su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) (1 / 10)) (2 * M) ≤
          swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq (1 / 10) M + 1 / 700 :=
  su2_first_rung_of_centred_fiftieth (by norm_num) (by norm_num) rfl
    (h _ su2_carrierTwoLoopStep_tenth_bounds.1 su2_carrierTwoLoopStep_tenth_bounds.2 _ rfl)

end

end Aperanton.RelaxedBarOfAColdCouplingByOneSideEnlargementsOfTheSliceAndLongerTimes4D
