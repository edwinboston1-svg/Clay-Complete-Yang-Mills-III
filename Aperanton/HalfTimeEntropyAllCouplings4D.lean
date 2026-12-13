/-
  Aperanton/HalfTimeEntropyAllCouplings4D.lean -- THE ENTROPY OF THE LEVELS WITH NO COLD PREMISE:
  AT EVERY COUPLING AND EVERY TRUNCATION THE ENTROPY OF THE EXCITED LEVELS AT THE TIME `2L` IS AT
  MOST `2 S (P - log S)`, `S` THE EXCITED TRACE AT THE TIME `2L` AND `P` THE TRUNCATED DEFECT AT
  THE TIME `L` OVER THE SAME SLICE.

  The page:
  DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 138 (staked before this module, commit b4d9d21d78); rows HE1 to HE7.

  WHY.  `KillingCurvatureAndHalfTimeEntropy4D.doubled_box_halfTime_entropy_eventually_le` bounds
  the entropy of the levels of the box `2N` where the box `N` is at most `1/75`: the cold side of
  the box `2N`.  The slope contract (`RungOrbitUnboundedCold4D.unboundedCold_of_linear_slopes`)
  asks the slope of a box on its own sublevel, where the half-side box is hot.  The rows here take
  no premise on any box.

  HE1  `entropy_le_halfTime_finset`: Jensen's bound `∑ w log (1/w) ≤ 2 S log (H/S)` on a finset
       with weights that may vanish (the kernel's `halfTime_jensen` asks positive weights).
  HE2  `entropy_le_sublevel`: the scalar sublevel row, with `A = 2 log (1 + S) - log (1 + Q)`
       at most `1/70`.
  HE3  `normTrace_le_exp_polyAxis0Defect`, `polyAxis0Defect_nonneg`: the truncated defect is at
       least the logarithm of the normalised trace at the same time.
  HE4  `gram_entropy_le`: THE ROW, for every slice, time, truncation and coupling `β ≥ 0`.
  HE5  `gram_entropy_le_sublevel`: the row where the truncated defect at the time `2L` is at most
       `1/70`: twice the entropy is at most `(280/69) A (log (1/A) + P + log 2)`.
  HE6  `eventually_polyAxis0Defect_le`: the truncated defect is eventually below the exact one
       plus any `ε > 0`.
  HE7  `gram_entropy_eventually_le`: ON `swapDefect4D`.  On the sublevel of the box `2N` the row
       HE5 with the exact defect `X` of the flat box (time `N` over `(4N)³`) in the place of `P`.

  WHAT THIS IS NOT.  A bound of `X`, of the slope, or of the one-sided rate of the tool's row
  `hasDerivAt_defect_le_entropy_of_oneSided`: on a sublevel `X ≤ C (k + 1)` and that rate are both
  open.  Jensen's inequality and the sandwich `log (1 + S) ≤ D ≤ 2 log (1 + S)` are classical
  (`W = 0`); every statement here holds for every compact group, the circle included.  (UNB) is
  not proved.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.SwapDefectTraceRung4D
import Aperanton.GibbsLogSlopeLevels

set_option linter.style.header false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.TraceRung Aperanton.GibbsDefectControl

namespace Aperanton.HalfTimeEntropyAllCouplings4D

noncomputable section

/-! ## HE1, HE2. The scalar rows -/

/-- **HE1.**  Jensen's bound of the entropy of a family of weights by its half-time sum, on a
finset and with weights that may vanish: `∑ w log (1/w) ≤ 2 S log (H/S)`. -/
theorem entropy_le_halfTime_finset {ι : Type*} (t : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ t, 0 ≤ w i) :
    ∑ i ∈ t, w i * Real.log (1 / w i) ≤
      2 * (∑ i ∈ t, w i) * Real.log ((∑ i ∈ t, Real.sqrt (w i)) / ∑ i ∈ t, w i) := by
  classical
  have hpos : ∀ i ∈ t, w i ≠ 0 → 0 < w i := fun i hi hne ↦
    lt_of_le_of_ne (hw i hi) (Ne.symm hne)
  have h1 : ∑ i ∈ t with 0 < w i, w i * Real.log (1 / w i) =
      ∑ i ∈ t, w i * Real.log (1 / w i) :=
    Finset.sum_filter_of_ne fun i hi hne ↦ hpos i hi (left_ne_zero_of_mul hne)
  have h2 : ∑ i ∈ t with 0 < w i, w i = ∑ i ∈ t, w i :=
    Finset.sum_filter_of_ne fun i hi hne ↦ hpos i hi hne
  have h3 : ∑ i ∈ t with 0 < w i, Real.sqrt (w i) = ∑ i ∈ t, Real.sqrt (w i) :=
    Finset.sum_filter_of_ne fun i hi hne ↦ hpos i hi fun h0 ↦ hne (by rw [h0, Real.sqrt_zero])
  rw [← h1, ← h2, ← h3]
  rcases (t.filter fun i ↦ 0 < w i).eq_empty_or_nonempty with he | hne
  · rw [he]
    simp
  · have : Nonempty ↥(t.filter fun i ↦ 0 < w i) := hne.to_subtype
    have hJ : ∑ j : ↥(t.filter fun i ↦ 0 < w i), w j.1 * Real.log (1 / w j.1) ≤
        2 * (∑ j : ↥(t.filter fun i ↦ 0 < w i), w j.1) *
          Real.log ((∑ j : ↥(t.filter fun i ↦ 0 < w i), Real.sqrt (w j.1)) /
            ∑ j : ↥(t.filter fun i ↦ 0 < w i), w j.1) :=
      halfTime_jensen (fun j : ↥(t.filter fun i ↦ 0 < w i) ↦ w j.1)
        (fun j ↦ (Finset.mem_filter.mp j.2).2)
    have e1 : ∑ j : ↥(t.filter fun i ↦ 0 < w i), w j.1 * Real.log (1 / w j.1) =
        ∑ i ∈ t with 0 < w i, w i * Real.log (1 / w i) :=
      Finset.sum_coe_sort (t.filter fun i ↦ 0 < w i) (fun i ↦ w i * Real.log (1 / w i))
    have e2 : ∑ j : ↥(t.filter fun i ↦ 0 < w i), w j.1 = ∑ i ∈ t with 0 < w i, w i :=
      Finset.sum_coe_sort (t.filter fun i ↦ 0 < w i) w
    have e3 : ∑ j : ↥(t.filter fun i ↦ 0 < w i), Real.sqrt (w j.1) =
        ∑ i ∈ t with 0 < w i, Real.sqrt (w i) :=
      Finset.sum_coe_sort (t.filter fun i ↦ 0 < w i) (fun i ↦ Real.sqrt (w i))
    rw [e1, e2, e3] at hJ
    exact hJ

/-- **HE2, THE SCALAR SUBLEVEL ROW.**  Weights in `[0, 1]` on a finset, with
`A = 2 log (1 + S) - log (1 + Q)` at most `1/70` and the half-time sum at most `Hs`: twice the
entropy is at most `(280/69) A (log (1/A) + log (1 + Hs) + log 2)`. -/
theorem entropy_le_sublevel {ι : Type*} (t : Finset ι) (w : ι → ℝ)
    (hw0 : ∀ i ∈ t, 0 ≤ w i) (hw1 : ∀ i ∈ t, w i ≤ 1) {Hs : ℝ}
    (hH : ∑ i ∈ t, Real.sqrt (w i) ≤ Hs)
    (hA : 2 * Real.log (1 + ∑ i ∈ t, w i) - Real.log (1 + ∑ i ∈ t, w i ^ 2) ≤ 1 / 70) :
    2 * ∑ i ∈ t, w i * Real.log (1 / w i) ≤
      280 / 69 * ((2 * Real.log (1 + ∑ i ∈ t, w i) - Real.log (1 + ∑ i ∈ t, w i ^ 2)) *
        (Real.log (1 / (2 * Real.log (1 + ∑ i ∈ t, w i) - Real.log (1 + ∑ i ∈ t, w i ^ 2))) +
          Real.log (1 + Hs) + Real.log 2)) := by
  have hJ := entropy_le_halfTime_finset t w hw0
  have hS0 : 0 ≤ ∑ i ∈ t, w i := Finset.sum_nonneg hw0
  have hQ0 : 0 ≤ ∑ i ∈ t, w i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hQS : ∑ i ∈ t, w i ^ 2 ≤ ∑ i ∈ t, w i := Finset.sum_le_sum fun i hi ↦ by
    have h0 := hw0 i hi
    have h1 := hw1 i hi
    nlinarith
  have hSH : ∑ i ∈ t, w i ≤ ∑ i ∈ t, Real.sqrt (w i) := Finset.sum_le_sum fun i hi ↦ by
    have hs0 := Real.sqrt_nonneg (w i)
    have hs1 : Real.sqrt (w i) ≤ 1 := by
      have h := Real.sqrt_le_sqrt (hw1 i hi)
      rwa [Real.sqrt_one] at h
    have hss : Real.sqrt (w i) * Real.sqrt (w i) = w i := Real.mul_self_sqrt (hw0 i hi)
    nlinarith
  generalize hSdef : ∑ i ∈ t, w i = S at *
  generalize hQdef : ∑ i ∈ t, w i ^ 2 = Q at *
  generalize hHdef : ∑ i ∈ t, Real.sqrt (w i) = H at *
  generalize hWdef : ∑ i ∈ t, w i * Real.log (1 / w i) = W at *
  have hlogS0 : 0 ≤ Real.log (1 + S) := Real.log_nonneg (by linarith)
  have hlogQ0 : 0 ≤ Real.log (1 + Q) := Real.log_nonneg (by linarith)
  have hlogQS : Real.log (1 + Q) ≤ Real.log (1 + S) :=
    Real.log_le_log (by linarith) (by linarith)
  have hA_lo : Real.log (1 + S) ≤ 2 * Real.log (1 + S) - Real.log (1 + Q) := by linarith
  have hA_le_2S : 2 * Real.log (1 + S) - Real.log (1 + Q) ≤ 2 * S := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + S by linarith)
    linarith
  generalize hAdef : 2 * Real.log (1 + S) - Real.log (1 + Q) = A at *
  have hA0 : 0 ≤ A := le_trans hlogS0 hA_lo
  have hS_le : S ≤ 70 / 69 * A := by
    have h1 : 1 + S ≤ Real.exp A := by
      have h := Real.exp_le_exp.mpr hA_lo
      rwa [Real.exp_log (by linarith)] at h
    have h2 : Real.exp A * (1 - A) ≤ 1 := by
      have h := Real.add_one_le_exp (-A)
      have hpos := Real.exp_pos A
      have hmul : Real.exp A * Real.exp (-A) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith
    have h3 : (1 + S) * (1 - A) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right h1 (by linarith)) h2
    nlinarith
  rcases hS0.eq_or_lt with hz | hSpos
  · have hA_zero : A = 0 := le_antisymm (by linarith) hA0
    have hW0 : W ≤ 0 := by
      have h := hJ
      rw [← hz, mul_zero, zero_mul] at h
      exact h
    rw [hA_zero, zero_mul, mul_zero]
    linarith
  · have hHpos : 0 < H := lt_of_lt_of_le hSpos hSH
    have hApos : 0 < A := lt_of_lt_of_le (Real.log_pos (by linarith)) hA_lo
    have hlogH : Real.log H ≤ Real.log (1 + Hs) := Real.log_le_log hHpos (by linarith)
    have hlogS : -Real.log S ≤ Real.log 2 + Real.log (1 / A) := by
      have h1 : Real.log (A / 2) ≤ Real.log S :=
        Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_div hApos.ne' (by norm_num)] at h1
      rw [one_div, Real.log_inv]
      linarith
    have hlogA : 0 ≤ Real.log (1 / A) := by
      rw [one_div]
      exact Real.log_nonneg ((one_le_inv₀ hApos).mpr (by linarith))
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlogHs : 0 ≤ Real.log (1 + Hs) := Real.log_nonneg (by linarith)
    rw [Real.log_div hHpos.ne' hSpos.ne'] at hJ
    have hB : Real.log H - Real.log S ≤ Real.log (1 / A) + Real.log (1 + Hs) + Real.log 2 := by
      linarith
    have hB0 : 0 ≤ Real.log (1 / A) + Real.log (1 + Hs) + Real.log 2 := by linarith
    have h4 : 2 * S * (Real.log H - Real.log S) ≤
        2 * S * (Real.log (1 / A) + Real.log (1 + Hs) + Real.log 2) :=
      mul_le_mul_of_nonneg_left hB (by linarith)
    have h5 : S * (Real.log (1 / A) + Real.log (1 + Hs) + Real.log 2) ≤
        70 / 69 * A * (Real.log (1 / A) + Real.log (1 + Hs) + Real.log 2) :=
      mul_le_mul_of_nonneg_right hS_le hB0
    linarith

/-! ## HE3 to HE7. The Gram slice of a truncation -/

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **HE3.**  The normalised trace is at most the exponential of the truncated defect at the
same time: `log T(L) ≤ 2 log T(L) - log T(2L)`, since `T(2L) ≤ T(L)`. -/
theorem normTrace_le_exp_polyAxis0Defect {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    normTrace G M R β K L ≤ Real.exp (polyAxis0Defect G R β K L M) := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  obtain ⟨hS0, hQ0, hQS, -⟩ := normTrace_facts G R hβ M K L
  have hT1 : 0 < normTrace G M R β K L := by linarith
  have hT2 : 0 < normTrace G M R β K (2 * L) := by linarith
  have hlog : Real.log (normTrace G M R β K (2 * L)) ≤ Real.log (normTrace G M R β K L) :=
    Real.log_le_log hT2 (by linarith)
  have h0 : 0 ≤ Real.log (normTrace G M R β K L) := Real.log_nonneg (by linarith)
  have hD : polyAxis0Defect G R β K L M =
      2 * Real.log (normTrace G M R β K L) - Real.log (normTrace G M R β K (2 * L)) :=
    polyAxis0Defect_eq_normTrace G R (K := K) hβ L hL M
  have hle : Real.log (normTrace G M R β K L) ≤ polyAxis0Defect G R β K L M := by
    rw [hD]
    linarith
  calc normTrace G M R β K L = Real.exp (Real.log (normTrace G M R β K L)) :=
        (Real.exp_log hT1).symm
    _ ≤ Real.exp (polyAxis0Defect G R β K L M) := Real.exp_le_exp.mpr hle

/-- The truncated defect is not negative. -/
theorem polyAxis0Defect_nonneg {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    0 ≤ polyAxis0Defect G R β K L M := by
  have h := normTrace_le_exp_polyAxis0Defect G R (K := K) hβ L M
  obtain ⟨hS0, -, -, -⟩ := normTrace_facts G R hβ M K L
  by_contra hneg
  have hlt : Real.exp (polyAxis0Defect G R β K L M) < 1 := by
    have h1 := Real.exp_lt_exp.mpr (not_le.mp hneg)
    rwa [Real.exp_zero] at h1
  linarith

/-- The ratio of a Gram eigenvalue to the eigenvalue at the index `i₀`. -/
def gramRatio (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ)
    (K : ℕ) (i₀ i : SliceMode M d K) : ℝ :=
  gramEig G M R β K i / gramEig G M R β K i₀

lemma gramRatio_nonneg (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (i₀ : SliceMode M d K)
    (hmax : ∀ i, gramEig G M R β K i ≤ gramEig G M R β K i₀) (i : SliceMode M d K) :
    0 ≤ gramRatio G M R β K i₀ i := by
  have hlam := gramTopEig_pos G R hβ M K
  have htop : gramEig G M R β K i₀ = gramTopEig G M R β K :=
    le_antisymm (gramEig_le_top G M R β K i₀) (Finset.sup'_le _ _ fun i _ ↦ hmax i)
  exact div_nonneg (gramEig_nonneg G M R β K i) (by rw [htop]; exact hlam.le)

lemma gramRatio_le_one (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (i₀ : SliceMode M d K)
    (hmax : ∀ i, gramEig G M R β K i ≤ gramEig G M R β K i₀) (i : SliceMode M d K) :
    gramRatio G M R β K i₀ i ≤ 1 := by
  have hlam := gramTopEig_pos G R hβ M K
  have htop : gramEig G M R β K i₀ = gramTopEig G M R β K :=
    le_antisymm (gramEig_le_top G M R β K i₀) (Finset.sup'_le _ _ fun i _ ↦ hmax i)
  exact (div_le_one (by rw [htop]; exact hlam)).mpr (hmax i)

lemma sum_gramRatio_pow (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    [DecidableEq (SliceMode M d K)] (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (i₀ : SliceMode M d K) (hmax : ∀ i, gramEig G M R β K i ≤ gramEig G M R β K i₀) (n : ℕ) :
    ∑ i ∈ Finset.univ.erase i₀, gramRatio G M R β K i₀ i ^ n = normTrace G M R β K n - 1 :=
  sum_erase_ratio_pow_eq G M R hβ i₀ hmax n

/-- **HE4, THE ROW.**  For `β ≥ 0`, every slice `M`, time `L`, truncation `K` and index `i₀` of
the largest eigenvalue: the entropy of the excited levels at the time `2L` is at most
`2 S (P - log S)`, `S = T(2L) - 1` and `P` the truncated defect at the time `L`.  No premise on
any box. -/
theorem gram_entropy_le (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    [DecidableEq (SliceMode M d K)] (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (i₀ : SliceMode M d K)
    (hmax : ∀ i, gramEig G M R β K i ≤ gramEig G M R β K i₀) :
    ∑ i ∈ Finset.univ.erase i₀, gramRatio G M R β K i₀ i ^ (2 * L) *
        Real.log (1 / gramRatio G M R β K i₀ i ^ (2 * L)) ≤
      2 * (normTrace G M R β K (2 * L) - 1) *
        (polyAxis0Defect G R β K L M - Real.log (normTrace G M R β K (2 * L) - 1)) := by
  have hq0 := gramRatio_nonneg G M R hβ i₀ hmax
  let w : SliceMode M d K → ℝ := fun i ↦ gramRatio G M R β K i₀ i ^ (2 * L)
  have hS : ∑ i ∈ Finset.univ.erase i₀, w i = normTrace G M R β K (2 * L) - 1 :=
    sum_gramRatio_pow G M R hβ i₀ hmax (2 * L)
  have hH : ∑ i ∈ Finset.univ.erase i₀, Real.sqrt (w i) = normTrace G M R β K L - 1 := by
    rw [← sum_gramRatio_pow G M R hβ i₀ hmax L]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change Real.sqrt (gramRatio G M R β K i₀ i ^ (2 * L)) = gramRatio G M R β K i₀ i ^ L
    rw [Nat.mul_comm 2 L, pow_mul, Real.sqrt_sq (pow_nonneg (hq0 i) L)]
  have hJ : ∑ i ∈ Finset.univ.erase i₀, w i * Real.log (1 / w i) ≤
      2 * (∑ i ∈ Finset.univ.erase i₀, w i) *
        Real.log ((∑ i ∈ Finset.univ.erase i₀, Real.sqrt (w i)) /
          ∑ i ∈ Finset.univ.erase i₀, w i) :=
    entropy_le_halfTime_finset (Finset.univ.erase i₀) w
      (fun i _ ↦ pow_nonneg (hq0 i) (2 * L))
  rw [hS, hH] at hJ
  obtain ⟨-, hS0, hSH, -⟩ := normTrace_facts G R hβ M K L
  have hP := normTrace_le_exp_polyAxis0Defect G R (K := K) hβ L M
  change ∑ i ∈ Finset.univ.erase i₀, w i * Real.log (1 / w i) ≤ _
  rcases hS0.eq_or_lt with hz | hpos
  · have h := hJ
    rw [← hz, mul_zero, zero_mul] at h
    rw [← hz, mul_zero, zero_mul]
    exact h
  · have hHpos : 0 < normTrace G M R β K L - 1 := lt_of_lt_of_le hpos hSH
    have hlogH : Real.log (normTrace G M R β K L - 1) ≤ polyAxis0Defect G R β K L M := by
      have h1 : Real.log (normTrace G M R β K L - 1) ≤ Real.log (normTrace G M R β K L) :=
        Real.log_le_log hHpos (by linarith)
      have h2 : Real.log (normTrace G M R β K L) ≤ polyAxis0Defect G R β K L M :=
        (Real.log_le_iff_le_exp (by linarith)).mpr hP
      linarith
    rw [Real.log_div hHpos.ne' hpos.ne'] at hJ
    exact hJ.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))

/-- **HE5, THE ROW ON A SUBLEVEL.**  The same data, with the truncated defect `A` at the time
`2L` at most `1/70`: twice the entropy is at most `(280/69) A (log (1/A) + P + log 2)`. -/
theorem gram_entropy_le_sublevel (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    [DecidableEq (SliceMode M d K)] (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] [NeZero (2 * L)] (i₀ : SliceMode M d K)
    (hmax : ∀ i, gramEig G M R β K i ≤ gramEig G M R β K i₀)
    (hA : polyAxis0Defect G R β K (2 * L) M ≤ 1 / 70) :
    2 * ∑ i ∈ Finset.univ.erase i₀, gramRatio G M R β K i₀ i ^ (2 * L) *
        Real.log (1 / gramRatio G M R β K i₀ i ^ (2 * L)) ≤
      280 / 69 * (polyAxis0Defect G R β K (2 * L) M *
        (Real.log (1 / polyAxis0Defect G R β K (2 * L) M) +
          polyAxis0Defect G R β K L M + Real.log 2)) := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have h2L : 0 < 2 * L := Nat.mul_pos two_pos hL
  have hq0 := gramRatio_nonneg G M R hβ i₀ hmax
  have hq1 := gramRatio_le_one G M R hβ i₀ hmax
  let w : SliceMode M d K → ℝ := fun i ↦ gramRatio G M R β K i₀ i ^ (2 * L)
  have hS : ∑ i ∈ Finset.univ.erase i₀, w i = normTrace G M R β K (2 * L) - 1 :=
    sum_gramRatio_pow G M R hβ i₀ hmax (2 * L)
  have hQ : ∑ i ∈ Finset.univ.erase i₀, w i ^ 2 = normTrace G M R β K (2 * (2 * L)) - 1 := by
    rw [← sum_gramRatio_pow G M R hβ i₀ hmax (2 * (2 * L))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (gramRatio G M R β K i₀ i ^ (2 * L)) ^ 2 = gramRatio G M R β K i₀ i ^ (2 * (2 * L))
    ring
  have hH : ∑ i ∈ Finset.univ.erase i₀, Real.sqrt (w i) = normTrace G M R β K L - 1 := by
    rw [← sum_gramRatio_pow G M R hβ i₀ hmax L]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change Real.sqrt (gramRatio G M R β K i₀ i ^ (2 * L)) = gramRatio G M R β K i₀ i ^ L
    rw [Nat.mul_comm 2 L, pow_mul, Real.sqrt_sq (pow_nonneg (hq0 i) L)]
  have hAeq : 2 * Real.log (1 + (normTrace G M R β K (2 * L) - 1)) -
      Real.log (1 + (normTrace G M R β K (2 * (2 * L)) - 1)) =
        polyAxis0Defect G R β K (2 * L) M := by
    have hD2 : polyAxis0Defect G R β K (2 * L) M =
        2 * Real.log (normTrace G M R β K (2 * L)) -
          Real.log (normTrace G M R β K (2 * (2 * L))) :=
      polyAxis0Defect_eq_normTrace G R (K := K) hβ (2 * L) h2L M
    have e1 : 1 + (normTrace G M R β K (2 * L) - 1) = normTrace G M R β K (2 * L) := by ring
    have e2 : 1 + (normTrace G M R β K (2 * (2 * L)) - 1) =
        normTrace G M R β K (2 * (2 * L)) := by ring
    rw [hD2, e1, e2]
  have hAs : 2 * Real.log (1 + ∑ i ∈ Finset.univ.erase i₀, w i) -
      Real.log (1 + ∑ i ∈ Finset.univ.erase i₀, w i ^ 2) ≤ 1 / 70 := by
    rw [hS, hQ, hAeq]
    exact hA
  have hmain := entropy_le_sublevel (Finset.univ.erase i₀) w
    (fun i _ ↦ pow_nonneg (hq0 i) (2 * L)) (fun i _ ↦ pow_le_one₀ (hq0 i) (hq1 i))
    (Hs := normTrace G M R β K L - 1) (le_of_eq hH) hAs
  rw [hS, hQ, hAeq] at hmain
  have hlogH : Real.log (1 + (normTrace G M R β K L - 1)) ≤ polyAxis0Defect G R β K L M := by
    have e : 1 + (normTrace G M R β K L - 1) = normTrace G M R β K L := by ring
    rw [e]
    obtain ⟨hS0, -, -, -⟩ := normTrace_facts G R hβ M K L
    exact (Real.log_le_iff_le_exp (by linarith)).mpr
      (normTrace_le_exp_polyAxis0Defect G R (K := K) hβ L M)
  have hA0 := polyAxis0Defect_nonneg G R (K := K) hβ (2 * L) M
  have hstep := mul_le_mul_of_nonneg_left
    (show Real.log (1 / polyAxis0Defect G R β K (2 * L) M) +
        Real.log (1 + (normTrace G M R β K L - 1)) + Real.log 2 ≤
      Real.log (1 / polyAxis0Defect G R β K (2 * L) M) + polyAxis0Defect G R β K L M +
        Real.log 2 by linarith) hA0
  change 2 * ∑ i ∈ Finset.univ.erase i₀, w i * Real.log (1 / w i) ≤ _
  linarith

/-- **HE6, THE LIMIT ROW.**  For `ε > 0` the truncated defect is eventually at most the exact
one plus `ε`. -/
theorem eventually_polyAxis0Defect_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, polyAxis0Defect G R β K L M ≤ exactAxis0Defect G R β L M + ε :=
  ((tendsto_polyAxis0Defect G R hβ L M).eventually
    (gt_mem_nhds (by linarith : exactAxis0Defect G R β L M <
      exactAxis0Defect G R β L M + ε))).mono fun _ h ↦ h.le

/-- **HE7, ON `swapDefect4D`.**  At a coupling `β ≥ 0` in the sublevel of the box `2N`
(`swapDefect4D ≤ 1/75`), for `ε > 0` and every large truncation: twice the entropy of the levels
of the slice `(4N)³` at the time `2N` is at most `(280/69) A (log (1/A) + X + ε + log 2)`, `A` the
truncated defect of the box `2N` and `X` the exact defect of the flat box, the time `N` over the
slice `(4N)³`. -/
theorem gram_entropy_eventually_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) [NeZero N] [NeZero (2 * N)]
    (hA : swapDefect4D G (charPlaq G R) β (2 * N) ≤ 1 / 75) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ [DecidableEq (SliceMode (slice4 N) d K)]
      (i₀ : SliceMode (slice4 N) d K),
      (∀ i, gramEig G (slice4 N) R β K i ≤ gramEig G (slice4 N) R β K i₀) →
      2 * ∑ i ∈ Finset.univ.erase i₀, gramRatio G (slice4 N) R β K i₀ i ^ (2 * N) *
          Real.log (1 / gramRatio G (slice4 N) R β K i₀ i ^ (2 * N)) ≤
        280 / 69 * (polyAxis0Defect G R β K (2 * N) (slice4 N) *
          (Real.log (1 / polyAxis0Defect G R β K (2 * N) (slice4 N)) +
            (exactAxis0Defect G R β N (slice4 N) + ε) + Real.log 2)) := by
  obtain ⟨hdbl, -, -⟩ := kernel_box_facts G R hβ N
  have hcold : exactAxis0Defect G R β (2 * N) (slice4 N) ≤ 1 / 75 :=
    le_of_eq_of_le hdbl.symm hA
  have hevA : ∀ᶠ K : ℕ in atTop, polyAxis0Defect G R β K (2 * N) (slice4 N) ≤ 1 / 70 :=
    ((tendsto_polyAxis0Defect G R hβ (2 * N) (slice4 N)).eventually
      (gt_mem_nhds (by linarith : exactAxis0Defect G R β (2 * N) (slice4 N) < 1 / 70))).mono
        fun _ h ↦ h.le
  have hevP := eventually_polyAxis0Defect_le G R hβ N (slice4 N) hε
  filter_upwards [hevA, hevP] with K hKA hKP
  intro inst i₀ hmax
  have h := gram_entropy_le_sublevel G (slice4 N) R hβ N i₀ hmax hKA
  have hA0 := polyAxis0Defect_nonneg G R (K := K) hβ (2 * N) (slice4 N)
  have hstep := mul_le_mul_of_nonneg_left
    (show Real.log (1 / polyAxis0Defect G R β K (2 * N) (slice4 N)) +
        polyAxis0Defect G R β K N (slice4 N) + Real.log 2 ≤
      Real.log (1 / polyAxis0Defect G R β K (2 * N) (slice4 N)) +
        (exactAxis0Defect G R β N (slice4 N) + ε) + Real.log 2 by linarith) hA0
  linarith

end

end Aperanton.HalfTimeEntropyAllCouplings4D
