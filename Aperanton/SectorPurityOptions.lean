/-
  Aperanton/SectorPurityOptions.lean -- THE COMPANION SPECS OF THE COLD BOX, MODULE 1: THE OPTIONS ON A
  FINITE FAMILY OF SECTORS, WITH NO GAUGE THEORY IN THE FILE.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 65
  (staked alone, `a4911f2b8c`, 2026-11-18 15:00 EST, before any line of this file), rows P1 to P7.
  The operator's order of that day: a Lean spec of companion specs that evaluate all the options.

  THE SETTING.  A finite family of sectors `q`, with two families of numbers: `h q`, the sector at
  one time, and `f q`, the sector at the doubled time.  The hypotheses, where they are used:
  `0 ≤ h q`, `0 ≤ f q`, `f q ≤ (h q)²`, `0 < Σ h`, `0 < Σ f`.  (On the Wilson measure these are
  theorems of `CentreFluxSectorTrace4D`; module 2 reads them there.)

  THE OBJECTS.  `weight h q = h q / Σ h`; `secPurity h f q = f q / (h q)²`;
  `purity h f = Σ f / (Σ h)²`; `collision h = Σ_q (weight q)²`;
  `defect h f = 2 log Σh − log Σf`; `fluxEntropy h = −log (collision h)`;
  `gapTerm h f = −log (purity / collision)`.

  THE OPTIONS.
   (A) `FullCold h f ε`:        `defect h f ≤ ε`.
   (B) `SectorCold h f q ε`:    `exp (−ε) ≤ secPurity h f q`.
   (C) `SectorwiseCold h f ε`:  `exp (−ε) ≤ secPurity h f q` at every `q` with `0 < h q`.
   (D) `FluxLight h q η`:       `Σ h ≤ (1 + η) · h q`.
   (W) `WeightedCold h f ε`:    `Σ_q weight q · (1 − secPurity q) ≤ ε`.

  WHAT IS PROVED.
   P1  `purity_eq_sum`: `purity = Σ_q (weight q)² · secPurity q`.
   P2  `defect_eq_entropy_add_gap`: `defect = fluxEntropy + gapTerm`; `fluxEntropy_nonneg`,
       `fluxEntropy_le_log_card`, `gapTerm_nonneg`, `gapTerm_le_of_sectorwiseCold`.
   P3  `exists_weight_ge_of_fullCold`, `weight_ge_of_fullCold_of_max`,
       `fluxLight_of_weight_ge`, `weightedCold_of_fullCold`, `secPurity_ge_of_fullCold`.
   P4  `weightedCold_of_sectorwiseCold`, `defect_le_of_sectorwiseCold`.
   P5  `fullCold_of_sectorCold_of_fluxLight`.
   P6  the non-implications, by two families written out: `sectorwiseCold_const`,
       `weightedCold_const`, `defect_const`, `not_fullCold_const` (equal pure sectors);
       `defect_tiny`, `not_sectorwiseCold_tiny` (one pure sector beside a small sector of purity 0).
   P7  `mixture_conn_of_factorised`: a mixture whose sectors factorise exactly has the connected
       function `Σ_q p_q (F_q − F̄)(G_q − Ḡ)` (from `Aperanton.total_cov`).
   The concentrated case (one sector carries everything): `collision_of_concentrated`,
   `purity_of_concentrated`, `fluxEntropy_of_concentrated`, `fullCold_iff_sectorCold_of_concentrated`,
   `sectorwiseCold_iff_sectorCold_of_concentrated`.

  Every statement is elementary (finite sums, the Cauchy-Schwarz inequality, the logarithm):
  `W = 0`.  What is claimed is the table of the options and of what each gives.
  NOT proved here: anything about a measure.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.

  REPAIR OF 2026-11-18 (the reading seat iii-44, its message of 16:25 EST): the file carried its own
  copy of `SwapDefectSpine.sum_sq_le_sq_sum`, the same inequality under the same name.  The copy is
  removed and the kernel's lemma is imported and used; no statement of the file changed.
-/
import Aperanton.Duality
import Aperanton.SwapDefectSpine

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Finset

namespace Aperanton.SectorPurity

noncomputable section

variable {ι : Type*} [Fintype ι]

/-! ## The objects -/

/-- The weight of a sector. -/
def weight (h : ι → ℝ) (q : ι) : ℝ := h q / ∑ k, h k

/-- The purity of a sector: the sector at the doubled time over the square of the sector. -/
def secPurity (h f : ι → ℝ) (q : ι) : ℝ := f q / h q ^ 2

/-- The purity of the family. -/
def purity (h f : ι → ℝ) : ℝ := (∑ k, f k) / (∑ k, h k) ^ 2

/-- The collision probability of the weights. -/
def collision (h : ι → ℝ) : ℝ := ∑ q, weight h q ^ 2

/-- The defect of the family. -/
def defect (h f : ι → ℝ) : ℝ := 2 * Real.log (∑ k, h k) - Real.log (∑ k, f k)

/-- The Rényi entropy of order two of the weights. -/
def fluxEntropy (h : ι → ℝ) : ℝ := -Real.log (collision h)

/-- The mean of the defects of the sectors. -/
def gapTerm (h f : ι → ℝ) : ℝ := -Real.log (purity h f / collision h)

/-! ## The options -/

/-- **(A)** the family is cold at the bar `ε`. -/
def FullCold (h f : ι → ℝ) (ε : ℝ) : Prop := defect h f ≤ ε

/-- **(B)** the sector `q` is cold at the bar `ε`. -/
def SectorCold (h f : ι → ℝ) (q : ι) (ε : ℝ) : Prop := Real.exp (-ε) ≤ secPurity h f q

/-- **(C)** every sector that carries a weight is cold at the bar `ε`. -/
def SectorwiseCold (h f : ι → ℝ) (ε : ℝ) : Prop :=
  ∀ q, 0 < h q → Real.exp (-ε) ≤ secPurity h f q

/-- **(D)** the sectors other than `q` weigh at most `η` times the sector `q`. -/
def FluxLight (h : ι → ℝ) (q : ι) (η : ℝ) : Prop := ∑ k, h k ≤ (1 + η) * h q

/-- **(W)** the weighted mean of the impurities of the sectors is at most `ε`. -/
def WeightedCold (h f : ι → ℝ) (ε : ℝ) : Prop :=
  ∑ q, weight h q * (1 - secPurity h f q) ≤ ε

/-! ## The weights and the purities -/

lemma weight_nonneg {h : ι → ℝ} (hh : ∀ q, 0 ≤ h q) (q : ι) : 0 ≤ weight h q :=
  div_nonneg (hh q) (Finset.sum_nonneg fun k _ ↦ hh k)

lemma sum_weight {h : ι → ℝ} (hH : 0 < ∑ k, h k) : ∑ q, weight h q = 1 := by
  unfold weight
  rw [← Finset.sum_div, div_self hH.ne']

lemma weight_le_one {h : ι → ℝ} (hh : ∀ q, 0 ≤ h q) (hH : 0 < ∑ k, h k) (q : ι) :
    weight h q ≤ 1 := by
  have h1 : weight h q ≤ ∑ k, weight h k :=
    Finset.single_le_sum (f := weight h) (fun k _ ↦ weight_nonneg hh k) (Finset.mem_univ q)
  rw [sum_weight hH] at h1
  exact h1

lemma weight_of_eq_zero {h : ι → ℝ} {q : ι} (h0 : h q = 0) : weight h q = 0 := by
  unfold weight
  rw [h0, zero_div]

omit [Fintype ι] in
lemma secPurity_nonneg {h f : ι → ℝ} (hf : ∀ q, 0 ≤ f q) (q : ι) : 0 ≤ secPurity h f q :=
  div_nonneg (hf q) (sq_nonneg _)

omit [Fintype ι] in
lemma secPurity_le_one {h f : ι → ℝ} (hfh : ∀ q, f q ≤ h q ^ 2) (q : ι) :
    secPurity h f q ≤ 1 := by
  unfold secPurity
  rcases eq_or_lt_of_le (sq_nonneg (h q)) with h0 | hpos
  · rw [← h0, div_zero]
    exact zero_le_one
  · exact (div_le_one hpos).mpr (hfh q)

lemma card_pos_of_sum_pos {h : ι → ℝ} (hH : 0 < ∑ k, h k) : 0 < Fintype.card ι := by
  rcases isEmpty_or_nonempty ι with he | hne
  · exfalso
    simp at hH
  · exact Fintype.card_pos

/-- One term of the splitting of the purity. -/
lemma weight_sq_mul_secPurity {h f : ι → ℝ} (hf : ∀ q, 0 ≤ f q) (hfh : ∀ q, f q ≤ h q ^ 2)
    (q : ι) : weight h q ^ 2 * secPurity h f q = f q / (∑ k, h k) ^ 2 := by
  by_cases h0 : h q = 0
  · have h1 : f q ≤ 0 := by
      have h2 := hfh q
      rw [h0] at h2
      simpa using h2
    have hf0 : f q = 0 := le_antisymm h1 (hf q)
    rw [weight_of_eq_zero h0, hf0, zero_div]
    simp
  · unfold weight secPurity
    rw [div_pow, div_mul_div_comm, mul_comm (h q ^ 2) (f q),
      mul_div_mul_right _ _ (pow_ne_zero 2 h0)]

/-- **P1, THE PURITY SPLITS**: the purity of the family is the sum over the sectors of the square
of the weight times the purity of the sector. -/
theorem purity_eq_sum {h f : ι → ℝ} (hf : ∀ q, 0 ≤ f q) (hfh : ∀ q, f q ≤ h q ^ 2) :
    purity h f = ∑ q, weight h q ^ 2 * secPurity h f q := by
  unfold purity
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun q _ ↦ (weight_sq_mul_secPurity hf hfh q).symm

lemma purity_pos {h f : ι → ℝ} (hH : 0 < ∑ k, h k) (hF : 0 < ∑ k, f k) : 0 < purity h f :=
  div_pos hF (pow_pos hH 2)

lemma purity_le_collision {h f : ι → ℝ} (hf : ∀ q, 0 ≤ f q) (hfh : ∀ q, f q ≤ h q ^ 2) :
    purity h f ≤ collision h := by
  rw [purity_eq_sum hf hfh]
  unfold collision
  refine Finset.sum_le_sum fun q _ ↦ ?_
  have h1 := mul_le_mul_of_nonneg_left (secPurity_le_one hfh q) (sq_nonneg (weight h q))
  rwa [mul_one] at h1

lemma one_le_card_mul_collision {h : ι → ℝ} (hH : 0 < ∑ k, h k) :
    1 ≤ (Fintype.card ι : ℝ) * collision h := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := weight h)
  rw [sum_weight hH, one_pow, Finset.card_univ] at h1
  exact h1

lemma collision_pos {h : ι → ℝ} (hH : 0 < ∑ k, h k) : 0 < collision h := by
  have h1 := one_le_card_mul_collision hH
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (card_pos_of_sum_pos hH)
  by_contra hc
  have h2 : collision h ≤ 0 := not_lt.mp hc
  nlinarith [mul_nonneg hcard.le (neg_nonneg.mpr h2)]

lemma collision_le_one {h : ι → ℝ} (hh : ∀ q, 0 ≤ h q) (hH : 0 < ∑ k, h k) :
    collision h ≤ 1 := by
  have h1 : collision h ≤ ∑ q, weight h q := by
    unfold collision
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have h0 := weight_nonneg hh q
    have h2 := weight_le_one hh hH q
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h2)]
  rw [sum_weight hH] at h1
  exact h1

/-- The purity is under the weight of a sector that is the largest. -/
lemma purity_le_weight_of_max {h f : ι → ℝ} (hh : ∀ q, 0 ≤ h q) (hf : ∀ q, 0 ≤ f q)
    (hfh : ∀ q, f q ≤ h q ^ 2) (hH : 0 < ∑ k, h k) {q₀ : ι}
    (hmax : ∀ q, weight h q ≤ weight h q₀) : purity h f ≤ weight h q₀ := by
  rw [purity_eq_sum hf hfh]
  have h1 : ∑ q, weight h q ^ 2 * secPurity h f q ≤ ∑ q, weight h q * weight h q₀ := by
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have h0 := weight_nonneg hh q
    have hp1 := secPurity_le_one hfh q
    have hp0 := secPurity_nonneg (h := h) hf q
    have ha : weight h q ^ 2 * secPurity h f q ≤ weight h q ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hp1 (sq_nonneg _)
    have hb : weight h q * weight h q ≤ weight h q * weight h q₀ :=
      mul_le_mul_of_nonneg_left (hmax q) h0
    nlinarith
  rw [← Finset.sum_mul, sum_weight hH, one_mul] at h1
  exact h1

/-! ## P2. The defect is an entropy plus a mean -/

lemma defect_eq_neg_log_purity {h f : ι → ℝ} (hH : 0 < ∑ k, h k) (hF : 0 < ∑ k, f k) :
    defect h f = -Real.log (purity h f) := by
  unfold defect purity
  rw [Real.log_div hF.ne' (pow_pos hH 2).ne', Real.log_pow]
  push_cast
  ring

lemma exp_neg_defect {h f : ι → ℝ} (hH : 0 < ∑ k, h k) (hF : 0 < ∑ k, f k) :
    Real.exp (-defect h f) = purity h f := by
  rw [defect_eq_neg_log_purity hH hF, neg_neg, Real.exp_log (purity_pos hH hF)]

/-- **P2, THE DEFECT IS AN ENTROPY PLUS A MEAN.** -/
theorem defect_eq_entropy_add_gap {h f : ι → ℝ} (hH : 0 < ∑ k, h k) (hF : 0 < ∑ k, f k) :
    defect h f = fluxEntropy h + gapTerm h f := by
  have hc := collision_pos hH
  have hp := purity_pos hH hF
  unfold fluxEntropy gapTerm
  rw [Real.log_div hp.ne' hc.ne', defect_eq_neg_log_purity hH hF]
  ring

lemma fluxEntropy_nonneg {h : ι → ℝ} (hh : ∀ q, 0 ≤ h q) (hH : 0 < ∑ k, h k) :
    0 ≤ fluxEntropy h := by
  unfold fluxEntropy
  rw [neg_nonneg]
  exact Real.log_nonpos (collision_pos hH).le (collision_le_one hh hH)

lemma fluxEntropy_le_log_card {h : ι → ℝ} (hH : 0 < ∑ k, h k) :
    fluxEntropy h ≤ Real.log (Fintype.card ι) := by
  have hc := collision_pos hH
  have h1 := one_le_card_mul_collision hH
  unfold fluxEntropy
  rw [← Real.log_inv, inv_eq_one_div]
  exact Real.log_le_log (one_div_pos.mpr hc) ((div_le_iff₀ hc).mpr h1)

lemma gapTerm_nonneg {h f : ι → ℝ} (hf : ∀ q, 0 ≤ f q) (hfh : ∀ q, f q ≤ h q ^ 2)
    (hH : 0 < ∑ k, h k) (hF : 0 < ∑ k, f k) : 0 ≤ gapTerm h f := by
  have hc := collision_pos hH
  have hp := purity_pos hH hF
  unfold gapTerm
  rw [neg_nonneg]
  exact Real.log_nonpos (div_pos hp hc).le ((div_le_one hc).mpr (purity_le_collision hf hfh))

/-- Under (C) the purity is at least `exp (−ε)` times the collision probability. -/
lemma exp_mul_collision_le_purity {h f : ι → ℝ} (hh : ∀ q, 0 ≤ h q) (hf : ∀ q, 0 ≤ f q)
    (hfh : ∀ q, f q ≤ h q ^ 2) {ε : ℝ} (hC : SectorwiseCold h f ε) :
    Real.exp (-ε) * collision h ≤ purity h f := by
  rw [purity_eq_sum hf hfh]
  unfold collision
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  rcases eq_or_lt_of_le (hh q) with h0 | hpos
  · rw [weight_of_eq_zero h0.symm]
    simp
  · have h1 := mul_le_mul_of_nonneg_left (hC q hpos) (sq_nonneg (weight h q))
    rw [mul_comm]
    exact h1

/-- **P2**: under (C) at `ε` the mean of the defects of the sectors is at most `ε`. -/
theorem gapTerm_le_of_sectorwiseCold {h f : ι → ℝ} (hh : ∀ q, 0 ≤ h q) (hf : ∀ q, 0 ≤ f q)
    (hfh : ∀ q, f q ≤ h q ^ 2) (hH : 0 < ∑ k, h k) {ε : ℝ}
    (hC : SectorwiseCold h f ε) : gapTerm h f ≤ ε := by
  have hc := collision_pos hH
  have h1 := exp_mul_collision_le_purity hh hf hfh hC
  have h2 : Real.exp (-ε) ≤ purity h f / collision h := (le_div_iff₀ hc).mpr h1
  have h3 := Real.log_le_log (Real.exp_pos _) h2
  rw [Real.log_exp] at h3
  unfold gapTerm
  linarith

/-! ## P3. What a cold family gives -/

lemma fullCold_iff {h f : ι → ℝ} (hH : 0 < ∑ k, h k) (hF : 0 < ∑ k, f k) (ε : ℝ) :
    FullCold h f ε ↔ Real.exp (-ε) ≤ purity h f := by
  have hp := purity_pos hH hF
  unfold FullCold
  rw [defect_eq_neg_log_purity hH hF, ← Real.le_log_iff_exp_le hp]
  constructor <;> intro h' <;> linarith

/-- **P3**: a cold family has a sector of weight at least `exp (−ε)`. -/
theorem exists_weight_ge_of_fullCold {h f : ι → ℝ} (hh : ∀ q, 0 ≤ h q) (hf : ∀ q, 0 ≤ f q)
    (hfh : ∀ q, f q ≤ h q ^ 2) (hH : 0 < ∑ k, h k) (hF : 0 < ∑ k, f k) {ε : ℝ}
    (hA : FullCold h f ε) : ∃ q, Real.exp (-ε) ≤ weight h q := by
  have hne : (Finset.univ : Finset ι).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (card_pos_of_sum_pos hH))
  obtain ⟨q₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (weight h) hne
  exact ⟨q₀, ((fullCold_iff hH hF ε).mp hA).trans
    (purity_le_weight_of_max hh hf hfh hH fun q ↦ hmax q (Finset.mem_univ q))⟩

/-- **P3**: in a cold family the sector that is the largest has the weight at least `exp (−ε)`. -/
theorem weight_ge_of_fullCold_of_max {h f : ι → ℝ} (hh : ∀ q, 0 ≤ h q) (hf : ∀ q, 0 ≤ f q)
    (hfh : ∀ q, f q ≤ h q ^ 2) (hH : 0 < ∑ k, h k) (hF : 0 < ∑ k, f k) {ε : ℝ}
    (hA : FullCold h f ε) {q₀ : ι} (hmax : ∀ q, weight h q ≤ weight h q₀) :
    Real.exp (-ε) ≤ weight h q₀ :=
  ((fullCold_iff hH hF ε).mp hA).trans (purity_le_weight_of_max hh hf hfh hH hmax)

/-- **P3**: a sector of weight at least `exp (−ε)` has the flux light at `exp ε − 1` around it. -/
theorem fluxLight_of_weight_ge {h : ι → ℝ} (hH : 0 < ∑ k, h k) {ε : ℝ} {q : ι}
    (hw : Real.exp (-ε) ≤ weight h q) : FluxLight h q (Real.exp ε - 1) := by
  have hw' : Real.exp (-ε) ≤ h q / ∑ k, h k := hw
  have h1 : Real.exp (-ε) * (∑ k, h k) ≤ h q := (le_div_iff₀ hH).mp hw'
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos ε).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h2
  have e : (1 + (Real.exp ε - 1)) * h q = Real.exp ε * h q := by ring
  unfold FluxLight
  rw [e]
  exact h2

lemma sum_weight_mul_impurity {h f : ι → ℝ} (hH : 0 < ∑ k, h k) :
    ∑ q, weight h q * (1 - secPurity h f q) = 1 - ∑ q, weight h q * secPurity h f q := by
  have h1 : ∑ q, weight h q * (1 - secPurity h f q) =
      (∑ q, weight h q) - ∑ q, weight h q * secPurity h f q := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [h1, sum_weight hH]

lemma purity_le_sum_weight_mul {h f : ι → ℝ} (hh : ∀ q, 0 ≤ h q) (hf : ∀ q, 0 ≤ f q)
    (hfh : ∀ q, f q ≤ h q ^ 2) (hH : 0 < ∑ k, h k) :
    purity h f ≤ ∑ q, weight h q * secPurity h f q := by
  rw [purity_eq_sum hf hfh]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  have h0 := weight_nonneg hh q
  have h1 := weight_le_one hh hH q
  have hp := secPurity_nonneg (h := h) hf q
  nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) hp]

/-- **P3**: a cold family is cold in the weighted mean, at `1 − exp (−ε)`. -/
theorem weightedCold_of_fullCold {h f : ι → ℝ} (hh : ∀ q, 0 ≤ h q) (hf : ∀ q, 0 ≤ f q)
    (hfh : ∀ q, f q ≤ h q ^ 2) (hH : 0 < ∑ k, h k) (hF : 0 < ∑ k, f k) {ε : ℝ}
    (hA : FullCold h f ε) : WeightedCold h f (1 - Real.exp (-ε)) := by
  have h1 := (fullCold_iff hH hF ε).mp hA
  have h2 := purity_le_sum_weight_mul hh hf hfh hH
  unfold WeightedCold
  rw [sum_weight_mul_impurity hH]
  linarith

/-- **P3**: in a cold family a sector of weight at least `exp (−ε)` has the purity at least
`exp (−ε) − (1 − exp (−ε))²`. -/
theorem secPurity_ge_of_fullCold {h f : ι → ℝ} (hh : ∀ q, 0 ≤ h q) (hf : ∀ q, 0 ≤ f q)
    (hfh : ∀ q, f q ≤ h q ^ 2) (hH : 0 < ∑ k, h k) (hF : 0 < ∑ k, f k) {ε : ℝ}
    (hA : FullCold h f ε) {q₀ : ι} (hw : Real.exp (-ε) ≤ weight h q₀) :
    Real.exp (-ε) - (1 - Real.exp (-ε)) ^ 2 ≤ secPurity h f q₀ := by
  classical
  have hP := (fullCold_iff hH hF ε).mp hA
  rw [purity_eq_sum hf hfh] at hP
  have hsplit : weight h q₀ ^ 2 * secPurity h f q₀ +
      ∑ q ∈ Finset.univ.erase q₀, weight h q ^ 2 * secPurity h f q =
        ∑ q, weight h q ^ 2 * secPurity h f q :=
    Finset.add_sum_erase Finset.univ (fun q ↦ weight h q ^ 2 * secPurity h f q)
      (Finset.mem_univ q₀)
  have hrest : ∑ q ∈ Finset.univ.erase q₀, weight h q ^ 2 * secPurity h f q ≤
      ∑ q ∈ Finset.univ.erase q₀, weight h q ^ 2 := by
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have h1 := mul_le_mul_of_nonneg_left (secPurity_le_one hfh q) (sq_nonneg (weight h q))
    rwa [mul_one] at h1
  have hsq := _root_.SwapDefectSpine.sum_sq_le_sq_sum (Finset.univ.erase q₀) (weight h)
    (fun q _ ↦ weight_nonneg hh q)
  have hw1 : weight h q₀ + ∑ q ∈ Finset.univ.erase q₀, weight h q = 1 := by
    rw [Finset.add_sum_erase Finset.univ (weight h) (Finset.mem_univ q₀), sum_weight hH]
  have hw0 := weight_nonneg hh q₀
  have hwle := weight_le_one hh hH q₀
  have hp0 := secPurity_nonneg (h := h) hf q₀
  have hp1 := secPurity_le_one hfh q₀
  have hrest0 : 0 ≤ ∑ q ∈ Finset.univ.erase q₀, weight h q :=
    Finset.sum_nonneg fun q _ ↦ weight_nonneg hh q
  have he0 : 0 ≤ 1 - Real.exp (-ε) := by linarith
  have hr : ∑ q ∈ Finset.univ.erase q₀, weight h q ≤ 1 - Real.exp (-ε) := by linarith
  have hr2 : (∑ q ∈ Finset.univ.erase q₀, weight h q) ^ 2 ≤ (1 - Real.exp (-ε)) ^ 2 :=
    pow_le_pow_left₀ hrest0 hr 2
  have hfirst : weight h q₀ ^ 2 * secPurity h f q₀ ≤ secPurity h f q₀ := by
    have h1 : weight h q₀ ^ 2 ≤ 1 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 hp0
    rwa [one_mul] at h2
  linarith

/-! ## P4. What coldness sector by sector gives -/

/-- **P4**: coldness sector by sector at `ε` gives coldness in the weighted mean at
`1 − exp (−ε)`. -/
theorem weightedCold_of_sectorwiseCold {h f : ι → ℝ} (hh : ∀ q, 0 ≤ h q) (hH : 0 < ∑ k, h k)
    {ε : ℝ} (hC : SectorwiseCold h f ε) : WeightedCold h f (1 - Real.exp (-ε)) := by
  have hterm : ∀ q, weight h q * (1 - secPurity h f q) ≤ weight h q * (1 - Real.exp (-ε)) := by
    intro q
    rcases eq_or_lt_of_le (hh q) with h0 | hpos
    · rw [weight_of_eq_zero h0.symm, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (by linarith [hC q hpos]) (weight_nonneg hh q)
  unfold WeightedCold
  calc ∑ q, weight h q * (1 - secPurity h f q)
      ≤ ∑ q, weight h q * (1 - Real.exp (-ε)) := Finset.sum_le_sum fun q _ ↦ hterm q
    _ = 1 - Real.exp (-ε) := by rw [← Finset.sum_mul, sum_weight hH, one_mul]

/-- **P4**: coldness sector by sector at `ε` gives the defect at most `ε + log card`. -/
theorem defect_le_of_sectorwiseCold {h f : ι → ℝ} (hh : ∀ q, 0 ≤ h q) (hf : ∀ q, 0 ≤ f q)
    (hfh : ∀ q, f q ≤ h q ^ 2) (hH : 0 < ∑ k, h k) (hF : 0 < ∑ k, f k) {ε : ℝ}
    (hC : SectorwiseCold h f ε) : defect h f ≤ ε + Real.log (Fintype.card ι) := by
  rw [defect_eq_entropy_add_gap hH hF]
  have h1 := fluxEntropy_le_log_card hH
  have h2 := gapTerm_le_of_sectorwiseCold hh hf hfh hH hC
  linarith

/-! ## P5. A cold sector with light flux around it gives a cold family -/

/-- **P5**: (B) at `ε` and (D) at `η` give (A) at `ε + 2 log (1 + η)`. -/
theorem fullCold_of_sectorCold_of_fluxLight {h f : ι → ℝ} (hf : ∀ q, 0 ≤ f q)
    (hfh : ∀ q, f q ≤ h q ^ 2) (hH : 0 < ∑ k, h k) (hF : 0 < ∑ k, f k) {ε η : ℝ}
    (hη : 0 ≤ η) {q₀ : ι} (hB : SectorCold h f q₀ ε) (hD : FluxLight h q₀ η) :
    FullCold h f (ε + 2 * Real.log (1 + η)) := by
  have hη1 : 0 < 1 + η := by linarith
  have hw : 1 / (1 + η) ≤ weight h q₀ := by
    unfold weight
    rw [le_div_iff₀ hH, one_div, inv_mul_eq_div, div_le_iff₀ hη1, mul_comm]
    exact hD
  have hinv : 0 < 1 / (1 + η) := one_div_pos.mpr hη1
  have hterm : weight h q₀ ^ 2 * secPurity h f q₀ ≤ ∑ q, weight h q ^ 2 * secPurity h f q :=
    Finset.single_le_sum (f := fun q ↦ weight h q ^ 2 * secPurity h f q)
      (fun q _ ↦ mul_nonneg (sq_nonneg _) (secPurity_nonneg hf q)) (Finset.mem_univ q₀)
  have hlow : (1 / (1 + η)) ^ 2 * Real.exp (-ε) ≤ weight h q₀ ^ 2 * secPurity h f q₀ :=
    mul_le_mul (pow_le_pow_left₀ hinv.le hw 2) hB (Real.exp_pos _).le (sq_nonneg _)
  have hP : (1 / (1 + η)) ^ 2 * Real.exp (-ε) ≤ purity h f := by
    rw [purity_eq_sum hf hfh]
    exact hlow.trans hterm
  have hlog := Real.log_le_log (mul_pos (pow_pos hinv 2) (Real.exp_pos _)) hP
  rw [Real.log_mul (pow_pos hinv 2).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp,
    one_div, Real.log_inv] at hlog
  push_cast at hlog
  unfold FullCold
  rw [defect_eq_neg_log_purity hH hF]
  linarith

/-! ## The concentrated case: one sector carries everything -/

section Concentrated

variable {h f : ι → ℝ} {q₀ : ι}

lemma sum_of_concentrated (hconc : ∀ q, q ≠ q₀ → h q = 0) : ∑ k, h k = h q₀ :=
  Finset.sum_eq_single q₀ (fun q _ hq ↦ hconc q hq) (fun hq ↦ absurd (Finset.mem_univ q₀) hq)

lemma weight_of_concentrated (hconc : ∀ q, q ≠ q₀ → h q = 0) (h0 : 0 < h q₀) :
    weight h q₀ = 1 := by
  unfold weight
  rw [sum_of_concentrated hconc, div_self h0.ne']

/-- In the concentrated case the collision probability is `1`. -/
theorem collision_of_concentrated (hconc : ∀ q, q ≠ q₀ → h q = 0) (h0 : 0 < h q₀) :
    collision h = 1 := by
  have hsum : ∑ q, weight h q ^ 2 = weight h q₀ ^ 2 :=
    Finset.sum_eq_single q₀
      (fun q _ hq ↦ by rw [weight_of_eq_zero (hconc q hq)]; simp)
      (fun hq ↦ absurd (Finset.mem_univ q₀) hq)
  unfold collision
  rw [hsum, weight_of_concentrated hconc h0, one_pow]

/-- In the concentrated case the entropy of the weights is `0`. -/
theorem fluxEntropy_of_concentrated (hconc : ∀ q, q ≠ q₀ → h q = 0) (h0 : 0 < h q₀) :
    fluxEntropy h = 0 := by
  unfold fluxEntropy
  rw [collision_of_concentrated hconc h0, Real.log_one, neg_zero]

/-- In the concentrated case the purity of the family is the purity of the one sector. -/
theorem purity_of_concentrated (hf : ∀ q, 0 ≤ f q) (hfh : ∀ q, f q ≤ h q ^ 2)
    (hconc : ∀ q, q ≠ q₀ → h q = 0) (h0 : 0 < h q₀) :
    purity h f = secPurity h f q₀ := by
  have hsum : ∑ q, weight h q ^ 2 * secPurity h f q = weight h q₀ ^ 2 * secPurity h f q₀ :=
    Finset.sum_eq_single q₀
      (fun q _ hq ↦ by rw [weight_of_eq_zero (hconc q hq)]; simp)
      (fun hq ↦ absurd (Finset.mem_univ q₀) hq)
  rw [purity_eq_sum hf hfh, hsum, weight_of_concentrated hconc h0, one_pow, one_mul]

/-- In the concentrated case (A) and (B) are one statement. -/
theorem fullCold_iff_sectorCold_of_concentrated (hf : ∀ q, 0 ≤ f q)
    (hfh : ∀ q, f q ≤ h q ^ 2) (hconc : ∀ q, q ≠ q₀ → h q = 0) (h0 : 0 < h q₀)
    (hF : 0 < ∑ k, f k) (ε : ℝ) : FullCold h f ε ↔ SectorCold h f q₀ ε := by
  have hH : 0 < ∑ k, h k := by rw [sum_of_concentrated hconc]; exact h0
  rw [fullCold_iff hH hF, purity_of_concentrated hf hfh hconc h0]
  rfl

omit [Fintype ι] in
/-- In the concentrated case (C) and (B) are one statement. -/
theorem sectorwiseCold_iff_sectorCold_of_concentrated (hconc : ∀ q, q ≠ q₀ → h q = 0)
    (h0 : 0 < h q₀) (ε : ℝ) : SectorwiseCold h f ε ↔ SectorCold h f q₀ ε := by
  constructor
  · intro hC
    exact hC q₀ h0
  · intro hB q hq
    by_cases hqq : q = q₀
    · rw [hqq]
      exact hB
    · exact absurd (hconc q hqq) hq.ne'

end Concentrated

/-! ## P6. The non-implications, by two families written out -/

omit [Fintype ι] in
/-- Equal pure sectors are cold sector by sector at the bar `0`. -/
theorem sectorwiseCold_const : SectorwiseCold (fun _ : ι ↦ (1 : ℝ)) (fun _ ↦ 1) 0 := by
  intro q _
  simp [secPurity]

/-- Equal pure sectors are cold in the weighted mean at the bar `0`. -/
theorem weightedCold_const : WeightedCold (fun _ : ι ↦ (1 : ℝ)) (fun _ ↦ 1) 0 := by
  simp [WeightedCold, secPurity]

/-- **P6**: the defect of `card` equal pure sectors is `log card` exactly. -/
theorem defect_const : defect (fun _ : ι ↦ (1 : ℝ)) (fun _ ↦ 1) = Real.log (Fintype.card ι) := by
  unfold defect
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

/-- **P6**: equal pure sectors are not cold at a bar under `log card`: (C) and (W) do not give
(A). -/
theorem not_fullCold_const {ε : ℝ} (hε : ε < Real.log (Fintype.card ι)) :
    ¬ FullCold (fun _ : ι ↦ (1 : ℝ)) (fun _ ↦ 1) ε := by
  unfold FullCold
  rw [defect_const]
  exact not_le.mpr hε

/-- **P6**: one pure sector beside a sector `t` of purity `0` has the defect `2 log (1 + t)`. -/
theorem defect_tiny (t : ℝ) : defect ![(1 : ℝ), t] ![(1 : ℝ), 0] = 2 * Real.log (1 + t) := by
  unfold defect
  simp [Fin.sum_univ_two]

/-- **P6**: that family is cold sector by sector at no bar: (A) does not give (C). -/
theorem not_sectorwiseCold_tiny {t : ℝ} (ht : 0 < t) (ε : ℝ) :
    ¬ SectorwiseCold ![(1 : ℝ), t] ![(1 : ℝ), 0] ε := by
  intro hC
  have h1 := hC 1 (by simpa using ht)
  have h2 : secPurity ![(1 : ℝ), t] ![(1 : ℝ), 0] 1 = 0 := by simp [secPurity]
  rw [h2] at h1
  exact absurd h1 (not_le.mpr (Real.exp_pos _))

/-! ## P7. The control of the lighter option -/

/-- **P7, PURITY SECTOR BY SECTOR GIVES NO DECAY BY ITSELF**: a mixture whose sectors factorise
exactly has the connected function `Σ_q p_q (F_q − F̄)(G_q − Ḡ)`, the covariance of the means
between the sectors. -/
theorem mixture_conn_of_factorised (p F G : ι → ℝ) (hp : ∑ q, p q = 1) :
    ∑ q, p q * (F q * G q) - (∑ q, p q * F q) * (∑ q, p q * G q) =
      ∑ q, p q * (F q - ∑ k, p k * F k) * (G q - ∑ k, p k * G k) := by
  rw [Aperanton.total_cov p F G hp]
  congr 1
  exact Finset.sum_congr rfl fun q _ ↦ by ring

end

end Aperanton.SectorPurity

#print axioms Aperanton.SectorPurity.purity_eq_sum
#print axioms Aperanton.SectorPurity.defect_eq_entropy_add_gap
#print axioms Aperanton.SectorPurity.fluxEntropy_le_log_card
#print axioms Aperanton.SectorPurity.gapTerm_le_of_sectorwiseCold
#print axioms Aperanton.SectorPurity.exists_weight_ge_of_fullCold
#print axioms Aperanton.SectorPurity.weightedCold_of_fullCold
#print axioms Aperanton.SectorPurity.secPurity_ge_of_fullCold
#print axioms Aperanton.SectorPurity.weightedCold_of_sectorwiseCold
#print axioms Aperanton.SectorPurity.defect_le_of_sectorwiseCold
#print axioms Aperanton.SectorPurity.fullCold_of_sectorCold_of_fluxLight
#print axioms Aperanton.SectorPurity.fullCold_iff_sectorCold_of_concentrated
#print axioms Aperanton.SectorPurity.sectorwiseCold_iff_sectorCold_of_concentrated
#print axioms Aperanton.SectorPurity.not_fullCold_const
#print axioms Aperanton.SectorPurity.not_sectorwiseCold_tiny
#print axioms Aperanton.SectorPurity.mixture_conn_of_factorised
