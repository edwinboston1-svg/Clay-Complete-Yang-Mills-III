/-
  Aperanton/ColdBoxOptionEvaluation4D.lean -- the evaluation of the options of the cold box: where
  the weighted test (W) is lighter than the full test (A).

  Rows P8.1 to P8.4 and K7 of the Clay spec page's section 72 (staked alone, `de87c622d0`,
  2026-11-18 16:08 EST, before any line of this file).  The objects are those of
  `SectorPurityOptions` (Module 1) and `ColdBoxCompanionSpecs4D` (Module 2): a finite family of
  sectors with `h` (the sector at one time) and `f` (the sector at the doubled time), the weight
  `w_q = h_q / Σ h`, the purity `p_q = f_q / h_q²`, (A) `FullCold`, (W) `WeightedCold`.

  P8.1  under (W) at `ε` every sector has `w_q (1 − p_q) ≤ ε`; a sector of weight at least `κ > 0`
        has purity at least `1 − ε/κ`.
  P8.2  (W) WITH IMPURE FLUX IS (A): if every sector other than `q₀` has purity at most `p̄ < 1`,
        then with `θ = ε/(1 − p̄)` the other sectors weigh at most `θ` together, `w_{q₀} ≥ 1 − θ`,
        the purity of the family is at least `(1 − θ)(1 − θ − ε)` when `θ ≤ 1`, and (A) holds at
        `−log((1 − θ)(1 − θ − ε))` when that product is positive.
  P8.3  THE WEIGHTED TEST IS LIGHTER ONLY WHERE TWO SECTORS ARE WEIGHTED AND PURE: with `n` sectors,
        `κ > 0`, `(n − 1)κ ≤ 1`, `c = 1 − (n − 1)κ`, `c(c − ε) > 0`: (W) at `ε` and NOT (A) at
        `−log(c(c − ε))` give two different sectors, each of weight at least `κ` and of purity at
        least `1 − ε/κ`.
  P8.4  THE CONVERSE: two different sectors of weight at least `κ` give the purity of the family at
        most `1 − κ`, so (A) fails at every `ε` with `1 − κ < exp(−ε)`.
  K7    P8.2 and P8.3 for the family of the kernel (any group, any representation, twists of sign
        type, `β ≥ 0`, every side), and for SU(2): (W) at `1/16000` on a box that is not cold at
        `1/80` gives two of the eight sectors with weight at least `1/1600` and purity at least
        `9/10`.

  NOT proved here: that the flux sectors of a Wilson box are impure, or that they are pure; (W),
  (C), (D) or (A) at any coupling above the strong band.  No statement of this file is about a
  limit.
-/
import Aperanton.ColdBoxCompanionSpecs4D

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

/-! ## P8.1. One sector under (W) -/

/-- **P8.1**: under (W) at `ε` every sector has `w (1 − p) ≤ ε`. -/
lemma weight_mul_impurity_le {h f : ι → ℝ} (hh : ∀ q, 0 ≤ h q) (hfh : ∀ q, f q ≤ h q ^ 2)
    {ε : ℝ} (hW : WeightedCold h f ε) (q : ι) :
    weight h q * (1 - secPurity h f q) ≤ ε := by
  have hW' : ∑ k, weight h k * (1 - secPurity h f k) ≤ ε := hW
  have hterm : ∀ k ∈ (Finset.univ : Finset ι), 0 ≤ weight h k * (1 - secPurity h f k) :=
    fun k _ ↦ mul_nonneg (weight_nonneg hh k) (sub_nonneg.mpr (secPurity_le_one hfh k))
  have hsingle : weight h q * (1 - secPurity h f q) ≤
      ∑ k, weight h k * (1 - secPurity h f k) :=
    Finset.single_le_sum (f := fun k ↦ weight h k * (1 - secPurity h f k)) hterm
      (Finset.mem_univ q)
  exact hsingle.trans hW'

/-- **P8.1**: under (W) at `ε` a sector of weight at least `κ > 0` has the purity at least
`1 − ε/κ`. -/
theorem secPurity_ge_of_weightedCold_of_weight_ge {h f : ι → ℝ} (hh : ∀ q, 0 ≤ h q)
    (hfh : ∀ q, f q ≤ h q ^ 2) {ε : ℝ} (hW : WeightedCold h f ε) {κ : ℝ} (hκ : 0 < κ) {q : ι}
    (hq : κ ≤ weight h q) : 1 - ε / κ ≤ secPurity h f q := by
  have h1 := weight_mul_impurity_le hh hfh hW q
  have hp1 : 0 ≤ 1 - secPurity h f q := sub_nonneg.mpr (secPurity_le_one hfh q)
  have h2 : κ * (1 - secPurity h f q) ≤ ε := (mul_le_mul_of_nonneg_right hq hp1).trans h1
  have h2' : (1 - secPurity h f q) * κ ≤ ε := by
    rw [mul_comm]
    exact h2
  have h3 : 1 - secPurity h f q ≤ ε / κ := (le_div_iff₀ hκ).mpr h2'
  linarith

/-- The sum of the second family is positive when the purity of the family is. -/
lemma sum_pos_of_purity_pos {h f : ι → ℝ} (hp : 0 < purity h f) : 0 < ∑ k, f k := by
  unfold purity at hp
  by_contra hneg
  have h0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) (sq_nonneg (∑ k, h k))
  linarith

/-- Under (W) at `ε`, a sector of weight at least `c ≥ 0` gives the purity of the family at least
`c (c − ε)`. -/
theorem purity_ge_of_weightedCold_of_weight_ge {h f : ι → ℝ} (hh : ∀ q, 0 ≤ h q)
    (hf : ∀ q, 0 ≤ f q) (hfh : ∀ q, f q ≤ h q ^ 2) {ε : ℝ} (hW : WeightedCold h f ε) {q₀ : ι}
    {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ weight h q₀) : c * (c - ε) ≤ purity h f := by
  have hterm : ∀ q ∈ (Finset.univ : Finset ι), 0 ≤ weight h q ^ 2 * secPurity h f q :=
    fun q _ ↦ mul_nonneg (sq_nonneg _) (secPurity_nonneg (h := h) hf q)
  have hpur : weight h q₀ ^ 2 * secPurity h f q₀ ≤ purity h f := by
    rw [purity_eq_sum hf hfh]
    exact Finset.single_le_sum (f := fun q ↦ weight h q ^ 2 * secPurity h f q) hterm
      (Finset.mem_univ q₀)
  have h1 := weight_mul_impurity_le hh hfh hW q₀
  have hw0 : 0 ≤ weight h q₀ := weight_nonneg hh q₀
  have hp0 : 0 ≤ secPurity h f q₀ := secPurity_nonneg (h := h) hf q₀
  have hwp : weight h q₀ - ε ≤ weight h q₀ * secPurity h f q₀ := by nlinarith
  by_cases hce : 0 ≤ c - ε
  · have hwe : 0 ≤ weight h q₀ - ε := by linarith
    have h2 : c * (c - ε) ≤ weight h q₀ * (weight h q₀ - ε) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) hwe, mul_nonneg hc0 (sub_nonneg.mpr hc)]
    have h3 : weight h q₀ * (weight h q₀ - ε) ≤ weight h q₀ ^ 2 * secPurity h f q₀ := by
      nlinarith [mul_nonneg hw0 (sub_nonneg.mpr hwp)]
    linarith
  · have hce' : c - ε < 0 := not_le.mp hce
    have h2 : c * (c - ε) ≤ 0 := by
      nlinarith [mul_nonneg hc0 (by linarith : (0 : ℝ) ≤ ε - c)]
    have h3 : 0 ≤ weight h q₀ ^ 2 * secPurity h f q₀ := mul_nonneg (sq_nonneg _) hp0
    linarith

/-! ## P8.2. (W) with impure flux is (A) -/

/-- **P8.2**: under (W) at `ε`, if every sector other than `q₀` has the purity at most
`pbar < 1`, the sectors other than `q₀` weigh at most `ε / (1 − pbar)` together. -/
theorem sum_weight_erase_le_of_weightedCold [DecidableEq ι] {h f : ι → ℝ}
    (hh : ∀ q, 0 ≤ h q) (hfh : ∀ q, f q ≤ h q ^ 2) {ε : ℝ} (hW : WeightedCold h f ε) {q₀ : ι}
    {pbar : ℝ} (hp : pbar < 1) (himp : ∀ q, q ≠ q₀ → secPurity h f q ≤ pbar) :
    ∑ q ∈ Finset.univ.erase q₀, weight h q ≤ ε / (1 - pbar) := by
  have hW' : ∑ k, weight h k * (1 - secPurity h f k) ≤ ε := hW
  have h1 : (∑ q ∈ Finset.univ.erase q₀, weight h q) * (1 - pbar) ≤
      ∑ q ∈ Finset.univ.erase q₀, weight h q * (1 - secPurity h f q) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    have hne : q ≠ q₀ := Finset.ne_of_mem_erase hq
    have hle : 1 - pbar ≤ 1 - secPurity h f q := by linarith [himp q hne]
    exact mul_le_mul_of_nonneg_left hle (weight_nonneg hh q)
  have h2 : ∑ q ∈ Finset.univ.erase q₀, weight h q * (1 - secPurity h f q) ≤
      ∑ k, weight h k * (1 - secPurity h f k) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset q₀ Finset.univ)
      fun k _ _ ↦ mul_nonneg (weight_nonneg hh k) (sub_nonneg.mpr (secPurity_le_one hfh k))
  exact (le_div_iff₀ (sub_pos.mpr hp)).mpr (h1.trans (h2.trans hW'))

/-- **P8.2**: then the sector `q₀` has the weight at least `1 − ε / (1 − pbar)`. -/
theorem weight_ge_of_weightedCold_of_impure {h f : ι → ℝ} (hh : ∀ q, 0 ≤ h q)
    (hfh : ∀ q, f q ≤ h q ^ 2) (hH : 0 < ∑ k, h k) {ε : ℝ} (hW : WeightedCold h f ε) {q₀ : ι}
    {pbar : ℝ} (hp : pbar < 1) (himp : ∀ q, q ≠ q₀ → secPurity h f q ≤ pbar) :
    1 - ε / (1 - pbar) ≤ weight h q₀ := by
  classical
  have h1 := sum_weight_erase_le_of_weightedCold hh hfh hW hp himp
  have h2 : weight h q₀ + ∑ q ∈ Finset.univ.erase q₀, weight h q = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ q₀)]
    exact sum_weight hH
  linarith

/-- **P8.2**: and the purity of the family is at least `(1 − θ)(1 − θ − ε)`,
`θ = ε / (1 − pbar)`, when `θ ≤ 1`. -/
theorem purity_ge_of_weightedCold_of_impure {h f : ι → ℝ} (hh : ∀ q, 0 ≤ h q)
    (hf : ∀ q, 0 ≤ f q) (hfh : ∀ q, f q ≤ h q ^ 2) (hH : 0 < ∑ k, h k) {ε : ℝ}
    (hW : WeightedCold h f ε) {q₀ : ι} {pbar : ℝ} (hp : pbar < 1)
    (himp : ∀ q, q ≠ q₀ → secPurity h f q ≤ pbar) (hθ : ε / (1 - pbar) ≤ 1) :
    (1 - ε / (1 - pbar)) * (1 - ε / (1 - pbar) - ε) ≤ purity h f :=
  purity_ge_of_weightedCold_of_weight_ge hh hf hfh hW (sub_nonneg.mpr hθ)
    (weight_ge_of_weightedCold_of_impure hh hfh hH hW hp himp)

/-- **P8.2, (W) WITH IMPURE FLUX IS (A).** Under (W) at `ε`, if every sector other than `q₀` has
the purity at most `pbar < 1`, the family is cold at `−log((1 − θ)(1 − θ − ε))`,
`θ = ε / (1 − pbar)`. -/
theorem fullCold_of_weightedCold_of_impure {h f : ι → ℝ} (hh : ∀ q, 0 ≤ h q)
    (hf : ∀ q, 0 ≤ f q) (hfh : ∀ q, f q ≤ h q ^ 2) (hH : 0 < ∑ k, h k) {ε : ℝ}
    (hW : WeightedCold h f ε) {q₀ : ι} {pbar : ℝ} (hp : pbar < 1)
    (himp : ∀ q, q ≠ q₀ → secPurity h f q ≤ pbar) (hθ : ε / (1 - pbar) ≤ 1)
    (hpos : 0 < (1 - ε / (1 - pbar)) * (1 - ε / (1 - pbar) - ε)) :
    FullCold h f (-Real.log ((1 - ε / (1 - pbar)) * (1 - ε / (1 - pbar) - ε))) := by
  have hpur := purity_ge_of_weightedCold_of_impure hh hf hfh hH hW hp himp hθ
  have hF : 0 < ∑ k, f k := sum_pos_of_purity_pos (hpos.trans_le hpur)
  rw [fullCold_iff hH hF, neg_neg, Real.exp_log hpos]
  exact hpur

/-! ## P8.3. The weighted test is lighter only where two sectors are weighted and pure -/

/-- **P8.3, THE WEIGHTED TEST IS LIGHTER THAN THE FULL TEST ONLY WHERE TWO SECTORS ARE WEIGHTED
AND PURE.** A family that is cold in the weighted mean at `ε` and is not cold at
`−log(c (c − ε))`, `c = 1 − (card − 1) κ`, has two different sectors of weight at least `κ` and
of purity at least `1 − ε/κ`. -/
theorem exists_two_weighted_pure_of_weightedCold_of_not_fullCold {h f : ι → ℝ}
    (hh : ∀ q, 0 ≤ h q) (hf : ∀ q, 0 ≤ f q) (hfh : ∀ q, f q ≤ h q ^ 2) (hH : 0 < ∑ k, h k)
    {ε : ℝ} (hW : WeightedCold h f ε) {κ : ℝ} (hκ : 0 < κ)
    (hκ1 : ((Fintype.card ι : ℝ) - 1) * κ ≤ 1)
    (hpos : 0 < (1 - ((Fintype.card ι : ℝ) - 1) * κ) *
      (1 - ((Fintype.card ι : ℝ) - 1) * κ - ε))
    (hnot : ¬ FullCold h f (-Real.log ((1 - ((Fintype.card ι : ℝ) - 1) * κ) *
      (1 - ((Fintype.card ι : ℝ) - 1) * κ - ε)))) :
    ∃ q₁ q₂ : ι, q₁ ≠ q₂ ∧ κ ≤ weight h q₁ ∧ κ ≤ weight h q₂ ∧
      1 - ε / κ ≤ secPurity h f q₁ ∧ 1 - ε / κ ≤ secPurity h f q₂ := by
  classical
  have hne : (Finset.univ : Finset ι).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (card_pos_of_sum_pos hH))
  obtain ⟨q₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (weight h) hne
  -- a second sector of weight at least `κ`
  have hex : ∃ q₁, q₁ ≠ q₀ ∧ κ ≤ weight h q₁ := by
    by_contra hno
    have hlt : ∀ q, q ≠ q₀ → weight h q ≤ κ := by
      intro q hq
      by_contra hgt
      exact hno ⟨q, hq, (not_le.mp hgt).le⟩
    have hsum : ∑ q ∈ Finset.univ.erase q₀, weight h q ≤
        ((Fintype.card ι : ℝ) - 1) * κ := by
      have hc : ∑ q ∈ Finset.univ.erase q₀, weight h q ≤
          ∑ _q ∈ Finset.univ.erase q₀, κ :=
        Finset.sum_le_sum fun q hq ↦ hlt q (Finset.ne_of_mem_erase hq)
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ q₀), Finset.card_univ,
        nsmul_eq_mul] at hc
      have hcard : ((Fintype.card ι - 1 : ℕ) : ℝ) = (Fintype.card ι : ℝ) - 1 :=
        Nat.cast_pred (card_pos_of_sum_pos hH)
      rw [hcard] at hc
      exact hc
    have hw0 : 1 - ((Fintype.card ι : ℝ) - 1) * κ ≤ weight h q₀ := by
      have h2 : weight h q₀ + ∑ q ∈ Finset.univ.erase q₀, weight h q = 1 := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ q₀)]
        exact sum_weight hH
      linarith
    have hpur := purity_ge_of_weightedCold_of_weight_ge hh hf hfh hW (sub_nonneg.mpr hκ1) hw0
    have hF : 0 < ∑ k, f k := sum_pos_of_purity_pos (hpos.trans_le hpur)
    apply hnot
    rw [fullCold_iff hH hF, neg_neg, Real.exp_log hpos]
    exact hpur
  obtain ⟨q₁, hq₁, hw₁⟩ := hex
  have hw₀ : κ ≤ weight h q₀ := hw₁.trans (hmax q₁ (Finset.mem_univ q₁))
  exact ⟨q₀, q₁, hq₁.symm, hw₀, hw₁,
    secPurity_ge_of_weightedCold_of_weight_ge hh hfh hW hκ hw₀,
    secPurity_ge_of_weightedCold_of_weight_ge hh hfh hW hκ hw₁⟩

/-! ## P8.4. The converse -/

/-- **P8.4**: two different sectors of weight at least `κ` give the purity of the family at most
`1 − κ`. -/
theorem purity_le_of_two_weighted {h f : ι → ℝ} (hh : ∀ q, 0 ≤ h q) (hf : ∀ q, 0 ≤ f q)
    (hfh : ∀ q, f q ≤ h q ^ 2) (hH : 0 < ∑ k, h k) {κ : ℝ} {q₁ q₂ : ι} (hne : q₁ ≠ q₂)
    (h1 : κ ≤ weight h q₁) (h2 : κ ≤ weight h q₂) : purity h f ≤ 1 - κ := by
  classical
  have hne' : (Finset.univ : Finset ι).Nonempty := ⟨q₁, Finset.mem_univ q₁⟩
  obtain ⟨q₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (weight h) hne'
  have hpur : purity h f ≤ weight h q₀ :=
    purity_le_weight_of_max hh hf hfh hH fun q ↦ hmax q (Finset.mem_univ q)
  have hother : ∃ q, q ≠ q₀ ∧ κ ≤ weight h q := by
    by_cases e : q₁ = q₀
    · exact ⟨q₂, fun e2 ↦ hne (e.trans e2.symm), h2⟩
    · exact ⟨q₁, e, h1⟩
  obtain ⟨q, hq, hκq⟩ := hother
  have hsum : weight h q₀ + ∑ k ∈ Finset.univ.erase q₀, weight h k = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ q₀)]
    exact sum_weight hH
  have hmem : q ∈ Finset.univ.erase q₀ := Finset.mem_erase.mpr ⟨hq, Finset.mem_univ q⟩
  have hle : weight h q ≤ ∑ k ∈ Finset.univ.erase q₀, weight h k :=
    Finset.single_le_sum (f := fun k ↦ weight h k) (fun k _ ↦ weight_nonneg hh k) hmem
  linarith

/-- **P8.4**: a family with two different sectors of weight at least `κ` is not cold at any
`ε` with `1 − κ < exp (−ε)`. -/
theorem not_fullCold_of_two_weighted {h f : ι → ℝ} (hh : ∀ q, 0 ≤ h q) (hf : ∀ q, 0 ≤ f q)
    (hfh : ∀ q, f q ≤ h q ^ 2) (hH : 0 < ∑ k, h k) (hF : 0 < ∑ k, f k) {κ : ℝ} {q₁ q₂ : ι}
    (hne : q₁ ≠ q₂) (h1 : κ ≤ weight h q₁) (h2 : κ ≤ weight h q₂) {ε : ℝ}
    (hε : 1 - κ < Real.exp (-ε)) : ¬ FullCold h f ε := by
  intro hA
  have h3 := (fullCold_iff hH hF ε).mp hA
  have h4 := purity_le_of_two_weighted hh hf hfh hH hne h1 h2
  linarith

end

end Aperanton.SectorPurity

namespace Aperanton.ColdBoxCompanionSpecs4D

open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSectorTrace4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.SectorPurity

noncomputable section

/-! ## K7. The evaluation on the Wilson measure -/

section Evaluation

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {A : Type*} [AddCommGroup A] [Fintype A]

variable {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}

/-- **K7**: on the Wilson measure, under (W) at `ε` every sector has `w (1 − p) ≤ ε`. -/
theorem weight_mul_impurity_sec_le (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (T : SignTwists G R A)
    {ε : ℝ} (hW : WeightedCold (secH G R β L T.τ) (secF G R β L T.τ) ε) (ψ : AddChar A ℂ) :
    weight (secH G R β L T.τ) ψ *
      (1 - secPurity (secH G R β L T.τ) (secF G R β L T.τ) ψ) ≤ ε :=
  weight_mul_impurity_le (fun ψ ↦ secH_nonneg G R hβ L T ψ) (fun ψ ↦ secF_le_sq G R hβ L T ψ)
    hW ψ

/-- **K7, ON THE WILSON MEASURE (W) WITH IMPURE FLUX IS A COLD BOX.** Under (W) at `ε`, if the
sector of every nontrivial character has the purity at most `pbar < 1`, the swap defect is at
most `−log((1 − θ)(1 − θ − ε))`, `θ = ε / (1 − pbar)`. -/
theorem swapDefect4D_le_of_weightedCold_of_impure (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    (T : SignTwists G R A) {ε pbar : ℝ}
    (hW : WeightedCold (secH G R β L T.τ) (secF G R β L T.τ) ε) (hp : pbar < 1)
    (himp : ∀ ψ : AddChar A ℂ, ψ ≠ 0 →
      secPurity (secH G R β L T.τ) (secF G R β L T.τ) ψ ≤ pbar)
    (hθ : ε / (1 - pbar) ≤ 1)
    (hpos : 0 < (1 - ε / (1 - pbar)) * (1 - ε / (1 - pbar) - ε)) :
    swapDefect4D G (charPlaq G R) β L ≤
      -Real.log ((1 - ε / (1 - pbar)) * (1 - ε / (1 - pbar) - ε)) :=
  (fullCold_iff_swapDefect4D_le G R hβ L T.hτ0 _).mp
    (fullCold_of_weightedCold_of_impure (fun ψ ↦ secH_nonneg G R hβ L T ψ)
      (fun ψ ↦ secF_nonneg G R hβ L T ψ) (fun ψ ↦ secF_le_sq G R hβ L T ψ)
      (sum_secH_pos G R β L T.hτ0) hW hp himp hθ hpos)

/-- **K7, ON THE WILSON MEASURE THE WEIGHTED TEST IS LIGHTER THAN THE COLD BOX ONLY WHERE TWO
SECTORS ARE WEIGHTED AND PURE.** Under (W) at `ε`, a box whose swap defect is above
`−log(c (c − ε))`, `c = 1 − (card A − 1) κ`, has two different characters whose sectors have the
weight at least `κ` and the purity at least `1 − ε/κ`. -/
theorem exists_two_weighted_pure_sectors (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    (T : SignTwists G R A) {ε κ : ℝ}
    (hW : WeightedCold (secH G R β L T.τ) (secF G R β L T.τ) ε) (hκ : 0 < κ)
    (hκ1 : ((Fintype.card A : ℝ) - 1) * κ ≤ 1)
    (hpos : 0 < (1 - ((Fintype.card A : ℝ) - 1) * κ) *
      (1 - ((Fintype.card A : ℝ) - 1) * κ - ε))
    (hhot : -Real.log ((1 - ((Fintype.card A : ℝ) - 1) * κ) *
      (1 - ((Fintype.card A : ℝ) - 1) * κ - ε)) < swapDefect4D G (charPlaq G R) β L) :
    ∃ ψ₁ ψ₂ : AddChar A ℂ, ψ₁ ≠ ψ₂ ∧ κ ≤ weight (secH G R β L T.τ) ψ₁ ∧
      κ ≤ weight (secH G R β L T.τ) ψ₂ ∧
      1 - ε / κ ≤ secPurity (secH G R β L T.τ) (secF G R β L T.τ) ψ₁ ∧
      1 - ε / κ ≤ secPurity (secH G R β L T.τ) (secF G R β L T.τ) ψ₂ := by
  have hcard : (Fintype.card (AddChar A ℂ) : ℝ) = (Fintype.card A : ℝ) := by
    rw [AddChar.card_eq]
  refine exists_two_weighted_pure_of_weightedCold_of_not_fullCold
    (fun ψ ↦ secH_nonneg G R hβ L T ψ) (fun ψ ↦ secF_nonneg G R hβ L T ψ)
    (fun ψ ↦ secF_le_sq G R hβ L T ψ) (sum_secH_pos G R β L T.hτ0) hW hκ ?_ ?_ ?_
  · rw [hcard]
    exact hκ1
  · rw [hcard]
    exact hpos
  · rw [hcard, fullCold_iff_swapDefect4D_le G R hβ L T.hτ0]
    exact not_le.mpr hhot

end Evaluation

/-! ## K7 for SU(2), with numbers -/

section SU2

/-- **K7 for SU(2)**: a box that is cold in the weighted mean at `1/16000` and is not cold at
`1/80` has two of the eight sectors with the weight at least `1/1600` and the purity at least
`9/10`. -/
theorem su2_two_weighted_pure_sectors {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    (hW : WeightedCold (secH SU2Group su2FundRep β L su2Twist)
      (secF SU2Group su2FundRep β L su2Twist) (1 / 16000))
    (hhot : 1 / 80 < swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β L) :
    ∃ ψ₁ ψ₂ : AddChar SU2Twists ℂ, ψ₁ ≠ ψ₂ ∧
      1 / 1600 ≤ weight (secH SU2Group su2FundRep β L su2Twist) ψ₁ ∧
      1 / 1600 ≤ weight (secH SU2Group su2FundRep β L su2Twist) ψ₂ ∧
      9 / 10 ≤ secPurity (secH SU2Group su2FundRep β L su2Twist)
        (secF SU2Group su2FundRep β L su2Twist) ψ₁ ∧
      9 / 10 ≤ secPurity (secH SU2Group su2FundRep β L su2Twist)
        (secF SU2Group su2FundRep β L su2Twist) ψ₂ := by
  have hcard : (Fintype.card SU2Twists : ℝ) = 8 := by
    rw [card_su2Twists]
    norm_num
  have hX : (0 : ℝ) < (1 - ((8 : ℝ) - 1) * (1 / 1600)) *
      (1 - ((8 : ℝ) - 1) * (1 / 1600) - 1 / 16000) := by norm_num
  have hbar : -Real.log ((1 - ((8 : ℝ) - 1) * (1 / 1600)) *
      (1 - ((8 : ℝ) - 1) * (1 / 1600) - 1 / 16000)) ≤ 1 / 80 := by
    have he : Real.exp (-(1 / 80 : ℝ)) ≤ 80 / 81 := by
      rw [Real.exp_neg]
      have h1 : (81 / 80 : ℝ) ≤ Real.exp (1 / 80) := by
        have h0 := Real.add_one_le_exp (1 / 80 : ℝ)
        linarith
      calc (Real.exp (1 / 80))⁻¹ ≤ (81 / 80 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
        _ = 80 / 81 := by norm_num
    have h2 : (80 / 81 : ℝ) ≤ (1 - ((8 : ℝ) - 1) * (1 / 1600)) *
        (1 - ((8 : ℝ) - 1) * (1 / 1600) - 1 / 16000) := by norm_num
    have h3 := (Real.le_log_iff_exp_le hX).mpr (he.trans h2)
    linarith
  obtain ⟨ψ₁, ψ₂, hne, h1, h2, h3, h4⟩ :=
    exists_two_weighted_pure_sectors SU2Group su2FundRep hβ L su2SignTwists hW
      (κ := 1 / 1600) (by norm_num)
      (by rw [hcard]; norm_num)
      (by rw [hcard]; exact hX)
      (by rw [hcard]; exact lt_of_le_of_lt hbar hhot)
  exact ⟨ψ₁, ψ₂, hne, h1, h2, le_trans (by norm_num) h3, le_trans (by norm_num) h4⟩

end SU2

end

end Aperanton.ColdBoxCompanionSpecs4D

#print axioms Aperanton.SectorPurity.weight_mul_impurity_le
#print axioms Aperanton.SectorPurity.secPurity_ge_of_weightedCold_of_weight_ge
#print axioms Aperanton.SectorPurity.purity_ge_of_weightedCold_of_weight_ge
#print axioms Aperanton.SectorPurity.sum_weight_erase_le_of_weightedCold
#print axioms Aperanton.SectorPurity.weight_ge_of_weightedCold_of_impure
#print axioms Aperanton.SectorPurity.purity_ge_of_weightedCold_of_impure
#print axioms Aperanton.SectorPurity.fullCold_of_weightedCold_of_impure
#print axioms Aperanton.SectorPurity.exists_two_weighted_pure_of_weightedCold_of_not_fullCold
#print axioms Aperanton.SectorPurity.purity_le_of_two_weighted
#print axioms Aperanton.SectorPurity.not_fullCold_of_two_weighted
#print axioms Aperanton.ColdBoxCompanionSpecs4D.weight_mul_impurity_sec_le
#print axioms Aperanton.ColdBoxCompanionSpecs4D.swapDefect4D_le_of_weightedCold_of_impure
#print axioms Aperanton.ColdBoxCompanionSpecs4D.exists_two_weighted_pure_sectors
#print axioms Aperanton.ColdBoxCompanionSpecs4D.su2_two_weighted_pure_sectors
